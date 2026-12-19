;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.sweep
  "Refusal-type sweep: calls a function over boundary domains and records
   every throwable that is not a typed refusal of the function's own
   namespace, grouped by class, exception and type or message.

   A typed refusal is an ex-info whose data carries a :type keyword from
   the caller's set own; a :type from the set all of every namespace's
   refusal types is a foreign type; any other ex-info is untyped, and any
   other throwable an exception."
  (:require [clojure.string :as str]))

(defn subs*
  "The part of s from a to at most b."
  [s a b]
  (subs s a (min b (count s))))

;; ---------------------------------------------------------------- values

(defrecord Fresh [label make])

(defn fresh
  "A value built anew by make for every call, printed as label."
  [label make]
  (->Fresh label make))

(defn realize
  "The value v stands for in a call."
  [v]
  (if (instance? Fresh v) ((:make v)) v))

(def junk
  "Ill-kinded values offered to every parameter."
  [nil "x" 1.5 :k [] {} #{} 'sym \c 2/3 9223372036854775808N -1N (Object.)])

(def base-strings
  "Strings at the edges of parsing, encoding and terminal handling."
  ["" "a" "A" "0" "9" " " "  a " "\t" "\n" "\r\n" "\u0000" "\u007f" "\u0085" " "
   "\u001b[31m" "\u001b]8;;x\u0007" "​" "‮" "﻿" "\ud800" "\udfff" "é"
   "😀" "￿" "-" "--" "-x" "--x" "--x=1" "=" "a=b" "~" "~/x" "/" "." ".."
   "'" "\"" "\\" "$x" "${x}" "{x}" "{{x}}" "%" "%00" "%zz" "#" ";" "&" "|" "*" "?"
   "1.0" "1.0.0" "v1" "1.0-rc1" "0.0" "007" "1e309" "-0" "NaN" "true" "null" "{}" "[]"
   "a:b" "a@b" "user@host" "host:22" "localhost" "127.0.0.1" "::1" "[::1]" "http://x/"
   "a b" "é" "中"])

(defn strings-for
  "base-strings plus a, é, an astral character and 9 repeated to the
   lengths among ints from 1 to 70000."
  [ints]
  (let [lens (filter #(<= 1 % 70000) ints)]
    (vec (distinct (concat base-strings
                           (for [n lens s ["a" "é" "😀" "9"]]
                             (str/join (repeat n s))))))))

(defn byte-arrays
  "Byte arrays at the edges of UTF-8, plus arrays of the lengths among ints
   from 1 to 70000."
  [ints]
  (concat [(byte-array 0) (byte-array [0]) (byte-array [-1]) (byte-array [(unchecked-byte 0xC3)])
           (byte-array [(unchecked-byte 0xED) (unchecked-byte 0xA0) (unchecked-byte 0x80)])
           (.getBytes "abc" "UTF-8")]
          (for [n (filter #(<= 1 % 70000) ints)] (byte-array n (byte 65)))))

(def code-points
  "Code points at the edges of Unicode and of the int and long ranges."
  [-1 0 9 10 0x1b 0x1f 0x20 0x7f 0x80 0x9f 0xa0 0xad 0x300 0x200b 0x202e 0x2028 0xd800 0xdfff
   0xfeff 0xfffd 0xffff 0x10000 0x1f600 0x10ffff 0x110000 Integer/MAX_VALUE Long/MAX_VALUE
   Long/MIN_VALUE])

(def opt-values
  "Values offered to every key of an options map."
  [nil -1 0 1 2 3 4 8 100 1000 65535 65536 Integer/MAX_VALUE (inc Integer/MAX_VALUE)
   Long/MAX_VALUE Long/MIN_VALUE 1.5 "" "x" true false :k [] {} 9223372036854775808N])

(defn doc-keys
  "Unqualified keywords named in a docstring, plus the keys of a defaults map."
  [docstr defaults]
  (into (sorted-set)
        (concat (when (map? defaults) (keys defaults))
                (map (comp keyword second) (re-seq #"(?<![\w/:]):([a-z][a-z0-9-]*[a-z0-9?])" (or docstr ""))))))

(defn opts-domain
  "nil, {}, an unknown key, every doc key with every opt value, one key at a time."
  [ks]
  (vec (concat [nil {} {::unknown 1} [] "x"]
               (for [k ks v opt-values] {k v}))))

;; ---------------------------------------------------------------- outcomes

(declare describe*)

(defn describe
  "A printable, bounded description of a value."
  [v]
  (describe* v 0))

(defn describe*
  "describe at nesting depth."
  [v depth]
  (cond (> depth 6) (str "#depth>6 " (some-> (class v) .getSimpleName))
        (instance? Fresh v) (:label v)
        (string? v) (if (> (count v) 24)
                      {:str-len (count v) :head (subs v 0 8) :tail (subs v (- (count v) 8))}
                      v)
        (bytes? v) {:bytes (count v)}
        (map? v) (into {} (map (fn [[k x]] [(describe* k (inc depth)) (describe* x (inc depth))])) (take 20 v))
        (vector? v) (mapv #(describe* % (inc depth)) (take 20 v))
        (instance? Object v) (if (or (number? v) (keyword? v) (symbol? v) (char? v) (boolean? v)
                                     (set? v) (seq? v))
                               v
                               (str "#object " (.getSimpleName (class v))))
        :else v))

(defn classify
  "The class of a throwable t: :typed when its :type is in own, :foreign-type
   when it is in all, :untyped-ex-info for any other ex-info, :exception
   otherwise."
  [own all t]
  (let [data (ex-data t) ty (:type data)]
    (cond (and data (contains? own ty)) :typed
          (and data (contains? all ty)) :foreign-type
          data :untyped-ex-info
          :else :exception)))

(defn call-with-timeout
  "{:ok value}, {:thrown t} or {:timeout true} of calling f on args within
   ms. A lazy result is forced to 200 elements within the same ms, so a throw
   inside it counts and an element that never arrives times out. A timed-out
   call is interrupted; when it has not ended after another ms, the answer
   carries :running true, because the JVM cannot stop a thread that ignores
   interrupts and the call keeps running."
  [f args ms]
  (let [done (promise)
        fut (future (try (let [v (apply f (map realize args))]
                           (when (seq? v) (doall (take 200 v)))
                           {:ok v})
                         (catch Throwable t {:thrown t})
                         (finally (deliver done true))))
        r (deref fut ms ::timeout)]
    (if (= r ::timeout)
      (do (future-cancel fut)
          (if (deref done ms false)
            {:timeout true}
            {:timeout true :running true}))
      r)))

(defn frame
  "The first stack frame of t whose class name starts with prefix, as
   \"class:line\", or nil."
  [prefix ^Throwable t]
  (when prefix
    (some (fn [^StackTraceElement e]
            (when (str/starts-with? (.getClassName e) prefix)
              (str (.getClassName e) ":" (.getLineNumber e))))
          (.getStackTrace t))))

;; ---------------------------------------------------------------- driving

(defn product
  "The cross product of the domains, as vectors."
  [doms]
  (reduce (fn [acc dom] (for [a acc v dom] (conj a v))) [[]] doms))

(defn inputs
  "The full cross product if it has at most cap tuples, else the one-at-a-time
   variations around the first values of each domain, plus every pair of
   values of the first two parameters, plus a deterministic sample."
  [doms cap seed]
  (let [n (reduce *' 1 (map count doms))]
    (if (<= n cap)
      {:mode :full :tuples (product doms) :space n}
      (let [base (mapv first doms)
            one (for [i (range (count doms)) v (nth doms i)] (assoc base i v))
            pairs (when (>= (count doms) 2)
                    (for [a (nth doms 0) b (nth doms 1)] (assoc base 0 a 1 b)))
            rnd (java.util.Random. (long seed))
            sample (repeatedly cap #(mapv (fn [dom] (nth dom (.nextInt rnd (count dom)))) doms))]
        {:mode :mixed :space n :tuples (distinct (concat one (take cap pairs) sample))}))))

(defn big?
  "Whether the tuple carries more than 2000 characters, bytes or elements."
  [args]
  (> (reduce + (map (fn [a] (cond (or (string? a) (bytes? a)) (count a)
                                  (coll? a) (if (counted? a) (count a) 0) :else 0)) args))
     2000))

(defn sweep-fn
  "Runs one target {:ns :fn :arity :doms} over its domains and returns the
   per-outcome counts and the distinct gap groups. With :junk? (true) the
   junk values join every domain. After max-timeouts timeouts, tuples
   carrying more than 2000 characters of input are skipped and counted as
   :skipped-big. Once a call times out and keeps running, the remaining
   tuples are counted as :skipped-running, so no two calls of f overlap. A
   gap's :frame is its first stack frame under :frame-prefix."
  [{:keys [ns arity doms cap timeout-ms junk? max-timeouts frame-prefix] fname :fn
    :or {cap 20000 timeout-ms 1000 junk? true max-timeouts 8}} own all]
  (let [f @(ns-resolve ns fname)
        doms (mapv #(vec (distinct (if junk? (concat % junk) %))) doms)
        {:keys [mode space tuples]} (inputs doms cap (hash [ns fname arity]))
        t0 (System/nanoTime)
        note (fn [acc k t args]
               (update acc :gaps (fn [g] (if (g k)
                                           (update-in g [k :n] inc)
                                           (assoc g k (cond-> {:n 1 :example (mapv describe args)}
                                                        t (assoc :message (some-> (.getMessage ^Throwable t) (subs* 0 160))
                                                                 :frame (frame frame-prefix t))))))))
        res (reduce
             (fn [acc args]
               (cond
                 (:running acc) (update-in acc [:counts :skipped-running] (fnil inc 0))
                 (and (>= (get-in acc [:counts :timeout] 0) max-timeouts) (big? args))
                 (update-in acc [:counts :skipped-big] (fnil inc 0))
                 :else
                 (let [r (call-with-timeout f args timeout-ms)
                       acc (cond-> acc (:running r) (assoc :running true))]
                   (cond
                     (:timeout r) (-> acc (update-in [:counts :timeout] (fnil inc 0))
                                      (note [:timeout nil nil] nil args))
                     (:thrown r)
                     (let [t (:thrown r)
                           c (classify own all t)]
                       (if (= c :typed)
                         (update-in acc [:counts :typed] (fnil inc 0))
                         (let [msg (some-> (.getMessage ^Throwable t) (str/replace #"\d+" "N") (subs* 0 90))
                               k [c (.getName (class t)) (or (:type (ex-data t)) msg)]]
                           (-> acc (update-in [:counts c] (fnil inc 0))
                               (note k t args)))))
                     :else (update-in acc [:counts :returned] (fnil inc 0))))))
             {:counts {} :gaps {}}
             tuples)]
    {:ns ns :fn fname :arity arity :mode mode :space space :tried (count tuples)
     :ms (quot (- (System/nanoTime) t0) 1000000)
     :counts (:counts res)
     :gaps (vec (for [[[c cls key] v] (:gaps res)]
                  (merge {:class c :exception cls :key key} v)))}))
