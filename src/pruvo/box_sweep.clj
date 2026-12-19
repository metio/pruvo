;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.box-sweep
  "Box-variation sweep: every tuple of a refusal sweep that carries a Long is
   called again with each Long replaced by an Integer, Short, Byte or BigInt
   of the same value (where it fits), and the outcome is compared with the
   Long call. A tuple whose Long call answers differently twice is counted
   as nondeterministic and not compared."
  (:require [clojure.string :as str]
            [clojure.walk :as walk]
            [pruvo.sweep :as s]))

(def kinds
  "The boxes a Long is replaced with."
  [:integer :short :byte :bigint])

(defn rebox
  "The Long x in the box kind, or nil when x is no Long or does not fit."
  [kind x]
  (when (instance? Long x)
    (let [n (long x)]
      (case kind
        :integer (when (<= Integer/MIN_VALUE n Integer/MAX_VALUE) (Integer/valueOf (int n)))
        :short (when (<= Short/MIN_VALUE n Short/MAX_VALUE) (Short/valueOf (short n)))
        :byte (when (<= Byte/MIN_VALUE n Byte/MAX_VALUE) (Byte/valueOf (byte n)))
        :bigint (bigint n)))))

(defn vary
  "The value with every Long replaced, at the top, as a map value, or as a
   vector or set element; nil when nothing was replaced."
  [kind v]
  (let [changed (volatile! false)
        r1 (fn [x] (if-let [y (rebox kind x)] (do (vreset! changed true) y) x))
        out (cond (instance? Long v) (r1 v)
                  (and (map? v) (not (record? v))) (into (empty v) (map (fn [[k x]] [k (r1 x)])) v)
                  (vector? v) (mapv r1 v)
                  (and (set? v) (not (record? v))) (into (empty v) (map r1) v)
                  :else v)]
    (when @changed out)))

(defn vary-args
  "The arguments with their Longs reboxed, or nil when none changed."
  [kind args]
  (let [vs (mapv #(or (vary kind %) %) args)
        changed (some true? (map (fn [a b] (not (identical? a b))) args vs))]
    (when changed vs)))

(defn norm
  "A result made comparable across boxes: integers as BigInt, everything
   else as pruvo.sweep/describe gives it."
  [v]
  (walk/postwalk #(if (integer? %) (bigint %) %) (s/describe v)))

(defn outcome
  "The comparable outcome of calling f on args."
  [own all f args timeout-ms frame-prefix]
  (let [r (s/call-with-timeout f args timeout-ms)]
    (cond (:timeout r) (cond-> {:class :timeout} (:running r) (assoc :running true))
          (:thrown r) (let [^Throwable t (:thrown r)]
                        {:class (s/classify own all t) :exception (.getName (class t))
                         :type (:type (ex-data t)) :message (some-> (.getMessage t) (s/subs* 0 120))
                         :frame (s/frame frame-prefix t)})
          :else {:class :returned :value (try (norm (:ok r)) (catch Throwable _ ::unprintable))})))

(defn- same?
  [lo bo]
  (and (= (:class lo) (:class bo))
       (if (= :returned (:class lo))
         (= (:value lo) (:value bo))
         (= (:type lo) (:type bo)))))

(defn sweep-fn
  "Runs one target {:ns :fn :arity :doms} with every box variation of its
   tuples and returns the counts and the distinct difference groups. Once a
   call times out and keeps running, the remaining tuples are counted as
   :skipped-running, so no two calls of f overlap."
  [{:keys [ns arity doms cap timeout-ms max-timeouts frame-prefix] fname :fn
    :or {cap 4000 timeout-ms 1000 max-timeouts 8}} own all]
  (let [f @(ns-resolve ns fname)
        {:keys [mode space tuples]} (s/inputs (mapv #(vec (distinct %)) doms) cap (hash [ns fname arity]))
        running (atom false)
        call #(let [o (outcome own all f % timeout-ms frame-prefix)]
                (when (:running o) (reset! running true))
                o)
        t0 (System/nanoTime)
        res (reduce
             (fn [acc args]
               (cond
                 @running (update-in acc [:counts :skipped-running] (fnil inc 0))
                 (and (>= (get-in acc [:counts :timeout] 0) max-timeouts) (s/big? args))
                 (update-in acc [:counts :skipped-big] (fnil inc 0))
                 :else
                 (let [variants (keep (fn [k] (when-let [a (vary-args k args)] [k a])) kinds)]
                   (if (empty? variants)
                     (update-in acc [:counts :no-long] (fnil inc 0))
                     (let [lo (call args)
                           lo2 (when-not @running (call args))]
                       (cond
                         @running (update-in acc [:counts :timeout] (fnil inc 0))
                         (not= (dissoc lo :frame :message) (dissoc lo2 :frame :message))
                         (update-in acc [:counts :nondeterministic] (fnil inc 0))
                         :else
                         (reduce
                          (fn [acc [k a]]
                            (let [bo (when-not @running (call a))
                                  ok (same? lo bo)
                                  acc (cond-> acc (not @running) (update-in [:counts (if ok :same :differs)] (fnil inc 0)))]
                              (if (or ok @running)
                                acc
                                (let [gk [k (:class lo) (:class bo) (:exception bo)
                                          (or (:type bo) (some-> (:message bo) (str/replace #"\d+" "N") (s/subs* 0 60)))]]
                                  (update acc :diffs
                                          (fn [g] (if (g gk)
                                                    (update-in g [gk :n] inc)
                                                    (assoc g gk {:n 1 :example (mapv s/describe a)
                                                                 :long (dissoc lo :frame) :box (dissoc bo :value)
                                                                 :box-value (:value bo)}))))))))
                          (update-in acc [:counts :long-calls] (fnil inc 0))
                          variants)))))))
             {:counts {} :diffs {}}
             tuples)]
    {:ns ns :fn fname :arity arity :mode mode :space space :tried (count tuples)
     :ms (quot (- (System/nanoTime) t0) 1000000)
     :counts (:counts res)
     :diffs (vec (for [[[k lc bc ex key] v] (:diffs res)]
                   (merge {:kind k :long-class lc :box-class bc :exception ex :key key} v)))}))
