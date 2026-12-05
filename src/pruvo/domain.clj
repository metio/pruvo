;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.domain
  "Input domains for bounded checks of real functions: constants mined from
   a namespace's source, boundary values around them and of a type, small
   exhaustive string domains, and strings padded to a mined length."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.walk :as walk]))

(def ^:private static-fields
  {'Long/MAX_VALUE Long/MAX_VALUE 'Long/MIN_VALUE Long/MIN_VALUE
   'Integer/MAX_VALUE (long Integer/MAX_VALUE) 'Integer/MIN_VALUE (long Integer/MIN_VALUE)
   'Short/MAX_VALUE (long Short/MAX_VALUE) 'Byte/MAX_VALUE (long Byte/MAX_VALUE)})

(defn source-forms
  "Every top-level form of the Clojure source file at path, read without
   eval. Auto-resolved ::alias/k keywords need the namespace's aliases, so a
   file holding them throws; mined-text is the fallback."
  [path]
  (with-open [r (java.io.PushbackReader. (io/reader path))]
    (binding [*read-eval* false
              *ns* (create-ns 'pruvo.domain.mined)]
      (doall (take-while #(not= ::eof %)
                         (repeatedly #(read {:eof ::eof :read-cond :allow} r)))))))

(defn mined-constants
  "The integer literals and integer static fields (Long/MAX_VALUE and the
   like) that occur anywhere in the source file at path."
  [path]
  (let [acc (volatile! (sorted-set))]
    (walk/postwalk (fn [x]
                     (cond (int? x) (vswap! acc conj (long x))
                           (contains? static-fields x) (vswap! acc conj (static-fields x)))
                     x)
                   (source-forms path))
    @acc))

(defn mined-text
  "The integer literals and static fields found by regex over the text of
   the file at path, for a file the reader refuses."
  [path]
  (let [^String txt (slurp path)]
    (into (sorted-set)
          (concat (keep #(try (Long/parseLong %) (catch Exception _ nil))
                        (re-seq #"(?<![\w.\-])-?\d{1,19}(?![\w.])" txt))
                  (for [[sym v] {"Long/MAX_VALUE" Long/MAX_VALUE "Long/MIN_VALUE" Long/MIN_VALUE
                                 "Integer/MAX_VALUE" (long Integer/MAX_VALUE) "Integer/MIN_VALUE" (long Integer/MIN_VALUE)}
                        :when (str/includes? txt sym)]
                    v)))))

(defn around
  "Every n-1, n and n+1 of ns that fits a long."
  [ns]
  (into (sorted-set)
        (comp (mapcat (fn [n] [(dec' n) n (inc' n)]))
              (filter #(<= Long/MIN_VALUE % Long/MAX_VALUE))
              (map long))
        ns))

(def long-boundaries
  "The boundary values of a long, whatever the code names."
  (around [Long/MIN_VALUE -1 0 1 (long Integer/MIN_VALUE) (long Integer/MAX_VALUE) Long/MAX_VALUE]))

(def small-ints
  "Small integers offered to every integer parameter."
  [-1 0 1 2 3])

(defn ints-for
  "The integer domain of the source file at path: small integers, then the
   mined constants and the long boundaries with their neighbours, sorted."
  [path]
  (let [m (try (mined-constants path)
               (catch Exception _ (mined-text path)))]
    (vec (distinct (concat small-ints (sort (into (around m) long-boundaries)))))))

(defn strings
  "Every string of at most max-len pieces drawn from alphabet, a collection
   of strings, shortest first."
  [alphabet max-len]
  (mapcat (fn [n] (map str/join
                       (reduce (fn [acc _] (for [p acc a alphabet] (conj p a))) [[]] (range n))))
          (range (inc max-len))))

(defn padded
  "Each seed left-padded with filler to each length in lengths at least as
   long as the seed."
  [seeds lengths filler]
  (for [s seeds
        n lengths
        :when (<= (count s) n)]
    (str (str/join (repeat (- n (count s)) filler)) s)))
