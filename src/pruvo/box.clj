;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.box
  "Box kinds of symbolic integers. Clojure code receives integers boxed as
   Long, Integer, Short, Byte or BigInt, and some operations answer
   differently by box (a vector invoked with a Short throws, int? is false
   for a BigInt). A bit-vector Sym carries its box as :box; the range of a
   narrow box goes into the path condition, and a model value is boxed the
   same way before it replays on the real function."
  (:require [pruvo.smt :as smt]
            [pruvo.symbolic :as sym]))

(def kinds
  "Every box kind, Long first."
  [:long :integer :short :byte :bigint])

(def ranges
  "The value range of each box narrower than a long. A BigInt Sym is kept
   within the long range, because it is a 64-bit bit-vector."
  {:integer [Integer/MIN_VALUE Integer/MAX_VALUE]
   :short [Short/MIN_VALUE Short/MAX_VALUE]
   :byte [Byte/MIN_VALUE Byte/MAX_VALUE]})

(defn rebox
  "The long n in the box kind, for replaying a model value."
  [kind n]
  (case kind
    :long (long n)
    :integer (int n)
    :short (short n)
    :byte (byte n)
    :bigint (bigint n)))

(defn range-term
  "The bool term that keeps the input named n within its box, or nil for a
   box as wide as a long."
  [n kind]
  (when-let [[lo hi] (ranges kind)]
    (smt/range-term n lo hi)))

(defn boxed
  "The bit-vector Sym x carrying the box kind, unchanged for :long."
  [kind x]
  (if (= :long kind) x (assoc x :box kind)))

(defn- box-value
  [kind boxed-names x]
  (if (and (sym/sym? x) (= :bv (:sort x)) (not= kind :long))
    (do (swap! boxed-names assoc (:t x) kind) (boxed kind x))
    x))

(defn box-args
  "args with every bit-vector Sym among them, and among the values of a
   plain map among them, given the box kind. Symbolic records and heap
   values keep the Long box. Returns [args {name kind}] naming the inputs
   it boxed."
  [kind args]
  (let [names (atom {})
        args (mapv (fn [a]
                     (cond (sym/sym? a) (box-value kind names a)
                           (and (map? a) (not (record? a)) (not (sym/sym-record? a)) (not= kind :long))
                           (with-meta (into {} (map (fn [[k x]] [k (box-value kind names x)])) a) (meta a))
                           :else a))
                   args)]
    [args @names]))

(defn pre-terms
  "The range terms of the boxed inputs {name kind}."
  [boxed-names]
  (vec (keep (fn [[n kind]] (range-term n kind)) (sort-by key boxed-names))))

(defn rebox-model
  "The model {name long} with the value of every boxed input in its box."
  [boxed-names model]
  (into {} (map (fn [[k x]] [k (if-let [kind (boxed-names k)] (rebox kind x) x)])) model))

(defn assignments
  "Every assignment of a box kind from kinds to each of vars, as maps."
  ([vars] (assignments vars kinds))
  ([vars kinds]
   (reduce (fn [acc x] (for [a acc b kinds] (assoc a x b))) [{}] vars)))
