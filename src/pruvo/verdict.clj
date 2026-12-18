;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.verdict
  "One verdict per suite, source root, target and box assignment, from the
   result maps pruvo.target writes, so recorded rows and fresh runs compare.")

(def ^:private not-violating
  "The goal classes whose sat answer leaves a target's claim intact. Every
   other class breaks it when sat, including those a target names through
   :classify or :extra-goals, so a class unknown here is never judged clean."
  #{:reach :unexplored})

(defn- status-of
  [r]
  (some-> (:status r) str))

(defn verdict
  "Classifies one target result:
   :error     the harness threw before any goal was asked
   :violated  some goal of a class other than :reach or :unexplored is sat
   :unknown   no goal is sat but some such goal came back unknown or without an answer
   :partial   every such goal is unsat but an unexplored region is reachable (unx sat)
   :clean     every goal asked is unsat
   :no-goals  the target has nothing to violate"
  [t]
  (if (:error t)
    :error
    (let [rows (remove #(= :reach (:class %)) (:rows t))
          viol (remove #(not-violating (:class %)) rows)
          unx (filter #(= :unexplored (:class %)) rows)]
      (cond
        (some #(= "sat" (status-of %)) viol) :violated
        (some #(not= "unsat" (status-of %)) viol) :unknown
        (some #(= "sat" (status-of %)) unx) :partial
        (some #(not= "unsat" (status-of %)) unx) :unknown
        (seq rows) :clean
        :else :no-goals))))

(defn box-key
  "The box assignment; an all-Long assignment is [:long] whatever the arity,
   because a run without box kinds records no assignment at all."
  [t]
  (let [k (cond (:boxes t) (vec (:boxes t))
                (:box t) [(:box t)]
                :else [:long])]
    (if (every? #{:long} k) [:long] k)))

(defn summarize
  "One row per target result."
  [suite root t]
  {:suite suite :root root :target (:target t) :box (box-key t)
   :verdict (verdict t)
   :sat (vec (sort (keep #(when (and (= "sat" (status-of %)) (not= :reach (:class %)))
                            (str (name (:class %)) " " (name (:goal %))))
                         (:rows t))))
   :goals (count (remove #(= :reach (:class %)) (:rows t)))
   :solver-ms (:solver-ms t 0)
   :error (:error t)})

(defn index
  "Rows by [suite root target box]."
  [rows]
  (into {} (map (juxt (juxt :suite :root :target :box) identity)) rows))

(defn compare-rows
  "Every key present on both sides with a different verdict."
  [recorded fresh]
  (let [r (index recorded) f (index fresh)]
    (vec (for [k (sort-by pr-str (distinct (concat (keys r) (keys f))))
               :let [a (get r k) b (get f k)]
               :when (and a b (not= (:verdict a) (:verdict b)))]
           {:key k :recorded (:verdict a) :fresh (:verdict b)
            :recorded-sat (:sat a) :fresh-sat (:sat b)}))))

(defn coverage-of
  "How many keys both sides hold, and how many only one side does."
  [recorded fresh]
  (let [r (set (keys (index recorded))) f (set (keys (index fresh)))]
    {:both (count (filter r f)) :only-recorded (count (remove f r)) :only-fresh (count (remove r f))}))
