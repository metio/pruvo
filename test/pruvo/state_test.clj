;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.state-test
  (:require [clojure.test :refer [deftest is]]
            [pruvo.state :as state]))

(defn- counter
  "A counter that wraps at limit, stepped by :inc and :reset."
  [limit]
  {:init [0]
   :actions [:inc :reset]
   :step (fn [s a] {:state (case a :inc (mod (inc s) limit) :reset 0)})
   :invariants {:below-limit #(< % limit)}})

(deftest a-sound-model-is-ok-over-every-state
  (let [r (state/check (counter 5))]
    (is (= :ok (:result r)))
    (is (= 5 (:distinct r)))
    (is (= 4 (:depth r)))))

(deftest a-violated-invariant-gives-a-shortest-trace
  (let [r (state/check (assoc-in (counter 5) [:invariants :below-three] #(< % 3)))]
    (is (= :violation (:result r)) "positive control: the invariant breaks at 3")
    (is (= :below-three (:invariant r)))
    (is (= [0 1 2 3] (map :state (:trace r))))
    (is (= [nil :inc :inc :inc] (map :action (:trace r))))))

(deftest a-transition-property-sees-the-step-result
  (let [r (state/check (assoc (counter 5) :transitions {:inc-grows (fn [s a res] (or (not= a :inc) (> (:state res) s)))}))]
    (is (= :violation (:result r)))
    (is (= :inc-grows (:invariant r)))
    (is (= 4 (:state (last (butlast (:trace r))))))))

(deftest a-throwing-step-is-reported-to-transition-checks
  (let [r (state/check {:init [0] :actions [:boom]
                        :step (fn [_ _] (throw (ex-info "boom" {})))
                        :transitions {:no-throw (fn [_ _ res] (not (:thrown res)))}})]
    (is (= :violation (:result r)))
    (is (re-find #"boom" (get-in (last (:trace r)) [:result :thrown])))))

(deftest a-depth-bound-makes-the-result-bounded
  (let [r (state/check (assoc (counter 100) :max-depth 3))]
    (is (= :bounded (:result r)))
    (is (= 4 (:distinct r)))))

(deftest a-view-merges-states
  (let [r (state/check (assoc (counter 10) :view even?))]
    (is (= :ok (:result r)))
    (is (= 2 (:distinct r)))))

(deftest a-constraint-stops-expansion
  (let [r (state/check (assoc (counter 10) :constraint #(< % 2)))]
    (is (= :ok (:result r)))
    (is (= 3 (:distinct r)))))

(deftest a-nil-view-keeps-the-trace-from-an-initial-state
  (let [r (state/check {:init [{:k nil :n 0}]
                        :actions [:inc]
                        :step (fn [{:keys [n]} _] {:state {:k (inc n) :n (inc n)}})
                        :view :k
                        :invariants {:small #(< (:n %) 2)}})]
    (is (= :violation (:result r)))
    (is (= {:k nil :n 0} (:state (first (:trace r)))))
    (is (= [:inc :inc] (keep :action (:trace r))))))
