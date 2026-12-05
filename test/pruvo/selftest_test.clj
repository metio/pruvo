;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.selftest-test
  (:require [clojure.test :refer [deftest is testing]]
            [pruvo.selftest :as st]
            [pruvo.symbolic :as sym]
            [pruvo.test-solver :as ts]))

(deftest every-case-has-a-unique-id-and-locals
  (is (= 152 (count st/cases)))
  (is (= (count st/cases) (count (distinct (map :id st/cases)))))
  (is (every? #(every? (fn [[l s]] (and (#{'a 'b 'c} l) (#{:bv :bool} s))) (:syms %)) st/cases)))

(deftest tuples-cover-the-boundaries
  (let [ts (st/tuples [:bv] {:random 300})]
    (is (<= 25 (count ts) 325) "random tuples that repeat are dropped")
    (is (= (map vector st/boundaries) (take 25 ts))))
  (is (= [[true] [false]] (st/tuples [:bool] {:random 0})))
  (is (= 1000 (count (st/tuples [:bv :bv :bv] {:random 0}))))
  (is (= (st/tuples [:bv] {:seed 7}) (st/tuples [:bv] {:seed 7})) "a seed fixes the random tuples"))

(deftest the-model-outcome-is-the-one-live-path
  (let [run {:k 1 :paths [{:out {:kind :overflow}} {:val (sym/bv "v")}]}]
    (is (= {:out :overflow :path 0 :msg nil} (st/model-outcome run {:status "sat" :values {"p_1_0" true "p_1_1" false}})))
    (is (= {:val 5 :sort :bv :path 1} (st/model-outcome run {:status "sat" :values {"p_1_0" false "p_1_1" true "v_1_1" 5}})))
    (is (= {:defect :no-path} (st/model-outcome run {:status "sat" :values {}})))
    (is (= :overlapping-paths (:defect (st/model-outcome run {:status "sat" :values {"p_1_0" true "p_1_1" true}}))))
    (is (= :input-unsat (:defect (st/model-outcome run {:status "unsat"}))))))

(deftest agreement-requires-the-long-class-on-longs
  (is (st/agree? false {:sort :bv :val 3} {:val 3 :class "java.lang.Long"}))
  (is (not (st/agree? false {:sort :bv :val 3} {:val 3 :class "java.lang.Integer"})))
  (is (st/agree? true {:sort :bv :val 3} {:val 3 :class "java.lang.Integer"}))
  (is (st/agree? false {:out :overflow} {:ex "java.lang.ArithmeticException"}))
  (is (not (st/agree? false {:out :overflow} {:val 1})))
  (is (st/num-agree? false {:sort :bv :val 3} {:val 3 :class "java.lang.Short"})))

(deftest answers-are-read-per-input
  (is (= {[3 0] {:status "sat" :values {"p_3_0" true "v_3_0" -1}}}
         (st/parse-answers "in 3 0\nsat\n((p_3_0 true) (v_3_0 #xffffffffffffffff))\n"))))

(deftest the-real-side-compiles-the-form
  (is (= 5 ((st/real-fn {:form '(+ a b) :syms [['a :bv] ['b :bv]]}) 2 3))))

(defn- case-of
  [id]
  (first (filter #(= id (:id %)) st/cases)))

(deftest primitives-agree-with-the-real-functions
  (ts/with-solver "primitives-agree-with-the-real-functions"
    (fn [s]
      (doseq [id [:+ :- :quot :bit-shift-left :int-cast :get-vec :contains-set-1N :saturating-sub]]
        (let [r (st/run-case (case-of id) 1 s {:random 40})]
          (testing (name id)
            (is (nil? (:error r)))
            (is (zero? (:defects r)))
            (is (empty? (:long-mismatch r)))))))))

(deftest a-wrong-primitive-model-is-found
  (ts/with-solver "a-wrong-primitive-model-is-found"
    (fn [s]
      (testing "positive control: the primitive minus model misses the boxed minus throw at Long/MIN_VALUE"
        (let [r (binding [sym/*primitive-minus* true] (st/run-case (case-of :-) 1 s {:random 0}))]
          (is (zero? (:defects r)))
          (is (seq (:long-mismatch r)))
          (is (every? #(= Long/MIN_VALUE (second (:in %))) (:long-mismatch r))))))))

(deftest a-run-compares-with-a-recorded-run
  (let [rec [{:id :a :defects 0 :long-mismatch [] :unsupported [] :inputs 3}]
        fresh [{:id :a :defects 1 :long-mismatch [] :unsupported [] :inputs 3}]]
    (is (= [] (st/compare-runs rec rec)))
    (is (= [:a] (map :id (st/compare-runs rec fresh))))))
