;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.target-test
  (:require [babashka.fs :as fs]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [pruvo.fixture.numeric :as fx]
            [pruvo.symbolic :as sym]
            [pruvo.target :as t]
            [pruvo.test-solver :as ts]
            [pruvo.verdict :as vd]))

(defn- clamp-sub
  "The SMT term of a - n computed without wrapping and held within
   Long/MIN_VALUE and Long/MAX_VALUE."
  [a n]
  (let [d (sym/app "bvsub" (sym/app "(_ sign_extend 1)" a) (sym/app "(_ sign_extend 1)" n))
        ext #(sym/app "(_ sign_extend 1)" (sym/lit %))]
    (sym/app "ite" (sym/app "bvsgt" d (ext Long/MAX_VALUE)) (sym/lit Long/MAX_VALUE)
             (sym/app "ite" (sym/app "bvslt" d (ext Long/MIN_VALUE)) (sym/lit Long/MIN_VALUE)
                      (sym/app "(_ extract 63 0)" d)))))

(def own "pruvo.fixture.numeric")

(def add
  {:name "add" :own-ns own :vars ["A" "B"]
   :build (fn [S] {:f #'fx/add :args [(S "A") (S "B")]})
   :replay (fn [m] (fx/add (m "A") (m "B")))})

(def add-bounded
  {:name "add-bounded" :own-ns own :vars ["A" "B"]
   :build (fn [S] {:f #'fx/add-bounded :args [(S "A") (S "B")]})
   :replay (fn [m] (fx/add-bounded (m "A") (m "B")))})

(defn- saturating
  [nm f]
  {:name nm :own-ns own :vars ["A" "B"]
   :build (fn [S] {:f f :args [(S "A") (S "B")]})
   :prop (fn [r] (when (or (sym/sym? r) (int? r)) (sym/app "not" (sym/app "=" (:t (sym/->bv r)) (clamp-sub "A" "B")))))
   :replay (fn [m] (@f (m "A") (m "B")))})

(def pick
  {:name "pick" :own-ns own :vars ["I"]
   :build (fn [S] {:f #'fx/pick :args [(S "I")]})
   :replay (fn [m] (fx/pick (m "I")))})

(def pick-long (assoc pick :name "pick-long" :build (fn [S] {:f #'fx/pick-long :args [(S "I")]})
                      :replay (fn [m] (fx/pick-long (m "I")))))

(def sum-below
  {:name "sum-below" :own-ns own :vars ["N"] :unroll 2
   :build (fn [S] {:f #'fx/sum-below :args [(S "N")] :pre ["(bvsge N #x0000000000000000)" "(bvsle N #x0000000000000064)"]})})

(deftest the-refusal-classifier-allows-own-typed-refusals-only
  (let [c (t/refusal-classifier own)]
    (is (nil? (c {:val 1})))
    (is (nil? (c {:out {:kind :throw :data {:type ::fx/out-of-range}}})))
    (is (= :foreign-refusal (c {:out {:kind :throw :data {:type :other/x}}})))
    (is (= :untyped-ex-info (c {:out {:kind :throw :data {}}})))
    (is (= :untyped-throw (c {:out {:kind :throw :class "java.lang.IllegalArgumentException"}})))
    (is (= :overflow (c {:out {:kind :overflow}})))
    (is (= :divide-by-zero (c {:out {:kind :divide-by-zero}})))
    (is (= :unexplored (c {:out {:kind :unsupported}})))
    (is (= :unexplored (c {:out {:kind :unroll-bound}})))))

(deftest the-strict-classifier-calls-every-other-outcome-a-gap
  (let [c (t/strict-classifier own)]
    (is (nil? (c {:out {:kind :throw :data {:type ::fx/out-of-range}}})))
    (is (= :gap (c {:out {:kind :overflow}})))
    (is (= :gap (c {:out {:kind :throw :class "java.lang.IllegalArgumentException"}})))
    (is (= :unexplored (c {:out {:kind :unsupported}})))))

(deftest goals-come-from-outcomes-properties-and-extras
  (let [paths [{:pc ["p0"] :out {:kind :overflow}}
               {:pc ["p1"] :val 3}
               {:pc ["p2"] :out {:kind :unsupported}}]
        goals (t/goals-for {:own-ns own :prop (fn [v] (when (= 3 v) "bad"))
                            :extra-goals (fn [ps] [{:name :extra-0 :class :alias :assert (:pc (first ps))}])
                            :reach true}
                           paths)]
    (is (= [:gap-0 :unx-2 :prop-1 :extra-0 :reach-1] (map :name goals)))
    (is (= ["p1" "bad"] (:assert (nth goals 2))))
    (is (= [:overflow :unexplored :property :alias :reach] (map :class goals)))))

(deftest a-check-without-a-solver-builds-the-goals
  (let [r (t/check add {:src "test" :label "fixture"})]
    (is (= 1 (:goals r)))
    (is (= [{:target "add" :goal :gap-0 :class :overflow :status nil
             :out {:kind :overflow :op "bvadd"}}]
           (:rows r)))
    (is (= :unknown (vd/verdict r)))))

(deftest a-box-assignment-adds-ranges-and-boxes
  (let [r (t/check pick {:src "test" :boxes {"I" :short}})]
    (is (= ["I"] (:boxed r)))
    (is (= [:short] (:boxes r)))
    (is (some #(= :untyped-throw (:class %)) (:rows r)))))

(deftest check-all-turns-a-throw-into-an-error-row
  (let [broken {:name "broken" :vars [] :build (fn [_] {:f nil :args []})}
        [r] (t/check-all [broken] {:src "test" :label "x"})]
    (is (re-find #"no function to run" (:error r)))
    (is (= :error (vd/verdict r)))))

(deftest only-selects-targets-by-name
  (is (= ["add-bounded"] (map :target (t/check-all [add add-bounded] {:src "test" :only ["bounded"]})))))

(deftest box-assignments-enumerate-each-var
  (let [rs (t/check-box-assignments [pick] {:src "test" :kinds [:long :short :byte]})]
    (is (= [[:long] [:short] [:byte]] (map :boxes rs)))))

(deftest the-smt-script-can-be-kept
  (fs/with-temp-dir [dir {}]
    (t/check add {:src "test" :label "fx" :smt-dir (str dir)})
    (is (= ["fx-add-.smt2"] (map #(str (fs/file-name %)) (fs/list-dir dir))))))

;; ---------------------------------------------------------------- solver-backed

(deftest an-overflowing-addition-is-violated-and-replays
  (ts/with-solver "an-overflowing-addition-is-violated-and-replays"
    (fn [s]
      (let [r (t/check add {:src "test" :solver s})
            row (first (:rows r))]
        (is (= :violated (vd/verdict r)))
        (is (= "sat" (:status row)))
        (is (= "java.lang.ArithmeticException" (get-in row [:real :throwable])) "the model replays as an overflow")))))

(deftest a-bounded-addition-is-clean
  (ts/with-solver "a-bounded-addition-is-clean"
    (fn [s]
      (is (= :clean (vd/verdict (t/check add-bounded {:src "test" :solver s})))))))

(deftest the-saturating-subtraction-mutant-is-found
  (ts/with-solver "the-saturating-subtraction-mutant-is-found"
    (fn [s]
      (let [good (t/check (saturating "sat-sub" #'fx/saturating-sub) {:src "test" :solver s})
            bad (t/check (saturating "sat-sub-mutant" #'fx/saturating-sub-mutant) {:src "test" :solver s :split true})]
        (is (= :clean (vd/verdict good)))
        (is (= :violated (vd/verdict bad)) "positive control: the mutant breaks the property")
        (let [row (first (filter #(= "sat" (:status %)) (:rows bad)))
              {:strs [A B]} (:model row)]
          (is (not= (fx/saturating-sub A B) (fx/saturating-sub-mutant A B)) "the model tells the mutant from the correct function"))))))

(deftest a-short-index-breaks-a-vector-lookup
  (ts/with-solver "a-short-index-breaks-a-vector-lookup"
    (fn [s]
      (let [rs (t/check-box-assignments [pick pick-long] {:src "test" :solver s :kinds [:long :integer :short :byte :bigint]})
            v (into {} (map (juxt (juxt :target :boxes) vd/verdict)) rs)]
        (is (= :clean (v ["pick" [:long]])))
        (is (= :clean (v ["pick" [:integer]])))
        (is (= :violated (v ["pick" [:short]])) "positive control: a Short index throws")
        (is (= :violated (v ["pick" [:byte]])))
        (is (= :no-goals (v ["pick" [:bigint]])) "a BigInt is refused by int? with the own refusal")
        (is (every? #(= :clean (v ["pick-long" [%]])) [:long :integer :short :byte]))
        (is (= :no-goals (v ["pick-long" [:bigint]])))
        (let [row (first (filter #(= "sat" (:status %)) (:rows (first (filter #(= ["pick" [:short]] ((juxt :target :boxes) %)) rs)))))]
          (is (= "java.lang.IllegalArgumentException" (get-in row [:real :throwable]))))))))

(deftest an-unrolled-loop-leaves-an-unexplored-region
  (ts/with-solver "an-unrolled-loop-leaves-an-unexplored-region"
    (fn [s]
      (testing "N from 0 to 100 with two unrollings reaches the bound"
        (is (= :partial (vd/verdict (t/check sum-below {:src "test" :solver s}))))))))

(deftest real-outcome-bounds-an-endless-lazy-result
  (let [f (future (t/real-outcome #(iterate inc 0)))
        r (deref f 5000 ::hung)]
    (when (= ::hung r) (future-cancel f))
    (is (not= ::hung r))
    (is (string? (:value r)))
    (is (str/starts-with? (str (:value r)) "(0 1 2"))))
