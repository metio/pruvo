;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.verdict-test
  (:require [clojure.test :refer [deftest is]]
            [pruvo.verdict :as vd]))

(defn- t [& rows] {:target "t" :rows (vec rows)})

(deftest verdicts-follow-the-goal-answers
  (is (= :error (vd/verdict {:error "boom"})))
  (is (= :violated (vd/verdict (t {:class :overflow :status "sat"} {:class :property :status "unsat"}))))
  (is (= :unknown (vd/verdict (t {:class :gap :status "unknown"}))))
  (is (= :unknown (vd/verdict (t {:class :gap :status nil}))) "an unanswered goal is unknown")
  (is (= :partial (vd/verdict (t {:class :gap :status "unsat"} {:class :unexplored :status "sat"}))))
  (is (= :unknown (vd/verdict (t {:class :unexplored :status "unknown"}))))
  (is (= :clean (vd/verdict (t {:class :property :status "unsat"} {:class :unexplored :status "unsat"}))))
  (is (= :no-goals (vd/verdict (t))))
  (is (= :no-goals (vd/verdict (t {:class :reach :status "sat"}))) "reach goals do not count"))

(deftest goals-of-custom-classes-judge-the-verdict
  (is (= :violated (vd/verdict (t {:class :bad-state :status "sat"})))
      "a class from a target's :classify or :extra-goals breaks the claim when sat")
  (is (= :unknown (vd/verdict (t {:class :bad-state :status "unknown"}))))
  (is (= :clean (vd/verdict (t {:class :bad-state :status "unsat"})))))

(deftest box-keys-collapse-all-long-assignments
  (is (= [:long] (vd/box-key {})))
  (is (= [:long] (vd/box-key {:boxes [:long :long]})))
  (is (= [:long :short] (vd/box-key {:boxes [:long :short]})))
  (is (= [:byte] (vd/box-key {:box :byte}))))

(deftest a-summary-names-the-sat-goals
  (let [s (vd/summarize :s "r" {:target "t" :solver-ms 5
                                :rows [{:class :overflow :goal :gap-1 :status "sat"}
                                       {:class :reach :goal :reach-0 :status "sat"}
                                       {:class :property :goal :prop-2 :status "unsat"}]})]
    (is (= {:suite :s :root "r" :target "t" :box [:long] :verdict :violated
            :sat ["overflow gap-1"] :goals 2 :solver-ms 5 :error nil}
           s))))

(deftest comparison-reports-changed-verdicts-only
  (let [a {:suite :s :root "r" :target "t1" :box [:long] :verdict :clean}
        b (assoc a :verdict :violated :sat ["gap gap-0"])
        c {:suite :s :root "r" :target "t2" :box [:long] :verdict :clean}]
    (is (= [{:key [:s "r" "t1" [:long]] :recorded :clean :fresh :violated :recorded-sat nil :fresh-sat ["gap gap-0"]}]
           (vd/compare-rows [a c] [b])))
    (is (= [] (vd/compare-rows [a] [a])))
    (is (= {:both 1 :only-recorded 1 :only-fresh 0} (vd/coverage-of [a c] [b])))))
