;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.smt-test
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is]]
            [pruvo.smt :as smt]))

(deftest sorts-map-to-smt-lib
  (is (= "Bool" (smt/sort-name :bool)))
  (is (= "(_ BitVec 64)" (smt/sort-name :bv))))

(deftest declarations-are-distinct
  (is (= ["(declare-const x (_ BitVec 64))" "(declare-const b Bool)"]
         (smt/declarations [["x" :bv] ["b" :bool] ["x" :bv]]))))

(deftest a-script-checks-each-goal-in-its-own-scope
  (let [s (smt/script [["x" :bv]]
                      [{:name :gap-0 :assert ["(bvslt x #x0000000000000000)"]}
                       {:name :prop-1 :assert ["a" "b"]}]
                      ["x"])
        lines (str/split-lines s)]
    (is (= "(set-option :produce-models true)" (first lines)))
    (is (= "(exit)" (last lines)))
    (is (= 2 (count (filter #{"(push 1)"} lines))))
    (is (= 2 (count (filter #{"(pop 1)"} lines))))
    (is (some #{"(echo \"goal gap-0\")"} lines))
    (is (some #{"(assert a)"} lines))
    (is (= 2 (count (filter #{"(get-value (x))"} lines))))))

(deftest a-script-without-vars-asks-for-no-values
  (is (not (str/includes? (smt/script [] [{:name :g :assert []}] []) "get-value"))))

(deftest bit-vector-values-are-signed-longs
  (is (= 5 (smt/bv-value "x" "0000000000000005")))
  (is (= -1 (smt/bv-value "x" "ffffffffffffffff")))
  (is (= Long/MIN_VALUE (smt/bv-value "x" "8000000000000000")))
  (is (= 5 (smt/bv-value "b" "101"))))

(deftest output-is-read-goal-by-goal
  (let [out (str "goal gap-0\nsat\n((x #xfffffffffffffffe) (y #b11))\n"
                 "\"goal prop-1\"\nunsat\n"
                 "goal unx-2\nunknown\n"
                 "goal gap-3\n")
        g (smt/parse-output out)]
    (is (= {:status "sat" :model {"x" -2 "y" 3}} (:gap-0 g)))
    (is (= {:status "unsat" :model {}} (:prop-1 g)))
    (is (= "unknown" (:status (:unx-2 g))))
    (is (nil? (:status (:gap-3 g))) "a goal the solver did not answer has no status")))

(deftest empty-output-holds-no-goal
  (is (= {} (smt/parse-output "")))
  (is (= {} (smt/parse-output nil))))

(deftest a-range-term-bounds-a-bit-vector
  (is (= "(and (bvsge x #xffffffffffff8000) (bvsle x #x0000000000007fff))"
         (smt/range-term "x" Short/MIN_VALUE Short/MAX_VALUE))))

(deftest model-values-read-every-simple-symbol
  (is (= {"max-ms" 5 "AT" 7}
         (smt/model-values "((max-ms #x0000000000000005) (AT #x0000000000000007))")))
  (is (= {"n?" 1 "x.y" 2 "a+b" 3}
         (smt/model-values "((n? #x0000000000000001) (x.y #b10) (a+b #x0000000000000003))")))
  (is (= {"max-ms" 4}
         (:model (:g (smt/parse-output "goal g\nsat\n((max-ms #b0100))\n"))))))
