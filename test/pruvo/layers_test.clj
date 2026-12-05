;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.layers-test
  (:require [babashka.fs :as fs]
            [clojure.test :refer [deftest is]]
            [pruvo.layers :as l]))

(deftest a-sweep-row-is-violated-by-an-outcome-outside-the-claim
  (is (= {:layer :A :root "r" :key ["n/f" 2] :verdict :violated :classes [:exception] :tried 9 :ms 1}
         (l/a-row "r" {:ns 'n :fn 'f :arity 2 :counts {:returned 3 :typed 5 :exception 1} :tried 9 :ms 1})))
  (is (= :clean (:verdict (l/a-row "r" {:fn 'f :arity 1 :counts {:returned 3}}))))
  (is (= :error (:verdict (l/a-row "r" {:fn 'f :arity 1 :harness-error "x"})))))

(deftest a-checker-row-follows-the-result
  (is (= :clean (:verdict (l/b-row "r" :m [:k] {:result :ok :k 1}))))
  (is (= :violated (:verdict (l/b-row "r" :m [:k] {:result :violation}))))
  (is (= :bounded (:verdict (l/b-row "r" :m [:k] {:result :bounded}))))
  (is (= [:m {:k 1}] (:key (l/b-row "r" :m [:k] {:result :ok :k 1 :other 2})))))

(deftest rows-are-read-from-vectors-or-lines
  (fs/with-temp-dir [dir {}]
    (let [a (str (fs/path dir "a.edn")) b (str (fs/path dir "b.log"))]
      (spit a "[{:fn f :arity 1 :counts {:returned 1}}]")
      (spit b "noise\n{:result :ok :bound 3}\n{broken\n")
      (is (= 1 (count (l/read-rows a))))
      (is (= [{:result :ok :bound 3}] (l/read-rows b)))
      (is (nil? (l/read-rows (str (fs/path dir "none")))))
      (is (= [:A :B] (map :layer (l/rows-for "r" {:sweep a :lru b} {:lru [:bound]})))))))

(deftest comparison-finds-changed-verdicts
  (let [rec [{:layer :A :root "r" :key ["f" 1] :verdict :clean}
             {:layer :B :root "r" :key [:m {}] :verdict :clean}]
        fresh [{:layer :A :root "r" :key ["f" 1] :verdict :violated :classes [:exception]}]
        rep (l/compare-rows rec fresh)]
    (is (= 1 (:recorded-matched rep)))
    (is (= [{:key [:A "r" ["f" 1]] :recorded :clean :fresh :violated :recorded-classes nil :fresh-classes [:exception]}]
           (:diffs rep)))))
