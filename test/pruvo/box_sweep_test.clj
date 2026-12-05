;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.box-sweep-test
  (:require [clojure.test :refer [deftest is]]
            [pruvo.box-sweep :as bs]
            [pruvo.fixture.numeric :as fx]))

(deftest rebox-keeps-only-what-fits
  (is (instance? Short (bs/rebox :short 5)))
  (is (nil? (bs/rebox :byte 300)))
  (is (= 300N (bs/rebox :bigint 300)))
  (is (nil? (bs/rebox :short "x"))))

(deftest vary-replaces-longs-at-the-top-and-one-level-down
  (is (instance? Integer (bs/vary :integer 1)))
  (is (instance? Short (:k (bs/vary :short {:k 1}))))
  (is (instance? Byte (first (bs/vary :byte [1 "x"]))))
  (is (nil? (bs/vary :short "x")))
  (is (nil? (bs/vary :short [[1]])) "a nested Long stays"))

(deftest vary-args-answers-nil-without-a-change
  (is (nil? (bs/vary-args :short ["a" :b])))
  (is (instance? Short (second (bs/vary-args :short ["a" 2])))))

(deftest norm-compares-integers-across-boxes
  (is (= (bs/norm 1) (bs/norm (short 1))))
  (is (= (bs/norm [1 {:a 2}]) (bs/norm [(byte 1) {:a (int 2)}]))))

(deftest a-box-sweep-finds-the-short-index
  (let [r (bs/sweep-fn {:ns 'pruvo.fixture.numeric :fn 'pick :arity 1 :doms [[0 1 2 5]]}
                       #{::fx/bad-index} #{::fx/bad-index})
        kinds (set (map :kind (:diffs r)))]
    (is (= #{:short :byte :bigint} kinds) "positive control: Short and Byte indices throw; Integer does not differ")
    (is (every? #(= "java.lang.IllegalArgumentException" (:exception %)) (filter #(#{:short :byte} (:kind %)) (:diffs r))))
    (is (every? #(= :typed (:box-class %)) (filter #(= :bigint (:kind %)) (:diffs r))) "int? refuses a BigInt with the own refusal")
    (is (pos? (get-in r [:counts :same]))))
  (let [r (bs/sweep-fn {:ns 'pruvo.fixture.numeric :fn 'pick-long :arity 1 :doms [[0 1 2 5]]}
                       #{::fx/bad-index} #{::fx/bad-index})]
    (is (= #{:bigint} (set (map :kind (:diffs r)))) "the long cast accepts every box int? admits")))

(deftest tuples-without-a-long-are-counted-apart
  (let [r (bs/sweep-fn {:ns 'pruvo.fixture.numeric :fn 'pick :arity 1 :doms [["x"]]} #{} #{})]
    (is (= {:no-long 1} (:counts r)))))
