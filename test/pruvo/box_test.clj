;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.box-test
  (:require [clojure.test :refer [deftest is]]
            [pruvo.box :as box]
            [pruvo.symbolic :as sym]))

(deftest rebox-gives-each-class
  (is (= [Long Integer Short Byte clojure.lang.BigInt]
         (map #(class (box/rebox % 7)) box/kinds))))

(deftest range-terms-exist-for-narrow-boxes-only
  (is (nil? (box/range-term "x" :long)))
  (is (nil? (box/range-term "x" :bigint)))
  (is (= "(and (bvsge x #xffffffffffffff80) (bvsle x #x000000000000007f))" (box/range-term "x" :byte))))

(deftest box-args-boxes-top-level-syms-and-map-values
  (let [[args names] (box/box-args :short [(sym/bv "A") {:k (sym/bv "B") :n 1} [(sym/bv "C")] 5])]
    (is (= :short (:box (first args))))
    (is (= :short (:box (get-in args [1 :k]))))
    (is (nil? (:box (first (nth args 2)))) "a Sym inside a vector keeps the Long box")
    (is (= {"A" :short "B" :short} names))))

(deftest box-args-leaves-longs-alone
  (let [[args names] (box/box-args :long [(sym/bv "A") {:k (sym/bv "B")}])]
    (is (nil? (:box (first args))))
    (is (= {} names))))

(deftest box-args-keeps-symbolic-records-unboxed
  (let [rec (with-meta {:n (sym/bv "N")} {::sym/record ['my.ns "R"]})
        [args names] (box/box-args :integer [rec])]
    (is (nil? (:box (:n (first args)))))
    (is (= {} names))))

(deftest pre-terms-follow-the-boxed-names
  (is (= [(box/range-term "A" :short)] (box/pre-terms {"A" :short "B" :bigint}))))

(deftest a-model-replays-in-the-boxes
  (let [m (box/rebox-model {"A" :short} {"A" 3 "B" 4})]
    (is (instance? Short (m "A")))
    (is (instance? Long (m "B")))))

(deftest assignments-cover-every-combination
  (is (= 25 (count (box/assignments ["P" "Q"]))))
  (is (= [{"P" :long} {"P" :short}] (box/assignments ["P"] [:long :short])))
  (is (= [{}] (box/assignments []))))
