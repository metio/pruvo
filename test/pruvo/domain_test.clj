;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.domain-test
  (:require [babashka.fs :as fs]
            [clojure.test :refer [deftest is]]
            [pruvo.domain :as d]))

(def ^:private fixture "test/pruvo/fixture/numeric.clj")

(deftest constants-are-mined-from-source
  (let [c (d/mined-constants fixture)]
    (is (contains? c 1000000))
    (is (contains? c -1000000))
    (is (contains? c Long/MAX_VALUE) "a static field counts")
    (is (contains? c 2))))

(deftest text-mining-is-the-fallback-for-unreadable-files
  (fs/with-temp-dir [dir {}]
    (let [f (str (fs/path dir "x.clj"))]
      (spit f "(ns x (:require [y :as y])) (def a ::y/k) (def n 4096) (def m Integer/MAX_VALUE)")
      (is (thrown? Exception (d/mined-constants f)))
      (is (= #{4096 (long Integer/MAX_VALUE)} (d/mined-text f)))
      (is (some #{4097} (d/ints-for f))))))

(deftest around-keeps-the-long-range
  (is (= #{-1 0 1 2 3} (set (d/around [0 2]))))
  (is (= #{(dec Long/MAX_VALUE) Long/MAX_VALUE} (set (d/around [Long/MAX_VALUE])))))

(deftest the-integer-domain-starts-small-and-holds-the-boundaries
  (let [xs (d/ints-for fixture)]
    (is (= [-1 0 1 2 3] (take 5 xs)))
    (is (some #{Long/MIN_VALUE} xs))
    (is (some #{999999} xs))
    (is (= (count xs) (count (distinct xs))))))

(deftest strings-are-exhaustive-and-shortest-first
  (is (= ["" "x" "y" "xx" "xy" "yx" "yy"] (d/strings ["x" "y"] 2))))

(deftest padding-reaches-each-length
  (is (= ["xxab" "xxxxab"] (d/padded ["ab"] [1 4 6] "x"))))
