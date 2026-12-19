;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.registry-test
  (:require [babashka.fs :as fs]
            [clojure.test :refer [deftest is testing]]
            [pruvo.registry :as reg]))

(def ^:private sample
  {:roots {"main" "src-main" "abs" "/abs/src"}
   :suites {:num {:run 'my.verify/run-suite :paths ["dev"]}}
   :recall [{:suite :num :root "main" :box :long :recorded "rows/main.edn"}]
   :check [{:suite :num :box :long}]
   :main-root "main"})

(deftest relative-paths-are-read-against-the-registry-directory
  (let [r (reg/resolve-paths sample "/work/verify")]
    (is (= "/work/verify/src-main" (get-in r [:roots "main"])))
    (is (= "/abs/src" (get-in r [:roots "abs"])))
    (is (= ["/work/verify/dev"] (get-in r [:suites :num :paths])))
    (is (= "/work/verify/rows/main.edn" (get-in r [:recall 0 :recorded])))
    (is (= "/work/verify/out" (:out-dir r)))
    (is (= "/work/verify" (:dir r)))))

(deftest a-sound-registry-has-no-problems
  (is (empty? (reg/problems sample))))

(deftest problems-name-every-broken-reference
  (let [ps (reg/problems (-> sample
                             (assoc-in [:suites :bad] {:run 'unqualified})
                             (update :recall conj {:suite :nope :root "gone"})
                             (update :check conj {:suite :nope})
                             (assoc :main-root "gone" :runtime :node)))]
    (is (= 7 (count ps)))
    (is (some #(re-find #"suite :bad names no qualified :run" %) ps))
    (is (some #(re-find #"unknown root \"gone\"" %) ps))
    (is (some #(re-find #"recall entry 1 names unknown suite :nope" %) ps))
    (is (some #(re-find #"names no :recorded file" %) ps))
    (is (some #(re-find #"check entry 1" %) ps))
    (is (some #(re-find #":main-root" %) ps))
    (is (some #(re-find #":runtime :node" %) ps))))

(deftest read-registry-resolves-against-the-file
  (fs/with-temp-dir [dir {}]
    (let [f (fs/path dir "registry.edn")]
      (fs/create-dirs (fs/path dir "src-main"))
      (spit (str f) (pr-str sample))
      (let [r (reg/read-registry (str f))]
        (is (= (str (fs/path dir "src-main")) (get-in r [:roots "main"])))
        (is (= (sort ["/abs/src" (str (fs/path dir "rows/main.edn"))]) (sort (reg/missing-paths r))))))))

(deftest a-registry-must-be-a-map
  (fs/with-temp-dir [dir {}]
    (let [f (str (fs/path dir "r.edn"))]
      (spit f "[1 2]")
      (is (= ::reg/not-a-map (:type (ex-data (try (reg/read-registry f) (catch clojure.lang.ExceptionInfo e e)))))))))

(deftest run-ids-name-what-an-entry-selects
  (is (= "main-num-long" (reg/run-id {:root "main" :suite :num :box :long})))
  (is (= "main-num-long+short" (reg/run-id {:root "main" :suite :num :boxes [:long :short]})))
  (is (= "m-num-only-a+b" (reg/run-id {:root "m" :suite :num :only ["a" "b"]}))))

(deftest the-recorded-entry-matches-suite-and-selection
  (is (= (first (:recall sample)) (reg/recorded-entry sample "main" {:suite :num :box :long :root "x"})))
  (is (nil? (reg/recorded-entry sample "main" {:suite :num :box :short})))
  (is (nil? (reg/recorded-entry sample "other" {:suite :num :box :long}))))

(deftest run-ids-tell-apart-entries-whose-only-lists-differ
  (is (not= (reg/run-id {:root "main" :suite :n :box :long :only ["a"]})
            (reg/run-id {:root "main" :suite :n :box :long :only ["b"]})))
  (testing "problems refuse two recall entries with the same run id"
    (is (some #(re-find #"same run id" %)
              (reg/problems {:roots {"m" "/m"} :suites {:s {:run 'a/b}}
                             :recall [{:root "m" :suite :s :recorded "x"} {:root "m" :suite :s :recorded "y"}]})))))
