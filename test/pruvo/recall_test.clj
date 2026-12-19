;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.recall-test
  (:require [babashka.fs :as fs]
            [clojure.edn :as edn]
            [clojure.pprint :as pp]
            [clojure.test :refer [deftest is testing]]
            [pruvo.cli :as cli]
            [pruvo.fixture.suite :as suite]
            [pruvo.recall :as recall]
            [pruvo.registry :as reg]))

(deftest child-commands-run-pruvo-run
  (is (= ["bb" "-cp" "cp" "-m" "pruvo.run" "{:a 1}" "out.edn"] (recall/child-command :bb "cp" {:a 1} "out.edn")))
  (is (= ["java" "-cp" "cp" "clojure.main" "-m" "pruvo.run" "{:a 1}" "out.edn"] (recall/child-command :jvm "cp" {:a 1} "out.edn"))))

(deftest the-spec-carries-the-suite-and-the-root
  (let [r {:suites {:s {:run 'my/run :options {:split true}}} :solver :z3}
        spec (recall/spec-of r {:suite :s :root "main" :box :long :recorded "x"} "/src" "/out")]
    (is (= {:suite :s :root "main" :box :long :run 'my/run :label "main" :src "/src" :solver :z3 :out-dir "/out" :split true}
           spec))))

(deftest the-child-classpath-adds-suite-paths-and-root
  (is (= "own:/dev:/src" (recall/classpath-of {:suites {:s {:paths ["/dev"]}}} {:suite :s} "/src" {:classpath "own"}))))

(deftest a-report-counts-changes-and-failed-runs
  (let [rep (recall/report :recall [{:suite :s :root "r"}] [{:id "r-s" :exit 3 :wall-ms 5}] [] :z3)]
    (is (= 1 (:failed-runs rep)))
    (is (= [] (:diffs rep)))
    (is (= {:both 0 :only-recorded 0 :only-fresh 0} (:coverage rep)))))

(deftest rows-of-a-missing-file-are-nil
  (is (nil? (recall/rows-of :s "r" "/nonexistent/rows.edn"))))

(defn- write-edn
  [path v]
  (spit (str path) (with-out-str (pp/pprint v))))

(defn- fixture-registry
  "A registry in dir over the test sources, with recorded rows from an
   in-process run of the fixture suite."
  [dir]
  (let [rows (suite/run-suite {:src "test" :solver :none :label "fixture"})]
    (write-edn (fs/path dir "recorded.edn") rows)
    (write-edn (fs/path dir "registry.edn")
               {:roots {"fixture" (str (fs/absolutize "test"))}
                :suites {:fx {:run 'pruvo.fixture.suite/run-suite}}
                :recall [{:suite :fx :root "fixture" :recorded "recorded.edn"}]
                :check [{:suite :fx}]
                :main-root "fixture"
                :solver :none})
    (reg/read-registry (str (fs/path dir "registry.edn")))))

(deftest recall-reruns-a-suite-in-a-child-and-compares
  (if-not (fs/which "bb")
    (do (println "SKIPPED recall-reruns-a-suite-in-a-child-and-compares: no bb on the PATH")
        (is (nil? (fs/which "bb"))))
    (fs/with-temp-dir [dir {}]
      (let [r (fixture-registry dir)
            rep (recall/recall! r nil {:timeout-s 300})]
        (is (empty? (reg/problems r)))
        (is (zero? (:failed-runs rep)) (pr-str (:runs rep)))
        (is (= {:both 3 :only-recorded 0 :only-fresh 0} (:coverage rep)))
        (is (= [] (:diffs rep)))
        (testing "a recorded verdict that differs shows as a change"
          (let [tampered (mapv #(update % :rows (fn [rows] (mapv (fn [row] (assoc row :status "unsat")) rows)))
                               (edn/read-string (slurp (str (fs/path dir "recorded.edn")))))]
            (write-edn (fs/path dir "recorded.edn") tampered)
            (let [rep (recall/rescore r (assoc rep :runs (:runs rep)))]
              (is (= 3 (count (:diffs rep))) "add, add-bounded and pick were clean in the tampered rows")
              (is (every? #(= :clean (:recorded %)) (:diffs rep))))))
        (testing "check relabels the main root's rows for a new root"
          (let [rep (recall/check! r "candidate" (str (fs/absolutize "test")) {:timeout-s 300})]
            (is (= #{"candidate"} (set (map :root (:fresh rep)))))
            (is (= 3 (count (:diffs rep))) "compared with the tampered rows of the main root")))
        (testing "the report is written under the out dir"
          (let [f (recall/write-report! r rep)]
            (is (fs/exists? f))
            (is (= :recall (:kind (edn/read-string (slurp f)))))))))))

(deftest a-child-that-fails-reports-its-exit
  (if-not (fs/which "bb")
    (do (println "SKIPPED a-child-that-fails-reports-its-exit: no bb on the PATH")
        (is (nil? (fs/which "bb"))))
    (fs/with-temp-dir [dir {}]
      (let [r (-> (fixture-registry dir)
                  (assoc-in [:suites :fx :run] 'pruvo.fixture.suite/no-such-fn))
            run (recall/run-entry! r (first (:recall r)) {:timeout-s 300})]
        (is (not= 0 (:exit run)))
        (is (re-find #"no-such-fn" (:err run)))))))

(deftest check-fails-an-entry-without-recorded-rows
  (fs/with-temp-dir [dir {}]
    (let [rows (suite/run-suite {:src "test" :solver :none :label "fixture"})
          fresh (fs/path dir "fresh.edn")
          _ (write-edn fresh (mapv #(update % :rows (fn [rs] (mapv (fn [row] (assoc row :status "sat")) rs))) rows))
          r {:roots {"main" (str dir)}
             :suites {:fx {:run 'pruvo.fixture.suite/run-suite}}
             :recall [{:suite :fx :root "main" :box :long :recorded (str fresh)}]
             :check [{:suite :fx :box :short}]
             :main-root "main"
             :out-dir (str dir)}
          stub (fn [_ e _] {:id (reg/run-id e) :exit 0 :wall-ms 1 :out (str fresh)})]
      (with-redefs [recall/run-entry! stub]
        (let [rep (recall/check! r "pr" "src" {})]
          (is (seq (:fresh rep)))
          (is (= [] (:diffs rep)))
          (is (= ["pr-fx-short"] (:uncompared rep)))
          (is (= 1 (binding [*out* (java.io.StringWriter.)] (#'cli/print-report "report.edn" rep))))))
      (testing "without a :main-root no entry is compared"
        (with-redefs [recall/run-entry! stub]
          (let [rep (recall/check! (-> r (dissoc :main-root) (assoc :check [{:suite :fx :box :long}])) "pr" "src" {})]
            (is (= ["pr-fx-long"] (:uncompared rep)))
            (is (= 1 (binding [*out* (java.io.StringWriter.)] (#'cli/print-report "report.edn" rep))))))))))

(deftest a-failed-run-reports-no-rows-of-an-earlier-run
  (if-not (fs/which "bb")
    (do (println "SKIPPED a-failed-run-reports-no-rows-of-an-earlier-run: no bb on the PATH")
        (is (nil? (fs/which "bb"))))
    (fs/with-temp-dir [dir {}]
      (let [r (fixture-registry dir)
            ok (recall/recall! r nil {:timeout-s 300})
            broken (assoc-in r [:suites :fx :run] 'pruvo.fixture.suite/no-such-fn)
            rep (recall/recall! broken nil {:timeout-s 300})]
        (is (= 3 (count (:fresh ok))))
        (is (= 1 (:failed-runs rep)))
        (is (= [] (:fresh rep)) "the earlier run's rows are not this run's")
        (testing "rescoring the earlier report reads that report's run"
          (is (= 3 (count (:fresh (recall/rescore r ok))))))))))

(deftest recall-reports-rows-of-entries-differing-only-in-their-only-list
  (if-not (fs/which "bb")
    (do (println "SKIPPED recall-reports-rows-of-entries-differing-only-in-their-only-list: no bb on the PATH")
        (is (nil? (fs/which "bb"))))
    (fs/with-temp-dir [dir {}]
      (let [r (fixture-registry dir)
            e (first (:recall r))
            r (assoc r :recall [(assoc e :only ["bounded"]) (assoc e :only ["pick"])])
            rep (recall/recall! r nil {:timeout-s 300})]
        (is (= ["add-bounded" "pick"] (sort (map :target (:fresh rep)))) (pr-str (:fresh rep)))))))
