;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.cli-test
  (:require [babashka.fs :as fs]
            [clojure.string :as str]
            [clojure.test :refer [deftest is]]
            [pruvo.cli :as cli]))

(defn- run
  [& args]
  (let [out (java.io.StringWriter.)
        code (binding [*out* out] (cli/run args))]
    [code (str out)]))

(deftest no-command-prints-the-usage
  (let [[code out] (run)]
    (is (= 2 code))
    (is (str/starts-with? out "usage: pruvo recall"))))

(deftest an-unknown-command-prints-the-usage
  (is (= 2 (first (run "frobnicate")))))

(deftest a-command-with-the-wrong-arguments-prints-the-usage
  (is (= 2 (first (run "check" "registry.edn"))))
  (is (= 2 (first (run "compare"))))
  (is (= 2 (first (run "validate"))))
  (is (= 2 (first (run "recall")))))

(deftest validate-reports-problems-and-missing-paths
  (fs/with-temp-dir [dir {}]
    (let [f (str (fs/path dir "registry.edn"))]
      (spit f (pr-str {:roots {"r" "nowhere"} :suites {:s {:run 'a/b}}
                       :recall [{:suite :s :root "r" :recorded "rows.edn"} {:suite :t :root "r" :recorded "rows.edn"}]}))
      (let [[code out] (run "validate" f)]
        (is (= 1 code))
        (is (str/includes? out "problem: recall entry 1 names unknown suite :t"))
        (is (str/includes? out "missing: "))
        (is (str/includes? out "nowhere"))))))

(deftest validate-passes-a-sound-registry
  (fs/with-temp-dir [dir {}]
    (let [f (str (fs/path dir "registry.edn"))]
      (fs/create-dirs (fs/path dir "src"))
      (spit (str (fs/path dir "rows.edn")) "[]")
      (spit f (pr-str {:roots {"r" "src"} :suites {:s {:run 'a/b}} :recall [{:suite :s :root "r" :recorded "rows.edn"}]}))
      (is (= [0 ""] (run "validate" f))))))

(deftest recall-refuses-a-registry-with-problems
  (fs/with-temp-dir [dir {}]
    (let [f (str (fs/path dir "registry.edn"))]
      (spit f (pr-str {:roots {} :suites {} :recall [{:suite :s :root "r"}]}))
      (let [[code out] (run "recall" f)]
        (is (= 1 code))
        (is (str/includes? out "registry problem:"))))))

(deftest compare-prints-the-changes-of-a-report
  (fs/with-temp-dir [dir {}]
    (let [f (str (fs/path dir "report.edn"))]
      (spit f (pr-str {:diffs [{:key [:s "r" "t" [:long]] :recorded :clean :fresh :violated}]}))
      (let [[code out] (run "compare" f)]
        (is (= 1 code))
        (is (str/includes? out ":fresh :violated")))
      (spit f (pr-str {:diffs []}))
      (is (= [0 ""] (run "compare" f))))))

(deftest solvers-names-both-solvers
  (let [[code out] (run "solvers")]
    (is (zero? code))
    (is (re-find #"(?m)^z3 " out))
    (is (re-find #"(?m)^cvc5 " out))))
