;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.solver-test
  (:require [babashka.fs :as fs]
            [clojure.test :refer [deftest is testing]]
            [pruvo.smt :as smt]
            [pruvo.solver :as solver]
            [pruvo.test-solver :as ts]))

(deftest an-unknown-solver-is-refused
  (let [e (try (solver/executable :yices {}) (catch clojure.lang.ExceptionInfo e e))]
    (is (= ::solver/unknown-solver (:type (ex-data e))))))

(deftest the-environment-variable-wins-over-the-path
  (fs/with-temp-dir [dir {}]
    (let [exe (str (fs/path dir "my-z3"))]
      (spit exe "#!/bin/sh\n")
      (fs/set-posix-file-permissions exe "rwx------")
      (is (= exe (solver/executable :z3 {:env {"PRUVO_Z3" exe} :which (constantly "/usr/bin/z3")})))
      (testing "a blank variable falls back to the PATH"
        (is (= "/usr/bin/z3" (solver/executable :z3 {:env {"PRUVO_Z3" " "} :which (constantly "/usr/bin/z3")}))))
      (testing "a variable naming no executable finds nothing"
        (is (nil? (solver/executable :z3 {:env {"PRUVO_Z3" (str (fs/path dir "absent"))} :which (constantly "/usr/bin/z3")})))))))

(deftest the-path-is-searched-for-the-program-name
  (let [asked (atom nil)]
    (is (= "/opt/cvc5" (solver/executable "cvc5" {:env {} :which #(do (reset! asked %) "/opt/cvc5")})))
    (is (= "cvc5" @asked))))

(deftest available-lists-what-is-found
  (is (= [:cvc5] (solver/available {:env {} :which #(when (= "cvc5" %) "/opt/cvc5")})))
  (is (= [] (solver/available {:env {} :which (constantly nil)}))))

(deftest the-command-carries-the-time-limit
  (let [opts {:env {} :which (constantly "/opt/s") :timeout-ms 1234}]
    (is (= ["/opt/s" "-in" "-smt2" "-t:1234"] (solver/command :z3 opts)))
    (is (= ["/opt/s" "--lang" "smt2" "--incremental" "--tlimit-per=1234"] (solver/command :cvc5 opts)))))

(deftest a-missing-solver-says-how-to-provide-one
  (let [e (try (solver/command :z3 {:env {} :which (constantly nil)}) (catch clojure.lang.ExceptionInfo e e))]
    (is (= ::solver/no-solver (:type (ex-data e))))
    (is (re-find #"PRUVO_Z3" (ex-message e)))))

(deftest a-solver-answers-sat-and-unsat-with-a-model
  (ts/with-solver "a-solver-answers-sat-and-unsat-with-a-model"
    (fn [s]
      (let [script (smt/script [["x" :bv]]
                               [{:name :neg :assert ["(bvslt x #x0000000000000000)" "(= x #xfffffffffffffff9)"]}
                                {:name :never :assert ["(bvslt x x)"]}]
                               ["x"])
            {:keys [goals]} (solver/solve s script)]
        (is (= "sat" (get-in goals [:neg :status])))
        (is (= -7 (get-in goals [:neg :model "x"])))
        (is (= "unsat" (get-in goals [:never :status])))))))
