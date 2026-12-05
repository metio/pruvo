;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.test-solver
  "The solver the solver-backed tests use. pruvo ships no solver, so a run
   without z3 or cvc5 skips those tests with a message, and asserts that
   the detection really found none. PRUVO_REQUIRE_SOLVER=1 turns the skip
   into a failure, for a CI job that installs a solver."
  (:require [clojure.string :as str]
            [clojure.test :refer [is]]
            [pruvo.solver :as solver]))

(defn chosen
  "The solver to test with: PRUVO_TEST_SOLVER when it names one that is
   available, else the first available one, else nil."
  []
  (let [avail (solver/available)
        wanted (some-> (System/getenv "PRUVO_TEST_SOLVER") str/trim not-empty keyword)]
    (if (and wanted (some #{wanted} avail)) wanted (first avail))))

(defn with-solver
  "Calls f with the chosen solver, or reports the skip."
  [test-name f]
  (if-let [s (chosen)]
    (f s)
    (if (= "1" (System/getenv "PRUVO_REQUIRE_SOLVER"))
      (is false (str test-name ": no SMT solver found, and PRUVO_REQUIRE_SOLVER=1"))
      (do (println (str "SKIPPED " test-name ": no SMT solver; set PRUVO_Z3 or PRUVO_CVC5, or put z3 or cvc5 on the PATH"))
          (is (empty? (solver/available)) "the skip happens only when no solver is found")))))
