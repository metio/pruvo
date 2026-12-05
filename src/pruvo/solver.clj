;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.solver
  "Finding and running an SMT solver. pruvo speaks SMT-LIB to z3 and cvc5
   as external programs and ships neither. Each is found through its
   environment variable (PRUVO_Z3, PRUVO_CVC5), which names an executable
   that takes the solver's own arguments, such as a wrapper that runs the
   solver in a container, and otherwise as z3 or cvc5 on the PATH."
  (:require [babashka.fs :as fs]
            [clojure.java.shell :as sh]
            [clojure.string :as str]
            [pruvo.smt :as smt]))

(def solvers
  "Every solver pruvo can drive: the environment variable naming its
   executable, the program name looked up on the PATH, and the arguments
   that make it read SMT-LIB on stdin with a per-query time limit in ms."
  {:z3 {:env "PRUVO_Z3" :program "z3"
        :args (fn [ms] ["-in" "-smt2" (str "-t:" ms)])}
   :cvc5 {:env "PRUVO_CVC5" :program "cvc5"
          :args (fn [ms] ["--lang" "smt2" "--incremental" (str "--tlimit-per=" ms)])}})

(def default-timeout-ms
  "The time limit of one query when the caller names none."
  60000)

(defn- known
  [solver]
  (let [k (keyword (name solver))]
    (when-not (contains? solvers k)
      (throw (ex-info (str "unknown solver " (pr-str solver) "; known: z3, cvc5")
                      {:type ::unknown-solver :solver solver})))
    k))

(defn executable
  "The path of the solver's executable, or nil when neither its environment
   variable nor the PATH names one. env and which default to the process
   environment and babashka.fs/which; tests pass their own."
  ([solver] (executable solver {}))
  ([solver {:keys [env which] :or {env #(System/getenv %) which fs/which}}]
   (let [{var :env program :program} (solvers (known solver))
         configured (env var)]
     (if (str/blank? configured)
       (some-> (which program) str)
       (when (fs/executable? configured) configured)))))

(defn available
  "The solvers whose executable can be found, as keywords, z3 first."
  ([] (available {}))
  ([opts] (filterv #(executable % opts) [:z3 :cvc5])))

(defn command
  "The argv that runs the solver on SMT-LIB read from stdin."
  [solver {:keys [timeout-ms] :or {timeout-ms default-timeout-ms} :as opts}]
  (let [k (known solver)
        exe (executable k opts)]
    (when-not exe
      (throw (ex-info (str "no " (name k) " executable: set " (:env (solvers k))
                           " or put " (:program (solvers k)) " on the PATH")
                      {:type ::no-solver :solver k})))
    (into [exe] ((:args (solvers k)) timeout-ms))))

(defn solve
  "Runs script through the solver and returns {:ms :exit :err :raw :goals},
   :goals being pruvo.smt/parse-output of what it printed. z3 exits 1 when
   a script asks for values after an unsat answer, which every script with
   vars and an unsat goal does, so the answers are in :goals and :exit
   alone says nothing about them."
  ([solver script] (solve solver script {}))
  ([solver script opts]
   (let [argv (command solver opts)
         t0 (System/nanoTime)
         {:keys [out err exit]} (apply sh/sh (concat argv [:in script]))
         ms (/ (- (System/nanoTime) t0) 1e6)]
     {:ms ms :exit exit :err err :raw out :goals (smt/parse-output out)})))
