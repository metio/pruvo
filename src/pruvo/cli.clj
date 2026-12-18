;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.cli
  "The command line of pruvo.

     recall   <registry> [regex]       re-run the recall entries (those whose run id
                                       matches regex) and compare their verdicts
     check    <registry> <label> <src> run the :check entries over src and compare
                                       them with the registry's :main-root
     rescore  <registry> <report>      read an earlier report's runs again
     compare  <report>                 print the verdict changes of a report
     validate <registry>               print the registry's problems
     solvers                           print the solvers found

   recall, check and rescore exit 1 when a verdict changed or a run failed,
   check also when a :check entry has no recorded rows of
   :main-root to compare with, validate when the registry has a problem, and 2 on a usage error."
  (:require [clojure.edn :as edn]
            [clojure.string :as str]
            [pruvo.recall :as recall]
            [pruvo.registry :as reg]
            [pruvo.solver :as solver]))

(def usage
  "The usage text."
  (str/join "\n" ["usage: pruvo recall <registry> [regex]"
                  "       pruvo check <registry> <label> <src>"
                  "       pruvo rescore <registry> <report>"
                  "       pruvo compare <report>"
                  "       pruvo validate <registry>"
                  "       pruvo solvers"]))

(defn- print-report
  [f rep]
  (println "report" f)
  (println "coverage" (:coverage rep) "verdicts" (:fresh-verdicts rep)
           "wall-ms" (:wall-ms rep) "solver-ms" (:solver-ms rep))
  (doseq [r (:runs rep) :when (not (zero? (:exit r 0)))]
    (println "failed run" (:id r) "exit" (:exit r) (:err r)))
  (println "verdict changes:" (count (:diffs rep)))
  (doseq [d (:diffs rep)] (println " " (pr-str d)))
  (doseq [id (:uncompared rep)]
    (println "uncompared" id "has no recorded rows of the :main-root"))
  (if (or (seq (:diffs rep)) (pos? (:failed-runs rep 0)) (seq (:uncompared rep))) 1 0))

(defn- load-registry
  [path]
  (let [r (reg/read-registry path)
        ps (reg/problems r)]
    (if (seq ps)
      (do (doseq [p ps] (println "registry problem:" p)) nil)
      r)))

(defn run
  "Runs the command line args and returns the exit code."
  [args]
  (let [[cmd & more] args]
    (case cmd
      "recall" (if-let [r (some-> (first more) load-registry)]
                 (let [rep (recall/recall! r (second more) {})]
                   (print-report (recall/write-report! r rep) rep))
                 (if (first more) 1 (do (println usage) 2)))
      "check" (if (= 3 (count more))
                (if-let [r (load-registry (first more))]
                  (let [rep (recall/check! r (second more) (nth more 2) {})]
                    (print-report (recall/write-report! r rep) rep))
                  1)
                (do (println usage) 2))
      "rescore" (if (= 2 (count more))
                  (if-let [r (load-registry (first more))]
                    (let [rep (recall/rescore r (edn/read-string (slurp (second more))))]
                      (print-report (recall/write-report! r rep) rep))
                    1)
                  (do (println usage) 2))
      "compare" (if (= 1 (count more))
                  (let [rep (edn/read-string (slurp (first more)))]
                    (doseq [d (:diffs rep)] (prn d))
                    (if (seq (:diffs rep)) 1 0))
                  (do (println usage) 2))
      "validate" (if (= 1 (count more))
                   (let [r (reg/read-registry (first more))
                         ps (reg/problems r)
                         missing (reg/missing-paths r)]
                     (doseq [p ps] (println "problem:" p))
                     (doseq [m missing] (println "missing:" m))
                     (if (or (seq ps) (seq missing)) 1 0))
                   (do (println usage) 2))
      "solvers" (do (doseq [s [:z3 :cvc5]]
                      (println (name s) (or (solver/executable s) (str "not found (" (:env (solver/solvers s)) " or PATH)"))))
                    0)
      (do (println usage) 2))))

(defn -main
  "Runs the command line and exits with its code."
  [& args]
  (let [code (run args)]
    (shutdown-agents)
    (System/exit code)))
