;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.run
  "The entry point of a child process: runs one suite over the source root
   on its classpath and writes the raw result maps. A root gets a process of
   its own, because the namespaces it holds load once per process and two
   roots define the same namespaces.

     bb -cp <pruvo>:<suite paths>:<root> -m pruvo.run '<spec edn>' <out-file>"
  (:require [clojure.edn :as edn]
            [clojure.pprint :as pp]))

(defn run-spec
  "Requires the namespace of the spec's :run symbol and returns what that
   function answers for the spec."
  [{:keys [run] :as spec}]
  (when-not (qualified-symbol? run)
    (throw (ex-info "the spec names no qualified :run symbol" {:type ::no-run :run run})))
  (require (symbol (namespace run)))
  (let [f (resolve run)]
    (when-not f
      (throw (ex-info (str "no function " run) {:type ::no-run :run run})))
    (vec (f spec))))

(defn summary
  "The one line a child prints about its run."
  [spec results ms]
  {:spec (dissoc spec :src) :targets (count results)
   :errors (count (filter :error results))
   :wall-ms ms
   :solver-ms (reduce + 0 (keep :solver-ms results))})

(defn write-atomically
  "Writes s to a file beside out-file and moves it into place, so out-file
   is either whole or absent when the process is stopped while writing."
  [out-file s]
  (let [target (.toPath (java.io.File. (str out-file)))
        tmp (.resolveSibling target (str (.getFileName target) ".tmp"))]
    (spit (.toFile tmp) s)
    (java.nio.file.Files/move tmp target (into-array java.nio.file.CopyOption
                                                     [java.nio.file.StandardCopyOption/ATOMIC_MOVE
                                                      java.nio.file.StandardCopyOption/REPLACE_EXISTING]))))

(defn run-and-write
  "Runs the spec given as EDN, writes the results to out-file and prints
   the summary."
  [spec-edn out-file]
  (let [spec (edn/read-string spec-edn)
        t0 (System/nanoTime)
        res (run-spec spec)]
    (write-atomically out-file (with-out-str (pp/pprint res)))
    (prn (summary spec res (quot (- (System/nanoTime) t0) 1000000)))))

(defn -main
  "run-and-write, then stops the agent threads so the process exits."
  [spec-edn out-file]
  (run-and-write spec-edn out-file)
  (shutdown-agents))
