;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.recall
  "Re-running a registry's suites and comparing their verdicts with the
   recorded ones. recall re-runs every recall entry over its own root and
   compares it with its recorded rows, so a change of the engine that
   changes a verdict shows; check runs the registry's :check entries over a
   new root and compares them with the recorded rows of :main-root, so a
   change of the checked code that changes a verdict shows."
  (:require [babashka.fs :as fs]
            [babashka.process :as p]
            [clojure.edn :as edn]
            [clojure.pprint :as pp]
            [clojure.string :as str]
            [pruvo.registry :as reg]
            [pruvo.verdict :as vd]))

(defn own-classpath
  "The classpath of this process: babashka's under bb, the JVM's otherwise."
  []
  (or (System/getProperty "babashka.classpath") (System/getProperty "java.class.path")))

(defn child-command
  "The argv that runs pruvo.run with the spec in a child of the runtime."
  [runtime classpath spec out]
  (case runtime
    :bb ["bb" "-cp" classpath "-m" "pruvo.run" (pr-str spec) out]
    :jvm ["java" "-cp" classpath "clojure.main" "-m" "pruvo.run" (pr-str spec) out]))

(defn spec-of
  "The run spec of an entry over a source root."
  [registry entry src out-dir]
  (let [suite (get-in registry [:suites (:suite entry)])]
    (-> (select-keys entry (concat reg/entry-keys [:root]))
        (assoc :run (:run suite) :label (:root entry) :src src
               :solver (or (:solver registry) :cvc5) :out-dir out-dir)
        (merge (:options suite)))))

(defn classpath-of
  "The child's classpath: pruvo's, the suite's paths and the source root."
  [registry entry src {:keys [classpath]}]
  (str/join ":" (concat [(or classpath (own-classpath))]
                        (get-in registry [:suites (:suite entry) :paths])
                        [src])))

(defn new-run-dir
  "A directory under out-dir/runs that no earlier run wrote to, so a report's
   result files stay as that report read them."
  [registry]
  (let [runs (fs/path (:out-dir registry) "runs")]
    (fs/create-dirs runs)
    (str (fs/create-temp-dir {:dir runs
                              :prefix (str (str/replace (str (java.time.Instant/now)) #"[:.]" "") "-")}))))

(defn run-entry!
  "Runs one entry in a child process and returns {:id :exit :wall-ms :out},
   with :err when it failed. :timeout-s bounds the child (2400 s). The child
   writes to :run-dir (a new directory under out-dir/runs), and any file left
   there under the entry's name is removed first, so :out holds this run's
   rows or nothing."
  [registry entry {:keys [timeout-s run-dir] :or {timeout-s 2400} :as opts}]
  (let [src (or (:src entry) (get-in registry [:roots (:root entry)]))
        out-dir (:out-dir registry)
        run-dir (or run-dir (new-run-dir registry))
        id (reg/run-id entry)
        out (str (fs/path run-dir (str id ".edn")))
        _ (fs/create-dirs run-dir)
        _ (fs/delete-if-exists out)
        argv (child-command (or (:runtime registry) :bb) (classpath-of registry entry src opts)
                            (spec-of registry entry src out-dir) out)
        t0 (System/nanoTime)
        proc (apply p/process {:out :string :err :string} argv)
        r (deref proc (* 1000 timeout-s) ::timeout)
        timed-out? (= ::timeout r)
        _ (when timed-out? (p/destroy-tree proc))
        {:keys [exit err] :as r} (if timed-out? {:exit -1 :err (str "timed out after " timeout-s " s") :out ""} r)
        wall (quot (- (System/nanoTime) t0) 1000000)]
    (cond-> {:id id :exit exit :wall-ms wall :out out :summary (str/trim (str (:out r)))}
      (not (zero? exit)) (assoc :err (let [e (str err)] (subs e 0 (min 2000 (count e)))))
      timed-out? (assoc :timeout true))))

(defn rows-of
  "The verdict rows of a result file, or nil when it does not exist."
  [suite root file]
  (when (and file (fs/exists? file))
    (mapv #(vd/summarize suite root %) (edn/read-string (slurp (str file))))))

(defn report
  "The report of fresh runs of entries against recorded rows. A run that
   failed contributes no rows."
  [kind entries runs recorded solver]
  (let [fresh (vec (mapcat (fn [e r] (when (zero? (:exit r 0)) (rows-of (:suite e) (:root e) (:out r))))
                           entries runs))
        diffs (vd/compare-rows recorded fresh)]
    {:kind kind :solver solver :at (str (java.time.Instant/now))
     :runs (vec runs) :fresh fresh :recorded (vec recorded) :diffs diffs
     :coverage (vd/coverage-of recorded fresh)
     :fresh-verdicts (frequencies (map :verdict fresh))
     :failed-runs (count (remove #(zero? (:exit % 0)) runs))
     :wall-ms (reduce + 0 (keep :wall-ms runs))
     :solver-ms (reduce + 0 (keep :solver-ms fresh))}))

(defn write-report!
  "Writes a report under the registry's out-dir and returns its path."
  [registry rep]
  (let [f (str (fs/path (:out-dir registry)
                        (str "report-" (name (:kind rep)) "-" (str/replace (:at rep) #"[:.]" "") ".edn")))]
    (fs/create-dirs (:out-dir registry))
    (spit f (with-out-str (pp/pprint rep)))
    f))

(defn recall!
  "Re-runs the recall entries whose run id matches the regex flt (all when
   nil) and reports their verdicts against their recorded rows."
  [registry flt opts]
  (let [entries (cond->> (:recall registry) flt (filterv #(re-find (re-pattern flt) (reg/run-id %))))
        opts (assoc opts :run-dir (new-run-dir registry))
        runs (mapv #(run-entry! registry % opts) entries)
        recorded (vec (mapcat #(rows-of (:suite %) (:root %) (:recorded %)) entries))]
    (report :recall entries runs recorded (:solver registry))))

(defn check!
  "Runs the registry's :check entries over the source root src, labelled
   label, and reports their verdicts against the recorded rows of the
   registry's :main-root, relabelled. The run ids of entries the main root
   records no rows for are :uncompared, since nothing checked their verdicts."
  [registry label src opts]
  (let [main (:main-root registry)
        entries (mapv #(assoc % :root label :src src) (:check registry))
        opts (assoc opts :run-dir (new-run-dir registry))
        runs (mapv #(run-entry! registry % opts) entries)
        recorded-of (fn [e]
                      (when-let [r (reg/recorded-entry registry main e)]
                        (seq (mapv #(assoc % :root label) (rows-of (:suite r) main (:recorded r))))))
        per-entry (mapv recorded-of entries)]
    (assoc (report :check entries runs (vec (apply concat per-entry)) (:solver registry))
           :uncompared (vec (for [[e rows] (map vector entries per-entry) :when (empty? rows)]
                              (reg/run-id e))))))

(defn rescore
  "The report of an earlier report's runs, read again against the recorded
   rows, so a change of the verdict rules can be judged without re-running."
  [registry old]
  (let [by-id (into {} (map (juxt reg/run-id identity)) (:recall registry))
        entries (mapv #(get by-id (:id %)) (:runs old))
        pairs (filter first (map vector entries (:runs old)))
        recorded (vec (mapcat #(rows-of (:suite %) (:root %) (:recorded %)) (map first pairs)))]
    (report :rescore (map first pairs) (map second pairs) recorded (:solver registry))))
