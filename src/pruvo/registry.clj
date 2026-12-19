;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.registry
  "The registry: one EDN file naming the source roots a program checks, the
   suites that check them, the recall runs with the recorded output each is
   compared against, and the runs a check of a new root repeats.

     {:roots     {\"label\" \"path/to/src\"}
      :suites    {:numeric {:run my.verify/run-suite :paths [\"dev\"]}}
      :recall    [{:suite :numeric :root \"label\" :box :long
                   :only [\"backoff\"] :recorded \"rows/numeric-long.edn\"}]
      :check     [{:suite :numeric :box :long}]
      :main-root \"label\"
      :runtime   :bb
      :solver    :cvc5
      :out-dir   \"out\"}

   A suite's :run names a function of one argument, the run spec (the
   entry with :label, :src, :solver and :out-dir added, and the suite's
   :options map merged in), that returns a
   vector of pruvo.target result maps. Relative paths are read against the
   directory of the registry file, so a registry moves with the rows it
   names."
  (:require [babashka.fs :as fs]
            [clojure.edn :as edn]
            [clojure.string :as str]))

(def entry-keys
  "The keys of a run entry that select what it runs."
  [:suite :box :boxes :only])

(defn- resolve-path
  [dir p]
  (when p
    (if (fs/absolute? p) (str p) (str (fs/normalize (fs/path dir p))))))

(defn resolve-paths
  "The registry with every relative path read against dir."
  [reg dir]
  (-> reg
      (update :roots #(into {} (map (fn [[k p]] [k (resolve-path dir p)])) %))
      (update :suites #(into {} (map (fn [[k s]] [k (update s :paths (fn [ps] (mapv (partial resolve-path dir) ps)))])) %))
      (update :recall #(mapv (fn [e] (cond-> e (:recorded e) (update :recorded (partial resolve-path dir)))) %))
      (update :out-dir #(resolve-path dir (or % "out")))
      (assoc :dir (str dir))))

(defn read-registry
  "The registry in the EDN file at path, with its paths resolved."
  [path]
  (let [reg (edn/read-string (slurp (str path)))]
    (when-not (map? reg)
      (throw (ex-info "a registry is one EDN map" {:type ::not-a-map :path (str path)})))
    (resolve-paths reg (or (fs/parent (fs/absolutize path)) "."))))

(declare run-id)

(defn problems
  "Every structural problem of a registry, as strings: entries naming an
   unknown root or suite, suites without a :run symbol, a :main-root that is
   no root, and recall entries without a recorded file."
  [{:keys [roots suites recall check main-root runtime]}]
  (concat
   (for [[k s] suites :when (not (qualified-symbol? (:run s)))]
     (str "suite " k " names no qualified :run symbol"))
   (for [[i e] (map-indexed vector recall)
         p [(when-not (contains? roots (:root e)) (str "recall entry " i " names unknown root " (pr-str (:root e))))
            (when-not (contains? suites (:suite e)) (str "recall entry " i " names unknown suite " (:suite e)))
            (when-not (:recorded e) (str "recall entry " i " names no :recorded file"))]
         :when p]
     p)
   (for [[i e] (map-indexed vector check)
         :when (not (contains? suites (:suite e)))]
     (str "check entry " i " names unknown suite " (:suite e)))
   (when (and main-root (not (contains? roots main-root)))
     [(str ":main-root " (pr-str main-root) " is not a root")])
   (for [[k es] {"recall" recall "check" check}
         [id n] (frequencies (map run-id es))
         :when (< 1 n)]
     (str n " " k " entries share the same run id " id))
   (when (and runtime (not (#{:bb :jvm} runtime)))
     [(str ":runtime " runtime " is neither :bb nor :jvm")])))

(defn missing-paths
  "The root directories and recorded files the registry names that do not
   exist."
  [{:keys [roots recall]}]
  (vec (distinct (concat (for [[_ p] roots :when (not (fs/exists? p))] p)
                         (for [e recall :let [p (:recorded e)] :when (and p (not (fs/exists? p)))] p)))))

(defn run-id
  "A name for an entry over a root, usable in file names."
  [{:keys [root suite box boxes only]}]
  (str root "-" (name suite)
       (when box (str "-" (name box)))
       (when boxes (str "-" (str/join "+" (map name boxes))))
       (when only (str "-only-" (str/join "+" (map #(str/replace (str %) #"[^A-Za-z0-9_.-]" "_") only))))))

(defn recorded-entry
  "The recall entry of root that selects what entry selects, or nil."
  [reg root entry]
  (first (filter #(and (= root (:root %))
                       (= (select-keys entry entry-keys) (select-keys % entry-keys)))
                 (:recall reg))))
