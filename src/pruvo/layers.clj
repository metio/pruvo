;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.layers
  "Verdicts of sweep rows (pruvo.sweep, layer A) and state-checker rows
   (pruvo.state, layer B), so recorded and fresh runs compare like the
   symbolic layer's rows do."
  (:require [babashka.fs :as fs]
            [clojure.edn :as edn]
            [clojure.string :as str]))

(def allowed
  "The sweep outcome classes that keep a function's claim."
  #{:returned :typed})

(defn read-rows
  "The rows of a file holding one EDN vector, or one EDN map per line among
   other lines; nil when there is no such file."
  [f]
  (when (and f (fs/exists? f))
    (let [s (slurp (str f))]
      (if (str/starts-with? (str/trim s) "[")
        (edn/read-string s)
        (vec (keep #(when (str/starts-with? % "{") (try (edn/read-string %) (catch Exception _ nil)))
                   (str/split-lines s)))))))

(defn a-row
  "The verdict row of a sweep row: :violated when an outcome outside
   allowed occurred, :error when the harness failed, :clean otherwise."
  [root r]
  (let [fname (if (:ns r) (str (:ns r) "/" (:fn r)) (str (:fn r)))
        bad (sort (remove allowed (keys (:counts r))))]
    {:layer :A :root root :key [fname (:arity r)]
     :verdict (cond (:harness-error r) :error (seq bad) :violated :else :clean)
     :classes (vec bad) :tried (:tried r) :ms (:ms r)}))

(defn b-row
  "The verdict row of a state-checker result of a model, keyed by the
   configuration keys cfg-keys."
  [root model cfg-keys r]
  {:layer :B :root root :key [model (select-keys r cfg-keys)]
   :verdict (case (:result r) :ok :clean :violation :violated (or (:result r) :error))
   :invariant (:invariant r) :distinct (:distinct r) :seconds (:seconds r)})

(defn rows-for
  "The verdict rows of a root from its files: {:sweep file, model file ..},
   where models maps each state model to its configuration keys."
  [root files models]
  (vec (concat (map #(a-row root %) (read-rows (:sweep files)))
               (for [[model cfg-keys] models
                     r (read-rows (get files model))]
                 (b-row root model cfg-keys r)))))

(defn compare-rows
  "The report of fresh rows against recorded rows: how many recorded rows a
   fresh row matched, and every matched key whose verdict changed."
  [recorded fresh]
  (let [idx (fn [rows] (into {} (map (juxt (juxt :layer :root :key) identity)) rows))
        ri (idx recorded) fi (idx fresh)]
    {:recorded (count recorded) :fresh-count (count fresh)
     :recorded-matched (count (filter fi (keys ri)))
     :fresh-verdicts (frequencies (map (juxt :layer :root :verdict) fresh))
     :diffs (vec (for [k (sort-by pr-str (keys fi)) :let [a (ri k) b (fi k)]
                       :when (and a (not= (:verdict a) (:verdict b)))]
                   {:key k :recorded (:verdict a) :fresh (:verdict b)
                    :recorded-classes (:classes a) :fresh-classes (:classes b)}))}))
