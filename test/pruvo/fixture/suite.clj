;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.fixture.suite
  "A suite over pruvo.fixture.numeric for the registry and recall tests. It
   reads the function under test from the source root it is given, so a
   root holding a mutant gives other verdicts."
  (:require [pruvo.target :as t]))

(defn targets
  "The targets of the suite."
  []
  (let [ns-sym 'pruvo.fixture.numeric
        f #(ns-resolve ns-sym %)]
    [{:name "add" :own-ns (str ns-sym) :vars ["A" "B"]
      :build (fn [S] {:f (f 'add) :args [(S "A") (S "B")]})}
     {:name "add-bounded" :own-ns (str ns-sym) :vars ["A" "B"]
      :build (fn [S] {:f (f 'add-bounded) :args [(S "A") (S "B")]})}
     {:name "pick" :own-ns (str ns-sym) :vars ["I"]
      :build (fn [S] {:f (f 'pick) :args [(S "I")]})}]))

(defn run-suite
  "Checks the targets over the spec's source root; a :solver of :none
   builds the goals without solving them."
  [{:keys [src solver box only label]}]
  (require 'pruvo.fixture.numeric)
  (t/check-all (targets) {:src src :solver (when-not (= :none solver) solver) :box box :only only :label label}))
