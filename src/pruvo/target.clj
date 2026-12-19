;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.target
  "Checking one target: a call of a real function on symbolic inputs,
   executed from source, whose paths become goals for a solver.

   A target is a map:
   - :name     a string naming it in rows and reports;
   - :vars     the names of its input Syms, in the order a model reports;
   - :build    (fn [S] {:f var :args [..] :pre [bool terms] :heap {atom v}
               :force n}); (S name) declares the input named name and
               returns its Sym, boxed as the target's :boxes say;
   - :replay   optional (fn [model] ..) calling the real function on a
               model {name value}, each value boxed as its input was;
   - :prop     optional (fn [value] term-or-nil): the negation of the
               property a path's value must have, nil when it has none;
   - :classify optional (fn [path] class-or-nil): the class of a path's
               outcome that breaks the target's claim, :unexplored for a
               region the executor could not follow, nil when the outcome
               is allowed; refusal-classifier of :own-ns by default;
   - :own-ns   the namespace whose typed refusals the default classifier
               allows;
   - :extra-goals optional (fn [paths] goals) for goals of its own kind;
   - :reach    true to add one reach goal per returning path;
   - :stubs, :unroll, :force passed to the executor.

   A goal is sat when the solver finds inputs that reach it. Gap, property
   and extra goals that are sat break the claim; unexplored goals that are
   sat mark a region the run did not check; reach goals say which values
   are reachable."
  (:require [clojure.math :as math]
            [clojure.string :as str]
            [pruvo.box :as box]
            [pruvo.smt :as smt]
            [pruvo.solver :as solver]
            [pruvo.symbolic :as sym]))

(defn type-ns
  "The namespace of an ex-info :type keyword, or nil."
  [t]
  (when (keyword? t) (namespace t)))

(defn refusal-classifier
  "A classifier for the claim that a function either returns or refuses
   with an ex-info whose :type keyword lies in own-ns: checked arithmetic
   that overflows, a throw of another class, a refusal typed in another
   namespace and an untyped ex-info break it."
  [own-ns]
  (fn [path]
    (when-let [o (:out path)]
      (case (:kind o)
        (:overflow :divide-by-zero) (:kind o)
        :throw (cond (:class o) :untyped-throw
                     (= own-ns (type-ns (:type (:data o)))) nil
                     (:type (:data o)) :foreign-refusal
                     :else :untyped-ex-info)
        (:unsupported :unroll-bound) :unexplored
        nil))))

(defn strict-classifier
  "A classifier for the claim that every outcome but a return or a refusal
   typed in own-ns is a gap."
  [own-ns]
  (fn [path]
    (when-let [o (:out path)]
      (case (:kind o)
        :throw (when-not (= own-ns (type-ns (:type (:data o)))) :gap)
        (:unsupported :unroll-bound) :unexplored
        :gap))))

(defn goals-for
  "The goals of a target's paths: one per path whose outcome the classifier
   names, one per property violation, the extra goals, and with :reach one
   per returning path."
  [{:keys [classify own-ns prop extra-goals reach]} paths]
  (let [classify (or classify (refusal-classifier own-ns))]
    (vec (concat
          (keep-indexed (fn [i r]
                          (when-let [c (classify r)]
                            {:name (keyword (str (if (= c :unexplored) "unx-" "gap-") i)) :class c
                             :assert (:pc r) :path i :out (:out r)}))
                        paths)
          (when prop
            (keep-indexed (fn [i r]
                            (when (contains? r :val)
                              (when-let [neg (prop (:val r))]
                                {:name (keyword (str "prop-" i)) :class :property :assert (conj (:pc r) neg) :path i})))
                          paths))
          (when extra-goals (extra-goals paths))
          (when reach
            (keep-indexed (fn [i r]
                            (when-not (:out r)
                              {:name (keyword (str "reach-" i)) :class :reach :val (pr-str (:val r)) :assert (:pc r) :path i}))
                          paths))))))

(def ^:private print-bound
  "How many elements and how many levels of nesting a replayed value prints;
   a target may return an endless lazy seq, which would never finish printing."
  100)

(defn real-outcome
  "What the real call answers: its printed value, at most print-bound
   elements and levels deep, or the ex-info type or class it throws."
  [thunk]
  (try {:value (let [x (thunk)]
                 (if (instance? clojure.lang.IDeref x)
                   :deref
                   (binding [*print-length* print-bound *print-level* print-bound] (pr-str x))))}
       (catch clojure.lang.ExceptionInfo e {:ex-info (:type (ex-data e)) :msg (ex-message e)})
       (catch Throwable e {:throwable (.getName (class e)) :msg (ex-message e)})))

(defn- slim-out
  [o]
  (when o
    (cond-> (select-keys o [:kind :op :class :msg :form :bound])
      (:data o) (assoc :type (str (:type (:data o)))))))

(defn- answer
  "The solver's answers to the goals: in one process, or with split one
   process per goal, each answer carrying its own :ms."
  [solver-name decls goals vars {:keys [split] :as opts}]
  (cond (empty? goals) {:ms 0 :exit 0 :err "" :goals {}}
        split (let [as (mapv (fn [g]
                               (let [a (solver/solve solver-name (smt/script decls [g] vars) opts)]
                                 (update a :goals update-vals #(assoc % :ms (math/round (:ms a))))))
                             goals)]
                {:ms (reduce + 0 (map :ms as)) :exit (apply max 0 (map :exit as))
                 :err (str/join (map :err as)) :goals (apply merge (map :goals as))})
        :else (solver/solve solver-name (smt/script decls goals vars) opts)))

(defn- file-part
  [s]
  (str/replace (str s) #"[^A-Za-z0-9._+-]" "_"))

(defn check
  "Checks one target with the options:
   :src     the source root the executor reads;
   :solver  :z3 or :cvc5, nil to build the goals without solving them;
   :box     a box kind for every bit-vector Sym among the arguments;
   :boxes   {var kind} boxing the named inputs where S declares them;
   :split   true to ask one solver process per goal;
   :smt-dir a directory to write the script into;
   :label   a name for the source root, carried into the result;
   :timeout-ms the solver's limit per query.
   Returns the result map with one row per goal."
  [{:keys [name vars build stubs replay force unroll] :as target}
   {:keys [src solver box boxes smt-dir label] :as opts}]
  (let [t0 (System/nanoTime)
        declared (atom {})
        S (fn [n]
            (let [kind (get boxes n :long)]
              (when (not= kind :long) (swap! declared assoc n kind))
              (box/boxed kind (sym/declare-sym n :bv))))
        boxed (atom {})
        res (sym/run src
                     (fn []
                       (let [b (build S)
                             [args names] (box/box-args (or box :long) (:args b))]
                         (reset! boxed (merge @declared names))
                         (assoc b :args args :force (or (:force b) force)
                                :pre (into (vec (:pre b)) (box/pre-terms @boxed)))))
                     :stubs stubs :unroll unroll)
        sym-ms (/ (- (System/nanoTime) t0) 1e6)
        goals (goals-for target (:paths res))
        script (smt/script (:decls res) goals vars)
        _ (when smt-dir
            (spit (str smt-dir "/" (file-part label) "-" (file-part name)
                       (when box (str "-" (clojure.core/name box)))
                       (when boxes (str "-" (str/join "-" (map #(clojure.core/name (get boxes % :long)) vars))))
                       "-" (file-part (some-> solver clojure.core/name)) ".smt2")
                  script))
        ans (if solver
              (answer solver (:decls res) goals vars opts)
              {:ms 0 :exit 0 :err "" :goals {}})
        rows (vec (for [g goals
                        :let [a (get (:goals ans) (:name g))
                              m (:model a)
                              sat? (= "sat" (:status a))]]
                    (cond-> {:target name :goal (:name g) :class (:class g) :status (:status a)}
                      (:ms a) (assoc :ms (:ms a))
                      (:out g) (assoc :out (slim-out (:out g)))
                      (:val g) (assoc :val (:val g))
                      sat? (assoc :model m)
                      (and sat? replay (not (#{:unexplored :reach} (:class g))))
                      (assoc :real (real-outcome #(replay (box/rebox-model @boxed m)))))))]
    (cond-> {:target name :label label :solver solver :paths (count (:paths res))
             :path-kinds (frequencies (map #(or (get-in % [:out :kind]) :value) (:paths res)))
             :truncated (count (filter :truncated (:paths res)))
             :unsupported (:unsupported res) :steps (:steps res) :goals (count goals)
             :goal-status (frequencies (map (juxt :class :status) rows))
             :symbolic-ms (math/round sym-ms)
             :solver-ms (math/round (:ms ans)) :solver-exit (:exit ans)
             :solver-err (str/trim (str (:err ans)))
             :boxed (vec (sort (keys @boxed)))
             :smt-bytes (count script) :rows rows}
      box (assoc :box box)
      boxes (assoc :boxes (mapv #(get boxes % :long) vars)))))

(defn check-all
  "Checks every target whose name contains one of the strings in :only (all
   when :only is nil); a target that throws becomes a row with :error."
  [targets {:keys [only box boxes label solver] :as opts}]
  (vec (for [t targets :when (or (nil? only) (some #(str/includes? (:name t) %) only))]
         (try (check t opts)
              (catch Throwable e
                (cond-> {:target (:name t) :label label :solver solver
                         :error (str (.getName (class e)) ": " (ex-message e))}
                  box (assoc :box box)
                  boxes (assoc :boxes (mapv #(get boxes % :long) (:vars t)))))))))

(defn check-box-assignments
  "Checks every target once per assignment of a box kind to each of its
   vars; with :kinds only those kinds are assigned."
  [targets {:keys [kinds] :as opts}]
  (vec (for [t targets
             bx (box/assignments (:vars t) (or kinds box/kinds))
             r (check-all [t] (assoc opts :boxes bx))]
         r)))
