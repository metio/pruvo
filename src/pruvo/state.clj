;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.state
  "A bounded explicit-state checker over real step functions.

   A spec is a map:
   - :init         a seq of initial states (immutable values);
   - :actions      a seq of actions, or a function of the state returning one;
   - :step         (fn [state action] -> {:state s' :out x}), pure from the
                   checker's point of view; it may run stateful code as long as
                   it builds that code's state from `state` and reads it back;
                   an exception is caught and reported as {:thrown e};
   - :invariants   {name (fn [state] bool)}, checked on every distinct state;
   - :transitions  {name (fn [state action result] bool)}, checked on every
                   transition, where result is the :step answer or {:thrown e};
   - :view         optional (fn [state] v): states with equal views are one
                   state (TLC's VIEW); it must be a bisimulation for the
                   observables the invariants read, or the search is unsound;
   - :constraint   optional (fn [state] bool): states failing it are kept but
                   not expanded (TLC's CONSTRAINT);
   - :max-depth    optional bound on the BFS depth;
   - :progress     optional function called with the counts every 100,000
                   distinct states.

   Seen states are kept whole in a java.util.HashMap (view -> parent link), so
   no two distinct views are ever merged: there is no fingerprint collision
   probability to report. The parent links give a shortest counterexample."
  (:import (java.util ArrayDeque HashMap)))

(defn- trace
  "The actions and states from an initial state to the state with view `v`.
   Initial states carry ::init as their parent view, because nil is a view
   like any other."
  [^HashMap parents v]
  (loop [v v acc ()]
    (let [[pv action state] (.get parents v)]
      (if (= ::init pv)
        (vec (cons {:state state} acc))
        (recur pv (cons {:action action :state state} acc))))))

(defn check
  "Runs a breadth-first search over `spec`. Returns a map with :result
   (:ok, :violation or :bounded), the counts, the timing and, for a
   violation, the invariant's name and a shortest trace."
  [{:keys [init actions step invariants transitions view constraint max-depth progress]
    :or {view identity constraint (constantly true)}}]
  (let [t0 (System/nanoTime)
        parents (HashMap.)
        queue (ArrayDeque.)
        actions-of (if (fn? actions) actions (constantly actions))
        generated (volatile! 0)
        transitions-n (volatile! 0)
        max-d (volatile! 0)
        truncated? (volatile! false)
        done (fn [m]
               (let [ns (- (System/nanoTime) t0)]
                 (merge {:distinct (.size parents) :generated @generated
                         :transitions @transitions-n :depth @max-d
                         :seconds (/ ns 1e9)
                         :distinct-per-s (long (/ (.size parents) (/ ns 1e9)))}
                        m)))
        bad-state (fn [s]
                    (some (fn [[n p]] (when-not (p s) n)) invariants))]
    (or
     (some (fn [s]
             (let [v (view s)]
               (when-not (.containsKey parents v)
                 (.put parents v [::init nil s])
                 (if-let [n (bad-state s)]
                   (done {:result :violation :invariant n :trace (trace parents v)})
                   (do (.add queue [s v 0]) nil)))))
           init)
     (loop []
       (if-let [[s v d] (.poll queue)]
         (let [r (when (and (constraint s) (or (nil? max-depth) (< (long d) (long max-depth))))
                   (reduce
                    (fn [_ a]
                      (vswap! transitions-n inc)
                      (let [res (try (step s a)
                                     (catch Throwable e {:thrown e}))
                            bad-t (some (fn [[n p]] (when-not (p s a res) n)) transitions)]
                        (if bad-t
                          (reduced (done {:result :violation :invariant bad-t
                                          :trace (conj (trace parents v)
                                                       {:action a :result (if (:thrown res)
                                                                            {:thrown (str (:thrown res))}
                                                                            (:out res))
                                                        :state (:state res)})}))
                          (when-let [s' (:state res)]
                            (vswap! generated inc)
                            (let [v' (view s')]
                              (when-not (.containsKey parents v')
                                (.put parents v' [v a s'])
                                (when (and progress (zero? (rem (.size parents) 100000)))
                                  (progress {:distinct (.size parents) :depth (inc (long d))
                                             :queue (.size queue) :seconds (/ (- (System/nanoTime) t0) 1e9)}))
                                (vswap! max-d max (inc (long d)))
                                (if-let [n (bad-state s')]
                                  (reduced (done {:result :violation :invariant n
                                                  :trace (trace parents v')}))
                                  (do (.add queue [s' v' (inc (long d))]) nil))))))))
                    nil (actions-of s)))]
           (when (and (nil? r) max-depth (>= (long d) (long max-depth))) (vreset! truncated? true))
           (or r (recur)))
         (done {:result (if @truncated? :bounded :ok)}))))))
