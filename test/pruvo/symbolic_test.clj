;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.symbolic-test
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [pruvo.fixture.numeric :as fx]
            [pruvo.symbolic :as sym]))

(defn- run
  "Runs f on args built from declared inputs; arg-fn receives a function
   declaring a bit-vector input by name."
  ([f arg-fn] (run f arg-fn {}))
  ([f arg-fn opts]
   (sym/run "test"
            (fn [] (merge {:f f :args (arg-fn #(sym/declare-sym % :bv))} (dissoc opts :stubs :unroll)))
            :stubs (:stubs opts) :unroll (:unroll opts))))

(defn- kinds
  [res]
  (frequencies (map #(or (get-in % [:out :kind]) :value) (:paths res))))

(deftest box-of-names-the-box-of-every-integer-class
  (is (= [:long :integer :short :byte :bigint :biginteger nil]
         (map sym/box-of [1 (int 1) (short 1) (byte 1) 1N (biginteger 1) 1.0])))
  (is (= :long (sym/box-of (sym/bv "x"))))
  (is (= :short (sym/box-of (assoc (sym/bv "x") :box :short)))))

(deftest vectors-accept-only-int-like-keys
  (is (sym/vec-key-integer? 1))
  (is (sym/vec-key-integer? (int 1)))
  (is (sym/vec-key-integer? 1N))
  (is (not (sym/vec-key-integer? (short 1))))
  (is (not (sym/vec-key-integer? (byte 1))))
  (is (thrown? clojure.lang.ExceptionInfo (sym/vec-key-integer? "1"))))

(deftest literals-are-64-bit-two-s-complement
  (is (= "#x0000000000000005" (sym/lit 5)))
  (is (= "#xffffffffffffffff" (sym/lit -1)))
  (is (= "#x8000000000000000" (sym/lit Long/MIN_VALUE)))
  (is (= "true" (sym/lit true)))
  (is (= "x" (sym/lit (sym/bv "x"))))
  (is (thrown? clojure.lang.ExceptionInfo (sym/lit 1.5))))

(deftest app-builds-an-s-expression
  (is (= "(bvadd a b)" (sym/app "bvadd" "a" "b")))
  (is (= "(not x)" (sym/app "not" "x"))))

(deftest equality-with-a-sym-is-a-term-unless-it-cannot-hold
  (let [x (sym/bv "x")]
    (is (= (sym/bool "(= x #x0000000000000001)") (sym/sym-eq x 1)))
    (is (= (sym/bool "(= x #x0000000000000001)") (sym/sym-eq x 1N)) "a BigInt equals the long under =")
    (is (false? (sym/sym-eq x 1.0)) "a double never equals a long")
    (is (false? (sym/sym-eq x :k)))
    (is (false? (sym/sym-eq x (sym/bool "b"))))
    (is (true? (sym/sym-eq 1 1)))))

(deftest symbolic-sees-syms-inside-collections
  (is (sym/symbolic? (sym/bv "x")))
  (is (sym/symbolic? {:a [1 (sym/bv "x")]}))
  (is (not (sym/symbolic? {:a [1 2]})))
  (is (not (sym/symbolic? (atom 1)))))

(deftest checked-addition-forks-on-overflow
  (let [res (run #'fx/add (fn [S] [(S "A") (S "B")]))]
    (is (= {:overflow 1 :value 1} (kinds res)))
    (is (= [["A" :bv] ["B" :bv]] (:decls res)))
    (is (= "(bvsaddo A B)" (first (:pc (first (filter :out (:paths res)))))))))

(deftest a-guarded-addition-has-refusal-and-value-paths
  (let [res (run #'fx/add-bounded (fn [S] [(S "A") (S "B")]))
        refusals (filter #(= :throw (get-in % [:out :kind])) (:paths res))]
    (is (seq refusals))
    (is (every? #(= ::fx/out-of-range (get-in % [:out :data :type])) refusals))
    (is (contains? (kinds res) :value))))

(deftest a-recur-to-the-fn-arity-runs-the-next-iteration
  (let [res (run #'fx/sum-to (fn [S] [(S "N") (S "ACC")]) {:unroll 3})]
    (is (not-any? :recur (:paths res)) "no path leaves the fn with a pending recur")
    (is (contains? (kinds res) :overflow) "the addition of a later iteration is checked")
    (is (contains? (kinds res) :unroll-bound))
    (is (contains? (kinds res) :value))))

(deftest a-concrete-call-runs-the-real-function
  (let [res (run #'fx/add (fn [_] [1 2]))]
    (is (= [3] (map :val (:paths res))))
    (is (= [[]] (map :pc (:paths res))))))

(deftest division-forks-on-a-zero-divisor
  (let [res (run #'fx/ratio (fn [S] [(S "A") (S "B")]))]
    (is (= {:divide-by-zero 1 :value 1} (kinds res))))
  (testing "a non-zero literal divisor needs no fork"
    (is (= {:value 1} (kinds (run #'fx/ratio (fn [S] [(S "A") 7])))))))

(deftest a-loop-ends-in-the-unroll-bound
  (let [res (run #'fx/sum-below (fn [S] [(S "N")]) {:unroll 3})]
    (is (contains? (kinds res) :unroll-bound))
    (is (every? #(= 3 (get-in % [:out :bound])) (filter #(= :unroll-bound (get-in % [:out :kind])) (:paths res))))
    (is (contains? (kinds res) :value))))

(deftest a-protocol-method-of-a-symbolic-record-is-read-from-source
  (let [res (run #'fx/advance (fn [S] [(fx/->Step (S "N"))]))]
    (is (= {:overflow 1 :value 1} (kinds res)) "construct-record does not apply, as the record is built concretely"))
  (let [res (sym/run "test"
                     (fn [] {:f #'fx/advance
                             :args [(sym/construct-record 'pruvo.fixture.numeric "Step" [(sym/declare-sym "N" :bv)])]}))]
    (is (= {:overflow 1 :value 1} (kinds res)))))

(deftest a-vector-invoked-with-a-short-throws
  (let [short-sym (fn [S] [(assoc (S "I") :box :short)])
        res (run #'fx/pick short-sym)]
    (is (some #(= "java.lang.IllegalArgumentException" (get-in % [:out :class])) (:paths res))))
  (let [res (run #'fx/pick-long (fn [S] [(assoc (S "I") :box :short)]))]
    (is (not-any? #(= "java.lang.IllegalArgumentException" (get-in % [:out :class])) (:paths res)))))

(deftest int?-is-false-for-a-bigint-box
  (let [res (run #'fx/pick (fn [S] [(assoc (S "I") :box :bigint)]))]
    (is (= 1 (count (:paths res))))
    (is (= ::fx/bad-index (get-in (first (:paths res)) [:out :data :type])))))

(deftest min-and-max-keep-a-uniform-box
  (let [res (run #'fx/clamp (fn [S] [(assoc (S "X") :box :short) (assoc (S "L") :box :short) (assoc (S "H") :box :short)]))]
    (is (= :short (:box (:val (first (:paths res)))))))
  (let [res (run #'fx/clamp (fn [S] [(assoc (S "X") :box :short) (S "L") (S "H")]))]
    (is (= :mixed (:box (:val (first (:paths res))))))))

(deftest swap!-on-a-heap-atom-updates-the-path-heap
  (let [a (atom 0)
        res (sym/run "test" (fn [] {:f #'fx/bump! :args [a (sym/declare-sym "N" :bv)] :heap {a (sym/declare-sym "V" :bv)}}))
        ok (first (remove :out (:paths res)))]
    (is (= {:overflow 1 :value 1} (kinds res)))
    (is (= "(bvadd V N)" (:t (get-in ok [:heap a]))))
    (is (zero? @a) "the real atom is untouched")))

(deftest reset!-after-swap!-updates-the-path-heap
  (let [res (run #'fx/reset-after-swap (fn [S] [(S "X")]))
        vals (map :val (remove :out (:paths res)))]
    (is (seq vals))
    (is (every? #(= 7 %) vals))))

(deftest reset-vals!-after-swap!-keeps-the-real-atom
  (let [a (atom 0)
        res (sym/run "test" (fn [] {:f #'fx/reset-vals-after-swap :args [a (sym/declare-sym "X" :bv)]}))
        ok (remove :out (:paths res))]
    (is (seq ok))
    (is (every? #(= 7 (get-in % [:heap a])) ok))
    (is (every? #(= "(bvadd #x0000000000000000 X)" (:t (first (:val %)))) ok))
    (is (zero? @a) "the real atom is untouched")))

(deftest compare-and-set!-after-swap!-compares-the-heap-value
  (let [res (run #'fx/cas-after-swap (fn [S] [(S "X")]))
        ok (remove :out (:paths res))]
    (is (= [[true "X"]] (map (fn [p] (update (:val p) 1 :t)) ok)))))

(deftest interop-on-a-symbolic-value-is-unsupported-for-its-path
  (let [res (run #'fx/parse-port (fn [S] [(S "S")]))]
    (is (= {:unsupported 1} (kinds res)))
    (is (= "interop on symbolic value" (get-in (first (:paths res)) [:out :msg])))))

(deftest a-stub-replaces-a-function
  (let [stub {'pruvo.fixture.numeric/add (fn [ctx _] (sym/value ctx 42))}
        res (sym/run "test" (fn [] {:f #'fx/add-foreign :args [(sym/declare-sym "A" :bv)]}) :stubs stub)]
    (is (= 2 (count (:paths res)))))
  (let [stub {'pruvo.fixture.numeric/add (fn [ctx _] (sym/value ctx 42))}
        res (sym/run "test" (fn [] {:f #'fx/add :args [(sym/declare-sym "A" :bv) 1]}) :stubs stub)]
    (is (= [42] (map :val (:paths res))))))

(deftest a-lazy-result-is-forced-to-the-asked-length
  (let [res (sym/run "test" (fn [] {:f #'clojure.core/iterate :args [#'inc (sym/declare-sym "X" :bv)] :force 3}))]
    (is (every? #(or (:out %) (<= (count (:val %)) 3)) (:paths res)))
    (is (some :truncated (:paths res)))))

(deftest evaluate-runs-a-form-over-declared-locals
  (let [{:keys [paths decls]} (sym/evaluate '(if (< a 10) :small :large) 'user
                                            (fn [] {'a (sym/declare-sym "a1" :bv)}))]
    (is (= [:small :large] (map :val paths)))
    (is (= [["(bvslt a1 #x000000000000000a)"] ["(not (bvslt a1 #x000000000000000a))"]] (map :pc paths)))
    (is (= [["a1" :bv]] decls))))

(deftest a-bool-sym-forks-an-if
  (let [{:keys [paths]} (sym/evaluate '(if b 1 2) 'user (fn [] {'b (sym/declare-sym "b1" :bool)}))]
    (is (= [1 2] (map :val paths)))))

(deftest every-path-of-an-unsupported-form-stays-local
  (let [{:keys [paths]} (sym/evaluate '(if (< a 0) (.toString a) a) 'user
                                      (fn [] {'a (sym/declare-sym "a1" :bv)}))]
    (is (= #{:unsupported nil} (set (map #(get-in % [:out :kind]) paths))))))

(deftest the-type-only-set-can-be-extended
  (is (contains? sym/*type-only* 'clojure.core/record?))
  (binding [sym/*type-only* (conj sym/*type-only* 'my.ns/implements?)]
    (is (contains? sym/*type-only* 'my.ns/implements?))))

(deftest primitive-minus-narrows-the-overflow-of-subtraction
  (let [sub (fn [] (sym/evaluate '(- a b) 'user (fn [] {'a (sym/declare-sym "a1" :bv) 'b (sym/declare-sym "b1" :bv)})))]
    (is (= "(or (= b1 #x8000000000000000) (bvssubo a1 b1))" (first (:pc (first (:paths (sub)))))))
    (binding [sym/*primitive-minus* true]
      (is (= "(bvssubo a1 b1)" (first (:pc (first (:paths (sub))))))))))

(deftest instance?-follows-the-box-of-a-bit-vector-sym
  (is (= [:long] (map :val (:paths (run #'fx/classify (fn [S] [(S "X")]))))))
  (is (= [:short] (map :val (:paths (run #'fx/classify (fn [S] [(assoc (S "X") :box :short)]))))))
  (is (= [:number] (map :val (:paths (run #'fx/classify (fn [S] [(assoc (S "X") :box :bigint)]))))))
  (is (= [:other] (map :val (:paths (run #'fx/classify (fn [_] [(sym/declare-sym "B" :bool)])))))))

(deftest instance?-refuses-a-mixed-box
  (let [res (run #'fx/classify (fn [S] [(assoc (S "X") :box :mixed)]))]
    (is (not-any? #(keyword? (:val %)) (:paths res)))))

(deftest int-answers-an-integer-box
  (let [res (run #'fx/pick-int (fn [S] [(assoc (S "I") :box :short)]))]
    (is (not-any? #(= "java.lang.IllegalArgumentException" (get-in % [:out :class])) (:paths res)))
    (is (some #(= :a (:val %)) (:paths res))))
  (let [res (run #'fx/pick-int (fn [S] [(assoc (S "I") :box :byte)]))]
    (is (not-any? #(= "java.lang.IllegalArgumentException" (get-in % [:out :class])) (:paths res)))))

(deftest pos-int?-and-nat-int?-are-false-for-a-bigint-box
  (doseq [f [#'fx/pos-guard #'fx/nat-guard]]
    (let [res (run f (fn [S] [(assoc (S "X") :box :bigint)]))]
      (is (= 1 (count (:paths res))))
      (is (#{::fx/not-pos-int ::fx/not-nat-int} (get-in (first (:paths res)) [:out :data :type])))))
  (let [res (run #'fx/pos-guard (fn [S] [(S "X")]))]
    (is (= 2 (count (:paths res))))))

(deftest a-branching-finally-keeps-its-branch-conditions
  (let [res (run #'fx/finally-branch (fn [S] [(S "X")]))]
    (is (= #{[["(bvsgt X #x0000000000000000)"] 11] [["(not (bvsgt X #x0000000000000000))"] 1]}
           (set (map (juxt :pc :val) (:paths res)))))))

(deftest a-one-argument-comparison-is-true
  (doseq [op '[< <= > >= ==]]
    (let [{:keys [paths]} (sym/evaluate (list 'if (list op 'a) :t :f) 'user
                                        (fn [] {'a (sym/declare-sym "a" :bv)}))]
      (is (= [:t] (map :val paths)) (str op))
      (is (not-any? #(re-find #"\(and \)" %) (mapcat :pc paths)) (str op)))))

(deftest equality-aligns-collections-that-hold-syms
  (is (= [(sym/bool "(= A #x0000000000000001)")]
         (map :val (:paths (run #'fx/eq-vec (fn [S] [(S "A")]))))))
  (is (= [(sym/bool "(and (= A #x0000000000000000) (= B #x0000000000000000))")]
         (map :val (:paths (run #'fx/eq-map (fn [S] [(S "A") (S "B")]))))))
  (is (= [(sym/bool "(not (= A #x0000000000000001))")]
         (map :val (:paths (run #'fx/neq-vec (fn [S] [(S "A")]))))))
  (is (= [false] (map :val (:paths (run #'fx/eq-vec-len (fn [S] [(S "A")])))))))

(deftest equality-refuses-sets-that-hold-syms
  (let [x (sym/bv "x")]
    (is (thrown? clojure.lang.ExceptionInfo (sym/sym-eq #{x} #{1})))
    (is (thrown? clojure.lang.ExceptionInfo (sym/sym-eq {x 1} {1 1})))
    (is (false? (sym/sym-eq [x] 1)))))

(deftest a-fn-literal-keeps-every-arity
  (let [{:keys [paths]} (sym/evaluate '((fn ([a b] (if (nil? b) :wrong-arity a)) ([a] :one)) x) 'user
                                      (fn [] {'x (sym/declare-sym "x1" :bv)}))]
    (is (= [:one] (map :val paths)))))

(deftest a-call-with-too-few-args-throws-arity-exception
  (let [{:keys [paths]} (sym/evaluate '((fn [a b] (if (nil? b) :ok-nil a)) x) 'user
                                      (fn [] {'x (sym/declare-sym "x1" :bv)}))]
    (is (= ["clojure.lang.ArityException"] (map #(get-in % [:out :class]) paths)))
    (is (= [:throw] (map #(get-in % [:out :kind]) paths)))))

(deftest source-index-refuses-read-eval-forms
  (let [root (doto (java.io.File/createTempFile "pruvo-src" "") (.delete) (.mkdirs))
        f (java.io.File. root "pruvo_read_eval_probe/evil.clj")]
    (.mkdirs (.getParentFile f))
    (spit f "(ns pruvo-read-eval-probe.evil)\n(defn f [x] #=(clojure.core/println \"READ-EVAL RAN\") x)\n")
    (create-ns 'pruvo-read-eval-probe.evil)
    (try
      (binding [sym/*src-root* (str root)]
        (sym/clear-index!)
        (let [out (with-out-str
                    (is (thrown? Exception (sym/defn-of 'pruvo-read-eval-probe.evil 'f))))]
          (is (not (str/includes? out "READ-EVAL RAN")))))
      (finally
        (sym/clear-index!)
        (remove-ns 'pruvo-read-eval-probe.evil)))))

(deftest a-symbolic-key-looks-up-a-map-whose-values-are-symbolic
  (let [res (run #'fx/pick-sym (fn [S] [(S "K") (S "A") (S "B")]))
        vals (set (map #(let [v (:val %)] (if (sym/sym? v) (:t v) v)) (:paths res)))]
    (is (= {:value 3} (kinds res)))
    (is (= #{"A" "B" nil} vals)))
  (let [res (run #'fx/has-sym (fn [S] [(S "K") (S "A")]))
        [p & more] (:paths res)]
    (is (nil? more))
    (is (= :bool (:sort (:val p))) "contains? answers a Bool term over the key")))

(deftest a-symbolic-key-or-element-stored-in-a-collection-is-unsupported
  (is (= {:unsupported 1} (kinds (run #'fx/assoc-key (fn [S] [(S "K")])))))
  (is (= {:unsupported 1} (kinds (run #'fx/set-has (fn [S] [(S "A")]))))))
