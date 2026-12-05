;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.selftest
  "Differential check of the executor's primitives against the real
   functions. Each case is a form over the locals a, b and c. The executor
   runs it once with Syms for its symbolic locals; for every input tuple the
   solver evaluates each path's condition and value under that assignment,
   and the result is compared with the real call of the same form, compiled
   once as a fn with eval. Boxing passes feed the real call Integer, Short,
   Byte, BigInt and Double boxes of the same values, while the model always
   reads a Long.

   A defect is an input whose model answer is not exactly one path; a long
   mismatch is an input where the model and the real call on Longs
   disagree."
  (:require [clojure.math :as math]
            [clojure.string :as str]
            [pruvo.smt :as smt]
            [pruvo.solver :as solver]
            [pruvo.symbolic :as sym]))

(def ^:private MIN Long/MIN_VALUE)
(def ^:private MAX Long/MAX_VALUE)

(def boundaries
  "The long values every one- and two-local case is checked at, pairwise."
  [MIN (inc MIN) -4294967296 -2147483649 -2147483648 -3037000500 -3037000499 -1000000 -101 -100
   -2 -1 0 1 2 100 101 1000000 3037000499 3037000500 2147483647 2147483648 4294967296 (dec MAX) MAX])

(def small-boundaries
  "The long values three-local cases are checked at, triple-wise."
  [MIN (inc MIN) -2147483648 -1 0 1 2 2147483647 (dec MAX) MAX])

(defn- rlong
  [^java.util.Random rnd]
  (case (.nextInt rnd 4)
    0 (.nextLong rnd)
    1 (- (.nextInt rnd 2001) 1000)
    2 (unchecked-add (long (nth boundaries (.nextInt rnd (count boundaries)))) (long (- (.nextInt rnd 5) 2)))
    3 (long (* (.nextGaussian rnd) 4e9))))

(defn tuples
  "The input tuples of a case whose locals have the sorts: the boundary
   cross product (or with :small the small one) plus random tuples."
  [sorts {:keys [seed random small] :or {seed 42 random 300}}]
  (let [rnd (java.util.Random. (long seed))
        big (if small small-boundaries boundaries)
        dom (fn [s xs] (if (= s :bool) [true false] xs))]
    (distinct
     (concat
      (case (count sorts)
        0 [[]]
        1 (for [x (dom (first sorts) big)] [x])
        2 (for [x (dom (first sorts) big) y (dom (second sorts) big)] [x y])
        3 (for [x (dom (nth sorts 0) small-boundaries) y (dom (nth sorts 1) small-boundaries)
                z (dom (nth sorts 2) small-boundaries)]
            [x y z]))
      (repeatedly random (fn [] (mapv #(if (= % :bool) (.nextBoolean rnd) (rlong rnd)) sorts)))))))

;; ---------------------------------------------------------------- cases
;; {:id kw :form f :syms [[local sort] ..]}; locals not in :syms are absent

(defn- c2
  [op]
  {:id (keyword (str op)) :form (list (symbol "clojure.core" op) 'a 'b) :syms [['a :bv] ['b :bv]]})

(defn- c1
  [op]
  {:id (keyword (str op "-1")) :form (list (symbol "clojure.core" op) 'a) :syms [['a :bv]]})

(defn- c3
  [op]
  {:id (keyword (str op "-3")) :form (list (symbol "clojure.core" op) 'a 'b 'c) :syms [['a :bv] ['b :bv] ['c :bv]]})

(def ^:private divisors [MIN -2147483648 -100 -7 -2 -1 1 2 7 100 1000000 2147483647 MAX])

(def cases
  "Every self-test case."
  (vec
   (concat
    (map c2 ["+" "-" "*" "unchecked-add" "unchecked-subtract" "unchecked-multiply" "quot" "rem"
             "min" "max" "<" "<=" ">" ">=" "==" "=" "not="])
    (map c1 ["-" "inc" "dec" "unchecked-inc" "unchecked-dec" "unchecked-negate" "zero?" "pos?" "neg?"
             "pos-int?" "nat-int?" "long" "boolean" "int?" "integer?" "number?" "nil?" "some?" "map?" "coll?"
             "double?" "string?"])
    (map c3 ["+" "*" "-" "min" "max" "<" "<=" "==" ">"])
    [{:id :plus-0 :form '(+) :syms []}
     {:id :times-0 :form '(*) :syms []}
     {:id :not-bool :form '(not a) :syms [['a :bool]]}
     {:id :boolean-bool :form '(boolean a) :syms [['a :bool]]}
     {:id :if-bv :form '(if a 1 2) :syms [['a :bv]]}
     {:id :if-bool :form '(if a 1 2) :syms [['a :bool]]}
     {:id :and-bv :form '(and a 5) :syms [['a :bv]]}
     {:id :eq-bool-bool :form '(= a b) :syms [['a :bool] ['b :bool]]}
     {:id :eq-bv-bool :form '(= a b) :syms [['a :bv] ['b :bool]]}
     {:id :eq-bv-true :form '(= a true) :syms [['a :bv]]}
     {:id :eq-bv-nil :form '(= a nil) :syms [['a :bv]]}
     {:id :eq-bv-kw :form '(= a :k) :syms [['a :bv]]}
     {:id :eq-bv-1.0 :form '(= a 1.0) :syms [['a :bv]]}
     {:id :eq-bv-1N :form '(= a 1N) :syms [['a :bv]]}
     {:id :eq-bv-int1 :form '(= a (int 1)) :syms [['a :bv]]}
     {:id :eq-bv-100 :form '(= a 100) :syms [['a :bv]]}
     {:id :noteq-bv-1N :form '(not= a 1N) :syms [['a :bv]]}
     {:id :lt-bv-1.5 :form '(< a 1.5) :syms [['a :bv]]}
     {:id :lteq-mixed :form '(<= 0 a 100) :syms [['a :bv]]}
     {:id :plus-bv-1.5 :form '(+ a 1.5) :syms [['a :bv]]}
     {:id :plus-bv-1N :form '(+ a 1N) :syms [['a :bv]]}
     {:id :min-bv-1.5 :form '(min a 1.5) :syms [['a :bv]]}
     {:id :contains-set :form '(contains? #{1 100 -1} a) :syms [['a :bv]]}
     {:id :contains-map :form '(contains? {1 :x 2147483648 :y} a) :syms [['a :bv]]}
     {:id :contains-set-1N :form '(contains? #{1N 5} a) :syms [['a :bv]]}
     {:id :contains-set-int :form (list 'contains? #{(int 7) 9} 'a) :syms [['a :bv]]}
     {:id :contains-set-1.0 :form '(contains? #{1.0 5} a) :syms [['a :bv]]}
     {:id :contains-vec :form '(contains? [10 20 30] a) :syms [['a :bv]]}
     {:id :contains-empty :form '(contains? #{} a) :syms [['a :bv]]}
     {:id :get-set :form '(get #{1 5} a) :syms [['a :bv]]}
     {:id :get-map :form '(get {1 :x 5 :y} a) :syms [['a :bv]]}
     {:id :mod :form '(mod a b) :syms [['a :bv] ['b :bv]]}
     {:id :abs :form '(abs a) :syms [['a :bv]]}
     {:id :bit-and :form '(bit-and a b) :syms [['a :bv] ['b :bv]]}
     {:id :compare :form '(compare a b) :syms [['a :bv] ['b :bv]]}
     {:id :even? :form '(even? a) :syms [['a :bv]]}
     {:id :int-cast :form '(int a) :syms [['a :bv]]}
     {:id :max-key :form '(max a b 0) :syms [['a :bv] ['b :bv]]}
     {:id :bit-or :form '(bit-or a b) :syms [['a :bv] ['b :bv]]}
     {:id :bit-xor :form '(bit-xor a b) :syms [['a :bv] ['b :bv]]}
     {:id :bit-and-3 :form '(bit-and a b c) :syms [['a :bv] ['b :bv] ['c :bv]]}
     {:id :bit-xor-3 :form '(bit-xor a b c) :syms [['a :bv] ['b :bv] ['c :bv]]}
     {:id :bit-not :form '(bit-not a) :syms [['a :bv]]}
     {:id :bit-and-not :form '(bit-and-not a b) :syms [['a :bv] ['b :bv]]}
     {:id :bit-shift-left :form '(bit-shift-left a b) :syms [['a :bv] ['b :bv]]}
     {:id :bit-shift-right :form '(bit-shift-right a b) :syms [['a :bv] ['b :bv]]}
     {:id :unsigned-bit-shift-right :form '(unsigned-bit-shift-right a b) :syms [['a :bv] ['b :bv]]}
     {:id :bit-test :form '(bit-test a b) :syms [['a :bv] ['b :bv]]}
     {:id :odd? :form '(odd? a) :syms [['a :bv]]}
     {:id :compare-lit :form '(compare a 100) :syms [['a :bv]] :int true}
     {:id :mod-by-7 :form '(mod a -7) :syms [['a :bv]]}
     {:id :unchecked-int :form '(unchecked-int a) :syms [['a :bv]] :int true}
     {:id :saturating-sub :form '(let [d (unchecked-subtract a b)] (if (neg? (bit-and (bit-xor a b) (bit-xor a d))) (if (neg? a) Long/MIN_VALUE Long/MAX_VALUE) d)) :syms [['a :bv] ['b :bv]]}
     {:id :eq-bv-short1 :form '(= a (short 1)) :syms [['a :bv]]}
     {:id :eq-bv-hugeN :form '(= a 10000000000000000000N) :syms [['a :bv]]}
     {:id :eq-bv-biginteger :form (list '= 'a (java.math.BigInteger/valueOf -5)) :syms [['a :bv]]}
     {:id :eq-bv-1M :form '(= a 1M) :syms [['a :bv]]}
     {:id :contains-set-hugeN :form '(contains? #{10000000000000000000N 3} a) :syms [['a :bv]]}
     {:id :contains-map-1N :form '(contains? {1N :x 2 :y} a) :syms [['a :bv]]}
     {:id :get-map-default :form '(get {1 :x 5 :y} a :none) :syms [['a :bv]]}
     {:id :get-map-1N :form '(get {1N :x :k :y} a) :syms [['a :bv]]}
     {:id :get-set-1N :form '(get #{1N 7} a) :syms [['a :bv]]}
     {:id :get-vec :form '(get [:p :q :r] a) :syms [['a :bv]]}
     {:id :get-vec-default :form '(get [:p :q] a :none) :syms [['a :bv]]}
     {:id :find-map :form '(find {1 :x 2147483648 :y} a) :syms [['a :bv]]}
     {:id :map-as-fn :form '({1 :x 5 :y} a) :syms [['a :bv]]}
     {:id :set-as-fn :form '(#{1 5} a) :syms [['a :bv]]}
     {:id :contains-vec-empty :form '(contains? [] a) :syms [['a :bv]]}]
    (for [d divisors op ["quot" "rem"]]
      {:id (keyword (str op "-by-" d)) :form (list (symbol "clojure.core" op) 'a d) :syms [['a :bv]]})
    (for [d [0 MIN -1 1 MAX] op ["quot" "rem"]]
      {:id (keyword (str op "-of-" d)) :form (list (symbol "clojure.core" op) d 'a) :syms [['a :bv]]}))))

;; ---------------------------------------------------------------- symbolic side

(defn sym-run
  "The paths of a case's form, its Syms named after the locals and the run
   number k."
  [{:keys [form syms]} k]
  (let [r (sym/evaluate form 'user
                        (fn [] (into {} (for [[l s] syms]
                                          [l (sym/declare-sym (str (name l) "_c" k) s)]))))]
    (assoc r :k k)))

(defn- case-script
  "Declarations and define-funs for one run: p_k_i the path condition and
   v_k_i the value term of path i when it is a Sym."
  [{:keys [k paths decls]}]
  (concat
   (smt/declarations decls)
   (mapcat (fn [i r]
             (concat [(str "(define-fun p_" k "_" i " () Bool " (if (seq (:pc r)) (apply sym/app "and" "true" (:pc r)) "true") ")")]
                     (when (and (contains? r :val) (sym/sym? (:val r)))
                       [(str "(define-fun v_" k "_" i " () " (smt/sort-name (:sort (:val r))) " " (:t (:val r)) ")")])))
           (range) paths)))

(defn- names-of
  [{:keys [k paths]}]
  (mapcat (fn [i r] (cons (str "p_" k "_" i) (when (and (contains? r :val) (sym/sym? (:val r))) [(str "v_" k "_" i)])))
          (range) paths))

(defn- input-block
  [{:keys [k locals] :as run} j syms tup]
  (concat [(str "(echo \"in " k " " j "\")") "(push 1)"]
          (for [[[l _] x] (map vector syms tup)] (str "(assert (= " (:t (locals l)) " " (sym/lit x) "))"))
          ["(check-sat)" (str "(get-value (" (str/join " " (names-of run)) "))") "(pop 1)"]))

(defn parse-answers
  "{[k j] {:status s :values {name value}}} from the solver's output."
  [out]
  (into {}
        (for [b (rest (str/split (or out "") #"\"?in "))
              :let [[hdr & _] (str/split-lines b)
                    [k j] (map parse-long (str/split (str/replace hdr "\"" "") #" "))
                    status (first (filter #{"sat" "unsat" "unknown"} (map str/trim (str/split-lines b))))
                    vals (into {} (for [[_ n x] (re-seq #"\(([pv]_[0-9]+_[0-9]+) (true|false|#x[0-9a-f]+|#b[01]+)\)" b)]
                                    [n (cond (= x "true") true
                                             (= x "false") false
                                             :else (smt/bv-value (subs x 1 2) (subs x 2)))]))]]
          [[k j] {:status status :values vals}])))

;; ---------------------------------------------------------------- real side

(defn real-fn
  "The case's form compiled as a fn of its symbolic locals."
  [{:keys [form syms]}]
  (binding [*ns* (the-ns 'user)]
    (eval (list 'fn (mapv first syms) form))))

(defn- real
  [f args]
  (try (let [x (apply f args)] {:val x :class (some-> x class .getName)})
       (catch ArithmeticException e {:ex "java.lang.ArithmeticException" :msg (ex-message e)})
       (catch Throwable e {:ex (.getName (class e)) :msg (ex-message e)})))

(def boxings
  "How each boxing pass boxes a long input, ::skip when it does not fit."
  {:long identity
   :integer #(if (and (int? %) (<= Integer/MIN_VALUE % Integer/MAX_VALUE)) (int %) ::skip)
   :short #(if (and (int? %) (<= Short/MIN_VALUE % Short/MAX_VALUE)) (short %) ::skip)
   :byte #(if (and (int? %) (<= Byte/MIN_VALUE % Byte/MAX_VALUE)) (byte %) ::skip)
   :bigint #(if (int? %) (bigint %) ::skip)
   :double #(if (and (int? %) (<= (- (bit-shift-left 1 53)) % (bit-shift-left 1 53))) (double %) ::skip)})

;; ---------------------------------------------------------------- comparison

(defn model-outcome
  "The outcome of the one path whose condition holds, or the defect."
  [{:keys [k paths]} {:keys [status values]}]
  (if (not= status "sat")
    {:defect :input-unsat :status status}
    (let [live (keep-indexed (fn [i r] (when (true? (values (str "p_" k "_" i))) [i r])) paths)]
      (cond (empty? live) {:defect :no-path}
            (> (count live) 1) {:defect :overlapping-paths :paths (mapv first live)}
            :else (let [[i r] (first live)]
                    (cond (:out r) {:out (:kind (:out r)) :path i :msg (:msg (:out r))}
                          (sym/sym? (:val r)) {:val (values (str "v_" k "_" i)) :sort (:sort (:val r)) :path i}
                          :else {:val (:val r) :concrete true :path i}))))))

(defn- ex-ok?
  [int-result? r]
  (or (= "java.lang.ArithmeticException" (:ex r))
      (and int-result? (= "java.lang.IllegalArgumentException" (:ex r)))))

(defn agree?
  "Whether the model outcome m and the real outcome r on Longs agree. With
   int-result? the real form answers an Integer (int, unchecked-int), and
   the JVM's int cast refuses a long outside the int range with
   IllegalArgumentException."
  [int-result? m r]
  (cond (:defect m) false
        (:out m) (case (:out m)
                   (:overflow :divide-by-zero) (ex-ok? int-result? r)
                   false)
        (:ex r) false
        (= :bool (:sort m)) (= (:val m) (:val r))
        (= :bv (:sort m)) (and (number? (:val r)) (== (:val m) (:val r))
                               (contains? (if int-result? #{"java.lang.Long" "java.lang.Integer"} #{"java.lang.Long"}) (:class r)))
        :else (= (:val m) (:val r))))

(defn num-agree?
  "Value agreement without requiring the Long class, for boxing passes."
  [int-result? m r]
  (cond (:defect m) false
        (:out m) (ex-ok? int-result? r)
        (:ex r) false
        (= :bool (:sort m)) (= (:val m) (:val r))
        (= :bv (:sort m)) (and (number? (:val r)) (== (:val m) (:val r)))
        :else (= (:val m) (:val r))))

(defn- int-result?
  [c]
  (boolean (or (:int c) (#{:int-cast :compare} (:id c)))))

(defn run-case
  "Checks one case with the solver; options as for tuples, plus
   :timeout-ms for the solver."
  [c k solver-name opts]
  (let [run (try (sym-run c k) (catch Throwable e {:error (str (.getName (class e)) ": " (ex-message e))}))]
    (if (:error run)
      {:id (:id c) :form (pr-str (:form c)) :error (:error run)}
      (let [ir? (int-result? c)
            sorts (mapv second (:syms c))
            tups (vec (tuples sorts opts))
            unsupported (filter #(= :unsupported (get-in % [:out :kind])) (:paths run))
            script (str/join "\n" (concat ["(set-option :produce-models true)" "(set-logic QF_BV)"]
                                          (case-script run)
                                          (mapcat (fn [j t] (input-block run j (:syms c) t)) (range) tups)
                                          ["(exit)"]))
            ans (solver/solve solver-name script opts)
            answers (parse-answers (:raw ans))
            f (real-fn c)
            rows (vec (for [[j t] (map-indexed vector tups)]
                        {:in t :model (model-outcome run (answers [(:k run) j]))
                         :real (into {} (for [[bx g] boxings
                                              :let [args (mapv (fn [[_ s] x] (if (= s :bool) x (g x))) (:syms c) t)]
                                              :when (not-any? #{::skip} args)]
                                          [bx (real f args)]))}))
            mism (fn [bx pred] (vec (for [r rows :let [rr (get-in r [:real bx])]
                                          :when (and rr (not (pred ir? (:model r) rr)))]
                                      {:in (:in r) :model (:model r) :real rr})))]
        {:id (:id c) :form (pr-str (:form c)) :paths (count (:paths run))
         :path-kinds (frequencies (map #(or (get-in % [:out :kind]) :value) (:paths run)))
         :unsupported (vec (distinct (map #(get-in % [:out :msg]) unsupported)))
         :inputs (count tups) :solver-ms (math/round (:ms ans)) :solver-exit (:exit ans)
         :defects (count (filter #(get-in % [:model :defect]) rows))
         :long-mismatch (mism :long agree?)
         :box-mismatch (into {} (for [bx [:integer :short :byte :bigint :double]
                                      :let [ms (mism bx num-agree?)]]
                                  [bx {:checked (count (filter #(get-in % [:real bx]) rows)) :mismatch (count ms)
                                       :examples (vec (take 3 ms))}]))}))))

(defn run-cases
  "Checks the cases (every case by default, or those whose ids :only names)
   with the solver and returns one result per case."
  ([solver-name] (run-cases solver-name {}))
  ([solver-name {:keys [only] :as opts}]
   (vec (for [[k c] (map-indexed vector cases)
              :when (or (nil? only) (contains? (set only) (:id c)))]
          (run-case c (inc k) solver-name opts)))))

(defn- row
  [c]
  {:id (:id c) :defects (:defects c 0) :long-mismatch (count (:long-mismatch c))
   :unsupported (count (:unsupported c)) :inputs (:inputs c)})

(defn compare-runs
  "Every case whose defects, long mismatches or unsupported forms differ
   between a recorded and a fresh run."
  [recorded fresh]
  (let [rd #(into {} (map (juxt :id row)) %)
        f (rd fresh) r (rd recorded)]
    (vec (for [k (sort-by str (distinct (concat (keys f) (keys r))))
               :let [a (r k) b (f k)]
               :when (not= (dissoc a :inputs) (dissoc b :inputs))]
           {:id k :recorded a :fresh b}))))
