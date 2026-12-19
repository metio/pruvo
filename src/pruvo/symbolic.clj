;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.symbolic
  "Symbolic execution of real Clojure source over 64-bit bit-vectors.

   The executor reads the source of the functions it enters from a source
   root, so it follows the code as written. It unrolls loop/recur up to a
   bound, enters protocol methods of records read from source, models
   symbolic record values, models iterate/map/rest as bounded lazy
   sequences, and records each form it has no semantics for as an
   :unsupported outcome of that path only.

   Values are concrete Clojure values or Sym records, a sort (:bv or :bool)
   and an SMT-LIB term. A bit-vector Sym may carry :box, the class of the
   boxed integer it stands for (:long when absent). Evaluation returns a
   vector of results, one per path: {:pc [bool terms] :heap {atom value}
   :val v} or {:pc .. :heap .. :out {:kind ..}}. The path conditions go to
   pruvo.smt, which asks a solver which of them are satisfiable.

   Constants and interop calls go through eval at run time, so the executor
   runs on the JVM and under babashka and not in a GraalVM native image."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]))

(defrecord Sym [sort t])

(defn sym?
  "Whether x is a symbolic value."
  [x]
  (instance? Sym x))

(defn box-of
  "The box of an integer value or bit-vector Sym: :long, :integer, :short,
   :byte, :bigint or :biginteger, nil for anything else. Arithmetic results
   are fresh Syms and so Longs, as Clojure's Numbers ops answer; bindings
   and collections keep the object and with it the box."
  [x]
  (cond (sym? x) (or (:box x) :long)
        (instance? Long x) :long
        (instance? Integer x) :integer
        (instance? Short x) :short
        (instance? Byte x) :byte
        (instance? clojure.lang.BigInt x) :bigint
        (instance? java.math.BigInteger x) :biginteger
        :else nil))

(def box-classes
  "The class of the integer a bit-vector Sym of each box stands for."
  {:long Long :integer Integer :short Short :byte Byte
   :bigint clojure.lang.BigInt :biginteger java.math.BigInteger})

(defn sym-class
  "The class of the value a Sym stands for: Boolean for a Bool, the class
   of its box for a bit-vector. A :mixed box names no class, so it is
   refused."
  [x]
  (if (= :bool (:sort x))
    Boolean
    (or (box-classes (box-of x))
        (throw (ex-info "class of a bit-vector box unknown" {::internal true :box (box-of x)})))))

(defn vec-key-integer?
  "Whether APersistentVector accepts the key as an index (Util.isInteger:
   Integer, Long, BigInt, BigInteger); Short and Byte are refused."
  [x]
  (case (box-of x)
    (:long :integer :bigint :biginteger) true
    (:short :byte) false
    (throw (ex-info "box of a vector key unknown" {::internal true :box (box-of x)}))))

(defn bv
  "A bit-vector Sym over the SMT-LIB term t."
  [t]
  (->Sym :bv t))

(defn bool
  "A Bool Sym over the SMT-LIB term t."
  [t]
  (->Sym :bool t))

(def ^:dynamic *decls*
  "An atom holding the [name sort] declarations of the current run."
  nil)

(def ^:dynamic *stubs*
  "Functions replaced by symbolic models: {fn-symbol (fn [ctx args] results)}."
  {})

(def ^:dynamic *src-root*
  "The directory the executor reads namespace sources from."
  nil)

(def ^:dynamic *steps*
  "An atom counting the function applications of the current run."
  nil)

(def ^:dynamic *heap-atoms*
  "The atoms whose current value lives in the path heap."
  (atom #{}))

(def ^:dynamic *unroll*
  "How many times a loop may recur before its path ends in :unroll-bound."
  8)

(def ^:dynamic *stats*
  "An atom counting the messages of :unsupported outcomes, or nil."
  nil)

(def ^:dynamic *primitive-minus*
  "When true, checked - is modelled as the primitive minus(long,long), which
   overflows only on a true overflow. Clojure's boxed minus computes
   add(x, negate(y)) and so throws for every x when y is Long/MIN_VALUE;
   false, the default, models that wider rule, which is the sound one for
   boxed arguments."
  false)

(def ^:dynamic *type-only*
  "Functions that look only at the type of their argument, so a real call on
   a record whose atom lives in the heap is sound. A caller adds its own
   type predicates, such as a protocol check, by binding this set."
  '#{clojure.core/satisfies? clojure.core/record? clojure.core/class clojure.core/type})

(defn closure?
  "Whether x is a closure the executor built from a fn form."
  [x]
  (and (map? x) (not (sym? x)) (contains? x ::closure)))

(defn lseq?
  "Whether x is a bounded lazy-sequence model."
  [x]
  (and (map? x) (not (sym? x)) (contains? x ::lseq)))

(defn sym-record?
  "Whether x is a symbolic stand-in for a record."
  [x]
  (and (map? x) (some? (::record (meta x)))))

(defn symbolic?
  "Whether a real call on x could see an opaque Sym, a closure, a lazy
   model, or an atom whose current value lives in the path heap."
  [x]
  (cond (or (sym? x) (closure? x) (lseq? x) (sym-record? x)
            (and (map? x) (contains? x ::opaque))) true
        (instance? clojure.lang.IAtom x) (contains? @*heap-atoms* x)
        (map? x) (boolean (or (some symbolic? (keys x)) (some symbolic? (vals x))))
        (coll? x) (boolean (some symbolic? x))
        :else false))

(defn- heap-atom?
  "Whether a is an atom whose current value lives in the path heap of ctx."
  [ctx a]
  (and (instance? clojure.lang.IAtom a)
       (or (contains? @*heap-atoms* a) (contains? (:heap ctx) a))))

(defn declare-sym
  "Adds the declaration of an input named n to the current run and returns
   its Sym."
  [n sort]
  (swap! *decls* conj [n sort])
  (->Sym sort n))

(defn fresh
  "A Sym of the given sort with a new name built from prefix."
  [prefix sort]
  (declare-sym (str prefix "_" (count @*decls*)) sort))

(defn lit
  "The SMT-LIB literal of a Sym, boolean or integer value."
  [x]
  (cond (sym? x) (:t x)
        (boolean? x) (if x "true" "false")
        (int? x) (format "#x%016x" (long x))
        :else (throw (ex-info "no SMT literal" {::internal true :value (pr-str x)}))))

(defn as-bool
  "The SMT-LIB term of a value used as a test."
  [x]
  (cond (sym? x) (if (= :bool (:sort x))
                   (:t x)
                   (throw (ex-info "bv used as test" {::internal true})))
        :else (if x "true" "false")))

(defn ->bv
  "A bit-vector Sym for a value used as a long."
  [x]
  (cond (sym? x) (do (when (not= :bv (:sort x))
                       (throw (ex-info "bool used as number" {::internal true})))
                     (when (= :bigint (:box x))
                       (throw (ex-info "arithmetic on a BigInt box is unmodelled" {::internal true})))
                     x)
        (int? x) (bv (lit x))
        :else (throw (ex-info "not a long" {::internal true :x (pr-str x)}))))

(defn app
  "The SMT-LIB application of op to args."
  [op & args]
  (str "(" op " " (str/join " " args) ")"))

(defn emap
  "Eager mapcat, so an exception surfaces inside the try of the form that
   caused it rather than when the top-level result is realised."
  [f coll]
  (into [] (mapcat f) coll))

;; ---------------------------------------------------------------- source index

(defn ns-file
  "The source file of a namespace under *src-root*."
  [ns-sym]
  (io/file *src-root* (str (-> (name ns-sym) (str/replace "-" "_") (str/replace "." "/")) ".clj")))

(def ^:private index-cache (atom {}))

(defn clear-index!
  "Forgets every namespace index read so far, so changed sources are read
   again."
  []
  (reset! index-cache {}))

(defn- read-forms
  "Every top-level form of the namespace's file under *src-root*. The root may
   never have been loaded, so #= forms are refused rather than evaluated."
  [ns-sym]
  (let [nsobj (the-ns ns-sym)]
    (binding [*ns* nsobj
              *read-eval* false]
      (with-open [r (java.io.PushbackReader. (io/reader (ns-file ns-sym)))]
        (doall (take-while #(not= ::eof %) (repeatedly #(read {:eof ::eof :read-cond :allow} r))))))))

(defn ns-index
  "{:defns {name [[params body] ..]} :records {Name {:fields [..] :methods {m [params body]}}}}
   read from the namespace's file with *ns* bound so ::kw and aliases resolve."
  [ns-sym]
  (or (@index-cache [*src-root* ns-sym])
      (let [forms (if (.exists ^java.io.File (ns-file ns-sym)) (read-forms ns-sym) [])
            defns (into {}
                        (for [f forms
                              :when (and (seq? f) (#{'defn 'defn-} (first f)))
                              :let [[_ nm & more] f
                                    more (drop-while #(or (string? %) (map? %)) more)
                                    arities (if (vector? (first more)) [more] more)]]
                          [nm (vec (for [[params & body] arities] [params body]))]))
            records (into {}
                          (for [f forms
                                :when (and (seq? f) (= 'defrecord (first f)))
                                :let [[_ nm fields & impls] f]]
                            [(name nm) {:fields fields
                                        :methods (into {} (for [m impls :when (seq? m)
                                                                :let [[mn params & body] m]]
                                                            [(name mn) [params body]]))}]))
            idx {:defns defns :records records}]
        (swap! index-cache assoc [*src-root* ns-sym] idx)
        idx)))

(defn defn-of
  "The arities of a function defined in a namespace's source, or nil."
  [ns-sym nm]
  (get-in (ns-index ns-sym) [:defns nm]))

(defn type-name
  "The full name of a type, the same on the JVM (a Class) and on babashka
   (a sci type whose str is its name)."
  [t]
  (if (instance? Class t) (.getName ^Class t) (str t)))

(defn simple-name
  "The name of a type without its package."
  [t]
  (let [n (type-name t)] (subs n (inc (.lastIndexOf ^String n ".")))))

(defn record-id
  "[ns-sym simple-name] of a record value, concrete or symbolic."
  [x]
  (cond (sym-record? x) (::record (meta x))
        (and (record? x) (not (sym? x)))
        (let [cn (type-name (type x)) i (.lastIndexOf ^String cn ".")]
          [(symbol (str/replace (subs cn 0 i) "_" "-")) (subs cn (inc i))])
        :else nil))

;; ---------------------------------------------------------------- primitives

(defn- ovf
  [op a b]
  (app ({"bvadd" "bvsaddo" "bvsub" "bvssubo" "bvmul" "bvsmulo"} op) a b))

(defn fork
  "Results for the branches [[cond-term ctx-fn] ..], each with its condition
   added to the path condition."
  [ctx branches]
  (vec (for [[c f] branches]
         (f (update ctx :pc conj c)))))

(defn value
  "The single result of ctx with value v."
  [ctx v]
  [(assoc ctx :val v)])

(defn- checked-op
  [op ctx a b]
  (let [a (->bv a) b (->bv b)
        o (ovf op (:t a) (:t b))
        o (if (and (= op "bvsub") (not *primitive-minus*))
            (app "or" (app "=" (:t b) (lit Long/MIN_VALUE)) o)
            o)]
    (fork ctx [[o #(assoc % :out {:kind :overflow :op op})]
               [(app "not" o) #(assoc % :val (bv (app op (:t a) (:t b))))]])))

(defn- fold-checked
  [op ctx args]
  (reduce (fn [rs x]
            (emap (fn [r] (if (:out r) [r] (checked-op op (dissoc r :val) (:val r) x))) rs))
          [(assoc ctx :val (first args))] (rest args)))

(defn- cmp
  "A chain of op over args. A single argument compares nothing, and Clojure
   answers true without looking at it."
  [op args]
  (if (next args)
    (let [pairs (partition 2 1 (map ->bv args))]
      (bool (if (= 1 (count pairs))
              (let [[a b] (first pairs)] (app op (:t a) (:t b)))
              (apply app "and" (for [[a b] pairs] (app op (:t a) (:t b)))))))
    true))

(defn- div-op
  [smt-op]
  (fn [ctx a b]
    (let [a (->bv a) b (->bv b) z (app "=" (:t b) (lit 0))]
      (if (and (re-matches #"#x[0-9a-f]{16}" (:t b)) (not= (:t b) (lit 0)))
        (value ctx (bv (app smt-op (:t a) (:t b))))
        (fork ctx [[z #(assoc % :out {:kind :divide-by-zero})]
                   [(app "not" z) #(assoc % :val (bv (app smt-op (:t a) (:t b))))]])))))

(defn as-long
  "The long an integer value of any box equals under Clojure's =, or nil:
   Long, Integer, Short, Byte, BigInt and BigInteger within the long range.
   Doubles, floats, decimals and ratios never equal a long."
  [x]
  (when (and (integer? x) (<= Long/MIN_VALUE x Long/MAX_VALUE)) (long x)))

(defn- all-eq
  "The conjunction of Bool Sym or boolean answers: false as soon as one is
   false, true when every one is true."
  [es]
  (cond (some false? es) false
        :else (let [ts (map :t (remove true? es))]
                (case (count ts)
                  0 true
                  1 (bool (first ts))
                  (bool (apply app "and" ts))))))

(defn- plain-map?
  [x]
  (and (map? x) (not (sym? x)) (not (closure? x)) (not (lseq? x)) (not (sym-record? x))
       (not (contains? x ::opaque))))

(declare sym-eq)

(defn- coll-eq
  "= of two values at least one of which is a collection holding Syms:
   aligned element by element when both have the same shape, false when
   their kinds can never be equal under Clojure's =."
  [a b]
  (cond (and (sequential? a) (sequential? b) (not (lseq? a)) (not (lseq? b)))
        (if (= (count a) (count b)) (all-eq (map sym-eq a b)) false)

        (and (plain-map? a) (plain-map? b))
        (cond (or (some symbolic? (keys a)) (some symbolic? (keys b)))
              (throw (ex-info "= of maps with symbolic keys" {::internal true}))
              (or (not= (record? a) (record? b))
                  (and (record? a) (not= (class a) (class b)))
                  (not= (set (keys a)) (set (keys b))))
              false
              :else (all-eq (for [k (keys a)] (sym-eq (get a k) (get b k)))))

        (or (set? a) (set? b))
        (throw (ex-info "= of sets holding symbolic values" {::internal true}))

        (or (and (not (coll? b)) (not (symbolic? b)))
            (and (not (coll? a)) (not (symbolic? a))))
        false

        :else (throw (ex-info "= of symbolic collections unmodelled" {::internal true}))))

(defn sym-eq
  "= of two values, either of which may be a Sym or a collection holding
   Syms: a Bool Sym, or a boolean when the answer does not depend on the
   inputs."
  [a b]
  (cond (and (sym? a) (sym? b)) (if (= (:sort a) (:sort b)) (bool (app "=" (:t a) (:t b))) false)
        (sym? a) (cond (and (= :bv (:sort a)) (as-long b)) (bool (app "=" (:t a) (lit (as-long b))))
                       (and (= :bool (:sort a)) (boolean? b)) (bool (app "=" (:t a) (lit b)))
                       :else false)
        (sym? b) (sym-eq b a)
        (or (symbolic? a) (symbolic? b)) (coll-eq a b)
        :else (= a b)))

(defn- minmax
  [op]
  (fn [ctx & xs]
    ;; min and max answer one of their arguments, box included; with
    ;; arguments of different boxes the result's box is :mixed, which a
    ;; box-sensitive operation refuses to guess.
    (let [boxes (distinct (map box-of xs))
          r (reduce (fn [a b] (let [a (->bv a) b (->bv b)]
                                (bv (app "ite" (app op (:t a) (:t b)) (:t a) (:t b)))))
                    xs)]
      (value ctx (cond (= [:long] boxes) r
                       (= 1 (count boxes)) (assoc r :box (first boxes))
                       :else (assoc r :box :mixed))))))

(defn- fixed-int?
  "Whether a bit-vector Sym satisfies int?, which holds for the fixed-width
   boxes alone; a :mixed box may or may not, so it is refused."
  [x]
  (case (box-of x)
    (:long :integer :short :byte) true
    (:bigint :biginteger) false
    (throw (ex-info "int? of a bit-vector box unknown" {::internal true :box (box-of x)}))))

(def sym-type-preds
  "Type predicates answered for a Sym: a bit-vector stands for an integer of
   its box, a Bool for a Boolean."
  {'clojure.core/int? #(and (= :bv (:sort %)) (not (#{:bigint :mixed} (box-of %))))
   'clojure.core/integer? #(and (= :bv (:sort %)) (not= :mixed (box-of %)))
   'clojure.core/number? #(= :bv (:sort %)) 'clojure.core/boolean? #(= :bool (:sort %))
   'clojure.core/nil? (constantly false) 'clojure.core/some? (constantly true)
   'clojure.core/string? (constantly false) 'clojure.core/keyword? (constantly false)
   'clojure.core/map? (constantly false) 'clojure.core/coll? (constantly false)
   'clojure.core/vector? (constantly false) 'clojure.core/seq? (constantly false)
   'clojure.core/set? (constantly false) 'clojure.core/fn? (constantly false)
   'clojure.core/ifn? (constantly false) 'clojure.core/double? (constantly false)
   'clojure.core/float? (constantly false) 'clojure.core/ratio? (constantly false)
   'clojure.core/decimal? (constantly false) 'clojure.core/sequential? (constantly false)
   'clojure.core/symbol? (constantly false) 'clojure.core/char? (constantly false)})

(defn- bitwise
  [op unit]
  (fn [ctx & xs]
    (value ctx (reduce (fn [a b] (bv (app op (:t (->bv a)) (:t (->bv b))))) (if (seq xs) xs [unit])))))

(defn- shift
  [op]
  (fn [ctx a n]
    (value ctx (bv (app op (:t (->bv a)) (app "bvand" (:t (->bv n)) (lit 63)))))))

(def prims
  "The symbolic semantics of the clojure.core functions on longs."
  {'clojure.core/bit-and (bitwise "bvand" -1)
   'clojure.core/bit-or (bitwise "bvor" 0)
   'clojure.core/bit-xor (bitwise "bvxor" 0)
   'clojure.core/bit-and-not (fn [ctx a & xs]
                               (value ctx (reduce (fn [a b] (bv (app "bvand" (:t (->bv a)) (app "bvnot" (:t (->bv b))))))
                                                  (->bv a) xs)))
   'clojure.core/bit-not (fn [ctx a] (value ctx (bv (app "bvnot" (:t (->bv a))))))
   'clojure.core/bit-shift-left (shift "bvshl")
   'clojure.core/bit-shift-right (shift "bvashr")
   'clojure.core/unsigned-bit-shift-right (shift "bvlshr")
   'clojure.core/bit-test (fn [ctx a n]
                            (value ctx (bool (app "not" (app "=" (app "bvand" (app "bvlshr" (:t (->bv a)) (app "bvand" (:t (->bv n)) (lit 63)))
                                                                      (lit 1))
                                                             (lit 0))))))
   'clojure.core/even? (fn [ctx a] (value ctx (bool (app "=" (app "bvand" (:t (->bv a)) (lit 1)) (lit 0)))))
   'clojure.core/odd? (fn [ctx a] (value ctx (bool (app "not" (app "=" (app "bvand" (:t (->bv a)) (lit 1)) (lit 0))))))
   'clojure.core/abs (fn [ctx a]
                       (let [a (->bv a)]
                         (value ctx (bv (app "ite" (app "bvslt" (:t a) (lit 0)) (app "bvneg" (:t a)) (:t a))))))
   'clojure.core/mod (div-op "bvsmod")
   'clojure.core/compare (fn [ctx a b]
                           (let [a (:t (->bv a)) b (:t (->bv b))]
                             (value ctx (bv (app "ite" (app "bvslt" a b) (lit -1) (app "ite" (app "=" a b) (lit 0) (lit 1)))))))
   'clojure.core/int (fn [ctx a]
                       (let [a (->bv a)
                             in (app "and" (app "bvsge" (:t a) (lit Integer/MIN_VALUE)) (app "bvsle" (:t a) (lit Integer/MAX_VALUE)))]
                         (fork ctx [[(app "not" in) #(assoc % :out {:kind :overflow :op "int"})]
                                    [in #(assoc % :val (assoc a :box :integer))]])))
   'clojure.core/unchecked-int (fn [ctx a] (value ctx (bv (app "(_ sign_extend 32)" (app "(_ extract 31 0)" (:t (->bv a)))))))
   'clojure.core/+ (fn [ctx & xs] (fold-checked "bvadd" ctx (if (seq xs) xs [0])))
   'clojure.core/- (fn [ctx & xs] (if (= 1 (count xs))
                                    (fold-checked "bvsub" ctx (cons 0 xs))
                                    (fold-checked "bvsub" ctx xs)))
   'clojure.core/* (fn [ctx & xs] (fold-checked "bvmul" ctx (if (seq xs) xs [1])))
   'clojure.core/inc (fn [ctx x] (fold-checked "bvadd" ctx [x 1]))
   'clojure.core/dec (fn [ctx x] (fold-checked "bvsub" ctx [x 1]))
   'clojure.core/unchecked-add (fn [ctx a b] (value ctx (bv (app "bvadd" (:t (->bv a)) (:t (->bv b))))))
   'clojure.core/unchecked-subtract (fn [ctx a b] (value ctx (bv (app "bvsub" (:t (->bv a)) (:t (->bv b))))))
   'clojure.core/unchecked-multiply (fn [ctx a b] (value ctx (bv (app "bvmul" (:t (->bv a)) (:t (->bv b))))))
   'clojure.core/unchecked-inc (fn [ctx a] (value ctx (bv (app "bvadd" (:t (->bv a)) (lit 1)))))
   'clojure.core/unchecked-dec (fn [ctx a] (value ctx (bv (app "bvsub" (:t (->bv a)) (lit 1)))))
   'clojure.core/unchecked-negate (fn [ctx a] (value ctx (bv (app "bvneg" (:t (->bv a))))))
   'clojure.core/quot (div-op "bvsdiv")
   'clojure.core/rem (div-op "bvsrem")
   'clojure.core/min (minmax "bvsle")
   'clojure.core/max (minmax "bvsge")
   'clojure.core/< (fn [ctx & xs] (value ctx (cmp "bvslt" xs)))
   'clojure.core/<= (fn [ctx & xs] (value ctx (cmp "bvsle" xs)))
   'clojure.core/> (fn [ctx & xs] (value ctx (cmp "bvsgt" xs)))
   'clojure.core/>= (fn [ctx & xs] (value ctx (cmp "bvsge" xs)))
   'clojure.core/== (fn [ctx & xs] (value ctx (cmp "=" xs)))
   'clojure.core/= (fn [ctx a b] (value ctx (sym-eq a b)))
   'clojure.core/not= (fn [ctx a b] (let [e (sym-eq a b)] (value ctx (if (sym? e) (bool (app "not" (:t e))) (not e)))))
   'clojure.core/zero? (fn [ctx x] (value ctx (bool (app "=" (:t (->bv x)) (lit 0)))))
   'clojure.core/pos? (fn [ctx x] (value ctx (bool (app "bvsgt" (:t (->bv x)) (lit 0)))))
   'clojure.core/neg? (fn [ctx x] (value ctx (bool (app "bvslt" (:t (->bv x)) (lit 0)))))
   'clojure.core/pos-int? (fn [ctx x] (value ctx (if (and (sym? x) (= :bv (:sort x))) (and (fixed-int? x) (bool (app "bvsgt" (:t x) (lit 0)))) (pos-int? x))))
   'clojure.core/nat-int? (fn [ctx x] (value ctx (if (and (sym? x) (= :bv (:sort x))) (and (fixed-int? x) (bool (app "bvsge" (:t x) (lit 0)))) (nat-int? x))))
   'clojure.core/not (fn [ctx x] (value ctx (bool (app "not" (as-bool x)))))
   'clojure.core/long (fn [ctx x] (value ctx (if (and (sym? x) (#{:bigint :integer :short :byte :mixed} (:box x))) (bv (:t x)) (->bv x))))
   'clojure.core/boolean (fn [ctx x] (value ctx (if (= :bool (:sort x)) x true)))})

(defn- long-keys
  "[[stored-key long] ..] of the members of a concrete set or map that a
   symbolic long key can equal."
  [coll]
  (for [x (if (set? coll) coll (keys coll)) :let [l (as-long x)] :when (some? l)] [x l]))

(defn- vec-index
  "The index a vector looks up for a long key: APersistentVector reads it
   with Number.intValue, which keeps the low 32 bits, so
   (get [:p] -4294967296) is :p."
  [kt]
  (app "(_ sign_extend 32)" (app "(_ extract 31 0)" kt)))

(defn- keyed-coll?
  "Whether x is a real map, set or vector whose keys (a set's members, a
   vector's indices) are concrete, so a lookup with a symbolic key can be
   modelled member by member while the values stay symbolic."
  [x]
  (and (or (map? x) (set? x) (vector? x))
       (not (sym? x)) (not (closure? x)) (not (lseq? x)) (not (sym-record? x))
       (not (and (map? x) (contains? x ::opaque)))
       (cond (map? x) (not-any? symbolic? (keys x))
             (set? x) (not-any? symbolic? x)
             :else true)))

(defn- sym-contains
  "contains? of a concrete set, map or vector with a symbolic long key:
   whether the key equals one of its integer members, or is an index."
  [ctx coll k]
  (let [k0 k k (:t (->bv k))]
    (if (vector? coll)
      (let [i (vec-index k)]
        (if-not (vec-key-integer? k0)
          (value ctx false)
          (value ctx (bool (app "and" (app "bvsge" i (lit 0)) (app "bvslt" i (lit (count coll))))))))
      (let [ks (map second (long-keys coll))]
        (value ctx (if (empty? ks) false (bool (apply app "or" "false" (for [x ks] (app "=" k (lit x)))))))))))

(defn- sym-lookup
  "get or find on a concrete set, map or vector with a symbolic long key:
   one path per member the key can equal, answering what the real call
   answers for the stored key, and one path for every other key."
  [ctx f coll k not-found]
  (let [kt (:t (->bv k))
        kt (if (vector? coll) (vec-index kt) kt)
        hits (if (vector? coll) (map (fn [i] [i i]) (range (count coll))) (long-keys coll))
        miss (when-not (= f 'clojure.core/find) not-found)]
    (if (and (vector? coll) (not (vec-key-integer? k)))
      (value ctx miss)
      (fork ctx (concat (for [[stored l] hits]
                          [(app "=" kt (lit l))
                           #(assoc % :val (if (= f 'clojure.core/find) (find coll stored) (get coll stored)))])
                        [[(apply app "and" "true" (for [[_ l] hits] (app "not" (app "=" kt (lit l)))))
                          #(assoc % :val miss)]])))))

;; ---------------------------------------------------------------- vector indexing

(declare ev apply-fn)

(defn- truthy-split
  "[[ctx truthy?] ..] for a result whose :val is tested for truth."
  [r]
  (let [x (:val r) r (dissoc r :val)]
    (cond (and (sym? x) (= :bv (:sort x))) [[r true]]
          (sym? x) (let [c (as-bool x)]
                     [[(update r :pc conj c) true]
                      [(update r :pc conj (app "not" c)) false]])
          :else [[r (boolean x)]])))

(defn- in-int-range
  [kt]
  (app "and" (app "bvsge" kt (lit (long Integer/MIN_VALUE))) (app "bvsle" kt (lit (long Integer/MAX_VALUE)))))

(defn- vec-invoke
  "A concrete vector invoked with a symbolic long: APersistentVector.invoke
   reads the index with Number.intValue and then calls nth, so an index
   outside the vector after truncation throws IndexOutOfBoundsException."
  [ctx v k]
  (if-not (vec-key-integer? k)
    [(assoc ctx :out {:kind :throw :class "java.lang.IllegalArgumentException" :msg "Key must be integer"})]
    (let [i (vec-index (:t (->bv k)))]
      (fork ctx (concat (for [n (range (count v))] [(app "=" i (lit n)) #(assoc % :val (nth v n))])
                        [[(apply app "and" "true" (for [n (range (count v))] (app "not" (app "=" i (lit n)))))
                          #(assoc % :out {:kind :throw :class "java.lang.IndexOutOfBoundsException" :msg nil})]])))))

(defn- vec-nth
  "nth of a concrete vector with a symbolic long: RT.intCast is checked, so
   a long outside the int range throws ArithmeticException; inside, an
   index outside the vector throws or answers not-found."
  [ctx v k nf?]
  (let [kt (:t (->bv k))]
    (fork ctx (concat [[(app "not" (in-int-range kt)) #(assoc % :out {:kind :overflow :op "intCast"})]]
                      (for [n (range (count v))] [(app "=" kt (lit n)) #(assoc % :val (nth v n))])
                      [[(apply app "and" (in-int-range kt) (for [n (range (count v))] (app "not" (app "=" kt (lit n)))))
                        (if nf?
                          #(assoc % :val (first nf?))
                          #(assoc % :out {:kind :throw :class "java.lang.IndexOutOfBoundsException" :msg nil}))]]))))

(defn- fn-symbol
  [f]
  (when (var? f) (symbol f)))

(defn- seq-every
  "every? of pred over a concrete-length vector, short-circuiting."
  [ctx pred xs env]
  (if (empty? xs)
    (value ctx true)
    (emap (fn [r] (if (:out r)
                    [r]
                    (emap (fn [[c t?]] (if t? (seq-every c pred (rest xs) env) (value c false)))
                          (truthy-split r))))
          (apply-fn pred (fn-symbol pred) ctx [(first xs)] env))))

(defn- seq-mapv
  "mapv of f over a concrete-length vector."
  [ctx f xs env]
  (reduce (fn [rs x]
            (emap (fn [r] (if (:out r)
                            [r]
                            (let [acc (:val r)]
                              (emap (fn [r2] (if (:out r2) [r2] [(update r2 :val #(conj acc %))]))
                                    (apply-fn f (fn-symbol f) (dissoc r :val) [x] env)))))
                  rs))
          [(assoc ctx :val [])] xs))

(defn- seq-distinct
  "distinct of a concrete-length vector of longs and Syms: one path per
   pattern of equalities, keeping the first of each equal run."
  [ctx xs]
  (reduce (fn [rs x]
            (emap (fn [r]
                    (let [kept (:val r)
                          eqs (for [y kept] (app "=" (:t (->bv x)) (:t (->bv y))))]
                      (fork (dissoc r :val)
                            [[(apply app "or" "false" eqs) #(assoc % :val kept)]
                             [(app "not" (apply app "or" "false" eqs)) #(assoc % :val (conj kept x))]])))
                  rs))
          [(assoc ctx :val [])] xs))

(def structural
  "clojure.core functions that move values without inspecting them, so a
   real call is sound while keys stay concrete and only values are Syms."
  '#{clojure.core/get clojure.core/assoc clojure.core/dissoc clojure.core/merge
     clojure.core/keys clojure.core/vals clojure.core/seq? clojure.core/map?
     clojure.core/contains? clojure.core/select-keys clojure.core/vector
     clojure.core/hash-map clojure.core/conj clojure.core/ex-info clojure.core/count
     clojure.core/seq clojure.core/first clojure.core/next clojure.core/rest
     clojure.core/identity clojure.core/nth clojure.core/second clojure.core/vec
     clojure.core/list clojure.core/cons clojure.core/get-in clojure.core/assoc-in
     clojure.core/find clojure.core/key clojure.core/val clojure.core/empty?
     clojure.core/nthnext clojure.core/peek clojure.core/ffirst})

;; ---------------------------------------------------------------- lazy model

(defn- lseq
  [step]
  {::lseq step})

(defn- force-step
  "Results whose :val is nil (empty) or [head tail]."
  [s ctx]
  (cond (lseq? s) ((::lseq s) ctx)
        (nil? s) (value ctx nil)
        (seqable? s) (let [q (seq s)] (value ctx (when q [(first q) (rest q)])))
        :else (throw (ex-info "not a sequence" {::internal true}))))

(defn- l-iterate
  [f x]
  (lseq (fn [ctx] (value ctx [x (lseq (fn [ctx]
                                        (emap (fn [r] (if (:out r) [r] (force-step (l-iterate f (:val r)) (dissoc r :val))))
                                              (apply-fn f (fn-symbol f) ctx [x] nil))))]))))

(defn- l-map
  [f s]
  (lseq (fn [ctx]
          (emap (fn [r] (cond (or (:out r) (nil? (:val r))) [r]
                              :else (let [[h t] (:val r)]
                                      (emap (fn [r2] (if (:out r2) [r2] [(assoc r2 :val [(:val r2) (l-map f t)])]))
                                            (apply-fn f (fn-symbol f) (dissoc r :val) [h] nil)))))
                (force-step s ctx)))))

(defn- l-rest
  [s]
  (lseq (fn [ctx]
          (emap (fn [r] (cond (or (:out r) (nil? (:val r))) [r]
                              :else (force-step (second (:val r)) (dissoc r :val))))
                (force-step s ctx)))))

(defn force-n
  "Results whose :val is a vector of the first n elements of s; a path
   that is longer carries :truncated true."
  [s n ctx]
  (letfn [(go [s n acc ctx]
            (if (zero? n)
              [(assoc ctx :val acc :truncated true)]
              (emap (fn [r] (cond (:out r) [r]
                                  (nil? (:val r)) [(assoc r :val acc)]
                                  :else (let [[h t] (:val r)] (go t (dec n) (conj acc h) (dissoc r :val)))))
                    (force-step s ctx))))]
    (go s n [] ctx)))

;; ---------------------------------------------------------------- evaluator

(defn- ev-seq
  [forms env ctx k]
  (if (empty? forms)
    (k ctx [])
    (emap (fn [r] (if (or (:out r) (:recur r))
                    [r]
                    (ev-seq (rest forms) env (dissoc r :val)
                            (fn [c vs] (k c (cons (:val r) vs))))))
          (ev (first forms) env ctx))))

(defn- arity-error
  "The signal that a call passed a count of args no arity accepts; the
   caller ends the path with the ArityException Clojure throws."
  [n]
  (ex-info "wrong number of args" {::arity n}))

(defn- bind-params
  [params args]
  (loop [ps params as args m {}]
    (cond (empty? ps) (if (seq as) (throw (ex-info "too many args" {::internal true})) m)
          (= '& (first ps)) (assoc m (second ps) (seq as))
          (empty? as) (throw (arity-error (count args)))
          :else (recur (rest ps) (rest as) (assoc m (first ps) (first as))))))

(defn- bind-pattern
  "Positional symbols for a params vector, with the destructuring pairs a
   let around the body performs, so destructuring goes through
   clojure.core/destructure."
  [params]
  (if (every? symbol? params)
    [params nil]
    (let [gs (vec (map-indexed (fn [i p] (if (symbol? p) p (symbol (str "p__" i)))) params))
          pairs (vec (mapcat (fn [p g] (when-not (symbol? p) [p g])) params gs))]
      [gs pairs])))

(defn- arity-of
  [arities n]
  (or (first (filter (fn [[ps _]] (and (not-any? #{'&} ps) (= n (count ps)))) arities))
      (first (filter (fn [[ps _]] (some #{'&} ps)) arities))
      (throw (arity-error n))))

(defn- eval-body
  "Results of the arity params/body on args. A recur in the body targets
   the arity itself, as in Clojure without a loop: it rebinds the params,
   the rest param taking its value as given, and runs the body again up
   to *unroll* times, so no result leaves the body with a pending recur."
  [params body env0 args ctx]
  (let [[gs pairs] (bind-pattern params)
        body (cons 'do (if pairs (list (list* 'clojure.core/let pairs body)) body))
        slots (vec (remove #{'&} gs))]
    (letfn [(iter [locals ctx n]
              (if (> n *unroll*)
                [(assoc ctx :out {:kind :unroll-bound :bound *unroll*})]
                (emap (fn [r] (if (:recur r)
                                (iter (zipmap slots (:recur r)) (dissoc r :recur :val) (inc n))
                                [r]))
                      (ev body (update env0 :locals merge locals) ctx))))]
      (iter (bind-params gs args) ctx 0))))

(defn- call-arities
  "Results of calling the arity of arities that accepts args, or a path
   ending in the ArityException Clojure throws when none does."
  [arities env args ctx]
  (try (let [[params body] (arity-of arities (count args))]
         (eval-body params body env args ctx))
       (catch clojure.lang.ExceptionInfo e
         (if-let [n (::arity (ex-data e))]
           [(assoc ctx :out {:kind :throw :class "clojure.lang.ArityException"
                             :msg (str "Wrong number of args (" n ") passed to: fn")})]
           (throw e)))))

(defn- call-defn
  [ns-sym arities ctx args]
  (call-arities arities {:locals {} :ns ns-sym} args ctx))

(defn construct-record
  "A symbolic stand-in for a record built from symbolic fields: a map of
   its fields with the record's identity in its metadata."
  [ns-sym rname args]
  (let [{:keys [fields]} (get-in (ns-index ns-sym) [:records rname])]
    (when-not fields (throw (ex-info "record not in source" {::internal true :record rname})))
    (with-meta (zipmap (map keyword fields) args) {::record [ns-sym rname]})))

(defn- real-call
  [ctx f args]
  (let [sym-args? (some symbolic? args)]
    (try (value ctx (apply (if (var? f) @f f) args))
         (catch clojure.lang.ExceptionInfo e
           (if (::internal (ex-data e))
             (throw e)
             [(assoc ctx :out {:kind :throw :data (ex-data e) :msg (ex-message e)})]))
         (catch ArithmeticException e
           [(assoc ctx :out {:kind :overflow :msg (ex-message e)})])
         (catch Throwable e
           (if sym-args?
             (throw (ex-info "real call on symbolic arguments failed" {::internal true :class (.getName (class e))}))
             [(assoc ctx :out {:kind :throw :class (.getName (class e)) :msg (ex-message e)})])))))

(defn- method-of
  [f args]
  (let [vmeta (when (var? f) (meta f))]
    (when (and vmeta (str/starts-with? (name (:name vmeta)) "-") (seq args))
      (when-let [[rns rn] (record-id (first args))]
        (let [{:keys [fields methods]} (get-in (ns-index rns) [:records rn])]
          (when-let [m (get methods (name (:name vmeta)))]
            [rns fields m]))))))

(defn- bv-sym?
  [x]
  (and (sym? x) (= :bv (:sort x))))

(defn- key-args
  "The arguments of a structural call that the real call compares or hashes
   as map keys or set members. A Sym there is compared as a record, so the
   real call answers as if it equalled no concrete key."
  [fsym args]
  (let [[c & more] args
        entry-keys (fn [xs] (mapcat #(cond (map? %) (keys %) (map-entry? %) [(key %)]
                                           (vector? %) (take 1 %) :else nil)
                                    xs))]
    (case fsym
      (clojure.core/get clojure.core/find clojure.core/contains?) (when (or (map? c) (set? c)) (take 1 more))
      clojure.core/dissoc (when (map? c) more)
      clojure.core/assoc (when (map? c) (take-nth 2 more))
      clojure.core/hash-map (take-nth 2 args)
      clojure.core/conj (cond (set? c) more (map? c) (entry-keys more))
      clojure.core/merge (entry-keys more)
      (clojure.core/get-in clojure.core/assoc-in) (first more)
      clojure.core/select-keys (first more)
      nil)))

(defn apply-fn
  "Results of applying f, whose symbol is fsym when it is a var, to args
   on the path ctx."
  [f fsym ctx args env]
  (swap! *steps* inc)
  (let [vmeta (when (var? f) (meta f))]
    (cond
      (closure? f)
      (call-arities (:arities f) (:cenv f) args ctx)

      (and fsym (contains? *stubs* fsym))
      ((*stubs* fsym) ctx args)

      (= 'clojure.core/instance? fsym)
      (let [[c x] args]
        (value ctx (if (sym-record? x)
                     (let [[_ rn] (record-id x)] (= rn (simple-name c)))
                     (if (sym? x)
                       (.isAssignableFrom ^Class c (sym-class x))
                       (instance? c x)))))

      (and fsym (= 1 (count args)) (sym? (first args)) (contains? sym-type-preds fsym))
      (value ctx ((sym-type-preds fsym) (first args)))

      (and fsym (= 1 (count args)) (closure? (first args)) (contains? sym-type-preds fsym))
      (value ctx (contains? '#{clojure.core/fn? clojure.core/ifn? clojure.core/some?} fsym))

      ;; a type predicate on a structure only looks at its type
      (and fsym (= 1 (count args)) (contains? sym-type-preds fsym))
      (real-call ctx f args)

      (and (= 'clojure.core/contains? fsym) (sym? (second args)) (keyed-coll? (first args)))
      (sym-contains ctx (first args) (second args))

      (and (#{'clojure.core/get 'clojure.core/find} fsym) (bv-sym? (second args))
           (keyed-coll? (first args)))
      (sym-lookup ctx fsym (first args) (second args) (nth args 2 nil))

      (and (vector? f) (not (symbolic? f)) (= 1 (count args)) (bv-sym? (first args)))
      (vec-invoke ctx f (first args))

      (and (= 'clojure.core/nth fsym) (vector? (first args)) (not (symbolic? (first args)))
           (bv-sym? (second args)))
      (vec-nth ctx (first args) (second args) (when (= 3 (count args)) [(nth args 2)]))

      (and (= 'clojure.core/every? fsym) (vector? (second args)) (some symbolic? (second args)))
      (seq-every ctx (first args) (seq (second args)) env)

      (and (= 'clojure.core/mapv fsym) (= 2 (count args)) (vector? (second args)) (some symbolic? args))
      (seq-mapv ctx (first args) (second args) env)

      (and (= 'clojure.core/distinct fsym) (= 1 (count args)) (vector? (first args)) (some symbolic? (first args))
           (every? #(or (int? %) (bv-sym? %)) (first args)))
      (seq-distinct ctx (first args))

      ;; a concrete map or set invoked with a symbolic key is get
      (and (or (map? f) (set? f)) (keyed-coll? f) (seq args) (bv-sym? (first args)))
      (sym-lookup ctx 'clojure.core/get f (first args) (second args))

      ;; Once swap! writes an atom into the heap, every later write and read
      ;; of it goes through the heap, so no real atom changes during a run.
      (= 'clojure.core/swap! fsym)
      (let [[a g & more] args
            cur (get (:heap ctx) a @a)]
        (swap! *heap-atoms* conj a)
        (emap (fn [r] (if (:out r) [r] [(assoc-in r [:heap a] (:val r))]))
              (apply-fn g (fn-symbol g) ctx (list* cur more) env)))

      (= 'clojure.core/swap-vals! fsym)
      (let [[a g & more] args
            cur (get (:heap ctx) a @a)]
        (swap! *heap-atoms* conj a)
        (emap (fn [r] (if (:out r) [r] [(-> r (assoc-in [:heap a] (:val r)) (assoc :val [cur (:val r)]))]))
              (apply-fn g (fn-symbol g) ctx (list* cur more) env)))

      (and (= 'clojure.core/reset! fsym) (heap-atom? ctx (first args)))
      (value (assoc-in ctx [:heap (first args)] (second args)) (second args))

      (and (= 'clojure.core/reset-vals! fsym) (heap-atom? ctx (first args)))
      (let [[a v] args]
        (value (assoc-in ctx [:heap a] v) [(get (:heap ctx) a) v]))

      (and (= 'clojure.core/compare-and-set! fsym) (heap-atom? ctx (first args)))
      (let [[a old v] args
            cur (get (:heap ctx) a)]
        (cond (identical? cur old) (value (assoc-in ctx [:heap a] v) true)
              (or (symbolic? cur) (symbolic? old))
              (throw (ex-info "compare-and-set! on a symbolic value" {::internal true :fn "clojure.core/compare-and-set!"}))
              :else (value ctx false)))

      (and (= 'clojure.core/atom fsym) (= 1 (count args)) (symbolic? (first args)))
      (let [a (atom ::in-heap)]
        (swap! *heap-atoms* conj a)
        (value (assoc-in ctx [:heap a] (first args)) a))

      (and (= 'clojure.core/str fsym) (some symbolic? args))
      (value ctx {::opaque :str})

      (and (= 'clojure.core/deref fsym) (instance? clojure.lang.IAtom (first args)))
      (value ctx (get (:heap ctx) (first args) @(first args)))

      (and (= 'clojure.core/update fsym) (map? (first args)))
      (let [[m k g & more] args]
        (emap (fn [r] (if (:out r) [r] [(assoc r :val (assoc m k (:val r)))]))
              (apply-fn g (fn-symbol g) ctx (list* (get m k) more) env)))

      (and (= 'clojure.core/iterate fsym) (some symbolic? args))
      (value ctx (apply l-iterate args))

      (and (= 'clojure.core/map fsym) (= 2 (count args)) (some symbolic? args))
      (value ctx (l-map (first args) (second args)))

      (and (= 'clojure.core/rest fsym) (lseq? (first args)))
      (value ctx (l-rest (first args)))

      (method-of f args)
      (let [[rns fields [params body]] (method-of f args)
            env {:locals (zipmap fields (map #(get (first args) (keyword %)) fields)) :ns rns}]
        (call-arities [[params body]] env args ctx))

      (and vmeta (str/starts-with? (name (:name vmeta)) "->") (some symbolic? args)
           (get-in (ns-index (ns-name (:ns vmeta))) [:records (subs (name (:name vmeta)) 2)]))
      (value ctx (construct-record (ns-name (:ns vmeta)) (subs (name (:name vmeta)) 2) args))

      (and (contains? structural fsym) (some symbolic? (key-args fsym args)))
      (throw (ex-info "symbolic value as a key" {::internal true :fn (str fsym)}))

      (or (keyword? f) (not-any? symbolic? args) (contains? structural fsym) (contains? *type-only* fsym)
          (and (fn? f) (not (var? f)) (not-any? sym? args) (not-any? closure? args)))
      (real-call ctx f args)

      (and fsym (contains? prims fsym))
      (apply (prims fsym) ctx args)

      (and vmeta (defn-of (ns-name (:ns vmeta)) (:name vmeta)))
      (call-defn (ns-name (:ns vmeta)) (defn-of (ns-name (:ns vmeta)) (:name vmeta)) ctx args)

      :else (throw (ex-info "no symbolic semantics for call" {::internal true :fn (str (or fsym (pr-str f)))})))))

(defn- ev-loop
  [bindings body env ctx]
  (let [syms (vec (take-nth 2 bindings))
        inits (vec (take-nth 2 (rest bindings)))]
    (letfn [(iter [env ctx vals n]
              (if (> n *unroll*)
                [(assoc ctx :out {:kind :unroll-bound :bound *unroll*})]
                (let [env (update env :locals merge (zipmap syms vals))]
                  (emap (fn [r] (if (:recur r)
                                  (iter env (dissoc r :recur :val) (:recur r) (inc n))
                                  [r]))
                        (ev (cons 'do body) env ctx)))))
            (init [i env ctx vals]
              (if (= i (count syms))
                (iter env ctx vals 0)
                (emap (fn [r] (if (:out r)
                                [r]
                                (init (inc i) (assoc-in env [:locals (syms i)] (:val r)) (dissoc r :val) (conj vals (:val r)))))
                      (ev (inits i) env ctx))))]
      (init 0 env ctx []))))

(defn- outcome-class
  [o]
  (case (:kind o)
    (:overflow :divide-by-zero) ArithmeticException
    :throw (if (:class o) (Class/forName ^String (:class o)) clojure.lang.ExceptionInfo)
    nil))

(defn- ev-try
  "try with catch and finally: an outcome a catch clause could take is
   :unsupported for its path; others pass through. finally runs on every
   path, and each path of the finally body keeps the heap and path
   condition it reached with the value or outcome of the try body."
  [args env ctx]
  (let [[body clauses] (split-with #(not (and (seq? %) (#{'catch 'finally} (first %)))) args)
        catches (for [c clauses :when (= 'catch (first c))] (ns-resolve (the-ns (:ns env)) (second c)))
        fin (first (for [c clauses :when (= 'finally (first c))] (rest c)))
        rs (ev (cons 'do body) env ctx)
        rs (emap (fn [r] (let [oc (some-> (:out r) outcome-class)]
                           (if (and oc (some #(and (instance? Class %) (.isAssignableFrom ^Class % oc)) catches))
                             [(assoc r :out {:kind :unsupported :msg "catch of a symbolic outcome" :form (str "catch " (.getName ^Class oc))})]
                             [r])))
                 rs)]
    (if fin
      (emap (fn [r] (emap (fn [f] (if (:out f)
                                    [f]
                                    [(cond-> (assoc f :val (:val r))
                                       (:out r) (assoc :out (:out r)))]))
                          (ev (cons 'do fin) env (dissoc r :val :out))))
            rs)
      rs)))

(defn- interop-fn
  "A function calling the instance or static member m with positional
   arguments, compiled in the namespace nsobj."
  [nsobj target m n]
  (let [ps (vec (repeatedly n gensym))]
    (binding [*ns* nsobj]
      (eval (if target
              (list 'fn ps (list* '. target m ps))
              (list 'fn ps (list* '. (first ps) m (rest ps))))))))

(defn- ev-if
  [[t th el] env ctx]
  (emap (fn [r]
          (cond (:out r) [r]
                ;; a bit-vector stands for a Long, which is truthy
                (bv-sym? (:val r)) (ev th env (dissoc r :val))
                (sym? (:val r))
                (let [c (as-bool (:val r)) r (dissoc r :val)]
                  (concat (ev th env (update r :pc conj c))
                          (ev el env (update r :pc conj (app "not" c)))))
                (:val r) (ev th env (dissoc r :val))
                :else (ev el env (dissoc r :val))))
        (ev t env ctx)))

(defn- ev-let
  [[bindings & body] env ctx]
  (letfn [(step [bs env ctx]
            (if (empty? bs)
              (ev (cons 'do body) env ctx)
              (let [[s init & more] bs]
                (emap (fn [r] (if (:out r)
                                [r]
                                (step more (assoc-in env [:locals s] (:val r)) (dissoc r :val))))
                      (ev init env ctx)))))]
    (step bindings env ctx)))

(defn- ev-dot
  "The instance-call special form (. obj method args), which
   (.method obj args) expands to on the JVM; only with concrete values."
  [[target m & more] env ctx nsobj]
  (let [[m more] (if (seq? m) [(first m) (rest m)] [m more])
        refuse #(throw (ex-info "interop on symbolic value" {::internal true :form (str m)}))]
    (if (and (symbol? target) (class? (ns-resolve nsobj target)))
      (ev-seq more env ctx (fn [c vs] (if (some symbolic? vs)
                                        (refuse)
                                        (real-call c (interop-fn nsobj target m (count vs)) vs))))
      (ev-seq (cons target more) env ctx
              (fn [c [o & vs]] (if (some symbolic? (cons o vs))
                                 (refuse)
                                 (real-call c (interop-fn nsobj nil m (inc (count vs))) (cons o vs))))))))

(defn- ev-call
  [form env ctx nsobj]
  (let [[op & args] form
        ex (binding [*ns* nsobj] (macroexpand-1 form))]
    (cond
      (not= ex form) (ev ex env ctx)

      (and (symbol? op) (str/includes? (str op) "/") (class? (ns-resolve nsobj (symbol (namespace op)))))
      (ev-seq args env ctx (fn [c vs] (if (some symbolic? vs)
                                        (throw (ex-info "interop on symbolic value" {::internal true :form (str op)}))
                                        (real-call c (fn [& xs] (binding [*ns* nsobj] (eval (cons op (map (fn [v] (list 'quote v)) xs))))) vs))))

      :else
      (ev-seq form env ctx
              (fn [c [f & as]]
                (apply-fn f (fn-symbol f) c as env))))))

(defn- ev*
  [form env ctx]
  (let [nsobj (the-ns (:ns env))]
    (cond
      (symbol? form)
      (if (contains? (:locals env) form)
        (value ctx (get (:locals env) form))
        (let [v (ns-resolve nsobj form)]
          (cond (var? v) (value ctx (if (or (fn? @v) (instance? clojure.lang.MultiFn @v)) v @v))
                (class? v) (value ctx v)
                :else (value ctx (binding [*ns* nsobj] (eval form))))))

      (and (seq? form) (seq form))
      (let [[op & args] form]
        (case op
          quote (value ctx (first args))
          do (if (empty? args)
               (value ctx nil)
               (ev-seq args env ctx (fn [c vs] [(assoc c :val (last vs))])))
          if (ev-if args env ctx)
          let* (ev-let args env ctx)
          loop* (let [[bindings & body] args] (ev-loop bindings body env ctx))
          try (ev-try args env ctx)
          . (ev-dot args env ctx nsobj)
          recur (ev-seq args env ctx (fn [c vs] [(assoc c :recur (vec vs) :val nil)]))
          fn* (let [clauses (if (symbol? (first args)) (rest args) args)
                    arities (if (vector? (first clauses))
                              [[(first clauses) (rest clauses)]]
                              (mapv (fn [[ps & body]] [ps body]) clauses))]
                (value ctx {::closure true :arities arities :cenv env}))
          throw (emap (fn [r] (if (:out r)
                                [r]
                                [(assoc (dissoc r :val) :out {:kind :throw :data (ex-data (:val r)) :msg (ex-message (:val r))})]))
                      (ev (first args) env ctx))
          (ev-call form env ctx nsobj)))

      (vector? form) (ev-seq form env ctx (fn [c vs] (value c (vec vs))))
      (map? form) (ev-seq (mapcat identity form) env ctx (fn [c vs] (if (some symbolic? (take-nth 2 vs))
                                                                      (throw (ex-info "symbolic value as a key" {::internal true :fn "map literal"}))
                                                                      (value c (apply hash-map vs)))))
      (set? form) (ev-seq (seq form) env ctx (fn [c vs] (if (some symbolic? vs)
                                                          (throw (ex-info "symbolic value as a key" {::internal true :fn "set literal"}))
                                                          (value c (set vs)))))
      :else (value ctx form))))

(defn- short-form
  [form]
  (let [s (pr-str form)] (if (> (count s) 160) (str (subs s 0 160) "...") s)))

(defn ev
  "Results of evaluating form in env ({:locals {sym value} :ns ns-sym}) on
   the path ctx, with interpreter failures turned into an :unsupported
   outcome of this path only."
  [form env ctx]
  (try (ev* form env ctx)
       (catch clojure.lang.ExceptionInfo e
         (if (::internal (ex-data e))
           (do (when *stats* (swap! *stats* update (ex-message e) (fnil inc 0)))
               [(assoc ctx :out {:kind :unsupported :msg (ex-message e) :data (pr-str (dissoc (ex-data e) ::internal)) :form (short-form form)})])
           (throw e)))
       (catch StackOverflowError _
         [(assoc ctx :out {:kind :unsupported :msg "interpreter stack overflow" :form (short-form form)})])
       (catch Exception e
         (when *stats* (swap! *stats* update (.getName (class e)) (fnil inc 0)))
         [(assoc ctx :out {:kind :unsupported :msg (str (.getName (class e)) ": " (ex-message e)) :form (short-form form)})])))

;; ---------------------------------------------------------------- driver

(defn evaluate
  "Evaluates form symbolically with locals bound to values, in the namespace
   ns-sym, and returns {:paths [..] :decls [..]}. declare-locals is called inside
   the declaration scope and returns the locals map; its Syms are declared
   with declare-sym."
  [form ns-sym declare-locals & {:keys [src-root stubs unroll]}]
  (binding [*decls* (atom []) *stubs* (or stubs {}) *src-root* (or src-root ".") *steps* (atom 0)
            *unroll* (or unroll *unroll*) *stats* (atom {}) *heap-atoms* (atom #{})]
    (let [locals (declare-locals)
          paths (ev form {:locals locals :ns ns-sym} {:pc [] :heap {}})]
      {:paths (vec paths) :decls @*decls* :locals locals})))

(defn run
  "Executes a call symbolically from source. build is called inside the
   declaration scope and returns {:f var :args [..] :pre [bool terms]
   :heap {atom value} :force n}; inputs are named Syms added to *decls*.
   With :force, a lazy result is forced to n elements."
  [src-root build & {:keys [stubs unroll]}]
  (binding [*decls* (atom []) *stubs* (or stubs {}) *src-root* src-root *steps* (atom 0)
            *unroll* (or unroll *unroll*) *stats* (atom {})]
    (let [{:keys [f args pre heap force]} (build)]
      (when-not (or (var? f) (fn? f))
        (throw (ex-info (str "no function to run: " (pr-str f)) {:type ::no-function})))
      (binding [*heap-atoms* (atom (set (keys heap)))]
        (let [ctx0 {:pc (vec pre) :heap (or heap {})}
              paths (try (apply-fn f (fn-symbol f) ctx0 args {:ns 'user})
                         (catch clojure.lang.ExceptionInfo e
                           (if (::internal (ex-data e))
                             [(assoc ctx0 :out {:kind :unsupported :msg (ex-message e) :form "top-level call"})]
                             (throw e))))
              paths (if force
                      (emap (fn [r] (if (or (:out r) (not (lseq? (:val r))))
                                      [r]
                                      (force-n (:val r) force (dissoc r :val))))
                            paths)
                      paths)]
          {:paths (vec paths) :decls @*decls* :steps @*steps* :unsupported @*stats*})))))
