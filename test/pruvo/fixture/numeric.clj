;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.fixture.numeric
  "Functions the tests execute symbolically from this source file, each with
   a known verdict: the mutants hold a defect the checks must find, and their
   correct counterparts hold none.")

(defn add
  "Checked addition, which overflows for large inputs."
  [a b]
  (+ a b))

(defn add-bounded
  "Checked addition of inputs it first bounds, refusing others with its own
   typed refusal."
  [a b]
  (if (and (< -1000000 a 1000000) (< -1000000 b 1000000))
    (+ a b)
    (throw (ex-info "out of range" {:type ::out-of-range}))))

(defn add-foreign
  "Refuses large inputs with a refusal typed in another namespace."
  [a]
  (if (< a 1000)
    a
    (throw (ex-info "too large" {:type :other.ns/too-large}))))

(defn add-untyped
  "Refuses large inputs with an untyped ex-info."
  [a]
  (if (< a 1000)
    a
    (throw (ex-info "too large" {}))))

(defn saturating-sub
  "a - b held within Long/MIN_VALUE and Long/MAX_VALUE."
  [a b]
  (let [d (unchecked-subtract a b)]
    (if (neg? (bit-and (bit-xor a b) (bit-xor a d)))
      (if (neg? a) Long/MIN_VALUE Long/MAX_VALUE)
      d)))

(defn saturating-sub-mutant
  "saturating-sub with its overflow test reading b instead of a."
  [a b]
  (let [d (unchecked-subtract a b)]
    (if (neg? (bit-and (bit-xor a b) (bit-xor b d)))
      (if (neg? a) Long/MIN_VALUE Long/MAX_VALUE)
      d)))

(defn pick
  "The candidate at index i, refusing an index outside the candidates."
  [i]
  (if (and (int? i) (<= 0 i 2))
    ([:a :b :c] i)
    (throw (ex-info "bad index" {:type ::bad-index}))))

(defn pick-long
  "pick with the index cast to a long first, as every box is then accepted."
  [i]
  (if (and (int? i) (<= 0 i 2))
    ([:a :b :c] (long i))
    (throw (ex-info "bad index" {:type ::bad-index}))))

(defn ratio
  "The quotient of a by b."
  [a b]
  (quot a b))

(defn sum-below
  "The sum of every natural number below n."
  [n]
  (loop [i 0 acc 0]
    (if (< i n)
      (recur (inc i) (+ acc i))
      acc)))

(defn sum-to
  "acc plus every natural number from 1 to n, recurring to the fn itself."
  [n acc]
  (if (pos? n)
    (recur (dec n) (+ acc n))
    acc))

(defn clamp
  "x held within lo and hi."
  [x lo hi]
  (max lo (min x hi)))

(defn bump!
  "Adds n to the number in the atom a."
  [a n]
  (swap! a + n))

(defprotocol Counter
  (-next [c] "The counter's next value."))

(defrecord Step [n]
  Counter
  (-next [_] (inc n)))

(defn advance
  "The next value of a counter."
  [c]
  (-next c))

(defn first-even
  "The first even number among xs, or nil."
  [xs]
  (first (filter even? xs)))

(defn parse-port
  "A port number read from a string."
  [s]
  (Long/parseLong s))

(defn classify
  "The integer class of x, as a dispatch on instance? sees it."
  [x]
  (cond (instance? Long x) :long
        (instance? Short x) :short
        (instance? Number x) :number
        :else :other))

(defn pick-int
  "The candidate at index i cast to an int."
  [i]
  ([:a :b] (int i)))

(defn pos-guard
  "x itself when it is a positive fixed-width integer."
  [x]
  (if (pos-int? x) x (throw (ex-info "bad" {:type ::not-pos-int}))))

(defn nat-guard
  "x itself when it is a natural fixed-width integer."
  [x]
  (if (nat-int? x) x (throw (ex-info "bad" {:type ::not-nat-int}))))

(defn finally-branch
  "Adds 1 in the try body and 10 in a finally that runs only for a positive x."
  [x]
  (let [a (atom 0)]
    (try (swap! a + 1)
         (finally (when (pos? x) (swap! a + 10))))
    @a))

(defn eq-vec
  [a]
  (= [a] [1]))

(defn eq-map
  [a b]
  (= {:lo a :hi b} {:lo 0 :hi 0}))

(defn neq-vec
  [a]
  (not= [a 2] '(1 2)))

(defn eq-vec-len
  [a]
  (= [a] [1 2]))

(defn reset-after-swap
  "Adds x to a fresh atom, then resets it to 7."
  [x]
  (let [a (atom 0)] (swap! a + x) (reset! a 7) @a))

(defn reset-vals-after-swap
  "Adds x to the atom a, then resets it to 7 with reset-vals!."
  [a x]
  (swap! a + x)
  (reset-vals! a 7))

(defn cas-after-swap
  "Increments a fresh atom, then sets it to x when it holds 1."
  [x]
  (let [a (atom 0)] (swap! a inc) [(compare-and-set! a 1 x) @a]))

(defn pick-sym
  "Looks k up in a map whose values are inputs."
  [k a b]
  (get {1 a 2 b} k))

(defn has-sym
  "Whether k is a key of a map whose value is an input."
  [k a]
  (contains? {1 a} k))

(defn assoc-key
  "Stores :v under the input k, then looks up 5."
  [k]
  (get (assoc {} k :v) 5))

(defn set-has
  "Whether a set holding the input a contains 1."
  [a]
  (contains? #{a} 1))
