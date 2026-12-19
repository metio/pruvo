;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.sweep-test
  (:require [clojure.string :as str]
            [clojure.test :refer [deftest is]]
            [pruvo.fixture.numeric :as fx]
            [pruvo.sweep :as s]))

(deftest classification-follows-the-type-sets
  (let [own #{::fx/out-of-range} all #{::fx/out-of-range :other/x}]
    (is (= :typed (s/classify own all (ex-info "" {:type ::fx/out-of-range}))))
    (is (= :foreign-type (s/classify own all (ex-info "" {:type :other/x}))))
    (is (= :untyped-ex-info (s/classify own all (ex-info "" {}))))
    (is (= :exception (s/classify own all (ArithmeticException. "x"))))))

(deftest inputs-are-full-under-the-cap-and-mixed-above
  (is (= {:mode :full :tuples [[1 :a] [1 :b] [2 :a] [2 :b]] :space 4} (s/inputs [[1 2] [:a :b]] 10 1)))
  (let [{:keys [mode space tuples]} (s/inputs [(range 100) (range 100)] 50 1)]
    (is (= :mixed mode))
    (is (= 10000 space))
    (is (some #{[99 0]} tuples) "every value of each parameter around the first values")
    (is (some #{[0 99]} tuples))
    (is (= tuples (:tuples (s/inputs [(range 100) (range 100)] 50 1))) "the sample is deterministic")))

(deftest call-with-timeout-reports-each-outcome
  (is (= {:ok 3} (s/call-with-timeout + [1 2] 1000)))
  (is (instance? ArithmeticException (:thrown (s/call-with-timeout / [1 0] 1000))))
  (is (= {:timeout true} (s/call-with-timeout (fn [] (Thread/sleep 5000)) [] 50)))
  (is (instance? ArithmeticException (:thrown (s/call-with-timeout (fn [] (map #(/ 1 %) [1 0])) [] 1000)))
      "a throw inside a lazy result counts"))

(deftest fresh-values-are-built-per-call
  (let [n (atom 0)
        v (s/fresh "counter" #(swap! n inc))]
    (is (= 1 (s/realize v)))
    (is (= 2 (s/realize v)))
    (is (= "counter" (s/describe v)))))

(deftest descriptions-are-bounded
  (is (= {:str-len 30 :head "aaaaaaaa" :tail "aaaaaaaa"} (s/describe (str/join (repeat 30 "a")))))
  (is (= {:bytes 3} (s/describe (byte-array 3))))
  (is (= 20 (count (s/describe (vec (range 100))))))
  (is (= "#object Object" (s/describe (Object.)))))

(deftest a-sweep-finds-the-untyped-overflow
  (let [r (s/sweep-fn {:ns 'pruvo.fixture.numeric :fn 'add :arity 2
                       :doms [[0 1 Long/MAX_VALUE] [0 1]] :junk? false
                       :frame-prefix "clojure.lang.Numbers"}
                      #{} #{})]
    (is (= {:returned 5 :exception 1} (:counts r)))
    (is (= 1 (count (:gaps r))))
    (is (= "java.lang.ArithmeticException" (:exception (first (:gaps r)))))
    (is (re-find #"^clojure.lang.Numbers" (str (:frame (first (:gaps r))))))))

(deftest a-sweep-counts-typed-refusals-as-allowed
  (let [r (s/sweep-fn {:ns 'pruvo.fixture.numeric :fn 'add-bounded :arity 2
                       :doms [[0 2000000] [0]] :junk? false}
                      #{::fx/out-of-range} #{::fx/out-of-range})]
    (is (= {:returned 1 :typed 1} (:counts r)))
    (is (empty? (:gaps r)))))

(deftest junk-values-join-every-domain
  (let [r (s/sweep-fn {:ns 'pruvo.fixture.numeric :fn 'add-bounded :arity 2 :doms [[0] [0]]}
                      #{::fx/out-of-range} #{::fx/out-of-range})]
    (is (= (let [n (count (distinct (cons 0 s/junk)))] (* n n)) (:tried r)))
    (is (pos? (get-in r [:counts :exception] 0)) "ill-kinded values throw untyped")))

(deftest doc-keys-and-option-domains
  (is (= #{:max-ms :first-ms :x} (s/doc-keys "Waits :first-ms up to :max-ms." {:x 1})))
  (is (= (+ 5 (count s/opt-values)) (count (s/opts-domain [:k])))))

(deftest string-and-byte-domains-grow-with-the-mined-lengths
  (is (some #(= 3 (count %)) (s/strings-for [3])))
  (is (some #(= 7 (count %)) (s/byte-arrays [7]))))

(def ^:private stop?
  "Ends the spinning calls of these tests, which ignore interrupts."
  (atom false))

(defn- spin-until-stopped
  [counter]
  (loop [] (swap! counter inc) (when-not @stop? (recur))))

(deftest call-with-timeout-bounds-forcing-a-lazy-result
  (reset! stop? false)
  (try
    (let [r (deref (future (s/call-with-timeout
                            (fn [] (filter neg? (take-while (fn [_] (not @stop?)) (range))))
                            [] 100))
                   2000 ::hung)]
      (is (:timeout r) "a lazy result that never yields an element times out instead of hanging"))
    (finally (reset! stop? true))))

(deftest call-with-timeout-reports-a-call-it-could-not-stop
  (reset! stop? false)
  (try
    (let [spins (atom 0)]
      (is (= {:timeout true :running true}
             (s/call-with-timeout (fn [] (spin-until-stopped spins)) [] 100))))
    (finally (reset! stop? true)))
  (is (= {:timeout true} (s/call-with-timeout (fn [] (Thread/sleep 5000)) [] 50))
      "an interruptible call is stopped"))

(def ^:private spinner-calls (atom 0))

(defn spin
  "Counts its calls, then spins without checking the interrupt flag."
  [_]
  (swap! spinner-calls inc)
  (spin-until-stopped (atom 0)))

(deftest a-sweep-stops-a-function-after-a-call-it-could-not-stop
  (reset! stop? false)
  (reset! spinner-calls 0)
  (try
    (let [r (s/sweep-fn {:ns 'pruvo.sweep-test :fn 'spin :arity 1 :doms [[1 2 3 4 5]]
                         :junk? false :timeout-ms 50}
                        #{} #{})]
      (is (= 1 @spinner-calls) "no second call overlaps the one still running")
      (is (= {:timeout 1 :skipped-running 4} (:counts r))))
    (finally (reset! stop? true))))
