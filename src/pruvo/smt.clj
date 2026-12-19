;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.smt
  "SMT-LIB scripts over the declarations and path conditions of a symbolic
   run, and the reading of a solver's answers. Every goal is checked in its
   own push/pop scope and announced by an echo line, so one solver process
   answers many goals and each answer can be told apart."
  (:require [clojure.string :as str]))

(defn sort-name
  "The SMT-LIB sort of a symbolic sort."
  [s]
  (if (= s :bool) "Bool" "(_ BitVec 64)"))

(defn declarations
  "One declare-const line per distinct [name sort] declaration."
  [decls]
  (for [[n s] (distinct decls)] (str "(declare-const " n " " (sort-name s) ")")))

(defn script
  "The SMT-LIB script that checks each goal ({:name kw :assert [bool terms]})
   over the declarations and asks for the values of vars after a sat answer."
  [decls goals vars]
  (str/join "\n"
            (concat ["(set-option :produce-models true)" "(set-logic QF_BV)"]
                    (declarations decls)
                    (mapcat (fn [{:keys [name assert]}]
                              (concat [(str "(echo \"goal " (clojure.core/name name) "\")") "(push 1)"]
                                      (for [a assert] (str "(assert " a ")"))
                                      ["(check-sat)"]
                                      (when (seq vars) [(str "(get-value (" (str/join " " vars) "))")])
                                      ["(pop 1)"]))
                            goals)
                    ["(exit)"])))

(defn bv-value
  "The signed long of an SMT-LIB bit-vector literal in hex (#x..) or binary
   (#b..) notation."
  [base digits]
  (.longValue (BigInteger. ^String digits (int (if (= base "x") 16 2)))))

(defn model-values
  "{name long} of the bit-vector values a get-value answer names. A name is
   any SMT-LIB simple symbol, so Clojure-style names such as max-ms or n?
   are read as declared."
  [text]
  (into {} (for [[_ v base x] (re-seq #"\(([A-Za-z0-9_~!@$%^&*+=<>.?/\-]+) #([xb])([0-9a-f]+)\)" text)]
             [v (bv-value base x)])))

(defn parse-output
  "{goal-keyword {:status \"sat\"|\"unsat\"|\"unknown\"|nil :model {name long}}}
   from the output of a script. A goal whose block holds no status, because
   the solver stopped or failed, has status nil."
  [out]
  (into {}
        (for [b (rest (str/split (or out "") #"\"?goal "))
              :let [[nm & lines] (str/split-lines b)
                    nm (str/replace nm "\"" "")
                    status (first (filter #{"sat" "unsat" "unknown"} (map str/trim lines)))]]
          [(keyword nm) {:status status :model (model-values b)}])))

(defn range-term
  "The bool term that holds when the bit-vector term t lies within lo and hi."
  [t lo hi]
  (str "(and (bvsge " t " " (format "#x%016x" (long lo)) ") (bvsle " t " " (format "#x%016x" (long hi)) "))"))
