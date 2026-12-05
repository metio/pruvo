;; SPDX-FileCopyrightText: The pruvo Authors
;; SPDX-License-Identifier: 0BSD

(ns pruvo.run-test
  (:require [babashka.fs :as fs]
            [clojure.edn :as edn]
            [clojure.string :as str]
            [clojure.test :refer [deftest is]]
            [pruvo.run :as run]))

(deftest a-spec-runs-its-suite
  (let [rs (run/run-spec {:run 'pruvo.fixture.suite/run-suite :src "test" :solver :none :only ["pick"]})]
    (is (= ["pick"] (map :target rs)))))

(deftest a-spec-without-a-function-is-refused
  (is (= ::run/no-run (:type (ex-data (try (run/run-spec {:run 'unqualified}) (catch clojure.lang.ExceptionInfo e e))))))
  (is (= ::run/no-run (:type (ex-data (try (run/run-spec {:run 'pruvo.fixture.suite/absent}) (catch clojure.lang.ExceptionInfo e e)))))))

(deftest the-summary-counts-targets-and-errors
  (is (= {:spec {:a 1} :targets 2 :errors 1 :wall-ms 7 :solver-ms 5}
         (run/summary {:a 1 :src "x"} [{:solver-ms 5} {:error "e"}] 7))))

(deftest a-run-writes-the-results
  (fs/with-temp-dir [dir {}]
    (let [out (str (fs/path dir "out.edn"))
          printed (with-out-str (run/run-and-write (pr-str {:run 'pruvo.fixture.suite/run-suite :src "test" :solver :none}) out))]
      (is (= 3 (count (edn/read-string (slurp out)))))
      (is (str/includes? printed ":targets 3")))))
