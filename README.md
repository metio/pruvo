<!--
SPDX-FileCopyrightText: The pruvo Authors
SPDX-License-Identifier: 0BSD
-->

# pruvo

pruvo checks claims about Clojure functions over every input of a type. It executes a function's real source symbolically over 64-bit bit-vectors, turns each path that breaks a claim into an SMT-LIB goal, and asks z3 or cvc5 whether some input reaches it. A goal the solver answers sat comes with a model, which pruvo replays on the real function. Beside the symbolic layer it carries a boundary-value sweep and a bounded explicit-state checker, and a registry with a recall suite that re-runs recorded checks and reports every verdict that changed. *Pruvo* is Esperanto for proof.

pruvo holds the generic engine only. The targets, recorded rows and mutants of a project live in that project's own tree.

## Depending on pruvo

pruvo is consumed as a [tools.deps git dependency](https://clojure.org/reference/deps_edn#deps_git); there is no Maven artifact. Every release is a calendar-versioned tag; pin both the tag and its commit:

```clojure
;; deps.edn or bb.edn
{:deps {io.github.metio/pruvo {:git/url "https://github.com/metio/pruvo"
                               :git/tag "<release tag>"
                               :git/sha "<the commit the tag points at>"}}}
```

## Runtime constraints

pruvo runs on the JVM and under babashka. It does not run in a GraalVM native image: the executor evaluates constants and interop calls with `eval` at run time, which a native image refuses. It depends on Clojure, [babashka.fs](https://github.com/babashka/fs) and [babashka.process](https://github.com/babashka/process), which babashka carries built in.

## SMT solvers

pruvo ships no solver and metio/packages carries none, so z3 or cvc5 is an external prerequisite. pruvo finds each through its environment variable, `PRUVO_Z3` or `PRUVO_CVC5`, which names an executable taking the solver's own arguments, and otherwise as `z3` or `cvc5` on the `PATH`. `bb pruvo solvers` prints what it found. A wrapper that runs a solver in a container works as well as a native binary:

```sh
#!/usr/bin/env bash
exec podman run -i --rm --network none docker.io/<image with z3> z3 "$@"
```

pruvo reads SMT-LIB on the solver's stdin (`z3 -in -smt2 -t:<ms>`, `cvc5 --lang smt2 --incremental --tlimit-per=<ms>`), one solver process per call. z3 exits 1 when a script asks for values after an unsat answer; the answers are read from the output, and the exit code alone says nothing about them.

The cvc5 build matters for licensing: a cvc5 linked against CLN, GLPK, CoCoA or Normaliz is GPLv3, and one without them is under its modified BSD licence.

## Namespaces

- `pruvo.symbolic` executes real Clojure source over bit-vector `Sym`s. It reads every function it enters from a source root, unrolls `loop`/`recur` up to a bound (`*unroll*`, 8), enters protocol methods of records read from source, models symbolic records, bounded lazy `iterate`/`map`/`rest`, atoms whose value lives in the path heap, and vectors, maps and sets looked up with a symbolic key. Checked arithmetic forks on overflow, division on a zero divisor. A bit-vector `Sym` carries its box (`:long`, `:integer`, `:short`, `:byte`, `:bigint`), because some operations answer differently by box: a vector invoked with a Short throws, and `int?` is false for a BigInt. A form it has no semantics for ends its own path as `:unsupported`; the other paths go on. `*stubs*` replaces a function by a model, and `*type-only*` names the predicates that look only at a value's type, such as a project's protocol check.
- `pruvo.smt` writes the SMT-LIB script of a run, one push/pop scope per goal announced by an echo line, and reads the solver's answers and models.
- `pruvo.solver` finds z3 and cvc5 and runs a script through one of them.
- `pruvo.box` assigns box kinds: the range terms of narrow boxes, boxing the arguments of a call, and reboxing a model value before it replays.
- `pruvo.target` checks one target: a call on symbolic inputs whose paths become gap, property, unexplored and reach goals. `refusal-classifier` encodes the claim that a function returns or refuses with an `ex-info` whose `:type` lies in its own namespace; `strict-classifier` calls every other outcome a gap; a target may bring its own.
- `pruvo.verdict` gives each target result one verdict, `:violated`, `:unknown`, `:partial`, `:clean`, `:no-goals` or `:error`, and compares recorded rows with fresh ones.
- `pruvo.registry`, `pruvo.recall`, `pruvo.run` and `pruvo.cli` hold the registry format, the recall and check runs in child processes, and the command line.
- `pruvo.sweep` and `pruvo.box-sweep` call a function over boundary domains (`pruvo.domain`), once as given and once with every Long reboxed, and group every outcome that is not a typed refusal of the function's own namespace.
- `pruvo.state` is a bounded breadth-first explicit-state checker over real step functions, with invariants, transition properties, views and shortest counterexample traces.
- `pruvo.layers` gives sweep rows and checker rows verdicts that compare like the symbolic layer's.
- `pruvo.selftest` checks the executor's primitives against the real functions: for each of 152 cases the solver evaluates every path under each input and the result is compared with the real call, on Longs and on every other box.

## Checking a target

```clojure
(require '[pruvo.target :as t] '[pruvo.verdict :as v])

(def until-ms
  {:name "until-ms" :own-ns "my.clock" :vars ["AT" "NOW"]
   :build (fn [S] {:f #'my.clock/until-ms :args [(S "AT") (S "NOW")]})
   :replay (fn [m] (my.clock/until-ms (m "AT") (m "NOW")))})

(v/verdict (t/check until-ms {:src "src" :solver :cvc5}))
(t/check-box-assignments [until-ms] {:src "src" :solver :z3 :kinds [:long :short]})
```

`:build` receives `S`, which declares a named input and returns its `Sym`, and answers the call: `{:f var :args [..] :pre [bool terms] :heap {atom value}}`. `:prop` adds a property: a function of a path's value that answers the negation of what must hold as an SMT-LIB term. The rows of a result name each goal, its class, the solver's status, the model, and for a sat goal what the real function did with that model.

## Registry and recall

A registry is one EDN file; relative paths are read against its directory.

```clojure
{:roots     {"main" "../src" "mut-off-by-one" "mutants/off-by-one/src"}
 :suites    {:numeric {:run my.verify.numeric/run-suite :paths ["."]}}
 :recall    [{:suite :numeric :root "main" :box :long :recorded "rows/main-long.edn"}
             {:suite :numeric :root "mut-off-by-one" :box :long :recorded "rows/mut-off-by-one.edn"}]
 :check     [{:suite :numeric :box :long} {:suite :numeric :box :short}]
 :main-root "main"
 :solver    :cvc5
 :runtime   :bb}
```

A suite's `:run` function receives the run spec (the entry with `:label`, `:src`, `:solver` and `:out-dir`, plus the suite's `:options`) and returns pruvo.target result maps. Every entry runs in a child process (`bb`, or `java` with `:runtime :jvm`) with pruvo's classpath, the suite's `:paths` and the root, because two roots define the same namespaces.

```sh
bb pruvo validate verify/registry.edn          # structural problems and missing paths
bb pruvo recall verify/registry.edn [regex]    # re-run recall entries, compare with recorded rows
bb pruvo check verify/registry.edn pr-42 src   # run :check entries over src, compare with :main-root
bb pruvo rescore verify/registry.edn out/report-recall-….edn
```

`recall`, `check` and `rescore` write a report under `:out-dir` (`out`) and exit 1 when a verdict changed or a run failed. A recorded mutant whose verdict is `:violated` is the positive control: a recall that reports it clean shows that the engine lost the ability to find it.

## Development

The toolchain is in `.breto.edn` (`@jdk25 @clojure @lint`); run tools after `eval "$(breto env)"`.

- `bb test` runs the suite on the JVM (kaocha) and under babashka; `bb test:bb pruvo.target-test` runs one namespace. The solver-backed tests skip with a message when no solver is found, and fail instead with `PRUVO_REQUIRE_SOLVER=1`; `PRUVO_TEST_SOLVER=cvc5` picks a solver when both are present.
- `bb lint`, `bb analyze`, `bb fmt`, `bb reflection`, `reuse lint` and `breto run ci-lint` are the other checks CI runs.
