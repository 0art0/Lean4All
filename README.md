# Rocq4All

Rocq4All is a verified checker for the type theory of Lean, developed in Rocq
on top of a fork of [MetaRocq](https://github.com/MetaRocq/metarocq). Its
syntax is fully annotated: each node carries the data its typing rule needs,
so conversion is typed and syntax-directed. The extracted environment checker
reads Lean exports directly through the
[Lean-to-Template importer](tools/lean-template-import/README.md).

The CSLib work on this branch adds a two-phase Lean checker, a compact importer,
and faster inductive checking. An optional native locally nameless checker
provides a benchmark path. See the [CSLib implementation and benchmark
summary](prototype/fast-checker/README.md).

The extracted pipeline `pipeline/checker.exe` reads both Lean exports
(lean4export 3.1) and the `rocq4all` dialect of the same format
([export/FORMAT.md](export/FORMAT.md)), detected from the meta line, checks the
environment with the partial nested checker (`run_template_nested_kernel_environment`),
and prints the checked environment in the `rocq4all` dialect. The verdict is the
checker's. The checked environment reads back as the input up to a normal form, proved
for admissible inputs: `rocq4all` files that are `rocq_admissible`, and Lean exports that
are `lean_admissible` (constants, inductive types with their recursors and quotients,
projections in constants only; every Lean export of the test suite except the fixtures
that witness the exclusions, [export/FORMAT.md](export/FORMAT.md) section 15). The Lean reader and the translation are Rocq code
(`export/theories/Lean*.v`); the pipeline's theorems are `run_unified_main_sound` and
`run_unified_roundtrip` in `safechecker/theories/pipeline/TemplateNestedExportPipeline.v`.
A successful execution is sound under the kernel certificate; no universal
termination theorem is required. Nested Template blocks are checked by default.
Lean nested eliminators are translated to nested fixpoints and checked, including
record, recursive, repeated and indexed container examples. Their general
read-back correspondence remains outside the ordinary-recursor theorem.
Exit codes: 0 accept, 1 reject, 2 declined or parse error, 3 usage.

`pipeline/checker.exe --incremental INPUT [OUTPUT]` checks completed declarations
as it reads either Rocq or Lean exports. For Rocq, it validates the actual global
universe context once, then checks each new declaration against the cached checked
prefix. Kernel proofs relate accepted and rejected runs to the ordinary checker
on the exact parsed input, with identical printed output on acceptance. It keeps
reading after a rejection so later malformed records still produce a parse error.
When `OUTPUT` is omitted, incremental checking returns only its verdict and
skips constructing the serialized checked environment. Kernel-checked execution
correspondence theorems preserve every verdict and refusal diagnostic; acceptance
uses the same declaration checks and existing soundness assumptions. Request
`OUTPUT` to obtain the original checked bytes for replay. The internal verdict
API has an empty acceptance payload, not a printable checked environment.
Acceptance is reported only at EOF. Lean's incremental translation has the
[separate guarantees and limits](tools/lean-template-import/README.md#incremental-lean-checking)
described by its importer. This mode excludes `--bisect`, `--explain`, `--back`,
and `--reprint`; use the ordinary path for those diagnostics. Run
`make -C pipeline incremental-test` for both dialects, including raw replay of
accepted output. Incremental checking does not remove Rocq quotation/export
limitations or the retained term/name/universe tables.

Recursive Rocq quotation monomorphises sort-polymorphic dependencies at each
concrete quality vector. It uses the instance substitution used by Rocq's OCaml
extraction, while preserving distinct `Prop`, `SProp` and `Type` copies, opaque
proof bodies, universe-level polymorphism and instantiated constraints. Constants,
inductives, cases, projections and their references use collision-free copy names.
Only copies reached from the quoted term are emitted. Standalone quotation cannot
emit that dependency environment and rejects quality-bearing references; use
`MetaRocq Quote Recursively` for them. Unresolved quality variables still require
a concrete instantiation. The public checker validates the resulting ordinary
export; this does not add a general theorem about the quotation implementation.
The checker still selects exactly one propositional sort: use `--prop` for Prop
or `--sprop` for SProp. A quoted environment using both is not accepted in either
mode; monomorphisation does not merge those sorts.

Resolved Lean names reuse their rendered kernel-name keys through a bounded
weak cache (8,192 entries plus one weak recent entry), keyed by exact immutable
name identity. The Rocq sharing helper requires its computation to equal the
original renderer. During native extraction, an OCaml compiler-AST pass hoists
closed bytestring literals in the `TemplateNat` modules into module-local
constants; dynamic string constructors retain their ordinary computation.
The build uses `compiler-libs.common` from the same OCaml 4.14 toolchain.
These optimizations are part of the existing trusted extraction/runtime path;
they preserve the checked environment and require no new checker assumption.
`make -C pipeline test` includes cache/reference, scope/GC, compiled literal
transformation and accepted-output replay controls.

Numeral candidate discovery also uses a bounded weak cache: at most eight exact
immutable declaration prefixes, with 2,048 constant/universe-instance entries
per prefix. It remembers the reference candidate, including absence of a
candidate. Temporary signatures, sibling prefixes and universe instances stay
separate. A Rocq exactness lemma preserves the original candidate function;
the arithmetic evaluator still checks the proposed numeral's actual type and
conversion independently. No typing or conversion verdict is cached.
`pipeline/numeral_candidate_tests.exe` compares the reference computation and
exercises alias/shadowing behavior, instance and prefix eviction, and GC.

Demanded conversion prefers direct head dependencies and transparent projection
wrappers before unrelated higher-height heads. When both demanded heads name
the same constant, positive argument congruence takes precedence over
abbreviation/getter unfolding for closed applications, closed value prefixes,
and function-valued getters with remaining method arguments. Other open
dependent abbreviations keep unfolding first:
comparing their recursive parameters eagerly can expand classical-choice
packages unnecessarily. Closed type parameters alone do not qualify as a closed
value prefix. The method observation checks the declared return telescope,
so an arbitrary dependent value getter is not mistaken for a method. These are
scheduling hints, not typing judgments. Unsuccessful argument comparisons retain
ordinary unfolding, including getters that discard unequal arguments. A
getter must project a supplied argument or its projection path, rather than a
computed producer. In particular, projecting the course-of-values machinery in
`Nat.brecOn` does not make `Nat.mul` a getter. Direct getter observations skip
producer-binding lets and case branches returning outer parameters. These
read-only observations inspect head spines, dictionary fields and one transparent
projection alias; they do not evaluate fields or proofs. Unknown shapes keep the
original height ordering, and height zero still defers speculative unfolding.
Every selected step uses the original body; unsuccessful positive probes retain
ordinary conversion. Soundness and progress reuse the existing demanded-step
proofs, without new conversion rules, normalization assumptions or search fuel.
The scheduling ideas follow the [Rocq kernel strategy work](https://github.com/theostos/rocq/commit/44740af89de678610705d8bd0433dc99e38bba8c),
adapted to this checker rather than replacing the host Rocq kernel. Preference
certificates and the genuine `ProjectionOrder` Lean fixture cover dependency
direction, marked definitions, unused arguments and rejection of changed payloads.

Nested argument probes retain an independent recursive comparison layer before
falling back to eager reference reduction. This lets polynomial and dictionary
arguments use the same lazy scheduling available to their enclosing comparison.
The oracles form a finite, acyclic composition; each guarded positive result
replays in its underlying machine, and ordinary comparison handles declined
probes. Soundness and readiness use the existing normalization and injectivity
assumptions. There is no new conversion rule, fuel parameter or verdict cache.

Closed relevant local definitions can also supply candidates for Boolean
arithmetic. The checked proposal validates the local context, independently
checks the original expression at its Boolean type, and confirms conversion to
the candidate with the completed comparator before returning the computed
Boolean. Irrelevant proofs and open definitions are not expanded. Candidate
construction itself carries no authority to accept a conversion.

Boolean certificates can likewise resolve transitive closed local data before
checking a closed candidate with a frozen preceding arithmetic backend. Both
original and candidate are independently typed; their conversion is checked by
the completed comparator, and either Boolean result needs a positive frozen
comparison. The resulting proposal replays the original head execution under
the existing assumptions. Read-only integer-magnitude and monomial-degree
hints also feed the checked scalar fallback only after existing worker parsers
decline. Actual numeral, carrier and function validation remains authoritative.

During local head execution, exposed constructor projections suppress broad
literal-demand dispatch, so an incidental natural literal in an unrelated
record field does not force independent eager execution. Dedicated character,
string and arithmetic recognizers retain their original routing, as does the
byte-sized projection exception. Arithmetic validators and ordinary reduction
remain in charge.

## Layout

| Directory | Content |
|---|---|
| `utils`, `common` | Shared libraries, universes and environments |
| `template` | Template syntax, quoting plugin, and PCUIC translations; see its [README](template/README.md) |
| `pcuic` | Annotated syntax, typing, typed conversion and the normal-form developments |
| `safechecker` | Executable conversion and type checking with soundness and completeness proofs; see its [README](safechecker/theories/README.md) |
| `setmodel` | A set model of the kernel: consistency for the structural guard; see its [README](setmodel/README.md) and [NOTICE](setmodel/NOTICE) for the vendored ZF library (CC-BY-4.0) |
| `export` | The NDJSON export format: verified JSON layer, `rocq4all` dialect, Lean reader and translation; see [FORMAT.md](export/FORMAT.md) |
| `pipeline` | The extracted import, check, print executable and its tests |
| `tools` | The Lean importer and build helpers |

Inside `safechecker/theories`, implementations and their proofs are grouped into
`pcuic-typechecker`, `template-cumulativity-checker`, `template-typechecker`, `nested-checker`,
`almost-untyped-template-checker` and `environment-checker`, with checker-facing
`pipeline` proofs. Shared PCUIC helpers live in `pcuic/theories`, Template bridge
helpers in `template/translation`, and `PartialFixpoint` in `utils/theories`. The
[checker directory guide](safechecker/theories/README.md#checker-directories)
describes the entry points and dependencies. Checker modules retain their logical
namespaces; shared helpers use the namespaces of their owning projects.

## Building

The development needs:

- Rocq from the `master` branch, with OCaml 4.14;
- [Equations](https://github.com/mattam82/Coq-Equations) from its `main` branch.

The build includes the [Rocq4All adaptation of rocq-partial](utils/partial).

```sh
opam pin add -n rocq-equations git+https://github.com/mattam82/Coq-Equations.git#main
opam install rocq-equations

./configure.sh local
make -j 4
```

`make checktodos` fails on any admitted proof. `make checkclosure` reports
statements that are proved somewhere and still assumed elsewhere.

`make all` compiles every registered theory, including the quoting-plugin
tests, both checkers, and the set model. It also runs `make check-build-coverage`,
which rejects unregistered Rocq sources, duplicate or missing manifest entries,
and projects omitted from the root build.

`make -j 4 all-local` additionally builds the extracted pipeline executables
and the optional conversion proof benchmarks. This needs `ocamlfind` and
`rocq-runtime.kernel`. Afterward, `python3 tools/check-build-coverage.py --built --local`
checks that every selected source has a successful build artifact matching its
current contents. Omit `--local` to check just the default theory build.
Runtime pipeline tests are separate: `make -C pipeline test`.
`make ci` builds `all-local` and verifies its source coverage and build artifacts.

The two Rocq adapters under `tools/lean-arena-pipeline` require the external
arena/extraction-plugin setup described in its [README](tools/lean-arena-pipeline/README.md).
They are explicitly accounted for by the coverage check and are outside both
local build targets.

`./configure.sh` records the Rocq it finds on `PATH` (`ROCQBIN` in
`Makefile.conf`), and `make` then builds with that Rocq whatever the shell's
`PATH` says: the generated makefiles, the compiled libraries and the quoting
plugin all depend on one Rocq version (rocq-dev, 9.4+alpha), and `make all`
fails fast with a message if another one is selected. To change the Rocq,
put it on `PATH` and rerun `./configure.sh local`.

After pulling changes that add subprojects, rerun `./configure.sh local` before
building. In particular, `export/_RocqProject` must contain the binding
`-R ../utils/theories MetaRocq.Utils`. Configuring without `local` selects the
global mode, which expects dependency libraries to be installed; it does not
use the sibling source directories.

## Documentation

- [Lean typing and conversion](docs/lean-typing-theory/README.md): a ten-page PDF with rules and proof sketches, documenting revision `5582ad983`.
- [PLAN.md](PLAN.md): proved results and the open assumptions.
- [TO_REVIEW.md](TO_REVIEW.md): specification choices awaiting review.

## Credits

Rocq4All is derived from MetaRocq, whose authors hold the copyright of the
code it inherits:

```
Copyright (c) 2014-2023 Gregory Malecha
Copyright (c) 2015-2025 Abhishek Anand, Matthieu Sozeau
Copyright (c) 2017-2023 Simon Boulier, Cyril Cohen
Copyright (c) 2017-2025 Nicolas Tabareau, Yannick Forster, Théo Winterhalter
Copyright (c) 2018-2023 Danil Annenkov
Copyright (c) 2020-2023 Jakob Botsch Nielsen, Meven Lennon-Bertrand
Copyright (c) 2022-2025 Kenji Maillard
Copyright (c) 2023      Jason Gross
```


This software is distributed under the terms of the MIT license.
See [LICENSE](LICENSE) for details.

The native pipeline adds an advisory integer hash to each extracted Template term
node. Constructors combine the hashes already stored in their children;
declaration-scoped syntax caches read that field instead of traversing the term
again. Exact input identity, binder depths, substitution arguments and universe
instances still select transformation results. Hash collisions never establish
syntax equality, typing or conversion, and the reference equality functions
ignore the metadata fields.

Native constructors reuse exactly matching immutable nodes through a bounded
weak table. A matching hash is insufficient: constructor tags, binder names and
relevance, universe data, case predicates and inversion data, branch contexts,
recursive definitions and every other payload must match. Recursive children
must already be physically identical. Primitive floating-point payloads use
conservative physical identity, preserving signed zeros and NaN payloads.
The table retains no discarded syntax and clears after one million insertions.

Lifting, substitution and closedness checks memoize reference-computed results
within one root call, keyed by exact node identity and binder depth; lifting
and substitution also require the same parameter object. These scopes restore
their previous state on return or exception and store at most 100,000 results.
Capacity limits affect reuse only; uncached operations run the original body.
This preserves shared graphs without evaluating proof terms or caching typing
or conversion verdicts. Differential tests obtain the untouched recursive
algorithms directly from the Rocq extraction, alongside collision, metadata,
large shared-graph, weak-collection and capacity controls.


A second native integer summarizes the exact substitution-safety predicate:
it records the least de Bruijn cutoff for which the term is unchanged by
substitution, together with whether all application spines are canonical.
Constructors derive this summary from their children, accounting for binders,
case contexts and mutual fixpoints. `TemplateSyntaxSummary.syntax_summary_exact`
proves that the corresponding source-level summary check equals the original
`syntax_supported` predicate for every raw term and cutoff. This is not a
closedness or typing judgment: named variables, for example, follow the original
substitution predicate. Noncanonical applications still take the original
transformation path. Oversized bounds use an explicit unknown marker and run
the original check. The summary adds no retained lookup table and does not
replace structural equality or conversion. Its native encoding and constructor
invariant remain within the trusted representation pass described below.

`pipeline/cache_term_hashes.ml` uses OCaml typed constructor identities to update
only Template terms, including aliases, while retaining every logical field.
The build first types the original extraction, preserves its interfaces, applies
this native representation pass, and compiles the result again. Native test
sources use `pipeline/prepare_term_test.py` for the same translation. This is
part of the existing trusted extraction/runtime boundary; it is not a new
calculus rule or a proof of the OCaml compilation pass. NDJSON formats are
unchanged.

Two exact literal-demand bits share the scope-summary word. They follow the
arithmetic dispatch traversal: a compact Nat is present, or a constant may
provide a literal candidate. The Rocq `syntax_demand_fast_exact` theorem proves
that a positive literal bit and the absence of both bits preserve the original
scan for every constant-observation callback. Possible aliases still use the
original declaration lookup. This removes repeated scans without changing
selection, even for open terms containing closed computations; it adds no
closedness-based scheduling gate or typing/conversion verdict cache. Native
summary tests compare both bits and the optimized dispatch with independent
recursive references across all constructors, scope overflow and shared DAGs.

The internal native `Ast.term` constructor layout and Marshal
snapshots are specific to this build; clients should use the generated
`Ast.cached_Rocq_t*` constructors or the preparation script rather than assuming
the original native layout.

### Downstream Lean arena runner

[`tools/downstream-arena`](tools/downstream-arena/README.md) prepares the pinned
coordinated downstream source, builds and caches proof-preserving Lean exports,
and runs configurable checker versions with time/memory limits, per-declaration
progress, JSON/Markdown reports and optional raw replay. It supports named proof
closures, source prefixes and full CSLib runs. The older arena integration is
retained separately.

Arithmetic context validation has a second, acyclic stage. The generic
arithmetic runtime accepts a context validator together with its correctness
contract. The production stage checks original context declarations through the
preceding certified worker, whose own context validation remains the original
reference algorithm. This prevents large closed natural-number tests in context
types from falling into unary reference reduction. All original context, carrier,
function and conversion checks remain; the stage adds no acceptance cache or
mathematical assumption.

Successful arithmetic context evidence is reused through two separate fixed
reference hooks, for the base and staged validators. Each Rocq hook accepts a
computation accompanied by equality to that exact validator. Native reuse keys
include the physical declaration prefix, universe comparison and sort/instance
callbacks, and every context name/relevance/body/type field. Weak context and
environment tables are bounded; failed or interrupted validation is never stored.
A miss runs the original validator. This reuses established context evidence,
not term inference or conversion answers, and extends the existing trusted
native reference-observation sharing boundary. Changed context-record schemas
are rejected by the native transformer.

Arithmetic context extension also reuses successfully computed sort lists for
exact context prefixes. The native pass wraps only the original `direct_context`
function, with all its inputs in the key and an empty outer context; a changed
backend, signature, universe comparison, guard or validity callback cannot reuse
that evidence. Immutable completed signatures and backend records are shared by
exact construction inputs to keep identity stable. Pure `direct_cast_view`
results use separate bounded weak sharing. Neither term-inference results nor
conversion answers are cached. Unknown function schemas fail before native
rewriting; locally shadowed helpers retain their implementation.
