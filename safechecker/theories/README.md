# Direct Template checking

The supported checker operates on raw Template syntax. Structural walks recurse
on syntax and lists; semantic recursion uses rocq-partial's `computational_pfix`.
There is no budget parameter or retry loop over bounded evaluators.

## Persistent algebraic universe checking

`Common.UniverseState` separates preparing a certified solver model from querying
or extending it. A state contains its level/constraint context and either a model
or an inconsistency marker. Incremental extensions declare only fresh levels and
enforce only the new constraints. Queries mentioning additional levels extend the
level context without replaying the original constraints. Inconsistent contexts
retain the existing vacuous-entailment semantics.

The curried universe inequality, equality and constraint decisions capture this
state before their query arguments. Template conversion shares one equality
checker between sort and instance comparisons; direct instance checking retains a
constraint checker. Constructor universe bounds reuse one sort checker. The direct
environment traversal captures its declaration-universe checker once: each
polymorphic declaration extends the same global model independently, so local
constraints cannot escape into sibling declarations. This is persistent model
reuse; query-result memoization is not implemented.

`UniversesDec.prepared_universes` bundles the model and its correctness proof.
A constant's conversion and instance checks share one bundle. An inductive block
passes one bundle through arity checking, all constructor lists and mutual bodies,
and the final constructor-sort bounds. Standalone staged-constructor and arity
entry points prepare the same bundle once. Declaration-universe admissibility
continues to use its independently extended global state; it does not leak local
constraints between declarations.

All operations retain their existing specifications. The new state and decision
proofs are closed under the global context. The general algebraic solver is retained,
including constraints involving maxima; no atomic-graph approximation is used.

After `make common`, run `python3 tools/test-universe-state.py`; add `--benchmark`
to compare against the previous rebuild-per-query implementation. The tests cover
17 state regressions and 343 differential operand/context combinations, checking
both booleans and decision procedures. Three additional Rocq examples check that
the decision wrappers compute inside the kernel/VM, and four declaration tests
check sibling isolation, inconsistent unions, undeclared levels and level clashes.
Preparation is eager, so repeated-query workloads are the intended optimization.
On a synthetic 32-constraint chain with
50 repetitions, one run measured 1.4x for repeated inequality and 15x for sibling
consistency checks, including preparation in the reused-state timings. These are
solver microbenchmarks, not whole-checker speedups; `--size` and `--iterations`
control the workload.

Complete-check benchmarks can be run with
`python3 tools/benchmark-universe-environments.py --baseline /path/to/built/baseline
--workdir /tmp/universe-benchmark --repeat 100 export.ndjson ...`.
Both trees must already be built. The runner extracts and builds only in the
chosen working directory, uses the same importer and existing guard for both
versions, imports each input once, and measures repeated complete environment
checks. Its JSON records verdicts, CPU/wall time, allocation, source revision/diff
hashes and input hashes. Unsupported imports and timeouts are recorded separately
and are not counted as accepted-library checks. The existing accepting guard is
still a parameter; these benchmarks do not certify a concrete guard checker.


Measured against first-pass commit `fc8dd08ac`, 100 complete native checks per
export gave the following medians. Both variants accepted every listed input;
imports run once outside the measured checks.

| Export | Declarations | Baseline CPU | Shared CPU | Allocation reduction |
| --- | ---: | ---: | ---: | ---: |
| List | 6 | 0.721 ms | 0.700 ms | 3.8% |
| Binary tree | 2 | 0.685 ms | 0.655 ms | 3.5% |
| ULift | 12 | 2.043 ms | 1.877 ms | 10.8% |
| Projection example | 36 | 15.920 ms | 15.885 ms | 5.6% |

The projection timing is effectively unchanged on this shared host. These are
small real exports, not a large-library performance claim: the core export
stops in the importer at unsupported nested inductives, before checking.
Input hashes and measurement provenance are in
[`tools/benchmarks/universe-environments.json`](../../tools/benchmarks/universe-environments.json).
The full safechecker and `UntypedSafeChecker` builds pass after integrating
`fully-annotated-syntax` through `2e4dbc319`. The 17 state regressions, 343
differential cases, and 13 extracted environment tests pass; prepared decisions
are closed under the global context, and environment soundness/completeness
introduce no assumptions beyond the existing audit baseline.

## Environment checking

[`TemplateDirectKernelEnvironment.v`](TemplateDirectKernelEnvironment.v) exports
`check_template_kernel_environment` and its soundness theorem. It checks complete
Template environments, including constants, mutual inductive blocks, constructor
formation, positivity, universe and elimination constraints, and projections.
[`TemplateDirectKernelCompleteness.v`](TemplateDirectKernelCompleteness.v)
proves acceptance of erasures of well-formed environments.

[`TemplateDirectInductiveCheck.v`](TemplateDirectInductiveCheck.v) checks
parameters and indices in the completed prefix, checks constructors against
pending signatures, then attaches the checked constructor and projection data.
[`TemplateDirectInductiveCorrectness.v`](TemplateDirectInductiveCorrectness.v)
and [`TemplateDirectInductiveCompleteness.v`](TemplateDirectInductiveCompleteness.v)
provide termination, soundness, and completeness results.

## Terms, conversion, and positivity

[`TemplateDirectCheck.v`](TemplateDirectCheck.v) implements direct inference and
checking. Its companion `TemplateDirectCheck*` files cover casts, global heads,
cases, projections, recursive blocks, and application spines, together with
soundness and completeness proofs. Runtime results are Template terms; PCUIC
annotations and typing witnesses occur in the proofs.

[`TemplateConversionTwoContexts.v`](TemplateConversionTwoContexts.v) runs the
split conversion step with `computational_pfix`. The `TemplateConversionSplit*`
files establish its contracts. [`TemplateStagedConversion.v`](TemplateStagedConversion.v)
and [`TemplateStagedTotality.v`](TemplateStagedTotality.v) extend those contracts
to pending inductive signatures. Structural erasure coherence is proved in
[`TemplateConversionVerdicts.v`](TemplateConversionVerdicts.v).

[`TemplateDirectPositivity.v`](TemplateDirectPositivity.v) implements partial
positivity checking with `computational_pfix`; its correctness, reflection, and
completeness companions relate successful answers to kernel positivity.

The separate [`UntypedSafeChecker`](../../UntypedSafeChecker) development reuses
these conversion libraries for its one-context checker.

## Assumptions and retained support

The proofs retain their normalization, injectivity, comparison, and guard
contracts. Guard implementations are passed explicitly; a concrete certified
guard is still an implementation obligation. Partial computations require the
appropriate domain proofs before they can be observed. Removing bounded
algorithms does not turn arbitrary ill-typed reduction into a terminating
procedure.

The former annotated recovery checker, bounded normalizer and positivity
workers, budget-search wrappers, and their dedicated tests are retired. Some
older filenames remain for shared typing, certificate, and metadata lemmas used
by the direct checker; they no longer provide bounded checking entry points.

## Validation

Build the library with `make safechecker` from the repository root. The project
includes the direct, staged, conversion, and positivity regression modules.
Then run `python3 tools/test-direct-environment.py` to extract the public direct
environment checker and exercise it as OCaml. Use `--switch NAME` when a different
opam switch contains the repository's Rocq compiler.

### Proof compilation times

After a build, `python3 tools/report-proof-times.py --files` ranks proof
construction and kernel-checking times from Rocq's `.aux` files. Stale sources,
incomplete builds, and orphaned timing files are skipped. Use `--json --limit 0`
to save all timings for comparison; file totals also include imports and
definition elaboration.

Profiling the universe branch identified repeated expansion of large dependent
proofs. Application-shape reasoning now has a small separate lemma, certificate
children use a generic forest-membership bound, positivity of certificate sizes
uses the successor rule directly, and case/relevance proofs preserve shared
definitions or reuse bind transport. The theorem statements and checking
algorithms are unchanged.

Indicative local samples on Rocq 9.4+alpha, in seconds of proof construction plus
kernel checking:

| Proof | Before | After |
| --- | ---: | ---: |
| `template_direct_infer_correct` | 55.252 | 0.308 |
| `comparison_certificate_child_smaller` | 28.385 | 0.002 |
| `certified_derivation_size_positive` | 30.190 | 1.312 |
| `try_compare_origin_cases_total` | 52.966 | 33.084 |
| `template_split_relevance_accessible` | 29.667 | 14.422 |

The samples and unchanged-statement hashes are recorded in
`tools/benchmarks/proof-compilation.json`. These are individual-proof timings,
not a measurement of total parallel-build speedup. Other conversion proofs
remain visible in the report for subsequent profiling.

Both SafeChecker and UntypedSafeChecker rebuild successfully. The 13 extracted
environment checks and the 17/343 universe regression/differential checks pass.
Eight assumption audits, including public environment soundness and completeness,
add no assumption names to the existing baseline.
