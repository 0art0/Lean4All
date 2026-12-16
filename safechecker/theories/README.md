# Direct Template checking

The supported checker operates on raw Template syntax. Structural walks recurse
on syntax and lists; semantic recursion uses rocq-partial's `computational_pfix`.
There is no budget parameter or retry loop over bounded evaluators.

## Checker directories

Each checker directory contains its implementation, associated proofs and
regression tests. `pipeline` holds export and round-trip proofs. Shared PCUIC
helpers live in `pcuic/theories`, Template bridge helpers in
`template/translation`, and the generic `PartialFixpoint` utility in
`utils/theories`.
The directories retain the existing `MetaRocq.SafeChecker` and
`MetaRocq.UntypedSafeChecker` logical namespaces, so Rocq imports and theorem
names are unchanged.

| Directory | Implementation and proofs |
|---|---|
| [`pcuic-typechecker`](pcuic-typechecker/) | Typed PCUIC weak-head comparison, progress, soundness and completeness |
| [`template-cumulativity-checker`](template-cumulativity-checker/) | Two-context Template conversion, cumulative elaboration, annotation/readback support and correctness |
| [`template-typechecker`](template-typechecker/) | Core/full/staged term and declaration checking, supplied-normalizer comparison, shared positivity specifications and structural guards |
| [`nested-checker`](nested-checker/) | Nested positivity algorithms and their reflection, soundness, completeness and termination proofs |
| [`almost-untyped-template-checker`](almost-untyped-template-checker/) | One-context, almost-untyped conversion and all its soundness/completeness proofs |
| [`environment-checker`](environment-checker/) | Ordinary/nested environment assembly, uniformity and environment-level correctness/refinement |
| [`pipeline`](pipeline/) | Checker-facing export, eta-view and round-trip proofs |

The almost-untyped checker's correctness proofs also use the shared
nested-positivity normalization results. Declarative metatheory stays in
`pcuic`; set-model semantics stay in `setmodel`.

The main checking layers run from typed comparison through Template conversion,
term checking, nested positivity and environment assembly to the pipeline.
The supplied-normalizer comparison interface, `template-typechecker/PCUICSafeConversion.v`,
is also used by comparison modules in other directories, so directory grouping
does not impose a strict dependency order. The `almost-untyped-template-checker` implementation
consumes `template-cumulativity-checker`, `template-typechecker` and `nested-checker` results.
These shared helpers do not depend on the checker algorithms.
Environment assembly is separate because the ordinary checker also uses nested
positivity for declaration uniformity. These dependencies do not prescribe a
sequence of checker executions.
Fixtures exercising complete environments live in `environment-checker`, including the
inductive/projection and positivity integration tests; local algorithm tests
stay beside their implementation.

The root build commands are unchanged. After building the common dependencies,
`make -C safechecker pcuic-typechecker` (or another directory name) builds that group and its
module dependencies. Load paths come from `_RocqProject.in`; extraction and
benchmark scripts read them through `tools/checker_layout.py`. Completeness,
normalization, injectivity and guard assumptions are unchanged by this layout.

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
A constant's conversion and instance checks share one bundle. Monomorphic
constants also share the ambient bundle captured by the environment walk; each
polymorphic constant prepares its own full constraint context. Both the direct
and nested inductive workers pass one bundle through arity checking, all
constructor lists and mutual bodies, and the final constructor-sort bounds.
Arity validation also borrows that complete declaration model through
`on_full_prepared_udeclb`, preserving freshness and constraint-declaration checks
while reading consistency from the existing model. Its equivalence to the
standalone decision is proved. Standalone staged-constructor and arity entry
points prepare the same bundle once. Declaration-universe admissibility
borrows the ambient prepared bundle through
`on_prepared_udecl_dec`; local extensions remain independent, so constraints do
not leak between declarations.

Run `python3 tools/test-nested-universe-sharing.py` after building to compare
the nested environment regressions, monomorphic constants, and incompatible
polymorphic siblings against the pre-sharing algorithm. It
checks identical results and counts `prepare_universe_state` calls in temporary
extracted code, with universe validation and comparison enabled. The standalone nested
body API is retained, with a proved equality to the shared-body worker.
The current fixtures reduce preparations from 5 to 1 for four monomorphic
constants, 13 to 5 for mutual nesting, and 6 to 3 for mixed monomorphic and
polymorphic declarations. Opposing local constraints in separate siblings remain
accepted; combining them in one declaration remains rejected. These are model
preparation counts, rather than full-library checking timings.

A profile of the normal 2,884-declaration self-check closure found eight redundant
arity-validator preparations. Reusing the complete block model reduces
`prepare_universe_state` calls from 17 to 9 and their cumulative CPU time from
18.20s to 10.25s in local runs. Initial checking wall time drops from 19.80s to
11.96s before the existing conversion rejection; quotation time is separate.
Universe validation and comparison remain enabled.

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
Both trees must already be built and provide the unified pipeline. The runner
rejects differing importer or guard sources, then extracts and builds only in the
chosen working directory, using the same importer and existing guard for both
versions, imports each input once, and measures repeated complete environment
checks. Its JSON records verdicts, CPU/wall time, allocation, source revision/diff
hashes and input hashes. Unsupported imports and timeouts are recorded separately
and are not counted as accepted-library checks. Both builds must use the same guard. Timing comparisons alone
do not certify a concrete guard checker.


Before the unified-pipeline migration, measured against first-pass commit
`fc8dd08ac` using the former OCaml importer, 100 complete native checks per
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
At the earlier universe-sharing checkpoint, the full safechecker and
`UntypedSafeChecker` builds passed after integrating `fully-annotated-syntax`
through `2e4dbc319`. The 17 state regressions, 343 differential cases, and 13
extracted environment tests passed; prepared decisions are closed under the
global context, and environment soundness/completeness
introduce no assumptions beyond the existing audit baseline.

## Environment checking

[`TemplateDirectKernelEnvironment.v`](environment-checker/TemplateDirectKernelEnvironment.v) exports
`check_template_kernel_environment` and its soundness theorem. It checks complete
Template environments, including constants, mutual inductive blocks, constructor
formation, positivity, uniform parameters, universe and elimination
constraints, and projections. Each inductive declaration runs the ordinary
direct check (`direct_inductive`) followed by the recorded-prefix uniform check
`declaration_uniform_block` on its own prefix (`direct_uniform_inductive`);
there is no core/public split and no post-pass over the result. Soundness
(`run_template_kernel_environment_uniform_sound`,
`check_template_kernel_environment_sound`) concludes well-formedness under
`uniform_comparison_positivity_criterion (convSpec0 typing)`; the production
criterion form is `check_template_kernel_environment_criterion_sound`.
`direct_base_kernel_environment` is the same run without the uniform check;
it is kept for tests and for the refinement proofs.
[`TemplateDirectKernelCompleteness.v`](environment-checker/TemplateDirectKernelCompleteness.v)
proves acceptance of erasures of environments that are well formed under the
uniform criterion and satisfy `direct_environment_ordinary_positivity`
(`check_template_kernel_environment_complete`, no validation hypothesis). That
theorem is a corollary of `check_template_kernel_environment_criterion_complete`
(and `direct_kernel_environment_criterion_complete`), which is generic in
`{pc}{pst}`: well-formedness at `pc`, ordinary positivity, and the
per-constructor `uniform_declaration_certificates`; the uniform criterion
supplies the certificates (`direct_uniform_wf_certificates`). The per-block step
`declaration_checked_block_complete` and the uniformity-kernel lemmas
(`TemplateDeclarationUniformityKernel.v`) are generic as well. Soundness stays
at the production criterion internally because the checker certifies
production positivity (`TemplateDirectInductive.v`); other criteria go
through `check_template_kernel_environment_criterion_sound`. PCUIC typing also admits container
nesting. `TemplateNestedKernel.v` (section `TemplateNestedKernelEnvironment`) provides the environment path for
that criterion; its API additionally requires definedness of the requested run.

[`TemplateDirectInductive.v`](template-typechecker/TemplateDirectInductive.v) checks
parameters and indices in the completed prefix, checks constructors against
pending signatures, then attaches the checked constructor and projection data.
[`TemplateDirectInductiveCorrectness.v`](template-typechecker/TemplateDirectInductiveCorrectness.v)
and [`TemplateDirectInductiveCorrectness.v`](template-typechecker/TemplateDirectInductiveCorrectness.v)
provide termination, soundness, and completeness results.

## Terms, conversion, and positivity

[`TemplateDirectCheck.v`](template-typechecker/TemplateDirectCheck.v) implements direct inference and
checking. Its companion `TemplateDirectCheck*` files cover casts, global heads,
cases, projections, recursive blocks, and application spines, together with
soundness and completeness proofs. Runtime results are Template terms; PCUIC
annotations and typing witnesses occur in the proofs.

Production Template comparison uses the selected-backend recursive
`untyped_conversion`. The same engine serves completed declarations and staged
checking with pending inductive signatures. Its ordinary recursive calls under
binders, eta rules, record fields, branches and recursive bodies re-enter lazy
delta comparison. The public source contracts characterize value comparison by
`convSpec0` and sorted type-code comparison by `Chain`.

The paired head loop first requires the full syntactic relevance reader to return
`Some Relevant` for both operands. Proofs and unknown relevance continue through
the retained checker. For relevant operands,
[`TemplateConversionLazyHead.v`](template-cumulativity-checker/TemplateConversionLazyHead.v)
repeatedly exposes heads with constants opaque. This includes beta, zeta, casts,
local definitions, iota and guarded singleton elimination, constructor projection,
fixpoint reduction and the retained cofixpoint projection rule. Registered quotient
eliminators retain their relevance and metadata checks. Transparent function
constants block before quotient dispatch, preserving the retained delta priority.

After exposure, syntactic equality or a successful same-head arguments-only probe
can accept. That probe uses an independent certified argument oracle; its root
whole-comparison fallback is disabled. A false or unknown argument result permits
focused delta unfolding. Strict demand follows actual relevant case/fix arguments,
projections and registered opaque quotient arguments. The larger stored head
height chooses which side unfolds first; equal heights unfold both available
sides. An available opposite side can unfold when the preferred side is opaque,
and a failed shared-head probe permits unfolding that shared constant. The loop
then re-enters opaque exposure and tries arguments again. Only `Some true`
bypasses the retained comparison step; other loop results replay it.

Termination uses the expanded work of finite retained head execution trees.
Opaque exposure leaves no more replay work, and each strict focused unfolding
decreases the sum for the pair. Heights are scheduling hints, not fuel or trusted
termination evidence; stale hints cannot invalidate the contracts. Source
preservation, loop soundness and totality reuse the existing normalization,
injectivity and comparison assumptions. The
[conversion guide](template-cumulativity-checker/README.md) lists their modules.

[`TemplateConversionRun.v`](template-cumulativity-checker/TemplateConversionRun.v)
provides the public split facade, including `isconv_template_split`. Its
source-origin value contract is verdict equivalence with `convSpec0`; its raw
type-origin contract is verdict equivalence with `Chain`. Recovering conversion
at the left sort also requires the decision adapter's separate sort-agreement
check. Runtime right-context and assigned-type fields retain their provenance
role; source contracts justify comparing in the common left context.

Production cumulative elaboration uses `direct_backend_cumul`: every recursive
cumulative request first probes production conversion before exposing either
head. Acceptance returns `cumul_conv`; false and unknown results enter the
retained sort/product elaboration step. Uniformity readers pair the selected raw
source reader with the production parameter comparator, including staged and
cached container readers.

The exact two-context workers in
[`TemplateConversionTwoContexts.v`](template-cumulativity-checker/TemplateConversionTwoContexts.v),
`TemplateConversionSplit*` and [`TemplateStaged.v`](template-typechecker/TemplateStaged.v)
remain reference/proof APIs. Their literal graphs are retained for local metadata,
neutral comparison, singleton guards and independently certified oracle services;
the optimized facade does not assert that its graph is the reference graph.
Structural erasure coherence is proved in
[`TemplateConversionVerdicts.v`](template-cumulativity-checker/TemplateConversionVerdicts.v).
The typed PCUIC view/certificate comparison engine is separate support and retains
its guarded-neutral application path; these changes concern production Template
comparison and elaboration.

[`TemplateDirectPositivity.v`](template-typechecker/TemplateDirectPositivity.v) implements partial
positivity checking with `computational_pfix`; its correctness, reflection, and
completeness companions characterize ordinary `positive_cstr`. Its embedding
into the container-aware typing condition supplies constructor soundness;
inductive and environment completeness explicitly require ordinary positivity.

The [`almost-untyped-template-checker`](almost-untyped-template-checker/) development reuses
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

## Guard checkers

The guard checker `GuardChecker`
([`PCUICGuard.v`](../../pcuic/theories/PCUICGuard.v)) is a class parameter like
`checker_flags`; besides the guard it gives the obligations `type_Fix` asks to
be typed (`guard_obligations`).
[`PCUICGuardSpecification.v`](../../pcuic/theories/PCUICGuardSpecification.v) defines its
contract `GuardCheckerCorrect`: for `Fix` and for `CoFix` a
`GuardFixCofixCorrect` record of the annotation-invariance laws
`guard_term_reannotation_condition` and
`guard_environment_reannotation_condition`, lookup agreement, the arities
environment and context conversion, stability under universe instantiation,
instantiation and renaming, and, as its third field `GuardObligationsCorrect`
([`PCUICGuardObligations.v`](../../pcuic/theories/PCUICGuardObligations.v)), the
transport of typed obligations; the closed forms of the obligations commute
with instantiation, renaming and universe instantiation for every guard
([`PCUICFixObligationSubst.v`](../../pcuic/theories/PCUICFixObligationSubst.v)).
PCUIC states the interface only: every concrete guard, trivial or
structural, PCUIC or Template, lives in [`GuardChecker/`](GuardChecker/)
(`MetaRocq.SafeChecker.GuardChecker`), and dependencies run from the
SafeChecker to PCUIC, never back. Two instances have proved
contracts (not axioms):

- `accept_all_guard` ([`GuardChecker/PCUICUncheckedGuard.v`](template-typechecker/GuardChecker/PCUICUncheckedGuard.v),
  `accept_all_guard_correct`) accepts every block, with no obligations: the
  kernel without a guard condition, i.e. typing modulo termination;
- the recursor-shaped guard `structural_guard_checker`
  ([`GuardChecker/PCUICStructuralGuard.v`](template-typechecker/GuardChecker/PCUICStructuralGuard.v),
  `structural_guard_checker_correct` in
  [`GuardChecker/PCUICStructuralGuardCorrect.v`](template-typechecker/GuardChecker/PCUICStructuralGuardCorrect.v)),
  decided by `structural_guard_dec`. It runs its check on the nameless
  annotation skeleton of the block and of the inductive block it looks up, so
  it reads neither annotations nor binder names; the annotation checks are
  made by the obligations, which are the unsatisfiable `annotation_mismatch`
  when they fail, so `type_Fix` accepts the blocks whose annotated check
  succeeds with typed obligations (`fix_obligations_skeleton`,
  `fix_guard_premises`).
  [`GuardChecker/PCUICStructuralGuardTests.v`](template-typechecker/GuardChecker/PCUICStructuralGuardTests.v)
  runs it on concrete blocks and prints the assumptions of these theorems
  (primitive-type axioms only).

Consistency is proved for `structural_guard_checker`, at the level of PCUIC
typing ([`setmodel/`](../../setmodel/README.md)).

The direct checker runs the Template guard it is given (`TemplateGuardChecker`,
[`TemplateGuardSpecification.v`](template-typechecker/TemplateGuardSpecification.v)), related to the PCUIC
guard by `TemplateGuardCoincide` and, for the obligations,
`TemplateGuardObligations` (`template_guard_obligations_none` for a PCUIC guard
without obligations). The pipeline selects the guard according to the detected input
dialect in [Driver.v](../../pipeline/Driver.v).

For Lean, both executable builds use
[`lean_template_guard`](template-typechecker/GuardChecker/TemplateLeanGuard.v).
It instantiates recursor rules applied to local variables for the guard,
preserving the original application for read-back. The lemma
`instantiate_beta` identifies this operation with beta application and
`lean_recursive_guard_view` relates the result to
[`list_template_guard`](template-typechecker/GuardChecker/TemplateDirectListGuard.v)
on the resulting block. That guard checks the structural skeleton first. For nested recursion it also follows
constructor fields, checks the provenance of list eliminators and recognizes
verified projected unit thunks. It rejects cofixpoints and calls without
evidence of descent. The [typing proof](template-typechecker/GuardChecker/TemplateStructuralGuardTyping.v)
relates the core guard to PCUIC under its hypotheses. The additional descent
lemmas for nested recursion still require a general typing certificate.

For Rocq self-checking,
[`direct_unguarded_template_guard`](environment-checker/GuardChecker/TemplateDirectUnguardedGuard.v)
checks recursive-block shape. Its specification `direct_unguarded_guard_spec`
uses `accept_all_guard` and assumes `DeepTypeCtorInjStatement`.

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

The table describes the earlier universe branch. The `compilation_followup`
record in the same benchmark file measures later changes against the
lift-enabled revision `ce26e6343`:

| Module | Before | After |
| --- | ---: | ---: |
| `common/theories/Environment.v` | 358.846 s | 88.554 s |
| `template-typechecker/TemplateDirectCheckTests.v` | 656.492 s | 135.038 s |
| `pcuic-typechecker/PCUICSafeConversionCaseProgress.v` | 781.687 s | 705.323 s |

Retroknowledge compatibility is proved one optional field at a time, avoiding
the Cartesian case split across seven independent fields. The recursive tests
use an opaque execution lemma for lambda checking, keeping large checker
continuations abstract instead of duplicating them through bind proofs. All
existing public theorem statements and regression cases are preserved.
Case-comparison totality observes only whether an optional result is present,
then recovers the public non-`None` conclusion. This avoids constructing
disequality proofs over successful dependent certificate payloads.

These are single module-compilation samples, including imports and kernel
checking, with overlapping jobs. The optimized test source and case-totality
proof were compiled byte-for-byte in scratch against cached dependencies from
a successful `ce26e6343` build; `Environment.v` was compiled in place. They do
not establish a whole-build elapsed-time speedup.

For the earlier universe-branch validation, both checker projects rebuild
successfully. The 13 extracted
environment checks and the 17/343 universe regression/differential checks pass.
Eight assumption audits, including public environment soundness and completeness,
add no assumption names to the existing baseline.
The `PCUICNativeTyping*` regression modules quote the actual native PCUIC
`template-typechecker` declaration, verify constructor-type readback in the Rocq kernel, and
build nested-positivity witnesses for every constructor. The aggregate theorem
`native_typing_all_constructors_positive` ranges over the actual quoted
constructor list, so coverage cannot silently omit an added constructor.
Container witnesses check their original uniform parameters before
instantiation and inspect every instantiated field. `anc_lambda` permits the
required syntactic abstraction underneath higher-order container parameters;
it does not introduce a positivity rule accepting arbitrary lambdas.

### Native positivity proof compilation

`PCUICNativeTypingData.v` compacts the sortedness and nonemptiness witnesses in quoted
universes before those universes are copied into annotated terms. A normalized
`Universe.NES.union_obligation_1 u v` retains the previous universe records as
arguments. Repeated annotation, instantiation and certificate construction can
therefore carry a long history of otherwise irrelevant invariant proofs. The
underlying `LevelExprSet.Raw.union_ok` similarly retains sortedness proofs.

The largest Case certificate had 27,711 physically distinct term nodes but
1,323,327,040 occurrences when shared subterms were counted repeatedly. One
25,202-node universe payload appeared 23,003 times. Invariant compaction reduces this to
372,713,351 expanded occurrences; sharing prepared contexts reduces it further to
179,669,573. Both stages retain the same 42 nested openings.
These are term-sharing statistics, not physically allocated proof-node counts.

A small reproducer repeatedly unions one singleton universe with itself. After
16 unions its normalized term has 37,224,456 expanded occurrences; compacting
only nonemptiness leaves 4,456,431. Compacting both invariants after each union
leaves 69, with the represented universe unchanged. This separates the growth
from the positivity search itself.

`native_compact_levels` preserves the underlying level list and replaces its
computed sortedness witness with Boolean reflexivity. `native_compact_universe`
also compacts the nonemptiness witness. `native_compact_levels_eq`,
`native_compact_universe_eq`,
`native_compact_instance_eq`, and `native_compact_sort_eq` prove equality with
the original values, using decidable Boolean equality and no additional axiom.
Compaction covers sorts, instances, arrays and declaration sorts in both the
ordinary annotation and the annotation of eta-expansion domains. The native
constructor readback checks and all positivity theorem statements remain intact.

Universe substitution can rebuild these histories after initial annotation.
`PCUICNativeTypingCompact.v` therefore also compacts intermediate terms and
contexts and proves them equal to the originals. The witness tactics prepare
these compact representations with lazy reduction, then transport the resulting
certificates back to the original goals. Their abstraction checker similarly
returns compact witnesses through a proved soundness wrapper. The positivity
rules, constructor coverage and theorem statements are unchanged.

Blanket VM/lazy replacements, explicit dependent constructors and batched
reductions alone gave only a small whole-file improvement. Combining invariant
compaction with lazy intermediate preparation avoids eagerly traversing the
proof histories that are about to be discarded. Measurements and dependency provenance
are recorded in [`native-typing-compilation.json`](../../tools/benchmarks/native-typing-compilation.json).
The first optimization reduced the complete Case module from 2,055.050 seconds
to 576.987 seconds (3.56× faster, including kernel checking). All five companion modules and
the aggregate coverage theorem also passed; companion speedups were 3.15–3.62×.
These are single local samples with the dependency-cache provenance recorded in
the benchmark, not a fresh whole-repository build. Native readbacks and the 31
extracted public environment checks passed as well.

The follow-up tactic optimization keeps looked-up container declarations and
prepared contexts in local definitions. Ordinary binder steps reuse the prepared
context tail; nested openings prepare their changed context again. The transparent
`native_shared_context` identity marks these local definitions for the tactic.
Every premise is still proved, and the equality transports are unchanged.
Sharing declarations alone was insufficient on the large Case certificate;
retaining prepared context tails avoids repeatedly expanding and recompacting them.
The source-matching follow-up rebuild took 354.984 seconds for Case: another
1.63× speedup, or 5.79× against the original. All seven positivity modules passed;
the five companion modules improved another 1.31–1.67× and the aggregate improved
from 35.374 to 33.096 seconds. The benchmark retains both stages and their
per-proof build/check timings. The final assumption audit still reports only the
existing primitive string/int/float types. These are targeted builds using the
same dependency cache described above.

The read-only [`native_proof_shape.ml`](../../tools/benchmarks/native_proof_shape.ml)
diagnostic reproduces the sharing counts on Rocq 9.4+alpha.

## Native annotation recovery


## Executable nested positivity

Nested openings are additionally gated by the paper's `rc_notin` condition:
requests carry the recursiveness flags of the enclosing binders (`rec`), an
opening `tInd ind u args` is refused when it mentions a recursive binder
(`nested_template_capture_free`), and `TemplateNestedPositivityChecker.v` (section `TemplateNestedPositivityCaptureBridge`)
relates the executable flags to the specification's `nested_rec_flags`. A binder is
recursive when its type mentions an undeclared name or an earlier recursive
binder (dependency closure, `nested_template_binder_flag`,
`nested_template_rec_flags_ext`; the paper's formal rule and the PLDI artifact
lack this closure). Regression: `nested_capture_dependent` /
`nested_capture_control` in `TemplateNestedKernelTests.v`.

`TemplateNestedPositivityChecker.v` (section `TemplateNestedPositivity`) implements the container criterion on named,
checked Template types. Its argument, constructor and block entry points return
partial Boolean computations. Reduction, original uniform-parameter checking,
constructor abstraction, fresh-marker search and nested inspection use
rocq-partial without execution fuel. The block entry point names raw constructor
types over their mutual block before inspecting them.

The worker accepts repeated and higher-order nesting, checks uniformity before
actual substitution, and checks instantiated index domains and definitions after
eliminating parameter lets. It rejects contravariant fields, hidden nonuniform
recursion, recursive index values, and equality at the recursive carrier. Foreign
mutual containers remain excluded; ordinary mutual recursion remains available.

Opening a container instantiates only the uniform prefix (`nrec` parameters)
of its constructors; the remaining nonuniform parameters are pushed as
abstract binders of the opened request (`nested_template_open_context`,
depth `npars - nrec + depth`), mirroring the specification's
`nested_open_context`/`nested_open_arguments`. Substituting the actual
nonuniform arguments accepted an inconsistent declaration
(`TemplateNestedNonuniformCounterexample.v`); the public kernel and the typed
block checker now reject it (`nested_nonuniform_bad` in
`TemplateNestedKernelTests.v`), while a container whose nonuniform data
parameter changes recursively stays accepted
(`nested_nonuniform_safe_environment`).

The raw worker's untyped entry point and its Rocq execution tests have been
removed; only the typed worker (`TemplateNestedPositivityTypedChecker.v` (section `TemplateNestedPositivityTypedExhaustive`)) is
executable. `TemplateNestedKernelTests.v` (section `TemplateNestedPositivityTypedExhaustiveTests`) keeps the positive
and negative fixtures, and `tools/test-nested-positivity.py` runs the extracted
OCaml typed worker after proof erasure and fails unless it accepts all 15
actual quoted PCUIC typing constructors (`nte_native_run`, using the native
environment's constraints and retroknowledge). This native acceptance check is
an extracted run, not a Rocq proof: the typed worker's proof guards carry typed
conversion obligations that a finite call trace cannot discharge. The
Rocq-level evidence that `template-typechecker` satisfies the comparison specification comes
from the `PCUICNativeTyping*PositivityTests.v` witness files.
The extraction harness resolves the opam environment once for
all OCaml files.

`TemplateNestedPositivitySoundness.v` (section `TemplateNestedPositivityTypedCorrectness`) proves that accepted typed argument,
constructor-list and whole-block executions imply PCUIC nested positivity.
Inputs are typed in the checked arities environment and declarations completely
translate the well-formed prefix. `TemplateNestedPositivitySoundness.v` (section `PCUICNestedPositivityInitialSignature`)
derives the initial symbolic signature from that arities environment.

`TemplateNestedInductive.v` (section `TemplateNestedPositivityEvidence`) obtains those constructor inputs from the
existing direct checker's evidence, including canonical shape, and turns accepted
nested executions into `on_constructors` with exact encoding and source readback.
`TemplateDirectInductive.v` exposes the common formation lemma for nested
witnesses; its ordinary wrapper remains available. Termination needs no extra
obligation: the opening bound makes every checked block terminate
(`nested_typed_checked_block_domain`, `TemplateNestedPositivityTermination.v`).

`TemplateNestedPositivitySoundness.v` (section `TemplateNestedPositivityOrdinaryCompleteness`) proves that the nested worker
accepts every typed ordinary `positive_cstr_arg` and `positive_cstr` witness,
including products, lets, and positivity reductions. Its constructor-list
corollary consumes the existing direct checker's typed constructor evidence.
These successful executions require no additional normalization premise; this
compatibility result does not establish completeness for nested witnesses.

`TemplateNestedPositivityLinks.v` (section `TemplateNestedInductiveCheck`) integrates the nested worker into mutual
inductive declaration checking. It reuses arity and constructor typing checks,
then shares sort, elimination and projection completion with the ordinary path.
Its Assembly, Typing and Correctness companions prove accepted-execution
soundness through constructor evidence, individual bodies, mutual body lists and
complete declarations. Exact completed-prefix recovery and raw signature
agreement are proved from the successful earlier checks.

`TemplateNestedInductive.v` (section `TemplateNestedInductiveRefinement`) proves that the nested declaration path
preserves every successful ordinary execution and its exact output, from
constructor completion through whole mutual declarations.
`TemplateNestedKernel.v` (section `TemplateNestedKernelRefinement`) lifts this property to complete environments
and the public APIs. Successful ordinary acceptance supplies nested definedness;
it does not require a separate nested termination assumption. Declarative
completeness and termination for the ordinary-positive environment fragment
follow from the existing completeness theorem and guard-completeness contract.
This gives backward compatibility for accepted inputs, without asserting
termination of general nested searches or preservation of ordinary rejections.

`TemplateNestedKernel.v` (section `TemplateNestedKernelEnvironment`) lifts this path to complete environments,
checking dependencies before their users. `nested_kernel_environment_sound`
recovers a well-formed PCUIC environment with exact erasure from every accepted
execution under the unchanged `direct_inductive_resources`.
`run_template_nested_kernel_environment` is the public partial entry point:
it takes the Template guard, sort mode and raw environment, and returns
`partial (option global_env)`. It needs neither a kernel certificate nor a
definedness argument. Its acceptance theorem takes the existing kernel
certificate separately and derives a well-formed PCUIC environment from
`run_template_nested_kernel_environment ... ↦ Some checked`; the strongest form,
`run_template_nested_kernel_environment_uniform_sound`, concludes
well-formedness for `uniform_comparison_positivity_criterion`. Uniform
parameters are checked per body behind the positivity link
(`template_uniform_positivity_check` in `TemplateNestedUniformPositivity.v`),
not by a post-pass over the result. `nested_uniform_environment_simulation`
shows that a base run whose output satisfies the per-declaration uniform
observations (`declaration_uniform_environment_observations`) is accepted with
the same output. General nested termination is not required
for this guarantee and is deferred.

`TemplateNestedKernel.v` (section `TemplateNestedKernelView`) proves that an accepted execution returns
`kernel_env_view raw`. `TemplateNestedExportPipeline.v` combines this with
acceptance soundness to prove `run_unified_main_sound` and
`run_unified_roundtrip` (with the dialect instances `run_unified_roundtrip_rocq`
and `run_unified_roundtrip_lean`; the per-dialect corollaries in
`TemplateRocqRoundtrip.v` and `TemplateLeanRoundtrip.v` are also stated for
the nested run), preserving exportability, canonical reimport, and the
admissible read-back and declaration-coverage guarantees. The extracted
`pipeline/checker.exe`, its bisection/diagnostics, and the arena adapter use
this partial nested path, as does the universe benchmark. The six nested environment fixtures also run through import, check,
print and output rechecking in `make -C pipeline test`.

Only an accepted result permits subsequent use of the checked environment.
A returned `None` is a completed refusal; divergence, interruption or a resource
limit is an incomplete check, not a positivity verdict. A runtime may stop an
incomplete run without accepting its input. This partial API does not assert
that every run finishes or that a timeout certifies a negative result.

`check_template_nested_kernel_environment` remains a compatibility value API
for callers with a kernel certificate and a proof of definedness of
`run_template_nested_kernel_environment` for that specific input. Erasure of those proofs is not a substitute for establishing
them. The direct `check_template_kernel_environment` uses ordinary positivity and is
no longer run by any executable or stated in the export theorems; it remains
the reference that the nested kernel refines. Both kernels run the uniform check
per inductive declaration, so `nested_kernel_preserves_direct_acceptance` maps a
direct acceptance to an acceptance of the uniform nested run declaration by
declaration (`nested_uniform_inductive_simulation` on top of
`nested_inductive_preserves_direct_acceptance`), and
`run_template_nested_preserves_direct_acceptance` supplies a successful partial
execution for every input accepted by the direct checker. The `_base_` variants
relate the two kernels without the uniform check.

`TemplateNestedInductive.v` (section `TemplateNestedInductiveExecution`) proves that every completed check of a
well-formed nested inductive whose block is fixpoint-free with decreasing
openings (`nested_block_fixfree`) returns its exact erasure. It uses constructor-list
result completeness and shares sort/projection completion through
`direct_finish_constructor_metadata_complete`. `TemplateNestedKernel.v` (section `TemplateNestedKernelExecution`)
lifts this through constants, dependency lists and entire environments, with no
ordinary-positivity restriction. Its `check_template_nested_kernel_environment_correct`
shows that exact acceptance yields a PCUIC environment, well formed under the
uniform-parameter criterion, with that erasure, and conversely that such an
environment is accepted when every inductive block is fixpoint-free with
decreasing openings at its prefix (`nested_env_fixfree`); no successful
uniform validation is assumed, since the per-constructor uniform check is
complete for `constructor_uniform` (`nested_uniform_positivity_complete`). Its
rejection corollary excludes such a fixpoint-free environment whenever the
checker returns `None`. These results use existing normalization, comparison
and guard completeness, plus the API's explicit definedness proof. They do not
derive universal definedness; `run_template_nested_kernel_environment_terminates`
reduces definedness of the public run to definedness of the base run (without
the uniform check). Both files are generic in the executable
positivity check (`TemplateNestedPositivityLinks.v`): soundness is generic in
the `PositivityCriterion` and assumes `nested_positivity_sound` for that
criterion, completeness is generic in the criterion as well and assumes `nested_positivity_complete`
for a condition imposed on every block (`nested_env_condition`); the public
theorems instantiate them with `template_uniform_positivity_check` and
`nested_uniform_condition nested_fixfree_condition` (or
`nested_uniform_condition nested_ordinary_condition` for the ordinary fragment).

`TemplateNestedKernelTests.v` (section `TemplateNestedKernelEnvironmentTests`) supplies native end-to-end fixtures for
container fields, repeated containers, mutual nested recursion, negative fields
and ill-typed fields. The extraction smoke harness runs the partial entry point
without resource or definedness parameters and checks its computed results;
these runtime regressions do not claim a proof of general termination. Nested
soundness requires only pointwise squashed injectivity, matching existing kernel
resources without a simultaneous choice of Type-valued witnesses.

Run `python3 tools/test-nested-positivity.py --environment-only` from the
repository root for the public partial API's six end-to-end fixtures. The native
runner forces the extracted partial computation; its erased proof placeholder
does not supply a Rocq definedness theorem. A runtime timeout exits with status
124 and reports an incomplete check. The broader fixture extraction currently
hits Rocq 9.4+alpha's unsupported Prop instance of the sort-polymorphic
`MRProd.and4`; the focused mode does not depend on those fixtures.

`PCUICNestedPositivitySyntax.v` (section `PCUICPositivityDeterminism`) proves selected-step uniqueness without typing
premises, including exclusion of overlapping fixpoint contractions and argument
steps. `PCUICNestedPositivityTransport.v` (section `PCUICNestedPositivityAbsenceReduction`) proves that reductions cannot
introduce a fresh recursive-block name. Together they support
`PCUICNestedPositivityTransport.v` (section `PCUICNestedPositivityPreservation`): argument, instantiated-container and outer
constructor positivity survive selected steps and reduction chains, including
for symbolic fields. These preservation results support the executable
completeness proofs below.

`TemplateNestedPositivitySoundness.v` (section `TemplateNestedPositivityRawSoundness`) first turns successful executions into
structural certificates recording the selected declaration, original abstraction,
uniformity, fresh marker, parameter prefix and every instantiated field.
`TemplateNestedPositivitySoundness.v` (section `TemplateNestedPositivityTypedFieldInterpretation`) interprets these certificates by
mutual structural recursion, including all nested fields, and handles outer
constructors separately. Its opaque instantiation lemma keeps independent
readback and invariant proofs outside the recursive proof term. The field and
opening readback modules supply canonical telescope, absence and metadata facts.

`TemplateNestedPositivityChecker.v` (section `TemplateNestedPositivityUniform`) defines the selected uniform reduction
relation; `UniformReflection` relates it to typed PCUIC reduction.
`Abstraction` and `AbstractionReflection` certify abstraction of original typed
constructors, including products, lambdas, nested arguments and reductions.
`TemplateNestedPositivityReflection.v` (section `TemplateNestedPositivityAbstractionSimulation`) erases typed PCUIC abstraction
witnesses into raw abstraction certificates, including original-parameter
uniformity and selected reduction chains.
`PCUICNestedPositivityNormalization.v` (section `PCUICNestedPositivityConstructorPrefix`) recovers each container's actual
checking prefix, its fresh name, and source typings in the staged arities
before completion. Original source reductions cannot introduce a previously
absent owner there. A declarative abstraction survives selected source steps
and chains, with the residual output reached by selected reductions from its
previous output. This handles head-reduction residuals; normalization under
binders remains to be composed with it.
`PCUICNestedPositivityTransport.v` (section `PCUICNestedPositivityUniverseReduction`) proves that universe instantiation
commutes with every selected positivity step and reduction chain, including
fixpoint argument reduction and declaration-derived iota. It also transports
complete constructor-abstraction witnesses, preserving original-parameter
uniformity and lifted parameters under binders. These structural results require
no typing judgment for the source or output.
`PCUICNestedPositivityTransport.v` (section `PCUICNestedPositivitySubstitutionReduction`) proves the corresponding result
for actual term substitution. It handles field lets through context substitution,
closed declaration-derived case contexts, and fix/cofix unfolding. Combining the
two commutation results transports reductions through `nested_constructor_instance`;
forward positivity preservation then retains positive instantiated arguments and
container fields along those reductions. `TemplateNestedPositivityCompleteness.v` (section `TemplateNestedPositivityGuardConditions`)
also simulates these instantiated chains in the raw checker when source and actual
arguments carry the already-proved computational metadata invariant. This controls
selected head reductions, not normalization within every child or repeated container
opening.
`PCUICNestedPositivityNormalization.v` (section `PCUICNestedPositivityResidualInstantiation`) completes the head-reduction bridge
from original constructor sources to inspected fields. Computational metadata
allows residual output reductions to leave the original staged arities without
requiring output typing; declaration weakening then transports them to the checked
completed environment. Universe and actual-parameter instantiation commute with
the resulting chain, preserving positive container fields and positive arguments
(with the current block's freshness for the latter).
`PCUICNestedPositivityTransport.v` (section `PCUICNestedPositivityContextTransport`) transports positivity between contexts
of equal length and abstractions between arbitrary local contexts. This supports
changing a product domain while retaining its codomain witness.
`PCUICNestedPositivityTransport.v` (section `PCUICNestedPositivityBinderNormalization`) preserves argument, container and
outer-constructor positivity through repeated selected reductions beneath product
domains/codomains and lambda domains/bodies. Its `nested_binder_reduction` relation includes composition.
`PCUICNestedPositivityTransport.v` (section `PCUICNestedPositivityBinderTyping`) proves source typing/conversion and metadata
preservation, plus commutation with universes and actual substitutions.

`TemplateNestedPositivityChecker.v` (section `TemplateNestedPositivityAbstractionTotal`) defines the abstraction descent
relation (selected head reduction and the computational children visited by
abstraction) and its structural accessibility lemmas. `TemplateNestedPositivityReflection.v` (section `TemplateNestedPositivityNormalization`) reflects each
such descent to a typed PCUIC source child, including the extended contexts under
binders, and transfers source accessibility to erased accessibility. It also
proves uniformity termination from source head-reduction accessibility alone.
For declared constructors, it transports these results through source readback
at the container's universes.

`TemplateNestedPositivityReflection.v` (section `TemplateNestedPositivityHeadNormalization`) derives selected head-reduction
accessibility from the existing deep-normalization contract for typed terms
whose types are outside `SProp`. In the existing Prop checker mode
(`use_sprop = false`), this covers every typed term, and supplies uniformity
termination from typed arguments without a separate accessibility premise.

`PCUICNestedPositivityAbstraction.v` (section `PCUICNestedPositivityMarkerRestoration`) restores a fresh marker to its
original inductive head and omitted uniform parameters. It lifts those parameters
under binders while retaining annotation caches. For every abstraction of a typed
source, the restored output is typed at the source's original type and convertible
to it; original uniformity reductions justify replacing the omitted prefix.
`PCUICNestedPositivityAbstraction.v` (section `PCUICNestedPositivityRestorationUniverses`) proves that restoration commutes
with universe instantiation, with the omitted parameters instantiated too.
`PCUICNestedPositivityAbstraction.v` (section `PCUICNestedPositivityRestorationSubstitution`) also proves commutation with
lifting and substitutions whose values exclude the fresh marker. It identifies
instantiated formal prefixes with the selected actual parameters, including
parameter lets. The typed-substitution evidence itself establishes the required
freshness and parameter count, so `nested_actual_restored_field_accessible` proves
normalization of the restoration that directly inserts those actual parameters.
`PCUICNestedPositivityAbstraction.v` (section `PCUICNestedPositivityRestorationComputation`) removes the marker-free-value
restriction at the level of computational skeletons. It proves substitution
commutation even when inserted values contain markers, while retaining caches in
the restored terms. It simulates beta, zeta, constant unfolding, constructor
projection, fix/cofix unfolding, selected recursive-argument reduction and the
application/case/projection congruences. The companion
`PCUICNestedPositivityAbstraction.v` (section `PCUICNestedPositivityRestorationReduction`) handles constructor-case contraction
(`iota`), including declaration-derived field lets and substitutions containing
markers. Its step and chain simulation theorems cover every selected rule;
checked declaration contexts supply marker absence without typing symbolic
endpoints.

`PCUICNestedPositivityNormalization.v` (section `PCUICNestedPositivitySourceAnnotations`) proves hereditary PCUIC source
accessibility invariant under equal computational skeletons and arbitrary local
contexts. RestorationNormalization uses this to transfer source accessibility
through unrestricted restored substitutions and the simulated reduction chains,
starting from a typed representative under the existing Prop-mode assumptions.
`PCUICNestedPositivityNormalization.v` (section `PCUICNestedPositivityRestorationAccessibility`) reflects every source-descent
edge into its restored representative, adjusting omitted parameters beneath
binders and using computational skeleton transport after reductions. Consequently,
hereditary accessibility of the restoration implies accessibility of the symbolic
source itself. This also holds for finite stacks of fresh restorations, where
newly omitted parameters can contain older markers. RestorationNormalization
derives this accessibility from typed representatives under the existing Prop-mode
assumptions, and applies it to abstraction outputs and symbolic reducts.
The symbolic endpoint itself need not be typed. These PCUIC results do not assert
exact equality of Template erasures, which retain some inversion metadata.
RestorationTests checks parameter order, capture avoidance, retained caches,
zeta uniformity, marker-containing substitutions, and case reduction with a field
let and markers in both parameters and constructor arguments.

`PCUICNestedPositivityNormalization.v` (section `PCUICNestedPositivityRestorationStack`) moves a finite stack of older
restorations from an instantiated marker-free source onto its actual parameters,
up to computational skeleton equality. The actuals may contain older markers.
It also simulates selected reduction chains through the whole stack.
`TemplateNestedPositivityTermination.v` (section `TemplateNestedPositivityOpeningRestoration`) uses this to preserve the typed
representative invariant at a declared container opening. It accepts any typed
representative with the same skeleton as the restored container application,
recovers its well-typed parameter substitution (including parameter lets), and
constructs a typed representative of the new instantiated field. The new symbolic
field itself has hereditary PCUIC source accessibility under the existing
Prop-mode kernel assumptions. Selected computation between openings likewise
preserves the representative invariant, without assuming the symbolic term typed.
A regression puts an older marker beneath a binder and into caches: the
representative and restored field differ as exact terms, but have equal skeletons.
`PCUICNestedPositivityNormalization.v` (section `PCUICNestedPositivityRepresentativeDescent`) preserves a typed representative
through structural source calls, lifting omitted prefixes under binders and
preserving the change in context depth. `TemplateNestedPositivityTermination.v` (section `TemplateNestedPositivityRepresentativeInvariant`)
combines these calls with declared container openings: the represented-source
invariant and hereditary source accessibility hold along every finite annotated
path under the existing Prop-mode kernel resources. The invariant permits
annotation caches and binder declarations to differ, while retaining equal depth.

`TemplateNestedPositivityTermination.v` (section `TemplateNestedPositivitySymbolicComputation`) reflects every raw non-opening
inspection edge to an annotated source edge with exact erasure, depth and
saturation. `TemplateNestedPositivityTermination.v` (section `TemplateNestedPositivityRepresentedComputation`) uses this to
preserve the invariant through raw local calls and derive their accessibility.
A representative may be typed in a checked extension, including staged arities;
lookup and saturation still use the completed prefix. Source accessibility
restricts from the extension to that prefix without typing symbolic terms.

`TemplateNestedPositivityTermination.v` (section `TemplateNestedPositivityRepresentedInspection`) now connects every raw
inspection edge to that invariant. At each opening it recovers the declared
original constructor and annotated abstraction, extends the symbolic signature,
and establishes selected-marker freshness in the staged typing environment.
Typed initial constructor requests initialize the invariant; every finite raw
inspection path preserves it. Consequently local computation is accessible at
every reachable opening, and full inspection accessibility is equivalent to
opening-frontier accessibility for represented requests.

`TemplateNestedPositivityTermination.v` (section `TemplateNestedPositivityOpeningCertificate`) lifts this result through checked
constructor/body lists. In Prop mode, opening-frontier accessibility for the
initial constructor requests suffices to construct the existing block termination
certificate and derive exhaustive block definedness. Source normalization and
local field computation are derived from the existing kernel resources and
constructor typing, with no separate premises for later symbolic fields.
A well-founded opening measure and SProp source normalization remain obligations;
finite-path invariant preservation does not establish that only finitely many
containers can be opened. No new kernel assumption or runtime bound is introduced.

`TemplateNestedPositivityTermination.v` (section `TemplateNestedPositivityOpeningTermination`) splits inspection accessibility
exactly into two obligations. Between openings, the existing source-descent
relation controls computation and structural calls. An opening frontier is a
finite sequence of those calls followed by one container opening. Inspection
is accessible iff that frontier is accessible and each frontier-reachable
request has accessible local computation. A generic well-founded measure on
frontiers, and a natural-number specialization, supply the opening obligation.

`PCUICNestedPositivityNormalization.v` (section `PCUICNestedPositivityNormalizationOrder`) establishes structural normal-form
ranks, preservation of normal forms by selected reductions, smaller normalized
product/inductive children, and context transport of accessibility.
`PCUICNestedPositivityNormalization.v` (section `PCUICNestedPositivitySourceNormalization`) extends the argument to lambda
annotations and bodies and proves full hereditary source accessibility in Prop
mode. It compares source annotations with the expected domain using the existing
comparison assumption; eta contraction supplies the smaller body certificate.
A nested induction combines decreasing normal-form size with accessibility of
head reductions.

`TemplateNestedPositivityTermination.v` (section `TemplateNestedPositivityInstantiatedNormalization`) proves that successful
marker abstraction preserves accessibility, including through
typed parameter substitutions and universe instantiation in Prop mode. It
uses typing only for original sources and their reducts; marker-containing
outputs are not assigned a typing judgment. The caller context may be arbitrary.
For a typed container application, its parameter telescope supplies the required
substitution, including parameter lets. The final execution theorem therefore
establishes accessibility of the actual erased instantiated field returned by
successful abstraction, under the unchanged kernel assumptions. This controls
computation and source-child traversal within that field. It does not bound
successive container openings or establish typing of later symbolic arguments.

`TemplateNestedPositivitySoundness.v` (section `TemplateNestedPositivityOpeningSimulation`) translates the declarative
container-opening premises to the executable checks, including parameter lets,
instantiated index domains and definitions, candidate-prefix coverage, and the
original constructor-source order. It translates original typed abstractions
at the container's universe declaration and reflects freshness of the actual
worker-selected marker.

`PCUICNestedPositivityTransport.v` (section `PCUICNestedPositivityReductionMetadata`) combines exact constructor arities
with case elimination permission, parameter counts and universe reconstruction.
Typing establishes this computational invariant. It is preserved by lifting,
substitution, universe instantiation, selected reductions and marker abstraction.
The initial typed constructors inherit it from the staged arities environment;
original foreign constructor sources supply it for every recursively opened field.
`TemplateNestedPositivityCompleteness.v` (section `TemplateNestedPositivityGuardConditions`) proves that any symbolic positivity
step with this metadata passes the guard and has exact executable erasure.
The simulation also covers universe-instantiated steps and chains directly,
using metadata preservation and universe-commuting source reduction.
Neither preservation nor simulation requires typing the symbolic output.

The exhaustive companion below removes the normal-source requirement. General
nested-field termination remains unproved. With `SProp`
enabled, normalization can skip proof-term reduction, so source accessibility
for those proofs remains open too. The public checker assumptions are unchanged.

Abstraction traverses and reduces parameter-dependent subterms before using the
owner-free shortcut. For example, a field `(let unused := A in unit) -> A`
becomes `unit -> A` before substituting the recursive type for `A`; otherwise
the discarded occurrence would be rejected as negative. Regressions cover
zeta, beta and transparent-definition reductions, including Rocq acceptance,
a declarative witness, and executable checks. Subterms independent of both the
owner and the selected formal recursive parameters retain the shortcut. General
completeness of this normalization strategy is still to be proved.

`Instantiation` proves exact erasure after substitution of parameters/universes
and equality of the executable and declarative index-domain guards.
`PCUICNestedPositivitySyntax.v` (section `PCUICNestedPositivitySourceTyping`) derives original constructor-source typing
from declarations; `TemplateNestedPositivityReflection.v` (section `TemplateNestedPositivityDeclared`) connects it to readback.

Nested inspection tries every parameter prefix from the minimum containing
recursive occurrences through the declaration's parameter count. A later
uniform parameter can reduce away an occurrence of an earlier parameter, so
trying only the minimum is incomplete. The regression suite covers this case.
`TemplateNestedPositivityChecker.v` (section `TemplateNestedPositivityProperties`) proves acceptance of a successful candidate
when all attempts terminate and termination of a finite list of terminating
attempts. These metadata bounds are not execution budgets.

`TemplateNestedPositivityChecker.v` (section `TemplateNestedPositivityFresh`) proves marker search total: collisions extend
the module path, whose structural depth is unbounded. The finite bound occurs
only in the proof. Freshness reflection excludes the marker from typed terms and
checked declarations, including constant bodies. The renaming, marker transport,
and selected-marker modules derive the universal-marker condition from evidence
for the worker's single fresh marker. Annotation transport preserves positivity
across recovered caches when the resulting terms are closed.

`PCUICNestedPositivitySyntax.v` (section `PCUICNestedPositivitySaturation`) records full application of computational
inductive and constructor heads under signatures supporting symbolic markers.
Typing supplies saturation; signature extension, substitution, universe
instantiation, selected reduction and abstraction preserve it. The context,
reduction and abstraction companions derive the necessary declaration facts.
`ConstructorShape` preserves the canonical telescope and final head.
`PCUICNestedPositivityTransport.v` (section `PCUICNestedPositivitySymbolicSignature`) tracks declared/current arities and
active markers, and proves preservation when a fresh marker is added.

`TemplateNestedPositivityChecker.v` (section `TemplateNestedPositivityReduction`) guards constructor applications at selected
fixpoint, projection and case redexes, also checking case parameter/universe
reconstruction. Regression pairs retain valid reductions and reject extra
constructor arguments and incompatible universe instances. `CaseReadback`
reconstructs declared case fields, including parameter/field lets and branch
names. `ReductionReflection` reflects every successful guarded step into a PCUIC
positivity step with the exact erased result, using structural saturation and
complete declaration readback instead of symbolic-field typing.
`TemplateNestedPositivityReflection.v` (section `TemplateNestedPositivityReductionSimulation`) proves the other direction for
typed source terms: every PCUIC positivity step passes the structural guard and
erases to exactly the guarded raw step. On typed terms, the guarded and ordinary
reducers agree, including when neither can step. This covers fixpoint argument
selection, projection and case reconstruction; it does not assume that later
instantiated symbolic fields are typed.

`TemplateNestedPositivityChecker.v` (section `TemplateNestedPositivityAbstractionCandidates`) supplies a finite exhaustive
alternative to choosing a single abstraction output. It retains owner-free
identity outputs and all admissible combinations of child abstractions and
selected reducts. Uniformity uses the existing checker. Accessibility of the
original source proves enumeration terminates; membership is equivalent to the
raw abstraction relation, without requiring source normality.

`TemplateNestedPositivityChecker.v` (section `TemplateNestedPositivityCandidateSearch`) checks the existing preferred output
first and enumerates alternatives only after rejection. Under termination of
the field checks, it accepts exactly when an admissible abstraction's field
check accepts. Preferred acceptance needs no fallback-accessibility premise.

`TemplateNestedPositivityChecker.v` (section `TemplateNestedPositivityExhaustive`) provides the generic `_with` worker that
applies a preferred/fallback search at all recursively opened constructor
sources, retaining the original opening restrictions and guarded reductions.
`TemplateNestedPositivityTypedChecker.v` (section `TemplateNestedPositivityTypedExhaustive`) instantiates it with the typed
container reader; this is the only executable nested worker.

The nested declaration/environment checker uses the typed exhaustive engine;
its accepted constructor witnesses feed the shared metadata assembly. The
ordinary direct checker itself is unchanged.
