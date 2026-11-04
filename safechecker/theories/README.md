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
and are not counted as accepted-library checks. The executable guard checks
recursive-block shape, not termination or productivity; these benchmarks do not
certify a concrete guard checker.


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
proves acceptance of erasures of well-formed environments satisfying
`direct_environment_ordinary_positivity`. PCUIC typing also admits container
nesting. `TemplateNestedKernelEnvironment.v` provides the environment path for
that criterion; its API additionally requires definedness of the requested run.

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
completeness companions characterize ordinary `positive_cstr`. Its embedding
into the container-aware typing condition supplies constructor soundness;
inductive and environment completeness explicitly require ordinary positivity.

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
environment and context cumulativity, stability under universe instantiation,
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

- `accept_all_guard` ([`GuardChecker/PCUICUncheckedGuard.v`](GuardChecker/PCUICUncheckedGuard.v),
  `accept_all_guard_correct`) accepts every block, with no obligations: the
  kernel without a guard condition, i.e. typing modulo termination;
- the recursor-shaped guard `structural_guard_checker`
  ([`GuardChecker/PCUICStructuralGuard.v`](GuardChecker/PCUICStructuralGuard.v),
  `structural_guard_checker_correct` in
  [`GuardChecker/PCUICStructuralGuardCorrect.v`](GuardChecker/PCUICStructuralGuardCorrect.v)),
  decided by `structural_guard_dec`. It runs its check on the nameless
  annotation skeleton of the block and of the inductive block it looks up, so
  it reads neither annotations nor binder names; the annotation checks are
  made by the obligations, which are the unsatisfiable `annotation_mismatch`
  when they fail, so `type_Fix` accepts the blocks whose annotated check
  succeeds with typed obligations (`fix_obligations_skeleton`,
  `fix_guard_premises`).
  [`GuardChecker/PCUICStructuralGuardTests.v`](GuardChecker/PCUICStructuralGuardTests.v)
  runs it on concrete blocks and prints the assumptions of these theorems
  (primitive-type axioms only).

Consistency is proved for `structural_guard_checker`, at the level of PCUIC
typing ([`setmodel/`](../../setmodel/README.md)).

The direct checker runs the Template guard it is given (`TemplateGuardChecker`,
[`TemplateGuardSpecification.v`](TemplateGuardSpecification.v)), related to the PCUIC
guard by `TemplateGuardCoincide` and, for the obligations,
`TemplateGuardObligations` (`template_guard_obligations_none` for a PCUIC guard
without obligations). The extracted checker runs at `accept_all_guard` with
`direct_unguarded_template_guard`
([`GuardChecker/TemplateDirectUnguardedGuard.v`](GuardChecker/TemplateDirectUnguardedGuard.v)), which
decides `wf_fixpoint` and `wf_cofixpoint` on the Template block;
`direct_unguarded_guard_spec` proves `direct_recursive_guard_spec` for it at
`accept_all_guard` given `Property1`, and `direct_unguarded_environment_correct`
states the checker's soundness for this run. There is no structural Template
guard yet; a consistency corollary for the checker's runs is a follow-up.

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
The `PCUICNativeTyping*` regression modules quote the actual native PCUIC
`typing` declaration, verify constructor-type readback in the Rocq kernel, and
build nested-positivity witnesses for every constructor. The aggregate theorem
`native_typing_all_constructors_positive` ranges over the actual quoted
constructor list, so coverage cannot silently omit an added constructor.
Container witnesses check their original uniform parameters before
instantiation and inspect every instantiated field. `anc_lambda` permits the
required syntactic abstraction underneath higher-order container parameters;
it does not introduce a positivity rule accepting arbitrary lambdas.

## Native annotation recovery

`PCUICNativeTypingAnnotationOracle.v` queries native types without refreshing
universe expressions and head-normalizes only the queried result below its
context telescope. Local definitions are expanded when closing the query and
accounted for when reopening the inferred type.

`PCUICNativeTypingAnnotation.v` produces annotations with an untrusted Ltac
traversal. It handles products, lambdas, lets, applications, global heads and
projections, recursive blocks, primitives, and cases with recovered predicate/branch
contexts. It fails on unsupported forms. Product, identity and let examples
have object-level PCUIC typing proofs. In particular, a let stores the sort of
its bound type, independently of the sort of its body-type annotation.

`PCUICNativeTypingRecoveredTypes.v` recovers all fourteen native typing
constructor types and checks their native readbacks, closedness and universes.
`PCUICNativeTypingRecoveredBlock.v` also recovers parameters, indices, constructor
fields, and arity metadata and checks their universes and constructor coverage.
`PCUICNativeTypingRecoveredBlockChecks.v` proves exact annotated constructor
and arity telescope equalities by reflected term comparison, and checks parameter
and constructor argument counts.
These are annotation-data checks, not yet a proof that the referenced global
declarations form a well-typed PCUIC environment. The earlier complete positivity
certificate remains separate; full environment certification is outside the
current practical annotation-recovery work.


## Executable nested positivity

Nested openings are additionally gated by the paper's `rc_notin` condition:
requests carry the recursiveness flags of the enclosing binders (`rec`), an
opening `tInd ind u args` is refused when it mentions a recursive binder
(`nested_template_capture_free`), and `TemplateNestedPositivityCaptureBridge.v`
relates the executable flags to the specification's `nested_rec_flags`.

`TemplateNestedPositivity.v` implements the container criterion on named,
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

`TemplateNestedPositivityTests.v` certifies positive and negative executions.
`tools/test-nested-positivity.py` runs the extracted OCaml worker after proof
erasure. The native regression checks all 14 actual quoted PCUIC typing
constructors, including their nested conversion premises. Finite call traces
generated from the extracted worker replace expensive tactic search; each trace
is checked by `trace_run_sound` and carries no trusted answers. Regenerate them
with `tools/test-nested-positivity.py --generate-native-traces`, then rebuild the
tests. The extraction harness resolves the opam environment once for all OCaml
files.

`TemplateNestedPositivityCorrectness.v` proves that accepted argument,
constructor-list and whole-block executions imply PCUIC nested positivity.
Inputs are typed in the checked arities environment and declarations completely
translate the well-formed prefix. Constructors also have their canonical
shape and exact metadata encoding. `PCUICNestedPositivityInitialSignature.v`
derives the initial symbolic signature from that arities environment; typing
supplies closure and head saturation. The result is positivity in the completed
prefix, without requiring symbolic fields to be typable.

`TemplateNestedPositivityEvidence.v` obtains those constructor inputs from the
existing direct checker's evidence, including canonical shape, and turns accepted
nested executions into `on_constructors` with exact encoding and source readback.
`TemplateDirectBlockPositivity.v` exposes the common formation lemma for nested
witnesses; its ordinary wrapper remains available. **Deriving all termination
obligations from the existing kernel assumptions remains outstanding.** The
exhaustive engine below proves exact acceptance/rejection whenever execution
completes, without requiring normal original sources. Its total API accepts
explicit definedness or the existing stronger termination certificate.

`TemplateNestedPositivityOrdinaryCompleteness.v` proves that the nested worker
accepts every typed ordinary `positive_cstr_arg` and `positive_cstr` witness,
including products, lets, and positivity reductions. Its constructor-list
corollary consumes the existing direct checker's typed constructor evidence.
These successful executions require no additional normalization premise; this
compatibility result does not establish completeness for nested witnesses.

`TemplateNestedPositivityTotal.v` proves termination of recursive field
inspection, prefix trials, constructor lists and whole blocks from two explicit
proof-only accessibility obligations. One covers original constructor-source
abstraction. The other covers inspection descent, including instantiated fields
of opened containers; its edges use syntax and raw abstraction witnesses, not
worker execution graphs. `TemplateNestedPositivityTotalReflection.v` supplies
the first obligation from typed annotated source accessibility and complete
prefix translation. In Prop mode, `TemplateNestedPositivityPropNormalization.v`
derives the source obligation from the existing kernel assumptions; only the
field-inspection obligation remains explicit. Neither is an execution bound.

`TemplateNestedPositivityAPI.v` packages these obligations in a `Prop`
certificate and exposes `check_template_nested_positive_block`, a Boolean
function with certified execution and PCUIC soundness. Certificates disappear
under extraction. `TemplateNestedPositivityAPITests.v` constructs structural
certificates for acceptance and rejection and checks both the kernel proofs and
extracted API behavior. This is a separate certified entry point: deriving its
certificate from the existing public kernel assumptions remains unfinished. Its
exhaustive companion below additionally provides unrestricted-source completeness.

`TemplateNestedInductiveCheck.v` integrates the nested worker into mutual
inductive declaration checking. It reuses arity and constructor typing checks,
then shares sort, elimination and projection completion with the ordinary path.
Its Assembly, Typing and Correctness companions prove accepted-execution
soundness through constructor evidence, individual bodies, mutual body lists and
complete declarations. Exact completed-prefix recovery and raw signature
agreement are proved from the successful earlier checks.

`TemplateNestedInductiveRefinement.v` proves that the nested declaration path
preserves every successful ordinary execution and its exact output, from
constructor completion through whole mutual declarations.
`TemplateNestedKernelRefinement.v` lifts this property to complete environments
and the public APIs. Successful ordinary acceptance supplies nested definedness;
it does not require a separate nested termination assumption. Declarative
completeness and termination for the ordinary-positive environment fragment
follow from the existing completeness theorem and guard-completeness contract.
This gives backward compatibility for accepted inputs, without asserting
termination of general nested searches or preservation of ordinary rejections.

`TemplateNestedKernelEnvironment.v` lifts this path to complete environments,
checking dependencies before their users. `nested_kernel_environment_sound`
recovers a well-formed PCUIC environment with exact erasure from every accepted
execution under the unchanged `direct_inductive_resources`.
`run_template_nested_kernel_environment` is the public partial entry point:
it takes the Template guard, sort mode and raw environment, and returns
`partial (option global_env)`. It needs neither a kernel certificate nor a
definedness argument. Its acceptance theorem takes the existing kernel
certificate separately and derives a well-formed PCUIC environment from
`run_template_nested_kernel_environment ... ↦ Some checked`. General nested
termination is not required for this guarantee and is deferred.

`TemplateNestedKernelView.v` proves that an accepted execution returns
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
for callers with a kernel certificate and a proof of definedness for that
specific input. Erasure of those proofs is not a substitute for establishing
them. The direct `check_template_kernel_environment` uses ordinary positivity and is
no longer run by any executable or stated in the export theorems; it remains
the reference that the nested kernel refines. `run_template_nested_preserves_direct_acceptance` supplies a
successful partial execution for every input accepted by that ordinary checker.

`TemplateNestedInductiveExecution.v` proves that every completed check of a
well-formed nested inductive whose block is fixpoint-free with decreasing
openings (`nested_block_fixfree`) returns its exact erasure. It uses constructor-list
result completeness and shares sort/projection completion through
`direct_finish_constructor_metadata_complete`. `TemplateNestedKernelExecution.v`
lifts this through constants, dependency lists and entire environments, with no
ordinary-positivity restriction. Its `check_template_nested_kernel_environment_correct`
shows that exact acceptance yields a well-formed PCUIC environment with that
erasure, and conversely that such an environment is accepted when every
inductive block is fixpoint-free with decreasing openings at its prefix
(`nested_env_fixfree`); its
rejection corollary excludes such a fixpoint-free environment whenever the
checker returns `None`. These results use existing normalization, comparison
and guard completeness, plus the API's explicit definedness proof. They do not
derive universal definedness. Both files are generic in the executable
positivity check (`TemplateNestedPositivityLinks.v`): soundness is generic in
the `PositivityCriterion` and assumes `nested_positivity_sound` for that
criterion, completeness is generic in the criterion as well and assumes `nested_positivity_complete`
for a condition imposed on every block (`nested_env_condition`); the public
theorems instantiate them with `template_nested_positivity_check` and
`nested_fixfree_condition`.

`TemplateNestedKernelEnvironmentTests.v` supplies native end-to-end fixtures for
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

`PCUICPositivityDeterminism.v` proves selected-step uniqueness without typing
premises, including exclusion of overlapping fixpoint contractions and argument
steps. `PCUICNestedPositivityAbsenceReduction.v` proves that reductions cannot
introduce a fresh recursive-block name. Together they support
`PCUICNestedPositivityPreservation.v`: argument, instantiated-container and outer
constructor positivity survive selected steps and reduction chains, including
for symbolic fields. These preservation results support the executable
completeness proofs below.

`TemplateNestedPositivityRawSoundness.v` first turns successful executions into
structural certificates recording the selected declaration, original abstraction,
uniformity, fresh marker, parameter prefix and every instantiated field.
`TemplateNestedPositivityFieldInterpretation.v` interprets these certificates by
mutual structural recursion, including all nested fields, and handles outer
constructors separately. Its opaque instantiation lemma keeps independent
readback and invariant proofs outside the recursive proof term. The field and
opening readback modules supply canonical telescope, absence and metadata facts.

`TemplateNestedPositivityUniform.v` proves uniform-parameter checking sound and
complete for its selected reduction relation, and terminating when reductions
are accessible. `UniformReflection` relates these executions to typed PCUIC
reduction, with exact reflection at formal-variable endpoints.
`Abstraction` and `AbstractionReflection` certify abstraction of original typed
constructors, including products, lambdas, nested arguments and reductions.
`TemplateNestedPositivityAbstractionSimulation.v` erases typed PCUIC abstraction
witnesses into raw abstraction certificates, including original-parameter
uniformity and selected reduction chains. `TemplateNestedPositivityAbstractionNormal.v`
proves exact executable completeness when the source and the computational
children visited by abstraction have no selected redex, with canonical raw
inductive applications. Normality also supplies abstraction accessibility. The
typed simulation combines with this result and existing reflection to give an
if-and-only-if characterization of successful abstraction on that fragment.
This does not assume that the abstracted output is typed, and does not establish
completeness for general reducible sources.
`PCUICNestedPositivityConstructorPrefix.v` recovers each container's actual
checking prefix, its fresh name, and source typings in the staged arities
before completion. Original source reductions cannot introduce a previously
absent owner there. A declarative abstraction survives selected source steps
and chains, with the residual output reached by selected reductions from its
previous output. This handles head-reduction residuals; normalization under
binders remains to be composed with it.
`PCUICNestedPositivityUniverseReduction.v` proves that universe instantiation
commutes with every selected positivity step and reduction chain, including
fixpoint argument reduction and declaration-derived iota. It also transports
complete constructor-abstraction witnesses, preserving original-parameter
uniformity and lifted parameters under binders. These structural results require
no typing judgment for the source or output.
`PCUICNestedPositivitySubstitutionReduction.v` proves the corresponding result
for actual term substitution. It handles field lets through context substitution,
closed declaration-derived case contexts, and fix/cofix unfolding. Combining the
two commutation results transports reductions through `nested_constructor_instance`;
forward positivity preservation then retains positive instantiated arguments and
container fields along those reductions. `TemplateNestedPositivityGuardConditions.v`
also simulates these instantiated chains in the raw checker when source and actual
arguments carry the already-proved computational metadata invariant. This controls
selected head reductions, not normalization within every child or repeated container
opening.
`PCUICNestedPositivityResidualInstantiation.v` completes the head-reduction bridge
from original constructor sources to inspected fields. Computational metadata
allows residual output reductions to leave the original staged arities without
requiring output typing; declaration weakening then transports them to the checked
completed environment. Universe and actual-parameter instantiation commute with
the resulting chain, preserving positive container fields and positive arguments
(with the current block's freshness for the latter).
`PCUICNestedPositivityContextTransport.v` transports positivity between contexts
of equal length and abstractions between arbitrary local contexts. This supports
changing a product domain while retaining its codomain witness.
`PCUICNestedPositivityBinderNormalization.v` preserves argument, container and
outer-constructor positivity through repeated selected reductions beneath product
domains/codomains and lambda domains/bodies. Its `nested_binder_reduction` relation includes composition.
`PCUICNestedPositivityBinderTyping.v` proves source typing/conversion and metadata
preservation, plus commutation with universes and actual substitutions.
`PCUICNestedPositivityBinderResidual.v` extends the residual-abstraction bridge
through those binder children, environment completion and parameter instantiation.
The instantiated residuals retain positivity without typing symbolic outputs.
`PCUICNestedPositivityParameterReduction.v` preserves opening side conditions when
actual parameters undergo head or binder-compatible reductions: instantiated index
domains/definitions, the nonrecursive suffix, closure and argument counts.
`TemplateNestedPositivityBinderNormalForms.v` proves existence of normal forms
for this relation from typed source accessibility, hence from the existing
normalization/comparison hypotheses in Prop mode. Combining this with residual
preservation produces a normalized original source and abstraction whose actual
instantiation retains container positivity. These normal forms stop at inductive
heads and therefore do not imply the full source-normality premise of executable
abstraction completeness. Transport of constructor-field payloads when container
arguments normalize and termination of repeated openings remain separate.
`TemplateNestedPositivityNormalCheck.v` supplies a structurally recursive Boolean
check with both directions of correctness for this source-normality predicate.
It does not change the abstraction worker or add an execution bound.

`TemplateNestedPositivityAbstractionTotal.v` proves termination when the source
is accessible under selected head reduction and the computational children that
abstraction visits. `TemplateNestedPositivityNormalization.v` reflects each
such descent to a typed PCUIC source child, including the extended contexts under
binders, and transfers source accessibility to erased accessibility. It also
proves uniformity termination from source head-reduction accessibility alone.
For declared constructors, it transports these results through source readback
at the container's universes; `nested_declared_abstraction_correct` combines
termination with annotated abstraction and exact instantiated readback on success.

`TemplateNestedPositivityHeadNormalization.v` derives selected head-reduction
accessibility from the existing deep-normalization contract for typed terms
whose types are outside `SProp`. In the existing Prop checker mode
(`use_sprop = false`), this covers every typed term, and supplies uniformity
termination from typed arguments without a separate accessibility premise.

`TemplateNestedPositivityInspectionGuards.v` records two terminal cases of
inspection: absent recursive occurrences and already-active marker heads.
The inspection descent now retains the runtime absence and active-head guards,
so calls skipped by these checks create no termination obligation. A reached
foreign-container opening always selects a nonempty recursive parameter prefix.
`TemplateNestedPositivityInspectionTests.v` also rules out a tempting shortcut:
a raw, unguarded recursive function gives normal original sources and an initial
argument normal for source descent, yet its instantiated fields repeatedly open
the same container.
The test proves failure of inspection accessibility; it asserts no well-formed
PCUIC environment or kernel normalization witness and is not a counterexample
to the desired theorem under the existing assumptions.

`PCUICNestedPositivityMarkerRestoration.v` restores a fresh marker to its
original inductive head and omitted uniform parameters. It lifts those parameters
under binders while retaining annotation caches. For every abstraction of a typed
source, the restored output is typed at the source's original type and convertible
to it; original uniformity reductions justify replacing the omitted prefix.
`TemplateNestedPositivityRestorationNormalization.v` connects this result to every
returned candidate and obtains Prop-mode normalization for its typed restoration,
including universe instantiation and typed actual substitution in caller contexts.
`PCUICNestedPositivityRestorationUniverses.v` proves that restoration commutes
with universe instantiation, with the omitted parameters instantiated too.
`PCUICNestedPositivityRestorationSubstitution.v` also proves commutation with
lifting and substitutions whose values exclude the fresh marker. It identifies
instantiated formal prefixes with the selected actual parameters, including
parameter lets. The typed-substitution evidence itself establishes the required
freshness and parameter count, so `nested_actual_restored_field_accessible` proves
normalization of the restoration that directly inserts those actual parameters.
`PCUICNestedPositivityRestorationComputation.v` removes the marker-free-value
restriction at the level of computational skeletons. It proves substitution
commutation even when inserted values contain markers, while retaining caches in
the restored terms. It simulates beta, zeta, constant unfolding, constructor
projection, fix/cofix unfolding, selected recursive-argument reduction and the
application/case/projection congruences. The companion
`PCUICNestedPositivityRestorationReduction.v` handles constructor-case contraction
(`iota`), including declaration-derived field lets and substitutions containing
markers. Its step and chain simulation theorems cover every selected rule;
checked declaration contexts supply marker absence without typing symbolic
endpoints.

`PCUICNestedPositivitySourceAnnotations.v` proves hereditary PCUIC source
accessibility invariant under equal computational skeletons and arbitrary local
contexts. RestorationNormalization uses this to transfer source accessibility
through unrestricted restored substitutions and the simulated reduction chains,
starting from a typed representative under the existing Prop-mode assumptions.
`PCUICNestedPositivityRestorationAccessibility.v` reflects every source-descent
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

`PCUICNestedPositivityRestorationStack.v` moves a finite stack of older
restorations from an instantiated marker-free source onto its actual parameters,
up to computational skeleton equality. The actuals may contain older markers.
It also simulates selected reduction chains through the whole stack.
`TemplateNestedPositivityOpeningRestoration.v` uses this to preserve the typed
representative invariant at a declared container opening. It accepts any typed
representative with the same skeleton as the restored container application,
recovers its well-typed parameter substitution (including parameter lets), and
constructs a typed representative of the new instantiated field. The new symbolic
field itself has hereditary PCUIC source accessibility under the existing
Prop-mode kernel assumptions. Selected computation between openings likewise
preserves the representative invariant, without assuming the symbolic term typed.
A regression puts an older marker beneath a binder and into caches: the
representative and restored field differ as exact terms, but have equal skeletons.
`PCUICNestedPositivityRepresentativeDescent.v` preserves a typed representative
through structural source calls, lifting omitted prefixes under binders and
preserving the change in context depth. `TemplateNestedPositivityRepresentativeInvariant.v`
combines these calls with declared container openings: the represented-source
invariant and hereditary source accessibility hold along every finite annotated
path under the existing Prop-mode kernel resources. The invariant permits
annotation caches and binder declarations to differ, while retaining equal depth.

`TemplateNestedPositivitySymbolicComputation.v` reflects every raw non-opening
inspection edge to an annotated source edge with exact erasure, depth and
saturation. `TemplateNestedPositivityRepresentedComputation.v` uses this to
preserve the invariant through raw local calls and derive their accessibility.
A representative may be typed in a checked extension, including staged arities;
lookup and saturation still use the completed prefix. Source accessibility
restricts from the extension to that prefix without typing symbolic terms.

`TemplateNestedPositivityRepresentedInspection.v` now connects every raw
inspection edge to that invariant. At each opening it recovers the declared
original constructor and annotated abstraction, extends the symbolic signature,
and establishes selected-marker freshness in the staged typing environment.
Typed initial constructor requests initialize the invariant; every finite raw
inspection path preserves it. Consequently local computation is accessible at
every reachable opening, and full inspection accessibility is equivalent to
opening-frontier accessibility for represented requests.

`TemplateNestedPositivityOpeningCertificate.v` lifts this result through checked
constructor/body lists. In Prop mode, opening-frontier accessibility for the
initial constructor requests suffices to construct the existing block termination
certificate and derive exhaustive block definedness. Source normalization and
local field computation are derived from the existing kernel resources and
constructor typing, with no separate premises for later symbolic fields.
A well-founded opening measure and SProp source normalization remain obligations;
finite-path invariant preservation does not establish that only finitely many
containers can be opened. No new kernel assumption or runtime bound is introduced.

`TemplateNestedPositivityOpeningTermination.v` splits inspection accessibility
exactly into two obligations. Between openings, the existing source-descent
relation controls computation and structural calls. An opening frontier is a
finite sequence of those calls followed by one container opening. Inspection
is accessible iff that frontier is accessible and each frontier-reachable
request has accessible local computation. A generic well-founded measure on
frontiers, and a natural-number specialization, supply the opening obligation.
The block-level conditions convert in both directions to the existing
`nested_block_accessible` premise, without changing the checker or its contract.

`TemplateNestedPositivityOpeningNormalization.v` supplies local computation
accessibility for typed requests and typed container openings from the existing
Prop-mode assumptions, including instantiated symbolic outputs. Its block-domain
corollary combines the split with declared-source normalization. The decreasing
measure for successive openings is enforced by the checker: every inspection
request carries a bound, the erased boundary of the last opened container
(`TemplateNestedPositivityPathOrder.v`), and a container is opened only when its
boundary is strictly smaller in a well-founded lexicographic path order.
`nested_opening_frontier_wf` and `nested_typed_opening_frontier_wf` derive
frontier accessibility from this bound, so `nested_checked_block_domain` and
`nested_typed_checked_block_domain` give block termination without an
accessibility premise. Completeness correspondingly requires that the
derivation's openings decrease (part of `nested_block_fixfree`); the represented inspection invariant above now supplies propagation of local
normalization across all raw openings in Prop mode.
`TemplateNestedPositivityOpeningTerminationTests.v` checks both boundaries on raw
untyped syntax: a beta loop has no openings but fails local accessibility, while
a terminal lambda needs no normalization of its unvisited looping body. These
are tests of the split, without PCUIC typing or kernel-normalization claims.

`PCUICNestedPositivityNormalizationOrder.v` establishes structural normal-form
ranks, preservation of normal forms by selected reductions, smaller normalized
product/inductive children, and context transport of accessibility.
`PCUICNestedPositivitySourceNormalization.v` extends the argument to lambda
annotations and bodies and proves full hereditary source accessibility in Prop
mode. It compares source annotations with the expected domain using the existing
comparison assumption; eta contraction supplies the smaller body certificate.
A nested induction combines decreasing normal-form size with accessibility of
head reductions.

`TemplateNestedPositivityPropNormalization.v` derives abstraction termination
for every typed source and the declared-source obligation directly from the
unchanged `direct_kernel_assumptions`. Pointwise squashed resources are opened
only within accessibility proofs. Its block-totality and certificate corollaries
therefore require only the remaining instantiated-field accessibility premise
in Prop mode.

`TemplateNestedPositivityAbstractionPreservation.v` proves that successful
marker abstraction preserves accessibility for source-child traversal and
selected computation, including the suffix left by recursive-head abstraction.
`TemplateNestedPositivityInstantiatedNormalization.v` extends this through
typed parameter substitutions and universe instantiation in Prop mode. It
uses typing only for original sources and their reducts; marker-containing
outputs are not assigned a typing judgment. The caller context may be arbitrary.
For a typed container application, its parameter telescope supplies the required
substitution, including parameter lets. The final execution theorem therefore
establishes accessibility of the actual erased instantiated field returned by
successful abstraction, under the unchanged kernel assumptions. This controls
computation and source-child traversal within that field. It does not bound
successive container openings or establish typing of later symbolic arguments.

`TemplateNestedPositivityStructuralSimulation.v` proves exact forward erasure
of all selected positivity steps when the existing reduction guard passes,
without typing the symbolic source. Together with saturated reduction readback,
it characterizes a successful raw step by its guard and a matching PCUIC step.
The structural lemma keeps its guard premise; the metadata preservation
theorems below discharge it for fields reached in the completeness proof.
`TemplateNestedPositivityReductionCompleteness.v` uses this simulation to
transport argument and instantiated-constructor acceptance backwards through
PCUIC reduction chains. It requires the guard only on steps along the chain,
and needs no typing judgment for the intermediate symbolic fields.

`TemplateNestedPositivityOpeningCompleteness.v` composes exact normal-source
abstraction completeness with constructor-list checking and the finite prefix
search. Its opening theorem chooses the executable fresh marker, uses a witness
for that marker, and proves that preceding prefix attempts terminate from the
inspection-accessibility premise. Recursive field completeness remains an
explicit induction hypothesis. This establishes the opening step of a
completeness proof, not general completeness of recursive inspection.

`TemplateNestedPositivityOpeningSimulation.v` translates the declarative
container-opening premises to the executable checks, including parameter lets,
instantiated index domains and definitions, candidate-prefix coverage, and the
original constructor-source order. It translates original typed abstractions
at the container's universe declaration and reflects freshness of the actual
worker-selected marker. `nested_declarative_normal_open_complete` proves worker
acceptance for the foreign-container rule when the original sources are normal,
inspection is accessible, and recursively positive fields execute successfully.
The recursive-field execution premise remains explicit at this compositional layer.

`PCUICNestedPositivityReductionMetadata.v` combines exact constructor arities
with case elimination permission, parameter counts and universe reconstruction.
Typing establishes this computational invariant. It is preserved by lifting,
substitution, universe instantiation, selected reductions and marker abstraction.
The initial typed constructors inherit it from the staged arities environment;
original foreign constructor sources supply it for every recursively opened field.
`TemplateNestedPositivityGuardConditions.v` proves that any symbolic positivity
step with this metadata passes the guard and has exact executable erasure.
The simulation also covers universe-instantiated steps and chains directly,
using metadata preservation and universe-commuting source reduction.
Neither preservation nor simulation requires typing the symbolic output.

`TemplateNestedPositivityInspectionCompleteness.v` discharges the recursive-field
execution premise by induction on inspection accessibility. It proves argument,
instantiated-container, outer-constructor, constructor-list and whole-block
acceptance from nested positivity. Active heads remain globally missing as fresh
markers are added. The proof carries computational metadata through every field,
so the former reachable-request guard hypothesis is removed.
`check_template_nested_normal_block_correct` combines this completeness with block
soundness: for typed checked inputs, normal original constructor sources and an
existing termination certificate, acceptance implies declarative positivity, and
every block with fixpoint-free positivity derivations whose openings decrease
(`nested_fixfree_constructor`) is accepted. Source normality and recursive inspection accessibility remain
explicit obligations; no separate guard-passage premise or stronger public kernel
assumption is required.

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
`PCUICNestedPositivitySourceTyping.v` derives original constructor-source typing
from declarations; `TemplateNestedPositivityDeclared.v` connects it to readback.

Nested inspection tries every parameter prefix from the minimum containing
recursive occurrences through the declaration's parameter count. A later
uniform parameter can reduce away an occurrence of an earlier parameter, so
trying only the minimum is incomplete. The regression suite covers this case.
`TemplateNestedPositivityProperties.v` proves acceptance of a successful candidate
when all attempts terminate and termination of a finite list of terminating
attempts. These metadata bounds are not execution budgets.

`TemplateNestedPositivityFresh.v` proves marker search total: collisions extend
the module path, whose structural depth is unbounded. The finite bound occurs
only in the proof. Freshness reflection excludes the marker from typed terms and
checked declarations, including constant bodies. The renaming, marker transport,
and selected-marker modules derive the universal-marker condition from evidence
for the worker's single fresh marker. Annotation transport preserves positivity
across recovered caches when the resulting terms are closed.

`PCUICNestedPositivitySaturation.v` records full application of computational
inductive and constructor heads under signatures supporting symbolic markers.
Typing supplies saturation; signature extension, substitution, universe
instantiation, selected reduction and abstraction preserve it. The context,
reduction and abstraction companions derive the necessary declaration facts.
`ConstructorShape` preserves the canonical telescope and final head.
`PCUICNestedPositivitySymbolicSignature.v` tracks declared/current arities and
active markers, and proves preservation when a fresh marker is added.

`TemplateNestedPositivityReduction.v` guards constructor applications at selected
fixpoint, projection and case redexes, also checking case parameter/universe
reconstruction. Regression pairs retain valid reductions and reject extra
constructor arguments and incompatible universe instances. `CaseReadback`
reconstructs declared case fields, including parameter/field lets and branch
names. `ReductionReflection` reflects every successful guarded step into a PCUIC
positivity step with the exact erased result, using structural saturation and
complete declaration readback instead of symbolic-field typing.
`TemplateNestedPositivityReductionSimulation.v` proves the other direction for
typed source terms: every PCUIC positivity step passes the structural guard and
erases to exactly the guarded raw step. On typed terms, the guarded and ordinary
reducers agree, including when neither can step. This covers fixpoint argument
selection, projection and case reconstruction; it does not assume that later
instantiated symbolic fields are typed.

`TemplateNestedPositivityAbstractionCandidates.v` supplies a finite exhaustive
alternative to choosing a single abstraction output. It retains owner-free
identity outputs and all admissible combinations of child abstractions and
selected reducts. Uniformity uses the existing checker. Accessibility of the
original source proves enumeration terminates; membership is equivalent to the
raw abstraction relation, without requiring source normality.
`TemplateNestedPositivityCandidateReflection.v` proves the corresponding exact
PCUIC characterization. For typed sources in Prop mode, the existing kernel
normalization and comparison hypotheses supply termination, including sources
with reducible inductive arguments.

`TemplateNestedPositivityCandidateSearch.v` checks the existing preferred output
first and enumerates alternatives only after rejection. Under termination of
the field checks, it accepts exactly when an admissible abstraction's field
check accepts. Preferred acceptance needs no fallback-accessibility premise.
`TemplateNestedPositivityCandidateTests.v` checks identity/reduct alternatives,
Cartesian argument combinations, uniform replacement and nonuniform rejection,
plus recovery after the preferred output fails. They also feed recursive
inspection in `TemplateNestedPositivityExhaustive.v`. Enumeration
can produce many combinations and duplicate outputs, so retaining the preferred
path matters for performance. General recursive-opening termination and SProp
source termination remain open under the unchanged public assumptions.

`TemplateNestedPositivityExhaustive.v` applies the preferred/fallback search at
all recursively opened constructor sources, retaining the original opening
restrictions and guarded reductions. Auxiliary uniformity, freshness and preferred
abstraction computations reuse the existing certified worker. Its Soundness and
Correctness companions interpret accepted executions with the existing raw and
PCUIC certificates. Its Total companion uses exactly the source and inspection
accessibility obligations already packaged by `nested_block_termination_certificate`.
All candidate fields correspond to existing inspection-descent edges.

`TemplateNestedPositivityExhaustiveOpening.v` translates the declaration's
universally quantified marker/constructor witnesses into an accepting search for
the marker actually selected. `TemplateNestedPositivityExhaustiveCompleteness.v`
combines totality with completed-execution correctness to derive acceptance
through whole blocks. This reuses one recursive correctness proof; the source
normality premise is gone. Computational metadata still derives every symbolic
guard.

`TemplateNestedPositivityExecutionPost.v` and ExecutionOpening establish
postconditions of completed candidate and prefix searches, without requiring
termination of unexplored calls. ExecutionCompleteness lifts them through all
recursive argument/container calls and initial constructor/body lists. Its
`nested_executed_block_correct` proves that **any returned Boolean** is correct on
typed inputs: acceptance implies the full declarative criterion, and rejection
refutes every fixpoint-free derivation (`TemplateNestedPositivityFixfree.v`).
Inside an opened container the checker refuses to unfold a fixpoint, so it can
reject blocks whose only derivations unfold one there. Neither source
accessibility nor inspection accessibility is a premise. This is correctness of
completed executions, not a proof that every execution completes.

`check_template_nested_exhaustive_defined_block_correct` exposes this for any
proof of definedness; callers need not construct the stronger accessibility
certificate. The certificate-based `check_template_nested_exhaustive_block_correct`
remains available.
In Prop mode, source accessibility follows from existing kernel assumptions;
repeated-opening accessibility and general definedness remain to be proved.

The nested declaration/environment checker now uses this exhaustive engine.
ExhaustiveEvidence feeds its accepted constructor witnesses to the shared metadata
assembly. ExhaustiveOrdinary preserves successful ordinary constructor checking,
so the existing declaration/environment refinement and ordinary completeness
results continue to apply without a new termination premise. The ordinary direct
checker itself is unchanged.

ExhaustiveTests reuses the 24 positivity fixtures and all 14 actual PCUIC typing
constructors for native execution. Its Boolean API acceptance/rejection examples
carry kernel-checked termination certificates. The existing full-environment
regressions exercise the new engine through the public nested environment API.
Native success on these examples is distinct from universal termination.
