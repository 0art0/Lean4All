# Safe conversion

[`PCUICSafeConversion.v`](PCUICSafeConversion.v) compares two well-typed PCUIC
terms at a common assigned type, keeping their unannotated Template translations
as the public views. Its proof-producing success/error interface follows
[MetaRocq's safe conversion checker](https://github.com/MetaRocq/metarocq/blob/c8cd46054518193103c3bb33aa6e15c7f489e72c/safechecker/theories/PCUICSafeConversion.v).

## Entry points

### Direct environments

[`TemplateDirectKernelEnvironment.v`](TemplateDirectKernelEnvironment.v) provides
`check_template_kernel_environment`, the total checker for complete Template
environments. It checks constants and mutual inductive blocks, including
constructor formation, positivity, universe/elimination constraints and record
projections. It returns `None` for rejected input or `Some checked` with a
well-formed PCUIC environment whose erasure is exactly `checked`.
[`TemplateDirectKernelCompleteness.v`](TemplateDirectKernelCompleteness.v) proves
that erasures of well-formed environments are accepted unchanged.

The executable uses Template syntax throughout and has no fuel parameter.
The Prop certificate contains the existing normalization, injectivity and typed
guard soundness contracts; completeness additionally uses typed guard
completeness. Annotated terms and normalization witnesses occur only in proofs.
A concrete certified guard remains a separate theory parameter. Primitive
literals and arrays remain rejected by the current PCUIC typing specification.

[`TemplateDirectInductiveCheck.v`](TemplateDirectInductiveCheck.v) first checks
parameter and index telescopes in the completed prefix, then checks constructors
against signature-only pending arities. Positivity runs after constructor typing,
and its proof reflects the result into the completed prefix. The final assembly
preserves those signatures and attaches checked constructors, projections and
elimination permissions. The guard receives the actual staged environment.
`TemplateDirectInductiveCorrectness.v` proves all-input termination and kernel
soundness; `TemplateDirectInductiveCompleteness.v` proves exact acceptance of
typed declarations. Completeness retains comparison of inferred argument sorts
and transports universe/elimination checks across equivalent sorts.

After `make safechecker`, run `python3 tools/test-direct-environment.py` from the
repository root (use `--switch NAME` to select another opam switch). This extracts
the public API into a temporary directory and runs thirteen end-to-end checks:
empty environments/blocks, nullary/recursive/mutual inductives, negative fields,
records, universe bounds, malformed metadata, duplicate declarations and a
constant using a checked inductive. The standalone extraction compiles 259 OCaml
files. The broader staged extraction suite also passes 151 checks. The final
theorem audit adds no assumptions to the existing baseline.

### Direct Template typing

[`TemplateDirectCheck.v`](TemplateDirectCheck.v) implements structural checking
on raw Template syntax for variables, sorts, products, lambdas, let-bindings,
constants and nonempty application spines with a nonapplication head. Each
head exposure follows successful inference. Each argument or let-value
comparison follows inference and sorting of the expected type. The existing
split head exposure and conversion algorithms and their proofs are reused.

`template_direct_infer` returns `partial (option Ast.term)` and constructs only
Template types. `template_direct_infer_correct` proves definedness on arbitrary
raw input in a well-formed context and soundness of every successful result.
The binder proofs use the typing boundary to sort inferred body types inside
the proof, without an extra runtime query. `template_direct_constant_complete`
proves acceptance of declared constants at consistent universe instances.

`direct_instanceb` checks declared levels, instance length and the instantiated
constraints. It reuses the certified universe-graph decision independently of
annotation recovery. Its Boolean answer is equivalent to
`consistent_instance_ext`; there is no undecided universe-instance result.

[`TemplateDirectCheckCasts.v`](TemplateDirectCheckCasts.v) checks casts
throughout the supported syntax, including binder types, bodies, application
arguments, let-values and cast targets. Inference traverses the original
terms and checks every cast target and operand. When a checked subterm enters
an inferred type or local context, `direct_cast_view` removes its casts and
flattens applications exposed by that removal. It also eta expands unsaturated
inductive and constructor heads through their declared telescopes. The view
constructs only Template syntax and does not recover annotations.

[`TemplateDirectCheckHeads.v`](TemplateDirectCheckHeads.v) validates head lookup
and universe instances, then computes a Template eta view and its type.
Constructor results restore mutual-block references and instantiate indices;
local definitions are substituted while abstracting the inferred type.
Telescope self-instantiation provides the argument certificates in the proof,
without a runtime argument walk. Soundness uses the existing eta adaptations.
The head completeness lemmas prove acceptance of declared inductives and
constructors at consistent universe instances, including through
`template_direct_infer_casts`.

[`TemplateDirectCheckArguments.v`](TemplateDirectCheckArguments.v) checks argument lists by structural recursion on
the original declaration telescope, carrying substitutions for earlier arguments
and local definitions. `TemplateDirectCheckSpines.v` uses it for fully applied
inductive and constructor heads. These remain saturated nodes in the checked
view, preserving the syntax needed by recursive-block restrictions; partial heads
still use the eta view. The same dispatch applies to bare zero-argument heads:
local definitions in a telescope do not make its head unsaturated. These heads
retain their nodes rather than acquiring telescope let-bindings. Both workers
have arbitrary-input definedness and soundness proofs. `TemplateDirectCheckCaseContext.v` proves predicate-context
well-formedness and branch-result sorting from checked parameters and motives,
without recovering generated arguments.

[`TemplateDirectCheckCase.v`](TemplateDirectCheckCase.v) adds dependent case
inference. It checks explicit `pinvert` indices and parameters against the
inductive telescope, sorts the motive in the declaration-derived predicate
context, then checks the scrutinee and each branch against already sorted
expected types. `TemplateDirectCheckCaseShape.v` validates binder names and
relevances, elimination permissions, parameter counts, and finite/non-eta
restrictions. `direct_case_correct` proves arbitrary-input definedness and
soundness; `direct_case_branches_correct` handles dependent branches and local
definitions. The structural checker recurses into parameters, inversion indices,
the motive, scrutinee and branch bodies. All annotated witnesses stay in proofs.
Cases require `pinvert = Some indices`, as produced by `trans`; absent inversion
data is rejected.

[`TemplateDirectCheckProjection.v`](TemplateDirectCheckProjection.v) adds
primitive projections to the structural checker. It first infers the scrutinee,
then exposes its certified type, checks the record identity, parameter count
and projection declaration, and substitutes the scrutinee and parameters into
the field type. The exposed type's typing certificate supplies universe and
parameter correctness in the proof. No runtime argument recovery is needed.
`direct_projection_correct` proves soundness and definedness;
`direct_projection_result_complete` proves acceptance of declared fields at
the exposed record head. The view traverses the scrutinee, so dependent field
types use its checked view even when the original scrutinee contains casts.

[`TemplateDirectCheckRecursive.v`](TemplateDirectCheckRecursive.v) checks
fix/cofix declarations in two passes: all types are sorted and checked for
binder relevance before bodies are checked in the mutual recursive context.
Only then does it call a Template-only guard oracle covering the kernel's
syntactic block restrictions and termination/productivity conditions.
`direct_recursive_correct` proves soundness and definedness for arbitrary raw
blocks under the oracle's soundness specification. No annotated block is
constructed at runtime. `template_direct_infer_terms` is the structural checker
parameterized by this oracle; `infer_template_direct_guarded` exposes its total
option interface through `direct_guarded_certificate`. The older
`template_direct_infer_casts` interface uses an always-rejecting guard.

`template_direct_infer_terms_view_correct` proves that the checked view and
its inferred type are exact erasures of typed annotated terms. Thus all calls
to conversion and head exposure retain the existing certified interface.
`direct_cast_view_adaptation` then supplies subject soundness up to
`template_adaptation`. Soundness and definedness hold for arbitrary raw input
in a certified context, under the same three theory assumptions.

`infer_template_direct` and `infer_template_direct_with_casts` expose plain
`option Ast.term` interfaces under squashed well-formedness, translation,
context and theory certificates. The theory assumptions remain
`DeepNormalizationIn`, `Property1` and `DeclarativeComparisonInjectivity`.
Their computational parameters are Template declarations/context/term,
declared universe levels, universe constraints and a Boolean sort validator.
The validator's correctness is a proposition. Annotated witnesses occur only
in squashed proofs and disappear from the extracted entry points.

[`TemplateDirectCheckAcceptance.v`](TemplateDirectCheckAcceptance.v) proves
acceptance of checks, sort exposure and telescope arguments when their inference
callbacks accept typed inputs, including saturated inductive and constructor
applications. `direct_erasure_typing` obtains erasure faithfulness from certified
split self-comparison without recovery or guard invariance. These are local
acceptance lemmas with explicit callback hypotheses.

[`TemplateDirectCheckCompleteness.v`](TemplateDirectCheckCompleteness.v) now
proves global completeness by induction over every active PCUIC typing rule.
`template_direct_infer_terms_complete` simultaneously proves that the checked
view preserves a typed erasure exactly and that inference accepts it.
`template_direct_infer_terms_complete_conversion` identifies the inferred type
as the erasure of a type assigned to the original subject, convertible to its
source type. `infer_template_direct_guarded_complete` exports this result for
the total, fuel-free public API, for any soundness certificate supplied to it.
`TemplateDirectCheckAcceptanceHelpers.v` proves binder, application, projection
and recursive-block acceptance; `TemplateDirectCheckCaseAcceptance.v` handles
case metadata, convertible motive sorts and dependent branches.

Completeness requires `direct_recursive_guard_complete` alongside the existing
sound guard contract: a sound oracle may reject every block. This new contract
only asks the oracle to accept typed recursive blocks satisfying the kernel's
guard and syntactic restrictions. It is an explicit parameter, not an axiom or
an automatically supplied accepting guard. The three theory assumptions remain
unchanged. No annotation recovery is used by the direct algorithm.

The guarded checker has branches for every active PCUIC term-typing rule.
`None` also covers noncanonical applications and missing case inversion data.
[`TemplateDirectDeclarationCheck.v`](TemplateDirectDeclarationCheck.v) checks
local declarations, dependent contexts and constants directly. Declared types
are sorted before bodies are compared, and contexts are checked tail first.
Arbitrary-input definedness, successful-check soundness and typed-erasure
completeness are proved. The total entry points are
`check_template_direct_declaration` and `check_template_direct_context`.

[`TemplateDirectEnvCheck.v`](TemplateDirectEnvCheck.v) adds a tail-first Template
prefix walk and the total `check_template_direct_environment` API. It checks
name freshness and decides universe metadata constraints before checking each
declaration. Runtime prefixes and results contain only Template data; annotated
well-formed prefixes occur only in squashed proof witnesses. Soundness includes
readback up to the permitted adaptations. On typed erasures, completeness
returns the original Template environment exactly. Recursive blocks are
checked by the Template guard the checker is given, a parameter
(`TemplateGuardChecker`) of [`TemplateGuardChecking.v`](TemplateGuardChecking.v)
like `checker_flags`. Its coincidence with the PCUIC guard along the
translation is the class `TemplateGuardCoincides`; soundness and completeness
follow from it. The certificate carries it, with `GuardCheckerCorrect`, next
to the flags it depends on; completeness takes it as a class argument. Constant-only completeness
needs no inductive-acceptance assumption and can use `direct_reject_inductive`.
This generic interface retains explicit inductive-worker contracts. The concrete
`check_template_kernel_environment` entry point above instantiates the walk with
staged inductive checking and proves kernel soundness and exact completeness
directly.

[`TemplateStagedEnvironment.v`](TemplateStagedEnvironment.v) represents the
constructor-checking stage explicitly: completed Template declarations coexist
with pending inductive signatures. Pending signatures contain parameter and
index telescopes, sorts, declared types, relevance and universe metadata; their
type has no elimination permission, constructors or projections. Signature
lookup serves inductive heads, while completed lookup serves elimination and
constructor/projection access. A pending name shadows any older declaration;
denied access cannot fall through to that declaration. `stage_arities_translation`
relates this representation directly to PCUIC's `arities_env`, including its
`ind_kelim = None` bodies, without requiring ordinary completed translation.

[`TemplateStagedHeads.v`](TemplateStagedHeads.v) implements total, structural
inference for constant, inductive and constructor heads in that environment.
`infer_staged_global_head_sound` provides squashed typing/readback witnesses;
`infer_arities_global_head_sound` specializes it to the provisional arity stage.
The individual head workers have completeness theorems, and completed inductive
and constructor heads compute the same results as the original head checker.
Inductive heads retain their names and universe instances. Annotated terms and
environments occur only in proofs, and no annotation recovery or fuel is used.
[`TemplateStagedEnvironmentTests.v`](TemplateStagedEnvironmentTests.v) has 23
regressions for pending and completed access, shadowing, mutual blocks, dependent
telescopes, universe substitution and constraint rejection.

[`TemplateStagedConversion.v`](TemplateStagedConversion.v) adapts the split
conversion worker: inductive type reading uses signatures, and other steps use
a completed-only view that preserves pending-name shadowing. Executions on
completed environments are proved equivalent to the original worker. Source
constant and inductive readers are proved against the staged translation;
elimination lookup exposes exactly the corresponding source permission.
[`TemplateStagedConversionTests.v`](TemplateStagedConversionTests.v) adds ten
regressions for pending-head reading, recursive application reading, beta
conversion, distinct pending values and unavailable constructor/elimination/
projection operations. The observation bound belongs only to graph test proofs.

The shared `template_split_backend` interface retains every comparison and
local step except bare inductive inference. Existing completed-environment
entry points specialize generic graph combinators. The source interface in
[`TemplateConversionEnvironmentModel.v`](TemplateConversionEnvironmentModel.v)
separates constants, constructor evidence, elimination permission, and the
nonrecord test from the independent inductive reader contract. Both completed
and staged declarations satisfy it. Missing completed metadata disables record
eta. [`TemplateConversionBackend.v`](TemplateConversionBackend.v) supplies a
local evaluator model and constructor reading over these interfaces.

The staged worker now implements `template_local_model`. Application reading,
spine extension and telescope traversal use the same generic proofs as the
original evaluator; bare inductive reading is the model-specific operation.
[`TemplateStagedReaders.v`](TemplateStagedReaders.v) proves total reading of
fully applied inductives (including pending ones) and completed constructors on
typed erasures. The resulting type has a squashed source typing witness, and
any successful execution returns that same erased type. These proofs traverse
parameter/index telescopes, including intervening and trailing lets, without
an eventual-completeness bound. Constant delta reduction also transfers to the
staged model through completed lookup.
[`TemplateStagedReaderTests.v`](TemplateStagedReaderTests.v) checks generic
application-proof reuse, telescope definitions, partial applications, excess
arguments and unavailable pending constructors.

[`TemplateStagedReduction.v`](TemplateStagedReduction.v) transfers primitive
contractions, typed case congruence, constructor iota, singleton elimination
and certified weak-head endpoints to staged declarations. A typed case supplies
elimination permission, and a declared constructor supplies completed metadata;
being a declared inductive alone does not justify completed lookup.
[`TemplateStagedHeadProgress.v`](TemplateStagedHeadProgress.v) reuses the existing
termination order and generic application/projection/fixpoint proofs to establish
head progress from strictly smaller head and comparison tasks. Its concrete
`staged_split_head_body_terminates` corollary applies to the staged evaluator.
This supplies the head component used by the joint induction below.
[`TemplateStagedReductionTests.v`](TemplateStagedReductionTests.v) adds five
executions covering completed constructor cases, reducing scrutinees, neutral
cases and rejection of elimination through a shadowed pending block.

[`TemplateStagedPrincipalReaders.v`](TemplateStagedPrincipalReaders.v) implements
`template_reader_model` for the staged evaluator. Constants, applications, cases,
projections and fixpoint heads reuse the existing principal-source induction.
Cases obtain completed metadata from their typing permission; projections obtain
it from their declared constructor. Certified neutral and spine readers retain
the same strictly smaller head tasks. `staged_principal_simulation_induction`
discharges the reader part of joint progress from its core comparison/evaluation
cases. The joint induction below discharges these premises. Six tests in
[`TemplateStagedPrincipalReaderTests.v`](TemplateStagedPrincipalReaderTests.v)
cover case result types, dependent projections, type exposure and shadowing.

[`TemplateDirectArityCheck.v`](TemplateDirectArityCheck.v) checks the provisional
arity phase directly. It validates freshness, universe declarations, the
parameter count, parameter/index contexts, sorts, relevance and stored arity
shapes, then returns only a `template_mutual_signature`. It accepts mutual lists
and preserves telescope lets. Successful checks produce a well-formed PCUIC
`arities_env` and a staged translation under squash. Arbitrary-input totality and
typed-erasure completeness are proved; `check_template_direct_arities` is the
fuel-free total entry point. Its certificate contains only proof obligations
for the checked prefix and existing theory/guard assumptions. Annotated arities
are never built at runtime.
[`TemplateDirectArityTests.v`](TemplateDirectArityTests.v) adds 17 regressions for
mutual bodies, dependent indices, parameter/index lets, checked cast adaptation,
and rejection of malformed metadata, scopes, casts and duplicate names.

[`TemplateStagedTotality.v`](TemplateStagedTotality.v) instantiates the shared
neutral, type and value comparison proofs and their joint termination induction
with staged source capabilities. It proves typed head exposure, full structural
reader and sort-reader totality, and conversion with independently inferred types.
`isconv_template_staged_iff` and `infer_template_conversion_staged_iff` characterize
accepted answers by source conversion. These results require the existing three
theory assumptions and a well-formed staged source environment; they have no
residual smaller-task premise. Annotated witnesses remain in the proofs.
[`TemplateStagedTotalityTests.v`](TemplateStagedTotalityTests.v) exercises the
inferred comparison pipeline on pending types, completed cases and projections,
and forbidden operations through pending declarations.

[`TemplateDirectConversionModel.v`](TemplateDirectConversionModel.v) separates
typed conversion/exposure from signature and completed-declaration access. The
structural checker, its rule proofs, acceptance/completeness proofs and
context/declaration checks now use these contracts. Ordinary entry points
instantiate the completed implementations. [`TemplateStagedDirectCheck.v`](TemplateStagedDirectCheck.v)
instantiates them with staged signatures and conversion, providing all-input
totality, arbitrary-input soundness up to adaptation, and typed-erasure
completeness with explicit inferred-type conversion. Its public total function
returns only a Template type option; its certificate and annotated witnesses
erase. [`TemplateStagedDirectCheckTests.v`](TemplateStagedDirectCheckTests.v)
covers pending type arguments, products, lambdas, applications and casts, and
preservation or rejection of constructor/case/projection operations according
to completed metadata.

[`TemplateDirectConstructorCheck.v`](TemplateDirectConstructorCheck.v) checks
named constructor argument contexts, arity counts, dependent indices and stored
canonical types directly. It preserves lets and checks casts before adapting
them. Its soundness proof constructs the annotated canonical constructor only
under squash, using the checked fields to establish constructor formation.
[`TemplateStagedConstructorCheck.v`](TemplateStagedConstructorCheck.v) provides
a total public function against a certified staged signature, with soundness
and typed-input completeness. Its runtime inputs and result contain only
Template syntax and universe data. The 15 regressions in
[`TemplateDirectConstructorTests.v`](TemplateDirectConstructorTests.v) cover
formation, dependent indices, lets, casts and malformed input rejection.

[`TemplateDirectBlockConstructors.v`](TemplateDirectBlockConstructors.v) names
recursive block variables before checking and abstracts the checked fields back
into Template block syntax afterward. Its source readback and typing witnesses
remain under squash. Structural constructor-list traversal has soundness,
all-input totality and typed-erasure completeness, including mutual references.
[`TemplateStagedBlockConstructors.v`](TemplateStagedBlockConstructors.v) exposes
the total list checker. The 12 tests in
[`TemplateDirectBlockConstructorTests.v`](TemplateDirectBlockConstructorTests.v)
cover recursive/mutual references, binder offsets, lets, casts, empty lists,
later-constructor rejection and unbound references. The extracted public API
passes the same checks. The complete environment entry point above includes
block-wide positivity and final declaration assembly.

`TemplateDirectInductiveSorts.v` checks universe bounds and elimination
permissions directly from Template constructor fields and the argument sorts
recorded by checking. Let declarations do not contribute to those bounds;
inconsistent metadata lengths are rejected. Indexed SProp elimination uses a
raw field/index coverage test. The encoded-block wrapper names constructor
fields before testing coverage. Correspondence theorems establish exactly
PCUIC's `check_ind_sorts`, including Prop elimination restrictions and Type
universe inequalities. Its 21 regressions also cover malformed metadata.

`TemplateDirectProjectionFields.v` checks projection metadata against checked
constructor fields. It smashes parameter and argument lets, substitutes earlier
projections into dependent field types, and validates names, relevance, counts,
record shape and elimination permission. Soundness supplies PCUIC's projection
obligation and exact Template erasure, with annotated projections built only in
proofs. Completeness covers source projection metadata. Its encoded-block
wrapper reuses constructor erasure evidence; 20 regressions cover dependent
fields, lets, malformed metadata and rejected unchecked casts.


`TemplateDirectPositivity.v` implements a Template-only positivity worker with
an unbounded partial fixed point. Its structural one-step reducer deliberately
excludes local delta and irrelevant iota. `TemplateDirectPositivityReduction.v`
proves that every typed source positivity step is simulated exactly after
erasure. `PCUICPositivityTypedReduction.v` embeds those steps into certified
normalization and proves strict rank decreases for reduction and product
children. `PCUICPositivityStaged.v` reflects typed reductions and positivity
from a pending-arities environment into its completed prefix, retaining typing
in the staged environment. `TemplateDirectPositivityReflection.v` proves the
reverse reduction theorem for typed inputs. `TemplateDirectPositivityTotal.v`
uses those ranks to prove termination and exposes a total boolean API whose
source witnesses and normalization certificates are confined to Prop.
`TemplateDirectPositivityCorrectness.v` and `TemplateDirectPositivityCompleteness.v`
prove acceptance soundness and completeness against the kernel positivity rules;
`TemplateDirectPositivityAPI.v` packages both specifications and staged-prefix
soundness. `TemplateDirectBlockPositivity.v` checks encoded constructor lists,
reflects their positivity to the prefix, and combines constructor evidence with
positivity to discharge the kernel's `on_constructor` obligation.
Nineteen Rocq regressions cover transparent aliases, negative occurrences,
declared fix relevance, arities, local lets and the public total API. Extraction
passes 140 smoke checks across 309 OCaml files, including eleven total-positivity
checks; the theorem audit introduces no additional assumptions.

The complete environment checker above connects these checks to the final
inductive assembly and environment traversal. The legacy recovery pipeline
remains available as a separate API.

[`TemplateDirectDeclarationTests.v`](TemplateDirectDeclarationTests.v) contains
19 regressions covering declaration sorting, relevance and body rejection,
dependent context order, local definitions, undeclared and inconsistent
universes, prefix references, duplicate names and checked cast adaptation.
[`TemplateDirectCheckCaseTests.v`](TemplateDirectCheckCaseTests.v) exercises
boolean and indexed cases, a motive dependent on an index, checked casts, and
rejection of bad indices, unsorted motives, missing/excess/malformed branches,
invalid predicate contexts, mismatched scrutinees, relevance and eta records.
There are 117 direct-checker regressions; the full safechecker build and separate
OCaml extraction of all three public inference interfaces pass.

Regressions in [`TemplateDirectCheckTests.v`](TemplateDirectCheckTests.v)
exercise the public total interfaces, binders, dependent substitution and
nested checked casts, including invalid casts whose erasure would be typable.
[`TemplateDirectCheckUniverseTests.v`](TemplateDirectCheckUniverseTests.v)
covers constant lookup, universe substitution and instance rejection.
[`TemplateDirectCheckHeadTests.v`](TemplateDirectCheckHeadTests.v) exercises
head telescopes with local definitions, indexed constructor results,
dependent applications and substitution of higher-order heads, checked
casts and binder types, as well as rejected lookups, universe
instances and ill-typed applications.
[`TemplateDirectCheckProjectionTests.v`](TemplateDirectCheckProjectionTests.v)
covers parameter substitution, dependent fields, casted scrutinees, reduction
of inferred record types and projections under binders. It also checks rejection
of invalid scrutinees, record identities, parameter counts and metadata.

[`TemplateDirectCheckRecursiveTests.v`](TemplateDirectCheckRecursiveTests.v)
covers mutual-context typing, fix/cofix oracle dispatch, selection bounds,
empty blocks, and malformed declarations/bodies. Its successful examples use
an explicitly uncertified test oracle to exercise the pipeline; rejection of
malformed blocks is tested independently of the oracle.

### Conversion

The entry point is `isconv_term_view` from
[`PCUICSafeConversionComplete.v`](PCUICSafeConversionComplete.v). It uses iterated
weak-head reduction and congruence, with termination proved from logical deep
normalization. The following interfaces also support explicit computational
normalization witnesses:

- `isconv_normalized` compares supplied computational normalization witnesses.
- `isconv_template` takes two Template terms with checked PCUIC annotation sources
  and a constructive normalization procedure.
- `isconv_term` translates two typed PCUIC terms and calls `isconv_template`.
- `conversion_answer` returns the boolean verdict.

Success contains `cumulSpec0 typing Σ Γ Conv t u A` evidence. Failure contains a
refutation of that conversion, both translated terms, and both comparison forms.
`isconv_term_iff` and `isconv_template_iff` prove the equivalence between acceptance
and conversion. `isconv_term_answer_independent` proves independence from the
normalization procedure and the typing certificates for the same source terms. The input typing certificates are supplied by the caller;
this module does not infer or check their types.

The normalizer must return `normalization_result`: term and type normal forms,
with a `PCUICDeepNormal.normal_derivation` certificate. This computational
inductive relation has no typing premises. The comparator retains relevance,
proposition types, eta information, and universe comparison under the environment
constraints. Comparing raw Template syntax would lose information needed by this
specification.

## Direct Template comparison

The direct checker lives in three algorithm files,
[`TemplateConversion.v`](TemplateConversion.v) (shared operations),
[`TemplateConversionPartial.v`](TemplateConversionPartial.v) (the one-context local step)
and [`TemplateConversionTwoContexts.v`](TemplateConversionTwoContexts.v) (the
public two-context checker), and 16 group files holding its proofs and tests.
Each group file is a sequence of modules, one per former file, with the
former file's name and contents; the entries below name a module and the group
file that holds it. The groups were produced from the import graph by
[`tools/consolidate_template_conversion.py`](../../tools/consolidate_template_conversion.py),
which can be re-run on a branch that still has the separate files.

The direct checker entry point is now `isconv_template_split` from
[`TemplateConversionTwoContexts.v`](TemplateConversionTwoContexts.v):

```coq
isconv_template_split declarations universes
  context common_type common_sort left right
```

It uses the `rocq-partial` fixed point, with no fuel argument, annotation
reconstruction, or executable deep normalizer. Each recursive comparison carries
two contexts and two assigned types. After the early shortcuts, function eta
exposes both operands in their original contexts before entering the binders.
Products and function eta extend each side with its own domain; cases reconstruct
separate motive and branch contexts; fixpoints and cofixpoints retain separate
recursive contexts and declared body
types. Record and argument telescopes substitute each side's own preceding values,
including local definitions. Singleton guards make diagonal comparisons in the
local context where the guard arose.

`infer_template_conversion_split` infers both inputs' bare types and sorts,
checks type agreement, then compares their values. Both entry points expect
well-typed inputs; they do not replace the type checker. Results are partial
`option bool` values: missing metadata or an undecided universe query yields
`None`, while convergence is expressed by the partial fixed point's domain.

[`TemplateConversionTwoContextsGraph (in TemplateConversionOrigins.v)`](TemplateConversionOrigins.v)
proves compositional execution rules and the inferred-entry-point trace.
[`TemplateConversionPrincipalReaderOrder (in TemplateConversionPrincipalReaders.v)`](TemplateConversionPrincipalReaders.v)
factors the certificate descent through a local execution model shared by the
original partial checker and the new checker.
[`TemplateConversionTwoContextsReader (in TemplateConversionSplitNeutrals.v)`](TemplateConversionSplitNeutrals.v)
constructs that model for the new checker and proves certified neutral and spine
reading: every weak-head query is strictly smaller in the retained forest.
[`TemplateConversionLocalModel (in TemplateConversionVerdicts.v)`](TemplateConversionVerdicts.v) describes
finite local executions and partial results, without assuming termination.
[`TemplateConversionTwoContextsLocalModel (in TemplateConversionSplitTypes.v)`](TemplateConversionSplitTypes.v)
instantiates it for the new checker. The original checker retains its concrete
interface to the same operational lemmas.
[`TemplateConversionTwoContextsJoint (in TemplateConversionSplitTotality.v)`](TemplateConversionSplitTotality.v)
discharges weak-head evaluation, inference, spine application, type comparison,
and SProp value comparison in the shared well-founded induction. Type comparison
handles canonical and neutral heads and reduction to those heads. The same
dispatch covers value requests whose two assigned types are sorts.
Every retained neutral shape is covered: variables, constants, projections,
case congruence, ordinary application spines, and bare and applied fixpoints. Value
comparison also handles exposed functions, record eta, nonrecord constructors, and bare and
applied cofixpoints at positive types. Head and metadata mismatches reject before
reading arguments; this includes mixed opaque values such as cofixpoints versus
neutrals. Successful structural shortcuts are sound in every comparison mode.
Recognized neutral values at positive types descend using strictly smaller
retained certificates. Head evaluation includes reducing and blocked singleton
guards, iota, projections and recursive arguments.

Assigned types reduce through their original retained traces. Subject reduction
at types without function or record eta descends to strictly smaller endpoint
forests, including when the endpoints take an early shortcut.

Function and record eta also reduce both subjects before comparing their
bodies or projections. Their recursive forests are strictly smaller than the
retained endpoint forest, which is bounded by the original one.

[`TemplateConversionTwoContextsValueCoverage (in TemplateConversionSplitTotality.v)`](TemplateConversionSplitTotality.v)
proves exhaustiveness of the exposed value classifiers. At residual positive
types, logical normalization classifies each subject as a constructor, a
cofixpoint spine, or a neutral. All pairs reach an existing comparison or
mismatch classifier. This closes the shared induction with no external
comparison-step premise.

[`TemplateConversionTwoContextsTotal (in TemplateConversionSplitTotality.v)`](TemplateConversionSplitTotality.v)
provides the public results for `isconv_template_split` on erased, well-typed
PCUIC sources:

- `isconv_template_split_total`: convergence to `Some answer`, with acceptance
  equivalent to `cumulSpec0 typing Σ Γ Conv t u A`.
- `isconv_template_split_defined`: a domain witness for the partial fixed point.
- `isconv_template_split_certified_agreement`: convergence to exactly the
  boolean returned by `isconv_term_view`.
- `isconv_template_split_iff`: returning `Some true` is equivalent to declarative
  conversion.

The hypotheses are a well-formed source environment, successful environment
translation, `Property1`, logical `DeepNormalizationIn`, and
`DeclarativeComparisonInjectivity`. There is no additional comparison-progress
or termination hypothesis. Normalization certificates supply proof-only
accessibility; the algorithm computes directly on Template syntax.
`template_split_value_total` also covers independently typed operands in
convertible contexts.

[`TemplateConversionTwoContextsReaderTotal (in TemplateConversionSplitTotality.v)`](TemplateConversionSplitTotality.v)
proves `template_split_reader_total` and `template_split_sort_total` for all
well-typed source terms. Inference follows source-size induction, using the
completed joint theorem to expose inferred types. Each result includes both
its execution graph and a typing derivation. Saturated inductive and constructor
heads consume their declared telescopes, including local definitions. The
`template_split_reader_defined` and `template_split_sort_defined` corollaries
provide domain witnesses for evaluating the readers.

[`TemplateConversionTwoContextsInferredTotal (in TemplateConversionSplitTotality.v)`](TemplateConversionSplitTotality.v)
proves the inferred entry point correct and complete:

- `infer_template_conversion_split_independent_total` proves termination and
  equivalence with `cumulSpec0` for independently typed inputs, including rejection
  of incompatible inferred types.
- `infer_template_conversion_split_total` specializes this to inputs at a common
  assigned type.
- `infer_template_conversion_split_certified_agreement` proves the same verdict
  as the certified checker for inputs at that common type.
- `infer_template_conversion_split_defined` and `infer_template_conversion_split_iff`
  provide definedness and the acceptance equivalence, also for independently
  typed inputs.

These theorems use the same environment, normalization, and injectivity
hypotheses as the assigned-type interface. No annotation recovery or additional
reader-completeness hypothesis is required. The runtime algorithm is unchanged.

[`TemplateConversionTwoContextsTotalTests (in TemplateConversionSplitTests.v)`](TemplateConversionSplitTests.v)
uses the public domain theorem to evaluate established beta conversions, reject
distinct variables, and compare dependent applications through an inferred type
containing a let. Their input typings are constructed. The computed values use
the termination theorem's opaque witness.
[`TemplateConversionTwoContextsInferredTests (in TemplateConversionSplitTests.v)`](TemplateConversionSplitTests.v)
exercises the inferred interface through its public termination witness: beta
reduction, distinct variables, dependent application, function eta, and rejection
of incompatible input types. These tests also construct their source typings.

[`TemplateConversionTwoContextsCases (in TemplateConversionSplitValues.v)`](TemplateConversionSplitValues.v)
composes parameter, scrutinee, predicate-return and branch comparisons under the
two original contexts.
[`TemplateConversionTwoContextsNeutralCoverage (in TemplateConversionSplitValues.v)`](TemplateConversionSplitValues.v)
proves the neutral dispatch exhaustive, including mixed ordinary/fixpoint heads.
[`TemplateConversionTwoContextsValueTypeReduction (in TemplateConversionSplitValues.v)`](TemplateConversionSplitValues.v)
proves assigned-type reduction.
[`TemplateConversionTwoContextsValueEndpoints (in TemplateConversionSplitTypes.v)`](TemplateConversionSplitTypes.v)
retains each subject's assigned type and residual certificate after weak-head
normalization; a nontrivial reduction strictly decreases its certificate size.
[`TemplateConversionTwoContextsValueReduction (in TemplateConversionSplitValues.v)`](TemplateConversionSplitValues.v)
uses these endpoints to prove subject reduction at types without eta.
[`TemplateConversionTwoContextsFunctionReduction (in TemplateConversionSplitValues.v)`](TemplateConversionSplitValues.v)
uses the same endpoint certificates for function eta. Its classifier reads only
product metadata; the subjects need not already be weak-head normal.
The record classifier likewise reads only type metadata. The record field walk
in [`TemplateConversionTwoContextsRecords (in TemplateConversionSplitTypes.v)`](TemplateConversionSplitTypes.v)
is applied to projections of the retained endpoints.

[`TemplateConversionTwoContextsProgress (in TemplateConversionSplitNeutrals.v)`](TemplateConversionSplitNeutrals.v)
proves sort-comparison agreement, product agreement from strictly smaller
original domain and codomain certificates, rejection of sort/product mismatches,
and the connection from singleton guards to their retained normal forms.
Product agreement includes the early syntactic shortcut: its domain and codomain
checks are justified by the smaller comparison results in the same induction.
The product selector accepts both type and value certificates with retained
reduction prefixes. These steps use no context
reserves or normalization after context conversion. The shared induction assembles
these steps into the totality and correctness theorems above.

[`TemplateConversionTwoContextsRelevance (in TemplateConversionSplitNeutrals.v)`](TemplateConversionSplitNeutrals.v)
proves that replacing either supplied sort by one with the same proof relevance
preserves finite executions. It uses accessibility of the actual partial call
relation, without a fuel bound.
[`TemplateConversionTwoContextsFunctions (in TemplateConversionSplitNeutrals.v)`](TemplateConversionSplitNeutrals.v)
proves function descent at exposed heads using retained weak-head queries and the
two original eta-body certificates. It needs no executable reduction prefixes
under newly extended binders.
[`TemplateConversionTwoContextsNeutral (in TemplateConversionSplitNeutrals.v)`](TemplateConversionSplitNeutrals.v)
proves neutral projection descent with independently retained source contexts.
`partial_neutral_between` represents these calls in the shared certificate order;
the original diagonal neutral obligations are retained.
[`TemplateConversionTwoContextsSpines (in TemplateConversionSplitNeutrals.v)`](TemplateConversionSplitNeutrals.v)
selects each exposed product, argument certificate and remaining dependent spine
from the source spine certificate. It proves execution of the argument walk from
strictly smaller head and value queries, substituting each side's own argument
into its own codomain. This applies to recursive head spines as well.
[`TemplateConversionTwoContextsBlocks (in TemplateConversionSplitNeutrals.v)`](TemplateConversionSplitNeutrals.v)
proves the fix/cofix block step from smaller declaration and body certificates,
including rejection of unequal metadata or lengths. The body pass keeps both
full recursive contexts and receives the successful declaration-pass trace.
[`TemplateConversionTwoContextsTelescopes (in TemplateConversionSplitNeutrals.v)`](TemplateConversionSplitNeutrals.v)
proves the dependent argument walk, including local definitions and independent
accumulated substitutions. Reindexing a retained certificate by a telescope
equality preserves its size. Binder relevance follows from telescope typing.
[`TemplateConversionTwoContextsTelescopeArguments (in TemplateConversionSplitTypes.v)`](TemplateConversionSplitTypes.v)
transfers execution from the product-type argument walk to a declared telescope
with the same binder metadata and declaration shapes. It accounts for local
definitions on both sides without requiring a new comparison proof.
[`TemplateConversionTwoContextsRecords (in TemplateConversionSplitTypes.v)`](TemplateConversionSplitTypes.v)
uses that bridge to prove record-eta agreement at exposed types and terms. Each
side keeps its own parameters and projections, selected from its retained record
certificate. Declarative eta relates the accepted field walk to the original
values; this includes records with no fields.
[`TemplateConversionTwoContextsDeclaredArguments (in TemplateConversionSplitNeutrals.v)`](TemplateConversionSplitNeutrals.v)
connects declaration telescopes to the existing inferred-product argument walk.
Each retained argument certificate exposes the next product after reducing
leading local definitions, with a strict bound on the argument and tail
certificates. The two sides may have different local definitions. Bare-head
inference and the declaration arity equations then give local progress for
saturated inductive and constructor comparisons, including shortcuts, unequal
argument lengths, and head rejection. This proof uses the current executable
checker unchanged.
These are local progress lemmas with smaller-comparison premises; they do not
close the global comparison induction.
[`TemplateConversionTwoContextsArgumentAgreement (in TemplateConversionSplitNeutrals.v)`](TemplateConversionSplitNeutrals.v)
packages retained argument certificates as smaller requests in the shared
order. An accepted argument extends the conversion relation between the
accumulated substitutions. Its whole declaration argument walk terminates from
the shared value-agreement hypothesis and proves that its answer is true exactly
when the arguments are declaratively convertible, while preserving both operands'
own contexts and types. It also justifies shortcuts from the smaller comparisons.
[`TemplateConversionTwoContextsGlobalHeads (in TemplateConversionSplitNeutrals.v)`](TemplateConversionSplitNeutrals.v)
combines bare-head metadata comparison with the dependent argument walk, including
shortcuts and rejection.
[`TemplateConversionTwoContextsGlobalAgreement (in TemplateConversionSplitTypes.v)`](TemplateConversionSplitTypes.v)
instantiates this result for saturated inductive and constructor nodes.
[`TemplateConversionTwoContextsInductiveTypes (in TemplateConversionSplitTypes.v)`](TemplateConversionSplitTypes.v)
connects inductive node agreement to declarative conversion at a sort, selecting
strictly smaller argument certificates from either retained type or value
certificates. The joint induction discharges this type-comparison branch directly.
It also proves rejection of inductive-versus-sort/product comparisons using
`Property1`.
[`TemplateConversionTwoContextsConstructors (in TemplateConversionSplitTypes.v)`](TemplateConversionSplitTypes.v)
connects constructor argument agreement to whole-value conversion at exposed
nonrecord inductive types. It derives universe agreement from the typings and
handles both equal and unequal constructor indices.
[`TemplateConversionTwoContextsTypeValues (in TemplateConversionSplitTypes.v)`](TemplateConversionSplitTypes.v)
reuses these type comparisons for value requests at sorts. The assigned sorts
can differ on the two sides; the proof preserves their original certificate
forest and uses only strictly smaller recursive requests.
[`TemplateConversionTwoContextsOrdinarySpines (in TemplateConversionSplitValues.v)`](TemplateConversionSplitValues.v)
handles arbitrary ordinary application spines, including unequal argument counts.
It selects each inferred-product reduction and argument normalization from the
original nested application certificates. Accepted prefixes justify comparison
of the next dependent arguments in their own contexts. Bounds are checked per
selected component; flattening does not duplicate the retained certificate budget.
[`TemplateConversionTwoContextsMixedTypes (in TemplateConversionSplitTypes.v)`](TemplateConversionSplitTypes.v)
proves rejection of a canonical type head against a neutral head and proves that
canonical, neutral, and mixed pairs exhaust well-typed weak-head type forms.
[`TemplateConversionTwoContextsTypeReduction (in TemplateConversionSplitTypes.v)`](TemplateConversionSplitTypes.v)
composes head reduction with the exposed type worker, including endpoints accepted
by an early shortcut. It retains both original certificates: reducing to an
endpoint never increases their size, and changing either source strictly decreases
the shared forest. Conversion is preserved in each operand's own context. This
closes the type-reduction branch without a new normalization call or runtime bound.
[`TemplateConversionTwoContextsNeutralAgreement (in TemplateConversionSplitNeutrals.v)`](TemplateConversionSplitNeutrals.v)
gives the neutral result contract used by the joint induction: in convertible
source contexts, acceptance implies conversion and rejection excludes declarative
head agreement. Variables, constants, and projections satisfy this contract,
including shortcuts, universe-instance comparison, and mismatched heads.
Projection descent retains the two scrutinees' original certificates.
[`TemplateConversionTwoContextsNeutralValues (in TemplateConversionSplitTypes.v)`](TemplateConversionSplitTypes.v)
connects neutral agreement to value comparison at positive types: sorts, nonrecord
inductives, and neutral types. It extracts the two neutral certificates and all
four weak-head queries from the original value certificates. Acceptance gives
conversion; rejection uses declarative neutral injectivity. The joint induction
uses the annotated checker's head classifier only to obtain logical evidence
about a request; the executable Template checker still runs independently.
Exhaustiveness of these classifiers is proved in `TemplateConversionTwoContextsValueCoverage (in TemplateConversionSplitTotality.v)`.

[`TemplateConversionErasureCoherence (in TemplateConversionVerdicts.v)`](TemplateConversionVerdicts.v)
proves conversion of well-typed sources with identical erasures by structural
congruence. It requires no annotation-recovery or guard-compatibility hypothesis.
[`TemplateConversionShortcutSoundness (in TemplateConversionSplitNeutrals.v)`](TemplateConversionSplitNeutrals.v),
[`TemplateConversionShortcutStructure (in TemplateConversionSplitNeutrals.v)`](TemplateConversionSplitNeutrals.v),
and [`TemplateConversionPartialSoundness (in TemplateConversionSplitNeutrals.v)`](TemplateConversionSplitNeutrals.v)
extend this to the executable structural shortcut, including its surface
reductions. [`TemplateConversionTwoContextsShortcuts (in TemplateConversionSplitTypes.v)`](TemplateConversionSplitTypes.v)
uses that result in value, type, and neutral requests.

[`TemplateConversionTwoContextsBlockAgreement (in TemplateConversionSplitTypes.v)`](TemplateConversionSplitTypes.v)
proves recursive-block agreement in both directions. Successful declaration
comparisons establish compatibility of the two full recursive contexts before
body comparisons begin. Each type and body request uses its original certificate
and is strictly smaller in the shared forest.
[`TemplateConversionTwoContextsRecursiveAgreement (in TemplateConversionSplitValues.v)`](TemplateConversionSplitValues.v)
lifts this result to recursive heads.
[`TemplateConversionTwoContextsFixAgreement (in TemplateConversionSplitValues.v)`](TemplateConversionSplitValues.v)
and [`TemplateConversionTwoContextsRecursiveSpines (in TemplateConversionSplitValues.v)`](TemplateConversionSplitValues.v)
connect bare and applied fixpoint requests to those blocks and dependent spines.
[`TemplateConversionTwoContextsCofixAgreement (in TemplateConversionSplitValues.v)`](TemplateConversionSplitValues.v)
and [`TemplateConversionTwoContextsCofixSpines (in TemplateConversionSplitValues.v)`](TemplateConversionSplitValues.v)
provide the corresponding positive-value results for cofixpoints. The spine
selectors retain the selected declaration and its exact incoming type, so bare
head inference agrees with the retained spine without constructing annotations.

[`TemplateConversionTwoContextsNeutralMismatch (in TemplateConversionSplitNeutrals.v)`](TemplateConversionSplitNeutrals.v)
and [`TemplateConversionTwoContextsAppliedMismatch (in TemplateConversionSplitNeutrals.v)`](TemplateConversionSplitNeutrals.v)
prove early rejection for incompatible neutral shapes and metadata, including
flattened applications. [`TemplateConversionTwoContextsOpaqueValues (in TemplateConversionSplitValues.v)`](TemplateConversionSplitValues.v)
lifts these results to positive value requests using the original weak-head
queries and the existing opaque-head injectivity hypothesis. All these branches
are integrated in the joint induction; none adds runtime fuel or a deep-normalizer
fallback.

[`TemplateConversionTwoContextsTests (in TemplateConversionSplitTests.v)`](TemplateConversionSplitTests.v)
checks distinct convertible binder domains, record parameters, case contexts,
recursive blocks and both public entry points.
[`TemplateConversionTwoContextsParityTests (in TemplateConversionSplitTests.v)`](TemplateConversionSplitTests.v)
runs all 115 shared certified fixtures, retaining the explicit annotation-erasure
collision described below. These are regression tests, not a correctness theorem.
The bounded observer constructs finite test graphs only; it is not used by the
checker.

### Shared Template operations

[`TemplateConversion.v`](TemplateConversion.v) defines no checker. It holds
the Template-level operations shared by the local step and the two-context
checker: universe comparison (`template_constraint_universes` reuses the
certified checker's universe decisions; `template_exact_universes` is a
conservative alternative that leaves unequal Type universes and unequal
instances undecided), declaration lookup (`template_lookup`,
`template_inductive`, `template_constructor`), recursive-block unfolding and
the recursive binder's declared relevance (`template_unfold`,
`template_fix_relevance`), parameter, index, field and predicate contexts with
their local definitions retained (`template_parameter_values`,
`template_indices_context`, `template_fields_context`,
`template_predicate_context`), motives (`template_motive`,
`template_motive_application`, `template_branch_application`), projection
types and record eta (`template_projection_type`, `template_eta_record`,
`template_record_projections`), declared telescopes
(`template_inductive_telescope`, `template_constructor_telescope`), the surface
step and the positive syntactic shortcut (`template_surface_step`,
`template_syntax_equal`). `template_immediate_type` returns the type read off a
head without a recursive call: a variable, a sort, a cast, a global reference,
a recursive block, or a match that stores its indices. The split readers use it
before falling back to their recursive requests.

The fuelled single-context reference checker formerly defined in this file has
been removed, with its verdict, agreement and eventual-progress theorems. The
correctness and totality of `isconv_template_split` do not depend on a fuelled
reference implementation; they are proved directly in
`TemplateConversionTwoContextsTotal (in TemplateConversionSplitTotality.v)`.

[`TemplateConversionDirectTests.v`](TemplateConversionDirectTests.v) keeps the
fixtures the split tests import: raw environments and terms in
`TemplateConversionTests` (with checks of the universe oracle and of parameter
let materialization), constructed typings in `TemplateConversionTypedTests` and
`TemplateConversionSoundnessTests`, surface-trace and syntactic-shortcut
examples, the quoted indexed SProp environment of
`TemplateConversionIndexedProofTests`, and the annotation-erasure collision of
the parity suite (`projection_parameter_annotations_have_identical_erasure`,
with `projection_parameter_fixture_has_no_typed_pair` in
`TemplateConversionCoherenceTests`).

### Local step of the partial checkers

[`TemplateConversionPartial.v`](TemplateConversionPartial.v) defines the
single-context requests (`whnf`, `infer`, `sort`) and their step function on
Template syntax, with no fuel argument. The two-context checker runs these
local requests through this step and answers every comparison itself; the
step returns `None` on comparison requests. Execution graphs are defined in
[`PartialFixpointGraph.v`](PartialFixpointGraph.v).

[`TemplateConversionPartialHeadProgress (in TemplateConversionPartialProofs.v)`](TemplateConversionPartialProofs.v)
proves the head-evaluation step of the shared accessibility induction for every
certified reduction constructor. Application flattening, forced scrutinees and
recursive arguments use the execution agreement proved in
[`TemplateConversionPartialCongruence (in TemplateConversionPartialProofs.v)`](TemplateConversionPartialProofs.v).
[`TemplateConversionPartialIota (in TemplateConversionPartialProofs.v)`](TemplateConversionPartialProofs.v) proves relevant
iota from translated constructor and branch metadata. Singleton guards reuse the
two type certificates retained by their reduction or stopping certificate.

[`TemplateConversionContextOrder (in TemplateConversionPrincipalReaders.v)`](TemplateConversionPrincipalReaders.v) constructs
normalization certificates for well-formed contexts from `DeepNormalizationIn`.
Declaration lookup retains both the selected type certificate and its prefix
context certificate; their combined size strictly decreases. Product and function-eta descent retain the left domain in
the extended context certificate and still strictly decrease the shared forest,
including when other context evidence is carried along.

[`TemplateConversionContextualJoint (in TemplateConversionPrincipalReaders.v)`](TemplateConversionPrincipalReaders.v)
defines the measure that adds this context evidence to a query, and proves its
decrease for product domains and codomains (retaining the left domain in the
extended context) and for declaration lookup, which spends the context evidence
on a smaller head query for the lifted type in the full runtime context.

[`TemplateConversionContextTransportTests (in TemplateConversionSplitTests.v)`](TemplateConversionSplitTests.v)
checks the inferred-type transport needed by this induction. It constructs
well-typed, assumption-only contexts in which the same function variable has
an arrow type wrapped in arbitrarily many convertible lets. Both application
comparisons compute the same verdict. Nevertheless, every head certificate for
the inferred type with `n` wrappers has size at least `2n + 2`; the original
unwrapped query has size two. Thus a transport bound depending only on the
original source query is impossible. The file also proves that retaining the
target declaration's own type certificate supplies the strict decrease needed
for this family in the shared forest order. The two-context joint induction now
retains that evidence across recursive comparisons. Weakening the retained
declaration query into its runtime context now preserves its size; transport
between contexts with merely convertible declaration types remains open.

[`TemplateConversionPartialTransport (in TemplateConversionPrincipalReaders.v)`](TemplateConversionPrincipalReaders.v)
proves execution transport for primitive head contractions along `nren`,
including weakening from a declaration's prefix to its full runtime context.
The fragment includes beta, zeta, local and global unfolding, constructor
projection, and cofixpoint unfolding under projection. A proof-side extractor
recognizes such traces in retained reduction certificates. The transported
product exposure proves the variable-headed application reader and the neutral
application comparison step, whose remaining premise is its argument comparison.
No fresh normalization certificate or bound on its size is required.

[`TemplateConversionCertificateRenameSize (in TemplateConversionComparisonRanks.v)`](TemplateConversionComparisonRanks.v)
proves that the kernel's certificate-renaming construction preserves size for
every normalization rule, including iota, fixpoint inspection, singleton guards,
and congruence. `template_head_task_rename` reuses this construction for arbitrary
retained head tasks. The contextual lookup decrease therefore covers every
certified declaration-type reduction, without a primitive-trace restriction.
This is weakening along `nren`; it does not assume a size bound for transport
between contexts whose declaration types are only convertible.

[`TemplateConversionTransportFixtures (in TemplateConversionTestFixtures.v)`](TemplateConversionTestFixtures.v)
constructs a well-formed context with `f : let T := A in (T -> T)` and `x : A`,
with typings for `f x` and an application whose argument contains two nested
identity lets. The split and staged test files reuse it.

### Shared proof libraries

The following modules hold erasure, typing and certificate lemmas used by the
two-context proofs. None states a property of a fuelled computation.

- [`TemplateConversionFoundations.v`](TemplateConversionFoundations.v):
  `TemplateConversionTranslation` (erasure commutes with lifting, substitution
  and universe instantiation; raw beta and zeta agree with PCUIC),
  `TemplateConversionContexts` (context substitution, let expansion, recursive
  contexts and fix/cofix unfolding), `TemplateConversionInferenceSoundness`
  (retyping of binders and applications, and completeness of
  `template_immediate_type` for variables, sorts and recursive blocks, with
  `TemplateConversionInference`), `TemplateConversionEnvironment` (lookup
  through a translated environment, constants and bare inductive heads),
  `TemplateConversionBlock` (the constructor reader restores the erased
  declared type and fields), `TemplateConversionHeadReduction` (typing and
  conversion along local, constant, zeta, beta and projection contractions),
  `TemplateConversionCase` (index contexts, branch contexts, iota substitution
  and projections agree with PCUIC), `TemplateConversionCorrectness` and
  `TemplateConversionVariables` (the syntactic shortcut and the certified
  answer on reflexivity, sorts and local assumptions), and
  `TemplateConversionComparison` (list and recursive-block comparison, eta
  and product conversion).
- [`TemplateConversionSimulations.v`](TemplateConversionSimulations.v):
  `TemplateConversionTelescope` (declared telescopes and their conclusions),
  `TemplateConversionGlobalSoundness` and `TemplateConversionProjection`
  (inductive, constructor and projection arities), `TemplateConversionReduction`
  (surface steps commute with erasure and are sound), `TemplateConversionSpine`,
  `TemplateConversionBinders` and `TemplateConversionSyntactic` (typed origins
  of flattened spines and heterogeneous congruence for the syntactic shortcut),
  `TemplateConversionSimulation` and `TemplateConversionReadiness` (inversion of
  erased heads), `TemplateConversionApplication` (argument replacement in
  spines), and `TemplateConversionCoherence` (well-typed sources with equal
  erasure are convertible, and the certified verdict ignores the choice of
  annotation).
- [`TemplateConversionAgreements.v`](TemplateConversionAgreements.v): argument
  spines compared at their binders' relevance (`TemplateConversionPositive`,
  `TemplateConversionAgreement`, `TemplateConversionArgumentTypes`,
  `TemplateConversionGlobalPositive`, `TemplateConversionGlobalAgreement`),
  case telescopes and branches (`TemplateConversionCaseTelescope`,
  `TemplateConversionCasePositive`, `TemplateConversionCaseSimulation`),
  singleton elimination (`TemplateConversionSingleton`: the guard's two motive
  applications are exactly the erasures of the certificate's guard types, by
  `template_singleton_motive_application` and
  `template_singleton_branch_application`), recursive blocks
  (`TemplateConversionRecursivePositive`), head agreement
  (`TemplateConversionHeadAgreement`) and record eta
  (`TemplateConversionRecordTelescope`: both sides walk the constructor's
  telescope, so no field type or sort is inferred).
- [`TemplateConversionVerdicts.v`](TemplateConversionVerdicts.v): opaque heads
  and weak-head shapes (`TemplateConversionOpaqueHeads`,
  `TemplateConversionWhnfSimulation`, `TemplateConversionWhnfApplication`,
  `TemplateConversionWhnfCaseShape`, `TemplateConversionWhnfProjection`),
  singleton guards (`TemplateConversionWhnfCaseGuard`,
  `TemplateConversionSingletonPreparation`, `TemplateConversionWhnfSingleton`),
  relevance of record scrutinees (`TemplateConversionProjectionRelevance`), the
  accessibility of erased heads (`TemplateConversionErasedHeadOrder`), the
  local request model (`TemplateConversionLocalModel`) and erasure coherence
  of spines (`TemplateConversionErasureCoherence`).
- [`TemplateConversionHeadRanks.v`](TemplateConversionHeadRanks.v) and
  [`TemplateConversionComparisonRanks.v`](TemplateConversionComparisonRanks.v):
  the certificate-ranked task order of the shared induction.
  `TemplateConversionRank` ranks head, type and value tasks by the
  normalization certificates they retain, then by syntax size.
  `TemplateConversionHeadOrder` bounds reduction height through forced
  subterms. `TemplateConversionReaderPlan`, `TemplateConversionReaderOrder`
  and `TemplateConversionQueryResidual` define retained type queries and their
  decreases. `TemplateConversionTypeHeadShape`,
  `TemplateConversionNeutralProgress` and
  `TemplateConversionComparisonProgress` classify certified type heads and
  neutral shapes. `TemplateConversionHeadProgress` derives a fixpoint's
  recursive relevance from typing (`template_typed_fix_relevance`).
  `TemplateConversionApplicationProgress` follows declared application heads,
  and `TemplateConversionCertificateRenameSize` proves that certificate
  renaming preserves size. The remaining modules of these files
  (`TemplateConversionLiteralReader`, `TemplateConversionCongruenceProgress`,
  `TemplateConversionSortProgress`, `TemplateConversionSingletonProgress`,
  `TemplateConversionRankProgress`) keep small auxiliary lemmas.

## View-based comparison

[`PCUICSafeConversionView.v`](PCUICSafeConversionView.v) defines the reduction
and congruence drivers. [`PCUICSafeConversionComplete.v`](PCUICSafeConversionComplete.v)
provides `isconv_term_view ht hu hAs`, used by annotation checking,
and compatibility entry points for typed translations. These take the
known sort of the common type from the caller's certificate. Recursive
comparison and head reduction have no numeric limit, and neither does the
elaboration layer's head reduction: `principal_head_exposure` exposes types by
certified head reduction and reduces cache heads by the shallow steps of
`reduce_head` run to the end (`principal_cache_head`), both terminating by
accessibility from `DeepNormalizationIn`.

The dependent `conversion_view` selects:

1. Reflexivity of the annotated sources, before sorting or reduction.
2. Proof irrelevance when the common type is sorted at `SProp`.
3. Sort comparison under the universe constraints, at the canonical right type.
4. Certified conversion by the total retained-congruence comparator.

The drivers run certified head reduction before selecting congruence and eta
comparisons.

### Comparison without a normalization backend

`try_isconv_head` iterates ordinary head reduction; `try_isconv_term_view`
adds singleton guard reduction, including inside fixpoint recursive arguments.
Neither takes a computational normalizer. Their result is an optional
certified verdict: `Some (ConvSuccess ...)` accepts, `Some (ConvError ...)`
rejects, and `None` leaves the comparison undecided. In particular, an
undecided singleton guard neither contracts the match nor certifies neutrality.
These attempts cover head reduction, reflexivity, SProp irrelevance, sort
comparison and established head no-confusion, which now includes two products
whose binder relevance or stored sorts disagree.

`try_isconv_term_view_congruence` compares products, applications,
inductive and constructor arguments, projections, case parameters, returns and
branches, fixpoint/cofixpoint blocks and application spines, and function and
record eta. Its initial retained pass uses `view_problem_retained_lt`: every
recursive request selects a strictly smaller premise of the left term's
normalization certificate. Weak-head
reduction has its own accessibility proof and retains the left reduction
trace needed to select those premises. There is no syntax-size cutoff:
beta and zeta may duplicate terms and enlarge a component.

Function eta applies both terms to a fresh variable. It also handles two
neutral functions: their application heads are compared in neutral mode,
which preserves head disagreement without recursively expanding those
heads again. Only at a positive result type does head disagreement refute
conversion. A refuted eta body refutes the original function comparison
through `eta_fun_conversion_inverse`.

Record eta in that pass walks parameters and fields with `try_supported_telescope_result`.
Its proof-only support tracks smaller field certificates through dependent
substitution. Refuted fields propagate through
`record_eta_conversion_walk_inverse`. Right-hand component typing is
transported through preceding domain and field conversions; the recursion
order measures only the left certificates, and right-hand head reduction
uses its own accessibility proof.

Singleton guards on the source and assigned type issue smaller retained
comparison requests. Their verdicts are cached across subsequent head steps.
When the first orientation is undecided, the other source is tried as the
retained side. An undecided retained comparison then uses a paired traversal:
each side keeps its original context and assigned type. Source guard requests
and head contractions decrease the pair's retained certificate forest. Product
and application components preserve both origins through binder extension and
annotation conversion. Inductive and constructor argument walks retain each
right argument's original type and certificate through dependent substitution.
Function eta preserves both origins for convertible assigned products, extending
each source's own context before comparing its body. Product injectivity and
application congruence relate the different eta annotations. Record eta retains
each source's own instance and parameters; projection congruence transports its
argument walk to the common telescope. This handles distinct dependent guards on
both sides, including nested eliminations, constructor arguments and guards
inside product codomains, function bodies and record fields. Each traversal
has no syntax-size cutoff or fuel parameter.

Inductive, constructor and projection instances are compared modulo universe
constraints. The right argument typing is transported between the two
instantiated telescopes; those telescopes need not be syntactically equal.
Fixpoint and cofixpoint frames also compare stored sorts modulo constraints,
while recursive indices, recursive argument positions and relevances remain
exact. Case branch walks accept different cached binder names, using each
branch's typing certificate to relate its cache to the declaration.

Case congruence compares predicate sorts and universe instances semantically,
including when the parameters, return or branch bodies differ. Right-hand
argument typing is transported between instantiated telescopes. Constructor
congruence and type uniqueness relate the branch conclusions, allowing the
branch walk to use each predicate's own annotations. An alpha-conversion fast
path handles identical computational components. Predicate cache names are
related through the declaration's typing certificates.

Case comparison preserves both original predicate and branch contexts through
parameter substitution. The branch walker carries each side's own typing and
normalization premises, including after earlier branches. Projection comparison
preserves both parameter telescopes and the original scrutinee types. These
walks handle nested singleton guards on both sides, including beneath converted
branch binders. Assigned types are reduced independently on either side;
each step decreases that side's retained certificate and preserves the other.
This exposes the motive applications that occur in branch types. Neutral-mode
head evidence stays in proof fields, so computing the verdict does not unpack
an opaque normalization proof.

Recursive blocks compare declared types before their bodies. The resulting
conversion between the two fixpoint contexts connects the common body context
to the right body's original context. Application prefixes are traversed
structurally, retaining both blocks' and spines' certificate premises; component
comparisons decrease the original certificate forest. This includes guards in
nonrecursive fixpoint arguments and in opaque cofixpoint spines.

Assigned-type guard queries also select smaller certificates from either
origin. Their cached verdicts are used for both reduction and recognition of
neutral assigned types.

`PCUICSafeConversionAttemptTotal.v` proves
`try_isconv_term_view_congruence_total`: the attempt never returns `None` on
well-typed inputs. Accessibility induction on the retained certificate forest
closes the smaller-request premises of the component progress lemmas.
`PCUICSafeConversionAttemptProperties.v` supplies those component lemmas;
`PCUICSafeConversionHeadProgress.v` proves reduction and stopped-head progress;
`PCUICSafeConversionCaseProgress.v` covers the case comparison walk; and
`PCUICSafeConversionHeadComparison.v` proves head-reader and dispatch progress.
The proof uses deep normalization to establish accessibility and classify
well-typed stopped heads. It requires no executable deep normalizer and no
totality hypothesis for a completion callback. Cached guard verdicts provide
local coverage and preserve earlier coverage.
Guard discovery is complete for the retained head-search positions. A spine
has at most one singleton query, so its cached verdict covers every guard
needed by the neutral reader. Source inspections and assigned-type caches
provide this coverage from smaller comparisons and preserve earlier coverage.
The right neutral head is transported from its original context into the
common context by a proof; recognizing it again would require a different
context key in the executable guard cache.
Recursive reader calls recognize empty irrelevant cases,
unsaturated fixpoints and fixpoints blocked by irrelevant arguments.
Incompatible recursive metadata is rejected before walking a
block, including after paired comparisons of dependent application annotations.
`PCUICSafeConversionAttemptTests.v` exercises every
congruence family without a computational normalization function in scope,
including dependent walks, growing arguments, later branch/definition
refutations, guarded reduction, function eta and record eta.

`PCUICSafeConversionComplete.v` exports the complete interface.
`certified_view_comparison` applies `total_comparator_of_attempt` to the proved
total attempt. It computes from the attempt's answer; its proof is consulted
only in the impossible `None` branch. `isconv_term_view` and
`isconv_template_view` run the view driver with this comparator; none of the
entry points takes a normalization function, and there is no
deep-normalization fallback. Clients should import
`PCUICSafeConversionComplete`. The deep comparator `isconv_term` remains as a
reference implementation, and `isconv_term_view_agrees` states that the two
give the same verdict.

`isconv_term_view_iff` states equivalence with declarative conversion.
As with the other result-type corollaries, this equivalence follows from the
certified success/error interface. The separate attempt totality theorem proves
that the executable algorithm always reaches such an answer.

`PCUICCertifiedComparisonOrder.v` also provides a well-founded order on lists
of retained certificates. Both successful and failed singleton guards split
one case certificate into two strictly smaller type certificates in this
order. The retained driver compares guards along the left term's eliminator
spine: function heads, projection scrutinees, relevant-case scrutinees, and
selected relevant fixpoint arguments.
Successful guards lift a contraction through that spine and recursively compare
the smaller residual. Rejected guard verdicts are cached for subsequent head
tests and neutral comparison. Transporting guard certificates to the runtime
predicate sort preserves their size.

Direct ordinary left-hand contractions use the same residual path, so guards
exposed by beta or zeta reduction re-enter the recursive checker. Projection
pairs keep the paired head loop's right-first priority. Guards in the assigned
type also recurse through its retained type normalization, once both subject
heads are stable; this preserves reflexivity before inspecting an abstract
assigned type.

The fixpoint argument bound follows the certified reduction: a reducible
function prefix already contains its selected argument, constructor arguments
have no guard position, and typing uniqueness excludes an irrelevant selected
argument. The finder follows these positions, including nonzero argument
indices, additional arguments and nested fixpoints. A structural check skips
the measured search when the head spine contains neither a case nor a fixpoint.

The public head driver now retains a pair of certificates, one for each
source. A head contraction decreases the corresponding member. A guard on
either side replaces that member with the two strictly smaller guard type
certificates. Its recursive comparison therefore uses the paired order;
SProp irrelevance, reflexivity and sort comparison return directly. Function
eta also uses the paired order: both body certificates are selected under the
same binder and codomain, so guards inside either function body recurse through
the paired driver. Guard verdicts are cached
and passed to the structural continuation, including failures that certify
a stuck singleton case. Guards in the common assigned type use the same paired
order; reducing that type gives smaller certificates for both subjects before
comparison resumes at the exposed type.

Product and application requests retain the right source's own type, sort and
context, together with a proof converting that context to the common one.
Their paired order selects each child's original certificate; it does not
normalize transported typings to obtain a new measure. Domains, dependent
codomains, neutral heads and arguments may have different annotations on the
two sides. Right-hand head steps run in the original context, and their
conversion certificates transport the verdict to the common context.

Singleton guards on either side recurse through this order, including guards
inside arguments with different assigned types and beneath converted binders.
Each guard selects its two type certificates from the originating side.
Guard caches are preserved when comparison delegates to the existing head
and structural drivers. Annotation equalities and context-conversion evidence
remain inside proof fields and do not block computation of verdicts.

The paired origin driver preserves right-hand provenance through telescope
walks, cases, recursive blocks, function eta and record eta. Older structural
drivers can delegate to this complete comparator; none of the public view
entry points requires computational deep normalization.

Regression tests leave the entire continuation abstract when checking product
components under distinct dependent binders, differing application annotations
and neutral heads, acceptance and refutation, and guards at original assigned
types and converted contexts. The public-entry regression also leaves its
complete conversion callback abstract.

Neutral requests now return `retained_view_result`, which can retain a
refutation of declarative head agreement separately from a source conversion
decision. Application, case and projection parents consume that refutation directly,
including when their inner head has a function or record type. Recursive-block
comparison also exposes its head-agreement refutation before converting it
into a source verdict. Value requests
use it to refute conversion only after checking positivity and opaque heads
on both sides; function and record eta keep their existing comparison path.
Legacy comparison paths still adapt this richer result through the supplied
complete comparator when they cannot use head agreement directly.

Head no-confusion and component refutation also recognize neutral assigned
types, using their known relevant sort. This propagates failures through
applications, cases, projections and recursive heads at polymorphic result
types without normalizing those types. Case branch and telescope walks are
total on their typed inputs;
mismatched list shapes and missing assumption arguments are excluded by their
certificates. The two recursive block passes are total under their frame
agreement premise, which rules out mismatched block lengths. Telescope fields
and recursive block components request value comparisons explicitly, so they
extract a conversion decision directly from the retained recursive result. They do not adapt neutral head mismatches
through the complete comparator. Case parameters, predicate returns and branch
bodies also refute head agreement directly, using projections of the
declarative case relation. Case scrutinees use a partial positive-type
adapter; it returns undecided rather than calling a complete comparator when
it cannot justify converting head disagreement into nonconversion. Original
terms and reduced heads share the same retained neutral comparison walk.

Sort heads have a total comparator that reads only the universe constraints.
Its verdict is transported to the supplied common type, including type
aliases; it does not normalize that type. The public entry point decides
sort heads before inspecting the assigned type, and a generic computation
theorem checks that its answer is exactly the universe decision while the
normalization backend remains abstract. Application annotation disagreement
also refutes declarative head agreement directly. This includes blocked
fixpoint spines with incompatible binder or stored-sort annotations, which no
longer leave those disagreements to the complete comparator.

### Head reduction and recursive comparison

The implemented head steps are beta, zeta, local-definition unfolding,
transparent-constant unfolding, relevant case iota and projection iota.
Steps lift through application heads, projection scrutinees and relevant
case scrutinees. Case iota checks the constructor family, branch selection,
argument count and universe-instance comparison, skips constructor parameters
and substitutes the fields into the selected branch. Eliminator steps carry
computational evidence through the head frames; the original input typing
then certifies the reduct at the outer node. This also exposes case-defined
assigned types without invoking deep normalization.
Fixpoint spines inspect their declared recursive argument. Relevant arguments
take head steps until they expose a constructor, then the fixpoint unfolds;
the surrounding argument annotations, prefix and suffix are preserved.
Blocked, unsaturated and irrelevant recursive arguments do not unfold.
Guarded singleton steps are also found inside the selected recursive argument,
including later positions and nested fixpoint arguments, without changing
the argument annotations or the surrounding application spine.
Cofixpoints unfold when observed through a projection, including applied
cofixpoints; bare cofixpoints and case scrutinees do not unfold this way.
The search for one step descends through proper syntax subterms using size
accessibility. Repeated contractions use the certified weak-head order, so
neither search imposes a numeric reduction limit.
Computational head search tests the current node before descending, rather
than rescanning the whole remaining spine at every prefix. Guarded inspection
runs ordinary reduction once, then searches the spine for singleton guards
without repeating the ordinary search. A timed regression inspects a stuck
chain of 512 projections with an abstract normalization backend.
The retained driver expands function values at their assigned product type
and record values at their declared record type, including pairs of neutral
values. Neutral head comparisons keep their neutral mode and do not restart
eta. The same retained certificate supplies the smaller applications or fields,
so expanding a pair of neutral values does not create a recursive cycle.

Every recursive comparison reduces heads without a numeric limit, using
accessibility derived from `DeepNormalizationIn`, and checks reflexivity after
each contraction. The annotation checker uses `isconv_term_view`.
Both drivers share the head-reduction loop and the typed component comparison
code for applications and products. Their callbacks supply the recursion
evidence and decide which component refutations can be propagated. Fixpoint
and cofixpoint blocks also share the declared-type and body traversals;
the structural driver projects successful evidence from their results.
Shared component helpers take alternative comparisons as thunks, so only the
selected branch is evaluated.
The public driver now uses the retained-certificate order in
`PCUICCertifiedComparisonOrder.v` for application and projection congruence,
product components, inductive and nonrecord constructor arguments, case
parameters, indices, scrutinees, returns and branch bodies, fixpoint and cofixpoint
declared types and bodies, recursive application components, function eta bodies
and record eta fields. Recursive requests select a smaller premise
from every certificate representing the original left term. Each edge also
requires that its parent has such a certificate, excluding vacuous descent
from unsupported requests. The head-reduction trace connects the exposed syntax to that original term, so expanding a child
by beta or zeta does not require a syntax-size check. Neutral heads keep their
neutral certificate and avoid restarting eta at the head's type.

Certificates and decrease proofs stay in proof arguments: the evaluator does
not normalize either side to obtain its recursion measure or inspect the
assumed normalization witness. Case branch walks pass their current constructor
index, left predicate and retained support directly to the comparison callback,
including when the right
parameters move the branch context. They do not search for branch positions or
invoke a deep fallback to recover that support. Motive beta and zeta reductions
expose assigned types through a decreasing residual certificate. A certificate may record a different
universe sort from the requested one; typing uniqueness proves that their
relevance agrees. Assigned type exposure tries every available certified head
step, including local-definition and transparent-constant unfolding and
projection iota. These aliases therefore preserve retained descent into eta
bodies whose reductions increase their size.

Relevant stuck cases and empty SProp eliminations have a computational head
view. For unrestricted irrelevant singleton elimination, the retained driver
compares the motive's result type at the actual proof with the selected
branch's type, in the branch context. It uses the structural comparator for
this guard, so reflexivity, congruence and SProp proof irrelevance can conclude
without normalizing the match. That comparator's head steps do not call the
guarded stepper, keeping the definitions acyclic. The paired origin comparator
settles remaining guard comparisons through smaller retained certificates.
An accepted guard certifies singleton iota. A failed guard certifies a neutral
head, so retained congruence can compare the stuck match's components and
propagate their refutations. Both sides use that recognition, including when
the match occurs in another neutral head or a blocked recursive argument.
Alternative case comparisons remain delayed computations, so only the selected
comparison is evaluated.
Guarded steps lift through
application heads, projection scrutinees and relevant case scrutinees, and
assigned-type exposure also uses them. The certified normal forms used to
justify the operational step stay under squash and are not evaluated.

The optional [conversion benchmarks](../benchmarks/README.md) time complete
acceptance and refutation calls, including guarded recursive arguments,
cofixpoint observations and comparison using the concrete normalization backend.
Their timing output is separate from the default build.

Blocked fixpoints and opaque cofixpoints retain their recursive-definition and
application-spine walks. Application prefixes are traversed structurally, while
domains, codomains, arguments, declared types and bodies invoke the retained
driver on smaller certificate premises. No fresh normalization certificate is
required for a function prefix. The block's types are compared first, then the
right bodies are moved to the left block's context and lifted types. Guard
hypotheses remain those already supplied by typing. A type head the driver does not dispatch on, a variable headed
application for instance, keeps the retained congruence as well: the retained
order measures the left term's certificate and not the type, so only eta and
record eta need that head. The certificate inversions ask instead that the
type be in weak-head normal form, which `whnf_of_value_former` supplies for a
value former and `retained_whnf_head` decides for a neutral one. Structural-driver requests that need further type exposure or cannot lift a
component refutation delegate to the total paired origin comparator. Its
progress theorem covers well-typed source and assigned-type heads.

A pair can also be refuted without a normal form. Two constructors of the same
nonrecord inductive at different indices normalize to `nfConstruct` at their
own index, so `certified_normal_comparison_iff_from_injectivity` turns a
conversion between them into a contradiction:
`reject_distinct_constructors` decides that syntactically and
`isconv_term_or_refute` reports it instead of calling the complete comparator.
The decision reads the two heads and the environment; the normalization and
injectivity assumptions appear only in the refutation, which is a proof, so
nothing is normalized. Two neutrals are refuted outright when they cannot agree: at a positive type
the same assumption fixes a neutral head's shape, a variable's index and a
constant's name, so `reject_distinct_neutral_shapes` rejects two neutrals
whose heads differ: a variable against an application, two distinct
variables, or two distinct constants. `isconv_term_or_refute` tries those after the constructor
pair.

Type formers are refuted the same way, from the other assumption. `Property1`
says two weak-head normal sorted types that are convertible have agreeing
constructors, which relates two sorts only when their universes compare, two
products, and two inductives only at the same inductive; its remaining case is
a pair of neutrals. So `type_formers_disagree` and
`disagreeing_type_formers_refuted` refute distinct inductives, an inductive
against a product and two incomparable sorts, and claim nothing when either
side is neutral. `reject_incompatible_heads` is the two halves together, and
both the deep gate and the retained driver try it.

Argument walks report their refutations as well. For two saturated
inductive nodes the inverse of the walk is the type former agreement, through
`ind_node_conv_walk_at` and `ind_node_arguments_moved`; for two matches it is
the predicate relation's first component, through `neutral_case_parameters`,
which all three case routes consume. A projection's parameters are the third,
through `neutral_proj_parameters`, tested against `view_par_ind`, a record
with one parameter. For two constructors at a nonrecord inductive,
[`PCUICConstructorComparison.v`](PCUICConstructorComparison.v) proves
`construct_arguments_conversion_inverse`: conversion of the constructors
implies conversion of their argument telescopes. Finite families use case
observers, including the Prop observer for restricted elimination; nonrecord
coinductive families use the coinductive component of the existing injectivity
hypothesis. Retyping each argument conversion at the left telescope's type
handles dependent fields and let declarations. The inverse accepts an arbitrary
assigned type: principal constructor typing and relevance uniqueness recover
the declaration's relevance. Both the retained and structural constructor
walks therefore return a field refutation directly for nonrecord families
outside SProp.
[`PCUICConstructorComparisonTests.v`](PCUICConstructorComparisonTests.v)
checks rejection for finite, coinductive and restricted Prop families,
dependent fields and let declarations, comparison at a let-bound type alias,
preservation of error inputs, and acceptance after zeta reduction, with an
abstract normalization backend.

Both drivers propagate refutations through inductive arguments, neutral
application domains, codomains, heads and arguments, case parameters, scrutinees,
returns and branches, and projection parameters and scrutinees. Inductive
argument injectivity accepts arbitrary assigned types by retyping at the node's principal sort. Neutral refutations
require the existing neutrality and positive-type checks; otherwise the driver
uses its complete fallback. Structural tests cover both parameter-changing case
routes and comparison of inductive nodes at a let-bound type alias.
Product domain and codomain failures propagate through `Property1`, including
dependent codomains in the left binder context and arbitrary assigned types.
Both recursive block walks preserve failures in declared types and bodies,
including failures after a successful prefix. Recursive application prefixes
carry refutations of declarative head agreement; at a positive result type,
opaque-head injectivity turns these into conversion refutations. Both drivers
use this path for stuck fixpoint and cofixpoint spines. Both drivers also
handle bare function-typed blocks by eta expansion. The structural driver
exposes type heads and descends through product codomains, then compares the
expanded spine directly. Its recursive callbacks receive block components
rather than the larger eta applications.
[`PCUICRecursiveEtaOrder.v`](PCUICRecursiveEtaOrder.v) proves accessibility for
both type reduction and codomain descent from certified deep normalization.
The type walk has no fuel limit or requirement that a reduction shrink syntax.
The paired origin comparator covers remaining well-typed type heads and
rejects incompatible metadata. Fixpoint applications, cofix projections and
eta records keep their reduction and eta paths.

Case return comparison preserves its error and refutation. Both branch walks
preserve failures through successful prefixes and retype declarative branch
comparisons at the left branch's checked type. This covers parameter changes
that move branch contexts. Type exposure also carries a refutation back to the
original assigned type, so a branch failure is retained when its motive
application first needs beta or zeta reduction.
[`PCUICComponentRefutationTests.v`](PCUICComponentRefutationTests.v) checks
application annotations, product domains and dependent codomains, dependent
returns, later branch failures, parameter changes, error inputs and VM
computation with an abstract normalizer. Relevant iota tests cover both sides,
parameter and field substitution, nested scrutinees, application heads, both
comparison drivers and preservation of error inputs. A case-defined assigned
type also exposes function eta without running that normalizer.
Recursive tests cover first and later
bodies, unused declaration type changes, multiple application prefixes, spine
arguments, dependent and nested function eta, type aliases under binders,
long type-reduction chains, a beta step that increases type size, acceptance
after zeta reduction, and preservation of error inputs through eta. A reducing application with different domain
annotations remains accepted. The concrete backend tests also check that a
differing unused case branch does not cause rejection. A concrete head-reduction
test shows that reducing fixpoint applications with different unused definitions
reach the same constructor; the opaque-head recognizer declines those redexes.
Fast recursive-reduction tests use an abstract backend and cover nested and
later recursive arguments, application suffixes, unused mutual definitions,
applied cofix projections, projections in case scrutinees and error inputs.

The complete comparator answers declined pairs and component failures for
which the view has no applicable inverse rule. Function eta uses
`eta_fun_conversion_inverse`:
weakening and application congruence carry conversion to the fresh-variable
applications. Record eta uses `record_eta_conversion_walk_inverse`: projection
congruence carries conversion to the constructor telescope, including dependent
fields. The structural and retained drivers share one telescope walk, which
keeps refutations through successful prefixes and let declarations. It recurses
on the declared telescope without fuel; a propositional support predicate
supplies the retained driver's decrease proofs to its comparison callback.
A refuted body or field therefore
refutes the original functions or records in both drivers.
A neutral application, match or projection: `neutral_app_components`,
`neutral_case_scrutinee` and `neutral_proj_scrutinee` read the component
conversions out of the declarative agreement that
`DeclarativeNeutralInjectivity` gives at a positive type, which
`decide_positive_type` recognizes for a sort and for a nonrecord inductive
with a relevant sort. So a refuted head or argument refutes the application,
and a refuted scrutinee refutes the match or the projection. A recursive block: the agreement hands
back the whole `cumul_mfixpoint` relation, so a refuted declared type or body
refutes the pair. The shared block walk reports a refutation of the block
relation, and `compare_recursive_spine` carries the head-agreement refutation
through its application prefixes before the positive-type check. A cofixpoint reaches the assumption through `doh_cofix`, the
opaque head, since a cofixpoint is a value rather than a neutral.

`neutral_heads_eqb` follows application heads and projection scrutinees;
`declarative_neutral_heads_agree` proves that agreement preserves this test.
At a positive result type this rejects incompatible heads anywhere along that
spine. In particular it rejects projections of distinct neutral record values,
and fresh-variable applications of distinct neutral functions whose result is
positive. The positive-type check is essential: distinct neutral values of an
empty record are convertible, as are functions returning that record. Tests
cover both acceptance cases as well as refutation through record fields.

`isconv_term_view_iff` and `isconv_template_view_iff` prove correctness;
`isconv_term_view_agrees` proves agreement with the deep checker. Errors retain
the original translated input terms.

`isconv_translated_terms_view_iff` states the translated-term specification
explicitly: checking `translate_typed ht` against `translate_typed hu` succeeds
exactly when `cumulSpec0 typing Σ Γ Conv t u A` holds.
`isconv_term_view_rejection_iff` characterizes rejection as a refutation of
`cumulSpec0`. These use `<~>` (maps in both directions), since declarative
conversion contains evidence in `Type`.

[`PCUICSafeConversionViewTests.v`](PCUICSafeConversionViewTests.v) checks fast
acceptance with an arbitrary normalization backend left unevaluated, including
growing eta bodies, product domains, inductive arguments, record fields and
arguments behind nested neutral applications or projections. Case tests cover
growing scrutinees, parameters, returns and branch bodies, motive type exposure
and empty SProp elimination. Recursive-block tests cover growing fixpoint bodies,
blocked application arguments, cofixpoint bodies and nonrecord constructor
fields. They also exercise the second definition in mutual fix/cofix blocks,
nonzero selected indices, two-argument cofixpoint spines, right-side reduction,
and simultaneous changes to declared types, bodies and arguments. Two tests
compare at a variable headed type, one whose children shrink and one whose
argument grows under reduction, which is the pair that separates the
structural measure from the retained order. These are
computation tests parameterized by typing certificates and the existing
metatheoretic hypotheses; they do not construct those certificates. An arbitrary
backend stays unevaluated in the fast acceptance tests.

Head-recognition tests check assumptions, local definitions, beta redexes,
unsaturated and blocked fixpoints, reducible constructor arguments, nested
blocked fixpoints, applied cofixpoints and empty SProp cases. A recognizer's
`None` requests fallback; it does not reject conversion. The file also checks
shallow reduction targets, preservation of binder bodies and arguments, the
distinction between `Prop` and `SProp`, and sort comparison under universe
constraints.

[`PCUICPartialNormalizationTests.v`](PCUICPartialNormalizationTests.v) tests
partial fixed points and the concrete normalization interface with opaque proof
arguments, and the deep comparator directly. Rejection tests cover constructors,
function bodies, neutral application arguments and product domains.

## Requirements and scope

The typed entry point obtains the type's sort from `annotated_typing_boundary`.
Acceptance requires `wf Σ` and `Property1 Σ`. Certified rejection also uses the
existing completeness assumptions `TypingCertificates.DeepNormalizationIn Σ`
and `DeclarativeComparisonInjectivity Σ`.

[`PCUICNormalization.v`](PCUICNormalization.v) implements
`normalize_with_fuel wfΣ guards fuel Γ t A s` directly from annotated syntax.
It computes the type and term forms and constructs their `normal_derivation`
certificates. It handles beta, zeta, delta, iota, projections, fixpoint and
cofixpoint unfolding, neutral terms, function and record eta expansion, proof
erasure, telescopes, branches and recursive blocks. The abstract kernel guard
requires an explicit decision procedure; normalization itself uses no typing
certificate or normalization oracle.

The evaluator inspects reduction certificates to recognize a source term that
was already neutral. List-splitting equalities and reduction composition on
this path remain transparent: `computational_nth_split` and
`append_computational_reduction` reduce with concrete argument lists and
certificates. This also lets nested stuck fixpoint applications normalize
inside Rocq.

Exhausted fuel or failed annotation constraints return `None`, which is
inconclusive. `isconv_term_with_fuel` compares successfully computed forms and
returns certified acceptance or rejection under the same comparison hypotheses
as above. Its type sort is supplied by the caller.

[`PCUICCertifiedNormalizationFuel.v`](PCUICCertifiedNormalizationFuel.v)
proves `normalization_termination_from_deep_normalization`: certified deep
normalization and the comparison hypotheses supply successful fuel bounds
for the concrete evaluator. The proof translates certified derivations into
computational certificates and derives the recursive bounds through the head,
type, term, neutral and recursive-block fuel lemmas.

[`PCUICPartialNormalization.v`](PCUICPartialNormalization.v) uses `rocq-partial`
to search for successful fuel, doubling the budget after each failed run.
It shares the search body, graph proofs and definedness interface in
[`FuelSearch.v`](FuelSearch.v) with the environment and positivity checkers.
Those checkers use linear search, which can find an isolated successful run;
the normalizer uses doubling and proves eventual success by monotonicity.
Install `rocq-partial` in the same opam switch used to build SafeChecker.
The current `rocq-partial` package requires Rocq 9.2 or newer; switching Rocq
versions also changes which installed libraries are visible to `rocq`.
The termination witnesses are used only to prove definedness, so the computed
forms come from syntax. `normalization_from_deep_normalization` supplies both
the deep normalizer and a head evaluator for types with an unknown sort.
`PartialFixpoint.v` provides a transparent accessibility prefix for reduction
inside Rocq; extraction erases accessibility and definedness proofs.

[`PCUICNormalizationTests.v`](PCUICNormalizationTests.v) exercises the evaluator
using concrete syntax and metadata, including source neutrality before and
after recursive-argument reduction. `PCUICPartialNormalizationTests.v` also
runs the full conversion checker on reducing fixpoints and the total deep
normalizer on bare function-typed fixpoints, including a later recursive
argument. These deep tests use the executable unchecked guard backend.
[`PCUICNormalizationMeasureTests.v`](PCUICNormalizationMeasureTests.v) keeps
the separate results about which form and certificate sizes can bound a cache
comparison; these are not premises of the normalizer.

The verdict concerns the retained, checked PCUIC sources. Template currently has
syntax and translation support, with no independent declarative typing or
conversion theory. This API therefore operates on certified translations;
conversion of arbitrary unannotated Template terms, or independence from distinct
PCUIC sources with the same erasure, is not asserted.

### Which parts are meant to be evaluated

The view's own decisions are built to compute inside Rocq, and the tests say
so: the examples in
[`PCUICSafeConversionViewTests.v`](PCUICSafeConversionViewTests.v) and the
refutation examples in
[`PCUICPartialNormalizationTests.v`](PCUICPartialNormalizationTests.v) hold by
`reflexivity` against an ARBITRARY normalization backend, which is only
possible for a decision that never consults it.

The deep path is not in that class, and the reason is structural rather than a
question of speed. Every recursion in the checker whose termination comes
from a well-founded order is guarded by an accessibility proof built with
`Acc_intro_generator 1000`, and `grep Acc_intro_generator` lists them: the
certified head step and the head reducer in front of the drivers, the type
walk eta descends along, the guarded head search, the two problem drivers,
and outside the view the partial-fixpoint wrapper, the certified
comparison order and recovery's cache-head reducer (`principal_cache_head`). Reduction unfolds such a proof for a thousand levels and
then blocks on the opaque well-foundedness argument underneath, so in-kernel
evaluation does not slow down past that depth in any one of those dimensions,
it stops. Extraction is unaffected, since extracted code
drops the proof arguments altogether, and that is the mode the deep checker is
intended for.

The backend computation tests do evaluate the deep comparator, with
`vm_compute` on small concrete terms, and that works today. It is close to the
edge rather than comfortable: in the measurement recorded in section 5 of
`CONVERSION_PLAN.md`, making the deep comparator unreachable left those same
tests exhausting a 16 GB cap instead of failing cleanly. Treat in-kernel
evaluation of the deep path as something the small fixtures support, not as a
mode a larger term can rely on.

[`PCUICSafeConversionTests.v`](PCUICSafeConversionTests.v) checks sort
normalization, acceptance and rejection through the proof-producing checker,
separation of
propositional families, proof propositions and binder relevance, and failed
verdicts.


## Bidirectional annotation recovery

[`TemplateBidirectional.v`](TemplateBidirectional.v) defines inference, checking,
sort exposure and product/inductive exposure on Template terms, following the
judgment structure of
[MetaRocq's bidirectional typing](https://github.com/MetaRocq/metarocq/blob/c8cd46054518193103c3bb33aa6e15c7f489e72c/pcuic/theories/Bidirectional/BDTyping.v).
Auxiliary judgments recover contexts, argument telescopes, branches and recursive
definitions. Rules cover the constructors with active PCUIC typing rules,
including cases, projections, fixpoints and cofixpoints. Casts are checked and
removed. Bare inductive and constructor heads can be eta expanded over their
declaration telescopes; partial applications then use ordinary application
checking. Saturated heads can be recovered directly.

`annotation_recovery` proves that every successful derivation produces a typed
PCUIC term in a well-formed annotated context. The recovered term's typing is a
conclusion, not an input certificate. Relevance is checked against the recovered
sort. The checking rule takes sorting certificates for the inferred and expected
types and uses the complete conversion checker, `isconv_term_view`.
Sort and head exposure use reduction certificates whose typing preservation is
proved under `wf Σ` and `Property1 Σ`.

`annotation_readback` records the input changes in `template_adaptation`: erasing
the recovered term preserves the input syntax up to recursively checked cast
removal and global-head eta expansion. This relation records syntax changes; it
does not assert independent Template declarative conversion.
`recover_annotations` returns the annotated term, its typing proof and its
readback trace. `recover_for_conversion` additionally packages a
`typed_translation` for the safe conversion interface.

[`TemplateAnnotationSearch.v`](TemplateAnnotationSearch.v) supplies executable
inference and checking over the active constructors. `infer_template` constructs
annotations, `check_template` checks an already annotated expected type, and
`search_for_conversion` packages a checked result for the safe conversion
interface. No typing certificate for the input term is required. Missing sorts
are read from the inferred type's annotations; typing-boundary proofs justify
these readings without supplying the computed fields. `validate_annotations`
checks cached metadata, contexts, branches, fixpoints and cofixpoints.

Inference exposes visible type heads before reducing, and otherwise exposes a
type's weak-head form through the `annotated_head_exposure` parameter. Its
instance, `principal_head_exposure`, runs the certified head reduction of the
conversion checker typed at the principal type, with singleton guards decided
by the complete comparison (`PCUICCertifiedHeadExposure.v`). It terminates by
accessibility from `DeepNormalizationIn` and stops only at a weak-head normal
form, because the guarded step makes progress on every term with a step. No
normalization function is involved: neither recovery nor environment checking
depends on the normalizer modules. Checking tests syntactic equality before
conversion.
Arguments are checked along dependent telescopes, substituting both arguments
and let-bound declarations. Saturated inductive and constructor applications
are recovered directly. Casts are checked and removed, and bare global heads
are eta expanded over their declaration telescopes. Cases and recursive
functions reconstruct their cached declarations and then validate the resulting
annotated term. Successful searches include PCUIC typing and a
`template_adaptation` readback proof; `inference_search_sound` and
`checking_search_sound` expose those guarantees.

The checker uses this fork's rules: the checker flag selects Prop or SProp,
relevance follows the selected sort, and type changes use conversion. Primitive
values have no active PCUIC typing rules and cannot be recovered. Global
environments and local contexts must already be annotated and well formed.
The head exposure is an explicit parameter. The kernel guard predicate is abstract, so checking recursive definitions also
requires a decision procedure for that predicate. Search fuel bounds recursive
inference and metadata validation. An unsuccessful search is not a proof of
untypability; increasing the fuel can change its outcome.

[`TemplateAnnotationCompleteness.v`](TemplateAnnotationCompleteness.v) proves
completeness of sort and product exposure, inferred-term checking, and the
metadata checks used for contexts, dependent arguments, recursive definitions
and case branches. The metadata traversal lemmas take successful recursive
checks of their component types and bodies as induction hypotheses. They do
not assert completeness of the entire fuel-bounded search. Once inference
succeeds at an expected type, checking succeeds and retains its annotations.

[`TemplateMetadataCompleteness.v`](TemplateMetadataCompleteness.v) removes the
recursive validation hypotheses for already annotated, well-typed PCUIC
terms. `validate_annotations_complete` proves that every such term passes
metadata validation at every sufficiently large fuel value. The bound is
independent of the certificate supplied for the local context. The proof uses
induction over typing derivations and covers all active constructors, including
cases, projections, fixpoints and cofixpoints.
`validate_annotated_context_complete` gives the corresponding result for local
contexts. `validation_settings` collects the existing normalization,
injectivity, comparison and guard decision parameters; no additional
completeness hypothesis is required for these theorems.

`template_guard_compatibility` is the explicit condition on a source guard:
it must be preserved by the declaration and definition adaptations recorded
in the readback relation. Under this condition, the kernel guard decision
cannot reject the recovered definitions. This hypothesis concerns guards;
it supplies neither typing certificates nor successful search results.

[`TemplateTypingCompleteness.v`](TemplateTypingCompleteness.v) proves recovery
completeness directly from PCUIC typing: if `typing Σ Γ t A`, inference on
`PCUICToTemplate.trans t` eventually succeeds and returns a term convertible
to `t` at `A`. The proof uses induction over typing, including cases,
projections, fixpoints, cofixpoints and conversion of the assigned type. Its
fuel bound works uniformly over convertible local contexts. No annotation
derivation is required, and recovered caches and inferred types may differ
from the source's annotations.

For other inputs related by cast removal and global-head eta expansion,
`infer_annotation_complete` and `check_annotation_complete` cover all
constructors of `annotation_derivation`. Recursive blocks in both results
require `annotation_recursive_compatibility` for the abstract guard and
syntactic recursive checks. No independent upstream Template typing theory
is assumed.

[`TemplateAnnotationSearchTests.v`](TemplateAnnotationSearchTests.v) evaluates
inference on variables, lambdas, applications, let bindings and checked casts
through the concrete recovery interface, with fuel bounds and guard decisions
as parameters. It also checks missing variables,
fuel exhaustion, relevance rejection and the exclusive Prop/SProp flag.

[`TemplateBidirectionalTests.v`](TemplateBidirectionalTests.v) constructs
annotation recovery derivations for an identity, an application, checked cast
removal and unary inductive eta expansion, and verifies their PCUIC typing.


## Running the checker on a quoted Rocq term

The public [`TemplateUnboundedChecker.v`](TemplateUnboundedChecker.v)
interface takes `environment_resources`, which has no inference fuel.
`check_template_environment` returns a `partial` certified environment and
searches successive inference budgets until checking succeeds.
`check_template_environment_run` proves that its value comes from a
successful bounded check; `check_template_environment_sound` supplies
well-formedness. The bounded API is named
`check_template_environment_bounded` and remains available for diagnostics
and evaluation with a chosen budget.

The corresponding term entry points are
`infer_template_annotations_unbounded` and
`check_template_annotations_unbounded`. Both are proved defined for erasures
of well-typed PCUIC terms under the core `GuardCheckerCorrect` specification. A definedness proof is propositional and is erased by extraction;
it does not provide a computational fuel value. Unsupported or invalid input
may leave the partial search undefined, rather than produce a rejection.

[`TemplateUnboundedCheckerTests.v`](TemplateUnboundedCheckerTests.v) evaluates
the public search on a quoted constant and an inductive environment using
opaque definedness proofs. It also tests a search whose successful answers
vary with fuel: the first success is returned, without assuming monotonicity
or equality of later answers.

[`TemplateQuoteCheck.v`](TemplateQuoteCheck.v) quotes a Rocq definition with
`MetaRocq Quote Recursively Definition`, from the quoting plugin of
`template-rocq`, and runs `check_template_environment` on the environment it
returns. Three inputs are checked by the build, each with `vm_compute`:

- a polymorphic identity, so binders and a sort;
- the inductive `nat`, so an arity, constructors and eliminations;
- `two : nat := S (S O)`, so a constant and a constructor application checked
  in the environment the declarations before it built.

The normalization and injectivity resources are squashed propositions.
The bounded demo uses `unchecked_guard_checker` with the explicit assumption that
all recursive blocks are guarded. This temporary backend computes, but does
not verify termination or productivity of recursive definitions.

The other condition for reducing at all is that the checker's decisions be
TRANSPARENT. The four `For_all` decisions of `TemplateEnvUniverses.v` were
closed with `Qed`, and an opaque `sumbool` stops evaluation dead: `vm_compute`
ran for five minutes and four gigabytes around a stuck `match` before they
were made `Defined`. Anything the checker reduces has to be `Defined`.


## Concrete annotation recovery

[`TemplateAnnotationRecovery.v`](TemplateAnnotationRecovery.v) uses
`normalization_from_deep_normalization` throughout recovery. Its public
entry points instantiate the concrete syntax evaluator:

- `infer_template_annotations` searches for annotations and an inferred type.
- `check_template_annotations` checks annotations at an expected type.
- `recover_template_annotations` obtains a sufficient search bound from a
  reference annotation derivation. Its conclusion is squashed; the search
  computes the reconstructed term, while the proof supplies its fuel bound.
- `infer_typed_template_annotations_complete` and
  `typed_annotation_recovery_complete` prove eventual success on the erasure
  of a well-typed PCUIC term, for inference and checking respectively.
- `recover_typed_template_annotations` needs only source typing: it derives
  the expected type's sort and proves that some sufficient search fuel
  produces a reconstruction convertible to the source.

The evaluator's termination is derived from `DeepNormalizationIn`,
`Property1`, and `DeclarativeComparisonInjectivity`. The last hypothesis
bundles neutral injectivity and nonrecord coinductive constructor injectivity.
The guard decision and recursive compatibility condition remain explicit.

## Environment completeness

[`TemplateConstantCompleteness.v`](TemplateConstantCompleteness.v) proves
eventual success on the erasure of a well-typed PCUIC constant declaration,
including definitions and axioms. The recovered type and body may have
different annotations. `check_constant_complete_with_agreement` retains
conversion certificates for the recovered type and body, for use when
transporting later declarations.
[`PCUICPositivityCompleteness.v`](PCUICPositivityCompleteness.v)
derives sufficient positivity-checking fuel from the kernel's positivity
derivations, including substitution through lets and reduction.

Positivity of a constructor argument holds up to reduction, as in Lean and
Rocq: `pos_arg_red` accepts an argument that reduces to a positive one. The
reduction, `positivity_step` in
[`PCUICPositivityReduction.v`](../../pcuic/theories/PCUICPositivityReduction.v),
is untyped and reads no cached annotation: beta, zeta, delta, iota at a
relevant inductive, fixpoint unfolding at a relevant recursive argument (read,
as conversion does, from the binder of the fixpoint's declared type),
cofixpoint unfolding, projections and head congruences.
[`PCUICPositivityReduce.v`](PCUICPositivityReduce.v) proves it
deterministic and gives `head_reduct`, sound and complete for one step, which
the checker uses when the syntactic rules fail.
[`PCUICPositivitySkeleton.v`](PCUICPositivitySkeleton.v) proves that terms with
equal annotation skeletons take the same steps and that steps keep terms
closed; these are what positivity transport across reannotation needs.

[`TemplateContextCompleteness.v`](TemplateContextCompleteness.v) proves
completeness of parameter, index and argument context recovery. Its bound
works for every converted base context; the result is convertible to the
reference context, and readback preserves the number of assumptions. Local
definitions are included.

[`TemplateTelescopeCompleteness.v`](TemplateTelescopeCompleteness.v) proves
completeness of the concrete `check_ctx_inst` walk from PCUIC instance
typing. A single fuel bound works in every converted ambient context, and
also for varying target telescopes related by conversion of the full contexts.
Instance typing is transported through that conversion, including local
definitions with different bodies and convertible recorded sorts.
Recovered indices extend a pair of convertible substitutions, allowing
later dependent domains and local definitions to use different annotations.
The returned indices compare with the source instance at the target telescope.
`cumul_ctx_inst_telescope_conversion` also transports comparisons of two
argument lists through converted telescopes, including local definitions.
The context insertion lemma lifts convertible arity indices past convertible
constructor arguments.

[`TemplateArityCompleteness.v`](TemplateArityCompleteness.v) proves completeness
of the first inductive-checking stage for erasures of completed PCUIC blocks
with one body. Context validity, sort validity and relevance are obtained
from `on_inductive`; recovered parameters and indices may have different
annotations. The usual freshness and universe conditions remain explicit.
`check_arities_complete_with_agreement` retains conversion of both the
parameter context and the full parameter-and-index context to the source.
`check_arities_typed_complete_with_agreement` obtains the same certificates
from `on_inductive` and also retains equality of the result sort.
[`PCUICArityContextTransport.v`](PCUICArityContextTransport.v) transports
context conversion through environment extension, universe instantiation
and insertion of an ambient local context. It also proves that rebuilding
nonempty arity blocks preserves the kernel's syntactic fixpoint and
cofixpoint well-formedness checks.
[`TemplateArityTransport.v`](TemplateArityTransport.v) applies these results
to the actual rebuilt arity environment. Source and recovered telescopes
remain convertible there at every consistent universe instance and under
every well-formed local context. The inductive-head typing and conversion
lemmas consume recursive certificates for the arguments and rebuild the
saturated head against the recovered declaration.

[`TemplateEnvCompleteness.v`](TemplateEnvCompleteness.v) proves completeness
of the declaration walk and global universe checks relative to complete
declaration callbacks. Its support predicate exposes the required transport
of declaration validity through every well-formed recovered prefix.

These results do not yet give completeness of the concrete inductive checker
or of the concrete checker for arbitrary supported environments. Constructor
checking accepts the exact annotated type directly, and also accepts a
rebuilt type with the same erasure after independently validating its
annotations. [`TemplateConstructorCertification.v`](TemplateConstructorCertification.v)
proves this certification complete for each well-typed candidate, with a
fuel bound independent of the original inferred annotations.
[`TemplateConstructorCompleteness.v`](TemplateConstructorCompleteness.v)
proves certification completeness from `on_constructor`.
It also obtains argument-context recovery and index-walk completeness
directly from `on_constructor`, for erased named constructor fields and the
source index telescope. Given the arity context, index recovery also checks
against independently recovered parameters, arguments and arity indices;
their context conversion certificates supply the required typing transport.
The named-input results use exactly the fields passed by `check_constructor`.
Certification also preserves the declaration's relevance.
[`PCUICConstructorType.v`](PCUICConstructorType.v) proves constructor type
formation directly from the declared arity, the recovered argument context,
and the recovered index instance. Parameters, arguments and indices may
contain local definitions. The constructor checker uses these certificates
when the recovered fields match the declared arity, so this path needs no
additional annotation-validation fuel. Its completeness theorem in
`TemplateConstructorCertification.v` holds at every fuel, uniformly in the
recovered fields satisfying those conditions.
[`TemplateConstructorReadback.v`](TemplateConstructorReadback.v) assembles
constructor type readback from parameter, argument and index adaptations.
The checker first compares the declared type's structure with the canonical
Template type assembled from those input fields. When they agree, field
certificates supply both typing and readback, without independently inferring
the complete constructor type. The general inference path remains available
for other input structures.
[`TemplateBlockReadback.v`](TemplateBlockReadback.v) proves that abstraction
followed by naming recovers every erased PCUIC term and constructor field,
including flattened applications and recursive blocks. Abstraction binds
self references at the declaration's universe instance; references at other
instances retain their explicit names and universes. The translated source
constructor satisfies the checker's readback relation and the structural
constructor-type check.
[`TemplateConstructorCertificationTests.v`](TemplateConstructorCertificationTests.v)
checks acceptance of convertible annotations and rejection of invalid
annotations with the same erasure, and checks that field-based certification
accepts the declared conclusion sort and rejects a wrong sort.
[`TemplateConstructorCheckingCompleteness.v`](TemplateConstructorCheckingCompleteness.v)
combines argument and index recovery with structural certification to prove
completeness of `check_constructor` and the complete constructor-list walk
in a matching source arities environment, with one shared recovery fuel.
Its `check_typed_body_constructors_complete` theorem obtains the arity
context, sort and relevance from `on_ind_body`; it needs no explicit
instantiation equalities, erasure-agreement assumption or extra certification
fuel bound. [`PCUICAbstractUniverseIdentity.v`](PCUICAbstractUniverseIdentity.v)
proves that a declaration's abstract instance is consistent and preserves
well-formed sorts, terms and contexts, including cached annotations.
The `abstract_arities_metadata` lemma supplies the required lookup and
instantiation identities for both source and rebuilt arity declarations.
[`PCUICArityTypingTransport.v`](PCUICArityTypingTransport.v) proves simultaneous
transport of all typing and conversion derivations between converted temporary
arity blocks. Its assumptions are telescope conversion, well-formedness,
unchanged result sorts and universes, and explicit guard compatibility.
[`TemplateArityStageCompleteness.v`](TemplateArityStageCompleteness.v) connects
this theorem to the certificates returned by `check_arities`.
`check_recovered_constructor_complete` and `check_recovered_constructors_complete`
then prove checking completeness in the actual recovered arity environment,
with one shared fuel bound for the constructor list of a fixed recovered block.
No independent inference of the complete constructor type is needed.

`arity_guard_compatibility` is the explicit compatibility hypothesis for the
abstract guard across rebuilt environments. The existing `guard_extends` law
requires exact lookup agreement. `TemplateArityGuardAnnotations` now derives
this change of environment from recovered skeletons and the new guard contract.
The constructor completeness theorems with `with_agreement` retain conversion
of every recovered argument context. Their success-only counterparts are
corollaries. [`TemplateConstructorSortCompleteness.v`](TemplateConstructorSortCompleteness.v)
uses that agreement to preserve the singleton-elimination tests and constructor
universe bounds. `checked_constructor_sort_check` applies this result to the
exact universe list produced by `cstrs_univs`.
[`TemplateProjectionFieldCompleteness.v`](TemplateProjectionFieldCompleteness.v)
recovers field names from the constructor certificates and proves acceptance
of both projection construction and metadata validation. Projection types,
sorts and relevance satisfy their equations by construction; the source
record supplies the field names, constructor count and absence of indices.

[`PCUICPositivityPreservation.v`](PCUICPositivityPreservation.v) proves that
block absence is preserved by lifting, substitution, universe instantiation
and context smashing. Positivity transports between blocks with the same
universes and recursive argument counts. It also survives rebuilding telescope
names and sort caches when the declaration types and values stay unchanged,
including telescopes containing local definitions. Computational weak-head
reduction also preserves positivity of an entire constructor telescope: it
eliminates leading lets, while products and inductive heads cannot step.
`positive_constructor_telescope_field_reannotation` additionally permits arbitrary
changes to the types of local definitions: positivity substitutes their values
and discards those annotations. Assumption types and definition values must
still agree.
[`TemplatePositivityPreservation.v`](TemplatePositivityPreservation.v) derives
the recursive argument counts from parameter and index recovery readbacks,
for the completed block assembled by the checker. Recovered parameters need no
exact field agreement: their typing certificates and freshness supply closure
and occurrence absence, while readback preserves the positions of assumptions
and definitions. The readbacks remain squashed, as in the recovery certificates.
`rebuilt_checked_constructor_fields_positivity_complete` obtains source closure
and positivity from the completed constructor certificate, and target closure
from the recovered typing certificate. Its conclusion uses recovered indices.
Argument fields and indices must preserve their computational structure;
hidden annotations and declaration sorts may change.

[`PCUICPositivityAnnotations.v`](PCUICPositivityAnnotations.v) proves this
transport for recursive arguments and complete constructor types. Its
`annotation_skeleton` replaces erased caches with closed placeholders while
retaining term constructors and binding structure. It commutes with lifting
and substitution, so the proof handles local definitions even when their
values contain recursive occurrences. `same_annotation_fields` applies this
relation to argument telescopes, and `positive_canonical_annotation_transport`
also transports the conclusion indices and the block's arity metadata.
[`PCUICPositivityAnnotationsTests.v`](PCUICPositivityAnnotationsTests.v) checks
recursive local definitions, rebuilt index caches, and rejection of visible
recursive occurrences in indices. These are syntactic positivity regressions,
not annotation-recovery completeness tests.

Application recovery normalizes both hidden domain and codomain caches before
constructing an application. `normalize_cache_products` reduces its head and traverses nested
product domains and codomains with traversal depth taken from the source cache's
syntax size. The pass runs on typed terms (`typed_term`), which is what lets
its head reducer run without a bound, so no fuel limits the number of explicit
product binders traversed. Every returned cache
carries typing, conversion from its input at the same sort, and weak-head
normality. Product congruence certifies the function at the rebuilt product;
its subject and Template erasure are preserved. Lambda and let recovery also
normalize the inferred result type before storing it as a hidden cache,
retyping the unchanged body by the certified conversion.
[`PCUICPositivityRecoveryTests.v`](PCUICPositivityRecoveryTests.v) checks that
recovery removes an unused `let z := I in Type` from a domain or codomain,
including one nested under a product, and that the recovered applications pass
positivity. The domain example uses a local definition whose type annotation
contains the let; positivity substitutes the definition before checking its
uses.
[`TemplateEtaSPropTests.v`](TemplateEtaSPropTests.v) also checks quoted inductive
declarations with these application types and lambdas in constructor indices
through the environment checker. It also checks caches whose assigned types
contain an unused let underneath one or two inductive argument layers, and
local definitions whose declared types retain recursive occurrences inside
irrelevant proof indices. For a local reference, recovery follows definition
aliases and reads the principal type of the resulting value, retaining the
reference as its subject. The traversal is bounded by the context length and
does not depend on the shallow head budget. Uniqueness of typing certifies
this choice of type. Tests also cover a zero head budget and multiple aliases.

[`PCUICLocalDefinitionHead.v`](PCUICLocalDefinitionHead.v) proves the alias
traversal exhausts all local definition references at that bound, that larger
bounds give the same result, and that typing and conversion are preserved.
For typed input, the principal-type reading succeeds. The traversal also
preserves absence when the local definition values satisfy the body invariant.

[`PCUICCacheArguments.v`](PCUICCacheArguments.v) supplies certified reduction
through product domains/codomains, application caches/subjects/arguments, and
nested inductive or constructor arguments. The dependent telescope proof
compares each rebuilt argument at its original assigned type. Annotation
recovery instantiates the reducer with the concrete shallow evaluator and
exposes the head again after rebuilding a neutral cache. The root retains its
typing, conversion and weak-head normality certificates.

[`PCUICCacheAbsence.v`](PCUICCacheAbsence.v) proves absence preservation for
the concrete shallow evaluator and the recursive cache pass. The invariant
concerns unfoldable local and constant bodies; assumption types may contain
the recursive block. Assumption-only contexts satisfy the local invariant
without restrictions on their types. For typed inputs, reduction soundness
also supplies closedness, so the full `no_block_occ` test is preserved.
The pass preserves both `positive_cstr_arg` and `positive_cstr`, for every
traversal depth and every head reducer that computes what `reduce_head`
computes at some fuel (`principal_cache_head_fuel` gives this for the
checker's reducer) under these invariants. A head step of the pass is a
positivity step (`shallow_positivity_step`). Reducing the children of a term
that is positive only after reduction needs confluence, which the annotated
syntax does not have; it is the open statement
`CacheChildrenReducedPositivityStatement`. The proof includes
products and recursive inductive heads with dependent argument telescopes.
`rebuilt_block_preserves_reduced_constructor` transports that result to the
block assembled from recovered arities. Its checker completeness corollary
supplies eventual acceptance of the reduced source constructor. Identifying
that constructor with the output of annotation recovery remains necessary
for the general recovery theorem.

[`PCUICFreshAbsence.v`](PCUICFreshAbsence.v) derives the body invariant for
constants from prefix well-formedness and freshness of the new block's name.
It proves absence of that name in typed subjects and local contexts, including
case metadata. `TemplatePositivityPreservation` applies this to inferred terms,
their types and recovered arity contexts. The reduced-constructor theorem for
the source arity environment therefore requires no separate assumption about
constant bodies.

[`PCUICPositivitySubstitution.v`](PCUICPositivitySubstitution.v) proves
positivity preserved when the values substituted for local definitions are
replaced by values with the same annotation skeletons. Positivity reduces, so
the values cannot change freely: `x I` is positive under `x := fun X => X` and
not under `x := fun X => X -> False`.
`rebuilt_block_preserves_constructor_value_replacement` instantiates it.

[`PCUICPositivityPrefix.v`](PCUICPositivityPrefix.v) keeps the shape facts about
a telescope that the annotation transport uses. Transport through a reannotated
parameter telescope is `positive_canonical_parameter_reannotation` in
`PCUICPositivityAnnotations`, across equal skeletons.

The remaining reduction statements are collected in
[`TemplatePositivityOpenStatements.v`](TemplatePositivityOpenStatements.v) and
[`PCUICPositivityOpenStatements.v`](PCUICPositivityOpenStatements.v). These include
replacement of a saturated inductive's arguments by arbitrary block-free
arguments and positivity of recursively reduced cache children. Actual annotation
recovery no longer requires a separate positivity transport hypothesis: its
computational structure is preserved once recovery has enough fuel.

The kernel occurrence test ignores annotations removed by PCUIC-to-Template
translation: application caches, lambda codomains, let result types, projection
parameters, and case indices and context declarations. It still inspects visible
binder types, predicate return terms, branch bodies, and recursive definitions.
[`PCUICToTemplateOccurrence.v`](../../template-pcuic/theories/PCUICToTemplateOccurrence.v)
proves `no_ind_occ_trans` and `no_ind_occ_erasure`: equal Template erasures imply
equal occurrence tests. `typed_erasure_preserves_block_absence` combines this
invariant with a recovered typing certificate to obtain the kernel's closed
block-absence condition. `application_cache_positivity` certifies arbitrary
changes to a well-typed application's hidden caches, without occurrence
constraints on those caches. `erasure_preserves_index_absence` transports that condition
across erased index lists whose recovered terms are closed.

The recovery regressions accept applications whose erased caches contain the
recursive block, including an unused let in a copied domain or codomain. Visible
negative occurrences remain rejected by the positivity checker.

[`TemplateRecoveryOccurrence.v`](TemplateRecoveryOccurrence.v) proves occurrence
preservation for the executable inference algorithm by induction on its fuel,
including applications, cases, projections, fixpoints, cofixpoints, and head eta
expansion. In an arity environment, prefix validity and freshness supply the
required absence of the recursive block in other global heads' telescopes.
The returned typing certificate supplies closure. Neither equal erasures nor
computational-structure agreement with the returned term is required.

[`TemplateRecoveryPositivity.v`](TemplateRecoveryPositivity.v) uses this invariant
to prove positivity of recovered nonrecursive arguments and saturated recursive
inductive arguments, and of saturated constructor conclusions. The argument
completeness theorems provide uniform inference bounds over converted contexts;
the recursive-head theorem derives success of the argument walk from typing
completeness. These results apply to actual inference results.

[`TemplateRecursiveAliasPositivity.v`](TemplateRecursiveAliasPositivity.v) proves
positivity of recovered direct aliases, including recursive values:
`let T := I args in T`. The proof follows inference and checking of the value
and inference of the reference body. `constructor_alias_recovery_uniform` and
`argument_alias_recovery_uniform` combine the value and whole-term completeness
bounds over converted contexts, for conclusions and recursive arguments.
It requires no absence or annotation-agreement condition on the recursive value.
[`TemplateRecursiveAliasPositivityTests.v`](TemplateRecursiveAliasPositivityTests.v)
checks actual inference followed by positivity checking for a direct alias, a
cast around its value, and nested aliases. A negative recursive argument is
rejected after alias expansion. The nested computation is a regression; the
uniform theorem above concerns direct aliases.

[`PCUICRecursiveSubstitution.v`](PCUICRecursiveSubstitution.v) defines the
value relation `positive_value_replacement`: occurrence tests agree, and
positivity of an open body is preserved when the value substituted into it
changes. `skeleton_value_replacement` proves it for values with equal
skeletons; for saturated inductive values it is
`SaturatedValueReplacementStatement`.

`TemplateRecoveryPositivity.saturated_recovery_value_replacement` derives this
relation from the executable saturated recovery result. The constructor and
argument substitution corollaries apply it to arbitrary open bodies.
[`PCUICRecursiveSubstitutionTests.v`](PCUICRecursiveSubstitutionTests.v) checks
positivity of a reconstructed nested let and product telescope. A recursive alias
used as a conclusion index remains rejected. These are kernel positivity tests;
the executable alias regressions above exercise inference.

[`PCUICGlobalTelescopeClosure.v`](PCUICGlobalTelescopeClosure.v) proves that
inductive and constructor telescopes from valid declarations are closed.
Eta readback now records that property; it is derived from environment validity
in both declarative recovery and executable recovery.

[`TemplateRecoveryVariables.v`](TemplateRecoveryVariables.v) proves variable
preservation for the full readback relation, including cases, fixpoints,
cofixpoints, and eta expansion. Consequently every inferred or checked subject
uses only variables permitted by its input's computational syntax. Hidden
annotations are ignored by the variable test. Closed eta telescopes introduce
no external variables.

[`PCUICSubstitutionSupport.v`](PCUICSubstitutionSupport.v) characterizes the
occurrence conditions needed for substitution using a mask of permitted
variables. [`TemplateRecoverySubstitution.v`](TemplateRecoverySubstitution.v)
combines this with occurrence preservation: if substituting the source values
leaves a body free of the recursive block, substituting replacement values into
the inferred or checked body preserves that absence. This applies to arbitrary
bodies without equal erasures or matching annotation skeletons. Only preservation of absence is required of replacement values; equality of
occurrence flags is unnecessary.
The closed variant obtains closure from the returned typing certificate.
[`TemplateRecoveryVariablesTests.v`](TemplateRecoveryVariablesTests.v) checks
unused and used recursive aliases, erased caches, and variable preservation
through eta expansion.

[`TemplateRecoveryBinders.v`](TemplateRecoveryBinders.v) composes these results
through actual product and let recovery calls. Product domains use the recovered
occurrence certificate; let bodies are recovered with the source alias and then
transported to the recovered value. The let body can have a different annotation
skeleton. Their value-transport premises concern only the actual recovered body,
at substitution depth zero in the enclosing context. Product domains and
nonrecursive substituted bodies use preservation of occurrence absence. The
let theorem derives that preservation directly from the actual value recovery
call, with no replacement hypothesis. A separate theorem handles arbitrary bodies whose substituted source
is nonrecursive, even when the bound value contains the recursive block. Direct
alias recovery now uses the general let shape theorem.

[`PCUICInstantiationSupport.v`](PCUICInstantiationSupport.v) extends occurrence
support to simultaneous substitutions. [`PCUICPositivityInstantiation.v`](PCUICPositivityInstantiation.v)
proves positivity transport through products and lets under
`positive_recovery_substitution`. These substitutions start from identity,
extend under a binder, lift their values, or substitute a recovered let value.
The substitution relation is parameterized by a relation on replacement values;
each let extension requires a witness from that relation. Pointwise positivity
observations alone cannot introduce arbitrary replacement functions.

[`TemplateRecoverySkeleton.v`](TemplateRecoverySkeleton.v) proves structure
preservation for applications, binders, projections and saturated global heads.
[`TemplateRecoveryCaseSkeleton.v`](TemplateRecoveryCaseSkeleton.v) transports
predicate and branch bodies under their reconstructed contexts.
[`TemplateRecoveryRecursiveSkeleton.v`](TemplateRecoveryRecursiveSkeleton.v)
handles recursive definition types and bodies.
[`TemplateRecoverySkeletonCompleteness.v`](TemplateRecoverySkeletonCompleteness.v)
combines these lemmas: for every well-typed PCUIC source, all sufficiently large
recovery runs preserve its computational annotation skeleton. One bound works
uniformly in every context convertible to the source context. Fully applied
source global heads take the saturated recovery path at that bound, so the
algorithm's eta-expansion path is not needed in this theorem.

[`TemplateRecoveryInstantiation.v`](TemplateRecoveryInstantiation.v) combines
this result with inference completeness and positivity transport across equal
skeletons. `constructor_recovery_uniform_positive` and
`argument_recovery_uniform_positive` supply successful recovery, declarative
conversion and positivity. They require neither the former nonspine substitution
hypothesis nor a global telescope occurrence hypothesis. Positivity's reduction
rules are handled by the existing skeleton simulation.

`rebuilt_constructor_recovery_uniform_positive` then transfers positivity to the
completed block's recovered arity metadata using the certified argument counts.

`TemplateFieldRecoverySkeleton` proves that context and index-argument recovery
preserve computational structure. `TemplateArityRecoverySkeleton` applies this
to the parameters and indices returned by `check_arities`.
`check_constructor_fields_complete_with_skeleton` and
`TemplateConstructorRecoverySkeleton` connect the invariant to the fieldwise
constructor checker, including local definitions, and prove agreement of the
assembled constructor types.

`PCUICPositivityUniformCompleteness` gives one positivity-checking bound for
all closed terms with the source constructor's computational structure. The
bound also allows the completed block's annotations to vary, provided its
universe declaration and recursive arity counts agree. This uniformity matters:
recovery and positivity checking use the same fuel, so a separate bound for
each recovered result would not suffice.

`TemplateRecoveredPositivityCompleteness.check_rebuilt_block_positivity_complete`
combines constructor recovery and positivity checking at one fuel bound for the
whole constructor list, in a fixed recovered arities environment. It obtains
source positivity from `on_constructor` and the completed block's arity counts
from the recovery readbacks. No additional positivity assumption is required.
`TemplateRecoveryStability.infer_template_stable` proves that the complete
recovery certificate is unchanged above a syntax-derived fuel bound, for any
raw term and local context. It covers cases, fixpoints and cofixpoints, and does
not require the raw term to be typable. `TemplateArityStability.check_arities_stable`
lifts this equality through parameter and index recovery to the entire arity
certificate, including its environment and well-formedness proof.

`check_arities_typed_skeleton_fixed` chooses one successful certificate for all
fuel above that bound, retaining conversion and computational-structure evidence.
`check_rebuilt_block_positivity_complete_with_arities` then combines arity
recovery, constructor recovery and positivity checking at one shared fuel bound,
under the existing typing and guard-compatibility hypotheses. It takes the arity
certificate's success at the syntax bound, supplied by the fixed-certificate
result. Certificate equality is proved directly, with no new axiom introduced.

[`TemplateConstantStability.v`](TemplateConstantStability.v) fixes the complete
constant-checking certificate above `recovery_constant_depth`, the maximum
recovery depth of its type and optional body. `check_constant_typed_fixed`
combines this stability with typed completeness and retains the recovered
constant's semantic agreement with its source. These results use the same
guard annotation contract as constant completeness.

`check_constant_prefix_stable` lifts stability through the tail-first declaration
walk for prefixes containing only constants, including the recovered declarations,
well-formedness proofs and readbacks. Its bound is the maximum constant depth
in the prefix. `check_template_constant_environment_stable` gives the corresponding
equality for the bounded environment checker, without requiring raw typability.
`check_template_constant_environment_eventually_fixed` retains any additional
completeness evidence while choosing one successful environment certificate.
These results fix the recovered prefix across fuel changes.

[`TemplateConstantEnvironmentCompleteness.v`](TemplateConstantEnvironmentCompleteness.v)
now supplies semantic validity transport for constant-only source environments.
`check_constant_environment_typed_complete` proves successful bounded checking
at every fuel above the maximum declaration recovery depth, retaining semantic
agreement between the source and recovered declarations.
`check_constant_environment_unbounded_complete` proves that the public search
is defined. Both start from a well-formed source environment containing only
constants and use the current backend's existing universal guard-acceptance
argument; they assume no recovered-prefix validity callback.

[`PCUICConstantEnvironmentTransport.v`](PCUICConstantEnvironmentTransport.v)
transports typing and conversion derivations through convertible constant
replacements while preserving inductive declarations exactly.
[`TemplateConstantEnvironmentAgreement.v`](TemplateConstantEnvironmentAgreement.v)
constructs its finite declaration-agreement evidence from retained constant
comparisons, including universe instantiation and weakening. Squashed
comparisons are unpacked within Prop-valued completeness goals rather than
eliminated into arbitrary Type-valued data.

[`TemplateInductiveCompleteness.v`](TemplateInductiveCompleteness.v) now proves
`check_inductive_at_typed_complete`: a typed, translated singleton block with
completed elimination permission succeeds at every sufficiently large fuel.
It requires the core `GuardCheckerCorrect` specification, alongside the
usual well-formedness, normalization, injectivity and resource assumptions.
`check_inductive_at_complete_from_fixed_arities` provides the corresponding
result for an already fixed arity certificate.

[`PCUICGuardCondition.v`](../../pcuic/theories/PCUICGuardCondition.v) includes
two annotation-invariance fields in `GuardCheckerCorrect`:
`guard_term_reannotation` and `guard_environment_reannotation`. Acceptance must
survive equal computational skeletons of recursive definitions and global
lookup agreement modulo declaration skeletons. The syntax-only views live in
[`PCUICAnnotationSkeleton.v`](../../pcuic/theories/Syntax/PCUICAnnotationSkeleton.v),
so the core specification does not depend on SafeChecker.

[`PCUICGuardAnnotationInterface.v`](PCUICGuardAnnotationInterface.v) derives
`guard_annotation_lookup_from_declarations` from matching names and declaration
skeletons across prefixes. The declaration view retains computational terms,
universes, names, relevance, recursivity, argument counts, elimination permissions
and projection metadata, while normalizing reconstructible caches and recorded
sorts. `guard_annotation_checks` combines the core annotation law with context
transport and proved syntactic-check transport.

The separate `GuardAnnotationInvariant` class has been removed. Recovery APIs
use `GuardCheckerCorrect`, a class hypothesis that now states the stronger
specification. There is no standalone axiom; verifying
a concrete guard requires proving these fields as well as the existing laws.
The temporary unchecked backend still uses `TemplateQuoteCheck.assumed_guarded`
to justify its always-accepting decision procedure. Annotation transport no
longer relies on that backend assumption. `PCUICUncheckedGuardAnnotations.v`
remains as a compatibility import, without a separate annotation instance.

[`TemplateAnnotatedTypingCompleteness.v`](TemplateAnnotatedTypingCompleteness.v)
proves `annotated_erasure_inference_complete`: uniform reconstruction and
computational-skeleton preservation together by induction on typing, including
cases, projections, fixpoints, cofixpoints and type conversion. It uses explicit
child reconstruction/skeleton evidence from
[`TemplateJointRecoverySkeleton.v`](TemplateJointRecoverySkeleton.v) and
[`TemplateRecursiveAnnotationCompleteness.v`](TemplateRecursiveAnnotationCompleteness.v).
This avoids the circular dependency in the earlier, separate completeness and
skeleton proofs. The typed declaration, positivity and unbounded-term APIs use
the joint proof through `typed_erasure_inference_complete_guard` and
`typed_recovery_skeleton_guard`.

[`TemplateArityGuardAnnotations.v`](TemplateArityGuardAnnotations.v) proves
that recovered parameter/index skeletons identify the guard views of the source
and recovered arities. The environment obligation then derives
`arity_guard_compatibility`; callers of `check_inductive_at_typed_complete`
no longer supply it separately.

The legacy `annotation_recursive_compatibility` premise remains on the
arbitrary-annotation-derivation API. It cannot follow from readback alone:
[`TemplateRecursiveCompatibilityTests.v`](TemplateRecursiveCompatibilityTests.v)
exhibits a saturated inductive result and an ordinary application with identical
erasures but different `check_one_cofix` results. The new typed-erasure path does
not use that premise. [`PCUICRecursiveSkeleton.v`](PCUICRecursiveSkeleton.v)
proves the appropriate positive result: computational skeleton equality preserves
`check_one_fix`, `check_one_cofix`, `wf_fixpoint` and `wf_cofixpoint`, including
product/let decomposition, context smashing and substitution of local definitions.

General mixed-environment completeness still needs semantic validity transport
across recovered inductive declarations, including repairs to canonical case
contexts. The constant-only environment theorem above discharges prefix validity
for its stated domain. The guard environment law alone does not transport
arbitrary typing or conversion derivations through changed inductive annotations.

[`PCUICCaseCacheRepair.v`](PCUICCaseCacheRepair.v) defines a deterministic
replacement of declaration-derived case caches, preserving names, lengths,
exact Template readback and computational skeletons. It commutes with lifting,
term substitution and universe instantiation and is idempotent. Its totality
includes malformed terms; typing preservation is still to be established.
[`TemplateContextErasureCoherence.v`](TemplateContextErasureCoherence.v) proves
conversion of any two well-formed contexts with equal Template readback, using
a common successful context reconstruction.
[`TemplateEnvironmentConversionTransport.v`](TemplateEnvironmentConversionTransport.v)
transfers conversions between independently typed endpoints across identical
Template views, and derives retyping and assigned-type replacement under equal
readback. [`TemplateErasureTelescopeTransport.v`](TemplateErasureTelescopeTransport.v)
transports argument typing hypotheses along erased dependent telescopes, including
let definitions. These results support the remaining cross-environment typing
proof. Exact erased-environment agreement is not established for arbitrary
recovered prefixes: case recovery can change inversion indices.

[`PCUICCaseAnnotationSkeleton.v`](PCUICCaseAnnotationSkeleton.v) supplies the
syntax transport for canonical predicate and branch contexts across matching
guard-normalized blocks. It commutes context skeletons with instantiation,
substitution, parameter-let expansion and renaming, then proves motive and branch
result-type skeleton agreement using application spines and iterated
abstractions. `skeleton_case_type` separately requires matching index skeletons:
the case-term skeleton drops indices, but its result type uses them. These
theorems have no typing or conversion premises; semantic typing transport is
still required for the mixed-environment theorem.

The assembly retains the recovered constructors' field conversions as well as
their positivity. `recovered_block_metadata_complete` derives successful
projection generation, elimination-sort checking and projection-field checking
from source typing and those conversions. `check_block_second_finish` follows
the remaining implementation branches and produces the certified block.

[`PCUICPositivitySimulation.v`](PCUICPositivitySimulation.v) proves that every
positivity step, and every finite positivity reduction, is preserved by
simultaneous substitution. The proof includes the fixpoint relevance check and
the declaration context used by iota. Annotation skeletons also commute with
instantiation, so substitutions with matching computational skeletons preserve
both positivity reduction witnesses and argument/constructor positivity.

[`PCUICPositivitySimulationTests.v`](PCUICPositivitySimulationTests.v) proves why
the weaker `positive_value_simulation` condition cannot justify substitution
into arbitrary applications: it relates identity to `fun X => X -> X`, but their
applications to the recursive inductive have different positivity. The
substitution relation therefore requires an explicit replacement witness in
addition to this pointwise condition. The actual recovery theorem instead uses
the proved uniform computational structure invariant.

The singleton-block assembly and arity/constructor fuel-bound mismatch are
resolved under the stated compatibility hypotheses. Completeness of the whole
environment checker still requires validity transport through recovered global
prefixes. The generic callback conditions have not been added to
`environment_resources` or postulated as axioms.

`annotation_normalization_function` includes a head evaluator for types whose
sort is not yet known. It searches for successful head-evaluation fuel using
`rocq-partial`; the existential sort witness is used only in the propositional
termination proof. The sort reader therefore need not recursively read the
type of a type before normalizing it. `read_type_sort_total` proves the reader
succeeds at every shallow budget, including zero. `SortReaderComplete` is a
proved property, with no separate hypothesis in annotation completeness or
metadata-validation settings.

[`TemplateSortReaderTests.v`](TemplateSortReaderTests.v) checks an identity
whose type parameter is declared at a transparent alias for `Set`, using a
zero shallow budget. [`TemplateEtaSPropTests.v`](TemplateEtaSPropTests.v) checks
function eta, primitive-record eta, and dependent transport using equality in
`SProp` with elimination into `Set`.
