# Nested inductive set model continuation plan

The general nested-inductive set model is **not finished**. The next milestone
is a model-extension theorem for arbitrary eligible checked blocks, with the
mutual signature and its obligations derived from the source certificates.
The existing consistency theorem's `only_supported` fragment has not yet been
extended. See [README](README.md#nested-inductives-semantic-mutualization) for
the detailed inventory and limitations of the existing results.

## Observation-based mutualization (current continuation)

Work resumed from `db42904ce` on `nested-inductive-set-model`, after the user
stopped the other agent. The active approach is to index auxiliary families by
nonrecursive **observed values**, rather than strengthen typing into a pruned
capture context. The old pruning results remain available; their missing
forward-typing lemma is not used by the new construction.

New registered and kernel-checked results:

- `NestedObservationMutual.v`: least-fixed-point transport along an observation
  map, using universal fibres for the backward direction. Neither injectivity
  nor surjectivity is required. The coupled theorem relates the original nested
  main/container predicates to the observation-indexed mutual fixed point.
  The operator commutation premise must still be derived for each source
  construction; the theorem is not itself an automatic signature extractor.
- `NestedObservationMutualTests.v`: recursive calls change a discarded capture;
  the map is noninjective and nonsurjective, and unreachable target indices may
  contain junk. This tests both directions without requiring a chosen inverse.
- `NestedObservedEncodingTests.v`: direct kernel-checked mutual encoding of
  `Box (f 0 * Source)` into `CopyBox (f 0)` and `CopyPair (f 0)`, with both
  round-trip identities. It retains `f 0` at its original use site.
- `ModelNestedObservedCapture.v`: the recursive primitive-projection shape has
  an observation-indexed mutual construction, derived monotonicity and universe
  bounds, exact source-style constructor values, and induction. Main values
  form a small set in `V (S n)`; each observed auxiliary fibre remains small in
  `V n`. No source/copy typing in a pruned context is assumed.
- `ModelNestedProjectionMutual.v`: instantiates that model with the actual
  `ngp_*` capsule/family/outer/tree metadata. It proves their constructor-value
  descriptions, the original source operator equation, a small set fixed point
  of the original tree constructor denotation, equality of membership with the
  observed mutual predicate, and induction over the original recursive record
  payload. The local semantic environments change type lookup only; this is
  not yet a completed global environment soundness theorem.

This establishes the value-based route for the non-prunable recursive
primitive-projection example and supplies the reusable fixed-point bridge.
It does **not** finish arbitrary eligible nested blocks, extend `only_supported`,
or integrate consistency. Next derive observation tables/child transports and
bounds from general checked source expansions, then combine their signatures
and connect constructor/case interpretations to the existing global model.
Do not replace those derivations with assumed factorization, bounds, or typing
of generated declarations. Preserve the primitive-projection example.

Validation uses focused dev-Rocq setmodel targets, including the existing source
capture and computed-observation fixtures; no root `make all`, checker edits,
new admissions/axioms, or additional normalization/accessibility premises.

All five new modules and the existing computed-observation/source-capture
targets passed. Build coverage accounts for 878 sources; `git diff --check`
passes. Assumption audits close the generic fixed-point bridge and both direct
encoding round trips under the global context. The semantic model theorems use
only the existing `IZFU` interface, plus existing primitive types when source
AST metadata is involved. No new axiom or admission declarations were added.

## Earlier checkpoint (historical)

- Branch: `nested-inductive-set-model`.
- Last proof commit: `4303834b9`, typed generic checking and semantic opening.
- Public checker repair: `1ec251b50`, Rocq-style handling of nonuniform
  parameters. It instantiates uniform parameters and inspects nonuniform
  parameters abstractly, retaining typed abstraction and SProp proof opacity.
- The working tree was clean before this documentation handoff. No proof work
  was added after `4303834b9`.

The source reference is Lamiaux, Forster, Sozeau, and Tabareau,
[*Nested Inductive Types: Justified and Usable Nested Inductive Types in Lean
and Rocq*](https://doi.org/10.1145/3808322), especially section 3.1. The
[author manuscript](https://hal.science/hal-05366368v2/document) and
[artifact](https://github.com/thomas-lamiaux/nested-eliminators) are available.
The artifact states additional recursive-reference exclusion conditions
(`rc_notin`) and disables guard checking in parts of its formalization. Treat
it as a reference; importing its code does not supply a checked proof here.

## Constraints

- Target the general eligible fragment, beyond the rose-tree example. Preserve
  the current consistency theorem's ordinary restrictions and assumptions.
- Preserve container-style nesting and ordinary non-nested positivity. Any
  additional acceptance restriction requires an explicit explanation and user
  decision; do not silently narrow the target to make a proof succeed.
- Do not add axioms, admissions, normalization/accessibility hypotheses, fuel,
  or disabled kernel checks. Preserve `direct_kernel_assumptions`.
- Do not reduce SProp proof bodies. Uniformity compares types and then uses
  proof irrelevance; typed abstraction and its fallback remain proof opaque.
- Do not modify or build `UntypedSafeChecker`. An existing loadpath is harmless.
- Distinguish completed-execution soundness from checker termination, and
  conditional signature theorems from construction of a signature for every
  accepted source block.

## Ordered plan and completion gates

1. **State the model-extension target precisely.** Start with a modeled prefix,
   a checked new block, and its typed-generic positivity certificate. Specify
   the retained ordinary support restrictions and universe conditions. The
   conclusion should construct the extended model and its required laws.
   The public checker has an ordinary fast path: its current policy theorem
   returns either ordinary acceptance or nested acceptance with typed-generic
   certificates. Account for both paths in the final integration.

2. **Settle capture feasibility before extending downstream proofs.** Derive
   the capture invariant needed by the encoding from the source certificates.
   Scope, exact renaming restoration, semantic projection, and partial
   renaming are already proved; nonrecursive capture feasibility and general
   forward typing strengthening are not. In particular, prove that every
   retained capture can be represented without circular index typing. Either
   establish the implication from the accepted criterion or produce an
   accepted counterexample and identify the precise additional restriction
   needed. Do not assume the paper's `rc_notin` premises follow automatically.

3. **Construct the semantic mutual signature.** Use finite certificate
   expansion to allocate original and specialized families, nonrecursive
   constructor data, recursive positions, and child-family references.
   Resolve residual active symbolic names, including occurrences inside
   fields classified as closed relative to the original owner. Prove
   correspondence between each copy and its original container. Use per-fibre
   bounds for large administrative indices; a captured type may live above the
   constructor-value universe. If a well-typed PCUIC mutual block is required
   by the chosen route, prove its typing too: record emission alone supplies
   neither typing nor positivity.

4. **Derive the signature obligations.** Prove monotonicity, smallness of
   nonrecursive data and child domains, valid child indices, constructor
   extensionality/injectivity, and the required independence properties from
   checked source typing and capture feasibility. Remove these obligations
   from the caller's premises in the final theorem. The existing W-bound
   machinery already handles signatures once these facts are supplied.

5. **Construct the families and prove their interpretation.** Apply mutual
   fixed-point equivalence and the W-bound construction. Show specialized
   families interpret the original containers at the new families. Connect
   the local opening equations to the whole source operator; prove constructor
   membership, case computation, and the supported elimination principles.
   Account for administrative parameter erasure in constructor values.

6. **Integrate and validate.** Extend the supported-declaration/model interface
   and derive environment-model extension and the corresponding consistency
   corollary. Regress ordinary declarations, nested/repeated lists, captured
   `All`, dependent captures, safe nonuniform parameters, and SProp uniformity;
   retain rejection of the unsafe nonuniform example. Audit assumptions of
   the final theorem, in addition to compilation and executable regressions.

Completion means the final theorem has no caller-supplied capture-feasibility,
generated-typing, signature-bound, or semantic-correspondence premises. Its
ordinary support restrictions must be stated. Step 2 is the immediate task.

## Proof entry points

| Area | Files and established boundary |
| --- | --- |
| Production certificates | [NestedTypedGenericEnvironment.v](theories/NestedTypedGenericEnvironment.v), `nested_kernel_environment_typed_policy`; [NestedTypedGenericBlockChecking.v](theories/NestedTypedGenericBlockChecking.v), `template_nested_typed_generic_checked_block_sound`. These reflect the repaired typed worker, rather than the separate raw generic validator. |
| Finite expansion | [NestedGenericPositivity.v](theories/NestedGenericPositivity.v) and [NestedGenericExpansion.v](theories/NestedGenericExpansion.v). Shared relations are parameterized by abstraction evidence; reduction and typed-comparison aliases coexist. Successful certificates expand structurally without a checker-termination premise. |
| Capture planning | [NestedCapturePruning.v](theories/NestedCapturePruning.v), [NestedCaptureRenaming.v](theories/NestedCaptureRenaming.v), [NestedCaptureTyping.v](theories/NestedCaptureTyping.v), [NestedCaptureOpening.v](theories/NestedCaptureOpening.v), [ModelCaptureContext.v](theories/ModelCaptureContext.v). Forward general typing strengthening and removal of required recursive captures are not proved. |
| Candidate construction | [NestedGenericCompilation.v](theories/NestedGenericCompilation.v), [NestedGenericLexicalCaptures.v](theories/NestedGenericLexicalCaptures.v), [NestedMutualDeclarations.v](theories/NestedMutualDeclarations.v), [NestedMutualTyping.v](theories/NestedMutualTyping.v). Emission, numbering, metadata, and conditional typing are proved. Audit which clients still use reduction-specialized certificates. |
| Comparison semantics | [ModelNestedComparisonAbstraction.v](theories/ModelNestedComparisonAbstraction.v), [ModelNestedComparisonGenericObservation.v](theories/ModelNestedComparisonGenericObservation.v), [ModelNestedComparisonRecursiveOpening.v](theories/ModelNestedComparisonRecursiveOpening.v). Uniformity uses conversion soundness, including proof irrelevance. Abstraction evidence lives at the container's abstract universes and is transported by [PCUICNestedPositivityComparisonInstance.v](../safechecker/theories/PCUICNestedPositivityComparisonInstance.v). |
| Recursive opening | `nested_comparison_recursive_application_opening` in the preceding module operates under a candidate recursive interpretation. Candidate-family invariance/smallness remain premises; it does not assume the new family already satisfies its completed model equation. |
| Signature and bounds | [ModelNestedTelescopeSignature.v](theories/ModelNestedTelescopeSignature.v), [ModelNestedTypedReconstruction.v](theories/ModelNestedTypedReconstruction.v), [ModelNestedStratified.v](theories/ModelNestedStratified.v), [ModelNestedFibres.v](theories/ModelNestedFibres.v). `telescope_checked_source_selected_equation` derives reconstruction readiness from typing, but retains signature and child-correspondence conditions. |
| Final integration | [ModelNestedChecking.v](theories/ModelNestedChecking.v), [SupportedSpec.v](theories/SupportedSpec.v), [ConsistencySpec.v](theories/ConsistencySpec.v). Existing generated-declaration model results require fully checked generated obligations; they do not prove source interpretation preservation. |

## Verification and practical setup

The current checkout is `/home/rocq4lean/wt-nested-termination`, despite its
older directory name. It uses the `rocq-dev` opam switch. Preserve any new
working-tree changes when resuming.

For a fresh checkout, configure from the repository root:

```sh
opam exec --switch=rocq-dev -- ./configure.sh local
```

The root `make setmodel` target builds the necessary dependencies. Do not use
root `make all`, which also builds UntypedSafeChecker. With dependencies built,
the focused model build is:

```sh
opam exec --switch=rocq-dev -- make -C setmodel Makefile.rocq
opam exec --switch=rocq-dev -- make -C setmodel -f Makefile.rocq -j4 all
```

For runtime checker changes, use the public environment regressions:

```sh
python3 tools/test-nested-positivity.py --environment-only
```

Register new modules in the appropriate `_RocqProject.in` and regenerate its
Makefile. Complete rebuilds before running assumption audits: simultaneous
recompilation previously produced transient inconsistent-assumption errors.
Bound individual audit processes and compare actual `Print Assumptions`
outputs against the relevant existing dependencies. Check for admissions,
new axioms/parameters, disabled checks, diagnostic commands, and whitespace.

At `4303834b9`, the full setmodel build and 45 assumption audits passed with no
additions to the existing audited dependencies. That increment changed proofs,
not runtime algorithms. At `1ec251b50`, ten extracted environment checks and
15 assumption audits passed, including unsafe nonuniform rejection, safe
nonuniform acceptance, and SProp uniformity. These are historical checks, not
evidence that the unfinished model theorem exists.

Local helper scripts/logs may still be available under `/tmp`, including
`compile_nested_model.py`, `prepare_typed_generic_audit.py`,
`audit_nested_typed_generic.py`, `nested-typed-generic-audit.log`, and
`nested-comparison-final-build.log`. They are conveniences, not tracked
dependencies; inspect them before reuse and recreate them in a fresh checkout.

## Confirmed capture-feasibility obstruction

The public nested checker accepts the following shape (the regression is
`nested_env_dead_capture` in `TemplateNestedKernelEnvironmentTests.v`):

```rocq
Inductive Box (A : Type) : Type := pack : A -> Box A.
Inductive Container (A : Type) : Type :=
  make : forall x : A, Box (let ignored := x in A) -> Container A.
Inductive Tree : Type := leaf : Tree | node : Container Tree -> Tree.
```

When opening `Container Tree`, the later Box parameter is
`let ignored := x in Tree` in a context containing `x : Tree`.
Raw lexical capture must retain `x`: `nci_dead_parameter_obstruction` proves
that every valid raw mask retains a declaration that is not block-free.
However, the parameter zeta-reduces to `Tree`, for which the all-false mask
is valid and the captured context is empty. These facts are proved in
`NestedCaptureIndependenceTests.v`; they are not a counterexample to
positivity or semantic model existence.

Consequently gate 2 cannot be discharged by proving that accepted
certificates always have block-free *raw* captures. Do not add that assertion
as a premise or reject this example. The public regression preserves its
acceptance, and also keeps the existing unsafe nonuniform examples rejected.

`capture_prune_reducts_restore` and `capture_prune_reducts_total` now justify
pruning roots after supplied positivity-reduction certificates, with
restoration up to reduction. `nested_reduced_capture_interpretation` combines
that restoration with the existing typed-reduction interpretation and the
same interpreter's renaming lemma. It inherits the existing section's
conversion-soundness parameter; it is not an unconditional model theorem.
No normalization procedure or new accessibility assumption is supplied.

Remaining work includes deriving appropriate capture representatives for
all accepted certificates (or using a semantic encoding of recursive
captures), then the signature/bounds/source-correspondence gates above.
The raw lexical compiler itself has not been changed by these lemmas.
General nested consistency is still unfinished and `only_supported` has
not been extended.

### Automatic repair for type-valued lets

`NestedCaptureZeta.capture_type_zeta` now computes leading type-let
representatives by structural recursion on the original syntax. It never
unfolds a constant, case, fixpoint, or proof body. On typed roots its sort
cache guard distinguishes types/propositions from proofs; nonsort-cache lets
are unchanged. Substitution happens after recursion, so no normalization
oracle, search fuel, or accessibility argument is involved.

Every generic head capture plan now also contains `ghcp_representatives`,
a computed `capture_type_plan` for these representatives (including ancestor
prefix roots). The old literal mask/certificates remain for the raw emitter;
its exact computation equations have not been silently replaced. The new
plan is preserved through lexical planning and numbered compilation.
`generic_representative_constructors_capture_correct` also derives scoped
translated constructors and exact restoration of their representative
instances, normalizing ancestor prefixes consistently. It needs only the
existing source abstraction scope, obtained from `gco_constructors`, not a
caller-supplied generated-support premise. The generic regression checks
the actual restored constructor as well as its computed mask.

`nested_type_zeta_interpretation`,
`nested_capture_type_plan_interpretation`, and
`nested_capture_type_prefix_interpretation` and the compiler-plan wrapper
`nested_generic_capture_prefix_interpretation` prove preservation directly from
the interpreter's substitution/renaming equations. Unlike the earlier typed
reduction bridge they need no typing, conversion-soundness, normalization,
or generated-environment premise. Tests show the accepted dead parameter
gets an empty captured context, used/protected locals remain, nested lets
are handled, and a generic plan retains required ancestor captures while
removing a dead local. A model regression instantiates the equation for the
inhabited dead-capture example for every interpretation and assignment.

This removes the concrete dead-let obstruction at the model-facing capture
interface. It does not prove all accepted nested blocks have block-free
representative captures. In particular the pass is deliberately limited to
leading type-valued lets. Converting the entire raw emitter to representative
parameters, or constructing the general source model without it, still
requires source/copy correspondence; finite signature/bounds and final
consistency integration remain unfinished. Do not read these helper results
as a completed general nested-inductive model.

## Material captures and checked unit shapes

The next continuation adds `NestedGenericMaterialReduction`,
`NestedGenericMaterialCaptures`, and `NestedGenericMaterialLexicalCaptures`.
They follow the finite expansion certificate, retaining its supplied reductions,
materialize the constructors, and prune those constructor terms rather than all
fixed parameter values. No reduction search or normalization/accessibility
premise is introduced. The lexical walk computes the parent's material mask
before passing bindings to its children. `generic_compilation_candidate` now
carries these plans in `gcc_material_plans`; the literal emitter and its original
computation equations remain unchanged. `ModelGenericHeadCaptures` derives
interpretation equations from the material plans' own support certificates.
These equations concern symbolic-head aliases, not realization of the original
container families.

Tests cover a phantom fixed value and a beta-dependent fixed value. Both source
environments are accepted by the public checker; their material plans drop the
recursive local. The model-environment extraction suite is available as
`python3 tools/test-nested-positivity.py --model-environments` after building
setmodel. It includes the existing unsafe-input rejection tests.

`ModelNestedTypedReduction` also derives an arity-stage model, unit-family typing
soundness, and telescope/constructor-shape smallness directly from a modeled
prefix and checked source block. There is no caller-supplied candidate-family
invariant, generated-constructor typing, or fibre-smallness premise.
`nested_checked_unit_application_opening` lends that derived data to the existing
comparison opening theorem. `ModelNestedUnitArityTests` instantiates these results
on checked rose/list metadata. Assumption audits of the new bounds/opening add
nothing to the existing `arities_rec_sound` assumptions.

### A remaining neutral capture is genuine

Do not replace the missing general argument with a claim that material captures
are always block-free. `NestedGenericMaterialCapturesTests` now contains a
counterexample with a neutral primitive projection. Its source shape is:

```
Capsule (A : Type1) : Type1 := { code : Set; payload : A }
Family (A : Type1) (c : Capsule A) : Set := family : code c -> Family A c
Outer (A : Type1) : Type1 := outer : forall c : Capsule A, Family A c -> Outer A
Tree : Type1 := leaf | node : Outer Tree -> Tree
```

The public checker accepts the explicitly assembled environment. All four
blocks satisfy `supported_declb`, so the ordinary independence/recursive-let
restrictions do not exclude it. Source Rocq accepts the same example with
primitive projections, matching the target metadata. It rejects the ordinary-projection version; Lean 4.34.1 rejects
the nested local parameter. `NestedSourceCaptureKernelTests` preserves both
Rocq results, an inhabitant of the accepted primitive version, and the phantom
and beta cases. Projection metadata and universe bounds are checked normally.

At the `Family Tree c` opening, the material constructor still contains the
neutral `code c`. `ngp_neutral_capture_obstruction` proves every valid
local-variable mask retains the recursive `c : Capsule Tree`;
`ngp_material_is_not_block_free` checks this for the actual computed material
plan. Thus phantom elimination and certified beta/zeta materialization do not
establish universal block-free local capture feasibility. The user explicitly
chose to preserve the Rocq-accepted primitive-projection case. The proposed rejection policy was removed without committing it; do not
reinstate it to evade this model obligation.

The remaining construction must represent the nonrecursive observations of
such values semantically (for example, shape-indexed captures retaining `code`
while recursive payloads are represented by children), and prove the source/copy
value relation. Checked unit shapes supply bounds but not that relation. The
finite-signature instantiation, source/container/constructor/case correspondence,
and extension of `only_supported`/consistency are still unproved. The general
nested model is **not finished**; no conditional model theorem in this branch
should be reported as completing it.


## Primitive-projection scope correction

Testing only ordinary record projections gave the incorrect impression that
both source kernels reject this example. With `Set Primitive Projections`, Rocq
accepts it and a concrete inhabitant checks. The user explicitly confirmed that
this Rocq-accepted case stays in scope. Public acceptance and the unsafe-input
rejection controls are preserved. Finishing the model requires the semantic
capture factorization described above; a ban on all recursive local captures
would exclude a source-kernel-supported input.


`ModelNestedProjectionCaptureTests` now verifies that factorization for the
concrete accepted fixture. `family_payload_independent` proves equality of the
source `ind_sem` sets whenever the two captured records have equal observed
codes, for arbitrary owner interpretations and payloads. The derived
`family_factors_through_code` replaces the captured record by its code and a
canonical dummy payload for interpreting this family. `observed_code_small`
derives membership of the observed code in its declared universe from membership
of the original record in the checked capsule interpretation. The proof uses
only the existing set model, not a capture-independence or normalization premise.
This discharges the concrete observation/bound calculation. General extraction
of such observations, source/copy correspondence, and consistency integration
remain open; raw compiler captures are not silently replaced by this fixture.

## Observed auxiliary family and concrete source correspondence

`ModelNestedObservedFamily` constructs the one-field auxiliary family using
`ModelNestedFibres`, with observed types as indices, one constructor kind and
no recursive positions. All signature obligations are discharged in the module;
`observed_family_small` bounds each fibre without bounding the union of all
indices in the same universe. Constructor formation, its computation rule and
dependent elimination are proved for the resulting fixed point.

The neutral-projection regression now connects this construction to source
metadata in `ModelNestedProjectionCaptureTests`:

- `family_exact_values` characterizes precisely the source constructor values.
- `observed_fibre_realizes_source` identifies the auxiliary fibre at `code c`
  with the source `Family A c` interpretation. Its only source premise is that
  `c` belongs to the capsule interpretation; `observed_code_small` derives the
  index bound from that premise.
- `observed_source_family_small` derives source-family smallness through this
  equality, without a caller-supplied capture or signature bound.
- `source_constructor_value`, `source_branch_observation` and
  `source_case_is_observed` match the original constructor encoding and canonical
  `ModelInductive` branch/case semantics. `source_case_dependent_elimination`
  transfers dependent elimination along this correspondence.

This closes the auxiliary-family calculation for the concrete primitive-
projection example, including source values, smallness and case behavior. It
preserves the source encoding rather than inserting administrative arguments.
It does not yet derive observation indices for every generic compiler plan,
construct the coupled main/container signature for every accepted block, or
extend the general consistency theorem. Those are still required completion
gates; neither raw emitter equations nor acceptance have been weakened.

Validation: `make -j8 setmodel`; all fourteen public extracted model-environment
cases retain their verdicts, including primitive projection acceptance and
unsafe nonuniform rejection. The auxiliary-family assumption audit matches the
existing box-fibre theorem; source correspondence adds only the existing
primitive type assumptions (string/int/float), with no new logical axioms.

### Computed source observations for unary leaves

`NestedUnaryObservations` now computes certified source-metadata views rather
than asking callers to unfold a particular container. The unary view recognizes
one informative constructor, one assumption field and no constructor indices.
The first-sort view recognizes a leading type-valued field with arbitrary
remaining payload. `ModelInductive` derives exact source values, original
constructor/branch/case semantics, dependent elimination and factorization across
different parameter environments from these views. The first-sort view derives
the decoded type's universe bound from ordinary source-container membership.

`generic_material_leaf_observation` selects the unary view only for a material
leaf with no owner or active-head occurrence, after accounting for quantified
residual source parameters. A residual parameter can itself be recursive; it is
not mistaken for an extra source-constructor field. Other shapes return `None` and
remain pending model cases; this is not an admission restriction. The optional
view is computed from the generic origin.
`generic_compilation_source_observations` produces a certified optional entry
for every numbered copy using its existing material plans. `ModelNestedTypedReduction`
computes its semantic index at the source universe instance and actual parameter
prefix, proves the parameter count from the origin, and derives source values,
factorization, auxiliary-fibre realization, smallness and source elimination.
The auxiliary-fibre and smallness lemmas take the scalar index bound; they do not
yet derive that bound for every possible source leaf.

`ModelNestedComputedObservationTests` exercises the actual neutral-projection
origin: its computed index is `code(c)`, its bound follows from source Capsule
membership, and its source family equals the observed auxiliary fibre. Changing
the owner interpretation and recursive payload preserves the family when this
index agrees. The earlier projection regression now uses the generic metadata
lemmas for its bound, factorization and case equation.

This closes this leaf case, not the general encoding: multi-constructor and
indexed observations, recursive/dependent telescope signatures, all source
bounds and coupled source/copy correspondence still need construction before
extending `only_supported` or the consistency theorem.

The source-observation interface also identifies primitive-projection fields
from the computed unary view: their index is the projected component of the
parameter environment. Equality of that component suffices to factor the source
family, even if the captured records differ elsewhere. When the selected record
is a member of a source family whose first field is a sort, its membership
derives the observation bound through `nested_generic_projection_index_bounded`.
For assumption-only source parameter telescopes,
`nested_generic_projection_index_argument` identifies the selected projected
value with an actual copy argument. Candidate independence requires owner
absence only for that argument; other arguments may contain recursive
occurrences. `nested_candidate_projection_shared_auxiliary` realizes both
candidate-dependent source families with one bounded auxiliary fibre. The
accepted neutral-projection regression derives the bound from source-record
membership. `ModelNestedProjectionParameterLets` also handles parameter
definitions: a source context substitution identifies the selected projection
with its substituted term, and owner absence of that term yields candidate
independence when both candidate interpretations are well formed. General
observation extraction and the coupled recursive signature remain open.

### Finite constructor observation tables

`ModelInductive` computes an observation for each source constructor by
filtering its interpreted telescope assignments through the constructor's
result-index check. Its source-values theorem retains the original constructor
number and encoded fields. `ModelNestedObservedConstructors` realizes any
finite vector of these observations as small auxiliary fibres with those same
constructor values, and proves dependent elimination and covariance when the
components grow. Empty constructor lists have empty source interpretation.

`generic_compilation_source_observations` records the source/copy constructor
count agreement. `ModelNestedConstructorObservations` connects this compiler
record to the finite table and derives component bounds from `em_small` and
source parameter satisfaction; the same bounds and auxiliary realization now
apply to arbitrary recursive candidates whose actual parameter values satisfy
the modeled source telescope, even when those values change with the candidate.
`nested_candidate_typed_auxiliary_realization` derives this fit from typed actual
parameters and typing soundness in the candidate arity stage; it retains the
existing source-universe satisfaction and semantic-environment hypotheses.
`nested_candidate_application_auxiliary_realization` obtains parameter
instantiation and source-universe satisfaction directly from typing the source
application in the arity stage, using the existing guard-correctness contract.
For the unit candidate, `nested_checked_unit_application_auxiliary` also
derives arity-stage well-formedness, semantic soundness and `genv_ok` from
the checked source block and modeled prefix.
It relates the modeled source to the auxiliary
family under the existing informative-block, instance and parameter contracts.
The semantic regression includes a two-constructor body and a separate indexed
metadata example; the latter tests interpretation and is not a source-typing
certificate. `ModelNestedCandidateObservations` additionally derives candidate
independence when all copy arguments omit the new block, and a regression uses
an actual compiler origin with an ancestor argument.

`ModelNestedObservationMonotonicity` reduces component growth to preservation
of the constructor-fit predicate. For a `postel` positive telescope it derives
that preservation from family inclusion and agreement of parameter environments,
including preservation of dependent result indices. It derives parameter
agreement from checked declarations and owner freshness, including parameter
definitions. It lifts positive telescopes to source-family monotonicity when
the interpreted actual arguments agree. A separate substitution bridge proves
monotonicity of an instantiated positive telescope when the interpreted
parameter prefix changes with the recursive candidate; it also preserves the
dependent result indices. A checked context substitution reconstructs the
source parameter environment, including local definitions. This lifts the
telescope result to constructor-fit and source-family monotonicity with
different interpreted parameter values, including parameters interpreted in an
enclosing constructor environment. The checked source block now supplies the
parameter, constructor-field and result-index scoping facts, including the empty
constructor case; callers need not assume them separately. Regressions instantiate
a parameter with the growing tree family and with a product that also refers to
an enclosing local variable. Generic constructor certificates now derive model
positive telescopes and checked source monotonicity for the existing plain
product-shaped fragment; the regression uses such a certificate directly.
The remaining general result must derive positive telescopes for nested openings
from generic positivity and connect them to the
coupled recursive families, including administrative indices and source case
correspondence. The finite-table construction alone
neither proves this monotonicity nor extends the consistency theorem.

The generic expansion certificate now records that every fresh opening marker
has inductive index zero, as produced by the generic positivity rule. The
original field and container positivity certificates can consequently be
reconstructed from expansion evidence, including nested openings. The
certificate-guided materialization also preserves generic positivity: its
proof transports witnesses across local contexts of equal length. Computed
material capture sources now carry those certificates automatically. The outer
constructor certificate is preserved as well, and yields a model telescope for
the existing plain fragment. Generic positivity also
derives the exact recursive-head shape and, with the existing independence
condition, the strong constructor-telescope shape used by reconstruction.
The checked reconstruction equation now takes those generic certificates and
derives its readiness from source typing. A canonical encoding records both
the child family and argument-list length; for bounded candidates it supplies
both child correspondence directions automatically. Bounding the candidate
preserves its interpretation. This specializes the equation to that encoding;
constructing the full nested signature, deriving its positivity and bounds,
and connecting its source semantics remain to be established.
