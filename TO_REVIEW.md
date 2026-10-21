# Spec changes awaiting review

See [PLAN.md](PLAN.md) for the current assumptions and completed work. The
dated entries below also preserve earlier stages of the development.

**Completed direct inductive and environment checking.**
`TemplateDirectInductiveCheck` assembles checked pending signatures, constructor
lists, positivity, sort/elimination checks and projections. The concrete total
entry point is `check_template_kernel_environment`. Soundness supplies kernel
well-formedness and exact checked-output erasure; completeness accepts erased
well-formed environments unchanged. Runtime is Template-only, without recovery
or a public fuel bound. The proof retains typed staged environments until
positivity can be reflected into the prefix. Constructor completeness transports
inferred sorts by universe equality instead of assuming identical caches.
The existing normalization/injectivity and typed guard contracts are unchanged.

The full safechecker build, 151 staged extraction checks and thirteen standalone
environment smoke checks pass. `python3 tools/test-direct-environment.py`
reproduces the standalone extraction (259 OCaml files). Final theorem audits add
no assumptions. This completes the migration described as pending in the older
entries below; the concrete certified guard remains a separate parameter.

**Total direct positivity and checked constructor lists.**
The Template-only positivity checker now has typed reduction reflection,
termination, soundness, completeness and a total boolean API. Normalization
certificates and source witnesses occur only in proofs. Encoded constructor-list
checking reflects positivity from pending arities to the completed prefix while
retaining staged typing; accepted constructor evidence yields `on_constructor`.
Nineteen Rocq regressions and 140 extracted OCaml smoke checks pass; theorem
assumption audits add no names. Final inductive/environment assembly remains.

**Direct projection metadata.**
`TemplateDirectProjectionFields` checks field names, relevance, counts and
stored projection types on Template syntax, including substitution of earlier
projections and smashing of parameter/argument lets. Soundness reconstructs
annotated projections only under squash and proves the PCUIC projection-field
obligation plus exact raw erasure; completeness covers typed source metadata.
The encoded-constructor wrapper consumes the constructor checker's erasure
relation. Twenty regressions and the full safechecker build pass. Extraction
passed 129 smoke checks across 293 compiled OCaml files; six theorem audits add
no assumptions. Final inductive/environment assembly remains.

**Direct universe and elimination checks.**
`TemplateDirectInductiveSorts` extracts constructor assumption sorts from
Template fields and recorded sorts, rejecting inconsistent metadata. Its
indexed-singleton test reads raw fields and indices, and its permission and
universe decisions agree with PCUIC `check_ind_sorts`. The encoded-block
wrapper names checked constructor fields before testing coverage; constructor
soundness evidence supplies the required erasure and sort identities. Twenty-one
regressions cover SProp/Prop elimination, Type bounds, lets, and malformed
metadata. The full safechecker build passed; extraction passed 109 smoke checks
across 289 compiled OCaml files. Five theorem audits add no assumptions.
Projection metadata, positivity, and final block/environment assembly remain.

**Direct block constructor lists.**
`TemplateDirectBlockConstructors` names recursive block references, invokes the
raw constructor checker, and returns abstracted Template fields. Source typing,
index instantiation, canonical shape, arity, inferred sorts and existing block
readback are supplied under squash. The structural list traversal and public
`check_template_staged_block_constructors` have soundness, totality and
typed-erasure completeness. Twelve new regressions cover mutual references,
binder offsets, lets/casts, empty lists and later failures. Full safechecker
build passed; extraction passed 88 smoke checks across 285 compiled OCaml
files. Nine theorem audits retain the same 36 baseline assumptions. Positivity
and final inductive/environment assembly remain unfinished.

**Direct named-constructor formation.**
`TemplateDirectConstructorCheck` checks argument contexts and indices before
sorting the stored type and comparing its adapted view with the canonical
constructor shape. Soundness supplies source contexts, index instantiation,
canonical constructor typing and readback under squash; typed-input
completeness is proved. `TemplateStagedConstructorCheck` exposes the total
entry point for a certified pending or completed signature. Its certificate
and annotated witnesses erase; the extracted function takes Template syntax
and universe data. Fifteen new Rocq regressions and all 76 extracted OCaml
checks pass (277 compiled files); the six-theorem audit retains the baseline
36 assumptions. Block naming, positivity and final inductive/environment
assembly are still unfinished.

**Staged structural type checking.**
The full structural checker and its correctness/completeness proofs now share
signature, completed-lookup and typed-conversion contracts. Pending signatures
supply inductive telescopes; constructor, case and projection rules continue
to require completed metadata. Context/declaration checking uses the same
contracts. `TemplateStagedDirectCheck` provides a total public checker under
the existing theory/guard assumptions, arbitrary-input soundness up to
adaptation, and typed-erasure completeness with inferred-type conversion.
Proof certificates and annotated witnesses erase from its public function.
The full safechecker build, 15 new execution regressions and 61 extracted OCaml
checks pass (259 compiled files). The seven-theorem audit and the additional
type-agreement audit add no assumptions to the baseline 36. Constructor and
positivity checking still need to be migrated to this checker.

**Staged conversion and structural reader totality.**
The neutral, type and value agreement proofs now share the split backend and
source-capability interface. The joint induction accepts the corresponding
head-progress rule; `TemplateStagedTotality` instantiates it with staged head
progress, closing the earlier comparison-progress premise. Typed staged head
exposure, full structural reading, sort reading, and conversion with inferred
types are total under the existing theory assumptions. The public conversion
iff theorems characterize acceptance by source conversion. Ordinary public
conversion entry points retain their completed-environment implementation.
The full safechecker build, nine new graph regressions and 46 extracted OCaml
smoke checks pass. Eight assumption audits retain the baseline 36 assumptions
without additions. The subsequent entry above integrates structural checking;
the direct constructor/positivity worker remains unfinished.

**Shared split backend and source capabilities.**
The split graph combinators now work over an explicit backend, with their
ordinary entry points preserved. Completed and staged evaluators share all
steps except bare inductive inference. `TemplateConversionEnvironmentModel`
separates signature reading from completed constructor/elimination metadata;
`TemplateConversionBackend` supplies generic local execution and constructor
reading. Both environment representations satisfy these interfaces. The full
safechecker build and six interface assumption audits pass without adding
assumptions. Comparison agreement and structural checker integration remain
unfinished.

**2026-10-21: staged principal inference and joint reader progress.**
`TemplateStagedPrincipalReaders` implements the existing principal-reader model
against staged declarations, including completed case and projection metadata.
The certified neutral/spine readers and principal simulation induction retain
the existing certificate order and reuse its generic proofs. Six executions
cover case inference, dependent projections, inferred-type exposure and pending
shadowing. Together with staged head progress this closes the reader and head
components; comparison progress remains a premise. Full staged comparison,
structural checker integration and the constructor/positivity worker are still
unfinished.

**2026-10-21: staged reduction and retained head progress.**
`TemplateStagedReduction` proves primitive contractions, typed case congruence,
constructor iota, singleton elimination and certified weak-head endpoints over
staged declarations. Completed case metadata comes from typed elimination or
constructor evidence. `TemplateStagedHeadProgress` establishes the head part of
the existing joint induction and specializes it to the staged split evaluator;
smaller head and comparison tasks remain explicit induction hypotheses. Five
regressions exercise completed cases and shadowed pending-block rejection.
Full staged comparison/reader progress and structural checker integration are
still required before the constructor/positivity worker can be supplied.

**2026-10-21: direct provisional mutual-arity checking.**
`TemplateDirectArityCheck` checks parameters and every mutual body directly,
preserves telescope lets, and returns Template signatures without constructor,
projection or elimination permissions. Its soundness theorem gives a
well-formed source `arities_env` and staged translation under squash. The total
`check_template_direct_arities` API has arbitrary-input definedness and
completeness on typed arities, including checked casts. Seventeen regressions
cover acceptance and rejection. This completes the arity phase; the staged
conversion proof, full staged inference and constructor/positivity worker
remain unfinished.

**2026-10-21: explicit staged signatures and direct global-head checking.**
`TemplateStagedEnvironment` adds a completed/pending declaration representation.
Pending signatures omit constructors, projections and elimination permissions;
lookup cannot expose those capabilities, including through an older declaration
with the same name. `stage_arities_translation` relates a completed Template
prefix plus pending signatures to PCUIC's named `arities_env` without assigning
an elimination permission to unfinished bodies. `TemplateStagedHeads` proves
soundness and individual completeness for total direct constant, inductive and
constructor-head workers. Completed inductive/constructor heads agree with the
existing head checker, while pending inductive heads retain their names and
universe instances. Runtime data is Template syntax and signature metadata;
annotated witnesses remain under squash. `TemplateStagedConversion` adapts split
conversion using signature type reading and a shadow-preserving completed view.
Its executions agree with the original worker on completed environments; source
head readers and elimination-permission correspondence are proved. There are
38 computational regressions across staging, conversion and telescope readers. General staged
conversion soundness/totality and full structural inference integration remain
unproved, so direct constructor checking and positivity integration are unfinished.

**2026-10-21: direct declaration checks and a Template environment walk.**
`TemplateDirectDeclarationCheck` adds sound, total, complete checks for local
declarations, contexts and constants. `TemplateDirectEnvCheck` keeps checked
prefixes in Template syntax and uses annotated well-formedness witnesses only
under squash. Its public total API checks freshness and universe metadata and
has soundness with adaptation readback. Typed-erasure completeness returns the
input environment unchanged, under complete guard and inductive workers.
The constant-only completeness theorem needs no inductive-acceptance assumption.
The supplied conservative inductive worker rejects all blocks; mixed-environment
migration is therefore not finished. Constructor and positivity checks still
need a direct worker and a safe account of provisional arities whose missing
elimination permissions prevent ordinary Template translation. No elimination
permissions are fabricated, and the prior recovery-based pipeline is preserved.

**2026-10-21: direct Template inference is complete on typed erasures.**
`TemplateDirectCheckCompleteness.template_direct_infer_terms_complete` proves
checked-view identity and successful inference jointly by induction over all
active PCUIC typing rules. The inferred type is assigned to the original
annotated subject and convertible to its source type. The public total API
corollary is `infer_template_direct_guarded_complete`; it has no fuel threshold.
Together with the existing arbitrary-input soundness and totality results,
this closes the direct term checker's three proof obligations under the same
three theory assumptions and a sound, complete guard oracle.
`direct_recursive_guard_complete` explicitly requires acceptance of typed
kernel-valid fix/cofix blocks. Guard soundness alone remains sufficient for
arbitrary-input totality. This adds no axiom and verifies no concrete guard.
Environment and positivity integration still use the existing recovery pipeline;
the concurrent constant-prefix and positivity results are preserved.

**Case reannotation: deterministic repair and context coherence.**
`PCUICCaseCacheRepair.repair_case_caches` replaces declaration-derived case caches
from the target environment while retaining binder names, cache lengths and
computational syntax, including inversion indices. Rocq verifies exact Template
readback preservation, computational-skeleton preservation, commutation with lift,
term substitution and universe instantiation, and idempotence. The total repair
also handles malformed input; these syntax results do not assert its typing.
`TemplateContextErasureCoherence.typed_context_erasure_conversion` proves that
two well-formed contexts with identical Template readback are convertible. It
uses context-checker completeness at a common fuel and determinism to obtain a
common reconstructed context. This includes recorded sort and definition-value
comparisons and does not assume context conversion as a new obligation.
`TemplateEnvironmentConversionTransport.equal_erasure_environment_conversion`
transfers a source conversion to independently typed target endpoints when the
environments, universe constraints, local contexts and endpoints have identical
Template views. It uses completeness and soundness of the same inferred
comparison, without requiring the target endpoints to have their source types.
`TemplateErasureTelescopeTransport.erased_telescope_arguments` transports argument
typing induction hypotheses along an erased telescope, including substituted
assumptions and let definitions. Exact erased-environment agreement is an explicit
premise: case recovery may replace inversion indices from the inferred scrutinee
type, and skeleton agreement does not imply that premise. Cross-environment
typing transport, and consequently general mixed-environment completeness,
remain unfinished.

**Case reannotation: canonical contexts, motives and branch result types.**
`PCUICCaseAnnotationSkeleton` proves that canonical predicate and branch contexts
retain their computational skeletons across matching guard-normalized inductive
declarations. The proofs cover universe instantiation, substitution, parameter
let expansion and binder renaming. Application spines and iterated abstractions
then give motive and branch result-type skeleton transport.
`skeleton_case_type` requires explicit index-skeleton agreement: a case node's
skeleton drops its indices, whereas its computed result type uses them.
These are syntax lemmas, with no typing or conversion assumptions. They do not
yet establish typing transport into a recovered inductive prefix; the general
mixed-environment completeness theorem remains open.

**2026-10-21: constant-only environment completeness includes semantic prefix transport.**
`TemplateConstantEnvironmentCompleteness.check_constant_environment_typed_complete`
proves that erasing a well-formed environment containing only constants succeeds
at every fuel above the maximum declaration recovery depth.
`check_constant_environment_unbounded_complete` proves definedness of the public
unbounded checker. The proof transports each source declaration's typing into
its recovered prefix and retains finite semantic agreement for later declarations;
it does not assume that recovered-prefix validity holds.
`PCUICConstantEnvironmentTransport` proves typing and conversion transport when
constants change by instantiated type/body conversion and inductive declarations
remain exact. `TemplateConstantEnvironmentAgreement` constructs that evidence
from recovery's retained comparisons, respecting their squashing, universe
instantiation, and weakening. These results use the current backend's existing
universal guard-acceptance argument and add no acceptance axiom.
General mixed-environment completeness remains open: recovered inductive
annotations can change the canonical contexts stored in case expressions, so
unchanged-source-term transport does not cover that case.

**2026-10-21: annotation invariance is part of the core guard specification.**
`PCUICGuardCondition.GuardCheckerCorrect` now includes
`guard_term_reannotation` and `guard_environment_reannotation`: acceptance
survives equal computational skeletons of recursive definitions and matching
global lookups modulo declaration skeletons. These are explicit fields of the
existing abstract correctness specification, supplied by the existing
`guard_checking_correct` postulate. No standalone axiom is added; the postulated
specification is stronger, and a verified guard must prove the new fields.
`PCUICAnnotationSkeleton` defines the syntax-only views shared by this
specification and recovery. `PCUICGuardAnnotationInterface` derives transport
and lookup agreement from these views and the core specification.

The separate `GuardAnnotationInvariant` class and its unchecked-backend instance
are removed. Recovery completeness APIs take `GuardCheckerCorrect` instead.
The temporary accept-all backend still uses the explicit `assumed_guarded`
assumption in `TemplateQuoteCheck` for its decision procedure; annotation
invariance no longer depends on that backend assumption.

`TemplateAnnotatedTypingCompleteness.annotated_erasure_inference_complete`
proves reconstruction and skeleton preservation together, including fix/cofix,
without the legacy readback-only recursive compatibility premise. The recursive
step uses actual recovered type/body skeletons, the new guard obligation and
`PCUICRecursiveSkeleton`'s proved syntactic-check transport. Declaration, field,
positivity and unbounded typed-term completeness now use this joint theorem.
`TemplateArityGuardAnnotations` derives arity-environment guard transport from
recovered parameter/index skeletons. Consequently
`check_inductive_at_typed_complete` requires the guard annotation contract rather
than separate ambient/recovered recursive-compatibility and arity-guard premises.
The legacy arbitrary-annotation-derivation API retains its old premise.

Whole-environment completeness still requires semantic validity transport
through recovered global prefixes; declaration skeleton lookup agreement alone
is not a theorem transporting typing. General mutual blocks are also outside
the singleton checker. The historical compatibility obstruction below concerns
the legacy API, not the new typed-erasure path.

**2026-10-20: an SProp inductive may eliminate into any sort when its
fields are determined by its indices** (commit `e75a09764`). In
`check_ind_sorts` (`common/theories/EnvironmentTyping.v`), an SProp inductive
with one constructor may now eliminate beyond SProp when every relevant
assumption field occurs literally as an index of the constructor's conclusion
(`constructor_indices_cover`, positions counting lets); with no constructor it
always may, with several never. This is Lean's subsingleton rule, and it
subsumes the old one (all fields proofs). It gives `Eq`, `HEq` and `Acc` large
elimination. Decidability of conversion is kept by the existing ban on
unfolding fixpoints over proofs, not by this rule.

The definitional singleton reduction (the irrelevant `cumul_iota` rules of
`cumulSpec0` and the matching typing rule) gains the premise
`constructor_fields_are_proofs cdecl = true`: it reconstructs every field as
an irrelevant projection, so an inductive with an index-determined data field
eliminates only by ordinary iota. Lean's K-like reduction is narrower
still: it needs a constructor with no fields at all. Point to rule on: whether
`In (tRel k) cstr_indices` (literal occurrence, as Lean checks) is the right
test.

**2026-10-20: positivity of a constructor argument holds up to reduction.**
`positive_cstr_arg` (`common/theories/EnvironmentTyping.v`) takes Σ and gains
`pos_arg_red`: an argument is positive if it reduces to a positive one, as in
Lean and Rocq (tutorial `reduceCtorParam*`). The reduction is a class of the
functor, instantiated by `positivity_step`
(`pcuic/theories/PCUICPositivityReduction.v`): untyped, deterministic, and
blind to cached annotations, so that reannotation cannot change what an
argument reduces to. Decisions: iota only at a relevant inductive; fixpoint
unfolding, and reducing the recursive argument, only when that argument is
relevant, read from the binder of the declared type (`telescope_binder`,
shared with the conversion checkers), not from the application's cached
annotation; delta and iota
require closed bodies and branch contexts, which wf environments satisfy.

Consequences. Positivity is no longer preserved when a local definition's value
changes freely (`x I` under `x := fun X => X` versus `fun X => X -> False`), so
the transports through value replacement now require equal annotation
skeletons, and the lemmas that allowed arbitrary values were deleted. Actual
recovery now preserves those skeletons at sufficient fuel, uniformly over
converted contexts (`typed_recovery_skeleton`). Constructor and argument
positivity therefore survive recovery without an additional replacement or
nonspine hypothesis. Two more general statements remain open:
`CacheChildrenReducedPositivityStatement` (positivity of recursively reduced
cache children) and `SaturatedValueReplacementStatement` (replacement by a
saturated inductive with arbitrary nonrecursive arguments). They are in
`safechecker/theories/{PCUIC,Template}PositivityOpenStatements.v`; checker
soundness does not depend on them.
The fieldwise checker now preserves computational structure through parameter,
index and constructor recovery. For a fixed recovered arity certificate,
`check_rebuilt_block_positivity_complete` combines recovery and positivity of
all assembled constructors at one fuel bound. Positivity's bound is uniform in
the rebuilt annotations and block metadata with matching arity counts.
`TemplateRecoveryStability` and `TemplateArityStability` now prove that the
complete recovery and arity certificates stabilize above syntax-derived bounds.
`check_arities_typed_skeleton_fixed` fixes the recovered environment while
retaining the source conversion and structure evidence;
`check_rebuilt_block_positivity_complete_with_arities` combines all three stages
at one fuel bound. Certificate equality is proved directly; no new axiom is
introduced. `TemplateInductiveCompleteness.check_inductive_at_typed_complete`
now assembles every second-stage check and proves success at all sufficiently
large fuel for a typed, translated singleton block with completed elimination
permission. It now uses the explicit guard annotation contract described above,
with arity guard transport derived from the recovered skeletons. Projection generation, elimination-sort acceptance and
projection-field acceptance are derived from source typing and recovered-field
conversion. These hypotheses have not been added to `environment_resources`;
whole-environment completeness still needs validity transport through recovered
global prefixes.
`TemplateConstantStability` now fixes constant certificates, retaining source
semantic agreement from typed completeness, and lifts exact certificate stability
through constant-only prefixes and environments. The bound is the maximum
syntax-derived type/body depth in the prefix. This removes fuel-dependent
prefix variation for constants; semantic validity transport remains open.


The legacy recursive compatibility premise cannot be discharged as stated for
general guarded recursion. `TemplateRecursiveCompatibilityTests` proves that it
would reject every guarded, syntactically valid singleton cofix with a nonempty
saturated inductive result: an ordinary application has identical erasure but
fails the recursive result check. The new joint proof uses computational
skeletons instead, whose recursive checks are preserved by
`PCUICRecursiveSkeleton`, including product/let decomposition and context
smashing. No acceptance axiom discharges the new guard contract.


**2026-10-01: a reduction rule's equations are a normal form, and weak head
reduction soundness now covers every step rule.** Two things, the second
deciding the question the first exposed.

`Conversion/PCUICComputationalNormalSound.v` proved reduction soundness under a
check, `elementary_reduction`, that returned `Empty_set` on the four
eliminators, so iota at a relevant inductive, iota at an irrelevant one, the two
cofix unfoldings and the projection of a constructor were not covered at all.
Each now has a case and `normal_derivation_elementary_reduction_sound` proves
the comparison for all of them, under the development's standard guard checker
axioms with `Property1` and well-formedness as hypotheses. Each case carries
exactly the premises of the specification rule that neither the reduction rule
nor the redex's typing supplies; everything else is derived, including the walk
over the constructor's arguments at the instance the ELIMINATOR records, which
`constructor_telescope_at_compared_instance` transports from the scrutinee's
own.

**The decision.** `cumul_beta` shares the application's annotation with the
lambda's, and `cumul_iota_rel` and `cumul_proj` ask for the constructor node's
declared type to BE the type the eliminator reads. Typing supplies all three
only up to conversion, so each looks like a restriction on which terms reduce.
It is not one, and the equations STAY. In each case the general redex is reached
from the aligned one by the NODE CONGRUENCES, whose premises are comparisons,
and the reduct is LITERALLY unchanged by the alignment: beta substitutes the
argument the application carries, and iota and a projection read only the
arguments PAST the parameters, while a branch's context is instantiated at the
PREDICATE's parameters and never at the constructor's. `iota_red_parameters_free`
and `nth_error_parameters_free` are that fact, machine checked, and
`beta_step_comparison_injective` is the whole argument carried out for beta.

Keeping the equations is what keeps each rule's conversion boundary unconditional,
which matters because `cumul_typing` is proved upstream of `Property1` and of
normalization: relaxing the equation to a conversion would make splitting a
constructor's arguments into the predicate's parameters an injectivity argument,
and `PCUICConversionBoundary.v` cannot have one. Injectivity belongs where
`Property1` is in scope, so the general case is a theorem of the soundness file,
not a premise of the rule. `cumul_zeta` has nothing of this kind to decide: a
`tLetIn` node carries one copy of each annotation, so the earlier note pairing
it with `cumul_beta` was wrong.

Both cases are carried out, so neither `cstr_node_type` equation appears in the
check any more. `proj_step_comparison_injective` and
`iota_step_comparison_injective` prove the comparison for a constructor whose
parameters are only CONVERTIBLE to the eliminator's, which is all a well-typed
redex gives. `property1_ind_injective` supplies the argument comparisons,
`cumul_ctx_inst_of_All2` turns them into the walk `cumul_Construct` wants, and
`iota_red_parameters_free` and `nth_error_parameters_free` say the reduct is the
same term.

For a projection the alignment is the parameters alone, since a projectable
inductive has no indices (`on_projs_noidx`) and `record_cstr_indices_nil` reads
that off the declaration. For iota it also re-indexes the PREDICATE, which is
legitimate because `cumul_predicate` compares `pparams ++ pindices` along the
declared telescope, exactly the walk `property1_ind_injective` returns, and
`iota_red` reads `pparams` and `puinst` but never `pindices`. Changing
`pindices` alone leaves the predicate context and the motive untouched, so every
other premise of `case_comparison_step` is the one the original node carries, and
the relevance of the scrutinee's type transports because two applied inductives
of the same block at the same instance have the SAME head type, which does not
read the arguments.

**The relevance premises are proved too**, so `dn_iota`'s case of the check is
now empty and `dn_iota_irrel`'s is the guard conversion alone. The comment on
`cumul_iota_rel` was right that recovering the DECLARATION's sort from
`is_relevant` needs the arity spine, but the direction the rules need is the
other one, and it needs nothing: `annotated_ind_node_sort` says the principal
sort of `tInd i u args` is the declared sort at the node's instance and does not
read the arguments, `relevance_subst_eq` says substituting an instance does not
change a sort's relevance, and `ind_relevance_compat` ties the declaration's
relevance to its sort. `annotated_ind_is_relevant` and
`annotated_ind_is_irrelevant` are the two readings.

What is left in the check is the reduct's typing for the two cofix unfoldings
(see below) and, for `dn_proj`, the projected field's typing at the node's own
type, which means reading that type off the constructor's telescope the way
`projections_subslet` does.

**The cofix projection reduct typing is discharged too.**
`cofix_projection_reduct_typing` already proved it unconditionally: a record's
own projections justify the change of scrutinee field by field, each step being
`cumul_cofix_proj` at a smaller field. It only lived downstream of the check, so
it has moved up and `dn_cofix_proj`'s case is now empty as well.

**The cofix case premise is retired too, by a vacuity proof.** A `case_type`
reads the scrutinee as the last argument of the motive's spine, so when the
motive depends on it the reduct's result type is convertible to the redex's only
through a conversion between the two SCRUTINEES, and nothing relates a
cofixpoint application with its unfolding outside an eliminator: cofix
unfolding under a projection was the only other cofix rule, record eta
would do it but `case_side_conditions` rules out a record scrutinee, and
`cumul_PI` needs an irrelevant type while the rule demanded a relevant
inductive. What does hold is that no such redex exists, and
`cofix_case_scrutinee_absurd` proves it: `case_side_conditions` forbids a CoFinite scrutinee family while
`wf_cofixpoint` forces a cofixpoint's declared arity to conclude in one that is
CoFinite, and the two families are identified by walking the application spine.

An earlier entry said that walk needs normalization, because `Property1` speaks
only about types already in weak head normal form. That was wrong, and the
correction is the interesting part: every type the walk compares is a product or
an applied inductive, and both are ALREADY in weak head normal form. The walk
carries the cofixpoint's declared arity as `arity_concl`, a chain of binders
ending in an applied inductive; `arity_concl_prod_peel` peels one binder per
argument with product injectivity, a let in the chain being removed by zeta
first, which is why the chain's length is the measure; the chain travels under
each argument by substitution, which changes neither its length nor its family;
and `arity_concl_ind_head` closes the walk against the type the eliminator reads.
`Property1` is the only assumption used, so `DeepNormalizationIn` is not needed
after all.

`elementary_reduction` is therefore `unit` on every reduction rule except two,
where it carries a genuine semantic obligation rather than a bookkeeping one: the
guard conversion of irrelevant iota, and the projected field's typing.

**The irrelevant iota guard is of a different kind from everything retired
above, and it has not been proved.** It is the SEMANTIC form of the rule's own
reduction guard, while the reduction rule carries the ALGORITHMIC form, that the
node's result type and the branch's type have the same normal form. Bridging the
two is comparison soundness for the computational relation, which this file has
only for atomic forms (`deep_type_atomic_comparison_sound`). The certificate
relation has it in full, `PCUICNormalSound.deep_normal_comparison_sound`, but
that proof reads the typing premises off the derivation, which is precisely what
the computational rules dropped, so it does not transfer. Two routes close it and
each needs one named theorem:

- refine a computational derivation of a well-typed input into a certificate, and
  the certificate proof applies unchanged. This is the harder direction, and the
  rules are not in a subset relation either way: at `dn_iota` the computational
  rule wants the two instances compared as normal forms, which the certificate
  supplies only through its typings and `Property1`.
- forget a certificate into a computational derivation, which is easy, and add
  DETERMINISM of the computational relation, so that the normal form the rule
  records is the one normalization produces. The computational rules were made
  syntactically exclusive with exactly this in view (`dn_iota` and `dn_iota_irrel`
  are told apart by the declared relevance), and the
  certificate relation's determinism is already proved in `PCUICNormalComplete`.

Either way this is the file's main remaining theorem rather than a gap in the
check, and it would give the computational relation its full comparison soundness
at the same time. The remaining `dn_proj` premise is smaller and independent: the
projected field's type read off the constructor's telescope, the way
`projections_subslet` does it.

**The second route is started.** `Conversion/PCUICDeepNormalDeterminism.v` ports
the determinism development of `PCUICNormalComplete` from the certified relation
to the computational one, and the first two layers are in:
`weak_head_step_unique`, that a weak head STEP is deterministic, and
`red_whnf_unique` with its local form, that reduction to a weak head normal form
is. Nothing there mentions typing. The certificate proofs read a certificate's
typing premises in exactly one place, the relevance of a fixpoint's recursive
argument, and the computational rules record that relevance on the annotation
instead, so the layer is purely syntactic; `wf` is needed only to identify two
declarations of one inductive, which is what tells the relevant case contraction
from the irrelevant one.

The per-judgement uniqueness properties are in as well, each a short induction
conditional on the uniqueness of what its premises normalize: arguments,
contexts, branches and fixpoint blocks, plus the three type formers (sort,
product, applied inductive) and the fixpoint case analysis. On top of them the
chain `TypeNormalUnique` to `IrrelevantCaseGuardConsistent` to `whne_no_step` to
`red_whnf_unique_of_unique` is complete, which settles the one overlap the value
argument does not: `dn_whne_case_irrel` records unequal branch type forms while
`dn_iota_irrel` contracts when they compare equal, and uniqueness of type normal
forms makes the two answers agree.

Two places show the computational relation to be BETTER behaved than the
certified one, both because its rules record relevance on the annotation instead
of taking a typing. Telling the stuck fixpoint from the reducible one is a direct
clash of `Relevant` with `Irrelevant`, where the certificate proof needs
`term_relevance_unique`; and `fix_cases_property` returns `isSortRel` rather than
a typing and an `is_relevant`, so it stays syntactic. The one place the
computational relation needs more care is that a cofixpoint applied to a spine is
weak head normal without being a value former.

**The simultaneous uniqueness induction is in, and it assumes nothing.**
`normal_derivation_determinism` proves all the judgements' uniqueness together,
and `deep_type_unique`, `deep_normal_unique`, `deep_whnf_nostep` and
`deep_red_whnf_unique` are its consequences: a term and a type have at most one
deep normal form, and a weak head normal form does not step.
`Print Assumptions` on each lists the guard checker axiom alone.

That is the headline. The certificate counterparts take `DeepNormalizationIn` AND
`Property1`, because that development reads its sorts off typing premises and
needs unicity of typing to compare them, and because it reads a fixpoint
argument's relevance off its TYPE. The computational rules carry every sort as an
annotation they compare for themselves, and the relevance on the annotation, so
the whole development is syntactic and needs neither. Determinism of the
computational relation is therefore a stronger result than the one it was ported
from, which also means it cannot be obtained by forgetting the certificate one.

Three differences between the relations surfaced while porting, each handled
where it arises and commented there: a cofixpoint applied to a spine is weak head
normal in the computational relation but has no such rule in the certified one;
the computational rules for eta, for a record, for a neutral application and for a
spine step carry one derivation more than their certificate counterparts, which
shifts every induction hypothesis in those cases; and the computational
`dn_normal_neutral` orders its equations differently, so the premise forbidding a
record type is now selected by shape rather than by name.

**Route 2 does not finish, and the reason is worth recording.** Its last step
was to be the easy one: forget a certificate into a computational derivation, so
that determinism identifies the normal form the irrelevant iota rule records with
the one normalization produces, and
`PCUICNormalSound.deep_normal_comparison_sound` then applies. That forgetting is
NOT available, and the earlier precision passes are why. The computational rules
are in places STRONGER than the certificate ones: `dn_neutral_app` normalizes the
head's type and compares its form with the product the annotation stores, where
the certificate rule says the same thing with a typing premise, and
`dn_spine_cons` does the same for a step's incoming type. Forgetting a certificate
derivation would therefore have to normalize those extra types and prove their
forms match, which is the completeness direction and lives downstream.

Refining a computational derivation into a certificate is no better: it has to
re-derive a typing for every sub-derivation. So the two relations are now
connected by a map in NEITHER direction, and the irrelevant iota guard cannot be
retired by passing through the certified comparison soundness at all.

Two shapes remain. One is to give the computational relation its own comparison
soundness, which is NOT a port of `PCUICNormalSound`: that development builds its
conversions with rules that need typing premises and reads them off the
certificates, so the computational version must take the input's typing as a
hypothesis and propagate it, exactly as `normal_derivation_elementary_reduction_sound`
already does. The other is to retire the certified relation in favour of the
computational one, which determinism now makes plausible, since what the
certificates were for is the soundness and completeness proofs and those would
move with it.

Until then the guard stays as the check's side condition, which is the honest
interface: the reduction rule checks a decidable guard, the specification rule
carries the semantic one, and bridging them is that missing theorem. The
relation-independent helpers stay duplicated between the two files for the same
reason. Two consequences for the specification: `cumul_cofix_case` was a
provably DEAD rule, since it has no well-typed instance, and
`cofix_case_reduct_typing_nondependent_return` is now redundant. The rule has
since been removed outright, see 3a; the helper is kept.

**2026-10-01: the computational relation's own comparison soundness, type
level.** The missing theorem above now has a file,
`Conversion/PCUICComputationalNormalComparison.v`, and the interface it needs
changed two things in `PCUICComputationalNormalSound.v`.

The per-derivation check is gone from the interface. `elementary_reduction`
returned `Empty_set` on every judgement that reduces nothing, which made the
reading "every reduction this derivation performs is elementary" unusable as a
universally quantified lemma; it now returns `unit` there, which is what the
check means, and the two premises it does not discharge are stated once as
properties of the environment. `IrrelevantIotaGuardConversion` is the
conversion the irrelevant singleton rule compares its two type presentations
with, and `ProjectedFieldRetyping` is the typing of a projected field at the
projection node's type. `normal_derivation_elementary` then proves the check
for EVERY derivation from those two, so `whred_comparison_sound` and the atomic
comparisons carry no side condition of their own. The guard is therefore no
longer an interface detail of the reduction layer but one named assumption, and
it is an instance of the very theorem being built: its two sides are normalized
in the same context at the same sort and their forms agree, so what remains in
order to discharge it is the typing of those two sides, read off the case
node's own typing. The projection premise has nothing to do with
normalization and is read off the constructor's telescope.

The new file follows the certificate architecture, a property per judgement
indexed by the normal FORM, one step theorem per node, and a recursion on the
form, with typing as a hypothesis of each property. Proved: the reduction
bridge `comp_type_reduction_step`, which is where the two relations genuinely
differ, since the certificate reads a representative's typing off the
derivation while here it comes from the reduction being sound; the sort node;
and the product node, with the context bridge step that compares two codomains
in two DIFFERENT extended contexts. The two remaining type nodes are the
applied inductive and the neutral one, and both wait on the term and neutral
levels.

Two things were shared rather than copied. The context bridge of
`PCUICNormalSound.v` mentions no relation, so it is used as it stands. Its
product cores `normal_product_components_conv` and
`normal_product_comparison_from_components` took a certificate derivation only
in order to read a typing off it, and now take that typing, so both
developments call them. The judgement-level readings could not be shared: the
two relations' judgement TYPES are distinct inductives, so
`comp_neutral_nf_property` and `comp_sort_index_property` are restated, while
`neutral_nf` itself, a function on forms, is reused.


**2026-10-01: the term level of that comparison soundness.** The normal
judgement is split into itself and its weak-head layer, joined by
`comp_normal_of_whnf`, and five of its ten nodes are proved: proof
irrelevance, a sort as a term, a product as a term, eta for functions, and a
neutral term. The four that are left, an applied inductive, a constructor,
record eta and a cofixpoint, all wait on the argument and spine levels, and the
neutral level itself is still to be done.

The bridge is simpler than the certificate one. A reduction is sound at ANY
type the term has, since the reduction layer never looks at one, so the term's
reduction is run at the stored type and the type's reduction is used only to
retype the term at the reduct of its type. The triangle the two sides'
reductions close is then the certificate development's, with the two
reductions' soundness supplied instead of read off certificates.

The one design decision is the SHAPE of the neutral property. A certificate's
neutral node carries the typing of its own stored type, so its comparison
concludes there; a computational one carries no typing, and every neutral rule
reads what it needs off the TERM's typing by inversion, exactly as the
reduction layer does. So the computational property takes a target type for
each side and concludes at the left one, and a consumer passes whichever type
it has a typing for. That is also what lets a normal node use it: the type a
normal node stores and the type the neutral under it carries agree only up to
conversion, and no computational derivation proves that, so with target types
the consumer never has to mention the neutral's own type at all.

Eta for functions is where a typing has to be BUILT rather than read. The node
normalizes the function's eta expansion, and the certificate reads that
expansion's typing off its derivation; `comp_eta_expansion_typing` builds it
from the function's own typing by weakening and the application rule, with
`(lift 1 1 Cod){0 := tRel 0} = Cod` as the step that says the application node
records the lifted codomain. Three further cores of `PCUICNormalSound.v`
became relation-independent the same way as the product ones, since they took a
certificate derivation only in order to read the codomain's typing off it:
`normal_eta_app_component_transport`, `normal_eta_app_annotation_alpha` and
`normal_lambda_eta_from_components`.

**2026-10-01: the neutral level, the three nodes that are not blocked.** A
variable, a constant and an application, out of nine. The six that are left, a
projection, the three case nodes and a fixed point, all consume the argument,
spine, context, branches or mfix levels, which are a level of their own and are
not built yet.

Two things are worth recording. `dn_neutral_red` needs no node of its own: it
changes the type a neutral judgement records and leaves the term and the form
alone, and the property concludes at a TARGET type rather than at the recorded
one, so each inversion simply walks through it. And the application's
construction is the certificate's
`normal_app_comparison_step_of_result_conv`, used as it stands: it takes only
component comparisons and typings, so the only difference is where the typings
come from, `inversion_App_parts` on the node's own typing instead of the
derivation. The head is compared by the neutral property at the product the
node's typing gives it, and the argument by the normal property at the
annotation's domain, which is also where the certificate reads them.

**2026-10-01: the argument level.** An argument list is walked along a
TELESCOPE, and each argument is compared by the comparison soundness of its own
form. The walk is `comp_args_pairwise`, and its output is an `All2` of
conversions, each at any type its left member has, which the certificate
development's `cumul_ctx_inst_of_conv_pairs` turns into the walk the
congruences want without any change, since it takes only an instantiation and a
pairwise relation.

What the computational relation does not carry is, as everywhere, the typings.
Each argument's comparison needs the typing of the argument and the SORTING of
its type at the sort the telescope's declaration records, and `ctx_inst` cannot
supply the second: its predicate does not see the declaration's sort. So the
level carries its own walk, `comp_args_typing`, which holds both, and
`comp_args_typing_of_ctx_inst` builds it from a declared telescope's own well
formedness and an instantiation, with the substitution accumulated as the
telescope is consumed from its outer end, which is the bookkeeping
`PCUICCtxInst` already uses. The two telescopes the eliminators walk are
instances of it, `comp_args_typing_ind_telescope` and
`comp_args_typing_cstr_telescope`, so a consumer needs nothing beyond its own
node's typing.

One detail decided the shape. A telescope may hold DEFINITIONS, which consume a
declaration without consuming an argument, so the derivation and the typing
walk have to be peeled TOGETHER: `comp_args_cons_parts` is one inversion of
both, which is what makes the type and the sort it returns the ones the
derivation records rather than merely another presentation of them.

**2026-10-01: the projection node, the three case nodes, and the two levels
they needed.** The neutral judgement's remaining nodes except the fixed point,
with the context and branch levels built on the way.

The context level extends the BRIDGE rather than producing a conversion: two
contexts whose forms agree let a comparison go under the binders a case opens,
and the typings each declaration needs are the ones the two contexts' own well
formedness carries, so it asks for nothing the certificate version does not.
The branch level compares each body under the bridge its own branch context
opens, and takes the typings in the shape `case_branch_typing` carries them,
which is exactly what a case node's typing hands over.

The four nodes read every typing they need off their own node's typing,
`annotated_projection_inversion` and `annotated_case_parts`, where a
certificate reads them off the derivation, and the assembly is the certificate
development's, `normal_app_comparison_step_of_result_conv` for an application
and `case_comparison_assembled` for a case, both of which take only
comparisons and typings.

Two findings. First, the two nodes at an IRRELEVANT inductive, the case on an
inductive without constructors and the irrelevant singleton case, need nothing
of their scrutinee's normal form: the scrutinee stands at an irrelevant
inductive, so the two scrutinees are compared by PROOF IRRELEVANCE once the
right one is retyped at the left's inductive type, which the parameter
comparison gives through `cumul_Ind`. The certificate versions pass the
scrutinee's normal comparison only because they have it.

Second, a node's recorded sort and a typing's sort agree only up to the sort
comparison, not on the nose: a branch's recorded sort is compared to the
predicate's, and the one place that reads a recorded sort is proof
irrelevance, which needs only that the sort is propositional. So the normal
and weak-head properties now ask for `comp_sorted_at`, a typing at SOME sort
comparable to the recorded one, which every consumer can supply and which the
abstraction node turns back into a typing at the recorded sort using the sort's
well formedness that its own rule carries.

**2026-10-02: the fixed point node, and the spine and block levels.** The
neutral judgement is now complete: all nine of its nodes are proved.

The spine level is where the computational rule's missing typing shows most
clearly. The certificate's spine step carries the typing of the head at the
product the step stores; the computational one carries only the comparison of
the incoming type's form with that product. So the walk is given the typing of
the WHOLE application instead, and recovers each step's head typing from it with
`annotated_mkApps_head` and `inversion_App_parts`, which also supply the
binder judgement, the codomain's sorting and the argument's typing that the
application congruence needs. Giving the walk the application's typing rather
than the head's has a second reason: a spine ends at the type its node records,
and nothing says the application is typed there, so the walk carries the type
its CONSUMER has a typing for and concludes the conversion there.

The block level compares the declared types in the ambient context and the
bodies in the block's own, in that order, because the types' comparison is what
builds the bridge the bodies are compared under. Its typings are the ones a
fixed point's typing carries for its block, `on_def_type` and `on_def_body`,
read off by `typing_fix_block`; the lifted type's sorting at the sort the
definition records is the ambient one weakened, since `on_def_body` sorts the
lifted type at a sort of its own.

**2026-10-02: the four remaining term nodes, and the one piece of bookkeeping
the branch does not have.** The applied inductive, as a type and as a term, the
constructor, the cofixpoint and record eta. With the type level's inductive node
the type level is complete as well, so every node of every judgement is now
proved, modulo one named statement.

Three of the four are the levels below them applied: the inductive compares its
arguments along the declared telescope and concludes with `cumul_Ind`, the
constructor the same along the constructor's telescope with `cumul_Construct`,
and the cofixpoint is the fixed point's argument at the weak-head layer, its
block compared definition by definition and the congruence carried along the
two spines.

Record eta needs one thing the branch does not have. The two record values are
compared through their eta expansions, which are constructor nodes applied to
the parameters and the projections, so the expansion's arguments have to WALK
the constructor's telescope. A certificate's argument judgement carries that
walk as a typing premise; a computational one carries none. The projections'
own typings are available as a subslet over the SMASHED fields,
`PCUICAnnotatedProjection.projection_prefix_subslet`, and what is missing is
only the step from that subslet to the telescope walk, for which the branch has
the telescope-to-smash direction (`annotated_subslet_smash`) and not its
converse. Rather than leave the node unproved, the statement is named,
`RecordEtaInstantiation`, in the same discipline as the two residual premises
of the reduction layer: it is a piece of bookkeeping about a declared record,
not an assumption about the theory, and the node carries it in its type so that
nothing hides it.

**2026-10-02: the assembly, and what is left to retire the guard.** One
induction over the derivation now feeds every node the comparisons of its own
components, and `comp_deep_normal_comparison_sound` is comparison soundness for
the computational relation: two terms normalized at the same type whose forms
agree are convertible. What the certificate development reads off its
derivations, the typing of each side and the sorting of their common type, is
supplied by the consumer, which is the whole difference between the two.

No form recursion was needed. The certificate's `sound_form` exists because its
atomic cases are reached through it; here the derivation induction applies each
node theorem directly, and only four cases are not an application of one: a
neutral form read as a type or at the weak-head layer, where the form's
neutrality is read off the sub-derivation, record eta, which carries its named
bookkeeping, and the bridge from the weak-head layer to the normal judgement,
where the form has to be seen not to be a proof.

At that stage the theorem depended on three things beside well-formedness and
`Property1`: the irrelevant iota guard and the projected field's retyping, which
are the reduction layer's two residual premises, and `RecordEtaInstantiation`.
The guard is since retired; see the entry below.

**2026-10-02: the guard IS retired, and what it cost is one sort in the
relation.** Comparison soundness for the computational relation is exactly the
theorem the irrelevant iota guard needs: the guard's two sides are normalized in
one context at one sort and their forms agree, which is its hypothesis. Using it
looked circular, because the comparison property quantifies over an arbitrary
right-hand derivation whose reductions can carry guard obligations of their own,
and because subject reduction for the irrelevant iota step is itself bought by
the guard, `cumul_iota_irrel`'s last premise being the guard. The way out is a
measure: at a `dn_iota_irrel` node the two type derivations the guard speaks
about are SUB-derivations of that node.

Taking it needed two changes, one structural and one in the relation.

The structural one is that every property and every walk now takes the
RESIDUALS of the derivations it speaks about, that is the premises the
reductions inside them leave open, collected by a fixpoint `comp_residuals` over
all 73 constructors, and every inversion returns the residuals of the parts it
hands back. Inversions are therefore stated with the normal FORM as a variable
plus an equation, so that dependent elimination substitutes the derivation
instead of leaving a transport, and the one place where a sub-derivation has to
be restated at another shape, the branch walk of the irrelevant case node,
carries its residual along an equation of judgements
(`comp_residuals_transport`).

The change in the relation is that the three rules about an irrelevant
singleton case, the iota step and the two neutral ones, normalize their two
tested types AT THE PREDICATE'S SORT, and `irrelevant_case_data` no longer
stores a sort of its own. A sort the rules were free to choose is a sort nothing
relates to a typing of the two tested types, so the guard's conversion was
unobtainable from the two normalizations: a derivation of this relation carries
no typing, and a type can be typed at several sorts. At the predicate's sort the
case node's own typing sorts both sides, the left one by weakening the result
type's sorting along the branch's context and the right one as a premise of
`case_branch_typing`, and `comp_irrelevant_iota_guard_sorts` computes exactly
that. Nothing in the development constructs this record, so the change touched
only statements, in `PCUICDeepNormal.v`, `PCUICDeepNormalDeterminism.v` and the
two computational files.

With both in place, `normal_derivation_comp_residuals` proves by one induction
that every residual a derivation collects holds, the guard branch from the
comparison soundness of the node's own two type derivations and the induction's
own hypotheses for their residuals. So the two theorems are proved in sequence
rather than simultaneously: comparison soundness CONSUMES residuals as
hypotheses, the residual induction SUPPLIES them and may call comparison
soundness on sub-derivations. The third piece the previous plan anticipated,
soundness of the sort a type derivation records, is not needed at all once the
rule's sort is the predicate's.

`comp_deep_normal_comparison_sound` depends at that point on well-formedness,
`Property1` and `RecordEtaInstantiation`, and on nothing about conversion; the
last of those is retired below.
`IrrelevantIotaGuardConversion` survives as a named statement only for the
consumers that are below comparison soundness and want a reduction's soundness
without holding the derivation's residuals; it is itself proved, as
`comp_irrelevant_iota_guard_conversion`, so nothing in the development assumes
it.

**2026-10-02: the projected field's retyping is retired too, and it is a
subject reduction proof.** It was the reduction layer's other residual: the rule
`cumul_proj` carries the typing of the projected field at the projection's type
as a premise, so a consumer of a derivation it did not build had to assume it.
`PCUICProjectionConversion.projected_field_typing` proves it, and
`projected_field_retyping` carries it to an arbitrary redex. Nothing about
normalization enters, only the constructor's own telescope.

It is not a one-field argument, which is why it was left for last. The `k`-th
field's declared type is instantiated by the PROJECTIONS of the scrutinee for
the fields before it, while the constructor's arguments instantiate the same
telescope by the ARGUMENTS, so the two agree only once the earlier projections
are known to be the earlier arguments, and in a TYPED conversion knowing that
means having typed those earlier fields. The induction on the field index
therefore carries the whole relation between the two substitutions, as a
`conv_subslet` between the projections and the arguments over the smashed
telescope, and each step closes one field with `cumul_proj` at the type the
steps before it have aligned. The argument's typing at the field's own type is
then `type_Cumul` along `typing_subst_congr_list` of that relation, which is the
congruence of substitution the file already had for the two-instance case.

A general redex is brought to that shape by the alignment
`proj_step_comparison_injective` already used: its constructor's parameters and
instance are replaced by the projection node's, whose premises are the
comparisons `Property1` reads off the two types the scrutinee has, and the
projected field sits past the parameters, so the field is the same term. So
`projected_field_retyping` takes well-formedness and `Property1` and nothing
else.

A direct route to the guard was also considered and is closed. One might hope to
prove it from proof irrelevance: the scrutinee and the constructor applied to
the branch's projections are both terms of an irrelevant inductive, so they are
convertible, and the two instantiations of the return type would follow. They
are convertible only at the SAME type, and the two types differ in their
INDICES, the scrutinee's own against the ones computed from its projections.
Making those agree is an eta law for proofs, which the theory does not have;
testing whether they agree is precisely what the rule's guard does.

**2026-10-02: record eta's instantiation is retired, and with it the last
hypothesis of comparison soundness.** The record eta node compares two record
values through their expansions, which are constructor NODES applied to the
parameters and to the projections, so typing one asks for the walk of the
constructor's telescope that those arguments make. The certificate relation
never needs it, because its argument walk carries that instantiation as a typing
premise; the computational walk carries none, so the node had the walk as a
named hypothesis.

It is a theorem. The projections' own typings are exactly what
`projection_prefix_subslet` builds, by induction over the fields, but as a
SUBSTITUTION FOR THE SMASHED context, which is where a projection's declared
type lives. Reading such a substitution back as a telescope walk is the general
`ctx_inst_of_smash`: its induction peels the OUTERMOST declaration, because that
is the telescope's first and the smashed context's last, so an assumption there
is read off `subslet_app_inv` and the two agree, while a LET is the one
declaration the smashing removes, and the walk's step for it has to be rebuilt
from the let's own typing, which is what the `wf_local` premise supplies. The
other direction, a walk read as a smashed substitution, was already
`annotated_subslet_smash`, and the two run the same equations backwards.

What is left is bookkeeping about the two orders: a walk's arguments are the
parameters and then the projections in INCREASING order, while a projection's
substitution is the projections in decreasing order and then the reversed
parameters, which is `record_projections_rev`. The record with NO field is
covered separately, since the environment declares projections only for a record
that has one: there `eta_record` forces the constructor to have no field either,
the smashing of its arguments adds nothing, and the parameters' own substitution
is the whole of it. That is the case eta for unit needs.

So `comp_deep_normal_comparison_sound` now takes well-formedness and
`Property1`, and nothing else. All three of the statements it used to assume are
theorems: `comp_record_eta_instantiation`, `comp_irrelevant_iota_guard_conversion`
and `projected_field_retyping`.

**2026-10-01: a precision pass over the computational rules.** Moving the
typing premises out of `Conversion/PCUICDeepNormal.v` left several rules saying
less than the typing rules force, because a variable that a typing premise used
to pin was left free. Nine rules are tightened, all with premises the regression
examples discharge by reflexivity.

A SORT that no premise constrained is now compared to the one the node's data
builds. In `dn_neutral_app` the head's type's sort is `Sort.sort_of_product sA
sB`, the product sort the application's two stored sorts build, and it is now
also asked to be well formed. In `dn_spine_cons` the incoming type's sort is the
product sort that step's annotation builds. In `dn_type_neutral` the sort of
`tSort s'` is its successor. In `dn_neutral_rel` the sort is the one the
DECLARATION records, `decl.(decl_sort)`, which is the annotated syntax's own
discipline: a recorded annotation is compared, never ignored. Where two types
are already required to have equal normal forms, their sorts now compare too:
`dn_normal_neutral`, `dn_neutral_proj`, `dn_neutral_case`,
`dn_normal_construct` and `dn_normal_cofix`.

A SHAPE that the node's elimination forces is now stated. In `dn_neutral_app`
the head is applied, so the type its own judgement stands at is a product, and
in `dn_neutral_proj` and `dn_neutral_case` the scrutinee's is an applied
inductive. These are side conditions in the style `dn_normal_neutral` already
uses, so they cost no new variables; WHICH product or inductive is still left to
the comparison of the two normal forms, which is what keeps a node's stored type
free to be merely convertible to the one its sub-derivation stands at.

`dn_spine_cons` deliberately does NOT get the shape condition. A spine starts at
a definition's declared type, which may be let-headed, and nothing re-indexes a
spine's incoming type, so demanding a product there would make a fix or cofix
application unnormalizable again. At a neutral application the demand is
satisfiable because `dn_neutral_red` can bring the head's type to its weak head
normal form first. That asymmetry is the one place where the two rules differ,
and the rule comments say so.

**The same pass over the certificates.** `Conversion/PCUICNormalCertificate.v`
had the same gaps, and worse in two places, since its neutral application and
neutral projection relate the sub-derivation's type to the node's stored one
through a typing premise alone, with no normal form comparison. Eight rules are
tightened there, the same seven kinds plus the sort of a neutral TYPE:
`dn_neutral_app` (the head's type is a product, at the product sort the node's
two stored sorts build), `dn_neutral_proj` and `dn_neutral_case` (the scrutinee's
type is an applied inductive, at a comparable sort), `dn_normal_construct`,
`dn_normal_cofix` and `dn_normal_neutral` (equal forms, so comparable sorts),
`dn_neutral_rel` (the sort the declaration records) and `dn_type_neutral` (the
sort of `tSort s'` is its successor).

The premises are appended at the end of each rule so that the positional
hypothesis names the big inductions of `PCUICNormalComplete.v` rely on do not
shift. Three places still had to change, and two of them were positional
references that the extra equations renumbered, `rw e in e2` and `exact e0`; they
are now written with a goal match or `eassumption`, which is what they should
have been. The third is the one genuine construction, `deep_normal_whnf_sort_type`
building a `dn_type_neutral`, and the fact it needs for the new premise is
exactly the one `dn_type_sort` carries for that same type, which is the evidence
that the strengthened rule is still reachable.

The evidence differs between the two files, and it is worth being clear about
it. For the computational relation the regression examples construct a
derivation, so the tightened rules are shown satisfiable on a concrete term. For
the certificates nothing constructs a derivation from scratch; what the build
shows is that the new premises are consistent with every derivation the existing
proofs take apart and put back together. `DeepNormalizationIn` is stated over the
certificates, so it is now a slightly stronger assumption, with that weaker
evidence behind it.

**2026-10-01: the same pass over the computational soundness files, two fixes
and two findings.** Checking
`Conversion/PCUICComputationalNormalSound.v` and
`Conversion/PCUICComputationalReductionTyping.v` for the imprecision the rule
files had turned up two loose rules and two places where an annotation is still
FORCED rather than compared.

**Fixed: `dn_iota` and `dn_proj` ignored an instance they should compare.** A
case node's predicate records the instance the branches are read at and the
scrutinee records its own; `dn_iota` related the two in no way at all, so the
step fired for any pair. The same at `dn_proj`, between the projection node's
instance and the constructor's. What makes this a defect and not generality is
that the reduct is then not typable at the node's type:
`iota_reduct_typing_checked_instance` needs exactly
`normal_form_eqb Σ (normal_instance u) (normal_instance p.(puinst)) = true`, and
that premise is now on the rule. `type_Case` with `type_Construct` makes the two
instances comparable and never identical, so the COMPARED form is the right one;
`iota_reduct_typing_aligned`, which assumes them equal, stays as the degenerate
corollary it already was.

**Fixed, see the 2026-10-01 entry above: `elementary_reduction` forced a beta
redex's two stored TYPES to be identical.** Its beta case compares the binder annotation with
`eq_binder_annot` and the two sorts with `normal_sort_eqb`, which is right, and
then asks `A = A'` and `B = B'`. A well typed redex
`tApp na sA sB A B (tLambda na' sA' sB' A' B' b) a` has its two products
CONVERTIBLE, by `type_App` on the application and
`annotated_lambda_principal_typing` on the lambda, so redexes whose stored
domains are convertible but unequal are outside the check and
`elementary_whred_sound` says nothing about them. The lemma that would close it
exists, `beta_step_comparison_from_annotations`, and takes the two conversions
`A ≈ A'` and `B ≈ B'`; getting them from the redex's typing is exactly product
INJECTIVITY, which the file deliberately does without. So this is blocked on the
next finding, and it is an incompleteness of the soundness result rather than an
unsoundness.

**Fixed, and the refutation is machine checked: `deep_type_ctor_agree`'s
product case now COMPARES the two products' stored sorts.** `dtca_Prod` in
`Conversion/PCUICNormalInjectivity.v` used to conclude
`deep_type_ctor_agree Σ Γ pb (tProd na sA sB A B) (tProd na' sA sB A' B')`, one
`sA` and one `sB` for both sides. Its comment said the sorts were shared "as in
`cumul_Prod`", which stopped being true when the 2026-09-30 pass gave
`cumul_Prod` a second sort for each annotation and a `compare_sort` premise
between them. So two convertible well typed products could carry syntactically
distinct comparable sorts, and no constructor applied to that pair: `dtca_Prod`
forced the sorts equal and `dtca_ne` wants both sides neutral, which a product
is not.

`Property1` was therefore FALSE, and
[`Conversion/PCUICProductSortAgreement.v`](pcuic/theories/Conversion/PCUICProductSortAgreement.v)
proved it: from two distinct sorts that `compare_sort Σ Conv` relates, it builds
a context whose only entry has type `tSort s1`, so `tRel 0` is a domain at `s1`
and, after one `type_Cumul`, at `s2`; the two products over it are weak head
normal, each typed at its own product sort, and convertible by `cumul_Prod`. The
theorem was `Property1 Σ -> False`. Nothing about universes had to be
constructed: the two sorts and their comparison are hypotheses, which is the
honest form, since what the refutation says is that Property 1 cannot hold in any
environment admitting such a pair, and every environment whose constraints
identify two distinct levels admits one.

`dtca_Prod` now mirrors `cumul_Prod` exactly: a second domain sort and a second
codomain sort, `compare_sort Σ Conv` and `wf_sort` for each, and the two `sconv`
premises at the LEFT side's sorts. `deep_product_agreement`,
`deep_product_agreement_left` and `property1_product_left` return the two
comparisons instead of the sorts' identity. Nothing outside
`PCUICNormalInjectivity.v` consumes them, so the repair cost nothing downstream,
which also means the shape `dtca_Prod` forced was never relied on. The
refutation file is kept, as the regression test it has become: the same two
products now have an agreement, built with `dtca_Prod` directly, and the file
also records that they are a pair `Property1` is asked about.

**And with it, `elementary_reduction`'s beta case.** The side condition is gone:
beta is now `unit`, so EVERY beta step the computational relation takes is
covered. The application and the lambda each store their own annotation and
typing makes the two products convertible, so the binder, the two sorts and the
two TYPES are all compared rather than forced, where the check used to ask
`A = A'` and `B = B'`. `beta_step_comparison_injective` reads the comparisons off
the redex's typing: `beta_annotations_product_comparison` gives the conversion of
the two products from uniqueness of typing, and `property1_product_injective`
takes it apart. That last lemma is the new product-injectivity interface in
`Conversion/PCUICNormalInjectivity.v`, with the two weak head normality premises
discharged, since a product is weak head normal; it keeps the certificate
relation's `whnf` inside that file.

The price is that `Conversion/PCUICComputationalNormalSound.v` now takes
`Property1 Σ` as a hypothesis, in
`normal_derivation_elementary_reduction_sound`, `elementary_whred_sound` and the
two atomic comparison theorems. The file's discipline is unchanged, since typing
was always a hypothesis of its semantic results and never a premise of the
relation, and `Print Assumptions` still reports only the primitive axioms and
proof irrelevance, Property 1 being a hypothesis rather than an axiom. What this
buys is that the restriction `elementary_reduction` expresses is now exactly
"this reduction uses no iota, no irrelevant iota, no cofix unfolding and no
projection contraction", with nothing said about the annotations a beta redex
happens to carry.

**Also fixed: the generated `_RocqProject` was stale, so `make` was not checking
three files.** `PCUICComputationalNormalSound.v`,
`PCUICComputationalReductionTyping.v` and the new file were listed in
`_RocqProject.in` but not in the generated `_RocqProject`, which predated them,
so the build never compiled them and would not have noticed if they broke. The
generated file and `Makefile.rocq` are regenerated, with the rocq-dev binary,
and `make` now covers every file the project lists. `configure.sh` cannot be run
for this, since it resolves `rocq` from `PATH`, which is the 9.1.1 binary, and it
removes the generated makefiles first.

**2026-10-01: computational iota/cofix reduct typing.**
`Conversion/PCUICComputationalReductionTyping.v` derives reduct typing from
source typing at the caller's assigned type. Cofix projection reduction is
proved for dependent fields and arbitrary assigned types and stored sorts:
an induction over preceding record projections constructs the substitutions
needed to compare the source and unfolded field types. It does not assume
conversion between a bare cofixpoint and its unfolding or typing of the reduct.

Relevant iota recovers the constructor's argument telescope from typing and
transports it to the predicate's universe instance using the normalizer's
instance comparison check. Its remaining structural premise requires the
constructor's computed conclusion at that instance to equal the predicate's
family with its parameters and indices. Irrelevant iota recovers its typing
premises from the source and the semantic comparison of its existing guard;
proving that guard from computational comparison remains open.

Cofix case reduct typing is proved when the return omits the scrutinee binder
(`preturn = lift0 1 R`); it may still mention indices and ambient variables.
A closed-return corollary is also provided. The fully dependent cofix case and
relevant iota with merely convertible constructor/predicate conclusions remain
open. These results leave `normal_derivation` typing-free, add no axiom or
admitted proof, and do not establish unrestricted comparison soundness.

**2026-10-01: computational comparison soundness, established cases.**
`Conversion/PCUICComputationalNormalSound.v` states semantic results about
`PCUICDeepNormal.normal_derivation`, with input typing hypotheses outside the
computational relation. Its checked proofs cover atomic weak-head comparison,
proof erasure at an explicitly sorted proposition, zeta, local definitions,
constant unfolding, beta with identical stored types and compared binder
relevance/sorts, beta from explicit annotation comparisons, fix unfolding,
recursive-argument reduction, application congruence, and scrutinee congruence
for projections and dependent cases. `elementary_whred_sound` proves both
conversion and preservation of typing for composition of these steps. Atomic
term and type comparison cover these reduction traces through the structural
`normal_reduction_check`.
These checks contain no typing or conversion premises. They are sufficient
conditions for the proved cases, not changes to computational normalization.

The unrestricted comparison soundness theorem is still unproved. In
particular, `dn_beta` permits application and lambda annotations to differ;
input typing produces a conversion chain between their product types. The
new `chain_comparison_at_sort` retypes such a chain at the source sort, and
`beta_annotations_product_comparison` obtains a declarative comparison between
the two annotated products. The missing argument must extract domain and
codomain agreement from this comparison. The existing Property 1 statement
shares stored product sorts syntactically, whereas the current declarative
product congruence compares them; it cannot directly cover all these nodes.
The reduct-typing results described above cover cofix projections and some
iota/cofix cases; unrestricted reduction reconstruction remains open. The
computational soundness file does not assume these obligations or use the
certified comparison theorem to disguise them. It adds no axiom or admitted proof.

**2026-10-01: computational normalization has no typing premises.**
`Conversion/PCUICDeepNormal.v` now defines `normal_derivation` independently of
`PCUICTyping`. Its constructors and auxiliary records contain no `typing`,
`lift_typing`, `wf_local`, typed `ctx_inst`, or `cumulSpec0` premises.
Applications, projections, and fix/cofix spines normalize the inferred type
and compare it with the normalized stored annotation. The incoming type remains
free, preserving the converted-annotation repair, but it must pass this explicit
comparison. Declaration lookup, universe consistency, binder relevance, case
shape constraints, and fix/cofix guards remain explicit constraints.

Fix reduction and stuckness use the recursive argument annotation's stored
sort to determine relevance. Case contexts, arguments, return types, and
branches are processed recursively; `normal_case_constraints` contains the
remaining structural side conditions. Let entries in argument telescopes also
normalize their stored type and body before substitution.

The computational relation assumes well-typed inputs externally; in particular
proof erasure does not validate the erased term. The old unconditional typing
and comparison proofs do **not** automatically apply to this relation. The
previous relation is preserved as `TypingCertificates.certified_derivation`
in `Conversion/PCUICNormalCertificate.v`, and `PCUICNormalInjectivity.v`,
`PCUICNormalSound.v`, and `PCUICNormalComplete.v` explicitly select that namespace.
Transferring their semantic results to computational derivations remains work.
No new axiom or admitted proof was added to bridge the two relations.

`Conversion/PCUICNormalDerivationTests.v` checks that the computational import
alone does not expose `typing` or the old unconditional soundness theorem.
It constructs the deep normal form of the original converted-function
application, using only universe constraints and computational derivations,
without normalization-existence or Property 1 assumptions.

**2026-10-01: `DeepNormalizationIn` was INCONSISTENT, and the repair is to read
a neutral sub-derivation at ITS OWN type.** The inconsistency was machine
checked: `DeepNormalizationIn Σ` and `wf Σ` alone proved `False`, with no appeal
to Property 1 and none to comparison completeness, so every completeness result
in `Conversion/PCUICNormalComplete.v` was vacuous. The example is an application
`f x` in a context where `f : (X : Prop) -> (let Y : Type := Prop in Prop)`: the
node may store `(X : Prop) -> Prop`, because `type_Cumul` converts the declared
product to it.

**The defect.** `dn_neutral_app` asked the head for
`nj_neutral Γ f nf (tProd na sA sB A B) S` at exactly the product the
application node STORES, and `dn_neutral_proj` asked the scrutinee for
`nj_neutral Γ c nc (tInd p.(proj_ind) u params) sr` at exactly the instance and
parameters the projection node stores. Typing gives only convertibility there,
since the sub-term's derivation may end in `type_Cumul`. The one escape the
judgment offered, `dn_neutral_red`, re-indexes a neutral along WEAK HEAD
reduction, which never reaches a product's codomain nor the arguments of an
applied inductive, which is exactly where the difference can sit.

**The repair, as implemented.** The sub-derivation is read at its OWN type, and
the stored type enters through the typing premise the corresponding typing rule
carries: `dn_neutral_app` gains `typing Σ Γ f (tProd na sA sB A B)`, which is
`type_App`'s own premise, and takes the head at any `Tf`; `dn_neutral_proj`
gains `typing Σ Γ c (tInd p.(proj_ind) u params)`, which is `type_Proj`'s, and
takes the scrutinee at any `Tc`. Nothing else in the judgment changes, and no
new comparison and no new demand on normalization is added. Replaying the old
counterexample against the repaired rules fails exactly at its
`normal_derivation_rel_app_head`, the step that claimed the head is neutral at
the product the node stores, which is the claim the repair falsifies.

`dn_neutral_case` was ALREADY written this way: it takes the scrutinee at its
own `Tc` and the node's typing separately. So the repair makes the application
and the projection agree with the one rule of the three that was right, which is
the best evidence that this is the intended shape and not a patch.

**Why not re-index along a conversion.** The first attempt added a rule
re-indexing a neutral, and a spine, along a conversion whose two sides deep
normalize to the same form, replacing `dn_neutral_red` and `dn_spine_step`. It
works at the rules but it makes the CONCLUSION's type of a neutral
non-determined, and the determinism layer of `Conversion/PCUICNormalComplete.v`
is built on the invariant that two derivations of one neutral have weak head
JOINABLE types, from which it reads back syntactic equality of two products.
That invariant is false once a conversion can re-index, and replacing it by
equality of deep normal forms is a redesign of that layer, with a design
decision inside it. Reading the sub-derivation at its own type avoids all of
this, because the conclusion's type stays the one the node's own annotation
determines. It also costs strictly less: the inversion lemmas
`normal_derivation_neutral_app_inv` and `normal_derivation_neutral_proj_inv`
return the sub-term's own type and the typing premise, the two soundness sites
retype the sub-comparison at the node's stored type with `conversion_retype`,
and the two uniqueness hypotheses quantify the sub-term's type, as the case
rule's already did.

**The fix and cofix spine, repaired the same way.** The spine had the same
defect twice over: `dn_spine_cons` asked each step for exactly the product built
from the application node's own `app_annot`, and `dn_neutral_fix` and
`dn_normal_cofix` started the walk at `decl.(dtype)`. Typing gives only
convertibility at the start AND at every intermediate step, since each partial
application's type comes from the previous node's annotation while the next node
stores its own.

The repair is the one above, read along a spine, and it needs one new index:
`nj_spine` now carries the HEAD it applies, because each step's premise is the
typing of the partial application at the product that step's annotation stores,
which is `type_App`'s own premise. So `dn_spine_cons` takes a FREE incoming type
`T` with `typing Σ Γ h T` beside
`typing Σ Γ h (tProd a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod))`,
and its recursive premise walks the extended application at
`a.(aa_cod){0 := a.(aa_arg)}`. The two walks that start a spine pass their head,
`tFix mfix idx` and `tCoFix mfix idx`, and keep `decl.(dtype)` as the incoming
type, which is now only required to be a type of that head.

What makes this safe is that the RESULT type is untouched: it is still exactly
the type the annotations determine, because only the INCOMING type of a step is
free and the recursive premise's is pinned. A fix or cofix node's type is
therefore still determined by its term, which is what the determinism layer of
`Conversion/PCUICNormalComplete.v` needs, and that layer did not have to change.

`dn_spine_step`, which re-indexed a spine's incoming type along a weak-head
step, is DELETED: the free incoming type subsumes it, including the step of a
let. Removing it makes the spine walk deterministic in the strong sense, so the
three places that used to refute or align the other walk's step
(`step_not_value_former`, `weak_head_step_unique`, and `spine_nil_red_local`,
which is deleted) collapse to a `depelim`, and the spine's contribution to the
weak-head joinability invariant becomes reflexivity.

**No defect of this shape is left.** The three rules that identified a node's
stored type with a sub-derivation's inferred type by syntactic equality were
`dn_neutral_app`, `dn_neutral_proj` and `dn_spine_cons`, and all three now read
the sub-derivation at its own type. `dn_neutral_case` was already written that
way. What has NOT been done is to exhibit, as the deleted obstruction file did
for the application, a machine checked derivation showing a repaired example
really has a deep normal form; the evidence is structural, that every premise of
the repaired rules is about the node's own annotation or is a typing the
corresponding typing rule already carries.

**2026-09-30: the congruences COMPARE
their stored sorts.** `cumul_App`, `cumul_Lambda`, `cumul_Prod`,
`cumul_LetIn` and `cumul_Proj` now take a second sort for each annotation and
a `compare_sort Σ Conv` premise between the two, and conclude about the right
node's own annotations. The enabling half is done and was green on its own:
`All_decls_alpha_pb` in `EnvironmentTyping.v` takes a relation on sorts
(`cumul_pb_decls` instantiates it with `compare_sort Σ Conv`, the syntactic
`compare_decls` with `eq`), so a typed context relation can now pair
declarations whose recorded sorts are equal without being identical, which is
what a congruence needs to compare a codomain under the binder. Done with it:
the three induction principles, the two in `PCUICCumulSize.v` and the size
function, `PCUICOnFreeVarsSpec.v`, and the five transport files.

Each of the five rules also CARRIES well formedness of its right sorts, as
`cumul_Sort` carries `wf_sort Σ s` and `wf_sort Σ s'` for both of its own.
That is forced: retyping the right node applies `type_App` or `type_Prod` to
it, and those read the node's OWN annotations, so `type_App` on
`tApp na' sA' sB' A' B' t' u'` asks for `B' : tSort sB'`, which is the left
premise `B' : tSort sB` carried along `compare_sort Σ Conv sB sB'` by
`cumul_Sort`; and `cumul_Sort` needs `wf_sort Σ sB'`, which does NOT follow
from `wf_sort Σ sB` and the comparison, since a sort equal under the
constraints may still mention a level the environment does not declare. The
LEFT sorts need no premise: each is the sort of a term the rule already types.

The conversion boundary is DONE and `cumul_typing` closes. The four binding
congruences retype the right node at its own annotations and move the result:
`conv_boundary_App`, `conv_boundary_Prod`, `conv_boundary_Lambda` and `conv_boundary_LetIn` go through
`conv_boundary_dom_cc_sort` and `conv_boundary_vdef_cc`, which pair two declarations whose sorts
differ, and through `typing_sort_move` and `cumul_sort_move` in
`PCUICContextConversionTyp.v`, `compare_sort_product'`, `compare_sort_sym'`,
`compare_sort_relevance` and `conv_boundary_vass_sort` in `PCUICConversionBoundary.v`; the
last of those is what shows a binder's relevance survives the move, which is
all `type_Prod` reads off it. `conv_boundary_Proj` in `PCUICProjectionConversion.v`
carries the projection's sort the same way.

Deep comparison completeness follows. `complete_product_case` compares the
two sorts a product's normal form records with `normal_sort_eqb`, which is
what the congruence's comparisons give it, and `DeepTypeVassMove`, the
development's open assumption about moving a deep type across two `vass`
declarations, is WIDENED to two sorts:

    forall Γ na na' s s' A A' B n m sB sB',
      eq_binder_annot na na' ->
      compare_sort Σ Conv s s' -> compare_sort Σ Conv sB sB' -> ...

`deep_type_vass_move_of_prod` still shows the assumption and the product case
are inter-derivable at that shape, so widening it does not make it stronger
than the theorem it serves: it reads the right domain at the sort ITS
declaration records, and each product's normal form is built at its own
`sort_of_product`.

**2026-09-30: the application congruence COMPARES its binder annotation, and
so does the spine walk.** `cumul_App` was the one rule of `cumulSpec0` that
paired two nodes carrying a binder annotation and forced the two to be
IDENTICAL: it concluded about `tApp na sA sB A B t u` and
`tApp na sA sB A' B' t' u'`, one `na` for both. It now takes `na'` and
`eq_binder_annot na na'`, as `cumul_Lambda`, `cumul_Prod` and `cumul_LetIn`
always did, and concludes about `tApp na' sA sB A' B' t' u'`. The walk
`cumul_spine_inst` did the same to an annotation's `aa_name`, and it too now
compares it; `cumul_spine_inst_All2` hands back `eq_binder_annot` in place of
the equation it used to hand back.

A binder's name is not data any judgement reads. `eq_binder_annot` is
equality of the RELEVANCE alone, `All_decls_alpha_pb` relates two
declarations that agree only that far, and so does `eq_term`, whose `eq_App`
compares the two names with `eq_binder_annot`. Forcing them equal made the
congruence stricter on this one field than the alpha rule beside it, exactly
as the fixpoint congruences were stricter on a definition's sort before
2026-09-28.

The conversion boundary is where the work is, and it needs nothing new:
`conv_boundary_App` sorts the right node's product under the right name by
`conv_boundary_vass_conv`, which takes the name change already, moves the right
codomain into `Γ ,, vass na' sA A'` by `conv_boundary_dom_conv`, which takes it too,
and retypes the right head at `tProd na' sA sB A' B'` along `cumul_Prod`,
whose own conclusion changes the name. Downstream the change is mechanical:
the three induction principles, the two in `PCUICCumulSize.v`, the size
function's positional patterns, and the seven transport and congruence
proofs that build an application node. In `PCUICNormalSound.v` it is a
simplification: `normal_app_comparison_step_of_result_conv` used to build
the step under the left name and then patch the name AND the two sorts with the
alpha rule; the congruence now carries the name, so the patch is left with the
sorts alone.

Deliberately NOT touched: `cumul_beta` requires the redex's own two
annotations to agree, so `tApp na sA sB A B (tLambda na' sA sB A B t) a` does
not match it although it is well typed. That is a question about which terms
REDUCE and not about which comparisons a congruence allows, and it is decided
in the 2026-10-01 entry at the top: the equation stays, because the mismatched
redex is reached from the matching one by the application and lambda
congruences and the reduct is unchanged. `cumul_zeta` was listed here too, in
error: a `tLetIn` node carries one copy of each annotation.

**2026-09-30: the projection node's INSTANCE is COMPARED, and the pass is one
rule deep.** `cumul_Proj` shared the scrutinee's universe instance while
`eq_Proj` compares it, which was the last annotation any rule shared. It now
takes two:

    | cumul_Proj : forall p c c' u u' ... ,
        declared_projection Σ p mdecl idecl cdecl pdecl ->
        compare_sort Σ Conv s s' -> wf_sort Σ s' ->
        cmp_universe_instance (compare_universe Σ Conv) u u' ->
        consistent_instance_ext Σ mdecl.(ind_universes) u ->
        consistent_instance_ext Σ mdecl.(ind_universes) u' -> ...
        Σ ;;; Γ ⊢ tProj p u args s c ≤s[pb] tProj p u' args' s' c' : ...

The two consistency premises are not optional. Typing the right node by
`type_Proj` needs the scrutinee at `tInd p.(proj_ind) u' args'`, and the only
way there from `c' : tInd p.(proj_ind) u args` is `cumul_Ind`, which carries
`consistent_instance_ext` for each of its two instances, as `cumul_Const` does
and for the same reason: an instance comparison does not give declaredness of
either side.

`type_Proj` gains the premise for the instance it records. It is REDUNDANT:
`annotated_scrutinee_instance` in `PCUICAnnotatedProjection.v` already recovers
it from the scrutinee's typing through the typing boundary, which is what an earlier note
here said the tree did not have. It is carried anyway because
`PCUICSubstCongr.v` builds the projection congruence by induction on
`type_Proj` and sits BELOW the typing boundary, so nothing else there can supply what
`cumul_Proj` now asks. The criterion is the one `type_Ind`, `type_Construct`
and `type_Const` already follow: a rule says that the instance its node
records is declared.

`dn_neutral_proj` gains the same premise, and the choice is worth a ruling. The
alternative was to let `PCUICDeepNormal.v` reach for the typing boundary, which would make
`normal_derivation_typing`, today a `wf`-free result, depend on `wf Σ` and drag
the typing boundary under the normalization layer. Against that, a premise on a rule that
the normalization ASSUMPTION produces makes the assumption ask for more, even
though the extra fact follows from the typing it already presupposes. The
premise was chosen: the normal form records the instance as `nfProj`'s
`normal_instance u`, so the rule saying it is declared is the same criterion
again, and only three sites in the tree mention that constructor.

The proof work was `conv_boundary_Proj`. The right node is typed at its OWN instance, so
`projection_scrutinee_instance` carries the scrutinee to `tInd ind u' args'` by
`cumul_Ind` and transports the argument walk across the two instantiations of
the declared telescope, exactly as `conv_boundary_Ind` does for a saturated node. The two
instantiations of the projected field type are then related by
`declared_projection_instance_conv`, an instance of the universe instance
congruence: unsharing this annotation makes that congruence a lemma the
development NEEDS, not one it merely uses.

**2026-09-30: `cumul_Alpha` was ADMISSIBLE, and is now deleted.**
[`PCUICAlphaAdmissible.v`](pcuic/theories/PCUICAlphaAdmissible.v) derives the
rule's conclusion from the other rules of `cumulSpec0` in fifteen of the
sixteen cases. The match is stated there as `AlphaCaseStatement` and discharged
in
[`Conversion/PCUICAlphaCase.v`](pcuic/theories/Conversion/PCUICAlphaCase.v),
whose `alpha_cumulSpec0_closed` is the rule's former shape, two endpoints at
one type, with no hypothesis left. Three things about the induction are worth
the expert's eye.

The induction is on the left TERM, by `term_forall_list_ind`, and not on the
`eq_term` derivation: the derivation's nested occurrences, those under `All2`
in a telescope, a block or a match, get no induction hypothesis from the
automatic scheme. `pb` is then held at `Conv` for free, since the hypothesis is
`eq_term`, and the generalized statement would be FALSE at `Cumul`, where
`eq_term` admits a strictly larger sort while `cumulSpec0` compares universes
by equality everywhere.

The induction hypothesis types the two endpoints INDEPENDENTLY, at types that
need not agree, and states the conversion at the LEFT one's. That is forced,
not convenient. A congruence compares two stored annotations, and each side's
annotation is sorted by its own derivation at a sort no comparison relates to
the other's: at a let, the two copies of the body's type are sorted at two
existential sorts, and neither `eq_LetIn` nor `type_LetIn` relates them, so a
hypothesis that both endpoints are typed at ONE type is not available at the
recursive calls. With independent typings, reading the right endpoint at the
left type becomes a CONSEQUENCE, by conversion boundary, wherever a case wants it.
Every case ends with `conv_retarget`: a congruence concludes at the type the
left node's annotations build, and uniqueness of typing carries the comparison
to the type the statement is indexed by.

The unsharing recorded above is what closed the five cases the earlier analysis
found unreachable. A product, an abstraction, an application and a let now
compare their stored sorts and their binder annotation, so nothing is left over
after the congruence has related the subterms, and `All_decls_alpha_pb` takes a
relation on sorts, so the right endpoint's judgement reaches the left binder's
context. The two blocks needed one lemma of their own, `alpha_fix_context_cc`:
`cumul_mfixpoint` compares the bodies in the LEFT block's context, so the two
`fix_context`s are related one definition at a time, each declared type's
comparison lifted past the definitions before it.

The projection case closed with the pass above: with the instance compared,
`alpha_Proj` reads every premise of `cumul_Proj` off the two typings.

The MATCH is the case that needed a file of its own, and what it needed is a
CONTEXT relation. `cumul_Case` carries the right node retyped at the left
node's result type, and `case_comparison_step` in `PCUICAnnotatedBeta.v`
assembles the congruence from the component comparisons plus a context `Ξ` with
`conv_subslet2 Γ (c :: sind) (c' :: sind') predctx Ξ`, the right return type
read in `Γ ,,, Ξ`, and `cumul_ctx Σ (Γ ,,, Ξ) (Γ ,,, predctx)` both ways.
Taking `Ξ := predctx'` makes the first two the right side's own data, so
everything reduces to relating the two predicate contexts, and each pair of
branch contexts, by conversion. Four things about that relation are worth the
expert's eye.

The two contexts are ONE declared context instantiated twice, at two parameter
lists and at two universe instances, and the relation is built by factoring
those two differences apart. `conv_ctx_rel` in `PCUICSubstCongr.v` keeps a
declaration's sort FIXED, so it cannot relate `Θ@[u]` to `Θ@[u']` directly; the
middle context is `subst_instance_at u u' Θ`, which carries the right
instance's types beside the LEFT instance's sorts. From the left context to it,
the sorts agree and `conv_ctx_rel_subst` applies, which is the substitution
congruence and takes the two parameter lists as a `conv_subslet2`; from it to
the right context, nothing but the sorts differs, and they are compared by
`compare_sort_instances_agree`. The per-declaration comparison the first step
consumes is `instance_conv_decl_ctx`, the universe instance congruence read in
the declared context, so `alpha_inst_ctx_rel` carries the declaration and the
two instances' consistency rather than the two instantiations' well formedness,
and derives the latter from `ctx_instances_cc`. `subst_instance_at` and
`wf_local_subst_instance_at` still live in `PCUICNormalSound.v`, which is why
the file sits after it.

The predicate context's `as` BINDER is not an instance of that pattern, because
its type is not declared relative to the parameters alone: it is the inductive
applied to the extended list of the smashed parameters and the expanded
indices, and the tree has no well formedness for the declared
`ind_predicate_context` over the smashed parameters. The binder is therefore
peeled off and related on its own. Under the parameter substitution its two
types are SATURATED `tInd` nodes, so `cumul_Ind` relates them, and the walk
that congruence asks for is the node's own parameter comparisons weakened past
the index block followed by that block's variables, which the two sides share.
`case_predicate_head_args` is the computation that exhibits those arguments; it
is `PCUICCaseInstantiation.case_predicate_head_subst` stopped one substitution
earlier.

The index block, and a branch context, need no such treatment. Writing the
index block with the parameter substitution applied to the DECLARED indices
rather than to the expanded ones, which `subst_context_params_expand_lets`
says is the same context, puts it in the general pattern with
`conv_boundary_ind_telescope_decl` for the well formedness at the block's own universes; a
branch context is the same with `conv_boundary_cstr_telescope_decl` and the constructor's
arguments.

The binder NAMES are handled at the ends. A predicate and a branch each cache
the declared context up to names, and it is the cached one the typing rules
instantiate, so the relation is read at the cached contexts by two
`eq_context_upto_names` steps, whose declarations differ in nothing a
comparison looks at. `PCUICProofSubstitution.wf_local_alpha_context` moves the
well formedness across.

**The residual dependency is the universe instance congruence, and it is now
PROVED.** The conversion boundary the admissibility proof leans on itself built
conversions with `cumul_Alpha`, and four of the ten places in the build that did,
`conv_boundary_decl_type_conv`, `subst_instance_conv`, `telescope_type_eq` and
`normal_instance_conv`, were instances of

    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    Σ ;;; Γ |- t : A ->
    Σ ;;; Γ@[u] ⊢ t@[u] ≤s[Conv] t@[u'] : A@[u]

[`Typing/PCUICUnivInstanceCongr.v`](pcuic/theories/Typing/PCUICUnivInstanceCongr.v)
proves it by induction on the typing derivation with one congruence of
`cumulSpec0` per typing rule, so the derivation it builds named `cumul_Alpha`
nowhere; `typing_univ_instance_congr_decl` is the form the consumers want, at a
declaration's own universe context. Three things about it are worth the
expert's eye.

The induction is `typing_cumulSpec0_ind` with `unit` for the motive on
conversions, which is [`Typing/PCUICUnivSubstitutionTyp.v`](pcuic/theories/Typing/PCUICUnivSubstitutionTyp.v)'s
shape: the recursion only ever goes through typing. One case does transport a
conversion the input derivation already held, `type_Cumul`'s, by
`cumulSpec0_subst_instance`, so if that one used the rule the output does too.
What the theorem claims is exactly what the elimination needs: the congruence
adds no use of its own.

The annotated syntax is what makes the proof shorter than it would otherwise
be. Each congruence states the RIGHT node's sorts and instances as premises,
and those are the substituted premises at `u'`, which `typing_subst_instance`
supplies; the two annotations are compared by `compare_sort_substu` and
`subst_equal_inst_inst`. Nothing appeals to the typing boundary, because a binder node
records the sort of its codomain and its rule sorts it, so the sort the
congruence wants is already a premise. The legacy unannotated proof needed
the typing boundary for `cumul_Lambda` and `cumul_LetIn`.

Two congruences state the right node's premises in the LEFT context: a fixed
point, which types both blocks in one context, and a match, which carries the
right node retyped at the left node's result type. Both go through
`ctx_conv_ui`, the relation between `Γ@[u]` and `Γ@[u']`, which the induction's
own hypothesis for `wf_local` supplies. The annotated `cumul_ctx_pb` COMPARES a
declaration's recorded sort, so the two instantiations relate directly; the
relation over an un-annotated context would have had to keep that sort fixed,
which is the detour [`Conversion/PCUICAlphaCase.v`](pcuic/theories/Conversion/PCUICAlphaCase.v)
makes through `subst_instance_at` because `conv_ctx_rel` does keep it fixed.
The match's endpoint premise is the induction hypothesis for the rule's own
sorting of `case_type`, read backwards.

**The other six uses are not instances of it, and want nothing new.** They
relate two copies of ONE node that differ only in the annotations they store,
which is ANNOTATION alpha, and each is its node's own congruence:
`normal_product_annotation_alpha`, `normal_app_annotation_alpha`,
`normal_projection_annotation_alpha` and the two atomic and eta sites in
[`Conversion/PCUICNormalSound.v`](pcuic/theories/Conversion/PCUICNormalSound.v),
and the scrutinee comparison in
[`PCUICBranchInstantiation.v`](pcuic/theories/PCUICBranchInstantiation.v). Their
two nodes have the SAME subterms, so `cumul_Prod`, `cumul_App`, `cumul_Proj`,
`cumul_Const` and `cumul_Construct` give them with reflexivity everywhere the
congruence asks for a comparison. All six are now rewritten that way, so no
annotation-alpha site names the rule any more; the projection one reads the two
instances' consistency off `annotated_projection_inversion`, which was extended
to return it, and the constructor one off a new inversion of a saturated
constructor's typing in `PCUICBranchInstantiation.v`. It is worth being clear
that these six were never instances of the universe instance congruence: two
DIFFERENT sorts that happen to compare are not one sort at two instances.

The four that were instances of it are `conv_boundary_decl_type_conv`,
`telescope_type_eq`, `subst_instance_conv` and `normal_instance_conv`; all four
are gone.

**The first of the four is done.** `conv_boundary_decl_type_conv` already carried the
declaration, so it now reads the congruence off
`PCUICUnivInstanceCongr.instance_conv_decl` and nothing else changes.

**The tool the other three want.** The congruence is stated in the DECLARED
context, while a consumer meets the term under a substitution: a projection's
field type under the scrutinee and the parameters, a telescope's declaration
under the arguments consumed so far. `subst_instance_conv_decl` in
[`Typing/PCUICUnivInstanceCongr.v`](pcuic/theories/Typing/PCUICUnivInstanceCongr.v)
closes that gap once and for all,

    lookup_env Σ.1 c = Some decl ->
    (Σ.1, universes_decl_of_decl decl) ;;; Δ |- X : A ->
    subslet Σ Γ ss Δ@[u] ->
    Σ ;;; Γ ⊢ subst0 ss X@[u] ≤s[Conv] subst0 ss X@[v] : subst0 ss A@[u]

since a term typed at a declaration's universes is closed over the declared
context, so the ambient context is only weakened into and the substitution is
`substitution_cumulSpec0_0`. `instance_conv_decl` is the case with no
substitution.

**The telescope transport is done.** `ctx_instances_cc` relates the two
instantiations of a declared context as a typed context relation, which the
annotated syntax makes direct: a declaration records the sort of its type and
`cumul_ctx_pb` COMPARES that sort, so no re-annotation is needed. On top of it,
`ctx_inst_instances` in [`PCUICCtxInst.v`](pcuic/theories/PCUICCtxInst.v)
transports a spine from a declared telescope at one instance to the same
telescope at any equal one. The two walks consume the SAME arguments, but a let
in the telescope contributes its own body, at one instance on the left and the
other on the right, so the substitutions diverge and the walk carries a
`conv_subslet2` between them; each argument is retyped in two steps, the
instance congruence under the left substitution and then
`typing_subst_congr_list2` for the substitution at the right instance.
`conv_boundary_Ind`, `conv_boundary_Construct` and the projection's argument walk now call it, and
the old `eq_term`-based walk, with `telescope_decl_eq` and
`conv_boundary_telescope_univ_eq`, is deleted. What makes this possible is
`conv_boundary_ind_telescope_decl` and `conv_boundary_cstr_telescope_decl`, the declared telescopes'
well formedness at the declaration's OWN universes, which is
`conv_boundary_ind_telescope` and `conv_boundary_cstr_telescope` with the instantiation step
dropped.

**The walk now returns its two substitutions, and the second walk with them.**
`ctx_inst_instances_aux` in [`PCUICCtxInst.v`](pcuic/theories/PCUICCtxInst.v)
was generalised to take the two argument lists related along the LEFT
instantiation, as a `cumul_ctx_inst` of `typed_cumul`, and to return three
things at once: the right walk, the two `context_subst` facts, and the
`conv_subslet2` between the two substitutions it built along the way. The walk
never needed the right instantiation's spine as an input, because each argument
is retyped from the comparison the left walk carries. `ctx_inst_instances` is
now the same-arguments corollary, through a reflexive `cumul_ctx_inst`, and
`conv_subslet2_instances_decl` is the general one.

That single lemma replaces the whole of
`conv_subslet2_instances_aux`/`conv_subslet2_instances` in
[`Conversion/PCUICNormalSound.v`](pcuic/theories/Conversion/PCUICNormalSound.v),
about 140 lines, and with them the `subst_instance_at` detour those two needed:
`ctx_instances_cc` compares the recorded sorts instead of forcing them equal, so
the middle context that carried the left instance's annotations is not needed at
all. Both consumers, `case_predicate_conv_subslet` there and
`alpha_case_params_conv_subslet` in
[`Conversion/PCUICAlphaCase.v`](pcuic/theories/Conversion/PCUICAlphaCase.v),
already had a `declared_inductive`, so they pass `conv_boundary_ind_lookup` and
`conv_boundary_ind_telescope_decl` and nothing else changes.

**`normal_instance_conv` is gone.** Its only user was `alpha_inst_ctx_rel`, the
context-level congruence in `PCUICAlphaCase.v`, and that lemma now takes the
declaration: `lookup_env`, the declared `wf_local` of `Δ0 ,,, Θ`, and the two
instances' consistency. Each declaration's two comparisons are then
`instance_conv_decl_ctx`, `conv_boundary_decl_typing` and `decl_type_at_left` or
`decl_term_at_left`, read at the declared context and weakened into the ambient
one. The outer block `Δ0` is what makes this work: a declared index block or a
declared argument block is well formed over the parameters and never on its own,
so the lemma has to be stated over a prefix. `alpha_inst_subst_ctx_cc` and
`alpha_inst_ctx_cc` take the same data and derive all six well formedness and
context relation premises they used to be handed, from `ctx_instances_cc`; their
two call sites pass `conv_boundary_ind_telescope_decl` and `conv_boundary_cstr_telescope_decl`.

**The projection's field type is done, and it does not need the abstract
instance.** The two remaining `subst_instance_conv` sites both compared one
field type at the two instances two projection nodes record. The obstacle was
that the tree knows no typing of `proj_type` at the block's own universes: the
one it has, `declared_projection_sorting`, is read back out of
`projection_prefix_subslet` through `annotated_projection_inversion` and is
therefore already at an applied instance. Going after the declared typing of
`proj_type` itself would have meant the abstract instance, its consistency in
`(Σ.1, ind_universes md)` and the identity of substituting it, none of which the
annotated tree has.

None of that is needed, because `proj_type` is not the term whose congruence is
wanted. `instantiate_projection_type` already says that instantiating a field's
projection type is instantiating the DECLARED field, the assumption the
constructor's smashed arguments hold at that position, under the projections of
the fields before it. That field is declared, so
`annotated_wf_smash` over `conv_boundary_cstr_telescope_decl` types it at the block's own
universes, and `projection_field_data` in
[`PCUICAnnotatedProjection.v`](pcuic/theories/PCUICAnnotatedProjection.v) is
what the global environment says about it.

What the two instances then differ in is the SUBSTITUTION, not only the
instance: the fields before this one contribute their own projection nodes, at
`u` on the left and at `v` on the right. `subst_instance_conv_decl2` in
[`Typing/PCUICUnivInstanceCongr.v`](pcuic/theories/Typing/PCUICUnivInstanceCongr.v)
is the congruence under two substitutions related by a `conv_subslet2`, which is
the instance congruence under the left substitution followed by the substitution
congruence at the right instance, exactly as the telescope walk does it. The
relation between the two substitutions is `projection_prefix_conv_subslet2`,
built one field at a time: its step is the projection node's own congruence,
`cumul_Proj`, and its base is the two instantiations of the declared parameters,
which `conv_subslet2_instances_decl` gives and `annotated_conv_subslet2_smash`
smashes. `declared_projection_instance_conv` reads the whole thing off a
`declared_projection`.

**The constructor's conclusion type closes the last one.** `telescope_type_eq`
had one user, `conv_boundary_Construct`'s comparison of the two constructor conclusion
types, and the two things it wanted are now both available. The declared typing
is `conv_boundary_cstr_conclusion_decl`, which is `conv_boundary_cstr_conclusion` with the
instantiation step dropped, exactly as `conv_boundary_cstr_telescope_decl` is
`conv_boundary_cstr_telescope`: peel the two `it_mkProd_or_LetIn` blocks off
`cstr_eq` in the block's own environment and read the sort off the conclusion
with `conv_boundary_ind_exact_decl`, the saturated node's inversion stated for an
environment that shares `Σ.1`. That sort is the block's read at the ABSTRACT
instance, which costs nothing: instantiating it composes the two instance
substitutions, and `subst_instance_id_mdecl` already says that the composite is
the outer one. No abstract instance consistency and no identity of substituting
it are needed, which is what made this look expensive.

The two substitutions come from `conv_subslet2_instances_decl` applied to the
RIGHT argument list at both instances, so `conv_boundary_Construct` now composes two steps
rather than three: the substitution congruence carries the left instance's walk
from `args` to `args'`, and `subst_instance_conv_decl2` carries `args'` from the
left instance to the right one. The `eq_term` scaffolding both sides needed,
`telescope_type_eq`, `telescope_eq_substs` and `cstr_node_type_univ_eq`, is
deleted, and so is the `cumul_Cumul` step that moved the old comparison's type
from the right instance's sort back to the left's.

**2026-09-30: the rule is DELETED.** `cumul_Alpha` is gone from
[`PCUICCumulativitySpec.v`](pcuic/theories/PCUICCumulativitySpec.v) together
with its case in the three induction principles, its branch in the `eauto`
tactic of `cumulSpec0_change_pb`, its measure branch in
[`PCUICCumulSize.v`](pcuic/theories/PCUICCumulSize.v) and its thirtieth
conversion case in `typing_cumulSpec0_ind`, and with the seven places that
carried it vacuously through a transport: `PCUICWeakeningEnvTyp`,
`Conversion/PCUICOnFreeVarsSpec`, `PCUICCompletion`, `PCUICRenameTyp`,
`PCUICInstTyp`, `PCUICContextConversionTyp`, `PCUICSubstCongr` and
`PCUICUnivSubstitutionTyp`. Each of those was one bullet, so the deletion
removed code and added none.

What was the rule is now a theorem. `PCUICAlphaAdmissible.alpha_cumulSpec0`
and `PCUICAlphaCase.alpha_cumulSpec0_closed`, formerly
`cumul_Alpha_admissible` and `cumul_Alpha_admissible_closed`, say that two well
typed terms equal up to the universe constraints are related by `cumulSpec0` at
the type the comparison is indexed by. Nothing in the tree consumes them: every
place that used to appeal to the rule now names the congruence it actually
wanted, either its node's own or the universe instance congruence of
[`Typing/PCUICUnivInstanceCongr.v`](pcuic/theories/Typing/PCUICUnivInstanceCongr.v).
They are kept because the statement is the specification's own claim about
alpha equality, and a reader is entitled to see it proved rather than
assumed.

The specification is therefore free of the rule that made it non syntax
directed. Every congruence of `cumulSpec0` is now keyed on a node, and
`AlphaCaseStatement` in `PCUICAlphaAdmissible.v` remains only as the way the
match case is handed to `Conversion/PCUICAlphaCase.v`, which is downstream of
the lemmas it needs.

**2026-09-29: record eta is keyed on being a record, not on declaring a
projection, so it covers the zero-field case.** `cumul_η_record` and
`dn_normal_record` both opened with `declared_projection`, so neither could
fire on a record with no fields, which declares no projection. That is eta
for unit, and it was missing from the SPECIFICATION and not only from the
normalizer: a variable of a unit record was convertible to nothing, while
the constructor was a value, and the two had different normal forms. Lean
gives eta to a structure whatever its number of fields, and MetaLean targets
Lean.

The criterion is now `eta_record`, in `PCUICCumulativitySpec.v`: one
constructor, no indices, and `#|ind_projs|` equal to the number of the
constructor's non-let arguments. Those are the first and fourth conditions
`on_projections` records for a declaration that has projections, so on a well
formed environment every record that used to qualify still does, and a
constructor with no fields now qualifies too, vacuously. The eta expansion
itself needed no change: `record_projections` maps over `ind_projs`, so with
none `record_eta` is the constructor applied to the parameters alone, which
is the right expansion.

Because the restrictions on matching and on recursion exist FOR the sake of
eta, they move to the same criterion: `no_projs` in `case_side_conditions`
becomes `no_eta : eta_record idecl = false`, and `check_no_projections`,
which gates `wf_fixpoint`, tests the same thing. Matching on a unit record is
therefore forbidden, which costs nothing: the branch of a zero-field
constructor takes no arguments, so its body is directly available. The three
normalization rules that read `ind_projs = []` as "not a record"
(`dn_normal_construct`, `dn_normal_cofix` and the side condition of
`dn_normal_neutral`) move with them, or a unit record's constructor would
acquire two normal forms and unicity would go.

One divergence from Lean is deliberate and left open. Lean treats every
one-constructor non-indexed inductive as structure-like, including one that
declares no projections and does have fields; here that is not a record, so
matching stays available for it, and it is the only way it could be
eliminated. Closing that gap means making weak head reduction eta expand a
stuck scrutinee, which is a separate piece of work.

**2026-09-28: the two fixpoint congruences COMPARE a definition's recorded
sort instead of sharing it.** `cumul_mfixpoint` asked for
`d.(dsort) = d'.(dsort)` of the two definitions it pairs. It now takes the
sort comparison as a parameter, and `cumul_Fix` and `cumul_CoFix` instantiate
it with `compare_sort Σ Conv`, exactly as `cumul_Case` compares the sort a
predicate records. Nothing else about the two rules changes: the two declared
types are still compared at the sort the LEFT definition carries.

Every other stored sort can be shared, because the two nodes can first be
brought to the same annotation: a product by the alpha theorem, which only has
to sort the retyped node, and an abstraction by `cumul_η_fun`.
A block admits neither. Its typing is guarded, so the annotation cannot be
changed on one side and the result typed again: `type_Fix` needs
`fix_guard Σ Γ mfix`, and the guard is stable only along `upto_names`, whose
`eq_mfixpoint` holds a definition's sort fixed by `eq`. So a proof that wants
`tFix mfix idx` convertible to `tFix mfix' idx` cannot route through a third
block carrying the left sorts: it would have to type that block, and the guard
condition for it is exactly what no axiom hands over.

The equation was also making the congruence STRICTER on this one field than
the alpha rule that then stood beside it. That rule related any two well typed
terms that are `eq_term`, and `eq_term` on a block is `eq_mfixpoint` with
`cmp_sort Conv`, which compares a definition's sort up to the constraints. So
two well typed blocks differing only in such an annotation were already
convertible, and only the congruence refused to say so.

What forced the question is deep-comparison soundness. The normal form of a
block records each definition's sort and `normal_form_eqb` compares it with
`normal_sort_eqb`, that is up to the constraints, as it compares every sort.
Two derivations that agree there hand the soundness proof `eq_sort`, never the
equation, and no inversion can produce the equation, since the sorts are part
of the two given terms. Without this change the neutral fixpoint case and the
cofixpoint case of `PCUICNormalSound.v` are not provable at all.

Downstream this is mechanical: `cumul_mfixpoint_dep`, `cumul_mfixpoint_impl`
and the three induction principles thread the parameter, and the transport
lemmas of `PCUICCumulSize.v`, `PCUICWeakeningEnvTyp.v`, `PCUICCompletion.v`
and `PCUICContextConversionTyp.v` carry the comparison instead of the
equation, using the `csort_wk` and `csort_cp` that were already there for
`cumul_Case`. `PCUICConversionBoundary.conv_boundary_Fix` and `conv_boundary_CoFix` never read the
equation: they retype the right endpoint along the comparison of the two
declared types.

**2026-09-26: a universe instance moves a definition's recorded sort, and
`closedu` tests it.** `subst_instance` on `tFix` and `tCoFix` mapped the two
mfixpoints with `map_def`, which keeps `dsort` as it stands, and `closedu`
tested a definition with `test_def`, which does not look at `dsort` either. Both
now use the sort-aware forms: `map_def_su (subst_instance_sort u)` in
`PCUICAst.subst_instance_constr`, the same in
`PCUICGuardCondition.subst_instance_mfix`, and an explicit `closedu_sort k
d.(dsort)` conjunct in `closedu`.

It is the criterion the rest of the annotation already obeys, at the one node
that was missed: a definition records the sort of its type, `on_def_type` types
the type AT that sort, and `fix_context` puts it on the `vass` it builds, so the
sort is one of the term's universes. Leaving it behind makes
`closedu_subst_instance` false outright, since a fixpoint whose `dsort` mentions
a universe variable is then reported closed while its instantiation changes it,
and it would break universe substitution for typing at `type_Fix`, whose
instantiated premise has to be `dtype@[u] : tSort (dsort@[u])`. The declaration
side of the same question was already settled this way:
`subst_instance_decl` is `map_decl_su` for exactly this reason. Lifting,
substitution, `closedn` and `noccur_between` keep plain `map_def` and
`test_def`, since a sort carries no de Bruijn variable.

Three proofs in the ported prefix grow a case for it (`subst_instance_lift`,
`subst_instance_subst` and `shift_subst_instance`), and `PCUICAst.v` gains the
three `map_def_su` counterparts of `BasicAst`'s `map_def` specifications that
those cases rewrite with.

The same question arises once more for the maps a universe instance makes on the
DECLARATIONS, and it is settled the same way in
`Conversion/PCUICUnivSubstitutionConv.v`: the `UnivSubst` instances of `def`, of
`predicate`, of `constructor_body`, of `projection_body` and of the two inductive
bodies all take a function for sorts and apply it to every sort field, which
means `map_context_su` for the declarations of a constructor's arguments and of
an inductive's parameters and indices, and `fu` for an inductive's own sort, for
the sort of its arity, for a projection's `proj_sort` and for a predicate's
`psort`. The term-level maps of `Common.Environment`, which lift and
substitution use, keep those sorts unchanged, and rightly so.

**2026-09-25: `wf_local` types a declaration AT the sort the declaration
records.** `All_local_env`, in `common/theories/EnvironmentTyping.v`, took the
sort as a constructor argument and constrained nothing about it, so from
`wf_local Σ (Γ ,, vass na s A)` one got SOME sort `s'` with `Γ |- A : tSort s'`
and nothing tied `s'` to the `s` the declaration records. Its two constructors
now take `j_vass_s na t s` and `Judge (Some b) t (Some s) (Some
na.(binder_relevance))`, and `on_local_decl` reads `j_decl_s d (Some
d.(decl_sort))`.

What forces it is `Typing/PCUICContextConversionTyp.v`. `All_decls_alpha_pb`
compares two declarations' types at the sort they share, which is the sort a
binder node built from either of them records, and `cumul_ctx_pb_refl` builds
that comparison out of `wf_local` alone; `PCUICValidity.v`,
`PCUICInjectivity.v`, `PCUICCaseRight.v` and `Typing/PCUICSubstCongr.v` all
call it that way. It is the same criterion as the one that gave `type_App` the
binder's judgement, one level down: a declaration records a sort, so what is
well formed has to be well formed AT that sort, or the sort is determined by
nothing and unicity of typing fails for every term the context is used to
build.

`type_local_ctx` and `sorts_local_ctx` follow, for the same reason and in the
same file: they are what makes a DECLARED context well formed, so an
assumption's recorded sort is the sort the walk is indexed by (the equation is
a component of the walk) and a let's is its own. Without that, the recorded
sorts of an inductive's parameters, indices and constructor arguments would be
constrained by nothing.

**2026-09-25: `type_App` carries the binder's judgement.** Its first premise was
`Σ ;;; Γ |- A : tSort sA`; it is now
`lift_typing typing Σ Γ (j_vass_s na A sA)`, which is that typing together with
`isSortRel sA na.(binder_relevance)`. `type_Prod` and `type_Lambda` already take
their domain premise in this form, and `cumul_App` gained it earlier for its own
reason, so the four rules that put `vass na sA A` in a context now agree.

What forces it is renaming, and after it substitution and weakening. The
codomain is typed in `Γ ,, vass na sA A`, so transporting that premise means
rebuilding the declaration in the target context, and `wf_local` types a
declaration at an EXISTENTIALLY quantified sort: from
`wf_local Σ (Γ ,, vass na sA A)` one gets some `s` with `Γ |- A : tSort s` and
`isSortRel s na.(binder_relevance)`, and identifying that `s` with the `sA` the
node records is unicity of typing, which is a theorem about the annotated syntax
and not available this early. The premise is what every other binder rule
carries for exactly the same reason, and it rules nothing out: a relevance
mismatch between a binder and its domain's sort is already impossible in a
well-formed term.

The cost is one field in the two induction principles of `PCUICTyping.v`, in
`typing_size` and in `typing_size'` and `typing_cumulSpec0_ind` of
`PCUICCumulSize.v`, where the premise's size becomes the judgement's. Nothing
downstream had to change: `PCUICConversionBoundary.v` had the judgement at hand in
both places where it builds a `type_App`, and the rest of the ported prefix
rebuilt unchanged.

**2026-09-25: `type_LetIn` sorts the let's body type.** The rule gains
`Σ ;;; Γ ,, vdef na s b B |- A : tSort sA` between its judgement premise and the
body's typing, exactly where `type_Lambda` sorts its codomain. `sA` stays
quantified rather than moving onto the node, as it already does at `cumul_zeta`
and at `cumul_LetIn`.

What forces it is the substitution congruence, `Typing/PCUICSubstCongr.v`, and
the reason is the annotated syntax itself. `A` is an ANNOTATION on
`tLetIn na s b B t A`, so the two substitutions of the congruence move it too,
and the two let nodes being compared carry `A.[σ]` and `A.[σ']`. `cumul_LetIn`
therefore asks for `codom ≤s[Conv] codom' : tSort s2`, as it must: without that
premise nothing would constrain the right endpoint's copy of the annotation, and
the rule would be unsound. Only a typing premise on `type_LetIn` supplies the
induction hypothesis that comparison needs. The typing boundary does not: it gives
`Σ ;;; Γ ,, vdef na s b B |- A : tSort s2`, which is the sorting and not the
comparison, and it is not reachable from this file in any case, since
`PCUICValidity.v` sits outside the block the direct conversion boundary rests on.
Going round `cumul_LetIn` through `cumul_zeta` and transitivity does not help
either: the two zeta reducts are related at `(A{0 := b}).[σ]` and
`(A{0 := b}).[σ']`, so moving one to the other's type asks for the same
comparison.

This is the `type_App` finding one node over. There too a rule omitted a premise
about an annotation it records because its own conclusion did not need it, and
there too the congruence that has to compare the annotation could not be built
without it. The criterion both cases settle on is that every annotation a node
carries has to be TYPED by the rule that builds the node, not merely
well-formed in some derivation that the typing boundary could recover.

The cost is one field in the two induction principles of `PCUICTyping.v` and in
`typing_cumulSpec0_ind` of `PCUICCumulSize.v`, both size functions, and one
bullet in the `tLetIn` case of each transport: `Typing/PCUICRenameTyp.v`,
`Typing/PCUICInstTyp.v` and `Typing/PCUICContextConversionTyp.v` now pass the
new premise's induction hypothesis the way they already passed the codomain's at
`type_Lambda`. `Typing/PCUICClosedTyp.v` and `Typing/PCUICWeakeningEnvTyp.v`
needed no change at all.

**2026-09-25: `type_Proj` walks the parameters its node records.** The rule gains
`ctx_inst (typing Σ) Γ args (List.rev (ind_params mdecl)@[u])`, the walk of the
node's parameter list down the inductive's declared parameters at the instance
the node records, exactly as `type_Ind` and `type_Construct` walk the arguments
they carry. `#|args| = ind_npars mdecl` stays, since `cumul_Proj` keeps it too.

The reason is the one above, at the third node that carries duplicated data.
`tProj p u args s c` records `args`, the substitution moves them, and
`cumul_Proj` therefore compares the two sides' copies with a `cumul_ctx_inst`
down the declared parameters. Nothing in `type_Proj`'s old premises gave that
comparison: the scrutinee's typing `Σ ;;; Γ |- c : tInd p.(proj_ind) u args`
carries the list but not a walk over it, and recovering one would mean inverting
a typing at an inductive node.

**2026-09-25: `on_def_type` types a definition's type AT the sort the definition
records.** In `common/theories/EnvironmentTyping.v` it was
`TypRel d.(dtype) d.(dname).(binder_relevance)`, whose universe field is `None`,
so from `All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix` one got SOME sort
for each `dtype` and nothing tied it to the `dsort` the definition records. It is
now `TypUnivRel d.(dtype) d.(dsort) d.(dname).(binder_relevance)`.

This is the `wf_local` finding at the top of this file, one constructor over, and
it is forced the same way: `cumul_mfixpoint` compares two definitions' types AT
the sort they share, which is the sort `fix_context` puts on the `vass` it builds
out of either of them, so the fixpoint cases of the substitution congruence
cannot produce that comparison from an existentially quantified sort. A `def`
records a sort for the same reason a declaration does, and the criterion has to
apply to both.

The payoff is that `Typing/PCUICSubstCongr.v` no longer imports the typing boundary, and
with it the whole projection-typing-boundary layer. Its import list is now the ported
prefix and nothing beyond it, which is what the block through this file was
measured to be. Two theorems moved to keep it that way. `conv_subst0`, the
one-hole case, was proved on its own by exposing the substitution as a beta
redex, which needed `type_Sort` and hence `wf_sort` of the codomain's sort from
`PCUICWfUniverses.v`; it is now a corollary of `typing_subst_congr_list` at a
substitution list of length one, and needs nothing.
`conv_subst_proj_of_ind_params` moved to `PCUICValidityFull.v`, beside its
sibling `validity_proj_of_ind_params`, because its other two ingredients,
`proj_type_under_record_binder` and `projection_type_valid`, are theorems of
that layer and are not assumptions to be restated.

Two pieces of generic bookkeeping about `ctx_inst` and `All2i`, `ctx_inst_All`
and `all3_of_all2i`, were only available in `Typing/PCUICUnivInstanceCongr.v`,
which is far downstream. They are stated in `Typing/PCUICSubstCongr.v` for now,
with a comment saying that `ctx_inst_All` belongs beside
`PCUICTyping.ctx_inst_length`; the copies in `Typing/PCUICUnivInstanceCongr.v`
become redundant once the port reaches that file and should be deleted then.

**2026-09-25: the type of a saturated node is computed from the telescope its
arguments instantiate.** The two rules `type_Ind` and `type_Construct` have to
give a fully applied node a type, and that type has to be a FUNCTION of the
node, since unicity of typing is what the annotation exists for. The decision,
which the conversion rules then mirror:

*Full application is a `ctx_inst` against the declaration's telescope.*
`type_Ind ind u args` asks for
`ctx_inst (typing Σ) Γ args (List.rev (subst_instance u (ind_params mdecl ,,,
ind_indices idecl)))` and concludes at `tSort (ind_sort idecl)@[u]`, the sort of
the inductive and not its arity. `type_Construct ind i u args` asks for the same
against `cstr_telescope ind mdecl cdecl u`, which is
`subst_instance u ind_params ,,, subst_instance u (cstr_args cdecl)` and no
longer substitutes the block's inductives away, since a constructor argument
names them. This is the shape `case_side_conditions.ind_inst` already used for
the scrutinee's type, so the scrutinee's own typing becomes an instance of
`type_Ind` rather than a separate premise.

*The conclusion's indices come from the telescope substitution, which is a
function of the arguments.* A constructor's conclusion is
`tInd ind u (params ++ cstr_indices)` where the parameters are the first
`context_assumptions (ind_params mdecl)` entries of `args`, and the indices are
`cstr_indices cdecl` at `u` under the substitution the arguments make, and
`cstr_node_type` is the function that computes it. The substitution has to be a
function of the arguments and NOT a projection out of a `ctx_inst` derivation: a
type read off a derivation would make the two sides of a conversion carry
different types for the same term.

The walk itself is `expand_lets` over the constructor's telescope, followed by
substituting `List.rev args`, rather than a new fixpoint beside `app_spine_tel`.
A let of the telescope consumes no argument and contributes its own body, which
is exactly what expanding the lets does, so the two are the same walk; and this
spelling is the one `case_branch_type_gen` already uses to compute a branch's
indices, over the parameters alone, which is the same walk stopped one telescope
earlier. Writing the constructor's conclusion the same way keeps iota's two
sides computed by the same function, and it needs nothing new in
`Environment.v`.

*The two congruences compare arguments against the same telescope.* `cumul_Ind`
and `cumul_Construct` use `cumul_ctx_inst`, which is already in
`PCUICCumulativitySpec.v` and already walks a telescope comparing two lists of
plain terms, where the annotated version needed `cumul_spine_inst` to compare
each annotation field by field. The type both sides are compared at is the one
the LEFT node's arguments give, as everywhere else in this relation, which is
indexed by one type. The predicate's `pparams ++ pindices` and a projection's
parameters move to `cumul_ctx_inst` for the same reason, so NO rule of
`cumulSpec0` uses `cumul_spine_inst` any more: the one spine that remains, the
application of the case motive, is computed from the predicate context by
`app_spine` rather than stored, so a congruence has nothing to compare there.
`cumul_spine_inst` is kept for the consumers that compare a `mkApps` of real
application nodes.

*`type_of_constructor` is no longer the type of any term.* It is the declared
type of the constructor seen as a function, a product telescope, and there is no
term of that type any more, since a constructor node is saturated. It stays as
the declaration's stored type, which `on_ctype` is about, and `type_Construct`
and `cumul_Construct` conclude at `cstr_node_type` instead.

**2026-09-25: the guard condition is stable along LOOKUP AGREEMENT, and so is
the weakening of typing.** The `guard_extends` field of `GuardCheckerCorrect`
asked for `extends Σ Σ'`; it now asks for `lookup_agree Σ.1 Σ'.1`, which is
weaker, so the axiom is stronger. A guard condition reads the environment only to
look declarations up, so it is stable under any environment that answers those
lookups the same way and declares at least as much, and every concrete checker
satisfies that; but it IS a widening of an axiom and that is why it is recorded
here.

`lookup_agree Σ Σ'` asks for four things: the universes grow, the retroknowledge
grows, a declaration the source LOOKS UP is looked up unchanged by the target, and
a declaration the source CONTAINS is contained in the target. Those four are
everything the weakening of typing over the global environment uses about an
extension, and `weakening_env_all` is now proved along them, with NOTHING asked of
the target's well-formedness. `weakening_env_typing` and its relatives keep their
`extends` interface, derived through `extends_lookup_agree`, which is where the
target's well-formedness is still used.

What forces the change is the ARITIES environment. A constructor's type, its
arguments and its indices are typed in `arities_env Σ kn mdecl`, so transporting
an `on_global_decl` along an extension has to move them from
`arities_env Σ kn mdecl` to `arities_env Σ' kn mdecl`, where `Σ` is the prefix at
which the block was checked and `Σ'` the whole environment. That target is not
well formed, since `kn` occurs twice, and `extends` does not hold between the two,
since it compares whole `lookup_globals` lists and the target's list at `kn` gains
an entry. Lookup agreement does hold, because the arities declaration shadows the
block's own. So `weaken_arities_prop_typing` is now a THEOREM, and the
`on_declared_*` family no longer carries it as a hypothesis. This closes the
weakening obligation that the fully applied nodes were known to leave.

**2026-09-25: `cumul_App` carries the binder's judgement.** It gains
`lift_typing typing Σ Γ (j_vass_s na A sA)`, which its two sibling congruences
`cumul_Prod` and `cumul_Lambda` already had.

What forces it is the RIGHT endpoint of the congruence. The right node is
`tApp na sA sB A' B' t' u'`, so retyping the right-hand head at
`tProd na sA sB A' B'` needs that product SORTED, and `type_Prod` needs the
binder's relevance. `type_App` does not, which is why the typing rule has no such
premise and why the omission was easy to miss; and the relevance cannot be
recovered from the context either, because `wf_local` stores a declaration's sort
existentially, so it gives some sort for `A` and the relevance of THAT sort, not
of `sA`. The alternative was to sort the left product by the typing boundary and invert its
typing, which costs `PCUICValidity.v` and an inversion lemma for one premise.

**2026-09-25: iota and projection carry the constructor's walk, in place of
injectivity.** The two reduction rules whose reduct needs the constructor's
arguments, `cumul_iota_rel` and `cumul_proj`, each gain two premises. They are
what makes the conversion boundary of those rules provable without Property 1, and
they are the last place where the criterion for the annotation, that a node
carries what its rule speaks about, had not been applied to a reduction rule.

*The walk.* `ctx_inst (typing Σ) Γ args (List.rev (cstr_telescope ind mdecl cdecl
v))`: the constructor node's arguments instantiate the constructor's telescope at
the instance `v` that the CONSUMER records, which is `p.(puinst)` for iota and the
projection node's `u` for a projection. The scrutinee's own typing supplies this
walk only at the constructor node's instance, and a branch, or a projection's
type, is typed at the consumer's. Relating the two instances is injectivity of a
`tInd` node. The walk is what the reduct's substitution is built from.

*The equation.* `cstr_node_type ind mdecl cdecl v args = <the type the scrutinee
is used at>`, that is `tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)` for
iota and `tInd p.(proj_ind) u pars` for a projection. This is the half that
injectivity used to supply: it splits `args` into the consumer's parameters and
the constructor's own arguments, and it pins the indices the motive is applied to.
Stating it as an equation between the two `tInd` NODES rather than as two
equations on the lists is what keeps it one premise; the split follows because
the parameters number `context_assumptions (ind_params mdecl)` on both sides.

The constructor node's own instance stays free in both rules. Forcing it to equal
the consumer's would be simpler, but it would lose genuine redexes: a scrutinee
whose instance is merely CONVERTIBLE to the predicate's could then not be reduced
by the rule, and recovering it would need exactly the injectivity the decoration
exists to avoid. `cumul_proj` also gains `declared_projection`, which it did not
carry at all, and `cumul_iota_rel` gains `nth_error idecl.(ind_ctors) c = Some
cdecl`; both are what name the `cdecl` the telescope belongs to.

`type_Proj` carrying a parameter subslet, which an earlier plan paired with these
two decorations, is NOT done and is no longer needed for conversion boundary, since
`cumul_proj` carries the walk itself.

**2026-09-25: the environment size counts constructors and projections.** A
constructor's type, its arguments and its indices are typed in
`arities_env Σ kn mdecl`, so any result proved by recursion on the global
environment has to recurse into that environment, and it has exactly as many
declarations as the environment declaring the block does. `globenv_size` of
`PCUICTyping.v` therefore weighs a declaration by one PLUS one for each
constructor and each projection it declares, which makes the arities environment
strictly smaller whenever the block has a constructor to look at.

No measure can do better: for a block with neither a constructor nor a
projection, `arities_decl mdecl` IS `mdecl`, and that is exactly the case where
there is nothing to recurse into. So the decrease is available only at a
constructor, and `typing_ind_env_app_size` walks the bodies and the constructors
with `forall_nth_error_Alli` and `All2_from_nth_error` instead of `Alli_impl` and
`All2_impl`, in order to keep the positions that say the block has one.

The same rules need the arities environment to be WELL FORMED, which
`wf_arities_env` proves from the block's own `on_inductive`: every field of
`on_ind_body` either speaks of data `arities_body` keeps unchanged, or is about
the constructors and the projections, which it removes, so `on_constructors`
becomes empty, `on_projections` is vacuous and `check_ind_sorts` has no
constructor sort left to compare. This is the first half of the weakening
obligation that the fully-applied change was known to leave; the other half, a
weakening from the arities environment to the full one, is still open and is
what `PCUICValidityCtor.v` will need in order to use `on_ctype`.

**2026-09-25: fully applied inductive types and constructors.** `tInd` and
`tConstruct` carry their arguments: `tInd ind u args` is an inductive type
applied to its parameters and its indices, and `tConstruct ind n u args` is a
constructor applied to the parameters and to its own arguments. The syntax
change is carried out in `common` and in `PCUICAst.v`; the rules that read it,
from `PCUICTyping.v` on, are the rest of the port. The items below are the
consequences, each with what forces it.

*The arguments of a fully applied node carry NO annotation.* They are a
`list term` and not a spine of `app_annot`. The annotation of an application
node exists because the product a `tApp` walks through is not a function of the
head and the argument; the telescope a fully applied node walks IS a function of
the node, since the declaration supplies `ind_params ,,, ind_indices` for a
`tInd` and `ind_params ,,, cstr_args` for a `tConstruct`. Uniqueness of typing,
which is what the annotation is for, therefore holds without one: the type of
`tInd ind u args` is `tSort (ind_sort@[u])` and the type of a constructor node
is a `tInd` node.

*Full application is what makes the representation unique, and the typing rules
are what require it.* Nothing may apply such a node any further: if a partly
applied `tInd` were typable, then `tApp .. (tInd ind u args) a` and
`tInd ind u (args ++ [a])` would be two terms for one type, and conversion would
need a rule identifying them. So `type_Ind` asks for the whole of
`ind_params ,,, ind_indices` and `type_Construct` for the whole of
`ind_params ,,, cstr_args`, and the type of a saturated node is never a product.
The gain beside uniqueness is that iota reads a constructor's arguments off the
node instead of decomposing a spine.

*The predicate's two spines and a projection's parameters lose their
annotations.* `pparams`, `pindices` and the `params` field of `tProj` are
`list term` again, because the scrutinee's type is now the node
`tInd ci.(ci_ind) puinst (pparams ++ pindices)` rather than a `mkApps` of an
annotated spine. This REVERSES the part of the 2026-09-24 entry that made
`app_annot` precede `term`: nothing inside `term` needs it any more. It is left
parameterised by `term` all the same, since `mkApps` still takes a spine of real
application nodes and the record costs nothing where it stands.

*A constructor type NAMES its own block, and `inds` is gone.* `inds` built the
substitution that replaced a block's inductives, seen as variables of
`arities_context`, by `tInd` nodes. A fully applied `tInd` carries its
arguments, so no substitution can produce one: substituting a head into
`mkApps (tRel k) args` gives `mkApps (tInd ind u []) args`, which is not the
node. So `cstr_concl` is `tInd (mkInd kn i) (abstract_ind_instance mdecl) args`,
`cstr_type` is a CLOSED term, `type_of_constructor` is `subst_instance u
(cstr_type cdecl)` alone, and `arities_context` and the `inds` field of the
`TermUtils` signature are deleted. The instance a declaration stores its terms
at is the block's abstract one, exactly as `on_proj_type` already stored
`proj_type`. `map_constructor_body` and `map_one_inductive_body` lose the
arities depth for the same reason, and `on_proj_type` loses its `inds` layer,
which is index-neutral because the variables it removed no longer occur.

*A constructor is typed in the environment extended with its block's ARITIES.*
There is nothing left for a context of arities to bind, and a named reference
needs a declaration to look up, so `on_ctype`, `on_cargs` and `on_cindices` are
stated at `arities_env Σ kn mdecl`, which is `Σ` with the block declared under
`kn` and every constructor and projection removed. That is what Lean's kernel
does: it adds the inductive types, then checks the constructor types against
them. Stripping the constructors is not a detail. It keeps a constructor's type
from speaking about a constructor of the same block, and it is also what keeps
the well-formedness of a global environment from depending on itself:
`on_global_decl_arities_decl` transports the stripped declaration from one
predicate to another using only the fields that speak about the arities, and the
impl lemmas (`on_global_decl_impl_full`, `on_global_decl_impl_only_config`,
`on_global_decl_impl_simple`, `on_global_env_impl_config`,
`on_wf_global_env_impl_config`) build the extended environment out of it. They
each gained one hypothesis, an implication between the predicates at the
arities-extended environment, restricted to the block of the declaration at
hand.

*The obligation this creates is a weakening, and it is not written yet.*
Anything that uses `on_ctype` in the environment where the block is FULLY
declared, `PCUICValidityCtor.v` first of all, needs to transport a derivation
from `arities_env Σ kn mdecl` to `Σ`. That is not the usual weakening by
extension, since the arities declaration is refined rather than extended: the
two environments agree except that one declaration gains its constructors and
projections. The lemma is provable, because the data a typing rule reads off an
inductive declaration (its parameters, indices and sort) is the same in both,
and a derivation in the stripped environment cannot mention a constructor, a
projection or a case of the block, which is exactly what positivity forbids as
well. It belongs to the weakening layer, and the port has to add it there.

*Positivity is stated with a new test, `no_ind_occ`.* Positivity used to say
"the block does not occur here" with `closedn` and `noccur_between`, which
worked because an occurrence was a variable above the constructor's telescope.
An occurrence is now a name, so the `Term` signature gains
`no_ind_occ : kername -> term -> bool`, which rejects every `tInd`,
`tConstruct`, `tCase` and `tProj` of the block, and `no_block_occ kn Γ t` is the
conjunction of it with `closedn #|Γ| t`. `mdecl_at_i` identifies the block by
name and body index instead of by a de Bruijn index, and a recursive occurrence
is required to be at the block's own abstract instance, since a recursive
occurrence is the same inductive and not another instance of it. The two
notations for the positivity relations are gone: their new argument would put a
comma or a bar next to a term, which the parser already reads as a pair.

*`ind_type_sort` survives its own justification.* The 2026-09-24 entry
introduced it because `arities_context` built a `vass` out of `ind_type` alone.
That context is gone, and the field is now read only by `idecl_binder`, which
builds a declaration whose binder NAME is all that `wf_predicate` looks at. It
is kept for now, because the arity's sort is real data that
`ind_type_sort_eq` pins, but it is the next candidate for removal if nothing
comes to need it.

**2026-09-24: the annotated syntax forces eight changes to the spec.**
Branch `annotated-syntax-port` carries out the full annotation of section 1b
of [`SOUNDNESS_COMPLETENESS_PLAN.md`](SOUNDNESS_COMPLETENESS_PLAN.md). Each
item below is forced by the annotation rather than chosen, and each is listed
with what forces it.

*A let is typed by its zeta reduct.* `tLetIn na sB b B t T` records `T`, the
type of `t`, and the node's type is `T {0 := b}`. `type_LetIn` therefore stops
concluding at `tLetIn na b B A`. That conclusion cannot be kept: the type of a
let-type is again a let, so writing it down needs the sort of `T` in a field
the node does not have. Instantiating is also what Lean's kernel does for
`letE`, so this moves the spec towards the target rather than away from it.

*Declarations carry the sort of their type.* `context_decl` gains
`decl_sort`. `mkProd_or_LetIn` turns a declaration into a `tProd` or a
`tLetIn`, and both record the sort of the bound variable's type, which the
name, the body and the type do not determine.

*Fixpoint definitions carry the sort of their type.* `def` gains `dsort`,
because `fix_context` turns each definition of a mutual block into a `vass`.

*Inductive bodies carry the sort of their arity.* `one_inductive_body` gains
`ind_type_sort`. It is `it_sort_of_prod` of the parameters and the indices
over `Sort.super ind_sort`, but `arities_context` builds a `vass` out of
`ind_type` alone and never sees the parameters, so the record carries it. The
well-formedness condition that ties it to `ind_arity_eq` is still to be added.

*Context relations compare sorts.* `All_decls` and `All_decls_alpha` take a
relation on sorts beside the relation on terms. Requiring the two sorts to be
EQUAL was the alternative and is wrong: the universe instance congruence
relates `t@[u]` and `t@[u']` at equal universes, not at identical ones, so a
context relation that demanded identical declaration sorts would not be closed
under it.

*The context builders thread a sort.* `it_mkProd_or_LetIn \Gamma s t` takes
the sort of the type `t`, and `it_sort_of_prod` computes the sort of the
result. `it_mkLambda_or_LetIn \Gamma T s t` takes the type of `t` and that
type's sort, since an annotated `tLambda` records its codomain.

*Projections carry their instance and parameters.* `projs` takes the universe
instance and the parameter list of the scrutinee's type, because an annotated
`tProj` records both.


*The application rule loses its paranoid premise.* `type_App` stops asking for
`Σ ;;; Γ |- tProd na A B : tSort s` and asks instead for the two premises that
one is built from, `Σ ;;; Γ |- A : tSort sA` and
`Σ ;;; Γ ,, vass na sA A |- B : tSort sB`. The more primitive pair is what
supplies `sA` and `sB` to the node. It is also what makes the criterion for
the annotation come out right: the annotation carries exactly the variables
that the rule's premises and conclusion speak about, so inverting a typing
derivation returns the node's own data instead of whatever the derivation
happened to use. The two consequences are carried: `tProj` records the sort of
the instantiated projection type, and `projection_body` gains `proj_sort` so
that `projs` can supply one per projection; the predicate gains `psort`, pinned
by a new `sort_eq` field of `case_side_conditions` exactly as `indices_eq`
already pinned the indices, which were on the node already. Since the rules
type their scrutinees at `mkApps (tInd ...) args`, the projection's parameter
list and the predicate's `pparams` and `pindices` are all `list app_annot`, and
`app_annot` moves ahead of `term`, parameterised by it, so that the predicate's
spines can live inside `term`.

*Spines are COMPUTED from the context they walk, and no declaration stores
one.* `app_spine \Gamma s T args` in `Environment.v` annotates the application
of a head of type `it_mkProd_or_LetIn \Gamma s T` to `args`. It recurses on
the telescope, outermost declaration first, carrying the arguments taken so
far; a let declaration consumes no argument and puts its body into that
substitution, which is the zeta step. The recursion is structural, so it needs
no fuel. This REVERSES the earlier decision to store `cstr_param_spine`,
`ind_param_spine` and the annotation of `cstr_indices`, and the reason is that
storage cannot cover every case: `case_branch_type_gen` applies the predicate
`ptm` to the indices and the constructor application, and `ptm` is a parameter
of that definition rather than a field of anything in the global environment.
Keeping storage would have meant putting those spines on the `tCase` node,
which the criterion below does not ask for, since a node carries what its
typing RULE speaks about and a branch type is a definition, not a rule.

The rule to apply when a new spine appears is therefore: if the telescope is
available as a context, compute; store only what a typing rule's node must
carry. The earlier argument that computing needs fuel is about walking a TYPE
past a `tLetIn`, and does not apply to walking a CONTEXT.

`cstr_concl` now reads its annotations off `ind_params ,,, ind_indices`, which
`ind_arity_eq` says is the telescope of `ind_type`, and needs no lifting into
the constructor's context because an arity is typed in the empty context.
`case_branch_type_gen` gains the predicate's sort and its binder names, since
`ptm`'s type is `it_mkProd_or_LetIn pctx (Sort.super psort) (tSort psort)` and
the annotations have to name the same binders `ptm` abstracts over.

A related choice, forced rather than open: `on_one_decl`, the one-step
context reduction of `PCUICOnOne.v`, requires the two declarations to carry
the SAME sort. Reducing a declared type does not change the sort it was
declared at, and leaving the sorts unrelated would let a context step change
data that no reduction produces.

*Positions do not order the annotation's own terms.* `positionR`, the order
that `Syntax/PCUICPosition.v` puts on positions and that the reduction machine
recurses on, relates `app_r` to `app_l` and otherwise only goes deeper. The
annotated syntax adds `app_dom` and `app_cod`, and they are deliberately left
unordered against everything: the machine descends into a head and then into
arguments, and never into the product an application node duplicates, so a
larger order would have to be justified by a use that does not exist. If a
later pass does need to reduce inside an annotation, this is the definition to
revisit, together with `Acc_posR_cons`, which is stated for every choice
except `app_l` precisely because `app_l` is the only one with a choice below
it.

*A congruence compares an annotation at the types its typing rule gives it,
and that is what kills the paranoid premises.* `type_App` no longer asks for
`Σ ;;; Γ |- tProd na A B : tSort s` but for the two premises it is built from,
and `cumul_App` mirrors it by turning those two into CONVERSIONS,
`Σ ;;; Γ ⊢ A ≤s[Conv] A' : tSort sA` and
`Σ ;;; Γ ,, vass na sA A ⊢ B ≤s[Conv] B' : tSort sB`. One premise then does two
jobs: it compares the duplicated field, and, since a conversion at `tSort s`
types both of its sides at `s`, it supplies the typing the paranoid premise used
to assume. `cumul_Lambda` and `cumul_LetIn` gain the same treatment for the
codomain and for the let's body type, and `cumul_LetIn` concludes at the ZETA
REDUCT, as `type_LetIn` does. The sorts are SHARED between the two sides rather
than compared, because a typed conversion is indexed by one type; the untyped
`eq_term_upto_univ` compares them instead, and that asymmetry is the same one
recorded just below for declarations.

*A SPINE is compared annotation by annotation, not argument by argument.*
`cumul_predicate` compares `pparams ++ pindices` against the declared
telescope, and a projection node's parameters are compared the same way. Both
blocks are spines, so the comparison walks them with a new `cumul_spine_inst`,
the spine analogue of `cumul_App`: per assumption declaration of the telescope
it compares the annotation's domain at the sort the declaration records, its
codomain under that declaration's binder at the sort the annotation records,
and its argument at the type the telescope gives, and then recurses on the
telescope substituted by that argument; a let declaration consumes no
annotation, as in `app_spine_tel`. The shortcut of comparing only `map aa_arg`
and letting the annotations follow does not work, even though a spine is
computed from the telescope it walks: `app_spine_tel` builds an annotation's
domain as `subst σ 0 d.(decl_type)` out of the arguments taken SO FAR, and the
two sides of a conversion have different argument lists, convertible but not
equal, so their annotations hold genuinely different terms. The name and the
domain sort come from the declaration and are shared by the two annotations,
as every sort of a typed conversion is.

**2026-09-25: the typed conversion and the typing relation, annotated.**
`PCUICCumulativitySpec.v` and `PCUICTyping.v` now compile against the
annotated syntax. Beyond the congruences recorded above, the following were
decided while porting the remaining rules; each is a reading of the same
criterion, that a node carries what its rule speaks about and that duplicated
data is compared at the types the typing rule gives it.

*The type of a match is the motive applied to a COMPUTED spine.* `case_motive`
and `case_type` are defined once in `PCUICCumulativitySpec.v`, which precedes
`PCUICTyping.v`, and every rule that types or reduces a `tCase` uses them:
`type_Case`, `cumul_Case`, `cumul_iota_rel` and `cumul_iota_irrel`. The motive
is `it_mkLambda_or_LetIn predctx (tSort p.(psort)) (Sort.super p.(psort))
p.(preturn)`, so the predicate's own sort is what the motive is built from, and
the application of the motive to the indices and the scrutinee reads its
annotations off `predctx`, exactly as `case_branch_type_gen` does for the same
application under a branch's binders.

*A mutual definition is compared at the sort it records.* `cumul_mfixpoint`
compares the two types at `tSort d.(dsort)` rather than at an existentially
quantified sort, and requires `d.(dsort) = d'.(dsort)`, which is the list-level
form of the sharing the single-node congruences use.

*Record eta applies the constructor to a computed spine.* `cumul_η_record`
relates the two eta expansions through `record_eta`, which applies the record's
constructor to the parameters of the scrutinee's type and to the projections of
each side, with the annotations computed from the constructor's telescope at the
instance the scrutinee's type carries. Each projection node records that
instance, those parameters and `pdecl.(proj_sort)@[u]`, the sort of its
instantiated type. The telescope and the conclusion are recomputed here rather
than shared with `case_branch_type_gen`, which performs the same computation
under a branch's binders; factoring the two is worth doing when a third use
appears.

*A projection's reduction may cross a change of instance.* `cumul_proj` keeps
the projection node's instance and the constructor's instance apart, since the
scrutinee is typed at the node's instance through a conversion and the two need
not be syntactically equal. `cumul_cofix_proj` leaves the node's annotations
untouched, because a cofixpoint and its unfolding have the same type.

*The induction principles expose the new premises.* `typing_ind_env` and
`typing_ind_env_app_size` give the lambda's codomain sorting and, for an
application, the domain's and the codomain's; the strengthened hypothesis that
lets a caller crawl under an application is bounded by the sizes of the head
and of those two, in place of the head and the product's typing. The `tCase`
hypothesis also hands out `p.(psort) = ps`, which `case_side_conditions`
carries, beside `p.(pindices) = indices`.

*The legacy reduction file is pruned rather than ported.* `PCUICReduction.v` is
out of the branch, and three files that imported it never used it, so the
import is gone from `Conversion/PCUICClosedConv.v`, `Typing/PCUICClosedTyp.v`
and `Conversion/PCUICOnFreeVarsConv.v`. `PCUICGuardCondition.v` did use it, for
the axiom `guard_red1`, which says that a one-step reduction of a mutual block
preserves the guard; that axiom is dropped, as `PCUICWeakeningEnvConv.v`
already drops `weakening_env_red1`. Nothing in the build uses either, and both
come back with the reduction theory.

*A renaming does not relate the sorts of two declarations.* `urenaming` relates
a declaration of one context with a declaration of the other through their
names, types and bodies, and nothing was added for `decl_sort`: a renaming acts
on terms alone, `map_decl` keeps the sort a declaration records, and no typing
rule reads a declaration's sort except through its type. If a consumer of
`urenaming` ever has to rebuild a `vass` at a given sort, that is the premise
to add.

*A TYPED comparison of declarations shares one sort, an untyped one relates
two.* `All_decls_alpha` in `Environment.v` takes a relation on sorts beside
the relation on terms, and lets the two declarations record different sorts.
`All_decls_alpha_pb` in `EnvironmentTyping.v`, which `compare_decls` and hence
`eq_context_upto` are built from, does not: it compares the two types at
`tSort s` for the single sort both declarations record. The asymmetry is
deliberate, since a typed comparison types both sides at the sort it is
indexed by, and there is only one such sort. Two consequences are carried in
[`PCUICEquality.v`](pcuic/theories/PCUICEquality.v). `eq_decl_upto_gen`
compares the recorded sorts by EQUALITY, which is what lets
`All2_eq_context_upto` build an `All_decls_alpha_pb`. And in the
`it_mkProd_or_LetIn` and `it_mkLambda_or_LetIn` lemmas the sort those builders
thread stays equal along two compared contexts, so those lemmas quantify over
one sort and compare only the threaded TYPE, which a let declaration changes
by substituting its body and a `vass` changes by building a product.

The open question in all of this is `ind_type_sort`: it duplicates data that
`ind_arity_eq` already determines, and the alternative is to pass the mutual
body to `arities_context` and compute the sort there. The field was chosen
because `arities_context` has 105 uses that would otherwise all change.

*Inverting `destArity` needs the codomain sorts back.* `destArity` walks a
chain of products and lets and keeps each binder's DOMAIN sort, in the
declaration it builds; it forgets the sort each node records for its
CODOMAIN. `it_mkProd_or_LetIn` recomputes those sorts by folding
`sort_of_prod_or_LetIn`, so `destArity_spec`, which rebuilt a term out of what
`destArity` returned, is not true as it stood: a `tProd` whose recorded
codomain sort is not the computed one refutes it.
[`PCUICLiftSubst.v`](pcuic/theories/Syntax/PCUICLiftSubst.v) therefore states
it under `sorted_arity T u`, an inductive predicate saying that the sorts a
chain records are the ones the fold puts back, with `u` the sort of `T`; the
rebuilt term is then `it_mkProd_or_LetIn ctx' (Sort.super s) (tSort s)`. A
well-typed arity satisfies the predicate, since the sort a product records for
its codomain is the sort its codomain is typed at, and that proof belongs with
typing rather than here. What is open is whether every consumer of
`destArity_spec` can supply `sorted_arity` at the point of use. The
alternative is to make `destArity` check the recorded sorts as it walks and
fail when they disagree, which turns a purely syntactic function into one that
tests sorts for equality.

**2026-09-23: Property 1 is assumed in its SORTED form. Needs a ruling.**
[`PCUICSortedInjectivity.v`](pcuic/theories/PCUICSortedInjectivity.v) states
`SortedTypeCtorInjStatement`. Its premises are those of
`TypeCtorInjStatement` verbatim, and two of the four cases of its conclusion
are strengthened: the product case, whose domain and codomain comparisons now
come with their two endpoints typed at the sort the comparison is indexed by,
and the neutral case, whose two sides are now typed at the conversion's own
sort rather than at sorts of their own. The inductive case is unchanged,
`conv_spine` already carrying each product's sorting, and so is the sort case.

The reason is that the old form is unusable inside the proof of endpoint
typing. It returns conversions at existential sorts `s1` and `s2` and nothing
typing the components there, while `type_Cumul`, `cumul_Cumul`, reindexing and
composition all want the target typed at the conversion's own sort. Inverting
the two products types the components at their own sorts, which are not `s1`
and `s2`. Bridging the two is conversion boundary applied to a conversion that
injectivity produced, and such a conversion is not a sub-derivation of
anything, so the size-bounded conversion boundary that a case of `cumul_typing`
may legitimately use does not reach it.

This IS a strengthening, and it must not be counted as weaker or as
independently established: under conversion boundary the two forms are
equivalent, in the same way `sort_coherence_of_type_agreement` makes sort
coherence and type agreement equivalent. What argues for it is that the
semantics gives the sorted form, the components of a logical relation at a
product being typed; it is the passage through a bare `cumulSpec0` conclusion
that forgets them. Only one injectivity assumption is added, not two:
`type_ctor_inj_of_sorted` recovers `TypeCtorInjStatement` by forgetting the
decorations, so existing consumers are fed from it.

**2026-09-21: the scrutinee of a match is at a rigid type already.**
The simulation of a stuck match has to follow a step inside its scrutinee,
and for that the scrutinee must be at a type with no eta rule: not a
product and not a record type, since with record eta one side of the
relation can be an eta-expanded constructor while the other is a neutral,
and a step inside the neutral one cannot be matched on the other, where the
match has already fired.

Typing already gives this. `case_side_conditions` carries `no_projs :
idecl.(ind_projs) = []`, so a well-typed match is never on a record type;
the comment on that field gives the same reason, that the branch applied to
the projections is available instead. No rule of the weak-head machine has
to change: the proof inverts the typing of the match and reads `no_projs`
off it.

**2026-09-18: completeness bridges and conditional term inversion.**
`normal_comparison_complete_of_types` embeds `t = u : A` into
`P t = P u : Prop` under a fresh variable, then cancels weakening of the
argument normal forms. It needs no normalization-existence or conversion-boundary
hypothesis. The four term inversion results are now proved using this bridge,
and `complete_closed`/`coincidence` no longer take them independently.
The checker uses the shared `DeepTypeComparisonComplete` premise. The reverse
bridge is proved too: this does not weaken or discharge the central
completeness obligation. Full conversion completeness is still unfinished.

**2026-09-18: case congruence compares stored indices.**
`cumul_predicate` compares `pparams ++ pindices`, and all three deep case
normalization rules retain that complete argument spine. The affected
metatheory proofs and checker interfaces compile with the corrected rule.
[`PCUICCaseIndexTests.v`](pcuic/theories/Conversion/PCUICCaseIndexTests.v)
accepts beta-convertible indices and rejects the former `Prop` / `Prop -> Prop`
example at the family's declared index type using Property 1. The previous
obstruction no longer applies to the corrected rule.

**2026-09-18: fixpoint unfolding typing proved independently.**
[`PCUICFixTyping.v`](pcuic/theories/PCUICFixTyping.v) proves typing of unfolded
fix/cofix bodies and application spines by recursive substitution.
`deep_fix_rhs` now needs only environment well-formedness.
[`PCUICCoFixTyping.v`](pcuic/theories/Conversion/PCUICCoFixTyping.v) proves
cofix projection typing via record eta and field-type substitution.
`deep_cofix_proj_rhs` now uses unary normalization and the existing let-free
restrictions, without conversion boundary. `whred_sorted` also drops endpoint
typing by using the type's normalization certificate. Full conversion boundary
and conversion completeness remain explicit obligations.

**2026-09-18: binary normalization removed; Property 1 assumed explicitly.**
`DeepNormalizationIn` now has only its two unary fields. The proof of
`deep_type_ctor_inj` was removed, and the soundness/coincidence assembly takes
`hInj : DeepTypeCtorInjStatement Σ`. The legacy translation is retained.
Conversion boundary is again an explicit `CumulTypingStatement` premise.
Coincidence additionally exposes type-comparison completeness and the four
term inversion obligations. Normal-form decision procedures explicitly take
`NormalComparisonComplete`, the still-unproved equality consequence formerly
hidden in the binary field. This does not complete a derivation from Property
1 alone. No axiom or admitted proof was added. The current inventory in
`PLAN.md` supersedes the proof-status claims in the older entries below.

**2026-09-18: the checker compares through `deep_conv_dec`.**
`PCUICConversionDecision.compare_typed_terms` now normalizes both terms with
`deep_normalize` and decides with `deep_conv_dec`; it no longer asks the
caller for a sorting of the common type, and `compare_typed_terms_answer`
says its boolean is the comparison of the two computed normal forms.

**2026-09-18: deep normalization as a function.** `Conversion/PCUICDeepNormalize.v`
defines `deep_normalize`, which sends a typing derivation `Σ ;;; Γ |- t : A`
to the normal form of `t` and the normal form of `A` (`deep_nf`,
`deep_nf_type`), and `deep_type_nf` for a type from its sorting. The sort of
`A` comes from `validity_sort_full`, so no sorting is asked of the caller.
The specification lemmas are `deep_normalize_spec` (the pair is a
`deep_normal` derivation), `deep_nf_unique` and `deep_type_nf_unique`
(comparator equality across derivations, from `deep_normal_unique` and
`deep_type_unique`), `deep_nf_complete` (convertible terms have equal normal
forms, from the binary normalization field) and, under the two let-free
telescope restrictions, `deep_nf_sound` (equal normal forms are convertible,
from `normal_derivation_to_conv`). `deep_conv_dec` decides `cumulSpec0` at
either `pb` by comparing the two computed normal forms, and
`deep_conv_dec_answer` says its boolean is that comparison. The computation
is the `DeepNormalizationIn` instance's; the file adds no assumption.

**2026-09-18: legacy instances removed from `PCUICTypeJoin`.** The
`LegacyInstances` section instantiated three chain statements from the
older Property 1, and the `Closed` section used them to close
`DeepTypeAgree`, `relevance_exclusive` and `RelSortUniqueStatement` over the
residues of the older presentation. Nothing used either: the active
development takes these from `PCUICDeepTypeJoin`, which proves them from
the deep statement directly. Both sections are deleted.

**2026-09-18: Property 1 is no longer assumed anywhere.** `TypeCtorInjStatement`
in `PCUICInjectivity.v`, Property 1 over the weak-head normal forms of
`PCUICWeakHead`, was a section hypothesis of `PCUICInjectivity`,
`PCUICTypeJoin` and `PCUICRelevanceUnique` while its counterpart over the
active normal forms, `DeepTypeCtorInjStatement`, is proved from
normalization in `PCUICAlgoConvInversion`. The two presentations of
weak-head neutrals and normal forms are rule-for-rule identical, and
`PCUICWeakHead.v` now proves them interderivable (`whnf_to_deep`,
`deep_to_whne` and their converses). From that,
`PCUICInjectivity.type_ctor_inj_of_deep` derives the older statement from
the deep one, every section that assumed `hInj : TypeCtorInjStatement Σ` now
takes `hDeep : DeepTypeCtorInjStatement Σ` and defines `hInj` from it, and
`PCUICAlgoConvInversion.type_ctor_inj_closed` states the older form as a
theorem under `wf Σ`, `DeepNormalizationIn Σ` and the two let-free telescope
restrictions.

**2026-09-18: unbuilt sources removed.** Twenty-one `.v` files sat in the
source tree without an entry in any build manifest and did not compile on
this branch: sixteen under `pcuic/theories` (the upstream spine, inversion,
principality, classification, evaluation and related modules that this
development replaced), two loop-checking valuation files under
`common/theories`, and three under `utils/theories`. Built files only
mention them in comments about upstream. They are deleted, and the PCUIC
README no longer lists them.

**2026-09-18: the well-foundedness normalization axiom is gone.** `PCUICSN.v`
stated normalization as well-foundedness of reduction (`NormalizationIn`
over `cored`), the assumption of the former weak-head development; the
active development assumes `DeepNormalizationIn` from `PCUICNormal.v`
instead, and no implication between the two was ever established. The file
is removed together with `PCUICCanonicity.v` and `PCUICConsistency.v`, two
admitted stubs that took it as a hypothesis and had no consumer. The checker
interface `PCUICSafeChecker.v` now asks for `DeepNormalizationIn`, and an
unused transport lemma for `cored` leaves `PCUICWfEnv.v`.

**2026-09-18: legacy modules moved and renamed.** The nine remaining
`Conversion/Legacy` modules now live in `Conversion` under names that state
their role: `PCUICWeakHead`, `PCUICConvCheck`, `PCUICConvCheckProps`,
`PCUICConvCheckSound`, `PCUICConvCheckSubst`, `PCUICFixContext`,
`PCUICConvStatements`, `PCUICValueShape` and `PCUICWhnfTypeShape`. Contents
are unchanged; imports, qualified references and comments follow the new
names, and the development notes keep the rename table.

**2026-09-17: unused legacy sources, second pass.** A lemma-level trace
through the `.glob` files found seven more legacy modules that were imported
but never used: `PCUICAlgoConvCtx`, `PCUICAlgoConvRename`,
`PCUICAlgoConvRenameIota`, `PCUICAlgoConvType`, `PCUICSoundnessOf`,
`PCUICSubstAudit` and `PCUICWhnfProgress`. They are removed together with
the unreachable lemmas that referred to them in `PCUICFixContext`,
`PCUICValueShape`, `PCUICConvStatements` and `PCUICConvCheckSubst`. Nine legacy
modules remain, each with at least one active consumer of its content.

**2026-09-17: unused legacy sources.** Removed nine legacy modules outside
all active import closures, their build entries, and the unreferenced root
`oldLoopChecking.v`. The 16 retained legacy modules still support active code.
Retained proof statements and bodies are unchanged; source comments and
historical links were updated. See [the development overview](DEVELOPMENT-NOTES.md).

**2026-09-17: the conversion boundary.** Removed `cumul_typing_gaps`,
`deep_cumul_typing_gaps`, and their unused adapters. The public
`cumulSpec0_typing`, `Conversion_implies_typing` and
`Cumulativity_implies_typing` now use the existing normalization proof and
require only `wf Σ` and `DeepNormalizationIn Σ`. Shared helpers and the
generic endpoint interface moved to `PCUICCumulTypingCore.v` to avoid
circular imports. Safe-checker interface tests check these exact premises.
The stronger statements formerly bundled in the gap record are not needed
by this proof; this change does not claim to prove them.

**2026-09-17: cofix completeness.** Coincidence no longer requires
`CoFixTypesPiStatement`. Cofix telescope shape follows from `wf_cofixpoint`,
and spine comparison handles products and lets. The shared `cs_let` rule uses
typed zeta reduction instead of a recursive comparison with the unfolding;
soundness of that step is proved as `typed_zeta`. Both directions now depend
on well-formedness, deep normalization and the two checked declaration-telescope
restrictions. The supplied certified fix/cofix guard dependency is unchanged.

**2026-09-17: certified checker components.** The safe-checker directory now
validates the declaration restrictions and returns certified conversion verdicts
from normalization witnesses. Expected-type checking after inference also proves
both acceptance and rejection correctness. These components need no cofix type-shape
hypothesis. They still consume normalization witnesses or the computational fields
of `DeepNormalizationIn`; the executable machine and type inference remain
open. The directory README now describes this branch rather than absent upstream
checker modules.

Long source commentary is collected by module in
[the shared and active proof notes](proof-commentary.md) and
[the legacy conversion notes](proof-commentary-legacy.md). Those archives
preserve historical discussions; source comments retain the local rationale.

**2026-09-14: deep normalization.** The correction for irrelevant matches now
has a mutual presentation in `Conversion/PCUICNormal.v`; see
[`deep-normalization.md`](deep-normalization.md). Its local decision is proved
over deep-normalization witnesses. `PCUICAlgoConv*` now starts the
algorithmic-conversion migration: weak-head comparison with deep tests only
for irrelevant matches, conditional soundness, and initial completeness
clauses. The previous presentation and its existing consumers
now explicitly use `PCUICWeakHead.v`. The inventory below describes that
legacy development; its proofs have not been transferred to the new relation.

The normalization interface now separates types from terms, with both a term
normal form and a type normal form in term judgments, following the artifact.
The structural boundary lemmas for these judgments are proved. 
raw-step soundness is now proved from the explicit beta, case-index and deep
comparison obligations; its record-eta proof needs only the two declaration
telescopes and eliminates the separate constructor-spine assumption.
Deep comparison is proved for sort/variable outputs, opaque constants and
unapplied inductive heads. Context and expected-type transport also justify
product and function-eta clauses with head-atomic components and aligned
sorting levels. Source typing is proved for all deep term and neutral rules,
after adding the missing parameter-count premise to `dn_neutral_proj`.
Beta conversion and subject reduction at arbitrary assigned types are now
proved from typed product-path injectivity. **2026-09-15:** the shared spine
now traverses lets, and `DeepTypeCtorInjStatement` uses the active weak-head
predicates. Product-path injectivity is proved from deep normalization and
this interface, conditional on uniqueness of certified weak-head results
and the existing `cumul_typing_gaps` boundary debt. The assembled theorem is
`sound_from_deep_injectivity`; it also retains the four deep-comparison,
case-index and record-telescope residues. It does not use legacy raw-step
soundness. Deep normalization supplies the typed conversion certificates
used to normalize each path edge at its own sort.
Active raw-step determinism is now proved in `PCUICNormalReduction.v` under
`wf Σ` alone. No-step and weak-head uniqueness are
proved with the additional local `IrrelevantCaseTestConsistent` premise;
the latter supplies certificate uniqueness even across different sorts.
The finite comparator is an equivalence modulo universe constraints and
preserves negative tests under equivalent operands. Consistency of the
deep witnesses in repeated tests remains to be proved; it is not added to
the normalization assumption.
`PCUICNormalRelevance` now proves that no universe is proof-irrelevant using
only well-formedness and the active constructor-injectivity assumption. It
compares a fresh neutral type with its function type under proof irrelevance,
avoiding the legacy chain proof's relevance-exclusivity premise. This proves
universe separation; relevance exclusivity for arbitrary assigned types and
uniqueness of their sorting relevance remain open.
Case selection now reads `ind_relevance` from `ci_ind`; fixpoint selection
reads the recursive argument's inductive in the declared telescope, including
let-bound aliases. All active no-step and uniqueness proofs drop
`relevance_exclusive`. `PCUICNormalCaseRelevance` reconstructs the declared
sort from the typed parameter/index spine and proves the local relevance
bridge, removing `relevance_indices_independent` from active soundness.
The unchanged declarative rules still consume the typing certificates in
`ic_irrelevant` and `dn_fix`; selection disjointness uses only metadata.
General deep comparison and completeness remain open. The linked note
records the remaining premises and the circular legacy route avoided here.
No new global axiom or admission is introduced.

**2026-09-15: the legacy weak-head reduction adopts the deep guard.**
`PCUICWeakHead.wh_iota_irrel` was rebuilt on
`PCUICNormal.irrelevant_case_data` and the deep normal form test, in the shape
`dn_iota_irrel` gives it. Two things change with it. The scrutinee is no
longer required to be a constructor spine: the rule projects out of whatever
`c` is, which is what makes it the operational test of the POPL 27 artifact
rather than an iota step. And the guard is the decidable comparison of two
normal forms, where the conversion premise it replaces was not decidable.

That change forces a matching discipline on the other case rules, because a
rule that fires at an arbitrary scrutinee overlaps with every congruence that
walks into one. So, exactly as `PCUICNormal` already does:

- `wh_iota`, `wh_cofix_case`, `wh_case`, `whne_tCase`, `whb_case`,
  `whb_case_c`, `irrel_block`'s case congruence and the algorithmic `cn_Case`
  now carry `inductive_relevance Sigma ci.(ci_ind) = Some Relevant`, the
  operational selector, read off the declaration and so a function of the case
  info alone;
- `whne` gains `whne_tCase_irrel` and `whne_tCase_empty`, mirroring
  `dn_whne_case_irrel` and `dn_whne_case_empty`, so that irrelevant matches
  are still classified;
- `whblocked` gains `whb_case_irrel`: progress is typing-free and cannot
  decide an irrelevant match, so it reports it as blocked, and
  `PCUICValueShape` decides it from the typing through the new
  `case_irrel_fires` residue.

Determinism (`whred1_det`) is now proved under `wf Sigma` alone: the selector
replaces the `relevance_exclusive` argument that used to separate `wh_iota`
from `wh_iota_irrel`. The no-step theorem and weak-head uniqueness instead
gain `IrrelevantCaseTestConsistent`, which is what separates `wh_iota_irrel`
from `whne_tCase_irrel`; this is the same premise
`PCUICNormalReduction.normal_derivation_nostep` takes, for the same reason.

Four deep-layer statements now travel as named hypotheses. Two existed:
`DeepTypeComparisonSound` and `IrrelevantCaseTestConsistent`, both moved down
into `Conversion/PCUICNormal.v` so the legacy development can reach them. Two
are new and stated there and in `Conversion/PCUICAlgoConvRename.v`:
`DeepTypeContextChange`, transporting a `deep_type` witness to a context
below it, and `DeepCaseDataRename`, transporting the case data and the two
witnesses along a renaming. The deep relation has no context-change or
renaming theorem yet, and renaming would need one more thing besides: the
comparator compares normal forms, an independent syntax with its own de Bruijn
indices, so a renaming moves those too and the boolean has to be shown stable
under that move.

`Conversion/PCUICNormalBridge.v`, which measures the gap between the two
presentations, shrinks from five explicit embeddings to two: irrelevant iota
at an arbitrary proof scrutinee, failed deep tests and empty irrelevant
matches are now matched by legacy constructors. What remains is the relevant
iota rule, whose legacy form carries a semantic relevance certificate the raw
active rule cannot reconstruct, and neutral fixpoints with an irrelevant
recursive declaration.

Two things are worth the expert's eye. First, `whred1_red1` is now
conditional: one strategy step is a `red1` step only through
`DeepTypeComparisonSound`, so termination, subject reduction and (O2) inherit
that hypothesis. Second, `PCUICAlgoConvComplete.complete_Case` and
`complete_Case_at_whnf` now carry the operational selector as a premise, which
`cumul_Case` does not supply; completeness at an irrelevant match is a
separate obligation and is not claimed. `cumul_Case` was deliberately left
alone rather than given the selector, since that is a change to the
specification proper.

Nothing is admitted and no axiom is added; the whole `pcuic` tree builds.

**2026-09-15: two of the deep-layer residues discharged.**

*Context change is now a theorem.* (Superseded on 2026-09-17: with
type-directed neutrals the normal forms do not move on the nose; what moves
is the weak head judgments and the test of an irrelevant match, see the
entry of that day.) `DeepTypeContextChange`, parked the same
day for the legacy weak-head development, is proved:
`PCUICNormal.normal_derivation_ctx` moves any normalization derivation to a
context below it, and `deep_type_ctx` is the instance the clients use. The
hypothesis is gone from all ten files that carried it.

The statement as parked was WRONG and the proof exposed it. `cumul_ctx` plus
`wf_local` is not enough: `dn_rel` unfolds the body stored at a variable and
`dn_whne_rel` is blocked exactly when there is none, so the move also needs
the two contexts to store the same bodies. The corrected statement takes
`ctx_bodies_eq` as well, which is precisely what the legacy `whred1_ctx`
already asked for and for the same two reasons. `ctx_bodies_eq` and its three
lemmas moved from `PCUICWeakHead` down into `PCUICNormal`, and
`normal_derivation_type_sorting` moved down from `PCUICNormalSound`, since the
induction reads the well formedness of each extended context off the sorting
of the premise living there.

*Completeness of the deep type comparison reduces to weak head normal forms.*
`deep_type_comparison_complete_of_whnf` derives `DeepTypeComparisonComplete`
from `DeepTypeComparisonCompleteWhnf`, its restriction to types that are
already weak head normal. The reduction phase is free in this direction:
`dn_red_type` carries the conversion between a type and its reduct as a
decoration, so the two reducts are convertible whenever the two sources are,
and neither reduction sequence is inspected.

That last point is worth the expert's eye, because it removes an apparent
circularity rather than working around one. Firing `dn_iota_irrel` inside a
reduction sequence needs the deep test to ACCEPT, while `cumul_iota_irrel`
supplies only the declarative guard, so an induction that looked at the
reduction phase would need completeness at the guard types to prove
completeness. It does not have to look.

What is left of `DeepTypeComparisonComplete`, in order: the sort case, one
lemma relating `compare_sort Sigma Conv` to `normal_sort_eqb`; the product
case, which is now unblocked since it needed exactly the context change
above; the applied-inductive case, a mutual induction between `conv_spine`
and `nj_spine`; and the neutral case, where `DeepTypeCtorInjStatement` gives
only "both neutral and convertible" and descending into the spine needs the
neutral inversion principle that is `SpecImpliesAlgoTypeStatement` (O8) in
deep clothing. Uniqueness of a deep normal form at a fixed type is already
proved, as `PCUICNormalCaseConsistency.deep_type_unique_with_unit`, so
`cumul_Cumul` and the differing sort annotations cost nothing.

**2026-09-15: the sort and product cases of deep comparison completeness.**
`Conversion/PCUICNormalComplete.v` proves two of the four shapes
`DeepTypeComparisonCompleteWhnf` splits into, and assembles
`DeepTypeComparisonComplete` from them and two named residues. The induction
is over `normal_derivation`, with the reduction phase discharged by the
`dn_red_type` decorations as recorded above, so `dn_iota_irrel` is never
inspected.

- **Sort.** `DeepTypeCtorInjStatement` hands over `compare_sort Sigma Conv`,
  which at `Conv` is `eq_sort`, which is what the comparator's sort test
  decides. One lemma.
- **Product.** The agreement hands over a conversion of the domains and one
  of the codomains under the LEFT binder, so the right codomain's
  normalization derivation has to be moved under that binder. That is
  `deep_type_ctx`, proved earlier today, and the two contexts are cumulative
  because the domains are convertible and the binder annotations agree. This
  is the case that needed the context change, and it is why that came first.

*One new open statement, and it is not about normalization.* `DeepTypeSortAlign`
says a conversion between two types can be re-indexed to any sort the left
side inhabits. Three sorting levels meet in the product shape, the two
domains being normalized at sorts the agreement knows nothing about, which is
why `DeepTypeCtorInjStatement` itself already sorts its two subjects
independently. This is uniqueness of the sort a type lives at, read as a
re-indexing principle; it is a statement about the SPECIFICATION and is worth
a ruling on whether it should instead be derived from the retyping bundle.

The two residues left are `DeepTypeCompleteInd`, a mutual induction between
`conv_spine` and `nj_spine` on the argument spine, and `DeepTypeCompleteNe`,
which needs the neutral inversion principle that is (O8) in deep clothing.
Nothing is admitted.

**2026-09-15: the applied-inductive case of deep comparison completeness.**
The third of the four shapes is proved, in three parts. The head is settled
by the agreement; the universe instance by `normal_instance_eqb_spec`, the
comparator reading universes modulo the ambient constraints exactly as
`compare_universe` at `Conv` does; and the argument spine by a new
`spine_complete`.

The spine is the part worth reading. `conv_spine` walks its own telescope
with both argument lists, and `nj_spine` walks each side's, stripping lets
and weak head steps without consuming an argument. The induction is on the
ARGUMENT LIST and leaves all three telescopes unrelated, so the two inductive
arities never have to be aligned at their two universe instances, which was
the thing I expected to cost work and does not. Two inversions do the
stripping: an empty spine has the empty normal form, and a non-empty one
consumes its head argument, in both cases whatever lets and steps the
derivation took first.

What the spine does need is completeness at the TERM layer, since the
arguments are arbitrary terms and comparing their normal forms is not a
statement about types at all. That is the new `DeepNormalComplete`, stated
with both subjects normalized at their own types and the conversion at a
third, for the same reason the type-level statement leaves its three sorts
free. `DeepTypeCompleteInd` is now a theorem from it, and the main section
takes `DeepNormalComplete` in its place.

`DeepTypeComparisonComplete` therefore rests on `cumul_typing_gaps`,
`DeepTypeCtorInjStatement`, `DeepTypeSortAlign`, `DeepNormalComplete` and
`DeepTypeCompleteNe`. The last two are the same obstruction seen twice, the
neutral inversion that is (O8) in deep clothing; everything structural is
now discharged. Nothing is admitted.

**2026-09-15: the neutral case, and all four shapes of deep comparison
completeness.** The neutral shape needs no comparison principle of its own.
A neutral TYPE is a neutral TERM inhabiting a sort, so it reduces to the same
term-layer statement the argument spine already needs. The two side
conditions of `dn_normal_neutral`, which exclude function eta and record eta,
are vacuous there because the type in question is a sort; both reductions are
reflexive because the subject is already weak head normal and so is the sort
it inhabits.

That closes the fourth shape, and with it the whole structural part of the
type layer, leaving completeness at the TERM layer as its only debt.
`DeepTypeCompleteInd` and `DeepTypeCompleteNe` are no longer hypotheses; both
are theorems. The entry below replaces that dependency, since the two layers
turned out to be mutual and are now proved together.

So completeness of the deep TYPE comparison is now exactly completeness at
the TERM layer, plus injectivity and the sort re-indexing. That is the honest
statement of where the work stands: the type layer contributes nothing more,
and the neutral inversion that is (O8) in deep clothing lives entirely inside
`DeepNormalComplete`, where its eta and proof-irrelevance cases live too.

Two things for the expert. `DeepTypeSortAlign`, flagged above, is still the
one statement here that is about the specification rather than the deep
layer. And `deep_whne_not_ind`, the companion of `deep_whne_not_sort` and
`deep_whne_not_product`, could not be proved their way, since the subject is
an application; it goes through the head former instead.

**2026-09-16: uniqueness of types is proved.** `case_type_join` is
`case_type_join_of` in `PCUICTypeJoin.v`, and with it `DeepTypeAgree` is
`deep_type_agree_closed`: the development's global residues, Property 1, and
the standing let-free restriction on a declared arity, now stated once as
`ind_telescope_let_free` (parameters and indices), which is the form
`PCUICChainProdInj.v` already carries. `relevance_exclusive_closed` and
`rel_sort_unique_closed` follow on the same footing, so the relevance layer's
last assumption and `hRelUniq` are gone as independent statements.

The match is the projection's argument one step further. A match reads its
conclusion type off the scrutinee's type, so two derivations read an INDEX
spine each; the parameters and the instance are the predicate's own and are
shared. Property 1 relates the two spines by `tca_Ind`'s `conv_spine` over the
whole declared arity; `conv_spine_conv_subslet` makes that a `conv_subslet`
over parameters and indices together, and `conv_subslet_index_split` cuts off
the index block under the parameter substitution. What remains is carrying an
index relation under the predicate, which `branch_spine_subst_of` already does
for the constructor's indices: `case_predicate_spine_subst_split` cuts the
predicate context at the scrutinee's binder, `conv_arity_spine_of_conv_subslet`
walks the index block, the scrutinee is related to itself, and
`cumul_mkApps_conv_arity_spine` applies the predicate to both. So the proof is
a new FRONT END, the index relation read off Property 1, on an existing back
end, and the chain again has length one.

`case_type_join` gained two premises for this, the predicate's
`case_side_conditions` and the typing of its return type, both read off the
same `type_Case` derivation the induction already inverts.

**2026-09-16: the projection half of uniqueness of types is proved.**
`proj_type_join` is `proj_type_join_of` in `PCUICTypeJoin.v`, from Property 1,
`cumul_typing_gaps`, and the standing let-free restriction on a declared
parameter telescope, which the branch already carries wherever `conv_spine`
walks one.

A projection reads its conclusion type off the scrutinee's type, so two
derivations read a universe instance and a parameter spine each. Property 1
relates both at once: `tca_Ind` carries the instance comparison and a
`conv_spine` between the two spines, walked against the declared arity. A
record has no indices, which is `on_projs_noidx`, so that arity IS the
parameter telescope, and `conv_spine_conv_subslet` turns the spine into a
`conv_subslet` over it. `conv_subslet2_of_conv_subslet`, over the two
instances related by `conv_ctx_rel_subst_instance`, makes it a two-context
relation; the scrutinee completes it for the whole projection context exactly
as `projection_subslet` completes the plain one; and `decl_term_conv_subst`
moves the declared projection type along both substitutions and both instances
in one step. The result is a single conversion at a sort, so the chain the
statement asks for has length one.

*One `Proof using All` was tightened.* `decl_term_conv_subst` was declared in
the section of `PCUICChainProdInj.v` that carries `relevance_exclusive`, which
now rests on uniqueness of types, so reading it here would have been circular.
Its proof uses only `wf` and `cumul_typing_gaps`, and it is now declared that
way.

What is left of uniqueness of types is `case_type_join`, the same passage at
the MATCH, where the spine to be carried is the index spine and it has to
travel under the predicate's telescope rather than under a substitution.

**2026-09-16: the chain comes out of the two elimination residues.** A chain
does not collapse into a single conversion in general: its steps are at
different sorts and re-indexing them is uniqueness of types again. At an
applied INDUCTIVE it does, and without circularity, which is
`ind_chain_collapse` in `PCUICTypeJoin.v`.

Two observations make it work. Every node of such a chain weak head reduces to
an applied inductive of the same declaration, which is Property 1 read at each
step: the sort, product and neutral agreements are all refuted by the shape.
And the sorts an applied inductive inhabits are all chain-related to the one
its declaration announces, which is section 15 of `PCUICInjectivity.v` with the
chain kept rather than projected; a chain between two sorts is a
`compare_sort`, and `cumul_Sort` turns that back into a single step, which is
exactly the re-indexing `cumul_Cumul` wants.

So `case_type_join` and `proj_type_join` are now stated at ONE conversion at a
sort between the two scrutinee types, which is the form Property 1 consumes,
and the induction produces it. No chain reasoning is left in either. Reading
Property 1 there gives `tca_Ind` and with it a `conv_spine` between the two
argument lists, walked against the declared arity; what remains is to carry
that spine to the conclusion type.
`PCUICChainProdInj.cumul_mkApps_conv_arity_spine` does the carrying and costs
nothing beyond `wf`, and `pred_spine_typed` there supplies the predicate's own
typing and `arity_spine`. The step between them is the passage from a
`conv_spine` over the declared arity to a `conv_subslet` over its INDEX half,
and that is where the declared telescope's standing let-free restriction
enters.

**2026-09-16: uniqueness of types comes down to the two eliminations.**
`DeepTypeAgree`, the principality theorem the deep layer assumes and the one
input `relevance_exclusive` still costs, is reduced in the new
`PCUICTypeJoin.v` to ONE fact, at `tCase` and `tProj` only.

The reduction has two halves. A conversion already types both its sides at its
own index, by `cumulSpec0_typing`, so `DeepTypeAgree` is the ONE-TERM
statement: any two types of one term are related. That is `type_join`, stated
over `Chain` rather than over a single conversion, because a typing derivation
produces its type through a SEQUENCE of `type_Cumul` steps, each at a sort of
its own. Collapsing the chain back into one conversion is `chain_collapse`,
and what re-indexes the steps is `type_join` itself read at an intermediate
node, with Property 1 turning the resulting chain between two sorts into a
`compare_sort`.

`type_join` is then an induction on the TERM, not on the derivation, with one
inversion per shape in the style of `sort_typing_chain`: every shape but a
`type_Cumul` chain determines the rule that concluded at it, so the two
derivations differ only in the premises they chose. Seven shapes leave no
choice at all, three are refuted outright since no rule concludes at a `tVar`,
a `tEvar` or a `tPrim`, `tProd` composes two `compare_sort`s through
`sort_of_product`, `tLambda` and `tLetIn` lift the induction hypothesis through
`cumul_Prod` and `cumul_LetIn`, and `tApp` cuts the two products with
`chain_tProd_inj` and substitutes with `cumulSpec0_subst0_sort`.

*The `tLetIn` congruence is the one that is not immediate.* `cumul_LetIn`
concludes at `tLetIn na b B codom`, which is not a sort, so it is not a chain
step. What re-indexes it is `cumul_zeta`: a let whose body is a SORT contracts
to that sort, and one `cumul_Cumul` then puts the congruence back at a sort
index.

*What is left is one fact about argument spines.* `tCase` and `tProj` read
their conclusion type off the SCRUTINEE's type, so two derivations may read
different index or parameter spines off two types of one scrutinee.
`case_type_join` and `proj_type_join` are exactly the passage from the chain
between those two applied inductives, which the induction hands them, to a
relation between the two conclusion types. Both are stated with that chain as
a premise, so neither is a fresh principality assumption: what is open is the
entrywise injectivity of an applied inductive along a chain, plus the
congruence that carries it under the predicate or the projection's
substitution.

**2026-09-16: `relevance_exclusive` is proved, from uniqueness of types.** A
term does not have both a relevant and an irrelevant type. It is
`relevance_exclusive_of_agree` in the new `PCUICRelevanceUnique.v`, from
`DeepTypeAgree`, the uniqueness of types the deep layer already assumes for
comparison completeness, together with the injectivity of the type
constructors. So the last assumption of the relevance layer is not
independent: it is principality plus Property 1.

The argument is two steps. Uniqueness of types, read at the REFLEXIVE
conversion of the term with itself, says the two types are convertible at one
sort `S`, and `cumulSpec0_typing` hands back a sorting of each at `S`. What is
then needed is that the relevance of the sort a TYPE inhabits does not depend
on the derivation. That is `RelSortUniqueStatement`, the `hRelUniq` of
`PCUICAlgoConvType.v`, and it is the same two inputs again: uniqueness of types
joins the two sortings of one type into a chain between the two sorts, and
Property 1 reads the relevance off that chain. Both certificates therefore come
out together, and `hRelUniq` leaves the census as well.

*The chain half needs no uniqueness of types.* `chain_sorts_statement` of
`PCUICSortRelevance.v`, which section 8 of that file left open and placed "at
the same level as injectivity of type constructors", is proved from
`sort_chain_leq_of_inj` alone: a chain out of a sort ends at a sort and
accumulates a `compare_sort`, and `compare_sort` preserves relevance.
`chain_sorts_unique` of `PCUICTypeShape.v`, the strengthening with an arbitrary
source, follows by reversing one chain and composing, `cstep` being symmetric
through `cumul_Sym`. What uniqueness of types adds is exactly `sort_types_join`
at a general subject, which that file could prove only at a `tSort` and a
`tRel`.

`fix_relevance_certificate_of_agree` is section 18 of `PCUICInjectivity.v`'s
fixpoint certificate with `relevance_exclusive` discharged. Its remaining cost
is the file's global residues and `DeepTypeAgree`.

**2026-09-16: `fix_arg_ind_type` is proved, and the relevance correction is
closed.** The recursive argument of a well typed fixpoint application has the
inductive type the guard condition named. It is `fix_arg_ind_type_of_inj` in
section 17 of PCUICInjectivity.v, from `telescope_chain_app` and the typing boundary, and
from nothing else.

The point is that the guard condition never looks at the application.
`check_one_fix` walks the fixpoint's DECLARED type, smashes the telescope, and
reads the inductive off position `rarg` of that smashed context; what has to
be shown is that the argument the application supplies sits at the same place.

The walk is the arity walk of the previous two entries, at a `tFix` head
instead of a `tInd` one, so `fix_app_type` repeats PCUICIndSpine.v's
`ind_app_type`: only `type_Fix`, `type_App` and `type_Cumul` conclude at a
subject of that shape. A fixpoint's conclusion is a body type and is not
rigid, so `telescope_chain_app`'s codomain premise is weakened to a
DISJUNCTION, a rigid conclusion or a telescope with an assumption left. The
fixpoint side supplies the second disjunct, since it is still walking, and the
inductive side is unaffected. *This is a weakening of a residue, so it costs
its other consumers nothing.*

The spine is then cut where the guard condition cut the telescope. Counting
says the outer segment holds exactly `rarg + 1` assumptions,
`arity_spine_subslet` turns the walk over it into a substitution, and
`smash_context_acc` identifies that substitution's head with the declaration
at position `rarg` of the smashed whole. The declaration is an assumption, so
the head of the substitution is the typing of the supplied argument, at the
very inductive `check_one_fix` named.

The typing boundary, `fix_arg_ind_type` and `telescope_chain_app` are all applied as
theorems in that file, so `ind_relevance_certificate_of_inj` and
`fix_relevance_defined_closed` cost the file's global residues, and
`fix_relevance_certificate_closed` costs `relevance_exclusive` on top. The relevance correction introduces nothing that
the branch was not already carrying.

**2026-09-16: `fix_relevance_certificate` is proved, from
`relevance_exclusive`.** It is `fix_relevance_certificate_closed` in
PCUICInjectivity.v, from `relevance_exclusive` and the file's global residues.

The argument runs through the previous entry. The recursive argument's
DECLARED type is an applied inductive, which is what `fix_arg_ind_type` says
and which one; `ind_app_at_declared_sort` sorts it at the sort its declaration
announces; so an `Irrelevant` declaration would make the argument inhabit an
irrelevant type as well as the relevant one the rule gave it, and
`relevance_exclusive` closes the case. Cutting the spine at the recursive
argument and dropping what comes after it is two small list lemmas.

*The dependence on `relevance_exclusive` is not an artefact.* The rule's
`Targ` is ANY type the recursive argument was assigned and the selector reads
the inductive off the fixpoint's declared telescope, so the two agree exactly
when the relevance of a type does not depend on which type the argument was
given. That is the statement, so no proof of it can avoid the assumption.
What can be said is that it costs nothing new: at the certificate's only
consumer, `PCUICAlgoConvComplete.v`, `relevance_exclusive` is already assumed,
for `case_relevance_of_is_relevant`, which is the same bridge at the match.

So the relevance correction is now fully accounted for. Of its three
residues, `ind_relevance_certificate` is proved from Property 1 and the typing boundary,
`fix_relevance_defined` is proved from `fix_arg_ind_type`, and
`fix_relevance_certificate` is proved from `relevance_exclusive` and
`fix_arg_ind_type`. Nothing new is open; what remains is
`relevance_exclusive`, which the branch already carried, and
`fix_arg_ind_type`, which is `wf_fixpoint` read through the spine and is a
structural obligation of PCUICConstructSpine.v rather than a new one.

**2026-09-16: `ind_relevance_certificate` is proved.** An applied inductive
whose declaration announces `Relevant` is a relevant type. It is
`ind_relevance_certificate_of_inj` in PCUICInjectivity.v, from the injectivity
of the type constructors and the typing boundary, and from nothing else; it was the
residue the relevance correction left behind, since `red1`'s `red_iota_rel`
still asks for the semantic certificate that `wh_iota` no longer carries.

The difficulty is that `is_relevant` wants a SORTING, and the sort a
derivation happens to end at is not syntactically the one the declaration
announces. What relates the two is a CHAIN that PCUICIndSpine.v's arity walk
already computed and then discarded: replaying the spine over the declared
arity lands at a telescope over the DECLARED sort, chain-connected to the type
the derivation is at. `ind_app_arity_spine_chain_from_telescope` now keeps
that chain, and `ind_app_arity_spine` is its projection.

The rest is two small walks and one shape argument. A telescope with an
assumption left weak head reduces to a PRODUCT, and `chain_shape` says a chain
preserves the head shape, so a telescope chain-connected to a SORT has no
assumption left. With only lets left it reduces to the declared sort itself, a
sort being closed and so untouched by the substitutions. The typing boundary supplies the
one sorting the walk starts from.

So the relevance correction now costs two residues rather than three, and the
two that remain are of different kinds. `fix_relevance_defined` is PROVED, as
`fix_relevance_defined_from`, from `fix_arg_ind_type`. What is genuinely open
is `fix_relevance_certificate`, the converse reading at the fixpoint: the
rule's `Targ` is any type the recursive argument was assigned and the selector
reads the telescope's, so the two agree only once the relevance of a type is
known to be independent of which type the argument was given.

**2026-09-15: the two weak head presentations now COINCIDE.** On the weak
head fragment PCUICWeakHead.v and `Conversion/PCUICNormal.v` are the same
relation, rule for rule and premise for premise, and both inclusions hold with
NO hypothesis on either side. `whred1` has fourteen rules on each side, `whne`
eleven and `whnf` seven, in the same order, so `PCUICNormalBridge.v` proves
`whred1_iff`, `whne_iff` and `whnf_iff` by inductions whose every case is
`econstructor; eauto`.

Three corrections were needed, each a place where the legacy presentation said
something the active one does not. The first, RELEVANCE, is the entry above.
The other two are these.

*Typing certificates.* `dn_cofix_case`, `dn_fix_arg`, `dn_case` and
`dn_whne_case` record a typing of the subterm they walk into. `wh_cofix_case`,
`wh_fix_arg`, `wh_case` and `whne_tCase` now do too. That is exactly what made
the LEGACY TO ACTIVE direction need a typing hypothesis on the subject before,
and it is now unconditional.

*The five ill typed shapes.* Legacy `whne` also classified a free variable, a
`tVar`, a `tEvar` and an undeclared constant, and legacy `whnf` also
classified a `tPrim`. The active relation has none of them, and none of them
is well typed, so `whne_tRel_free`, `whne_tVar`, `whne_tEvar`,
`whne_tConst_free` and `whnf_tPrim` are gone. `value_former` and `whnf_former`
lose `tPrim` with them.

*What this costs: progress becomes typed.* `PCUICWhnfProgress.whnf_or_step`
was stated for an arbitrary term, and could be, precisely because `whne` and
`whnf` classified those five shapes; it now takes a typing derivation, which
rules them out by inversion and, at the same time, supplies the three
congruences with the typing certificate they now carry. Six small inversions
are proved locally for it, in the retyping-function style of
PCUICIotaTyping.v. The untyped normalizer `whred_normalize` and
`whred_whnf_or_blocked` are deleted with it: nothing consumed them, and what
the algorithmic conversion consumes is the TYPED sequence, which threads its
derivation by subject reduction.

Two further consequences. `PCUICValueShape.ib_case_c` gains the same typing
certificate as `whb_case_c`'s neutral counterpart needs. And
`PCUICConvCheckProps.conv_ne_neutral` gains (O2): `whne_tCase` now wants the
RIGHT scrutinee typed, `cn_Case`'s mirrored premise infers a type for it, and
turning that into a typing is `conv_ne_whnf_subject_typed`. That is the only
place in the file that needs it.

*What remains semantic.* Inside the two coinciding definitions the only
semantic relevance left is `wh_fix`'s `is_relevant` certificate, which
`dn_fix` carries as well, and the `ic_irrelevant` field of the shared
`irrelevant_case_data`. Everything else that translates between semantic and
operational relevance now sits at the boundary with the SPECIFICATION rather
than between the two presentations: `ind_relevance_certificate` is what
`red1`'s `red_iota_rel` still asks for, and `fix_relevance_certificate` is
what `cumul_fix` gives and `wh_fix` wants. Neither is a difference between
legacy and active.

The whole tree builds and nothing is admitted.

**2026-09-15: the legacy rules read relevance the way the active ones do.**
Wherever PCUICWeakHead.v decided relevance SEMANTICALLY, from a sorting of
some type the rule chose, it now decides it OPERATIONALLY, off the
declaration, exactly as `Conversion/PCUICNormal.v` does. Four rules change:

- `wh_iota` drops the `is_relevant` certificate and keeps only
  `inductive_relevance ci_ind = Some Relevant`, which is what `dn_iota` has;
- `wh_fix` and `wh_fix_arg` gain `fix_relevance mfix idx = Some Relevant`,
  the relevance of the inductive of the recursive argument in the fixpoint's
  DECLARED telescope, which is what `dn_fix` and `dn_fix_arg` have;
- `whne_tFix_irrel` replaces its normal form premise and its two typing
  premises by `fix_relevance mfix idx = Some Irrelevant`, which is all
  `dn_whne_fix_irrel` has. It needs no normal form premise because `wh_fix`
  and `wh_fix_arg` now select on the same selector at `Some Relevant`, so
  neither fires there whatever the argument does.

*What this buys.* The embedding of the active relation into the legacy one is
now UNCONDITIONAL: `PCUICNormalBridge.normal_derivation_legacy` had two
residues, `legacy_iota_rel` and `legacy_whne_fix_irrel`, and both are gone,
each rule being matched by a legacy constructor. The file also exports the
three projections `whred1_legacy`, `whne_legacy` and `whnf_legacy`. The
converse inclusion is still not claimed, and neither is equivalence of the two
notions of weak head NORMAL FORM: legacy `whne` also admits free variables,
`tVar`, `tEvar` and undeclared constants, and legacy `whnf` also admits
`tPrim`.

`relevance_exclusive` leaves determinism, the no step theorem and weak head
uniqueness, and everything downstream of them, because the rules that could
overlap are now separated syntactically. It survives in exactly one place,
completeness, which has to read the selector off the semantic certificate the
declarative rules carry; that is the direction relevance uniqueness is
genuinely needed in.

`relevance_indices_independent` leaves (O2) outright. It existed because
`wh_iota` pinned its certificate to the indices the RULE chose while
`cumul_iota_rel` wants it at the ones `type_Case` chose. With the certificate
out of the rule, soundness rebuilds it at `type_Case`'s own indices from its
typed parameter and index spine, by
`PCUICNormalCaseRelevance.case_inductive_relevance`. The definition is kept
where it was, with a note, since it is the record of what the correction
bought; nothing uses it.

*What it costs, and the cost is the honest one.* Three new named statements,
all about relevance rather than about reduction:

- `ind_relevance_certificate`: an applied inductive whose declaration
  announces `Relevant` is a relevant type. Needed in exactly one place,
  `whred1_red1`, because `red1`'s `red_iota_rel` still asks for the semantic
  certificate and a raw strategy step has nothing but its own premises to
  hand. Every other consumer of `wh_iota` is inside a typing derivation and
  gets it from `type_Case`.
- `fix_relevance_defined`: the selector is not `None` on a well typed
  fixpoint application, which is `wf_fixpoint` read through the spine. It
  refutes `whb_fix_norel`, a new leaf of `whblocked`: progress classifies an
  arbitrary term, and a fixpoint whose recursive argument's declared type is
  not an applied inductive is now neither a step nor neutral. It is PROVED,
  as `fix_relevance_defined_from`, from `fix_arg_ind_type`.
- `fix_relevance_certificate`: the converse reading at the fixpoint, from the
  semantic certificate `cumul_fix` carries to the operational selector
  `wh_fix` now asks for. This is the one that genuinely costs something: the
  rule's `Targ` is any type the argument was assigned and the selector reads
  the telescope's, so the two agree only once the relevance of a type is
  known to be independent of which type the argument was given.

`fix_arg_ind_type` is strengthened to report the DECLARED inductive and its
declaration, not just some inductive type the argument has; that is what makes
the selector agree with the argument's type, and it comes from the same
`wf_fixpoint` the old statement did. `fix_fires`'s irrelevant escape becomes
the selector rather than an `is_irrelevant` certificate, and `irrel_block`'s
fixpoint leaf with it.

One syntactic lemma had to be proved rather than parked:
`rename_fix_recursive_inductive`, that a renaming does not change the
inductive the selector reads, since it preserves the telescope's shape and
cannot turn a `tInd` head into anything else. It is
`PCUICRenameTyp.rename_check_one_fix` read at the inductive rather than at its
mutual block, and the proof is the same one.

The whole tree builds and nothing is admitted.

**2026-09-15: the two layers of deep comparison completeness are proved
together.** A normal form determines its subject up to conversion. That
statement splits in two, `DeepTypeComparisonComplete` for types and
`DeepNormalComplete` for terms, and the two turned out to be GENUINELY
MUTUAL: the type layer needs the term layer for the arguments of an applied
inductive and for a neutral type, and the term layer needs the type layer to
compare two proofs, whose normal forms record their propositions, and to
compare two terms at a sort, which are types. So neither can be proved first
and handed to the other, and neither is now a hypothesis of the other.

`normal_derivation_complete` is one induction over `normal_derivation` that
proves both. Its motive covers five of the fifteen judgment forms, the two
type judgments, the two term judgments and `nj_spine`, and says at each that
the normal form is determined, with the right-hand sorting and the
conversion's type left free. The dependency is now

```
DeepTypeComparisonComplete Sigma  and  DeepNormalComplete Sigma
  <- cumul_typing_gaps Sigma
     DeepTypeCtorInjStatement Sigma
     DeepTypeAgree Sigma
     DeepProofAgree Sigma
     DeepNeutralComplete Sigma
     DeepNormalCompleteInd Sigma
```

*Uniqueness of types replaces the ad-hoc alignment.* `DeepTypeSortAlign` was
the wrong shape for a residue. What supplies it is `DeepTypeAgree`, two
convertible terms have convertible types, which is the standard principality
theorem; `deep_conv_align` derives from it the general re-indexing of a
conversion to any type its left side inhabits, and the sort version is its
instance. The term layer needs the same statement in a second place.

*What the induction settles, case by case.* The two REDUCTION phases are
free: the rules carry the conversion between a subject and its weak head
reduct as a decoration, so the two reducts are convertible as soon as the two
subjects are, and no reduction sequence is ever looked at, which is what
keeps `dn_iota_irrel` out of the way. PROOFS are peeled off by
`DeepProofAgree`, irrelevance is stable under conversion: whether a term is a
proof is a property of its type, so the mixed cases are refuted rather than
compared. A term whose type is a SORT is a normalized type with the same
normal form, which is `deep_normal_whnf_type`, so the sort, product and
applied-inductive shapes are proved once and used at both layers. FUNCTION
ETA is structural: among the eight weak head rules for terms only
`dn_normal_fun` carries a product type, `dn_normal_neutral` being excluded
there by its own eta side condition, and the two eta expanded bodies are
convertible because the two functions are, weakened by one binder and applied
to `tRel 0`.

*The two residues, and why they are not about normalization.*
`DeepNeutralComplete` is the inversion principle for a conversion between two
neutrals, which is (O8) in deep clothing: a neutral has no canonical form to
read its components off, so nothing in the deep layer manufactures it.
`DeepNormalCompleteInd` is no-confusion for the canonical forms of an applied
inductive type, where a constructor application, a record eta expansion, a
cofixpoint application and a neutral all meet. Both are statements about the
specification, exactly as `DeepTypeCtorInjStatement` is for the canonical
forms of a sort.

Two smaller points. A record inductive needs no residue: `dn_normal_record`
requires a declared projection and the other three rules require
`ind_projs = []`, so the declaration separates them. And `deep_whne_not_ind`,
the companion of `deep_whne_not_sort` and `deep_whne_not_product`, could not
be proved their way, since the subject is an application; it goes through the
head former instead. Nothing is admitted.

Changes to the specification of this branch made without the type theory
expert, and the questions still open. Principle throughout: a `cumulSpec0`
rule carries the premises of the corresponding `type_*` rule of `typing`,
concluding at the type that rule assigns. Reference for the judgment's shape:
[`logrel-mltt`](https://github.com/CoqHott/logrel-mltt), branch
`impredicativity-cast-compute-refl`, `Definition/Typed.agda`.

**How to read this.** Until 2026-09-14 this file was a chronological work log
of 193 sections and some 10 500 lines, of which the spec changes were a part.
It was distilled to this. Each entry below carries its **log number** in
parentheses; the full account of that entry, with the derivations, the
refutations attempted and the dead ends, is in the file's history at commit
`eb88a8f0` and can be read with

    git show eb88a8f0:TO_REVIEW.md

Nothing below is new: it is the same record, compressed, with the entries that
still await a ruling pulled to the front.

Seventy-eight comments in `pcuic/theories` cite "section N of TO_REVIEW.md".
Those numbers are log numbers and mean the same archived log; they were not
rewritten, since the reasoning they point at is exactly what the archive
keeps.

---

## 1. What needs your ruling

### 1-. The legacy algorithmic conversion cannot be complete, 2026-09-16

`PCUICWeakHead.whne` counts two kinds of match on an IRRELEVANT inductive
as neutral, `whne_tCase_irrel` (a singleton match whose deep type test fails)
and `whne_tCase_empty`, but the legacy neutral comparison `conv_ne` has no rule
for them: `cn_Case` demands a relevant inductive. So such a match is not
related to itself at a relevant weak head normal type that is neither a
product nor an applied inductive, although `cumul_Refl` relates it.
`Conversion/PCUICAlgoConvLegacyIncomplete.legacy_spec_implies_algo_refuted`
is the machine checked form: `SpecImpliesAlgoStatement` fails at any well
typed instance. `False_rect B h : B`, with `h` a variable proof of an empty
irrelevant inductive and `B` a type variable, is one.

The relation adds exactly the missing rule, `hcn_Case_irrel`.
**Completeness is therefore pursued for the relation, not the legacy
one**; the legacy (O8) inventory below is kept as history.

The relation had a gap of its own, now repaired: `hcd_CoFix` related
only BARE cofixpoints, while an applied cofixpoint `mkApps (tCoFix mfix idx)
args` is a weak head normal form that `dn_normal_cofix` normalizes with a
spine. At a non-record coinductive type no other whnf rule reaches it, so
`F 0` was not related to itself. The rule now carries a `conv_spine` along
`decl.(dtype)` and the re-indexing of the spine's end type, exactly as
`hcd_Construct` does, and soundness closes the same way.

A third gap, repaired the same day: `hcn_Case_rel` required the scrutinees
to be compared at the predicate's inductive type SYNTACTICALLY,
`mkApps (tInd ci p.(puinst)) (p.(pparams) ++ indices)`, as the inferred type
of the neutral comparison. A scrutinee of type `vec (id nat) n` matched with
parameter `nat` infers `vec (id nat) n`, and nothing reconciles the two. The
indices are not normalized anywhere, so no algorithmic comparison of the two
types could be completed either. The rule now compares the scrutinees at
whatever types they infer, and carries the predicate's typing of each
scrutinee as a premise. Soundness moves the comparison to the predicate's
type with `SpecRetypeStatement` (a conversion moves to any type its left side
inhabits), which `PCUICNormalComplete.deep_conv_align` proves from uniqueness
of types; the assembled soundness theorems take it explicitly.

**Needs your ruling: matches and fixpoints on records with primitive
projections are ruled out.** Record eta relates a stuck record `x` to the
constructor applied to its projections, so `match x with mk a => 0` is
declaratively convertible to `0`, and a fixpoint recursing on a record
unfolds declaratively whatever `x` is. Weak head reduction does not
eta expand a stuck scrutinee, so no algorithm of this shape can be complete
with those terms in the language. Two repairs exist:

- rule the terms out: `case_side_conditions` gains `no_projs :
  idecl.(ind_projs) = []`, and `wf_fixpoint` gains `check_no_projections` on
  the recursive block. Nothing becomes inexpressible, since by eta a match on
  such a record equals its branch instantiated with the projections. **This
  is what is implemented**; `typing_ind_env`'s case clause carries the new
  premise last.
- or reduce them, as Lean's kernel (`toCtorWhenStructure`) and Rocq's
  (`eta_expand_ind_stack`) both do: a new weak head rule that projects out
  of a non-constructor scrutinee of record type, with its determinism,
  soundness and normalization consequences.

The first is much smaller. The second is closer to Lean, and would replace
the restriction if a translation from Lean should keep `casesOn` on
structures as a match.

**With these repairs, completeness and coincidence are proved.**
`Conversion/PCUICAlgoConvCompleteness.v` proves `complete :
CompleteStatement Σ` (every `cumulSpec0` derivation, at either `pb`, is a
`conv_check` one), and `Conversion/PCUICAlgoConvInversion.v`
states `coincidence`, both directions, with no admitted step. The
completeness proof follows Lennon-Bertrand (FSCD 2025): induction over a deep
normalization derivation of the left side, with an oracle at every judgment
that is general over a context move, a retyping of the target, and a three
way comparison `x ≡ t ≡ y`. Soundness's `SpecRetypeStatement` is discharged
from uniqueness of types, so coincidence does not take it.

**The inversion properties 4 and 7 are proved** in
`PCUICAlgoConvInversion.v`, from `DeepNormalizationIn` alone, following
the POPL artifact behind "Consolidating Equality in a Proof Irrelevant
Universe". Its `DeclToDn` (a declarative conversion normalizes both sides to
one normal form) is the new binary field of the assumption (section 2); its
`toConv` (two derivations with equal normal forms have declaratively related
subjects) is proved as `normal_derivation_to_conv`, by induction on the left
derivation inverting the right one. `neutral_inversion`, `canonical_neutral`,
`constructor_inj` and `cofix_inj` then read the normal forms, and
`coincidence` no longer takes them. Two points of the proof to check:

- term judgments relate their TYPES as well as their subjects, which the
  proof irrelevant and empty matches need to retype the right scrutinee;
- the record eta case goes through the syntactic projection telescope of the
  record (`ctor_param_telescope`, `record_proj_telescope`), so `toConv` takes
  those two facts, which coincidence already took for soundness.

**Uniqueness of types is proved** from the active presentation.
`PCUICTypeJoin.v` already proved `DeepTypeAgree` by induction on the term, but
from the legacy weak head hypotheses (`TypeCtorInjStatement`,
`Whred1CumulSpecAtStatement`, `WhnfOfStatement`). Its induction now takes four
statements about conversion chains and applied inductives instead
(`chain_sort_compare`, `chain_tProd_inj`, `ind_chain_collapse_stmt`,
`ind_type_inj`), and the legacy result is kept as an instance.
`Conversion/PCUICDeepTypeJoin.v` proves the four from deep normalization, the
uniqueness of deep weak head normal forms and Property 1, and derives
`deep_type_agree` and `deep_proof_agree` (a type convertible to a proposition
lives only in `sSProp`). One point to check: a telescope over a sort is walked
by zeta CONVERSIONS rather than by reductions, since the deep presentation has
no soundness of a raw reduction step.

**Soundness of one raw step is proved.** `HeadSound` was already
reduced, in `Conversion/PCUICAlgoConvReduction.v`, to three residues:
beta, the independence of the irrelevant iota rule from the index spine it
chose, and soundness of the deep type test. `PCUICAlgoConvInversion.v`
now closes all three as `head_sound_closed`: beta from injectivity of
products along conversion chains (`chain_tProd_inj_deep`), the deep type test
from `toConv`, and the iota residue from uniqueness of types
(`iota_irrel_indices_case_deep`). The iota residue is restated as
`iota_irrel_indices_case`, which also takes the match's own side conditions
and return type typing at its index spine; the legacy
`iota_irrel_indices_independent` implies it, so the existing theorems keep
their statements.

`IrrelevantCaseTestConsistent` is PROVED, 2026-09-17, as
`PCUICCaseDiscriminator.irrelevant_case_test_consistent_of`, from the
let-free telescopes and Property 1, and `coincidence` derives it
rather than taking it. The route is the one the POPL artifact's `Det` takes:
the indices are in the syntax of the match, so two derivations test the
same two types, and the deep normal forms of a type are unique by a
discriminator match on the match's own scrutinee, in place of the
distinguished `ProofUnit` declaration of the earlier partial result. Two
pieces of metatheory were ported for it: renaming stability of
normalization derivations (`PCUICNormalRename`), and the typed spine of a
branch type (`PCUICBranchSpine`, upstream's `wf_case_branch_type` over the
typed conversion). See `deep-normalization.md`, "Test consistency proved".

**2026-09-17: `toConv` without Property 1, uniqueness of normal forms, and
the moves.** Your instruction was to discharge `DeepTypeCtorInjStatement`,
and the route chosen (your option 1) is the artifact's: make the judgment
determine its normal forms, then read everything off equal normal forms.
Three stages are in, the fourth (Property 1 itself at `Conv`) is next.

- *Neutrals infer their types* (`PCUICNormal`). `nj_neutral` no longer takes
  an expected type: `dn_neutral_rel` and `dn_neutral_const` read the declared
  type, `dn_neutral_app` the substituted codomain, `dn_neutral_proj`,
  `dn_neutral_case` and `dn_neutral_fix` the computed type, and
  `dn_neutral_red` weak head reduces it; `dn_neutral_conv` is gone. A match
  normalizes its scrutinee as a neutral at its inferred type and compares
  that type's normal form with the one the syntax assigns, exactly as
  `dn_normal_neutral` compares the inferred type of a neutral term with the
  expected one. Spines record the normal forms of the binder's domain and
  codomain (`nfArg r nA nB n`), and every sort side condition is a
  `normal_sort_eqb` test rather than an equation, so a derivation is
  determined by its subject up to the ambient constraints.
- *Uniqueness of normal forms is proved* (`PCUICNormalDet`,
  `normal_derivation_det`), by one induction over derivations: normal forms
  and sorts of a subject are unique up to `normal_form_eqb` and
  `normal_sort_eqb`, the inferred types of neutrals and the ends of spines
  are joinable by weak head reduction, weak head normal forms do not step
  and weak head reducts are unique. `IrrelevantCaseTestConsistent` is now a
  corollary with no hypothesis at all (`irrelevant_case_test_consistent`),
  and `PCUICCaseDiscriminator` and `PCUICNormalCaseConsistency` read
  uniqueness off it.
- *`toConv` is reproved without Property 1, uniqueness of types or proof
  agreement* (`PCUICAlgoConvInversion.normal_derivation_to_conv`). The
  right derivation lives in any context the left one is below (`ctx_move`),
  and the conclusion is a conversion in the left context at the left
  derivation's type, re-indexed by the unary field and uniqueness
  (`sorts_agree`). Term clauses take the conversion of the two expected
  types as an input, which their type clause supplies to consumers; spines
  relate the two argument lists along the left telescope only, the recorded
  domain normal forms standing in for injectivity of products; neutrals
  conclude `decl_ne` when the right neutral is known neutral in the left
  context, which the consumers know. The inversion properties, soundness of
  the deep type test and coincidence take the same hypotheses as before
  minus `DeepTypeAgree` and `DeepProofAgree` for the inversions.
- *Completeness of the deep type comparison is derived*
  (`deep_type_comparison_complete`): a normalization of a type as a term at
  a sort is one of it as a type with the same normal form
  (`deep_normal_sort_type`), so the binary field and uniqueness give it. For
  this `dn_type_neutral` leaves the sort index of its neutral judgment free
  instead of pinning `Sort.super`.
- *The weak head judgments move along a conversion of the context*
  (`WeakHeadMoveStatement`, proved as `weak_head_move`). Normal forms do not
  move on the nose any more, since the type of a neutral is read off the
  context, but neutrality, weak head normality and steps do, because the
  test of an irrelevant match is stable under the move: soundness and
  completeness of the comparison decide it on both sides
  (`irrel_test_move`). Completeness takes the move as a parameter in place
  of the admitted `move_deriv` of the interim commit, and the legacy weak
  head development takes the test move (`IrrelevantTestMoveStatement`,
  proved as `irrelevant_test_move`) in place of its admitted on-the-nose
  context change. `Print Assumptions coincidence` lists the guard
  checking axioms and Rocq primitive axioms.
- *Property 1 is derived* (`deep_type_ctor_inj : DeepTypeCtorInjStatement`),
  at any `pb` since the specification has no cumulativity: two convertible
  weak head normal types normalize, as terms at their sort, to comparator
  equal normal forms by the binary field, which are normal forms of them as
  types; the shapes then agree, and `toConv` relates the two domains, the
  two codomains under the left binder, and the two argument spines along
  the rigid arity. `coincidence` no longer takes it: uniqueness of
  types and the beta and iota residues of head soundness, which
  `PCUICDeepTypeJoin` proves from Property 1, are instantiated with the
  derived one.

What coincidence still rests on, as hypotheses of `coincidence`:

- the normalization assumption `DeepNormalizationIn`;
- the let-free telescopes `ind_telescope_let_free`, `ctor_args_let_free` and
  `CoFixTypesPiStatement` (Lean's kernel checks the first two; Lean has no
  cofixpoints). The separate `sound_closed` theorem does not need
  `CoFixTypesPiStatement`.

`PCUICNormalCumulTyping` supplies the other four fields of the generic
`cumul_typing_gaps` record. Binary normalization and source typing give
`deep_conv_right_typing`, hence the fix and two cofix unfolding facts.
`deep_ind_params_subslet` supplies projection substitution congruence through
`conv_subst_proj_of_ind_params`. These proofs require only `wf Σ` and
`DeepNormalizationIn Σ`, so the assembly introduces no circular dependency.

The active assembly now bypasses the remaining gap fields as well.
`deep_cumulSpec0_sorting` sorts the comparison type by induction on conversion;
binary normalization then supplies both endpoints in `deep_cumulSpec0_typing`.
Consumers take the weaker `CumulTypingStatement`. `PCUICNormalRecord` also
proves both record telescopes from normalization and the existing let-free
restrictions. The projection proof uses the stored declaration invariant,
including the substitutions for earlier dependent fields; neither telescope
is an external hypothesis of the final assembly. The stronger branch/projection gap fields
remain available to legacy clients but are no longer final-theorem assumptions.

`CaseContextsConvStatement` (along a declarative conversion of two match
predicates, the instantiated predicate context and every branch context of
the left one move to those of the right one) is PROVED in the completeness
file as `case_contexts_conv`, generalized over the return type as
`case_contexts_conv_gen` for the inversion file. Its proof rests on the
let-free telescopes: the parameters become a `conv_subslet`, the index and
branch contexts are then the substitution and universe instance congruences
of `PCUICChainProdInj`, and the scrutinee binder of the predicate context is
an application of the inductive whose spine is walked along its rigid arity.
To state the match cases the declarative neutral relation's match inversion
also returns the relevance premises of `dne_Case_rel`.

## 2. Decisions taken without you

Each was acted on; the log number is where the reasoning is.

- **Inductive cumulativity is ruled out** (49, 50, 53). `cumul_Ind` and
  `cumul_Construct` were UNSOUND: both index their conclusion at a type pinned
  by typing the LEFT side only, which is sound only if both sides live in the
  same type, and inductive cumulativity does not give that. Your ruling was to
  rule the feature out rather than repair the rules, it being out of Lean's
  specification. The four rules that compared instances through the
  declaration's VARIANCE now compare them positionwise at `Conv`, as
  `cumul_Const` already did: `cumul_Ind`, `cumul_Construct`, `cd_Ind`,
  `cd_Construct`.
- **Injectivity of the type constructors stays ASSUMED** (113), not added to
  `cumulSpec0` as rules; whether it follows from confluence is left open.
  Since 180 it is stated once, as `PCUICInjectivity.TypeCtorInjStatement`; see
  section 4 below.
- **Both iota rules now carry the DECLARED relevance.** `cumul_iota_rel`
  gained `idecl.(ind_relevance) = Relevant` and `cumul_iota_irrel` gained
  `idecl.(ind_relevance) = Irrelevant`, each beside the `is_relevant` or
  `is_irrelevant` premise on the scrutinee's type that was already there.
  The reason is that `cumul_iota_irrel`'s own right-hand side could not be
  typed without it. `make_projections` tags every match it emits
  `Irrelevant`, so `case_side_conditions.elim_relevance` demands that each
  field of the record be a proposition. That is true of the intended
  inductives, by `elim_sort_prop_ind`, but the argument needs
  `idecl.(ind_sort) = sSProp`, and the existing `is_irrelevant` premise only
  gives a sort the scrutinee's type inhabits. Recovering the declaration's
  own sort from that runs through the arity spine and the chain machinery,
  which rest on conversion boundary, which is what the reduct typing is a
  residue of; `ind_relevance_compat` turns the new premise into
  `ind_sort = sSProp` in one step instead. The relevant rule takes the
  mirror-image premise, which costs nothing and makes the two rules
  syntactically exclusive rather than exclusive only through relevance
  uniqueness. Neither reduction machine has to work harder for this:
  `irrelevant_case_data` already carries `ic_relevance`, and the relevant
  case of `head_sound_gen` already derives its relevance premise from the
  declared relevance through `case_inductive_relevance`.
- **`cumul_iota_irrel` IS a reduction** (54, 59), your correction, reversing a
  repair of mine that went the other way. A `tCase` on a constructor spine of
  IRRELEVANT type that is itself RELEVANT must step, so `wh_iota_irrel` was
  added to `whred1`, firing on a constructor spine rather than on any normal
  form, which is what keeps it disjoint from the other rules.
- **`cumul_iota_irrel` compares at `Conv`** (43), not at the `pb` of its
  conclusion: the premise is the side condition that the return type and the
  branch type agree, not a place where cumulativity is used.
- **`cumul_fix`'s relevance premise moved to the structural argument** (28,
  29), your reading (a) of the open question you raised. `whne` gained a fourth
  stuck-fixpoint case for the normal forms this creates, and `whne` and `whnf`
  became mutually inductive.
- **Route B: a deterministic strategy rather than confluence** (19, 20). The
  algorithmic conversion reduces to weak head normal form, so a term must have
  at most one; `whred1` buys that by determinism instead of by a critical-pair
  analysis over thirty rules.
- **`type_Prim` commented out** (16), because `cumulSpec0` has no congruence
  for primitives, so it was the one typing rule with no matching conversion
  rule. `typing` now has fourteen rules.
- **Saturating `type_Proj` makes the typing boundary a THEOREM** (120), your idea.
  `type_Proj` gains the premise
  `Σ ;;; Γ |- subst0 (c :: List.rev args) pdecl.(proj_type)@[u] : tSort s`,
  and one rule suffices: no mutual induction is needed.
- **The presupposition principle** (116). A `cumulSpec0` rule may carry a
  typing premise for free exactly when no `type_*` rule has to be rebuilt into
  it by `Typing/PCUICUnivInstanceCongr.v`. `cumul_beta` and `cumul_zeta` are
  the positive case (117); `cumul_Lambda` and `cumul_LetIn` are the negative
  one and you asked for the change anyway (118).
- **`branch_spine_subst_stmt` takes the predicate, not a sort** (161, 162).
- **`DeepNormalizationIn` gained a binary field**, 2026-09-16, with your
  approval of the route: `deep_conv_normalization_in` normalizes both sides
  of a declarative conversion at `Conv` to normal forms equal under
  `normal_form_eqb`, at one normal form of their type. This is the artifact's
  `DeclToDn`, and it strengthens the one normalization assumption rather than
  adding a separate hypothesis. The inversion properties 4 and 7 are derived
  from it.
- **Property 1 stays assumed** for the active presentation, 2026-09-17, your
  ruling; superseded the same day by your instruction to discharge it. The
  cycle described below is broken: spines now record the domain and codomain
  normal forms and `toConv` no longer uses Property 1 or uniqueness of types,
  and `DeepTypeCtorInjStatement` is read off the binary field
  (`deep_type_ctor_inj`, entry above). `DeepTypeCtorInjStatement` cannot be derived from the current
  `DeepNormalizationIn` without a cycle: `normal_derivation_to_conv` uses
  Property 1 at every spine cons to relate the two product domains, and uses
  uniqueness of types, itself now derived from Property 1, to realign sort
  indices. The artifact avoids the cycle because its spines record the domain
  and codomain type normal forms and its sorts are part of the normal forms;
  following it would strengthen the assumed judgment. Property 1 is also the
  property the FSCD paper singles out as implying equational consistency, so
  it is the natural root hypothesis.
- **A match carries its indices in its syntax**, 2026-09-17, your
  suggestion. The predicate record gains `pindices`, and `type_Case` ties it
  to the indices the scrutinee is typed at (`indices_eq` in
  `case_side_conditions`). The irrelevant-match test compares types built
  from the match's own syntax, so two derivations of the same match test the
  same two types, as in the artifact's syntax-directed test. `cumul_Case`
  does not compare the indices: they are determined by the scrutinee's type.
- **`dn_iota` and the legacy `wh_iota` type the whole match**, 2026-09-17.
  The rules typed only the scrutinee, which leaves the branch context
  unconstrained, and renaming commutes with `iota_red` only on branch contexts
  closed over the parameters. `cumul_iota_rel` already carries `type_Case`'s
  premises; `dn_iota_irrel` already carries the match's typing in its data.
  The legacy bridge keeps the two rules identical.

---

- **`nfProj` no longer records the field type** (2026-09-19, decided with
  you). The normal form of a neutral projection is `nfProj p nr nc`: the
  record type and the projected neutral. The field type is determined by the
  two, and its normal form at one side's universe instance is not the one at
  the other's, so comparing it would have needed normalization to respect
  equivalent universe instances. `dn_neutral_proj` keeps its premise
  normalizing the field type, which supplies the sort; only the normal form
  it builds changed, so `DeepNormalizationIn` is as strong as before.
  Soundness only used the record type and the neutral (`cumul_Proj`).
- **`cumul_LetIn` keeps its `vdef` premise** (2026-10-02). The completeness
  proof's let case was the only one that did not fall to the renaming
  transport, and the reason is the shape of this rule: it compares the two
  bodies under `vdef na s t ty`, while a let's normal form is its zeta
  reduct's, read outside. Moving the premise to `vass na s ty` would have
  reduced the case to the application congruence with nothing new, so the
  alternative was considered and rejected: the rule mirrors `type_LetIn`,
  which types a let's body under `vdef`, so the body may use the definition
  and a `vass` premise would relate strictly fewer terms, which is a change
  to the theory rather than to a proof. The case is therefore done modulo one
  named fact, `DeepNormalZeta` in `Conversion/PCUICNormalComplete.v`, which
  says that two bodies comparable under the declaration stay comparable once
  each is substituted by its own definition.

## 3. The changes themselves

### 3a. `cumulSpec0`

- **Rules whose conclusion type no premise constrained** (1). `cumul_Const`,
  `cumul_Sort`, `cumul_Ind`, `cumul_Construct`, `cumul_Proj`, `cumul_Case`,
  `cumul_Fix`, `cumul_CoFix`, `cumul_iota_rel`, `cumul_iota_irrel` and
  `cumul_mfixpoint` all bound their conclusion type universally, which made
  `Conversion_implies_typing` false: `Σ ;;; [] ⊢ tConst c [] =s tConst c [] :
  tRel 0` was derivable for any `Σ`. Each now mirrors its `type_*` rule.
- **Four further discrepancies** (2). `cumul_iota_rel` dropped `args` from the
  scrutinee, making its left half unprovable; the iota rules never typed the
  branches; `cumul_Prod` lacked `type_Prod`'s `lift_typing`, which pins the
  binder's relevance; `cumul_zeta` repeated `cumul_beta`'s premises verbatim,
  with `vass` where the let-bound definition must be in scope.
- **`cumul_Cumul` added** (3). Nothing moved a derivation to a convertible
  type, so the judgment was not closed under `type_Cumul`.
- **Universe instance consistency for `u'`** (4) in `cumul_Construct` and
  `cumul_Ind`: without it `u'` could carry undeclared levels and the right-hand
  side be untypeable at any type.
- **Sort-pinning for `cumul_Lambda` and `cumul_LetIn`** (5), removing an appeal
  to uniqueness of sorts.
- **`cumul_App`'s paranoid premise** (6), `Σ ;;; Γ |- tProd na A B : tSort s`,
  which `type_App` carries precisely so that the typing boundary is not needed.
- **The two defects of `cumul_iota_irrel`** (7, 12), and with them
  `make_projections`; the let-free premise on the rule is gone.
- **`cumul_iota_irrel` carries its elimination premise** (131, 132),
  `forall s', is_allowed_elimination idecl.(ind_kelim) s'`, without which the
  third conjunct of `iota_irrel_rhs_stmt` looked refutable.
- **The open-statement file names only what is open.** Five of the ten
  statements in `PCUICOpenStatementsCore.v` had become theorems and were
  removed: `FixRhsStatement` and `ConvSubst0Statement`, which no consumer
  ever assumed; `CoFixProjRhsStatement`, written out at its three sites;
  `IotaIrrelRhsStatement`; and `ConvSubstProjStatement`. The last two are
  the interesting cases. For the irrelevant iota reduct the point was to
  drop the HYPOTHESIS rather than copy its text, which needed the proof to
  stand below the conversion-boundary assembly, so `nren_alpha` and
  `wf_local_alpha` moved down to `PCUICNormalRename.v`; the assembly now
  applies the theorem and the hypothesis is gone from it, from
  `PCUICAlgoConvInversion.v` and from both safechecker files. For the
  projection-type congruence every site now takes `IndParamsStatement` and
  applies `conv_subst_proj_of_ind_params`, one open statement in place of
  another rather than a copied block. `cumul_typing_deep` takes four open
  statements where it took five.
- **The declared relevance reaches the obligation.** `cumul_iota_irrel`
  already carried `idecl.(ind_relevance) = Irrelevant`, but neither
  `IotaIrrelRhsStatement` nor `iota_irrel_rhs_stmt` did, so the fact was
  dropped on the way from the rule to the obligation and could not be used
  there. Both statements now carry it, and
  `Typing/PCUICCumulTypingProof.cumul_typing` passes the rule's own premise.
  It is what pins `ind_sort idecl` to `sSProp`, and hence every constructor
  field to a proposition, which is what the matches `make_projections` emits
  need: each is tagged `Irrelevant` while its motive is a field's type.
  With it the obligation is a theorem,
  `Conversion/PCUICIotaIrrelSubslet.iota_irrel_rhs`, under the two standing
  declaration-telescope restrictions the conversion development already
  carries.
- **The redex and congruence rules carry their body's or codomain's sort**
  (117, 118, 119): `cumul_beta`, `cumul_zeta`, `cumul_Lambda`, `cumul_LetIn`,
  `cumul_Proj`. After these, no case of `cumulSpec0_typing` reads the typing boundary
  directly.
- **`cumul_cofix_case` is GONE: typing admits no instance of it.** The
  specification now has one cofix rule, `cumul_cofix_proj`, and `cumulSpec0`
  has 28 constructors rather than 29. A case node's scrutinee family may not
  be `CoFinite`, by `case_side_conditions`, while `wf_cofixpoint` forces a
  cofixpoint's declared arity to conclude in one that is `CoFinite`, and
  `ComputationalSoundness.cofix_case_scrutinee_absurd` identifies the two
  families by walking the application spine under `Property1`. So the rule had
  no well-typed redex to relate, and every premise it had been given in order
  to keep it honest, the reduct's typing and then `declared_inductive` with
  `ind_relevance idecl = Relevant`, was in truth the statement that its redex
  does not exist. The computational and certified derivations also omit
  cofix-case unfolding. The normalizer returns `None` when a relevant case
  reaches a cofixpoint scrutinee; such an input cannot be well typed.
  What this gives up is a corner of a feature the target theory does not have:
  Rocq allows a case on a coinductive and this specification does not, and Lean
  has no coinductive types at all. Read the rule and its premises at
  `ab8f7706`.
- **Positionwise instance comparison** in `cumul_Ind` and `cumul_Construct`
  (53), per decision 2.
- **A real gap: two cofixpoints were related by nothing** (65), repaired at the
  algorithmic layer (79); see 3d.

### 3b. `typing`

- `type_Prim` commented out (16).
- `type_Proj` saturated (120).
- `type_Case` ties the match's syntactic indices `pindices` to the
  scrutinee's type (decision 2).

### 3c. Reduction

- **Two `PCUICReduction.v` defects fixed** (18). `red_iota_rel`'s first premise
  was a recursive reduction premise where `cumul_iota_rel` has a typing one.
- **`whred1`, a deterministic weak head reduction** (19), a sub-relation of
  `red1` that never reduces under a binder and from which at most one step is
  possible. `wh_iota` repaired (40); `wh_iota_irrel` added (59).
- **`dn_iota` carries the match's typing** (decision 2), so that
  normalization derivations are stable under injective renamings
  (`PCUICNormalRename.normal_derivation_rename`).

### 3d. The algorithmic conversion (new)

`Conversion/PCUICConvCheck.v`, four judgements on the shape of `logrel-mltt`'s
`Definition/Conversion.agda` (10). Recorded here for review because the route
to injectivity rests on it. The rules that changed after first landing:

- `cd_ne` put in `ne-ins` shape (23); `cd_ne_ind` added for neutrals at an
  inductive type (26), which you reported missing; both neutral rules
  simplified to match `ne` (27) and then their inferred type left existential
  again (34), a pinned index being a counterexample to (O4).
- `cd_Sort` and `cd_Prod` unpinned (12, 34) for the same reason.
- `cn_App` keeps the neutral judgement inside the neutrals (31); `cn_Case`
  gains its mirror premises (37).
- `cd_CoFix` added (79), with the re-indexing premise that maps it onto
  `cumul_CoFix`.
- (O14) was false as stated (32) and became `neTypeEq` (33).

### 3e. Outside the specification

- **A fourth conjunct in `usubst`** (9), in `Syntax/PCUICInstDef.v`. Not a
  change to `cumulSpec0`, but a change to a definition of Matthieu's that you
  should see.
- **`make_projections`** takes the branch context separately from the context
  it indexes into (7), and its motive was not lifted (8).

---

## 4. The injectivity everything now rests on

**Added 2026-10-03: injectivity has a second half.** The completeness proof's
neutral form lemma, `complete_of_neutral` in
`Conversion/PCUICNormalComplete.v`, needs more than injectivity of the type
constructors, and the extra half is also Lennon-Bertrand's: two convertible
NEUTRALS have comparable normal forms as neutrals. It is stated once, as
`DeepNeutralInjStatement` in `Conversion/PCUICNormalInjectivity.v`, and named
`Property2` beside `Property1` there. Nothing in the first half implies it,
and the reason is visible in `dtca_ne`, the case of the type-constructor
agreement where both sides are neutral: it records only that they are neutral
and convertible, because that analysis never looks inside a neutral. The two
are kept as two definitions rather than one pair so that the hundred or so
places that already pass `Property1` along do not have to project out of it.

Since 180, injectivity and no-confusion of the TYPE CONSTRUCTORS is stated
once, as `TypeCtorInjStatement` in `pcuic/theories/PCUICInjectivity.v`. It is
Property 1 of Meven Lennon-Bertrand's "What Does It Take to Certify a
Conversion Checker?" (FSCD 2025), transported to a typed and oriented
conversion and to general inductive types: two weak head normal TYPES related
at a sort index agree on their head, in one of the four ways
`WhnfTypeShapeStatement` allows.

Six decisions went into the transport and are the part of it to review
(180): the judgment is typed and oriented, so sorts are compared at `pb`, a
product's codomain at `pb` and its domain at `Conv`; `isTy` becomes `whnf`
plus a sorting; the reference's `T = N = T'` becomes two applications of the
same inductive, with instances compared positionwise and spines walked against
the declared arity, since `N` there has no parameters, indices or instance;
the neutral case concludes at `Conv` even at `pb = Cumul`, no rule creating
slack between two neutrals; the index is a SORT, because at an arbitrary index
`cumul_PI` refutes the statement outright; and both sides carry their own
sorting, since `cumul_Ind` pins its conclusion type by typing the left side
only.

What is proved from it (logs 181 to 193) is listed in section 5.

---

## 5. Where the development stands, 2026-09-14

The last such entry before this one, dated 2026-09-10 and now in the history
at `eb88a8f0`, said that everything was blocked on one cluster: "**inversion**
(injectivity of the type constructors), **the typing boundary**, and **uniqueness of
types**". Two of those three have moved.

**Inversion is now assumed, once, and named.** `PCUICInjectivity.v` states
`TypeCtorInjStatement`: two weak head normal TYPES related at a sort index
agree on their head, in one of the four ways `WhnfTypeShapeStatement` allows.
That is Property 1 of Meven Lennon-Bertrand's "What Does It Take to Certify a
Conversion Checker?" (FSCD 2025), transported to a typed and oriented
conversion and to general inductive types. Logs 180 to 190 record the
transport and what follows from it.

**The typing boundary's residue is closed.** `telescope_chain_app` is proved, and through
`PCUICValidityFull.ind_params_of_telescope_chain` so is `IndParamsStatement`,
which the 2026-09-09 inventory calls "the typing boundary's ONE remaining residue"
(`vgp`, `vg_ind_params`). It costs neither (O8) nor (O3) nor `letin_sort_inv`.

**Uniqueness of types is untouched.** `hRelUniq` / `RelSortUniqueStatement` is
where it was.

### What rests on the one assumption

Twelve named statements, all in `PCUICInjectivity.v`, over Property 1 together
with (O2), `WhnfOfStatement` (not a gap: it is `red_typed_to_whnf_whnf` of
`Conversion/PCUICValueShape.v`), `relevance_exclusive` and `cumul_typing_gaps`:

`WhnfTypeShapeStatement`; `no_prod_chain_to_sort` and `no_lambda_at_sort`;
`arity_reach_not_sort`, hence `no_ctor_spine_type_at_sort`, (O4)'s `hConstr`
and `no_cofix_at_sort`; `telescope_chain_app` and `IndParamsStatement`;
`ind_arity_upto_not_sort` and `ind_arity_upto_tProd_inv`;
`ind_telescope_chain_ind`; `chain_rigid_not_tProd` and `chain_tProd_inj`;
`sort_chain_leq`; `no_sort_at_sProp`; `no_type_former_at_prod`; and the
REPAIR of `no_junk_at_ind`, which is false as stated.

`letin_sort_inv` is needed by none of this. It is proved anyway, as
`PCUICTelescopeChain.letin_sort_inv_of`, from `wf Σ` and `cumul_typing_gaps`
only: the zeta step moves the sort chain to `A0 {0 := b}`, weakening puts it
under the let, and `let_unfold_conv` (an instance of `typing_subst_congr` at
the substitution `lift0 1 b ⋅ ↑`) converts `A0` to its let-expansion. So
`telescope_chain_app_of` and `ind_params_of_letin` no longer take it.

### Completeness of the conversion, 2026-09-15

`Conversion/PCUICAlgoConvComplete.v` lists five open items: general
reflexivity, symmetry, transitivity, type transport and congruence.
`Conversion/PCUICAlgoConvTrans.v` reduces two of them to the WHNF layer,
which is where the content is:

- **Transitivity** of the checking layer follows from `WhnfTrans`,
  transitivity at the whnf layer. It needs no confluence and no
  normalisation. The legacy version of this argument worked because `cc_red`
  is the only rule of that layer; the layer has two, so the three cases
  involving `hcc_irrel` are new. They are not free: `hcc_irrel` concludes at
  `A` and needs both subjects typed AT `A`, while `hcc_red` exhibits them
  typed only at the whnf `B` of `A`. `check_typed` closes that, by
  retyping along the conversion `ReductionSound` reads off the type's
  own reduction. So proof irrelevance costs one use of reduction soundness and
  nothing else, and `IrrelevantCaseTestConsistent` is used for exactly one
  thing: that the type and the middle term have at most one weak head normal
  form.
- **Symmetry** of the checking layer follows from `WhnfSym` and costs
  none of the three: `hcc_irrel` is symmetric on the nose and `hcc_red` is
  symmetric as soon as the whnf layer is, the two reductions changing places.
  Unlike transitivity it has nothing to identify.

Reflexivity is not reduced this way, and the reason is worth recording: the
`hcc_red` it would have to build needs a typed reduction to a weak head normal
form, so it needs subject reduction, which the note beside
`complete_iota_irrel` already flags as the pending premise there.

### Completeness of the deep comparator, 2026-09-18

No specification change. `DeepTypeComparisonComplete` is being proved from
the allowed assumptions only, without a logical relation: the finite
derivations that `DeepNormalizationIn` provides are the induction measure.
`Conversion/PCUICNormalDeep.v` proves the closure lemma for the function
fragment (sorts, products, abstractions, variables, applications, with eta
and proofs): instances of sources with equal normal forms under related
substitutions have equal normal forms (`closure_type`, `closure_term`). It
uses uniqueness of types and Property 1, and nothing else from the open
list. No hypothesis of these theorems is false in a real environment: the
rules not yet proved (data, neutrals whose head is not a variable, terms at
a record type, instances of accepted irrelevant-match steps) are stated as
explicit obligations, each an instance of the lemma itself. An earlier
version assumed an environment without records or inductive data, which was
wrong and has been removed. The plan and its state are in
`COMPLETENESS_PLAN.md`, section 3.2.

### Where the frontier is now

(O8) is proved for the relation, conditionally: see the end of 1- for
the theorem and the hypotheses it rests on. The legacy relation cannot satisfy
it (1-), so the inventory below that concerns legacy (O8) is history.

The remaining work is to discharge those hypotheses, most direct first:
the inversion properties 4 and 7, then uniqueness of types. **The
`gaps` circularity of 1b is unchanged**: completeness uses
`cumulSpec0_typing` throughout, as every result above does.

---

## 6. Open hypotheses, 2026-09-14

This is the curated inventory of 2026-09-09 with the deltas of logs 180 to 193
applied, entry by entry. **Entries not named here are unchanged and were not
re-audited**; that list remains the baseline and is in the history at
`eb88a8f0`, under "Appendix: inventory of open hypotheses, 2026-09-09".

### Restated but proved, so not debt

Unchanged, and one addition: `hWhnfOf` was already on it, and everything
`PCUICInjectivity.v` proves belongs on it too, from the point of view of the
files that still take those statements as a `Context`. They do so only because
that file is downstream of all of them.

### A. The root set

Seven entries, now six.

- `vgp`, called there "the typing boundary's ONE remaining residue": **CLOSED**. It is
  `IndParamsStatement`, proved as `ind_params_of_inj` through
  `telescope_chain_app`.
- `hbeta` and `hCtorParams`, `gaps`, `hNeTypeEq`, `hCoFixReindex`, `hRelExcl`:
  unchanged. `hRelExcl` is now also an input to everything Property 1 proves,
  so it is used in more places than before, not fewer.

### B. What (O5) adds

- `hProd` (`no_type_former_at_prod`): **CLOSED**.
- `hInd` (`no_junk_at_ind`): **FALSE AS STATED**. Its guard reads the HEAD of
  its subject, so it holds of a beta redex, which is well typed at an
  inductive type. The repair is one premise, `whnf Σ Γ t`, and the repaired
  statement is proved. The four shapes `Conversion/PCUICValueShape.v` applies it
  at are all weak head normal forms, so nothing downstream is lost, but the
  statement itself should be amended where it stands.
- `hSort` (`no_sort_at_sProp`): **CLOSED**.
- `hCase`, `hProj`, `hFix`: unchanged, and they are the canonicity-flavoured
  residue, not inversion.
- `hO8Ty`: unchanged, and it is now the frontier; see the state of affairs
  above for the three things it needs beside Property 1.
- `hProjTy`, `hConstSym`, `hCaseTy`, `hCaseCtx`, `hCoFixSymReindex`:
  unchanged.

### C. What transitivity at the whnf layer adds

Unchanged. The ten alignment statements and `hCaseTrans`, the one hypothesis
that still assumes what is being proved, are where they were.

### D. What (O8) adds

- `WhnfTypeShapeStatement`: **CLOSED**. It was listed as "discharged down to
  one residue of its own, the lambda one"; that residue,
  `no_prod_chain_to_sort`, is proved, and the statement is also proved
  directly as the reflexive instance of Property 1.
- `NeutralAtProdStatement`, "blocked on a measure": unchanged, and NOT the
  same obstruction as the `cd_Prod` recursion above. Its natural measure, per
  the note beside it, is the number of products in a normal form of the TYPE,
  which this development cannot speak of; the `cd_Prod` recursion has a
  measure and wants inversion of typing instead.
- `ConvWhnfTransStatement`, `ConvCheckSubstLetStatement`,
  `ConstBodyInstanceStatement`, `EtaRecordConverseStatement`,
  `NeutralIndTypeStatement`, `ProjIrrelevantStatement`,
  `ProjTypeRedStatement`, `ProjStepStatement`: unchanged.

### Not in the 2026-09-09 list, and new

`TypeCtorInjStatement` of `PCUICInjectivity.v`, which is where the debt of
everything marked CLOSED above now sits. It is assumed by nothing in the
development: the theorems that use it are conditional theorems in that file,
and their consumers still take the old statements as `Context`s. Moving the
consumers over to it is the next bookkeeping step, and it is a `Require`
ordering question, not a mathematical one.
