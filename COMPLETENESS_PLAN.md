# Certified comparison completeness

## General theorem

`deep_normal_comparison_complete_from_injectivity` in
[PCUICNormalComparisonInduction.v](pcuic/theories/Conversion/PCUICNormalComparisonInduction.v)
proves general comparison completeness from:

- `wf Σ`;
- `DeepNormalizationIn Σ`;
- `Property1 Σ`;
- `DeclarativeComparisonInjectivity Σ`, packaging
  `DeclarativeNeutralInjectivity Σ` and `CoinductiveConstructorInjectivity Σ`.

For two certified normalizations of convertible terms at a common assigned
type, its conclusion is `normal_form_eqb Σ n m = true`.
`CertifiedNeutralAppComparison` is derived by
`joint_steps_certified_neutral_app`; it is not an additional hypothesis of
this theorem. The original contract-based theorem in `PCUICNormalComplete.v`
remains available. SafeChecker takes `DeclarativeComparisonInjectivity`,
including its normalization, annotation recovery, and environment-checking
interfaces; it derives the certified application comparison contract internally.

[PCUICNormalComparisonEquivalence.v](pcuic/theories/Conversion/PCUICNormalComparisonEquivalence.v)
exposes both directions:

- `certified_normal_comparison_iff_from_injectivity` for certified derivations;
- `normal_derivation_comparison_iff_from_injectivity` for computational
  `normal_derivation`, given typing of both terms and sorting of their common
  assigned type.

Both equate successful normal-form comparison with
`cumulSpec0 typing Σ Γ Conv t u A`. Computational certification is proved
from source typing, well-formedness, and `Property1`.

`comparison_complete_observe` also permits distinct convertible assigned
types. It handles structural forms directly and uses a neutral observer for
the remaining cases. The observer extends the context by a fresh function of
type `A -> Type₀`, retyped to `B -> Type₀` on the right. Its argument forms
contain the supplied normal forms. The certified application comparison
contract compares these forms, and injective renaming returns that comparison
to the original context. Observer results have a relevant sort, including
when the arguments are proofs.

## Strength of the application contract

`certified_application_contract_iff_completeness` proves, under `wf`,
`DeepNormalizationIn` and `Property1`, that
`CertifiedNeutralAppComparison` is equivalent to
`DeepNormalComparisonComplete`. The observer gives the forward implication.
For the converse, normalization at the common universe provides term
certificates; determinism identifies their forms with the supplied neutral
certificates, and general completeness compares those term certificates.

The observer contract has the strength of general completeness. The joint
induction proves it from declarative injectivity by establishing type, term,
and neutral comparison together. Its recursive argument comparisons use
strictly smaller normal forms, so the observer proof introduces no circular
use of completeness.

## Declarative properties

[PCUICNormalInjectivity.v](pcuic/theories/Conversion/PCUICNormalInjectivity.v)
defines:

- `Property1`: constructor injectivity and no-confusion for sorted weak-head
  normal types, with declarative conversion of their components.
- `Property2App`: declarative injectivity for two ordinary neutral
  applications convertible at a universe. Its conclusions are `cumulSpec0`
  conversions of the heads and arguments.
- `DeclarativeNeutralInjectivity`: source head agreement and component
  conversion for all neutral node constructors at positive result types.
  Positive types are universes, relevant non-eta inductive types, and
  relevant neutral types. Products, eta records, and proof types are excluded
  because their conversion rules do not preserve raw neutral heads.
- `CertifiedNeutralAppComparison`: equality of the certified normal forms of
  convertible neutral applications at a universe. This is the contract used
  by the general completeness theorem.

`Property2App` has no normal-form comparison premise or conclusion. It is
weaker than the certified comparison contract. In particular, it assumes both
sources are applications and supplies no no-confusion result for other
neutral heads.

`DeclarativeNeutralInjectivity` implies `Property2App`. Its source relation
`declarative_neutral_agree` covers variables, opaque constants, applications,
cases, projections, and bare fixpoints and cofixpoints. Applications also
describe the nodes of stuck fixpoint and opaque cofixpoint spines. Neutral application heads are related
recursively, and projections retain recursive agreement of neutral scrutinees.
`declarative_neutral_fix_head_agreement` also preserves
the distinction between ordinary applications and fixpoint spines.
The inversion lemmas recover the matching
right head and its component conversions, including projection parameters,
case predicates and branches, and fixpoint declarations.
`declarative_neutral_injectivity_no_confusion` rules out different head shapes.
The hypothesis admits weak-head neutrals and opaque cofixpoint spines at
positive result types. This explicitly extends its former neutral-only domain
to supply cofixpoint injectivity. It mentions neither deep normalization
certificates nor normal-form equality.

## Comparison proved without the certified contract

[PCUICNormalStructuralComplete.v](pcuic/theories/Conversion/PCUICNormalStructuralComplete.v)
proves `structural_type_comparison_complete` from `wf Σ` and `Property1`.
The supported forms are sorts, products whose domain and codomain forms are
supported, and inductive types without arguments. Only the left certificate
needs this shape: the target certificate may be arbitrary. Codomains are
compared across convertible binder contexts. The accompanying
`structural_type_comparison_iff` gives equivalence with declarative conversion.

`PCUICNormalComplete.v` additionally proves:

- `deep_normal_structural_type`: recover a type certificate from a term
  certificate with a structural type form.
- `deep_normal_typed_at_sort`: recover a type certificate when the source has
  a universe typing, even if the term certificate uses a different assigned
  type.
- `deep_normal_structural_comparison`: compare such type-valued terms at
  arbitrary assigned types.
- `deep_normal_structural_proof_comparison`: compare erased proofs at distinct
  assigned types when the left proposition form is structural.

These comparison lemmas require normalization and type-constructor
injectivity, but not `CertifiedNeutralAppComparison`. The main observer proof uses them
before invoking its certified comparison contract. SafeChecker's inferred
cache comparison also selects structural comparison when either cache has a
supported form.

[PCUICNormalAppInjectivity.v](pcuic/theories/Conversion/PCUICNormalAppInjectivity.v)
proves `neutral_app_structural_comparison` using declarative `Property2App`
for applications with the same head and structural domain, codomain, and
type-valued argument forms. The annotations and target certificates may
differ. `neutral_app_comparison_from_components` describes the general
application step when completeness is available for the child certificates.

`neutral_rel_declarative_comparison` and
`neutral_const_declarative_comparison` prove certified comparison against an
arbitrary neutral target using full declarative injectivity, without
normalization or the certified comparison contract.
`neutral_app_comparison_from_declarative_agreement` proves the application
step from source head agreement and completeness for its child certificates;
`neutral_app_comparison_from_full_injectivity` supplies that agreement at any
positive result type. `neutral_proj_comparison_from_declarative_agreement`
proves the projection step from parameter and scrutinee child comparisons.
These steps also cover differing inferred types and convertible annotations.

## Closed neutral spine fragment

`structural_neutral_form` admits variable and opaque constant heads followed
by any number of applications, with structural domain and codomain forms.
Arguments may have structural type forms or may be erased proofs; proof
annotations are compared using the domain certificates. `structural_neutral_agreement_comparison` proves comparison
of this fragment by induction on the left form. Its head, annotation, and
argument comparison obligations are discharged; the target form is arbitrary.
This uses normalization and `Property1`, without the certified comparison
contract or an application injectivity hypothesis.

Full declarative neutral injectivity then gives:

- `structural_neutral_type_comparison_complete`: comparison of types in this
  fragment, including source reductions.
- `structural_neutral_type_comparison_iff`: equivalence with declarative
  conversion at the left recorded universe.
- `structural_neutral_type_chain_comparison`: agreement along a declarative
  type conversion chain.
- `structural_neutral_inferred_type_comparison`: agreement of type caches
  inferred for the same source term.
- `structural_neutral_type_valued_comparison`: comparison of type-valued term
  certificates at potentially different assigned types.
- `structural_neutral_proof_comparison`: comparison of erased proofs at
  different assigned propositions when the left proposition is a supported
  neutral spine, including comparison of the retained proposition forms.

[PCUICNormalComparisonEquivalence.v](pcuic/theories/Conversion/PCUICNormalComparisonEquivalence.v)
exports `normal_derivation_structural_type_valued_comparison_iff` for the
computational relation. It covers both the canonical structural type fragment
and these neutral spines, with an arbitrary target certificate. The source has
an explicit universe typing. Its assumptions are `wf`, normalization,
`Property1`, and `DeclarativeNeutralInjectivity`; it does not use
`CertifiedNeutralAppComparison`.

`normal_derivation_type_value_formb_comparison_iff` is the corresponding
entry point with a boolean recognition check on the computed left form.
`normal_derivation_structural_proof_comparison_iff` additionally covers
proof terms at distinct assigned propositions, when the left proposition
form belongs to either supported type fragment. The comparator's proposition
annotations remain in the statement and are compared by the proof.

## Closed empty SProp case fragment

[PCUICNormalCaseComplete.v](pcuic/theories/Conversion/PCUICNormalCaseComplete.v)
proves comparison for empty SProp eliminations with different proof
scrutinees. With a shared predicate, all annotation comparisons follow from
normalization uniqueness and proof comparison; no restriction is imposed on
the predicate's normal form.

Predicate return terms may also differ when their left normal form belongs
to the structural type or neutral spine fragment. Full declarative neutral
injectivity supplies return conversion from conversion of the cases.
Parameters, indices, universe instance, stored context and stored sort are
shared. The proof compares the smaller return forms using the existing
fragment completeness results; parameter and context comparisons use
uniqueness, and scrutinee comparisons use proof irrelevance. All child
comparison obligations are discharged.

`normal_derivation_empty_case_comparison_iff` exports the computational
comparison/conversion equivalence for type-valued cases with a shared
predicate. It uses `wf`, normalization and `Property1`.
`normal_derivation_empty_case_return_comparison_iff` additionally admits
different return terms and uses `DeclarativeNeutralInjectivity`. Neither uses
`CertifiedNeutralAppComparison` or a supplied return-conversion hypothesis.
Only the left source needs explicit universe typing; declarative conversion
recovers it on the right in the completeness direction. Target normal forms
are unrestricted.

## Closed relevant case fragments

`neutral_case_relevant_shared_predicate_comparison` compares relevant cases
with a shared predicate and branch terms, and a supported left neutral
scrutinee form. It permits any number of branches and imposes no restrictions
on the shared predicate or branch normal forms. Declarative case agreement
supplies scrutinee conversion. Case typing excludes record eta, and the
inductive declaration supplies relevance, so full declarative neutral
injectivity applies at the scrutinee's inductive type. The existing neutral
spine comparison then discharges the scrutinee obligation. The other
annotations compare by uniqueness.

`structural_branch_forms` admits structural type-valued branch bodies and
erased proofs; their context and type forms are unrestricted.
`structural_branches_comparison` compares different bodies whose stored
branch contexts agree up to binder names, as already required by declarative
branch conversion. It uses the typing cache to identify the declarative branch
context with the normalization context, transports certificates across binder
name changes, then compares bodies using structural completeness or proof
irrelevance. It does not assume child completeness.
`neutral_case_relevant_structural_branches_comparison` integrates this result
with the scrutinee comparison, using the branch conversions provided by
source case agreement.

`normal_derivation_relevant_case_comparison_iff` and
`normal_derivation_relevant_case_branches_comparison_iff` export the two
comparison/conversion equivalences. Both scrutinees are already weak-head
neutral, expressed using the computational relation; source typing recovers
the corresponding certificates. The predicate is shared, the left source has
explicit universe typing, and the target normal form is unrestricted.
These theorems use `wf`, normalization, `Property1`, and
`DeclarativeNeutralInjectivity`, without `CertifiedNeutralAppComparison`.

## Transport across binder names

[PCUICNormalContextComplete.v](pcuic/theories/Conversion/PCUICNormalContextComplete.v)
proves transport of type, term, and neutral certificates across
`eq_context_upto_names`, using certified renaming with the identity map.
Identity renaming preserves every normal-form constructor, including stored
contexts and recursive blocks. Normalization uniqueness therefore compares
type and term forms across these contexts.

`deep_context_alpha_comparison` compares certificates of contexts whose
corresponding declarations differ only in binder names. Declaration types
and bodies need no structural restriction. The relevant case comparison
uses these lemmas and no longer requires identical stored branch contexts.
This transport preserves declaration types, bodies, sorts, and relevance;
transport across converted declaration data is still needed for the general
proof.

## Reduction and changes of assigned type

[PCUICNormalReductionComplete.v](pcuic/theories/Conversion/PCUICNormalReductionComplete.v)
proves `deep_type_joinable_comparison` and
`deep_normal_joinable_comparison` from `wf`, normalization, and `Property1`.
The latter compares arbitrary term forms, type forms, and their recorded
sorts when the source terms and assigned types each have a common weak-head
reduct. It includes erased proofs, function and record expansions,
constructors, cofixpoints, and arbitrary neutral forms.

`deep_normal_whred_retype` consequently preserves the term form when its
assigned type reduces. These results use neither declarative neutral
injectivity nor the certified comparison contract. They follow from
uniqueness of weak-head endpoints and certificate determinism.

`normal_derivation_joinable_comparison` exports the result for computational
reduction and normalization derivations. Source typing certifies the
reduction witnesses, without separately typing their common endpoints.
`normal_derivation_joinable_comparison_iff` relates comparison to
`cumulSpec0` under those joinability conditions, including distinct assigned
types. Joinability is an explicit restriction on these theorems; arbitrary
declarative conversion does not imply weak-head joinability, since conversion
also compares arguments and bodies beneath canonical heads.

## Congruence beneath neutral heads

[PCUICNormalCongruenceComplete.v](pcuic/theories/Conversion/PCUICNormalCongruenceComplete.v)
proves `neutral_reduction_congruence_comparison` for a source congruence built
from reflexivity, ordinary applications, projections, relevant cases, and
fixpoint spines.
Application arguments may change to terms with a common weak-head reduct.
Domain and codomain annotations are shared, except for binder names, and their
forms need no structural restriction. Projection parameters are shared.
Relevant cases share their predicate; branch contexts agree up to names, and
branch bodies have common reducts in their instantiated stored contexts.

`branches_reduction_congruence_comparison` compares these branch certificates
with arbitrary body forms. It transports right certificates across binder
names and then applies the unrestricted joinability theorem. The case step
compares arbitrary predicate and branch annotations by uniqueness and its
scrutinees by the congruence induction hypothesis.

`neutral_app_argument_whred_comparison` is a direct consequence: reduction of
an argument preserves the form of a neutral application even though the
application does not evaluate its argument at weak head. This handles a
comparison beneath a head, beyond weak-head joinability of whole terms.

`normal_derivation_neutral_reduction_congruence_comparison_iff` exports the
comparison/conversion equivalence for computational normalizations of neutral,
type-valued sources. Assigned types may differ. No normal-form shape
restriction, certified comparison contract, or declarative neutral
injectivity hypothesis is required. The source congruence is an explicit
restriction: it does not cover arbitrary converted annotations, arbitrary
converted branch bodies, or arbitrary changes to fixpoint annotations.

[PCUICNormalFixCongruenceComplete.v](pcuic/theories/Conversion/PCUICNormalFixCongruenceComplete.v)
compares recursive blocks and application spines with shared type annotations
and common reducts for bodies and arguments. Recursive contexts may differ
in binder names. The spine comparison allows different incoming and outgoing
types and different heads: it compares the normalized annotations and
arguments recorded by the spine judgment. The fixpoint result is integrated
into the neutral congruence induction. The cofixpoint result covers supplied
`nfCoFix` forms and is exported as
`normal_derivation_cofix_reduction_congruence_comparison_iff`. These results
need normalization and `Property1`, without a certified comparison contract.
They do not cover arbitrary convertible declaration types or conversion
between cofixpoint and eta-expanded forms.

## Comparison steps with decreasing induction hypotheses

[PCUICNormalComparisonSteps.v](pcuic/theories/Conversion/PCUICNormalComparisonSteps.v)
proves the general local steps for products, saturated inductive types,
proof erasure, functions, argument lists, application spines, and recursive
blocks. The parent form has size at most `k`; `type_comparison_below` and
`term_comparison_below` apply only to forms of size strictly less than `k`.
Thus the lemmas apply when `k` is exactly the parent size, and the parent
comparison is excluded from their induction hypotheses.

`declarative_mfix_context_bridge` builds the bridge between recursive
contexts directly from declaration conversions and their well-formedness.
The block step permits converted declaration types, bodies, and stored sorts.
The spine step permits converted domain and codomain annotations. The
argument-list step accepts different telescopes and substitutions.
`declarative_fix_spine_left` recovers the matching fixpoint head, declaration
conversions, and complete spine from source agreement. The fixpoint step
permits arbitrary target sources and normal forms. Bare fixpoints also have
a wrapper obtaining source agreement from full declarative neutral injectivity.

The proof-erasure and function steps allow arbitrary target forms and
assigned types. The function step recovers the target product using typing
uniqueness and `Property1`, and compares eta-expanded bodies across converted
binder contexts. The canonical type-valued term step reads the supplied
term certificates as type certificates, covering sorts, products, and
saturated inductives with arbitrary argument forms.

The ordinary neutral application step compares heads, arguments, domains,
and codomains across converted contexts. Its `neutral_comparison_below`
hypothesis, like the type and term hypotheses, has a strict size bound.
The non-record constructor step compares arbitrary argument forms at
converted universe instances along the declared telescope. The cofixpoint
step compares converted recursive blocks and spines across converted
contexts. The constructor step still requires matching tags and supplied
argument conversions.

`cofix_normal_forms_comparison_from_injectivity` proves comparison for
arbitrary converted source terms whose certified forms are cofixpoints,
including different ambient contexts and initially different indices. It
extracts the weak-head representatives and derives positivity of the left
representative's type from its normalization certificate. The theorem no
longer requires an external positive-type premise. It transports the source
conversion to these representatives and applies the extended declarative
injectivity hypothesis. `declarative_cofix_spine_left` derives the matching index, block
conversion, and all application annotation and argument conversions. The
recursive comparisons use strictly smaller child forms.

`cofix_neutral_normal_forms_no_confusion` rules out conversion between a
cofix form and a neutral form in a common ambient context, using the extended
declarative injectivity hypothesis. `cofix_lambda_normal_forms_no_confusion`
and `cofix_proof_normal_forms_no_confusion` rule out lambda and proof forms,
including across converted ambient contexts. The lambda exclusion uses
`Property1`; the proof exclusion additionally uses normalization to establish
relevance coherence. These no-confusion results do not assume child
comparison completeness.

`positive_cofix_normal_form` derives a cofixpoint form from a cofixpoint
source typed at a positive type. It excludes function eta, record eta, and
proof erasure using normalization and `Property1`.
`cofix_comparison_from_injectivity` consequently compares a cofixpoint spine
with an arbitrary target form when the target source is an opaque head.
Neither result assumes `CertifiedNeutralAppComparison`. Their bounded child
comparison hypotheses still need the joint certificate induction.

`context_conversion_comparison_step` compares context forms and extends
an ambient bridge from the kernel's `conv_ctx` relation. It compares each
declaration type and let body in the bridge for that declaration's tail;
well-formedness of both extended contexts checks the binder relevance.

`predicate_declarative_context_conversion` and
`branches_declarative_agreement_of_typing` derive instantiated context
conversions from the kernel's parameter, universe, and branch conversions.
`branches_cumul_comparison_step` compares arbitrary branch contexts, type
forms, and body forms using these conversions. Conversion of a branch body
also supplies conversion of its assigned types by typing uniqueness.
No additional source comparison assumption is needed for the branch types.

`neutral_case_relevant_declarative_comparison_step` compares relevant cases
in a common ambient context with different predicates and branch bodies.
All child forms are unrestricted; declarative neutral injectivity supplies
agreement of the scrutinees at their positive inductive type.
`neutral_case_empty_declarative_comparison_step` additionally supports
converted ambient contexts for empty SProp elimination, comparing the
proposition forms retained in its erased scrutinees.

These are proved induction steps. The smaller-form hypotheses have not yet
been discharged by a joint induction, so these lemmas do not establish the
unrestricted comparison theorem or remove its existing assumption.

## Canonical value result types

[PCUICNormalValueInjectivity.v](pcuic/theories/Conversion/PCUICNormalValueInjectivity.v)
derives information from unrestricted `cumulSpec0` derivations, including
transitivity, symmetry, and changes of type:

- `converted_constructor_results` proves equality of the inductive heads,
  universe-instance conversion, and telescope conversion of the result
  parameters and computed indices. It uses `wf Σ` and `Property1`.
- The constructor comparison step now obtains universe-instance conversion
  from conversion of the whole constructors.
- `positive_type_not_product` and `positive_type_not_eta_record` exclude
  function and record eta through changes of assigned type.
  `positive_type_not_irrelevant` also excludes proof irrelevance, using
  normalization to establish uniqueness of relevance.
- `cofix_inductive_type_cofinite` proves that a typed cofixpoint application
  inhabits a coinductive family. `finite_constructor_not_cofix` consequently
  excludes conversion of a constructor of a non-coinductive family to a
  cofixpoint application. Neither lemma needs normalization or a certified
  normal-form comparison assumption.
- `declared_projection_eta_record` proves that primitive projections belong
  to eta records. Non-record scrutinees cannot be projected, and coinductive
  scrutinees cannot be used in cases. These restrictions persist when the
  scrutinee is replaced through arbitrary declarative conversion:
  `converted_cofix_not_case_scrutinee` and
  `converted_nonrecord_cofix_not_projection_scrutinee` cover cofixpoint
  applications. They use `wf Σ` and `Property1`, without normalization or
  comparison completeness.

`PCUICNormalComparisonSteps` also proves reflexivity, symmetry, and
transitivity of declarative recursive-block agreement. Symmetry uses the
target block's type and body typings, which are already premises of cofixpoint
typing. Transitivity obtains the required context well-formedness from the
component conversions themselves. It transports the second body conversion
out of the middle block's recursive context and retypes it at the first
declaration's type before composing it. Application-spine agreement is also
transitive, including conversions of cached domains and codomains and of
arguments compared at different assigned types. These lemmas use `wf Σ`,
without normalization, `Property1`, or comparison completeness.

These composition laws handle an intermediate term whose cofixpoint head
and component agreements are already known. Recovering this information
from an arbitrary redex intermediate remains part of head injectivity.

Result-type agreement alone does not recover constructor tags or field
conversions. The constructor comparison step still requires matching tags
and conversion of the entire constructor argument telescope. Cofixpoint
index and component injectivity are supplied by the explicitly extended
`DeclarativeNeutralInjectivity` hypothesis; they have not been derived from
the concrete kernel rules.

### Constructor injectivity through pattern matching

`converted_constructor_case_results` implements the eliminator argument:
case congruence compares two matches on convertible constructors, and iota
on both sides compares their selected branch results. A typing for the left
match supplies a typing for the right match at the same assigned type.
`typed_constructor_inductive_instances` derives the universe check needed
by iota from typing and `Property1`.

`constructor_eliminator_field_conversion` applies this to a branch returning
one of its assumptions. `iota_red_field` computes the selected field from the
constructor arguments, so field conversion needs no supplied reduction
certificate and no neutral-head injectivity. This includes the predecessor
argument used for natural-number successor injectivity.

`constructor_eliminator_sort_product_no_confusion` instead uses branches
returning a sort and a product type. `iota_red_constant_branch` computes both
results, and `Property1` excludes their conversion. This proves the
type-valued discriminator argument without neutral-head injectivity.
`constructor_eliminator_neutral_no_confusion` compares the same sort-valued
branch with a match stuck on a neutral scrutinee; `Property1` separates the
sort result from the neutral case result.

These lemmas use `wf Σ` and `Property1`, without normalization or certified
comparison completeness. They require a typed match and its branch metadata;
constructing the field extractors and type discriminators uniformly from
general inductive declarations is still needed. The original field and
constant-branch corollaries handle branch contexts containing only assumptions.

[PCUICConstructorObserver.v](pcuic/theories/Conversion/PCUICConstructorObserver.v)
constructs constant-motive observers by replacing the motive and branch
bodies of a typed case. `constant_case_observer_typing` proves their typing;
the new observer's typing is a conclusion, not a premise. It supports
parameters, indices, and let-bound branch declarations. The requested result
sort must be allowed by the inductive declaration's elimination policy.

`constructor_case_branch_data` recovers the selected branch and constructor
argument count from typing. `constant_observer_branch_iota` computes generated
branches, including those containing lets. `constructor_observer_values_convert`
then compares their chosen values from conversion of the constructor sources.
No branch-selection, argument-count, or reduction witnesses are required from
the caller.

`constructor_tags_equal_from_case` generates a sort/product discriminator and
derives equality of constructor tags. `constructor_neutral_distinct_from_case`
generates a constant sort-valued discriminator and excludes conversion of a
constructor to a neutral. Both use `wf Σ` and `Property1`, without normalization
or neutral-head injectivity. `construct_nonrecord_case_comparison_step` uses
the generated discriminator to recover matching tags before comparing the
constructor argument forms.

`constructor_observer_parameters` recovers the typed parameter spine from a
constructor typing. `declared_observer_branch_context` and
`constructor_observer_branch_contexts` derive well-formed instantiated branch
contexts directly from declarations and that spine, for every constructor in
the family. `declared_observer_index_context` does the same for the index
portion of the predicate context. These context lemmas do not require a typed
source case; both parameter and branch contexts may contain lets.

`observer_branch_field_iota` computes a branch variable selected through
`to_extended_list`, which skips local definitions. `constructor_case_fields_convert`
uses it to recover field conversion from a typed case and constructor
conversion, deriving both argument counts from typing. It supports branch
contexts containing lets. The examples `observer_field_before_let` and
`observer_field_after_let` check selection on either side of a local definition
and skip the constructor parameter.

The declaration-only constant observer construction covers parameterless,
indexed families whose index telescope and constructor fields are assumptions.
`indexed_case_observer_typing_from_bodies` constructs the case metadata and
result typing from the declaration and typed branch bodies, using each
constructor's declared indices in its branch predicate.
`indexed_case_observer_typing` supplies constant branch bodies;
`indexed_constructor_tags_equal` and `indexed_constructor_neutral_distinct`
therefore need no typed source case. They require finite, nonrecord families
and permission to eliminate into the discriminator's sort, and use `wf Σ`
and `Property1`. The unindexed constant-body construction and tag lemmas
are specializations of these indexed results.

`indexed_constructor_normal_form_tags_equal` transfers tag equality to
arbitrary source terms across converted ambient contexts.
`indexed_constructor_neutral_normal_forms_no_confusion` excludes a neutral
target form in a common ambient context.
`indexed_nullary_constructor_normal_forms_comparison` completes comparison
of arbitrary source terms for nullary indexed families, without a recursive
comparison hypothesis. `finite_constructor_cofix_normal_forms_no_confusion`
excludes a cofixpoint target across converted contexts, without an observer
or an elimination-sort restriction.

`indexed_field_type_observer_typing` constructs a type-valued observer whose
selected branch returns the type of a field, including dependencies on earlier
fields. `indexed_constructor_field_types_convert` compares these instantiated
field types directly from constructor conversion.

`indexed_field_value_observer_typing` constructs the complete dependent case
returning the field itself. Its motive binds both the indices and the
scrutinee and returns a nested field-type observer. The substitution and
application lemmas recover the actual indices and scrutinee from the
predicate telescope's substitution certificate. Beta and iota conversion
connect the declared local field variable to that motive.
`constructor_observer_field_typing` recovers the left field's type, recorded
sort, and value from constructor typing at any assigned type. These provide
the fallback type and value in the other branches, without an inhabitant
hypothesis. `indexed_constructor_field_values_convert` and
`indexed_constructor_arguments_convert` recover corresponding field
conversions without assuming argument conversion. The unindexed typing,
reduction, field-conversion, and argument-conversion theorems specialize
the indexed results.

`indexed_construct_nonrecord_declarative_comparison_step` derives both
constructor tag equality and field conversion. It requires neither a typed
source case nor conversion along the argument telescope. Its tag elimination
condition implies `IntoAny`, so no extra field-elimination hypothesis is
required. `indexed_constructor_normal_forms_comparison_step` applies this
argument to arbitrary source terms across converted ambient contexts, using
their reduction certificates. The recursive term-comparison hypothesis
compares only smaller field forms. Nullary comparison avoids that recursive
hypothesis because both spines are empty.

Parameter metadata is now certified independently of a source case.
`observer_telescope_parameter_instance` constructs the complete argument walk
and substitution after instantiating a parameter telescope. Local definitions
contribute computed substitution entries without consuming arguments.
`declared_observer_constructor_parameter_lets` types the generic constructor
in its instantiated branch context, with parameter definitions expanded in
its indices. `declared_observer_field_parameter_lets` types each dependent
field type and branch variable; this metadata lemma also permits field
definitions. `declared_observer_predicate_context_parameter_lets` constructs
the predicate context from typed parameters and an assumption-only index
context. The assumption-only constructor and field certificates specialize
these proofs.

`parameterized_case_observer_typing_from_bodies_parameter_lets` assembles these
certificates for arbitrary parameter telescopes. It lifts parameters through
branch contexts and applies the motive to each constructor's expanded,
instantiated indices. `parameterized_case_observer_typing_parameter_lets`
specializes it to constant branch values. The existing assumption-only and
parameterless indexed builders specialize this construction.

`parameterized_constructor_tags_equal` and
`parameterized_constructor_neutral_distinct` derive tag equality and
constructor-versus-neutral no-confusion for these parameterized families,
using `Property1` and large elimination. They require neither a typed source
case nor prior conversion of constructor arguments.
`parameterized_constructor_neutral_normal_forms_no_confusion` applies the
latter result to arbitrary certified source terms in a common context.

`constructor_parameters_convert` recovers the parameter spine directly from
constructor result types using `Property1`. It needs neither elimination nor
assumption-only telescopes. `parameterized_field_type_observer_typing` and its
reduction and comparison lemmas certify parameter substitution into dependent
field types; the comparison uses a shared parameter spine on both sides.

`constructor_spine_observer_typing_parameter_lets` builds a constant-motive case whose
selected branch applies a shared handler to all constructor fields, respecting
their dependent telescope. Its iota lemma exposes the actual field spine.
`constructor_spine_observer_fields_convert` applies declarative neutral
injectivity to those results. `parameterized_constructor_arguments_convert`
constructs the handler as a fresh variable and removes that context extension
by substituting a typed constant function. Its conclusion compares every
parameter and field in the original context; no handler or prior argument
conversion is required from the caller. It uses `Property1` and
`DeclarativeNeutralInjectivity`, without normalization or certified comparison.

`parameterized_construct_nonrecord_declarative_comparison_step` and
`parameterized_constructor_normal_forms_comparison_step` integrate tag and
argument injectivity into certified comparison, including converted ambient
contexts. The recursive premise compares strictly smaller argument forms.
`parameter_only_constructor_normal_forms_comparison_step` handles constructors
with parameters and no fields using `Property1` alone, in addition to the
recursive parameter comparison.

Constructor tag injectivity, argument injectivity, neutral no-confusion, and
certified comparison support local definitions in parameter telescopes. The
shared-handler iota computation and weakening certificates preserve their
computed bodies. Generated cases still require assumption-only index and
field contexts, finite nonrecord families, and large elimination. Local
definitions in index and field contexts, restricted elimination, and
coinductive families require further arguments. The full completeness theorem
still takes `CertifiedNeutralAppComparison`.

## Projection and record eta comparison

`dna_proj` retains recursive declarative agreement of its neutral scrutinees,
in addition to their conversion and the projection annotation conversions.
This strengthens `DeclarativeNeutralInjectivity` in the same way that
`dna_app` retains agreement of application heads. It does not assume
normal-form equality. `declarative_neutral_proj_head_agreement` extracts the
recursive premise.

`neutral_proj_declarative_comparison_step` compares projection instances,
sorts, parameter forms, and neutral scrutinee forms across convertible ambient
contexts. Parameter and scrutinee comparisons use strict children of the
projection form. The scrutinee is compared through its neutral certificate,
without first constructing its record eta normal form.

`record_eta_projections_convert` derives conversion of every generated
projection by projection congruence, including differing universe instances
and parameter spines. `record_normal_forms_declarative_comparison_step` uses
those conversions and parameter conversion to compare the argument forms of
two record eta expansions. It also covers empty records and permits parameter
definitions. `record_declarative_comparison_step` recovers the record shape of
an unrestricted target using `DeepNormalizationIn` and `Property1`, then
applies that comparison.

These steps require only smaller-child comparison hypotheses; they do not
use `CertifiedNeutralAppComparison` or a record-injectivity hypothesis. Their
child hypotheses remain to be supplied by the joint certificate induction.

## Relevant case comparison across contexts

`neutral_case_relevant_declarative_comparison_step` compares relevant cases
across convertible ambient contexts. Predicate contexts, return types, and
branches use their existing smaller-child comparison steps. Scrutinee
comparison uses the smaller-term hypothesis: the case certificate supplies
its normalized inductive type and the comparison with its inferred type.
`relevant_ind_neutral_normal_certificate` uses these certificates to retain
the neutral term form at the relevant nonrecord inductive type.

The relevant case step needs neither `DeclarativeNeutralInjectivity` nor a
neutral-child comparison hypothesis. Its type and term child hypotheses
remain to be supplied by the joint induction.

`declarative_neutral_case_conversion` derives source case conversion from
declarative case agreement and typing, independently of the normalization
guard tests. This supplies conversion of the source cases used by nonempty
SProp guard comparison.

## Nonempty SProp case comparison

`irrelevant_case_guard_declarative_comparison_step` compares both retained
guard type forms through the smaller-type hypothesis. Declarative case
agreement gives conversion of the source cases. Typing uniqueness then gives
conversion of their result types; weakening lifts that conversion into the
branch contexts. Declarative branch-body conversion and typing uniqueness
give conversion of the branch result types. The context bridges preserve
branch depth, so the two lifted result types use the same shift.

`neutral_case_irrel_declarative_comparison_step` integrates the guards with
comparison of parameters, predicate contexts, returns, branches, and erased
scrutinees across convertible ambient contexts. The singleton branch
certificates supply the branch-context bridge. The right case and all its
retained forms are unrestricted. A certificate shape lemma derives its two
guard forms from the declared irrelevance and nonempty constructor list.

`neutral_case_declarative_comparison_step` selects the relevant, empty SProp,
or nonempty SProp step from the declared inductive metadata. Empty constructor
lists force empty branch lists by case typing. This provides one interface for
all certified neutral case forms, including differing ambient contexts.

This step uses `wf Σ`, `DeepNormalizationIn`, `Property1`, and smaller-type
and smaller-term comparison hypotheses. It needs neither a new injectivity
hypothesis nor `CertifiedNeutralAppComparison`. The child hypotheses remain
to be supplied by the joint certificate induction.

## Elimination metadata

`check_ind_sorts` requires stored permissions to admit the inductive's own
sort for completed metadata (`Some permission`). Temporary constructor-free
arity views carry `None`, separately from `allowed_eliminations`. The
original subset checks still bound elimination for Prop and SProp, and the
predicative constructor-universe checks remain unchanged. Prop declarations
may retain `IntoProp` even when `IntoAny` is permitted.
`declared_constructor_self_elimination` recovers the self-sort permission
from a well-formed constructor declaration for the observer proof.
SafeChecker builds completed bodies with `Some permission` and checks the
same bounds with `check_ind_sorts_dec`. The computation examples in
`TemplateEnvUniversesTests.v` distinguish completed empty inductives from
temporary arities. Exporting an unfinished declaration to Template returns
`None`, since Template declarations always have completed metadata.

## Joint comparison induction

[PCUICNormalComparisonInduction.v](pcuic/theories/Conversion/PCUICNormalComparisonInduction.v)
proves neutral comparison from smaller type and term comparisons.
`certified_neutral_comparison_step` uses certificate induction to handle
changes of assigned type at the same form size. Applications, projections,
fixpoint spines, and all case forms use the existing component steps.
`neutral_comparison_below_of_type_term` closes recursive neutral comparison
by induction on normal-form size. `neutral_declarative_comparison_from_children`
therefore needs no independent neutral-child comparison hypothesis.

`joint_comparison_induction` proves the induction order at each size:
first neutrals, then types, then terms. The type successor is proved for all
certified type forms. The term successor covers all certified term forms,
including constructors. The type successor can use neutral comparison at
the current size; the term successor can use both type and neutral comparison
at that size. Both use term comparison only at smaller sizes.

The type successor is now proved for the following cases:

- `canonical_type_comparison_step`: sorts, products, and applied inductives
  across arbitrary context bridges, with unrestricted child forms.
- `common_context_type_comparison_step`: every certified type form when
  both certificates use the same context, including cases and fixpoints.
- `unguarded_type_comparison_step`: neutral spines built from variables,
  opaque constants, applications, and projections across context bridges.
  Domains, codomains, arguments, and projection parameters are unrestricted.
- `neutral_type_comparison_step`: every neutral type head compares across
  context bridges, including fixpoints, projections, and all case rules.

For the unguarded step, `normal_ctx_bridge_assumption` preserves assumption
lookup, and `unguarded_neutral_whne_bridge` transports opacity to the target
context. Head injectivity in that context supplies declarative agreement;
`normal_ctx_bridge_declarative_agreement` transports it back to the source
context. The latter transport covers every head agreement constructor,
including cases, fixpoints, and cofixpoints. It uses kernel context conversion
under common telescope extensions and no completeness hypothesis.
This avoids transporting the entire normalization certificate or its
assigned type.
`normal_ctx_bridge_same_extension` constructs the bridge under a common
telescope. Reverse typing and context-well-formedness transport construct
`irrelevant_case_data_bridge`, preserving the case metadata and the two test
terms. `irrelevant_case_whne_bridge` normalizes those tests in the target
context and compares them with their smaller source forms. Boolean comparison
compatibility preserves their negative guard result.

`certified_neutral_whne_bridge` transports every certified neutral head across
context bridges. Its certificate induction also tracks normal terms at a
relevant nonrecord inductive and selected spine arguments. Determinism,
already proved from `DeepNormalizationIn` and `Property1`, makes a reduction
from an opaque term reflexive. `Property1` prevents function or record eta
normalization from replacing a recursive argument at a nonrecord inductive.
The recursive argument's certificate is therefore handled by the same
induction. Short applications remain stuck in the target context; irrelevant
recursive arguments retain their irrelevant typing there.

`type_comparison_below_successor` now dispatches every type head without a
fixpoint callback or a restriction on nested heads. The joint induction and
its certified application corollary also close nonrecord constructor
comparison using generated observers and the explicit coinductive hypothesis.

The fixpoint argument preparation now includes the declared telescope replay:

- `comparison_spine_zeta` transports a spine certificate over a let-headed
  incoming type to its zeta reduct: each spine step reads the weak-head form
  of its incoming type, which the two share. A product incoming type is its
  own weak-head form, so the step already continues at its codomain.
- `comparison_spine_product_argument` recovers argument typing at the domain
  of the incoming product, and types the annotated next head at its declared
  substituted codomain, using `Property1`.
- `comparison_spine_let_head` retypes the head after zeta reduction of a let
  in its declared type.
- `comparison_spine_declared_argument` combines those steps along
  `instantiated_telescope_argument`, a relation reading only the declared
  syntax and substituting previous arguments and let bodies.
- `comparison_spine_selected_normal` retrieves the selected argument's
  domain and term certificates, both strictly smaller than the spine form.
- `comparison_wf_fixpoint_domain` extracts the syntactic inductive domain
  selected by `wf_fixpoint` in the smashed declared telescope.
- `comparison_smashed_telescope_inductive` connects a lookup in the reversed
  smashed telescope to an instantiated telescope path. Its proof tracks
  substitutions through both products and let bindings, preserving the
  selected inductive head and universe instance.
- `comparison_wf_fixpoint_argument_path` specializes that connection to the
  guard checker and retains its finite-block and nonrecord checks.
- `comparison_wf_fixpoint_argument_typing` combines the path with certified
  spine replay to recover the recursive argument's declared inductive typing.
- `comparison_fixpoint_inductive_checks` reads the declaration's finiteness,
  absence of record eta, and completed elimination metadata from those checks.

The smashed-telescope selector connection and stuck-fixpoint opacity
transport are proved and integrated into the unrestricted type successor.
Finite nonrecord constructor heads are covered by the generated observers;
nonrecord coinductive heads use the explicit injectivity hypothesis.

The term successor now includes these proved steps:

- `comparison_neutral_positive_reduct` exposes a neutral certificate together
  with a positive assigned type at its reduct.
- `neutral_normal_forms_declarative_comparison_step` compares two neutral term
  forms across context bridges. The source opacity transport uses its smaller
  guard forms; target typing supplies a positive type for declarative head
  injectivity without a size bound on the target's inferred type.
- The neutral no-confusion lemmas exclude canonical type, function, proof,
  and cofixpoint forms. `cofix_neutral_bridge_no_confusion` also excludes a
  neutral target when the source is a cofixpoint, across context bridges.
- `certified_comparison_term_shape` excludes list and declaration forms from
  the term-head dispatch.
- `nonconstructor_term_comparison_step` combines those results with the
  existing proof, canonical type, lambda, and cofixpoint comparison steps.
  Child forms are unrestricted, including constructors.
- `certified_comparison_constructor_shape` retains each constructor's
  declaration and separates record eta forms from nonrecord constructors.
- `term_comparison_below_successor` invokes the existing
  `record_declarative_comparison_step` for record sources. Neutral and
  cofixpoint sources cannot compare with record targets, by positive type
  injectivity. Proof, canonical type, and lambda sources use their comparison
  steps against arbitrary targets, including constructors.
- Nonrecord constructor sources cannot compare with canonical type, proof,
  lambda, or record forms. The proof and lambda exclusions use
  `nonrecord_constructor_positive_reduct`; they require no case observer.
- `constructor_observer_ready` checks the existing observers' declaration
  requirements: relevant family, finite block, and Type elimination or a
  Prop family. Parameters, indices, and fields may contain lets.
- `observable_constructor_normal_forms_comparison_step` first recovers the
  common inductive family from type injectivity, then compares tags and fields
  with the generated observers and strictly smaller term comparisons.
- `observable_constructor_neutral_bridge_no_confusion` and its reverse cover
  converted ambient contexts. They move the conversion of the reducts into
  the neutral certificate's context, so no target size bound or certificate
  transport is needed.
- Constructor/cofixpoint comparison is excluded in both directions whenever
  the constructor family is finite, without observer requirements.
- `constructor_normal_relevance` recovers relevant declaration metadata from
  a certified nonrecord constructor normal form. Aligned elimination metadata
  admits the declaration's own sort, which makes every finite relevant
  declaration observer-ready.
  `unobserved_constructor_term_comparison_closed` discharges the residual
  successor branch by impossibility. The joint induction has no constructor
  callback. Coinductive comparisons use the approved explicit hypothesis.

`neutral_universe_comparison_from_children` uses declarative head injectivity
to obtain source agreement at a universe, then applies the neutral induction.
`joint_steps_certified_neutral_app` derives `CertifiedNeutralAppComparison`
from normalization, `Property1`, and `DeclarativeComparisonInjectivity`,
which combines neutral and nonrecord coinductive constructor injectivity. General completeness
and the public comparison equivalences use this derived contract.

## Telescopes with definitions

The observer construction permits let bindings in parameters, indices, and
constructor fields:

- `PCUICContextSelfInstantiation.v` proves self-instantiation of any
  well-formed telescope. Its complete substitution unfolds local definitions
  and is pointwise convertible to identity in the original context.
- `observer_telescope_parameter_instance_with_lets` constructs the complete
  parameter-and-field substitution. `declared_observer_constructor_with_lets`
  converts the inferred conclusion back to the declaration's indices.
- `parameterized_case_observer_typing_from_bodies_with_lets` and
  `constant_spine_observer_typing_with_lets` construct typed observers.
- `constant_spine_observer_branch_iota_with_lets` computes the observer using
  the complete context substitution. Only assumptions consume arguments.
- The general constructor tag, no-confusion, and argument-conversion lemmas
  are used by the joint induction without assumption-only telescope checks.
