# Safe conversion

[`PCUICSafeConversion.v`](PCUICSafeConversion.v) compares two well-typed PCUIC
terms at a common assigned type, keeping their unannotated Template translations
as the public views. Its proof-producing success/error interface follows
[MetaRocq's safe conversion checker](https://github.com/MetaRocq/metarocq/blob/c8cd46054518193103c3bb33aa6e15c7f489e72c/safechecker/theories/PCUICSafeConversion.v).

## Entry points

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

## View-based comparison

[`PCUICSafeConversionView.v`](PCUICSafeConversionView.v) provides
`isconv_term_view budget normalize ht hu` and `isconv_template_view`.
`isconv_view_at` additionally accepts the known sort of the common type.

The dependent `conversion_view` selects:

1. Reflexivity of the annotated sources, before sorting or reduction.
2. Proof irrelevance when the common type is sorted at `SProp`.
3. A shallow computational step on the left or right, followed by another view.
4. Sort comparison under the universe constraints, at the canonical right type.
5. Certified deep comparison as fallback.

The implemented head steps are beta, zeta, local-definition unfolding and
transparent-constant unfolding, including steps in application heads and
projection scrutinees. They construct `normal_derivation` evidence. They do not
normalize binder bodies, arguments, domains or codomains. Cases, fixpoints,
constructor projection, structural congruence and transported sort types currently
use the deep fallback when earlier checks do not conclude.

The budget bounds shallow reduction, so this optimization needs no additional
termination assumption. Even at zero budget, reflexivity, proof irrelevance and
sort comparison can succeed directly. Exhaustion invokes deep comparison;
it does not reject. `isconv_term_view_iff` and `isconv_template_view_iff` prove
correctness, `isconv_term_view_agrees` proves agreement with the deep checker, and
`isconv_term_view_budget_independent` proves that changing the budget cannot
change the boolean verdict. Errors retain the original translated input terms.

`isconv_translated_terms_view_iff` states the translated-term specification
explicitly: checking `translate_typed ht` against `translate_typed hu` succeeds
exactly when `cumulSpec0 typing Σ Γ Conv t u A` holds. `isconv_view_at_iff`
gives the same result with a supplied type sort, and
`isconv_term_view_rejection_iff` characterizes rejection as a refutation of
`cumulSpec0`. These use `<~>` (maps in both directions), since declarative
conversion contains evidence in `Type`.

[`PCUICSafeConversionViewTests.v`](PCUICSafeConversionViewTests.v) checks fast
acceptance with an arbitrary normalization backend left unevaluated, shallow
reduction targets, preservation of binder bodies and arguments, the distinction
between `Prop` and `SProp`, and sort comparison under universe constraints.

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
The termination witnesses are used only to prove definedness, so the computed
forms come from syntax. `normalization_from_deep_normalization` supplies both
the deep normalizer and a head evaluator for types with an unknown sort.
`PartialFixpoint.v` provides a transparent accessibility prefix for reduction
inside Rocq; extraction erases accessibility and definedness proofs.

[`PCUICNormalizationTests.v`](PCUICNormalizationTests.v) exercises the evaluator
using concrete syntax and metadata.

The verdict concerns the retained, checked PCUIC sources. Template currently has
syntax and translation support, with no independent declarative typing or
conversion theory. This API therefore operates on certified translations;
conversion of arbitrary unannotated Template terms, or independence from distinct
PCUIC sources with the same erasure, is not asserted.

[`PCUICSafeConversionTests.v`](PCUICSafeConversionTests.v) checks sort
normalization, acceptance and rejection through the proof-producing checker,
separation of
propositional families, proof propositions and binder relevance, and failed
verdicts. [`PCUICErrors.v`](PCUICErrors.v) provides general checker error types.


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
types and uses the existing safe conversion checker. Sort and head exposure use
computational reduction certificates whose typing preservation is proved under
`wf Σ` and `Property1 Σ`.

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

Inference exposes visible type heads before reducing and uses the certified
normalizer for other heads. Checking tests syntactic equality before conversion.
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
The normalization and comparison dependencies remain explicit parameters. The
kernel guard predicate is abstract, so checking recursive definitions also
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

Completeness is relative to `annotation_derivation`, using this fork's
PCUIC rules and the readback relation for cast removal and global-head eta
expansion. `infer_annotation_complete` and `check_annotation_complete` cover
all constructors of that judgment at every sufficiently large search fuel,
including cases, projections, fixpoints and cofixpoints. Recursive blocks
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

[`TemplateQuoteCheck.v`](TemplateQuoteCheck.v) quotes a Rocq definition with
`MetaRocq Quote Recursively Definition`, from the quoting plugin of
`template-rocq`, and runs `check_template_environment` on the environment it
returns. Three inputs are checked by the build, each with `vm_compute`:

- a polymorphic identity, so binders and a sort;
- the inductive `nat`, so an arity, constructors and eliminations;
- `two : nat := S (S O)`, so a constant and a constructor application checked
  in the environment the declarations before it built.

The normalization and injectivity resources are squashed propositions.
The demo uses `unchecked_guard_checker` with the explicit assumption that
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

The evaluator's termination is derived from `DeepNormalizationIn`,
`Property1`, and `DeclarativeComparisonInjectivity`. The last hypothesis
bundles neutral injectivity and nonrecord coinductive constructor injectivity.
The guard decision and recursive compatibility condition remain explicit.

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
