# Progress report

## Direct Template checker: binders, casts, global heads, projections, recursive blocks and cases

`safechecker/theories/TemplateDirectCheck.v` implements structural inference
for variables, sorts, products, lambdas, let-bindings, constants and canonical
application spines without annotation recovery. Soundness and definedness on
arbitrary raw input are proved together in a well-formed context. The binder
rules preserve the invariant that head exposure and comparison receive typed
inputs. Inferred body-type sorts are obtained only in the proof.

Constant instances use a certified Boolean decision for declared levels,
instance length and constraint entailment through the universe graph.
`template_direct_constant_complete` proves acceptance at consistent instances.
`TemplateDirectCheckCasts.v` checks casts throughout the supported syntax,
including inside cast targets. It checks the original terms, then uses
`direct_cast_view` when checked subterms enter inferred types or contexts.
The stronger view invariant proves exact erasures for both the checked view
and its type; subject soundness follows up to `template_adaptation`.
Existing conversion and exposure proofs are reused unchanged.
The two plain `option` entry points erase all annotated certificates.

`TemplateDirectCheckHeads.v` adds bare inductive and constructor heads to
the cast-aware checker. It validates lookup and universe instances and
computes types and eta views directly from Template telescopes. Annotated
witnesses remain confined to the proofs; telescope self-instantiation
replaces the recovery algorithm's argument walk. The constructor proof
covers mutual-block restoration, indices and local definitions. Soundness,
arbitrary-input definedness and head acceptance at consistent instances
are proved. Saturated heads, including zero-argument heads whose telescopes
contain only local definitions, keep their node shape in the checked view;
only unsaturated heads acquire eta abstractions.

`TemplateDirectCheckProjection.v` adds primitive projection inference. The
scrutinee is inferred before its type is exposed; successful metadata checks
then instantiate the field type with the checked scrutinee view and parameters.
Typing of the exposed record head supplies the parameter and universe
certificates without runtime recovery. Soundness and arbitrary-input
definedness compose with the structural checker, and declared fields are
accepted at exposed record heads. Projection tests cover dependent fields,
parameters, casted scrutinees, type exposure, binders and rejection paths.

`TemplateDirectCheckRecursive.v` checks declared types before checking bodies
in the mutual context, then invokes a Template-only guard oracle. Soundness and
arbitrary-input termination are proved under its specification, including the
kernel's syntactic block restrictions. `template_direct_infer_terms` integrates
fix/cofix into structural inference; `infer_template_direct_guarded` exposes a
total option interface with the oracle certificate erased. The older cast
interface uses the rejecting guard. Twelve regressions cover mutual-context
typing, oracle dispatch and malformed blocks; accepting stubs are test-only.

`TemplateDirectCheckCase.v` now implements dependent cases with explicit
inversion indices. Parameters and indices are checked against the declaration
telescope before they enter the expected scrutinee type. Motives and branches
use declaration-derived contexts and proof-only sorting certificates. Metadata
checks cover elimination, relevance, parameter counts, cached binder names and
eta/finite restrictions. Soundness and arbitrary-input termination compose with
the guarded structural checker. Seventeen regressions include dependent motives,
indexed cases, casts, malformed branches/contexts/indices and rejected scrutinees.
Missing `pinvert` is rejected; all PCUIC erasures supply it.

`TemplateDirectCheckAcceptance.v` proves local acceptance of expected-type
checks, sort exposure, telescope arguments and saturated global applications
from accepted typed callbacks. Its erasure-faithfulness proof uses certified
split self-comparison, with no recovery or guard-invariance premise. The global
induction establishing callback acceptance for every typed erasure is pending.

The guarded checker has branches for every active PCUIC typing rule. General
completeness, a concrete certified Template guard and
environment/positivity/Lean integration remain open. Primitive typing is
disabled in the current PCUIC specification; primitive inputs are rejected. The recovery-based
pipeline is still active. The execution and universe test files exercise dependent let
substitution with casted arguments, lambda application through casted function
applications, rejection of malformed nested casts, and accepted and rejected
universe instances. The head regressions add dependent constructor
applications, indexed results, telescope definitions, higher-order head
substitution, checked head casts and binder domains, and rejected lookup,
universe and argument checks. All 117 direct-checker regressions, the full
safechecker build and separate OCaml extraction pass.

## 1. The specification: annotated PCUIC

PCUIC is used with a fully annotated syntax: every node stores what its
typing rule needs (both sorts of a product, a lambda or an application, binder
relevance, the predicate data of a case, the sort of each fixpoint
definition). Inductive types and constructors (`tInd`, `tConstruct`) are
always fully applied.

The specification is "paranoid": typing rules carry premises that could in
principle be derived, such as the sorting of the product in `type_App`, and
the typed conversion judgment `cumulSpec0` (`Σ ;;; Γ ⊢ t ≤ u : A`) mirrors
the typing rules one for one.

## 2. Deep normal forms, soundness and completeness

Deep normal forms are first defined as a typed judgment,
`TypingCertificates.deep_normal`, in the style of the DecideConv artifact of
*Consolidating Equality in a Proof Irrelevant Universe*. Comparing two normal
forms is `normal_form_eqb`.

- **Soundness** (`deep_normal_comparison_sound`): if the deep normal forms of
  `t` and `u` are equal, then `t` and `u` are convertible. It assumes only
  `wf Σ`.
- **Completeness** (`certified_normal_comparison_iff_from_injectivity`): the
  converse, under three assumptions:
  - `DeepNormalizationIn`: every well-typed term and type has a deep normal
    form;
  - `Property1`, i.e. `DeepTypeCtorInjStatement`: convertible weak-head normal
    types have agreeing type constructors;
  - `DeclarativeComparisonInjectivity`, which says two things:
    - convertible neutrals at a positive type agree structurally
      (`DeclarativeNeutralInjectivity`);
    - constructors of nonrecord coinductive families are injective
      (`CoinductiveConstructorInjectivity`).

For finite inductive families, constructor injectivity is *proved*, through
the families' case eliminators. Coinductive families have no eliminator to
observe a constructor, so for them it is part of the assumption.

The checker takes exactly these three assumptions, all under squash (`∥ _ ∥`).

## 3. A self-contained normal form

`PCUICDeepNormal.normal_derivation` is a deep normal form judgment with no
typing or conversion premises, which brings it close to an algorithm.
`normalize_with_fuel` (in `PCUICNormalization.v`) computes it.

The same equivalence holds for these computed forms
(`normal_derivation_comparison_iff_from_injectivity`). One difference from the
typed version: its soundness half uses `Property1`, to recover typed
certificates from computed ones (`computational_normal_certification`). So
soundness is assumption-free only for the typed form.

In both relations, the neutral rules type a term the way an algorithm that
infers types does, rather than from the annotations it stores:

- an application `f a` (`dn_neutral_app`) is typed at the codomain of the
  product that the head's own type is, and its argument is also normalized
  at that product's domain;
- a projection (`dn_neutral_proj`) is typed at the field type instantiated
  by the scrutinee's own inferred instance and parameters
  (`PCUICProjectionRetyping.v` proves the node is typed there);
- each step of a fixpoint or cofixpoint spine (`dn_spine_cons`) continues at
  the codomain of the product its incoming type reduces to.

The recorded normal forms are unchanged and no new assumption is needed. The
cost is that the normalizer normalizes these arguments and field types a
second time.

## 4. Unannotated syntax and annotation recovery

TemplateRocq is the unannotated syntax: n-ary applications, and inductives
and constructors that need not be fully applied. A bidirectional typing
algorithm (`TemplateBidirectional.v`, `TemplateAnnotationSearch.v`, following
MetaRocq's bidirectional typing) recovers the missing annotations and
produces a PCUIC term. Initially its conversion was "deep normalize both sides
and compare", and it exposed sorts and products by normalizing. It now uses the
checker of section 5 for conversion, and exposes a type's weak-head form with
the same certified head reduction (`principal_head_exposure`, in
`PCUICCertifiedHeadExposure.v`), so recovery uses no normalization function.

- **Soundness** (`annotation_recovery`, `inference_search_sound`,
  `checking_search_sound`): a successful run returns a PCUIC term with a
  typing derivation, together with a readback (`annotation_readback`):
  erasing the result gives back the input, up to removal of checked casts
  and eta expansion of bare inductive and constructor heads.
- **Completeness** (`typed_erasure_inference_complete`,
  `annotation_recovery_complete`): if `typing Σ Γ t A`, then inference on the
  erasure `trans t` eventually succeeds and returns a term convertible to `t`
  at `A`.

So "recovery succeeds iff the input is the erasure of a typable PCUIC term"
holds with four precisions:

- **Up to the adaptations:** casts are removed and bare heads are eta
  expanded.
- **Up to conversion:** the recovered annotations and inferred types may
  differ from the original term's.
- **Eventually:** the search is fuelled, so a failure at a given fuel does not
  prove the input untypable.
- **Recursive definitions:** they need a decision procedure for the abstract
  guard predicate, and `annotation_recursive_compatibility` (the guard is
  preserved by the adaptations).

## 5. Conversion by weak-head reduction and congruence

Algorithmic conversion (`isconv_term_view`, in
`PCUICSafeConversionComplete.v`) no longer normalizes deeply, and no longer
uses a computational normalizer at all.

- **Reflexivity and weak-head reduction.** It first checks reflexivity, then
  reduces both sides to weak-head normal form. This reduction is certified and
  unbounded; its termination comes from `DeepNormalizationIn`, through
  accessibility.
- **Congruence.** It then compares the two sides by congruence on their
  structure, with universe instances and sorts compared up to the universe
  constraints:
  - application spines and products;
  - inductive and constructor arguments;
  - cases and projections;
  - `let`;
  - fixpoint and cofixpoint blocks;
  - function and record eta, including eta between two stuck functions;
  - case elimination on singleton inductives, guarded by a type comparison.
- **Refutation.** It rejects without normalizing:
  - by distinct constructors, distinct neutral heads, and distinct type
    formers;
  - by propagating a refuted component back to the whole pair, through
    inversion lemmas.

The comparison is `try_isconv_term_view_congruence`. It has no fuel and no
size cutoff. Its recursion is well-founded on the normalization certificates
that `DeepNormalizationIn` provides: first on the left term's certificate,
retried with the two sides swapped, then on both sides' certificates
together.

**Totality is proved.** `try_isconv_term_view_congruence_total` shows that the
comparison always returns a certified answer on well-typed inputs, under the
same three assumptions as section 2. From it, `certified_view_comparison`
builds the complete comparator, and `isconv_term_view_iff` states
that the checker accepts exactly the convertible pairs. `Print Assumptions`
on the totality theorem lists, beyond Rocq's primitive types, only the
abstract guard checker, its correctness, and `proof_irrelevance`: exactly the
axioms of the completeness theorem of section 2.

`DeepNormalizationIn` is therefore used only logically: for termination and
to classify weak-head normal forms. Nothing in the conversion checker
computes a deep normal form.

Annotation recovery (section 4) no longer depends on a normalizer either: its
head exposure uses this reduction, and neither recovery nor environment
checking depends on the normalizer modules, and no conversion entry point takes
a normalization function. `normalize_with_fuel` and the deep comparator
`isconv_term` remain as a reference implementation, related to the checker by
`isconv_term_view_agrees`. Recovery has no head fuel either: types are exposed
by certified head reduction, and the hidden caches it rebuilds are head-reduced
by shallow steps run to the end, both terminating by accessibility from
`DeepNormalizationIn`.

## 6. Direct conversion on Template syntax

The direct checker compares unannotated Template terms without recovering
annotations and without a computational normalizer:

```coq
isconv_template_split declarations universes context common_type common_sort left right
infer_template_conversion_split declarations universes context left right
```

Both are defined in ``TemplateConversionTwoContexts.v`` with rocq-partial
(section 7), so they take no fuel. Each recursive comparison carries two
contexts and two assigned types: each operand is reduced and its types are
read in its own context, and dependent calls substitute each side's own
values. The second entry point infers both types and sorts, compares the
types, then the values.

**It is proved total and correct.** On the erasures of well-typed PCUIC terms,
in a well-formed environment whose translation succeeds:

- `isconv_template_split_total`: the checker returns `Some answer`, and
  `answer = true` exactly when the terms are convertible (`cumulSpec0`);
- `isconv_template_split_certified_agreement`: the answer is the one
  `isconv_term_view` (section 5) returns;
- `isconv_template_split_iff` and `isconv_template_split_defined` are the
  corresponding corollaries;
- `infer_template_conversion_split_total` (`TemplateConversionTwoContextsInferredTotal (in TemplateConversionSplitTotality.v)`)
  gives the same for the inferred entry point, including operands typed at
  different types.

The hypotheses are `Property1`, `DeepNormalizationIn` and
`DeclarativeComparisonInjectivity`, with no termination or progress premise.
Apart from Rocq's primitive types, `Print Assumptions` lists only the guard
checker and proof irrelevance, as for `isconv_term_view`. Normalization
certificates are used only in proofs: the termination order is the annotated
checker's certificate-forest order, extended with the head evaluation,
inference and singleton guard calls the direct checker makes
(`TemplateConversionPartialOrder (in TemplateConversionPartialProofs.v), `TemplateConversionPrincipalOrder (in TemplateConversionPrincipalReaders.v)``).
`TemplateConversionTwoContextsJoint (in TemplateConversionSplitTotality.v)` carries out the joint induction and
`TemplateConversionTwoContextsValueCoverage (in TemplateConversionSplitTotality.v)` shows its case analysis is
exhaustive.

Several design choices made this possible:

- **Reduction never infers a type.** Fixpoint unfolding reads the relevance of
  the recursive argument from its declared binder (`PCUICFixArgumentRelevance.v`).
  The SProp singleton guard compares the motive at the indices the match
  stores (`pinvert`, following Rocq's `CaseInvert`, rocq-prover/rocq#22150)
  with the branch's declared type, both unreduced, exactly as the
  certificates state them.
- **Typing a match** also uses the stored indices; without them the reader
  reads the indices off a constructor scrutinee.
- **Types are read as an inferring algorithm reads them.** The neutral
  application, projection and fixpoint-spine rules of both normalization
  relations (section 3) type a term from the type of its head or scrutinee,
  so a term's own certificate follows the reader and no reannotation is
  needed.
- **Comparisons read no sort.** Eta, products and neutral arguments compare at
  a sort determined by relevance; matches, records and recursive blocks
  compare along their declared telescopes and types.

The fuelled single-context checker and its verdict theorems have been
removed; `TemplateConversion.v` now holds only the shared Template operations
and `template_immediate_type`. The one-context step function of
`TemplateConversionPartial.v` remains as the local engine of the two-context
checker: `isconv_template_split` delegates its whnf, infer and sort requests
to it.

The arena pipeline extracts `isconv_template_split` and can run it next to,
or instead of, `isconv_term_view`. `tools/lean-template-import` translates
Lean's NDJSON export directly to a Template environment, without going through
Rocq's kernel; on the arena tutorial it agrees with Lean on 136 of 141 tests.

## 7. Use of rocq-partial

``TemplateConversionPartial.v`` and ``TemplateConversionTwoContexts.v`` define
their recursion with `orec` and run it with `computational_pfix`
(`PartialFixpoint.v`). A dependent request type combines weak-head reduction,
type inference, sort reading, typed comparison and neutral comparison in one
partial fixed point. Divergence is the partial function's domain; a defined
`None` reports unavailable metadata or an undecided universe query. The
totality theorems of section 6 prove the domain covers every well-typed
input, by well-founded induction on the certificate order rather than by fuel.

`PartialFixpointGraph.v` executes intermediate helpers compositionally and is
proved equivalent to the library's graph at recursive request boundaries; the
proofs work on that graph.

`FuelSearch.v` still retries fuelled functions for the legacy normalizer and
environment checker. The conversion checker of section 5 does not use
rocq-partial at all: its recursions are `Fix` over `Acc`, with accessibility
from the assumptions.

Every such accessibility proof, in both cases, is wrapped with
`Acc_intro_generator 1000` so that it computes inside Rocq. Past that depth,
kernel reduction stops. Extracted code is unaffected.

## 8. What next

- **Performance.**
  - Application-spine congruence used to be the steepest curve in
    `safechecker/benchmarks`. The cause was `eqb_term` joining its field
    comparisons with `andb`, which `vm_compute` evaluates strictly, so every
    equality test at every level walked the whole term. With each conjunction
    written as an `if`, 128 arguments take 0.091 seconds instead of 6.34, and
    512 take 1.28. Other boolean equalities written with `andb` may have the
    same cost under `vm_compute`; they have not been checked.
  - No benchmark yet exercises an undecided pair, which can cost up to three
    traversals (one-sided, swapped, paired).
  - Each contraction rebuilds the whole term for its certificate.
  - Application annotations could be derived from telescopes instead of being
    rebuilt.
- **Benchmark the direct checker** against `isconv_term_view` on the arena
  perf suite, with the direct importer, which avoids the Rocq kernel's
  failures on shared terms.
- **Shorten the direct checker's proof.** Its 182 `TemplateConversion*`
  files are now 19: the three algorithms and 16 group files, each module of
  which was one of the former files
  (`tools/consolidate_template_conversion.py`). The proof is still about
  50 000 lines; the next step is to remove the duplication between the
  fuelled, partial and two-context proofs.
- **Discharge the three assumptions with a logical relation in Prop.**
  - The checker uses them only under squash, so a Prop-valued proof suffices.
  - logrel-mltt proves the analogous properties (normalization, injectivity of
    type constructors, decidability of conversion) for a simpler theory.
  - Caveat: normalization of full PCUIC with the syntactic guard condition is
    not established in general, and MetaRocq assumes it too. A realistic first
    target is a fragment: without fixpoints and cofixpoints, or with a
    restricted guard.
  - Universes, general inductive types and records are the main extensions
    beyond logrel-mltt.

The direct checker now checks saturated global applications against their
declaration telescopes without fuel. Their checked views preserve saturated
nodes, fixing the eta-redex obstruction to recursive signature checks. New
predicate-context and branch-result sorting lemmas supply the proof-only case
certificates; the case inference branch and general completeness remain open.
