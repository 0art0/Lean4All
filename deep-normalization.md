# Deep normalization and irrelevant matches

`pcuic/theories/Conversion/PCUICNormal.v` is the new presentation, following
section 4.1 and Figure 4 of [Consolidating Equality in a Proof Irrelevant
Universe](https://inria.hal.science/hal-05688985v1/document).
`PCUICAlgoConvHybrid.v` now uses this presentation for algorithmic conversion.
The structural soundness proof, raw-step proof under explicit lower-level
obligations, and initial completeness clauses are proved. General deep
comparison soundness and a certified total checker remain unfinished.

For a typed irrelevant singleton match, `irrelevant_case_data` records the
declaration, its unique constructor and branch, and the two sorted types:

- the instantiated return predicate, lifted into the branch context;
- the type of the unique branch, in that same context.

It does **not** contain a conversion proof or a conversion decision. The
projection list and reduct use the existing `make_projections` and
`iota_red 0` conventions, including the reversal of the projection list.

`normal_derivation` defines weak-head reduction, neutral and normal forms,
deep normalization of types and terms, and the normalization of spines,
contexts, branches and fixpoint definitions mutually. In particular:

- `dn_iota_irrel` reduces on equal deep normal forms of the two types.
- `dn_whne_case_irrel` is stuck on unequal deep normal forms.
- Neither rule reduces the proof scrutinee or requires it to be neutral.
- The ordinary case congruence and cofix-case rules require a relevant
  scrutinee. They cannot overlap the irrelevant test once relevance
  exclusivity has been established.
- Irrelevant terms normalize to a proof marker carrying their normalized
  proposition. Their proof bodies are not evaluated. The irrelevant stuck
  fixpoint rule likewise does not demand normalization of its proof argument.
- Empty elimination on an irrelevant proof remains neutral.
- Function and record normalization use eta expansion. Spines follow their
  declared telescope, including let entries and type reduction when a
  substituted codomain must compute before revealing the next product.

The comparison syntax in `PCUICNormalForms.v` retains normalized branch
types and the two normalized types inspected by a stuck irrelevant match.
Binder names are omitted but relevance is retained. Its recursive comparator
uses the existing universe decision procedure, so universe expressions are
compared modulo the ambient constraints rather than by their spelling.

## Normalized types in term judgments

The interface follows the separation in the artifact's
[`DecideConv/theories/UnaryNormalization.v`](https://anonymous.4open.science/api/repo/artifact-popl-27-artificial-rainbow-2030/file/DecideConv/theories/UnaryNormalization.v):

| Artifact | Judgment here | Public alias |
|---|---|---|
| `rty Γ A A' s` | `nj_red_type Γ A A' s` | |
| `rtm Γ t t' A s` | `nj_red_term Γ t t' A s` | |
| `nty Γ A nA s` | `nj_type Γ A nA s` | `deep_type` |
| `nfty Γ A nA s` | `nj_type_whnf Γ A nA s` | `deep_type_whnf` |
| `ntm Γ t n A nA s` | `nj_normal Γ t n A nA s` | `deep_normal` |
| `nftm Γ t n A nA s` | `nj_normal_whnf Γ t n A nA s` | `deep_normal_whnf` |
| `ne Γ t n A s` | `nj_neutral Γ t n A s` | |

Thus a term judgment records both `n`, its term normal form, and `nA`, its
expected type normal form, together with the sort `s` of that type. Type
normalization itself has separate constructors for sorts, products,
inductive applications and neutrals. A proposition is normalized as a type;
its inhabitants are erased as terms.

`normal_derivation_boundary` proves the analogue of the artifact's
`Deep.Boundary`, by structural induction on the mutual derivation:

```text
deep_normal      Σ Γ t n A nA s  -> deep_type      Σ Γ A nA s
deep_normal_whnf Σ Γ t n A nA s  -> deep_type_whnf Σ Γ A nA s
```

The public lemmas are `deep_normal_boundary` and
`deep_normal_whnf_boundary`. They need no normalization instance and no
soundness, completeness or determinism assumption. In particular:

- Neutral embedding requires `nj_type_whnf Γ A nA s`, not just `whnf A`.
- Eta expansion uses the same `nB` for the body's expected type and for
  the codomain of the resulting normalized product.
- Proof erasure uses the same `nA` in `nfProof nA` and in the type output.
- Application arguments, local definitions and branch bodies share the
  normalized types already recorded for their domains or declarations.
- Constructors, record eta and cofixpoints carry a normalization derivation
  for their expected inductive type.

Some rules carry explicit sorting premises, including the sorting of the
expected universe in the term rules for types. These keep universe levels
explicit and avoid depending on the deferred validity theorem.

`normal_derivation_source_typing` in `PCUICNormalSound.v` now also proves
the source-typing boundary for **all** term and neutral normalization rules.
`deep_normal_typing` and `deep_normal_whnf_typing` return both the term's
typing and the expected type's sorting at the displayed level;
`deep_neutral_typing` returns the neutral's typing at its displayed type.
The proof needs `wf Σ`, but no deep-comparison or normalization hypothesis.
The projection rule now includes `#|args| = ind_npars mdecl`, the same check
as `type_Proj`; its earlier omission prevented reconstructing that rule's
typing premise. The neutral theorem does not assert that every neutral's
displayed sorting annotation is the sorting level of its inferred type.

## Local match decision

`decide_irrelevant_case` takes two **type** normalization witnesses and
computes a reducing or stuck outcome, with a derivation of that outcome.
`normalize_irrelevant_case` obtains those witnesses using
`DeepNormalizationIn.deep_type_normalization_in`. The class also supplies
`deep_normalization_in` for a term with its typing and explicit type sorting;
that operation returns both its normalized type and its normalized term.
The class asserts existence of finite normalization derivations only; it
does not assert their uniqueness or characterize declarative conversion.
These functions decide the **new operational test**. Identifying it with
the conversion premise of `cumul_iota_irrel` still requires soundness and
completeness of equi-normalization.

## Hybrid algorithmic conversion

[`PCUICAlgoConvHybrid.v`](pcuic/theories/Conversion/PCUICAlgoConvHybrid.v)
defines four judgments: checking (`≤H↑`), comparison at weak-head normal
forms (`≤H↓`), neutral inference (`~H↑`), and neutral inference with a
weak-head-normal type (`~H↓`). Its main checking rule reduces the expected
type and the two subjects only to **weak-head** normal forms. Deep
normalization enters only through the tests for irrelevant matches encountered
by that reduction or neutral comparison.

The relevant-case comparison keeps the ordinary neutral-scrutinee comparison.
The new irrelevant-case comparison requires blocked tests on both matches,
compares their predicates and branches recursively, and uses proof
irrelevance for the scrutinees. An irrelevant scrutinee need not itself be
neutral: it may be a beta redex. Empty irrelevant elimination is also handled.

Proof irrelevance is available directly at the checking layer, before
normalizing proofs. Function eta still compares applications to a fresh
variable; record eta still compares projections. Neither asks for deep normal
forms of ordinary function or record terms. Neutral embedding checks the
inferred type against the expected type with an explicit recursive
algorithmic cumulativity premise, avoiding the legacy principality premise.

`hybrid_red_typed` stores typed sequences of the new raw weak-head steps.
It does not store declarative conversion witnesses. The hybrid judgments
reuse the legacy module's generic spine/list machinery, but contain no legacy
reduction or algorithmic conversion derivations. They are a relational
specification of an algorithm, not yet an executable total conversion checker.

## Soundness and initial completeness proofs

[`PCUICAlgoConvHybridSound.v`](pcuic/theories/Conversion/PCUICAlgoConvHybridSound.v)
proves `hybrid_impl_spec_all` by mutual induction over all four judgments,
for both `Conv` and `Cumul`. Its checking corollary is `hybrid_impl_spec`.
The hypotheses are explicit:

- `wf Σ`;
- `HybridHeadSound Σ`: each well-typed **raw** hybrid head step is a
  declarative conversion at the same type;
- `ctor_param_telescope` and `record_proj_telescope`, the two declaration
  facts needed to walk the record constructor's parameters and fields.

[`PCUICAlgoConvHybridRecord.v`](pcuic/theories/Conversion/PCUICAlgoConvHybridRecord.v)
proves record-eta congruence from those two telescope facts. It derives
inductive-spine inversion from the existing validity theorem and proves
`cumulSpec_mkApps_telescope`, including the let case. The former separate
`record_eta_ctor_spine` hypothesis is eliminated. This does not change the
algorithm's generic `conv_spine` relation or its limitation for let entries.

[`PCUICAlgoConvHybridReduction.v`](pcuic/theories/Conversion/PCUICAlgoConvHybridReduction.v)
proves `hybrid_head_sound_gen` by induction on **typing**, including
`type_Cumul`. In the irrelevant-case clause it converts the actual deep
guard to the declarative guard and transports the case indices between the
reduction data and the typing derivation. This establishes raw-step soundness
at the assigned type, including types reached through cumulativity.

The assembled `hybrid_sound_from_residues` theorem no longer takes
`HybridHeadSound`. Besides `wf Σ`, its remaining premises are exactly:

| Premise | What remains to prove |
|---|---|
| `DeepTypeComparisonSound Σ` | Equal deep type normal forms imply declarative conversion, for all forms and dependent subderivations. |
| `beta_obligation Σ` | Now derived from `TypedProductPathInjectivity Σ`; deriving that path property from the intended weak-head injectivity assumption remains open. |
| `relevance_indices_independent Σ` | Transport relevance between two typings of the same inductive scrutinee. |
| `iota_irrel_indices_independent Σ` | Transport both irrelevance and the return/branch guard between the index lists in those typings. |
| `ctor_param_telescope` | Constructor parameters are typed along the declared parameter telescope. |
| `record_proj_telescope` | The remaining constructor telescope has the instantiated projection types and ends at the record type. |

Thus **general soundness is still conditional**. These are theorem
parameters, not newly postulated axioms. They have not been reduced to just
the intended normalization and type-constructor injectivity assumptions.
No legacy algorithmic soundness, completeness or type-independence theorem
is assumed for the new algorithm; declarative typing/conversion helpers are
reused.

[`PCUICAlgoConvHybridBeta.v`](pcuic/theories/Conversion/PCUICAlgoConvHybridBeta.v)
now proves the beta transport argument in full. `typed_cumul_path` is a
dependent pair of an existing `PCUICSortRelevance.Chain` and
`chain_target_sortings`, which supplies each edge's target typing at that
edge's sort. There is one inductive chain relation. Composition, typing and
conversion transport use the shared chain lemmas in `PCUICSortRelevance`;
substitution uses `PCUICTelescopeChain.chain_subst0` and its decoration lemma.
The existing `type_chain` also uses this shared transport proof, recovering
the decoration through its existing `cumul_typing_gaps` premise.
`typing_lambda_cumul_path` recovers the lambda's original body typing and
the entire path from its original product to its assigned type. Typing,
conversion, and substitution transport along these paths without collapsing
their possibly different universe indices.

`beta_typing_and_conversion_of_product_paths` proves both typing of the
contractum and declarative beta conversion at **any assigned application
type**, including cumulative changes above both the lambda and application.
Its one mathematical premise besides `wf Σ` is
`TypedProductPathInjectivity Σ`: product paths give a contravariant domain
path and a codomain path in the original binder context. The helper
`beta_of_component_paths` proves the transport from explicit component
paths without an injectivity hypothesis.

The new assemblies `hybrid_head_sound_from_product_paths` and
`hybrid_sound_from_product_paths` use that proof instead of assuming
`beta_obligation`. Their remaining premises are product-path injectivity and
the other five entries above. `hybrid_red_typed_beta` also produces the
typed hybrid beta step from redex typing alone, under product-path
injectivity; reduct typing is no longer an extra input to this clause.

This is **not** a proof of product-path injectivity or full soundness.
`typed_product_path_injectivity_of_chain` connects it to the existing
`chain_tProd_inj`, with `cumul_typing_gaps` needed to recover the target
sortings along its resulting component chains. Simply dropping this
decoration would add those typing gaps to the beta proof's assumptions.
`chain_product_injectivity_of_typed_paths` proves the converse bridge under
the same hypotheses, so these interfaces are interderivable once
specification endpoint typing is available.
The existing `PCUICInjectivity.chain_tProd_inj_of_inj`
additionally takes `Whred1CumulSpecAtStatement`, whose beta instance is the
very obligation being discharged here. Using that route to claim soundness
from just normalization and weak-head injectivity would therefore be circular.

The new `deep_type_whnf_certificate` in `PCUICNormalSound.v` extracts a
typed weak-head reduct and its declarative conversion directly from a deep
type derivation. `normalize_type_with_certificate` obtains one from
`DeepNormalizationIn`, without raw-step soundness or deep-comparison
soundness. [`PCUICNormalInjectivity.v`](pcuic/theories/Conversion/PCUICNormalInjectivity.v)
uses these certificates to prove `certified_product_injectivity` and
`certified_sort_injectivity` under the existing `TypeCtorInjStatement`.
The sources may reduce using the new strategy; only the resulting canonical
product/sort heads use the shared part of the two normal-form presentations.
These single-comparison results avoid the legacy raw-soundness premise.
Extending them across whole paths, handling new case neutrals, and aligning
the successive sorting indices remain necessary to close the loop.

[`PCUICNormalSound.v`](pcuic/theories/Conversion/PCUICNormalSound.v) proves
actual fragments of the deep-comparison obligation by structural induction
on `normal_derivation`:

- `deep_type_typing` recovers the source sorting of every type normalization.
- `deep_type_atom_sound` and `deep_normal_atom_sound` give typed readbacks
  and declarative conversion for sort and variable outputs. Their sources
  may reduce first; term conversion is transported back to the original
  expected type.
- `deep_type_atomic_comparison_sound` and
  `deep_normal_atomic_comparison_sound` justify the actual boolean comparison
  on these outputs. Sorts are compared modulo universe constraints. Term
  derivations may choose different sorting levels and expected type normal
  forms, provided their assigned type is the same.
- `deep_normal_proof_comparison_sound` proves conversion of terms erased to
  proof markers at the same proposition, without evaluating either proof.

These results do not assume general deep-comparison soundness or a
normalization instance. The atomic comparison results use `wf Σ`; proof
erasure and source sorting are structural.

[`PCUICNormalHeadSound.v`](pcuic/theories/Conversion/PCUICNormalHeadSound.v)
extends the proved fragment to **opaque constants and unapplied inductive
heads**, besides sorts and variables. `normal_head_atom` reads these forms
back as terms; an inductive with a nonempty argument normal form is excluded.
The mutual proof establishes that an empty normalized spine has no source
arguments, including when its telescope goes through lets or reduction.
`normal_instance_eqb_spec` identifies instance comparison with the existing
universe-instance equality relation. The global-head congruences hold at
any assigned source type, including types reached through `type_Cumul`, and
use the target's typing to recover the consistency of its universe instance.

The two comparison theorems `deep_type_head_comparison_sound` and
`deep_normal_head_comparison_sound` cover this fragment. Their context
variants compare normalizations in **convertible contexts** by transporting
the declarative readbacks. The term variant additionally accepts conversion
between the expected types; `deep_normal_proof_comparison_context` handles
erased proofs in the same heterogeneous setting. These are not claims that
raw normalization is invariant under every context conversion.

Two compound clauses are now proved from those results:

- `deep_product_head_components_sound` compares products whose domain and
  codomain outputs are head-atomic. Each codomain is normalized in its own
  binder context. The conclusion is at the product sort of the supplied
  component derivations; their sorts must be aligned, and the domain sort
  must have the binder's relevance.
- `deep_eta_head_components_sound` compares functions at potentially
  different convertible product types, when the domain, codomain and body
  outputs are head-atomic. It derives the domain and codomain conversions,
  converts the second function to the first product type, and compares the
  fresh-variable applications after transporting both context and expected
  type. It then applies declarative function eta.

Neither clause assumes general deep-comparison soundness. They do **not**
cover arbitrary nested normal forms or arbitrary choices of component
sorting levels. General dependent spines, nested eta, branches, fixpoints,
and sorting-level alignment remain open. Equality of the outer `nfLambda`
constructor alone does not discharge these obligations.

[`PCUICAlgoConvHybridCase.v`](pcuic/theories/Conversion/PCUICAlgoConvHybridCase.v)
isolates two unproved properties of **deep type** normalization:
`DeepTypeComparisonSound` (equal forms imply declarative conversion) and
`DeepTypeComparisonComplete` (declarative conversion implies equal forms).
They are definitions used as local hypotheses, not global axioms.

- `hybrid_iota_irrel_spec` proves the new irrelevant-iota clause at its
  natural result type under the soundness property. It applies the actual
  declarative rule, including the branch-context lift and projection order.
  The auxiliary `irrelevant_case_spec_data` carries predicate/branch typing
  premises; deriving those from case typing is not silently assumed.
- `hybrid_iota_irrel_atomic_spec` proves this clause when both guard types
  normalize to sorts or variables, using the proved atomic comparison
  theorem. It needs no general deep-comparison or head-step soundness
  hypothesis. The raw-step theorem above obtains the predicate/branch typing
  premises from its induction on typing, rather than assuming this auxiliary
  record for every case.
- `hybrid_iota_irrel_head_spec` extends that local result to opaque constants
  and unapplied inductive heads. `deep_red_type_comparison_sound` also lifts
  a comparison of reduced types back to their sources; the semantic
  regressions use it with the product clause to justify an irrelevant match
  whose guard types reduce to dependent products.
- `hybrid_irrel_step_of_spec` derives the raw step from a declarative guard
  under the completeness property.
- `hybrid_irrel_guard_false` rules out that declarative guard when the test
  fails, under completeness. It does not yet establish impossibility of every
  other step: that additionally needs determinism/relevance results.
- `decide_irrelevant_case_guard` decides the declarative guard from supplied
  finite normalization witnesses, conditionally on both properties.

[`PCUICAlgoConvHybridComplete.v`](pcuic/theories/Conversion/PCUICAlgoConvHybridComplete.v)
starts the other direction with proof irrelevance, function eta at weak-head
normal forms, re-indexing typed reductions, and expansion on either side.
`hybrid_complete_iota_irrel` extends an algorithmic comparison of the reduct
to the original match when the declarative guard holds. It uses deep comparison
completeness and the expansion lemma's raw-step soundness hypothesis; typing
of the reduct remains an explicit premise pending subject reduction. These
are completeness **clauses**, not a full `cumulSpec0 -> hybrid_conv_check`
theorem. General reflexivity, symmetry, transitivity, type transport and
congruence completeness still need proofs.

No new axiom or admitted proof is introduced. `Print Assumptions` reports
inherited Rocq primitive assumptions, `guard_checking`, and, for proofs using
global validity or context conversion, the existing `guard_checking_correct`
axiom. The six open mathematical obligations above remain visible theorem
parameters; they are not discharged by this axiom audit.

## Metatheory migration

The previous weak-head presentation and its proofs have moved unchanged
(apart from a status comment) to `PCUICNormalLegacy.v`. Existing algorithmic
conversion and injectivity developments import that module explicitly. The
new `PCUICAlgoConvHybrid*` modules are the active migration path; the old
proofs are not proofs about these new judgments.

In particular, the next metatheory step must address:

1. Discharge the six explicit soundness premises listed above. The raw-step
   proof and transport through `type_Cumul` are now in place; their beta,
   case-index and deep-comparison premises are not yet discharged. Subject
   reduction also remains needed for completeness and total checking.
2. Mutual determinism, uniqueness of deep normal forms, and the fact that a
   weak-head normal form does not step.
3. Stability under **injective** renamings: identifying variables may turn
   unequal normal forms into equal ones, so arbitrary-renaming stability is
   false for the stuck-match test.
4. Completeness relative to declarative conversion and the intended
   normalization/injectivity assumptions.
5. Migration of progress, total checking, and the existing injectivity
   consequences off the legacy presentation. The generic algorithmic spine
   machinery still has its existing limitation for telescopes containing
   let-ins, recorded in `TO_REVIEW.md` section 1a.

The old accessibility-based `NormalizationIn` remains attached to the legacy
development. No implication between it and `DeepNormalizationIn` is asserted.

## Validation

`PCUICNormalTests.v` contains seventeen checked examples covering the two local
decision outcomes, computation on a proof variable, differences below a
product head, relevance, universe constraints, proof erasure, and the
normalized-type boundary through reduction, eta and neutral embedding.
A sort-normalization example distinguishes the term normal form from the
normal form of its expected universe. The match examples take typed
singleton-case data and deep type-normalization witnesses; they do not
construct a closed global environment or assume the deferred conversion
theorem.

`PCUICAlgoConvHybridTests.v` adds five checked examples: ordinary beta without
deep normalization, proof comparison before beta reduction, positive testing
on a proof variable, a blocked beta-redex proof, and neutral comparison of two
blocked matches without comparing their proof scrutinees as neutrals. These
also use explicit typing data and recursive comparison premises.

`PCUICAlgoConvHybridSoundTests.v` adds five semantic regressions: comparison
of universe-equal atomic type outputs, function eta from deeply normalized
variable bodies at a dependent codomain, erasure of a beta-redex proof,
irrelevant iota on a proof variable with a variable guard normal form, and
application congruence through a let-containing telescope. None takes
`HybridHeadSound`, `DeepTypeComparisonSound`, or a record-telescope hypothesis.
The match example supplies the explicit predicate and branch typing data.

Six further semantic regressions cover opaque constants, an inductive guard
on a proof-variable match, a guard reducing to dependent products in
different binder contexts, the corrected deep projection typing boundary,
source typing after a change of expected type, and eta comparison at
different product types. These also use explicit finite derivations and
typing data, without general soundness assumptions or a normalization
instance. The product and eta examples exercise the sorting constraints of
the proved clauses explicitly.

`PCUICAlgoConvHybridBetaTests.v` adds three regressions. An identity redex
changes both the argument's assigned domain and the result type; a beta
result crosses two cumulative edges with independent sorting indices; and
an arbitrary assigned redex produces a typed hybrid step and its declarative
conversion. The first two supply finite component conversions and need no
injectivity assumption. The last explicitly assumes product-path
injectivity, but does not assume typing of the contractum.

The full repository build, including these examples, passes with:

```sh
opam exec --switch=rocq-dev -- make -j4 all
```
