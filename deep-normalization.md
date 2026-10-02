# Deep normalization and irrelevant matches

`pcuic/theories/Conversion/PCUICNormal.v` is the new presentation, following
section 4.1 and Figure 4 of [Consolidating Equality in a Proof Irrelevant
Universe](https://inria.hal.science/hal-05688985v1/document).
`PCUICAlgoConv.v` now uses this presentation for algorithmic conversion.
`DeepNormalizationIn` supplies unary normalization only. Property 1 is an
explicit hypothesis. Conversion boundary and type-comparison completeness remain
separate obligations of the conversion assembly; see the
[current assumption inventory](PLAN.md#current-assumptions-after-removing-binary-normalization-2026-09-18).
`coincidence` is conditional on those obligations and the declaration restrictions.
The term inversion results and `NormalComparisonComplete` now follow from
`DeepTypeComparisonComplete` via a fresh variable `P : A -> Prop`:
normalizing `P t` exposes the normal form of `t`. Both the algorithmic
relation and the normal-form checker use that shared, still-unproved type
completeness premise. The reverse implication is also proved under unary
normalization, so this does not establish that Property 1 replaces the former
binary assumption.

Both record-telescope facts and consistency of the irrelevant-case test remain
proved. Cofix types may contain lets. The normalizer implementation, the
weak-head-first machine and inference remain unfinished. The later dated notes
preserve historical stages and must be read with the current inventory above.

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
- Ordinary iota, case congruence and cofix-case unfolding require
  `inductive_relevance Σ ci.ci_ind = Some Relevant`; the irrelevant test
  requires the same lookup to return `Some Irrelevant`. They are disjoint
  without a relevance-exclusivity theorem.
- Irrelevant terms normalize to a proof marker carrying their normalized
  proposition. Their proof bodies are not evaluated. The irrelevant stuck
  fixpoint rule likewise does not demand normalization of its proof argument.
- Empty elimination on an irrelevant proof remains neutral.
- Function and record normalization use eta expansion. Spines follow their
  declared telescope, including let entries and type reduction when a
  substituted codomain must compute before revealing the next product.

Case congruence compares parameters and stored indices together, with an
explicit type for each argument. The three case-normalization rules normalize
that same full argument spine, which `nfCase` retains. This prevents dropping
an index comparison while constructing a declarative conversion.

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
explicit and avoid depending on the deferred typing-boundary theorem.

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

### Type-directed neutrals and uniqueness of normal forms (2026-09-17)

The neutral judgment infers its type. `nj_neutral Γ t n A s` no longer
takes `A` as an input: the rules read it off the head variable's or
constant's declaration, the substituted codomain of an application, or the
computed type of a projection, match or fixpoint application, and
`dn_neutral_red` weak head reduces it. A neutral term is compared with its
expected type through the normal forms of the two types
(`dn_normal_neutral`), and a relevant match does the same for its
scrutinee (`dn_neutral_case`). Spines record the normal forms of the
binder's domain and codomain (`nfArg`), and every sort side condition is a
`normal_sort_eqb` test. So a derivation is determined by its subject:
[`PCUICNormalDet.normal_derivation_det`](pcuic/theories/Conversion/PCUICNormalDet.v)
proves, by one induction, that normal forms and sorts are unique up to the
comparators, that the inferred types of neutrals and the ends of spines are
joinable by weak head reduction, that weak head normal forms do not step
and that weak head reducts are unique. Test consistency is a corollary
with no hypothesis (`irrelevant_case_test_consistent`).

Two consequences are read off it in
[`PCUICAlgoConvInversion.v`](pcuic/theories/Conversion/PCUICAlgoConvInversion.v).
`toConv` no longer needs Property 1: the recorded domain normal forms relate
the two telescopes of a spine, and re-indexing of sorts is uniqueness. And
the reverse bridge `type_comparison_complete_of_normal` proves type
completeness from term completeness, since a normalization of a type as a
term at a sort has the same normal form (`deep_normal_sort_type`). Together
with `normal_comparison_complete_of_types`, this makes the two outstanding
completeness statements equivalent under unary normalization. Neither bridge
proves completeness from Property 1.

Normal forms do not move along a conversion of the context on the nose any
more, since a neutral's type is read off the context. What moves is the
weak head judgments (`WeakHeadMoveStatement`, proved as `weak_head_move`),
because the test of an irrelevant match is stable under the move: soundness
and completeness of the comparison decide it in both contexts
(`irrel_test_move`, and `IrrelevantTestMoveStatement` for the legacy
presentation). The completeness proof takes the move as a parameter.

Property 1, `DeepTypeCtorInjStatement`, is now supplied explicitly to
`coincidence` and `sound_closed`. The former proof from binary normalization
has been removed. `type_ctor_inj_closed` translates the assumed property to
its legacy presentation.

## Local match decision

`decide_irrelevant_case` takes two **type** normalization witnesses and
computes a reducing or stuck outcome, with a derivation of that outcome.
`normalize_irrelevant_case` obtains those witnesses using
`DeepNormalizationIn.deep_type_normalization_in`. The class also supplies
`deep_normalization_in` for a term with its typing and explicit type sorting;
that operation returns both its normalized type and its normalized term.
The class asserts no equality between the normal forms of convertible terms.
Uniqueness for a fixed term remains proved separately. Soundness and the
explicit completeness obligation identify the operational test with the
conversion premise of `cumul_iota_irrel`.

## Conversion conversion boundary

`PCUICNormalCumulTyping.v` and the public wrappers in `PCUICCumulTyping.v`
now take `CumulTypingStatement Σ` explicitly. Unary normalization does not
supply the endpoint derivations formerly obtained from the binary field.
`deep_conv_right_typing` and `deep_cofix_case_rhs` are conditional on this
boundary. `deep_fix_rhs` needs only environment well-formedness;
`deep_cofix_proj_rhs` uses unary normalization and the let-free restrictions.
`deep_conv_subst_proj` follows from unary normalization and the existing
substitution and projection-congruence lemmas.

## Determinism and weak-head uniqueness (2026-09-15)

[`PCUICNormalReduction.v`](pcuic/theories/Conversion/PCUICNormalReduction.v)
proves properties of the active mutual judgments:

| Result | Metatheory premises |
| --- | --- |
| `irrelevant_case_reduct_unique` | `wf Σ` |
| `deep_whred1_det` | `wf Σ` |
| `deep_whne_nostep`, `deep_whnf_nostep` | The above, plus `IrrelevantCaseTestConsistent Σ` |
| `deep_whnf_unique` | The same premises as no-step |

Two successful tests for the same irrelevant match produce the same reduct
even if their typing data and normal forms differ: the environment fixes
the declaration, and the singleton branch list fixes the branch. Thus raw
step determinism needs neither deep-test correctness nor a normalization
instance. The fixed declaration lookup separates irrelevant iota from
ordinary case reduction. The proof reuses only syntax helpers from
`PCUICWeakHead`, not its reduction theorems or relevance assumption.

The additional premise `IrrelevantCaseTestConsistent` says that two
deep tests of the same match give the same boolean result. It allows
different scrutinee indices and sorting universes in their typing data.
It is an explicit theorem premise, not an axiom or a field added to
`DeepNormalizationIn`. It rules out a positive test competing with a
negative one in the no-step proof. The proof also handles irrelevant
recursive arguments that are themselves reducible; they need not be normal.

### Consistency for identical indices (2026-09-15)

[`PCUICNormalCaseConsistency.v`](pcuic/theories/Conversion/PCUICNormalCaseConsistency.v)
proves `deep_type_unique_with_unit`: two deep normalizations of the same
type compare equal, even at different sorting levels. Its premises are
`wf Σ`, a well-formed local context, `DeepTypeCtorInjStatement Σ`, and the
ordinary `ProofUnit` declaration from `PCUICNormalCaseConversionTests.v`.
It assumes neither `DeepNormalizationIn` nor test consistency.

For an inhabited type `A`, unequal normal forms would make a constant-motive
singleton match with result type `A -> Type₁` neutral. Choose its branch to
be `fun _ => Prop` and apply the match to an inhabitant of `A`. Declarative
iota and beta identify this neutral type with `Prop`, contradicting
constructor injectivity. For arbitrary `A`, use the inhabited type
`A -> Prop`, whose inhabitant returns `ProofUnit`. The compared product
forms retain the original normal forms of `A` as their domains.

`irrelevant_case_shape_unique`, `irrelevant_case_context_unique`, and
`irrelevant_case_right_unique` in `PCUICNormalReduction.v` show that changing
a case's typing witnesses preserves its declaration, branch, comparison
context, and right-hand type. These facts require only `wf Σ`.
Together with the new uniqueness theorem they give
`irrelevant_case_test_consistent_same_left` and
`irrelevant_case_test_consistent_same_indices`. Both allow arbitrary
normalization witnesses and different sorting levels.

The two restrictions of these results, identical `ic_indices` and the
distinguished `ProofUnit` declaration, are both lifted below (2026-09-17).

### Test consistency proved (2026-09-17)

`IrrelevantCaseTestConsistent` is now a theorem,
[`PCUICCaseDiscriminator.irrelevant_case_test_consistent_of`](pcuic/theories/Conversion/PCUICCaseDiscriminator.v),
from the let-free telescopes (`ind_telescope_let_free`,
`ctor_args_let_free`) and Property 1 (`DeepTypeCtorInjStatement`). It
assumes neither `DeepNormalizationIn` nor any distinguished declaration, and
`coincidence` no longer takes it as a hypothesis. (Since the neutral
judgment became type directed, the same statement is a corollary of
uniqueness of normal forms with no hypothesis at all,
`PCUICNormalDet.irrelevant_case_test_consistent`; the route below is kept.)

The proof has three parts.

1. *The indices are in the syntax.* Since the predicate carries `pindices`,
   tied by `type_Case` to the indices of the scrutinee's type, two
   derivations of one match compare the same two types in the same context
   (`irrelevant_case_left_unique` with `ic_pindices`). What is left is
   uniqueness of the deep normal forms of one type, in the branch context.
2. *Renaming stability*
   ([`PCUICNormalRename.v`](pcuic/theories/Conversion/PCUICNormalRename.v)).
   A normalization derivation moves along an injective renaming that keeps
   assumptions assumptions, and its normal form is renamed accordingly
   (`normal_derivation_rename`); injective renamings preserve
   `normal_form_eqb` (`rename_nf_eqb`), so the tests of irrelevant matches
   keep their outcome. Weakening is the instance used
   (`deep_type_lift`, `whred_lift`). This needed `dn_iota` to type the whole
   match, since renaming commutes with `iota_red` only on branch contexts
   closed over the parameters.
3. *The discriminator on the match's own scrutinee*
   ([`PCUICCaseDiscriminator.v`](pcuic/theories/Conversion/PCUICCaseDiscriminator.v)).
   In any extension `Γ ,,, Ξ` of the match's context, the lifted scrutinee
   is matched again with the constant motive `T` and the constant branch
   `lift0 m b` for `b : T`. Both compared types of the new match are lambda
   telescopes over a constant body applied to a spine: the result type by
   `case_predicate_spine_subst`, the branch type by the new
   [`PCUICBranchSpine.branch_type_spine_subst`](pcuic/theories/Conversion/PCUICBranchSpine.v),
   which is upstream's `wf_case_branch_type` restated over the typed
   conversion for let-free telescopes (the branch context supplies a
   substitution for the declaration's own context: its variables, the lifted
   parameters and the inductive bodies). `beta_telescope` reduces both to the
   lifted `T`, so with two distinct normal forms of `T` the match is neutral
   (`disc_whne`), while declarative iota equates it to `b` (`disc_conv`),
   and the reduct is `b` because the branch context is let-free
   (`disc_reduct`). The two uniqueness lemmas then follow the `ProofUnit`
   argument verbatim, with the scrutinee's irrelevant inductive type in
   place of `ProofUnit` as the inhabitant of `A -> s₀`
   (`deep_type_unique_disc`).

### Non-cumulative typing and conversion (2026-09-15)

The metatheory now follows the non-cumulative choice used by Lean:

- `type_Cumul` requires `cumulSpec0 typing Σ Γ Conv A B (tSort s)`.
- `cumul_Cumul` also changes its assigned type through `Conv`.
- `cumul_Sort` compares universes by equality for either legacy problem tag.
- The ordinary and algorithmic rules use equality for sort comparison,
  assigned sorting levels, and the conversion from an inferred type to an
  expected type.

The names `type_Cumul`, `cumulSpec0`, and the `Cumul` problem tag remain for
compatibility. `cumulSpec0_change_pb` proves that either tag can be changed to
the other: the specification contains no cumulative universe rule. The
`cumulSpec` abbreviation now denotes `Conv`. Generic syntax and universe-order
utilities remain available separately; their universe inequalities do not
justify a typing conversion.

The counterexample in commit `12b5b84b` relied on reassigning
`F : Prop -> Type lo` the type `Prop -> Type hi` for strictly ordered universes.
That reassignment cannot be obtained from the revised conversion rule.
The former counterexample files have been replaced by
[`PCUICNormalConversionTests.v`](pcuic/theories/Conversion/PCUICNormalConversionTests.v)
and
[`PCUICNormalCaseConversionTests.v`](pcuic/theories/Conversion/PCUICNormalCaseConversionTests.v).
They retain the same two-variable context and constant-motive singleton case:

```text
P : Prop
F : Prop -> Type lo
T := forall (_ : F P), Prop

match proof_tt return T with
| proof_tt => fun (_ : F P) => P
end
```

The alternative assignment of `F` now requires equal universe levels. The
resulting deep forms compare equal, including the annotations inside `nfApp`.
The case regression constructs the typings, both deep guard forms, and the
successful irrelevant reduction to the branch. It needs no general
normalization, injectivity, comparison-soundness, or test-consistency premise.
The negative regression `strict_universe_conversion_impossible` uses the
intended constructor-injectivity assumption to exclude a specification
conversion between unequal universes, for either legacy problem tag.

This removes the exhibited cumulativity obstruction. The separate fixpoint
application overlap described below is also repaired. General
`IrrelevantCaseTestConsistent` was at that point an explicit premise of the
no-step and soundness assemblies; it is proved above (2026-09-17).

### Fixpoint spine normalization (2026-09-15)

`dn_neutral_app` now requires `isFixApp f = false`, matching `dn_whne_app`.
Fixpoint applications use `dn_neutral_fix`, which normalizes the complete
argument spine. This removes an overlap that previously allowed the same
stuck application to produce both of these unequal comparison forms:

```text
nfFix idx definitions [argument]
nfApp (nfFix idx definitions []) domain codomain argument
```

`normal_derivation_fix_form` proves a structural invariant: deep-neutral and
weak-head type normalization of a fixpoint spine always produce `nfFix`,
with the same fixpoint index. The proof covers arbitrary spine lengths and
neutral type conversion. It requires no environment well-formedness,
normalization, injectivity, or test-consistency assumption.

[`PCUICNormalFixTests.v`](pcuic/theories/Conversion/PCUICNormalFixTests.v)
replaces the counterexample with positive and negative regressions.
`fix_application_normal_form` retains normalization of the collected spine;
`fix_neutral_application_form_impossible` and
`fix_type_application_form_impossible` exclude an `nfApp` output, including
through neutral type conversion. `overlap_type_app_form_impossible` excludes
the original example's `nfApp` output for full type normalization as well:
the irrelevant fixpoint cannot reduce to another head first. The ordinary variable application
regressions in `PCUICNormalConversionTests.v` also satisfy the new guard.

The closed example still uses a well-formed environment declaring
`ProofUnit : Prop` and the nonrecursive definition
`f := fix f (p : ProofUnit) : Prop := ProofUnit`. The recursive argument is
irrelevant, so `A := f proof_tt` is neutral under the active reduction rules.
For `T := forall (_ : A), Prop`, the regression proves reduction to the branch:

```text
match proof_tt return T with
| proof_tt => fun (_ : A) => ProofUnit
end
```

Both guard operands reduce to `T` and are normalized using the collected
fixpoint form. `irrelevant_case_fix_regression` constructs the successful
reduction explicitly. Its premises are environment well-formedness and the
two declarations; it assumes no normalization, constructor injectivity,
comparison correctness, or test consistency. Global well-formedness supplies
the fixpoint typing from its declared body, including the guard-checker
premise.

This repair excludes the exhibited alternative normalization. It does not by
itself claim general uniqueness of deep normal forms; that is the theorem of
the 2026-09-17 section above.

[`PCUICNormalFormEquality.v`](pcuic/theories/Conversion/PCUICNormalFormEquality.v)
proves symmetry and transitivity of the finite comparator, making
`normal_form_eq` an equivalence. `normal_form_eqb_compat` preserves both
positive and negative decisions when either operand is replaced by an
equivalent form, including equivalent universe expressions. These are
unconditional syntax results. They do not yet prove that the deep
derivations in repeated match tests produce equivalent operands.

### Universe separation without relevance exclusivity

[`PCUICNormalRelevance.v`](pcuic/theories/Conversion/PCUICNormalRelevance.v)
proves `deep_no_sort_at_sProp` and `deep_sort_not_irrelevant` from `wf Σ`
and `DeepTypeCtorInjStatement Σ` alone. Suppose `Sort s : Prop`. Extend the
context by `X : Sort s`; then both the neutral type `X` and the product
`X -> X` inhabit `Sort s`. Proof irrelevance at that universe equates them,
contradicting constructor injectivity. The identity
`sort_of_product s s = s` handles every universe, including `Prop`.

This avoids the legacy chain argument, whose proof of universe separation
already assumes relevance exclusivity. The new proof requires neither
normalization, raw-step soundness, deep-test consistency, certificate
uniqueness, nor specification boundary gaps.

**Full relevance exclusivity remains open.** Its hypotheses are two typings
`a : T` and `a : T'`, together with relevant and irrelevant sortings of
`T` and `T'`. Those assigned types can be arbitrary terms. Universe
separation alone does not compare them, and it also does not prove
`RelSortUniqueStatement` for arbitrary types. Neither statement is needed
by the active reduction or certificate-uniqueness proofs after the
operational relevance change below.

### Declaration relevance selects eliminations

`inductive_relevance` looks up the full inductive reference and reads its
`ind_relevance`. Every active case reduction and case neutrality rule uses
this same selector. `ci_relevance` continues to describe the result of the
match. Lookup failure enables neither side.

`fix_recursive_inductive` locates the recursive argument in the declared
fixpoint type, expanding lets with `smash_context` before indexing its
assumptions. `fix_relevance` reads that inductive's relevance. Relevant fix
unfolding and argument reduction are disjoint from irrelevant fix
neutrality even when the recursive argument can itself reduce. The
function's own relevance annotation does not determine this choice.

[`PCUICNormalCaseRelevance.v`](pcuic/theories/Conversion/PCUICNormalCaseRelevance.v)
proves `inductive_spine_sorting` from a declared inductive and a typed
parameter/index spine. `case_inductive_relevance` combines it with
`ind_relevance_compat` and preservation under universe substitution. This
supplies semantic relevance at the index list of the current `type_Case`
derivation and removes `relevance_indices_independent` from active raw-step
soundness and its assembled clients.

The judgments still carry typing certificates for the unchanged declarative
rules: `ic_irrelevant` in singleton-case data and the relevance witness of
`dn_fix`'s typed recursive argument. These certificates support soundness;
operational disjointness uses the declaration lookup alone. No equivalence
with the earlier operational relations or normalization assumptions is
asserted. The optional legacy embedding now has an explicit relevant-iota
bridge, since a raw step need not supply a typed parameter/index spine;
active soundness proves its bridge from `type_Case` instead.

## Algorithmic conversion

[`PCUICAlgoConv.v`](pcuic/theories/Conversion/PCUICAlgoConv.v)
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
algorithmic conversion premise, avoiding the legacy principality premise.

`red_typed` stores typed sequences of the new raw weak-head steps.
It does not store declarative conversion witnesses. The judgments
reuse the legacy module's generic spine/list machinery, but contain no legacy
reduction or algorithmic conversion derivations. They are a relational
specification of an algorithm, not yet an executable total conversion checker.

## Soundness and initial completeness proofs

The progress notes below retain intermediate proof interfaces. The current
assembled theorems are described in [PLAN.md](PLAN.md): conversion boundary and
record telescopes are now supplied internally, and the old typing-gap records
have been removed. References below to those gaps describe the earlier stages.

### Soundness through term normalization certificates (2026-09-15)

This earlier assembly is
[`sound_from_normalization`](pcuic/theories/Conversion/PCUICAlgoConvNormalization.v).
It handles both `Conv` and `Cumul`, with these explicit premises:

| Premise | Status |
| --- | --- |
| `wf Σ` | Ambient well-formedness. |
| `DeepNormalizationIn Σ` | Unary normalization only; binary normalization was removed on 2026-09-18. |
| `IrrelevantCaseTestConsistent Σ` | Proved (2026-09-17) with no hypothesis, as a corollary of uniqueness of normal forms: `PCUICNormalDet.irrelevant_case_test_consistent`; the earlier route through the discriminator match and Property 1 is `PCUICCaseDiscriminator.irrelevant_case_test_consistent_of`. |
| `ctor_param_telescope` | Proved by `deep_ctor_param_telescope` under let-free parameters (2026-09-17). |
| `record_proj_telescope` | Proved by `deep_record_proj_telescope` under the stated let-free restrictions (2026-09-17). |

[`PCUICNormalReductionSound.v`](pcuic/theories/Conversion/PCUICNormalReductionSound.v)
proves `deep_normal_term_certificate`: an inhabitant's deep normalization
either establishes that its expected type is irrelevant, or provides a
weak-head reduct and declarative conversion at the **original** expected
type. In the latter case the proof transports the term-reduction certificate
back across the expected type's normalization certificate.

`deep_whred_typed_sound` then justifies a raw reduction sequence when both
endpoints are typed at the same type. Normalize both endpoints. If either
certificate establishes irrelevance, use proof irrelevance. Otherwise,
concatenate the raw sequence with the target's normalization and use
`deep_whnf_unique` to identify the two certified results. Compose their
declarative conversions. Local test consistency is used precisely by this
uniqueness argument.

`red_typed` already carries the two conversion boundaries, so
`reduction_sound_from_normalization` discharges the reduction premise
of the outer mutual proof. That proof now has the weaker interface
`ReductionSound`; the original `HeadSound` entry points remain
available as wrappers over the same algorithmic judgments and specification.

This assembly does not require `beta_obligation`, product-path injectivity,
`cumul_typing_gaps`, `iota_irrel_indices_independent`, or
`DeepTypeComparisonSound`. It does **not** prove those statements. In
particular, it assumes the target typing already present in the algorithm
and does not establish subject reduction for arbitrary raw steps.
Constructor injectivity is not an explicit input to this route; it is still
expected to be needed to prove the remaining consistency theorem. Thus this
is **not yet** soundness from the two intended assumptions alone.

### Canonical inductive parameters from normalization

[`PCUICNormalSpine.v`](pcuic/theories/Conversion/PCUICNormalSpine.v)
proves `deep_type_ind_spine`: an applied inductive cannot take a raw head
step or be a neutral, so its type normalization exposes a spine through
its declared arity. `deep_spine_subslet` reads the argument typings off a
known prefix of that telescope. It handles both the explicit deep let rule
and an operational zeta step, without requiring an assumption-only context.

`deep_ind_params_subslet_at` applies this extraction to a sorted inductive
application. With the existing typing-boundary theorem,
`deep_ind_params_subslet` proves the full `IndParamsStatement` from `wf Σ`
and `DeepNormalizationIn Σ` alone. No test consistency, constructor
injectivity, conversion-chain lemma, or specification-boundary premise is
used. This supplies the parameter-typing part of the record work; it does
not yet construct `ctor_param_telescope`, whose let cases also require
sortings of the remaining constructor body.

### Local head-step soundness route

[`PCUICAlgoConvSound.v`](pcuic/theories/Conversion/PCUICAlgoConvSound.v)
proves `impl_spec_all_of_red_sound` by mutual induction over all four
judgments, for both `Conv` and `Cumul`. The original `impl_spec_all`
and `impl_spec` entry points specialize it to local head-step
soundness. Their hypotheses remain explicit:

- `wf Σ`;
- `HeadSound Σ`: each well-typed **raw** head step is a
  declarative conversion at the same type;
- `ctor_param_telescope` and `record_proj_telescope`, the two declaration
  facts needed to walk the record constructor's parameters and fields.

[`PCUICAlgoConvRecord.v`](pcuic/theories/Conversion/PCUICAlgoConvRecord.v)
proves record-eta congruence from those two telescope facts. It derives
inductive-spine inversion from the existing typing-boundary theorem and proves
`prod_telescope_conv_spine`, including the let case. Application congruence
then uses the shared `cumul_spine_App` lemma. The former separate
`record_eta_ctor_spine` hypothesis is eliminated.

The shared `conv_spine` now has a `cs_let` constructor. It substitutes the
let body without consuming an argument, carrying a comparison of that exact
zeta redex and a sorting of the substituted type. The comparison uses the
spine's parameter `R`, so spines check it recursively with the 
algorithm. It is not a declarative-conversion oracle. `spine_let`
constructs this check from typing and a recursive reflexivity check of the
substituted type. Its proof uses expansion at a literal sort, which needs no
raw-step soundness. Spines may also stop at a let using `cs_nil`; their result
type records whether the let was traversed.

[`PCUICAlgoConvReduction.v`](pcuic/theories/Conversion/PCUICAlgoConvReduction.v)
proves `head_sound_gen` by induction on **typing**, including
`type_Cumul`. In the irrelevant-case clause it converts the actual deep
guard to the declarative guard and transports the case indices between the
reduction data and the typing derivation. This establishes raw-step soundness
at the assigned type, including types reached through conversion.

The assembled `sound_from_residues` theorem no longer takes
`HeadSound`. Besides `wf Σ`, its remaining premises are exactly:

| Premise | What remains to prove |
|---|---|
| `DeepTypeComparisonSound Σ` | Equal deep type normal forms imply declarative conversion, for all forms and dependent subderivations. |
| `beta_obligation Σ` | Derived from `TypedProductPathInjectivity Σ`; the certificate-based derivation below still needs uniqueness and specification boundary lemmas. |
| `iota_irrel_indices_independent Σ` | Transport both irrelevance and the return/branch guard between the index lists in those typings. |
| `ctor_param_telescope` | Constructor parameters are typed along the declared parameter telescope. |
| `record_proj_telescope` | The remaining constructor telescope has the instantiated projection types and ends at the record type. |

The first three premises are now discharged together in
[`PCUICAlgoConvInversion.v`](pcuic/theories/Conversion/PCUICAlgoConvInversion.v)
as `head_sound_closed`: `DeepTypeComparisonSound` is the type part of
`normal_derivation_to_conv`, beta follows from `chain_tProd_inj_deep`, and the
irrelevant iota residue, restated as `iota_irrel_indices_case` so that it also
receives the match's own side conditions, is `iota_irrel_indices_case_deep`
from uniqueness of types. So head-step soundness rests on normalization,
the typing gaps and the let-free telescopes (Property 1 and test consistency
are derived, see "Type-directed neutrals"); the
two record telescopes remain parameters of general soundness.
No legacy algorithmic soundness, completeness or type-independence theorem
is assumed for the new algorithm; declarative typing/conversion helpers are
reused.

[`PCUICAlgoConvBeta.v`](pcuic/theories/Conversion/PCUICAlgoConvBeta.v)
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
type**, including conversions above both the lambda and application.
Its one mathematical premise besides `wf Σ` is
`TypedProductPathInjectivity Σ`: product paths give a contravariant domain
path and a codomain path in the original binder context. The helper
`beta_of_component_paths` proves the transport from explicit component
paths without an injectivity hypothesis.

The new assemblies `head_sound_from_product_paths` and
`sound_from_product_paths` use that proof instead of assuming
`beta_obligation`. Their remaining premises are product-path injectivity and
the other five entries above. `red_typed_beta` also produces the
typed beta step from redex typing alone, under product-path
injectivity; reduct typing is no longer an extra input to this clause.

The beta argument alone does not establish product-path injectivity.
`typed_product_path_injectivity_of_chain` connects it to the existing
`chain_tProd_inj`, with `cumul_typing_gaps` needed to recover the target
sortings along its resulting component chains. Simply dropping this
decoration would add those typing gaps to the beta proof's assumptions.
`chain_product_injectivity_of_typed_paths` proves the converse bridge under
the same hypotheses, so these interfaces are interderivable once
specification conversion boundary is available.
The existing `PCUICInjectivity.chain_tProd_inj_of_inj`
additionally takes `Whred1CumulSpecAtStatement`, whose beta instance is the
very obligation being discharged here. Using that route to claim soundness
from just normalization and weak-head injectivity would therefore be circular.

The new `deep_type_whnf_certificate` in `PCUICNormalSound.v` extracts a
typed weak-head reduct and its declarative conversion directly from a deep
type derivation. `normalize_type_with_certificate` obtains one from
`DeepNormalizationIn`, without raw-step soundness or deep-comparison
soundness. [`PCUICNormalInjectivity.v`](pcuic/theories/Conversion/PCUICNormalInjectivity.v)
now defines `DeepTypeCtorInjStatement` over the active weak-head predicates.
Its four-way `deep_type_ctor_agree` retains the legacy interface's sort,
product, inductive and neutral conclusions. In particular, the product
conclusion is not strengthened with component typing premises. Inductives
use the let-aware spine, and the neutral clause accepts the new blocked
irrelevant matches. Legacy consumers retain `TypeCtorInjStatement`.
`certified_type_agreement`, `certified_product_injectivity` and
`certified_sort_injectivity` use the new interface and these certificates,
without the legacy raw-soundness premise.

### Product paths from certified normalization (2026-09-15)

[`PCUICAlgoConvInjectivity.v`](pcuic/theories/Conversion/PCUICAlgoConvInjectivity.v)
proves `deep_typed_product_path_injectivity`. Each conversion edge is
normalized at its own sort. `deep_chain_propagate` transports an invariant
between the resulting type-constructor agreements, retaining a typed
certificate at each intermediate vertex. The product invariant builds the
contravariant domain path and transports each codomain comparison into the
original binder context. No path is collapsed to a comparison at one sort.

Besides `wf Σ`, deep normalization and the new constructor-injectivity
interface, this proof has two explicit remaining premises:

- `TypeWhnfCertificateUnique Σ`: two certificates for the same type have
  the same weak-head result, even when their sorting indices differ.
  `type_whnf_certificate_unique_closed` now derives this from `wf Σ` alone:
  the local test consistency it used to take is itself a theorem,
  `Conversion/PCUICNormalDet.irrelevant_case_test_consistent`.
  Its use does not require arbitrary raw-step soundness or sort alignment.
- `cumul_typing_gaps Σ`: the existing premise of `cumulSpec0_typing`, used
  to obtain each edge's conversion boundaries and the component sortings needed
  for context transport. The circular discharge recorded in `TO_REVIEW.md`
  section 1b remains unresolved.

`sound_from_deep_injectivity` assembles the result with beta and
structural soundness. It additionally retains `DeepTypeComparisonSound`,
the irrelevant case-index obligation and the two record-telescope obligations.
This removes the legacy raw-reduction dependency from the product-path
route; it does **not** establish soundness from the two intended assumptions
alone. In particular, general deep comparison still needs a heterogeneous
mutual argument that handles independently chosen sorting universes, as
well as dependent applications, matches, projections and recursive blocks.

### Deep-comparison soundness, and why its pieces are shaped as they are

`deep_normal_comparison_sound` in
[`PCUICNormalSound.v`](pcuic/theories/Conversion/PCUICNormalSound.v) proves
`DeepNormalComparisonSound` outright: two deep normalizations of the same type
whose forms compare equal give a declarative conversion. The fragment that
approached it is gone. What follows records the choices inside the proof that
a reader of the file would otherwise have to reconstruct.

**Comparisons are read across a bridge.** Every clause is stated at
`normal_ctx_bridge`, not at one context, because a component of a node is
compared under the binders that node opens, and the two sides open them with
their own annotations. The bridge carries typings and conversions from the
right context to the left; `normal_ctx_bridge_ctx_inst` carries a telescope
walk the same way, since a walk is built from typings and nothing else.

**Why a node's rule sometimes carries more than its walks.** Three
normalization rules were decorated so that the congruence they answer to can
be built on each side: the two case rules and the irrelevant one carry the
side conditions and branch typings of `type_Case`, and the fix and cofix rules
carry the guard condition, the definitions' typings and the fixpoint check.
In each instance the rule's own typing premise is of the APPLICATION or of the
node, so no inversion of it recovers those, and a guard condition is
transportable along nothing.

**How the right side's block premises reach the left context.** They do not
travel across the bridge on their own. Instead `type_Fix` rebuilds the right
block's head on its own side, the bridge carries that TYPING over, and
`typing_fix_block` inverts it in the left context, through any change of type
the derivation ends with. `typing_cofix_block` is the same for a cofixpoint.

**Why the inductive congruence is used from left to right.**
`record_scrutinee_retype` relates the two record types by `cumul_Ind` starting
from the LEFT instance, because the rule concludes at the sort of the instance
it starts from, which is where `type_Ind` already sorts the left type. Taken
the other way it would land at the right instance's sort, and the two would
have to be identified across the instance comparison, which would need a
lemma of the shape `cmp_universe_instance … u v -> eq_sort Σ s@[u] s@[v]` that
the tree does not have.

**Why eta for unit is easy and eta for a record is not.** With no fields the
expansion is the constructor applied to the parameters alone and does not
mention the scrutinee, so the premise `cumul_η_record` asks for is
reflexivity. With fields the two expansions carry each side's own instance and
parameters on every projection node, and have to be realigned before the rule
applies. A tempting shortcut, deriving `t ≅ record_eta … t` on each side and
composing, does NOT work: `cumul_proj` wants both projection nodes typed at
one index, and `type_Proj` types a projection at a type depending on the
scrutinee, so supplying that premise needs the very conversion being proved.
This is the usual circularity of eta for dependent records, and it is why
`cumul_η_record` compares two GIVEN terms through their expansions rather than
equating one term with its own.

**The spine.** A spine walks its type through weak-head steps until it reaches
a product. Each step carries the conversion justifying its change of type, so
the composite is a retyping of the head, which is what
`normal_derivation_spine_inv` hands back beside the argument it consumes. The
separate `let` rule the walk used to have is gone: `dn_zeta` is the weak-head
step of a let, so that rule only repeated `dn_spine_step`, and repeated it
without those two premises.

### Deep-comparison fragments, superseded

The fragments this section used to list, and the lemmas that named them, are
gone: `deep_normal_comparison_sound` above covers every derivable form, so
the atomic, head and proof milestones it was built from have no consumers and
have been removed with the fragment itself. The paragraphs below describe
files that now live under `Legacy` and are not built.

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

[`PCUICAlgoConvCase.v`](pcuic/theories/Conversion/PCUICAlgoConvCase.v)
isolates two unproved properties of **deep type** normalization:
`DeepTypeComparisonSound` (equal forms imply declarative conversion) and
`DeepTypeComparisonComplete` (declarative conversion implies equal forms).
They are definitions used as local hypotheses, not global axioms.

- `iota_irrel_spec` proves the new irrelevant-iota clause at its
  natural result type under the soundness property. It applies the actual
  declarative rule, including the branch-context lift and projection order.
  The auxiliary `irrelevant_case_spec_data` carries predicate/branch typing
  premises; deriving those from case typing is not silently assumed.
- `iota_irrel_atomic_spec` proves this clause when both guard types
  normalize to sorts or variables, using the proved atomic comparison
  theorem. It needs no general deep-comparison or head-step soundness
  hypothesis. The raw-step theorem above obtains the predicate/branch typing
  premises from its induction on typing, rather than assuming this auxiliary
  record for every case.
- `iota_irrel_head_spec` extends that local result to opaque constants
  and unapplied inductive heads. `deep_red_type_comparison_sound` also lifts
  a comparison of reduced types back to their sources; the semantic
  regressions use it with the product clause to justify an irrelevant match
  whose guard types reduce to dependent products.
- `irrel_step_of_spec` derives the raw step from a declarative guard
  under the completeness property.
- `irrel_guard_false` rules out that declarative guard when the test
  fails, under completeness. The operational no-step result is now proved
  separately by `deep_whnf_nostep`, under `wf Σ` and local deep-test
  consistency.
- `decide_irrelevant_case_guard` decides the declarative guard from supplied
  finite normalization witnesses, conditionally on both properties.

[`PCUICAlgoConvComplete.v`](pcuic/theories/Conversion/PCUICAlgoConvComplete.v)
starts the other direction with proof irrelevance, function eta at weak-head
normal forms, re-indexing typed reductions, and expansion on either side.
`complete_iota_irrel` extends an algorithmic comparison of the reduct
to the original match when the declarative guard holds. It uses deep comparison
completeness and the expansion lemma's raw-step soundness hypothesis; typing
of the reduct remains an explicit premise pending subject reduction. These
are completeness **clauses**, not a full `cumulSpec0 -> conv_check`
theorem.

The full theorem is in
[`PCUICAlgoConvCompleteness.v`](pcuic/theories/Conversion/PCUICAlgoConvCompleteness.v):
`complete` proves `cumulSpec0 -> conv_check` by induction over
the deep normalization derivation of the left side, following Lennon-Bertrand
(FSCD 2025). It needs no separate reflexivity, symmetry or transitivity of
the algorithm. The movement of match contexts along a predicate conversion is
proved there (`case_contexts_conv`).

[`PCUICAlgoConvInversion.v`](pcuic/theories/Conversion/PCUICAlgoConvInversion.v)
proves the inversion properties 4 and 7 of that paper from normalization and
states `coincidence`, which pairs completeness with soundness. For this
Historically, `DeepNormalizationIn` had a binary field, `deep_conv_normalization_in` (removed on 2026-09-18): the two
sides of a declarative conversion normalize to normal forms equal under
`normal_form_eqb` (the artifact's `DeclToDn`). The converse direction, the
artifact's `toConv`, is proved as `normal_derivation_to_conv`: two derivations
with equal normal forms have declaratively related subjects, in any context
the left one is below, without Property 1 or uniqueness of types (see
"Type-directed neutrals" below). The remaining
hypotheses of `coincidence` are named in `TO_REVIEW.md` (section 1-):
normalization, the typing gaps, and let-free and record telescopes; Property 1
is derived (`deep_type_ctor_inj`). Uniqueness of
types (`DeepTypeAgree`, `DeepProofAgree`) is proved in
[`PCUICDeepTypeJoin.v`](pcuic/theories/Conversion/PCUICDeepTypeJoin.v), which
instantiates the chain statements of `PCUICTypeJoin.v` with deep weak head
normal forms.

No new axiom or admitted proof is introduced. `Print Assumptions` reports
inherited Rocq primitive assumptions, `guard_checking`, and, for proofs using
global the typing boundary or context conversion, the existing `guard_checking_correct`
axiom. Open mathematical obligations remain visible theorem parameters;
they are not discharged by this axiom audit.

## Metatheory migration

The previous weak-head presentation and its proofs have moved unchanged
(apart from a status comment) to `PCUICWeakHead.v`. Existing algorithmic
conversion and injectivity developments import that module explicitly. The
new `PCUICAlgoConv*` modules are the active migration path; the old
proofs are not proofs about these new judgments.

In particular, the next metatheory step must address:

1. Discharge test consistency and the two record-telescope premises of
   `sound_from_normalization`. The original local head-step route
   remains available with its separate beta, case-index and deep-comparison
   obligations. Subject reduction remains needed for completeness and total
   checking; typed-sequence soundness does not prove it.
2. Uniqueness of deep comparison forms modulo universe constraints and
   consistency of repeated deep tests with different typing data. Raw-step
   determinism now needs only `wf Σ`; no-step and weak-head uniqueness
   additionally require this local test-consistency lemma. Full relevance
   exclusivity remains open but is no longer on this dependency path.
3. Stability under **injective** renamings: identifying variables may turn
   unequal normal forms into equal ones, so arbitrary-renaming stability is
   false for the stuck-match test.
4. Historical status before 2026-09-18: Property 1 (`DeepTypeCtorInjStatement`) was derived from the binary
   field (`deep_type_ctor_inj`): the spines record their domain and
   codomain type normal forms and `toConv` does not use it. The remaining
   hypotheses of `coincidence` are normalization, the typing gaps
   and the let-free and record telescopes.
   `HeadSound` is proved as `head_sound_closed`.
5. Migration of progress, total checking, and the remaining injectivity
   consequences off the legacy presentation. The generic spine traverses
   lets now; older substitution lemmas restricted to assumption contexts
   still need separate treatment of definition entries.

The old accessibility-based `NormalizationIn` remains attached to the legacy
development. No implication between it and `DeepNormalizationIn` is asserted.

## Validation

`PCUICNormalTests.v` contains checked examples covering the two local
decision outcomes, computation on a proof variable, differences below a
product head, relevance, universe constraints, proof erasure, and the
normalized-type boundary through reduction, eta and neutral embedding.
A sort-normalization example distinguishes the term normal form from the
normal form of its expected universe. The match examples take typed
singleton-case data and deep type-normalization witnesses; they do not
construct a closed global environment or assume the deferred conversion
theorem. The injectivity regressions exercise the new neutral agreement on
a blocked beta-redex proof and rule out product/sort agreement.
Further regressions check that equivalent universe expressions preserve a
failed test, two successful match tests compute the same reduct, and a
fixpoint with a reducible irrelevant argument cannot step. The blocked
beta-proof match regression uses the new no-step theorem with its explicit
environment well-formedness and test-consistency premises. Further tests
check recursive argument lookup through a let-bound type alias, independent
of the function's own relevance, and missing-fixpoint lookup failure.

`PCUICAlgoConvTests.v` adds five checked examples: ordinary beta without
deep normalization, proof comparison before beta reduction, positive testing
on a proof variable, a blocked beta-redex proof, and neutral comparison of two
blocked matches without comparing their proof scrutinees as neutrals. These
also use explicit typing data and recursive comparison premises.

`PCUICAlgoConvSoundTests.v` adds five semantic regressions: comparison
of universe-equal atomic type outputs, function eta from deeply normalized
variable bodies at a dependent codomain, erasure of a beta-redex proof,
irrelevant iota on a proof variable with a variable guard normal form, and
application congruence through a let-containing telescope. None takes
`HeadSound`, `DeepTypeComparisonSound`, or a record-telescope hypothesis.
The match example supplies the explicit predicate and branch typing data.

Six further semantic regressions cover opaque constants, an inductive guard
on a proof-variable match, a guard reducing to dependent products in
different binder contexts, the corrected deep projection typing boundary,
source typing after a change of expected type, and eta comparison at
different product types. These also use explicit finite derivations and
typing data, without general soundness assumptions or a normalization
instance. The product and eta examples exercise the sorting constraints of
the proved clauses explicitly.

`PCUICAlgoConvBetaTests.v` contains four regressions. An identity redex
changes both the argument's assigned domain and the result type; a beta
result crosses two conversion steps with independent sorting indices; and
an arbitrary assigned redex produces a typed step and its declarative
conversion. The first two supply finite component conversions and need no
injectivity assumption. The third explicitly assumes product-path
injectivity, but does not assume typing of the contractum. The fourth uses
the new certificate-based path theorem across two changes of the lambda's
assigned product type, through an arbitrary intermediate type. Its
certificate uniqueness is derived from local test consistency and `wf Σ`;
those premises and the specification-boundary premise
remain explicit.

`PCUICAlgoConvSpineTests.v` checks leading, intermediate and trailing lets.
The leading alias is consumed by declarative application congruence; the
intermediate alias follows an argument substitution; the trailing alias is
traversed by the actual comparison relation with no arguments left.
These tests construct zeta comparisons from typing, without normalization,
injectivity or general soundness assumptions.

`PCUICAlgoConvNormalizationTests.v` checks typed beta reduction at an
arbitrary assigned type, irrelevant-case reduction without the index-transport
or comparator-soundness premises, the exact remaining premises of the `Cumul`
assembly, and parameter extraction through a let-bound type alias. The first
three use normalization and local test consistency explicitly; the alias
example uses a finite argument normalization only.

The full repository build, including these examples, passes with:

```sh
opam exec --switch=rocq-dev -- make -j4 all
```

The 2026-09-15 compiler audit also checked the full types and
`Print Assumptions` of the telescope helpers, certified agreement,
product-path theorem, soundness assembly and new regressions. The path and
soundness theorem parameters are exactly the ones listed above. Their
global assumptions are the existing primitive-library facts and guard
checker assumptions; no new global axiom or admission was introduced.
`Print Assumptions` alone does not report universally quantified theorem
premises, which is why both checks are needed.

The term-certificate soundness audit also checked the full signatures and
`Print Assumptions` of `deep_normal_term_certificate`,
`deep_whred_typed_sound`, `deep_ind_params_subslet`, and
`sound_from_normalization`, together with the new regressions. The
assembly has exactly the five premises in the current table above, including
ambient well-formedness and normalization. The global-axiom audit reports
only the existing primitive-library and guard-checker assumptions.

After removing cumulativity, the full repository build passes with
`opam exec --switch=rocq-dev -- make -k -j8 all`. A compiler audit checks the
revised `type_Cumul`, `cumul_Cumul`, and `cumul_Sort` signatures, the
`cumulSpec0_change_pb` proof, both conversion regressions, and
`sound_from_normalization`. The signature and global-assumption checks
confirm that no new axiom or admission was introduced; the general
`IrrelevantCaseTestConsistent` premise was explicit at that point and is
proved since 2026-09-17.

The fixpoint-spine repair is checked by the full repository build and a
compiler signature/assumption audit of `dn_neutral_app`,
`normal_derivation_fix_form`, the two application-form exclusion lemmas,
`overlap_type_app_form_impossible`, `overlap_type_normal_form`, and
`irrelevant_case_fix_regression`.
The structural invariant and exclusions need no metatheory premise. The
closed case regression retains only well-formedness and the two declaration
premises. No new axiom or admission is introduced.

## What the artifact does differently (2026-09-15)

Read against
[`DecideConv/theories/UnaryNormalization.v`](https://anonymous.4open.science/api/repo/artifact-popl-27-artificial-rainbow-2030/file/DecideConv/theories/UnaryNormalization.v).
Its deep-normalization-guarded former is the explicit cast `tConvert s A B x`
rather than a singleton match, so the rules are not in one-to-one
correspondence with `dn_iota_irrel`; three differences are worth recording
before any of them is adopted.

**The guard is propositional equality, because the syntax is annotated.** The
artifact writes `nty Γ A nfA s ⇓`, `nty Γ B nfB s ⇓` and `nfA = nfB`, with no
comparator anywhere, and its neutral rules `WhConvert`, `WhCast` and
`WhTransp` write `nfA <> nfB`. It can do that because its terms carry their
annotations (`tApp sDom Dom Cod f a`, `tPi sDom Dom Cod`, `tConvert s A B x`),
so a normal form is a function of the term. PCUIC's syntax is unannotated and
a deep normal form is synthesized from a typing derivation, which is why
`normal_form_eqb` compares universes modulo the ambient constraints instead.
That difference is not incidental and the comparator should stay.

**The shape rules at coinciding rigid types carry NO normalization premise.**
`ConvertRedEmpty`, `ConvertRedNat` and `ConvertRedU` are

```text
Γ ⊢ tConvert s tEmpty tEmpty x ↝ x
Γ ⊢ tConvert s tNat   tNat   x ↝ x
Γ ⊢ tConvert sType (tU s) (tU s) x ↝ x
```

with no `nty` hypotheses at all. Only the formers whose annotations may differ,
`ConvertRedPi`, `ConvertRedIdType` and `ConvertRedId`, carry the two witnesses
and the shared normal form. `ConvertRedNe` likewise fires on two guard types
that are the SAME neutral, with `ne` derivations rather than `nty` ones.

So in the artifact the reduction can fire without any normalization instance
in the cases where the two guard types coincide cheaply, and needs the
instance only where they do not. `dn_iota_irrel` asks for two full `deep_type`
derivations unconditionally, so in PCUIC every irrelevant match needs
`DeepNormalizationIn` even when its two guard types are literally the same
term. A witness-free rule for that case would be a strict extension of the
step relation, not a reformulation, so it is recorded here rather than taken.

**The congruences are guarded by the same equality.** `ConvertCong1` and
`ConvertCong2` reduce `A`, then `B`, each under `nfA = nfB`, and
`ConvertCong2` additionally requires `whnf Γ A`, which fixes the order and so
keeps the relation deterministic. PCUIC needs no counterpart: the two guard
types are reduced inside the `deep_type` derivations that `dn_iota_irrel`
already carries, since a `deep_type` begins with `dn_red_type`.
