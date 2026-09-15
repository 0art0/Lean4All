# Spec changes awaiting review

**2026-09-14: deep normalization.** The correction for irrelevant matches now
has a mutual presentation in `Conversion/PCUICNormal.v`; see
[`deep-normalization.md`](deep-normalization.md). Its local decision is proved
over deep-normalization witnesses. `PCUICAlgoConvHybrid*` now starts the
algorithmic-conversion migration: weak-head comparison with deep tests only
for irrelevant matches, conditional soundness, and initial completeness
clauses. The previous presentation and its existing consumers
now explicitly use `PCUICNormalLegacy.v`. The inventory below describes that
legacy development; its proofs have not been transferred to the new relation.

The normalization interface now separates types from terms, with both a term
normal form and a type normal form in term judgments, following the artifact.
The structural boundary lemmas for these judgments are proved. Hybrid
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
`hybrid_sound_from_deep_injectivity`; it also retains the four deep-comparison,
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
General deep comparison and hybrid completeness remain open. The linked note
records the remaining premises and the circular legacy route avoided here.
No new global axiom or admission is introduced.

**2026-09-15: the legacy weak-head reduction adopts the deep guard.**
`PCUICNormalLegacy.wh_iota_irrel` was rebuilt on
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
  `PCUICNoBlock` decides it from the typing through the new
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

*Context change is now a theorem.* `DeepTypeContextChange`, parked the same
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
lemmas moved from `PCUICNormalLegacy` down into `PCUICNormal`, and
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

### 1a. Let traversal in `conv_spine`, repaired 2026-09-15 (141)

`cd_Ind` and `hcd_Ind` walk declared telescopes that may contain `vdef`
entries. The shared `conv_spine` now has `cs_let`: it substitutes the body,
consumes no argument, compares the exact zeta redex using the parameter
relation `R`, and carries the target sorting needed for type transport.
For hybrid spines that comparison is a recursive algorithmic check.
`hybrid_spine_let` constructs it from typing and reflexivity of the
substituted type, without general raw-step soundness.

Generic mapping, renaming, length and application-congruence proofs are
updated. `prod_telescope_conv_spine` also makes the record-eta proof use this
shared relation. Regressions cover leading, intermediate and trailing lets.
This repairs traversal; it does not remove the assumption-context
restrictions in older substitution lemmas, which have separate reasons.

### 1b. The `cumul_typing_gaps` circularity (179)

`cumul_typing_gaps` has `gaps_branch_spine : branch_spine_subst_stmt Σ` as a
field, and `Conversion/PCUICChainProdInj.branch_spine_subst_of` proves that
statement FROM the record. That is circularity of discharge, the one kind Rocq
cannot see. The theorem is a genuine conditional theorem and it compiles, but
it does not close the gap.

The dependence is not diffuse: every use of `gaps` there, all fifteen, is one
use of `PCUICCumulTyping.cumulSpec0_typing`, whose `cumul_iota` case is where
`gaps_branch_spine` is consumed. In increasing order of ambition: take
`cumulSpec0_typing` itself as the hypothesis rather than the whole record;
prove the restricted form of it that the conversions built there actually need,
none of which is built by `cumul_iota`; or remove `branch_spine_subst_stmt`
from the record altogether.

### 1c. `no_junk_at_ind` is false as stated (186, 187)

`Conversion/PCUICNoBlock.no_junk_at_ind` is guarded by `ind_junk t`, which
reads the HEAD of `t`. So it holds of `tApp (tLambda na A b) a`, and a beta
redex is well typed at an inductive type in any environment that declares one.

The repair is one premise, `whnf Σ Γ t`, and it is the right one: a redex is
not a normal form. Nothing downstream is lost, since the four shapes that file
applies the statement at are all weak head normal forms, and all four are now
proved (`PCUICInjectivity.no_junk_at_whnf_ind`). **The statement itself should
be amended where it stands.**

### 1d. Premises that are redundant once presupposition is proved

`typing Σ Γ B (tSort s)` in `cumul_Cumul`, the left-side typing premise in
`cumul_Ind` and `cumul_Construct`, and the `consistent_instance_ext … u'` of
entry 3d below. Each exists only because `cumulSpec0_typing` could not be
appealed to when the rule was written. It is proved now, modulo 1b. **Worth a
sweep, left in place for a later pass.**

### 1e. Primed-binder premises for `cumul_Lambda` and `cumul_LetIn`

Adding `lift_typing … (j_vass_s na' ty' s)` would remove the relevance
obligation for the primed binder, but the right halves still need context
conversion and a `tProd`/`tLetIn` congruence regardless, so it closes nothing
now while genuinely weakening the relation. **Decided against; revisit if it
becomes the only remaining gap.**

### 1f. The two weak head presentations are not the same relation

`PCUICSN.v` says no implication has been established between
`NormalizationIn` and `DeepNormalizationIn`.
`Conversion/PCUICNormalBridge.v` gives a conditional rule-by-rule translation.
Four clauses require extra hypotheses; these are not proved embeddings:

- `dn_iota_irrel` fires when two deep type normal forms are EQUAL, where the
  legacy `wh_iota_irrel` fires on a constructor spine. Even proving that the
  deep test matches declarative conversion would not supply that constructor
  shape: the new rule can fire on a proof variable.
- `dn_whne_fix_irrel` drops the legacy premise that the recursive argument be
  a weak head normal form.
- `dn_whne_case_irrel` makes a case neutral when the same test answers
  `false`; the legacy rule can only do so when the scrutinee is neutral.
- `dn_whne_case_empty` has no legacy counterpart at all.

**So a weak head normal form produced by `DeepNormalizationIn` need not be a
legacy `whnf`**, and migrating the legacy consumers is not a renaming. The
new presentation also restricts ordinary case reduction to relevant
scrutinees; the two reduction relations are not related by simple inclusion.

**Migration now in place.** `normalize_type_with_certificate` extracts
typed weak-head results and their declarative conversions from
`DeepNormalizationIn`. `DeepTypeCtorInjStatement` and
`certified_type_agreement` use the new predicates, including their neutral
cases. `deep_typed_product_path_injectivity` propagates these agreements
along whole paths. Its uniqueness premise now has a producer from relevance
exclusivity and local deep-test consistency; these and the boundary debt
remain explicit. In particular, deep-test consistency is still open, and
the remaining legacy injectivity consequences have not all been migrated.

### 1g. A third observation on `cumul_iota_irrel`, not a defect

`make_projections` pairs `p.(pcontext)`, the PREDICATE context, with a return
type drawn from `cbty.1`, the BRANCH context. It passes the openness check only
because the shift `#|pcontext|` is added, making the predicate weaker, never
because the two contexts agree. **No decision needed and nothing depends on
it**, but it concerns the same pairing of contexts as 3a's iota repairs.

---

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
- **Saturating `type_Proj` makes validity a THEOREM** (120), your idea.
  `type_Proj` gains the premise
  `Σ ;;; Γ |- subst0 (c :: List.rev args) pdecl.(proj_type)@[u] : tSort s`,
  and one rule suffices: no mutual induction is needed.
- **The presupposition principle** (116). A `cumulSpec0` rule may carry a
  typing premise for free exactly when no `type_*` rule has to be rebuilt into
  it by `Typing/PCUICUnivInstanceCongr.v`. `cumul_beta` and `cumul_zeta` are
  the positive case (117); `cumul_Lambda` and `cumul_LetIn` are the negative
  one and you asked for the change anyway (118).
- **`branch_spine_subst_stmt` takes the predicate, not a sort** (161, 162).

---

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
  which `type_App` carries precisely so that validity is not needed.
- **The two defects of `cumul_iota_irrel`** (7, 12), and with them
  `make_projections`; the let-free premise on the rule is gone.
- **`cumul_iota_irrel` carries its elimination premise** (131, 132),
  `forall s', is_allowed_elimination idecl.(ind_kelim) s'`, without which the
  third conjunct of `iota_irrel_rhs_stmt` looked refutable.
- **The redex and congruence rules carry their body's or codomain's sort**
  (117, 118, 119): `cumul_beta`, `cumul_zeta`, `cumul_Lambda`, `cumul_LetIn`,
  `cumul_Proj`. After these, no case of `cumulSpec0_typing` reads validity
  directly.
- **Positionwise instance comparison** in `cumul_Ind` and `cumul_Construct`
  (53), per decision 2.
- **A real gap: two cofixpoints were related by nothing** (65), repaired at the
  algorithmic layer (79); see 3d.

### 3b. `typing`

- `type_Prim` commented out (16).
- `type_Proj` saturated (120).

### 3c. Reduction

- **Two `PCUICReduction.v` defects fixed** (18). `red_iota_rel`'s first premise
  was a recursive reduction premise where `cumul_iota_rel` has a typing one.
- **`whred1`, a deterministic weak head reduction** (19), a sub-relation of
  `red1` that never reduces under a binder and from which at most one step is
  possible. `wh_iota` repaired (40); `wh_iota_irrel` added (59).

### 3d. The algorithmic conversion (new)

`Conversion/PCUICAlgoConv.v`, four judgements on the shape of `logrel-mltt`'s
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

## 4. The one assumption everything now rests on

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
(injectivity of the type constructors), **validity**, and **uniqueness of
types**". Two of those three have moved.

**Inversion is now assumed, once, and named.** `PCUICInjectivity.v` states
`TypeCtorInjStatement`: two weak head normal TYPES related at a sort index
agree on their head, in one of the four ways `WhnfTypeShapeStatement` allows.
That is Property 1 of Meven Lennon-Bertrand's "What Does It Take to Certify a
Conversion Checker?" (FSCD 2025), transported to a typed and oriented
conversion and to general inductive types. Logs 180 to 190 record the
transport and what follows from it.

**Validity's residue is closed.** `telescope_chain_app` is proved, and through
`PCUICValidityFull.ind_params_of_telescope_chain` so is `IndParamsStatement`,
which the 2026-09-09 inventory calls "validity's ONE remaining residue"
(`vgp`, `vg_ind_params`). It costs neither (O8) nor (O3) nor `letin_sort_inv`.

**Uniqueness of types is untouched.** `hRelUniq` / `RelSortUniqueStatement` is
where it was.

### What rests on the one assumption

Twelve named statements, all in `PCUICInjectivity.v`, over Property 1 together
with (O2), `WhnfOfStatement` (not a gap: it is `red_typed_to_whnf_whnf` of
`Conversion/PCUICNoBlock.v`), `relevance_exclusive` and `cumul_typing_gaps`:

`WhnfTypeShapeStatement`; `no_prod_chain_to_sort` and `no_lambda_at_sort`;
`arity_reach_not_sort`, hence `no_ctor_spine_type_at_sort`, (O4)'s `hConstr`
and `no_cofix_at_sort`; `telescope_chain_app` and `IndParamsStatement`;
`ind_arity_upto_not_sort` and `ind_arity_upto_tProd_inv`;
`ind_telescope_chain_ind`; `chain_rigid_not_tProd` and `chain_tProd_inj`;
`sort_chain_leq`; `no_sort_at_sProp`; `no_type_former_at_prod`; and the
REPAIR of `no_junk_at_ind`, which is false as stated.

`letin_sort_inv` is needed by none of this.

### Completeness of the hybrid conversion, 2026-09-15

`Conversion/PCUICAlgoConvHybridComplete.v` lists five open items: general
reflexivity, symmetry, transitivity, type transport and congruence.
`Conversion/PCUICAlgoConvHybridTrans.v` reduces two of them to the WHNF layer,
which is where the content is:

- **Transitivity** of the checking layer follows from `HybridWhnfTrans`,
  transitivity at the whnf layer. It needs no confluence and no
  normalisation. The legacy version of this argument worked because `cc_red`
  is the only rule of that layer; the hybrid layer has two, so the three cases
  involving `hcc_irrel` are new. They are not free: `hcc_irrel` concludes at
  `A` and needs both subjects typed AT `A`, while `hcc_red` exhibits them
  typed only at the whnf `B` of `A`. `hybrid_check_typed` closes that, by
  retyping along the conversion `HybridReductionSound` reads off the type's
  own reduction. So proof irrelevance costs one use of reduction soundness and
  nothing else, and `IrrelevantCaseTestConsistent` is used for exactly one
  thing: that the type and the middle term have at most one weak head normal
  form.
- **Symmetry** of the checking layer follows from `HybridWhnfSym` and costs
  none of the three: `hcc_irrel` is symmetric on the nose and `hcc_red` is
  symmetric as soon as the whnf layer is, the two reductions changing places.
  Unlike transitivity it has nothing to identify.

Reflexivity is not reduced this way, and the reason is worth recording: the
`hcc_red` it would have to build needs a typed reduction to a weak head normal
form, so it needs subject reduction, which the note beside
`hybrid_complete_iota_irrel` already flags as the pending premise there.

### Where the frontier is now

**(O8), and it is not reachable from Property 1.** Log 185 says why, and
the shape of what is missing matches the reference exactly: Property 1 is the
head DISPATCH of the `conv_whnf` step, and the three branches it dispatches to
need three further things, each of which that paper lists separately from
Property 1.

1. The **recursion** at `cd_Prod`, which is not structural: the components
   are subterms of the NORMAL FORMS, not of the subjects. **A correction to
   log 185 here.** That entry says the measure for it cannot be built
   from `Acc (cored Σ Γ)` and that upstream's position order is needed. That
   is wrong, and this tree already had the right measure written down: the
   note on `AlgoReflStatement` in `Conversion/PCUICOpenStatements.v` gives it,
   for the same recursion, as the lexicographic pair

       (the ordinal height of `Acc (cored Σ Γ) t`,  size t)

   which works because normalising takes at least one `whred1` step, hence a
   `red1` step, hence strictly decreases the first component, while passing to
   a strict subterm leaves it no larger (`red1` is a congruence, so a
   reduction out of the subterm lifts to one out of the whole of the same
   length) and strictly decreases the second. So this branch does not want a
   measure. It wants the recursion built over that measure, which is the same
   recursion `AlgoReflStatement` stands for, and which that note says is
   blocked on INVERSION OF TYPING at a weak head normal form rather than on
   termination.
2. **(O8) for TERMS** at `cd_Ind`'s argument spine, so the restriction to
   types is not self-contained.
3. **Completeness of neutral comparison** at `cd_ne_type`, the reference's
   Property 7.

**And the `gaps` circularity of 1b above**, which is unchanged: every
result above takes `cumul_typing_gaps`, and `cumulSpec0_typing` is what all of
them use it for.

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

- `vgp`, called there "validity's ONE remaining residue": **CLOSED**. It is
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
  statement is proved. The four shapes `Conversion/PCUICNoBlock.v` applies it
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
