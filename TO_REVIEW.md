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
proved from typed product-path injectivity. The new soundness assembly has
that premise and the other five residues; deriving path injectivity from the
intended weak-head injectivity assumption is still open. Deep normalization
now supplies certified typed weak-head reducts, with product/sort injectivity
proved for single comparisons between them without raw-step soundness.
General deep comparison and hybrid completeness remain open. The linked note
records the dependency loop that prevents claiming full soundness yet.
No new global axiom or admission is introduced.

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

### 1a. `cd_Ind` walks a telescope that may contain let-ins (141)

`conv_spine` has NO let step: its only cons rule requires the head to be a
`tProd`. `cd_Ind` walks `idecl.(ind_type)@[u]`, which by `ind_arity_eq` is
`it_mkProd_or_LetIn (ind_params ,,, ind_indices) (tSort _)`, and in PCUIC those
telescopes may contain `vdef` entries. So `cd_Ind` relates two applied
inductives only when the spine stops before the first let, and an inductive
whose PARAMETERS begin with a let can be compared only at the empty spine.

Either the rule should zeta-reduce the declared type before walking it, or
`conv_spine` should gain a let step mirroring `arity_spine_def`. The second is
the smaller change and matches what `arity_spine` already does. Nothing in the
development trips on this today, but the rule as written is weaker than
intended. **Flagged rather than changed, since it is a change to the
specification.**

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
`Conversion/PCUICNormalBridge.v` locates why. Of the thirty two rules of the
new presentation's weak head fragment, **twenty eight map onto their legacy
counterpart by `econstructor`**; four do not, and all four make the NEW
relation derive strictly more:

- `dn_iota_irrel` fires when two deep type normal forms are EQUAL, where the
  legacy `wh_iota_irrel` fires on a constructor spine. Identifying the two is
  the equi-normalization theorem `deep-normalization.md` defers.
- `dn_whne_fix_irrel` drops the legacy premise that the recursive argument be
  a weak head normal form.
- `dn_whne_case_irrel` makes a case neutral when the same test answers
  `false`; the legacy rule can only do so when the scrutinee is neutral.
- `dn_whne_case_empty` has no legacy counterpart at all.

**So a weak head normal form produced by `DeepNormalizationIn` need not be a
legacy `whnf`**, and migrating the legacy consumers is not a renaming: the
predicate they are stated over has changed. The converse embedding fails more
mildly, because the new rules carry typing premises the legacy ones do not.

**What is worth having and is not done.** `dn_red_type` packages the weak head
reduction, the `whnf` AND the conversion `A ≤S[Conv] A' : tSort s`. So
`DeepNormalizationIn` delivers in one assumption what the legacy side gets
from `NormalizationIn`, the five progress residues of
`Conversion/PCUICNoBlock.v` and (O2) together. Stating `WhnfOfStatement` over
the NEW `whnf` and proving it from the class is a short step, and it is the
one that would move the twelve statements of `PCUICInjectivity.v` off the
legacy presentation.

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
