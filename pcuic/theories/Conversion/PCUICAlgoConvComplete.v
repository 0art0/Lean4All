(* Distributed under the terms of the MIT license. *)
(** * (O8) Completeness: the specification is contained in the algorithm.

    [SpecImpliesAlgoStatement] of PCUICAlgoConv.v.  This is the hard direction
    of (O9), and the file is organised so that what it costs is visible rather
    than hidden inside one large induction.

    ** The shape of every case

    Every algorithmic derivation is a [cc_red], so every case of the induction
    has to produce weak head normal forms of the TYPE and of BOTH terms before
    it can say anything.  Weak head normalisation is therefore the first thing
    this file needs, and it DERIVES it rather than assuming it: [hWhnfOf]
    below is [red_typed_to_whnf_whnf] of Conversion/PCUICNoBlock.v applied to
    [NormalizationIn] and to the five progress residues that file names, which
    are what the section takes instead.  Conversion/PCUICAlgoConvSym.v's
    [whnf_of] is the same one line over the same five.

    ** The three groups of rules

    The 29 rules of [cumulSpec0] fall into three groups, and the groups need
    quite different things.

    - The ten REDUCTION rules ([cumul_beta] through [cumul_proj]) are all head
      redexes, so each of them is one step of the deterministic strategy.
      Section 1 proves once and for all that a strategy step is an
      algorithmic conversion, and every one of the ten then closes by exhibiting
      its redex as a [whred1] step.  This group costs REFLEXIVITY at the
      shared weak head normal form, which is [AlgoReflStatement] of section 0,
      and nothing else.

    - The CONGRUENCE rules split.  [cumul_Sort] and [cumul_Prod] have a
      matching algorithmic rule whose premises are the same ones, and they
      close directly.  [cumul_Ind] and [cumul_Construct] compare no argument
      spine, so their algorithmic counterparts are reached at the EMPTY spine,
      which closes [cumul_Construct] outright and leaves [cumul_Ind] closed
      only when the declared arity is a sort.  Section 6 says what the other
      case costs.  [cumul_App], [cumul_Case],
      [cumul_Proj], [cumul_Fix], [cumul_CoFix] and [cumul_Const] do NOT: the
      algorithm has no congruence for them at the whnf layer, only the neutral
      rules, which demand that both sides be neutral.  A specification
      congruence carries no such premise, so these cases have to case on
      whether the term is neutral or steps, and in the stepping case they need
      transitivity.  [cumul_Lambda] and [cumul_LetIn] are the two the
      algorithm answers by REDUCING instead, one step on each side, so they
      need no transitivity either; section 3d does both.

    - The four STRUCTURAL rules are [cumul_Refl] (which IS
      [AlgoReflStatement] of section 0), [cumul_Cumul] (which is (O4)),
      [cumul_Sym] (which is (O5)) and [cumul_Trans].  Transitivity looks like
      the one genuinely hard input, since transitivity of an algorithmic
      relation normally needs confluence of [red1] and Newman's lemma.
      Section 4 shows it is not needed here: [cc_red] is the only rule of
      the checking layer, so two composable derivations reduce the same type
      and the same
      middle term to weak head normal form, and [whnf_unique], which rests on
      [whred1_det] alone, makes those normal forms equal.  Transitivity of the
      checking layer therefore follows from transitivity at the WHNF layer,
      with no confluence and no normalisation in the argument.  That is what
      the deterministic strategy buys.

    Nothing in this file is [admit]ted.  What is not proved is a named
    hypothesis of the section, and the list of them IS the remaining cost of
    (O8). *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality
     PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICClosedTyp PCUICGlobalEnv
     PCUICWfUniverses PCUICSN.
(** [PCUICNormal] first: both it and [PCUICNormalLegacy] define [whnf],
    [whne] and [whred1], and this file is about the LEGACY ones. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal PCUICNormalCaseRelevance.
From MetaRocq.PCUIC Require Import PCUICNormalLegacy PCUICCumulTyping PCUICIotaTyping
     PCUICNoBlock
     PCUICAlgoConv PCUICAlgoConvProps PCUICWhnfProgress PCUICTypeShape PCUICWhnfTypeShape PCUICAlgoConvRename
     PCUICSortRelevance PCUICAlgoConvType PCUICRecordEta PCUICAlgoConvEta
     PCUICSigmaCalculus PCUICWeakeningTyp PCUICValidity
     PCUICValidityFull PCUICAlgoConvSound
     PCUICOpenStatements PCUICSoundnessOf
     PCUICValidityProj PCUICWhredSR
     PCUICIndSpine.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Completeness.
Context {cf : checker_flags} {no : normalizing_flags}
        {Σ : global_env_ext} {wfΣ : wf Σ} {normΣ : NormalizationIn Σ}
        {hrel : relevance_exclusive Σ}.

(** The twelve obligations [cumulSpec0_typing] of PCUICCumulTyping.v rests on.
    They are what the section takes instead of [SpecTypedStatement]: that
    statement IS the conclusion of [cumulSpec0_typing], so taking the record
    the theorem needs and applying it is better than restating it. *)
Context (gaps : cumul_typing_gaps Σ).

(** (O2)'s three gaps other than validity, each documented where it is
    defined in Conversion/PCUICAlgoConvSound.v. *)
Context (hBeta : beta_obligation Σ)
        (hIotaIdx : iota_irrel_indices_independent Σ).

(** The deep-layer hypotheses the irrelevant match brings: consistency of the
    test (which separates [wh_iota_irrel] from [whne_tCase_irrel]), its
    soundness for the declarative conversion, and its transport along a
    context change and along a renaming.  See
    Conversion/PCUICNormalLegacy.v. *)
Context (hTest : IrrelevantCaseTestConsistent Σ)
        (hDeepSound : DeepTypeComparisonSound Σ)
        (hDCR : DeepCaseDataRename Σ).

(** (O1) at [whred1] is NOT assumed: Conversion/PCUICWhredSR.v proves it from
    exactly the four hypotheses just above, so it is derived.  Assuming it
    instead would make every result below look as though it rested on subject
    reduction in its own right, when it rests on [gaps], [hBeta], [hRelIdx]
    and [hIotaIdx] and on nothing else. *)
Let hSR : whred1_subject_reduction (Σ := Σ) :=
  @whred1_sr_from_named_debt cf Σ wfΣ gaps hBeta hIotaIdx hDeepSound.

(** (O2), which [retype_along_red] consumes to move a term along the type's
    reduction. *)
Context (hO2 : @Whred1CumulSpecStatement cf).

(** The five progress residues of Conversion/PCUICNoBlock.v, which is what
    weak head normalisation actually costs.  They are what the section takes
    instead of [WhnfOfStatement]: that statement IS the conclusion of
    [red_typed_to_whnf_whnf] there, and that theorem rests on these five and
    on (O1) at [whred1], which this section already has as [hSR]. *)
Context (hProd : no_type_former_at_prod Σ)
        (hInd : no_junk_at_ind Σ)
        (hCase : case_ctor_fires Σ)
        (hCaseIrrel : case_irrel_fires Σ)
        (hProj : proj_ctor_fires Σ)
        (hFix : fix_fires Σ)
        (hFixRel : fix_relevance_defined Σ).

(** The two directions of the relevance bridge the rules now need: [wh_iota]
    reads relevance off the declaration, so mapping a strategy step into
    [red1] rebuilds the semantic certificate; and [wh_fix] carries the
    operational selector, which completeness has to read off the semantic
    certificate [cumul_fix] carries. *)
Context (hIndRel : ind_relevance_certificate Σ)
        (hFixRelOf : fix_relevance_certificate Σ).

(** [WhnfOfStatement] of Conversion/PCUICOpenStatements.v, PROVED here rather
    than assumed.  Conversion/PCUICAlgoConvSym.v's [whnf_of] is the same one
    line, so the two files derive it from the same theorem. *)
Let hWhnfOf : WhnfOfStatement Σ :=
  fun Γ A t => @red_typed_to_whnf_whnf cf no Σ wfΣ normΣ
                 hProd hInd hCase hCaseIrrel hProj hFix hFixRel hSR hDeepSound
                 hIndRel Γ A t.

(** [SpecTypedStatement] of Conversion/PCUICOpenStatements.v, PROVED here
    rather than assumed. *)
Let hSpecTyped : SpecTypedStatement Σ :=
  fun Γ pb t u A h => cumulSpec0_typing Σ wfΣ gaps Γ pb t u A h.

(** What VALIDITY costs here.  [PCUICValidityFull.validity_global_of] proves
    validity by an induction with [isType] as its predicate, filling all five
    global head cases; the only residue is [telescope_chain_app], one
    application step down a telescope over a rigid codomain, which is
    injectivity of [tProd] for the typed conversion.
    Conversion/PCUICTypeShape.v and PCUICConstructSpine.v park the same fact at
    other codomains.  The sort of a PROJECTION's instantiated type, which a
    file that BUILDS a projection comparison at a new universe instance and
    parameter spine has to produce (here [refl_ne_proj] and [complete_Proj]),
    is [PCUICRecordEta.validity_proj_of_telescopes], from the two telescope
    facts below and validity. *)

(** Validity, in the form PCUICValidity.v takes it: the global-head residue
    [validity_global], from which [validity_sort] gives a sorting of any type
    that types something. *)
Let gv : validity_global Σ := @validity_global_of cf Σ wfΣ.

(** [ValidSortStatement] of Conversion/PCUICOpenStatements.v, PROVED here
    rather than assumed.  [validity_sort] gives one field more than the
    statement asks for, the well-formedness of the sort, which is dropped. *)
Let hValid : ValidSortStatement Σ.
Proof.
  intros Γ t T ht.
  destruct (validity_sort (wfΣ := wfΣ) gv ht) as (s & hs & _).
  exact (s; hs).
Defined.


(** A sort is never of type [sProp]; [no_sort_at_sProp] of
    Conversion/PCUICSortRelevance.v. *)
(** PROVED in PCUICInjectivity.v as [no_sort_at_sProp_of_inj], over the
    injectivity of the type constructors. *)
Context (hSort : @no_sort_at_sProp cf Σ).

(** (O4) is PROVED, as [conv_type_conv] of Conversion/PCUICAlgoConvType.v.
    What follows is that theorem's own hypotheses, so that this file can apply
    it instead of restating its conclusion.  Every one of them is a statement
    the development already assumes somewhere else. *)

(** The relevance of the sort a type is typed at does not depend on which
    sorting derivation is used. *)
Context (hRelUniq : RelSortUniqueStatement Σ).

(** The ONE residue that both "a constructor spine is not a type" and "a bare
    cofixpoint is not a type" reduce to; [arity_reach_not_sort] of
    PCUICRecordEta.v, section 4.

    PROVED in PCUICInjectivity.v, as [arity_reach_not_sort_of_inj], over the
    injectivity of the type constructors (Property 1 of Meven Lennon-Bertrand,
    FSCD 2025).  It stays a [Context] here because that file is downstream. *)
Context (hArityReach : @arity_reach_not_sort cf Σ).

(** (O3) at the two checking layers is PROVED, as [algo_impl_spec_check_of]
    and [algo_impl_spec_whnf_of] of Conversion/PCUICSoundnessOf.v, which read
    the first two projections off [algo_impl_spec_all] of
    Conversion/PCUICAlgoConvSound.v.  What follows is those two definitions'
    own hypotheses, so that this file can apply them instead of restating
    their conclusions.  Every one of them is a statement the development
    already assumes somewhere else. *)

(** (O10)'s two telescope facts, [ctor_param_telescope] and
    [record_proj_telescope] of PCUICRecordEta.v, and its third half,
    [record_eta_ctor_spine] of Conversion/PCUICAlgoConvSound.v. *)
Context (hCtorParams : @ctor_param_telescope cf Σ)
        (hRecordProj : @record_proj_telescope cf Σ)
        (hCtorSpine : record_eta_ctor_spine Σ).

(** [ValidityProjStatement], PROVED from the two telescope facts just above and
    validity: a projection's instantiated type is one entry of the record
    constructor's own telescope, and the walk down that telescope sorts every
    entry.  [PCUICRecordEta.validity_proj_of_telescopes] is that proof.  This
    file is the only one left with a DIRECT use, at [refl_ne_proj] and at the
    [cd_ne_ind] case of the completeness goal, where the universe instance and
    the parameter spine are the NEW ones [NeutralIndTypeStatement] returns and
    so the sort cannot be read off the [type_Proj] derivation.  As a
    hypothesis it was what made the (O8) route to [IndParamsStatement]
    circular. *)
Let hProjSort : @ValidityProjStatement cf Σ :=
  @PCUICRecordEta.validity_proj_of_telescopes cf Σ wfΣ
    (@PCUICIndSpine.ind_spine_inversion cf Σ wfΣ gv)
    hCtorParams hRecordProj.

(** (O14) of Conversion/PCUICAlgoConv.v, in the consequence form [cd_ne]
    consumes: the type at which a NEUTRAL comparison holds may be replaced by
    any type of its left side.  It is the only thing (O3) needs beyond (O2)
    and (O10). *)
Context (hO14 : @ConvTypeIndependenceStatement cf).

(** The [cd_Construct] re-indexing of (O4). *)
Context (hConstructReindex : ConstructReindexStatement Σ).

(** The [cd_CoFix] re-indexing of (O4). *)
Context (hCoFixReindex : CoFixReindexStatement Σ).

(** The [cd_eta_record] residue of (O4). *)
Context (hProjIndices : ProjIndicesStatement Σ).

(** [AlgoTypeConversionAtStatement] of Conversion/PCUICOpenStatements.v,
    PROVED here rather than assumed: it is [conv_type_conv] of
    Conversion/PCUICAlgoConvType.v at this [Σ]. *)
Let hO4 : AlgoTypeConversionAtStatement Σ :=
  fun Γ pb t u A B s d hB hT =>
    @conv_type_conv cf Σ wfΣ hTest gaps hSort hRelUniq hArityReach
      hBeta hIotaIdx hCtorParams hRecordProj hCtorSpine hDeepSound hO14
      hConstructReindex hCoFixReindex hProjIndices
      Γ pb t u A B s d hB hT.

(* ========================================================================== *)
(** * What [NeutralAtProdStatement] costs                                     *)
(*                                                                            *)
(*  [hProdNe] below is PROVED and not assumed: it is [neutral_at_prod] of     *)
(*  Conversion/PCUICAlgoConvEta.v, which comes before this file, so what this *)
(*  section takes is that theorem's own hypotheses.  Six of them the section  *)
(*  already has above: (O2), weak head normalisation, validity, (O4), (O3) at *)
(*  the checking layer and [no_sort_at_sProp].  The two below are the rest,   *)
(*  and both are statements the development already assumes elsewhere, so     *)
(*  the surface does not grow.                                                *)
(* ========================================================================== *)

(** The four shapes of a weak head normal TYPE are NOT a hypothesis here.
    [whnf_type_shape] of Conversion/PCUICWhnfTypeShape.v proves them from three
    narrower statements, and two of the three reduce to
    [arity_reach_not_sort], which this section already assumes.  So the only
    thing that has to be assumed for them is the LAMBDA residue,
    [no_prod_chain_to_sort]: no chain of [Cumul] steps takes a product to a
    sort.  That is one assumption for one, and [no_prod_chain_to_sort] is
    genuinely smaller than what it serves.  It is not open: PROVED in
    PCUICInjectivity.v as [no_prod_chain_to_sort_of_inj], over the injectivity
    of the type constructors. *)
Context (hProdChain : @no_prod_chain_to_sort cf Σ).

(** [sort_chain_leq] of Conversion/PCUICWhnfTypeShape.v, the ONE thing the
    [cd_Sort] branch of reflexivity still costs.  See the note there for the
    two phrasings of it that are REFUTABLE and why this one is stated at the
    end of the [Cumul] chain instead of step by step.

    PROVED in PCUICInjectivity.v as [sort_chain_leq_of_inj], and it is one of
    the few places where the INJECTIVITY half of the assumption does the work
    rather than the no-confusion half: the chain accumulates the
    [compare_sort] bound as it goes. *)
Context (hSortChain : @sort_chain_leq cf Σ).

Let hShape : @WhnfTypeShapeStatement cf Σ :=
  @whnf_type_shape_of_reach cf Σ wfΣ hArityReach
    (@no_lambda_at_sort_from cf Σ hProdChain).

(** (O14) at the ALGORITHMIC layer, the statement
    Conversion/PCUICAlgoConvEta.v names and derives from (O14) and [hO8Ty]. *)
Context (hNeTypeEqA : @NeTypeEqAlgoStatement cf Σ).

(** [NeutralAtProdStatement] of Conversion/PCUICOpenStatements.v, PROVED
    rather than assumed: it is [neutral_at_prod] of
    Conversion/PCUICAlgoConvEta.v, whose header explains the measure that
    makes the eta recursion terminate. *)
Let hProdNe : NeutralAtProdStatement Σ :=
  @neutral_at_prod cf no Σ wfΣ normΣ hO2 gaps hBeta hIotaIdx
    hTest hDeepSound hDCR hIndRel
    hProd hInd hCase hCaseIrrel hProj hFix hFixRel
    hSort hNeTypeEqA hRelUniq hArityReach
    hProdChain hCtorParams hRecordProj hCtorSpine hO14
    hConstructReindex hCoFixReindex hProjIndices.

(** (O6), PROVED: [conv_implies_cumul] of Conversion/PCUICAlgoConvProps.v is
    this statement verbatim, ending in [Qed.] under no hypothesis beyond [cf]
    and [Σ]. *)
Definition hO6 : @ConvImpliesCumulStatement cf := @conv_implies_cumul cf.

(* ========================================================================== *)
(** * 0. Reflexivity of the checking layer                                    *)
(*                                                                            *)
(*  [conv_whnf] has no reflexivity RULE, so reflexivity of the checking layer *)
(*  is a hypothesis here, [AlgoReflStatement], and it is where the            *)
(*  NORMALIZATION assumption is spent.  The recursion it stands for, its      *)
(*  measure and the per-branch account of what the branches cost are at its   *)
(*  definition in Conversion/PCUICOpenStatements.v; three of those branches   *)
(*  are discharged in this file, at [refl_at_tRel], [refl_eta_lambda] and     *)
(*  [refl_at_prod_neutral] of section 5.                                      *)
(* ========================================================================== *)


Context (hRefl : AlgoReflStatement Σ).

(** [red_typed_at_whnf], which says a weak head normal form is the endpoint
    of its own [red_typed] sequence, and [subst_rel0_lift_id], used in
    section 5, are both in Conversion/PCUICAlgoConvProps.v, which comes before
    this file and before Conversion/PCUICAlgoConvEta.v; both files use them. *)

(** Reflexivity at the WHNF layer, which is what the constructions of this
    file actually consume.  It is not a second hypothesis:
    [cc_red] is the only rule of the checking layer, so a checking derivation
    whose type and whose two subjects are already weak head normal forms has
    all three of its reductions reflexive, by [red_typed_at_whnf], and the
    whnf comparison it carries is at the very terms one started from. *)
Lemma algo_refl_whnf {Γ t A} :
  whnf Σ Γ A -> whnf Σ Γ t -> Σ ;;; Γ |- t : A ->
  Σ ;;; Γ ⊢ t ≤D[Conv] t : A.
Proof using wfΣ hrel hRefl hTest hDeepSound hDCR hCaseIrrel.
  intros wA wt ht.
  pose proof (h := hRefl _ _ _ ht). depelim h.
  rewrite (red_typed_at_whnf (hTest := hTest) wA r) in r0, r1, c.
  rewrite (red_typed_at_whnf (hTest := hTest) wt r0) in c.
  rewrite (red_typed_at_whnf (hTest := hTest) wt r1) in c.
  exact c.
Qed.


(* ========================================================================== *)
(** * 1. A strategy step is an algorithmic conversion                         *)
(*                                                                            *)
(*  The algorithmic counterpart of (O2), and what the ten reduction rules of  *)
(*  the specification all reduce to.  The proof is the observation that makes *)
(*  the deterministic strategy worth having: if [t] steps to [v], then [t]    *)
(*  and [v] have the SAME weak head normal form, so [cc_red] can send both    *)
(*  sides to it and close by reflexivity at that normal form, section 0's     *)
(*  [algo_refl_whnf], without comparing anything.                             *)
(* ========================================================================== *)

Lemma whred1_algo {Γ t v A s} :
  Σ ;;; Γ |- A : tSort s ->
  Σ ;;; Γ |- t : A ->
  Σ ;;; Γ |- t ⇝w v ->
  Σ ;;; Γ ⊢ t ≤A[Conv] v : A.
Proof using wfΣ hrel hRefl hSR hO2 hWhnfOf hTest hDeepSound hDCR hCaseIrrel.
  intros hA ht st.
  destruct (hWhnfOf _ _ _ hA) as (B & rA & wB).
  assert (htB : Σ ;;; Γ |- t : B)
    by (eapply (retype_along_red hO2); [exact rA|exact ht]).
  assert (hvB : Σ ;;; Γ |- v : B) by exact (hSR _ _ _ _ htB st).
  destruct (hWhnfOf _ _ _ hvB) as (v' & rv & wv).
  eapply cc_red.
  - exact hA.
  - exact rA.
  - exact wB.
  - exact (red_typed_step _ _ _ _ _ _ _ htB st rv).
  - exact wv.
  - exact rv.
  - exact wv.
  - exact (algo_refl_whnf wB wv (red_typed_target _ _ _ _ _ _ rv)).
Qed.

(** Typing is preserved along a whole strategy sequence. *)
Lemma whred_typed {Γ B t v} :
  Σ ;;; Γ |- t : B -> whred (Σ := Σ) Γ t v -> Σ ;;; Γ |- v : B.
Proof using hSR.
  intros ht st. induction st as [t0|t0 w v0 s1 st0 ih] in ht |- *; [exact ht|].
  exact (ih (hSR _ _ _ _ ht s1)).
Qed.

(** A strategy sequence prefixes a [red_typed] sequence. *)
Lemma whred_red_typed {Γ B u} : forall t v,
  Σ ;;; Γ |- t : B -> whred (Σ := Σ) Γ t v ->
  red_typed typing Σ Γ B v u -> red_typed typing Σ Γ B t u.
Proof using hSR.
  intros t v ht st. induction st as [t0|t0 w v0 s1 st0 ih] in ht |- *;
    intro r; [exact r|].
  exact (red_typed_step _ _ _ _ _ _ _ ht s1 (ih (hSR _ _ _ _ ht s1) r)).
Qed.

(** The same as [whred1_algo] at a sequence of steps.  Not a corollary of
    transitivity: the proof is again that the two ends share a weak head
    normal form, so it holds before transitivity is available. *)
Lemma whred_algo {Γ t v A s} :
  Σ ;;; Γ |- A : tSort s ->
  Σ ;;; Γ |- t : A ->
  whred (Σ := Σ) Γ t v ->
  Σ ;;; Γ ⊢ t ≤A[Conv] v : A.
Proof using wfΣ hrel hRefl hSR hO2 hWhnfOf hTest hDeepSound hDCR hCaseIrrel.
  intros hA ht st.
  destruct (hWhnfOf _ _ _ hA) as (B & rA & wB).
  assert (htB : Σ ;;; Γ |- t : B)
    by (eapply (retype_along_red hO2); [exact rA|exact ht]).
  destruct (hWhnfOf _ _ _ (whred_typed htB st)) as (v' & rv & wv).
  eapply cc_red;
    [exact hA|exact rA|exact wB
    |exact (whred_red_typed _ _ htB st rv)|exact wv|exact rv|exact wv|].
  exact (algo_refl_whnf wB wv (red_typed_target _ _ _ _ _ _ rv)).
Qed.

(* ========================================================================== *)
(** * 2. The ten reduction rules ARE strategy steps                           *)
(*                                                                            *)
(*  Eight of the ten are literally one of the head rules of [whred1], modulo  *)
(*  the shape of a side condition.  [cumul_fix] needs a spine lemma, because  *)
(*  [wh_fix] fires at the exact arity of the fixpoint while the specification *)
(*  rule fires at any spine long enough to expose the recursive argument.     *)
(*  [cumul_iota_irrel] is the one that is NOT a strategy step; see section 3. *)
(* ========================================================================== *)

(** One step under an application spine.  [wh_app] carries no side condition,
    so this is unconditional. *)
Lemma whred1_mkApps {Γ f f'} l :
  Σ ;;; Γ |- f ⇝w f' -> Σ ;;; Γ |- mkApps f l ⇝w mkApps f' l.
Proof using Type.
  induction l as [|a l ih] in f, f' |- *; intro h; [exact h|].
  cbn. apply ih. now apply wh_app.
Qed.

(** Splitting a list at a position given by [nth_error]. *)
Lemma nth_error_app_split {A} {l : list A} {n a} :
  nth_error l n = Some a -> ∑ l1 l2, (l = l1 ++ a :: l2) × #|l1| = n.
Proof using Type.
  induction l as [|x l ih] in n |- *; intro h; [now destruct n|].
  destruct n as [|n]; cbn in h.
  - noconf h. exists [], l. split; reflexivity.
  - destruct (ih _ h) as (l1 & l2 & e & hl). exists (x :: l1), l2.
    split; [cbn; now rewrite e|cbn; now rewrite hl].
Qed.

(** [cumul_rel].  The specification names the declaration, the strategy reads
    its body off with [option_map]. *)
Lemma rel_whred1 {Γ i body decl} :
  nth_error Γ i = Some decl -> decl_body decl = Some body ->
  Σ ;;; Γ |- tRel i ⇝w lift0 (S i) body.
Proof using Type.
  intros e eb. apply wh_rel. rewrite e. cbn. now rewrite eb.
Qed.

(** [cumul_fix].  [wh_fix] is stated at [tApp (mkApps (tFix mfix idx) args) a]
    with [#|args| = narg], so that it does not overlap [wh_app]; the
    specification rule is stated at [mkApps (tFix mfix idx) args] with
    [is_constructor narg args], which only says the spine reaches the
    recursive argument.  The extra arguments are put back on with
    [whred1_mkApps]. *)
Lemma fix_whred1 {Γ mfix idx args narg fn arg Targ T} :
  Σ ;;; Γ |- mkApps (tFix mfix idx) args : T ->
  unfold_fix mfix idx = Some (narg, fn) ->
  is_constructor narg args = true ->
  nth_error args narg = Some arg ->
  Σ ;;; Γ |- arg : Targ -> is_relevant typing Σ Γ Targ ->
  Σ ;;; Γ |- mkApps (tFix mfix idx) args ⇝w mkApps fn args.
Proof using hFixRelOf.
  intros hT hu hc he ha hr.
  pose proof (hfr := hFixRelOf Γ mfix idx args narg fn arg Targ T hT hu he ha hr).
  assert (hct : isConstruct_app arg = true)
    by (unfold is_constructor in hc; now rewrite he in hc).
  destruct (nth_error_app_split he) as (l1 & l2 & e & hl1).
  subst args.
  replace (l1 ++ arg :: l2) with ((l1 ++ [arg]) ++ l2)
    by (rewrite <- app_assoc; reflexivity).
  rewrite !(mkApps_app _ (l1 ++ [arg]) l2).
  apply whred1_mkApps.
  rewrite (mkApps_app (tFix mfix idx) l1 [arg]). cbn [mkApps].
  eapply wh_fix; [exact hu|exact hl1|exact hfr|exact hct|exact ha|exact hr].
Qed.

(* ========================================================================== *)
(** * 3. The cases of (O8) that close with no new input                       *)
(*                                                                            *)
(*  The cases that close here are the nine reduction rules that are strategy  *)
(*  steps, [cumul_Cumul], the two type formers, [cumul_PI],                   *)
(*  [cumul_Construct], [cumul_Lambda], [cumul_LetIn], [cumul_Fix],            *)
(*  [cumul_CoFix] and [cumul_Const]; [cumul_Trans] is in section 4, the two   *)
(*  eta rules at [complete_eta_fun] and [complete_eta_record], and            *)
(*  [cumul_Proj] in section 5d.  One more is closed only in PART:             *)
(*  [cumul_Ind].                                                              *)
(*                                                                            *)
(*  ** What [cumul_Ind] closes, and what it does not                          *)
(*                                                                            *)
(*  [cumul_Ind] and [cumul_Construct] are BARE: neither compares an argument  *)
(*  spine.  For [cumul_Construct] that makes the case the empty spine         *)
(*  instance of [cd_Construct], with no [All3] of argument comparisons to     *)
(*  transport.  For [cumul_Ind] it is a restriction: the type at which the    *)
(*  two heads are compared is the declared ARITY, and [cd_Ind] concludes at   *)
(*  a sort, so the case closes exactly when the arity IS a sort, that is for  *)
(*  an inductive with no parameters and no indices.  Everything else is the   *)
(*  eta branch [complete_Ind_at_sort] names, which is goal 5's known          *)
(*  residue: a [tInd] at a product type has to be eta expanded until the      *)
(*  spine reaches the arity's final sort.  Nothing is parked for it.          *)
(*                                                                            *)
(*  ** The cases that are closed only MODULO reflexivity                      *)
(*                                                                            *)
(*  The nine reduction rules go through [complete_step] and [whred1_algo],    *)
(*  which send both sides to a shared weak head normal form and then need     *)
(*  reflexivity THERE; [cumul_LetIn] goes through [cc_red_type_prepend] and   *)
(*  [whred1_algo_sym], which does the same on the type; [cumul_CoFix] goes    *)
(*  through [whred_algo]; and [cumul_Construct] goes through                  *)
(*  [red_typed_to_whnf_algo], because the re-indexing premise [cd_Construct]  *)
(*  carries has to take the constructor's declared type to its weak head      *)
(*  normal form, and exhibiting that comparison needs reflexivity at the      *)
(*  normal form.                                                              *)
(*                                                                            *)
(*  Independent of reflexivity are [cumul_Trans], [cumul_Cumul],              *)
(*  [cumul_Sort], [cumul_Prod], [cumul_PI], [cumul_Ind], [cumul_Lambda],      *)
(*  [cumul_Fix], [cumul_Const], [cumul_η_fun], [cumul_η_record] and           *)
(*  [cumul_Proj]; [cumul_Ind] belongs there only in the part of it that       *)
(*  closes.                                                                   *)
(*                                                                            *)
(*  The split is not a judgement call.  [hRefl] is a SECTION VARIABLE, so a   *)
(*  proof that uses it cannot fail to declare it in its [Proof using]         *)
(*  annotation, and the list above is exactly the lemmas whose annotation     *)
(*  does not mention it.                                                      *)
(*                                                                            *)
(*  [cumul_LetIn] rests in addition on one substitution hypothesis,           *)
(*  [cumul_Const] on one universe instance hypothesis and [cumul_η_record]    *)
(*  on the converse of (O10), each stated and argued for on the spot.  Each   *)
(*  lemma is stated in exactly the shape the corresponding case of            *)
(*  [cumulSpec0_ind_all] presents, so that assembling the induction is        *)
(*  mechanical once the rest are settled.  What is left, and why, is listed   *)
(*  at the end of the file.                                                   *)
(* ========================================================================== *)

(** The workhorse for the nine reduction rules.  A rule that is a strategy
    step needs nothing beyond section 1: rebuild the rule's own specification
    derivation from its premises to get the left side typed, then normalise. *)
Lemma complete_step {Γ pb t v A} :
  Σ ;;; Γ ⊢ t ≤S[pb] v : A ->
  Σ ;;; Γ |- t ⇝w v ->
  Σ ;;; Γ ⊢ t ≤A[pb] v : A.
Proof using hrel hRefl wfΣ hSR hO2 hWhnfOf hSpecTyped hValid hTest hDeepSound hDCR hCaseIrrel.
  intros hs st.
  destruct (hSpecTyped _ _ _ _ _ hs) as [ht _].
  destruct (hValid _ _ _ ht) as (s & hA).
  destruct pb; [exact (whred1_algo hA ht st)|].
  exact (hO6 Σ Γ t v A (whred1_algo hA ht st)).
Qed.

(** ** 3a. The nine reduction rules *)

(** [cumul_beta], goal 17. *)
Lemma complete_beta {Γ pb na A t a B sB} :
  lift_typing typing Σ Γ (j_vass na A) ->
  Σ ;;; Γ ,, vass na A |- t : B ->
  (* the rule's sort premise, mirrored here so that the (O8) induction can
     pass it straight through *)
  Σ ;;; Γ ,, vass na A |- B : tSort sB ->
  Σ ;;; Γ |- a : A ->
  Σ ;;; Γ ⊢ tApp (tLambda na A t) a ≤A[pb] t {0 := a} : B {0 := a}.
Proof using hrel hRefl wfΣ hSR hO2 hWhnfOf hSpecTyped hValid hTest hDeepSound hDCR hCaseIrrel.
  intros hj ht hB ha.
  apply complete_step; [now eapply cumul_beta|apply wh_beta].
Qed.

(** [cumul_zeta], goal 18. *)
Lemma complete_zeta {Γ pb na A t a B sB} :
  lift_typing typing Σ Γ (j_vdef na a A) ->
  Σ ;;; Γ ,, vdef na a A |- t : B ->
  Σ ;;; Γ ,, vdef na a A |- B : tSort sB ->
  Σ ;;; Γ ⊢ tLetIn na a A t ≤A[pb] t {0 := a} : B {0 := a}.
Proof using hrel hRefl wfΣ hSR hO2 hWhnfOf hSpecTyped hValid hTest hDeepSound hDCR hCaseIrrel.
  intros hj ht hB.
  apply complete_step; [now eapply cumul_zeta|apply wh_zeta].
Qed.

(** [cumul_rel], goal 19. *)
Lemma complete_rel {Γ pb i body decl} :
  wf_local Σ Γ ->
  nth_error Γ i = Some decl ->
  decl_body decl = Some body ->
  Σ ;;; Γ ⊢ tRel i ≤A[pb] lift0 (S i) body : lift0 (S i) (decl_type decl).
Proof using hrel hRefl wfΣ hSR hO2 hWhnfOf hSpecTyped hValid hTest hDeepSound hDCR hCaseIrrel.
  intros hwf he hb.
  apply complete_step; [now eapply cumul_rel|exact (rel_whred1 he hb)].
Qed.

(** [cumul_iota_rel], goal 20.  The premises of [wh_iota] are a sublist of
    this rule's own. *)
(** The OPERATIONAL relevance selector the case rules now carry, read off the
    SEMANTIC one the declarative rules carry.  The two agree because the
    scrutinee's type is sorted by the inductive's own sort
    ([case_inductive_relevance]), and a type cannot be both relevant and
    irrelevant ([relevance_exclusive]). *)
Lemma case_relevance_of_is_relevant {Γ ci p ps mdecl idecl indices predctx c} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
                       indices predctx ->
  Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
  is_relevant typing Σ Γ
    (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
  inductive_relevance Σ ci.(ci_ind) = Some Relevant.
Proof using wfΣ hrel.
  intros hdecl hside hc hir.
  pose proof (hlook := inductive_relevance_declared (wfΣ := wfΣ) hdecl).
  destruct (case_inductive_relevance (wfΣ := wfΣ) idecl.(ind_relevance) hdecl
              (typing_wf_local hc) hside hlook) as (ss & hss & hsr).
  destruct idecl.(ind_relevance) eqn:eir; try rewrite eir in hlook.
  - exact hlook.
  - exfalso. exact (hrel _ _ _ _ hc hc hir (ss; (hss, hsr))).
Qed.

Lemma complete_iota_rel {Γ pb ci mdecl idecl c u args p ps brs br indices} :
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  Σ ;;; Γ |- mkApps (tConstruct ci.(ci_ind) c u) args
           : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
  is_relevant typing Σ Γ
           (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
                       indices predctx ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
                     ptm brs ->
  nth_error brs c = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  Σ ;;; Γ ⊢ tCase ci p (mkApps (tConstruct ci.(ci_ind) c u) args) brs
       ≤A[pb] iota_red ci.(ci_npar) p args br
       : mkApps ptm (indices ++ [mkApps (tConstruct ci.(ci_ind) c u) args]).
Proof using hrel hRefl wfΣ hSR hO2 hWhnfOf hSpecTyped hValid hTest hDeepSound hDCR hCaseIrrel.
  cbn zeta. intros hdecl hty hirrel hret hside hbr hnth hlen.
  apply complete_step.
  - now eapply cumul_iota_rel.
  - eapply wh_iota; [exact hty| |exact hnth|exact hlen].
    exact (case_relevance_of_is_relevant hdecl hside hty hirrel).
Qed.

(** [cumul_fix], goal 22.  The spine lemma of section 2 is the whole of the
    difference between the two rules. *)
Lemma complete_fix {Γ pb mfix idx args narg fn arg Targ T} :
  Σ ;;; Γ |- mkApps (tFix mfix idx) args : T ->
  unfold_fix mfix idx = Some (narg, fn) ->
  is_constructor narg args = true ->
  nth_error args narg = Some arg ->
  Σ ;;; Γ |- arg : Targ ->
  is_relevant typing Σ Γ Targ ->
  Σ ;;; Γ ⊢ mkApps (tFix mfix idx) args ≤A[pb] mkApps fn args : T.
Proof using hrel hRefl wfΣ hSR hO2 hWhnfOf hSpecTyped hValid hTest hDeepSound
  hDCR hCaseIrrel hFixRelOf.
  intros hty hu hc he ha hr.
  apply complete_step.
  - now eapply cumul_fix.
  - exact (fix_whred1 hty hu hc he ha hr).
Qed.

(** [cumul_cofix_case], goal 23. *)
Lemma complete_cofix_case {Γ pb ip p mfix idx args narg fn brs T} :
  (* the operational selector [wh_cofix_case] now carries: at an irrelevant
     match the cofixpoint is not unfolded, the match itself is what fires *)
  inductive_relevance Σ ip.(ci_ind) = Some Relevant ->
  Σ ;;; Γ |- tCase ip p (mkApps (tCoFix mfix idx) args) brs : T ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  Σ ;;; Γ ⊢ tCase ip p (mkApps (tCoFix mfix idx) args) brs
       ≤A[pb] tCase ip p (mkApps fn args) brs : T.
Proof using hrel hRefl wfΣ hSR hO2 hWhnfOf hSpecTyped hValid hTest hDeepSound hDCR hCaseIrrel.
  intros hlook hty hu.
  (* [wh_cofix_case] now records a typing of the scrutinee, as
     [PCUICNormal.dn_cofix_case] does; [type_Case] has it. *)
  destruct (inversion_Case hty)
    as (indices & ps & mdecl & idecl & isdecl & hret & hc & hside & hbrs & _).
  apply complete_step;
    [now eapply cumul_cofix_case|eapply wh_cofix_case; [exact hc|exact hlook|exact hu]].
Qed.

(** [cumul_cofix_proj], goal 24. *)
Lemma complete_cofix_proj {Γ pb p mfix idx args narg fn T} :
  Σ ;;; Γ |- tProj p (mkApps (tCoFix mfix idx) args) : T ->
  unfold_cofix mfix idx = Some (narg, fn) ->
  Σ ;;; Γ ⊢ tProj p (mkApps (tCoFix mfix idx) args)
       ≤A[pb] tProj p (mkApps fn args) : T.
Proof using hrel hRefl wfΣ hSR hO2 hWhnfOf hSpecTyped hValid hTest hDeepSound hDCR hCaseIrrel.
  intros hty hu.
  apply complete_step; [now eapply cumul_cofix_proj|now eapply wh_cofix_proj].
Qed.

(** [cumul_delta], goal 25. *)
Lemma complete_delta {Γ pb c decl body u} :
  declared_constant Σ c decl ->
  Σ ;;; Γ |- tConst c u : decl.(cst_type)@[u] ->
  decl.(cst_body) = Some body ->
  Σ ;;; Γ ⊢ tConst c u ≤A[pb] body@[u] : decl.(cst_type)@[u].
Proof using hrel hRefl wfΣ hSR hO2 hWhnfOf hSpecTyped hValid hTest hDeepSound hDCR hCaseIrrel.
  intros hd hty hb.
  apply complete_step; [now eapply cumul_delta|now eapply wh_delta].
Qed.

(** [cumul_proj], goal 26. *)
Lemma complete_proj {Γ pb p args u arg T} :
  Σ ;;; Γ |- tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args) : T ->
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  Σ ;;; Γ ⊢ tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args) ≤A[pb] arg : T.
Proof using hrel hRefl wfΣ hSR hO2 hWhnfOf hSpecTyped hValid hTest hDeepSound hDCR hCaseIrrel.
  intros hty he.
  apply complete_step; [now eapply cumul_proj|now eapply wh_proj].
Qed.


(** ** 3b. The four structural rules and the two type formers *)

(** [cumul_Refl], goal 3.  This case IS [AlgoReflStatement] of section 0, at
    [Conv]; at [Cumul] it is that followed by (O6).  So it is not a case that
    closes: it is the hypothesis itself, and section 6 says what that costs. *)
Lemma complete_Refl {Γ pb t A} :
  Σ ;;; Γ |- t : A -> Σ ;;; Γ ⊢ t ≤A[pb] t : A.
Proof using hRefl hTest hDeepSound hDCR hCaseIrrel.
  intro ht. destruct pb; [exact (hRefl _ _ _ ht)|].
  exact (hO6 Σ Γ t t A (hRefl _ _ _ ht)).
Qed.

(** [cumul_Cumul], goal 4.  This is (O4) verbatim, which is the whole reason
    (O4) is stated as an admissibility rather than added to the system. *)
Lemma complete_Cumul {Γ pb t u A B s} :
  Σ ;;; Γ ⊢ t ≤A[pb] u : A ->
  Σ ;;; Γ |- B : tSort s ->
  Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : B.
Proof using hO4. intros h hB hAB. exact (hO4 Γ pb t u A B s h hB hAB). Qed.

(** [cumul_PI], goal 27.  [is_irrelevant] is a typing at a sort, and the sort
    does not move when the type reduces, so the irrelevance transports along
    the type's own reduction and [cd_PI] applies at the normal form. *)
Lemma complete_PI {Γ pb t u A} :
  Σ ;;; Γ |- t : A -> Σ ;;; Γ |- u : A ->
  is_irrelevant typing Σ Γ A ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A.
Proof using wfΣ hSR hO2 hWhnfOf.
  intros ht hu hirr.
  destruct hirr as (s & hA & hir).
  destruct (hWhnfOf _ _ _ hA) as (B & rA & wB).
  assert (htB : Σ ;;; Γ |- t : B)
    by (eapply (retype_along_red hO2); [exact rA|exact ht]).
  assert (huB : Σ ;;; Γ |- u : B)
    by (eapply (retype_along_red hO2); [exact rA|exact hu]).
  destruct (hWhnfOf _ _ _ htB) as (t' & rt & wt).
  destruct (hWhnfOf _ _ _ huB) as (u' & ru & wu).
  eapply cc_red; [exact hA|exact rA|exact wB|exact rt|exact wt|exact ru|exact wu|].
  eapply cd_PI.
  - exact (red_typed_target _ _ _ _ _ _ rt).
  - exact (red_typed_target _ _ _ _ _ _ ru).
  - exists s. exact (red_typed_target _ _ _ _ _ _ rA, hir).
Qed.

(** [cumul_Sort], goal 7.  Everything is already in weak head normal form, so
    [cc_red] is three reflexivities, and [cd_Sort] takes the rule's premises
    with [S] instantiated to the specification's own [Sort.super s']. *)
Lemma complete_Sort {Γ pb s s'} :
  wf_local Σ Γ -> wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ Conv s s' ->
  Σ ;;; Γ ⊢ tSort s ≤A[pb] tSort s' : tSort (Sort.super s').
Proof using wfΣ hSpecTyped.
  intros hwf ws ws' hc.
  destruct (hSpecTyped _ _ _ _ _ (cumul_Sort typing Σ Γ pb s s' hwf ws ws' hc))
    as [hts hts'].
  assert (hS : Σ ;;; Γ |- tSort (Sort.super s')
                        : tSort (Sort.super (Sort.super s')))
    by (apply type_Sort; [exact hwf|now apply wf_sort_super]).
  eapply cc_red.
  - exact hS.
  - apply red_typed_refl. exact hS.
  - exact (whnf_tSort _ _ _).
  - apply red_typed_refl. exact hts.
  - exact (whnf_tSort _ _ _).
  - apply red_typed_refl. exact hts'.
  - exact (whnf_tSort _ _ _).
  - eapply cd_Sort;
      [exact hwf|exact ws|exact ws'|now apply wf_sort_super|exact hc|].
    reflexivity.
Qed.

(** [cumul_Prod], goal 11.  [cd_Prod] takes these premises with [S]
    instantiated to the specification's own [Sort.sort_of_product s1 s2].  The
    one thing the specification rule does not carry is the MIRROR binder
    judgement, and it is derivable rather than debt: the rule pins the sort
    [s1] and its conversion premise is at [tSort s1], so the right-hand
    domain is typed at [tSort s1] on the nose, and [eq_binder_annot]
    transports the relevance.  This is the same derivation
    [cumulSpec0_typing] makes at this rule. *)
Lemma complete_Prod {Γ pb na na' a a' b b' s1 s2} :
  eq_binder_annot na na' ->
  lift_typing typing Σ Γ (j_vass_s na a s1) ->
  Σ ;;; Γ ⊢ a ≤S[Conv] a' : tSort s1 ->
  Σ ;;; Γ ⊢ a ≤A[Conv] a' : tSort s1 ->
  Σ ;;; Γ ,, vass na a ⊢ b ≤S[pb] b' : tSort s2 ->
  Σ ;;; Γ ,, vass na a ⊢ b ≤A[pb] b' : tSort s2 ->
  Σ ;;; Γ ⊢ tProd na a b ≤A[pb] tProd na' a' b'
       : tSort (Sort.sort_of_product s1 s2).
Proof using wfΣ hSpecTyped.
  intros hna hj hcvS hcvA hbS hbA.
  destruct (hSpecTyped _ _ _ _ _ hcvS) as [ha ha'].
  destruct (hSpecTyped _ _ _ _ _ hbS) as [hb _].
  destruct (hSpecTyped _ _ _ _ _
              (cumul_Prod typing Σ Γ pb na na' a a' b b' s1 s2 hna hj hcvS hbS))
    as [hp hp'].
  assert (ws1 : wf_sort Σ s1) by exact (typing_wf_sort wfΣ ha).
  assert (ws2 : wf_sort Σ s2) by exact (typing_wf_sort wfΣ hb).
  assert (hj' : lift_typing typing Σ Γ (j_vass_s na' a' s1)).
  { destruct hj as (_ & s & _ & e & er). cbn in e. subst s.
    split; [exact tt|]. exists s1. split; [exact ha'|].
    split; [reflexivity|]. cbn in er |- *. now rewrite <- hna. }
  assert (hprod : wf_sort Σ (Sort.sort_of_product s1 s2))
    by (now apply wf_sort_product).
  assert (hS : Σ ;;; Γ |- tSort (Sort.sort_of_product s1 s2)
                        : tSort (Sort.super (Sort.sort_of_product s1 s2)))
    by (apply type_Sort; [exact (typing_wf_local ha)|exact hprod]).
  eapply cc_red.
  - exact hS.
  - apply red_typed_refl. exact hS.
  - exact (whnf_tSort _ _ _).
  - apply red_typed_refl. exact hp.
  - apply whnf_tProd.
  - apply red_typed_refl. exact hp'.
  - apply whnf_tProd.
  - eapply cd_Prod;
      [exact hna|exact hj|exact hj'|exact hprod|exact hprod| |exact hcvA
      |exact hbA].
    reflexivity.
Qed.

(** ** 3c. The two head congruences *)

(** A [red_typed] sequence to a weak head normal form, read as a checking
    comparison at the ambient sort.  This is [whred_algo] for a sequence that
    is already packaged as [red_typed], which is the shape [hWhnfOf] returns;
    both goals below need it to move from the declaration's own type to its
    weak head normal form. *)
Lemma red_typed_to_whnf_algo {Γ A B s} :
  Σ ;;; Γ |- A : tSort s ->
  red_typed typing Σ Γ (tSort s) A B -> whnf Σ Γ B ->
  Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s.
Proof using wfΣ hrel hRefl hTest hDeepSound hDCR hCaseIrrel.
  intros hA rA wB.
  assert (hS : Σ ;;; Γ |- tSort s : tSort (Sort.super s))
    by (apply type_Sort; [exact (typing_wf_local hA)|exact (typing_wf_sort wfΣ hA)]).
  eapply cc_red.
  - exact hS.
  - apply red_typed_refl. exact hS.
  - exact (whnf_tSort _ _ _).
  - exact rA.
  - exact wB.
  - apply red_typed_refl. exact (red_typed_target _ _ _ _ _ _ rA).
  - exact wB.
  - exact (algo_refl_whnf (whnf_tSort _ _ _) wB (red_typed_target _ _ _ _ _ _ rA)).
Qed.

(** [cumul_Construct], goal 6.  The specification rule is BARE: it relates
    the two heads at [type_of_constructor mdecl cdecl (i, k) u] and compares
    no arguments at all.  So this case is the EMPTY spine instance of
    [cd_Construct]: [cs_nil] for the spine, and the rule's own re-indexing
    premise carries the type from the constructor's declared type to its weak
    head normal form, which is where [cc_red] has to leave it.  The two
    subjects are bare constructors, hence weak head normal forms, so the two
    term reductions of [cc_red] are reflexivities.  There is no [All3] of
    argument comparisons to transport. *)
Lemma complete_Construct {Γ pb i k u u' mdecl idecl cdecl} :
  wf_local Σ Γ ->
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  Σ ;;; Γ ⊢ tConstruct i k u ≤A[pb] tConstruct i k u'
       : type_of_constructor mdecl cdecl (i, k) u.
Proof using wfΣ hrel hRefl hSR hO2 hWhnfOf hSpecTyped hValid hTest hDeepSound hDCR hCaseIrrel.
  intros hwf hdecl hc hc' hcmp.
  destruct (hSpecTyped _ _ _ _ _
              (cumul_Construct typing Σ Γ pb i k u u' mdecl idecl cdecl
                 hwf hdecl hc hc' hcmp))
    as [hty hty'].
  destruct (hValid _ _ _ hty) as (s & hA).
  destruct (hWhnfOf _ _ _ hA) as (B & rA & wB).
  assert (htB : Σ ;;; Γ |- tConstruct i k u : B)
    by (eapply (retype_along_red hO2); [exact rA|exact hty]).
  assert (htB' : Σ ;;; Γ |- tConstruct i k u' : B)
    by (eapply (retype_along_red hO2); [exact rA|exact hty']).
  eapply cc_red.
  - exact hA.
  - exact rA.
  - exact wB.
  - apply red_typed_refl. exact htB.
  - exact (whnf_tConstruct Σ Γ i k u []).
  - apply red_typed_refl. exact htB'.
  - exact (whnf_tConstruct Σ Γ i k u' []).
  - eapply (cd_Construct _ _ _ _ i k u u' B
              (type_of_constructor mdecl cdecl (i, k) u) s [] []).
    + exact hwf.
    + exact hdecl.
    + exact hc.
    + exact hc'.
    + exact hcmp.
    + constructor.
    + exact (red_typed_target _ _ _ _ _ _ rA).
    + exact (red_typed_to_whnf_algo hA rA wB).
    + exact htB.
    + exact htB'.
Qed.

(** [cumul_Ind], goal 5.  Bare as well, and this is where the change COSTS
    something, so it is worth being precise.

    The specification rule relates the two heads at the declared ARITY
    [idecl.(ind_type)@[u]], with no arguments.  [cd_Ind] concludes at a sort
    and its spine must END at a sort, so the empty spine fits only when the
    arity IS a sort, which is the premise [har] below: an inductive with no
    parameters and no indices.

    For every other inductive the arity is a product, and a [tInd] at a
    product type is a weak head normal form that is neither a lambda nor a
    neutral.  That is goal 5's own residue: it has to be reached through
    [cd_eta_fun], eta expanding both heads until the spine of variables is
    long enough for [cd_Ind] to fire at the arity's final sort, with the
    remaining arity as the measure.  Nothing is parked for it here; the case
    is not closed and section 6 says so.  Since the specification rule does
    not mention arguments, completeness for it has to BUILD that spine, and
    building it is the eta recursion just described. *)
Lemma complete_Ind_at_sort {Γ pb i u u' s0 mdecl idecl} :
  idecl.(ind_type) = tSort s0 ->
  wf_local Σ Γ ->
  declared_inductive Σ i mdecl idecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  Σ ;;; Γ ⊢ tInd i u ≤A[pb] tInd i u' : idecl.(ind_type)@[u].
Proof using wfΣ hSpecTyped hValid.
  intros har hwf hdecl hc hc' hcmp.
  destruct (hSpecTyped _ _ _ _ _
              (cumul_Ind typing Σ Γ pb i u u' mdecl idecl hwf hdecl hc hc' hcmp))
    as [hty hty'].
  destruct (hValid _ _ _ hty) as (S & hA).
  assert (ws : wf_sort Σ s0@[u]).
  { revert hA. rewrite har. cbn [subst_instance subst_instance_constr].
    intro h. exact (inversion_Sort_wf h). }
  assert (hS : Σ ;;; Γ |- idecl.(ind_type)@[u] : tSort (Sort.super s0@[u])).
  { rewrite har. cbn [subst_instance subst_instance_constr].
    exact (type_Sort Σ Γ s0@[u] hwf ws). }
  assert (ew : whnf Σ Γ (idecl.(ind_type)@[u]))
    by (rewrite har; exact (whnf_tSort _ _ _)).
  eapply cc_red.
  - exact hS.
  - apply red_typed_refl. exact hS.
  - exact ew.
  - apply red_typed_refl. exact hty.
  - exact (whnf_tInd Σ Γ i u []).
  - apply red_typed_refl. exact hty'.
  - exact (whnf_tInd Σ Γ i u' []).
  - revert hty hty'. rewrite har.
    cbn [subst_instance subst_instance_constr]. intros hty hty'.
    eapply (cd_Ind _ _ _ _ i u u' s0@[u] s0@[u] [] []).
    + exact hwf.
    + exact hdecl.
    + exact hc.
    + exact hc'.
    + exact hcmp.
    + rewrite har. cbn [subst_instance subst_instance_constr]. constructor.
    + exact ws.
    + exact ws.
    + reflexivity.
    + exact hty.
    + exact hty'.
Qed.

(** ** 3d. The two binder congruences whose subjects step *)

(*  [cumul_Lambda] and [cumul_LetIn] are the two congruences the algorithm    *)
(*  answers by REDUCING rather than by a rule of its own, and each of them    *)
(*  reduces with exactly one step on each side.  So neither of them needs     *)
(*  transitivity, and what they share is the lemma that says so.              *)

(** One step on EACH side, prepended to a checking derivation of the two
    reducts.  [cc_red] is the only rule of the checking layer, so [depelim]
    exposes the given derivation's own type reduction and its two term
    reductions; [retype_along_red] moves the two SOURCES along the type
    reduction and [red_typed_step] puts the extra step in front of each term
    reduction.

    Conversion/PCUICAlgoConvProps.v proves (O13), the same absorption for a
    whole [red_typed] sequence, on one side at a time.  This is the two sided
    one step form, and it is cheaper: a [red_typed] sequence carries a typing
    witness at every term it passes through, so (O13) has to be handed one,
    whereas here the typing of the reduct comes from the derivation being
    prepended to and only the source has to be typed.  Nothing is composed,
    so no transitivity and no confluence enter. *)
Lemma cc_red_prepend {Γ pb t t1 u u1 A} :
  Σ ;;; Γ |- t ⇝w t1 -> Σ ;;; Γ |- u ⇝w u1 ->
  Σ ;;; Γ |- t : A -> Σ ;;; Γ |- u : A ->
  Σ ;;; Γ ⊢ t1 ≤A[pb] u1 : A -> Σ ;;; Γ ⊢ t ≤A[pb] u : A.
Proof using wfΣ hO2.
  intros st su ht hu h.
  depelim h.
  (* [h]'s own data, under the names [depelim] gives it: [t1] types the type,
     [r] reduces it to the normal form [B], and [r0] and [r1] reduce the two
     REDUCTS to their normal forms.  Only those two move. *)
  eapply cc_red; [exact t1|exact r|exact w| |exact w0| |exact w1|exact c].
  - eapply red_typed_step;
      [eapply (retype_along_red hO2); [exact r|exact ht]|exact st|exact r0].
  - eapply red_typed_step;
      [eapply (retype_along_red hO2); [exact r|exact hu]|exact su|exact r1].
Qed.

(** An eta expansion is a BETA REDEX, and the previous identity says the redex
    contracts back to the term that was expanded. *)
Lemma eta_beta_step {Γ na ty M} :
  Σ ;;; Γ |- tApp (lift0 1 (tLambda na ty M)) (tRel 0) ⇝w M.
Proof using Type.
  pose proof (h := wh_beta Σ Γ na (lift0 1 ty) (lift 1 1 M) (tRel 0)).
  rewrite subst_rel0_lift_id in h. exact h.
Qed.

(** [cumul_Lambda], goal 10.  The conclusion is at a PRODUCT type, where the
    algorithm's only rule is [cd_eta_fun], and that rule fits: its two
    subjects are the two lambdas, which are already weak head normal forms,
    so the three reductions of [cc_red] are reflexivities.  Its premise
    compares the two eta expansions at the codomain, and both of those are
    beta redexes contracting to the two subjects of the induction hypothesis,
    so [cc_red_prepend] closes it with one step on each side.  The
    specification rule's binder judgement is pinned at the sort [s], which
    [cd_eta_fun] does not ask for, so [lift_sorting_forget_univ] drops it. *)
Lemma complete_Lambda {Γ pb na na' ty ty' codom s s2 t t'} :
  eq_binder_annot na na' ->
  lift_typing typing Σ Γ (j_vass_s na ty s) ->
  Σ ;;; Γ ⊢ ty ≤S[Conv] ty' : tSort s ->
  Σ ;;; Γ ⊢ ty ≤A[Conv] ty' : tSort s ->
  Σ ;;; Γ ,, vass na ty |- codom : tSort s2 ->
  Σ ;;; Γ ,, vass na ty ⊢ t ≤S[Conv] t' : codom ->
  Σ ;;; Γ ,, vass na ty ⊢ t ≤A[Conv] t' : codom ->
  Σ ;;; Γ ⊢ tLambda na ty t ≤A[pb] tLambda na' ty' t' : tProd na ty codom.
Proof using wfΣ hO2 hSpecTyped.
  intros hna hj htyS htyA hcod htS htA.
  destruct (hSpecTyped _ _ _ _ _ htS) as [htt htt'].
  pose proof (wfΓ' := typing_wf_local htt).
  destruct (hSpecTyped _ _ _ _ _
              (cumul_Lambda typing Σ Γ pb na na' ty ty' codom s s2 t t'
                 hna hj htyS hcod htS)) as [hL hL'].
  (* The product's sort is [hcod]'s and [hj]'s, which the rule now carries, so
     this is [type_Prod] rather than validity. *)
  pose (sp := Sort.sort_of_product s s2).
  pose proof (hP := type_Prod Σ Γ na ty codom s s2 hj hcod).
  (* The two eta expansions, typed at the codomain.  Both go through the SAME
     weakened product, since both lambdas are typed at [tProd na ty codom]. *)
  assert (hrel0 : Σ ;;; Γ ,, vass na ty |- tRel 0 : lift0 1 ty)
    by exact (type_Rel Σ _ 0 (vass na ty) wfΓ' eq_refl).
  assert (hPw : Σ ;;; Γ ,, vass na ty
                  |- tProd na (lift0 1 ty) (lift 1 1 codom) : tSort sp)
    by exact (weakening Σ Γ [vass na ty] _ _ wfΣ wfΓ' hP).
  assert (happ : Σ ;;; Γ ,, vass na ty
                   |- tApp (lift0 1 (tLambda na ty t)) (tRel 0) : codom).
  { pose proof (h := type_App Σ (Γ ,, vass na ty) (lift0 1 (tLambda na ty t))
                      na (lift0 1 ty) (lift 1 1 codom) sp (tRel 0) hPw
                      (weakening Σ Γ [vass na ty] _ _ wfΣ wfΓ' hL) hrel0).
    rewrite subst_rel0_lift_id in h. exact h. }
  assert (happ' : Σ ;;; Γ ,, vass na ty
                    |- tApp (lift0 1 (tLambda na' ty' t')) (tRel 0) : codom).
  { pose proof (h := type_App Σ (Γ ,, vass na ty) (lift0 1 (tLambda na' ty' t'))
                      na (lift0 1 ty) (lift 1 1 codom) sp (tRel 0) hPw
                      (weakening Σ Γ [vass na ty] _ _ wfΣ wfΓ' hL') hrel0).
    rewrite subst_rel0_lift_id in h. exact h. }
  eapply cc_red.
  - exact hP.
  - apply red_typed_refl. exact hP.
  - apply whnf_tProd.
  - apply red_typed_refl. exact hL.
  - apply whnf_tLambda.
  - apply red_typed_refl. exact hL'.
  - apply whnf_tLambda.
  - eapply cd_eta_fun;
      [exact (lift_sorting_forget_univ hj)|exact hL|exact hL'
      |apply whnf_tLambda|apply whnf_tLambda|].
    eapply cc_red_prepend;
      [apply eta_beta_step|apply eta_beta_step|exact happ|exact happ'|exact htA].
Qed.

(** [whred1_algo] of section 1, MIRRORED.  Not a corollary of it and not an
    appeal to symmetry: the proof is again that the two ends of a step share a
    weak head normal form, and [cc_red] is free to send the left side and the
    right side to it in either order.  It is what lets the type of a
    comparison be stepped as well as its two subjects. *)
Lemma whred1_algo_sym {Γ t v A s} :
  Σ ;;; Γ |- A : tSort s ->
  Σ ;;; Γ |- t : A ->
  Σ ;;; Γ |- t ⇝w v ->
  Σ ;;; Γ ⊢ v ≤A[Conv] t : A.
Proof using wfΣ hrel hRefl hSR hO2 hWhnfOf hTest hDeepSound hDCR hCaseIrrel.
  intros hA ht st.
  destruct (hWhnfOf _ _ _ hA) as (B & rA & wB).
  assert (htB : Σ ;;; Γ |- t : B)
    by (eapply (retype_along_red hO2); [exact rA|exact ht]).
  assert (hvB : Σ ;;; Γ |- v : B) by exact (hSR _ _ _ _ htB st).
  destruct (hWhnfOf _ _ _ hvB) as (v' & rv & wv).
  eapply cc_red.
  - exact hA.
  - exact rA.
  - exact wB.
  - exact rv.
  - exact wv.
  - exact (red_typed_step _ _ _ _ _ _ _ htB st rv).
  - exact wv.
  - exact (algo_refl_whnf wB wv (red_typed_target _ _ _ _ _ _ rv)).
Qed.

(** [cc_red_prepend] for the TYPE rather than for the two subjects.  This one
    is NOT a matter of prepending a step to the derivation's own type
    reduction: that reduction is indexed at the sort the reduct is typed at,
    and the sort the source is typed at is a different variable.  So the step
    is absorbed the other way, by (O4): the type before the step and the type
    after it are convertible, by the mirrored strategy step above. This is
    exactly the conversion premise that (O4) consumes. *)
Lemma cc_red_type_prepend {Γ pb t u A A1 s} :
  Σ ;;; Γ |- A : tSort s ->
  Σ ;;; Γ |- A ⇝w A1 ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A1 ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A.
Proof using hrel hRefl wfΣ hSR hO2 hO4 hWhnfOf hTest hDeepSound hDCR hCaseIrrel.
  intros hA st h.
  assert (hS : Σ ;;; Γ |- tSort s : tSort (Sort.super s))
    by (apply type_Sort; [exact (typing_wf_local hA)|exact (typing_wf_sort wfΣ hA)]).
  eapply hO4; [exact h|exact hA|].
  exact (whred1_algo_sym hS hA st).
Qed.


(** [cumul_LetIn], goal 12, modulo that one statement.  The conclusion type
    [tLetIn na t ty codom] is itself a zeta redex, so the type is stepped by
    [cc_red_type_prepend] before the two subjects are stepped by
    [cc_red_prepend]; the two subjects are then retyped at the stepped type,
    which is [retype_along_red] along the one step sequence.  As in
    [complete_step], the induction hypothesis is at [Conv] and the conclusion
    at [pb], and (O6) covers the difference. *)
Lemma complete_LetIn (hLetSubst : ConvCheckSubstLetStatement Σ)
  {Γ pb na na' t t' ty ty' codom s s2 u u'} :
  eq_binder_annot na na' ->
  lift_typing typing Σ Γ
    (Judge (Some t) ty (Some s) (Some na.(binder_relevance))) ->
  Σ ;;; Γ ⊢ t ≤S[Conv] t' : ty ->
  Σ ;;; Γ ⊢ t ≤A[Conv] t' : ty ->
  Σ ;;; Γ ⊢ ty ≤S[Conv] ty' : tSort s ->
  Σ ;;; Γ ⊢ ty ≤A[Conv] ty' : tSort s ->
  Σ ;;; Γ ,, vdef na t ty |- codom : tSort s2 ->
  Σ ;;; Γ ,, vdef na t ty ⊢ u ≤S[Conv] u' : codom ->
  Σ ;;; Γ ,, vdef na t ty ⊢ u ≤A[Conv] u' : codom ->
  Σ ;;; Γ ⊢ tLetIn na t ty u ≤A[pb] tLetIn na' t' ty' u' : tLetIn na t ty codom.
Proof using hrel hRefl wfΣ hSR hO2 hO4 hWhnfOf hSpecTyped hTest hDeepSound hDCR hCaseIrrel.
  intros hna hj htS htA htyS htyA hcod huS huA.
  destruct (hSpecTyped _ _ _ _ _ htS) as [htt htt'].
  destruct (hSpecTyped _ _ _ _ _ huS) as [huu huu'].
  destruct (hSpecTyped _ _ _ _ _
              (cumul_LetIn typing Σ Γ pb na na' t t' ty ty' codom s s2 u u'
                 hna hj htS htyS hcod huS)) as [hLet hLet'].
  (* The [tLetIn] type's sort is [hcod]'s, which the rule now carries, so this
     is [type_LetIn_sort] rather than validity. *)
  pose (sl := s2).
  pose proof (hT := type_LetIn_sort (lift_sorting_forget_univ hj) hcod).
  pose proof (hzeta := wh_zeta Σ Γ na t ty codom).
  assert (rr : red_typed typing Σ Γ (tSort sl)
                 (tLetIn na t ty codom) (codom {0 := t}))
    by exact (red_typed_step _ _ _ _ _ _ _ hT hzeta
                (red_typed_refl _ _ _ _ _ (hSR _ _ _ _ hT hzeta))).
  assert (hLetc : Σ ;;; Γ |- tLetIn na t ty u : codom {0 := t})
    by (eapply (retype_along_red hO2); [exact rr|exact hLet]).
  assert (hLetc' : Σ ;;; Γ |- tLetIn na' t' ty' u' : codom {0 := t})
    by (eapply (retype_along_red hO2); [exact rr|exact hLet']).
  eapply (cc_red_type_prepend hT hzeta).
  eapply cc_red_prepend;
    [apply wh_zeta|apply wh_zeta|exact hLetc|exact hLetc'|].
  destruct pb.
  - exact (hLetSubst Γ na t t' ty codom u u' htt htt' huu huu' htA huA).
  - exact (hO6 Σ Γ _ _ _
             (hLetSubst Γ na t t' ty codom u u' htt htt' huu huu' htA huA)).
Qed.

(* ========================================================================== *)
(** * 4. Transitivity: the strategy replaces confluence                       *)
(*                                                                            *)
(*  Goal 1, [cumul_Trans], is the case the (O8) note of PCUICAlgoConv.v puts  *)
(*  out of scope, on the grounds that transitivity of the algorithmic         *)
(*  relation needs confluence of [red1] and so Newman's lemma.  That is true  *)
(*  of an algorithm whose reduction is an arbitrary [red1].  It is NOT true   *)
(*  here, and this section is what the deterministic strategy buys.           *)
(*                                                                            *)
(*  [cc_red] is the only rule of the checking layer, so two composable        *)
(*  derivations both reduce the SAME type and the SAME middle term to weak    *)
(*  head normal form.  [whnf_unique], which rests on [whred1_det] alone,      *)
(*  says those normal forms are equal.  So the two derivations meet, and      *)
(*  transitivity of the checking layer follows from transitivity at the whnf  *)
(*  layer, with no confluence and no normalisation anywhere in the argument.  *)
(* ========================================================================== *)


(** Goal 1 is CLOSED, in Conversion/PCUICAlgoConvTrans.v: [conv_whnf_trans]
    there PROVES transitivity at the whnf layer, and [conv_check_trans] and
    [complete_Trans] follow it, by the argument the banner above describes.
    Nothing in this file uses either of them, so they live where the whnf
    layer statement is a theorem rather than a hypothesis. *)


(* ========================================================================== *)
(** * 5. Two neutrals, at any type                                            *)
(*                                                                            *)
(*  Six of the remaining cases ([cumul_Const], [cumul_App], [cumul_Case],     *)
(*  [cumul_Proj], [cumul_Fix], [cumul_CoFix]) build a NEUTRAL comparison and  *)
(*  then have to inject it at the type the specification rule concludes at.   *)
(*  The algorithm has three neutral injection rules, [cd_ne] at a neutral     *)
(*  type, [cd_ne_type] at a sort and [cd_ne_ind] at an applied inductive, and *)
(*  a weak head normal TYPE has exactly one more shape: a PRODUCT.  There is  *)
(*  no neutral rule there, deliberately, because at a product type the only   *)
(*  rule is [cd_eta_fun]; two neutrals of function type are compared by eta   *)
(*  expanding both and comparing the applications.                            *)
(*                                                                            *)
(*  So the whole of what those six cases share is isolated here as ONE        *)
(*  statement, and the three shapes that already have a rule are discharged.  *)
(* ========================================================================== *)


(* -------------------------------------------------------------------------- *)
(** ** The two branches of reflexivity at a PRODUCT type                      *)
(*                                                                            *)
(*  The branches of the recursion [AlgoReflStatement] stands for are listed   *)
(*  at its definition in Conversion/PCUICOpenStatements.v, which says which   *)
(*  of them are inversion of typing.  These two are not, and they are settled *)
(*  here because they need [cc_red_prepend] and [eta_beta_step] of section 3d *)
(*  and [hProdNe] above.                                                      *)
(* -------------------------------------------------------------------------- *)

(** Reflexivity at a product type when the subject is a LAMBDA, and it is FREE.

    [cd_eta_fun] applies on the nose: the subject is a weak head normal form,
    both its typing premises are the one derivation, and its eta premise
    compares [tApp (lift0 1 (tLambda na' ty b)) (tRel 0)] with ITSELF.  That
    term is a BETA REDEX contracting to [b], by [subst_rel0_lift_id] of
    Conversion/PCUICAlgoConvProps.v, so [cc_red_prepend] takes one step on
    each side and what is left is
    reflexivity at [b], a STRICT SUBTERM of the subject, in the context
    extended by the PRODUCT's binder.  Nothing beyond the recursion itself is
    consumed, which is the point: the branch costs a subterm and no new
    hypothesis. *)
Lemma refl_eta_lambda {Γ na A0 B0 na' ty b} :
  Σ ;;; Γ |- tLambda na' ty b : tProd na A0 B0 ->
  Σ ;;; Γ ⊢ tLambda na' ty b ≤D[Conv] tLambda na' ty b : tProd na A0 B0.
Proof using wfΣ hrel hRefl hSR hO2 hValid hTest hDeepSound hDCR hCaseIrrel.
  intro hL.
  destruct (hValid _ _ _ hL) as (sp & hP).
  pose proof (hj := inversion_Prod_binder hP na A0 B0 eq_refl).
  pose proof (wfΓ := typing_wf_local hL).
  assert (wfΓ' : wf_local Σ (Γ ,, vass na A0))
    by exact (localenv_cons_abs wfΓ hj).
  assert (hrel0 : Σ ;;; Γ ,, vass na A0 |- tRel 0 : lift0 1 A0)
    by exact (type_Rel Σ _ 0 (vass na A0) wfΓ' eq_refl).
  assert (hPw : Σ ;;; Γ ,, vass na A0
                  |- tProd na (lift0 1 A0) (lift 1 1 B0) : tSort sp)
    by exact (weakening Σ Γ [vass na A0] _ _ wfΣ wfΓ' hP).
  assert (happ : Σ ;;; Γ ,, vass na A0
                   |- tApp (lift0 1 (tLambda na' ty b)) (tRel 0) : B0).
  { pose proof (h := type_App Σ (Γ ,, vass na A0) (lift0 1 (tLambda na' ty b))
                      na (lift0 1 A0) (lift 1 1 B0) sp (tRel 0) hPw
                      (weakening Σ Γ [vass na A0] _ _ wfΣ wfΓ' hL) hrel0).
    rewrite subst_rel0_lift_id in h. exact h. }
  assert (hb : Σ ;;; Γ ,, vass na A0 |- b : B0)
    by exact (hSR _ _ _ _ happ eta_beta_step).
  eapply cd_eta_fun;
    [exact hj|exact hL|exact hL|apply whnf_tLambda|apply whnf_tLambda|].
  eapply cc_red_prepend;
    [apply eta_beta_step|apply eta_beta_step|exact happ|exact happ|].
  exact (hRefl _ _ _ hb).
Qed.

(** Reflexivity at a product type when the subject is NOT a lambda: the branch
    that resists, and the answer to "is it [NeutralAtProdStatement]?" is YES
    FOR THE NEUTRAL PART AND NO FOR THE BRANCH.

    At a NEUTRAL subject it is exactly [NeutralAtProdStatement] instantiated at
    [u := t], which is what this lemma is, and it is why that statement is not
    a hypothesis peculiar to the six neutral cases of (O8): reflexivity needs
    it too, and needs it at the very shape those cases do.

    What it is not is the WHOLE branch.  A weak head normal form of function
    type need be neither a lambda nor a neutral: [whnf] also admits an applied
    inductive, an applied constructor and an applied cofixpoint, and each of
    those has a PRODUCT type whenever its spine is SHORT of the declared arity,
    [list] at [Type -> Type] being the standard example.  (The remaining three
    shapes of [whnf], [tSort], [tProd] and [tPrim], are not left over: the two
    type formers at a product type are [no_type_former_at_prod], which this
    development already parks, and [type_Prim] is commented out on this
    branch.)  [cd_eta_fun] is the only rule at a product type that can take a
    short spine, so those too have to be eta expanded, one argument at a time,
    until the spine is complete and [cd_Ind], [cd_Construct] or [cd_CoFix]
    applies.  That is NOT a new residue: it is
    goal 5's, recorded in section 6 as [cumul_Ind] at a type whose weak head
    normal form is a product, and the measure there is available (the remaining
    arity, read off the declaration).

    This lemma is UNCONDITIONAL: [hProdNe] above is [neutral_at_prod] of
    Conversion/PCUICAlgoConvEta.v, whose header explains the measure that
    makes the eta recursion terminate.  That file carries the same corollary,
    [refl_at_prod_neutral_proved]. *)
Lemma refl_at_prod_neutral {Γ t na A0 B0 M} :
  whne Σ Γ t -> Σ ;;; Γ |- t : tProd na A0 B0 ->
  Σ ;;; Γ ⊢ t ~W[Conv] t ▹ M ->
  Σ ;;; Γ ⊢ t ≤D[Conv] t : tProd na A0 B0.
Proof using hProdNe.
  intros w ht h. exact (hProdNe Γ Conv t t na A0 B0 M w w ht ht h).
Qed.

(** The [cd_Sort] branch of reflexivity.  The type index is a sort because the
    case analysis on the type's weak head normal form put us here, so what is
    left is the four side conditions of [cd_Sort] and its two universe
    comparisons.

    [compare_sort Σ Conv s0 s0] is reflexivity of the sort comparison and free.
    The bound [compare_sort Σ Conv (Sort.super s0) S] is exactly [hSortChain],
    applied to the chain [typing_sort_type] reads off the typing derivation.
    The three [wf_sort]s come from [typing_wf_universes], which gives them for
    both the subject and its type at once. *)
Lemma refl_at_sort {Γ s0 S} :
  Σ ;;; Γ |- tSort s0 : tSort S ->
  Σ ;;; Γ ⊢ tSort s0 ≤D[Conv] tSort s0 : tSort S.
Proof using wfΣ hSortChain.
  intro h.
  pose proof (ws0 := typing_sort_wf h s0 eq_refl).
  apply cd_Sort.
  - exact (typing_wf_local h).
  - exact ws0.
  - exact ws0.
  - exact (typing_wf_sort wfΣ h).
  - apply compare_sort_refl.
  - exact (hSortChain Γ (Sort.super s0) S (typing_sort_type h s0 eq_refl)).
Qed.

(** Both sort-indexed branches at the CHECKING layer, which is where
    [AlgoReflStatement] is stated, through one [cc_red] wrapper.

    The reduction of the type is an INPUT, since it is the case analysis of the
    eventual reflexivity theorem that produces it; the subject does not reduce
    at all, being a weak head normal form already.  What the wrapper adds is
    that nothing else is needed: [retype_along_red] moves the subject's typing
    along the type's reduction, and the branch lemma then applies at the
    reduced type. *)
Lemma refl_check_of_whnf {Γ t A S s} :
  whnf Σ Γ t ->
  Σ ;;; Γ |- A : tSort s ->
  red_typed typing Σ Γ (tSort s) A (tSort S) ->
  Σ ;;; Γ |- t : A ->
  (Σ ;;; Γ |- t : tSort S -> Σ ;;; Γ ⊢ t ≤D[Conv] t : tSort S) ->
  Σ ;;; Γ ⊢ t ≤A[Conv] t : A.
Proof using wfΣ hO2.
  intros w hA rA h k.
  pose proof (h' := retype_along_red hO2 rA _ h).
  eapply cc_red.
  - exact hA.
  - exact rA.
  - apply whnf_tSort.
  - apply red_typed_refl. exact h'.
  - exact w.
  - apply red_typed_refl. exact h'.
  - exact w.
  - exact (k h').
Qed.

(** [cd_Sort] at the checking layer. *)
Lemma refl_at_sort_check {Γ s0 A S s} :
  Σ ;;; Γ |- A : tSort s ->
  red_typed typing Σ Γ (tSort s) A (tSort S) ->
  Σ ;;; Γ |- tSort s0 : A ->
  Σ ;;; Γ ⊢ tSort s0 ≤A[Conv] tSort s0 : A.
Proof using wfΣ hSortChain hO2.
  intros hA rA h.
  eapply refl_check_of_whnf; [apply whnf_tSort|exact hA|exact rA|exact h|].
  intro h'. exact (refl_at_sort h').
Qed.

(** The [cd_Prod] branch, and it costs NOTHING the [cd_Sort] branch did not
    already cost.

    [cd_Prod] mirrors [type_Prod] premise for premise, so [prod_type] of
    Conversion/PCUICWhnfTypeShape.v carries what the rule wants at the base of
    its chain and [prod_type_chain] hands it back: the two sorts, the
    [lift_typing] of the domain, the typing of the codomain in the extended
    context, and a [sort_chain] from [Sort.sort_of_product s1 s2] for the rest.
    So the universe bound is [hSortChain] again, at a different base sort,
    which is why that statement was generalised away from [Sort.super].

    The two comparison premises are reflexivity at the domain and at the
    codomain, both STRICT SUBTERMS of the subject, the second under the
    product's own binder, so they are the recursion and not a new assumption;
    the measure note above [AlgoReflStatement] covers passing under a binder. *)
Lemma refl_at_prod {Γ na a b S} :
  Σ ;;; Γ |- tProd na a b : tSort S ->
  Σ ;;; Γ ⊢ tProd na a b ≤D[Conv] tProd na a b : tSort S.
Proof using wfΣ hSortChain hRefl hTest hDeepSound hDCR hCaseIrrel.
  intro h.
  destruct (prod_type_chain (typing_prod_type h na a b eq_refl))
    as [s1 [s2 [ha [hb ch]]]].
  pose proof (hacopy := ha).
  destruct hacopy as (_ & s1' & hA & es1 & hrel1).
  cbn in hA, es1. subst s1'.
  apply (cd_Prod typing Σ Γ Conv na na a a b b s1 s2 S).
  - reflexivity.
  - exact ha.
  - exact ha.
  - exact (wf_sort_product (typing_wf_sort wfΣ hA) (typing_wf_sort wfΣ hb)).
  - exact (typing_wf_sort wfΣ h).
  - exact (hSortChain Γ (Sort.sort_of_product s1 s2) S ch).
  - exact (hRefl Γ a (tSort s1) hA).
  - exact (hRefl (Γ ,, vass na a) b (tSort s2) hb).
Qed.

(** [cd_Prod] at the checking layer, through the same wrapper. *)
Lemma refl_at_prod_check {Γ na a b A S s} :
  Σ ;;; Γ |- A : tSort s ->
  red_typed typing Σ Γ (tSort s) A (tSort S) ->
  Σ ;;; Γ |- tProd na a b : A ->
  Σ ;;; Γ ⊢ tProd na a b ≤A[Conv] tProd na a b : A.
Proof using wfΣ hSortChain hRefl hO2 hTest hDeepSound hDCR hCaseIrrel.
  intros hA rA h.
  eapply refl_check_of_whnf; [apply whnf_tProd|exact hA|exact rA|exact h|].
  intro h'. exact (refl_at_prod h').
Qed.

(* ========================================================================== *)
(** * Reflexivity at the NEUTRAL judgement                                    *)
(*                                                                            *)
(*  Three of the seven [cn_*] rules conclude at the DECLARATION's own type,    *)
(*  exactly where their [type_*] counterpart concludes, so they need the base  *)
(*  of the typing chain and nothing about its endpoint: no residue at all,     *)
(*  unlike [cd_Sort] and [cd_Prod], whose rules conclude at an arbitrary sort  *)
(*  under a bound.  [cn_Rel] is the fourth and is already discharged, by       *)
(*  [refl_at_tRel] below.                                                     *)
(*                                                                            *)
(*  The other three, [cn_App], [cn_Case] and [cn_Proj], are a different        *)
(*  species: each compares a SUBTERM at the [~W] layer, so each needs the      *)
(*  neutral recursion to return an inferred type and then needs that type      *)
(*  related to the one inversion gives, which is (O14).  See the note at the   *)
(*  end of this block.                                                        *)
(* ========================================================================== *)

(** Reflexivity of the mfixpoint comparison, from the two [All]s that
    [type_Fix] and [type_CoFix] already carry.  Both components are the
    recursion at a strict subterm, the body under the fixpoint's own context
    extension. *)
Lemma refl_mfixpoint {Γ mfix} :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  cumul_mfixpoint (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A) Γ mfix mfix.
Proof using hRefl hTest hDeepSound hDCR hCaseIrrel.
  intros hty hbody.
  eapply All_All2; [exact (All_prod _ _ _ _ hty hbody)|].
  intros d [ht hb].
  destruct ht as (_ & s & hdty & _). cbn in hdty.
  destruct hb as (hdbody & _). cbn in hdbody.
  exists s.
  split; [exact (hRefl Γ d.(dtype) (tSort s) hdty)|].
  split; [exact (hRefl (Γ ,,, fix_context mfix) d.(dbody) _ hdbody)|].
  split; reflexivity.
Qed.

(** [cn_Const].  The rule concludes at [cst_type@[u]], which is [type_Const]'s
    own conclusion, so the chain's endpoint plays no part. *)
Lemma refl_ne_const {Γ c u T} :
  Σ ;;; Γ |- tConst c u : T ->
  ∑ decl, Σ ;;; Γ ⊢ tConst c u ~N[Conv] tConst c u ▹ decl.(cst_type)@[u].
Proof using Type.
  intro h.
  destruct (typing_const_base h c u eq_refl) as [decl [wfΓ [hdecl hcu]]].
  exists decl.
  apply (cn_Const typing Σ Γ Conv c decl u u wfΓ hdecl hcu hcu).
  reflexivity.
Qed.

(** [cn_Fix].  Same shape: [decl.(dtype)] is [type_Fix]'s conclusion. *)
Lemma refl_ne_fix {Γ mfix idx T} :
  Σ ;;; Γ |- tFix mfix idx : T ->
  ∑ decl, Σ ;;; Γ ⊢ tFix mfix idx ~N[Conv] tFix mfix idx ▹ decl.(dtype).
Proof using hRefl hTest hDeepSound hDCR hCaseIrrel.
  intro h.
  destruct (typing_fix_base h mfix idx eq_refl)
    as [decl [wfΓ [hguard [hnth [hty [hbody hwf]]]]]].
  exists decl.
  exact (cn_Fix typing Σ Γ Conv mfix mfix idx decl hnth wfΓ hguard hguard
           hty hbody hty hbody hwf hwf (refl_mfixpoint hty hbody)).
Qed.

(** [cn_CoFix].  The rule is UNREACHABLE, a bare [tCoFix] not being [whne];
    the branch is proved anyway so that the case analysis is total without a
    separate unreachability argument. *)
Lemma refl_ne_cofix {Γ mfix idx T} :
  Σ ;;; Γ |- tCoFix mfix idx : T ->
  ∑ decl, Σ ;;; Γ ⊢ tCoFix mfix idx ~N[Conv] tCoFix mfix idx ▹ decl.(dtype).
Proof using hRefl hTest hDeepSound hDCR hCaseIrrel.
  intro h.
  destruct (typing_cofix_base h mfix idx eq_refl)
    as [decl [wfΓ [hguard [hnth [hty [hbody hwf]]]]]].
  exists decl.
  exact (cn_CoFix typing Σ Γ Conv mfix mfix idx decl hnth wfΓ hguard hguard
           hty hbody hty hbody hwf hwf (refl_mfixpoint hty hbody)).
Qed.

(** The step the other three [cn_*] rules all need: a [~N] derivation exposes
    its inferred type at the [~W] layer.  [conv_ne_subject_typed] of
    Conversion/PCUICAlgoConvEta.v types the SUBJECT at the inferred type,
    [hValid] gives that type a sort, and [hWhnfOf] reduces it; [cnw_red] is
    then the rule.  Nothing here is about reflexivity. *)
Lemma ne_to_ne_whnf {Γ pb t u B} :
  Σ ;;; Γ ⊢ t ~N[Conv] u ▹ B -> ∑ M, Σ ;;; Γ ⊢ t ~W[pb] u ▹ M.
Proof using wfΣ hO2 hValid hWhnfOf.
  intro h.
  assert (ht : Σ ;;; Γ |- t : B) by (eapply (conv_ne_subject_typed (hO2 Σ wfΣ)); eassumption).
  destruct (hValid _ _ _ ht) as (s & hB).
  destruct (hWhnfOf Γ (tSort s) B hB) as (M & rB & wM).
  exists M. exact (cnw_red typing Σ Γ pb t u B M s h hB rB wM).
Qed.

(** [cn_Proj], given the neutral recursion.  The scrutinee's inferred type is
    whatever the recursion returns; [NeutralIndTypeStatement] is what turns it
    into the inductive application the rule wants, and [complete_Proj] below
    already takes that statement for (O8)'s own projection case.  So this
    branch costs the recursion and NOTHING that was not already on the bill. *)
Lemma refl_ne_proj (hReflNe : AlgoReflNeStatement Σ)
  (hNeInd : NeutralIndTypeStatement Σ) {Γ p c T} :
  whne Σ Γ c -> Σ ;;; Γ |- tProj p c : T ->
  ∑ B, Σ ;;; Γ ⊢ tProj p c ~N[Conv] tProj p c ▹ B.
Proof using wfΣ hO2 hValid hWhnfOf hProjSort hCtorParams hRecordProj gv.
  intros w h.
  destruct (inversion_Proj h)
    as (ui & mdecl & idecl & cdecl & pdecl & args & hdecl & hc & hlen & _).
  destruct (hReflNe Γ c _ w hc) as [B hne].
  destruct (ne_to_ne_whnf (pb := Conv) hne) as [M hW].
  destruct (hNeInd Γ c c p.(proj_ind) ui args M w w hc hW)
    as (univ' & args' & eM & elen & hcM).
  subst M.
  destruct (hProjSort Γ p c univ' mdecl idecl cdecl pdecl args'
              (typing_wf_local hcM) hdecl hcM (validity_mod gv hcM)
              (eq_trans elen hlen)) as (_ & sp & hsp & _). cbn in hsp.
  eexists.
  exact (cn_Proj typing Σ Γ Conv p c c univ' mdecl idecl cdecl pdecl args' sp
           hdecl (eq_trans elen hlen) hsp hW).
Qed.

(** [cn_App], given the neutral recursion.  The rule wants the head's inferred
    type exposed as a PRODUCT, and the argument compared at THAT product's
    domain rather than at the one inversion of [tApp] supplies.  Both come from
    [conv_check_tProd_inv] of Conversion/PCUICAlgoConvProps.v, which is
    injectivity of [tProd] for the algorithmic comparison and is proved there
    outright, under no hypothesis at all.

    So this branch does not wait on injectivity of [tProd] for the
    SPECIFICATION, which is what [telescope_chain_app] carries and what the
    branch was recorded as blocked on.  The algorithmic relation is
    syntax-directed, so its own injectivity is free; what the inversion leaves
    is the [cd_PI] escape, and there the type index is a SORT, so
    [no_sort_at_sProp] closes it.

    The two disjuncts differ only in whether the inferred type is the very
    product inversion gave: if it is, the argument's reflexivity is already at
    the right domain; if it is another product, (O4) moves it there along the
    domain comparison the inversion returns, whose target is typed by (O3)
    composed with [cumulSpec0_typing]. *)
Lemma refl_ne_app (hReflNe : AlgoReflNeStatement Σ) {Γ t a T} :
  whne Σ Γ t -> whne Σ Γ (tApp t a) ->
  Σ ;;; Γ |- tApp t a : T ->
  ∑ B, Σ ;;; Γ ⊢ tApp t a ~N[Conv] tApp t a ▹ B.
Proof using wfΣ hO2 hValid hWhnfOf hSort hNeTypeEqA hO4 hRefl hBeta
      hIotaIdx hCtorParams hRecordProj hCtorSpine hO14 gaps
      hTest hDeepSound hDCR hCaseIrrel.
  intros wt wta h.
  destruct (inversion_App h) as (na & A & B0 & ht & ha & hret).
  destruct (hReflNe Γ t _ wt ht) as [C hne].
  assert (hC : Σ ;;; Γ |- t : C) by (eapply (conv_ne_subject_typed (hO2 Σ wfΣ)); eassumption).
  destruct (hNeTypeEqA Γ t (tProd na A B0) C wt ht hC) as [s' hcmp].
  destruct (conv_check_tProd_inv hcmp)
    as (C' & rC & wC' & [[eq1 | (na' & A' & B' & s1 & s2 & eq2 & eba & hdom
                                 & hcod & hsrt)] | hirr]).
  - (* the inferred type IS the product inversion of [tApp] gave *)
    subst C'. eexists. eapply cn_App.
    + exact (red_typed_target _ _ _ _ _ _ rC).
    + eapply cnw_red; [exact hne| |exact rC|exact wC'].
      exact (red_typed_source _ _ _ _ _ _ rC).
    + exact (hRefl Γ a A ha).
    + exact wta.
    + exact wta.
  - (* another product, with the two domains compared *)
    subst C'.
    pose proof (@algo_impl_spec_check_of cf Σ wfΣ hBeta hIotaIdx
                  hDeepSound hCtorParams hRecordProj hCtorSpine hO14) as hO3A.
    assert (hA' : Σ ;;; Γ |- A' : tSort s1)
      by exact (snd (hSpecTyped Γ Conv A A' (tSort s1)
                       (hO3A Γ Conv A A' (tSort s1) hdom))).
    eexists. eapply cn_App.
    + exact (red_typed_target _ _ _ _ _ _ rC).
    + eapply cnw_red; [exact hne| |exact rC|exact wC'].
      exact (red_typed_source _ _ _ _ _ _ rC).
    + eapply hO4; [exact (hRefl Γ a A ha)|exact hA'|].
      exact hdom.
    + exact wta.
    + exact wta.
  - (* the [cd_PI] escape: the index is a sort, and a sort is not irrelevant *)
    exfalso. exact (sort_not_irrelevant_of_no_sort_at_sProp hSort Γ s' hirr).
Qed.


(** [WhnfTypeShapeStatement] is NOT a new species of debt.
    Conversion/PCUICWhnfTypeShape.v proves it, [whnf_type_shape], from three
    narrower statements: [no_ctor_spine_type_at_sort], which
    Conversion/PCUICTypeShape.v reduces to two statements about inductive
    arities and which [no_ctor_spine_type_at_sort_from_reach] of
    PCUICRecordEta.v derives from [arity_reach_not_sort];
    [no_lambda_at_sort]; and [no_cofix_spine_at_sort].  The last two are split
    there into a typing half, proved, and a conversion half,
    [no_prod_chain_to_sort] and [no_cofix_chain_to_sort], each saying only
    that no chain of [Cumul] steps takes the head's own type to a sort.  The
    primitive case needs nothing at all, [type_Prim] being commented out on
    this branch.  This definition is that three statement form; the section
    itself uses [hShape], which [whnf_type_shape_of_reach] builds from
    [hArityReach] and [hProdChain]. *)
Definition whnf_type_shape_of
  (hCtor : @no_ctor_spine_type_at_sort cf Σ)
  (hLam : @no_lambda_at_sort cf Σ)
  (hCoFix : @no_cofix_spine_at_sort cf Σ) : WhnfTypeShapeStatement Σ
  := @whnf_type_shape cf Σ wfΣ hCtor hLam hCoFix.

(** Two neutrals with a neutral comparison are comparable at ANY well formed
    type.  Three of the four shapes are one of the algorithm's own rules; the
    fourth is eta. *)
Theorem neutral_at_any_type
  {Γ pb t u A M s} :
  whnf Σ Γ A -> Σ ;;; Γ |- A : tSort s ->
  whne Σ Γ t -> whne Σ Γ u ->
  Σ ;;; Γ |- t : A -> Σ ;;; Γ |- u : A ->
  Σ ;;; Γ ⊢ t ~W[Conv] u ▹ M ->
  Σ ;;; Γ ⊢ t ≤D[pb] u : A.
Proof using hProdNe hShape.
  intros wA hA wt wu ht hu hne.
  destruct (hShape _ _ _ wA hA) as [[(s0 & ->)|(na & A0 & B0 & ->)]
                                   |[(i & univ & args & ->)|wneA]].
  - eapply cd_ne_type; [exact ht|exact hu|exact wt|exact wu|exact hne].
  - exact (hProdNe Γ pb t u na A0 B0 M wt wu ht hu hne).
  - eapply cd_ne_ind; [exact ht|exact hu|exact wt|exact wu|exact hne].
  - eapply cd_ne; [exact ht|exact hu|exact wneA|exact wt|exact wu|exact hne].
Qed.

(** The same at the CHECKING layer, which is what the six cases actually need:
    the type is normalised first, the two neutrals are already weak head
    normal forms, and [neutral_at_any_type] closes at the normal form. *)
Theorem neutral_conv_check
  {Γ pb t u A M} :
  whne Σ Γ t -> whne Σ Γ u ->
  Σ ;;; Γ |- t : A -> Σ ;;; Γ |- u : A ->
  Σ ;;; Γ ⊢ t ~W[Conv] u ▹ M ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A.
Proof using wfΣ hSR hO2 hWhnfOf hValid hProdNe hShape.
  intros wt wu ht hu hne.
  destruct (hValid _ _ _ ht) as (s & hA).
  destruct (hWhnfOf _ _ _ hA) as (B & rA & wB).
  assert (htB : Σ ;;; Γ |- t : B)
    by (eapply (retype_along_red hO2); [exact rA|exact ht]).
  assert (huB : Σ ;;; Γ |- u : B)
    by (eapply (retype_along_red hO2); [exact rA|exact hu]).
  eapply cc_red.
  - exact hA.
  - exact rA.
  - exact wB.
  - apply red_typed_refl. exact htB.
  - apply whnf_ne. exact wt.
  - apply red_typed_refl. exact huB.
  - apply whnf_ne. exact wu.
  - exact (neutral_at_any_type wB
             (red_typed_target _ _ _ _ _ _ rA) wt wu htB huB hne).
Qed.

(** Packaging: a neutral comparison, whose inferred type is a type, injected
    at whatever type the two subjects have.  This is the interface the six
    neutral cases of (O8) use. *)
Theorem ne_to_check
  {Γ pb t u M A sM} :
  Σ ;;; Γ ⊢ t ~N[Conv] u ▹ M ->
  Σ ;;; Γ |- M : tSort sM ->
  whne Σ Γ t -> whne Σ Γ u ->
  Σ ;;; Γ |- t : A -> Σ ;;; Γ |- u : A ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A.
Proof using wfΣ hSR hO2 hWhnfOf hValid hProdNe hShape.
  intros hne hM wt wu ht hu.
  destruct (hWhnfOf _ _ _ hM) as (B & rM & wB).
  eapply (neutral_conv_check wt wu ht hu).
  eapply cnw_red; [exact hne|exact hM|exact rM|exact wB].
Qed.

(** The BASE CASE of the neutral half of reflexivity, and it CLOSES.

    The account of [AlgoReflStatement] at its definition in
    Conversion/PCUICOpenStatements.v says that the branch where the subject is
    neutral wants reflexivity of the NEUTRAL judgement, by an induction
    structural on the [whne] derivation with a case per rule of [conv_ne].
    This is [cn_Rel], its base case, and it is free: [cn_Rel]
    takes the inferred type from a TYPING premise rather than from
    [nth_error Γ n] (see the note at the rule, and (O14)), so the very
    derivation that says [tRel n] is well typed is the neutral comparison of
    [tRel n] with itself, and [ne_to_check] then injects it at whatever type
    the variable has.

    So reflexivity at a VARIABLE is discharged, at ANY type, under the two
    hypotheses this section already takes for the six neutral cases of (O8)
    and nothing else.  The [whne] premise is not a restriction that can be
    dropped: a [tRel] bound to a BODY is not neutral, [wh_rel] unfolds it, and
    at such a variable reflexivity is the reduction case rather than this
    one. *)
Lemma refl_at_tRel
  {Γ n A} :
  whne Σ Γ (tRel n) -> Σ ;;; Γ |- tRel n : A ->
  Σ ;;; Γ ⊢ tRel n ≤A[Conv] tRel n : A.
Proof using wfΣ hSR hO2 hWhnfOf hValid hProdNe hShape.
  intros w h.
  destruct (hValid _ _ _ h) as (s & hA).
  exact (ne_to_check (cn_Rel typing Σ Γ Conv n A h) hA w w h h).
Qed.

(** [cumul_Const], goal 8, at an OPAQUE constant.  A transparent one is not a
    neutral, [wh_delta] unfolds it, so that half of the rule is a reduction
    case and not this one; see section 6. *)
Lemma complete_Const_opaque
  {Γ pb c decl u u'} :
  wf_local Σ Γ ->
  declared_constant Σ c decl ->
  decl.(cst_body) = None ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  consistent_instance_ext Σ decl.(cst_universes) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  Σ ;;; Γ ⊢ tConst c u ≤A[pb] tConst c u' : decl.(cst_type)@[u].
Proof using wfΣ hSR hO2 hWhnfOf hSpecTyped hValid hProdNe hShape.
  intros hwf hd hb hc hc' hcmp.
  destruct (hSpecTyped _ _ _ _ _
              (cumul_Const typing Σ Γ pb c decl u u' hwf hd hc hc' hcmp))
    as [ht hu].
  destruct (hValid _ _ _ ht) as (sM & hM).
  eapply (ne_to_check
            (cn_Const typing Σ Γ Conv c decl u u' hwf hd hc hc' hcmp) hM).
  - eapply whne_tConst; [exact hd|exact hb].
  - eapply whne_tConst; [exact hd|exact hb].
  - exact ht.
  - exact hu.
Qed.

(** A bare fixpoint is ALWAYS neutral: with no arguments the recursive one is
    never reached, so [whne_tFix_short] applies whenever the fixpoint unfolds
    and [whne_tFix_undef] when it does not.  This is what makes [cumul_Fix]
    close outright rather than splitting into a neutral half and a stepping
    half the way [cumul_App], [cumul_Case] and [cumul_Proj] do: those three
    have a subject that can be a redex, and a bare [tFix] cannot. *)
Lemma whne_tFix_bare {Γ mfix idx} : whne Σ Γ (tFix mfix idx).
Proof using Type.
  destruct (unfold_fix mfix idx) as [[narg fn]|] eqn:e.
  - eapply (whne_tFix_short _ _ _ _ [] narg fn e). now destruct narg.
  - eapply (whne_tFix_undef _ _ _ _ [] e).
Qed.

(** [cumul_Fix], goal 15, CLOSED. *)
Lemma complete_Fix
  {Γ pb mfix mfix' idx decl} :
  nth_error mfix idx = Some decl ->
  wf_local Σ Γ ->
  fix_guard Σ Γ mfix -> fix_guard Σ Γ mfix' ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
  wf_fixpoint Σ mfix -> wf_fixpoint Σ mfix' ->
  cumul_mfixpoint (fun Δ t u A => Σ ;;; Δ ⊢ t ≤S[Conv] u : A) Γ mfix mfix' ->
  cumul_mfixpoint (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A) Γ mfix mfix' ->
  Σ ;;; Γ ⊢ tFix mfix idx ≤A[pb] tFix mfix' idx : decl.(dtype).
Proof using wfΣ hSR hO2 hWhnfOf hSpecTyped hValid hProdNe hShape.
  intros hnth hwf hg hg' ht hb ht' hb' hwfx hwfx' hcvS hcvA.
  destruct (hSpecTyped _ _ _ _ _
              (cumul_Fix typing Σ Γ pb mfix mfix' idx decl hnth hwf hg hg'
                 ht hb ht' hb' hwfx hwfx' hcvS)) as [hty hty'].
  destruct (hValid _ _ _ hty) as (sM & hM).
  eapply (ne_to_check
            (cn_Fix typing Σ Γ Conv mfix mfix' idx decl hnth hwf hg hg'
               ht hb ht' hb' hwfx hwfx' hcvA) hM).
  - exact whne_tFix_bare.
  - exact whne_tFix_bare.
  - exact hty.
  - exact hty'.
Qed.

(** [cumul_CoFix], goal 16, CLOSED, and NOT through [ne_to_check].

    This is where [cd_CoFix] earns its place.  A bare cofixpoint is a VALUE
    and not a neutral, so the route [complete_Fix] takes is closed: none of
    [cd_ne], [cd_ne_type], [cd_ne_ind] accepts a [tCoFix] subject.  Without
    [cd_CoFix] no rule of the algorithm would relate two DISTINCT cofixpoints
    with convertible bodies at all: a cofixpoint spine never takes a strategy
    step, so [cc_red] cannot reduce either side away, and every other rule is
    at the wrong head or the wrong type.

    With the rule the case is the shape of [complete_Construct] instead:
    normalise the type, retype both cofixpoints along that reduction, and
    apply the rule at the normal form.  The two subjects are already weak head
    normal forms, [whnf_tCoFix], so the two term reductions of [cc_red] are
    reflexivities.  The rule's last two premises are what carry the
    re-indexing from [dtype decl] to the normal form [B], and the second of
    them IS the type's own reduction read as a conversion, [whred_algo]. *)
Lemma complete_CoFix {Γ pb mfix mfix' idx decl} :
  nth_error mfix idx = Some decl ->
  wf_local Σ Γ ->
  cofix_guard Σ Γ mfix -> cofix_guard Σ Γ mfix' ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix' ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix') Γ) mfix' ->
  wf_cofixpoint Σ mfix -> wf_cofixpoint Σ mfix' ->
  cumul_mfixpoint (fun Δ t u A => Σ ;;; Δ ⊢ t ≤S[Conv] u : A) Γ mfix mfix' ->
  cumul_mfixpoint (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A) Γ mfix mfix' ->
  Σ ;;; Γ ⊢ tCoFix mfix idx ≤A[pb] tCoFix mfix' idx : decl.(dtype).
Proof using hrel hRefl wfΣ hSR hO2 hWhnfOf hSpecTyped hValid hTest hDeepSound hDCR hCaseIrrel.
  intros hnth hwf hg hg' ht hb ht' hb' hwfx hwfx' hcvS hcvA.
  destruct (hSpecTyped _ _ _ _ _
              (cumul_CoFix typing Σ Γ pb mfix mfix' idx decl hnth hwf hg hg'
                 ht hb ht' hb' hwfx hwfx' hcvS)) as [hty hty'].
  destruct (hValid _ _ _ hty) as (s & hA).
  destruct (hWhnfOf _ _ _ hA) as (B & rA & wB).
  assert (htB : Σ ;;; Γ |- tCoFix mfix idx : B)
    by (eapply (retype_along_red hO2); [exact rA|exact hty]).
  assert (htB' : Σ ;;; Γ |- tCoFix mfix' idx : B)
    by (eapply (retype_along_red hO2); [exact rA|exact hty']).
  assert (hS : Σ ;;; Γ |- tSort s : tSort (Sort.super s))
    by (apply type_Sort; [exact hwf|exact (typing_wf_sort wfΣ hA)]).
  eapply cc_red.
  - exact hA.
  - exact rA.
  - exact wB.
  - apply red_typed_refl. exact htB.
  - exact (whnf_tCoFix _ _ _ _ []).
  - apply red_typed_refl. exact htB'.
  - exact (whnf_tCoFix _ _ _ _ []).
  - eapply cd_CoFix;
      [exact hnth|exact hwf|exact hg|exact hg'|exact ht|exact hb|exact ht'
      |exact hb'|exact hwfx|exact hwfx'|exact hcvA
      |exact (red_typed_target _ _ _ _ _ _ rA)|].
    exact (whred_algo hS hA (red_typed_whred rA)).
Qed.

(** The dual of [cc_red_prepend]: a strategy step in front of BOTH sides can
    also be removed.  This is where determinism does the work.  [cc_red] is the
    only rule of the checking layer, so the derivation reduces [t] to a weak
    head normal form; [t] takes a step, so it is not one already, so that
    reduction is not empty; and its first step is [t ⇝w t1] by [whred1_det].
    Removing it leaves the rest of the same sequence. *)
Lemma cc_red_strip {Γ pb t t1 u u1 A} :
  Σ ;;; Γ |- t ⇝w t1 -> Σ ;;; Γ |- u ⇝w u1 ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A ->
  Σ ;;; Γ ⊢ t1 ≤A[pb] u1 : A.
Proof using wfΣ hrel hTest hDeepSound hDCR hCaseIrrel.
  intros st su h. depelim h.
  rename r0 into rt, r1 into ru, w0 into wt, w1 into wu.
  assert (rt1 : red_typed typing Σ Γ B t1 t').
  { depelim rt.
    - exfalso. exact (whnf_whred1 (hTest := hTest) wt st).
    - rewrite (whred1_det st w0). exact rt. }
  assert (ru1 : red_typed typing Σ Γ B u1 u').
  { depelim ru.
    - exfalso. exact (whnf_whred1 (hTest := hTest) wu su).
    - rewrite (whred1_det su w0). exact ru. }
  eapply cc_red; [exact t0|exact r|exact w|exact rt1|exact wt|exact ru1|exact wu|].
  exact c.
Qed.

(** One-sided strips.  [cc_red_strip] above needs both sides to step, and the
    eta case needs to walk two reduction sequences of DIFFERENT lengths, so
    each side is peeled on its own. *)
Lemma cc_red_strip_l {Γ pb t t1 u A} :
  Σ ;;; Γ |- t ⇝w t1 ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ ⊢ t1 ≤A[pb] u : A.
Proof using wfΣ hrel hTest hDeepSound hDCR hCaseIrrel.
  intros st h. depelim h.
  rename r0 into rt, r1 into ru, w0 into wt, w1 into wu.
  assert (rt1 : red_typed typing Σ Γ B t1 t').
  { depelim rt.
    - exfalso. exact (whnf_whred1 (hTest := hTest) wt st).
    - rewrite (whred1_det st w0). exact rt. }
  eapply cc_red; [exact t0|exact r|exact w|exact rt1|exact wt|exact ru|exact wu|].
  exact c.
Qed.

Lemma cc_red_strip_r {Γ pb t u u1 A} :
  Σ ;;; Γ |- u ⇝w u1 ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ ⊢ t ≤A[pb] u1 : A.
Proof using wfΣ hrel hTest hDeepSound hDCR hCaseIrrel.
  intros su h. depelim h.
  rename r0 into rt, r1 into ru, w0 into wt, w1 into wu.
  assert (ru1 : red_typed typing Σ Γ B u1 u').
  { depelim ru.
    - exfalso. exact (whnf_whred1 (hTest := hTest) wu su).
    - rewrite (whred1_det su w0). exact ru. }
  eapply cc_red; [exact t0|exact r|exact w|exact rt|exact wt|exact ru1|exact wu|].
  exact c.
Qed.

Lemma cc_red_strip_whred_l {Γ pb t t1 u A} :
  whred (Σ := Σ) Γ t t1 ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ ⊢ t1 ≤A[pb] u : A.
Proof using wfΣ hrel hTest hDeepSound hDCR hCaseIrrel.
  induction 1 as [t0|t0 w0 v0 s0 _ ih]; [exact (fun h => h)|].
  intro h. exact (ih (cc_red_strip_l s0 h)).
Qed.

Lemma cc_red_strip_whred_r {Γ pb t u u1 A} :
  whred (Σ := Σ) Γ u u1 ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ ⊢ t ≤A[pb] u1 : A.
Proof using wfΣ hrel hTest hDeepSound hDCR hCaseIrrel.
  induction 1 as [u0|u0 w0 v0 s0 _ ih]; [exact (fun h => h)|].
  intro h. exact (ih (cc_red_strip_r s0 h)).
Qed.

(** ** 5b. Eta, goal 28

    [cd_eta_fun] demands that both subjects be weak head normal forms, and
    [cumul_η_fun] carries no such premise, so the case has to normalise both
    sides and move the rule's eta premise along with them.  Moving it is what
    the one-sided strips above are for: the eta premise compares two
    APPLICATIONS of the lifted subjects, and a step of a subject becomes a
    step of the application by [wh_app], so the premise for the normal forms
    is the given premise with those steps peeled off. *)

(** One step, weakened by one assumption.  This is [whred1_rename] of
    Conversion/PCUICAlgoConvRename.v at the one renaming that matters here,
    and it carries that lemma's premise, a TYPING of the subject. *)
Lemma whred1_lift1 {Γ na A T t v} :
  wf_local Σ Γ -> wf_local Σ (Γ ,, vass na A) ->
  Σ ;;; Γ |- t : T ->
  Σ ;;; Γ |- t ⇝w v ->
  Σ ;;; Γ ,, vass na A |- lift0 1 t ⇝w lift0 1 v.
Proof using wfΣ hDCR.
  intros wf wext hty st.
  assert (rc : ren_change (Σ := Σ) Γ (Γ ,, vass na A) (lift_renaming 1 0)).
  { exact (weakening_ren_change hDCR (Γ := Γ) (Γ' := [vass na A]) (Δ := []) wf wext). }
  rewrite !lift_rename.
  exact (whred1_rename hDCR rc st hty).
Qed.

(** A whole sequence, weakened the same way.  The typing is threaded because
    each step of [whred1_lift1] asks for one. *)
Lemma whred_lift1 {Γ na A T t v} :
  wf_local Σ Γ -> wf_local Σ (Γ ,, vass na A) ->
  Σ ;;; Γ |- t : T ->
  whred (Σ := Σ) Γ t v ->
  whred (Σ := Σ) (Γ ,, vass na A) (lift0 1 t) (lift0 1 v).
Proof using wfΣ hSR hDCR hTest hDeepSound hCaseIrrel.
  intros wf wext hty h.
  induction h as [t0|t0 w0 v0 s0 _ ih] in T, hty |- *; [constructor|].
  econstructor.
  - exact (whred1_lift1 wf wext hty s0).
  - exact (ih _ (hSR _ _ _ _ hty s0)).
Qed.

(** A sequence under an application, by [wh_app]. *)
Lemma whred_app_l {Γ f f' a} :
  whred (Σ := Σ) Γ f f' -> whred (Σ := Σ) Γ (tApp f a) (tApp f' a).
Proof using Type hDCR hTest hDeepSound hCaseIrrel.
  induction 1 as [f0|f0 g0 h0 s0 _ ih]; [constructor|].
  econstructor; [exact (wh_app _ _ _ _ _ s0)|exact ih].
Qed.

(** [cumul_η_fun], goal 28, CLOSED. *)
Lemma complete_eta_fun {Γ pb na t u A B} :
  lift_typing typing Σ Γ (j_vass na A) ->
  Σ ;;; Γ |- t : tProd na A B ->
  Σ ;;; Γ |- u : tProd na A B ->
  Σ ;;; Γ ,, vass na A ⊢ tApp (lift0 1 t) (tRel 0)
       ≤A[Conv] tApp (lift0 1 u) (tRel 0) : B ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : tProd na A B.
Proof using wfΣ hrel hSR hO2 hWhnfOf hValid hTest hDeepSound hDCR hCaseIrrel.
  intros hj ht hu heta.
  assert (wf : wf_local Σ Γ) by exact (typing_wf_local ht).
  assert (wext : wf_local Σ (Γ ,, vass na A))
    by exact (All_local_env_snoc (decl := vass na A) wf hj).
  destruct (hWhnfOf _ _ _ ht) as (t' & rt & wt).
  destruct (hWhnfOf _ _ _ hu) as (u' & ru & wu).
  destruct (hValid _ _ _ ht) as (s & hP).
  eapply cc_red.
  - exact hP.
  - apply red_typed_refl. exact hP.
  - apply whnf_tProd.
  - exact rt.
  - exact wt.
  - exact ru.
  - exact wu.
  - eapply cd_eta_fun.
    + exact hj.
    + exact (red_typed_target _ _ _ _ _ _ rt).
    + exact (red_typed_target _ _ _ _ _ _ ru).
    + exact wt.
    + exact wu.
    + eapply cc_red_strip_whred_r;
        [exact (whred_app_l (whred_lift1 wf wext hu (red_typed_whred ru)))|].
      eapply cc_red_strip_whred_l;
        [exact (whred_app_l (whred_lift1 wf wext ht (red_typed_whred rt)))|].
      exact heta.
Qed.


(** [cumul_Const], goal 8, CLOSED, in its two halves.  An OPAQUE constant is
    neutral and goes through [ne_to_check]; a TRANSPARENT one is not, since
    [wh_delta] unfolds it, so both sides take one strategy step and
    [cc_red_prepend] reduces the case to the two instantiated bodies. *)
Lemma complete_Const
  (hInst : ConstBodyInstanceStatement Σ)
  {Γ pb c decl u u'} :
  wf_local Σ Γ ->
  declared_constant Σ c decl ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  consistent_instance_ext Σ decl.(cst_universes) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  Σ ;;; Γ ⊢ tConst c u ≤A[pb] tConst c u' : decl.(cst_type)@[u].
Proof using wfΣ hrel hSR hO2 hWhnfOf hSpecTyped hValid hProdNe hShape hTest hDeepSound hDCR hCaseIrrel.
  intros hwf hd hc hc' hcmp.
  destruct (decl.(cst_body)) as [body|] eqn:hb.
  - destruct (hSpecTyped _ _ _ _ _
                (cumul_Const typing Σ Γ pb c decl u u' hwf hd hc hc' hcmp))
      as [ht hu].
    eapply cc_red_prepend.
    + eapply wh_delta; [exact hd|exact hb].
    + eapply wh_delta; [exact hd|exact hb].
    + exact ht.
    + exact hu.
    + destruct pb; [exact (hInst Γ c decl u u' body hd hb hc hc' hcmp ht)|].
      exact (hO6 Σ Γ _ _ _ (hInst Γ c decl u u' body hd hb hc hc' hcmp ht)).
  - exact (complete_Const_opaque hwf hd hb hc hc' hcmp).
Qed.


(** [cumul_η_record], goal 29.  The type is an applied inductive, hence
    already a weak head normal form, so [cc_red] only has to normalise the two
    subjects; the rest is the residue above and [cd_eta_record]. *)
Lemma complete_eta_record (hEtaRec : EtaRecordConverseStatement Σ)
  {Γ pb t u p mdecl idecl cdecl pdecl univ args} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  Σ ;;; Γ |- t : mkApps (tInd p.(proj_ind) univ) args ->
  Σ ;;; Γ |- u : mkApps (tInd p.(proj_ind) univ) args ->
  Σ ;;; Γ ⊢ mkApps (tConstruct p.(proj_ind) 0 univ)
              (args ++ mapi (fun i _ =>
                 tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) t)
                 idecl.(ind_projs))
       ≤A[Conv] mkApps (tConstruct p.(proj_ind) 0 univ)
              (args ++ mapi (fun i _ =>
                 tProj (mkProjection p.(proj_ind) mdecl.(ind_npars) i) u)
                 idecl.(ind_projs))
       : mkApps (tInd p.(proj_ind) univ) args ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : mkApps (tInd p.(proj_ind) univ) args.
Proof using wfΣ hWhnfOf hValid.
  intros hd ht hu heta.
  destruct (hValid _ _ _ ht) as (s & hA).
  destruct (hWhnfOf _ _ _ ht) as (t' & rt & wt).
  destruct (hWhnfOf _ _ _ hu) as (u' & ru & wu).
  destruct (hEtaRec Γ t u t' u' p mdecl idecl cdecl pdecl univ args
              hd ht hu rt wt ru wu heta) as [hlen halli].
  eapply cc_red.
  - exact hA.
  - apply red_typed_refl. exact hA.
  - apply whnf_tInd.
  - exact rt.
  - exact wt.
  - exact ru.
  - exact wu.
  - eapply cd_eta_record.
    + exact hd.
    + exact hlen.
    + exact (red_typed_target _ _ _ _ _ _ rt).
    + exact (red_typed_target _ _ _ _ _ _ ru).
    + exact wt.
    + exact wu.
    + exact halli.
Qed.

(* ========================================================================== *)
(** * 5d. Goal 14, [cumul_Proj]                                              *)
(*                                                                            *)
(*  The rule hands the scrutinee comparison at the CHECKING layer and         *)
(*  [cn_Proj] wants it at the NEUTRAL one.  Recovering it is NOT inversion,   *)
(*  and the tempting shortcut, that a checking comparison between two         *)
(*  neutrals yields a neutral one, is FALSE: two distinct variables of an     *)
(*  IRRELEVANT inductive type are related by [cd_PI] with no neutral          *)
(*  comparison between them at all.  What the case does instead is normalise  *)
(*  the two scrutinees and CASE on the resulting [conv_whnf] derivation.      *)
(*  The type is an applied inductive, which is already a weak head normal     *)
(*  form, so the checking derivation reduces only the two subjects, and five  *)
(*  of the eleven rules of [conv_whnf] can conclude at an applied inductive.  *)
(*  None of the five is a reflexivity rule, so this case does not depend on   *)
(*  reflexivity.                                                              *)
(*                                                                            *)
(*  - [cd_ne_ind], the branch [cn_Proj] was written for.  It does NOT hand    *)
(*    the comparison at the type wanted: the rule leaves the inferred type    *)
(*    [M] existential and unrelated to the conclusion type, deliberately (see *)
(*    its design note in Conversion/PCUICAlgoConv.v), while [cn_Proj] reads   *)
(*    the instance and the parameters off the scrutinee's comparison.  This   *)
(*    is [NeutralIndTypeStatement] below.                                     *)
(*  - [cd_PI], the inductive type is irrelevant.  Whether the two             *)
(*    projections are still comparable turns on whether the PROJECTION's type *)
(*    is irrelevant too, which does not follow from anything here; that is    *)
(*    [ProjIrrelevantStatement] below, and with it [complete_PI] closes the   *)
(*    branch.                                                                 *)
(*  - [cd_eta_record], whose [Alli] of projection comparisons is exactly what *)
(*    this case wants, at the projection index in question.  It delivers them *)
(*    at the NORMAL FORM of the scrutinee while the conclusion type is built  *)
(*    from the scrutinee itself, so the branch closes modulo                  *)
(*    [ProjTypeRedStatement] below and (O4).                                  *)
(*  - [cd_Construct] and [cd_CoFix], where both projections are REDEXES,      *)
(*    by [wh_proj] and by [wh_cofix_proj].  [complete_Proj_step] does both,   *)
(*    modulo [ProjStepStatement] below.                                       *)
(*                                                                            *)
(*  The other six rules are ruled out by the shape of the type index alone:   *)
(*  [cd_ne] wants a NEUTRAL type and an applied inductive is a value;         *)
(*  [cd_ne_type], [cd_Sort], [cd_Prod] and [cd_Ind] conclude at a sort and    *)
(*  [cd_eta_fun] at a product.                                                *)
(* ========================================================================== *)

(** A [tProj] whose scrutinee is not neutral is not a weak head normal form:
    the only [whnf] rule that could take it is [whnf_ne], the value rules all
    having a canonical head. *)
Lemma whnf_tProj_whne {Γ p t} : whnf Σ Γ (tProj p t) -> whne Σ Γ t.
Proof using wfΣ hrel hTest hDeepSound hDCR hCaseIrrel.
  intro h. eapply whne_tProj_inv. eapply whnf_whne; [exact h|reflexivity].
Qed.

(** The scrutinee's own reduction, read under the projection.  [wh_proj_c] is
    the congruence and [hSR] keeps the typing at the FIXED type of the whole
    projection supplied at every intermediate term, which is what [red_typed]
    demands. *)
Lemma red_typed_proj {Γ T p t v} :
  Σ ;;; Γ |- tProj p t : T ->
  whred (Σ := Σ) Γ t v ->
  red_typed typing Σ Γ T (tProj p t) (tProj p v).
Proof using hSR.
  intros ht h. induction h as [t0|t0 w0 v0 s0 _ ih] in T, ht |- *.
  - apply red_typed_refl. exact ht.
  - eapply red_typed_step; [exact ht|exact (wh_proj_c _ _ _ _ _ s0)|].
    exact (ih _ (hSR _ _ _ _ ht (wh_proj_c _ _ _ _ _ s0))).
Qed.

(** A term that is not a weak head normal form takes a step.  This is
    [hWhnfOf] read backwards, not progress: the sequence it returns is not
    empty, and its first step is the one wanted. *)
Lemma whnf_or_step {Γ A t} :
  Σ ;;; Γ |- t : A -> (whnf Σ Γ t -> False) -> ∑ v, Σ ;;; Γ |- t ⇝w v.
Proof using hWhnfOf.
  intros ht hnw. destruct (hWhnfOf _ _ _ ht) as (v & r & wv).
  depelim r; [exfalso; exact (hnw wv)|]. eexists; eassumption.
Qed.





(** The two branches whose projections are redexes, [cd_Construct] and
    [cd_CoFix], share this shape: the scrutinee's normal form is not neutral,
    so the projection is not a weak head normal form either, so it steps; one
    step on each side is absorbed by [cc_red_prepend]; and what is left is
    [ProjStepStatement] at the normal form's own projection type, moved to
    the conclusion type by (O4) and [ProjTypeRedStatement]. *)
Lemma complete_Proj_step
  (hProjTyRed : ProjTypeRedStatement Σ) (hProjStep : ProjStepStatement Σ)
  {Γ pb p mdecl idecl cdecl pdecl u args c cn cn'} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  #|args| = ind_npars mdecl ->
  Σ ;;; Γ |- c : mkApps (tInd p.(proj_ind) u) args ->
  red_typed typing Σ Γ (mkApps (tInd p.(proj_ind) u) args) c cn ->
  whnf Σ Γ cn -> whnf Σ Γ cn' ->
  (whne Σ Γ cn -> False) -> (whne Σ Γ cn' -> False) ->
  Σ ;;; Γ |- cn : mkApps (tInd p.(proj_ind) u) args ->
  Σ ;;; Γ |- cn' : mkApps (tInd p.(proj_ind) u) args ->
  Σ ;;; Γ ⊢ cn ≤D[Conv] cn' : mkApps (tInd p.(proj_ind) u) args ->
  Σ ;;; Γ |- tProj p cn : subst0 (c :: List.rev args) pdecl.(proj_type)@[u] ->
  Σ ;;; Γ |- tProj p cn' : subst0 (c :: List.rev args) pdecl.(proj_type)@[u] ->
  Σ ;;; Γ ⊢ tProj p cn ≤A[pb] tProj p cn'
       : subst0 (c :: List.rev args) pdecl.(proj_type)@[u].
Proof using wfΣ hrel hO2 hWhnfOf hValid hO4 hTest hDeepSound hDCR hCaseIrrel.
  intros hd hlen hc rc wcn wcn' hne hne' hcn hcn' hcd hpcn hpcn'.
  destruct (whnf_or_step hpcn (fun h => hne (whnf_tProj_whne h))) as (v & sv).
  destruct (whnf_or_step hpcn' (fun h => hne' (whnf_tProj_whne h))) as (v' & sv').
  eapply cc_red_prepend; [exact sv|exact sv'|exact hpcn|exact hpcn'|].
  destruct (hValid _ _ _ hpcn) as (sT & hT).
  assert (hmove : Σ ;;; Γ ⊢ v ≤A[Conv] v'
                   : subst0 (c :: List.rev args) pdecl.(proj_type)@[u]).
  { eapply hO4;
      [exact (hProjStep Γ p mdecl idecl cdecl pdecl u args cn cn' v v'
                hd hlen wcn wcn' hcn hcn' hcd sv sv')
      |exact hT
      |exact (hProjTyRed Γ p mdecl idecl cdecl pdecl u args c cn sT
                hd hlen hc rc hT)]. }
  destruct pb; [exact hmove|exact (hO6 Σ Γ _ _ _ hmove)].
Qed.

(** [cumul_Proj], goal 14, CLOSED modulo the four statements above, and the
    two [ne_to_check] carries.  The six branches are the ones the banner of
    this section lists. *)
Lemma complete_Proj
  (hNeInd : NeutralIndTypeStatement Σ)
  (hProjIrrel : ProjIrrelevantStatement Σ)
  (hProjTyRed : ProjTypeRedStatement Σ)
  (hProjStep : ProjStepStatement Σ)
  {Γ pb p c c' u mdecl idecl cdecl pdecl args s} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  #|args| = ind_npars mdecl ->
  (* the sort [cumul_Proj] now carries; the specification hands it over, so
     this direction only has to pass it on *)
  Σ ;;; Γ |- subst0 (c :: List.rev args) pdecl.(proj_type)@[u] : tSort s ->
  Σ ;;; Γ ⊢ c ≤S[Conv] c' : mkApps (tInd p.(proj_ind) u) args ->
  Σ ;;; Γ ⊢ c ≤A[Conv] c' : mkApps (tInd p.(proj_ind) u) args ->
  Σ ;;; Γ ⊢ tProj p c ≤A[pb] tProj p c'
       : subst0 (c :: List.rev args) pdecl.(proj_type)@[u].
Proof using wfΣ hrel hSR hO2 hWhnfOf hSpecTyped hValid hO4 hProdNe hShape hTest hDeepSound hDCR hCaseIrrel.
  intros hd hlen hs hcS hcA.
  destruct (hSpecTyped _ _ _ _ _ hcS) as [hc hc'].
  destruct (hSpecTyped _ _ _ _ _
              (cumul_Proj typing Σ Γ pb p c c' u mdecl idecl cdecl pdecl args s
                 hd hlen hs hcS)) as [hpc hpc'].
  depelim hcA.
  rewrite (red_typed_at_whnf (hTest := hTest) (whnf_tInd _ _ _ _ _) r) in r0, r1, w, c0.
  clear r.
  rename t' into cn, u' into cn', r0 into rc, r1 into rc', w0 into wcn,
         w1 into wcn', c0 into hcd.
  assert (hcn : Σ ;;; Γ |- cn : mkApps (tInd p.(proj_ind) u) args)
    by exact (red_typed_target _ _ _ _ _ _ rc).
  assert (hcn' : Σ ;;; Γ |- cn' : mkApps (tInd p.(proj_ind) u) args)
    by exact (red_typed_target _ _ _ _ _ _ rc').
  assert (hpcn : Σ ;;; Γ |- tProj p cn
                 : subst0 (c :: List.rev args) pdecl.(proj_type)@[u])
    by exact (whred_typed hpc (red_typed_whred (red_typed_proj hpc
                (red_typed_whred rc)))).
  assert (hpcn' : Σ ;;; Γ |- tProj p cn'
                  : subst0 (c :: List.rev args) pdecl.(proj_type)@[u])
    by exact (whred_typed hpc' (red_typed_whred (red_typed_proj hpc'
                (red_typed_whred rc')))).
  eapply (conv_check_red_l hO2 (red_typed_proj hpc (red_typed_whred rc))).
  eapply (conv_check_red_r hO2 (red_typed_proj hpc' (red_typed_whred rc'))).
  depelim hcd.
  - (* cd_ne: an applied inductive is not neutral *)
    exfalso. exact (whne_tInd_False w0).
  - (* cd_ne_type: its type is a sort *)
    exfalso. now apply mkApps_tSort_inv in H as [_ [=]].
  - (* cd_ne_ind *)
    destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
    noconf hhd. subst args0.
    destruct (hNeInd Γ cn cn' p.(proj_ind) u args M w0 w1 hcn c0)
      as (univ' & args' & hM & hlen' & hcnM).
    subst M.
    assert (hlen'' : #|args'| = ind_npars mdecl) by (rewrite hlen'; exact hlen).
    (* [type_Proj] and [cn_Proj] both carry the sort of the projection's
       instantiated type, and the instance here is a NEW one, so it comes from
       [hProjSort] rather than from the premises. *)
    destruct (hProjSort Γ p cn univ' mdecl idecl cdecl pdecl args'
                (typing_wf_local hcnM) hd hcnM (validity_mod gv hcnM) hlen'')
      as (_ & sM' & hsM' & _). cbn in hsM'.
    assert (hprojM : Σ ;;; Γ |- tProj p cn
                     : subst0 (cn :: List.rev args') pdecl.(proj_type)@[univ'])
      by (eapply type_Proj;
            [exact hd|exact hcnM|exact hlen''|exact hsM']).
    destruct (hValid _ _ _ hprojM) as (sM & hM).
    eapply (ne_to_check
              (cn_Proj typing Σ Γ Conv p cn cn' univ' mdecl idecl cdecl pdecl
                 args' sM' hd hlen'' hsM' c0) hM).
    + apply whne_tProj. exact w0.
    + apply whne_tProj. exact w1.
    + exact hpcn.
    + exact hpcn'.
  - (* cd_PI *)
    exact (complete_PI hpcn hpcn'
             (hProjIrrel Γ p mdecl idecl cdecl pdecl u args c hd hlen hc i)).
  - (* cd_eta_fun: its type is a product *)
    exfalso. now apply mkApps_tProd_inv in H as [_ [=]].
  - (* cd_eta_record *)
    destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
    noconf hhd.
    assert (hdi : declared_inductive Σ p.(proj_ind) mdecl idecl)
      by exact (proj1 (proj1 hd)).
    assert (hdi0 : declared_inductive Σ ind mdecl0 idecl0)
      by exact (proj1 (proj1 d)).
    rewrite <- H0 in hdi0.
    unshelve eapply declared_inductive_to_gen in hdi, hdi0; tea.
    destruct (declared_inductive_inj hdi0 hdi) as [em ei].
    assert (eind : ind = p.(proj_ind)) by (symmetry; exact H0).
    assert (enargs : nargs = ind_npars mdecl0) by reflexivity.
    clearbody ind nargs.
    subst ind nargs mdecl0 idecl0. subst args0.
    assert (enp : #|args| = p.(proj_npars))
      by (rewrite hlen; exact (proj2 (proj2 hd))).
    pose proof (hAl := Alli_nth_error _ _ _ _ _ _ a (proj1 (proj2 hd))).
    cbn in hAl. rewrite enp in hAl.
    assert (ep : mkProjection p.(proj_ind) p.(proj_npars) p.(proj_arg) = p)
      by (destruct p; reflexivity).
    rewrite ep in hAl.
    destruct (hValid _ _ _ hpcn) as (sT & hT).
    assert (hmove : Σ ;;; Γ ⊢ tProj p cn ≤A[Conv] tProj p cn'
                    : subst0 (c :: List.rev args) pdecl.(proj_type)@[u]).
    { eapply hO4;
        [exact hAl|exact hT
        |exact (hProjTyRed Γ p mdecl idecl cdecl pdecl u args c cn sT
                  hd hlen hc rc hT)]. }
    destruct pb; [exact hmove|exact (hO6 Σ Γ _ _ _ hmove)].
  - (* cd_Sort: its type is a sort *)
    exfalso. now apply mkApps_tSort_inv in H as [_ [=]].
  - (* cd_Prod: its type is a sort *)
    exfalso. now apply mkApps_tSort_inv in H as [_ [=]].
  - (* cd_Ind: its type is a sort *)
    exfalso. now apply mkApps_tSort_inv in H as [_ [=]].
  - (* cd_Construct: both projections are redexes *)
    eapply (complete_Proj_step hProjTyRed hProjStep hd hlen hc rc wcn wcn');
      [exact (fun h => whne_tConstruct_False h)
      |exact (fun h => whne_tConstruct_False h)
      |exact hcn|exact hcn'| |exact hpcn|exact hpcn'].
    eapply cd_Construct; eassumption.
  - (* cd_CoFix: both projections are redexes *)
    eapply (complete_Proj_step hProjTyRed hProjStep hd hlen hc rc wcn wcn');
      [exact (fun h => whne_tCoFix_False (args := []) h)
      |exact (fun h => whne_tCoFix_False (args := []) h)
      |exact hcn|exact hcn'| |exact hpcn|exact hpcn'].
    eapply cd_CoFix; eassumption.
Qed.


(* ========================================================================== *)
(** * 5e. Goal 13, [cumul_Case]                                              *)
(*                                                                            *)
(*  Same shape as section 5d at the scrutinee, and the same first move:       *)
(*  the conclusion type is normalised by [cc_red] on its own, the two         *)
(*  scrutinees are normalised, and [wh_case] carries their reductions under   *)
(*  the two case terms so that (O13) absorbs them.                            *)
(*                                                                            *)
(*  What is NOT the same is the split.  For a [tProj] the six rules of        *)
(*  [conv_whnf] that conclude at an applied inductive each said something     *)
(*  usable about the projection, so section 5d cases on the rule.  For a      *)
(*  [tCase] they do not: what the algorithm does next with [tCase ci p cn brs] *)
(*  depends on ONE thing, whether the scrutinee [cn] is neutral, since that   *)
(*  is exactly when the case term is itself a weak head normal form           *)
(*  ([whne_tCase] one way, [whnf_whne] and [whne_tCase_inv] the other).  So   *)
(*  the split here is on whether each of the two case terms is normal, which  *)
(*  [hWhnfOf] decides, and it has three outcomes, not six:                    *)
(*                                                                            *)
(*  - BOTH normal, so both scrutinees are neutral.  This is the branch        *)
(*    [cn_Case] was written for, and it is [CaseNeutralStatement] below.      *)
(*  - BOTH step, so each side is an iota redex or a cofix unfolding.  This is *)
(*    [CaseStepStatement] below; one step on each side is absorbed by         *)
(*    [cc_red_prepend], so no transitivity enters here either.                *)
(*  - MIXED, one normal and one stepping.  [conv_whnf_ind_mixed] below shows  *)
(*    this can only come from [cd_PI] or from [cd_eta_record]: every other    *)
(*    rule that concludes at an applied inductive either equates the two      *)
(*    normal forms, or carries neutrality of both, or gives both the same     *)
(*    canonical head.  It is [CaseMixedStatement] below.                      *)
(*                                                                            *)
(*  The five rules therefore map onto the three outcomes: [cd_ne_ind] is      *)
(*  always the first, [cd_Construct] and [cd_CoFix] always the second, and    *)
(*  only [cd_PI] and [cd_eta_record] can produce the third.                   *)
(* ========================================================================== *)

Lemma whnf_tCase_whne {Γ ci pr t brs} :
  inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
  whnf Σ Γ (tCase ci pr t brs) -> whne Σ Γ t.
Proof using wfΣ hrel hTest hDeepSound hDCR hCaseIrrel.
  intros hlook h. eapply (whne_tCase_inv hlook).
  eapply whnf_whne; [exact h|reflexivity].
Qed.

Lemma red_typed_case {Γ T ci pr t v brs} :
  inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
  Σ ;;; Γ |- tCase ci pr t brs : T ->
  whred (Σ := Σ) Γ t v ->
  red_typed typing Σ Γ T (tCase ci pr t brs) (tCase ci pr v brs).
Proof using hSR.
  intros hlook ht h. induction h as [t0|t0 w0 v0 s0 _ ih] in T, ht |- *.
  - apply red_typed_refl. exact ht.
  - (* [wh_case] now records a typing of the scrutinee, which [type_Case]
       supplies at every term of the sequence *)
    destruct (inversion_Case ht)
      as (indices & ps & mdecl & idecl & isdecl & hret & hc & hside & hbrs & _).
    pose proof (hstep := wh_case Σ Γ ci pr t0 w0 brs _ hc hlook s0).
    eapply red_typed_step; [exact ht|exact hstep|].
    exact (ih _ (hSR _ _ _ _ ht hstep)).
Qed.

(** Two weak head normal forms compared at an applied inductive type that
    DISAGREE on neutrality can only have been compared by [cd_PI] or by
    [cd_eta_record].  This is what confines the mixed outcome, and it is the
    one place where the rule by rule analysis of section 5d is still worth
    doing here: [cd_ne_ind] carries neutrality of both, [cd_Construct] and
    [cd_CoFix] give both a canonical head and so neither is neutral, and the
    remaining six rules cannot conclude at an applied inductive at all. *)
Lemma conv_whnf_ind_mixed {Γ pb t u i univ args} :
  Σ ;;; Γ ⊢ t ≤D[pb] u : mkApps (tInd i univ) args ->
  ((whne Σ Γ t × (whne Σ Γ u -> False))
   + ((whne Σ Γ t -> False) × whne Σ Γ u)) ->
  is_irrelevant typing Σ Γ (mkApps (tInd i univ) args)
  + (∑ pr mdecl0 idecl0 cdecl0 pdecl0,
       declared_projection Σ pr mdecl0 idecl0 cdecl0 pdecl0
       × (pr.(proj_ind) = i)).
Proof using Type.
  intros h hmix. depelim h.
  - (* cd_ne: an applied inductive is not neutral *)
    exfalso. exact (whne_tInd_False w).
  - (* cd_ne_type: its type is a sort *)
    exfalso. now apply mkApps_tSort_inv in H as [_ [=]].
  - (* cd_ne_ind: both subjects are neutral *)
    exfalso. destruct hmix as [[hx hy]|[hx hy]]; [exact (hy w0)|exact (hx w)].
  - (* cd_PI *)
    now left.
  - (* cd_eta_fun: its type is a product *)
    exfalso. now apply mkApps_tProd_inv in H as [_ [=]].
  - (* cd_eta_record: the type is a RECORD *)
    right. destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd _].
    noconf hhd. do 5 eexists. split; [eassumption|reflexivity].
  - (* cd_Sort: its type is a sort *)
    exfalso. now apply mkApps_tSort_inv in H as [_ [=]].
  - (* cd_Prod: its type is a sort *)
    exfalso. now apply mkApps_tSort_inv in H as [_ [=]].
  - (* cd_Ind: its type is a sort *)
    exfalso. now apply mkApps_tSort_inv in H as [_ [=]].
  - (* cd_Construct: neither subject is neutral *)
    exfalso. destruct hmix as [[hx _]|[_ hy]];
      [exact (whne_tConstruct_False hx)|exact (whne_tConstruct_False hy)].
  - (* cd_CoFix: neither subject is neutral *)
    exfalso. destruct hmix as [[hx _]|[_ hy]];
      [exact (whne_tCoFix_False (args := []) hx)
      |exact (whne_tCoFix_False (args := []) hy)].
Qed.




(** The three way split, at the two normalised scrutinees.  [hWhnfOf] is what
    decides which of the three outcomes obtains, on each side independently:
    the sequence it returns is empty exactly when the case term is already a
    weak head normal form. *)
Lemma complete_Case_at_whnf
  (hCaseNe : CaseNeutralStatement Σ) (hCaseStep : CaseStepStatement Σ)
  (hCaseMix : CaseMixedStatement Σ)
  {Γ pb ci p p' pty ps c cn cn' brs brs' typs indices mdecl idecl} :
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  (* [wh_case] and [whne_tCase] now read the relevance off the inductive's
     DECLARATION, so the congruence at a match is the relevant one; an
     irrelevant match either fires [wh_iota_irrel] or is stuck by
     [whne_tCase_irrel], neither of which walks into the scrutinee. *)
  inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
                       indices predctx ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
                     ptm brs ->
  cumul_predicate (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A)
                  (compare_universe Σ Conv) Γ p p' pty ps ->
  cumul_branches (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A) Γ p brs brs' typs ->
  whnf Σ Γ cn -> whnf Σ Γ cn' ->
  Σ ;;; Γ |- cn : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
  Σ ;;; Γ |- cn' : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
  Σ ;;; Γ ⊢ cn ≤D[Conv] cn'
       : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
  Σ ;;; Γ |- tCase ci p cn brs : mkApps ptm (indices ++ [c]) ->
  Σ ;;; Γ |- tCase ci p' cn' brs' : mkApps ptm (indices ++ [c]) ->
  Σ ;;; Γ ⊢ tCase ci p cn brs ≤A[pb] tCase ci p' cn' brs'
       : mkApps ptm (indices ++ [c]).
Proof using wfΣ hrel hO2 hWhnfOf hTest hDeepSound hDCR hCaseIrrel.
  cbn zeta. intros hdecl hlook hret hside hbrty hpred hbrs wcn wcn' hcn hcn' hcd
    htcn htcn'.
  destruct (hWhnfOf _ _ _ htcn) as (v & rv & wv).
  destruct (hWhnfOf _ _ _ htcn') as (v' & rv' & wv').
  depelim rv; depelim rv'.
  - (* both sides are already normal, so both scrutinees are neutral *)
    exact (hCaseNe Γ pb ci p p' pty ps c cn cn' brs brs' typs indices mdecl
             idecl hdecl hret hside hbrty hpred hbrs hcn hcn'
             (whnf_tCase_whne hlook wv) (whnf_tCase_whne hlook wv') hcd htcn htcn').
  - (* the right side steps, the left one does not *)
    assert (hmix : (whne Σ Γ cn × (whne Σ Γ cn' -> False))
                   + ((whne Σ Γ cn -> False) × whne Σ Γ cn')).
    { left. split; [exact (whnf_tCase_whne hlook wv)|].
      intro hn.
      exact (whne_whred1 (hTest := hTest)
               (whne_tCase _ _ _ _ _ _ _ hcn' hlook hn) w). }
    exact (hCaseMix Γ pb ci p p' pty ps c cn cn' brs brs' typs indices mdecl
             idecl hdecl hret hside hbrty hpred hbrs wcn wcn' hcn hcn' hcd hmix
             (conv_whnf_ind_mixed hcd hmix) htcn htcn').
  - (* the left side steps, the right one does not *)
    assert (hmix : (whne Σ Γ cn × (whne Σ Γ cn' -> False))
                   + ((whne Σ Γ cn -> False) × whne Σ Γ cn')).
    { right. split; [|exact (whnf_tCase_whne hlook wv')].
      intro hn.
      exact (whne_whred1 (hTest := hTest)
               (whne_tCase _ _ _ _ _ _ _ hcn hlook hn) w). }
    exact (hCaseMix Γ pb ci p p' pty ps c cn cn' brs brs' typs indices mdecl
             idecl hdecl hret hside hbrty hpred hbrs wcn wcn' hcn hcn' hcd hmix
             (conv_whnf_ind_mixed hcd hmix) htcn htcn').
  - (* both sides step *)
    assert (hstep : Σ ;;; Γ ⊢ v0 ≤A[Conv] v1
                    : mkApps (it_mkLambda_or_LetIn
                                (case_predicate_context ci.(ci_ind) mdecl idecl p)
                                p.(preturn)) (indices ++ [c]))
      by exact (hCaseStep Γ ci p p' pty ps c cn cn' brs brs' typs indices mdecl
                  idecl v0 v1 hdecl hret hside hbrty hpred hbrs wcn wcn' hcn
                  hcn' hcd htcn htcn' w w0).
    eapply cc_red_prepend; [exact w|exact w0|exact htcn|exact htcn'|].
    destruct pb; [exact hstep|exact (hO6 Σ Γ _ _ _ hstep)].
Qed.

(** [cumul_Case], goal 13, CLOSED modulo the three statements above.  The
    scrutinees are normalised, [wh_case] carries their reductions under the
    two case terms, (O13) absorbs them, and [complete_Case_at_whnf] does the
    rest.  No transitivity is used. *)
Lemma complete_Case
  (hCaseNe : CaseNeutralStatement Σ) (hCaseStep : CaseStepStatement Σ)
  (hCaseMix : CaseMixedStatement Σ)
  {Γ pb ci p p' pty ps ps' c c' brs brs' typs indices indices' mdecl idecl} :
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
  let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
  let ptm' := it_mkLambda_or_LetIn predctx' p'.(preturn) in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  (* [wh_case] and [whne_tCase] now read the relevance off the inductive's
     DECLARATION, so the congruence at a match is the relevant one; an
     irrelevant match either fires [wh_iota_irrel] or is stuck by
     [whne_tCase_irrel], neither of which walks into the scrutinee. *)
  inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
                       indices predctx ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
                     ptm brs ->
  (* the three MIRROR premises the rule now carries; this direction receives
     them and passes them on. *)
  Σ ;;; Γ ,,, predctx' |- p'.(preturn) : tSort ps' ->
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps' mdecl idecl
                       indices' predctx' ->
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' ps' mdecl idecl
                     ptm' brs' ->
  cumul_predicate
    (fun Δ t u A => (Σ ;;; Δ ⊢ t ≤S[Conv] u : A) × (Σ ;;; Δ ⊢ t ≤A[Conv] u : A))
    (compare_universe Σ Conv) Γ p p' pty ps ->
  Σ ;;; Γ ⊢ c ≤S[Conv] c'
       : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
  Σ ;;; Γ ⊢ c ≤A[Conv] c'
       : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
  cumul_branches
    (fun Δ t u A => (Σ ;;; Δ ⊢ t ≤S[Conv] u : A) × (Σ ;;; Δ ⊢ t ≤A[Conv] u : A))
    Γ p brs brs' typs ->
  Σ ;;; Γ ⊢ tCase ci p c brs ≤A[pb] tCase ci p' c' brs'
       : mkApps ptm (indices ++ [c]).
Proof using wfΣ hrel hSR hO2 hWhnfOf hSpecTyped hTest hDeepSound hDCR hCaseIrrel.
  cbn zeta. intros hdecl hlook hret hside hbrty hret' hside' hbrty' hpred hcS hcA hbrs.
  assert (hpredS : cumul_predicate (fun Δ t u A => Σ ;;; Δ ⊢ t ≤S[Conv] u : A)
                     (compare_universe Σ Conv) Γ p p' pty ps)
    by exact (cumul_predicate_impl hpred (fun _ _ _ _ h => fst h)).
  assert (hbrsS : cumul_branches (fun Δ t u A => Σ ;;; Δ ⊢ t ≤S[Conv] u : A)
                    Γ p brs brs' typs)
    by exact (cumul_branches_impl hbrs (fun _ _ _ _ h => fst h)).
  destruct (hSpecTyped _ _ _ _ _
              (cumul_Case typing Σ Γ pb ci p p' pty ps ps' c c' brs brs' typs
                 indices indices' mdecl idecl hdecl hret hside hbrty
                 hret' hside' hbrty' hpredS hcS hbrsS))
    as [htc htc'].
  depelim hcA.
  rewrite (red_typed_at_whnf (hTest := hTest) (whnf_tInd _ _ _ _ _) r) in r0, r1, w, c0.
  clear r.
  rename t' into cn, u' into cn', r0 into rc, r1 into rc', w0 into wcn,
         w1 into wcn', c0 into hcd.
  assert (hcn : Σ ;;; Γ |- cn
                : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices))
    by exact (red_typed_target _ _ _ _ _ _ rc).
  assert (hcn' : Σ ;;; Γ |- cn'
                 : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices))
    by exact (red_typed_target _ _ _ _ _ _ rc').
  assert (htcn : Σ ;;; Γ |- tCase ci p cn brs
                 : mkApps (it_mkLambda_or_LetIn
                             (case_predicate_context ci.(ci_ind) mdecl idecl p)
                             p.(preturn)) (indices ++ [c]))
    by exact (whred_typed htc (red_typed_whred (red_typed_case hlook htc
                (red_typed_whred rc)))).
  assert (htcn' : Σ ;;; Γ |- tCase ci p' cn' brs'
                  : mkApps (it_mkLambda_or_LetIn
                              (case_predicate_context ci.(ci_ind) mdecl idecl p)
                              p.(preturn)) (indices ++ [c]))
    by exact (whred_typed htc' (red_typed_whred (red_typed_case hlook htc'
                (red_typed_whred rc')))).
  eapply (conv_check_red_l hO2 (red_typed_case hlook htc (red_typed_whred rc))).
  eapply (conv_check_red_r hO2 (red_typed_case hlook htc' (red_typed_whred rc'))).
  exact (complete_Case_at_whnf hCaseNe hCaseStep hCaseMix hdecl hlook hret hside hbrty
           (cumul_predicate_impl hpred (fun _ _ _ _ h => snd h))
           (cumul_branches_impl hbrs (fun _ _ _ _ h => snd h))
           wcn wcn' hcn hcn' hcd htcn htcn').
Qed.

(* ========================================================================== *)
(** * 6. What (O8) still costs                                                *)
(*                                                                            *)
(*  Case by case, grouped by what each needs.  Goal numbers are the case      *)
(*  numbers of [cumulSpec0_ind_all], in the order the constructors of         *)
(*  [cumulSpec0] are declared.                                                *)
(*                                                                            *)
(*  Per case:                                                                 *)
(*                                                                            *)
(*    goal  1  cumul_Trans      CLOSED, in AlgoConvTrans; see section 4      *)
(*    goal  2  cumul_Sym        NOT closed; (O5)                              *)
(*    goal  3  cumul_Refl       NOT closed; it IS [AlgoReflStatement]         *)
(*    goal  4  cumul_Cumul      closed, modulo (O4)                           *)
(*    goal  5  cumul_Ind        closed only when the declared ARITY is a sort *)
(*    goal  6  cumul_Construct  closed OUTRIGHT, modulo [AlgoReflStatement]   *)
(*    goal  7  cumul_Sort       closed OUTRIGHT                               *)
(*    goal  8  cumul_Const      closed, modulo [ConstBodyInstanceStatement]   *)
(*    goal  9  cumul_App        NOT closed                                    *)
(*    goal 10  cumul_Lambda     closed OUTRIGHT                               *)
(*    goal 11  cumul_Prod       closed OUTRIGHT                               *)
(*    goal 12  cumul_LetIn      closed, modulo [AlgoReflStatement] and        *)
(*                              [ConvCheckSubstLetStatement]                  *)
(*    goal 13  cumul_Case       NOT closed; reduced to three statements       *)
(*    goal 14  cumul_Proj       closed, modulo four statements; NOT modulo    *)
(*                              [AlgoReflStatement]                           *)
(*    goal 15  cumul_Fix        closed OUTRIGHT                               *)
(*    goal 16  cumul_CoFix      closed, modulo [AlgoReflStatement]            *)
(*    goal 17  cumul_beta       closed, modulo [AlgoReflStatement]            *)
(*    goal 18  cumul_zeta       closed, modulo [AlgoReflStatement]            *)
(*    goal 19  cumul_rel        closed, modulo [AlgoReflStatement]            *)
(*    goal 20  cumul_iota_rel   closed, modulo [AlgoReflStatement]            *)
(*    goal 21  cumul_iota_irrel NOT closed; not a strategy step               *)
(*    goal 22  cumul_fix        closed, modulo [AlgoReflStatement]            *)
(*    goal 23  cumul_cofix_case closed, modulo [AlgoReflStatement]            *)
(*    goal 24  cumul_cofix_proj closed, modulo [AlgoReflStatement]            *)
(*    goal 25  cumul_delta      closed, modulo [AlgoReflStatement]            *)
(*    goal 26  cumul_proj       closed, modulo [AlgoReflStatement]            *)
(*    goal 27  cumul_PI         closed OUTRIGHT                               *)
(*    goal 28  cumul_η_fun      closed OUTRIGHT                               *)
(*    goal 29  cumul_η_record   closed, modulo the converse of (O10)          *)
(*                                                                            *)
(*  'Modulo [AlgoReflStatement]' is read off the [Proof using] annotations    *)
(*  and not judged: [hRefl] is a section variable, so a proof that uses it    *)
(*  must declare it.  The nine reduction rules and goal 16 need it because    *)
(*  [whred1_algo] and [whred_algo] send both sides to a shared weak head      *)
(*  normal form and then have to close THERE; goal 12 needs it through        *)
(*  [cc_red_type_prepend], which steps the TYPE by the same argument; and     *)
(*  goal 6 needs it through [red_typed_to_whnf_algo], which steps the type in *)
(*  the same way to feed [cd_Construct]'s re-indexing premise.                *)
(*                                                                            *)
(*  - Goal 3, [cumul_Refl], is NOT a case that closes: it is                  *)
(*    [AlgoReflStatement] of section 0 verbatim (at [Cumul], that followed    *)
(*    by (O6)).  The recursion it stands for, its measure and, branch by      *)
(*    branch, what the branches cost are recorded at its definition in        *)
(*    Conversion/PCUICOpenStatements.v; three of the branches are             *)
(*    discharged, at [refl_at_tRel], [refl_eta_lambda] and                    *)
(*    [refl_at_prod_neutral] of section 5.                                    *)
(*                                                                            *)
(*  - Goal 1, [cumul_Trans], is CLOSED.  Section 4 reduces it to             *)
(*    transitivity at the whnf layer alone; confluence is not needed and      *)
(*    neither is normalisation, see the header of section 4.  That whnf-layer *)
(*    statement is PROVED, as [conv_whnf_trans] of                            *)
(*    Conversion/PCUICAlgoConvTrans.v, by a mutual induction over             *)
(*    [conv_mutrect] comparing two composable whnf derivations rule by rule,  *)
(*    which is the same shape as (O4) and (O5); the reduction itself,         *)
(*    [conv_check_trans], and goal 1, [complete_Trans], live at the end of    *)
(*    that file, where the statement is a theorem rather than a hypothesis.   *)
(*                                                                            *)
(*  - Goal 2, [cumul_Sym]: (O5), which needs nothing new but is held up by    *)
(*    the note below.                                                         *)
(*                                                                            *)
(*  - Goal 6, [cumul_Construct], is CLOSED.  The specification rule is bare,  *)
(*    so the case is the EMPTY spine instance of [cd_Construct]: [cs_nil],    *)
(*    no arguments to transport, and the rule's own re-indexing premise       *)
(*    carries the type from the constructor's declared type to its weak head  *)
(*    normal form.  Exhibiting that last comparison is what puts the case on  *)
(*    the reflexivity side of the split.                                      *)
(*                                                                            *)
(*  - Goal 5, [cumul_Ind], is the one case that is closed only in PART, and   *)
(*    the gap is stated rather than hidden.  The specification rule is bare,  *)
(*    so the type at which the two heads are compared is the declared ARITY,  *)
(*    while [cd_Ind] concludes at a sort.  So the case closes exactly when    *)
(*    the arity IS a sort, that is for an inductive with no parameters and    *)
(*    no indices.  For every other inductive completeness has to BUILD the    *)
(*    spine the rule does not carry.                                          *)
(*                                                                            *)
(*    The route is the eta recursion.  A [tInd] at a product type is a weak   *)
(*    head normal form that is neither a lambda nor a neutral,                *)
(*    and the escape is [cd_eta_fun], whose two subjects are required to be   *)
(*    weak head normal forms and NOT lambdas precisely so that eta expansion  *)
(*    can add one argument at a time until the spine is complete and [cd_Ind] *)
(*    applies at the arity's final sort.  The measure IS available and does   *)
(*    not need normalisation: the number of eta steps is the remaining arity, *)
(*    a natural number read off the declaration.  Contrast                    *)
(*    [NeutralAtProdStatement] of section 5, where the type is arbitrary and  *)
(*    no such number is available; see the note there.  Nothing is parked for *)
(*    this branch.                                                            *)
(*                                                                            *)
(*  - Goal 15, [cumul_Fix], is CLOSED.  It is the one congruence of this      *)
(*    group whose subject cannot be a redex: a BARE fixpoint has no           *)
(*    arguments, so the recursive one is never reached and                    *)
(*    [whne_tFix_short] or [whne_tFix_undef] always applies.  Its comparison  *)
(*    premise is a [cumul_mfixpoint] and not a comparison of a scrutinee, so  *)
(*    nothing has to be recovered at the neutral layer either.                *)
(*                                                                            *)
(*  - Goal 8, [cumul_Const], is CLOSED in both halves.  An opaque constant is *)
(*    neutral and goes through [ne_to_check]; a transparent one is not, since *)
(*    [wh_delta] unfolds it, so both sides take one strategy step and         *)
(*    [cc_red_prepend] reduces the case to the two instantiated bodies.  What *)
(*    is left there is [ConstBodyInstanceStatement], congruence of the        *)
(*    algorithm under universe instance substitution.                         *)
(*                                                                            *)
(*  - Goal 9, [cumul_App], has a subject that CAN be a redex, an application  *)
(*    whose head is a lambda, so it splits on whether the term is neutral or  *)
(*    steps.  The neutral branch is not free either, and this is worth        *)
(*    stating: [cn_App] wants its head compared at the NEUTRAL layer, while   *)
(*    the induction hypothesis supplies only a CHECKING comparison.           *)
(*    Recovering one from the other is not mere inversion: a checking         *)
(*    comparison between two neutrals can also come from [cd_PI],             *)
(*    [cd_eta_fun] or [cd_eta_record], and only the three [cd_ne]             *)
(*    rules hand back a [~W].  So it needs the neutral completeness of the    *)
(*    algorithm and not just a case split.  Sections 5d and 5e carry that     *)
(*    split out in full for the other two members of the group, goals 14 and  *)
(*    13, and no transitivity is needed in either: each branch               *)
(*    either closes outright or reduces both sides by the SAME number of      *)
(*    steps, which [cc_red_prepend] and (O13) absorb.                         *)
(*                                                                            *)
(*  - Goal 13, [cumul_Case], is REDUCED by section 5e to its NEUTRAL branch,  *)
(*    and is deliberately NOT counted as closed.  Two of its three branches   *)
(*    are discharged and the third is assumed whole, so calling it closed     *)
(*    would overstate what is there.  Down to three                           *)
(*    statements.  The split there is NOT the rule by rule one of section     *)
(*    5d: what the algorithm does next with a [tCase] depends only on         *)
(*    whether the scrutinee is neutral, since that is exactly when the case   *)
(*    term is itself a weak head normal form, so the outcomes are three, both *)
(*    sides normal ([CaseNeutralStatement], the branch [cn_Case] was written  *)
(*    for), both sides stepping ([CaseStepStatement], an iota redex or a      *)
(*    cofix unfolding on each side), and one of each ([CaseMixedStatement]).  *)
(*    [conv_whnf_ind_mixed] shows the third can only come from [cd_PI] or     *)
(*    [cd_eta_record], so the mixed residue is confined to proof irrelevance  *)
(*    and record eta.  The first of the three is the largest: [cn_Case] wants *)
(*    its four MIRROR premises at [p'], which [cumul_Case] does not carry,    *)
(*    the SWAPPED scrutinee premise, which is (O5) and which                  *)
(*    Conversion/PCUICSymAudit.v audits as [CaseSymStatement], and the        *)
(*    forward scrutinee premise at the type [cn_Case] pins, which is the      *)
(*    obstruction [NeutralIndTypeStatement] isolates in section 5d.  Since    *)
(*    [CaseNeutralStatement]'s conclusion IS this goal restricted to that     *)
(*    branch, it is a placeholder for the branch and not a reduction of it,   *)
(*    which is why the goal is not counted as closed.  The work in            *)
(*    section 5e is real, but it is the other two branches.                   *)
(*                                                                            *)
(*  - Goal 14, [cumul_Proj], is CLOSED by section 5d, down to four            *)
(*    statements, one per branch that does not close outright.  Read the      *)
(*    banner of that section for the case analysis, which is FIVE way; none   *)
(*    of the five branches is reflexivity, which is why this goal does not    *)
(*    depend on it.  In brief [cd_ne_ind] costs                               *)
(*    [NeutralIndTypeStatement] (the SHAPE of the inferred type of a neutral  *)
(*    comparison, [cd_ne_ind] leaving it existential; the retargeting one     *)
(*    would rather have is refuted at the statement), [cd_PI] costs           *)
(*    [ProjIrrelevantStatement] (the field type of an irrelevant record is    *)
(*    irrelevant, a property of the DECLARATION and not of conversion),       *)
(*    [cd_eta_record] costs [ProjTypeRedStatement] (stability of the          *)
(*    projection type under reduction of the scrutinee, which the two         *)
(*    stepping branches use as well), and [cd_Construct] and [cd_CoFix] cost  *)
(*    [ProjStepStatement], the constructor spine analysis in the first case   *)
(*    and a corecursive step in the second.                                   *)
(*                                                                            *)
(*  - Goal 16, [cumul_CoFix], is CLOSED, by [complete_CoFix], and it is the   *)
(*    one case in this group that does NOT go through [ne_to_check].  A bare  *)
(*    cofixpoint is a VALUE and not a neutral, [whne] having no [tCoFix]      *)
(*    rule, so none of the three [cd_ne] rules accepts it; the case is the    *)
(*    shape of [cumul_Construct] instead, at the rule [cd_CoFix] of           *)
(*    Conversion/PCUICAlgoConv.v.  Without that rule NO rule of the algorithm *)
(*    would relate two distinct cofixpoints with convertible bodies and the   *)
(*    case would be blocked outright; the design note at [cd_CoFix] says why  *)
(*    the rule has the shape it has.  The rule's two                          *)
(*    re-indexing premises are what this case supplies: the typing of the     *)
(*    normalised type, and the type's own reduction read as a conversion by   *)
(*    [whred_algo].  No transitivity is used.                                 *)
(*                                                                            *)
(*  - Goal 10, [cumul_Lambda], is CLOSED by section 3d, and it is NOT one of  *)
(*    the six above.  Its conclusion is at a product type, where the only     *)
(*    rule of the algorithm is [cd_eta_fun], and that rule fits on the nose:  *)
(*    its two subjects are the two lambdas, which are already weak head       *)
(*    normal forms, and its premise compares the two eta expansions, which    *)
(*    are BETA REDEXES contracting to the two subjects of the induction       *)
(*    hypothesis.  One step on each side, absorbed by [cc_red_prepend],       *)
(*    closes it, so the case needs neither transitivity nor confluence.       *)
(*                                                                            *)
(*  - Goal 12, [cumul_LetIn], is closed by section 3d down to ONE hypothesis, *)
(*    [ConvCheckSubstLetStatement].  Both subjects zeta step and so does the  *)
(*    conclusion type [tLetIn na t ty codom], and [cc_red_prepend] together   *)
(*    with [cc_red_type_prepend] absorb all three steps, again with no        *)
(*    transitivity.  What is left is exactly the substitution congruence at a *)
(*    let binding: the induction hypothesis compares [u] and [u'] in          *)
(*    [Γ ,, vdef na t ty] and the goal compares [u {0 := t}] with             *)
(*    [u' {0 := t'}].  Conversion/PCUICAlgoConvSubst.v is why that is parked  *)
(*    rather than proved: the algorithmic relation admits no structural       *)
(*    substitution lemma, since weak head normal forms are not stable under   *)
(*    substitution, and the route that file takes goes through the            *)
(*    declarative relation and back, the way back being (O8) itself.  See the *)
(*    comment on the statement for the instantiations tried against it.       *)
(*                                                                            *)
(*  - Goal 21, [cumul_iota_irrel]: the one reduction rule that is NOT a       *)
(*    strategy step.  [wh_iota_irrel] fires only on a CONSTRUCTOR spine,      *)
(*    while the specification rule fires on any scrutinee of irrelevant       *)
(*    inductive type.  When the scrutinee's weak head normal form is a        *)
(*    constructor spine the two differ only in that the strategy projects out *)
(*    of the normal form and the specification out of the original scrutinee, *)
(*    which is a congruence of [iota_red] under conversion of the projection  *)
(*    list; when it is a neutral, the case is genuinely stuck and this is the *)
(*    content of the irrelevant iota rule not being a strategy step.          *)
(*                                                                            *)
(*  - Goal 28, [cumul_η_fun], is CLOSED by section 5b.  [cd_eta_fun] demands  *)
(*    both subjects be weak head normal forms and the specification rule      *)
(*    carries no such premise, so the case normalises both sides and moves    *)
(*    the rule's eta premise along with them.  Moving it is what the          *)
(*    one-sided strips are for: the premise compares two APPLICATIONS of the  *)
(*    lifted subjects, a step of a subject becomes a step of the application  *)
(*    by [wh_app], and the premise for the normal forms is the given premise  *)
(*    with those steps peeled off.  No transitivity is used.                  *)
(*                                                                            *)
(*  - Goal 29, [cumul_η_record], is CLOSED by [complete_eta_record], down to  *)
(*    the CONVERSE of (O10), which (O10)'s own comment already names as what  *)
(*    the hard direction will need.  The residue carries the normalisation,   *)
(*    and it has to: the two rebuilt records are constructor spines, already  *)
(*    weak head normal and never stepping, so the peeling of section 5b       *)
(*    cannot move between the record built over a subject and the one built   *)
(*    over its normal form.  That passage is a congruence, not a reduction.   *)
(*                                                                            *)
(*  ** A dependency to untangle before the induction is assembled             *)
(*                                                                            *)
(*  (O5) assumes [hO8Ty], which is (O8) restricted to two types compared at a *)
(*  sort, and goal 2 of this induction needs (O5).  As                        *)
(*  stated the two are mutually dependent, since [hO8Ty] is quantified over   *)
(*  all derivations rather than over smaller ones.  It is not obviously       *)
(*  vicious: the reference stratifies type conversion below term conversion,  *)
(*  and an induction on the specification derivation would let (O5) appeal to *)
(*  (O8) at a strictly smaller derivation.  But the stratification has to be  *)
(*  made explicit before goal 2 can be closed, and it is recorded here rather *)
(*  than discovered later.                                                    *)
(* ========================================================================== *)

End Completeness.
