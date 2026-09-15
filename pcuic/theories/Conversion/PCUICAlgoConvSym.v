(* Distributed under the terms of the MIT license. *)
(** * (O5) Symmetry of the algorithmic conversion at [Conv].

    Two statements, [ConvCheckSymStatement] and [ConvNeSymStatement] of
    PCUICAlgoConv.v, and they differ in shape: at the two CHECKING layers the
    type is given, so symmetry holds at the same type; at the two NEUTRAL
    layers the type is INFERRED and mentions the left-hand side, so swapping
    the sides substitutes the right one into it and the statement can only be
    existential.

    ** Why the residual comparison is algorithmic

    logrel-mltt's [sym~↑] (Definition/Conversion/Symmetry.agda) returns the
    DECLARATIVE [Γ ⊢ A ≡ B] between the two inferred types, and pays for that
    in [app-cong]: the head's symmetric comparison then infers a type only
    declaratively equal to [Π F ▹ G], so recovering a product out of it needs
    [Π≡A] of Definition/Typed/Consequences/Equality.agda and then
    [injectivity].  Symmetry.agda imports both.

    Here the residual is the ALGORITHMIC comparison, so [cn_App] cases on
    [tProd na A B ≤A[Conv] C : tSort s] with [conv_check_tProd_inv], which
    hands over the shape of [C] and the comparisons of its domain and codomain
    in one step.  This is the same move that made (O4) free of Pi injectivity.
    Its price is weak head normalisation of the type of a variable, paid by
    [red_typed_to_whnf] of Conversion/PCUICWhnfProgress.v. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality
     PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICClosedTyp
     PCUICWfUniverses PCUICCumulTyping PCUICValidityProj PCUICValidity PCUICValidityFull
     PCUICSN.
(** [PCUICNormal] first: both it and [PCUICNormalLegacy] define [whnf],
    [whne] and [whred1], and this file is about the LEGACY ones. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal.
From MetaRocq.PCUIC Require Import PCUICNormalLegacy
     PCUICSortRelevance
     PCUICAlgoConv PCUICAlgoConvProps PCUICAlgoConvCtx PCUICWhnfProgress
     PCUICNoBlock PCUICAlgoConvRename PCUICAlgoConvSymFix PCUICSubstAudit
     PCUICSymAudit PCUICAlgoConvType PCUICRecordEta
     PCUICAlgoConvSound PCUICWhredSR
     PCUICOpenStatements PCUICSoundnessOf
     PCUICIndSpine.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Symmetry.
Context {cf : checker_flags} {no : normalizing_flags}
        {Σ : global_env_ext} {wfΣ : wf Σ} {normΣ : NormalizationIn Σ}
        {hrel : relevance_exclusive Σ}.

(** The validity lemma's own residue, bundled in PCUICCumulTyping.v.  Every
    client of [cumulSpec0_typing] has to supply it. *)
Context (gaps : cumul_typing_gaps Σ).

(** (O2)'s three gaps other than validity, each documented where it is
    defined in Conversion/PCUICAlgoConvSound.v. *)
Context (hBeta : beta_obligation Σ)
        (hRelIdx : relevance_indices_independent Σ)
        (hIotaIdx : iota_irrel_indices_independent Σ).

(** The deep-layer hypotheses the irrelevant match brings: consistency of the
    test (which separates [wh_iota_irrel] from [whne_tCase_irrel]), its
    soundness for the declarative conversion, and its transport along a
    context change and along a renaming.  See
    Conversion/PCUICNormalLegacy.v. *)
Context (hTest : IrrelevantCaseTestConsistent Σ)
        (hDeepSound : DeepTypeComparisonSound Σ)
        (hDCR : DeepCaseDataRename Σ).

(** (O1) at [whred1], which is what [red_typed_to_whnf] consumes.  It is NOT
    assumed: Conversion/PCUICWhredSR.v proves it from exactly the four
    hypotheses just above, so it is derived. *)
Let hSR : whred1_subject_reduction (Σ := Σ) :=
  @whred1_sr_from_named_debt cf Σ wfΣ gaps hBeta hRelIdx hIotaIdx hDeepSound.

(** What a well typed BLOCKED term is.  [whnf_or_step] leaves that third
    outcome open because it is typing free; the blocked shapes are either ill
    typed or genuine redexes whose side conditions the syntax cannot check.

    The blunt statement "a well typed term is never blocked" is REFUTABLE, and
    the refutation is machine checked in Conversion/PCUICNoBlock.v:
    [whblocked] is purely syntactic and carries no premise saying the term
    does not step, so it holds at genuine iota, projection and cofix redexes,
    and that statement would say no well typed such redex exists.  What is
    assumed instead is the five named residues that file parks, from which it
    PROVES [whnf_of] below. *)
Context (hProd : no_type_former_at_prod Σ)
        (hInd : no_junk_at_ind Σ)
        (hCase : case_ctor_fires Σ)
        (hCaseIrrel : case_irrel_fires Σ)
        (hProj : proj_ctor_fires Σ)
        (hFix : fix_fires Σ).

(** A sort is never itself of an irrelevant sort; isolated in
    Conversion/PCUICSortRelevance.v.  It rules out [cd_PI] as the reason two
    TYPES are related, which the product inversion below reports as a third
    case. *)
Context (hSort : @no_sort_at_sProp cf Σ).

(** Validity, in the form [cn_Rel] needs: the inferred type of a variable is
    itself a type, so the checking layer can be reflexive at it.  What is
    assumed is only what validity costs, [telescope_chain_app] of
    PCUICValidityFull.v, which is three statements about INDUCTIVE
    DECLARATIONS and nothing about conversion or reduction. *)
(** What is left of validity on this branch.  Validity itself is a THEOREM
    ([PCUICValidityFull.validity_full], section 120 of TO_REVIEW.md).  This
    section wants one thing beyond it, the PARAMETER SUBSLET of an inductive
    application, at [cd_eta_record]; [IndParamsStatement] is that fact, it is
    strictly weaker than the [telescope_chain_app_env] that used to stand
    here, and the projection sort the soundness reconstructions need follows
    from it. *)
Context (hIndParams : @IndParamsStatement cf Σ).

(** The projection sort the soundness reconstructions need used to be derived
    from [hIndParams] here.  It no longer is: it is a THEOREM,
    [PCUICRecordEta.validity_proj_of_telescopes], from the two telescope facts
    this file takes below and from validity, so [hIndParams] is now used for
    [cd_eta_record] alone.  Section 129 of TO_REVIEW.md. *)

Definition hValid {Γ t T} : Σ ;;; Γ |- t : T -> ∑ s, Σ ;;; Γ |- T : tSort s
  := validity_sort_full.


(** (O4) is PROVED, as [conv_type_conv] of Conversion/PCUICAlgoConvType.v.
    What follows is that theorem's own hypotheses, so that this file can apply
    it instead of restating its conclusion.  Every one of them is a statement
    the development already assumes somewhere else. *)

(** The relevance of the sort a type is typed at does not depend on which
    sorting derivation is used. *)
Context (hRelUniq : RelSortUniqueStatement Σ).

(** The ONE residue that both "a constructor spine is not a type" and "a bare
    cofixpoint is not a type" reduce to; [arity_reach_not_sort] of
    PCUICRecordEta.v, section 4. *)
Context (hArityReach : @arity_reach_not_sort cf Σ).

(** [NoCtorAtSortStatement] of Conversion/PCUICOpenStatements.v, PROVED. *)
Let hConstr : NoCtorAtSortStatement Σ :=
  @no_constructor_at_sort_from_reach cf Σ wfΣ hArityReach.

(** [CoFixTyStatement] of Conversion/PCUICOpenStatements.v, PROVED. *)
Let hCoFixTy : CoFixTyStatement Σ :=
  @no_cofix_at_sort_from_reach cf Σ hArityReach.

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

(** (O14) of Conversion/PCUICAlgoConv.v, in the consequence form [cd_ne]
    consumes: the type at which a NEUTRAL comparison holds may be replaced by
    any type of its left side.  It is the only thing (O3) needs beyond (O2)
    and (O10). *)
Context (hO14 : @ConvTypeIndependenceStatement cf).

(** [AlgoImpliesSpecCheckStatement] of Conversion/PCUICOpenStatements.v,
    PROVED here rather than assumed. *)
Let hO3A : AlgoImpliesSpecCheckStatement Σ :=
  @algo_impl_spec_check_of cf Σ wfΣ hBeta hRelIdx hIotaIdx hDeepSound hCtorParams hRecordProj hCtorSpine hO14.

(** [AlgoImpliesSpecWhnfStatement] of Conversion/PCUICOpenStatements.v,
    PROVED here rather than assumed. *)
Let hO3D : AlgoImpliesSpecWhnfStatement Σ :=
  @algo_impl_spec_whnf_of cf Σ wfΣ hBeta hRelIdx hIotaIdx hDeepSound hCtorParams hRecordProj hCtorSpine hO14.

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
    @conv_type_conv cf Σ wfΣ hrel hTest gaps hSort hRelUniq hArityReach
      hBeta hRelIdx hIotaIdx hCtorParams hRecordProj hCtorSpine hDeepSound hO14
      hConstructReindex hCoFixReindex hProjIndices
      Γ pb t u A B s d hB hT.

Context (hCoFixSymReindex : CoFixSymReindexStatement Σ).

(** (O8) restricted to TYPES, [hO8Ty] of Conversion/PCUICAlgoConvSubst.v: a
    specification-level comparison of two types, at a sort, is algorithmic.
    It is a NEW hypothesis of (O5), and deliberately so: it is what turns the
    parked [hAppTy] into a proved lemma, and it is the price
    Conversion/PCUICAlgoConvSubst.v already records for every algorithmic
    congruence. *)
Context (hO8Ty : SpecImpliesAlgoTypeStatement Σ).

(** The residual comparison at [cn_App], which infers [B {0 := a}] while its
    swap infers [B' {0 := a'}].

    This is NOT an open statement: [app_ty_derivable] of
    Conversion/PCUICSubstAudit.v PROVES it, from the validity residue, (O3),
    [hO8Ty] and [no_sort_at_sProp].  It is the one of
    the four substitution residues that KEEPS the relation between the two
    substituted terms, its product premise carrying the codomain comparison,
    which is exactly why it goes through. *)
Definition hAppTy : @AppTyStatement cf Σ :=
  @app_ty_derivable cf Σ wfΣ hrel hTest gaps hO3A hO8Ty hSort.

Context (hProjTy : SymProjTyStatement Σ).

(** The residual at [cd_eta_record]: its projection comparisons are indexed by
    a type mentioning the LEFT term, so the swap has to move each of them from
    [subst0 (t :: ...)] to [subst0 (u :: ...)].

    The shape that asks for those comparisons directly, [hEtaRecordSym], is
    not refuted but is not usable either: its two type indices differ by the
    head of a substitution, [t] against [u], and nothing in its premises
    relates the two, so the missing link would have to be smuggled in
    semantically rather than carried.  [eta_record_sym_usable] of
    Conversion/PCUICSubstAudit.v is the form that carries it, as a comparison
    of [t] with [u] at the record type, and it is PROVED, from (O3), [hO8Ty]
    and (O4).  So nothing is parked at this rule.

    Both of its premises are free at the call site:

    - the comparison of [t] with [u] is [cd_eta_record] itself, rebuilt from
      the case's own hypotheses and lifted to the checking layer by
      [eta_record_conv_check], the record type being a type by validity;
    - the typing of the projection type under the record binder is
      [proj_type_under_record_binder] of PCUICValidityProj.v, which is
      [validity_Proj] stopped one substitution short and rests on the two
      validity, which is a theorem. *)

Context (hConstSym : ConstSymStatement Σ).

Context (hCaseTy : CaseTyStatement Σ).

Context (hCaseCtx : CaseCtxStatement Σ).

Context (hIndSpineSwap : IndSpineSwapStatement Σ).

Context (hCtorSpineSwap : CtorSpineSwapStatement Σ).

(** Reflexivity of the checking layer, [AlgoReflStatement] of
    Conversion/PCUICOpenStatements.v.

    It is a hypothesis and not a lemma because [conv_whnf] has no reflexivity
    RULE: reflexivity rests on normalisation, and is a theorem.  The recursion
    it stands for, its measure and the per-branch account of what that
    recursion costs are at [AlgoReflStatement] in
    Conversion/PCUICOpenStatements.v; this file does not repeat them.

    It is not refutable by the pattern that refutes the loose shape of the
    [cn_Proj] residue, a variable universally quantified that occurs only in
    the conclusion: every variable here occurs in the premise
    [Σ ;;; Γ |- t : A].  The statement is [cumul_Refl] of [cumulSpec0] read
    algorithmically, and it is a theorem of the reference (logrel-mltt's
    [reflConv↑]). *)
Context (hRefl : AlgoReflStatement Σ).

(* ========================================================================== *)
(** * Normalisation, and reflexivity of the checking layer                    *)
(* ========================================================================== *)

(** A weak head normal form does not step, so a typed reduction out of one is
    the reflexive sequence. *)
Lemma red_typed_whnf_refl {Γ T t u} :
  whnf Σ Γ t -> red_typed typing Σ Γ T t u -> t = u.
Proof using wfΣ hrel hTest hDeepSound hDCR hCaseIrrel.
  intros w h. depelim h; [reflexivity|].
  exfalso. eapply (whnf_whred1 (hrel := hrel) (hTest := hTest)); eassumption.
Qed.

(** The weak head normal form of a well typed term, as the [red_typed]
    sequence [cc_red] and [cnw_red] consume. *)
Lemma whnf_of {Γ A t} :
  Σ ;;; Γ |- t : A -> ∑ u, red_typed typing Σ Γ A t u × whnf Σ Γ u.
Proof using wfΣ normΣ hSR hProd hInd hCase hCaseIrrel hProj hFix hDeepSound.
  exact (red_typed_to_whnf_whnf hProd hInd hCase hCaseIrrel hProj hFix hSR hDeepSound).
Qed.

(** Reflexivity of the checking layer at a TYPE.  This is what [cn_Rel] and
    [cn_Const] need, their inferred type being unchanged by the swap, and it
    is the whole cost of making the residual comparison algorithmic.

    A corollary of [hRefl]: it is [hRefl] at the term [A] and the type
    [tSort s], the [tSort s] premise being what says the term in question is a
    type.  The normalisation is inside the recursion [hRefl] stands for. *)
Lemma algo_refl {Γ A s} :
  Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ ⊢ A ≤A[Conv] A : tSort s.
Proof using hRefl hTest hDeepSound hDCR hCaseIrrel.
  intro h. exact (hRefl _ _ _ h).
Qed.

(** Reflexivity of the checking layer at an arbitrary well typed term, which
    (O8) needs wherever the specification uses [cumul_Refl].  It is [hRefl]
    itself: neither the sort premise nor [hO2] is consumed.  Both are kept in
    the signature so that the callers of this lemma need not change, [hO2]
    being marked unused by the [Proof using] annotation rather than dropped
    from it. *)
Lemma algo_refl_term (hO2 : @Whred1CumulSpecStatement cf) {Γ t A s} :
  Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ |- t : A ->
  Σ ;;; Γ ⊢ t ≤A[Conv] t : A.
Proof using hRefl hTest hDeepSound hDCR hCaseIrrel.
  intros hA ht. exact (hRefl _ _ _ ht).
Qed.

(** Both sides of a type comparison are types at the index. *)
Lemma conv_check_typed {Γ pb A B S} :
  Σ ;;; Γ ⊢ A ≤A[pb] B : tSort S ->
  (Σ ;;; Γ |- A : tSort S) × (Σ ;;; Γ |- B : tSort S).
Proof using wfΣ gaps hO3A hTest hDeepSound hDCR hCaseIrrel.
  intro h.
  exact (cumulSpec0_typing Σ wfΣ gaps Γ pb A B (tSort S) (hO3A _ _ _ _ _ h)).
Qed.


(** Reading a [cc_red] whose type index is a sort: the type does not reduce,
    so only the two term reductions are left.  Same shape as
    [conv_check_tProd_inv] of PCUICAlgoConvProps.v. *)
Lemma cc_red_inv {Γ pb t u S} :
  Σ ;;; Γ ⊢ t ≤A[pb] u : tSort S ->
  ∑ t' u', (red_typed typing Σ Γ (tSort S) t t') × whnf Σ Γ t'
         × (red_typed typing Σ Γ (tSort S) u u') × whnf Σ Γ u'
         × (Σ ;;; Γ ⊢ t' ≤D[pb] u' : tSort S).
Proof using Type.
  intro h. depelim h. apply red_typed_tSort in r as ->.
  eexists _, _. repeat split; eassumption.
Qed.

(** The converse: two weak head normal forms compared at a sort are compared
    at the checking layer, with all three reductions reflexive. *)
Lemma cc_red_whnf {Γ pb t u S} :
  Σ ;;; Γ |- t : tSort S -> Σ ;;; Γ |- u : tSort S ->
  whnf Σ Γ t -> whnf Σ Γ u ->
  Σ ;;; Γ ⊢ t ≤D[pb] u : tSort S ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : tSort S.
Proof using wfΣ.
  intros ht hu wt wu h.
  assert (ws : wf_sort Σ S) by exact (typing_wf_sort wfΣ ht).
  assert (hS : Σ ;;; Γ |- tSort S : tSort (Sort.super S))
    by (apply type_Sort; [exact (typing_wf_local ht)|exact ws]).
  eapply cc_red;
    [exact hS|apply red_typed_refl; exact hS|apply whnf_tSort
    |apply red_typed_refl; exact ht|exact wt
    |apply red_typed_refl; exact hu|exact wu|exact h].
Qed.


(** The inferred type of a [~W] comparison is weak head normal, by
    construction ([cnw_red] carries it). *)
Lemma conv_ne_whnf_type_whnf {Γ pb t u A} :
  Σ ;;; Γ ⊢ t ~W[pb] u ▹ A -> whnf Σ Γ A.
Proof using Type. intro h; now depelim h. Qed.

(** The checking-layer inversion at an applied inductive type, the companion
    of [conv_check_tProd_inv] that [cn_Proj] needs. *)
Lemma conv_check_mkApps_tInd_inv {Γ pb i univ args u S} :
  Σ ;;; Γ ⊢ mkApps (tInd i univ) args ≤A[pb] u : tSort S ->
  ∑ u', (red_typed typing Σ Γ (tSort S) u u') × whnf Σ Γ u'
        × ((u' = mkApps (tInd i univ) args)
           + (∑ univ' args' mdecl idecl s,
                (u' = mkApps (tInd i univ') args')
                × declared_inductive Σ i mdecl idecl
                × consistent_instance_ext Σ (ind_universes mdecl) univ
                × consistent_instance_ext Σ (ind_universes mdecl) univ'
                × cmp_universe_instance (compare_universe Σ Conv) univ univ'
                × conv_spine (fun Δ t v A => Σ ;;; Δ ⊢ t ≤A[Conv] v : A)
                    (typing Σ) Γ (idecl.(ind_type)@[univ]) args args' (tSort s))
           + is_irrelevant typing Σ Γ (tSort S)).
Proof using wfΣ hrel hTest hDeepSound hDCR hCaseIrrel.
  intro h. apply cc_red_inv in h as (t' & u' & rt & wt & ru & wu & hd).
  assert (e : mkApps (tInd i univ) args = t')
    by (eapply red_typed_whnf_refl; [apply whnf_tInd|exact rt]).
  subst t'.
  exists u'. repeat split; [exact ru|exact wu|].
  exact (conv_whnf_mkApps_tInd_inv hd).
Qed.

Lemma All3_swap {A B C} {R : A -> B -> C -> Type} {l l' l''} :
  All3 (fun x y z => R y x z) l l' l'' -> All3 R l' l l''.
Proof using Type. induction 1; now constructor. Qed.

(* ========================================================================== *)
(** * (O5), over the four judgements at once                                  *)
(* ========================================================================== *)

Lemma conv_sym_all Γ pb :
  (forall t u A, Σ ;;; Γ ⊢ t ≤A[pb] u : A -> pb = Conv ->
     Σ ;;; Γ ⊢ u ≤A[Conv] t : A) ×
  (forall t u A, Σ ;;; Γ ⊢ t ≤D[pb] u : A -> pb = Conv ->
     Σ ;;; Γ ⊢ u ≤D[Conv] t : A) ×
  (forall t u A, Σ ;;; Γ ⊢ t ~N[pb] u ▹ A ->
     ∑ B s, (Σ ;;; Γ ⊢ u ~N[Conv] t ▹ B) × (Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s)) ×
  (forall t u A, Σ ;;; Γ ⊢ t ~W[pb] u ▹ A ->
     ∑ B s, (Σ ;;; Γ ⊢ u ~W[Conv] t ▹ B) × (Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s)).
Proof using wfΣ normΣ hrel hRefl hSR hProd hInd hCase hProj hFix gaps hO3A hSort hIndParams hO4 hCoFixSymReindex
      hO8Ty hProjTy hConstSym hCaseTy hCaseCtx hIndSpineSwap hCtorSpineSwap
      hTest hDeepSound hDCR hCaseIrrel.
  revert Γ pb.
  apply (conv_mutrect cf typing Σ
    (fun Γ pb t u A _ => pb = Conv -> Σ ;;; Γ ⊢ u ≤A[Conv] t : A)
    (fun Γ pb t u A _ => pb = Conv -> Σ ;;; Γ ⊢ u ≤D[Conv] t : A)
    (fun Γ pb t u A _ => ∑ B s,
        (Σ ;;; Γ ⊢ u ~N[Conv] t ▹ B) × (Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s))
    (fun Γ pb t u A _ => ∑ B s,
        (Σ ;;; Γ ⊢ u ~W[Conv] t ▹ B) × (Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s))).

  (* --- cc_red: swap the two term reductions ---------------------------- *)
  - intros Γ pb t u A B t' u' s hA rA wB rt wt ru wu hd IH e. subst pb.
    eapply cc_red;
      [exact hA|exact rA|exact wB|exact ru|exact wu|exact rt|exact wt
      |exact (IH eq_refl)].

  (* --- cd_ne: the inferred type is existential, so the swap is free ---- *)
  - intros Γ pb t u A M ht hu hneA hnt hnu c IH e.
    destruct IH as (N & s & hne & _).
    eapply cd_ne; [exact hu|exact ht|exact hneA|exact hnu|exact hnt|exact hne].

  (* --- cd_ne_type: likewise.  logrel-mltt needs [U≡A-whnf] here, because
         its [ne] pins the inferred type to the conclusion type. ---------- *)
  - intros Γ pb t u s M ht hu hnt hnu c IH e.
    destruct IH as (N & s0 & hne & _).
    eapply cd_ne_type; [exact hu|exact ht|exact hnu|exact hnt|exact hne].

  (* --- cd_ne_ind: likewise; logrel-mltt needs [ℕ≡A] ------------------- *)
  - intros Γ pb t u i univ args M ht hu hnt hnu c IH e.
    destruct IH as (N & s0 & hne & _).
    eapply cd_ne_ind; [exact hu|exact ht|exact hnu|exact hnt|exact hne].

  (* --- cd_PI ---------------------------------------------------------- *)
  - intros Γ pb t u A ht hu hi e. eapply cd_PI; [exact hu|exact ht|exact hi].

  (* --- cd_eta_fun: the binder does not move, so the body premise stays in
         the same context and the induction hypothesis is used as is ------ *)
  - intros Γ pb na t u A B hj ht hu wt wu c IH e. subst pb.
    eapply cd_eta_fun;
      [exact hj|exact hu|exact ht|exact wu|exact wt|exact (IH eq_refl)].

  (* --- cd_eta_record: each projection comparison has to move from the type
         indexed by [t] to the one indexed by [u] ------------------------- *)
  - intros Γ pb t u p mdecl idecl cdecl pdecl univ args hd ind nargs hlen
      ht hu wt wu a IHa e. subst pb.
    (* the record type is a type, by validity *)
    destruct (hValid ht) as [srec hrec].
    (* the premise [eta_record_sym_usable] adds is FREE here: it is
       [cd_eta_record] rebuilt from this case's own hypotheses *)
    assert (htu : Σ ;;; Γ ⊢ t ≤A[Conv] u : mkApps (tInd ind univ) args)
      by exact (eta_record_conv_check hd hlen hrec ht hu wt wu a).
    (* each projection body sits at its own index of [ind_projs], which is
       what identifies it with the declared one *)
    assert (hnth : Alli (fun i pd => nth_error idecl.(ind_projs) i = Some pd)
                     0 idecl.(ind_projs))
      by (apply forall_nth_error_Alli; intros i x e'; exact e').
    eapply cd_eta_record;
      [exact hd|exact hlen|exact hu|exact ht|exact wu|exact wt|].
    eapply Alli_impl_Alli;
      [exact (Alli_all_impl IHa (fun i x r X => X eq_refl))|].
    eapply Alli_impl; [exact hnth|]. intros i x hx hpr.
    (* the projection at index [i] is declared, so its type is a type under
       the record binder *)
    assert (hdi : declared_projection Σ (mkProjection ind nargs i)
                    mdecl idecl cdecl x)
      by (split; [exact (proj1 hd)|split; [exact hx|reflexivity]]).
    destruct (proj_type_under_record_binder
                (@PCUICProjTypeValid.projection_type_valid cf Σ wfΣ)
                hIndParams
                hdi ht hlen) as [sx hX].
    exact (eta_record_sym_usable gaps hO3A hO8Ty hO4 hX htu hpr).

  (* --- cd_Sort: the universe bound recomposes through [compare_sort_super] *)
  - intros Γ pb s s' S wfΓ ws ws' wS cs cS e. subst pb.
    eapply cd_Sort; [exact wfΓ|exact ws'|exact ws|exact wS|now symmetry|].
    etransitivity; [exact (compare_sort_super Σ s s' cs)|exact cS].

  (* --- cd_Prod: the mirror premise supplies the swapped domain judgement,
         and (O12) moves the codomain to the other binder ----------------- *)
  - intros Γ pb na na' a a' b b' s1 s2 S hna hj hj' wP wS cS ca IHa cb IHb e.
    subst pb.
    eapply cd_Prod;
      [now symmetry|exact hj'|exact hj|exact wP|exact wS|exact cS
      |exact (IHa eq_refl)|].
    eapply (conv_ctx_vass).
    + exact (typing_wf_local (unlift_TypUniv hj)).
    + exact hna.
    + exact (lift_sorting_forget_univ hj').
    + exact (unlift_TypUniv hj).
    + apply cumul_Sym. exact (hO3A _ _ _ _ _ ca).
    + exact (IHb eq_refl).

  (* --- cd_Ind.  The spine is swapped by [hIndSpineSwap], fed the
         per-argument swapped comparisons the induction produces. ---------- *)
  - intros Γ pb i u u' s S args args' mdecl idecl wfΓ hdecl hc hc' hu sp IHsp
      ws wS cS ht ht' e. subst pb.
    assert (hu' : cmp_universe_instance (compare_universe Σ Conv) u' u)
      by now symmetry.
    destruct (hIndSpineSwap Γ i mdecl idecl u u' args args' s S sp hdecl hc hc'
                hu (conv_spine_all_dep_impl IHsp (fun _ _ _ _ _ X => X eq_refl)) ws wS cS)
      as (s' & sp' & ws' & cS').
    eapply cd_Ind with (s := s') (S := S);
      [exact wfΓ|exact hdecl|exact hc'|exact hc|exact hu'|exact sp'
      |exact ws'|exact wS|exact cS'|exact ht'|exact ht].

  (* --- cd_Construct --------------------------------------------------- *)
  - intros Γ pb i k u u' A T s args args' mdecl idecl cdecl wfΓ hdecl hc hc' hu
      sp IHsp hA hre IHre ht ht' e. subst pb.
    assert (hu' : cmp_universe_instance (compare_universe Σ Conv) u' u)
      by now symmetry.
    destruct (hCtorSpineSwap Γ i k mdecl idecl cdecl u u' args args' T A s sp
                hdecl hc hc' hu (conv_spine_all_dep_impl IHsp (fun _ _ _ _ _ X => X eq_refl)) hA hre)
      as (T' & sp' & hre').
    eapply cd_Construct with (T := T') (s := s);
      [exact wfΓ|exact hdecl|exact hc'|exact hc|exact hu'|exact sp'
      |exact hA|exact hre'|exact ht'|exact ht].

  (* --- cd_CoFix: the swap of [cn_CoFix], at a fixed type.  The
         [cumul_mfixpoint] premise is swapped by exactly the machinery that
         file built for [cn_CoFix]; what is new is the re-indexing premise,
         which has to be moved from [decl] to [d']. -------------------------- *)
  - intros Γ pb mfix mfix' idx decl A s0 hnth wfΓ hg hg' hty hbod hty' hbod'
      hwf hwf' hcm IHcm hAs hre IHre e. subst pb.
    assert (hdata : @fix_swap_data cf Σ Γ mfix mfix').
    { eapply All2_all_impl; [exact IHcm|].
      intros d d' r X. destruct X as [sx _ praw plift].
      destruct plift as [hdt IHdt hrest IHrest].
      destruct IHrest as [hdb IHdb hr _].
      exists sx. split; [exact hdt|].
      split; [exact (IHdt eq_refl)|].
      split; [exact (IHdb eq_refl)|exact hr]. }
    destruct (All2_nth_error_Some _ _ hdata hnth)
      as (d' & hnth' & (sx & hfw & hbw & _)).
    assert (wfx' : wf_local Σ (Γ ,,, fix_context mfix'))
      by exact (wf_local_fix_context_of_body hnth' hbod').
    eapply cd_CoFix;
      [exact hnth'|exact wfΓ|exact hg'|exact hg|exact hty'|exact hbod'
      |exact hty|exact hbod|exact hwf'|exact hwf| | |].
    + eapply (cumul_mfixpoint_swap gaps hrel hTest hDCR hSort hRelUniq hArityReach
         hBeta hRelIdx hIotaIdx hCtorParams hRecordProj hCtorSpine hDeepSound hO14
         hConstructReindex hCoFixReindex hProjIndices);
        [exact wfΓ|exact wfx'|exact hdata].
    + exact hAs.
    + exact (hCoFixSymReindex Γ mfix mfix' idx decl d' A s0 sx
               hnth hnth' hwf hwf' hbw hre).

  (* --- cn_Rel: the two sides are the same variable and the inferred type
         does not move, so the residual is reflexivity at that type ------- *)
  - intros Γ pb n A ht.
    destruct (hValid ht) as [s hAs].
    exists A, s. split; [now apply cn_Rel|exact (algo_refl hAs)].

  (* --- cn_Const, parked ----------------------------------------------- *)
  - intros Γ pb c decl u u' wfΓ hdecl hcu hcu' hcmp.
    eapply (hConstSym _ pb). eapply cn_Const; eassumption.

  (* --- cn_App --------------------------------------------------------- *)
  - intros Γ pb t t' a a' na A B s hprod ht IHt ha IHa hne hne'.
    destruct IHt as (C & s0 & hheadsym & hAC).
    assert (wC : whnf Σ Γ C) by exact (conv_ne_whnf_type_whnf hheadsym).
    destruct (conv_check_tProd_inv hAC) as (C' & rC & wC' & disj).
    assert (eC : C = C') by (eapply red_typed_whnf_refl; [exact wC|exact rC]).
    subst C'.
    destruct disj as [[eq|(na1 & A1 & B1 & s1 & s2 & eq & ean & cA & cB & _)]|hirr].
    + (* the head's swapped comparison infers the very same product *)
      subst C.
      destruct (hAppTy _ _ _ _ _ _ _ _ _ _ hAC ha) as [s' hres].
      exists (B {0 := a'}), s'. split; [|exact hres].
      eapply cn_App;
        [exact hprod|exact hheadsym|exact (IHa eq_refl)|exact hne'|exact hne].
    + (* it infers a convertible product; retype the argument along its
         domain comparison, which is what (O4) is for *)
      subst C.
      destruct (hAppTy _ _ _ _ _ _ _ _ _ _ hAC ha) as [s' hres].
      exists (B1 {0 := a'}), s'. split; [|exact hres].
      eapply cn_App.
      * exact (conv_check_typed hAC).2.
      * exact hheadsym.
      * eapply hO4; [exact (IHa eq_refl)| |].
        -- exact (conv_check_typed cA).2.
        -- assumption.
      * exact hne'.
      * exact hne.
    + exfalso. eapply sort_not_irrelevant_of_no_sort_at_sProp; eassumption.

  (* --- cn_Case: closed inside the induction, so that [IHp] and [IHbrs] are
         what supply the backward halves of [case_swap_data].  The scrutinee
         half is the rule's own MIRROR premise [hc2]; see the head of
         Conversion/PCUICAlgoConv.v at [cn_Case]. ------------------------- *)
  - intros Γ pb ci p p' pty ps c c' brs brs' typs indices indices' mdecl idecl
      predctx ptm predctx' ptm' hdecl hrelci hret hside hbrty hret' hside' hbrty'
      hp IHp hc IHc hc2 IHc2 hbrs IHbrs.
    (* the derivation itself, for the two residues to be read off *)
    assert (hder : Σ ;;; Γ ⊢ tCase ci p c brs ~N[pb] tCase ci p' c' brs'
                        ▹ mkApps ptm (indices ++ [c]))
      by (eapply cn_Case; eassumption).
    destruct (hCaseCtx Γ pb ci p p' c c' brs brs' typs indices
                mdecl idecl hder) as [hpctxsw hbrctxsw].
    (* [case_swap_data], field by field *)
    assert (hdata : @case_swap_data cf Σ Γ ci p p' c c' brs brs' pty typs ps indices').
    { destruct IHp as [hpars IHpars hrest IHrest].
      destruct IHrest as [huniv _ hrest2 IHrest2].
      destruct IHrest2 as [hpctxeq _ hret2 IHret2].
      refine (_, (IHret2 eq_refl, (_, (hpctxsw, hc2)))).
      - (* the parameters, the other way round *)
        apply All3_swap. eapply All3_all_impl; [exact IHpars|].
        intros x y z r X. exact (X eq_refl).
      - (* the branch bodies, the other way round, with the context moves *)
        apply All3_mix; [|exact hbrctxsw].
        eapply All3_all_impl; [exact IHbrs|].
        intros br br' ty r X. destruct X as [_ _ hbod IHbod].
        exact (IHbod eq_refl). }
    exact (cn_Case_sym hDCR hdecl hret hside hbrty hret' hside' hbrty' hrelci hp hbrs hc
             hdata (hCaseTy Γ pb ci p p' c c' brs brs' indices indices'
                      mdecl idecl hder)).

  (* --- cn_Proj -------------------------------------------------------- *)
  - intros Γ pb p c c' u mdecl idecl cdecl pdecl args sp hdecl hlen hsp hc IHc.
    destruct IHc as (C & s0 & hheadsym & hAC).
    assert (wC : whnf Σ Γ C) by exact (conv_ne_whnf_type_whnf hheadsym).
    destruct (conv_check_mkApps_tInd_inv hAC) as (C' & rC & wC' & disj).
    assert (eC : C = C') by (eapply red_typed_whnf_refl; [exact wC|exact rC]).
    subst C'.
    destruct disj as [[eq|(u1 & args1 & mdecl1 & idecl1 & s1 & eq & _ & _ & _ & _ & al)]|hirr].
    + subst C.
      destruct (hProjTy _ _ mdecl idecl cdecl pdecl p u u args args c c' _ _
                  hdecl eq_refl hlen hlen hc hAC)
        as (s' & hsp' & hres).
      eexists _, s'. split; [|exact hres].
      eapply cn_Proj; [exact hdecl|exact hlen|exact hsp'|exact hheadsym].
    + subst C.
      assert (hlen1 : #|args1| = ind_npars mdecl)
        by (rewrite <- (conv_spine_length al); exact hlen).
      destruct (hProjTy _ _ mdecl idecl cdecl pdecl p u u1 args args1 c c' _ _
                  hdecl eq_refl hlen hlen1 hc hAC)
        as (s' & hsp' & hres).
      eexists _, s'. split; [|exact hres].
      eapply cn_Proj; [exact hdecl|exact hlen1|exact hsp'|exact hheadsym].
    + exfalso. eapply sort_not_irrelevant_of_no_sort_at_sProp; eassumption.

  (* --- cn_Fix: closed inside the induction, so that [IHcm] is what
         supplies the backward halves of [fix_swap_data] ------------------ *)
  - intros Γ pb mfix mfix' idx decl hnth wfΓ hg hg' hty hbod hty' hbod'
      hwf hwf' hcm IHcm.
    eapply (cn_Fix_sym gaps hrel hTest hDCR hSort hRelUniq hArityReach
         hBeta hRelIdx hIotaIdx hCtorParams hRecordProj hCtorSpine hDeepSound hO14
         hConstructReindex hCoFixReindex hProjIndices);
      [exact hnth|exact wfΓ|exact hg|exact hg'|exact hty|exact hbod
      |exact hty'|exact hbod'|exact hwf|exact hwf'|].
    (* [existT_all] takes four arguments, the witness, its lifting, the
       payload and ITS lifting; the lifting carries both the raw comparison
       and the induction hypothesis, which is the swapped one. *)
    eapply All2_all_impl; [exact IHcm|].
    intros d d' r X. destruct X as [sx _ praw plift].
    destruct plift as [hdt IHdt hrest IHrest].
    destruct IHrest as [hdb IHdb hr _].
    exists sx. split; [exact hdt|].
    split; [exact (IHdt eq_refl)|].
    split; [exact (IHdb eq_refl)|exact hr].

  (* --- cn_CoFix: the same, [fix_swap_data] being shared ----------------- *)
  - intros Γ pb mfix mfix' idx decl hnth wfΓ hg hg' hty hbod hty' hbod'
      hwf hwf' hcm IHcm.
    eapply (cn_CoFix_sym gaps hrel hTest hDCR hSort hRelUniq hArityReach
         hBeta hRelIdx hIotaIdx hCtorParams hRecordProj hCtorSpine hDeepSound hO14
         hConstructReindex hCoFixReindex hProjIndices);
      [exact hnth|exact wfΓ|exact hg|exact hg'|exact hty|exact hbod
      |exact hty'|exact hbod'|exact hwf|exact hwf'|].
    eapply All2_all_impl; [exact IHcm|].
    intros d d' r X. destruct X as [sx _ praw plift].
    destruct plift as [hdt IHdt hrest IHrest].
    destruct IHrest as [hdb IHdb hr _].
    exists sx. split; [exact hdt|].
    split; [exact (IHdt eq_refl)|].
    split; [exact (IHdb eq_refl)|exact hr].

  (* --- cnw_red: normalise the swapped inferred type, and read the residual
         off the comparison the induction hypothesis already produced ----- *)
  - intros Γ pb t u A B s c IH hA rA wB.
    destruct IH as (C & s0 & hne & hAC).
    assert (hC : Σ ;;; Γ |- C : tSort s0) by exact (conv_check_typed hAC).2.
    destruct (whnf_of hC) as (D & rD & wD).
    exists D, s0. split.
    + eapply cnw_red; [exact hne|exact hC|exact rD|exact wD].
    + (* [B] and [D] are the weak head normal forms of the two sides of [hAC],
         so the comparison it already contains is the one wanted *)
      destruct (cc_red_inv hAC) as (A1 & C1 & rA1 & wA1 & rC1 & wC1 & hd).
      assert (eB : B = A1)
        by exact (red_typed_whnf_unique hrel hTest rA wB rA1 wA1).
      assert (eD : D = C1)
        by exact (red_typed_whnf_unique hrel hTest rD wD rC1 wC1).
      subst B D.
      eapply cc_red_whnf; [| |exact wA1|exact wC1|exact hd].
      * exact (red_typed_target _ _ _ _ _ _ rA1).
      * exact (red_typed_target _ _ _ _ _ _ rC1).
Qed.

(** (O5) at the two statement types of PCUICAlgoConv.v, for this [Σ]. *)
Theorem conv_check_sym {Γ t u A} :
  Σ ;;; Γ ⊢ t ≤A[Conv] u : A -> Σ ;;; Γ ⊢ u ≤A[Conv] t : A.
Proof using wfΣ normΣ hrel hRefl hSR hProd hInd hCase hProj hFix gaps hO3A hSort hIndParams hO4 hCoFixSymReindex
      hO8Ty hProjTy hConstSym hCaseTy hCaseCtx hIndSpineSwap hCtorSpineSwap
      hTest hDeepSound hDCR hCaseIrrel.
  intro h. exact ((conv_sym_all Γ Conv).1 t u A h eq_refl).
Qed.

Theorem conv_ne_sym {Γ t u A} :
  Σ ;;; Γ ⊢ t ~N[Conv] u ▹ A ->
  ∑ B s, (Σ ;;; Γ ⊢ u ~N[Conv] t ▹ B) × (Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s).
Proof using wfΣ normΣ hrel hRefl hSR hProd hInd hCase hProj hFix gaps hO3A hSort hIndParams hO4 hCoFixSymReindex
      hO8Ty hProjTy hConstSym hCaseTy hCaseCtx hIndSpineSwap hCtorSpineSwap
      hTest hDeepSound hDCR hCaseIrrel.
  exact ((conv_sym_all Γ Conv).2.2.1 t u A).
Qed.

(* ========================================================================== *)
(** * (O5) at [cn_Fix] and [cn_CoFix]                                         *)
(*                                                                            *)
(*  The symmetry these three consume is [conv_check_sym] just proved, so no    *)
(*  restatement of symmetry is involved.  The content of the two cases is in   *)
(*  Conversion/PCUICAlgoConvSymFix.v, which assumes no symmetry at all.        *)
(* ========================================================================== *)

(** [fix_swap_data] out of the rule's premise alone, by symmetry. *)
Lemma fix_swap_data_of_sym {Γ mfix mfix'} :
  cumul_mfixpoint (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A) Γ mfix mfix' ->
  fix_swap_data (Σ := Σ) Γ mfix mfix'.
Proof using wfΣ normΣ hrel hRefl hSR hProd hInd hCase hProj hFix gaps hO3A hSort hIndParams hO4 hCoFixSymReindex
      hO8Ty hProjTy hConstSym hCaseTy hCaseCtx hIndSpineSwap hCtorSpineSwap
      hTest hDeepSound hDCR hCaseIrrel.
  intro hcm. eapply All2_impl; [exact hcm|].
  intros d d' (s & hty & hbod & hrarg & hna).
  exists s. split; [exact hty|].
  split; [exact (conv_check_sym hty)|].
  split; [exact (conv_check_sym hbod)|now split].
Qed.

(** (O5) at [tFix], on the BARE derivation.  Nothing consumes it: the
    [cn_Fix] case is closed inside [conv_sym_all] above, where the induction
    hypothesis is still in hand. *)
Theorem hFixSym : forall Γ pb mfix mfix' idx A,
  Σ ;;; Γ ⊢ tFix mfix idx ~N[pb] tFix mfix' idx ▹ A ->
  ∑ B s, (Σ ;;; Γ ⊢ tFix mfix' idx ~N[Conv] tFix mfix idx ▹ B)
         × (Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s).
Proof using wfΣ normΣ hrel hRefl hSR hProd hInd hCase hProj hFix gaps hO3A hSort hIndParams hO4 hCoFixSymReindex
      hO8Ty hProjTy hConstSym hCaseTy hCaseCtx hIndSpineSwap hCtorSpineSwap
      hTest hDeepSound hDCR hCaseIrrel.
  intros Γ pb mfix mfix' idx A h. depelim h.
  eapply (cn_Fix_sym gaps hrel hTest hDCR hSort hRelUniq hArityReach
         hBeta hRelIdx hIotaIdx hCtorParams hRecordProj hCtorSpine hDeepSound hO14
         hConstructReindex hCoFixReindex hProjIndices);
    [exact e|exact a|exact f|exact f0|exact a0|exact a1|exact a2|exact a3
    |exact i|exact i0|exact (fix_swap_data_of_sym c)].
Qed.

(** (O5) at [tCoFix], on the BARE derivation.  Nothing consumes it either:
    the [cn_CoFix] case is closed inside [conv_sym_all] above. *)
Theorem hCoFixSym : forall Γ pb mfix mfix' idx A,
  Σ ;;; Γ ⊢ tCoFix mfix idx ~N[pb] tCoFix mfix' idx ▹ A ->
  ∑ B s, (Σ ;;; Γ ⊢ tCoFix mfix' idx ~N[Conv] tCoFix mfix idx ▹ B)
         × (Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s).
Proof using wfΣ normΣ hrel hRefl hSR hProd hInd hCase hProj hFix gaps hO3A hSort hIndParams hO4 hCoFixSymReindex
      hO8Ty hProjTy hConstSym hCaseTy hCaseCtx hIndSpineSwap hCtorSpineSwap
      hTest hDeepSound hDCR hCaseIrrel.
  intros Γ pb mfix mfix' idx A h. depelim h.
  eapply (cn_CoFix_sym gaps hrel hTest hDCR hSort hRelUniq hArityReach
         hBeta hRelIdx hIotaIdx hCtorParams hRecordProj hCtorSpine hDeepSound hO14
         hConstructReindex hCoFixReindex hProjIndices);
    [exact e|exact a|exact c|exact c0|exact a0|exact a1|exact a2|exact a3
    |exact i|exact i0|exact (fix_swap_data_of_sym c1)].
Qed.

(* ========================================================================== *)
(** * A nonempty class of environments where [hConstSym] holds outright       *)
(*                                                                            *)
(*  Reflexivity at a type is [algo_refl] above, hence [hRefl], so this class   *)
(*  rests on reflexivity alone: validity is a theorem.                          *)
(* ========================================================================== *)

Definition constants_monomorphic :=
  forall c decl, declared_constant Σ c decl ->
                 decl.(cst_universes) = Monomorphic_ctx.

(** A monomorphic constant has only the empty instance, so the two sides of
    the congruence are the SAME term and reflexivity closes it.  There is no
    circularity anywhere in this proof, so [hConstSym] is satisfiable. *)
Lemma const_univ_congr_of_monomorphic :
  constants_monomorphic -> const_univ_congr (Σ := Σ).
Proof using wfΣ hRefl hTest hDeepSound hDCR hCaseIrrel.
  intros hmono Γ c decl u u' wfΓ hd hu hu' _.
  assert (eu : u = []).
  { unfold consistent_instance_ext, consistent_instance in hu.
    rewrite (hmono _ _ hd) in hu.
    now destruct u. }
  assert (eu' : u' = []).
  { unfold consistent_instance_ext, consistent_instance in hu'.
    rewrite (hmono _ _ hd) in hu'.
    now destruct u'. }
  subst u u'.
  destruct (validity_sort_full (type_Const _ _ _ _ _ wfΓ hd hu)) as [s hs].
  exists s. exact (algo_refl hs).
Qed.

Lemma hConstSym_of_monomorphic : constants_monomorphic -> ConstSymStatement Σ.
Proof using wfΣ hRefl hTest hDeepSound hDCR hCaseIrrel.
  intro h.
  exact (hConstSym_of_const_univ_congr (const_univ_congr_of_monomorphic h)).
Qed.

End Symmetry.
