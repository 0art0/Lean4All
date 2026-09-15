(* Distributed under the terms of the MIT license. *)
(** * (O1) for the deterministic weak head reduction.

    [Conversion/PCUICWhnfProgress.v] states

      [whred1_subject_reduction :=
         forall Γ t v A, Σ ;;; Γ |- t : A -> Σ ;;; Γ |- t ⇝w v ->
                         Σ ;;; Γ |- v : A]

    and assumes it in [red_typed_to_whnf], hence in symmetry (O5) of
    Conversion/PCUICAlgoConvSym.v.  This file proves it.

    ** What is proved, and what is left

    [whred1_sr] is (O1) at [whred1], under one hypothesis: a record
    [whred_sr_gaps] with twelve fields, one per fact the proof cannot
    discharge.  Every field is a statement that already exists on this branch,
    and [whred_sr_gaps_of_gaps] builds the record from four bundles that are
    assumed elsewhere already: [PCUICCumulTyping.cumul_typing_gaps] (nine
    fields verbatim), [beta_obligation], [relevance_indices_independent] and
    [iota_irrel_indices_independent] of Conversion/PCUICAlgoConvSound.v.  So
    (O1) at [whred1] is not new debt; [whred1_sr_from_named_debt] states
    that.

    There is also a one-line derivation of the same corollary that does not go
    through the proof below at all: (O2) turns the step into a typed
    conversion at the SAME type index, and
    [PCUICCumulTyping.cumulSpec0_typing] types the right-hand side of a typed
    conversion.  The direct proof below is kept because it says, rule by rule,
    exactly which facts subject reduction for the strategy needs.

    ** The shape of the direct proof

    Induction on the TYPING derivation with the [whred1] step as a side
    hypothesis, not inversion of typing at each redex: the
    [type_Cumul] case is then [type_Cumul] applied to the induction
    hypothesis, which is the re-indexing that inversion of typing at a redex
    cannot perform.  This is the structure the note on [whred1_cumulSpec] in
    Conversion/PCUICAlgoConvSound.v records as the one that works for the
    conversion analogue.

    What each group of cases costs:

    - [wh_rel] is [All_local_env_nth_error_weaken] of
      Typing/PCUICWeakeningTyp.v, [wh_zeta] is [substitution_let] plus
      validity, and the terms that do not step ([tSort], [tProd], [tLambda],
      [tInd], [tConstruct], [tFix], [tCoFix]) are closed by [depelim] on the
      step.  Nothing else is needed for those.
    - [wh_delta] is [declared_constant_body_typing] of PCUICCumulTyping.v,
      which is where the [wf Σ] hypothesis is spent.
    - [wh_iota] and [wh_proj] are the fields [wsr_iota] and [wsr_proj], which
      are the statements [PCUICIotaTyping.iota_rhs_typing] and
      [PCUICIotaTyping.proj_rhs_typing] prove, modulo the constructor spine.
      Under induction on typing the scrutinee's typing is [type_Case]'s own,
      so [wh_iota]'s own typing and relevance premises are not used at all.
      the record construction below builds those two
      fields from the spine facts alone, which is as far down as this branch
      takes them.
    - the three congruences that change the type index ([wh_fix_arg],
      [wh_case], [wh_proj_c]) need the step to be a CONVERSION (that is (O2),
      the field [wsr_step_conv]) and then a congruence for the type index in
      the shape the typing rule dictates.  [wh_app] is the one congruence
      whose type index does not move, and it costs nothing.
    - [wh_beta], [wh_fix], [wh_cofix_case] and [wh_cofix_proj] are the
      retyping facts about redexes that this branch does not have; they are
      the fields of the same name.
    - [wh_iota_irrel] is [wsr_iota_irrel], which is
      [PCUICCumulTyping.gaps_iota_irrel_rhs] verbatim, plus
      [wsr_iota_irrel_indices], which moves the rule's own irrelevance and
      branch-type premises onto [type_Case]'s index list.  The second is the
      [wh_iota_irrel] analogue of what [relevance_indices_independent] does
      for [wh_iota], and it is the same statement (O2) assumes. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICCumulativitySpec
     PCUICGlobalEnv PCUICSubstitution PCUICWeakeningTyp PCUICValidity
     PCUICValidityFull
     PCUICIotaTyping PCUICOpenStatementsCore PCUICCumulTyping PCUICRenameTyp
     PCUICSubstCongr.
(** [PCUICNormal] first: both it and [PCUICNormalLegacy] define [whnf],
    [whne] and [whred1], and this file is about the LEGACY ones. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal.
From MetaRocq.PCUIC Require Import
     PCUICNormalLegacy PCUICAlgoConv
     PCUICAlgoConvSound PCUICSN PCUICWhnfProgress.
From MetaRocq.PCUIC Require Import PCUICWfUniverses.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

(* ========================================================================== *)
(** * What subject reduction for the strategy needs                           *)
(*                                                                            *)
(*  One field per fact that is not proved on this branch.  Ten of the         *)
(*  twelve are statements of PCUICOpenStatementsCore.v and so are the same    *)
(*  assumptions [PCUICCumulTyping.cumul_typing_gaps] bundles, now by NAME      *)
(*  rather than by a hand copy annotated "verbatim"; the equality is type      *)
(*  checked in [whred_sr_gaps_of_gaps].  The other three are (O2), the         *)
(*  [wh_iota_irrel] index fact, and validity.                                 *)
(* ========================================================================== *)

Record whred_sr_gaps {cf : checker_flags} (Σ : global_env_ext) : Type := {

  (* [wsr_validity] IS GONE.  Validity is a theorem of this branch
     ([PCUICValidityFull.validity_full], section 120 of TO_REVIEW.md), so the
     [wh_zeta] case applies it rather than reading it off this record.  It was
     the last field of any bundle in the development typed at a statement the
     tree proves outright, and [checkclosure] could not see it: it reads
     assumptions per statement and does not look inside a record.  Section 123
     of TO_REVIEW.md. *)

  (** (O2) at [whred1]: a strategy step is a typed conversion at the same type
      index.  It is [PCUICAlgoConvSound.whred1_cumulSpec], and it is what the
      three congruences that move the type index need in order to move it.
      Note that it is NOT enough on its own: it gives a conversion of the
      SUBTERM, and the type index is a function of that subterm. *)
  wsr_step_conv : Whred1CumulSpecAtStatement Σ ;

  (** [wh_beta].  (G9). *)
  wsr_beta : BetaRhsStatement Σ ;

  (** [wh_fix].  (G2b). *)
  wsr_fix : FixRhsStatement Σ ;

  (** [wh_cofix_case].  (G2c).  Unlike a fixpoint, a cofixpoint only unfolds
      under an eliminator, so there is no conversion between the two
      scrutinees to appeal to and the whole elimination has to be retyped at
      once. *)
  wsr_cofix_case : CoFixCaseRhsStatement Σ ;

  (** [wh_cofix_proj].  (G2d). *)
  wsr_cofix_proj : CoFixProjRhsStatement Σ ;

  (** [wh_iota].  (G2a), which is exactly what
      [PCUICIotaTyping.iota_rhs_typing] proves modulo the constructor
      spine. *)
  wsr_iota : IotaRhsStatement Σ ;

  (** [wh_iota_irrel].  (G2a').  The rule was added to [whred1] because a
      well typed match on a constructor spine of IRRELEVANT scrutinee type
      otherwise neither steps nor is a normal form; see the header of
      Conversion/PCUICNormalLegacy.v. *)
  wsr_iota_irrel : IotaIrrelRhsStatement Σ ;

  (** What moves [wh_iota_irrel]'s own two premises onto [type_Case]'s index
      list.  It is [PCUICAlgoConvSound.iota_irrel_indices_independent], which
      (O2) assumes for the same rule and for the same reason
      [relevance_indices_independent] is assumed for [wh_iota]. *)
  wsr_iota_irrel_indices : iota_irrel_indices_independent Σ ;

  (** [wh_iota_irrel] guards on the DEEP TEST, while the right-hand side
      statement above wants the declarative conversion between the lifted
      case type and the branch type.  This is what maps one onto the other;
      it is [PCUICNormal.DeepTypeComparisonSound], the soundness half of the
      equi-normalization bridge. *)
  wsr_deep_sound : DeepTypeComparisonSound Σ ;

  (** [wh_proj].  (G2e), which is what [PCUICIotaTyping.proj_rhs_typing]
      proves modulo the constructor spine. *)
  wsr_proj : ProjRhsStatement Σ ;

  (** [wh_fix_arg] used to ask for (G4) here, the congruence at the recursive
      argument of a fixpoint: [type_App] concludes at [B {0 := a}] and the
      step is inside [a].  (G4) is a theorem,
      [conv_subst0_statement] of Typing/PCUICSubstCongr.v, so the field is
      gone and the case applies it directly. *)

  (** [wh_proj_c], the congruence at the eliminee of a projection.  (G5),
      which [Typing/PCUICSubstCongr.conv_subst_proj_of_ind_params] proves from
      [IndParamsStatement] alone. *)
  wsr_conv_subst_proj : ConvSubstProjStatement Σ ;

  (** [wh_case], the congruence at the scrutinee: [type_Case] concludes at
      [mkApps ptm (indices ++ [c])], which mentions the scrutinee, so the new
      case expression has to be typed at the OLD index.  (G8); only the
      instance with [p' = p] and [brs' = brs] is used here. *)
  wsr_case_index : CaseRightStatement Σ
}.

Arguments wsr_step_conv {cf Σ} _.
Arguments wsr_beta {cf Σ} _.
Arguments wsr_fix {cf Σ} _.
Arguments wsr_cofix_case {cf Σ} _.
Arguments wsr_cofix_proj {cf Σ} _.
Arguments wsr_iota {cf Σ} _.
Arguments wsr_iota_irrel {cf Σ} _.
Arguments wsr_iota_irrel_indices {cf Σ} _.
Arguments wsr_deep_sound {cf Σ} _.
Arguments wsr_proj {cf Σ} _.
Arguments wsr_conv_subst_proj {cf Σ} _.
Arguments wsr_case_index {cf Σ} _.

(* ========================================================================== *)
(** * The theorem                                                             *)
(* ========================================================================== *)

Lemma whred1_sr_gen {cf : checker_flags} Σ Γ t A :
  Σ ;;; Γ |- t : A ->
  wf Σ -> whred_sr_gaps Σ ->
  forall v, whred1 Σ Γ t v -> Σ ;;; Γ |- v : A.
Proof.
  intro ht. revert Σ Γ t A ht.
  refine (typing_rect _ (fun Σ Γ t A _ =>
    wf Σ -> whred_sr_gaps Σ ->
    forall v, whred1 Σ Γ t v -> Σ ;;; Γ |- v : A)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _).

  (* --- type_Rel: [wh_rel] ------------------------------------------------ *)
  - intros Σ Γ n decl wfΓ _ hnth wfΣ g v r.
    depelim r.
    rewrite hnth in e. cbn in e. noconf e.
    pose proof (All_local_env_nth_error_weaken wfΣ wfΓ hnth) as hj.
    destruct hj as [hb _]. cbn in hb. rewrite H in hb. cbn in hb. exact hb.

  (* --- type_Sort: does not step ------------------------------------------ *)
  - intros Σ Γ s wfΓ _ ws wfΣ g v r. depelim r.

  (* --- type_Prod: does not step ------------------------------------------ *)
  - intros Σ Γ na A B s1 s2 hj _ hB _ wfΣ g v r. depelim r.

  (* --- type_Lambda: does not step ---------------------------------------- *)
  - intros Σ Γ na A b B hj _ hbody _ wfΣ g v r. depelim r.

  (* --- type_LetIn: [wh_zeta] --------------------------------------------- *)
  - intros Σ Γ na b B t0 A hj _ hbody IHbody wfΣ g v r.
    depelim r.
    (* [type_LetIn] concludes at [tLetIn na b B A] and the step lands at
       [A {0 := b}]; validity of the body's type in the extended context is
       what lets [type_Cumul] move between the two. *)
    destruct (validity_full (wfΣ := wfΣ) hbody) as (_ & s & hA0 & _).
    cbn in hA0.
    eapply type_Cumul with (A := A {0 := b}) (s := s).
    + exact (substitution_let (wfΣ := wfΣ) hbody).
    + exact (type_LetIn_sort (wfΣ := wfΣ) hj hA0).
    + exact (cumul_Sym typing Σ Γ _ (tLetIn na b B A) (A {0 := b}) (tSort s)
               (cumul_zeta typing Σ Γ Conv na B A b (tSort s) _ hj hA0
                  (type_Sort Σ (Γ ,, vdef na b B) s (typing_wf_local hA0)
                     (typing_wf_sort wfΣ hA0)))).

  (* --- type_App: [wh_beta], [wh_fix], [wh_fix_arg], [wh_app] ------------- *)
  - intros Σ Γ f na A B s a hprod IHprod hf IHf ha IHa wfΣ g v r.
    depelim r.
    + (* wh_beta *)
      exact (wsr_beta g Γ na0 A0 b a (B {0 := a})
               (type_App Σ Γ (tLambda na0 A0 b) na A B s a hprod hf ha)).
    + (* wh_fix: the spine that fires is [args ++ [a]] *)
      assert (hnth : nth_error (args ++ [a]) narg = Some a).
      { rewrite nth_error_app2 by lia.
        rewrite e0. rewrite Nat.sub_diag. reflexivity. }
      assert (eapp : tApp (mkApps (tFix mfix idx) args) a
                     = mkApps (tFix mfix idx) (args ++ [a]))
        by (rewrite mkApps_app; reflexivity).
      eapply (wsr_fix g Γ mfix idx (args ++ [a]) narg fn a Targ (B {0 := a})).
      * rewrite <- eapp. exact (type_App Σ Γ _ na A B s a hprod hf ha).
      * exact e.
      * unfold is_constructor. rewrite hnth. exact e1.
      * exact hnth.
      * exact t.
      * exact i.
    + (* wh_fix_arg: the step is in the argument, so the type index moves *)
      destruct (inversion_Prod_codom hprod) as [s2 hB].
      eapply type_Cumul with (A := B {0 := a'}) (s := s2).
      * exact (type_App Σ Γ _ na A B s a' hprod hf (IHa wfΣ g a' r)).
      * exact (substitution0 (wfΣ := wfΣ) hB ha).
      * refine (cumul_Sym typing Σ Γ _ (B {0 := a}) (B {0 := a'}) (tSort s2) _).
        exact (conv_subst0_statement Σ wfΣ Γ na A B s2 a a' hB ha
                 (IHa wfΣ g a' r) (wsr_step_conv g Γ a a' A ha r)).
    + (* wh_app: the step is in the head, and the type index does not move *)
      exact (type_App Σ Γ f' na A B s a hprod (IHf wfΣ g f' r) ha).

  (* --- type_Const: [wh_delta] -------------------------------------------- *)
  - intros Σ Γ cst u decl wfΓ _ hd hc wfΣ g v r.
    depelim r.
    assert (edecl : decl0 = decl).
    { pose proof hd as hd'. pose proof d as d'.
      unshelve eapply declared_constant_to_gen in hd', d'; tea.
      exact (declared_constant_inj _ _ d' hd'). }
    subst decl0.
    exact (declared_constant_body_typing (wfΣ := wfΣ) wfΓ hd e hc).

  (* --- type_Ind: does not step ------------------------------------------- *)
  - intros Σ Γ ind u mdecl idecl wfΓ _ hd hc wfΣ g v r. depelim r.

  (* --- type_Construct: does not step ------------------------------------- *)
  - intros Σ Γ ind i u mdecl idecl cdecl wfΓ _ hd hc wfΣ g v r. depelim r.

  (* --- type_Case: [wh_iota], [wh_cofix_case], [wh_case] ------------------ *)
  - intros Σ Γ ci p c brs indices ps mdecl idecl predctx ptm hd hret _ hc IHc
      hside _ hbrs wfΣ g v r.
    pose proof hside as hside'. destruct hside' as [eq_npars wf_pred cons
      wf_pctx conv_pctx allowed_elim elim_relevance ind_inst not_cofinite].
    depelim r.
    + (* wh_iota: the scrutinee's typing is [type_Case]'s own, so the rule's
         typing and relevance premises are not used *)
      exact (wsr_iota g Γ ci mdecl idecl c0 u args p ps brs br indices
               hd hc hret hside hbrs e0 e1).
    + (* wh_iota_irrel.  [declared_inductive_inj] identifies the rule's
         declarations with [type_Case]'s, and [wsr_iota_irrel_indices] moves
         the rule's irrelevance and branch-type premises onto [type_Case]'s
         index list; [wsr_iota_irrel] then applies verbatim. *)
      pose proof (hd' := hd). pose proof (dd := d.(ic_declared)).
      unshelve eapply declared_inductive_to_gen in hd', dd; tea.
      destruct (declared_inductive_inj hd' dd) as [em ei].
      pose proof (helim := d.(ic_elimination)).
      pose proof (hone := d.(ic_one_constructor)).
      pose proof (honeb := f_equal (fun bs => nth_error bs 0) d.(ic_one_branch)).
      pose proof (hg := wsr_deep_sound g _ _ _ _ _ _ d0 d1 e).
      unfold ic_left, ic_right, ic_context, case_comparison_left,
        case_branch_result, case_result_type, case_predicate_term in hg.
      unfold ic_reduct, case_branch_result, case_predicate_term.
      rewrite em, ei in hg. rewrite em, ei. rewrite ei in helim, hone.
      destruct (wsr_iota_irrel_indices g Γ ci mdecl idecl (ic_cdecl d) p
                  (ic_branch d) c (ic_indices d) indices (ic_sort d)
                  d.(ic_scrutinee) hc d.(ic_irrelevant) hg) as [ii' [s' cc']].
      eapply (wsr_iota_irrel g Γ ci mdecl idecl (ic_cdecl d) indices c p brs
                (ic_branch d) s');
        [exact hd|exact helim| |exact ii'
        |rewrite hone; reflexivity|exact honeb|exact cc'].
      exact (type_Case Σ Γ ci p _ brs indices ps mdecl idecl
               hd hret hc hside hbrs).
    + (* wh_cofix_case *)
      exact (wsr_cofix_case g Γ ci p mfix idx args narg fn brs _
               (type_Case Σ Γ ci p _ brs indices ps mdecl idecl
                  hd hret hc hside hbrs) e0).
    + (* wh_case: the step is in the scrutinee, which the type index mentions.
         [wsr_case_index] compares the predicate and the branches too, so both
         have to be built reflexively out of the typing premises. *)
      assert (hpar : ∑ typs, All3 (fun a a' T => cumulSpec0 typing Σ Γ Conv a a' T)
                               p.(pparams) p.(pparams) typs).
      { apply All_sigma_All3.
        eapply All_impl; [exact (fst (All_app (ctx_inst_typed ind_inst)))|].
        intros a [T hT]. exists T. now apply cumul_Refl. }
      destruct hpar as [pty hpty].
      assert (hbr : ∑ typs,
                 cumul_branches (fun Δ x y B => cumulSpec0 typing Σ Δ Conv x y B)
                   Γ p brs brs typs).
      { apply All_sigma_All3.
        destruct hbrs as [wf_brs brs_ty].
        refine (All2i_All_right brs_ty _).
        intros i cdecl br H.
        destruct H as [hctx [wfl [hbody hbty]]].
        exists (case_branch_type ci.(ci_ind) mdecl idecl p br ptm i cdecl).2.
        split; [reflexivity|].
        assert (eqctx : Γ ,,, (case_branch_type ci.(ci_ind) mdecl idecl p br ptm i cdecl).1
                        = Γ ,,, inst_case_branch_context p br).
        { f_equal. exact (case_branch_context_eq hctx). }
        rewrite <- eqctx. now apply cumul_Refl. }
      destruct hbr as [btyps hbtyps].
      (* [wh_case] steps the SCRUTINEE, so the three mirror premises at [p']
         are the unprimed ones verbatim.  (G8) now returns the scrutinee
         retyped at the (same) spine, the sort, and the congruence; the
         retyping and one [type_Cumul] are the case.  Section 124 of
         TO_REVIEW.md. *)
      destruct (wsr_case_index g Γ ci p p pty ps ps c c' brs brs btyps indices
                  indices mdecl idecl hd hret hside hbrs hret hside hbrs
                  ltac:(repeat split;
                        [exact hpty|reflexivity|reflexivity|
                         assert (eqp : Γ ,,, predctx
                                     = Γ ,,, inst_case_predicate_context p)
                           by (f_equal; exact (case_predicate_context_eq conv_pctx));
                         rewrite <- eqp; now apply cumul_Refl])
                  (wsr_step_conv g Γ c c' _ hc r) hbtyps)
        as (sC & hc2 & hsC & hcong).
      eapply type_Cumul with (s := sC).
      * exact (type_Case Σ Γ ci p c' brs indices ps mdecl idecl
                 hd hret hc2 hside hbrs).
      * exact hsC.
      * exact hcong.

  (* --- type_Proj: [wh_cofix_proj], [wh_proj], [wh_proj_c] ---------------- *)
  - intros Σ Γ p c u mdecl idecl cdecl pdecl args sp hd hc IHc hlen hsort ihsort
      wfΣ g v r.
    depelim r.
    + (* wh_cofix_proj *)
      exact (wsr_cofix_proj g Γ p mfix idx args0 narg fn _
               (type_Proj Σ Γ p _ u mdecl idecl cdecl pdecl args sp hd hc hlen
                  hsort) e).
    + (* wh_proj *)
      exact (wsr_proj g Γ p args0 u0 v _
               (type_Proj Σ Γ p _ u mdecl idecl cdecl pdecl args sp hd hc hlen
                  hsort) e).
    + (* wh_proj_c: the step is in the eliminee, which the type index
         mentions.  The rule carries the sort of the LEFT type; (G5) carries
         the RIGHT one, which [type_Proj] at [c'] now asks for. *)
      destruct (wsr_conv_subst_proj g Γ p mdecl idecl cdecl pdecl u args c c'
                  hd hlen hc (IHc wfΣ g c' r)
                  (wsr_step_conv g Γ c c' _ hc r)) as (s0 & hs0 & hs0' & hsub).
      eapply type_Cumul with (A := subst0 (c' :: List.rev args) pdecl.(proj_type)@[u])
                             (s := s0).
      * exact (type_Proj Σ Γ p c' u mdecl idecl cdecl pdecl args s0 hd
                 (IHc wfΣ g c' r) hlen hs0').
      * exact hs0.
      * exact (cumul_Sym typing Σ Γ _ _ _ (tSort s0) hsub).

  (* --- type_Fix: does not step (the redex is a [tApp], see [wh_fix]) ----- *)
  - intros Σ Γ mfix n decl wfΓ _ hg hnth hty _ hbod _ hwf wfΣ g v r. depelim r.

  (* --- type_CoFix: does not step ----------------------------------------- *)
  - intros Σ Γ mfix n decl wfΓ _ hg hnth hty _ hbod _ hwf wfΣ g v r. depelim r.

  (* --- type_Cumul: the re-indexing the whole induction is for ------------ *)
  - intros Σ Γ t0 A B s ht IHt hB IHB hcum wfΣ g v r.
    exact (type_Cumul Σ Γ v A B s (IHt wfΣ g v r) hB hcum).
Qed.

(* ========================================================================== *)
(** * (O1) at [whred1], in the shape [PCUICWhnfProgress.v] asks for           *)
(* ========================================================================== *)

Section WhredSR.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Theorem whred1_sr (g : whred_sr_gaps Σ) : whred1_subject_reduction (Σ := Σ).
Proof using wfΣ.
  intros Γ t v A ht r. exact (whred1_sr_gen Σ Γ t A ht wfΣ g v r).
Qed.

(** Every field of [whred_sr_gaps] is a statement that is already assumed
    elsewhere on this branch, so (O1) at [whred1] adds no debt of its own.
    Nine fields come from [cumul_typing_gaps], the three constructor-facing
    ones through PCUICIotaTyping.v's proofs; [wsr_step_conv]
    is (O2), which [whred1_cumulSpec_gen] proves from validity,
    [beta_obligation], [relevance_indices_independent] and
    [iota_irrel_indices_independent]; [wsr_iota_irrel_indices] is the last of
    those four again; and [wsr_beta] is [beta_obligation] composed with
    [cumulSpec0_typing], which types the right-hand side of the conversion
    that obligation produces. *)
Definition whred_sr_gaps_of_gaps
  (gaps : cumul_typing_gaps Σ)
  (hbeta : beta_obligation Σ)
  (hrel : relevance_indices_independent Σ)
  (hirrel : iota_irrel_indices_independent Σ)
  (hDeep : DeepTypeComparisonSound Σ) : whred_sr_gaps Σ :=
  {| wsr_step_conv := fun Γ t v A ht r =>
       whred1_cumulSpec_gen Σ Γ t A ht wfΣ (gaps_validity_at (wfΣ := wfΣ) gaps)
         hbeta hrel hirrel hDeep v r ;
     wsr_beta := fun Γ na A b a T ht =>
       snd (cumulSpec0_typing Σ wfΣ gaps Γ Conv (tApp (tLambda na A b) a)
              (b {0 := a}) T (hbeta Γ na A b a T ht)) ;
     wsr_fix := gaps_fix_rhs gaps ;
     wsr_cofix_case := gaps_cofix_case_rhs gaps ;
     wsr_cofix_proj := gaps_cofix_proj_rhs gaps ;
     wsr_iota := iota_rhs_typing (gaps_branch_spine gaps) ;
     wsr_iota_irrel := iota_irrel_rhs_typing (gaps_iota_irrel_spine gaps) ;
     wsr_iota_irrel_indices := hirrel ;
     wsr_deep_sound := hDeep ;
     wsr_proj := proj_rhs_typing (gaps_proj_arg gaps) ;
     wsr_conv_subst_proj := gaps_conv_subst_proj gaps ;
     wsr_case_index := gaps_Case_right gaps |}.

(** [wsr_iota_of_spine] and [wsr_proj_of_spine] used to stand here, wrapping
    PCUICIotaTyping.v's two proofs for a client that had the constructor spine
    facts rather than the gaps record.  They are gone: [cumul_typing_gaps]
    carries the spine facts itself now, so the record construction above
    applies those proofs directly and there is no client left with the other
    shape.  Section 122 of TO_REVIEW.md. *)

(** (O1) at [whred1] from the three bundles the branch already carries.  It is
    also, directly, [cumulSpec0_typing] applied to (O2); what the direct proof
    above adds is the rule-by-rule account of which facts are used where. *)
Corollary whred1_sr_from_named_debt
  (gaps : cumul_typing_gaps Σ)
  (hbeta : beta_obligation Σ)
  (hrel : relevance_indices_independent Σ)
  (hirrel : iota_irrel_indices_independent Σ)
  (hDeep : DeepTypeComparisonSound Σ) : whred1_subject_reduction (Σ := Σ).
Proof using wfΣ.
  exact (whred1_sr (whred_sr_gaps_of_gaps gaps hbeta hrel hirrel hDeep)).
Qed.

End WhredSR.
