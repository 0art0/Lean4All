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
    [whred_sr_gaps] with thirteen fields, one per fact the proof cannot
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
    conversion.  It is not used, because it goes through the whole of
    [cumulSpec0] and so inherits the whole of [cumul_typing_gaps].  The direct
    proof below says exactly which facts subject reduction for the strategy
    needs.  [gaps_Ind_right] and [gaps_Construct_right] used to be named here
    as two fields no strategy step can reach; both have since been deleted
    from the record, [cumul_Ind] and [cumul_Construct] having lost their
    argument spines.  [gaps_iota_irrel_rhs] was a third; since
    [wh_iota_irrel] joined the strategy it is reached, as [wsr_iota_irrel].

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
      [wsr_iota_of_spine] and [wsr_proj_of_spine] at the end build those two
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
     PCUICIotaTyping PCUICCumulTyping PCUICRenameTyp PCUICNormal PCUICAlgoConv
     PCUICAlgoConvSound PCUICSN PCUICWhnfProgress.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

(* ========================================================================== *)
(** * What subject reduction for the strategy needs                           *)
(*                                                                            *)
(*  One field per fact that is not proved on this branch.  Eight of the       *)
(*  eleven are fields of [PCUICCumulTyping.cumul_typing_gaps], verbatim; the   *)
(*  other three are (O2), validity, and beta.  See [whred_sr_gaps_of_gaps].    *)
(* ========================================================================== *)

Record whred_sr_gaps {cf : checker_flags} (Σ : global_env_ext) : Type := {

  (** Validity, modulo its own residue at the five global heads.  Used by
      [wh_zeta] and by the two congruences that have to sort the type they
      move away from.  This is [cumul_typing_gaps.gaps_validity]. *)
  wsr_validity : validity_global Σ ;

  (** (O2) at [whred1]: a strategy step is a typed conversion at the same type
      index.  It is [PCUICAlgoConvSound.whred1_cumulSpec], and it is what the
      three congruences that move the type index need in order to move it.
      Note that it is NOT enough on its own: it gives a conversion of the
      SUBTERM, and the type index is a function of that subterm. *)
  wsr_step_conv : forall Γ t v A,
      Σ ;;; Γ |- t : A -> Σ ;;; Γ |- t ⇝w v ->
      cumulSpec0 typing Σ Γ Conv t v A ;

  (** [wh_beta].  Under induction on typing the redex arrives as [type_App]'s
      conclusion, so the lambda is typed at the application's product, not at
      one of its own, and closing the case needs inversion of a [tLambda]
      typing, injectivity of [tProd] for [cumulSpec0] and congruence of
      substitution.  The note on [beta_obligation] in
      Conversion/PCUICAlgoConvSound.v says why none of the three is available;
      this field is that obligation with the conversion replaced by the
      retyping it is used for. *)
  wsr_beta : forall Γ na A b a T,
      Σ ;;; Γ |- tApp (tLambda na A b) a : T ->
      Σ ;;; Γ |- b {0 := a} : T ;

  (** [wh_fix].  [cumul_typing_gaps.gaps_fix_rhs], verbatim. *)
  wsr_fix : forall Γ mfix idx args narg fn arg Targ T,
      Σ ;;; Γ |- mkApps (tFix mfix idx) args : T ->
      unfold_fix mfix idx = Some (narg, fn) ->
      is_constructor narg args = true ->
      nth_error args narg = Some arg ->
      Σ ;;; Γ |- arg : Targ ->
      is_relevant typing Σ Γ Targ ->
      Σ ;;; Γ |- mkApps fn args : T ;

  (** [wh_cofix_case].  [cumul_typing_gaps.gaps_cofix_case_rhs], verbatim.
      Unlike a fixpoint, a cofixpoint only unfolds under an eliminator, so
      there is no conversion between the two scrutinees to appeal to and the
      whole elimination has to be retyped at once. *)
  wsr_cofix_case : forall Γ ip p mfix idx args narg fn brs T,
      Σ ;;; Γ |- tCase ip p (mkApps (tCoFix mfix idx) args) brs : T ->
      unfold_cofix mfix idx = Some (narg, fn) ->
      Σ ;;; Γ |- tCase ip p (mkApps fn args) brs : T ;

  (** [wh_cofix_proj].  [cumul_typing_gaps.gaps_cofix_proj_rhs], verbatim. *)
  wsr_cofix_proj : forall Γ p mfix idx args narg fn T,
      Σ ;;; Γ |- tProj p (mkApps (tCoFix mfix idx) args) : T ->
      unfold_cofix mfix idx = Some (narg, fn) ->
      Σ ;;; Γ |- tProj p (mkApps fn args) : T ;

  (** [wh_iota].  [cumul_typing_gaps.gaps_iota_rhs], verbatim, which is
      exactly the statement [PCUICIotaTyping.iota_rhs_typing] proves modulo
      the constructor spine. *)
  wsr_iota : forall Γ ci mdecl idecl c ui args p ps brs br indices,
      let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
      let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
      declared_inductive Σ ci.(ci_ind) mdecl idecl ->
      Σ ;;; Γ |- mkApps (tConstruct ci.(ci_ind) c ui) args
             : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
      Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
      case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
        typing Σ Γ ci p ps mdecl idecl indices predctx ->
      case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
        typing Σ Γ ci p ps mdecl idecl ptm brs ->
      nth_error brs c = Some br ->
      #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
      Σ ;;; Γ |- iota_red ci.(ci_npar) p args br
             : mkApps ptm (indices ++ [mkApps (tConstruct ci.(ci_ind) c ui) args]) ;

  (** [wh_iota_irrel].  [cumul_typing_gaps.gaps_iota_irrel_rhs], verbatim.
      The rule was added to [whred1] because a well typed match on a
      constructor spine of IRRELEVANT scrutinee type otherwise neither steps
      nor is a normal form; see the header of Conversion/PCUICNormal.v. *)
  wsr_iota_irrel : forall Γ ci mdecl idecl cdecl indices c p brs br s,
      let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
      let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
      let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
      let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
      let get_proj x := List.rev (make_projections ci_br x p.(pparams) p.(puinst)
                          p.(pcontext) (cstr_branch_context ci.(ci_ind) mdecl cdecl)
                          cbty.1 cbty.1) in
      Σ ;;; Γ |- tCase ci p c brs : mkApps ptm (indices ++ [c]) ->
      is_irrelevant typing Σ Γ
        (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
      nth_error idecl.(ind_ctors) 0 = Some cdecl ->
      nth_error brs 0 = Some br ->
      cumulSpec0 typing Σ (Γ ,,, cbty.1) Conv
        (lift0 #|cbty.1| (mkApps ptm (indices ++ [c]))) cbty.2 (tSort s) ->
      Σ ;;; Γ |- iota_red 0 p (get_proj c) br : mkApps ptm (indices ++ [c]) ;

  (** What moves [wh_iota_irrel]'s own two premises onto [type_Case]'s index
      list.  It is [PCUICAlgoConvSound.iota_irrel_indices_independent], which
      (O2) assumes for the same rule and for the same reason
      [relevance_indices_independent] is assumed for [wh_iota]. *)
  wsr_iota_irrel_indices : iota_irrel_indices_independent Σ ;

  (** [wh_proj].  [cumul_typing_gaps.gaps_proj_rhs], verbatim, which is what
      [PCUICIotaTyping.proj_rhs_typing] proves modulo the constructor
      spine. *)
  wsr_proj : forall Γ p args u arg T,
      Σ ;;; Γ |- tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args) : T ->
      nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
      Σ ;;; Γ |- arg : T ;

  (** [wh_fix_arg], the congruence at the recursive argument of a fixpoint:
      [type_App] concludes at [B {0 := a}] and the step is inside [a].
      [cumul_typing_gaps.gaps_conv_subst0], verbatim. *)
  wsr_conv_subst0 : forall Γ na A B s u u',
      Σ ;;; Γ ,, vass na A |- B : tSort s ->
      cumulSpec0 typing Σ Γ Conv u u' A ->
      cumulSpec0 typing Σ Γ Conv (B {0 := u}) (B {0 := u'}) (tSort s) ;

  (** [wh_proj_c], the congruence at the eliminee of a projection.
      [cumul_typing_gaps.gaps_conv_subst_proj], verbatim. *)
  wsr_conv_subst_proj : forall Γ ind ui args c c' pty s,
      Σ ;;; Γ |- c : mkApps (tInd ind ui) args ->
      cumulSpec0 typing Σ Γ Conv c c' (mkApps (tInd ind ui) args) ->
      Σ ;;; Γ |- subst0 (c :: List.rev args) pty : tSort s ->
      cumulSpec0 typing Σ Γ Conv (subst0 (c :: List.rev args) pty)
        (subst0 (c' :: List.rev args) pty) (tSort s) ;

  (** [wh_case], the congruence at the scrutinee: [type_Case] concludes at
      [mkApps ptm (indices ++ [c])], which mentions the scrutinee, so the new
      case expression has to be typed at the OLD index.
      [cumul_typing_gaps.gaps_Case_right], verbatim; only the instance with
      [p' = p] and [brs' = brs] is used here. *)
  wsr_case_index : forall Γ ci p p' pty ps c c' brs brs' typs indices mdecl idecl,
      let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
      let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
      declared_inductive Σ ci.(ci_ind) mdecl idecl ->
      Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
      case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
        typing Σ Γ ci p ps mdecl idecl indices predctx ->
      case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
        typing Σ Γ ci p ps mdecl idecl ptm brs ->
      cumul_predicate (fun Δ x y z => cumulSpec0 typing Σ Δ Conv x y z)
        (compare_universe Σ Conv) Γ p p' pty ps ->
      cumulSpec0 typing Σ Γ Conv c c'
        (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
      cumul_branches (fun Δ x y z => cumulSpec0 typing Σ Δ Conv x y z)
        Γ p brs brs' typs ->
      Σ ;;; Γ |- tCase ci p' c' brs' : mkApps ptm (indices ++ [c])
}.

Arguments wsr_validity {cf Σ} _.
Arguments wsr_step_conv {cf Σ} _.
Arguments wsr_beta {cf Σ} _.
Arguments wsr_fix {cf Σ} _.
Arguments wsr_cofix_case {cf Σ} _.
Arguments wsr_cofix_proj {cf Σ} _.
Arguments wsr_iota {cf Σ} _.
Arguments wsr_iota_irrel {cf Σ} _.
Arguments wsr_iota_irrel_indices {cf Σ} _.
Arguments wsr_proj {cf Σ} _.
Arguments wsr_conv_subst0 {cf Σ} _.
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
    destruct (validity_mod (wsr_validity g) hbody) as (_ & s & hA0 & _).
    cbn in hA0.
    eapply type_Cumul with (A := A {0 := b}) (s := s).
    + exact (substitution_let (wfΣ := wfΣ) hbody).
    + exact (type_LetIn_sort (wfΣ := wfΣ) hj hA0).
    + exact (cumul_Sym typing Σ Γ Cumul (tLetIn na b B A) (A {0 := b}) (tSort s)
               (cumul_zeta typing Σ Γ Conv na B A b (tSort s) hj hA0)).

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
      * refine (cumul_Sym typing Σ Γ Cumul (B {0 := a}) (B {0 := a'}) (tSort s2) _).
        exact (wsr_conv_subst0 g Γ na A B s2 a a' hB
                 (wsr_step_conv g Γ a a' A ha r)).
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
               hd hc hret hside hbrs e e0).
    + (* wh_iota_irrel.  [declared_inductive_inj] identifies the rule's
         declarations with [type_Case]'s, and [wsr_iota_irrel_indices] moves
         the rule's irrelevance and branch-type premises onto [type_Case]'s
         index list; [wsr_iota_irrel] then applies verbatim. *)
      pose proof (hd' := hd). pose proof (d' := d).
      unshelve eapply declared_inductive_to_gen in hd', d'; tea.
      destruct (declared_inductive_inj hd' d') as [-> ->].
      destruct (wsr_iota_irrel_indices g Γ ci mdecl idecl cdecl p br _
                  indices0 indices s t hc i c0) as [ii' [s' cc']].
      eapply wsr_iota_irrel; tea.
      exact (type_Case Σ Γ ci p _ brs indices ps mdecl idecl
               hd hret hc hside hbrs).
    + (* wh_cofix_case *)
      exact (wsr_cofix_case g Γ ci p mfix idx args narg fn brs _
               (type_Case Σ Γ ci p _ brs indices ps mdecl idecl
                  hd hret hc hside hbrs) e).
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
      eapply (wsr_case_index g Γ ci p p pty ps c c' brs brs btyps indices
                mdecl idecl hd hret hside hbrs).
      * repeat split.
        -- exact hpty.
        -- reflexivity.
        -- reflexivity.
        -- assert (eqp : Γ ,,, predctx = Γ ,,, inst_case_predicate_context p).
           { f_equal. exact (case_predicate_context_eq conv_pctx). }
           rewrite <- eqp. now apply cumul_Refl.
      * exact (wsr_step_conv g Γ c c' _ hc r).
      * exact hbtyps.

  (* --- type_Proj: [wh_cofix_proj], [wh_proj], [wh_proj_c] ---------------- *)
  - intros Σ Γ p c u mdecl idecl cdecl pdecl args hd hc IHc hlen wfΣ g v r.
    depelim r.
    + (* wh_cofix_proj *)
      exact (wsr_cofix_proj g Γ p mfix idx args0 narg fn _
               (type_Proj Σ Γ p _ u mdecl idecl cdecl pdecl args hd hc hlen) e).
    + (* wh_proj *)
      exact (wsr_proj g Γ p args0 u0 v _
               (type_Proj Σ Γ p _ u mdecl idecl cdecl pdecl args hd hc hlen) e).
    + (* wh_proj_c: the step is in the eliminee, which the type index
         mentions *)
      destruct (validity_mod (wsr_validity g)
                  (type_Proj Σ Γ p c u mdecl idecl cdecl pdecl args hd hc hlen))
        as (_ & s & hsort & _). cbn in hsort.
      eapply type_Cumul with (A := subst0 (c' :: List.rev args) pdecl.(proj_type)@[u])
                             (s := s).
      * exact (type_Proj Σ Γ p c' u mdecl idecl cdecl pdecl args hd
                 (IHc wfΣ g c' r) hlen).
      * exact hsort.
      * refine (cumul_Sym typing Σ Γ Cumul _ _ (tSort s) _).
        exact (wsr_conv_subst_proj g Γ p.(proj_ind) u args c c'
                 pdecl.(proj_type)@[u] s hc (wsr_step_conv g Γ c c' _ hc r) hsort).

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
    Nine fields are fields of [cumul_typing_gaps] verbatim; [wsr_step_conv]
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
  (hirrel : iota_irrel_indices_independent Σ) : whred_sr_gaps Σ :=
  {| wsr_validity := gaps_validity gaps ;
     wsr_step_conv := fun Γ t v A ht r =>
       whred1_cumulSpec_gen Σ Γ t A ht wfΣ (gaps_validity gaps) hbeta hrel
         hirrel v r ;
     wsr_beta := fun Γ na A b a T ht =>
       snd (cumulSpec0_typing Σ wfΣ gaps Γ Conv (tApp (tLambda na A b) a)
              (b {0 := a}) T (hbeta Γ na A b a T ht)) ;
     wsr_fix := gaps_fix_rhs gaps ;
     wsr_cofix_case := gaps_cofix_case_rhs gaps ;
     wsr_cofix_proj := gaps_cofix_proj_rhs gaps ;
     wsr_iota := gaps_iota_rhs gaps ;
     wsr_iota_irrel := gaps_iota_irrel_rhs gaps ;
     wsr_iota_irrel_indices := hirrel ;
     wsr_proj := gaps_proj_rhs gaps ;
     wsr_conv_subst0 := gaps_conv_subst0 gaps ;
     wsr_conv_subst_proj := gaps_conv_subst_proj gaps ;
     wsr_case_index := gaps_Case_right gaps |}.

(** The two constructor-facing fields go further down than
    [cumul_typing_gaps] does.  PCUICIotaTyping.v proves both of them from the
    facts that are genuinely about a CONSTRUCTOR SPINE, and nothing else, so a
    client that has those rather than the gaps record can build the two fields
    from them.  [wsr_validity] is [iota_rhs_typing]'s other hypothesis; it is
    the same [validity_global] the record already carries. *)
Lemma wsr_iota_of_spine (hv : validity_global Σ)
  (bss : branch_spine_subst_stmt Σ) :
  forall Γ ci mdecl idecl c ui args p ps brs br indices,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    Σ ;;; Γ |- mkApps (tConstruct ci.(ci_ind) c ui) args
           : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
    case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
      typing Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
      typing Σ Γ ci p ps mdecl idecl ptm brs ->
    nth_error brs c = Some br ->
    #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
    Σ ;;; Γ |- iota_red ci.(ci_npar) p args br
           : mkApps ptm (indices ++ [mkApps (tConstruct ci.(ci_ind) c ui) args]).
Proof using wfΣ.
  exact (iota_rhs_typing (wfΣ := wfΣ) hv bss).
Qed.

Lemma wsr_proj_of_spine (pat : proj_arg_typing_stmt Σ) :
  forall Γ p args u arg T,
    Σ ;;; Γ |- tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args) : T ->
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    Σ ;;; Γ |- arg : T.
Proof using wfΣ.
  exact (proj_rhs_typing (wfΣ := wfΣ) pat).
Qed.

(** (O1) at [whred1] from the three bundles the branch already carries.  It is
    also, directly, [cumulSpec0_typing] applied to (O2); the point of the
    direct proof above is that it does not use the three fields of
    [cumul_typing_gaps] that no strategy step can reach. *)
Corollary whred1_sr_from_named_debt
  (gaps : cumul_typing_gaps Σ)
  (hbeta : beta_obligation Σ)
  (hrel : relevance_indices_independent Σ)
  (hirrel : iota_irrel_indices_independent Σ) : whred1_subject_reduction (Σ := Σ).
Proof using wfΣ.
  exact (whred1_sr (whred_sr_gaps_of_gaps gaps hbeta hrel hirrel)).
Qed.

End WhredSR.
