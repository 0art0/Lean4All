(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICLiftSubst PCUICUnivSubst PCUICCumulativitySpec PCUICTyping PCUICEquality
  PCUICGlobalEnv PCUICValidity PCUICValidityFull PCUICWfUniverses PCUICClosedTyp
  PCUICRenameTyp
  PCUICConvCheck PCUICConvCheckSound PCUICRecordEta PCUICAlgoConv
  PCUICNormalCaseRelevance PCUICAlgoConvSound PCUICAlgoConvCase PCUICAlgoConvBeta
  PCUICTelescopeChain PCUICNormal PCUICOpenStatementsCore.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Derive Signature for normal_derivation.

(** Irrelevant-iota transport at the match's own typing data. This retains the
   predicate side conditions and return typing needed to derive it from type
   agreement. Longer notes:
   [proof-commentary.md#pcuicalgoconvreduction]. *)
Definition iota_irrel_indices_case {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ ci mdecl idecl cdecl p br c ind1 ind2 ps s,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps mdecl idecl
      ind2 predctx ->
    Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
    Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ ind1) ->
    Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ ind2) ->
    is_irrelevant typing Σ Γ
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ ind1)) ->
    cumulSpec0 typing Σ (Γ ,,, cbty.1) Conv
      (lift0 #|cbty.1| (mkApps ptm (ind1 ++ [c]))) cbty.2 (tSort s) ->
    (is_irrelevant typing Σ Γ
       (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ ind2))
     × ∑ s', cumulSpec0 typing Σ (Γ ,,, cbty.1) Conv
               (lift0 #|cbty.1| (mkApps ptm (ind2 ++ [c]))) cbty.2 (tSort s')).

Lemma iota_irrel_indices_case_of_independent {cf : checker_flags} {Σ : global_env_ext} :
  iota_irrel_indices_independent Σ -> iota_irrel_indices_case Σ.
Proof.
  intros h Γ ci mdecl idecl cdecl p br c ind1 ind2 ps s predctx ptm cbty
    _ _ _ hc1 hc2 hirr hconv.
  exact (h Γ ci mdecl idecl cdecl p br c ind1 ind2 s hc1 hc2 hirr hconv).
Qed.

(** Raw-step soundness by induction on typing. Unlike the legacy proof,
    irrelevant iota works at any proof scrutinee and uses the deep type test.
    The remaining premises are stated individually; this theorem does not
    assume [HeadSound] or any algorithm/spec equivalence. *)
Lemma head_sound_gen {cf : checker_flags} Σ Γ t A :
  Σ ;;; Γ |- t : A ->
  wf Σ -> beta_obligation Σ ->
  iota_irrel_indices_case Σ -> DeepTypeComparisonSound Σ ->
  CoFixCaseRhsStatement Σ ->
  forall v, whred1 Σ Γ t v -> Σ ;;; Γ ⊢ t ≤S[Conv] v : A.
Proof.
  intro ht. revert Σ Γ t A ht.
  refine (typing_rect _ (fun Σ Γ t A _ =>
    wf Σ -> beta_obligation Σ ->
    iota_irrel_indices_case Σ -> DeepTypeComparisonSound Σ ->
    CoFixCaseRhsStatement Σ ->
    forall v, whred1 Σ Γ t v -> Σ ;;; Γ ⊢ t ≤S[Conv] v : A)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _).

  (* --- type_Rel: [wh_rel] ------------------------------------------------ *)
  - intros Σ Γ n decl wfΓ _ hnth wfΣ hbeta hirrel hdeep hcofix v r.
    unfold PCUICNormal.whred1 in r; depelim r.
    rw hnth in e. cbn in e. noconf e.
    exact (cumul_rel typing Σ Γ Conv n body decl wfΓ hnth H).

  (* --- type_Sort: does not step ------------------------------------------ *)
  - intros Σ Γ s wfΓ _ ws wfΣ hbeta hirrel hdeep hcofix v r. unfold PCUICNormal.whred1 in r; depelim r.

  (* --- type_Prod: does not step ------------------------------------------ *)
  - intros Σ Γ na A B s1 s2 hj _ hB _ wfΣ hbeta hirrel hdeep hcofix v r. unfold PCUICNormal.whred1 in r; depelim r.

  (* --- type_Lambda: does not step ---------------------------------------- *)
  - intros Σ Γ na A b B hj _ hbody _ wfΣ hbeta hirrel hdeep hcofix v r. unfold PCUICNormal.whred1 in r; depelim r.

  (* --- type_LetIn: [wh_zeta], the one case that needs validity ----------- *)
  - intros Σ Γ na b B t0 A hj _ hbody IHbody wfΣ hbeta hirrel hdeep hcofix v r.
    pose proof (gv := validity_global_of (wfΣ := wfΣ)).
    unfold PCUICNormal.whred1 in r; depelim r.
    (* [cumul_zeta] concludes at [A {0 := b}] and [type_LetIn] at
       [tLetIn na b B A]; validity of the body's type in the extended context
       is what lets [cumul_Cumul] move between them, in both directions. *)
    destruct (validity_mod gv hbody) as (_ & s & hA0 & _). cbn in hA0.
    eapply cumul_Cumul with (A := A {0 := b}) (s := s).
    + exact (cumul_zeta typing Σ Γ Conv na B t0 b A _ hj hbody hA0).
    + exact (type_LetIn_sort hj hA0).
    + exact (cumul_Sym typing Σ Γ _ (tLetIn na b B A) (A {0 := b}) (tSort s)
               (cumul_zeta typing Σ Γ Conv na B A b (tSort s) _ hj hA0
                  (type_Sort Σ (Γ ,, vdef na b B) s (typing_wf_local hA0)
                     (typing_wf_sort wfΣ hA0)))).

  (* --- type_App: [wh_beta], [wh_fix], [wh_fix_arg], [wh_app] ------------- *)
  - intros Σ Γ f na A B s a hprod IHprod hf IHf ha IHa wfΣ hbeta hirrel hdeep hcofix v r.
    unfold PCUICNormal.whred1 in r; depelim r.
    + (* wh_beta: requires lambda generation at the assigned function type. *)
      exact (hbeta Γ na0 A0 b a (B {0 := a})
               (type_App Σ Γ (tLambda na0 A0 b) na A B s a hprod hf ha)).
    + (* wh_fix *)
      eapply whred1_cumulSpec_fix; try eassumption.
      exact (type_App Σ Γ _ na A B s a hprod hf ha).
    + (* wh_fix_arg: the step is in the argument *)
      eapply cumul_App; [exact hprod| |].
      * exact (cumul_Refl typing Σ Γ Conv _ _ hf).
      * exact (IHa wfΣ hbeta hirrel hdeep hcofix _ r).
    + (* wh_app: the step is in the head *)
      eapply cumul_App; [exact hprod| |].
      * exact (IHf wfΣ hbeta hirrel hdeep hcofix _ r).
      * exact (cumul_Refl typing Σ Γ Conv _ _ ha).

  (* --- type_Const: [wh_delta] -------------------------------------------- *)
  - intros Σ Γ cst u decl wfΓ _ hd hc wfΣ hbeta hirrel hdeep hcofix v r.
    unfold PCUICNormal.whred1 in r; depelim r.
    assert (edecl : decl0 = decl).
    { pose proof hd as hd'. pose proof d as d'.
      unshelve eapply declared_constant_to_gen in hd', d'; tea.
      exact (declared_constant_inj _ _ d' hd'). }
    subst decl0.
    exact (cumul_delta typing Σ Γ Conv cst decl body hd u
             (type_Const Σ Γ cst u decl wfΓ hd hc) e).

  (* --- type_Ind: does not step ------------------------------------------- *)
  - intros Σ Γ ind u mdecl idecl wfΓ _ hd hc wfΣ hbeta hirrel hdeep hcofix v r. unfold PCUICNormal.whred1 in r; depelim r.

  (* --- type_Construct: does not step ------------------------------------- *)
  - intros Σ Γ ind i u mdecl idecl cdecl wfΓ _ hd hc wfΣ hbeta hirrel hdeep hcofix v r. unfold PCUICNormal.whred1 in r; depelim r.

  (* --- type_Case: relevant/deep irrelevant iota and congruences ---------- *)
  - intros Σ Γ ci p c brs indices ps mdecl idecl predctx ptm hd hret _ hc IHc
      hside _ hbrs wfΣ hbeta hirrel hdeep hcofix v r.
    pose proof hside as hside'. destruct hside' as [eq_npars wf_pred cons wf_pctx
      conv_pctx allowed_elim elim_relevance ind_inst not_cofinite].
    pose proof hbrs as hbrs'. destruct hbrs' as [wf_brs brs_ty].
    unfold PCUICNormal.whred1 in r; depelim r.
    + (* Read the declared relevance at this typing's own index spine. *)
      (* [wh_iota] carries the declared relevance; the rule now asks for it
         as an equation on [idecl]. *)
      assert (hindrel : idecl.(ind_relevance) = Relevant).
      { match goal with H : inductive_relevance _ _ = Some Relevant |- _ =>
          rw (inductive_relevance_declared (wfΣ := wfΣ) hd) in H; now noconf H end. }
      eapply cumul_iota_rel; try eassumption.
      eapply (case_inductive_relevance (wfΣ := wfΣ) Relevant hd
        (typing_wf_local hc) hside); eassumption.
    + (* The deep guard is converted to the spec guard in the branch context. *)
      assert (hdecl := ic_declared d).
      pose proof (hd' := hd). pose proof (d' := hdecl).
      unshelve eapply declared_inductive_to_gen in hd', d'; tea.
      destruct (declared_inductive_inj hd' d') as [em ei].
      assert (hguard : cumulSpec0 typing Σ (ic_context d) Conv
        (ic_left d) (ic_right d) (tSort (ic_sort d))).
      { eapply hdeep; eassumption. }
      pose proof (ic_scrutinee d) as hscr.
      pose proof (ic_irrelevant d) as hirr.
      pose proof (ic_elimination d) as helim.
      pose proof (ic_one_constructor d) as hone.
      pose proof (f_equal (fun bs => nth_error bs 0) (ic_one_branch d)) as hbr.
      unfold ic_context, ic_left, ic_right, ic_reduct,
        case_comparison_left, case_result_type, case_branch_result,
        case_predicate_term in *.
      rw em ei in hguard.
      rw ei in helim, hone.
      rw em ei.
      destruct (hirrel Γ ci mdecl idecl (ic_cdecl d) p (ic_branch d) c
        (ic_indices d) indices ps (ic_sort d) hd hside hret hscr hc hirr hguard)
        as [ii' [s' cc']].
      assert (hindrel' : idecl.(ind_relevance) = Irrelevant).
      { pose proof (edecl := inductive_relevance_declared (wfΣ := wfΣ) hd).
        pose proof (hr0 := ic_relevance d). rw edecl in hr0. now noconf hr0. }
      eapply cumul_iota_irrel; try eassumption.
      rw hone. reflexivity.
    + (* wh_cofix_case.  The rule now carries the reduct's typing too, which
         is exactly [CoFixCaseRhsStatement] at this one instance. *)
      pose proof (hredex := type_Case Σ Γ ci p _ brs indices ps mdecl idecl
                             hd hret hc hside hbrs).
      eapply cumul_cofix_case; [exact hredex| |eassumption].
      eapply hcofix; [exact hredex|eassumption].
    + (* wh_case: the step is in the scrutinee.  [cumul_Case] compares the
         predicate and the branches too, so both have to be built reflexively
         out of the typing premises. *)
      (* the reflexive walk along the declared telescope, out of the same
         [ctx_inst] the side conditions carry *)
      pose proof hside as [_ _ _ _ _ _ _ _ _ _ eidx].
      pose proof (hpty := cumul_ctx_inst_of_ctx_inst
                    (f := id) (g := id)
                    (H := fun Ξ => Ξ) (H1 := fun Ξ => Ξ)
                    (Q := fun Δ t u A => Σ ;;; Δ ⊢ t ≤S[Conv] u : A)
                    ind_inst
                    (fun t T hT => cumul_Refl typing Σ Γ Conv t T hT)
                    eq_refl
                    (fun d Ξ => f_equal (fun x => x :: Ξ) (eq_sym (map_decl_id d)))
                    (fun a Ξ => eq_refl)).
      rw !map_id -eidx in hpty.
      assert (hbr : ∑ typs,
                 cumul_branches (fun Δ x y B => Σ ;;; Δ ⊢ x ≤S[Conv] y : B) Γ p brs brs typs).
      { apply All_sigma_All3.
        refine (All2i_All_right brs_ty _).
        intros branchIndex cdecl br H.
        destruct H as [hctx [wfl [hbody hbty]]].
        exists (case_branch_type ci.(ci_ind) mdecl idecl p br ptm branchIndex cdecl).2.
        split; [reflexivity|].
        (* [case_branch_typing] states the branch context as
           [case_branch_context], [cumul_branch] as [inst_case_branch_context];
           they are equal, by [case_branch_context_eq]. *)
        assert (eqctx : Γ ,,, (case_branch_type ci.(ci_ind) mdecl idecl p br ptm branchIndex cdecl).1
                        = Γ ,,, inst_case_branch_context p br).
        { f_equal. exact (case_branch_context_eq hctx). }
        rewrite <- eqctx. now apply cumul_Refl. }
      destruct hbr as [btyps hbtyps].
      eapply cumul_Case with (mdecl := mdecl) (idecl := idecl) (indices := indices)
        (indices' := indices) (ps := ps) (ps' := ps)
        (typs := btyps).
      * exact hd.
      * exact hret.
      * exact hside.
      * exact hbrs.
      (* [wh_case] steps the SCRUTINEE, so the predicate and the branches are
         unchanged and the three mirror premises at [p'] are the unprimed ones
         verbatim. *)
      * exact hret.
      * exact hside.
      * exact hbrs.
      * repeat split.
        -- exact hpty.
        -- reflexivity.
        -- reflexivity.
        -- (* the same mismatch of context spellings, for the predicate *)
           assert (eqp : Γ ,,, predctx = Γ ,,, inst_case_predicate_context p).
           { f_equal. exact (case_predicate_context_eq conv_pctx). }
           rewrite <- eqp. now apply cumul_Refl.
      * exact (IHc wfΣ hbeta hirrel hdeep hcofix _ r).
      * exact hbtyps.

  (* --- type_Proj: [wh_cofix_proj], [wh_proj], [wh_proj_c] ---------------- *)
  - intros Σ Γ p c u mdecl idecl cdecl pdecl args sp hd hc IHc hlen hsp ihsp
      wfΣ hbeta hirrel hdeep hcofix v r.
    unfold PCUICNormal.whred1 in r; depelim r.
    + (* wh_cofix_proj *)
      eapply cumul_cofix_proj; [|eassumption].
      exact (type_Proj Σ Γ p _ u mdecl idecl cdecl pdecl args sp hd hc hlen hsp).
    + (* wh_proj *)
      eapply cumul_proj; [|eassumption].
      exact (type_Proj Σ Γ p _ u mdecl idecl cdecl pdecl args sp hd hc hlen hsp).
    + (* wh_proj_c.  Both [type_Proj] and [cumul_Proj] carry the sort of the
         projection's instantiated type, so the rule's own premise serves. *)
      eapply cumul_Proj; [exact hd|exact hlen|exact hsp|].
      exact (IHc wfΣ hbeta hirrel hdeep hcofix _ r).

  (* --- type_Fix: does not step (the redex is [tApp], see [wh_fix]) ------- *)
  - intros Σ Γ mfix n decl wfΓ _ hg hnth hty _ hbod _ hwf wfΣ hbeta hirrel hdeep hcofix v r.
    unfold PCUICNormal.whred1 in r; depelim r.

  (* --- type_CoFix: does not step ----------------------------------------- *)
  - intros Σ Γ mfix n decl wfΓ _ hg hnth hty _ hbod _ hwf wfΣ hbeta hirrel hdeep hcofix v r.
    unfold PCUICNormal.whred1 in r; depelim r.

  (* --- type_Cumul: the re-indexing the whole induction is for ------------ *)
  - intros Σ Γ t0 A B s ht IHt hB IHB hcum wfΣ hbeta hirrel hdeep hcofix v r.
    exact (cumul_Cumul typing Σ Γ Conv t0 v A B s
             (IHt wfΣ hbeta hirrel hdeep hcofix v r) hB hcum).
Qed.

(** [HeadSound] is now derived, rather than assumed wholesale. The
    two legacy residues concern beta and the irrelevant guard's indices; [hdeep]
    is the new normalization-to-conversion theorem still to be completed. *)
Theorem head_sound {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
    (hbeta : beta_obligation Σ)
    (hirrel : iota_irrel_indices_independent Σ)
    (hdeep : DeepTypeComparisonSound Σ)
    (hcofix : CoFixCaseRhsStatement Σ) : HeadSound Σ.
Proof.
  intros Γ t u A ht hr.
  exact (head_sound_gen Σ Γ t A ht wfΣ hbeta
           (iota_irrel_indices_case_of_independent hirrel) hdeep hcofix u hr).
Qed.

(** Assembled soundness of checking, with no [HeadSound],
    [ind_spine_inversion], [record_eta_typing] or constructor-spine parameter.
    The remaining assumptions are the explicit lower-level residues above
    and the two declaration-telescope facts. *)
Theorem sound_from_residues {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
    (hbeta : beta_obligation Σ)
    (hirrel : iota_irrel_indices_independent Σ)
    (hdeep : DeepTypeComparisonSound Σ)
    (hcofix : CoFixCaseRhsStatement Σ)
    (hParams : @ctor_param_telescope cf Σ) (hProjs : @record_proj_telescope cf Σ)
    (hRetype : SpecRetypeStatement Σ)
    Γ pb t u A :
  conv_check Σ Γ pb t u A -> cumulSpec0 typing Σ Γ pb t u A.
Proof.
  exact (impl_spec (head_sound hbeta hirrel hdeep hcofix)
    hParams hProjs hRetype Γ pb t u A).
Qed.

(** Beta is now supplied by product-path injectivity. This assembly states
    that dependency rather than assuming the beta conclusion itself. It
    does not claim that path injectivity has been derived from the legacy
    weak-head injectivity assumption. *)
Theorem head_sound_from_product_paths {cf : checker_flags}
    {Σ : global_env_ext} {wfΣ : wf Σ}
    (hPi : TypedProductPathInjectivity Σ)
    (hirrel : iota_irrel_indices_independent Σ)
    (hdeep : DeepTypeComparisonSound Σ)
    (hcofix : CoFixCaseRhsStatement Σ) : HeadSound Σ.
Proof.
  exact (head_sound (beta_obligation_of_product_paths hPi) hirrel hdeep hcofix).
Qed.

Theorem sound_from_product_paths {cf : checker_flags}
    {Σ : global_env_ext} {wfΣ : wf Σ}
    (hPi : TypedProductPathInjectivity Σ)
    (hirrel : iota_irrel_indices_independent Σ)
    (hdeep : DeepTypeComparisonSound Σ)
    (hcofix : CoFixCaseRhsStatement Σ)
    (hParams : @ctor_param_telescope cf Σ) (hProjs : @record_proj_telescope cf Σ)
    (hRetype : SpecRetypeStatement Σ)
    Γ pb t u A :
  conv_check Σ Γ pb t u A -> cumulSpec0 typing Σ Γ pb t u A.
Proof.
  exact (impl_spec (head_sound_from_product_paths hPi hirrel hdeep hcofix)
    hParams hProjs hRetype Γ pb t u A).
Qed.

(** Unlike a generic raw-step expansion, beta now supplies the reduct's
    typing as well. The finite typed reduction contains no spec witness. *)
Lemma red_typed_beta {cf : checker_flags}
    {Σ : global_env_ext} {wfΣ : wf Σ}
    (hPi : TypedProductPathInjectivity Σ) Γ na A b a T :
  typing Σ Γ (tApp (tLambda na A b) a) T ->
  red_typed Σ Γ T (tApp (tLambda na A b) a) (b {0 := a}).
Proof.
  intro ht. eapply hred_step; [exact ht|apply dn_beta|].
  apply hred_refl. exact (beta_subject_reduction_of_product_paths hPi _ _ _ _ _ _ ht).
Qed.
