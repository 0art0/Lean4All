(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require utils.
From Equations.Prop Require DepElim.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst PCUICGlobalEnv PCUICCases PCUICAnnotatedSpine PCUICAnnotatedProjection PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICWfUniverses PCUICConversionChain PCUICCumulativitySpec PCUICBranchInstantiation PCUICConversionBoundary PCUICContextSubst PCUICEquality.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormal PCUICNormalFormEquality PCUICDeepNormalDeterminism PCUICNormalComparisonInduction PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalSoundVariance PCUICComputationalNormalSound PCUICComputationalNormalComparison PCUICComputationalNormalCertification PCUICNormalComplete.
From MetaRocq.SafeChecker Require PCUICNormalization PCUICNormalizationCompleteness PCUICSafeConversionView TemplateAnnotationSearch PCUICCertifiedHeadComputation PCUICNormalizationCertificateTypes.
From Stdlib Require ssreflect ssrbool Eqdep_dec Lia.

(** * PCUICComputationalTypeReduction *)
(** * Computational certificates for neutral evaluation *)
Import utils.
Import DepElim.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst PCUICGlobalEnv.
Import PCUICDeepNormal PCUICNormalFormEquality.
Import PCUICNormalization PCUICNormalizationCompleteness PCUICSafeConversionView TemplateAnnotationSearch.
Import ssreflect ssrbool Eqdep_dec.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section TypeReduction.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ).

Context (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Lemma computational_type_before_reduction Γ A A' s n
    (red : deep_red_type Σ Γ A A' s) (normal : deep_type Σ Γ A' n s) :
  deep_type Σ Γ A n s.
Proof.
  destruct (type_head Γ A' n s normal) as [B [next endpoint]].
  depelim red. depelim next.
  apply (dn_type_red Σ Γ A B n s); [|exact endpoint].
  apply dn_red_type; [|exact next2].
  exact (PCUICDeepNormalDeterminism.whred_trans red1 next1).
Defined.

End TypeReduction.

(** * PCUICCertifiedNormalComputation *)
Set Default Goal Selector "1".
Import PCUICNormalComparisonInduction.
(** * Structural translation of certified deep normalization

    Head and deep judgments are translated in one certificate induction.
    Neutral translations receive their inferred-type cache from the caller.
    Application spines carry their incoming-type caches as child certificates.
    Auxiliary walks carry relevance and branch constraints from the source. *)
Import DepElim.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases PCUICGlobalEnv PCUICAnnotatedSpine PCUICAnnotatedProjection PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICWfUniverses PCUICConversionChain PCUICCumulativitySpec PCUICLiftSubst PCUICBranchInstantiation PCUICConversionBoundary PCUICContextSubst PCUICEquality.
Import PCUICDeepNormal PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalSoundVariance PCUICComputationalNormalSound PCUICComputationalNormalComparison PCUICNormalFormEquality PCUICComputationalNormalCertification.
Import PCUICCertifiedHeadComputation PCUICNormalizationCertificateTypes PCUICNormalizationCompleteness.
Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC.Conversion Require Import PCUICErasureSimulation PCUICErasureNormalDeterminism.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import ComputationalSoundness ComputationalComparison ComputationalCertification.

Lemma computational_subst_telescope_relevances ss k Δ :
  All computational_decl_relevance Δ ->
  All computational_decl_relevance (subst_telescope ss k Δ).
Proof.
  intro relevant. unfold subst_telescope, mapi.
  apply All_mapi. eapply All_Alli; [exact relevant|].
  intros i [na [b|] A s] compatible; exact compatible.
Qed.

Section DeepComputation.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : C.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hComparison : DeclarativeComparisonInjectivity Σ).

Definition computational_branch_inputs Γ ci md id p k ctors brs : Type :=
  All2i (fun i cd br =>
    eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) ×
    let cbty := case_branch_type ci.(ci_ind) md id p br (case_predicate_term ci md id p) i cd in
    wf_local Σ (Γ ,,, cbty.1) × typing Σ (Γ ,,, cbty.1) br.(bbody) cbty.2 ×
    typing Σ (Γ ,,, cbty.1) cbty.2 (tSort p.(psort))) k ctors brs.

Lemma computational_mfix_relevances Γ ds :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ->
  All (fun d => isSortRel d.(dsort) d.(dname).(binder_relevance)) ds.
Proof.
  intro typed. eapply All_impl; [exact typed|].
  intros d valid. exact (computational_lift_relevance valid).
Qed.

Definition computational_sort_cache Γ s S
    (typed : typing Σ Γ (tSort s) (tSort S))
    (equal : normal_sort_eqb Σ S (Sort.super s) = true) :
    deep_type Σ Γ (tSort s) (nfSort s) S.
Proof.
  eapply dn_type_red.
  - eapply dn_red_type; [apply dn_red_refl|apply dn_whnf_sort].
  - eapply dn_type_sort; [exact (typing_sort_wf wfΣ typed)|
      exact (typing_wf_sort wfΣ typed)|exact equal].
Defined.

Lemma computational_red_term_whnf Γ t u A s (red : deep_red_term Σ Γ t u A s) :
  whnf Σ Γ u.
Proof. unfold deep_red_term in red. depelim red. assumption. Qed.

Definition certified_deep_computation (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_type Γ A n s => deep_type Σ Γ A n s
  | C.nj_type_whnf Γ A n s => deep_type_whnf Σ Γ A n s
  | C.nj_normal Γ t n A nA s => deep_normal Σ Γ t n A nA s
  | C.nj_normal_whnf Γ t n A nA s => whnf Σ Γ t -> deep_normal_whnf Σ Γ t n A nA s
  | C.nj_neutral Γ t n A s =>
      forall nA, deep_type Σ Γ A nA s -> deep_neutral Σ Γ t n A s
  | C.nj_spine Γ h T args n T' => typing Σ Γ h T -> deep_spine Σ Γ h T args n T'
  | C.nj_args Γ args Δ n => All computational_decl_relevance Δ -> deep_args Σ Γ args Δ n
  | C.nj_prims Γ A nA s vs n => deep_prims Σ Γ A nA s vs n
  | C.nj_context Γ Δ n => All computational_decl_relevance Δ -> deep_context Σ Γ Δ n
  | C.nj_branches Γ ci md id p k ctors brs n =>
      computational_branch_inputs Γ ci md id p k ctors brs ->
      deep_branches Σ Γ ci md id p k ctors brs n
  | C.nj_mfix Γ Ξ ds n =>
      All (fun d => isSortRel d.(dsort) d.(dname).(binder_relevance)) ds -> deep_mfix Σ Γ Ξ ds n
  | _ => certified_head_computation (Σ := Σ) j
  end.

Lemma computational_case_constraints Γ ci p ps md id indices predctx :
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices predctx ->
  normal_case_constraints Σ ci p ps md id.
Proof. intro side. destruct side. constructor; assumption. Qed.

Lemma certified_deep_derivation_computation j (cert : C.certified_derivation Σ j) :
  certified_deep_computation j.
Proof.
  induction cert; cbn [certified_deep_computation certified_head_computation] in *;
    try exact tt.
  all: try solve [
    match goal with
    | |- forall T, typing _ _ _ T -> whred1 _ _ _ _ => idtac
    | |- forall T, typing _ _ _ T -> whred _ _ _ _ => idtac
    | |- forall T, typing _ _ _ T -> whne _ _ _ => idtac
    | |- forall T, typing _ _ _ T -> whnf _ _ _ => idtac
    | |- deep_red_type _ _ _ _ _ => idtac
    | |- deep_red_term _ _ _ _ _ _ => idtac
    end; intros; econstructor; eauto].
  all: try (match goal with
    | |- forall T, typing _ _ _ T -> _ => intros resultType source
    end).
  all: try (intro normal).
  - eapply dn_iota; try eassumption.
    eapply (certified_constructor_instance wfΣ hNorm hInj); eassumption.
  - set (data := computational_case_data wfΣ _ _ _ _ _ d).
    pose proof (certification_case_data_typing_from_source wfΣ data d.(C.ic_case_typing)) as sorted.
    change (whred1 Σ Γ (tCase ci p c brs) (ic_reduct data)).
    eapply dn_iota_irrel with (nl := nl) (nr := nr) (nparams := nparams).
    + exact (certified_type_computation_at_sort wfΣ hNorm hInj _ _ _ _ _ cert1 IHcert1 sorted.2.2.2.2.1).
    + exact (certified_type_computation_at_sort wfΣ hNorm hInj _ _ _ _ _ cert2 IHcert2 sorted.2.2.2.2.2).
    + exact e.
    + apply IHcert3. apply All_rev.
      exact (computational_context_relevances (conv_boundary_ind_telescope
        (typing_wf_local d.(C.ic_case_typing)) d.(C.ic_declared)
        (annotated_scrutinee_instance d.(C.ic_declared) d.(C.ic_scrutinee))).1).
  - destruct (annotated_mkApps_argument source e1) as [argument sorted].
    eapply dn_fix; try eassumption.
    exact (certified_argument_relevance wfΣ hNorm hInj _ _ _ _ t0 argument sorted i).
  - assert (selected : nth_error (pre ++ a :: suffix) narg = Some a).
    { rw -e0 nth_error_app2; [lia|]. rw Nat.sub_diag. reflexivity. }
    destruct (annotated_mkApps_argument source selected) as [argument sorted].
    eapply dn_fix_arg; try eassumption.
    + exact (certified_argument_relevance wfΣ hNorm hInj _ _ _ _ t argument sorted i).
    + exact (IHcert _ argument).
  - destruct (annotated_mkApps_argument source (n := 5) (a := n6) eq_refl) as [argument sorted].
    eapply dn_quot_lift; try eassumption.
    exact (certified_argument_relevance wfΣ hNorm hInj _ _ _ _ t argument sorted i).
  - destruct (annotated_mkApps_argument source (n := 5) (a := n6) eq_refl) as [argument sorted].
    eapply dn_quot_lift_arg; try eassumption.
    + exact (certified_argument_relevance wfΣ hNorm hInj _ _ _ _ t argument sorted i).
    + exact (IHcert _ argument).
  - destruct (annotated_mkApps_argument source (n := 4) (a := n5) eq_refl) as [argument sorted].
    eapply dn_quot_ind; try eassumption.
    exact (certified_argument_relevance wfΣ hNorm hInj _ _ _ _ t argument sorted i).
  - destruct (annotated_mkApps_argument source (n := 4) (a := n5) eq_refl) as [argument sorted].
    eapply dn_quot_ind_arg; try eassumption.
    + exact (certified_argument_relevance wfΣ hNorm hInj _ _ _ _ t argument sorted i).
    + exact (IHcert _ argument).
  - destruct (inversion_App_parts source) as [binder [body [function argument]]].
    apply dn_step_app. exact (IHcert _ function).
  - eapply dn_step_case; [exact d|exact e|exact (IHcert _ t)].
  - destruct (annotated_projection_inversion source) as [md [id [cd [pd [hd [cu [scrutinee rest]]]]]]].
    apply dn_step_proj. exact (IHcert _ scrutinee).
  - pose proof (IHcert1 _ source) as step.
    apply (dn_red_step Σ Γ t u v step).
    exact (IHcert2 _ (computation_step_sound wfΣ hNorm hInj hHeads step source).1).
  - destruct (inversion_App_parts source) as [binder [body [function argument]]].
    apply dn_whne_app; [exact (IHcert _ function)|exact e|exact e0].
  - eapply dn_whne_case; [exact d|exact e|exact (IHcert _ t)].
  - set (data := computational_case_data wfΣ _ _ _ _ _ d).
    pose proof (certification_case_data_typing_from_source wfΣ data d.(C.ic_case_typing)) as sorted.
    eapply dn_whne_case_irrel with (d := data) (nl := nl) (nr := nr) (nparams := nparams).
    + exact (certified_type_computation_at_sort wfΣ hNorm hInj _ _ _ _ _ cert1 IHcert1 sorted.2.2.2.2.1).
    + exact (certified_type_computation_at_sort wfΣ hNorm hInj _ _ _ _ _ cert2 IHcert2 sorted.2.2.2.2.2).
    + exact e.
    + apply IHcert3. apply All_rev.
      exact (computational_context_relevances (conv_boundary_ind_telescope
        (typing_wf_local d.(C.ic_case_typing)) d.(C.ic_declared)
        (annotated_scrutinee_instance d.(C.ic_declared) d.(C.ic_scrutinee))).1).
  - destruct (annotated_projection_inversion source) as [md [id [cd [pd [hd [cu [scrutinee rest]]]]]]].
    apply dn_whne_proj. exact (IHcert _ scrutinee).
  - destruct (nth_error args narg) as [annot|] eqn:selected.
    + rw nth_error_map selected in e0. noconf e0.
      destruct (annotated_mkApps_argument source selected) as [argument sorted].
      eapply dn_whne_fix_stuck; [exact e| |exact (IHcert _ argument)].
      rw nth_error_map selected. reflexivity.
    + rw nth_error_map selected in e0. discriminate.
  - destruct (annotated_mkApps_argument source e0) as [argument sorted].
    eapply dn_whne_fix_irrel; try eassumption.
    exact (certified_argument_relevance wfΣ hNorm hInj _ _ _ _ t argument sorted i).
  - destruct (annotated_mkApps_argument source (n := 5) (a := n6) eq_refl) as [argument sorted].
    eapply dn_whne_quot_lift_stuck; [exact d|exact e|exact (IHcert _ argument)|exact e0].
  - destruct (annotated_mkApps_argument source (n := 5) (a := n6) eq_refl) as [argument sorted].
    eapply dn_whne_quot_lift_irrel; [exact d|exact e|].
    exact (certified_argument_relevance wfΣ hNorm hInj _ _ _ _ t argument sorted i).
  - destruct (annotated_mkApps_argument source (n := 4) (a := n5) eq_refl) as [argument sorted].
    eapply dn_whne_quot_ind_stuck; [exact d|exact e|exact (IHcert _ argument)|exact e0].
  - destruct (annotated_mkApps_argument source (n := 4) (a := n5) eq_refl) as [argument sorted].
    eapply dn_whne_quot_ind_irrel; [exact d|exact e|].
    exact (certified_argument_relevance wfΣ hNorm hInj _ _ _ _ t argument sorted i).
  - apply dn_whnf_ne. exact (IHcert _ source).
  - apply dn_red_type; [exact (IHcert1 _ t)|].
    exact (IHcert2 _ (computation_red_sound wfΣ hNorm hInj hHeads (IHcert1 _ t) t).1).
  - apply dn_red_term; [exact (IHcert1 _ t1)|].
    exact (IHcert2 _ (computation_red_sound wfΣ hNorm hInj hHeads (IHcert1 _ t1) t1).1).
  - eapply dn_type_red.
    + exact IHcert1.
    + exact IHcert2.
  - eapply dn_type_sort; [exact (typing_sort_wf wfΣ t)|exact (typing_wf_sort wfΣ t)|exact e].
  - eapply dn_type_prod; [exact (typing_wf_sort wfΣ t)| |exact e|exact IHcert1|exact IHcert2].
    exact (computational_lift_relevance (prod_binder_judgement t)).
  - eapply dn_type_ind; [exact d|eassumption|exact (annotated_ind_instance d t)|exact (typing_wf_sort wfΣ t)|eassumption|].
    apply IHcert. apply All_rev.
    exact (computational_context_relevances (conv_boundary_ind_telescope (typing_wf_local t) d (annotated_ind_instance d t)).1).
  - eapply dn_type_indV; [exact d|eassumption|exact (annotated_ind_instance d t)|exact (typing_wf_sort wfΣ t)|eassumption|].
    apply IHcert. apply All_rev.
    exact (computational_context_relevances (conv_boundary_ind_telescope (typing_wf_local t) d (annotated_ind_instance d t)).1).
  - eapply dn_type_neutral; [exact (typing_wf_sort wfΣ t)|exact IHcert3| | |exact e].
    + exact (IHcert1 _ t).
    + exact (IHcert2 _ IHcert3).
  - eapply dn_normal_red.
    + exact IHcert1.
    + exact IHcert2.
    + apply IHcert3. exact (computational_red_term_whnf _ _ _ _ _ IHcert2).
    + exact e.
  - apply dn_normal_proof. exact IHcert.
  - eapply dn_normal_sort; [exact (typing_sort_wf wfΣ t)|exact IHcert|exact e].
  - eapply dn_normal_prod; [ |exact IHcert1|exact e|exact IHcert2|exact IHcert3].
    exact (computational_lift_relevance (prod_binder_judgement t)).
  - eapply dn_normal_fun; [exact normal|exact (typing_wf_sort wfΣ t0)| |exact e|exact IHcert1|exact IHcert2|exact IHcert3].
    exact (computational_lift_relevance (prod_binder_judgement t0)).
  - eapply dn_normal_ind; [exact d|eassumption|exact (annotated_ind_instance d t)|exact IHcert1|eassumption|].
    apply IHcert2. apply All_rev.
    exact (computational_context_relevances (conv_boundary_ind_telescope (typing_wf_local t) d (annotated_ind_instance d t)).1).
  - eapply dn_normal_indV; [exact d|eassumption|exact (annotated_ind_instance d t)|exact IHcert1|eassumption|].
    apply IHcert2. apply All_rev.
    exact (computational_context_relevances (conv_boundary_ind_telescope (typing_wf_local t) d (annotated_ind_instance d t)).1).
  - eapply dn_normal_construct; try eassumption.
    + exact (constructor_instance_consistent d t).
    + apply IHcert2. apply All_rev.
      exact (computational_context_relevances (conv_boundary_cstr_telescope (typing_wf_local t) d (constructor_instance_consistent d t))).
  - eapply dn_normal_constructV; try eassumption.
    + exact (constructor_instance_consistent d t).
    + apply IHcert2. apply All_rev.
      exact (computational_context_relevances (conv_boundary_cstr_telescope (typing_wf_local t) d (constructor_instance_consistent d t))).
  - eapply dn_normal_prim_int; eassumption.
  - eapply dn_normal_prim_float; eassumption.
  - eapply dn_normal_prim_string; eassumption.
  - eapply dn_normal_prim_array; eassumption.
  - eapply dn_normal_record; try eassumption.
    apply IHcert2. apply All_rev.
    exact (computational_context_relevances (conv_boundary_cstr_telescope (typing_wf_local t0) d (annotated_scrutinee_instance (proj1 d) t0))).
  - eapply dn_normal_cofix; try eassumption.
    + apply IHcert2. eapply computational_mfix_relevances; eassumption.
    + apply IHcert3. eapply type_CoFix; try eassumption;
        try (apply All_def_type_c_of; eassumption); try (apply All_def_body_c_of; eassumption).
      exact (typing_wf_local t).
  - pose proof (IHcert2 nA' IHcert3) as neutral.
    eapply dn_normal_neutral; eassumption.
  - intro cache.
    eapply dn_neutral_rel; [exact e|exact e0| |exact cache].
    exact (IHcert _ (type_Rel Σ Γ i decl (typing_wf_local t) e)).
  - intro cache.
    eapply dn_neutral_const; [exact d| | |exact cache].
    + destruct (inversion_Const_parts t) as [decl0 [d0 instance]].
      pose proof d as hd. pose proof d0 as hd'.
      unshelve eapply declared_constant_to_gen in hd; tea.
      unshelve eapply declared_constant_to_gen in hd'; tea.
      pose proof (declared_constant_inj _ _ hd hd') as same. subst decl0. exact instance.
    + exact (IHcert _ t).
  - intro cache.
    pose proof (IHcert2 nTf IHcert6) as head.
    pose proof (C.neutral_app_function_typing l cert2 cert4 c) as function.
    pose proof (type_Prod Σ Γ na A B sA sB l
      (C.deep_type_has_type Σ _ _ _ _ cert4)) as sortedProduct.
    assert (product : C.deep_type Σ Γ (tProd na sA sB A B)
      (nfProd na.(binder_relevance) sA sB nA nB) (Sort.sort_of_product sA sB)).
    { eapply C.dn_type_red.
      - eapply C.dn_red_type; [exact sortedProduct|apply C.dn_red_refl|apply C.dn_whnf_prod|].
        apply conv_Refl. exact sortedProduct.
      - eapply C.dn_type_prod; [exact sortedProduct|apply normal_sort_eqb_refl|exact cert3|exact cert4]. }
    pose proof (PCUICNormalComplete.type_comparison_complete_of_conversion wfΣ hNorm hInj
      (joint_steps_certified_neutral_app wfΣ hNorm hInj hComparison) c _ _ _ _ cert6 product) as agrees.
    eapply dn_neutral_app; try eassumption.
    + exact (IHcert1 _ t).
    + exact (computational_lift_relevance l).
    + exact (typing_wf_sort wfΣ (C.deep_type_has_type Σ _ _ _ _ cert6)).
  - intro outputCache.
    pose proof (C.neutral_proj_scrutinee_typing cert4 cert2 c1) as typedScrutinee.
    assert (storedToInferred : convSpec0 typing Σ Γ
      (tInd p.(proj_ind) u params) (tInd p.(proj_ind) u' args) (tSort sr)).
    { apply conv_Sym. exact c1. }
    pose proof (PCUICNormalComplete.type_comparison_complete_of_conversion wfΣ hNorm hInj
      (joint_steps_certified_neutral_app wfΣ hNorm hInj hComparison) storedToInferred
      _ _ _ _ cert2 cert6) as agrees.
    pose proof (IHcert4 nTc IHcert6) as scrutinee.
    assert (typedProjection : typing Σ Γ (tProj p u params s c)
      (subst0 (c :: List.rev params) pdecl.(proj_type)@[u])).
    { eapply type_Proj; [exact d|exact c0|exact typedScrutinee|exact e|
      exact (C.normal_derivation_typing Σ _ cert3)|exact (C.deep_type_has_type Σ _ _ _ _ cert5)|assumption]. }
    eapply dn_neutral_proj; try eassumption.
    + exact (IHcert1 _ typedProjection).
    + apply IHcert3. apply All_rev.
      pose proof (conv_boundary_cstr_telescope (typing_wf_local typedScrutinee)
        (declared_projection_constructor' d) c0) as local.
      unfold cstr_telescope in local. rw app_context_assoc in local.
      exact (computational_context_relevances (All_local_env_app_inv local).1).
  - intro cache.
    pose proof (IHcert7 nTc IHcert8) as scrutinee.
    assert (constraints : normal_case_constraints Σ ci p ps mdecl idecl).
    { eapply computational_case_constraints; eassumption. }
    pose proof (ncc_sort _ _ _ _ _ _ constraints) as sortEqual. subst ps.
    eapply dn_neutral_case; try eassumption.
    + exact (IHcert1 _ t).
    + apply IHcert2. apply All_rev.
      pose proof (C.normal_derivation_type_sorting Σ _ cert6) as typedInd.
      exact (computational_context_relevances (conv_boundary_ind_telescope
        (typing_wf_local t) d (annotated_ind_instance d typedInd)).1).
    + apply IHcert3.
      exact (computational_context_relevances (typing_wf_local (C.deep_type_has_type Σ _ _ _ _ cert4))).
    + apply IHcert5.
      destruct c1 as [_ inputs]. exact inputs.
  - intro cache.
    set (data := computational_case_data wfΣ _ _ _ _ _ d).
    pose proof (certification_case_data_typing_from_source wfΣ data d.(C.ic_case_typing)) as sorted.
    assert (constraints : normal_case_constraints Σ ci p ps d.(C.ic_mdecl) d.(C.ic_idecl)).
    { eapply computational_case_constraints; eassumption. }
    pose proof (ncc_sort _ _ _ _ _ _ constraints) as sortEqual. subst ps.
    eapply dn_neutral_case_irrel with (d := data); try eassumption.
    + exact (certified_type_computation_at_sort wfΣ hNorm hInj _ _ _ _ _ cert1 IHcert1 sorted.2.2.2.2.1).
    + exact (certified_type_computation_at_sort wfΣ hNorm hInj _ _ _ _ _ cert2 IHcert2 sorted.2.2.2.2.2).
    + apply IHcert3. apply All_rev.
      exact (computational_context_relevances (conv_boundary_ind_telescope
        (typing_wf_local d.(C.ic_case_typing)) d.(C.ic_declared)
        (annotated_scrutinee_instance d.(C.ic_declared) d.(C.ic_scrutinee))).1).
    + apply IHcert4.
      exact (computational_context_relevances (typing_wf_local (C.deep_type_has_type Σ _ _ _ _ cert5))).
    + apply IHcert6.
      destruct c1 as [_ inputs].
      assert (ctor : nth_error d.(C.ic_idecl).(ind_ctors) 0 = Some d.(C.ic_cdecl)).
      { rw d.(C.ic_one_constructor). reflexivity. }
      assert (branch : nth_error brs 0 = Some d.(C.ic_branch)).
      { exact (f_equal (fun bs => nth_error bs 0) d.(C.ic_one_branch)). }
      constructor; [exact (All2i_nth_error inputs ctor branch)|constructor].
  - intro cache.
    assert (constraints : normal_case_constraints Σ ci p ps mdecl idecl).
    { eapply computational_case_constraints; eassumption. }
    eapply dn_neutral_case_empty; try eassumption.
    + apply IHcert1. apply All_rev.
      exact (computational_context_relevances (conv_boundary_ind_telescope
        (typing_wf_local t) d (annotated_scrutinee_instance d t0)).1).
    + apply IHcert2.
      exact (computational_context_relevances (typing_wf_local (C.deep_type_has_type Σ _ _ _ _ cert3))).
  - intro cache.
    eapply dn_neutral_fix; try eassumption.
    + exact (IHcert1 _ t).
    + apply IHcert2. eapply computational_mfix_relevances; eassumption.
    + apply IHcert3. eapply type_Fix; try eassumption;
        try (apply All_def_type_c_of; eassumption); try (apply All_def_body_c_of; eassumption).
      exact (typing_wf_local t).
  - intro cache.
    destruct (computational_lift_ind_type _ _ _ _ _ _ _ cache w l)
      as [nU liftCache].
    exact (dn_neutral_lower Σ Γ t n s s' i u args (IHcert nU liftCache)).
  - intro cache.
    pose proof IHcert2 as red.
    eapply dn_neutral_red; [|exact red].
    apply (IHcert1 normal).
    exact (computational_type_before_reduction Γ A A' s normal red cache).
  - apply dn_spine_nil.
  - destruct (annotated_typing_boundary t0) as [r sortedProduct].
    pose proof (type_Prod Σ Γ a.(aa_name) a.(aa_dom) a.(aa_cod)
      a.(aa_sdom) a.(aa_scod) (prod_binder_judgement sortedProduct)
      (C.deep_type_has_type Σ _ _ _ _ cert2)) as canonicalProduct.
    assert (productCache : C.deep_type Σ Γ
      (tProd a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod))
      (nfProd a.(aa_name).(binder_relevance) a.(aa_sdom) a.(aa_scod) nA nB)
      (Sort.sort_of_product a.(aa_sdom) a.(aa_scod))).
    { eapply C.dn_type_red.
      - eapply C.dn_red_type; [exact canonicalProduct|apply C.dn_red_refl|apply C.dn_whnf_prod|].
        apply conv_Refl. exact canonicalProduct.
      - eapply C.dn_type_prod; [exact canonicalProduct|apply normal_sort_eqb_refl|exact cert1|exact cert2]. }
    pose proof (certified_type_chain_agreement wfΣ hNorm hInj hComparison Γ T _
      (typing_unique wfΣ Γ h _ _ t t0) _ _ _ _ cert8 productCache) as agrees.
    eapply dn_spine_cons; try eassumption.
    + exact (computational_lift_relevance (prod_binder_judgement sortedProduct)).
    + apply IHcert7. exact t1.
  - apply dn_args_nil.
  - depelim normal. eapply dn_args_ass; try eassumption.
    apply IHcert3. exact (computational_subst_telescope_relevances _ _ _ normal).
  - depelim normal. eapply dn_args_def; try eassumption.
    apply IHcert. exact (computational_subst_telescope_relevances _ _ _ normal).
  - apply dn_prims_nil.
  - eapply dn_prims_cons; eassumption.
  - apply dn_context_nil.
  - depelim normal. eapply dn_context_assum; try eassumption. exact (IHcert1 normal).
  - depelim normal. eapply dn_context_def; try eassumption. exact (IHcert1 normal).
  - apply dn_branches_nil.
  - unfold computational_branch_inputs in normal. depelim normal.
    destruct p0 as [names [local [body sorted]]].
    eapply dn_branches_cons; try eassumption.
    + apply normal_sort_eqb_spec.
      exact (PCUICNormalComplete.sort_of_type_unique wfΣ hNorm hInj
        (C.deep_type_has_type Σ _ _ _ _ cert2) sorted).
    + apply IHcert1. exact (computational_context_relevances local).
    + apply IHcert4. exact normal.
  - apply dn_mfix_nil.
  - depelim normal. eapply dn_mfix_cons; try eassumption. exact (IHcert3 normal).
  - destruct (PCUICConversionBoundary.inversion_tUp source) as [hA _].
    apply dn_step_up; [assumption|assumption|exact (IHcert _ hA)].
  - destruct (PCUICConversionBoundary.inversion_tUp source) as [hA _].
    apply dn_whnf_up_ne; [assumption|exact (IHcert _ hA)].
  - match goal with ht : typing _ _ (tUp _ _ _) (tSort _) |- _ =>
      eapply dn_type_up; [exact (typing_wf_sort wfΣ ht)|eassumption..] end.
  - match goal with ht : typing _ _ (tUp _ _ _) (tSort _) |- _ =>
      eapply dn_normal_up; [exact (typing_wf_sort wfΣ ht)|exact IHcert1|eassumption|eassumption|eassumption
        |exact (IHcert2 _ ht)|exact IHcert3] end.
  - match goal with ht : typing _ _ (tUp _ _ _) (tSort _) |- _ =>
      eapply dn_normal_at_up; [exact (typing_wf_sort wfΣ ht)|eassumption|eassumption|eassumption|eassumption
        |exact (IHcert1 _ ht)|exact (IHcert2 normal)] end.
  - destruct (inversion_App_parts source) as [_ [_ [function _]]].
    destruct (inversion_tUpA_parts function) as (? & ? & ? & ? & ? & ? & ? & ? & _ & hf & _).
    eapply dn_upA_beta; [eassumption|exact (IHcert _ hf)].
  - destruct (inversion_tUpA_parts source) as (? & ? & ? & ? & ? & ? & ? & ? & _ & hf & _).
    apply dn_step_upA. exact (IHcert _ hf).
  - destruct (inversion_tUpA_parts source) as (? & ? & ? & ? & ? & ? & ? & ? & _ & hf & _).
    apply dn_whnf_upA. exact (IHcert _ hf).
Qed.

(** The type-computation contract follows by structural certificate induction. *)
Corollary certified_type_computation_at_index : CertifiedTypeComputationAtIndex Σ.
Proof. intros Γ A n s cert. exact (certified_deep_derivation_computation _ cert). Qed.

(** Argument lists against a telescope of relevant declarations. *)
Corollary certified_args_computation : CertifiedArgsComputation Σ.
Proof. intros Γ args Δ n cert rel. exact (certified_deep_derivation_computation _ cert rel). Qed.

Corollary certified_type_computation : CertifiedTypeComputation Σ.
Proof.
  exact (certified_type_computation_reindexing wfΣ hNorm hInj
    certified_type_computation_at_index).
Qed.
(** Lift coherence: two typed terms with equal erasures, in contexts with
    equal erasures related by a move, at chain related types, are convertible.
    Both terms are normalized at the left type in the left context and the
    erasure determinism of computational derivations compares the forms. *)
Theorem erasure_coherence {Γ Γ' t u A B} :
  erasure_move (Σ := Σ) Γ Γ' -> ea t = ea u ->
  Σ ;;; Γ |- t : A -> Σ ;;; Γ' |- u : B -> Chain Σ Γ A B ->
  convSpec0 typing Σ Γ  t u A.
Proof.
  intros em e tt tu ch.
  pose proof (normal_ctx_move_sym (typing_wf_local tt) em.1) as mvs.
  pose proof (type_chain_with_sortings (chain_sym ch)
    (chain_target_sortings_of wfΣ (chain_sym ch)) u
    (normal_ctx_move_typing wfΣ mvs tu)) as tuA.
  destruct (annotated_typing_boundary tt) as [s hA].
  destruct (@C.deep_type_normalization_in cf gc Σ hNorm Γ t A s tt hA) as [nA [n ct]].
  destruct (@C.deep_type_normalization_in cf gc Σ hNorm Γ u A s tuA hA) as [mA [m cu]].
  pose proof (certified_deep_derivation_computation (C.nj_normal Γ t n A nA s) ct) as dt.
  pose proof (certified_deep_derivation_computation (C.nj_normal Γ u m A mA s) cu) as du.
  cbn in dt, du.
  pose proof (erasure_normal_determinism wfΣ hNorm hInj hComparison _ dt) as P.
  cbn in P.
  pose proof (P Γ u m A mA s (normal_ctx_move_refl (typing_wf_local tt), eq_refl)
    e hA hA tt tuA (chain_nil Σ Γ A) (inl du)) as eqb.
  exact (deep_normal_comparison_sound wfΣ hNorm hInj Γ t u A n m nA mA s s ct cu eqb).
Qed.

End DeepComputation.
