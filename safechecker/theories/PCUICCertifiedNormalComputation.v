(* Distributed under the terms of the MIT license. *)
(** * Structural translation of certified deep normalization

    Assuming [CertifiedTypeComputation], the type bridge supplies additional
    inferred-type certificates. All other recursive calls follow existing
    certified premises. Auxiliary walks carry relevance and branch constraints
    from the enclosing well-typed source. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCases PCUICGlobalEnv PCUICAnnotatedSpine PCUICAnnotatedProjection
  PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICWfUniverses
  PCUICCumulativitySpec PCUICLiftSubst PCUICBranchInstantiation
  PCUICConversionBoundary
  PCUICContextSubst PCUICEquality.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound
  PCUICComputationalNormalSound PCUICComputationalNormalComparison
  PCUICNormalFormEquality
  PCUICComputationalNormalCertification.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComplete.
From MetaRocq.SafeChecker Require Import PCUICCertifiedHeadComputation
  PCUICNormalizationCertificateTypes PCUICNormalizationCompleteness.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import ComputationalSoundness ComputationalComparison ComputationalCertification.

Definition computational_decl_relevance (d : context_decl) : Prop :=
  isSortRel d.(decl_sort) d.(decl_name).(binder_relevance).

Lemma computational_lift_relevance {cf : checker_flags} {Σ Γ tm A s r} :
  lift_typing typing Σ Γ (Judge tm A (Some s) (Some r)) -> isSortRel s r.
Proof. intros [_ [s' [typed [equal relevant]]]]. cbn in equal. now subst. Qed.

Lemma computational_context_relevances {cf : checker_flags} {Σ Γ Δ} :
  wf_local Σ (Γ ,,, Δ) -> All computational_decl_relevance Δ.
Proof.
  induction Δ as [|[na [b|] A s] Δ IH]; intro local; constructor.
  all: destruct (All_local_env_tip local) as [tail head].
  all: first [exact (computational_lift_relevance head)|exact (IH tail)].
Qed.

Lemma computational_subst_telescope_relevances ss k Δ :
  All computational_decl_relevance Δ ->
  All computational_decl_relevance (subst_telescope ss k Δ).
Proof.
  intro relevant. unfold subst_telescope, mapi.
  apply All_mapi. eapply All_Alli; [exact relevant|].
  intros i [na [b|] A s] compatible; exact compatible.
Qed.

Section DeepComputation.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ) (hApp : Property2App Σ)
  (type_bridge : CertifiedTypeComputation Σ).

Definition computational_branch_inputs Γ ci md id p k ctors brs : Type :=
  All2i (fun i cd br =>
    eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) ×
    let cbty := case_branch_type ci.(ci_ind) md id p br (case_predicate_term ci md id p) i cd in
    wf_local Σ (Γ ,,, cbty.1) × typing Σ (Γ ,,, cbty.1) br.(bbody) cbty.2 ×
    typing Σ (Γ ,,, cbty.1) cbty.2 (tSort p.(psort))) k ctors brs.

Lemma certified_type_whnf_head Γ A n s (cert : C.deep_type_whnf Σ Γ A n s) : C.whnf Σ Γ A.
Proof.
  unfold C.deep_type_whnf in cert. depelim cert; try solve [constructor].
  apply C.dn_whnf_ne. exact cert1.
Qed.

Definition certified_type_whnf_as_type Γ A n s (cert : C.deep_type_whnf Σ Γ A n s) :
  C.deep_type Σ Γ A n s :=
  C.dn_type_red Σ Γ A A n s
    (C.dn_red_type Σ Γ A A s (C.normal_derivation_type_sorting Σ _ cert)
      (C.dn_red_refl Σ Γ A) (certified_type_whnf_head _ _ _ _ cert)
      (cumul_Refl typing Σ Γ Conv A (tSort s) (C.normal_derivation_type_sorting Σ _ cert))) cert.

Lemma computational_mfix_relevances Γ ds :
  All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ->
  All (fun d => isSortRel d.(dsort) d.(dname).(binder_relevance)) ds.
Proof.
  intro typed. eapply All_impl; [exact typed|].
  intros d valid. exact (computational_lift_relevance valid).
Qed.

Definition computational_type_cache Γ A s (typed : typing Σ Γ A (tSort s)) :
  {n : normal_form & deep_type Σ Γ A n s}.
Proof.
  destruct (certified_type_normalization wfΣ hNorm Γ A s typed) as [n cert].
  exists n. exact (type_bridge _ _ _ _ _ cert typed).
Defined.

Definition certified_deep_computation (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_type Γ A n s => deep_type Σ Γ A n s
  | C.nj_type_whnf Γ A n s => deep_type_whnf Σ Γ A n s
  | C.nj_normal Γ t n A nA s => deep_normal Σ Γ t n A nA s
  | C.nj_normal_whnf Γ t n A nA s => whnf Σ Γ t -> deep_normal_whnf Σ Γ t n A nA s
  | C.nj_neutral Γ t n A s => deep_neutral Σ Γ t n A s
  | C.nj_spine Γ h T args n T' => typing Σ Γ h T -> deep_spine Σ Γ h T args n T'
  | C.nj_args Γ args Δ n => All computational_decl_relevance Δ -> deep_args Σ Γ args Δ n
  | C.nj_context Γ Δ n => All computational_decl_relevance Δ -> deep_context Σ Γ Δ n
  | C.nj_branches Γ ci md id p k ctors brs n =>
      computational_branch_inputs Γ ci md id p k ctors brs ->
      deep_branches Σ Γ ci md id p k ctors brs n
  | C.nj_mfix Γ Ξ ds n =>
      All (fun d => isSortRel d.(dsort) d.(dname).(binder_relevance)) ds -> deep_mfix Σ Γ Ξ ds n
  | _ => unit
  end.

Lemma computational_case_constraints Γ ci p ps md id indices predctx :
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id indices predctx ->
  normal_case_constraints Σ ci p ps md id.
Proof. intro side. destruct side. constructor; assumption. Qed.

Lemma certified_deep_derivation_computation j (cert : C.certified_derivation Σ j) :
  certified_deep_computation j.
Proof.
  induction cert; cbn [certified_deep_computation] in *; try exact tt.
  all: try (intro normal).
  - eapply dn_type_red.
    + exact (certified_red_type_computation wfΣ hNorm hInj type_bridge _ _ _ _ cert1).
    + exact IHcert2.
  - eapply dn_type_sort; [exact (typing_sort_wf wfΣ t)|exact (typing_wf_sort wfΣ t)|exact e].
  - eapply dn_type_prod; [exact (typing_wf_sort wfΣ t)| |exact e|exact IHcert1|exact IHcert2].
    exact (computational_lift_relevance (prod_binder_judgement t)).
  - eapply dn_type_ind; [exact d|exact (annotated_ind_instance d t)|exact (typing_wf_sort wfΣ t)|exact e|].
    apply IHcert. apply All_rev.
    exact (computational_context_relevances (conv_boundary_ind_telescope (typing_wf_local t) d (annotated_ind_instance d t)).1).
  - eapply dn_type_neutral; [exact (typing_wf_sort wfΣ t)|exact e0| |exact IHcert2|exact e].
    exact (certified_whne_computation wfΣ hNorm hInj type_bridge _ _ _ cert1 t).
  - eapply dn_normal_red.
    + exact (certified_red_type_computation wfΣ hNorm hInj type_bridge _ _ _ _ cert1).
    + exact (certified_red_term_computation wfΣ hNorm hInj type_bridge _ _ _ _ _ cert2).
    + apply IHcert3. depelim cert2.
      exact (certified_whnf_computation wfΣ hNorm hInj type_bridge _ _ _ cert2_2
        (computation_red_sound wfΣ hInj
          (certified_whred_computation wfΣ hNorm hInj type_bridge _ _ _ _ cert2_1 t2) t2).1).
    + exact e.
  - apply dn_normal_proof. exact IHcert.
  - eapply dn_normal_sort; [exact (typing_sort_wf wfΣ t)|exact IHcert|exact e].
  - eapply dn_normal_prod; [ |exact IHcert1|exact e|exact IHcert2|exact IHcert3].
    exact (computational_lift_relevance (prod_binder_judgement t)).
  - eapply dn_normal_fun; [exact normal|exact (typing_wf_sort wfΣ t0)| |exact e|exact IHcert1|exact IHcert2|exact IHcert3].
    exact (computational_lift_relevance (prod_binder_judgement t0)).
  - eapply dn_normal_ind; [exact d|exact (annotated_ind_instance d t)|exact IHcert1|exact e|].
    apply IHcert2. apply All_rev.
    exact (computational_context_relevances (conv_boundary_ind_telescope (typing_wf_local t) d (annotated_ind_instance d t)).1).
  - eapply dn_normal_construct; try eassumption.
    + exact (constructor_instance_consistent d t).
    + apply IHcert2. apply All_rev.
      exact (computational_context_relevances (conv_boundary_cstr_telescope (typing_wf_local t) d (constructor_instance_consistent d t))).
  - eapply dn_normal_record; try eassumption.
    apply IHcert2. apply All_rev.
    exact (computational_context_relevances (conv_boundary_cstr_telescope (typing_wf_local t0) d (annotated_scrutinee_instance (proj1 d) t0))).
  - eapply dn_normal_cofix; try eassumption.
    + apply IHcert2. eapply computational_mfix_relevances; eassumption.
    + apply IHcert3. eapply type_CoFix; try eassumption. exact (typing_wf_local t).
  - eapply dn_normal_neutral; eassumption.
  - destruct (computational_type_cache _ _ _ t) as [nA cache].
    eapply dn_neutral_rel; [exact e|exact e0| |exact cache].
    exact (certified_whne_computation wfΣ hNorm hInj type_bridge _ _ _ cert
      (type_Rel Σ Γ i decl (typing_wf_local t) e)).
  - destruct (computational_type_cache _ _ _ t0) as [nA cache].
    eapply dn_neutral_const; [exact d| | |exact cache].
    + destruct (inversion_Const_parts t) as [decl0 [d0 instance]].
      pose proof d as hd. pose proof d0 as hd'.
      unshelve eapply declared_constant_to_gen in hd; tea.
      unshelve eapply declared_constant_to_gen in hd'; tea.
      pose proof (declared_constant_inj _ _ hd hd') as same. subst decl0. exact instance.
    + exact (certified_whne_computation wfΣ hNorm hInj type_bridge _ _ _ cert t).
  - destruct (certified_inferred_product_cache wfΣ hNorm hInj hApp
      Γ f Tf na sA sB A B nA nB cert3 cert4
      (C.normal_derivation_typing Σ _ cert2) t) as [nTf [cache agrees]].
    eapply dn_neutral_app; try eassumption.
    + exact (certified_whne_computation wfΣ hNorm hInj type_bridge _ _ _ cert1
        (C.normal_derivation_typing Σ _ (C.dn_neutral_app Σ Γ na sA sB A B f a S nf nA nB narg Tf cert1 e l t cert2 cert3 cert4 cert5 y e0))).
    + exact (computational_lift_relevance l).
    + exact (typing_wf_sort wfΣ (certified_neutral_type_sorting wfΣ _ _ _ _ _ cert2)).
    + exact (type_bridge _ _ _ _ _ cache (certified_neutral_type_sorting wfΣ _ _ _ _ _ cert2)).
  - destruct (certified_type_normalization wfΣ hNorm Γ Tc src
      (certified_neutral_type_sorting wfΣ _ _ _ _ _ cert4)) as [nTc cache].
    pose proof (certified_type_chain_agreement wfΣ hNorm hInj hApp Γ _ _
      (typing_unique wfΣ Γ c _ _ t (C.normal_derivation_typing Σ _ cert4)) _ _ _ _ cert2 cache) as agrees.
    assert (typedProjection : typing Σ Γ (tProj p u params s c)
      (subst0 (c :: List.rev params) pdecl.(proj_type)@[u])).
    { eapply type_Proj; [exact d|exact c0|exact t|exact e|
      exact (C.normal_derivation_typing Σ _ cert3)|exact (C.deep_type_has_type Σ _ _ _ _ cert5)|exact c1]. }
    eapply dn_neutral_proj; try eassumption.
    + exact (certified_whne_computation wfΣ hNorm hInj type_bridge _ _ _ cert1 typedProjection).
    + apply IHcert3. apply All_rev.
      pose proof (conv_boundary_cstr_telescope (typing_wf_local t) (declared_projection_constructor' d) c0) as local.
      unfold cstr_telescope in local. rw app_context_assoc in local.
      exact (computational_context_relevances (All_local_env_app_inv local).1).
    + exact (type_bridge _ _ _ _ _ cache (certified_neutral_type_sorting wfΣ _ _ _ _ _ cert4)).
  - assert (constraints : normal_case_constraints Σ ci p ps mdecl idecl).
    { eapply computational_case_constraints; eassumption. }
    pose proof (ncc_sort _ _ _ _ _ _ constraints) as sortEqual. subst ps.
    eapply dn_neutral_case; try eassumption.
    + exact (certified_whne_computation wfΣ hNorm hInj type_bridge _ _ _ cert1 t).
    + apply IHcert2. apply All_rev.
      pose proof (C.normal_derivation_type_sorting Σ _ cert6) as typedInd.
      exact (computational_context_relevances (conv_boundary_ind_telescope
        (typing_wf_local t) d (annotated_ind_instance d typedInd)).1).
    + apply IHcert3.
      exact (computational_context_relevances (typing_wf_local (C.deep_type_has_type Σ _ _ _ _ cert4))).
    + apply IHcert5.
      destruct c1 as [_ inputs]. exact inputs.
  - set (data := computational_case_data wfΣ _ _ _ _ _ d).
    pose proof (certification_case_data_typing_from_source wfΣ data d.(C.ic_case_typing)) as sorted.
    assert (constraints : normal_case_constraints Σ ci p ps d.(C.ic_mdecl) d.(C.ic_idecl)).
    { eapply computational_case_constraints; eassumption. }
    pose proof (ncc_sort _ _ _ _ _ _ constraints) as sortEqual. subst ps.
    eapply dn_neutral_case_irrel with (d := data); try eassumption.
    + exact (type_bridge _ _ _ _ _ cert1 sorted.2.2.2.2.1).
    + exact (type_bridge _ _ _ _ _ cert2 sorted.2.2.2.2.2).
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
  - assert (constraints : normal_case_constraints Σ ci p ps mdecl idecl).
    { eapply computational_case_constraints; eassumption. }
    eapply dn_neutral_case_empty; try eassumption.
    + apply IHcert1. apply All_rev.
      exact (computational_context_relevances (conv_boundary_ind_telescope
        (typing_wf_local t) d (annotated_scrutinee_instance d t0)).1).
    + apply IHcert2.
      exact (computational_context_relevances (typing_wf_local (C.deep_type_has_type Σ _ _ _ _ cert3))).
  - destruct (computational_type_cache _ _ _ t0) as [nA cache].
    eapply dn_neutral_fix; try eassumption.
    + exact (certified_whne_computation wfΣ hNorm hInj type_bridge _ _ _ cert1 t).
    + apply IHcert2. eapply computational_mfix_relevances; eassumption.
    + apply IHcert3. eapply type_Fix; try eassumption. exact (typing_wf_local t).
  - eapply dn_neutral_red; [exact IHcert1|].
    exact (certified_red_type_computation wfΣ hNorm hInj type_bridge _ _ _ _ cert2).
  - apply dn_spine_nil.
  - destruct (certified_inferred_product_cache wfΣ hNorm hInj hApp
      Γ h T a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod)
      nA nB cert1 cert2 t t0) as [nT [cache agrees]].
    destruct (annotated_typing_boundary t0) as [r sortedProduct].
    eapply dn_spine_cons; try eassumption.
    + apply normal_sort_eqb_refl.
    + exact (type_bridge _ _ _ _ _ cache (C.deep_type_has_type Σ _ _ _ _ cache)).
    + exact (computational_lift_relevance (prod_binder_judgement sortedProduct)).
    + apply IHcert4. eapply type_App.
      * exact (prod_binder_judgement sortedProduct).
      * exact (C.deep_type_has_type Σ _ _ _ _ cert2).
      * exact t0.
      * exact (C.deep_normal_soundness Σ _ _ _ _ _ _ cert3).
  - apply dn_args_nil.
  - depelim normal. eapply dn_args_ass; try eassumption.
    apply IHcert3. exact (computational_subst_telescope_relevances _ _ _ normal).
  - depelim normal. eapply dn_args_def; try eassumption.
    apply IHcert. exact (computational_subst_telescope_relevances _ _ _ normal).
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
Qed.

Corollary certified_normal_computation Γ t n A nA s
    (cert : C.deep_normal Σ Γ t n A nA s) : deep_normal Σ Γ t n A nA s.
Proof. exact (certified_deep_derivation_computation _ cert). Qed.

Corollary certified_normal_whnf_computation Γ t n A nA s
    (cert : C.deep_normal_whnf Σ Γ t n A nA s) :
  whnf Σ Γ t -> deep_normal_whnf Σ Γ t n A nA s.
Proof. exact (certified_deep_derivation_computation _ cert). Qed.
End DeepComputation.
