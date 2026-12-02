From MetaRocq.UntypedSafeChecker Require Import UntypedOpaqueTests.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph UntypedRecursiveTests.
(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC Require PCUICPrimitiveFree PCUICAst PCUICTyping PCUICWfUniverses PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes UnivConstraintType.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.Utils Require PartialFixpoint.
From MetaRocq.SafeChecker Require TemplateConversionPartial TemplateConversion TemplateConversionTwoContexts TemplateConversionTestFixtures TemplateConversionOrigins TemplateDirectCheck TemplateDirectCheckEliminations TemplateConversionBackend TemplateDirectConversionModel.
From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.
From MetaRocq.PCUIC Require PCUICEnvUniverses.
From MetaRocq.SafeChecker Require TemplateConversionSplitValues TemplateDirectCheckApplication.
From Partial Require Util Partial PFix.
From Stdlib Require ssreflect ssrbool.

(** * TemplateDirectCheckTests *)
(** Executions use the public total interface, including rejection on
    untyped terms. Context well-formedness is supplied by the caller. *)
Import PCUICPrimitiveFree.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
Import PCUICToTemplate.
Import PartialFixpoint TemplateConversionPartial TemplateConversion TemplateConversionTwoContexts TemplateConversionTestFixtures TemplateConversionOrigins TemplateDirectCheck TemplateDirectCheckEliminations.
Import TemplateConversionBackend TemplateDirectConversionModel.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import PCUICPositivityDefault.
Import PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import TemplateConversionLazyDelta TemplateConversionLazyDeltaBackend.
From MetaRocq.SafeChecker Require Import TemplateConversionCumul.
From MetaRocq.Utils Require PartialFixpoint.
Local Open Scope type_scope.

Definition direct_test_name := mkBindAnn nAnon Relevant.
Definition direct_test_type := tSort Sort.type0.
Definition direct_test_identity_type :=
  tProd direct_test_name (Sort.super Sort.type0) Sort.type0 direct_test_type
    (tProd direct_test_name Sort.type0 Sort.type0 (tRel 0) (tRel 1)).
Definition direct_test_context : context :=
  [vass direct_test_name Sort.type0 (tRel 0);
   vass direct_test_name (Sort.super Sort.type0) direct_test_type;
   vass direct_test_name (Sort.super Sort.type0) direct_test_identity_type].
Definition direct_test_type_context : context :=
  [vass direct_test_name (Sort.super Sort.type0) direct_test_type].

Section Executions.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hfree : PrimitiveFree Σ)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ)
    (declarations : Ast.Env.global_declarations)
    (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
    (constraints_empty : UnivConstraintSet.empty = Σ)
    (valid_sort : sort -> bool)
    (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s)
    (wf_context : wf_local Σ direct_test_context)
    (wf_type_context : wf_local Σ direct_test_type_context).

Definition direct_test_certificate Γ (wfΓ : wf_local Σ Γ) :
  direct_checking_certificate declarations (global_ext_levels Σ) UnivConstraintSet.empty MetaRocq.Common.Environment.Retroknowledge.empty valid_sort (trans_local Γ).
Proof.
  econstructor; try exact gcc; [exact (sq wfΣ)|exact (sq hInj)|exact (sq hHeads)|exact (sq (retroknowledge_wellformed_of_free _))|exact (sq hNorm)|exact (sq hComparison)|
    exact (sq translated)|reflexivity|exact constraints_empty|exact (eq_sym hfree)|exact valid_sort_spec|].
  apply sq. exists Γ. split; [exact wfΓ|reflexivity].
Qed.

Definition direct_test_run raw Γ (wfΓ : wf_local Σ Γ) :=
  infer_template_direct declarations (global_ext_levels Σ) UnivConstraintSet.empty MetaRocq.Common.Environment.Retroknowledge.empty valid_sort raw (trans_local Γ)
    (direct_test_certificate Γ wfΓ).

(** Finite call graphs certify these small calls to the partial checker. *)
Ltac direct_test_exec :=
  cbv beta iota zeta delta [Ast.isApp map eqb relevance_of_sort direct_test_name binder_relevance
    TemplateSyntaxSharing.shared_lift TemplateSyntaxSharing.shared_subst TemplateSyntaxSharing.shared_subst1
    TemplateSyntaxSharing.shared_instance TemplateSyntaxSharing.syntax_instance_term TemplateSyntaxSharing.syntax_equal
    template_direct_infer template_direct_infer_casts template_direct_infer_terms direct_cast_view direct_spine direct_product
    direct_lambda direct_let direct_apply direct_application direct_cast direct_sort direct_check direct_head
    direct_check_with direct_redex_head direct_product_view template_cumul_conv direct_cumul_run];
  try match goal with H : valid_sort _ = true |- _ => rw H end;
  first [test_opaque_delta_step | test_recursive_delta_step direct_test_exec | test_lazy_delta_step direct_test_exec |
  lazymatch goal with
  | |- context [direct_constructor_result ?ind ?inst ?md ?cd ?Δ ?args] =>
      let result := eval vm_compute in (direct_constructor_result ind inst md cd Δ args) in
      progress change (direct_constructor_result ind inst md cd Δ args) with result; direct_test_exec
  | |- p_ret _ ↦ _ => apply hasdef_ret
  | |- template_backend_run _ _ _ ↦ _ =>
      apply template_backend_graph_value;
      solve_partial_graph
  | |- template_split_run _ _ _ ↦ _ =>
      apply template_split_graph_value;
      solve_partial_graph
  | |- direct_bind _ _ ↦ _ =>
      first [eapply direct_bind_some; [direct_test_exec|direct_test_exec]
            |apply direct_bind_none; direct_test_exec]
  | |- p_bind _ _ ↦ _ => eapply hasdef_bind; [direct_test_exec|direct_test_exec]
  | |- infer_template_backend_conversion _ _ _ _ _ ↦ _ =>
      unfold infer_template_backend_conversion; cbn [template_backend_prefer_split template_backend_completed template_backend_driver template_reference_backend template_completed_backend TemplateStaged.staged_split_backend]; direct_test_exec
  | |- infer_template_backend_argument_conversion _ _ _ _ _ ↦ _ =>
      unfold infer_template_backend_argument_conversion; direct_test_exec
  | |- infer_template_backend_conversion_frontend _ _ _ _ _ ↦ _ =>
      unfold infer_template_backend_conversion_frontend; direct_test_exec
  | |- infer_template_backend_conversion_reference _ _ _ _ _ ↦ _ =>
      unfold infer_template_backend_conversion_reference, infer_template_conversion_with; direct_test_exec
  | |- infer_template_conversion_split _ _ _ _ _ ↦ _ =>
      unfold infer_template_conversion_split, infer_template_conversion_with; direct_test_exec
  | |- direct_backend_cumul _ _ _ _ _ ↦ _ =>
      unfold direct_backend_cumul, template_cumul_policy_with;
      first [apply hasdef_ret
      | refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
        unfold graph; apply orec_returns_graph; direct_test_exec]
  | |- template_backend_cumul _ _ _ _ _ ↦ _ =>
      unfold template_backend_cumul, template_cumul_with; refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
      unfold graph; apply orec_returns_graph; direct_test_exec
  | |- orec_returns _ (o_ret _) _ => apply returns_ret
  | |- orec_returns _ (orec_bind (o_lift _) _) _ =>
      eapply orec_returns_bind; [refine (test_o_lift_returns _ _ _ _); direct_test_exec|cbv beta iota; direct_test_exec]
  | |- orec_returns _ (o_rec _ _) _ =>
      eapply returns_call; [unfold graph; apply orec_returns_graph; direct_test_exec|cbv beta iota; direct_test_exec]
  | |- orec_returns _ _ _ =>
      first
        [ progress cbn [template_cumul_policy_step template_cumul_step template_cumul_heads cumul_accept cumul_prod_plan]
        | match goal with
          | |- context [if ?b then _ else _] =>
              let reduced := eval compute in b in change b with reduced; cbv beta iota
          | |- context [match template_sort_compare ?u ?x ?y with _ => _ end] =>
              let reduced := eval compute in (template_sort_compare u x y) in
              change (template_sort_compare u x y) with reduced; cbv beta iota
          | |- context [match template_sort_leq ?u ?x ?y with _ => _ end] =>
              let reduced := eval compute in (template_sort_leq u x y) in
              change (template_sort_leq u x y) with reduced; cbv beta iota
          end ]; direct_test_exec
  | |- template_join_with _ _ _ _ ↦ _ =>
      unfold template_join_with; refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
      unfold graph; apply orec_returns_graph; cbn [template_join_step];
      repeat (eapply orec_returns_bind; [refine (test_o_lift_returns _ _ _ _); direct_test_exec|]; cbv beta iota);
      cbn; constructor
  | |- (if ?b then _ else _) ↦ _ =>
      let reduced := eval compute in b in change b with reduced; direct_test_exec
  | |- context [TemplateDirectCheck.T.lift ?n ?k ?t] =>
      let r := eval compute in (TemplateDirectCheck.T.lift n k t) in
      change (TemplateDirectCheck.T.lift n k t) with r; cbv beta iota; direct_test_exec
  | |- context [TemplateDirectCheck.T.subst ?n ?k ?t] =>
      let r := eval compute in (TemplateDirectCheck.T.subst n k t) in
      change (TemplateDirectCheck.T.subst n k t) with r; cbv beta iota; direct_test_exec
  | |- match ?x with Some _ => _ | None => _ end ↦ _ =>
      let reduced := eval compute in x in change x with reduced; cbv beta iota; direct_test_exec
  | |- ?G => fail 1 "Unsupported execution goal:" G
  end].

Example direct_accepts_dependent_spine :
  direct_test_run (Ast.tApp (Ast.tRel 2) [Ast.tRel 1; Ast.tRel 0])
    direct_test_context wf_context = Some (Ast.tRel 1).
Proof. lazy. reflexivity. Qed.

Example direct_rejects_wrong_argument_type :
  direct_test_run (Ast.tApp (Ast.tRel 2) [Ast.tRel 0])
    direct_test_context wf_context = None.
Proof. lazy. reflexivity. Qed.

Example direct_rejects_nonfunction :
  direct_test_run (Ast.tApp (Ast.tRel 0) [Ast.tRel 0])
    direct_test_context wf_context = None.
Proof. lazy. reflexivity. Qed.

Ltac direct_test_sort :=
  unfold direct_sort; eapply direct_bind_some; [apply hasdef_ret|];
  eapply direct_bind_some;
    [unfold direct_head; apply template_split_graph_value; apply template_split_whnf_sort
    |apply hasdef_ret].

Example direct_accepts_product :
  direct_test_run (Ast.tProd direct_test_name (Ast.tRel 0) (Ast.tRel 1))
    direct_test_type_context wf_type_context =
    Some (Ast.tSort (Sort.sort_of_product Sort.type0 Sort.type0)).
Proof.
  unfold direct_test_run. apply (proj1 (hasdef_equiv _ _ _)).
  cbn [template_direct_infer]. unfold direct_product.
  eapply direct_bind_some; [direct_test_sort|].
  eapply direct_bind_some; [direct_test_sort|apply hasdef_ret].
Qed.

Example direct_rejects_unsorted_domain :
  direct_test_run (Ast.tProd direct_test_name (Ast.tRel 0) (Ast.tRel 1))
    direct_test_context wf_context = None.
Proof. lazy. reflexivity. Qed.

Example direct_rejects_wrong_relevance :
  direct_test_run (Ast.tProd (mkBindAnn nAnon Irrelevant) (Ast.tRel 0) (Ast.tRel 1))
    direct_test_type_context wf_type_context = None.
Proof.
  unfold direct_test_run. apply (proj1 (hasdef_equiv _ _ _)).
  cbn [template_direct_infer]. unfold direct_product.
  eapply direct_bind_some; [direct_test_sort|apply hasdef_ret].
Qed.

Example direct_rejects_unbound_variable :
  direct_test_run (Ast.tRel 3) direct_test_context wf_context = None.
Proof. lazy. reflexivity. Qed.

Example direct_rejects_empty_application :
  direct_test_run (Ast.tApp (Ast.tRel 2) []) direct_test_context wf_context = None.
Proof. lazy. reflexivity. Qed.

Example direct_rejects_nested_application :
  direct_test_run (Ast.tApp (Ast.tApp (Ast.tRel 2) [Ast.tRel 1]) [Ast.tRel 0])
    direct_test_context wf_context = None.
Proof. lazy. reflexivity. Qed.
Example direct_accepts_lambda :
  direct_test_run (Ast.tLambda direct_test_name (Ast.tRel 0) (Ast.tRel 0))
    direct_test_type_context wf_type_context =
    Some (Ast.tProd direct_test_name (Ast.tRel 0) (Ast.tRel 1)).
Proof.
  unfold direct_test_run. apply (proj1 (hasdef_equiv _ _ _)).
  cbn [template_direct_infer]. unfold direct_lambda.
  eapply direct_bind_some; [direct_test_sort|].
  eapply direct_bind_some; apply hasdef_ret.
Qed.

Example direct_accepts_lambda_application :
  direct_test_run
    (Ast.tApp (Ast.tLambda direct_test_name (Ast.tRel 1) (Ast.tRel 0)) [Ast.tRel 0])
    direct_test_context wf_context = Some (Ast.tRel 1).
Proof.
  unfold direct_test_run.
  apply (proj1 (hasdef_equiv _ _ _)). direct_test_exec.
Qed.

Example direct_rejects_lambda_unsorted_domain :
  direct_test_run (Ast.tLambda direct_test_name (Ast.tRel 0) (Ast.tRel 0))
    direct_test_context wf_context = None.
Proof.
  unfold direct_test_run.
  apply (proj1 (hasdef_equiv _ _ _)). direct_test_exec.
Qed.

Example direct_rejects_lambda_wrong_relevance :
  direct_test_run (Ast.tLambda (mkBindAnn nAnon Irrelevant) (Ast.tRel 0) (Ast.tRel 0))
    direct_test_type_context wf_type_context = None.
Proof.
  unfold direct_test_run. apply (proj1 (hasdef_equiv _ _ _)).
  cbn [template_direct_infer]. unfold direct_lambda.
  eapply direct_bind_some; [direct_test_sort|apply hasdef_ret].
Qed.

Example direct_rejects_lambda_unbound_body :
  direct_test_run (Ast.tLambda direct_test_name (Ast.tRel 0) (Ast.tRel 2))
    direct_test_type_context wf_type_context = None.
Proof.
  unfold direct_test_run. apply (proj1 (hasdef_equiv _ _ _)).
  cbn [template_direct_infer]. unfold direct_lambda.
  eapply direct_bind_some; [direct_test_sort|].
  apply direct_bind_none. apply hasdef_ret.
Qed.

Example direct_accepts_let :
  direct_test_run (Ast.tLetIn direct_test_name (Ast.tRel 0) (Ast.tRel 1) (Ast.tRel 0))
    direct_test_context wf_context = Some (Ast.tRel 1).
Proof.
  unfold direct_test_run.
  apply (proj1 (hasdef_equiv _ _ _)). direct_test_exec.
Qed.

Example direct_rejects_let_wrong_value :
  direct_test_run (Ast.tLetIn direct_test_name (Ast.tRel 1) (Ast.tRel 1) (Ast.tRel 0))
    direct_test_context wf_context = None.
Proof.
  unfold direct_test_run.
  apply (proj1 (hasdef_equiv _ _ _)). direct_test_exec.
Qed.

Example direct_rejects_let_unsorted_type :
  direct_test_run (Ast.tLetIn direct_test_name (Ast.tRel 0) (Ast.tRel 0) (Ast.tRel 0))
    direct_test_context wf_context = None.
Proof.
  unfold direct_test_run.
  apply (proj1 (hasdef_equiv _ _ _)). direct_test_exec.
Qed.

Example direct_rejects_let_wrong_relevance :
  direct_test_run
    (Ast.tLetIn (mkBindAnn nAnon Irrelevant) (Ast.tRel 0) (Ast.tRel 1) (Ast.tRel 0))
    direct_test_context wf_context = None.
Proof.
  unfold direct_test_run. apply (proj1 (hasdef_equiv _ _ _)).
  cbn [template_direct_infer]. unfold direct_let.
  eapply direct_bind_some; [direct_test_sort|apply hasdef_ret].
Qed.

Example direct_accepts_dependent_let_type :
  direct_test_run
    (Ast.tLetIn direct_test_name (Ast.tRel 1) (Ast.tSort Sort.type0)
      (Ast.tLambda direct_test_name (Ast.tRel 0) (Ast.tRel 0)))
    direct_test_context wf_context =
    Some (Ast.tProd direct_test_name (Ast.tRel 1) (Ast.tRel 2)).
Proof.
  assert (valid : valid_sort Sort.type0 = true).
  { apply (proj2 (valid_sort_spec _)). apply wf_sort_type0. }
  unfold direct_test_run. apply (proj1 (hasdef_equiv _ _ _)).
  cbn [template_direct_infer]. unfold direct_let. rw valid.
  eapply direct_bind_some; [direct_test_sort|].
  direct_test_exec.
Qed.

Definition direct_test_cast_run raw Γ (wfΓ : wf_local Σ Γ) :=
  infer_template_direct_with_casts declarations (global_ext_levels Σ) UnivConstraintSet.empty MetaRocq.Common.Environment.Retroknowledge.empty
    valid_sort raw (trans_local Γ) (direct_test_certificate Γ wfΓ).

Example direct_accepts_checked_cast :
  direct_test_cast_run (Ast.tCast (Ast.tRel 0) Cast (Ast.tRel 1))
    direct_test_context wf_context = Some (Ast.tRel 1).
Proof.
  unfold direct_test_run, direct_test_cast_run.
  apply (proj1 (hasdef_equiv _ _ _)). direct_test_exec.
Qed.

Example direct_accepts_checked_cast_chain :
  direct_test_cast_run (Ast.tCast (Ast.tCast (Ast.tRel 0) Cast (Ast.tRel 1)) Cast (Ast.tRel 1))
    direct_test_context wf_context = Some (Ast.tRel 1).
Proof.
  unfold direct_test_run, direct_test_cast_run.
  apply (proj1 (hasdef_equiv _ _ _)). direct_test_exec.
Qed.

Example direct_rejects_cast_wrong_type :
  direct_test_cast_run (Ast.tCast (Ast.tRel 1) Cast (Ast.tRel 1))
    direct_test_context wf_context = None.
Proof.
  unfold direct_test_run, direct_test_cast_run.
  apply (proj1 (hasdef_equiv _ _ _)). direct_test_exec.
Qed.

Example direct_rejects_cast_unsorted_type :
  direct_test_cast_run (Ast.tCast (Ast.tRel 0) Cast (Ast.tRel 0))
    direct_test_context wf_context = None.
Proof.
  unfold direct_test_run, direct_test_cast_run.
  apply (proj1 (hasdef_equiv _ _ _)). direct_test_exec.
Qed.

Example direct_rejects_invalid_inner_cast :
  direct_test_cast_run
    (Ast.tCast (Ast.tCast (Ast.tRel 1) Cast (Ast.tRel 1)) Cast (Ast.tSort Sort.type0))
    direct_test_context wf_context = None.
Proof.
  assert (valid : valid_sort Sort.type0 = true).
  { apply (proj2 (valid_sort_spec _)). apply wf_sort_type0. }
  unfold direct_test_cast_run. apply (proj1 (hasdef_equiv _ _ _)).
  cbn [template_direct_infer_casts template_direct_infer_terms template_direct_infer]. unfold direct_cast. rw valid.
  eapply direct_bind_some; [direct_test_sort|].
  direct_test_exec.
Qed.


(** Nested casts are checked before their views enter contexts or dependent types. *)
Example direct_cast_in_lambda_body :
  direct_test_cast_run
    (Ast.tLambda direct_test_name (Ast.tRel 1) (Ast.tCast (Ast.tRel 0) Cast (Ast.tRel 2)))
    direct_test_context wf_context = Some (Ast.tProd direct_test_name (Ast.tRel 1) (Ast.tRel 2)).
Proof.
  assert (valid : valid_sort Sort.type0 = true).
  { apply (proj2 (valid_sort_spec _)). apply wf_sort_type0. }
  unfold direct_test_cast_run. apply (proj1 (hasdef_equiv _ _ _)).
  cbn [template_direct_infer_casts template_direct_infer_terms template_direct_infer direct_cast_view].
  try rw valid. direct_test_exec.
Qed.

Example direct_cast_in_lambda_domain :
  direct_test_cast_run
    (Ast.tLambda direct_test_name (Ast.tCast (Ast.tRel 1) Cast (Ast.tSort Sort.type0)) (Ast.tRel 0))
    direct_test_context wf_context = Some (Ast.tProd direct_test_name (Ast.tRel 1) (Ast.tRel 2)).
Proof.
  assert (valid : valid_sort Sort.type0 = true).
  { apply (proj2 (valid_sort_spec _)). apply wf_sort_type0. }
  unfold direct_test_cast_run. apply (proj1 (hasdef_equiv _ _ _)).
  cbn [template_direct_infer_casts template_direct_infer_terms template_direct_infer direct_cast_view].
  try rw valid. direct_test_exec.
Qed.

Example direct_casts_in_product :
  direct_test_cast_run
    (Ast.tProd direct_test_name (Ast.tCast (Ast.tRel 1) Cast (Ast.tSort Sort.type0)) (Ast.tCast (Ast.tRel 2) Cast (Ast.tSort Sort.type0)))
    direct_test_context wf_context = Some (Ast.tSort (Sort.sort_of_product Sort.type0 Sort.type0)).
Proof.
  assert (valid : valid_sort Sort.type0 = true).
  { apply (proj2 (valid_sort_spec _)). apply wf_sort_type0. }
  unfold direct_test_cast_run. apply (proj1 (hasdef_equiv _ _ _)).
  cbn [template_direct_infer_casts template_direct_infer_terms template_direct_infer direct_cast_view].
  try rw valid. direct_test_exec.
Qed.

Example direct_casts_in_let :
  direct_test_cast_run
    (Ast.tLetIn direct_test_name (Ast.tCast (Ast.tRel 0) Cast (Ast.tRel 1)) (Ast.tRel 1) (Ast.tCast (Ast.tRel 0) Cast (Ast.tRel 2)))
    direct_test_context wf_context = Some (Ast.tRel 1).
Proof.
  assert (valid : valid_sort Sort.type0 = true).
  { apply (proj2 (valid_sort_spec _)). apply wf_sort_type0. }
  unfold direct_test_cast_run. apply (proj1 (hasdef_equiv _ _ _)).
  cbn [template_direct_infer_casts template_direct_infer_terms template_direct_infer direct_cast_view].
  try rw valid. direct_test_exec.
Qed.

Example direct_cast_in_dependent_let_value :
  direct_test_cast_run
    (Ast.tLetIn direct_test_name (Ast.tCast (Ast.tRel 1) Cast (Ast.tSort Sort.type0)) (Ast.tSort Sort.type0) (Ast.tLambda direct_test_name (Ast.tRel 0) (Ast.tRel 0)))
    direct_test_context wf_context = Some (Ast.tProd direct_test_name (Ast.tRel 1) (Ast.tRel 2)).
Proof.
  assert (valid : valid_sort Sort.type0 = true).
  { apply (proj2 (valid_sort_spec _)). apply wf_sort_type0. }
  unfold direct_test_cast_run. apply (proj1 (hasdef_equiv _ _ _)).
  cbn [template_direct_infer_casts template_direct_infer_terms template_direct_infer direct_cast_view].
  try rw valid. direct_test_exec.
Qed.

Example direct_casts_in_dependent_arguments :
  direct_test_cast_run
    (Ast.tApp (Ast.tRel 2) [Ast.tCast (Ast.tRel 1) Cast (Ast.tSort Sort.type0); Ast.tCast (Ast.tRel 0) Cast (Ast.tRel 1)])
    direct_test_context wf_context = Some (Ast.tRel 1).
Proof.
  assert (valid : valid_sort Sort.type0 = true).
  { apply (proj2 (valid_sort_spec _)). apply wf_sort_type0. }
  unfold direct_test_cast_run. apply (proj1 (hasdef_equiv _ _ _)).
  cbn [template_direct_infer_casts template_direct_infer_terms template_direct_infer direct_cast_view].
  try rw valid. direct_test_exec.
Qed.

Example direct_cast_around_function_application :
  direct_test_cast_run
    (Ast.tApp (Ast.tCast (Ast.tApp (Ast.tRel 2) [Ast.tRel 1]) Cast (Ast.tProd direct_test_name (Ast.tRel 1) (Ast.tRel 2))) [Ast.tRel 0])
    direct_test_context wf_context = Some (Ast.tRel 1).
Proof.
  assert (valid : valid_sort Sort.type0 = true).
  { apply (proj2 (valid_sort_spec _)). apply wf_sort_type0. }
  unfold direct_test_cast_run. apply (proj1 (hasdef_equiv _ _ _)).
  cbn [template_direct_infer_casts template_direct_infer_terms template_direct_infer direct_cast_view].
  try rw valid. direct_test_exec.
Qed.

Example direct_cast_inside_cast_target :
  direct_test_cast_run
    (Ast.tCast (Ast.tRel 0) Cast (Ast.tCast (Ast.tRel 1) Cast (Ast.tSort Sort.type0)))
    direct_test_context wf_context = Some (Ast.tRel 1).
Proof.
  assert (valid : valid_sort Sort.type0 = true).
  { apply (proj2 (valid_sort_spec _)). apply wf_sort_type0. }
  unfold direct_test_cast_run. apply (proj1 (hasdef_equiv _ _ _)).
  cbn [template_direct_infer_casts template_direct_infer_terms template_direct_infer direct_cast_view].
  try rw valid. direct_test_exec.
Qed.

Example direct_rejects_invalid_cast_in_lambda_body :
  direct_test_cast_run
    (Ast.tLambda direct_test_name (Ast.tRel 1) (Ast.tCast (Ast.tRel 2) Cast (Ast.tRel 2)))
    direct_test_context wf_context = None.
Proof.
  assert (valid : valid_sort Sort.type0 = true).
  { apply (proj2 (valid_sort_spec _)). apply wf_sort_type0. }
  unfold direct_test_cast_run. apply (proj1 (hasdef_equiv _ _ _)).
  cbn [template_direct_infer_casts template_direct_infer_terms template_direct_infer direct_cast_view].
  try rw valid. direct_test_exec.
Qed.

Example direct_rejects_invalid_cast_in_domain :
  direct_test_cast_run
    (Ast.tLambda direct_test_name (Ast.tCast (Ast.tRel 1) Cast (Ast.tRel 1)) (Ast.tRel 0))
    direct_test_context wf_context = None.
Proof.
  assert (valid : valid_sort Sort.type0 = true).
  { apply (proj2 (valid_sort_spec _)). apply wf_sort_type0. }
  unfold direct_test_cast_run. apply (proj1 (hasdef_equiv _ _ _)).
  cbn [template_direct_infer_casts template_direct_infer_terms template_direct_infer direct_cast_view].
  try rw valid. direct_test_exec.
Qed.

Example direct_rejects_invalid_cast_in_argument :
  direct_test_cast_run
    (Ast.tApp (Ast.tRel 2) [Ast.tCast (Ast.tRel 1) Cast (Ast.tRel 1); Ast.tRel 0])
    direct_test_context wf_context = None.
Proof.
  assert (valid : valid_sort Sort.type0 = true).
  { apply (proj2 (valid_sort_spec _)). apply wf_sort_type0. }
  unfold direct_test_cast_run. apply (proj1 (hasdef_equiv _ _ _)).
  cbn [template_direct_infer_casts template_direct_infer_terms template_direct_infer direct_cast_view].
  try rw valid. direct_test_exec.
Qed.

Example direct_rejects_invalid_cast_in_let_value :
  direct_test_cast_run
    (Ast.tLetIn direct_test_name (Ast.tCast (Ast.tRel 0) Cast (Ast.tSort Sort.type0)) (Ast.tRel 1) (Ast.tRel 0))
    direct_test_context wf_context = None.
Proof.
  assert (valid : valid_sort Sort.type0 = true).
  { apply (proj2 (valid_sort_spec _)). apply wf_sort_type0. }
  unfold direct_test_cast_run. apply (proj1 (hasdef_equiv _ _ _)).
  cbn [template_direct_infer_casts template_direct_infer_terms template_direct_infer direct_cast_view].
  try rw valid. direct_test_exec.
Qed.

Example direct_rejects_invalid_cast_inside_target :
  direct_test_cast_run
    (Ast.tCast (Ast.tRel 0) Cast (Ast.tCast (Ast.tRel 1) Cast (Ast.tRel 1)))
    direct_test_context wf_context = None.
Proof.
  assert (valid : valid_sort Sort.type0 = true).
  { apply (proj2 (valid_sort_spec _)). apply wf_sort_type0. }
  unfold direct_test_cast_run. apply (proj1 (hasdef_equiv _ _ _)).
  cbn [template_direct_infer_casts template_direct_infer_terms template_direct_infer direct_cast_view].
  try rw valid. direct_test_exec.
Qed.

End Executions.

(** * TemplateDirectCheckUniverseTests *)
(** Instance decisions exercise the universe graph with concrete metadata.
    Constant execution also checks lookup, arity and universe substitution. *)
Import utils.
Import config BasicAst Universes UnivConstraintType.
Import TemplateSyntaxEquality TemplateConversion TemplateDirectCheck PCUICEnvUniverses.
Import Util Partial.
Import ssreflect ssrbool.
Local Open Scope string_scope.

Definition direct_universe_kn := (MPfile [], "DirectUniverseTest").
Definition direct_universe_u := Universe.make (Level.level "u", 0).
Definition direct_universe_v := Universe.make (Level.level "v", 0).
Definition direct_universe_var := Universe.make (Level.lvar 0, 0).
Definition direct_universe_levels :=
  LevelSet.add Level.lzero (LevelSet.singleton (Level.level "u")).
Definition direct_universe_poly required := Polymorphic_ctx ([nAnon], required).
Definition direct_universe_decl univs : Ast.Env.global_declarations :=
  [(direct_universe_kn, Ast.Env.ConstantDecl
    {| Ast.Env.cst_type := Ast.tSort (Sort.sType direct_universe_var);
       Ast.Env.cst_body := None; Ast.Env.cst_universes := univs;
       Ast.Env.cst_relevance := Relevant; Ast.Env.cst_quot := None ; Ast.Env.cst_height := 0; Ast.Env.cst_abbrev := false; Ast.Env.cst_opaque := false  |})].
Definition direct_universe_run univs inst :=
  direct_constant (direct_universe_decl univs)
    (direct_instanceb direct_universe_levels UnivConstraintSet.empty) direct_universe_kn inst.

Ltac direct_constant_compute :=
  unfold direct_universe_run, direct_constant;
  match goal with |- p_ret ?computed ↦ ?expected =>
    let same := fresh "same" in
    assert (same : computed = expected) by (apply eqb_eq; vm_compute; reflexivity);
    rw same; apply hasdef_ret
  end.

Example direct_constant_instantiates_universe :
  direct_universe_run (direct_universe_poly UnivConstraintSet.empty) [direct_universe_u] ↦
    Some (Ast.tSort (Sort.sType direct_universe_u)).
Proof. direct_constant_compute. Qed.

Example direct_constant_rejects_missing_instance :
  direct_universe_run (direct_universe_poly UnivConstraintSet.empty) [] ↦ None.
Proof. direct_constant_compute. Qed.

Example direct_constant_rejects_extra_instance :
  direct_universe_run Monomorphic_ctx [direct_universe_u] ↦ None.
Proof. direct_constant_compute. Qed.

Example direct_constant_rejects_undeclared_level :
  direct_universe_run (direct_universe_poly UnivConstraintSet.empty) [direct_universe_v] ↦ None.
Proof. direct_constant_compute. Qed.

Example direct_constant_rejects_missing_declaration :
  direct_constant [] (direct_instanceb direct_universe_levels UnivConstraintSet.empty)
    direct_universe_kn [] ↦ None.
Proof. direct_constant_compute. Qed.

Definition direct_universe_required :=
  UnivConstraintSet.singleton ((Universe.make LevelExpr.set), ConstraintType.Eq, direct_universe_var).
Definition direct_universe_equality :=
  UnivConstraintSet.singleton ((Universe.make LevelExpr.set), ConstraintType.Eq, direct_universe_u).

Example direct_instance_rejects_unentailed_constraint :
  direct_instanceb direct_universe_levels UnivConstraintSet.empty
    (direct_universe_poly direct_universe_required) [direct_universe_u] = false.
Proof. vm_compute. reflexivity. Qed.

Example direct_instance_accepts_entailed_constraint :
  direct_instanceb direct_universe_levels direct_universe_equality
    (direct_universe_poly direct_universe_required) [direct_universe_u] = true.
Proof. vm_compute. reflexivity. Qed.

Example direct_constant_rejects_unentailed_constraint :
  direct_universe_run (direct_universe_poly direct_universe_required) [direct_universe_u] ↦ None.
Proof. direct_constant_compute. Qed.

(** A prepared declaration checker must keep sibling polymorphic constraints
    separate, including when their union would be inconsistent. *)
Definition direct_universe_both_levels :=
  LevelSet.add (Level.level "v") direct_universe_levels.
Definition direct_universe_forward :=
  UnivConstraintSet.singleton (Universe.succ direct_universe_u, ConstraintType.Le, direct_universe_v).
Definition direct_universe_backward :=
  UnivConstraintSet.singleton (Universe.succ direct_universe_v, ConstraintType.Le, direct_universe_u).
Definition direct_universe_declaration_check :=
  let decide := on_udecl_dec (direct_universe_both_levels, UnivConstraintSet.empty) in
  fun constraints => if decide (direct_universe_poly constraints) then true else false.

Example direct_universe_sibling_constraints_stay_local :
  direct_universe_declaration_check direct_universe_forward &&
  direct_universe_declaration_check direct_universe_backward = true.
Proof. vm_compute. reflexivity. Qed.

Example direct_universe_combined_constraints_rejected :
  direct_universe_declaration_check
    (UnivConstraintSet.union direct_universe_forward direct_universe_backward) = false.
Proof. vm_compute. reflexivity. Qed.

Example direct_universe_undeclared_extension_rejected :
  (if on_udecl_dec (direct_universe_levels, UnivConstraintSet.empty)
      (direct_universe_poly direct_universe_forward) then true else false) = false.
Proof. vm_compute. reflexivity. Qed.

Example direct_universe_clashing_local_level_rejected :
  (if on_udecl_dec (LevelSet.singleton (Level.lvar 0), UnivConstraintSet.empty)
      (direct_universe_poly UnivConstraintSet.empty) then true else false) = false.
Proof. vm_compute. reflexivity. Qed.

(** * TemplateDirectCheckHeadTests *)
Local Close Scope string_scope.
(** Direct global heads, including their use in dependent applications.
    Finite call graphs certify the test executions. *)
Import utils.
Import config BasicAst Universes.
Import TemplateSyntaxEquality TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionSplitValues PartialFixpoint TemplateConversionTestFixtures TemplateDirectCheck TemplateDirectCheckApplication TemplateDirectCheckEliminations.
Import TemplateConversionBackend TemplateDirectConversionModel.
Import Util Partial PFix.
Import ssreflect ssrbool.
From MetaRocq.SafeChecker Require Import TemplateConversionCumul.
From MetaRocq.Utils Require PartialFixpoint.
Local Open Scope string_scope.

Definition heads_name := mkBindAnn nAnon Relevant.
Definition heads_unit := mkInd (MPfile [], "DirectUnit") 0.
Definition heads_box := mkInd (MPfile [], "DirectBox") 0.
Definition heads_indexed := mkInd (MPfile [], "DirectIndexed") 0.
Definition heads_decl (ind : inductive) params indices ctors : Ast.Env.global_decl :=
  Ast.Env.InductiveDecl
    {| Ast.Env.ind_finite := Finite;
       Ast.Env.ind_npars := template_assumptions params; Ast.Env.ind_npars_rec := template_assumptions params;
       Ast.Env.ind_params := params;
       Ast.Env.ind_bodies :=
         [{| Ast.Env.ind_name := "DirectHead";
             Ast.Env.ind_indices := indices; Ast.Env.ind_sort := Sort.type0;
             Ast.Env.ind_type := direct_abstract_type (indices ++ params) (Ast.tSort Sort.type0);
             Ast.Env.ind_kelim := IntoAny; Ast.Env.ind_ctors := ctors;
             Ast.Env.ind_projs := []; Ast.Env.ind_relevance := Relevant |}];
       Ast.Env.ind_universes := Monomorphic_ctx; Ast.Env.ind_variance := None |}.
Definition heads_ctor args indices conclusion : Ast.Env.constructor_body :=
  {| Ast.Env.cstr_name := "direct_intro"; Ast.Env.cstr_args := args;
     Ast.Env.cstr_indices := indices; Ast.Env.cstr_type := conclusion;
     Ast.Env.cstr_arity := template_assumptions args |}.
Definition heads_parameter := Ast.Env.vass heads_name (Ast.tSort Sort.type0).
Definition heads_field := Ast.Env.vass heads_name (Ast.tRel 0).
Definition heads_declarations :=
  [(heads_unit.(inductive_mind), heads_decl heads_unit [] []
    [heads_ctor [] [] (Ast.tRel 0)]);
   (heads_box.(inductive_mind), heads_decl heads_box [heads_parameter] []
    [heads_ctor [heads_field] []
      (Ast.tProd heads_name (Ast.tSort Sort.type0)
        (Ast.tProd heads_name (Ast.tRel 0) (Ast.mkApps (Ast.tRel 2) [Ast.tRel 1])))]);
   (heads_indexed.(inductive_mind), heads_decl heads_indexed [heads_parameter] [heads_field]
    [heads_ctor [heads_field] [Ast.tRel 0]
      (Ast.tProd heads_name (Ast.tSort Sort.type0)
        (Ast.tProd heads_name (Ast.tRel 0) (Ast.mkApps (Ast.tRel 2) [Ast.tRel 1; Ast.tRel 0])))])].
Definition heads_levels := LevelSet.singleton Level.lzero.
Definition heads_instance := direct_instanceb heads_levels UnivConstraintSet.empty.
Definition heads_run valid_sort raw Γ := template_direct_infer_casts heads_declarations
  (template_constraint_universes UnivConstraintSet.empty) valid_sort heads_instance raw Γ.

Ltac heads_compute :=
  apply eqb_eq; vm_compute; reflexivity.
Ltac heads_step :=
  cbv beta iota zeta delta [Ast.isApp map eqb relevance_of_sort heads_name binder_relevance
    TemplateSyntaxSharing.shared_lift TemplateSyntaxSharing.shared_subst TemplateSyntaxSharing.shared_subst1
    TemplateSyntaxSharing.shared_instance TemplateSyntaxSharing.syntax_instance_term TemplateSyntaxSharing.syntax_equal
    template_direct_infer template_direct_infer_casts template_direct_infer_terms direct_cast_view direct_spine direct_product
    direct_lambda direct_let direct_apply direct_application direct_global_infer direct_global_checked_view direct_cast direct_sort direct_check direct_head
    direct_check_with direct_redex_head direct_product_view template_cumul_conv direct_cumul_run];
  first [test_opaque_delta_step | test_recursive_delta_step heads_step | test_lazy_delta_step heads_step |
  lazymatch goal with
  | |- context [direct_constructor_result ?ind ?inst ?md ?cd ?Δ ?args] =>
      let result := eval vm_compute in (direct_constructor_result ind inst md cd Δ args) in
      progress change (direct_constructor_result ind inst md cd Δ args) with result; heads_step
  | |- direct_global_application _ _ _ _ _ _ ↦ _ =>
      cbn [direct_global_application]; heads_step
  | |- context [@direct_signature_lookup ?ds ?sig ?ind] =>
      let found := eval vm_compute in (@direct_signature_lookup ds sig ind) in
      change (@direct_signature_lookup ds sig ind) with found; heads_step
  | |- context [template_inductive ?ds ?ind] =>
      let found := eval vm_compute in (template_inductive ds ind) in
      change (template_inductive ds ind) with found; heads_step
  | |- context [template_constructor ?ds ?ind ?k] =>
      let found := eval vm_compute in (template_constructor ds ind k) in
      change (template_constructor ds ind k) with found; heads_step
  | |- direct_arguments ?ds ?u ?Γ ?Δ ?subs ?inputs ↦ _ =>
      let telescope := eval vm_compute in Δ in
      change Δ with telescope;
      cbn [direct_arguments map fst snd TemplateBasicAst.decl_body TemplateBasicAst.decl_type]; heads_step
  | |- p_ret ?computed ↦ ?expected =>
      first [apply hasdef_ret |
        let same := fresh "same" in
        assert (same : computed = expected) by heads_compute;
        rw same; apply hasdef_ret]
  | |- template_backend_run _ _ _ ↦ _ =>
      apply template_backend_graph_value;
      solve_partial_graph
  | |- template_split_run _ _ _ ↦ _ =>
      apply template_split_graph_value;
      solve_partial_graph
  | |- direct_bind _ _ ↦ _ =>
      first [eapply direct_bind_some; [heads_step|heads_step]
            |apply direct_bind_none; heads_step]
  | |- p_bind _ _ ↦ _ => eapply hasdef_bind; [heads_step|heads_step]
  | |- infer_template_backend_conversion _ _ _ _ _ ↦ _ =>
      unfold infer_template_backend_conversion; cbn [template_backend_prefer_split template_backend_completed template_backend_driver template_reference_backend template_completed_backend TemplateStaged.staged_split_backend]; heads_step
  | |- infer_template_backend_argument_conversion _ _ _ _ _ ↦ _ =>
      unfold infer_template_backend_argument_conversion; heads_step
  | |- infer_template_backend_conversion_frontend _ _ _ _ _ ↦ _ =>
      unfold infer_template_backend_conversion_frontend; heads_step
  | |- infer_template_backend_conversion_reference _ _ _ _ _ ↦ _ =>
      unfold infer_template_backend_conversion_reference, infer_template_conversion_with; heads_step
  | |- infer_template_conversion_split _ _ _ _ _ ↦ _ =>
      unfold infer_template_conversion_split, infer_template_conversion_with; heads_step
  | |- direct_backend_cumul _ _ _ _ _ ↦ _ =>
      unfold direct_backend_cumul, template_cumul_policy_with;
      first [apply hasdef_ret
      | refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
        unfold graph; apply orec_returns_graph; heads_step]
  | |- template_backend_cumul _ _ _ _ _ ↦ _ =>
      unfold template_backend_cumul, template_cumul_with; refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
      unfold graph; apply orec_returns_graph; heads_step
  | |- orec_returns _ (o_ret _) _ => apply returns_ret
  | |- orec_returns _ (orec_bind (o_lift _) _) _ =>
      eapply orec_returns_bind; [refine (test_o_lift_returns _ _ _ _); heads_step|cbv beta iota; heads_step]
  | |- orec_returns _ (o_rec _ _) _ =>
      eapply returns_call; [unfold graph; apply orec_returns_graph; heads_step|cbv beta iota; heads_step]
  | |- orec_returns _ _ _ =>
      first
        [ progress cbn [template_cumul_policy_step template_cumul_step template_cumul_heads cumul_accept cumul_prod_plan]
        | match goal with
          | |- context [if ?b then _ else _] =>
              let reduced := eval compute in b in change b with reduced; cbv beta iota
          | |- context [match template_sort_compare ?u ?x ?y with _ => _ end] =>
              let reduced := eval compute in (template_sort_compare u x y) in
              change (template_sort_compare u x y) with reduced; cbv beta iota
          | |- context [match template_sort_leq ?u ?x ?y with _ => _ end] =>
              let reduced := eval compute in (template_sort_leq u x y) in
              change (template_sort_leq u x y) with reduced; cbv beta iota
          end ]; heads_step
  | |- template_join_with _ _ _ _ ↦ _ =>
      unfold template_join_with; refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
      unfold graph; apply orec_returns_graph; cbn [template_join_step];
      repeat (eapply orec_returns_bind; [refine (test_o_lift_returns _ _ _ _); heads_step|]; cbv beta iota);
      cbn; constructor
  | |- (if ?b then _ else _) ↦ _ =>
      let reduced := eval compute in b in change b with reduced; heads_step
  | |- context [TemplateDirectCheck.T.lift ?n ?k ?t] =>
      let r := eval compute in (TemplateDirectCheck.T.lift n k t) in
      change (TemplateDirectCheck.T.lift n k t) with r; cbv beta iota; heads_step
  | |- context [TemplateDirectCheck.T.subst ?n ?k ?t] =>
      let r := eval compute in (TemplateDirectCheck.T.subst n k t) in
      change (TemplateDirectCheck.T.subst n k t) with r; cbv beta iota; heads_step
  | |- context [direct_constructor_result ?a ?b ?c ?d ?e ?f] =>
      let r := eval vm_compute in (direct_constructor_result a b c d e f) in
      change (direct_constructor_result a b c d e f) with r; cbv beta iota; heads_step
  | |- context [direct_constructor_head ?a ?b ?c ?d ?e] =>
      let r := eval vm_compute in (direct_constructor_head a b c d e) in
      change (direct_constructor_head a b c d e) with r; cbv beta iota delta [fst snd]; heads_step
  | |- match ?x with Some _ => _ | None => _ end ↦ _ =>
      let reduced := eval compute in x in change x with reduced; cbv beta iota; heads_step
  | |- ?G => fail 1 "Unsupported execution goal:" G
  end].

Ltac heads_exec :=
  unfold heads_run;
  cbv beta iota zeta delta [template_direct_infer_casts template_direct_infer_terms direct_cast_view Ast.isApp Ast.mkApps map];
  repeat match goal with
  | |- context [@direct_global_head ?ds ?sig ?vi ?raw] =>
      let result := eval vm_compute in (@direct_global_head ds sig vi raw) in
      let same := fresh "head" in
      assert (same : @direct_global_head ds sig vi raw = result) by heads_compute;
      rw same; clear same
  | |- context [direct_global_view ?ds ?vi ?raw] => unfold direct_global_view
  end;
  cbn [option_map snd]; heads_step.

Example direct_head_inductive_telescope :
  option_map snd (direct_global_head heads_declarations heads_instance (Ast.tInd heads_box [])) =
    Some (Ast.tProd heads_name (Ast.tSort Sort.type0) (Ast.tSort Sort.type0)).
Proof. heads_compute. Qed.

Example direct_head_constructor_telescope :
  option_map snd (direct_global_head heads_declarations heads_instance (Ast.tConstruct heads_box 0 [])) =
    Some (Ast.tProd heads_name (Ast.tSort Sort.type0)
      (Ast.tProd heads_name (Ast.tRel 0) (Ast.mkApps (Ast.tInd heads_box []) [Ast.tRel 1]))).
Proof. heads_compute. Qed.

Example direct_head_constructor_indices :
  option_map snd (direct_global_head heads_declarations heads_instance (Ast.tConstruct heads_indexed 0 [])) =
    Some (Ast.tProd heads_name (Ast.tSort Sort.type0)
      (Ast.tProd heads_name (Ast.tRel 0) (Ast.mkApps (Ast.tInd heads_indexed []) [Ast.tRel 1; Ast.tRel 0]))).
Proof. heads_compute. Qed.

Example direct_head_rejects_missing_block :
  direct_global_head [] heads_instance (Ast.tInd heads_box []) = None.
Proof. heads_compute. Qed.
Example direct_head_rejects_missing_inductive :
  direct_global_head heads_declarations heads_instance
    (Ast.tInd (mkInd heads_box.(inductive_mind) 1) []) = None.
Proof. heads_compute. Qed.
Example direct_head_rejects_missing_constructor :
  direct_global_head heads_declarations heads_instance (Ast.tConstruct heads_box 1 []) = None.
Proof. heads_compute. Qed.
Example direct_head_rejects_extra_universe :
  direct_global_head heads_declarations heads_instance (Ast.tInd heads_box [Universe.make LevelExpr.set]) = None.
Proof. heads_compute. Qed.
Example direct_head_constructor_rejects_extra_universe :
  direct_global_head heads_declarations heads_instance (Ast.tConstruct heads_box 0 [Universe.make LevelExpr.set]) = None.
Proof. heads_compute. Qed.


(** A parameter definition must survive in the eta view, but disappear
    from the inferred function type by substitution. *)
Definition heads_let_parameters :=
  [Ast.Env.vdef heads_name (Ast.tRel 0) (Ast.tSort Sort.type0); heads_parameter].
Definition heads_let_declarations :=
  [(heads_box.(inductive_mind), heads_decl heads_box heads_let_parameters []
    [heads_ctor [heads_field] []
      (Ast.tProd heads_name (Ast.tSort Sort.type0)
        (Ast.tLetIn heads_name (Ast.tRel 0) (Ast.tSort Sort.type0)
          (Ast.tProd heads_name (Ast.tRel 0) (Ast.mkApps (Ast.tRel 3) [Ast.tRel 2]))))])].
Example direct_head_substitutes_telescope_definitions :
  direct_global_head heads_let_declarations heads_instance (Ast.tConstruct heads_box 0 []) =
    Some (Ast.tLambda heads_name (Ast.tSort Sort.type0)
      (Ast.tLetIn heads_name (Ast.tRel 0) (Ast.tSort Sort.type0)
        (Ast.tLambda heads_name (Ast.tRel 0)
          (Ast.mkApps (Ast.tConstruct heads_box 0 []) [Ast.tRel 2; Ast.tRel 0]))),
      Ast.tProd heads_name (Ast.tSort Sort.type0)
        (Ast.tProd heads_name (Ast.tRel 0) (Ast.mkApps (Ast.tInd heads_box []) [Ast.tRel 1]))).
Proof. heads_compute. Qed.

Section Executions.
Variable valid_sort : sort -> bool.
Example direct_heads_accepts_inductive :
  heads_run valid_sort (Ast.tInd heads_box []) [] ↦
    Some (Ast.tProd heads_name (Ast.tSort Sort.type0) (Ast.tSort Sort.type0)).
Proof. heads_exec. Qed.
Example direct_heads_accepts_constructor :
  heads_run valid_sort (Ast.tConstruct heads_unit 0 []) [] ↦ Some (Ast.tInd heads_unit []).
Proof. heads_exec. Qed.
Example direct_heads_accepts_inductive_application :
  heads_run valid_sort (Ast.tApp (Ast.tInd heads_box []) [Ast.tInd heads_unit []]) [] ↦
    Some (Ast.tSort Sort.type0).
Proof. heads_exec. Qed.
Example direct_heads_accepts_constructor_application :
  heads_run valid_sort
    (Ast.tApp (Ast.tConstruct heads_box 0 []) [Ast.tInd heads_unit []; Ast.tConstruct heads_unit 0 []]) [] ↦
    Some (Ast.mkApps (Ast.tInd heads_box []) [Ast.tInd heads_unit []]).
Proof. heads_exec. Qed.
Example direct_heads_accepts_indexed_constructor_application :
  heads_run valid_sort
    (Ast.tApp (Ast.tConstruct heads_indexed 0 []) [Ast.tInd heads_unit []; Ast.tConstruct heads_unit 0 []]) [] ↦
    Some (Ast.mkApps (Ast.tInd heads_indexed []) [Ast.tInd heads_unit []; Ast.tConstruct heads_unit 0 []]).
Proof. heads_exec. Qed.
Example direct_heads_rejects_constructor_argument :
  heads_run valid_sort
    (Ast.tApp (Ast.tConstruct heads_box 0 []) [Ast.tConstruct heads_unit 0 []]) [] ↦ None.
Proof. heads_exec. Qed.
Example direct_heads_rejects_excess_argument :
  heads_run valid_sort (Ast.tApp (Ast.tConstruct heads_unit 0 []) [Ast.tConstruct heads_unit 0 []]) [] ↦ None.
Proof. heads_exec. Qed.
Example direct_heads_accepts_constructor_cast :
  heads_run valid_sort (Ast.tCast (Ast.tConstruct heads_unit 0 []) Cast (Ast.tInd heads_unit [])) [] ↦
    Some (Ast.tInd heads_unit []).
Proof. heads_exec. Qed.
Example direct_heads_accepts_inductive_binder :
  heads_run valid_sort (Ast.tLambda heads_name (Ast.tInd heads_unit []) (Ast.tRel 0)) [] ↦
    Some (Ast.tProd heads_name (Ast.tInd heads_unit []) (Ast.tInd heads_unit [])).
Proof. heads_exec. Qed.
Example direct_heads_substitutes_higher_order_head_view :
  heads_run valid_sort (Ast.tApp (Ast.tRel 0) [Ast.tInd heads_box []])
    [Ast.Env.vass heads_name
      (Ast.tProd heads_name
        (Ast.tProd heads_name (Ast.tSort Sort.type0) (Ast.tSort Sort.type0))
        (Ast.tApp (Ast.tRel 0) [Ast.tInd heads_unit []]))] ↦
    Some (Ast.tApp
      (Ast.tLambda heads_name (Ast.tSort Sort.type0)
        (Ast.tApp (Ast.tInd heads_box []) [Ast.tRel 0])) [Ast.tInd heads_unit []]).
Proof. heads_exec. Qed.
End Executions.

(** Saturated nodes must retain their shape in recursive signatures. *)
Example direct_view_preserves_saturated_inductive :
  direct_cast_view heads_declarations heads_instance
    (Ast.mkApps (Ast.tInd heads_box []) [Ast.tInd heads_unit []]) =
    Ast.mkApps (Ast.tInd heads_box []) [Ast.tInd heads_unit []].
Proof. heads_compute. Qed.
Example direct_view_preserves_saturated_constructor :
  direct_cast_view heads_declarations heads_instance
    (Ast.mkApps (Ast.tConstruct heads_box 0 [])
      [Ast.tInd heads_unit []; Ast.tConstruct heads_unit 0 []]) =
    Ast.mkApps (Ast.tConstruct heads_box 0 [])
      [Ast.tInd heads_unit []; Ast.tConstruct heads_unit 0 []].
Proof. heads_compute. Qed.
Example direct_saturation_does_not_count_definitions :
  direct_saturated heads_let_declarations (Ast.tConstruct heads_box 0 []) 2 = true.
Proof. reflexivity. Qed.
Example direct_saturation_rejects_partial_constructor :
  direct_saturated heads_declarations (Ast.tConstruct heads_box 0 []) 1 = false.
Proof. reflexivity. Qed.
Example direct_saturated_constructor_with_parameter_definition :
  template_direct_infer_casts (heads_let_declarations ++ heads_declarations)
    (template_constraint_universes UnivConstraintSet.empty) (fun _ => true) heads_instance
    (Ast.mkApps (Ast.tConstruct heads_box 0 [])
      [Ast.tInd heads_unit []; Ast.tConstruct heads_unit 0 []]) [] ↦
    Some (Ast.mkApps (Ast.tInd heads_box []) [Ast.tInd heads_unit []]).
Proof.
  cbv beta iota zeta delta [template_direct_infer_casts template_direct_infer_terms direct_cast_view Ast.isApp Ast.mkApps map];
  repeat match goal with
  | |- context [@direct_global_head ?ds ?sig ?vi ?raw] =>
      let result := eval vm_compute in (@direct_global_head ds sig vi raw) in
      let same := fresh "head" in
      assert (same : @direct_global_head ds sig vi raw = result) by heads_compute;
      rw same; clear same
  | |- context [direct_global_view ?ds ?vi ?raw] => unfold direct_global_view
  end;
  cbn [option_map snd]; heads_step.
Qed.


(** A declaration telescope can contain definitions and no assumptions.
    Its bare head is already saturated and must retain its node shape. *)
Definition heads_nullary_definition :=
  [Ast.Env.vdef heads_name (Ast.tInd heads_unit []) (Ast.tSort Sort.type0)].
Definition heads_nullary_declarations :=
  (heads_box.(inductive_mind), heads_decl heads_box heads_nullary_definition []
    [heads_ctor [] [] (Ast.tRel 1)]) :: heads_declarations.
Example direct_nullary_inductive_preserves_node :
  direct_cast_view heads_nullary_declarations heads_instance (Ast.tInd heads_box []) = Ast.tInd heads_box [].
Proof. heads_compute. Qed.
Example direct_nullary_constructor_preserves_node :
  direct_cast_view heads_nullary_declarations heads_instance (Ast.tConstruct heads_box 0 []) = Ast.tConstruct heads_box 0 [].
Proof. heads_compute. Qed.
Example direct_nullary_inductive_with_definition :
  template_direct_infer_casts heads_nullary_declarations (template_constraint_universes UnivConstraintSet.empty)
    (fun _ => true) heads_instance (Ast.tInd heads_box []) [] ↦ Some (Ast.tSort Sort.type0).
Proof. heads_step. Qed.
Example direct_nullary_constructor_with_definition :
  template_direct_infer_casts heads_nullary_declarations (template_constraint_universes UnivConstraintSet.empty)
    (fun _ => true) heads_instance (Ast.tConstruct heads_box 0 []) [] ↦ Some (Ast.tInd heads_box []).
Proof. heads_step. Qed.

(** * TemplateDirectCheckCaseTests *)
Local Close Scope string_scope.
(** Direct cases: typed inversion indices, motives, branches and rejection.
    Finite call graphs certify these executable regressions. *)
Import utils.
Import config BasicAst Universes.
Import TemplateSyntaxEquality TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionSplitValues PartialFixpoint TemplateConversionTestFixtures TemplateDirectCheckApplication TemplateDirectCheck TemplateDirectCheckEliminations.
Import TemplateConversionBackend TemplateDirectConversionModel.
Import Util Partial PFix.
Import ssreflect ssrbool.
From MetaRocq.Utils Require PartialFixpoint.
From MetaRocq.SafeChecker Require Import TemplateConversionCumul.
Local Open Scope string_scope.

Definition cases_bool := mkInd (MPfile [], "DirectBool") 0.
Definition cases_declarations :=
  (cases_bool.(inductive_mind), heads_decl cases_bool [] []
    [heads_ctor [] [] (Ast.tRel 0); heads_ctor [] [] (Ast.tRel 0)]) :: heads_declarations.
Definition cases_info := {| ci_ind := cases_bool; ci_npar := 0; ci_relevance := Relevant |}.
Definition cases_predicate : Ast.predicate Ast.term :=
  {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [heads_name];
     Ast.preturn := Ast.tInd heads_unit []; Ast.pinvert := Some [] |}.
Definition cases_branch names body : Ast.branch Ast.term := {| Ast.bcontext := names; Ast.bbody := body |}.
Definition cases_tt := Ast.tConstruct heads_unit 0 [].
Definition cases_branches := [cases_branch [] cases_tt; cases_branch [] cases_tt].
Definition cases_context := [Ast.Env.vass heads_name (Ast.tInd cases_bool [])].
Definition cases_run raw Γ := template_direct_infer_casts cases_declarations
  (template_constraint_universes UnivConstraintSet.empty) (fun _ => true) heads_instance raw Γ.
Definition cases_type := Ast.mkApps (Ast.tLambda heads_name (Ast.tInd cases_bool [])
  (Ast.tInd heads_unit [])) [Ast.tRel 0].

Ltac cases_step :=
  cbv beta iota zeta delta [Ast.isApp Ast.mkApps Ast.map_predicate Ast.map_branch Ast.pparams Ast.preturn Ast.puinst Ast.pcontext Ast.pinvert Ast.bcontext Ast.bbody Ast.Env.ind_ctors app map fst snd nth_error option_map eqb relevance_of_sort heads_name binder_relevance
    TemplateSyntaxSharing.shared_lift TemplateSyntaxSharing.shared_subst TemplateSyntaxSharing.shared_subst1
    TemplateSyntaxSharing.shared_instance TemplateSyntaxSharing.syntax_instance_term TemplateSyntaxSharing.syntax_equal
    template_direct_infer template_direct_infer_casts template_direct_infer_terms direct_cast_view direct_spine direct_product
    template_lookup direct_constant direct_lambda direct_let direct_apply direct_application direct_global_infer direct_global_checked_view direct_cast direct_sort direct_check direct_head direct_case direct_case_branches direct_check_with direct_redex_head direct_product_view template_cumul_conv direct_cumul_run];
  first [test_opaque_delta_step | test_recursive_delta_step cases_step | test_lazy_delta_step cases_step |
  lazymatch goal with
  | |- context [direct_constructor_result ?ind ?inst ?md ?cd ?Δ ?args] =>
      let result := eval vm_compute in (direct_constructor_result ind inst md cd Δ args) in
      progress change (direct_constructor_result ind inst md cd Δ args) with result; cases_step
  | |- context [@direct_global_head ?ds ?sig ?vi ?raw] =>
      let result := eval vm_compute in (@direct_global_head ds sig vi raw) in
      let same := fresh "head" in
      assert (same : @direct_global_head ds sig vi raw = result) by heads_compute;
      rw same; clear same; cases_step
  | |- context [direct_global_view ?ds ?vi ?raw] => unfold direct_global_view; cases_step
  | |- context [template_predicate_context ?ci ?md ?id ?p] =>
      let result := eval vm_compute in (template_predicate_context ci md id p) in
      change (template_predicate_context ci md id p) with result; cases_step
  | |- context [template_branch_application ?ci ?md ?id ?p ?cd ?k ?names] =>
      let result := eval vm_compute in (template_branch_application ci md id p cd k names) in
      change (template_branch_application ci md id p cd k names) with result; cases_step
  | |- direct_global_application _ _ _ _ _ _ ↦ _ =>
      cbn [direct_global_application]; cases_step
  | |- context [@direct_signature_lookup ?ds ?sig ?ind] =>
      let found := eval vm_compute in (@direct_signature_lookup ds sig ind) in
      change (@direct_signature_lookup ds sig ind) with found; cases_step
  | |- context [template_inductive ?ds ?ind] =>
      let found := eval vm_compute in (template_inductive ds ind) in
      change (template_inductive ds ind) with found; cases_step
  | |- context [template_constructor ?ds ?ind ?k] =>
      let found := eval vm_compute in (template_constructor ds ind k) in
      change (template_constructor ds ind k) with found; cases_step
  | |- direct_arguments ?ds ?u ?Γ ?Δ ?subs ?inputs ↦ _ =>
      let telescope := eval vm_compute in Δ in
      change Δ with telescope;
      cbn [direct_arguments map fst snd TemplateBasicAst.decl_body TemplateBasicAst.decl_type]; cases_step
  | |- p_ret ?computed ↦ ?expected =>
      first [apply hasdef_ret |
        let same := fresh "same" in
        assert (same : computed = expected) by
          (repeat first [reflexivity | heads_compute | progress f_equal]);
        rw same; apply hasdef_ret]
  | |- template_backend_run _ _ _ ↦ _ =>
      apply template_backend_graph_value;
      solve_partial_graph
  | |- template_split_run _ _ _ ↦ _ =>
      apply template_split_graph_value;
      solve_partial_graph
  | |- direct_bind _ _ ↦ _ =>
      unfold direct_bind; eapply hasdef_bind; [cases_step|cbv beta iota; cases_step]
  | |- p_bind _ _ ↦ _ => eapply hasdef_bind; [cases_step|cases_step]
  | |- infer_template_backend_conversion _ _ _ _ _ ↦ _ =>
      unfold infer_template_backend_conversion; cbn [template_backend_prefer_split template_backend_completed template_backend_driver template_reference_backend template_completed_backend TemplateStaged.staged_split_backend]; cases_step
  | |- infer_template_backend_argument_conversion _ _ _ _ _ ↦ _ =>
      unfold infer_template_backend_argument_conversion; cases_step
  | |- infer_template_backend_conversion_frontend _ _ _ _ _ ↦ _ =>
      unfold infer_template_backend_conversion_frontend; cases_step
  | |- infer_template_backend_conversion_reference _ _ _ _ _ ↦ _ =>
      unfold infer_template_backend_conversion_reference, infer_template_conversion_with; cases_step
  | |- infer_template_conversion_split _ _ _ _ _ ↦ _ =>
      unfold infer_template_conversion_split, infer_template_conversion_with; cases_step
  | |- direct_backend_cumul _ _ _ _ _ ↦ _ =>
      unfold direct_backend_cumul, template_cumul_policy_with;
      first [apply hasdef_ret
      | refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
        unfold graph; apply orec_returns_graph; cases_step]
  | |- template_backend_cumul _ _ _ _ _ ↦ _ =>
      unfold template_backend_cumul, template_cumul_with; refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
      unfold graph; apply orec_returns_graph; cases_step
  | |- orec_returns _ (o_ret _) _ => apply returns_ret
  | |- orec_returns _ (orec_bind (o_lift _) _) _ =>
      eapply orec_returns_bind; [refine (test_o_lift_returns _ _ _ _); cases_step|cbv beta iota; cases_step]
  | |- orec_returns _ (o_rec _ _) _ =>
      eapply returns_call; [unfold graph; apply orec_returns_graph; cases_step|cbv beta iota; cases_step]
  | |- orec_returns _ _ _ =>
      first
        [ progress cbn [template_cumul_policy_step template_cumul_step template_cumul_heads cumul_accept cumul_prod_plan]
        | match goal with
          | |- context [if ?b then _ else _] =>
              let reduced := eval compute in b in change b with reduced; cbv beta iota
          | |- context [match template_sort_compare ?u ?x ?y with _ => _ end] =>
              let reduced := eval compute in (template_sort_compare u x y) in
              change (template_sort_compare u x y) with reduced; cbv beta iota
          | |- context [match template_sort_leq ?u ?x ?y with _ => _ end] =>
              let reduced := eval compute in (template_sort_leq u x y) in
              change (template_sort_leq u x y) with reduced; cbv beta iota
          end ]; cases_step
  | |- template_join_with _ _ _ _ ↦ _ =>
      unfold template_join_with; refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
      unfold graph; apply orec_returns_graph; cbn [template_join_step];
      repeat (eapply orec_returns_bind; [refine (test_o_lift_returns _ _ _ _); cases_step|]; cbv beta iota);
      cbn; constructor
  | |- (if ?b then _ else _) ↦ _ =>
      let reduced := eval compute in b in change b with reduced; cases_step
  | |- context [TemplateDirectCheck.T.lift ?n ?k ?t] =>
      let r := eval compute in (TemplateDirectCheck.T.lift n k t) in
      change (TemplateDirectCheck.T.lift n k t) with r; cbv beta iota; cases_step
  | |- context [TemplateDirectCheck.T.subst ?n ?k ?t] =>
      let r := eval compute in (TemplateDirectCheck.T.subst n k t) in
      change (TemplateDirectCheck.T.subst n k t) with r; cbv beta iota; cases_step
  | |- context [template_sort_leq ?u ?a ?b] =>
      let r := eval vm_compute in (template_sort_leq u a b) in
      change (template_sort_leq u a b) with r; cbv beta iota; cases_step
  | |- context [@length ?A ?l] =>
      let r := eval vm_compute in (@length A l) in
      progress change (@length A l) with r; cbv beta iota; cases_step
  | |- context [if ?b then _ else _] =>
      let r := eval vm_compute in b in
      progress change b with r; cbv beta iota; cases_step
  | |- match ?x with Some _ => _ | None => _ end ↦ _ =>
      let reduced := eval compute in x in change x with reduced; cbv beta iota; cases_step
  | |- ?G => fail 1 "Unsupported execution goal:" G
  end].

Ltac cases_exec := cbv beta iota zeta delta [cases_run cases_predicate cases_info cases_branches cases_branch cases_context cases_tt]; cases_step.

Example direct_case_boolean :
  cases_run (Ast.tCase cases_info cases_predicate (Ast.tRel 0) cases_branches) cases_context ↦ Some cases_type.
Proof. cases_exec. Qed.
Example direct_case_rejects_unbound_scrutinee :
  cases_run (Ast.tCase cases_info cases_predicate (Ast.tRel 1) cases_branches) cases_context ↦ None.
Proof. cases_exec. Qed.
Example direct_case_rejects_missing_branch :
  cases_run (Ast.tCase cases_info cases_predicate (Ast.tRel 0) [cases_branch [] cases_tt]) cases_context ↦ None.
Proof. cases_exec. Qed.
Example direct_case_rejects_extra_branch :
  cases_run (Ast.tCase cases_info cases_predicate (Ast.tRel 0) (cases_branches ++ [cases_branch [] cases_tt])) cases_context ↦ None.
Proof. cases_exec. Qed.
Example direct_case_rejects_bad_branch :
  cases_run (Ast.tCase cases_info cases_predicate (Ast.tRel 0)
    [cases_branch [] cases_tt; cases_branch [] (Ast.tRel 1)]) cases_context ↦ None.
Proof. cases_exec. Qed.
Example direct_case_rejects_bad_branch_context :
  cases_run (Ast.tCase cases_info cases_predicate (Ast.tRel 0)
    [cases_branch [heads_name] cases_tt; cases_branch [] cases_tt]) cases_context ↦ None.
Proof. cases_exec. Qed.
Definition cases_without_indices : Ast.predicate Ast.term :=
  {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [heads_name];
     Ast.preturn := Ast.tInd heads_unit []; Ast.pinvert := None |}.
Example direct_case_requires_inversion_indices :
  cases_run (Ast.tCase cases_info cases_without_indices (Ast.tRel 0) cases_branches) cases_context ↦ None.
Proof. unfold cases_without_indices. cases_exec. Qed.
Definition cases_indexed_info := {| ci_ind := heads_indexed; ci_npar := 1; ci_relevance := Relevant |}.
Definition cases_indexed_predicate : Ast.predicate Ast.term :=
  {| Ast.puinst := []; Ast.pparams := [Ast.tInd heads_unit []]; Ast.pcontext := [heads_name; heads_name];
     Ast.preturn := Ast.tInd heads_unit []; Ast.pinvert := Some [cases_tt] |}.
Definition cases_indexed_context := [Ast.Env.vass heads_name
  (Ast.mkApps (Ast.tInd heads_indexed []) [Ast.tInd heads_unit []; cases_tt])].
Definition cases_indexed_type := Ast.mkApps
  (Ast.tLambda heads_name (Ast.tInd heads_unit [])
    (Ast.tLambda heads_name (Ast.mkApps (Ast.tInd heads_indexed []) [Ast.tInd heads_unit []; Ast.tRel 0])
      (Ast.tInd heads_unit []))) [cases_tt; Ast.tRel 0].
Example direct_case_indexed :
  cases_run (Ast.tCase cases_indexed_info cases_indexed_predicate (Ast.tRel 0)
    [cases_branch [heads_name] (Ast.tRel 0)]) cases_indexed_context ↦ Some cases_indexed_type.
Proof. unfold cases_indexed_info, cases_indexed_predicate, cases_indexed_context. cases_exec. Qed.

Definition cases_dependent_context :=
  [Ast.Env.vass heads_name (Ast.mkApps (Ast.tInd heads_indexed []) [Ast.tInd heads_unit []; cases_tt]);
   Ast.Env.vass heads_name (Ast.tProd heads_name (Ast.tInd heads_unit []) (Ast.mkApps (Ast.tRel 1) [Ast.tRel 0]));
   Ast.Env.vass heads_name (Ast.tProd heads_name (Ast.tInd heads_unit []) (Ast.tSort Sort.type0))].
Definition cases_dependent_predicate : Ast.predicate Ast.term :=
  {| Ast.puinst := []; Ast.pparams := [Ast.tInd heads_unit []]; Ast.pcontext := [heads_name; heads_name];
     Ast.preturn := Ast.mkApps (Ast.tRel 4) [Ast.tRel 1]; Ast.pinvert := Some [cases_tt] |}.
Definition cases_dependent_type := Ast.mkApps
  (Ast.tLambda heads_name (Ast.tInd heads_unit [])
    (Ast.tLambda heads_name (Ast.mkApps (Ast.tInd heads_indexed []) [Ast.tInd heads_unit []; Ast.tRel 0])
      (Ast.mkApps (Ast.tRel 4) [Ast.tRel 1]))) [cases_tt; Ast.tRel 0].
Example direct_case_dependent_motive :
  cases_run (Ast.tCase cases_indexed_info cases_dependent_predicate (Ast.tRel 0)
    [cases_branch [heads_name] (Ast.mkApps (Ast.tRel 2) [Ast.tRel 0])]) cases_dependent_context ↦ Some cases_dependent_type.
Proof. unfold cases_indexed_info, cases_dependent_predicate, cases_dependent_context. cases_exec. Qed.

Definition cases_bad_index : Ast.predicate Ast.term :=
  {| Ast.puinst := []; Ast.pparams := [Ast.tInd heads_unit []]; Ast.pcontext := [heads_name; heads_name];
     Ast.preturn := Ast.tInd heads_unit []; Ast.pinvert := Some [Ast.tInd heads_unit []] |}.
Example direct_case_rejects_ill_typed_index :
  cases_run (Ast.tCase cases_indexed_info cases_bad_index (Ast.tRel 0)
    [cases_branch [heads_name] (Ast.tRel 0)]) cases_indexed_context ↦ None.
Proof. unfold cases_indexed_info, cases_bad_index, cases_indexed_context. cases_exec. Qed.
Definition cases_bad_motive : Ast.predicate Ast.term :=
  {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [heads_name];
     Ast.preturn := cases_tt; Ast.pinvert := Some [] |}.
Example direct_case_rejects_unsorted_motive :
  cases_run (Ast.tCase cases_info cases_bad_motive (Ast.tRel 0) cases_branches) cases_context ↦ None.
Proof. unfold cases_bad_motive. cases_exec. Qed.
Definition cases_bad_context : Ast.predicate Ast.term :=
  {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [];
     Ast.preturn := Ast.tInd heads_unit []; Ast.pinvert := Some [] |}.
Example direct_case_rejects_predicate_context :
  cases_run (Ast.tCase cases_info cases_bad_context (Ast.tRel 0) cases_branches) cases_context ↦ None.
Proof. unfold cases_bad_context. cases_exec. Qed.
Definition cases_eta_info := {| ci_ind := heads_unit; ci_npar := 0; ci_relevance := Relevant |}.
Example direct_case_rejects_eta_record :
  cases_run (Ast.tCase cases_eta_info cases_predicate cases_tt [cases_branch [] cases_tt]) [] ↦ None.
Proof. unfold cases_eta_info. cases_exec. Qed.
Definition cases_irrelevant_info := {| ci_ind := cases_bool; ci_npar := 0; ci_relevance := Irrelevant |}.
Example direct_case_rejects_wrong_relevance :
  cases_run (Ast.tCase cases_irrelevant_info cases_predicate (Ast.tRel 0) cases_branches) cases_context ↦ None.
Proof. unfold cases_irrelevant_info. cases_exec. Qed.
Example direct_case_checks_casted_scrutinee :
  cases_run (Ast.tCase cases_info cases_predicate
    (Ast.tCast (Ast.tRel 0) Cast (Ast.tInd cases_bool [])) cases_branches) cases_context ↦ Some cases_type.
Proof. cases_exec. Qed.
Example direct_case_checks_casted_branch :
  cases_run (Ast.tCase cases_info cases_predicate (Ast.tRel 0)
    [cases_branch [] (Ast.tCast cases_tt Cast (Ast.tInd heads_unit [])); cases_branch [] cases_tt])
      cases_context ↦ Some cases_type.
Proof. cases_exec. Qed.
Example direct_case_rejects_wrong_record :
  cases_run (Ast.tCase cases_info cases_predicate cases_tt cases_branches) cases_context ↦ None.
Proof. cases_exec. Qed.

(** * TemplateDirectCheckProjectionTests *)
Local Close Scope string_scope.
(** Direct projection inference, including dependent fields and checked views.
    Finite call graphs certify the test executions. *)
Import utils.
Import config BasicAst Universes.
Import TemplateSyntaxEquality TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionSplitValues PartialFixpoint TemplateConversionTestFixtures TemplateDirectCheck TemplateDirectCheckEliminations.
Import Util Partial PFix.
Import ssreflect ssrbool.
Local Open Scope string_scope.

Definition projection_pack := mkInd (MPfile [], "DirectPack") 0.
Definition projection_first := mkProjection projection_pack 0 0.
Definition projection_second := mkProjection projection_pack 0 1.
Definition projection_box := mkProjection heads_box 1 0.
Definition projection_field A : Ast.Env.projection_body :=
  {| Ast.Env.proj_name := "direct_field"; Ast.Env.proj_relevance := Relevant;
     Ast.Env.proj_type := A |}.
Definition projection_declaration params sort ctors projs : Ast.Env.global_decl :=
  Ast.Env.InductiveDecl
    {| Ast.Env.ind_finite := Finite;
       Ast.Env.ind_npars := template_assumptions params; Ast.Env.ind_npars_rec := template_assumptions params;
       Ast.Env.ind_params := params;
       Ast.Env.ind_bodies :=
         [{| Ast.Env.ind_name := "DirectRecord";
             Ast.Env.ind_indices := []; Ast.Env.ind_sort := sort;
             Ast.Env.ind_type := direct_abstract_type params (Ast.tSort sort);
             Ast.Env.ind_kelim := IntoAny; Ast.Env.ind_ctors := ctors;
             Ast.Env.ind_projs := projs; Ast.Env.ind_relevance := Relevant |}];
       Ast.Env.ind_universes := Monomorphic_ctx; Ast.Env.ind_variance := None |}.
Definition projection_declarations :=
  [(projection_pack.(inductive_mind),
    projection_declaration [] (Sort.super Sort.type0)
      [heads_ctor [heads_field; heads_parameter] []
        (Ast.tProd heads_name (Ast.tSort Sort.type0)
          (Ast.tProd heads_name (Ast.tRel 0) (Ast.tRel 2))) ]
      [{| Ast.Env.proj_name := "direct_type"; Ast.Env.proj_relevance := Relevant;
          Ast.Env.proj_type := Ast.tSort Sort.type0 |};
       projection_field (Ast.tProj projection_first (Ast.tRel 0))]);
   (heads_box.(inductive_mind),
    projection_declaration [heads_parameter] Sort.type0
      [heads_ctor [heads_field] []
        (Ast.tProd heads_name (Ast.tSort Sort.type0)
          (Ast.tProd heads_name (Ast.tRel 0) (Ast.mkApps (Ast.tRel 2) [Ast.tRel 1])))]
      [projection_field (Ast.tRel 1)])] ++ heads_declarations.
Definition projection_context := [Ast.Env.vass heads_name (Ast.tInd projection_pack [])].
Definition projection_run raw Γ := template_direct_infer_casts projection_declarations
  (template_constraint_universes UnivConstraintSet.empty) (fun _ => true) heads_instance raw Γ.

Ltac projection_exec :=
  unfold projection_run;
  cbv beta iota zeta delta [template_direct_infer_casts template_direct_infer_terms direct_cast_view direct_projection Ast.isApp map];
  repeat match goal with
  | |- context [direct_global_head ?ds ?vi ?raw] =>
      let result := eval vm_compute in (direct_global_head ds vi raw) in
      let same := fresh "head" in
      assert (same : direct_global_head ds vi raw = result) by heads_compute;
      rw same; clear same
  | |- context [direct_global_view ?ds ?vi ?raw] => unfold direct_global_view
  end;
  cbn [option_map snd]; heads_step.

Example direct_projection_first_field :
  projection_run (Ast.tProj projection_first (Ast.tRel 0)) projection_context ↦
    Some (Ast.tSort Sort.type0).
Proof. projection_exec. Qed.
Example direct_projection_dependent_field :
  projection_run (Ast.tProj projection_second (Ast.tRel 0)) projection_context ↦
    Some (Ast.tProj projection_first (Ast.tRel 0)).
Proof. projection_exec. Qed.
Example direct_projection_parameter_substitution :
  projection_run (Ast.tProj projection_box (Ast.tRel 0))
    [Ast.Env.vass heads_name (Ast.mkApps (Ast.tInd heads_box []) [Ast.tInd heads_unit []])] ↦
    Some (Ast.tInd heads_unit []).
Proof. projection_exec. Qed.
Example direct_projection_casted_scrutinee :
  projection_run (Ast.tProj projection_second
    (Ast.tCast (Ast.tRel 0) Cast (Ast.tInd projection_pack []))) projection_context ↦
    Some (Ast.tProj projection_first (Ast.tRel 0)).
Proof. projection_exec. Qed.
Example direct_projection_exposes_scrutinee_type :
  projection_run (Ast.tProj projection_first (Ast.tRel 0))
    [Ast.Env.vass heads_name
      (Ast.tLetIn heads_name (Ast.tInd projection_pack []) (Ast.tSort (Sort.super Sort.type0))
        (Ast.tRel 0))] ↦ Some (Ast.tSort Sort.type0).
Proof. projection_exec. Qed.
Example direct_projection_under_binder :
  projection_run (Ast.tLambda heads_name (Ast.tInd projection_pack [])
    (Ast.tProj projection_first (Ast.tRel 0))) [] ↦
    Some (Ast.tProd heads_name (Ast.tInd projection_pack []) (Ast.tSort Sort.type0)).
Proof. projection_exec. Qed.
Example direct_projection_rejects_unbound_scrutinee :
  projection_run (Ast.tProj projection_first (Ast.tRel 0)) [] ↦ None.
Proof. projection_exec. Qed.
Example direct_projection_rejects_nonrecord :
  projection_run (Ast.tProj projection_first (Ast.tInd heads_unit [])) [] ↦ None.
Proof. projection_exec. Qed.
Example direct_projection_rejects_wrong_record :
  projection_run (Ast.tProj projection_first (Ast.tRel 0))
    [Ast.Env.vass heads_name (Ast.tInd heads_unit [])] ↦ None.
Proof. projection_exec. Qed.
Example direct_projection_rejects_wrong_parameter_count :
  projection_run (Ast.tProj (mkProjection projection_pack 1 0) (Ast.tRel 0))
    projection_context ↦ None.
Proof. projection_exec. Qed.
Example direct_projection_rejects_missing_field :
  projection_run (Ast.tProj (mkProjection projection_pack 0 2) (Ast.tRel 0))
    projection_context ↦ None.
Proof. projection_exec. Qed.
Example direct_projection_rejects_invalid_scrutinee_cast :
  projection_run (Ast.tProj projection_first
    (Ast.tCast (Ast.tRel 0) Cast (Ast.tInd heads_unit []))) projection_context ↦ None.
Proof. projection_exec. Qed.

(** Lookup rejects malformed metadata before constructing a field type. *)
Example direct_projection_rejects_missing_declaration :
  direct_projection_decl [] projection_first = None.
Proof. vm_compute; reflexivity. Qed.
Example direct_projection_rejects_missing_constructor :
  direct_projection_decl
    [(projection_pack.(inductive_mind), projection_declaration [] Sort.type0 []
      [projection_field (Ast.tSort Sort.type0)])] projection_first = None.
Proof. vm_compute; reflexivity. Qed.
Example direct_projection_rejects_declaration_parameter_mismatch :
  direct_projection_decl projection_declarations (mkProjection heads_box 0 0) = None.
Proof. vm_compute; reflexivity. Qed.

(** * TemplateDirectCheckRecursiveRun *)
Local Close Scope string_scope.
Set Default Goal Selector "1".
(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts TemplateConversionTestFixtures TemplateDirectCheck TemplateDirectCheckEliminations.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionSplitValues.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import TemplateConversionTestFixtures TemplateDirectCheck TemplateDirectCheckApplication TemplateDirectCheckEliminations.
From MetaRocq.SafeChecker Require Import TemplateConversionBackend TemplateDirectConversionModel.
From MetaRocq.SafeChecker Require Import TemplateConversionCumul.
From MetaRocq.Utils Require PartialFixpoint.
From Partial Require Import Util Partial PFix.
Set Default Goal Selector "!".


Definition recursive_context := [Ast.Env.vass heads_name (Ast.tSort Sort.type0)].
Definition recursive_signature_type := Ast.tProd heads_name (Ast.tRel 0) (Ast.tRel 1).
Definition recursive_identity :=
  {| TemplateBasicAst.dname := heads_name; TemplateBasicAst.dtype := recursive_signature_type;
     TemplateBasicAst.dbody := Ast.tLambda heads_name (Ast.tRel 1) (Ast.tRel 0);
     TemplateBasicAst.rarg := 0 |}.
Definition recursive_reference :=
  {| TemplateBasicAst.dname := heads_name; TemplateBasicAst.dtype := recursive_signature_type;
     TemplateBasicAst.dbody := Ast.tRel 0; TemplateBasicAst.rarg := 0 |}.
Definition recursive_bad_type :=
  {| TemplateBasicAst.dname := heads_name; TemplateBasicAst.dtype := Ast.tRel 8;
     TemplateBasicAst.dbody := Ast.tRel 0; TemplateBasicAst.rarg := 0 |}.
Definition recursive_bad_body :=
  {| TemplateBasicAst.dname := heads_name; TemplateBasicAst.dtype := recursive_signature_type;
     TemplateBasicAst.dbody := Ast.tSort Sort.type0; TemplateBasicAst.rarg := 0 |}.
Definition recursive_run guard raw := template_direct_infer_terms []
  (template_constraint_universes UnivConstraintSet.empty) (fun _ => true) heads_instance
  guard raw recursive_context.

(** Run the direct checker symbolically. Computed subterms are replaced by
    equations proved with [vm_compute], and binds are introduced with explicit
    instances, so that both the run and the kernel check of the proof stay
    tractable. *)
Lemma hasdef_ret_eq_local {A} (a b : A) : a = b -> p_ret a ↦ b.
Proof. intros ->. apply hasdef_ret. Qed.
Ltac dbind :=
  lazymatch goal with
  | |- @direct_bind ?X ?Y ?p ?k ↦ ?v =>
      refine (@hasdef_bind (option X) (option Y) p
        (fun answer => match answer with Some x => k x | None => p_ret None end) v _ _ _)
  end.
Ltac pbind :=
  lazymatch goal with
  | |- @p_bind ?A ?B ?a ?f ↦ ?v => refine (@hasdef_bind A B a f v _ _ _)
  end.
Ltac vm_replace t :=
  let r := eval vm_compute in t in
  let E := fresh "E" in
  assert (E : t = r) by (vm_compute; reflexivity); rw E; clear E.
(** Keep the lambda-checking continuation abstract when building symbolic
    runs. Unfolding it inside a large recursive-checker call duplicates that
    call throughout the bind proof and its subsequent kernel conversions. *)
Local Lemma direct_lambda_product_exec declarations universes
    `{backend : template_split_driver declarations universes}
    Γ na D domain body fallback A nb E B s result :
  direct_head declarations universes Γ A ↦ Some (Ast.tProd nb E B) ->
  direct_sort declarations universes Γ domain ↦ Some s ->
  eqb (relevance_of_sort s) na.(binder_relevance) = true ->
  infer_template_backend_conversion declarations universes Γ D E ↦ Some true ->
  body (Ast.Env.vass na D :: Γ) B ↦ result ->
  direct_check_lambda declarations universes Γ na D domain body fallback A ↦ result.
Proof.
  intros head sorted relevant converted checked.
  unfold direct_check_lambda.
  eapply direct_bind_some; [exact head|].
  eapply direct_bind_some; [exact sorted|].
  rw relevant.
  eapply direct_bind_some; [exact converted|exact checked].
Qed.

Ltac hs :=
  cbv beta iota zeta delta [Ast.isApp map option_map nth_error List.rev app eqb relevance_of_sort heads_name binder_relevance
    TemplateSyntaxSharing.shared_lift TemplateSyntaxSharing.shared_subst TemplateSyntaxSharing.shared_subst1
    TemplateSyntaxSharing.shared_instance TemplateSyntaxSharing.syntax_instance_term TemplateSyntaxSharing.syntax_equal
    template_direct_infer template_direct_infer_casts template_direct_infer_terms direct_cast_view direct_spine direct_product
    direct_lambda direct_let direct_apply direct_application direct_global_infer direct_global_checked_view direct_cast direct_sort direct_check direct_head
    direct_check_with direct_redex_head direct_product_view template_cumul_conv direct_cumul_run];
  first [test_opaque_delta_step | test_recursive_delta_step hs | test_lazy_delta_step hs |
  lazymatch goal with
  | |- context [direct_constructor_result ?ind ?inst ?md ?cd ?Δ ?args] =>
      let result := eval vm_compute in (direct_constructor_result ind inst md cd Δ args) in
      progress change (direct_constructor_result ind inst md cd Δ args) with result; hs
  | |- direct_global_application _ _ _ _ _ _ ↦ _ => 
      cbn [direct_global_application]; hs
  | |- context [@direct_signature_lookup ?ds ?sig ?ind] => 
      vm_replace (@direct_signature_lookup ds sig ind); hs
  | |- context [template_inductive ?ds ?ind] => 
      vm_replace (template_inductive ds ind); hs
  | |- context [template_constructor ?ds ?ind ?k] => 
      vm_replace (template_constructor ds ind k); hs
  | |- direct_arguments ?ds ?u ?Γ ?Δ ?subs ?inputs ↦ _ => 
      let telescope := eval vm_compute in Δ in
      change Δ with telescope;
      cbn [direct_arguments map fst snd TemplateBasicAst.decl_body TemplateBasicAst.decl_type]; hs
  | |- p_ret ?computed ↦ ?expected => 
      first [apply hasdef_ret_eq_local; vm_compute; reflexivity | apply hasdef_ret |
        let same := fresh "same" in
        assert (same : computed = expected) by heads_compute;
        rw same; apply hasdef_ret | fail 1 "RET" computed "VS" expected]
  | |- template_backend_run _ _ _ ↦ _ => 
      apply template_backend_graph_value;
      solve_partial_graph
  | |- template_split_run _ _ _ ↦ _ => 
      apply template_split_graph_value;
      solve_partial_graph
  | |- direct_bind _ _ ↦ _ => 
      dbind; [hs|cbv beta iota; hs]
  | |- direct_check_lambda _ _ _ _ _ _ _ _ _ ↦ _ => 
      first
      [ eapply direct_lambda_product_exec;
        [hs|hs|vm_compute; reflexivity|hs|hs]
      | unfold direct_check_lambda; dbind; [hs|cbv beta iota; hs] ]
  | |- p_bind _ _ ↦ _ => pbind; [hs|hs]
  | |- infer_template_backend_conversion _ _ _ _ _ ↦ _ =>
      unfold infer_template_backend_conversion; cbn [template_backend_prefer_split template_backend_completed template_backend_driver template_reference_backend template_completed_backend TemplateStaged.staged_split_backend]; hs
  | |- infer_template_backend_argument_conversion _ _ _ _ _ ↦ _ =>
      unfold infer_template_backend_argument_conversion; hs
  | |- infer_template_backend_conversion_frontend _ _ _ _ _ ↦ _ =>
      unfold infer_template_backend_conversion_frontend; hs
  | |- infer_template_backend_conversion_reference _ _ _ _ _ ↦ _ =>
      unfold infer_template_backend_conversion_reference, infer_template_conversion_with; hs
  | |- infer_template_conversion_split _ _ _ _ _ ↦ _ => 
      unfold infer_template_conversion_split, infer_template_conversion_with; hs
  | |- direct_backend_cumul _ _ _ _ _ ↦ _ =>
      unfold direct_backend_cumul, template_cumul_policy_with;
      first [apply hasdef_ret
      | refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
        unfold graph; apply orec_returns_graph; hs]
  | |- template_backend_cumul _ _ _ _ _ ↦ _ =>
      unfold template_backend_cumul, template_cumul_with; refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
      unfold graph; apply orec_returns_graph; hs
  | |- orec_returns _ (o_ret _) _ => apply returns_ret
  | |- orec_returns _ (orec_bind (o_lift _) _) _ =>
      eapply orec_returns_bind; [refine (test_o_lift_returns _ _ _ _); hs|cbv beta iota; hs]
  | |- orec_returns _ (o_rec _ _) _ =>
      eapply returns_call; [unfold graph; apply orec_returns_graph; hs|cbv beta iota; hs]
  | |- orec_returns _ _ _ =>
      first
        [ progress cbn [template_cumul_policy_step template_cumul_step template_cumul_heads cumul_accept cumul_prod_plan]
        | match goal with
          | |- context [if ?b then _ else _] =>
              let reduced := eval compute in b in change b with reduced; cbv beta iota
          | |- context [match template_sort_compare ?u ?x ?y with _ => _ end] =>
              let reduced := eval compute in (template_sort_compare u x y) in
              change (template_sort_compare u x y) with reduced; cbv beta iota
          | |- context [match template_sort_leq ?u ?x ?y with _ => _ end] =>
              let reduced := eval compute in (template_sort_leq u x y) in
              change (template_sort_leq u x y) with reduced; cbv beta iota
          end ]; hs
  | |- template_join_with _ _ _ _ ↦ _ => 
      unfold template_join_with; refine (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) _);
      unfold graph; apply orec_returns_graph; cbn [template_join_step];
      repeat (eapply orec_returns_bind; [refine (test_o_lift_returns _ _ _ _); hs|]; cbv beta iota);
      cbn; constructor
  | |- (if ?g ?a ?b ?c then _ else _) ↦ _ =>
      is_var g; let E := fresh "E" in
      case E: (g a b c); rw ?E; apply hasdef_ret_eq_local; reflexivity
  | |- (if ?b then _ else _) ↦ _ => 
      vm_replace b; hs
  | |- context [TemplateDirectCheck.T.lift ?n ?k ?t] => 
      vm_replace (TemplateDirectCheck.T.lift n k t); cbv beta iota; hs
  | |- context [TemplateDirectCheck.T.subst ?n ?k ?t] => 
      vm_replace (TemplateDirectCheck.T.subst n k t); cbv beta iota; hs
  | |- context [direct_constructor_result ?a ?b ?c ?d ?e ?f] => 
      vm_replace (direct_constructor_result a b c d e f); cbv beta iota; hs
  | |- context [direct_constructor_head ?a ?b ?c ?d ?e] => 
      vm_replace (direct_constructor_head a b c d e); cbv beta iota delta [fst snd]; hs
  | |- context [template_sort_leq ?u ?a ?b] => 
      vm_replace (template_sort_leq u a b); cbv beta iota; hs
  | |- match ?x with Some _ => _ | None => _ end ↦ _ =>
      let reduced := eval compute in x in change x with reduced; cbv beta iota; hs
  | |- ?G =>  fail 1 "Unsupported execution goal:" G
  end].

Ltac recursive_exec :=
  unfold recursive_run;
  cbv beta iota zeta delta [template_direct_infer_terms direct_cast_view direct_recursive
    direct_recursive_types direct_recursive_bodies direct_recursive_definitions
    recursive_context recursive_identity recursive_reference recursive_bad_type recursive_bad_body
    recursive_signature_type template_fix_context TemplateBasicAst.map_def map mapi mapi_rec rev app
    TemplateBasicAst.dtype TemplateBasicAst.dbody TemplateBasicAst.dname TemplateBasicAst.rarg];
  hs.

(** One symbolic run per recursive kind, shared by the examples: the guard
    and the requested index stay abstract. *)
Lemma recursive_identity_fix_run guard n :
  recursive_run guard (Ast.tFix [recursive_identity] n) ↦
  (if guard false recursive_context [recursive_identity]
   then option_map TemplateBasicAst.dtype (nth_error [recursive_identity] n) else None).
Proof. recursive_exec. Qed.

(** * TemplateDirectCheckRecursiveCofixRun *)
Local Close Scope string_scope.
Set Default Goal Selector "1".
(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Ast TemplateBasicAst.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Lemma recursive_identity_cofix_run guard n :
  recursive_run guard (Ast.tCoFix [recursive_identity] n) ↦
  (if guard true recursive_context [recursive_identity]
   then option_map TemplateBasicAst.dtype (nth_error [recursive_identity] n) else None).
Proof. recursive_exec. Qed.

(** * TemplateDirectCheckRecursiveTests *)
Local Close Scope string_scope.
Import utils.
Import BasicAst Universes.
Import TemplateConversion TemplateConversionTwoContexts TemplateConversionTestFixtures TemplateDirectCheck TemplateDirectCheckEliminations.
Import Util Partial.
Import ssreflect ssrbool.
Set Default Goal Selector "!".

(** The accepting oracle is a test stub, not a certified guard implementation.
    These examples exercise typed-body sequencing and oracle plumbing. *)
Example direct_recursive_accepts_checked_fix :
  recursive_run (fun _ _ _ => true) (Ast.tFix [recursive_identity] 0) ↦ Some recursive_signature_type.
Proof. exact (recursive_identity_fix_run _ 0). Qed.
Example direct_recursive_accepts_checked_cofix :
  recursive_run (fun _ _ _ => true) (Ast.tCoFix [recursive_identity] 0) ↦ Some recursive_signature_type.
Proof. exact (recursive_identity_cofix_run _ 0). Qed.
Example direct_recursive_checks_recursive_reference :
  recursive_run (fun _ _ _ => true) (Ast.tFix [recursive_reference] 0) ↦ Some recursive_signature_type.
Proof. recursive_exec. Qed.
Example direct_recursive_rejects_guard :
  recursive_run (fun _ _ _ => false) (Ast.tFix [recursive_identity] 0) ↦ None.
Proof. exact (recursive_identity_fix_run _ 0). Qed.
Example direct_recursive_passes_kind_to_guard :
  recursive_run (fun is_cofix _ _ => is_cofix) (Ast.tFix [recursive_identity] 0) ↦ None.
Proof. exact (recursive_identity_fix_run _ 0). Qed.
Example direct_corecursive_passes_kind_to_guard :
  recursive_run (fun is_cofix _ _ => is_cofix) (Ast.tCoFix [recursive_identity] 0) ↦ Some recursive_signature_type.
Proof. exact (recursive_identity_cofix_run _ 0). Qed.
Example direct_recursive_rejects_missing_index :
  recursive_run (fun _ _ _ => true) (Ast.tFix [recursive_identity] 1) ↦ None.
Proof. exact (recursive_identity_fix_run _ 1). Qed.
Example direct_recursive_rejects_empty_block :
  recursive_run (fun _ _ _ => true) (Ast.tFix [] 0) ↦ None.
Proof. recursive_exec. Qed.
Example direct_recursive_rejects_bad_type guard :
  recursive_run guard (Ast.tFix [recursive_bad_type] 0) ↦ None.
Proof. recursive_exec. Qed.
Example direct_recursive_rejects_bad_body guard :
  recursive_run guard (Ast.tFix [recursive_bad_body] 0) ↦ None.
Proof. recursive_exec. Qed.
Example direct_recursive_checks_other_declared_types guard :
  recursive_run guard (Ast.tFix [recursive_identity; recursive_bad_type] 0) ↦ None.
Proof. recursive_exec. Qed.
Example direct_recursive_checks_other_bodies guard :
  recursive_run guard (Ast.tFix [recursive_reference; recursive_bad_body] 0) ↦ None.
Proof. recursive_exec. Qed.

(** A body checked against a type whose conclusion is a larger sort
    (TO_REVIEW.md 107): in [fix F (x : A) : Type@{1} := A] the body
    [fun x => A] infers [A -> Type@{0}] and is accepted at [A -> Type@{1}].
    Its certificate is an arity lift of a lambda, so the lambda test of the
    typed block has to read through the lift. *)
Definition recursive_raised_type := Ast.tProd heads_name (Ast.tRel 0) (Ast.tSort Sort.type1).
Definition recursive_raised :=
  {| TemplateBasicAst.dname := heads_name; TemplateBasicAst.dtype := recursive_raised_type;
     TemplateBasicAst.dbody := Ast.tLambda heads_name (Ast.tRel 1) (Ast.tRel 2);
     TemplateBasicAst.rarg := 0 |}.
Example direct_recursive_accepts_raised_body :
  recursive_run (fun _ _ _ => true) (Ast.tFix [recursive_raised] 0) ↦ Some recursive_raised_type.
Proof. cbv beta iota zeta delta [recursive_raised recursive_raised_type]; recursive_exec. Qed.
(** The raise is an inclusion of sorts, not an equality: the same body is
    rejected at the smaller conclusion [SProp]. *)
Definition recursive_lowered :=
  {| TemplateBasicAst.dname := heads_name;
     TemplateBasicAst.dtype := Ast.tProd heads_name (Ast.tRel 0) (Ast.tSort Sort.sProp);
     TemplateBasicAst.dbody := Ast.tLambda heads_name (Ast.tRel 1) (Ast.tRel 2);
     TemplateBasicAst.rarg := 0 |}.
Example direct_recursive_rejects_lowered_body guard :
  recursive_run guard (Ast.tFix [recursive_lowered] 0) ↦ None.
Proof. cbv beta iota zeta delta [recursive_lowered]; recursive_exec. Qed.
