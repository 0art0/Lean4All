(* Distributed under the terms of the MIT license. *)
(** Executions use the public total interface, including rejection on
    untyped terms. Context well-formedness is supplied by the caller. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PartialFixpointGraph TemplateConversionPartial TemplateConversion TemplateConversionTwoContexts
  TemplateConversionTestFixtures TemplateConversionOrigins TemplateDirectCheck TemplateDirectCheckCasts TemplateConversionCumul.
From MetaRocq.SafeChecker Require Import TemplateConversionBackend TemplateDirectConversionModel.
From MetaRocq.SafeChecker Require PartialFixpoint.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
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
    (wfΣ : wf Σ) (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hfree : PrimitiveFree Σ)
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
    template_direct_infer template_direct_infer_casts template_direct_infer_terms direct_cast_view direct_spine direct_product
    direct_lambda direct_let direct_apply direct_application direct_cast direct_sort direct_check direct_head
    direct_check_with direct_redex_head direct_product_view template_cumul_conv];
  try match goal with H : valid_sort _ = true |- _ => rw H end;
  lazymatch goal with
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
      unfold infer_template_backend_conversion, infer_template_conversion_with; direct_test_exec
  | |- infer_template_conversion_split _ _ _ _ _ ↦ _ =>
      unfold infer_template_conversion_split, infer_template_conversion_with; direct_test_exec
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
  | |- ?G => fail 1 "Unsupported execution goal:" G
  end.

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
