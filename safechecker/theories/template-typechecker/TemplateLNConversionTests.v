(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List BinPos BinNat.
From Stdlib Require Import PrimInt63.
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Common Require Import StringLit.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.Export Require TemplateContract.
From MetaRocq.SafeChecker Require Import TemplateLNSyntax TemplateLNReadback TemplateLNContexts
  TemplateLNConversion TemplateLNInferenceComparison TemplateLNAtomicInference TemplateLNBinderInference TemplateConversion
  TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionSplitInferred
  TemplateConversionTestFixtures TemplateConversionDeltaFreeWork TemplateConversionDeltaFreeTotality
  TemplateLNConstantCheck TemplateLNEnvironment
  TemplateDirectEnvCheck TemplateDirectDeclarationCheck TemplateLNComplete
  TemplateLNKernelReadback TemplateLNKernelSubstitution TemplateLNKernelConversion
  TemplateLNKernelTyping.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require TemplateLNNatShortcut.
From MetaRocq.SafeChecker Require Import TemplateConversionDirectTests.
From MetaRocq.SafeChecker Require TemplateDirectQuotTests.
From MetaRocq.SafeChecker Require TemplateDirectDeclarationTests.
From MetaRocq.SafeChecker Require Import TemplateDirectArityTests TemplateDirectInductive.
From Partial Require Import PFix.
From Partial Require Import Util Partial.
Import ListNotations.

Module R := TemplateLNReadback.
Module C := TemplateLNContexts.
Module V := TemplateLNConversion.
Module L := TemplateLN.
Module I := TemplateLNBinderInference.

Local Definition label := mkBindAnn nAnon Relevant.
Local Definition ty := Ast.tSort Sort.type0.
Local Definition identity := Ast.tLambda label ty (Ast.tRel 0).
Local Definition local_type := TemplateBasicAst.mkdecl label None ty.
Local Definition local_def := TemplateBasicAst.mkdecl label (Some (Ast.tRel 0)) ty.
Local Definition allow (_ : kername) : bool := true.

Example context_read_issues_names_in_dependency_order :
  option_map C.names (R.read_context [local_type; local_def; local_type]) =
    Some [3%positive; 2%positive; 1%positive].
Proof. reflexivity. Qed.

Example context_read_declines_dangling_declaration_type :
  R.read_context [TemplateBasicAst.mkdecl label None (Ast.tRel 0)] = None.
Proof. reflexivity. Qed.

Example compare_batch_beta_with_a_single_contraction :
  V.probe [] allow 2 [local_type] Sort.type1
    (Ast.mkApps (Ast.tLambda label ty identity) [Ast.tRel 0; Ast.tRel 0])
    (Ast.tRel 0) = Some true.
Proof. reflexivity. Qed.

Example compare_zeta_then_an_older_local_definition :
  V.probe [] allow 3 [local_type; local_def; local_type] Sort.type1
    (Ast.tLetIn label (Ast.tRel 1) ty (Ast.tRel 0)) (Ast.tRel 2) = Some true.
Proof. reflexivity. Qed.

Example proof_carrier_uses_the_reference_fallback :
  V.with_fallback [] allow 3 [local_type] Sort.sSProp
    (Ast.mkApps identity [Ast.tRel 0]) (Ast.tRel 0) (p_ret (Some false))
    ↦ Some false.
Proof. apply hasdef_ret. Qed.

Example exhausted_reduction_uses_the_reference_fallback :
  V.with_fallback [] allow 1 [local_type] Sort.type1
    (Ast.mkApps identity [Ast.tRel 0]) (Ast.tRel 0) (p_ret (Some true))
    ↦ Some true.
Proof. apply hasdef_ret. Qed.

Local Definition renamed_label := mkBindAnn (nNamed "renamed"%bs) Relevant.
Local Definition irrelevant_label := mkBindAnn (nNamed "renamed"%bs) Irrelevant.

Example comparison_accepts_renamed_binders_without_reduction :
  V.probe [] allow 0 [] Sort.type1 identity
    (Ast.tLambda renamed_label ty (Ast.tRel 0)) = Some true.
Proof. reflexivity. Qed.

Example comparison_does_not_erase_binder_relevance :
  V.probe [] allow 0 [] Sort.type1 identity
    (Ast.tLambda irrelevant_label ty (Ast.tRel 0)) = None.
Proof. reflexivity. Qed.

Example unrelated_residuals_decline :
  V.probe [] allow 3 [local_type] Sort.type1
    (Ast.tRel 0) (Ast.tSort Sort.type0) = None.
Proof. reflexivity. Qed.

Example positive_probe_can_return_without_forcing_the_fallback :
  V.with_fallback [] allow 2 [local_type] Sort.type1
    (Ast.mkApps identity [Ast.tRel 0]) (Ast.tRel 0) (p_ret (Some false))
    ↦ Some true.
Proof. apply hasdef_ret. Qed.

Local Definition local_identity := TemplateBasicAst.mkdecl label (Some identity)
  (Ast.tProd label ty ty).

Example comparison_exposes_a_local_definition_at_the_head :
  V.probe [] allow 3 [local_identity; local_type] Sort.type1
    (Ast.mkApps (Ast.tRel 0) [Ast.tRel 1]) (Ast.tRel 1) = Some true.
Proof. reflexivity. Qed.

Local Open Scope bs_scope.
Local Definition global_key : kername := (MPfile [], "ln_identity").
Local Definition global_identity relevance : Ast.Env.global_declarations :=
  [(global_key, Ast.Env.ConstantDecl
    {| Ast.Env.cst_type := Ast.tProd label ty ty;
       Ast.Env.cst_body := Some identity;
       Ast.Env.cst_universes := Monomorphic_ctx;
       Ast.Env.cst_relevance := relevance;
       Ast.Env.cst_quot := None;
       Ast.Env.cst_height := 1;
       Ast.Env.cst_abbrev := false; Ast.Env.cst_opaque := false |})].
Local Definition call_identity := Ast.mkApps (Ast.tConst global_key []) [Ast.tRel 0].

Example comparison_exposes_a_global_definition_at_the_head :
  V.probe (global_identity Relevant) allow 3 [local_type] Sort.type1
    call_identity (Ast.tRel 0) = Some true.
Proof. reflexivity. Qed.

Example comparison_preserves_the_supplied_unfolding_policy :
  V.probe (global_identity Relevant) (fun _ => false) 3 [local_type] Sort.type1
    call_identity (Ast.tRel 0) = None.
Proof. reflexivity. Qed.

Example comparison_does_not_unfold_irrelevant_declarations :
  V.probe (global_identity Irrelevant) allow 3 [local_type] Sort.type1
    call_identity (Ast.tRel 0) = None.
Proof. reflexivity. Qed.


(** Only the join's reference calls cross guards. The final comparison
    reduces through the actual LN probe at the inferred carrier. *)
Ltac ln_fixture_split :=
  apply template_split_graph_value; solve_partial_graph.

Ltac ln_fixture_join_returns :=
  cbn [template_join_step];
  repeat (eapply orec_returns_bind;
    [refine (TemplateConversionTwoContextsInferredTotal.o_lift_returns _ _ _ _);
     ln_fixture_split|]; cbv beta iota);
  first [constructor
        | eapply returns_call;
          [unfold graph; apply orec_returns_graph; ln_fixture_join_returns
          | cbn; constructor]].

Ltac ln_fixture_join :=
  unfold template_join_with;
  refine (proj1 (computational_pfix_graph_iff _ _ _) _);
  unfold graph; apply orec_returns_graph; ln_fixture_join_returns.

Local Definition proof_context :=
  let proof := TemplateBasicAst.mkdecl irrelevant_label None (Ast.tRel 0) in
  TemplateBasicAst.mkdecl irrelevant_label None (Ast.tRel 1) ::
  proof :: [TemplateBasicAst.mkdecl label None (Ast.tSort Sort.sSProp)].

Local Definition ln_fixture_run declarations
    (decline : Sort.t -> Ast.term -> Ast.term -> bool) (q : template_split_request)
    : partial (template_split_response q) :=
  match q as request return partial (template_split_response request) with
  | split_compare Γ A s Δ B r t u =>
      if decline s t u then p_ret (Some false)
      else template_split_run declarations template_exact_universes
        (split_compare Γ A s Δ B r t u)
  | split_local req => template_split_run declarations template_exact_universes (split_local req)
  | split_neutral Γ Δ t u => template_split_run declarations template_exact_universes (split_neutral Γ Δ t u)
  end.

Example inferred_comparison_accepts_distinct_proofs_at_a_common_carrier :
  TemplateLNInferenceComparison.infer [] allow 3
    (ln_fixture_run [] (fun sort _ _ => Sort.is_sprop sort)) proof_context (Ast.tRel 0) (Ast.tRel 1) ↦ Some true.
Proof.
  unfold TemplateLNInferenceComparison.infer,
    TemplateLNInferenceComparison.infer_using,
    ln_fixture_run, proof_context.
  eapply hasdef_bind; [ln_fixture_split|].
  eapply hasdef_bind; [ln_fixture_split|].
  eapply hasdef_bind; [ln_fixture_join|].
  eapply hasdef_bind; [ln_fixture_split|].
  apply hasdef_ret.
Qed.


Local Definition eta_context :=
  [TemplateBasicAst.mkdecl label None (Ast.tProd label ty ty)].

Example inferred_comparison_accepts_function_eta_at_a_product :
  TemplateLNInferenceComparison.infer [] allow 0
    (ln_fixture_run [] (fun _ t u => xorb (Ast.isLambda t) (Ast.isLambda u))) eta_context
    (Ast.tLambda label ty (Ast.mkApps (Ast.tRel 1) [Ast.tRel 0])) (Ast.tRel 0) ↦ Some true.
Proof.
  unfold TemplateLNInferenceComparison.infer, TemplateLNInferenceComparison.infer_using,
    ln_fixture_run, eta_context.
  eapply hasdef_bind; [ln_fixture_split|].
  eapply hasdef_bind; [ln_fixture_split|].
  eapply hasdef_bind; [ln_fixture_join|].
  eapply hasdef_bind; [ln_fixture_split|].
  apply hasdef_ret.
Qed.

Local Definition unit_eta_type := Ast.tInd direct_wrapper [].
Local Definition unit_eta_env :=
  [(direct_wrapper.(inductive_mind), Ast.Env.InductiveDecl
    (direct_block BiFinite (direct_ind_body "Unit"%bs Sort.type0 Relevant
      [direct_ctor "unit"%bs (Ast.tRel 0) 0] [])))].
Local Definition unit_eta_context :=
  [Ast.Env.vass label unit_eta_type; Ast.Env.vass label unit_eta_type].

Example inferred_comparison_accepts_distinct_locals_at_a_unit_record :
  TemplateLNInferenceComparison.infer unit_eta_env allow 0
    (ln_fixture_run unit_eta_env
      (fun _ t u => match t, u with Ast.tRel _, Ast.tRel _ => true | _, _ => false end))
    unit_eta_context (Ast.tRel 0) (Ast.tRel 1) ↦ Some true.
Proof.
  unfold TemplateLNInferenceComparison.infer, TemplateLNInferenceComparison.infer_using,
    ln_fixture_run, unit_eta_context.
  eapply hasdef_bind; [ln_fixture_split|].
  eapply hasdef_bind; [ln_fixture_split|].
  eapply hasdef_bind; [ln_fixture_join|].
  eapply hasdef_bind; [ln_fixture_split|].
  apply hasdef_ret.
Qed.

Example record_eta_declines_a_type_with_two_constructors :
  TemplateLNInferenceComparison.record_eta_fields direct_env direct_B direct_true direct_false =
  false.
Proof. reflexivity. Qed.

Local Definition parameterized_eta_type := direct_parameterized_type direct_B.
Local Definition parameterized_eta_context :=
  [Ast.Env.vass label parameterized_eta_type].
Local Definition parameterized_eta_expansion :=
  direct_parameterized_box direct_B (Ast.tProj direct_parameterized_projection (Ast.tRel 0)).

Example inferred_comparison_accepts_parameterized_record_eta :
  TemplateLNInferenceComparison.infer direct_parameterized_env allow 0
    (ln_fixture_run direct_parameterized_env
      (fun _ t u => match t, u with Ast.tRel _, Ast.tApp _ _ => true | _, _ => false end))
    parameterized_eta_context (Ast.tRel 0) parameterized_eta_expansion ↦ Some true.
Proof.
  unfold TemplateLNInferenceComparison.infer, TemplateLNInferenceComparison.infer_using,
    ln_fixture_run, parameterized_eta_context, parameterized_eta_type, parameterized_eta_expansion.
  eapply hasdef_bind; [ln_fixture_split|].
  eapply hasdef_bind; [ln_fixture_split|].
  eapply hasdef_bind; [ln_fixture_join|].
  eapply hasdef_bind; [ln_fixture_split|].
  apply hasdef_ret.
Qed.

Example record_eta_declines_distinct_fields :
  TemplateLNInferenceComparison.record_eta_fields direct_parameterized_env
    parameterized_eta_type (direct_parameterized_box direct_B direct_true)
    (direct_parameterized_box direct_B direct_false) = false.
Proof. reflexivity. Qed.

Example inferred_comparison_accepts_a_global_beta_redex :
  TemplateLNInferenceComparison.infer_completed (global_identity Relevant)
    template_exact_universes allow 3 [local_type] call_identity (Ast.tRel 0)
    ↦ Some true.
Proof.
  unfold TemplateLNInferenceComparison.infer_completed, TemplateLNInferenceComparison.infer,
    TemplateLNInferenceComparison.infer_using.
  eapply hasdef_bind; [ln_fixture_split|].
  eapply hasdef_bind; [ln_fixture_split|].
  eapply hasdef_bind; [ln_fixture_join|].
  eapply hasdef_bind; [ln_fixture_split|].
  apply hasdef_ret.
Qed.


Example inferred_comparison_uses_reference_for_distinct_residuals :
  TemplateLNInferenceComparison.infer_completed [] template_exact_universes
    allow 3 [local_type; local_type] (Ast.tRel 0) (Ast.tRel 1) ↦ Some false.
Proof.
  unfold TemplateLNInferenceComparison.infer_completed, TemplateLNInferenceComparison.infer,
    TemplateLNInferenceComparison.infer_using.
  eapply hasdef_bind; [ln_fixture_split|].
  eapply hasdef_bind; [ln_fixture_split|].
  eapply hasdef_bind; [ln_fixture_join|].
  eapply hasdef_bind; [ln_fixture_split|].
  ln_fixture_split.
Qed.

Example comparison_recovers_spines_created_by_substitution :
  V.probe [] allow 5 [local_type] Sort.type1
    (Ast.mkApps (Ast.tLambda label ty (Ast.mkApps (Ast.tRel 0) [Ast.tRel 1]))
      [Ast.mkApps identity [identity]])
    (Ast.tRel 0) = Some true.
Proof. reflexivity. Qed.

Example atomic_inference_lifts_an_older_dependent_type :
  TemplateLNAtomicInference.infer_template [] (fun _ => true) (fun _ _ => true)
    [local_type; TemplateBasicAst.mkdecl label None (Ast.tRel 0); local_type]
    (Ast.tRel 1) = Some (Ast.tRel 2).
Proof. reflexivity. Qed.

Example atomic_inference_retains_reference_universe_instantiation :
  TemplateLNAtomicInference.infer_template (global_identity Relevant)
    (fun _ => true) (fun _ _ => true) [local_type] (Ast.tConst global_key []) =
    Some (Ast.subst_instance_constr [] (Ast.tProd label ty ty)).
Proof. reflexivity. Qed.

Example atomic_inference_calls_reference_when_instance_check_declines :
  TemplateLNAtomicInference.run (global_identity Relevant) template_exact_universes
    (fun _ => true) (fun _ _ => false)
    (split_local (request_infer [local_type] (Ast.tConst global_key [])))
    ↦ Some (Ast.subst_instance_constr [] (Ast.tProd label ty ty)).
Proof. ln_fixture_split. Qed.

Example comparison_with_atomic_inference_preserves_a_negative_answer :
  TemplateLNInferenceComparison.infer_atomic_completed [] template_exact_universes
    allow 3 (fun _ => true) (fun _ _ => true)
    [local_type; local_type] (Ast.tRel 0) (Ast.tRel 1) ↦ Some false.
Proof.
  unfold TemplateLNInferenceComparison.infer_atomic_completed,
    TemplateLNInferenceComparison.infer_using.
  eapply hasdef_bind with (w := Some ty); [apply hasdef_ret|].
  eapply hasdef_bind with (w := Some ty); [apply hasdef_ret|].
  eapply hasdef_bind; [ln_fixture_join|].
  eapply hasdef_bind; [ln_fixture_split|].
  ln_fixture_split.
Qed.

Example infer_lambda_with_a_dependent_result_type :
  I.infer [] (fun _ => true) (fun _ _ => true) 4 1%positive []
    (L.lam label (L.sort Sort.type0) (L.lam label (L.bvar 0) (L.bvar 0))) =
  Some (L.prod label (L.sort Sort.type0) (L.prod label (L.bvar 0) (L.bvar 1))).
Proof. reflexivity. Qed.

Example infer_dependent_product :
  I.infer [] (fun _ => true) (fun _ _ => true) 3 1%positive []
    (L.prod label (L.sort Sort.type0) (L.bvar 0)) =
  Some (L.sort (Sort.sort_of_product (Sort.super Sort.type0) Sort.type0)).
Proof. reflexivity. Qed.

Example binder_inference_declines_a_dangling_body_index :
  I.infer [] (fun _ => true) (fun _ _ => true) 3 1%positive []
    (L.lam label (L.sort Sort.type0) (L.bvar 1)) = None.
Proof. reflexivity. Qed.

Example binder_inference_declines_a_wrong_relevance :
  I.infer [] (fun _ => true) (fun _ _ => true) 3 1%positive []
    (L.lam (mkBindAnn nAnon Irrelevant) (L.sort Sort.type0) (L.bvar 0)) = None.
Proof. reflexivity. Qed.

Example binder_inference_declines_when_out_of_fuel :
  I.infer [] (fun _ => true) (fun _ _ => true) 1 1%positive []
    (L.lam label (L.sort Sort.type0) (L.bvar 0)) = None.
Proof. reflexivity. Qed.

Module K := TemplateLNConstantCheck.

Local Definition always_sort (_ : sort) := true.
Local Definition always_instance (_ : universes_decl) (_ : Instance.t) := true.

Local Definition dependent_identity_ty :=
  Ast.tProd label ty (Ast.tProd label (Ast.tRel 0) (Ast.tRel 1)).
Local Definition dependent_identity :=
  Ast.tLambda label ty (Ast.tLambda label (Ast.tRel 0) (Ast.tRel 0)).

Example binder_inference_declines_an_argument_at_the_wrong_universe :
  I.infer_template [] always_sort always_instance 5 [local_type;
    TemplateBasicAst.mkdecl label None ty]
    (Ast.mkApps dependent_identity [ty; Ast.tRel 0]) = None.
Proof. reflexivity. Qed.

Example binder_inference_checks_a_whole_dependent_application_spine :
  I.infer_template [] always_sort always_instance 5
    [TemplateBasicAst.mkdecl label None (Ast.tRel 0); local_type]
    (Ast.mkApps dependent_identity [Ast.tRel 1; Ast.tRel 0]) = Some (Ast.tRel 1).
Proof. reflexivity. Qed.

Local Definition product_alias_key : kername := (MPfile [], "ln_product_alias").
Local Definition product_alias_sort :=
  Sort.sort_of_product (Sort.super Sort.type0) (Sort.super Sort.type0).
Local Definition product_alias height : Ast.Env.global_declarations :=
  [(product_alias_key, Ast.Env.ConstantDecl
    {| Ast.Env.cst_type := Ast.tSort product_alias_sort;
       Ast.Env.cst_body := Some (Ast.tProd label ty ty);
       Ast.Env.cst_universes := Monomorphic_ctx;
       Ast.Env.cst_relevance := Relevant;
       Ast.Env.cst_quot := None;
       Ast.Env.cst_height := height;
       Ast.Env.cst_abbrev := false; Ast.Env.cst_opaque := false |})].
Local Definition aliased_function_context :=
  [TemplateBasicAst.mkdecl label None (Ast.tConst product_alias_key []); local_type].
Local Definition aliased_function_application := Ast.mkApps (Ast.tRel 0) [Ast.tRel 1].

Example binder_inference_exposes_a_transparent_function_type :
  I.infer_template (product_alias 1) always_sort always_instance 5
    aliased_function_context aliased_function_application =
  Some (Ast.subst_instance_constr [] ty).
Proof. reflexivity. Qed.

Example binder_inference_defers_a_zero_height_function_type :
  I.infer_template (product_alias 0) always_sort always_instance 5
    aliased_function_context aliased_function_application = None.
Proof. reflexivity. Qed.

Example reduction_cache_distinguishes_reused_local_names :
  let input := L.fvar 1%positive in
  let local value := [C.Decl 1%positive label (Some value) (L.sort Sort.type1)] in
  let left := local (L.sort Sort.type0) in
  let right := local (L.sort Sort.type1) in
  let '(_, cached) := I.reduce_cached [] left input I.empty_reduction_cache in
  fst (I.reduce_cached [] right input cached) = Some (L.sort Sort.type1).
Proof. reflexivity. Qed.

Example reduction_cache_reuses_a_successful_reduction :
  let input := L.fvar 1%positive in
  let delta := [C.Decl 1%positive label (Some (L.sort Sort.type0)) (L.sort Sort.type1)] in
  let '(answer, cached) := I.reduce_cached [] delta input I.empty_reduction_cache in
  I.reduce_cached [] delta input cached = (answer, cached).
Proof. reflexivity. Qed.

Example binder_checking_compares_a_transparent_type_alias :
  I.check_template (product_alias 1) always_sort always_instance 5
    [local_type] identity (Ast.tConst product_alias_key []) =
  match Ast.subst_instance_constr [] (Ast.tSort product_alias_sort) with
  | Ast.tSort s => Some s
  | _ => None
  end.
Proof. reflexivity. Qed.

Example binder_checking_defers_a_zero_height_type_alias :
  I.check_template (product_alias 0) always_sort always_instance 5
    [local_type] identity (Ast.tConst product_alias_key []) = None.
Proof. reflexivity. Qed.

Local Definition parameterized_record_type :=
  Ast.mkApps (Ast.tInd direct_parameterized_record []) [Ast.tRel 0].
Local Definition parameterized_record_context :=
  [TemplateBasicAst.mkdecl label None parameterized_record_type; local_type].

Example binder_inference_instantiates_a_dependent_projection_type :
  I.infer_template direct_parameterized_env always_sort always_instance 5
    parameterized_record_context
    (Ast.tProj direct_parameterized_projection (Ast.tRel 0)) = Some (Ast.tRel 1).
Proof. reflexivity. Qed.

Example binder_inference_declines_the_wrong_projection_parameter_count :
  I.infer_template direct_parameterized_env always_sort always_instance 5
    parameterized_record_context
    (Ast.tProj (mkProjection direct_parameterized_record 0 0) (Ast.tRel 0)) = None.
Proof. reflexivity. Qed.

Local Definition projected_identity :=
  Ast.tProj direct_parameterized_projection
    (Ast.mkApps (Ast.tConstruct direct_parameterized_record 0 []) [ty; Ast.tRel 0]).

Example comparison_selects_field_after_record_parameter :
  V.probe direct_parameterized_env allow 2 [local_type] Sort.type1
    projected_identity (Ast.tRel 0) = Some true.
Proof. reflexivity. Qed.

Example comparison_declines_an_out_of_bounds_projection :
  V.probe direct_parameterized_env allow 2 [local_type] Sort.type1
    (Ast.tProj (mkProjection direct_parameterized_record 1 1)
      (Ast.mkApps (Ast.tConstruct direct_parameterized_record 0 []) [ty; Ast.tRel 0]))
    (Ast.tRel 0) = None.
Proof. reflexivity. Qed.

Example comparison_exposes_a_local_record_before_selecting_its_field :
  V.probe direct_parameterized_env allow 3
    [TemplateBasicAst.mkdecl label
      (Some (Ast.mkApps (Ast.tConstruct direct_parameterized_record 0 []) [ty; Ast.tRel 0]))
      (Ast.mkApps (Ast.tInd direct_parameterized_record []) [ty]); local_type]
    Sort.type1 (Ast.tProj direct_parameterized_projection (Ast.tRel 0)) (Ast.tRel 1) =
  Some true.
Proof. reflexivity. Qed.

Example comparison_reduces_a_projection_inside_a_projection :
  V.probe direct_parameterized_env allow 3 [] Sort.type0
    (Ast.tProj direct_parameterized_projection
      (Ast.tProj direct_parameterized_projection
        (direct_parameterized_box (direct_parameterized_type direct_B)
          (direct_parameterized_box direct_B direct_true)))) direct_true =
  Some true.
Proof. reflexivity. Qed.

Example comparison_applies_a_projected_function :
  V.probe direct_parameterized_env allow 3 [] Sort.type0
    (Ast.mkApps
      (Ast.tProj direct_parameterized_projection
        (direct_parameterized_box (Ast.tProd label direct_B direct_B)
          (Ast.tLambda label direct_B (Ast.tRel 0))))
      [direct_true]) direct_true =
  Some true.
Proof. reflexivity. Qed.

Local Definition heads_name := mkBindAnn nAnon Relevant.
Local Definition heads_unit := mkInd (MPfile [], "DirectUnit") 0.
Local Definition heads_box := mkInd (MPfile [], "DirectBox") 0.
Local Definition heads_indexed := mkInd (MPfile [], "DirectIndexed") 0.
Local Definition heads_decl (ind : inductive) params indices ctors : Ast.Env.global_decl :=
  Ast.Env.InductiveDecl
    {| Ast.Env.ind_finite := Finite;
       Ast.Env.ind_npars := TemplateConversion.template_assumptions params; Ast.Env.ind_npars_rec := TemplateConversion.template_assumptions params;
       Ast.Env.ind_params := params;
       Ast.Env.ind_bodies :=
         [{| Ast.Env.ind_name := "DirectHead";
             Ast.Env.ind_indices := indices; Ast.Env.ind_sort := Sort.type0;
             Ast.Env.ind_type := TemplateDirectCheck.direct_abstract_type (List.app indices params) (Ast.tSort Sort.type0);
             Ast.Env.ind_kelim := IntoAny; Ast.Env.ind_ctors := ctors;
             Ast.Env.ind_projs := []; Ast.Env.ind_relevance := Relevant |}];
       Ast.Env.ind_universes := Monomorphic_ctx; Ast.Env.ind_variance := None |}.
Local Definition heads_ctor args indices conclusion : Ast.Env.constructor_body :=
  {| Ast.Env.cstr_name := "direct_intro"; Ast.Env.cstr_args := args;
     Ast.Env.cstr_indices := indices; Ast.Env.cstr_type := conclusion;
     Ast.Env.cstr_arity := TemplateConversion.template_assumptions args |}.
Local Definition heads_parameter := Ast.Env.vass heads_name (Ast.tSort Sort.type0).
Local Definition heads_field := Ast.Env.vass heads_name (Ast.tRel 0).
Local Definition heads_declarations :=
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
Local Definition heads_let_parameters :=
  [Ast.Env.vdef heads_name (Ast.tRel 0) (Ast.tSort Sort.type0); heads_parameter].
Local Definition heads_let_declarations :=
  [(heads_box.(inductive_mind), heads_decl heads_box heads_let_parameters []
    [heads_ctor [heads_field] []
      (Ast.tProd heads_name (Ast.tSort Sort.type0)
        (Ast.tLetIn heads_name (Ast.tRel 0) (Ast.tSort Sort.type0)
          (Ast.tProd heads_name (Ast.tRel 0) (Ast.mkApps (Ast.tRel 3) [Ast.tRel 2]))))])].

Example check_accepts_a_renamed_product_binder :
  I.check_template [] always_sort always_instance 4 [] identity
    (Ast.tProd renamed_label ty ty) =
  Some (Sort.sort_of_product (Sort.super Sort.type0) (Sort.super Sort.type0)).
Proof. reflexivity. Qed.

Example infer_saturated_inductive :
  I.infer_template heads_declarations always_sort always_instance 5 []
    (Ast.mkApps (Ast.tInd heads_indexed [])
      [Ast.tInd heads_unit []; Ast.tConstruct heads_unit 0 []]) =
  Some (Ast.tSort (subst_instance_sort [] Sort.type0)).
Proof. reflexivity. Qed.

Example infer_saturated_indexed_constructor :
  I.infer_template heads_declarations always_sort always_instance 5 []
    (Ast.mkApps (Ast.tConstruct heads_indexed 0 [])
      [Ast.tInd heads_unit []; Ast.tConstruct heads_unit 0 []]) =
  Some (Ast.mkApps (Ast.tInd heads_indexed [])
    [Ast.tInd heads_unit []; Ast.tConstruct heads_unit 0 []]).
Proof. reflexivity. Qed.

Example infer_saturated_constructor_checks_dependent_argument :
  I.infer_template heads_declarations always_sort always_instance 5 []
    (Ast.mkApps (Ast.tConstruct heads_box 0 [])
      [Ast.tInd heads_unit []; Ast.tInd heads_unit []]) = None.
Proof. reflexivity. Qed.

Example infer_saturated_constructor_substitutes_telescope_definition :
  I.infer_template (List.app heads_let_declarations heads_declarations)
    always_sort always_instance 5 []
    (Ast.mkApps (Ast.tConstruct heads_box 0 [])
      [Ast.tInd heads_unit []; Ast.tConstruct heads_unit 0 []]) =
  Some (Ast.mkApps (Ast.tInd heads_box []) [Ast.tInd heads_unit []]).
Proof. reflexivity. Qed.

Example binder_inference_checks_a_dependent_let_result :
  I.infer_template [] always_sort always_instance 5 [local_type]
    (Ast.tLetIn label (Ast.tRel 0) ty (Ast.tLambda label (Ast.tRel 0) (Ast.tRel 0))) =
  Some (Ast.tProd label (Ast.tRel 0) (Ast.tRel 1)).
Proof. reflexivity. Qed.

Local Definition constant_fixture body : Ast.Env.constant_body :=
  {| Ast.Env.cst_type := dependent_identity_ty;
     Ast.Env.cst_body := body;
     Ast.Env.cst_universes := Monomorphic_ctx;
     Ast.Env.cst_relevance := Relevant;
     Ast.Env.cst_quot := None;
     Ast.Env.cst_height := 1;
     Ast.Env.cst_abbrev := false; Ast.Env.cst_opaque := false |}.

Example constant_entry_checks_a_dependent_definition :
  K.check_constant [] template_exact_universes always_sort always_instance
    (fun _ _ _ => false) 5 MetaRocq.Common.Environment.Retroknowledge.empty global_key
    (constant_fixture (Some dependent_identity)) ↦
    Some (Sort.sort_of_product (Sort.super Sort.type0)
      (Sort.sort_of_product Sort.type0 Sort.type0)).
Proof. apply hasdef_ret. Qed.

Example constant_entry_falls_back_on_exhaustion :
  K.check_constant [] template_exact_universes always_sort always_instance
    (fun _ _ _ => false) 0 MetaRocq.Common.Environment.Retroknowledge.empty global_key
    (constant_fixture (Some dependent_identity)) =
  direct_constant_declaration [] template_exact_universes always_sort always_instance
    (fun _ _ _ => false) MetaRocq.Common.Environment.Retroknowledge.empty global_key
    (constant_fixture (Some dependent_identity)).
Proof. reflexivity. Qed.

Example constant_entry_falls_back_for_bodyless_declarations :
  K.check_constant [] template_exact_universes always_sort always_instance
    (fun _ _ _ => false) 5 MetaRocq.Common.Environment.Retroknowledge.empty global_key (constant_fixture None) =
  direct_constant_declaration [] template_exact_universes always_sort always_instance
    (fun _ _ _ => false) MetaRocq.Common.Environment.Retroknowledge.empty global_key (constant_fixture None).
Proof. reflexivity. Qed.

Local Definition ln_test_guard : direct_environment_guard := fun _ _ _ _ => false.
Local Definition ln_test_inductive : direct_inductive_worker := fun _ _ _ => p_ret None.
Local Definition ln_test_retro := MetaRocq.Common.Environment.Retroknowledge.empty.
Local Definition ln_test_declaration := Ast.Env.ConstantDecl (constant_fixture (Some dependent_identity)).

Example ln_complete_environment_uses_the_encoded_worker :
  TemplateLNEnvironment.check_environment_complete true ln_test_guard ln_test_inductive =
  TemplateLNEnvironment.check_environment_encoded true ln_test_guard ln_test_inductive.
Proof. reflexivity. Qed.

Example ln_environment_rejects_a_duplicate_declared_name :
  TemplateLNEnvironment.check_declaration true ln_test_guard ln_test_inductive
    8 ContextSet.empty ln_test_retro [(global_key, ln_test_declaration)]
    global_key ln_test_declaration ↦ None.
Proof. apply hasdef_ret. Qed.

From MetaRocq.PCUIC Require Import PCUICNatRegistrationTests.
From MetaRocq.TemplatePCUIC Require Import PCUICNatRegistrationBridgeTests.
From MetaRocq.Common Require Import NatLit.

Definition ln_test_nat := mkInd nr_nat 0.
Definition ln_test_bool := mkInd nr_bool 0.

Example atomic_inference_checks_the_declared_natural_family :
  TemplateLNAtomicInference.infer_template tr_declarations (fun _ => true)
    (fun _ _ => true) [] (Ast.tNat ln_test_nat (NatLit.of_N 42%N)) =
  Some (Ast.tInd ln_test_nat []).
Proof. reflexivity. Qed.

Example atomic_inference_rejects_a_literal_in_a_different_family :
  TemplateLNAtomicInference.infer_template tr_declarations (fun _ => true)
    (fun _ _ => true) [] (Ast.tNat ln_test_bool (NatLit.of_N 42%N)) = None.
Proof. reflexivity. Qed.

Example atomic_inference_checks_a_bare_inductive :
  TemplateLNAtomicInference.infer_template tr_declarations (fun _ => true)
    (fun _ _ => true) [] (Ast.tInd ln_test_nat []) =
  Some (Ast.subst_instance_constr [] (Ast.tSort Sort.type1)).
Proof. vm_compute. reflexivity. Qed.

Example atomic_inference_checks_a_nullary_constructor :
  TemplateLNAtomicInference.infer_template tr_declarations (fun _ => true)
    (fun _ _ => true) [] (Ast.tConstruct ln_test_nat 0 []) =
  Some (Ast.tInd ln_test_nat []).
Proof. vm_compute. reflexivity. Qed.

Example atomic_inference_defers_a_constructor_that_needs_eta_expansion :
  TemplateLNAtomicInference.infer_template tr_declarations (fun _ => true)
    (fun _ _ => true) [] (Ast.tConstruct ln_test_nat 1 []) = None.
Proof. vm_compute. reflexivity. Qed.

Example comparison_exposes_compact_zero :
  V.probe tr_declarations allow 2 [] Sort.type1
    (Ast.tNat ln_test_nat (NatLit.of_N 0%N)) (Ast.tConstruct ln_test_nat 0 [])
  = Some true.
Proof. reflexivity. Qed.

Example comparison_exposes_only_one_successor_of_a_large_literal :
  V.probe tr_declarations allow 2 [] Sort.type1
    (Ast.tNat ln_test_nat (NatLit.of_N 100000%N))
    (Ast.mkApps (Ast.tConstruct ln_test_nat 1 []) [Ast.tNat ln_test_nat (NatLit.of_N 99999%N)])
  = Some true.
Proof. reflexivity. Qed.

Example comparison_declines_to_expose_a_literal_at_sprop :
  V.probe tr_declarations allow 2 [] Sort.sSProp
    (Ast.tNat ln_test_nat (NatLit.of_N 0%N)) (Ast.tConstruct ln_test_nat 0 [])
  = None.
Proof. reflexivity. Qed.

Local Definition sort_alias : kername := (MPfile [], "ln_sort_alias"%bs).
Local Definition sort_alias_declarations height : Ast.Env.global_declarations :=
  [(sort_alias, Ast.Env.ConstantDecl
    {| Ast.Env.cst_type := Ast.tSort (Sort.super Sort.type0);
       Ast.Env.cst_body := Some ty;
       Ast.Env.cst_universes := Monomorphic_ctx;
       Ast.Env.cst_relevance := Relevant;
       Ast.Env.cst_quot := None;
       Ast.Env.cst_height := height;
       Ast.Env.cst_abbrev := false; Ast.Env.cst_opaque := false |})].
Local Definition type_at_sort_alias :=
  TemplateBasicAst.mkdecl label None (Ast.tConst sort_alias []).

Example infer_exposes_a_binder_sort_hidden_by_a_transparent_alias :
  I.infer_template (sort_alias_declarations 1) (fun _ => true) always_instance 8
    [type_at_sort_alias] (Ast.tLambda label (Ast.tRel 0) (Ast.tRel 0))
  = Some (Ast.tProd label (Ast.tRel 0) (Ast.tRel 1)).
Proof. reflexivity. Qed.

Example check_exposes_the_expected_types_sort :
  I.check_template (sort_alias_declarations 1) (fun _ => true) always_instance 8
    [TemplateBasicAst.mkdecl label None (Ast.tRel 0); type_at_sort_alias]
    (Ast.tRel 0) (Ast.tRel 1) =
    match Ast.subst_instance_constr [] ty with
    | Ast.tSort s => Some s
    | _ => None
    end.
Proof. reflexivity. Qed.

Example infer_keeps_the_unfolding_policy_for_sort_aliases :
  I.infer_template (sort_alias_declarations 0) (fun _ => true) always_instance 8
    [type_at_sort_alias] (Ast.tLambda label (Ast.tRel 0) (Ast.tRel 0))
  = None.
Proof. reflexivity. Qed.

From MetaRocq.SafeChecker Require Import TemplateLNRecursiveInference TemplateLNCaseInference TemplateLNClosing TemplateDirectCheck
  TemplateDirectCheckEliminations TemplateDirectConversionModel TemplateConversionBackend
  TemplateConversionCumul TemplateDirectCheckApplication TemplateCaseTyping.
From MetaRocq.UntypedSafeChecker Require Import UntypedOpaqueTests.

Example extension_keeps_names_and_reads_new_definitions_in_the_older_tail :
  R.read_extension 2%positive [C.Decl 1%positive label None (L.sort Sort.type0)]
    [local_def; local_type] =
  Some (4%positive,
    [C.Decl 3%positive label (Some (L.fvar 2%positive)) (L.sort Sort.type0);
     C.Decl 2%positive label None (L.sort Sort.type0);
     C.Decl 1%positive label None (L.sort Sort.type0)]).
Proof. reflexivity. Qed.

Example opening_two_binders_preserves_their_indices_and_older_names :
  L.close_at 0 (TemplateLNClosing.extend_many [3%positive; 2%positive] (fun _ => 0))
    (L.instantiate [L.fvar 3%positive; L.fvar 2%positive]
      (L.app (L.fvar 1%positive) [L.bvar 1; L.bvar 0])) =
  Ast.mkApps (Ast.tRel 2) [Ast.tRel 1; Ast.tRel 0].
Proof. reflexivity. Qed.

Local Definition ln_case_info : case_info :=
  {| ci_ind := direct_bool; ci_npar := 0; ci_relevance := Relevant |}.
Local Definition ln_case_predicate : Ast.predicate Ast.term :=
  {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
     Ast.preturn := direct_B; Ast.pinvert := Some [] |}.
Local Definition ln_case_branch value : Ast.branch Ast.term :=
  {| Ast.bcontext := []; Ast.bbody := value |}.
Local Definition ln_case branches :=
  Ast.tCase ln_case_info ln_case_predicate direct_true branches.

Ltac ln_case_fixture :=
  cbn beta iota zeta delta [TemplateLNCaseInference.infer TemplateLNCaseInference.infer_with_guard
    TemplateLNCaseInference.case_body TemplateLNCaseInference.check_sorted
    TemplateLNCaseInference.infer_with_retry TemplateLNCaseInference.infer_open_in_context
    TemplateLNCaseInference.infer_case TemplateLNCaseInference.infer_open_step TemplateLNCaseInference.infer_child
    TemplateLNCaseInference.infer_here TemplateLNCaseInference.infer_branch
    TemplateLNCaseInference.argument TemplateLNCaseInference.branch
    TemplateLNCaseInference.read_branch_context ln_case ln_case_info
    ln_case_predicate ln_case_branch direct_case direct_case_branches direct_lambda direct_let
    TemplateLNCaseInference.infer_application TemplateLNCaseInference.infer_checked_spine
    TemplateLNCaseInference.inferred_argument TemplateLNCaseInference.infer_local_spine
    TemplateLNCaseInference.infer_relative
    template_direct_infer_terms template_direct_infer direct_check_with
    direct_spine direct_apply direct_application direct_product_view Ast.isApp
    TemplateLNRecursiveInference.infer TemplateLNCaseInference.infer_block
    TemplateLNCaseInference.recursive_callbacks
    direct_recursive direct_recursive_types direct_recursive_bodies direct_recursive_definitions
    TemplateBasicAst.dtype TemplateBasicAst.dname TemplateBasicAst.dbody Ast.mkApps
    Ast.Env.ind_universes Ast.Env.ind_npars Ast.Env.ind_ctors Ast.Env.ind_indices
    Ast.Env.ind_relevance
    ci_ind ci_npar ci_relevance Ast.puinst Ast.pparams Ast.pcontext Ast.preturn
    Ast.pinvert Ast.bcontext Ast.bbody List.map List.app List.existsb orb fst snd
    TemplateLNReadback.read_context_from TemplateLNReadback.read_extension];
  first
  [ apply hasdef_ret
  | lazymatch goal with
    | |- TemplateLNCaseInference.infer_branch _ _ _ _ _ ↦ _ =>
        unfold TemplateLNCaseInference.infer_branch; ln_case_fixture
    | |- TemplateLNCaseInference.infer_open _ _ _ _ _ _ 0 _ _ _ _ ↦ _ =>
        rewrite TemplateLNCaseInference.infer_open_zero; apply hasdef_ret
    | |- TemplateLNCaseInference.infer_open _ _ _ _ _ _ (S _) _ _ _ _ ↦ _ =>
        rewrite TemplateLNCaseInference.infer_open_next; ln_case_fixture
    | |- template_direct_infer_terms _ _ _ _ _ ?raw _ ↦ _ =>
        let shape := eval hnf in raw in
        progress change raw with shape; ln_case_fixture
    | |- direct_bind _ _ ↦ _ =>
        unfold direct_bind; eapply hasdef_bind;
          [ln_case_fixture| cbv beta iota; ln_case_fixture]
    | |- p_bind _ _ ↦ _ => eapply hasdef_bind; [ln_case_fixture|cbv beta iota; ln_case_fixture]
    | |- TemplateLNCaseInference.infer_block _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ _ =>
        unfold TemplateLNCaseInference.infer_block; ln_case_fixture
    | |- direct_recursive _ _ _ _ _ _ _ ↦ _ => unfold direct_recursive; ln_case_fixture
    | |- context [template_fix_context ?ds] =>
        let computed := eval vm_compute in (template_fix_context ds) in
        progress change (template_fix_context ds) with computed; ln_case_fixture
    | |- direct_arguments ?ds ?u ?ctx ?telescope ?subs ?inputs ↦ _ =>
        let reduced := eval vm_compute in telescope in
        change telescope with reduced; cbn [direct_arguments]; ln_case_fixture
    | |- match ?x with Some _ => _ | None => _ end ↦ _ =>
        let reduced := eval vm_compute in x in
        progress change x with reduced; cbv beta iota; ln_case_fixture
    | |- context [TemplateLN.close ?assign ?raw] =>
        let closed := eval vm_compute in (TemplateLN.close assign raw) in
        progress change (TemplateLN.close assign raw) with closed;
        cbv beta iota; ln_case_fixture
    | |- @direct_apply _ _ _ _ _ _ _ ↦ _ => unfold direct_apply; ln_case_fixture
    | |- @direct_application _ _ _ _ _ _ ↦ _ => unfold direct_application; ln_case_fixture
    | |- @direct_product_view _ _ _ _ _ ↦ _ => unfold direct_product_view; ln_case_fixture
    | |- direct_product _ _ _ _ _ _ _ ↦ _ => unfold direct_product; ln_case_fixture
    | |- direct_projection _ _ _ _ _ _ ↦ _ => unfold direct_projection; ln_case_fixture
    | |- direct_lambda _ _ _ _ _ _ _ ↦ _ => unfold direct_lambda; ln_case_fixture
    | |- direct_let _ _ _ _ _ _ _ _ _ ↦ _ => unfold direct_let; ln_case_fixture
    | |- TemplateLNConstantCheck.check_inferred_body _ _ _ _ _ _ _ _ ↦ _ =>
        unfold TemplateLNConstantCheck.check_inferred_body,
          TemplateLNCaseInference.check_inferred; ln_case_fixture
    | |- TemplateLNCaseInference.infer_with_retry _ _ _ _ _ _ _ _ ↦ _ =>
        unfold TemplateLNCaseInference.infer_with_retry; ln_case_fixture
    | |- TemplateLNCaseInference.infer_open_in_context _ _ _ _ _ _ _ _ ↦ _ =>
        unfold TemplateLNCaseInference.infer_open_in_context; ln_case_fixture
    | |- direct_sort _ _ _ _ ↦ _ => unfold direct_sort; ln_case_fixture
    | |- TemplateLNCaseInference.check_let _ _ _ _ _ _ _ _ _ _ _ _ ↦ _ =>
        unfold TemplateLNCaseInference.check_let; ln_case_fixture
    | |- TemplateLNCaseInference.check_lambda _ _ _ _ _ _ _ _ _ _ _ ↦ _ =>
        unfold TemplateLNCaseInference.check_lambda; ln_case_fixture
    | |- TemplateLNCaseInference.check_sorted _ _ _ _ _ _ _ _ _ ↦ _ =>
        unfold TemplateLNCaseInference.check_sorted; ln_case_fixture
    | |- TemplateLNCaseInference.check_binders _ _ _ _ _ _ _ _ _ _ ↦ _ =>
        cbn [TemplateLNCaseInference.check_binders]; ln_case_fixture
    | |- TemplateLNCaseInference.check_by_inference _ _ _ _ _ _ _ _ _ ↦ _ =>
        unfold TemplateLNCaseInference.check_by_inference; ln_case_fixture
    | |- direct_check_let _ _ _ _ _ _ _ _ _ _ ↦ _ =>
        unfold direct_check_let; ln_case_fixture
    | |- direct_check_lambda _ _ _ _ _ _ _ _ _ ↦ _ =>
        unfold direct_check_lambda; ln_case_fixture
    | |- @infer_template_backend_conversion ?ds ?universes ?backend ?ctx ?left ?right ↦ ?result =>
        change (@UntypedNativeBytes.native_opaque_conversion ds universes backend ctx left right ↦ result);
        test_opaque_delta_step
    | |- direct_check_with _ _ _ _ _ _ _ ↦ _ => unfold direct_check_with; ln_case_fixture
    | |- direct_check _ _ _ _ _ ↦ _ => unfold direct_check; ln_case_fixture
    | |- direct_head _ _ _ _ ↦ _ =>
        unfold direct_head, template_backend_run; cbn [template_completed_backend template_reference_backend template_split_execute];
        ln_fixture_split
    | |- direct_backend_cumul _ _ _ _ _ ↦ _ =>
        unfold direct_backend_cumul;
        lazymatch goal with
        | |- (if ?equal then _ else _) ↦ _ =>
          let decision := eval vm_compute in equal in
          let equation := fresh "equal_types" in
          assert (equation : equal = decision) by (vm_compute; reflexivity);
          rewrite equation; clear equation
        end;
        unfold template_cumul_policy_with;
        first [apply hasdef_ret
        | refine (proj1 (computational_pfix_graph_iff _ _ _) _);
          unfold graph; apply orec_returns_graph;
          cbn [template_cumul_policy_step];
          eapply orec_returns_bind;
          [ refine (TemplateConversionTwoContextsInferredTotal.o_lift_returns _ _ _ _);
            unfold template_cumul_conv, direct_cumul_run; ln_case_fixture
          | cbv beta iota; constructor ]]
    | |- context [template_inductive ?ds ?ind] =>
        let found := eval vm_compute in (template_inductive ds ind) in
        progress change (template_inductive ds ind) with found; ln_case_fixture
    | |- context [template_predicate_context ?ci ?md ?id ?p] =>
        let found := eval vm_compute in (template_predicate_context ci md id p) in
        progress change (template_predicate_context ci md id p) with found; ln_case_fixture
    | |- context [template_branch_application ?ci ?md ?id ?p ?cd ?k ?names] =>
        let found := eval vm_compute in (template_branch_application ci md id p cd k names) in
        progress change (template_branch_application ci md id p cd k names) with found;
        ln_case_fixture
    | |- (if ?b then _ else _) ↦ _ =>
        let decision := eval vm_compute in b in
        progress change b with decision; cbv beta iota; ln_case_fixture
    | |- context [if ?b then _ else _] =>
        let decision := eval vm_compute in b in
        progress change b with decision; cbv beta iota; ln_case_fixture
    end ].

Example case_inference_checks_the_original_motive_and_both_branches :
  TemplateLNCaseInference.infer direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 8 []
    (ln_case [ln_case_branch direct_false; ln_case_branch direct_true]) ↦
  Some (Ast.mkApps (Ast.tLambda label direct_B direct_B) [direct_true]).
Proof. Timeout 15 ln_case_fixture. Qed.

Example case_inference_declines_a_missing_branch :
  TemplateLNCaseInference.infer direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 8 []
    (ln_case [ln_case_branch direct_false]) ↦ None.
Proof. Timeout 15 ln_case_fixture. Qed.

Example case_inference_declines_an_irrelevant_case_before_checking_its_scrutinee :
  TemplateLNCaseInference.infer direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 8 []
    (Ast.tCase {| ci_ind := direct_bool; ci_npar := 0; ci_relevance := Irrelevant |}
      ln_case_predicate (Ast.tRel 100) []) ↦ None.
Proof. apply hasdef_ret. Qed.

Example case_constant_checks_without_using_the_fallback :
  TemplateLNConstantCheck.check_elimination_body direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance (fun _ _ _ => false) 8 Relevant direct_B
    (ln_case [ln_case_branch direct_false; ln_case_branch direct_true])
    (fun _ => p_ret None) ↦
  match Ast.subst_instance_constr [] (Ast.tSort Sort.type0) with
  | Ast.tSort s => Some s
  | _ => None
  end.
Proof.
  unfold TemplateLNConstantCheck.check_elimination_body, TemplateLNConstantCheck.check_body_attempt,
    TemplateLNCaseInference.check_with_guard, TemplateLNCaseInference.check_inferred.
  Timeout 20 ln_case_fixture.
Qed.

Example case_inference_checks_a_case_under_a_lambda :
  TemplateLNCaseInference.infer direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 8 []
    (Ast.tLambda label direct_B
      (Ast.tCase ln_case_info ln_case_predicate (Ast.tRel 0)
        [ln_case_branch direct_false; ln_case_branch direct_true])) ↦
  Some (Ast.tProd label direct_B
    (Ast.mkApps (Ast.tLambda label direct_B direct_B) [Ast.tRel 0])).
Proof. unfold direct_lambda. Timeout 20 ln_case_fixture. Qed.

Example case_inference_checks_a_case_under_a_let :
  TemplateLNCaseInference.infer direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 8 []
    (Ast.tLetIn label direct_true direct_B
      (Ast.tCase ln_case_info ln_case_predicate (Ast.tRel 0)
        [ln_case_branch direct_false; ln_case_branch direct_true])) ↦
  Some (Ast.subst [direct_true] 0
    (Ast.mkApps (Ast.tLambda label direct_B direct_B) [Ast.tRel 0])).
Proof. Timeout 20 ln_case_fixture. Qed.

Local Definition ln_nested_case :=
  ln_case [ln_case_branch (ln_case [ln_case_branch direct_false; ln_case_branch direct_true]);
           ln_case_branch direct_true].

Example case_inference_checks_nested_branches :
  TemplateLNCaseInference.infer direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 2 [] ln_nested_case ↦
  Some (Ast.mkApps (Ast.tLambda label direct_B direct_B) [direct_true]).
Proof. unfold ln_nested_case. Timeout 20 ln_case_fixture. Qed.

Example case_inference_declines_when_a_branch_exhausts_the_budget :
  TemplateLNCaseInference.infer direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 1 [] ln_nested_case ↦ None.
Proof. unfold ln_nested_case. Timeout 20 ln_case_fixture. Qed.

Local Definition ln_boolean_function := Ast.tProd label direct_B direct_B.
Local Definition ln_recursive_identity : TemplateBasicAst.def Ast.term :=
  {| TemplateBasicAst.dname := label;
     TemplateBasicAst.dtype := ln_boolean_function;
     TemplateBasicAst.dbody := Ast.tLambda label direct_B (Ast.tRel 0);
     TemplateBasicAst.rarg := 0 |}.

Local Definition ln_recursive_with guard raw :=
  TemplateLNRecursiveInference.infer direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 8 guard [] raw.

(** The fixture oracle exercises dispatch. The soundness theorem requires
    [direct_recursive_guard_spec] of the caller's actual guard. *)
Example recursive_inference_checks_the_original_signature_and_body :
  ln_recursive_with (fun kind _ _ => negb kind)
    (Ast.tFix [ln_recursive_identity] 0) ↦ Some ln_boolean_function.
Proof.
  unfold ln_recursive_with, ln_recursive_identity, ln_boolean_function.
  Timeout 20 ln_case_fixture.
Qed.

Example recursive_inference_respects_a_guard_decline :
  ln_recursive_with (fun _ _ _ => false)
    (Ast.tFix [ln_recursive_identity] 0) ↦ None.
Proof.
  unfold ln_recursive_with, ln_recursive_identity, ln_boolean_function.
  Timeout 20 ln_case_fixture.
Qed.

Example recursive_inference_passes_the_cofix_flag :
  ln_recursive_with (fun kind _ _ => kind)
    (Ast.tCoFix [ln_recursive_identity] 0) ↦ Some ln_boolean_function.
Proof.
  unfold ln_recursive_with, ln_recursive_identity, ln_boolean_function.
  Timeout 20 ln_case_fixture.
Qed.

Local Definition ln_recursive_call : TemplateBasicAst.def Ast.term :=
  {| TemplateBasicAst.dname := label;
     TemplateBasicAst.dtype := ln_boolean_function;
     TemplateBasicAst.dbody :=
       Ast.tLambda label direct_B (Ast.mkApps (Ast.tRel 1) [Ast.tRel 0]);
     TemplateBasicAst.rarg := 0 |}.

Example recursive_inference_checks_a_call_in_the_extended_context :
  ln_recursive_with (fun _ _ _ => true)
    (Ast.tFix [ln_recursive_call] 0) ↦ Some ln_boolean_function.
Proof.
  unfold ln_recursive_with, ln_recursive_call, ln_boolean_function.
  Timeout 20 ln_case_fixture.
Qed.

Example recursive_inference_declines_a_missing_definition_index :
  ln_recursive_with (fun _ _ _ => true)
    (Ast.tFix [ln_recursive_identity] 1) ↦ None.
Proof.
  unfold ln_recursive_with, ln_recursive_identity, ln_boolean_function.
  Timeout 20 ln_case_fixture.
Qed.

Local Definition ln_case_argument :=
  Ast.tApp (Ast.tLambda label direct_B (Ast.tRel 0)) [ln_nested_case].

Example case_inference_checks_a_case_in_a_branch_application :
  TemplateLNCaseInference.infer direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 4 []
    (ln_case [ln_case_branch ln_case_argument; ln_case_branch direct_true])
    ↦ Some (Ast.mkApps (Ast.tLambda label direct_B direct_B) [direct_true]).
Proof. unfold ln_case_argument, ln_nested_case. Timeout 20 ln_case_fixture. Qed.

Example case_inference_declines_a_noncanonical_branch_application :
  TemplateLNCaseInference.infer direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 4 []
    (ln_case [ln_case_branch (Ast.tApp ln_case_argument [direct_true]);
      ln_case_branch direct_true]) ↦ None.
Proof. unfold ln_case_argument, ln_nested_case. Timeout 20 ln_case_fixture. Qed.

Local Definition ln_recursive_with_nested_block : TemplateBasicAst.def Ast.term :=
  {| TemplateBasicAst.dname := label;
     TemplateBasicAst.dtype := ln_boolean_function;
     TemplateBasicAst.dbody := Ast.tLambda label direct_B
       (Ast.mkApps (Ast.tFix [ln_recursive_identity] 0) [Ast.tRel 0]);
     TemplateBasicAst.rarg := 0 |}.

Example recursive_inference_checks_a_nested_fix_in_its_original_context :
  ln_recursive_with (fun kind ctx _ =>
    andb (negb kind) (orb (Nat.eqb (length ctx) 0) (Nat.eqb (length ctx) 2)))
    (Ast.tFix [ln_recursive_with_nested_block] 0) ↦ Some ln_boolean_function.
Proof.
  unfold ln_recursive_with, ln_recursive_with_nested_block, ln_recursive_identity,
    ln_boolean_function.
  Timeout 20 ln_case_fixture.
Qed.

Example recursive_inference_respects_a_nested_guard_decline :
  ln_recursive_with (fun _ ctx _ => Nat.eqb (length ctx) 0)
    (Ast.tFix [ln_recursive_with_nested_block] 0) ↦ None.
Proof.
  unfold ln_recursive_with, ln_recursive_with_nested_block, ln_recursive_identity,
    ln_boolean_function.
  Timeout 20 ln_case_fixture.
Qed.

Local Definition ln_case_type :=
  Ast.tCase ln_case_info
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := Ast.tSort Sort.type0; Ast.pinvert := Some [] |}
    direct_true [ln_case_branch direct_B; ln_case_branch direct_B].

Example bounded_inference_checks_a_product_with_a_case_codomain :
  TemplateLNCaseInference.infer_open direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 8 None 2
    (Ast.tProd label direct_B ln_case_type) [] 1%positive [] ↦
  Some (Ast.tSort (Sort.sort_of_product (subst_instance_sort [] Sort.type0) Sort.type0)).
Proof. unfold ln_case_type. Timeout 20 ln_case_fixture. Qed.

Local Definition ln_case_record :=
  Ast.tCase ln_case_info
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := direct_parameterized_type direct_B; Ast.pinvert := Some [] |}
    direct_true
    [ln_case_branch (direct_parameterized_box direct_B direct_true);
     ln_case_branch (direct_parameterized_box direct_B direct_false)].

Example bounded_inference_checks_a_projection_of_a_case :
  TemplateLNCaseInference.infer_open
    direct_parameterized_env template_exact_universes
    (backend := template_completed_backend direct_parameterized_env template_exact_universes)
    (fun _ => true) always_instance 8 None 2
    (Ast.tProj direct_parameterized_projection ln_case_record) [] 1%positive []
  ↦ Some direct_B.
Proof. unfold ln_case_record. Timeout 20 ln_case_fixture. Qed.

Example case_constant_checks_against_a_case_type :
  TemplateLNConstantCheck.check_elimination_body direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance (fun _ _ _ => false) 8 Relevant ln_case_type
    (ln_case [ln_case_branch direct_false; ln_case_branch direct_true])
    (fun _ => p_ret None) ↦ Some Sort.type0.
Proof.
  unfold ln_case_type, TemplateLNConstantCheck.check_elimination_body,
    TemplateLNConstantCheck.check_body_attempt, TemplateLNCaseInference.check_with_guard,
    TemplateLNCaseInference.check_inferred.
  Timeout 30 ln_case_fixture.
Qed.

Example constant_projection_checks_a_case_receiver :
  TemplateLNConstantCheck.check_elimination_body direct_parameterized_env
    template_exact_universes
    (backend := template_completed_backend direct_parameterized_env template_exact_universes)
    (fun _ => true) always_instance (fun _ _ _ => false) 8 Relevant direct_B
    (Ast.tProj direct_parameterized_projection ln_case_record)
    (fun _ => p_ret None) ↦ Some (subst_instance_sort [] Sort.type0).
Proof.
  unfold ln_case_record, TemplateLNConstantCheck.check_elimination_body,
    TemplateLNConstantCheck.check_body_attempt, TemplateLNCaseInference.check_inferred.
  Timeout 25 ln_case_fixture.
Qed.


Local Definition ln_case_with_recursive_branch :=
  ln_case [ln_case_branch (Ast.tApp (Ast.tFix [ln_recursive_identity] 0) [direct_true]);
    ln_case_branch direct_false].

Local Definition ln_check_case_with_recursive_branch guard fallback :=
  TemplateLNConstantCheck.check_elimination_body direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance guard 8 Relevant direct_B
    ln_case_with_recursive_branch fallback.

Example case_constant_checks_a_nested_fix_with_the_supplied_guard :
  ln_check_case_with_recursive_branch
    (fun kind ctx _ => andb (negb kind) (Nat.eqb (length ctx) 0))
    (fun _ => p_ret None) ↦ Some (subst_instance_sort [] Sort.type0).
Proof.
  unfold ln_check_case_with_recursive_branch, ln_case_with_recursive_branch,
    ln_recursive_identity, ln_boolean_function,
    TemplateLNConstantCheck.check_elimination_body, TemplateLNConstantCheck.check_body_attempt,
    TemplateLNCaseInference.check_with_guard, TemplateLNCaseInference.check_inferred.
  Timeout 20 ln_case_fixture.
Qed.

Example case_constant_calls_the_reference_after_a_nested_guard_decline :
  ln_check_case_with_recursive_branch
    (fun _ _ _ => false) (fun _ => p_ret (Some Sort.type0)) ↦ Some Sort.type0.
Proof.
  unfold ln_check_case_with_recursive_branch, ln_case_with_recursive_branch,
    ln_recursive_identity, ln_boolean_function,
    TemplateLNConstantCheck.check_elimination_body, TemplateLNConstantCheck.check_body_attempt,
    TemplateLNCaseInference.check_with_guard, TemplateLNCaseInference.check_inferred.
  Timeout 20 ln_case_fixture.
Qed.

Example constant_application_checks_its_recursive_head_with_the_supplied_guard :
  TemplateLNConstantCheck.check_elimination_body direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance
    (fun kind ctx _ => andb (negb kind) (Nat.eqb (length ctx) 0)) 8 Relevant direct_B
    (Ast.tApp (Ast.tFix [ln_recursive_identity] 0) [direct_true])
    (fun _ => p_ret None) ↦ Some (subst_instance_sort [] Sort.type0).
Proof.
  unfold ln_recursive_identity, ln_boolean_function,
    TemplateLNConstantCheck.check_elimination_body, TemplateLNConstantCheck.check_body_attempt,
    TemplateLNCaseInference.check_inferred.
  Timeout 20 ln_case_fixture.
Qed.

Example constant_lambda_checks_an_application_with_a_recursive_head :
  TemplateLNConstantCheck.check_elimination_body direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance
    (fun kind ctx _ => andb (negb kind) (Nat.eqb (length ctx) 1)) 8 Relevant ln_boolean_function
    (Ast.tLambda label direct_B (Ast.tApp (Ast.tFix [ln_recursive_identity] 0) [Ast.tRel 0]))
    (fun _ => p_ret None) ↦
  Some (Sort.sort_of_product (subst_instance_sort [] Sort.type0)
    (subst_instance_sort [] Sort.type0)).
Proof.
  unfold ln_recursive_identity, ln_boolean_function,
    TemplateLNConstantCheck.check_elimination_body, TemplateLNConstantCheck.check_body_attempt.
  Timeout 20 ln_case_fixture.
Qed.

Example bidirectional_lambda_checks_the_body_against_the_declared_codomain :
  TemplateLNCaseInference.check_lambda direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 8 None [] label direct_B (Ast.tRel 0)
    (Ast.tProd label direct_B (Ast.tLetIn label direct_true direct_B direct_B))
  ↦ Some (Sort.sort_of_product (subst_instance_sort [] Sort.type0) (subst_instance_sort [] Sort.type0)).
Proof.
  unfold TemplateLNCaseInference.check_lambda.
  ln_case_fixture.
Qed.

Example bidirectional_let_checks_the_body_in_the_original_definition_context :
  TemplateLNConstantCheck.check_elimination_body direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance
    (fun kind ctx _ => andb (negb kind)
      (match ctx with
       | [{| TemplateBasicAst.decl_body := Some _ |}] => true
       | _ => false
       end))
    8 Relevant direct_B
    (Ast.tLetIn label direct_true direct_B
      (Ast.tApp (Ast.tFix [ln_recursive_identity] 0) [Ast.tRel 0]))
    (fun _ => p_ret None) ↦ Some (subst_instance_sort [] Sort.type0).
Proof.
  unfold ln_recursive_identity, ln_boolean_function,
    TemplateLNConstantCheck.check_elimination_body, TemplateLNConstantCheck.check_body_attempt.
  Timeout 20 ln_case_fixture.
Qed.

Example bidirectional_checking_descends_through_nested_lambdas_and_a_let :
  TemplateLNCaseInference.check_lambda direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 8
    (Some (fun kind ctx _ => andb (negb kind)
      (match ctx with
       | [_; {| TemplateBasicAst.decl_body := Some _ |}; _] => true
       | _ => false
       end))) [] label direct_B
    (Ast.tLetIn label (Ast.tRel 0) direct_B (Ast.tLambda label direct_B
      (Ast.tApp (Ast.tFix [ln_recursive_identity] 0) [Ast.tRel 0])))
    (Ast.tProd label direct_B ln_boolean_function) ↦
  let s := subst_instance_sort [] Sort.type0 in
  Some (Sort.sort_of_product s (Sort.sort_of_product s s)).
Proof.
  unfold ln_recursive_identity, ln_boolean_function,
    TemplateLNCaseInference.check_lambda.
  Timeout 25 ln_case_fixture.
Qed.

Example bidirectional_lambda_checks_a_variable_bound_at_a_case_type :
  TemplateLNCaseInference.check_lambda direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 8 None [] label ln_case_type
    (Ast.tRel 0) ln_boolean_function ↦
  Some (Sort.sort_of_product (subst_instance_sort [] Sort.type0)
    (subst_instance_sort [] Sort.type0)).
Proof.
  unfold ln_case_type, ln_boolean_function, TemplateLNCaseInference.check_lambda.
  Timeout 25 ln_case_fixture.
Qed.

Example bidirectional_lambda_checks_a_local_spine_at_a_case_type :
  TemplateLNCaseInference.check_lambda direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance 8 None [Ast.Env.vass label ln_boolean_function]
    label ln_case_type (Ast.tApp (Ast.tRel 1) [Ast.tRel 0]) ln_boolean_function ↦
  let s := subst_instance_sort [] Sort.type0 in
  Some (Sort.sort_of_product s s).
Proof.
  unfold ln_case_type, ln_boolean_function, TemplateLNCaseInference.check_lambda.
  Timeout 25 ln_case_fixture.
Qed.

Local Definition ln_convertible_product :=
  Ast.tProd label direct_B (Ast.tLetIn label direct_B (Ast.tSort Sort.type0) (Ast.tRel 0)).

Example lambda_with_a_convertible_product_declines_pure_comparison :
  TemplateLNConstantCheck.probe direct_env
    (fun _ => true) always_instance 8 Relevant ln_convertible_product
    (Ast.tLambda label direct_B (Ast.tRel 0)) = None.
Proof. reflexivity. Qed.

Example lambda_uses_reference_conversion_at_its_inferred_type :
  TemplateLNConstantCheck.check_elimination_body direct_env
    template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance (fun _ _ _ => false) 8 Relevant
    ln_convertible_product (Ast.tLambda label direct_B (Ast.tRel 0))
    (fun _ => p_ret None) ↦
  Some (Sort.sort_of_product (subst_instance_sort [] Sort.type0) Sort.type0).
Proof.
  unfold ln_convertible_product, TemplateLNConstantCheck.check_elimination_body,
    TemplateLNConstantCheck.check_body_attempt.
  Timeout 30 ln_case_fixture.
Qed.

Module KFull := TemplateLNKernelReadback.
Module KSubst := TemplateLNKernelSubstitution.

Example kernel_instantiation_preserves_bound_and_free_variables :
  KSubst.instantiate [KFull.read 1 (Ast.tRel 0)]
    (KFull.read_at 1 1 (Ast.tLambda label ty (Ast.tApp (Ast.tRel 1) [Ast.tRel 0]))) =
  KFull.read 1 (Ast.tLambda label ty (Ast.tApp (Ast.tRel 1) [Ast.tRel 0])).
Proof. reflexivity. Qed.

Example kernel_head_comparison_contracts_beta_and_zeta :
  KSubst.compare_heads [] template_exact_universes (fun _ => false) (KFull.read_context [local_type]) 2 Relevant
    (KFull.read 1 (Ast.tApp
      (Ast.tLambda label ty (Ast.tLetIn label (Ast.tRel 0) ty (Ast.tRel 0)))
      [Ast.tRel 0]))
    (KFull.read 1 (Ast.tRel 0)) = true.
Proof. reflexivity. Qed.

Example kernel_head_contraction_batches_beta_with_a_free_argument :
  KSubst.contract_head Relevant
    (KFull.read 1 (Ast.tApp (Ast.tLambda label ty (Ast.tLambda label ty (Ast.tRel 1)))
      [Ast.tRel 0; direct_true])) =
  Some (KFull.read 1 (Ast.tRel 0)).
Proof. reflexivity. Qed.

Example kernel_head_contraction_selects_the_original_projection_field :
  KSubst.contract_head Relevant (KFull.read 1
    (Ast.tProj direct_parameterized_projection
      (direct_parameterized_box direct_B (Ast.tRel 0)))) =
  Some (KFull.read 1 (Ast.tRel 0)).
Proof. reflexivity. Qed.

Example kernel_head_comparison_exposes_one_compact_natural_constructor :
  KSubst.compare_heads [] template_exact_universes (fun _ => false) [] 1 Relevant
    (KFull.read 0 (Ast.tNat ln_test_nat (NatLit.of_N 100000%N)))
    (KFull.read 0 (Ast.mkApps (Ast.tConstruct ln_test_nat 1 [])
      [Ast.tNat ln_test_nat (NatLit.of_N 99999%N)])) = true.
Proof. reflexivity. Qed.

Local Definition kernel_string_names : string_names :=
  {| sn_string := mkInd (MPfile [], "String") 0;
     sn_char := mkInd (MPfile [], "Char") 0;
     sn_list := mkInd (MPfile [], "List") 0;
     sn_list_univ := [];
     sn_nat := nr_nat;
     sn_of_list := (MPfile [], "String.ofList");
     sn_of_nat := (MPfile [], "Char.ofNat") |}.

Example kernel_head_contraction_exposes_annotated_string :
  let expansion := Ast.string_expansion kernel_string_names [] in
  KSubst.contract_head Relevant
    (KFull.read 0 (Ast.tStr kernel_string_names [] expansion)) =
  Some (KFull.read 0 expansion).
Proof. reflexivity. Qed.

Local Definition kernel_stream_def : TemplateBasicAst.def Ast.term :=
  {| TemplateBasicAst.dname := label;
     TemplateBasicAst.dtype := direct_S;
     TemplateBasicAst.dbody := Ast.mkApps (Ast.tConstruct direct_stream 0 []) [Ast.tRel 1; Ast.tRel 0];
     TemplateBasicAst.rarg := 0 |}.

Example kernel_head_comparison_unfolds_a_cofix_under_its_projection :
  KSubst.compare_heads direct_env template_exact_universes (fun _ => false)
    (KFull.read_context [local_type]) 2 Relevant
    (KFull.read 1 (Ast.tProj (mkProjection direct_stream 0 0) (Ast.tCoFix [kernel_stream_def] 0)))
    (KFull.read 1 (Ast.tRel 0)) = true.
Proof. reflexivity. Qed.

Example kernel_head_contraction_leaves_a_bare_cofix_suspended :
  KSubst.contract_head Relevant (KFull.read 1 (Ast.tCoFix [kernel_stream_def] 0)) = None.
Proof. reflexivity. Qed.

Example kernel_head_comparison_does_not_compare_irrelevant_operands :
  KSubst.compare_heads [] template_exact_universes (fun _ => false) [] 2 Irrelevant
    (KFull.read 0 (Ast.tApp identity [direct_true]))
    (KFull.read 0 (Ast.tApp identity [direct_true])) = false.
Proof. reflexivity. Qed.

Example kernel_sorted_comparison_uses_sprop_irrelevance :
  KSubst.compare_at_sort [] template_exact_universes (fun _ => false) [] 0 Sort.sSProp
    (KFull.read 0 (Ast.tRel 0)) (KFull.read 0 (Ast.tRel 1)) = true.
Proof. reflexivity. Qed.

Local Definition kernel_encoded_context :=
  [Ast.Env.vass label ty; Ast.Env.vdef label (Ast.tRel 0) ty; Ast.Env.vass label ty].

Example kernel_local_contraction_returns_the_stored_free_name :
  KSubst.contract_local (KFull.read_context kernel_encoded_context) Relevant
    (KFull.read 3 (Ast.tRel 1)) = Some (KFull.read 3 (Ast.tRel 2)).
Proof. reflexivity. Qed.

Example kernel_local_contraction_declines_a_dangling_index :
  KSubst.contract_local (KFull.read_context kernel_encoded_context) Relevant
    (KFull.read 3 (Ast.tRel 3)) = None.
Proof. reflexivity. Qed.

Example kernel_head_comparison_unfolds_delta_and_beta_on_encoded_arguments :
  KSubst.compare_heads (global_identity Relevant) template_exact_universes (fun _ => true)
    (KFull.read_context [local_type]) 2 Relevant
    (KFull.read 1 call_identity) (KFull.read 1 (Ast.tRel 0)) = true.
Proof. reflexivity. Qed.

Example kernel_head_comparison_exposes_a_local_function_under_an_application :
  KSubst.compare_heads [] template_exact_universes (fun _ => false)
    (KFull.read_context [local_identity; local_type]) 2 Relevant
    (KFull.read 2 (Ast.tApp (Ast.tRel 0) [Ast.tRel 1]))
    (KFull.read 2 (Ast.tRel 1)) = true.
Proof. reflexivity. Qed.

Example kernel_head_comparison_exposes_a_local_projection_receiver :
  let record := direct_parameterized_box direct_B direct_true in
  let declaration := TemplateBasicAst.mkdecl label (Some record)
    (direct_parameterized_type direct_B) in
  KSubst.compare_heads [] template_exact_universes (fun _ => false) (KFull.read_context [declaration]) 2 Relevant
    (KFull.read 1 (Ast.tProj direct_parameterized_projection (Ast.tRel 0)))
    (KFull.read 1 direct_true) = true.
Proof. reflexivity. Qed.

Example kernel_head_reduction_exposes_an_applied_projection :
  let function_type := Ast.tProd label direct_B direct_B in
  let record := direct_parameterized_box function_type (Ast.tLambda label direct_B (Ast.tRel 0)) in
  let declaration := Ast.Env.vdef label record (direct_parameterized_type function_type) in
  KSubst.reduce_head direct_parameterized_env template_exact_universes (fun _ => false)
    (KFull.read_context [declaration]) Relevant
    (KFull.read 1 (Ast.tApp (Ast.tProj direct_parameterized_projection (Ast.tRel 0)) [direct_true]))
    ↦ KFull.read 1 direct_true.
Proof.
  cbv zeta. apply KSubst.reduce_head_execution.
  do 3 (eapply KSubst.head_advance; [reflexivity|]).
  apply KSubst.head_stable. reflexivity.
Qed.

Example kernel_global_contraction_checks_declaration_relevance :
  KSubst.contract_global (global_identity Irrelevant) (fun _ => true) 1 Relevant
    (KFull.read 1 call_identity) = None.
Proof. reflexivity. Qed.

Example kernel_relevance_finds_a_free_proof_beneath_a_relevant_binder :
  let proof := Ast.Env.vass irrelevant_label ty in
  KSubst.term_relevance [] (KFull.read_context [proof])
    (KFull.read 1 (Ast.tLambda label ty (Ast.tRel 1))) = Some Irrelevant.
Proof. reflexivity. Qed.

Example kernel_relevance_distinguishes_a_bound_variable_from_a_free_proof :
  let proof := Ast.Env.vass irrelevant_label ty in
  KSubst.term_relevance [] (KFull.read_context [proof])
    (KFull.read 1 (Ast.tLambda label ty (Ast.tRel 0))) = Some Relevant.
Proof. reflexivity. Qed.

Local Definition kernel_block_def : TemplateBasicAst.def Ast.term :=
  {| TemplateBasicAst.dname := label;
     TemplateBasicAst.dtype := ty;
     TemplateBasicAst.dbody := Ast.tApp (Ast.tRel 0) [Ast.tRel 1];
     TemplateBasicAst.rarg := 0 |}.

Example kernel_head_reduction_unfolds_a_fix_at_a_constructor :
  KSubst.compare_heads direct_env template_exact_universes (fun _ => false) [] 2 Relevant
    (KFull.read 0 (Ast.tApp (Ast.tFix [ln_recursive_identity] 0) [direct_true]))
    (KFull.read 0 direct_true) = true.
Proof. reflexivity. Qed.

Example kernel_head_reduction_exposes_the_selected_fix_argument :
  let locals := KFull.read_context [TemplateBasicAst.mkdecl label (Some direct_true) direct_B] in
  KSubst.compare_heads direct_env template_exact_universes (fun _ => false) locals 3 Relevant
    (KFull.read 1 (Ast.tApp (Ast.tFix [ln_recursive_identity] 0) [Ast.tRel 0]))
    (KFull.read 1 direct_true) = true.
Proof. reflexivity. Qed.

Module QuotFixture := TemplateDirectQuotTests.

Local Definition kernel_quot_universes :=
  template_environment_universes UnivConstraintSet.empty
    QuotFixture.quot_test_retro (template_summary_of QuotFixture.quot_test_declarations).

Example kernel_quot_contraction_uses_the_registered_constructor :
  KSubst.contract_quot QuotFixture.quot_test_declarations kernel_quot_universes Relevant
    (KFull.read 0 QuotFixture.quot_test_lift) =
  Some (KFull.read 0 (Ast.mkApps QuotFixture.quot_test_f [QuotFixture.quot_test_true])).
Proof. reflexivity. Qed.

Example kernel_head_comparison_reduces_registered_quotient_lift :
  KSubst.compare_heads QuotFixture.quot_test_declarations kernel_quot_universes
    (fun _ => false) [] 2 Relevant (KFull.read 0 QuotFixture.quot_test_lift)
    (KFull.read 0 QuotFixture.quot_test_true) = true.
Proof. reflexivity. Qed.

Example kernel_head_comparison_exposes_the_selected_quotient_argument :
  let locals := KFull.read_context
    [TemplateBasicAst.mkdecl label (Some QuotFixture.quot_test_mk)
      (Ast.mkApps (Ast.tConst QuotFixture.quot_kn [QuotFixture.quot_test_set])
        [QuotFixture.quot_test_bool; QuotFixture.quot_test_r])] in
  let subject :=
    match QuotFixture.quot_test_lift with
    | Ast.tApp head args => Ast.tApp head (firstn 5 args ++ [Ast.tRel 0])
    | raw => raw
    end in
  KSubst.compare_heads QuotFixture.quot_test_declarations kernel_quot_universes
    (fun _ => false) locals 3 Relevant (KFull.read 1 subject)
    (KFull.read 1 QuotFixture.quot_test_true) = true.
Proof. reflexivity. Qed.

Example kernel_quot_contraction_declines_an_unregistered_eliminator :
  KSubst.contract_quot QuotFixture.quot_test_declarations template_exact_universes Relevant
    (KFull.read 0 QuotFixture.quot_test_lift) = None.
Proof. reflexivity. Qed.

Example kernel_fix_contraction_requires_a_constructor_argument :
  KSubst.contract_fix Relevant
    (KFull.read 1 (Ast.tApp (Ast.tFix [ln_recursive_identity] 0) [Ast.tRel 0])) = None.
Proof. reflexivity. Qed.

Example kernel_fix_contraction_declines_an_empty_constructor_application :
  KSubst.contract_fix Relevant
    (KFull.read 0 (Ast.tApp (Ast.tFix [ln_recursive_identity] 0)
      [Ast.tApp direct_true []])) = None.
Proof. reflexivity. Qed.

Example kernel_fix_contraction_declines_an_irrelevant_recursive_binder :
  let fix_body := {| TemplateBasicAst.dname := label;
    TemplateBasicAst.dtype := Ast.tProd irrelevant_label direct_B direct_B;
    TemplateBasicAst.dbody := Ast.tLambda irrelevant_label direct_B (Ast.tRel 0);
    TemplateBasicAst.rarg := 0 |} in
  KSubst.contract_fix Relevant
    (KFull.read 0 (Ast.tApp (Ast.tFix [fix_body] 0) [direct_true])) = None.
Proof. reflexivity. Qed.

Example kernel_recursive_instantiation_keeps_the_outer_free_name :
  KSubst.unfold_recursive false (KSubst.read_block 1 [kernel_block_def]) 0 =
  Some (0, KFull.read 1 (Ast.tApp (Ast.tFix [kernel_block_def] 0) [Ast.tRel 0])).
Proof. reflexivity. Qed.

Example kernel_branch_instantiation_materializes_a_let_field :
  KSubst.instantiate_branch 1
    [Ast.Env.vdef label (Ast.tRel 0) ty; Ast.Env.vass label ty]
    [KFull.read 1 (Ast.tRel 0)]
    (KFull.read_at 1 2 (Ast.tApp (Ast.tRel 0) [Ast.tRel 1; Ast.tRel 2])) =
  Some (KFull.read 1 (Ast.tApp (Ast.tRel 0) [Ast.tRel 0; Ast.tRel 0])).
Proof. reflexivity. Qed.

Local Definition kernel_parameterized_case receiver :=
  Ast.tCase direct_parameterized_case_info
    {| Ast.puinst := []; Ast.pparams := [Ast.tRel 1]; Ast.pcontext := [label];
       Ast.preturn := Ast.tRel 2; Ast.pinvert := Some [] |}
    receiver [direct_field_branch (Ast.tRel 0)].

Local Definition kernel_parameterized_motive :=
  Ast.tLambda label (direct_parameterized_variant_type (Ast.tRel 1)) (Ast.tRel 2).

Example kernel_case_motive_application_preserves_an_open_parameter :
  let ci := direct_parameterized_case_info in
  match template_inductive direct_parameterized_case_env ci.(ci_ind),
        KFull.syntax (KFull.read 2 (kernel_parameterized_case (Ast.tRel 0))) with
  | Some (md, body), Ast.tCase _ p receiver _ =>
      option_map KFull.encode (KSubst.case_motive_application 2 ci md body p [] receiver)
  | _, _ => None
  end = Some (KFull.read 2 (Ast.mkApps kernel_parameterized_motive [Ast.tRel 0])).
Proof. reflexivity. Qed.

Example kernel_case_branch_type_keeps_its_field_bound :
  let ci := direct_parameterized_case_info in
  match template_inductive direct_parameterized_case_env ci.(ci_ind),
        KFull.syntax (KFull.read 2 (kernel_parameterized_case (Ast.tRel 0))) with
  | Some (md, body), Ast.tCase _ p _ [br] =>
      match nth_error body.(Ast.Env.ind_ctors) 0 with
      | Some cd => option_map (fun pair => KFull.encode (snd pair))
          (KSubst.case_branch_type 2 ci md body p cd 0 br.(Ast.bcontext))
      | None => None
      end
  | _, _ => None
  end = Some (KFull.read_at 2 1
    (Ast.mkApps (Ast.tLambda label (direct_parameterized_variant_type (Ast.tRel 2)) (Ast.tRel 3))
      [Ast.mkApps (Ast.tConstruct direct_parameterized_variant 0 []) [Ast.tRel 2; Ast.tRel 0]])).
Proof. reflexivity. Qed.

Example kernel_case_contraction_instantiates_an_open_parameter_and_field :
  let constructor := Ast.mkApps (Ast.tConstruct direct_parameterized_variant 0 [])
    [Ast.tRel 1; Ast.tRel 0] in
  KSubst.contract_case direct_parameterized_case_env template_exact_universes 2 Relevant
    (KFull.read 2 (kernel_parameterized_case constructor)) = Some (KFull.read 2 (Ast.tRel 0)).
Proof. reflexivity. Qed.

Example kernel_case_contraction_declines_a_different_constructor_family :
  KSubst.contract_case direct_parameterized_case_env template_exact_universes 2 Relevant
    (KFull.read 2 (kernel_parameterized_case direct_true)) = None.
Proof. reflexivity. Qed.

Example kernel_head_comparison_exposes_a_case_receiver_before_iota :
  let constructor := Ast.mkApps (Ast.tConstruct direct_parameterized_variant 0 [])
    [Ast.tRel 1; Ast.tRel 0] in
  let stored := Ast.Env.vdef label constructor (direct_parameterized_variant_type (Ast.tRel 1)) in
  let locals := KFull.read_context [stored; local_type; local_type] in
  KSubst.compare_heads direct_parameterized_case_env template_exact_universes
    (fun _ => false) locals 2 Relevant
    (KFull.read 3 (kernel_parameterized_case (Ast.tRel 0)))
    (KFull.read 3 (Ast.tRel 1)) = true.
Proof. reflexivity. Qed.

Example kernel_head_reduction_reaches_a_stable_case_result :
  let constructor := Ast.mkApps (Ast.tConstruct direct_parameterized_variant 0 [])
    [Ast.tRel 1; Ast.tRel 0] in
  let stored := Ast.Env.vdef label constructor (direct_parameterized_variant_type (Ast.tRel 1)) in
  let locals := KFull.read_context [stored; local_type; local_type] in
  KSubst.reduce_head direct_parameterized_case_env template_exact_universes
    (fun _ => false) locals Relevant (KFull.read 3 (kernel_parameterized_case (Ast.tRel 0))) ↦
    KFull.read 3 (Ast.tRel 1).
Proof.
  cbv zeta.
  apply KSubst.reduce_head_execution.
  eapply KSubst.head_advance; [reflexivity|].
  eapply KSubst.head_advance; [reflexivity|].
  apply KSubst.head_stable. reflexivity.
Qed.

Example kernel_head_residual_comparison_checks_a_reducible_case :
  let constructor := Ast.mkApps (Ast.tConstruct direct_parameterized_variant 0 [])
    [Ast.tRel 1; Ast.tRel 0] in
  let stored := Ast.Env.vdef label constructor (direct_parameterized_variant_type (Ast.tRel 1)) in
  let locals := KFull.read_context [stored; local_type; local_type] in
  KSubst.compare_head_residuals direct_parameterized_case_env template_exact_universes
    (fun _ => false) locals Sort.type0 (KFull.read 3 (kernel_parameterized_case (Ast.tRel 0)))
    (KFull.read 3 (Ast.tRel 1)) ↦ true.
Proof.
  cbv zeta. unfold KSubst.compare_head_residuals. cbn [Sort.is_sprop].
  assert (different : TemplateSyntaxEquality.eqb_template_term
    (KFull.syntax (KFull.read 3 (kernel_parameterized_case (Ast.tRel 0))))
    (KFull.syntax (KFull.read 3 (Ast.tRel 1))) = false) by reflexivity.
  rewrite different.
  eapply hasdef_bind.
  - apply kernel_head_reduction_reaches_a_stable_case_result.
  - eapply hasdef_bind.
    + apply KSubst.reduce_head_execution. apply KSubst.head_stable. reflexivity.
    + apply hasdef_ret.
Qed.

Example kernel_head_residual_comparison_handles_sprop_before_head_reduction :
  KSubst.compare_head_residuals [] template_exact_universes (fun _ => false) [] Sort.sSProp
    (KFull.read 0 (Ast.tRel 0)) (KFull.read 0 (Ast.tRel 1)) ↦ true.
Proof. apply hasdef_ret. Qed.

Local Definition kernel_singleton_context :=
  [Ast.Env.vass irrelevant_label (Ast.mkApps (Ast.tInd direct_proof []) [direct_true])].

Local Definition kernel_singleton_case :=
  let info := {| ci_ind := direct_proof; ci_npar := 0; ci_relevance := Relevant |} in
  let predicate : Ast.predicate Ast.term :=
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [irrelevant_label; label];
       Ast.preturn := direct_B; Ast.pinvert := Some [direct_true] |} in
  Ast.tCase info predicate (Ast.tRel 0) [ln_case_branch direct_true].

Example kernel_singleton_reduces_with_a_stuck_proof_receiver :
  KSubst.contract_singleton direct_env (fun _ _ _ => p_ret (Some true))
    (KFull.read_context kernel_singleton_context) Relevant
    (KFull.read 1 kernel_singleton_case) ↦ Some (KFull.read 1 direct_true).
Proof.
  unfold KSubst.contract_singleton.
  eapply hasdef_bind; apply hasdef_ret.
Qed.

Example kernel_singleton_requires_a_positive_type_guard :
  KSubst.contract_singleton direct_env (fun _ _ _ => p_ret (Some false))
    (KFull.read_context kernel_singleton_context) Relevant
    (KFull.read 1 kernel_singleton_case) ↦ None.
Proof.
  unfold KSubst.contract_singleton.
  eapply hasdef_bind; apply hasdef_ret.
Qed.

Example kernel_singleton_declines_without_inversion_indices :
  let subject :=
    match kernel_singleton_case with
    | Ast.tCase info predicate receiver branches =>
        Ast.tCase info
          {| Ast.puinst := predicate.(Ast.puinst); Ast.pparams := predicate.(Ast.pparams);
             Ast.pcontext := predicate.(Ast.pcontext); Ast.preturn := predicate.(Ast.preturn);
             Ast.pinvert := None |} receiver branches
    | term => term
    end in
  KSubst.contract_singleton direct_env (fun _ _ _ => p_ret (Some true))
    (KFull.read_context kernel_singleton_context) Relevant
    (KFull.read 1 subject) ↦ None.
Proof. apply hasdef_ret. Qed.

Module KTyping := TemplateLNKernelTyping.
Module KConv := TemplateLNKernelConversion.
Module NS := TemplateLNNatShortcut.TemplateLNNatShortcut.

Local Ltac kernel_comparison_graph :=
  lazymatch goal with
  | |- @orec_graph ?Q ?B ?step ?q ?tree ?result =>
    let tree := eval hnf in tree in
    change (@orec_graph Q B step q tree result);
    lazymatch tree with
    | o_ret ?value => exact (@ret_graph Q B step q value)
    | o_grd (defined (KSubst.reduce_head ?ds ?un ?policy ?locals ?rel ?input)) _ =>
        let next_step := eval hnf in (KSubst.head_step ds un policy locals rel input) in
        let residual := lazymatch next_step with Some ?r => r | None => input end in
        let observed := fresh "observed" in
        assert (observed : KSubst.reduce_head ds un policy locals rel input ↦ residual);
        [ apply KSubst.reduce_head_execution;
          first [apply KSubst.head_stable; reflexivity
                | eapply KSubst.head_advance; [reflexivity|apply KSubst.head_stable; reflexivity]]
        | let ready := fresh "ready" in
          destruct observed as [ready observed];
          refine (@grd_graph Q B step q _ _ result ready _);
          rewrite (observed ready); clear observed ready; kernel_comparison_graph ]
    | o_grd (defined (KConv.reduce_with_singleton ?ds ?un ?policy ?locals ?rel ?input)) _ =>
        let next_step := eval hnf in (KSubst.head_step ds un policy locals rel input) in
        let residual := lazymatch next_step with Some ?r => r | None => input end in
        let observed := fresh "observed" in
        assert (observed : KConv.reduce_with_singleton ds un policy locals rel input ↦ residual);
        [ eapply KConv.reduce_with_singleton_stop;
          [ apply KSubst.reduce_head_execution;
            first [apply KSubst.head_stable; reflexivity
                  | eapply KSubst.head_advance; [reflexivity|apply KSubst.head_stable; reflexivity]]
          | apply hasdef_ret ]
        | let ready := fresh "ready" in
          destruct observed as [ready observed];
          refine (@grd_graph Q B step q _ _ result ready _);
          rewrite (observed ready); clear observed ready; kernel_comparison_graph ]
    | o_grd (defined (KConv.run_with_singleton ?ds ?un ?policy ?locals ?lhs ?rhs)) _ =>
        let observed := fresh "observed" in
        assert (observed : KConv.run_with_singleton ds un policy locals lhs rhs ↦ Some true);
        [ unfold KConv.run_with_singleton, KConv.run_with_head;
          lazymatch goal with
          | |- (@computational_pfix ?CQ ?CB ?convert ?input) ↦ ?answer =>
            apply (proj1 (@computational_pfix_graph_iff CQ CB convert input answer))
          end;
          unfold graph; kernel_comparison_graph
        | let ready := fresh "ready" in
          destruct observed as [ready observed];
          refine (@grd_graph Q B step q _ _ result ready _);
          rewrite (observed ready); clear observed ready; kernel_comparison_graph ]
    | o_grd (defined (KConv.run ?ds ?un ?policy ?locals ?lhs ?rhs)) _ =>
        let observed := fresh "observed" in
        assert (observed : KConv.run ds un policy locals lhs rhs ↦ Some true);
        [ unfold KConv.run;
          unfold KConv.run_with_head;
          lazymatch goal with
          | |- (@computational_pfix ?CQ ?CB ?convert ?input) ↦ ?answer =>
            apply (proj1 (@computational_pfix_graph_iff CQ CB convert input answer))
          end;
          unfold graph; kernel_comparison_graph
        | let ready := fresh "ready" in
          destruct observed as [ready observed];
          refine (@grd_graph Q B step q _ _ result ready _);
          rewrite (observed ready); clear observed ready; kernel_comparison_graph ]
    | o_rec ?request ?next =>
        refine (@rec_graph Q B step q request next (Some true) result _ _);
        kernel_comparison_graph
    end
  end.

Local Definition kernel_compare ctx lhs rhs :=
  KConv.run direct_env template_exact_universes (fun _ => false) (KFull.read_context ctx)
    (KFull.read (length ctx) lhs) (KFull.read (length ctx) rhs).

Local Ltac kernel_compare_fixture :=
  unfold kernel_compare, KConv.run;
  unfold KConv.run_with_head;
  lazymatch goal with
  | |- (@computational_pfix ?Q ?B ?step ?q) ↦ ?result =>
    apply (proj1 (@computational_pfix_graph_iff Q B step q result))
  end;
  unfold graph; kernel_comparison_graph.

Example kernel_conversion_compares_products_under_an_opened_binder :
  kernel_compare [] (Ast.tProd label ty (Ast.tRel 0))
    (Ast.tProd label (Ast.tLetIn label ty ty (Ast.tRel 0)) (Ast.tRel 0)) ↦ Some true.
Proof.
  kernel_compare_fixture.
Qed.

Example kernel_conversion_checks_function_eta_with_a_free_function :
  let function := Ast.Env.vass label (Ast.tProd label direct_B direct_B) in
  kernel_compare [function] (Ast.tLambda label direct_B (Ast.tApp (Ast.tRel 1) [Ast.tRel 0]))
    (Ast.tRel 0) ↦ Some true.
Proof.
  cbv zeta. kernel_compare_fixture.
Qed.

Example kernel_conversion_compares_arguments_of_matching_inductives :
  let head := Ast.tInd direct_parameterized_variant [] in
  kernel_compare [] (Ast.tApp head [direct_B])
    (Ast.tApp head [Ast.tLetIn label direct_B ty (Ast.tRel 0)]) ↦ Some true.
Proof.
  cbv zeta. kernel_compare_fixture.
Qed.

Example kernel_conversion_compares_arguments_of_a_neutral_function :
  let function := Ast.Env.vass label (Ast.tProd label direct_B direct_B) in
  kernel_compare [function] (Ast.tApp (Ast.tRel 0) [direct_true])
    (Ast.tApp (Ast.tRel 0) [Ast.tLetIn label direct_true direct_B (Ast.tRel 0)]) ↦ Some true.
Proof. cbv zeta. kernel_compare_fixture. Qed.

Example kernel_conversion_compares_fixpoint_bodies_in_the_encoded_recursive_context :
  let recursive_call := Ast.tApp (Ast.tRel 1) [Ast.tRel 0] in
  let reduced_body := Ast.tLambda label direct_B recursive_call in
  let wrapped_body := Ast.tLambda label direct_B
    (Ast.tLetIn label (Ast.tRel 0) direct_B (Ast.tApp (Ast.tRel 2) [Ast.tRel 0])) in
  let left := TemplateBasicAst.map_def id (fun _ => reduced_body) ln_recursive_identity in
  let right := TemplateBasicAst.map_def id (fun _ => wrapped_body) ln_recursive_identity in
  kernel_compare [] (Ast.tFix [left] 0) (Ast.tFix [right] 0) ↦ Some true.
Proof. cbv zeta. kernel_compare_fixture. Qed.

Example kernel_conversion_compares_branches_of_a_stuck_case :
  let locals := [Ast.Env.vass label direct_B] in
  let left := Ast.tCase ln_case_info ln_case_predicate (Ast.tRel 0)
    [ln_case_branch direct_false; ln_case_branch direct_true] in
  let right := Ast.tCase ln_case_info ln_case_predicate (Ast.tRel 0)
    [ln_case_branch direct_false;
     ln_case_branch (Ast.tLetIn label direct_true direct_B (Ast.tRel 0))] in
  kernel_compare locals left right ↦ Some true.
Proof. cbv zeta. kernel_compare_fixture. Qed.

Local Definition kernel_cumul ctx lhs rhs :=
  KConv.run_cumul direct_env (template_constraint_universes UnivConstraintSet.empty)
    (fun _ => false) (KFull.read_context ctx)
    (KFull.read (length ctx) lhs) (KFull.read (length ctx) rhs).

Local Ltac kernel_cumul_fixture :=
  unfold kernel_cumul, KConv.run_cumul;
  lazymatch goal with
  | |- (@computational_pfix ?Q ?B ?step ?q) ↦ ?result =>
    apply (proj1 (@computational_pfix_graph_iff Q B step q result))
  end;
  unfold graph; kernel_comparison_graph.

Example kernel_cumulativity_raises_a_sort :
  kernel_cumul [] ty (Ast.tSort Sort.type1) ↦ Some true.
Proof. kernel_cumul_fixture. Qed.

Example kernel_cumulativity_rejects_a_lower_sort :
  kernel_cumul [] (Ast.tSort Sort.type1) ty ↦ Some false.
Proof. kernel_cumul_fixture. Qed.

Example kernel_cumulativity_raises_the_codomain_of_a_product :
  kernel_cumul [] (Ast.tProd label direct_B ty)
    (Ast.tProd label direct_B (Ast.tSort Sort.type1)) ↦ Some true.
Proof. kernel_cumul_fixture. Qed.

Example kernel_conversion_discriminates_compact_naturals_before_exposure :
  kernel_compare [] (Ast.tNat ln_test_nat (NatLit.of_N 100000%N))
    (Ast.tNat ln_test_nat (NatLit.of_N 99999%N)) ↦ Some false.
Proof. kernel_compare_fixture. Qed.

Example kernel_conversion_discriminates_distinct_primitive_integers :
  kernel_compare [] (Ast.tInt 0%uint63) (Ast.tInt 1%uint63) ↦ Some false.
Proof. kernel_compare_fixture. Qed.

Example kernel_conversion_checks_record_eta_in_application_arguments :
  KConv.run unit_eta_env template_exact_universes (fun _ => false)
    (KFull.read_context (Ast.Env.vass label (Ast.tProd label unit_eta_type ty) :: unit_eta_context))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 1]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2])) ↦ Some true.
Proof. cbv zeta. kernel_compare_fixture. Qed.

Example kernel_conversion_compares_record_fields_from_a_right_local :
  KConv.run direct_parameterized_env template_exact_universes (fun _ => false)
    (KFull.read_context parameterized_eta_context)
    (KFull.read 1 parameterized_eta_expansion) (KFull.read 1 (Ast.tRel 0)) ↦ Some true.
Proof. kernel_compare_fixture. Qed.

Example kernel_conversion_at_a_unit_record_accepts_distinct_locals :
  KConv.run_at_carrier unit_eta_env template_exact_universes (fun _ => false)
    (KFull.read_context unit_eta_context) Sort.type0 (KFull.read 2 unit_eta_type)
    (KFull.read 2 (Ast.tRel 0)) (KFull.read 2 (Ast.tRel 1)) ↦ Some true.
Proof. apply hasdef_ret. Qed.

Example kernel_conversion_at_a_record_compares_its_encoded_fields :
  KConv.run_at_carrier direct_parameterized_env template_exact_universes (fun _ => false)
    (KFull.read_context parameterized_eta_context) Sort.type0 (KFull.read 1 parameterized_eta_type)
    (KFull.read 1 (Ast.tRel 0)) (KFull.read 1 parameterized_eta_expansion) ↦ Some true.
Proof.
  unfold KConv.run_at_carrier, parameterized_eta_context, parameterized_eta_type,
    parameterized_eta_expansion.
  eapply hasdef_bind.
  - kernel_compare_fixture.
  - apply hasdef_ret.
Qed.

Example kernel_conversion_exposes_a_function_carrier_before_eta :
  let carrier := Ast.tProd label direct_B direct_B in
  let ctx := [Ast.Env.vass label carrier] in
  KConv.run_at_type direct_env template_exact_universes (fun _ => false)
    (KFull.read_context ctx) Sort.type0
    (KFull.read 1 (Ast.tLetIn label carrier ty (Ast.tRel 0)))
    (KFull.read 1 (Ast.tRel 0))
    (KFull.read 1 (Ast.tLambda label direct_B (Ast.tApp (Ast.tRel 1) [Ast.tRel 0])))
    ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_at_type.
  eapply hasdef_bind.
  - apply KSubst.reduce_head_execution. eapply KSubst.head_advance.
    + reflexivity.
    + apply KSubst.head_stable. reflexivity.
  - let application := constr:(Ast.tApp (Ast.tRel 1) [Ast.tRel 0]) in
    change (kernel_compare [Ast.Env.vass label direct_B;
      Ast.Env.vass label (Ast.tProd label direct_B direct_B)] application application ↦ Some true).
    kernel_compare_fixture.
Qed.

Example kernel_singleton_head_reduction_restarts_after_a_guard_accepts :
  KConv.reduce_with_singleton direct_env template_exact_universes (fun _ => false)
    (KFull.read_context kernel_singleton_context) Relevant (KFull.read 1 kernel_singleton_case)
    ↦ KFull.read 1 direct_true.
Proof.
  eapply KConv.reduce_with_singleton_advance.
  - apply KSubst.reduce_head_execution. apply KSubst.head_stable. reflexivity.
  - unfold KConv.run_singleton, KSubst.contract_singleton_in_head, KSubst.contract_singleton.
    eapply hasdef_bind; [kernel_compare_fixture|apply hasdef_ret].
  - eapply KConv.reduce_with_singleton_stop.
    + apply KSubst.reduce_head_execution. apply KSubst.head_stable. reflexivity.
    + apply hasdef_ret.
Qed.

Example kernel_singleton_head_reduction_descends_through_a_relevant_case :
  let wrap receiver :=
    Ast.tCase ln_case_info ln_case_predicate receiver
      [ln_case_branch direct_false; ln_case_branch direct_true] in
  KConv.reduce_with_singleton direct_env template_exact_universes (fun _ => false)
    (KFull.read_context kernel_singleton_context) Relevant
    (KFull.read 1 (wrap kernel_singleton_case)) ↦ KFull.read 1 direct_true.
Proof.
  cbv zeta.
  eapply KConv.reduce_with_singleton_advance.
  - apply KSubst.reduce_head_execution. apply KSubst.head_stable. reflexivity.
  - unfold KConv.run_singleton.
    eapply hasdef_bind.
    + unfold KSubst.contract_singleton.
      eapply hasdef_bind; [kernel_compare_fixture|apply hasdef_ret].
    + apply hasdef_ret.
  - eapply KConv.reduce_with_singleton_stop.
    + apply KSubst.reduce_head_execution.
      eapply KSubst.head_advance; [reflexivity|].
      apply KSubst.head_stable. reflexivity.
    + apply hasdef_ret.
Qed.

Example kernel_singleton_head_reduction_descends_through_a_projection :
  let record := direct_parameterized_box direct_B direct_true in
  let singleton :=
    match kernel_singleton_case with
    | Ast.tCase info predicate receiver _ =>
      Ast.tCase info
        {| Ast.puinst := predicate.(Ast.puinst); Ast.pparams := predicate.(Ast.pparams);
           Ast.pcontext := predicate.(Ast.pcontext); Ast.preturn := direct_parameterized_type direct_B;
           Ast.pinvert := predicate.(Ast.pinvert) |}
        receiver [ln_case_branch record]
    | term => term
    end in
  KConv.reduce_with_singleton direct_parameterized_env template_exact_universes (fun _ => false)
    (KFull.read_context kernel_singleton_context) Relevant
    (KFull.read 1 (Ast.tProj direct_parameterized_projection singleton))
    ↦ KFull.read 1 direct_true.
Proof.
  cbv zeta.
  eapply KConv.reduce_with_singleton_advance.
  - apply KSubst.reduce_head_execution. apply KSubst.head_stable. reflexivity.
  - unfold KConv.run_singleton.
    eapply hasdef_bind.
    + unfold KSubst.contract_singleton.
      eapply hasdef_bind; [kernel_compare_fixture|apply hasdef_ret].
    + apply hasdef_ret.
  - eapply KConv.reduce_with_singleton_stop.
    + apply KSubst.reduce_head_execution.
      eapply KSubst.head_advance; [reflexivity|].
      apply KSubst.head_stable. reflexivity.
    + apply hasdef_ret.
Qed.

Example kernel_singleton_head_reduction_descends_through_an_application_head :
  let identity := Ast.tLambda label direct_B (Ast.tRel 0) in
  let singleton :=
    match kernel_singleton_case with
    | Ast.tCase info predicate receiver _ =>
      Ast.tCase info
        {| Ast.puinst := predicate.(Ast.puinst); Ast.pparams := predicate.(Ast.pparams);
           Ast.pcontext := predicate.(Ast.pcontext); Ast.preturn := Ast.tProd label direct_B direct_B;
           Ast.pinvert := predicate.(Ast.pinvert) |}
        receiver [ln_case_branch identity]
    | term => term
    end in
  KConv.reduce_with_singleton direct_env template_exact_universes (fun _ => false)
    (KFull.read_context kernel_singleton_context) Relevant
    (KFull.read 1 (Ast.mkApps singleton [direct_true]))
    ↦ KFull.read 1 direct_true.
Proof.
  cbv zeta.
  eapply KConv.reduce_with_singleton_advance.
  - apply KSubst.reduce_head_execution. apply KSubst.head_stable. reflexivity.
  - unfold KConv.run_singleton.
    eapply hasdef_bind.
    + unfold KSubst.contract_singleton.
      eapply hasdef_bind; [kernel_compare_fixture|apply hasdef_ret].
    + apply hasdef_ret.
  - eapply KConv.reduce_with_singleton_stop.
    + apply KSubst.reduce_head_execution.
      eapply KSubst.head_advance; [reflexivity|].
      apply KSubst.head_stable. reflexivity.
    + apply hasdef_ret.
Qed.

Example kernel_singleton_head_reduction_descends_through_the_selected_fix_argument :
  KConv.reduce_with_singleton direct_env template_exact_universes (fun _ => false)
    (KFull.read_context kernel_singleton_context) Relevant
    (KFull.read 1 (Ast.tApp (Ast.tFix [ln_recursive_identity] 0) [kernel_singleton_case]))
    ↦ KFull.read 1 direct_true.
Proof.
  eapply KConv.reduce_with_singleton_advance.
  - apply KSubst.reduce_head_execution. apply KSubst.head_stable. reflexivity.
  - unfold KConv.run_singleton.
    eapply hasdef_bind.
    + unfold KSubst.contract_singleton.
      eapply hasdef_bind; [kernel_compare_fixture|apply hasdef_ret].
    + apply hasdef_ret.
  - eapply KConv.reduce_with_singleton_stop.
    + apply KSubst.reduce_head_execution.
      eapply KSubst.head_advance; [reflexivity|].
      eapply KSubst.head_advance; [reflexivity|].
      apply KSubst.head_stable. reflexivity.
    + apply hasdef_ret.
Qed.

Example kernel_singleton_head_reduction_descends_through_the_selected_quotient_argument :
  let declarations := List.app QuotFixture.quot_test_declarations direct_env in
  let universes := template_environment_universes UnivConstraintSet.empty
    QuotFixture.quot_test_retro (template_summary_of declarations) in
  let quotient := Ast.mkApps
    (Ast.tConst QuotFixture.quot_kn [QuotFixture.quot_test_set])
    [QuotFixture.quot_test_bool; QuotFixture.quot_test_r] in
  let singleton :=
    match kernel_singleton_case with
    | Ast.tCase ci p receiver _ =>
        Ast.tCase ci {| Ast.puinst := Ast.puinst p; Ast.pparams := Ast.pparams p;
          Ast.pcontext := Ast.pcontext p; Ast.preturn := quotient;
          Ast.pinvert := Ast.pinvert p |} receiver [ln_case_branch QuotFixture.quot_test_mk]
    | other => other
    end in
  let with_argument := fun replacement =>
    match QuotFixture.quot_test_lift with
    | Ast.tApp fn [a; r; b; h; respects; _] =>
        Ast.tApp fn [a; r; b; h; respects; replacement]
    | other => other
    end in
  KSubst.contract_singleton_in_head declarations universes (fun _ _ _ => p_ret (Some true))
    (KFull.read_context kernel_singleton_context) Relevant (KFull.read 1 (with_argument singleton))
    ↦ Some (KFull.read 1 (with_argument QuotFixture.quot_test_mk)).
Proof.
  cbv beta zeta iota.
  unfold KSubst.contract_singleton_in_head.
  eapply hasdef_bind.
  - unfold KSubst.contract_singleton.
    eapply hasdef_bind; apply hasdef_ret.
  - apply hasdef_ret.
Qed.

Example kernel_conversion_observes_guarded_singleton_reduction :
  KConv.run_with_singleton direct_env template_exact_universes (fun _ => false)
    (KFull.read_context kernel_singleton_context) (KFull.read 1 kernel_singleton_case)
    (KFull.read 1 direct_true) ↦ Some true.
Proof.
  unfold KConv.run_with_singleton, KConv.run_with_head.
  lazymatch goal with
  | |- (@computational_pfix ?Q ?B ?step ?q) ↦ ?result =>
    apply (proj1 (@computational_pfix_graph_iff Q B step q result))
  end.
  unfold graph.
  lazymatch goal with
  | |- @orec_graph ?Q ?B ?step ?q _ ?result =>
    destruct kernel_singleton_head_reduction_restarts_after_a_guard_accepts as [ready observed];
    refine (@grd_graph Q B step q _ _ result ready _);
    rewrite (observed ready); clear ready observed;
    kernel_comparison_graph
  end.
Qed.

Local Ltac enter_coupled_graph :=
  lazymatch goal with
  | |- (@computational_pfix ?Q ?B ?step ?q) ↦ ?result =>
    apply (proj1 (@computational_pfix_graph_iff Q B step q result))
  end;
  unfold graph.

Local Ltac coupled_plain_head ds un policy locals rel input :=
  let next_step := eval hnf in (KSubst.head_step ds un policy locals rel input) in
  lazymatch next_step with
  | Some ?next => coupled_plain_head ds un policy locals rel next
  | None => input
  end.

Local Ltac coupled_plain_reduction :=
  solve [apply KSubst.head_stable; reflexivity
        |eapply KSubst.head_advance; [reflexivity|coupled_plain_reduction]].

Local Ltac coupled_graph_using allow_request :=
  lazymatch goal with
  | |- @orec_graph ?Q ?B ?step ?q ?tree ?result =>
    let tree := eval hnf in tree in
    change (@orec_graph Q B step q tree result);
    lazymatch tree with
    | o_ret ?answer => exact (@ret_graph Q B step q answer)
    | o_grd (defined (KSubst.reduce_head ?ds ?un ?policy ?locals ?rel ?input)) _ =>
        let residual := coupled_plain_head ds un policy locals rel input in
        let observed := fresh "observed" in
        assert (observed : KSubst.reduce_head ds un policy locals rel input ↦ residual);
        [apply KSubst.reduce_head_execution; coupled_plain_reduction
        |let ready := fresh "ready" in
         destruct observed as [ready observed];
         refine (@grd_graph Q B step q _ _ result ready _);
         rewrite (observed ready); clear observed ready; coupled_graph_using allow_request]
    | o_grd (defined (KConv.expose_coupled ?ds ?un ?policy ?locals ?rel ?input)) _ =>
        let residual := fresh "residual" in
        evar (residual : KFull.term);
        let observed := fresh "observed" in
        assert (observed : KConv.expose_coupled ds un policy locals rel input ↦ residual);
        [unfold residual, KConv.expose_coupled;
         enter_coupled_graph; coupled_graph_using allow_request
        |unfold residual in observed; clear residual;
         let ready := fresh "ready" in
         destruct observed as [ready observed];
         refine (@grd_graph Q B step q _ _ result ready _);
         rewrite (observed ready); clear observed ready; coupled_graph_using allow_request]
    | o_grd (defined (KConv.run_coupled ?ds ?un ?policy ?locals ?lhs ?rhs)) _ =>
        let observed := fresh "observed" in
        assert (observed : KConv.run_coupled ds un policy locals lhs rhs ↦ Some true);
        [unfold KConv.run_coupled;
         enter_coupled_graph; coupled_graph_using allow_request
        |let ready := fresh "ready" in
         destruct observed as [ready observed];
         refine (@grd_graph Q B step q _ _ result ready _);
         rewrite (observed ready); clear observed ready; coupled_graph_using allow_request]
    | o_grd (defined (KConv.run_coupled_sorted ?ds ?un ?policy ?locals ?lhs ?rhs)) _ =>
        let observed := fresh "observed" in
        assert (observed : KConv.run_coupled_sorted ds un policy locals lhs rhs ↦ Some true);
        [unfold KConv.run_coupled_sorted;
         enter_coupled_graph; coupled_graph_using allow_request
        |let ready := fresh "ready" in
         destruct observed as [ready observed];
         refine (@grd_graph Q B step q _ _ result ready _);
         rewrite (observed ready); clear observed ready; coupled_graph_using allow_request]
    | o_grd (defined (KConv.expose_cached ?ds ?un ?policy ?locals ?rel ?input)) _ =>
        let residual := fresh "residual" in
        evar (residual : KFull.term);
        let observed := fresh "observed" in
        assert (observed : KConv.expose_cached ds un policy locals rel input ↦ residual);
        [unfold residual, KConv.expose_cached; apply KConv.run_cached_request_spec;
         enter_coupled_graph; coupled_graph_using allow_request
        |unfold residual in observed; clear residual;
         let ready := fresh "ready" in
         destruct observed as [ready observed];
         refine (@grd_graph Q B step q _ _ result ready _);
         rewrite (observed ready); clear observed ready; coupled_graph_using allow_request]
    | o_grd (defined (NS.run_short ?fuel ?ds ?un ?policy ?vs ?vi ?locals ?lhs ?rhs)) _ =>
        let observed := fresh "observed" in
        assert (observed : NS.run_short fuel ds un policy vs vi locals lhs rhs ↦ Some true);
        [unfold NS.run_short; apply NS.run_short_request_spec;
         enter_coupled_graph; coupled_graph_using allow_request
        |let ready := fresh "ready" in
         destruct observed as [ready observed];
         refine (@grd_graph Q B step q _ _ result ready _);
         rewrite (observed ready); clear observed ready; coupled_graph_using allow_request]
    | o_grd (defined (NS.run_short_sorted ?fuel ?ds ?un ?policy ?vs ?vi ?locals ?lhs ?rhs)) _ =>
        let observed := fresh "observed" in
        assert (observed : NS.run_short_sorted fuel ds un policy vs vi locals lhs rhs ↦ Some true);
        [unfold NS.run_short_sorted; apply NS.run_short_request_spec;
         enter_coupled_graph; coupled_graph_using allow_request
        |let ready := fresh "ready" in
         destruct observed as [ready observed];
         refine (@grd_graph Q B step q _ _ result ready _);
         rewrite (observed ready); clear observed ready; coupled_graph_using allow_request]
    | o_rec ?request ?next =>
        allow_request request; eapply (@rec_graph Q B step q request next); coupled_graph_using allow_request
    end
  end.

Local Ltac coupled_graph := coupled_graph_using ltac:(fun _ => idtac).

Example kernel_cached_exposure_checks_local_definition :
  let input := KFull.read 1 (Ast.tRel 0) in
  let locals body := KFull.read_context [TemplateBasicAst.mkdecl label (Some body) direct_B] in
  let entry := {| KConv.cached_locals := locals direct_true;
                 KConv.cached_subject := input;
                 KConv.cached_residual := KFull.read 1 direct_true |} in
  (KConv.find_exposure (locals direct_true) input [entry] = Some (KFull.read 1 direct_true)) /\
  (KConv.find_exposure (locals direct_false) input [entry] = None).
Proof. split; reflexivity. Qed.

Example kernel_coupled_comparison_observes_singleton_guard :
  KConv.run_coupled direct_env template_exact_universes (fun _ => false)
    (KFull.read_context kernel_singleton_context) (KFull.read 1 kernel_singleton_case)
    (KFull.read 1 direct_true) ↦ Some true.
Proof.
  unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_uses_an_opaque_record_argument_carrier :
  let name := TemplateDirectDeclarationTests.declaration_test_kn "opaque_unit"%bs in
  let opaque := TemplateDirectDeclarationTests.declaration_test_constant unit_eta_type None in
  let declarations := (name, Ast.Env.ConstantDecl opaque) :: unit_eta_env in
  let ctx := [Ast.Env.vass label (Ast.tProd label unit_eta_type ty)] in
  KConv.run_coupled declarations template_exact_universes (fun _ => false)
    (KFull.read_context ctx)
    (KFull.read 1 (Ast.mkApps (Ast.tRel 0) [Ast.tConst name []]))
    (KFull.read 1 (Ast.mkApps (Ast.tRel 0) [Ast.tConstruct direct_wrapper 0 []])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_observes_a_nonempty_record_eta_walk :
  let locals := KFull.read_context [Ast.Env.vass label parameterized_eta_type] in
  KConv.run_coupled direct_parameterized_env template_exact_universes (fun _ => false)
    locals (KFull.read 1 (Ast.tRel 0)) (KFull.read 1 parameterized_eta_expansion) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_uses_the_right_record_carrier :
  let declarations := (unit_eta_env ++ firstn 1 direct_env)%list in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let identity := Ast.tFix [ln_recursive_identity] 0 in
  let receiver := Ast.tApp identity [Ast.tApp identity [direct_true]] in
  let carrier := Ast.tCase ln_case_info
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := ty; Ast.pinvert := Some [] |}
    receiver [ln_case_branch product; ln_case_branch product] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled declarations template_exact_universes (fun _ => false)
    locals (KFull.read 2 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 1]))
    (KFull.read 2 (Ast.tRel 1)) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_fixpoint_carrier :
  let declarations := (unit_eta_env ++ firstn 1 direct_env)%list in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let carrier_function :=
    {| TemplateBasicAst.dname := label;
       TemplateBasicAst.dtype := Ast.tProd label direct_B ty;
       TemplateBasicAst.dbody := Ast.tLambda label direct_B product;
       TemplateBasicAst.rarg := 0 |} in
  let carrier := Ast.tApp (Ast.tFix [carrier_function] 0) [direct_true] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
     Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled declarations template_exact_universes (fun _ => false)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_case_in_a_fixpoint_carrier :
  let declarations := (unit_eta_env ++ firstn 1 direct_env)%list in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let result := Ast.tCase ln_case_info
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := ty; Ast.pinvert := Some [] |}
    direct_true [ln_case_branch product; ln_case_branch product] in
  let carrier_function :=
    {| TemplateBasicAst.dname := label;
       TemplateBasicAst.dtype := Ast.tProd label direct_B ty;
       TemplateBasicAst.dbody := Ast.tLambda label direct_B result;
       TemplateBasicAst.rarg := 0 |} in
  let carrier := Ast.tApp (Ast.tFix [carrier_function] 0) [direct_true] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
     Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled declarations template_exact_universes (fun _ => false)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_fixpoint_carrier_after_argument_reduction :
  let declarations := (unit_eta_env ++ firstn 1 direct_env)%list in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let carrier_function :=
    {| TemplateBasicAst.dname := label;
       TemplateBasicAst.dtype := Ast.tProd label direct_B ty;
       TemplateBasicAst.dbody := Ast.tLambda label direct_B product;
       TemplateBasicAst.rarg := 0 |} in
  let argument := Ast.tApp (Ast.tLambda label direct_B (Ast.tRel 0)) [direct_true] in
  let carrier := Ast.tApp (Ast.tFix [carrier_function] 0) [argument] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
     Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled declarations template_exact_universes (fun _ => false)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_fixpoint_carrier_with_a_case_argument :
  let declarations := (unit_eta_env ++ firstn 1 direct_env)%list in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let carrier_function :=
    {| TemplateBasicAst.dname := label;
       TemplateBasicAst.dtype := Ast.tProd label direct_B ty;
       TemplateBasicAst.dbody := Ast.tLambda label direct_B product;
       TemplateBasicAst.rarg := 0 |} in
  let argument := ln_case [ln_case_branch direct_true; ln_case_branch direct_false] in
  let carrier := Ast.tApp (Ast.tFix [carrier_function] 0) [argument] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
     Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled declarations template_exact_universes (fun _ => false)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_projected_case_in_a_fixpoint_argument :
  let declarations := (unit_eta_env ++ direct_parameterized_env)%list in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let carrier_function :=
    {| TemplateBasicAst.dname := label;
       TemplateBasicAst.dtype := Ast.tProd label direct_B ty;
       TemplateBasicAst.dbody := Ast.tLambda label direct_B product;
       TemplateBasicAst.rarg := 0 |} in
  let field := ln_case [ln_case_branch direct_true; ln_case_branch direct_true] in
  let argument := Ast.tProj direct_parameterized_projection (direct_parameterized_box direct_B field) in
  let carrier := Ast.tApp (Ast.tFix [carrier_function] 0) [argument] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
     Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled declarations template_exact_universes (fun _ => false)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_projected_case_behind_nested_aliases :
  let field := ln_case [ln_case_branch direct_true; ln_case_branch direct_true] in
  let inner_name := TemplateDirectDeclarationTests.declaration_test_kn "inner_box_alias"%bs in
  let inner_alias := TemplateDirectDeclarationTests.declaration_test_constant
    (direct_parameterized_type direct_B) (Some (direct_parameterized_box direct_B field)) in
  let inner_projection := Ast.tProj direct_parameterized_projection (Ast.tConst inner_name []) in
  let name := TemplateDirectDeclarationTests.declaration_test_kn "box_alias"%bs in
  let alias := TemplateDirectDeclarationTests.declaration_test_constant
    (direct_parameterized_type direct_B) (Some (direct_parameterized_box direct_B inner_projection)) in
  let declarations := ((name, Ast.Env.ConstantDecl alias) ::
    (inner_name, Ast.Env.ConstantDecl inner_alias) :: unit_eta_env ++ direct_parameterized_env)%list in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let function := {| TemplateBasicAst.dname := label;
    TemplateBasicAst.dtype := Ast.tProd label direct_B ty;
    TemplateBasicAst.dbody := Ast.tLambda label direct_B product;
    TemplateBasicAst.rarg := 0 |} in
  let carrier := Ast.tApp (Ast.tFix [function] 0)
    [Ast.tProj direct_parameterized_projection (Ast.tConst name [])] in
  let locals := [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
    Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled declarations template_exact_universes (fun _ => true)
    (KFull.read_context locals)
    (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbn zeta.
  unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_carrier_with_a_compact_nat_case :
  let nat_name := TemplateDirectDeclarationTests.declaration_test_kn "Nat"%bs in
  let nat_family := mkInd nat_name 0 in
  let nat_env := [(nat_name, Ast.Env.InductiveDecl
    (direct_block Finite (direct_ind_body "Nat"%bs Sort.type0 Relevant
      [direct_ctor "zero"%bs (Ast.tRel 0) 0;
       direct_ctor "succ"%bs (Ast.tProd label (Ast.tRel 0) (Ast.tRel 1)) 1] [])))] in
  let argument := Ast.tCase
    {| ci_ind := nat_family; ci_npar := 0; ci_relevance := Relevant |}
    ln_case_predicate (Ast.tNat nat_family (NatLit.of_N 0))
    [ln_case_branch direct_true; {| Ast.bcontext := [label]; Ast.bbody := direct_false |}] in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let function := {| TemplateBasicAst.dname := label;
    TemplateBasicAst.dtype := Ast.tProd label direct_B ty;
    TemplateBasicAst.dbody := Ast.tLambda label direct_B product;
    TemplateBasicAst.rarg := 0 |} in
  let carrier := Ast.tApp (Ast.tFix [function] 0) [argument] in
  let locals := [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
    Ast.Env.vass label unit_eta_type] in
  let declarations := (nat_env ++ unit_eta_env ++ direct_parameterized_env)%list in
  KConv.run_coupled declarations template_exact_universes (fun _ => true)
    (KFull.read_context locals)
    (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbn zeta.
  unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_recursive_application_carrier :
  let nat_name := TemplateDirectDeclarationTests.declaration_test_kn "Nat"%bs in
  let nat_family := mkInd nat_name 0 in
  let nat_env := [(nat_name, Ast.Env.InductiveDecl
    (direct_block Finite (direct_ind_body "Nat"%bs Sort.type0 Relevant
      [direct_ctor "zero"%bs (Ast.tRel 0) 0;
       direct_ctor "succ"%bs (Ast.tProd label (Ast.tRel 0) (Ast.tRel 1)) 1] [])))] in
  let nat_type := Ast.tInd nat_family [] in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let predicate := {| Ast.puinst := []; Ast.pparams := [];
    Ast.pcontext := [label]; Ast.preturn := ty; Ast.pinvert := Some [] |} in
  let function := {| TemplateBasicAst.dname := label;
    TemplateBasicAst.dtype := Ast.tProd label nat_type ty;
    TemplateBasicAst.dbody := Ast.tLambda label nat_type (Ast.tCase
      {| ci_ind := nat_family; ci_npar := 0; ci_relevance := Relevant |}
      predicate (Ast.tRel 0)
      [ln_case_branch product;
       {| Ast.bcontext := [label]; Ast.bbody := Ast.tApp (Ast.tRel 2) [Ast.tRel 0] |}]);
    TemplateBasicAst.rarg := 0 |} in
  let carrier := Ast.tApp (Ast.tFix [function] 0) [Ast.tNat nat_family (NatLit.of_N 1)] in
  let locals := [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
    Ast.Env.vass label unit_eta_type] in
  let declarations := (nat_env ++ unit_eta_env ++ direct_parameterized_env)%list in
  KConv.run_coupled declarations template_exact_universes (fun _ => true)
    (KFull.read_context locals)
    (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbn zeta.
  unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_guarded_singleton_application_carrier :
  let proof_label := mkBindAnn nAnon Irrelevant in
  let carrier := Ast.tCase
    {| ci_ind := direct_proof; ci_npar := 0; ci_relevance := Relevant |}
    {| Ast.puinst := []; Ast.pparams := [];
       Ast.pcontext := [proof_label; label]; Ast.preturn := ty;
       Ast.pinvert := Some [direct_true] |}
    (Ast.tRel 0) [ln_case_branch (Ast.tProd label unit_eta_type unit_eta_type)] in
  let locals :=
    [Ast.Env.vass label (Ast.lift0 2 carrier); Ast.Env.vass label (Ast.lift0 1 carrier);
     Ast.Env.vass label unit_eta_type;
     Ast.Env.vass proof_label (Ast.mkApps (Ast.tInd direct_proof []) [direct_true])] in
  KConv.run_coupled (unit_eta_env ++ direct_env)%list template_exact_universes (fun _ => true)
    (KFull.read_context locals)
    (KFull.read 4 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 4 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbn zeta.
  unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_guarded_singleton_projection_carrier :
  let proof_label := mkBindAnn nAnon Irrelevant in
  let carrier := Ast.tCase
    {| ci_ind := direct_proof; ci_npar := 0; ci_relevance := Relevant |}
    {| Ast.puinst := []; Ast.pparams := [];
       Ast.pcontext := [proof_label; label]; Ast.preturn := ty;
       Ast.pinvert := Some [direct_true] |}
    (Ast.tRel 0) [ln_case_branch (direct_parameterized_type unit_eta_type)] in
  let locals :=
    [Ast.Env.vass label (Ast.lift0 1 carrier); Ast.Env.vass label carrier;
     Ast.Env.vass proof_label (Ast.mkApps (Ast.tInd direct_proof []) [direct_true])] in
  KConv.run_coupled (unit_eta_env ++ direct_parameterized_env)%list
    template_exact_universes (fun _ => true) (KFull.read_context locals)
    (KFull.read 3 (Ast.tProj direct_parameterized_projection (Ast.tRel 0)))
    (KFull.read 3 (Ast.tProj direct_parameterized_projection (Ast.tRel 1))) ↦ Some true.
Proof.
  cbn zeta.
  unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Local Definition nested_singleton_type_case index motive receiver body :=
  Ast.tCase
    {| ci_ind := direct_proof; ci_npar := 0; ci_relevance := Relevant |}
    {| Ast.puinst := []; Ast.pparams := [];
       Ast.pcontext := [irrelevant_label; label]; Ast.preturn := motive;
       Ast.pinvert := Some [index] |}
    receiver [ln_case_branch body].

Local Definition nested_singleton_sort_carrier :=
  let higher := Ast.tSort (Sort.super Sort.type0) in
  let top := Ast.tSort (Sort.super (Sort.super Sort.type0)) in
  nested_singleton_type_case direct_true
    (nested_singleton_type_case (Ast.tRel 1) top (Ast.tRel 0) higher) (Ast.tRel 0) ty.

Local Definition nested_singleton_sort_locals :=
  ([Ast.Env.vass label (Ast.lift0 1 nested_singleton_sort_carrier);
   Ast.Env.vass label nested_singleton_sort_carrier] ++ kernel_singleton_context)%list.

Local Definition nested_singleton_sort_guard :=
  KSubst.prepare_singleton_request direct_env template_exact_universes
    (KFull.read_context nested_singleton_sort_locals) Relevant
    (KFull.read 3 (Ast.lift0 2 nested_singleton_sort_carrier)).

Local Fixpoint counted_trace_cost (trace : test_trace) : nat :=
  match trace with
  | trace_ret => 1
  | trace_call called rest => S (counted_trace_cost called + counted_trace_cost rest)
  end.

Local Lemma counted_trace_execution {Q R}
    (step : forall q : Q, orec Q R (R q)) trace :
  forall q (tree : orec Q R (R q)) answer,
    trace_run step trace tree = Some answer ->
    TemplateDeltaFreeTotality.execution_work step tree answer (counted_trace_cost trace).
Proof.
  induction trace as [|called IHcall rest IHrest]; intros q tree answer ran;
    destruct tree as [value|condition next|query next];
    cbn [trace_run counted_trace_cost] in *; try discriminate ran.
  - injection ran as <-. constructor.
  - destruct (trace_run step called (step query)) as [intermediate|] eqn:child;
      try discriminate ran.
    exact (@TemplateDeltaFreeTotality.work_call Q R step q query next intermediate answer
      (counted_trace_cost called) (counted_trace_cost rest)
      (IHcall query _ intermediate child) (IHrest q _ answer ran)).
Qed.

Local Ltac counted_execution :=
  lazymatch goal with
  | |- @TemplateDeltaFreeTotality.execution_work ?Q ?R ?step ?q ?tree ?answer ?cost =>
    trace_certificate step tree ltac:(fun value trace =>
      refine (@counted_trace_execution Q R step trace q tree answer _);
      vm_compute; reflexivity)
  end.

(** The reference comparison of two distinct relatives does not expose
    their declaration types. LN carrier inference exposes the left
    declaration type, whose singleton guard has more reference work. *)
Example nested_singleton_carrier_guard_exceeds_sorted_comparison_work :
  match nested_singleton_sort_guard with
  | None => False
  | Some request =>
    let backend := template_completed_backend direct_env template_exact_universes in
    request.(KSubst.singleton_locals) = KFull.read_context nested_singleton_sort_locals /\
    TemplateDeltaFreeWork.split_calls direct_env template_exact_universes backend
      (split_compare nested_singleton_sort_locals ty (Sort.super Sort.type0)
        nested_singleton_sort_locals ty (Sort.super Sort.type0) (Ast.tRel 0) (Ast.tRel 1))
      (Some false) 11 /\
    TemplateDeltaFreeWork.local_calls direct_env template_exact_universes backend
      (request_compare nested_singleton_sort_locals ty (Sort.super Sort.type0)
        (KFull.close 3 request.(KSubst.singleton_left))
        (KFull.close 3 request.(KSubst.singleton_right))) (Some true) 41
  end.
Proof.
  cbv zeta.
  unfold nested_singleton_sort_guard.
  cbn.
  split; [reflexivity|].
  split.
  - unfold TemplateDeltaFreeWork.split_calls. counted_execution.
  - unfold TemplateDeltaFreeWork.local_calls, TemplateDeltaFreeWork.split_calls.
    counted_execution.
Qed.

Example kernel_coupled_comparison_replays_the_nested_singleton_guard :
  KConv.run_coupled direct_env template_exact_universes (fun _ => false)
    (KFull.read_context nested_singleton_sort_locals)
    (KFull.read 3 (Ast.tRel 0)) (KFull.read 3 (Ast.tRel 1)) ↦ Some false.
Proof.
  unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_sorted_comparison_skips_the_nested_singleton_carrier :
  KConv.run_coupled_sorted direct_env template_exact_universes (fun _ => false)
    (KFull.read_context nested_singleton_sort_locals)
    (KFull.read 3 (Ast.tRel 0)) (KFull.read 3 (Ast.tRel 1)) ↦ Some false.
Proof.
  unfold KConv.run_coupled_sorted.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_sorted_product_compares_under_a_sorted_binder :
  KConv.run_coupled_sorted direct_env template_exact_universes (fun _ => false)
    (KFull.read_context nested_singleton_sort_locals)
    (KFull.read 3 (Ast.tProd label ty (Ast.tRel 1)))
    (KFull.read 3 (Ast.tProd label ty (Ast.tRel 2))) ↦ Some false.
Proof.
  unfold KConv.run_coupled_sorted.
  enter_coupled_graph.
  coupled_graph_using ltac:(fun request =>
    lazymatch request with
    | KConv.comparison_request _ => fail "Expected only sorted comparisons and exposures"
    | _ => idtac
    end).
Qed.

Example kernel_coupled_comparison_exposes_cases_behind_carrier_aliases :
  let branches := [ln_case_branch direct_true; ln_case_branch direct_true] in
  let inner := TemplateDirectDeclarationTests.declaration_test_kn "inner_case_alias"%bs in
  let outer := TemplateDirectDeclarationTests.declaration_test_kn "outer_case_alias"%bs in
  let inner_body := TemplateDirectDeclarationTests.declaration_test_constant direct_B
    (Some (ln_case branches)) in
  let outer_body := TemplateDirectDeclarationTests.declaration_test_constant direct_B
    (Some (Ast.tCase ln_case_info ln_case_predicate (Ast.tConst inner []) branches)) in
  let argument := Ast.tConst outer [] in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let function := {| TemplateBasicAst.dname := label;
    TemplateBasicAst.dtype := Ast.tProd label direct_B ty;
    TemplateBasicAst.dbody := Ast.tLambda label direct_B product;
    TemplateBasicAst.rarg := 0 |} in
  let carrier := Ast.tApp (Ast.tFix [function] 0) [argument] in
  let locals := [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
    Ast.Env.vass label unit_eta_type] in
  let declarations := ((outer, Ast.Env.ConstantDecl outer_body) ::
    (inner, Ast.Env.ConstantDecl inner_body) :: unit_eta_env ++ direct_parameterized_env)%list in
  KConv.run_coupled declarations template_exact_universes (fun _ => true)
    (KFull.read_context locals)
    (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbn zeta.
  unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_cases_behind_local_carrier_aliases :
  let branches := [ln_case_branch direct_true; ln_case_branch direct_true] in
  let inner := ln_case branches in
  let outer := Ast.tCase ln_case_info ln_case_predicate (Ast.tRel 0) branches in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let function := {| TemplateBasicAst.dname := label;
    TemplateBasicAst.dtype := Ast.tProd label direct_B ty;
    TemplateBasicAst.dbody := Ast.tLambda label direct_B product;
    TemplateBasicAst.rarg := 0 |} in
  let carrier index := Ast.tApp (Ast.tFix [function] 0) [Ast.tRel index] in
  let locals := [Ast.Env.vass label (carrier 2); Ast.Env.vass label (carrier 1);
    Ast.Env.vass label unit_eta_type; Ast.Env.vdef label outer direct_B;
    Ast.Env.vdef label inner direct_B] in
  KConv.run_coupled (unit_eta_env ++ direct_parameterized_env)%list template_exact_universes
    (fun _ => true) (KFull.read_context locals)
    (KFull.read 5 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 5 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbn zeta.
  unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_cofix_projection_in_a_carrier :
  let stream :=
    {| TemplateBasicAst.dname := label;
       TemplateBasicAst.dtype := direct_S;
       TemplateBasicAst.dbody := Ast.mkApps (Ast.tConstruct direct_stream 0 [])
         [ln_case [ln_case_branch direct_true; ln_case_branch direct_true]; Ast.tRel 0];
       TemplateBasicAst.rarg := 0 |} in
  let argument := Ast.tProj (mkProjection direct_stream 0 0) (Ast.tCoFix [stream] 0) in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let function := {| TemplateBasicAst.dname := label;
    TemplateBasicAst.dtype := Ast.tProd label direct_B ty;
    TemplateBasicAst.dbody := Ast.tLambda label direct_B product;
    TemplateBasicAst.rarg := 0 |} in
  let carrier := Ast.tApp (Ast.tFix [function] 0) [argument] in
  let locals := [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
    Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled (unit_eta_env ++ direct_env)%list template_exact_universes (fun _ => true)
    (KFull.read_context locals)
    (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbn zeta.
  unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_successive_carrier_cases :
  let declarations := (unit_eta_env ++ direct_parameterized_env)%list in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let inner := Ast.tCase ln_case_info
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := ty; Ast.pinvert := Some [] |}
    (Ast.tProj direct_parameterized_projection (direct_parameterized_box direct_B direct_true))
    [ln_case_branch product; ln_case_branch product] in
  let carrier := Ast.tCase ln_case_info
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := ty; Ast.pinvert := Some [] |}
    direct_true [ln_case_branch inner; ln_case_branch inner] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
     Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled declarations template_exact_universes (fun _ => false)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_case_with_a_projected_receiver :
  let declarations := (unit_eta_env ++ direct_parameterized_env)%list in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let carrier := Ast.tCase ln_case_info
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := ty; Ast.pinvert := Some [] |}
    (Ast.tProj direct_parameterized_projection (direct_parameterized_box direct_B direct_true))
    [ln_case_branch product; ln_case_branch product] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
     Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled declarations template_exact_universes (fun _ => false)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_case_revealed_by_carrier_beta :
  let declarations := (unit_eta_env ++ firstn 1 direct_env)%list in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let boolean_branches := [ln_case_branch direct_true; ln_case_branch direct_true] in
  let nested_receiver := Ast.tCase ln_case_info ln_case_predicate
    (ln_case boolean_branches) boolean_branches in
  let carrier := Ast.tCase ln_case_info
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := ty; Ast.pinvert := Some [] |}
    (Ast.mkApps (Ast.tLambda label direct_B nested_receiver) [direct_true])
    [ln_case_branch product; ln_case_branch product] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
     Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled declarations template_exact_universes (fun _ => false)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_constructor_case_carrier :
  let declarations := (unit_eta_env ++ firstn 1 direct_env)%list in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let carrier := Ast.tCase ln_case_info
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := ty; Ast.pinvert := Some [] |}
    (Ast.mkApps (Ast.tLambda label direct_B (Ast.tRel 0)) [direct_true])
    [ln_case_branch product; ln_case_branch product] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
     Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled declarations template_exact_universes (fun _ => true)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_nested_case_carrier :
  let declarations := (unit_eta_env ++ firstn 1 direct_env)%list in
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let carrier := Ast.tCase ln_case_info
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := ty; Ast.pinvert := Some [] |}
    (ln_case [ln_case_branch direct_true; ln_case_branch direct_true])
    [ln_case_branch product; ln_case_branch product] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
     Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled declarations template_exact_universes (fun _ => true)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_nested_case_behind_an_alias :
  let product := Ast.tProd label unit_eta_type unit_eta_type in
  let carrier := Ast.tCase ln_case_info
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := ty; Ast.pinvert := Some [] |}
    (ln_case [ln_case_branch direct_true; ln_case_branch direct_true])
    [ln_case_branch product; ln_case_branch product] in
  let name := TemplateDirectDeclarationTests.declaration_test_kn "nested_case_carrier"%bs in
  let alias := TemplateDirectDeclarationTests.declaration_test_constant ty (Some carrier) in
  let declarations := ((name, Ast.Env.ConstantDecl alias) ::
    unit_eta_env ++ firstn 1 direct_env)%list in
  let carrier := Ast.tConst name [] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
     Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled declarations template_exact_universes (fun _ => true)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_composes_carrier_head_reductions :
  let mkname := TemplateDirectDeclarationTests.declaration_test_kn in
  let mkconstant := TemplateDirectDeclarationTests.declaration_test_constant ty in
  let base := mkname "composed_carrier_base"%bs in
  let alias := mkname "composed_carrier_alias"%bs in
  let definitions :=
    [(alias, Ast.Env.ConstantDecl (mkconstant
      (Some (Ast.tLetIn label (Ast.tConst base []) ty (Ast.tRel 0)))));
     (base, Ast.Env.ConstantDecl (mkconstant
      (Some (Ast.tProd label unit_eta_type unit_eta_type))))] in
  let carrier := Ast.mkApps (Ast.tLambda label ty (Ast.tRel 2)) [unit_eta_type] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier;
     Ast.Env.vass label unit_eta_type; Ast.Env.vdef label (Ast.tConst alias []) ty] in
  KConv.run_coupled (definitions ++ unit_eta_env)%list template_exact_universes (fun _ => true)
    locals (KFull.read 4 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 4 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_substituted_carrier_head :
  let carrier := Ast.mkApps
    (Ast.tLambda label ty
      (Ast.mkApps (Ast.tLambda label ty (Ast.tRel 0))
        [Ast.mkApps
          (Ast.tLambda label ty (Ast.tProd label (Ast.tRel 0) (Ast.tRel 1)))
          [Ast.tRel 0]]))
    [unit_eta_type] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier; Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled unit_eta_env template_exact_universes (fun _ => false)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_let_after_carrier_beta :
  let carrier := Ast.mkApps
    (Ast.tLambda label ty
      (Ast.tLetIn label (Ast.tRel 0) ty (Ast.tProd label (Ast.tRel 0) (Ast.tRel 1))))
    [unit_eta_type] in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier; Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled unit_eta_env template_exact_universes (fun _ => false)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_reads_a_chain_of_carrier_lets :
  let carrier := Ast.tLetIn label unit_eta_type ty
    (Ast.tLetIn label (Ast.tRel 0) ty (Ast.tProd label (Ast.tRel 0) (Ast.tRel 1))) in
  let locals := KFull.read_context
    [Ast.Env.vass label carrier; Ast.Env.vass label carrier; Ast.Env.vass label unit_eta_type] in
  KConv.run_coupled unit_eta_env template_exact_universes (fun _ => false)
    locals (KFull.read 3 (Ast.mkApps (Ast.tRel 0) [Ast.tRel 2]))
    (KFull.read 3 (Ast.mkApps (Ast.tRel 1) [Ast.tRel 2])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_follows_a_chain_of_local_carriers :
  let carrier := Ast.tProd label unit_eta_type unit_eta_type in
  let locals := KFull.read_context
    [Ast.Env.vass label (Ast.tRel 1); Ast.Env.vass label (Ast.tRel 0);
     Ast.Env.vdef label (Ast.tRel 0) ty; Ast.Env.vdef label carrier ty] in
  KConv.run_coupled unit_eta_env template_exact_universes (fun _ => false)
    locals (KFull.read 4 (Ast.tRel 0)) (KFull.read 4 (Ast.tRel 1)) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_reads_a_beta_carrier :
  let carrier := Ast.mkApps
    (Ast.tLambda label ty (Ast.tProd label (Ast.tRel 0) (Ast.tRel 1))) [unit_eta_type] in
  let locals := KFull.read_context [Ast.Env.vass label carrier; Ast.Env.vass label carrier] in
  KConv.run_coupled unit_eta_env template_exact_universes (fun _ => false)
    locals (KFull.read 2 (Ast.tRel 0)) (KFull.read 2 (Ast.tRel 1)) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_specializes_a_dependent_record_carrier :
  let name := TemplateDirectDeclarationTests.declaration_test_kn "opaque_family"%bs in
  let opaque := TemplateDirectDeclarationTests.declaration_test_constant
    (Ast.tProd label ty (Ast.tRel 0)) None in
  let declarations := (name, Ast.Env.ConstantDecl opaque) :: unit_eta_env in
  let ctx := [Ast.Env.vass label (Ast.tProd label unit_eta_type ty)] in
  KConv.run_coupled declarations template_exact_universes (fun _ => false)
    (KFull.read_context ctx)
    (KFull.read 1 (Ast.mkApps (Ast.tRel 0) [Ast.mkApps (Ast.tConst name []) [unit_eta_type]]))
    (KFull.read 1 (Ast.mkApps (Ast.tRel 0) [Ast.tConstruct direct_wrapper 0 []])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_reduces_array_elements :
  let u := Universe.make LevelExpr.type1 in
  let domain := Ast.tSort (Sort.super Sort.type0) in
  let element := Ast.mkApps (Ast.tLambda label domain (Ast.tRel 0)) [ty] in
  KConv.run_coupled [] template_exact_universes (fun _ => false) []
    (KFull.read 0 (Ast.tArray u [element] ty domain))
    (KFull.read 0 (Ast.tArray u [ty] ty domain)) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_reduces_an_inductive_argument :
  let argument := Ast.mkApps (Ast.tLambda label ty (Ast.tRel 0)) [direct_B] in
  KConv.run_coupled direct_parameterized_env template_exact_universes (fun _ => false) []
    (KFull.read 0 (direct_parameterized_type argument))
    (KFull.read 0 (direct_parameterized_type direct_B)) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_reduces_a_constructor_field :
  let box field := Ast.mkApps (Ast.tConstruct direct_parameterized_variant 0 [])
    [direct_B; field] in
  let field := Ast.mkApps (Ast.tLambda label direct_B (Ast.tRel 0)) [direct_true] in
  KConv.run_coupled direct_parameterized_case_env template_exact_universes
    (fun _ => false) [] (KFull.read 0 (box field)) (KFull.read 0 (box direct_true))
    ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_rejects_an_applied_constructor_against_a_local :
  let carrier := Ast.mkApps (Ast.tInd direct_parameterized_variant []) [direct_B] in
  let constructor := Ast.mkApps (Ast.tConstruct direct_parameterized_variant 0 [])
    [direct_B; direct_true] in
  let locals := KFull.read_context [Ast.Env.vass label carrier] in
  KConv.run_coupled direct_parameterized_case_env template_exact_universes
    (fun _ => false) locals (KFull.read 1 constructor) (KFull.read 1 (Ast.tRel 0))
    ↦ Some false.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_reaches_record_eta_under_a_function_binder :
  let carrier := Ast.tProd label ty unit_eta_type in
  let ctx := [Ast.Env.vass label carrier; Ast.Env.vass label carrier] in
  KConv.run_coupled unit_eta_env template_exact_universes (fun _ => false)
    (KFull.read_context ctx) (KFull.read 2 (Ast.tRel 0)) (KFull.read 2 (Ast.tRel 1)) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_record_carrier_alias :
  let name := TemplateDirectDeclarationTests.declaration_test_kn "unit_alias"%bs in
  let alias := TemplateDirectDeclarationTests.declaration_test_constant ty (Some unit_eta_type) in
  let declarations := (name, Ast.Env.ConstantDecl alias) :: unit_eta_env in
  let ctx := [Ast.Env.vass label (Ast.tConst name [])] in
  KConv.run_coupled declarations template_exact_universes (fun _ => true)
    (KFull.read_context ctx) (KFull.read 1 (Ast.tRel 0))
    (KFull.read 1 (Ast.tConstruct direct_wrapper 0 [])) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_function_carrier_alias :
  let name := TemplateDirectDeclarationTests.declaration_test_kn "function_alias"%bs in
  let base_name := TemplateDirectDeclarationTests.declaration_test_kn "function_base"%bs in
  let carrier := Ast.tLetIn label unit_eta_type ty (Ast.tProd label (Ast.tRel 0) (Ast.tRel 1)) in
  let base := TemplateDirectDeclarationTests.declaration_test_constant ty (Some carrier) in
  let alias := TemplateDirectDeclarationTests.declaration_test_constant ty (Some (Ast.tConst base_name [])) in
  let declarations := (name, Ast.Env.ConstantDecl alias) ::
    (base_name, Ast.Env.ConstantDecl base) :: unit_eta_env in
  let ctx := [Ast.Env.vass label (Ast.tConst name []); Ast.Env.vass label (Ast.tConst name [])] in
  KConv.run_coupled declarations template_exact_universes (fun _ => true)
    (KFull.read_context ctx) (KFull.read 2 (Ast.tRel 0)) (KFull.read 2 (Ast.tRel 1)) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_checks_branches_of_a_stuck_case :
  let declarations := firstn 1 direct_env in
  let locals := KFull.read_context [Ast.Env.vass label direct_B] in
  let branch_redex := Ast.mkApps (Ast.tLambda label direct_B (Ast.tRel 0)) [direct_true] in
  let subject value := Ast.tCase ln_case_info ln_case_predicate (Ast.tRel 0)
    [ln_case_branch value; ln_case_branch direct_false] in
  KConv.run_coupled declarations template_exact_universes (fun _ => false) locals
    (KFull.read 1 (subject branch_redex)) (KFull.read 1 (subject direct_true)) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_checks_an_applied_stuck_case :
  let predicate :=
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := ln_boolean_function; Ast.pinvert := Some [] |} in
  let identity := Ast.tLambda label direct_B (Ast.tRel 0) in
  let redex := Ast.tApp (Ast.tLambda label ln_boolean_function (Ast.tRel 0)) [identity] in
  let apply_case branch := Ast.tApp
    (Ast.tCase ln_case_info predicate (Ast.tRel 0)
      [ln_case_branch branch; ln_case_branch identity]) [direct_true] in
  let locals := KFull.read_context [Ast.Env.vass label direct_B] in
  KConv.run_coupled direct_env template_exact_universes (fun _ => true)
    locals (KFull.read 1 (apply_case redex)) (KFull.read 1 (apply_case identity)) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_reads_the_motive_of_a_stuck_case :
  let declarations := (unit_eta_env ++ firstn 1 direct_env)%list in
  let locals := KFull.read_context [Ast.Env.vass label direct_B; Ast.Env.vass label direct_B] in
  let unit_value := Ast.tConstruct direct_wrapper 0 [] in
  let subject receiver := Ast.tCase ln_case_info
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
       Ast.preturn := unit_eta_type; Ast.pinvert := Some [] |}
    receiver [ln_case_branch unit_value; ln_case_branch unit_value] in
  KConv.run_coupled declarations template_exact_universes (fun _ => false) locals
    (KFull.read 2 (subject (Ast.tRel 0))) (KFull.read 2 (subject (Ast.tRel 1))) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_reads_a_dependent_projection_carrier :
  let declarations := (unit_eta_env ++ firstn 1 direct_parameterized_env)%list in
  let carrier := direct_parameterized_type unit_eta_type in
  let locals := KFull.read_context [Ast.Env.vass label carrier; Ast.Env.vass label carrier] in
  let field n := Ast.tProj direct_parameterized_projection (Ast.tRel n) in
  KConv.run_coupled declarations template_exact_universes (fun _ => false) locals
    (KFull.read 2 (field 0)) (KFull.read 2 (field 1)) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_exposes_a_projection_carrier_alias :
  let name := TemplateDirectDeclarationTests.declaration_test_kn "record_alias"%bs in
  let alias := TemplateDirectDeclarationTests.declaration_test_constant ty
    (Some (direct_parameterized_type unit_eta_type)) in
  let declarations := ((name, Ast.Env.ConstantDecl alias) ::
    unit_eta_env ++ firstn 1 direct_parameterized_env)%list in
  let carrier := Ast.tConst name [] in
  let locals := KFull.read_context [Ast.Env.vass label carrier; Ast.Env.vass label carrier] in
  let field n := Ast.tProj direct_parameterized_projection (Ast.tRel n) in
  KConv.run_coupled declarations template_exact_universes (fun _ => true) locals
    (KFull.read 2 (field 0)) (KFull.read 2 (field 1)) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_coupled_comparison_accepts_irrelevant_locals_before_exposure :
  let carrier := Ast.mkApps (Ast.tInd direct_proof []) [direct_true] in
  let locals := KFull.read_context
    [Ast.Env.vass irrelevant_label carrier; Ast.Env.vass irrelevant_label carrier] in
  KConv.run_coupled direct_env template_exact_universes (fun _ => true) locals
    (KFull.read 2 (Ast.tRel 0)) (KFull.read 2 (Ast.tRel 1)) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph; constructor.
Qed.

Example kernel_coupled_comparison_accepts_renamed_product_binders_before_exposure :
  KConv.run_coupled [] template_exact_universes (fun _ => false)
    [] (KFull.read 0 (Ast.tProd label ty ty))
    (KFull.read 0 (Ast.tProd renamed_label ty ty)) ↦ Some true.
Proof.
  unfold KConv.run_coupled.
  enter_coupled_graph; constructor.
Qed.

Example kernel_coupled_comparison_accepts_renamed_products_after_exposure :
  let locals := KFull.read_context
    [Ast.Env.vdef label (Ast.tProd label ty ty) ty;
     Ast.Env.vdef label (Ast.tProd renamed_label ty ty) ty] in
  KConv.run_coupled [] template_exact_universes (fun _ => false) locals
    (KFull.read 2 (Ast.tRel 0)) (KFull.read 2 (Ast.tRel 1)) ↦ Some true.
Proof.
  cbv zeta. unfold KConv.run_coupled.
  enter_coupled_graph.
  do 2 (lazymatch goal with
    | |- @orec_graph ?Q ?B ?step ?q ?tree _ =>
      let tree := eval hnf in tree in
      lazymatch tree with
      | o_rec ?request ?next =>
        eapply (@rec_graph Q B step q request next); [coupled_graph|]
      end
    end).
  constructor.
Qed.

Example kernel_coupled_comparison_rejects_a_sort_product_mismatch :
  KConv.run_coupled [] template_exact_universes (fun _ => false)
    [] (KFull.read 0 ty) (KFull.read 0 (Ast.tProd label ty ty)) ↦ Some false.
Proof.
  unfold KConv.run_coupled.
  enter_coupled_graph; coupled_graph.
Qed.

Example kernel_head_step_does_not_reduce_an_irrelevant_case_receiver :
  let info := {| ci_ind := direct_proof; ci_npar := 0; ci_relevance := Irrelevant |} in
  let proof := Ast.tLetIn irrelevant_label (Ast.tConstruct direct_proof 0 [])
    (Ast.mkApps (Ast.tInd direct_proof []) [direct_true]) (Ast.tRel 0) in
  let subject := Ast.tCase info ln_case_predicate proof [ln_case_branch direct_true] in
  KSubst.contract_step direct_env template_exact_universes (fun _ => false) [] 1 Relevant
    (KFull.read 0 subject) = None.
Proof. reflexivity. Qed.

Example kernel_readback_distinguishes_a_bound_index_and_a_free_name :
  KFull.syntax (KFull.read 2 (Ast.tLambda label (Ast.tRel 0) (Ast.tRel 0))) =
    Ast.tLambda label (Ast.tRel 2) (Ast.tRel 0).
Proof. reflexivity. Qed.

Example kernel_readback_roundtrips_a_recursive_call :
  KFull.close 1 (KFull.read 1 (Ast.tFix [ln_recursive_call] 0)) =
    Ast.tFix [ln_recursive_call] 0.
Proof. reflexivity. Qed.

Local Definition complete_infer guard raw Γ :=
  TemplateLNComplete.infer direct_env template_exact_universes
    (backend := template_completed_backend direct_env template_exact_universes)
    (fun _ => true) always_instance guard raw Γ.

Example complete_inference_declines_a_dangling_index :
  complete_infer (fun _ _ _ => false) (Ast.tRel 1) [local_type] ↦ None.
Proof. apply hasdef_ret. Qed.

Example complete_inference_declines_a_nested_application_head :
  complete_infer (fun _ _ _ => false)
    (Ast.tApp (Ast.tApp identity [direct_B]) [direct_true]) [] ↦ None.
Proof. apply hasdef_ret. Qed.

Local Definition complete_identity : TemplateBasicAst.def Ast.term :=
  {| TemplateBasicAst.dname := label;
     TemplateBasicAst.dtype := Ast.tProd label ty ty;
     TemplateBasicAst.dbody := identity;
     TemplateBasicAst.rarg := 0 |}.

Example complete_inference_checks_guard_in_the_original_context :
  complete_infer
    (fun kind Γ block =>
       negb kind &&
       match Γ, block with
       | [decl], [definition] =>
         Nat.eqb (TemplateBasicAst.rarg definition) 0 &&
         match TemplateBasicAst.decl_body decl with Some _ => true | None => false end
       | _, _ => false
       end)%bool
    (Ast.tFix [complete_identity] 0) [local_def] ↦ Some (Ast.tProd label ty ty).
Proof.
  unfold complete_infer, complete_identity, identity, ty.
  rewrite TemplateLNComplete.infer_agrees.
  Timeout 20 ln_case_fixture.
Qed.

Example complete_inference_rejects_a_guard_decline :
  complete_infer (fun _ _ _ => false)
    (Ast.tFix [complete_identity] 0) [local_def] ↦ None.
Proof.
  unfold complete_infer, complete_identity, identity, ty.
  rewrite TemplateLNComplete.infer_agrees.
  Timeout 20 ln_case_fixture.
Qed.

Local Ltac observe_encoded_typing :=
  first [ solve [apply hasdef_ret]
        | solve [unfold KConv.expose_cached; apply KConv.run_cached_request_spec;
                 enter_coupled_graph; coupled_graph]
        | solve [apply KConv.run_cached_sorted_cumul_spec; unfold KConv.run_coupled_sorted_cumul;
                 enter_coupled_graph; coupled_graph]
        | solve [apply KConv.run_cached_cumul_spec; unfold KConv.run_coupled_cumul;
                 enter_coupled_graph; coupled_graph]
        | solve [unfold NS.run_short_cumul; enter_coupled_graph; coupled_graph]
        | solve [unfold NS.run_short_sorted_cumul; enter_coupled_graph; coupled_graph]
        | eapply hasdef_bind;
          [observe_encoded_typing | cbn beta iota zeta; observe_encoded_typing] ].

Local Definition ln_arity_test_guard : direct_staged_guard := fun _ _ _ _ _ _ _ => false.
Local Definition ln_arity_test_params := List.app arity_test_let arity_test_param.
Local Definition ln_arity_test_block :=
  arity_test_block ln_arity_test_params 1 [arity_test_canonical ln_arity_test_params arity_test_index].
Local Definition ln_arity_test_env := direct_prefix TemplateDirectDeclarationTests.declaration_test_univs
  MetaRocq.Common.Environment.Retroknowledge.empty [(TemplateDirectDeclarationTests.declaration_test_kn (Ast.Env.ind_name (arity_test_canonical [] [])), Ast.Env.InductiveDecl ln_arity_test_block)].

Example ln_checks_a_dependent_inductive_arity_with_a_local_definition :
  TemplateLNEnvironment.check_environment_with_ln_arities true ln_arity_test_guard ln_arity_test_env
  ↦ Some ln_arity_test_env.
Proof.
  unfold TemplateLNEnvironment.check_environment_with_ln_arities,
    TemplateLNEnvironment.check_environment_encoded,
    TemplateLNEnvironment.TemplateLNEnvironment.check_environment_using.
  replace (ssrbool.is_left
    (PCUICEnvUniverses.on_global_univs_dec (Ast.Env.universes ln_arity_test_env))) with true by reflexivity.
  unfold TemplateLNEnvironment.TemplateLNEnvironment.check_declarations_using, ln_arity_test_env.
  cbn [direct_prefix Ast.Env.universes Ast.Env.retroknowledge Ast.Env.declarations].
  observe_encoded_typing.
Qed.

Local Definition kernel_infer_fixture raw_context subject :=
  KTyping.infer direct_env template_exact_universes (fun _ => false) (fun _ => true)
    (fun _ _ => true) (fun _ _ _ => false)
    (KFull.read_context raw_context) (KFull.read (length raw_context) subject).

Example kernel_typing_reabstracts_a_dependent_identity_type :
  kernel_infer_fixture []
    (Ast.tLambda label (Ast.tSort Sort.type0)
      (Ast.tLambda label (Ast.tRel 0) (Ast.tRel 0))) ↦
    Some (KFull.read 0 (Ast.tProd label (Ast.tSort Sort.type0)
      (Ast.tProd label (Ast.tRel 0) (Ast.tRel 1)))).
Proof.
  unfold kernel_infer_fixture, KTyping.infer.
  cbn [length KFull.read_context KFull.syntax KFull.read KFull.read_at
    KFull.map_free_shared TemplateSyntaxSharing.syntax_equal KFull.map_free KFull.map_free_step KTyping.infer_at].
  unfold KTyping.infer_lambda, KTyping.infer_sort, KTyping.bind_some.
  observe_encoded_typing.
Qed.

Example kernel_typing_validates_a_constant_instance :
  KTyping.infer (global_identity Relevant) template_exact_universes
    (fun _ => false) (fun _ => true) (fun _ _ => false) (fun _ _ _ => false) []
    (KFull.read 0 (Ast.tConst global_key [])) ↦ None.
Proof. apply hasdef_ret. Qed.

Example kernel_typing_checks_the_declared_natural_family :
  KTyping.infer tr_declarations template_exact_universes
    (fun _ => false) (fun _ => true) (fun _ _ => true) (fun _ _ _ => false) []
    (KFull.read 0 (Ast.tNat ln_test_nat (NatLit.of_N 42%N))) ↦
  Some (KFull.read 0 (Ast.tInd ln_test_nat [])).
Proof. apply hasdef_ret. Qed.

Local Definition kernel_declaration_fixture relevance :=
  KTyping.check_declaration direct_env template_exact_universes
    (fun _ => false) (fun _ => true) (fun _ _ => true) (fun _ _ _ => false) [] relevance
    (KFull.read 0 (Ast.tSort (Sort.super Sort.type0)))
    (Some (KFull.read 0 (Ast.tSort Sort.type0))).

Local Ltac observe_kernel_declaration :=
  unfold kernel_declaration_fixture, KTyping.check_declaration, KTyping.check_declaration_from_inference,
    KTyping.infer, KTyping.infer_sort, KTyping.check, KTyping.bind_some;
  cbn [length KFull.read_at KFull.read KFull.syntax KFull.map_free_shared
    TemplateSyntaxSharing.syntax_equal KFull.map_free KFull.map_free_step KTyping.infer_at];
  observe_encoded_typing.

Example kernel_typing_checks_a_declaration_body :
  kernel_declaration_fixture Relevant ↦ Some (Sort.super (Sort.super Sort.type0)).
Proof. observe_kernel_declaration. Qed.

Example kernel_typing_rejects_a_declaration_relevance_mismatch :
  kernel_declaration_fixture Irrelevant ↦ None.
Proof. observe_kernel_declaration. Qed.

Example kernel_typing_instantiates_an_encoded_projection :
  let locals := [TemplateBasicAst.mkdecl label None (direct_parameterized_type direct_B)] in
  KTyping.infer direct_parameterized_env template_exact_universes
    (fun _ => false) (fun _ => true) (fun _ _ => true) (fun _ _ _ => false) (KFull.read_context locals)
    (KFull.read 1 (Ast.tProj direct_parameterized_projection (Ast.tRel 0))) ↦
  Some (KFull.read 1 direct_B).
Proof.
  cbv zeta.
  unfold KTyping.infer.
  cbn [length KFull.read_context KFull.read KFull.read_at KFull.syntax
    KFull.map_free_shared TemplateSyntaxSharing.syntax_equal KFull.map_free KFull.map_free_step
    KTyping.infer_at].
  unfold KTyping.infer_projection, KTyping.bind_some.
  observe_encoded_typing.
Qed.

Module EncodedPrimitiveFixture.
Import MetaRocq.Common.Environment.Retroknowledge.
Local Definition declared := global_identity Relevant.
Local Definition registered :=
  {| retro_int63 := Some global_key; retro_float64 := None; retro_string := None;
     retro_array := Some global_key; retro_quot := None; retro_quot_mk := None;
     retro_eq := None |}.
Local Definition universes :=
  template_environment_universes UnivConstraintSet.empty registered (template_summary_of declared).
Local Definition infer := KTyping.infer declared universes
  (fun _ => false) (fun _ => true) (fun _ _ => true) (fun _ _ _ => false) [].

Example kernel_typing_reads_the_registered_scalar_type :
  infer (KFull.read 0 (Ast.tInt 0%uint63)) ↦
  Some (KFull.read 0 (Ast.tConst global_key [])).
Proof. apply hasdef_ret. Qed.

Example kernel_typing_checks_the_default_and_elements_of_an_array :
  let u := Universe.succ (Universe.make LevelExpr.type1) in
  infer (KFull.read 0
    (Ast.tArray u [Ast.tSort Sort.type0] (Ast.tSort Sort.type0) (Ast.tSort Sort.type1))) ↦
  Some (KFull.read 0 (Ast.tApp (Ast.tConst global_key [u]) [Ast.tSort Sort.type1])).
Proof.
  cbv zeta.
  unfold infer, KTyping.infer.
  cbn [length KFull.read KFull.read_at KFull.syntax KFull.map_free_shared
    TemplateSyntaxSharing.syntax_equal KFull.map_free KFull.map_free_step KTyping.infer_at].
  unfold KTyping.infer_array, KTyping.check, KTyping.bind_some.
  observe_encoded_typing.
Qed.
End EncodedPrimitiveFixture.

Local Definition kernel_infer_record_fixture :=
  KTyping.infer direct_parameterized_env template_exact_universes
    (fun _ => false) (fun _ => true) (fun _ _ => true) (fun _ _ _ => false) [].

Local Ltac observe_kernel_global :=
  unfold kernel_infer_record_fixture, direct_parameterized_box,
    direct_parameterized_type, direct_B, direct_true;
  rewrite KTyping.infer_exact;
  cbn [length KFull.read KFull.read_at KFull.syntax KFull.map_free_shared
    TemplateSyntaxSharing.syntax_equal KFull.map_free KFull.map_free_step KTyping.infer_at];
  unfold KTyping.infer_spine, KTyping.infer_inductive, KTyping.infer_constructor;
  cbn beta iota zeta;
  unfold KTyping.check, KTyping.bind_some;
  observe_encoded_typing.

Example kernel_typing_checks_a_saturated_inductive :
  kernel_infer_record_fixture (KFull.read 0 (direct_parameterized_type direct_B)) ↦
  Some (KFull.read 0 (Ast.tSort (subst_instance_sort [] Sort.type0))).
Proof. observe_kernel_global. Qed.

Example kernel_typing_instantiates_a_saturated_constructor_type :
  kernel_infer_record_fixture (KFull.read 0 (direct_parameterized_box direct_B direct_true)) ↦
  Some (KFull.read 0 (direct_parameterized_type direct_B)).
Proof. observe_kernel_global. Qed.

Local Definition kernel_fix_typing_fixture guard :=
  KTyping.infer direct_env template_exact_universes
    (fun _ => false) (fun _ => true) (fun _ _ => true) guard
    (KFull.read_context [local_def]) (KFull.read 1 (Ast.tFix [complete_identity] 0)).

Local Ltac observe_kernel_fix_typing :=
  unfold kernel_fix_typing_fixture, complete_identity, identity, ty, KTyping.infer;
  cbn [length KFull.read_context KFull.read KFull.read_at KFull.syntax KFull.map_free_shared
    TemplateSyntaxSharing.syntax_equal KFull.map_free KFull.map_free_step KTyping.infer_at];
  unfold KTyping.infer_recursive, KTyping.infer_product, KTyping.infer_lambda,
    KTyping.infer_sort, KTyping.check, KTyping.bind_some;
  observe_encoded_typing.

Example kernel_typing_checks_a_fixpoint_with_the_original_guard :
  kernel_fix_typing_fixture (fun kind locals block =>
    andb (negb kind)
      (match locals, block with
       | [decl], [definition] =>
         andb (Nat.eqb (TemplateBasicAst.rarg definition) 0)
           (match TemplateBasicAst.decl_body decl with Some _ => true | None => false end)
       | _, _ => false
       end)) ↦ Some (KFull.read 1 (Ast.tProd label ty ty)).
Proof. observe_kernel_fix_typing. Qed.

Example kernel_typing_rejects_a_recursive_guard_decline :
  kernel_fix_typing_fixture (fun _ _ _ => false) ↦ None.
Proof. observe_kernel_fix_typing. Qed.

Local Definition kernel_bool_case_for_typing indices :=
  Ast.tCase ln_case_info
    {| Ast.puinst := []; Ast.pparams := []; Ast.pcontext := [label];
      Ast.preturn := direct_B; Ast.pinvert := indices |}
    direct_true [ln_case_branch direct_true; ln_case_branch direct_true].

Example kernel_typing_checks_a_case_with_its_motive_and_branches :
  kernel_infer_fixture [] (kernel_bool_case_for_typing (Some [])) ↦
    Some (KFull.read 0
      (Ast.mkApps (Ast.tLambda label direct_B direct_B) [direct_true])).
Proof.
  unfold kernel_infer_fixture, kernel_bool_case_for_typing, ln_case_branch, KTyping.infer.
  cbn [length KFull.read_context KFull.read_at KFull.read KFull.syntax KFull.map_free_shared
    TemplateSyntaxSharing.syntax_equal KFull.map_free KFull.map_free_step KTyping.infer_at].
  unfold KTyping.infer_case, KTyping.check_case_branches,
    KTyping.infer_sort, KTyping.check, KTyping.bind_some.
  observe_encoded_typing.
Qed.

Example kernel_typing_checks_the_nested_singleton_carrier :
  KTyping.check_term direct_env template_exact_universes
    (fun _ => false) (fun _ => true) (fun _ _ => true) (fun _ _ _ => false)
    (KFull.read_context kernel_singleton_context)
    (KFull.read 1 nested_singleton_sort_carrier)
    (KFull.read 1 (Ast.tSort (Sort.super Sort.type0))) ↦ Some tt.
Proof.
  unfold nested_singleton_sort_carrier, nested_singleton_type_case, ty,
    KTyping.check_term, KTyping.infer, KTyping.check.
  cbn [length KFull.read_context KFull.read KFull.read_at KFull.syntax
    KFull.map_free_shared TemplateSyntaxSharing.syntax_equal KFull.map_free KFull.map_free_step
    KTyping.infer_at].
  unfold KTyping.infer_case, KTyping.check_case_branches,
    KTyping.infer_sort, KTyping.check, KTyping.bind_some.
  observe_encoded_typing.
Qed.

Example kernel_typing_declines_a_case_without_inversion_indices :
  kernel_infer_fixture [] (kernel_bool_case_for_typing None) ↦ None.
Proof. apply hasdef_ret. Qed.

Local Definition kernel_cast_fixture declarations guard raw :=
  KTyping.infer_original declarations template_exact_universes (fun _ => true)
    (fun _ => true) (fun _ _ => true) guard [] raw.

Local Ltac observe_kernel_cast :=
  unfold kernel_cast_fixture, KTyping.infer_original;
  cbn [KTyping.infer_casts TemplateContract.cast_free TemplateContract.term_forall
    TemplateDirectCheckEliminations.direct_cast_view];
  unfold KTyping.infer, KTyping.infer_lambda, KTyping.infer_product,
    KTyping.infer_sort, KTyping.check, KTyping.bind_some;
  cbn [TemplateDirectCheckApplication.direct_saturated KTyping.apply_arguments];
  unfold KTyping.apply_argument, KTyping.check, KTyping.bind_some;
  cbn [length KFull.read_at KFull.read KFull.syntax KFull.map_free_shared
    TemplateSyntaxSharing.syntax_equal KFull.map_free KFull.map_free_step KTyping.infer_at];
  observe_encoded_typing.

Example kernel_typing_validates_a_cast_and_its_target :
  let expected := Ast.tSort (Sort.super Sort.type0) in
  let target := Ast.tCast expected Cast (Ast.tSort (Sort.super (Sort.super Sort.type0))) in
  kernel_cast_fixture [] (fun _ _ _ => false) (Ast.tCast ty Cast target) ↦ Some (KFull.read 0 expected).
Proof. cbv zeta. observe_kernel_cast. Qed.

Example kernel_typing_rejects_an_incompatible_cast_target :
  kernel_cast_fixture [] (fun _ _ _ => false) (Ast.tCast ty Cast (Ast.tSort Sort.sProp)) ↦ None.
Proof. observe_kernel_cast. Qed.

Example kernel_typing_checks_a_cast_beneath_a_binder :
  kernel_cast_fixture [] (fun _ _ _ => false) (Ast.tLambda label ty (Ast.tCast (Ast.tRel 0) Cast ty)) ↦
    Some (KFull.read 0 (Ast.tProd label ty ty)).
Proof. observe_kernel_cast. Qed.

Example kernel_typing_checks_a_cast_in_a_spine_argument :
  let domain := Ast.tSort (Sort.super Sort.type0) in
  kernel_cast_fixture [] (fun _ _ _ => false)
    (Ast.tApp (Ast.tLambda label domain (Ast.tRel 0)) [Ast.tCast ty Cast domain]) ↦
    Some (KFull.read 0 domain).
Proof. cbv zeta. observe_kernel_cast. Qed.

Example kernel_typing_rejects_an_incompatible_cast_in_a_spine_argument :
  let domain := Ast.tSort (Sort.super Sort.type0) in
  kernel_cast_fixture [] (fun _ _ _ => false)
    (Ast.tApp (Ast.tLambda label domain (Ast.tRel 0))
      [Ast.tCast ty Cast (Ast.tSort Sort.sProp)]) ↦ None.
Proof. cbv zeta. observe_kernel_cast. Qed.

Example kernel_typing_casts_recursive_bodies_before_calling_the_guard :
  let definition :=
    {| TemplateBasicAst.dname := label; TemplateBasicAst.dtype := Ast.tProd label ty ty;
       TemplateBasicAst.dbody := Ast.tLambda label ty (Ast.tCast (Ast.tRel 0) Cast ty);
       TemplateBasicAst.rarg := 0 |} in
  kernel_cast_fixture [] (fun is_cofix locals block =>
    match is_cofix, locals, block with
    | false, [], [def] => TemplateSyntaxEquality.eqb_template_term (TemplateBasicAst.dbody def) (Ast.tLambda label ty (Ast.tRel 0))
    | _, _, _ => false
    end) (Ast.tFix [definition] 0) ↦ Some (KFull.read 0 (Ast.tProd label ty ty)).
Proof.
  cbv zeta.
  unfold kernel_cast_fixture, KTyping.infer_original.
  cbn [KTyping.infer_casts TemplateContract.cast_free TemplateContract.term_forall
    TemplateDirectCheckEliminations.direct_cast_view].
  unfold KTyping.infer_recursive, KTyping.infer, KTyping.infer_product, KTyping.infer_lambda,
    KTyping.infer_sort, KTyping.check, KTyping.bind_some.
  cbn [length KFull.read_at KFull.read KFull.syntax KFull.map_free_shared
    TemplateSyntaxSharing.syntax_equal KFull.map_free KFull.map_free_step KTyping.infer_at].
  observe_encoded_typing.
Qed.

Example encoded_constant_checks_the_original_casts_and_returns_the_view :
  let declared_type := Ast.tSort (Sort.super Sort.type0) in
  let upper := Ast.tSort (Sort.super (Sort.super Sort.type0)) in
  let constant := TemplateDirectDeclarationTests.declaration_test_constant in
  TemplateLNConstantCheck.check_encoded_view [] template_exact_universes
    (fun _ => true) (fun _ _ => true) (fun _ _ _ => false)
    MetaRocq.Common.Environment.Retroknowledge.empty
    (TemplateDirectDeclarationTests.declaration_test_kn "cast"%bs)
    (constant (Ast.tCast declared_type Cast upper) (Some (Ast.tCast ty Cast declared_type))) ↦
    Some (constant declared_type (Some ty)).
Proof.
  cbv zeta.
  unfold TemplateLNConstantCheck.check_encoded_view,
    TemplateDirectDeclarationTests.declaration_test_constant,
    KTyping.check_declaration_with_casts, KTyping.check_declaration_from_inference,
    KTyping.infer_original.
  cbn [Ast.Env.cst_type Ast.Env.cst_body Ast.Env.cst_relevance Ast.Env.cst_quot option_map
    KTyping.infer_casts TemplateContract.cast_free TemplateContract.term_forall
    direct_constant_view TemplateDirectCheckEliminations.direct_cast_view].
  unfold KTyping.infer, KTyping.infer_sort, KTyping.check, KTyping.bind_some.
  cbn [length KFull.read_at KFull.read KFull.syntax KFull.map_free_shared
    TemplateSyntaxSharing.syntax_equal KFull.map_free KFull.map_free_step KTyping.infer_at].
  observe_encoded_typing.
Qed.

Local Definition quotient_type :=
  TemplateDirectQuotTests.quot_test_constant Environment.QuotType.

Local Definition cast_quotient sort :=
  {| Ast.Env.cst_type := Ast.tCast quotient_type.(Ast.Env.cst_type) Cast (Ast.tSort sort);
     Ast.Env.cst_body := quotient_type.(Ast.Env.cst_body);
     Ast.Env.cst_universes := quotient_type.(Ast.Env.cst_universes);
     Ast.Env.cst_relevance := quotient_type.(Ast.Env.cst_relevance);
     Ast.Env.cst_quot := quotient_type.(Ast.Env.cst_quot);
     Ast.Env.cst_height := quotient_type.(Ast.Env.cst_height);
     Ast.Env.cst_abbrev := quotient_type.(Ast.Env.cst_abbrev);
     Ast.Env.cst_opaque := quotient_type.(Ast.Env.cst_opaque) |}.

Local Ltac observe_encoded_quotient :=
  unfold cast_quotient, quotient_type;
  unfold TemplateLNConstantCheck.check_encoded_view, TemplateDirectQuotTests.quot_test_constant;
  cbn [Ast.Env.cst_type Ast.Env.cst_body Ast.Env.cst_relevance Ast.Env.cst_quot option_map
    TemplateContract.cast_free TemplateContract.term_forall andb];
  lazymatch goal with
  | |- p_bind (match ?schema with Some _ => _ | None => _ end) _ ↦ _ =>
      let checked := eval vm_compute in schema in
      replace schema with checked by (vm_compute; reflexivity)
  end;
  unfold KTyping.check_declaration_with_casts, KTyping.check_declaration_from_inference,
    KTyping.infer_original;
  cbn [KTyping.infer_casts TemplateContract.cast_free TemplateContract.term_forall
    TemplateDirectCheckEliminations.direct_cast_view];
  unfold KTyping.infer, KTyping.infer_sort, KTyping.check, KTyping.bind_some, KTyping.infer_product;
  cbn [length KFull.read_at KFull.read KFull.syntax KFull.map_free_shared
    TemplateSyntaxSharing.syntax_equal KFull.map_free KFull.map_free_step KTyping.infer_at];
  observe_encoded_typing.

Example encoded_quotient_validates_an_original_cast :
  let sort := PCUICQuotSchemaTyping.quot_sort TemplateDirectQuotTests.quot_kn
    TemplateDirectQuotTests.quot_mk_kn TemplateDirectQuotTests.eq_kn Environment.QuotType in
  TemplateLNConstantCheck.check_encoded_view TemplateDirectQuotTests.quot_test_inductives
    template_exact_universes (fun _ => true) (fun _ _ => true) (fun _ _ _ => false)
    TemplateDirectQuotTests.quot_test_retro TemplateDirectQuotTests.quot_kn
    (cast_quotient sort) ↦ Some quotient_type.
Proof. cbv zeta. observe_encoded_quotient. Qed.

Example encoded_quotient_rejects_an_incompatible_cast :
  TemplateLNConstantCheck.check_encoded_view TemplateDirectQuotTests.quot_test_inductives
    template_exact_universes (fun _ => true) (fun _ _ => true) (fun _ _ _ => false)
    TemplateDirectQuotTests.quot_test_retro TemplateDirectQuotTests.quot_kn
    (cast_quotient Sort.sProp) ↦ None.
Proof. observe_encoded_quotient. Qed.

Example staged_quotient_schema_accepts_after_cast_erasure :
  TemplateLNConstantCheck.check_staged_complete TemplateDirectQuotTests.quot_test_inductives
    template_exact_universes (fun _ => true) (fun _ _ => true) (fun _ _ _ => false)
    TemplateDirectQuotTests.quot_test_retro TemplateDirectQuotTests.quot_kn
    (cast_quotient Sort.sProp) ↦ Some quotient_type.
Proof.
  unfold TemplateLNConstantCheck.check_staged_complete, TemplateLNComplete.constant,
    cast_quotient, quotient_type, TemplateDirectQuotTests.quot_test_constant.
  cbn [Ast.Env.cst_quot].
  lazymatch goal with
  | |- p_bind (p_ret ?schema) _ ↦ _ =>
      let checked := eval vm_compute in schema in
      replace schema with checked by (vm_compute; reflexivity)
  end.
  eapply hasdef_bind; apply hasdef_ret.
Qed.

Example incompatible_quotient_cast_refutes_unrestricted_acceptance_transfer :
  ~ TemplateLNEnvironment.encoded_constant_acceptance
    [(TemplateDirectQuotTests.quot_kn, Ast.Env.ConstantDecl (cast_quotient Sort.sProp))].
Proof.
  intro transfer.
  destruct (transfer TemplateDirectQuotTests.quot_test_inductives template_exact_universes
    (fun _ => true) (fun _ _ => true) (fun _ _ _ => false)
    TemplateDirectQuotTests.quot_test_retro TemplateDirectQuotTests.quot_kn
    (cast_quotient Sort.sProp) quotient_type (or_introl eq_refl)
    staged_quotient_schema_accepts_after_cast_erasure) as [result observed].
  pose proof (TemplateDirectCheck.direct_hasdef_unique _ _ _
    encoded_quotient_rejects_an_incompatible_cast observed) as impossible.
  discriminate impossible.
Qed.
