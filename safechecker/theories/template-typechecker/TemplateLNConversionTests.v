(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List BinPos BinNat.
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateLNSyntax TemplateLNReadback TemplateLNContexts
  TemplateLNConversion TemplateLNInferenceComparison TemplateLNAtomicInference TemplateLNBinderInference TemplateConversion
  TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionSplitInferred
  TemplateConversionTestFixtures TemplateLNConstantCheck TemplateLNEnvironment
  TemplateDirectEnvCheck TemplateDirectDeclarationCheck TemplateLNComplete TemplateLNKernelReadback.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import TemplateConversionDirectTests.
From Partial Require Import PFix.
From Partial Require Import Partial.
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
       Ast.Env.cst_abbrev := false |})].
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
       Ast.Env.cst_abbrev := false |})].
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
     Ast.Env.cst_abbrev := false |}.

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
       Ast.Env.cst_abbrev := false |})].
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
    | |- infer_template_backend_conversion _ _ _ _ _ ↦ _ => test_opaque_delta_step
    | |- direct_check_with _ _ _ _ _ _ _ ↦ _ => unfold direct_check_with; ln_case_fixture
    | |- direct_check _ _ _ _ _ ↦ _ => unfold direct_check; ln_case_fixture
    | |- direct_head _ _ _ _ ↦ _ =>
        unfold direct_head, template_backend_run; cbn [template_completed_backend template_reference_backend template_split_execute];
        ln_fixture_split
    | |- direct_backend_cumul _ _ _ _ _ ↦ _ =>
        unfold direct_backend_cumul, template_cumul_policy_with;
        refine (proj1 (computational_pfix_graph_iff _ _ _) _);
        unfold graph; apply orec_returns_graph;
        cbn [template_cumul_policy_step];
        eapply orec_returns_bind;
          [ refine (TemplateConversionTwoContextsInferredTotal.o_lift_returns _ _ _ _);
            unfold template_cumul_conv, direct_cumul_run; test_opaque_delta_step
          | cbv beta iota; constructor ]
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
