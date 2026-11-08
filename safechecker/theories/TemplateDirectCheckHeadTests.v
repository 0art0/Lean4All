(* Distributed under the terms of the MIT license. *)
(** Direct global heads, including their use in dependent applications.
    Finite call graphs certify the test executions. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateSyntaxEquality TemplateConversion
  TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionSplitValues PartialFixpointGraph TemplateConversionTestFixtures
  TemplateDirectCheck TemplateDirectCheckHeads TemplateDirectCheckSpines TemplateDirectCheckArguments TemplateDirectCheckCasts.
From MetaRocq.SafeChecker Require Import TemplateConversionBackend TemplateDirectConversionModel.
From MetaRocq.SafeChecker Require Import TemplateConversionCumul.
From MetaRocq.SafeChecker Require PartialFixpoint.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope string_scope.

Definition heads_name := mkBindAnn nAnon Relevant.
Definition heads_unit := mkInd (MPfile [], "DirectUnit") 0.
Definition heads_box := mkInd (MPfile [], "DirectBox") 0.
Definition heads_indexed := mkInd (MPfile [], "DirectIndexed") 0.
Definition heads_decl (ind : inductive) params indices ctors : Ast.Env.global_decl :=
  Ast.Env.InductiveDecl
    {| Ast.Env.ind_finite := Finite;
       Ast.Env.ind_npars := template_assumptions params;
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
    template_direct_infer template_direct_infer_casts template_direct_infer_terms direct_cast_view direct_spine direct_product
    direct_lambda direct_let direct_apply direct_application direct_global_infer direct_global_checked_view direct_cast direct_sort direct_check direct_head
    direct_check_with direct_redex_head direct_product_view template_cumul_conv];
  lazymatch goal with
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
      unfold infer_template_backend_conversion, infer_template_conversion_with; heads_step
  | |- infer_template_conversion_split _ _ _ _ _ ↦ _ =>
      unfold infer_template_conversion_split, infer_template_conversion_with; heads_step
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
  | |- ?G => fail 1 "Unsupported execution goal:" G
  end.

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
