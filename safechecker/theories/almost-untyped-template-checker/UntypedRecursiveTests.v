From MetaRocq.UntypedSafeChecker Require Import UntypedNativeBytes.
From MetaRocq.SafeChecker Require Import TemplateNativeByteProbe.
(** Recursive comparisons retain the argument-first probe below binders. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.TemplatePCUIC Require Import TemplateNatLiteralComparison.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTestFixtures TemplateConversionLazyDelta TemplateConversionLazyDeltaBackend
 TemplateConversionDeltaHeights TemplateConversionLazyHead TemplateConversionLazyHeadTestFixtures
 TemplateConversionStructuralArguments TemplateConversionTwoContexts.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
 UntypedLazyDeltaTests.
From Partial Require Import Util Partial PFix.
Import ListNotations MRMonadNotation.
Open Scope bs_scope.

Lemma test_native_enter_with ds uv
 `{backend : template_split_driver ds uv} argument_compare Γ t u observed result
 (hint : TemplateNativeByteProbe.native_byte_pair_hint t u = None)
 (binary : template_native_disjoint t u = false)
 (passed : @template_backend_conversion_probe ds uv backend Γ t u ↦ None)
 (probed : UntypedRecursive.probe_with ds uv argument_compare Γ t u ↦ observed) :
 (match observed with
 | Some true => result = Some true
 | _ => orec_returns (native_recursive_step ds uv argument_compare)
       (Untyped.step ds uv (untyped_conv Γ t u)) result
 end) -> graph (native_recursive_step ds uv argument_compare) (untyped_conv Γ t u) result.
Proof.
 intro tail. unfold graph. cbn [native_recursive_step]. rewrite hint.
 cbn [UntypedRecursive.step_with].
 rewrite binary.
 refine (@grd_graph untyped_request untyped_response
   (native_recursive_step ds uv argument_compare) (untyped_conv Γ t u)
   _ _ result (proj1 passed) _).
 rewrite (proj2 passed (proj1 passed)).
 refine (@grd_graph untyped_request untyped_response
   (native_recursive_step ds uv argument_compare) (untyped_conv Γ t u)
   (defined (UntypedRecursive.probe_with ds uv argument_compare Γ t u)) _ result (proj1 probed) _).
 change (@orec_graph untyped_request untyped_response
   (native_recursive_step ds uv argument_compare) (untyped_conv Γ t u)
   (match value (UntypedRecursive.probe_with ds uv argument_compare Γ t u) (proj1 probed) with
   | Some true => o_ret (Some true)
   | _ => Untyped.step ds uv (untyped_conv Γ t u)
   end) result).
 rewrite (proj2 probed (proj1 probed)). destruct observed as [[|]|]; cbn in tail.
 - subst result. constructor.
 - now apply orec_returns_graph.
 - now apply orec_returns_graph.
Qed.

Ltac recursive_probe :=
 lazymatch goal with
 | |- @UntypedRecursive.probe ?ds ?uv ?backend ?ctx ?t ?u ↦ ?answer =>
   recursive_probe_with ds uv backend (@untyped_structural_argument_conversion ds uv backend) ctx t u
 | |- @UntypedRecursive.probe_with ?ds ?uv ?backend ?argument ?ctx ?t ?u ↦ ?answer =>
   recursive_probe_with ds uv backend argument ctx t u
 end
with recursive_probe_with ds uv backend argument ctx t u :=
 let left_relevance := eval vm_compute in (Untyped.template_relevance ds ctx t) in
 let right_relevance := eval vm_compute in (Untyped.template_relevance ds ctx u) in
 let disjoint := eval vm_compute in (template_native_disjoint t u) in
 let selected := eval vm_compute in
   (@template_backend_execute_selected ds uv backend (split_local (request_whnf ctx t)) ||
    @template_backend_execute_selected ds uv backend (split_local (request_whnf ctx u))) in
 lazymatch goal with |- _ ↦ ?answer =>
 change (@UntypedRecursive.probe_with ds uv backend argument ctx t u ↦ answer);
 unfold UntypedRecursive.probe_with, UntypedRecursivePolicy.probe_with;
 change ((if disjoint then p_ret None else
   match left_relevance, right_relevance with
  | Some Relevant, Some Relevant =>
    if selected then TemplateLazyHead.arguments_only ds uv argument ctx t u
    else @TemplateLazyHead.run ds uv backend argument ctx t u
  | _, _ => p_ret None end) ↦ answer);
 cbn beta iota zeta;
 first [apply hasdef_ret | paired_loop_exec recursive_leaf | paired_loop_probe recursive_leaf]
 end
with recursive_leaf :=
 first [lazymatch goal with
 | |- @untyped_structural_argument_conversion ?ds ?uv ?backend ?ctx ?t ?u ↦ ?answer =>
   unfold untyped_structural_argument_conversion, TemplateStructuralArguments.run;
   recursive_structural
 | |- TemplateStructuralArguments.compare _ _ _ _ _ _ ↦ _ => recursive_structural
 | |- @untyped_conversion ?ds ?uv ?backend ?ctx ?t ?u ↦ ?answer =>
   unfold untyped_conversion, untyped_recursive_conversion;
   apply untyped_recursive_graph_value; recursive_graph
 | |- @untyped_recursive_base_conversion ?ds ?uv ?backend ?ctx ?t ?u ↦ ?answer =>
   unfold untyped_recursive_base_conversion, untyped_recursive_conversion_with;
   apply untyped_recursive_graph_value_with; recursive_graph
 | |- @untyped_recursive_conversion_with ?ds ?uv ?backend ?argument ?ctx ?t ?u ↦ ?answer =>
   unfold untyped_recursive_conversion_with; apply untyped_recursive_graph_value_with; recursive_graph
 end | ld_exec]
with recursive_structural :=
 first [progress cbn [TemplateStructuralArguments.compare];
     paired_loop_probe recursive_leaf
 | paired_loop_probe recursive_leaf]
with recursive_tree :=
  first [apply returns_ret
  | lazymatch goal with
    | |- orec_returns _ (o_rec _ _) _ =>
      eapply returns_call; [recursive_graph | cbn; recursive_tree]
    | |- orec_returns _ (o_grd _ _) _ =>
      fail "unexpected nested guard"
    end
  | lazymatch goal with
    | |- orec_returns _ (if ?b then _ else _) _ =>
      let decision := eval vm_compute in b in
      let eqn := fresh "decision" in assert (eqn : b = decision) by (vm_compute; reflexivity);
      progress (rewrite eqn; cbn beta iota zeta); clear eqn; recursive_tree
    end
  | lazymatch goal with
    | |- orec_returns ?body ?tree ?result =>
      let reduced := eval hnf in tree in
      progress (change (orec_returns body reduced result)); recursive_tree
    end]

with recursive_graph :=
 first [lazymatch goal with
   | |- @graph _ _ (@native_recursive_step ?ds ?uv ?backend ?argument) (untyped_conv ?ctx ?t ?u) ?answer =>
       let certificate := constr:(ltac:(eexists;
         recursive_probe_with ds uv backend argument ctx t u) :
        {observed : option bool & @UntypedRecursive.probe_with ds uv backend argument ctx t u ↦ observed}) in
       let accepted := eval vm_compute in (projT1 certificate) in
       let observed_run := constr:(projT2 certificate) in
       eapply test_native_enter_with with (observed:=accepted);
         [vm_compute; reflexivity | vm_compute; reflexivity | apply hasdef_ret | exact observed_run
         | cbn beta iota zeta; first [reflexivity|recursive_tree]]
   end
 | lazymatch goal with
   | |- @graph _ _ ?body (untyped_conv ?ctx ?t ?u) ?answer =>
     let reduced := eval cbv beta delta [UntypedRecursive.step UntypedRecursive.base_step] in body in
     change (graph reduced (untyped_conv ctx t u) answer);
     lazymatch reduced with
     | @UntypedRecursive.step_with ?ds ?uv ?backend ?argument =>
       let certificate := constr:(ltac:(eexists;
         recursive_probe_with ds uv backend argument ctx t u) :
        {observed : option bool & @UntypedRecursive.probe_with ds uv backend argument ctx t u ↦ observed}) in
       let accepted := eval vm_compute in (projT1 certificate) in
       let observed_run := constr:(projT2 certificate) in
       eapply recursive_enter_with with (observed:=accepted);
         [vm_compute; reflexivity | apply hasdef_ret | exact observed_run
         | cbn beta iota zeta; first [reflexivity|recursive_tree]]
     end
   end
 | solve_partial_graph
 | apply orec_returns_graph; cbn [UntypedRecursive.step_with UntypedRecursive.step]; recursive_tree].

Example local_maps_expose_the_binding_before_the_loop :
 let call name := Ast.tApp (Ast.tConst (fst ld_kn, name) []) [Ast.tRel 0] in
 let mapped := call "[""Array"",""map""]@0" in
 UntypedRecursivePolicy.prefer_lazy mapped (Ast.tRel 1) = true /\
 UntypedRecursivePolicy.prefer_lazy (Ast.tRel 1) mapped = true /\
 UntypedRecursivePolicy.prefer_lazy mapped mapped = false /\
 UntypedRecursivePolicy.prefer_lazy (call "[""Array"",""isEmpty""]@0") (Ast.tRel 1) = false.
Proof. repeat split; reflexivity. Qed.

Definition recursive_alias := Ast.tConst ((fst ld_kn, "recursive_alias")) [].
Definition recursive_declarations :=
 ((fst ld_kn, "recursive_alias"), Ast.Env.ConstantDecl
   {| Ast.Env.cst_type := Ast.tSort Sort.type1;
      Ast.Env.cst_body := Some (Ast.tSort Sort.type0);
      Ast.Env.cst_universes := Monomorphic_ctx;
      Ast.Env.cst_relevance := Relevant; Ast.Env.cst_quot := None;
      Ast.Env.cst_height := 1; Ast.Env.cst_abbrev := false; Ast.Env.cst_opaque := false  |}) :: ld_declarations.
Definition recursive_domain := Ast.tSort Sort.type0.
Definition recursive_lambda body := Ast.tLambda ld_name recursive_domain body.

Example arguments_under_lambda :
 untyped_conversion recursive_declarations template_exact_universes []
   (recursive_lambda (Ast.tApp ld_f [Ast.tSort Sort.type0]))
   (recursive_lambda (Ast.tApp ld_f [(recursive_alias)])) ↦ Some true.
Proof.
 apply untyped_recursive_graph_value.
 cbv [recursive_declarations recursive_alias recursive_lambda recursive_domain]. recursive_graph.
Qed.

Definition recursive_beta body :=
 Ast.tApp (Ast.tLambda ld_name (Ast.tSort Sort.type1) body) [Ast.tSort Sort.type0].
Definition recursive_zeta body :=
 Ast.tLetIn ld_name (Ast.tSort Sort.type0) (Ast.tSort Sort.type1) body.

Example beta_exposes_constant_under_lambda :
 untyped_conversion recursive_declarations template_exact_universes []
  (recursive_lambda (recursive_beta (Ast.tApp ld_f [Ast.tSort Sort.type0])))
  (recursive_lambda (Ast.tApp ld_f [recursive_alias])) ↦ Some true.
Proof.
 apply untyped_recursive_graph_value.
 cbv [recursive_declarations recursive_alias recursive_lambda recursive_domain recursive_beta]. recursive_graph.
Qed.

Example zeta_exposes_constant_under_lambda :
 untyped_conversion recursive_declarations template_exact_universes []
  (recursive_lambda (recursive_zeta (Ast.tApp ld_f [Ast.tSort Sort.type0])))
  (recursive_lambda (Ast.tApp ld_f [recursive_alias])) ↦ Some true.
Proof.
 apply untyped_recursive_graph_value.
 cbv [recursive_declarations recursive_alias recursive_lambda recursive_domain recursive_zeta]. recursive_graph.
Qed.

Definition recursive_record : inductive :=
 {| inductive_mind := (fst ld_kn, "recursive_holder"); inductive_ind := 0 |}.
Definition recursive_projection : projection :=
 {| proj_ind := recursive_record; proj_npars := 0; proj_arg := 0 |}.
Definition recursive_project field :=
 Ast.tProj recursive_projection (Ast.tApp (Ast.tConstruct recursive_record 0 []) [field]).

Example projection_prepares_the_selected_field :
 TemplateDeltaHeights.prepare_head (recursive_project (Ast.tApp ld_f [recursive_alias])) =
 Ast.tApp ld_f [recursive_alias].
Proof. vm_compute. reflexivity. Qed.

Definition recursive_record_body : Ast.Env.mutual_inductive_body :=
 {| Ast.Env.ind_finite := BiFinite; Ast.Env.ind_npars := 0;
    Ast.Env.ind_npars_rec := 0; Ast.Env.ind_params := [];
    Ast.Env.ind_bodies :=
     [{| Ast.Env.ind_name := "recursive_holder"; Ast.Env.ind_indices := [];
         Ast.Env.ind_sort := Sort.super Sort.type1;
         Ast.Env.ind_type := Ast.tSort (Sort.super Sort.type1);
         Ast.Env.ind_kelim := IntoAny;
         Ast.Env.ind_ctors :=
          [{| Ast.Env.cstr_name := "recursive_makeHolder";
              Ast.Env.cstr_args := [Ast.Env.vass ld_name (Ast.tSort Sort.type1)];
              Ast.Env.cstr_indices := [];
              Ast.Env.cstr_type := Ast.tProd ld_name (Ast.tSort Sort.type1) (Ast.tRel 1);
              Ast.Env.cstr_arity := 1 |}];
         Ast.Env.ind_projs :=
          [{| Ast.Env.proj_name := "recursive_field";
              Ast.Env.proj_relevance := Relevant; Ast.Env.proj_type := Ast.tSort Sort.type1 |}];
         Ast.Env.ind_relevance := Relevant |}];
    Ast.Env.ind_universes := Monomorphic_ctx; Ast.Env.ind_variance := None |}.
Definition recursive_projection_declarations :=
 (recursive_record.(inductive_mind), Ast.Env.InductiveDecl recursive_record_body) :: recursive_declarations.

(** This is an execution-routing fixture: the selected field must expose its
    constant head before the reference projection evaluator is invoked. *)
Example projection_exposes_constant_under_lambda :
 untyped_conversion recursive_projection_declarations template_exact_universes []
  (recursive_lambda (recursive_project (Ast.tApp ld_f [Ast.tSort Sort.type0])))
  (recursive_lambda (Ast.tApp ld_f [recursive_alias])) ↦ Some true.
Proof.
 apply untyped_recursive_graph_value.
 cbv [recursive_projection_declarations recursive_record_body recursive_declarations recursive_alias recursive_lambda recursive_domain
   recursive_project recursive_projection recursive_record]. recursive_graph.
Qed.

Example arguments_under_product :
 untyped_conversion recursive_declarations template_exact_universes []
  (Ast.tProd ld_name recursive_domain (Ast.tApp ld_f [Ast.tSort Sort.type0]))
  (Ast.tProd ld_name recursive_domain (Ast.tApp ld_f [recursive_alias])) ↦ Some true.
Proof.
 apply untyped_recursive_graph_value.
 cbv [recursive_declarations recursive_alias recursive_domain]. recursive_graph.
Qed.

Example failed_arguments_under_lambda_fall_back :
 untyped_conversion recursive_declarations template_exact_universes []
  (recursive_lambda (Ast.tApp ld_f [Ast.tSort Sort.type0]))
  (recursive_lambda (Ast.tApp ld_f [Ast.tProd ld_name (Ast.tSort Sort.type0) (Ast.tSort Sort.type0)]))
  ↦ Some true.
Proof.
 apply untyped_recursive_graph_value.
 cbv [recursive_declarations recursive_alias recursive_lambda recursive_domain]. recursive_graph.
Qed.

(** Execute the public recursive entry without expanding it inside enclosing
    checker continuations. *)
Ltac test_recursive_delta_step finish :=
 lazymatch goal with
 | |- untyped_conversion _ _ _ _ _ ↦ _ =>
   apply untyped_recursive_graph_value; recursive_graph
 end.
