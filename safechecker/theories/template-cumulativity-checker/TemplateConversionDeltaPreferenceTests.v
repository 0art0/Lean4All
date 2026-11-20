(* Distributed under the terms of the MIT license. *)
(** Scheduling observations cannot authorize conversion. These certificates
    exercise their priority, refusal and callback-independence directly. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion
 TemplateConversionDeltaFocusStrictNext TemplateConversionDeltaPreference
 TemplateConversionLazyHead.
From Partial Require Import Partial.
Import ListNotations.
Local Open Scope string_scope.

Definition dp_name s : kername := (MPfile [],s).
Definition dp_const s := tConst (dp_name s) [].
Definition dp_sort := tSort Sort.type0.
Definition dp_binder := mkBindAnn nAnon Relevant.
Definition dp_decl body priority : Env.global_decl := Env.ConstantDecl
 {| Env.cst_type := dp_sort; Env.cst_body := Some body;
    Env.cst_universes := Monomorphic_ctx; Env.cst_relevance := Relevant;
    Env.cst_quot := None; Env.cst_height := priority; Env.cst_abbrev := false |}.
Definition dp_aliases :=
 [(dp_name "alias", dp_decl (dp_const "base") 1);
  (dp_name "base", dp_decl dp_sort 99)].

Example actual_dependency_overrides_misleading_heights :
 TemplateDeltaStrictNext.next_after_probe dp_aliases template_exact_universes
  (dp_const "alias",dp_const "base") = Some (dp_const "base",dp_const "base").
Proof. vm_compute. reflexivity. Qed.
Example dependency_order_is_symmetric :
 TemplateDeltaStrictNext.next_after_probe dp_aliases template_exact_universes
  (dp_const "base",dp_const "alias") = Some (dp_const "base",dp_const "base").
Proof. vm_compute. reflexivity. Qed.

Definition dp_marked :=
 [(dp_name "alias",dp_decl (dp_const "base") 0);
  (dp_name "base",dp_decl dp_sort 99)].
Example zero_priority_is_never_promoted :
 TemplateDeltaPreference.height dp_marked template_exact_universes
  (dp_const "alias",dp_const "base") (dp_const "alias") = 0.
Proof. vm_compute. reflexivity. Qed.
Example marked_alias_is_deferred :
 TemplateDeltaStrictNext.next_after_probe dp_marked template_exact_universes
  (dp_const "alias",dp_const "base") = Some (dp_const "alias",subst_instance [] dp_sort).
Proof. vm_compute. reflexivity. Qed.

Definition dp_projection : projection :=
 {| proj_ind := {| inductive_mind := dp_name "record"; inductive_ind := 0 |};
    proj_npars := 0; proj_arg := 0 |}.
Definition dp_wrapper := tLambda dp_binder dp_sort (tProj dp_projection (tRel 0)).
Definition dp_wrappers height := [(dp_name "field",dp_decl dp_wrapper height)].
Definition dp_call argument := tApp (dp_const "field") [argument].

Example shared_wrapper_keeps_positive_argument_probe :
 TemplateLazyHead.arguments_only (dp_wrappers 1) template_exact_universes
  (fun _ _ _ => p_ret (Some true)) [] (dp_call dp_sort) (dp_call (tSort Sort.type1)) ↦ Some true.
Proof. vm_compute. split; [repeat constructor | intros; reflexivity]. Qed.
Example shared_wrapper_failed_probe_is_not_rejection :
 TemplateLazyHead.arguments_only (dp_wrappers 1) template_exact_universes
  (fun _ _ _ => p_ret (Some false)) [] (dp_call dp_sort) (dp_call (tSort Sort.type1)) ↦ None.
Proof. vm_compute. split; [repeat constructor | intros; reflexivity]. Qed.
Example marked_wrapper_keeps_argument_probe :
 TemplateDeltaPreference.before_arguments (dp_wrappers 0) template_exact_universes
  (dp_call dp_sort) (dp_call dp_sort) = false.
Proof. vm_compute. reflexivity. Qed.

Definition dp_alias_wrapper := tLambda dp_binder dp_sort
 (tApp (dp_const "field") [tRel 0]).
Definition dp_alias_wrappers inner_height :=
 (dp_name "fieldAlias",dp_decl dp_alias_wrapper 1) :: dp_wrappers inner_height.
Example transparent_projection_alias_is_exposed_first :
 TemplateDeltaPreference.before_arguments (dp_alias_wrappers 1) template_exact_universes
  (tApp (dp_const "fieldAlias") [dp_sort])
  (tApp (dp_const "fieldAlias") [dp_sort]) = true.
Proof. vm_compute. reflexivity. Qed.
Example alias_observation_does_not_cross_a_marked_getter :
 TemplateDeltaPreference.before_arguments (dp_alias_wrappers 0) template_exact_universes
  (tApp (dp_const "fieldAlias") [dp_sort])
  (tApp (dp_const "fieldAlias") [dp_sort]) = false.
Proof. vm_compute. reflexivity. Qed.

Definition dp_projection_pair :=
 [(dp_name "field",dp_decl dp_wrapper 1); (dp_name "other",dp_decl dp_sort 99)].
Example projection_wrapper_exposes_before_larger_unrelated_head :
 TemplateDeltaStrictNext.next_after_probe dp_projection_pair template_exact_universes
  (dp_const "field",dp_const "other") = Some (subst_instance [] dp_wrapper,dp_const "other").
Proof. vm_compute. reflexivity. Qed.

Definition dp_dictionary := tApp (tConstruct dp_projection.(proj_ind) 0 []) [dp_const "base"].
Definition dp_dictionaries :=
 [(dp_name "dictionary",dp_decl dp_dictionary 1);
  (dp_name "base",dp_decl dp_sort 99)].
Example projected_dictionary_field_dependency :
 TemplateDeltaStrictNext.next_after_probe dp_dictionaries template_exact_universes
  (tProj dp_projection (dp_const "dictionary"),dp_const "base") =
 Some (tProj dp_projection dp_dictionary,dp_const "base").
Proof. vm_compute. reflexivity. Qed.

Example unrelated_heads_keep_height_order :
 TemplateDeltaPreference.preferred
  [(dp_name "left",dp_decl dp_sort 1);(dp_name "right",dp_decl dp_sort 99)]
  template_exact_universes (dp_const "left") (dp_const "right") = None.
Proof. vm_compute. reflexivity. Qed.
Example mutual_aliases_do_not_claim_a_direction :
 TemplateDeltaPreference.preferred
  [(dp_name "left",dp_decl (dp_const "right") 1);
   (dp_name "right",dp_decl (dp_const "left") 99)]
  template_exact_universes (dp_const "left") (dp_const "right") = None.
Proof. vm_compute. reflexivity. Qed.


Definition dp_computed_projection := tLambda dp_binder dp_sort
 (tProj dp_projection (tApp (dp_const "producer") [tRel 0])).
Definition dp_let_projection := tLambda dp_binder dp_sort
 (tLetIn dp_binder (tApp (dp_const "producer") [tRel 0]) dp_sort
   (tProj dp_projection (tRel 0))).
Example computed_producer_is_not_an_argument_getter :
 TemplateDeltaPreference.projection_wrapper dp_computed_projection = false.
Proof. vm_compute. reflexivity. Qed.
Example let_bound_producer_is_not_an_argument_getter :
 TemplateDeltaPreference.projection_wrapper dp_let_projection = false.
Proof. vm_compute. reflexivity. Qed.
Example nested_argument_projections_remain_getters :
 TemplateDeltaPreference.projection_wrapper
  (tLambda dp_binder dp_sort (tProj dp_projection (tProj dp_projection (tRel 0)))) = true.
Proof. vm_compute. reflexivity. Qed.
Definition dp_producer_aliases :=
 [(dp_name "multiply",dp_decl (tLambda dp_binder dp_sort
    (tApp (dp_const "recurse") [tRel 0])) 1);
  (dp_name "recurse",dp_decl dp_computed_projection 1)].
Example alias_of_a_projected_computation_keeps_argument_congruence :
 TemplateDeltaPreference.before_arguments dp_producer_aliases template_exact_universes
  (tApp (dp_const "multiply") [dp_sort])
  (tApp (dp_const "multiply") [dp_sort]) = false.
Proof. vm_compute. reflexivity. Qed.
Example outer_case_parameter_is_not_a_constructor_field :
 TemplateDeltaPreference.field_branch {| bcontext := []; bbody := tRel 0 |} = false.
Proof. reflexivity. Qed.
Example constructor_field_remains_a_field_branch :
 TemplateDeltaPreference.field_branch {| bcontext := [dp_binder]; bbody := tRel 0 |} = true.
Proof. reflexivity. Qed.
