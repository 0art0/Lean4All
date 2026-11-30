(* Distributed under the terms of the MIT license. *)
(** Operational scheduling tests; these synthetic environments do not assert typing. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionLazyHead
 TemplateConversionDeltaFocusStrict TemplateConversionDeltaFocusStrictNext.
From Partial Require Import Partial.
Import ListNotations.
Local Open Scope string_scope.
Definition hint_key label : kername := (MPfile [], label).
Definition hint_const label := tConst (hint_key label) [].
Definition hint_decl height abbrev body := Env.ConstantDecl
 {| Env.cst_type := tSort Sort.type1; Env.cst_body := Some body;
    Env.cst_universes := Monomorphic_ctx; Env.cst_relevance := Relevant;
    Env.cst_quot := None; Env.cst_height := height; Env.cst_abbrev := abbrev; Env.cst_opaque := false |}.
Definition hint_environment : Env.global_declarations :=
 [(hint_key "abbr", hint_decl 1 true (hint_const "abbr_body"));
  (hint_key "abbr2", hint_decl 7 true (hint_const "abbr2_body"));
  (hint_key "regular", hint_decl 100 false (hint_const "regular_body"));
  (hint_key "low", hint_decl 1 false (hint_const "low_body"));
  (hint_key "deferred", hint_decl 0 true (hint_const "deferred_body"))].
Definition hint_next := TemplateDeltaStrictNext.next_after_probe hint_environment template_exact_universes.
Example abbreviation_precedes_higher_regular :
 hint_next (hint_const "abbr",hint_const "regular") =
 Some (hint_const "abbr_body",hint_const "regular").
Proof. vm_compute. reflexivity. Qed.
Example abbreviation_precedes_higher_regular_right :
 hint_next (hint_const "regular",hint_const "abbr") =
 Some (hint_const "regular",hint_const "abbr_body").
Proof. vm_compute. reflexivity. Qed.
Example abbreviations_unfold_together :
 hint_next (hint_const "abbr",hint_const "abbr2") =
 Some (hint_const "abbr_body",hint_const "abbr2_body").
Proof. vm_compute. reflexivity. Qed.
Example regular_height_order_retained :
 hint_next (hint_const "low",hint_const "regular") =
 Some (hint_const "low",hint_const "regular_body").
Proof. vm_compute. reflexivity. Qed.
Example deferred_abbreviation_not_unfolded_speculatively :
 hint_next (hint_const "deferred",hint_const "low") =
 Some (hint_const "deferred",hint_const "low_body").
Proof. vm_compute. reflexivity. Qed.
Example abbreviation_arguments_wait_for_delta :
 TemplateLazyHead.arguments_only hint_environment template_exact_universes
  (fun _ _ _ => p_ret (Some true)) []
  (tApp (hint_const "abbr") [tSort Sort.type1])
  (tApp (hint_const "abbr2") [tSort Sort.type1]) ↦ None.
Proof. vm_compute. apply hasdef_ret. Qed.

(** Explicit Lean abbreviation priority composes with demanded dependency order. *)
Definition hint_dependency_environment : Env.global_declarations :=
 [(hint_key "abbr", hint_decl 1 true (tSort Sort.type1));
  (hint_key "alias", hint_decl 100 false (hint_const "abbr"))].
Example lean_abbreviation_precedes_dependency_preference :
 TemplateDeltaStrictNext.next_after_probe hint_dependency_environment template_exact_universes
  (hint_const "abbr",hint_const "alias") =
 Some ((tSort Sort.type1)@[[]],hint_const "alias").
Proof. vm_compute. reflexivity. Qed.
Example lean_abbreviation_precedes_dependency_preference_right :
 TemplateDeltaStrictNext.next_after_probe hint_dependency_environment template_exact_universes
  (hint_const "alias",hint_const "abbr") =
 Some (hint_const "alias",(tSort Sort.type1)@[[]]).
Proof. vm_compute. reflexivity. Qed.

(** Positive congruence is tried before unfolding a common abbreviation. *)
Example same_abbreviation_arguments_before_delta :
 TemplateLazyHead.arguments_only hint_environment template_exact_universes
  (fun _ _ _ => p_ret (Some true)) []
  (tApp (hint_const "abbr") [tSort Sort.type1])
  (tApp (hint_const "abbr") [tSort Sort.type0]) ↦ Some true.
Proof. vm_compute. split; [repeat constructor | intros; reflexivity]. Qed.

(** A negative argument comparison is only a declined proposal. *)
Example same_abbreviation_negative_probe_is_not_rejection :
 TemplateLazyHead.arguments_only hint_environment template_exact_universes
  (fun _ _ _ => p_ret (Some false)) []
  (tApp (hint_const "abbr") [tSort Sort.type1])
  (tApp (hint_const "abbr") [tSort Sort.type0]) ↦ None.
Proof. vm_compute. split; [repeat constructor | intros; reflexivity]. Qed.

(** Matching names do not bypass universe-instance comparison. *)
Example shared_head_mismatched_instances_decline :
 TemplateLazyHead.arguments_only hint_environment template_exact_universes
  (fun _ _ _ => p_ret (Some true)) []
  (tApp (tConst (hint_key "abbr") [Universe.make LevelExpr.set]) [tSort Sort.type1])
  (tApp (tConst (hint_key "abbr") [Universe.make LevelExpr.type1]) [tSort Sort.type1]) ↦ None.
Proof. vm_compute. split; [repeat constructor | intros; reflexivity]. Qed.


(** Open dependent abbreviations retain unfolding-first behavior. No arbitrary
    argument callback may eagerly expand their local recursion parameters. *)
Example open_abbreviation_does_not_force_argument_oracle oracle :
 TemplateLazyHead.arguments_only hint_environment template_exact_universes oracle []
  (tApp (hint_const "abbr") [tRel 0])
  (tApp (hint_const "abbr") [tRel 1]) ↦ None.
Proof. vm_compute. apply hasdef_ret. Qed.

Definition method_projection :=
 {| proj_ind := {| inductive_mind := hint_key "Method"; inductive_ind := 0 |};
    proj_npars := 0; proj_arg := 0 |}.
Definition method_name := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition method_body :=
 tLambda method_name (tSort Sort.type1) (tProj method_projection (tRel 0)).
Definition method_environment : Env.global_declarations :=
 [(hint_key "method", Env.ConstantDecl
   {| Env.cst_type := tProd method_name (tSort Sort.type1)
       (tProd method_name (tSort Sort.type1) (tSort Sort.type1));
      Env.cst_body := Some method_body; Env.cst_universes := Monomorphic_ctx;
      Env.cst_relevance := Relevant; Env.cst_height := 1;
      Env.cst_abbrev := true; Env.cst_opaque := false; Env.cst_quot := None |})].
Example open_method_arguments_keep_positive_congruence :
 TemplateLazyHead.defer_arguments method_environment template_exact_universes
  (tApp (hint_const "method") [tRel 2; tRel 1; tRel 0])
  (tApp (hint_const "method") [tRel 2; tRel 0; tRel 1]) = false.
Proof. vm_compute. reflexivity. Qed.
Example unapplied_open_value_getter_keeps_unfolding :
 TemplateLazyHead.defer_arguments method_environment template_exact_universes
  (tApp (hint_const "method") [tRel 0])
  (tApp (hint_const "method") [tRel 1]) = true.
Proof. vm_compute. reflexivity. Qed.

Definition value_prefix_type := tProd method_name (tSort Sort.type1)
 (tProd method_name (tRel 0) (tProd method_name (tRel 1) (tRel 2))).
Example closed_value_prefix_can_precede_open_method_arguments :
 TemplateLazyHead.closed_value_prefix value_prefix_type
  [tSort Sort.type0; hint_const "closed"; tRel 0] = true.
Proof. vm_compute. reflexivity. Qed.
Example closed_type_parameter_alone_is_not_a_value_prefix :
 TemplateLazyHead.closed_value_prefix value_prefix_type
  [tSort Sort.type0; tRel 0; tRel 1] = false.
Proof. vm_compute. reflexivity. Qed.


(** A value getter can be instantiated at a function type, but that does not
    make its dependent choice/recursive prefix a cheap projected method. *)
Example dependent_getter_is_not_declared_function_valued :
 TemplateLazyHead.returns_function 2
  (tProd method_name (tSort Sort.type1)
   (tProd method_name (tRel 0) (tRel 1))) = false.
Proof. vm_compute. reflexivity. Qed.
