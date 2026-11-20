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
    Env.cst_quot := None; Env.cst_height := height; Env.cst_abbrev := abbrev |}.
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
 Some (subst_instance [] (tSort Sort.type1),hint_const "alias").
Proof. vm_compute. reflexivity. Qed.
Example lean_abbreviation_precedes_dependency_preference_right :
 TemplateDeltaStrictNext.next_after_probe hint_dependency_environment template_exact_universes
  (hint_const "alias",hint_const "abbr") =
 Some (hint_const "alias",subst_instance [] (tSort Sort.type1)).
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
