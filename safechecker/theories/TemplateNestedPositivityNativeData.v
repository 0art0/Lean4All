(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import PCUICNativeTypingReification
 TemplateNestedPositivity TemplateIndCheck TemplateConversion TemplateConversionTestFixtures.
From Partial Require Import Util Partial PFix.

(** Run on the actual native declaration, without reconstructed annotation
    caches or hand-written container fixtures. *)
Definition nt_native_block : Ast.Env.mutual_inductive_body :=
 ltac:(let block := eval vm_compute in native_block in
   lazymatch block with Some ?md => exact md end).
Definition nt_native_prefix := filter
 (fun d => negb (eqb d.1 native_owner.(inductive_mind))) native_env.(Ast.Env.declarations).
Definition nt_native_arities := map
 (fun b => nt_native_block.(Ast.Env.ind_npars) + template_assumptions b.(Ast.Env.ind_indices))
 nt_native_block.(Ast.Env.ind_bodies).
Definition nt_native_types := Eval vm_compute in
 match nt_native_block.(Ast.Env.ind_bodies) with
 | [body] => map (fun cd => name_inductive_block native_owner.(inductive_mind) 1 0
   (nested_template_instance nt_native_block) cd.(Ast.Env.cstr_type)) body.(Ast.Env.ind_ctors)
 | _ => [] end.
Definition nt_native_check t := template_nested_positive_constructor nt_native_prefix
 native_owner.(inductive_mind) (nested_template_instance nt_native_block) nt_native_arities 0 t.

Lemma nt_native_block_from_constructors
 (executions : All (fun t => nt_native_check t ↦ true) nt_native_types) :
 template_nested_positive_block nt_native_prefix native_owner.(inductive_mind) nt_native_block ↦ true.
Proof.
 unfold template_nested_positive_block. cbn [nested_template_check_bodies].
 eapply hasdef_bind.
 - apply nested_template_check_constructors_accept.
   apply (@All_map_inv Ast.Env.constructor_body Ast.term
    (fun t => nt_native_check t ↦ true)
    (fun cd => name_inductive_block native_owner.(inductive_mind) 1 0
      (nested_template_instance nt_native_block) cd.(Ast.Env.cstr_type))).
   exact executions.
 - apply hasdef_ret.
Qed.
