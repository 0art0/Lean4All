(* Distributed under the terms of the MIT license. *)
(** Structural erasure controls. These fixtures make no claim that a complete
    inductive declaration has passed the environment typing checker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICNatRegistration
 PCUICNatRegistrationTests PCUICNatLiteralView.
From MetaRocq.Template Require Import Ast TemplateNatRegistration.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate
 PCUICNatRegistrationBridgeTests PCUICNatLiteralViewBridge.

Module P := PCUICAst.

Definition lv_raised := P.tUp Sort.type1 Sort.type1
 (P.tUp Sort.type1 Sort.type1 nr_Nat).
Definition lv_argument A : PCUICEnvironment.context_decl :=
 {| BasicAst.decl_name := nr_arg.(BasicAst.decl_name); BasicAst.decl_body := None;
    BasicAst.decl_type := A; BasicAst.decl_sort := Sort.type1 |}.
Definition lv_successor A := nr_ctor "succ" [lv_argument A]
 (P.tProd nr_arg.(BasicAst.decl_name) Sort.type1 Sort.type1 A nr_Nat) 1.
Definition lv_block A := nr_block (nr_body "Nat" [nr_zero;lv_successor A] (Some IntoAny)).
Definition lv_erase md := match trans_minductive_body nr_nat md with
 | Some raw => raw | None => tr_nat end.

Example named_self_has_view : literal_self_view nr_nat nr_Nat.
Proof. constructor. Qed.
Example twice_raised_self_has_view : literal_self_view nr_nat lv_raised.
Proof. do 3 constructor. Qed.
Example twice_raised_self_erases :
 abstract_inductive_block nr_nat 1 0 [] (trans lv_raised) = Ast.tRel 0.
Proof. apply literal_self_view_erasure. exact twice_raised_self_has_view. Qed.
Example twice_raised_self_recovered : literal_self_view nr_nat lv_raised.
Proof. apply literal_self_view_recover; [reflexivity|exact twice_raised_self_erases]. Qed.
Example arity_lift_erasure_needs_a_field_guard :
 let A := P.tUpA nr_Nat Sort.type1 nr_Nat in
 abstract_inductive_block nr_nat 1 0 [] (trans A) = Ast.tRel 0 /\
 literal_self_no_arity_lift A = false.
Proof. split; reflexivity. Qed.
Example free_variable_is_not_self : literal_self_view nr_nat (P.tRel 0) -> False.
Proof. intros view;inversion view. Qed.
Example wrong_member_is_not_self :
 literal_self_view nr_nat (P.tInd (mkInd nr_nat 1) [] []) -> False.
Proof. intros view;inversion view. Qed.
Example applied_family_is_not_self :
 literal_self_view nr_nat (P.tInd (mkInd nr_nat 0) [] [nr_Nat]) -> False.
Proof. intros view;inversion view. Qed.
Example instantiated_family_is_not_self :
 literal_self_view nr_nat (P.tInd (mkInd nr_nat 0) [(Universe.make LevelExpr.type1)] []) -> False.
Proof. intros view;inversion view. Qed.
Example raised_nat_erases_like_named_nat :
 trans_minductive_body nr_nat (lv_block lv_raised) = Some tr_nat.
Proof. vm_compute;reflexivity. Qed.
Example raised_nat_has_raw_shape :
 template_literal_shapeb LiteralNat (lv_erase (lv_block lv_raised)) = true.
Proof. vm_compute;reflexivity. Qed.
Example named_shape_does_not_invert_erased_lifts :
 PCUICLiteralRegistration.shapeb LiteralNat nr_nat (lv_block lv_raised) = false.
Proof. vm_compute;reflexivity. Qed.
Example raised_nat_has_constructor_view :
 literal_block_view LiteralNat nr_nat (lv_block lv_raised).
Proof.
 eapply literal_block_view_recover.
 - intros b c hb hc header d args no_body.
   cbn in hb. injection hb as <-. cbn in hc. injection hc as <-.
   cbn in args. injection args as <-. reflexivity.
 - exact raised_nat_erases_like_named_nat.
 -
 vm_compute;reflexivity.
Qed.
Example bool_has_constructor_view : literal_block_view LiteralBool nr_bool nr_bool_decl.
Proof.
 apply (literal_block_view_recover LiteralBool nr_bool nr_bool_decl tr_bool I).
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
Qed.
Example raised_wrong_family_is_rejected :
 template_literal_shapeb LiteralNat
   (lv_erase (lv_block (P.tUp Sort.type1 Sort.type1 nr_Bool))) = false.
Proof. vm_compute;reflexivity. Qed.
Example existing_variable_is_shifted :
 abstract_inductive_block nr_nat 1 0 [] (trans (P.tRel 0)) = Ast.tRel 1.
Proof. reflexivity. Qed.
Example existing_variable_does_not_fake_recursive_field :
 template_literal_shapeb LiteralNat (lv_erase (lv_block (P.tRel 0))) = false.
Proof. vm_compute;reflexivity. Qed.
