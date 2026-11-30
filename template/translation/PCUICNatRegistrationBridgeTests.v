(* Distributed under the terms of the MIT license. *)
(** Structural registration controls, not typing claims for these fixtures. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICNatRegistrationTests.
From MetaRocq.Template Require Import Ast TemplateNatRegistration TemplateLiteralValidation.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICNatRegistrationBridge.
From Partial Require Import Util Partial.
Module RE := Ast.Env.
Definition tr_empty : RE.mutual_inductive_body :=
 {| RE.ind_finite := Finite; RE.ind_npars := 0; RE.ind_npars_rec := 0;
    RE.ind_params := []; RE.ind_bodies := []; RE.ind_universes := Monomorphic_ctx;
    RE.ind_variance := None |}.
Definition tr_fixture key md :=
 match trans_minductive_body key md with Some raw => raw | None => tr_empty end.
Definition tr_nat := tr_fixture nr_nat nr_nat_decl.
Definition tr_bool := tr_fixture nr_bool nr_bool_decl.
Definition tr_arity_body (b : RE.one_inductive_body) : RE.one_inductive_body :=
 {| RE.ind_name := b.(RE.ind_name); RE.ind_indices := b.(RE.ind_indices);
    RE.ind_sort := b.(RE.ind_sort); RE.ind_type := b.(RE.ind_type);
    RE.ind_kelim := b.(RE.ind_kelim); RE.ind_ctors := [];
    RE.ind_projs := []; RE.ind_relevance := b.(RE.ind_relevance) |}.
Definition tr_nat_arity : RE.mutual_inductive_body :=
 {| RE.ind_finite := tr_nat.(RE.ind_finite); RE.ind_npars := tr_nat.(RE.ind_npars);
    RE.ind_npars_rec := tr_nat.(RE.ind_npars_rec); RE.ind_params := tr_nat.(RE.ind_params);
    RE.ind_bodies := map tr_arity_body tr_nat.(RE.ind_bodies);
    RE.ind_universes := tr_nat.(RE.ind_universes); RE.ind_variance := tr_nat.(RE.ind_variance) |}.
Definition tr_declarations := [(nr_bool,RE.InductiveDecl tr_bool);(nr_nat,RE.InductiveDecl tr_nat)].
Example nat_erasure_completes : trans_minductive_body nr_nat nr_nat_decl = Some tr_nat.
Proof. reflexivity. Qed.
Example bool_erasure_completes : trans_minductive_body nr_bool nr_bool_decl = Some tr_bool.
Proof. reflexivity. Qed.
Example raw_nat_shape_valid : template_literal_shapeb LiteralNat tr_nat = true.
Proof. vm_compute. reflexivity. Qed.
Example raw_bool_shape_valid : template_literal_shapeb LiteralBool tr_bool = true.
Proof. vm_compute. reflexivity. Qed.
Example raw_nat_not_bool : template_literal_shapeb LiteralBool tr_nat = false.
Proof. vm_compute. reflexivity. Qed.
Example raw_bool_not_nat : template_literal_shapeb LiteralNat tr_bool = false.
Proof. vm_compute. reflexivity. Qed.
Example complete_requests_resolve : template_literal_requestsb tr_declarations nr_requests = true.
Proof. vm_compute. reflexivity. Qed.
Example pending_request_rejected_at_end :
 template_literal_requestsb [(nr_nat,RE.InductiveDecl tr_nat)] nr_requests = false.
Proof. vm_compute. reflexivity. Qed.
Example forward_request_does_not_reject_other_blocks :
 template_literal_declarationb nr_requests nr_other tr_empty = true.
Proof. vm_compute. reflexivity. Qed.
Example incomplete_requested_block_rejected : template_literal_declarationb nr_requests nr_nat tr_empty = false.
Proof. vm_compute. reflexivity. Qed.
Definition tr_named_successor : RE.constructor_body :=
 {| RE.cstr_name := "succ";
    RE.cstr_args := [{| TemplateBasicAst.decl_name := {| binder_name := nNamed "n"; binder_relevance := Relevant |};
      TemplateBasicAst.decl_body := None;
      TemplateBasicAst.decl_type := Ast.tInd (mkInd nr_nat 0) [] |}];
    RE.cstr_indices := []; RE.cstr_type := Ast.tSort Sort.type1; RE.cstr_arity := 1 |}.
Example raw_successor_must_use_open_block_variable :
 template_literal_successorb tr_named_successor = false.
Proof. reflexivity. Qed.
Definition tr_constant : RE.constant_body :=
 {| RE.cst_type := Ast.tSort Sort.type1; RE.cst_body := None;
    RE.cst_universes := Monomorphic_ctx; RE.cst_relevance := Relevant; RE.cst_quot := None; RE.cst_height := 0; RE.cst_abbrev := false; RE.cst_opaque := false  |}.
Example request_cannot_name_a_constant :
 template_literal_requestsb [(nr_nat,RE.ConstantDecl tr_constant)]
 {| requested_nat := Some nr_nat; requested_bool := None |} = false.
Proof. reflexivity. Qed.

Section WorkerControls.
Variable prefix : RE.global_env_ext.
Example completed_nat_worker_accepted :
 literal_validate_worker nr_requests (fun _ _ _ => p_ret (Some tr_nat)) prefix nr_nat tr_nat ↦ Some tr_nat.
Proof.
 apply literal_result_map_spec. exists (Some tr_nat). split;[apply hasdef_ret|vm_compute;reflexivity].
Qed.
Example wrong_shape_worker_rejected :
 literal_validate_worker nr_requests (fun _ _ _ => p_ret (Some tr_bool)) prefix nr_nat tr_nat ↦ None.
Proof.
 apply literal_result_map_spec. exists (Some tr_bool). split;[apply hasdef_ret|vm_compute;reflexivity].
Qed.
Example base_worker_rejection_preserved :
 literal_validate_worker nr_requests (fun _ _ _ => p_ret None) prefix nr_nat tr_nat ↦ None.
Proof.
 apply literal_result_map_spec. exists None. split;[apply hasdef_ret|reflexivity].
Qed.
End WorkerControls.
Definition tr_walk (input : RE.global_declarations) := p_ret (Some input).
Example completed_walk_accepted :
 literal_validate_walk nr_requests tr_walk tr_declarations ↦ Some tr_declarations.
Proof.
 apply literal_result_map_spec. exists (Some tr_declarations). split;[apply hasdef_ret|vm_compute;reflexivity].
Qed.
Example incomplete_walk_rejected :
 literal_validate_walk nr_requests tr_walk [(nr_nat,RE.InductiveDecl tr_nat)] ↦ None.
Proof.
 apply literal_result_map_spec. exists (Some [(nr_nat,RE.InductiveDecl tr_nat)]).
 split;[apply hasdef_ret|vm_compute;reflexivity].
Qed.
Example no_requests_preserves_worker worker prefix key raw :
 literal_validate_worker no_literal_requests worker prefix key raw ≈ worker prefix key raw.
Proof. apply literal_validate_worker_no_requests. Qed.
Example no_requests_preserves_walk input :
 literal_validate_walk no_literal_requests tr_walk input ≈ tr_walk input.
Proof. apply literal_validate_walk_no_requests. Qed.

Example one_name_cannot_register_both_roles :
 template_literal_requestsb [(nr_nat,RE.InductiveDecl tr_nat)]
 {| requested_nat := Some nr_nat; requested_bool := Some nr_nat |} = false.
Proof. vm_compute. reflexivity. Qed.
Example walk_rejection_preserved input :
 literal_validate_walk nr_requests (fun _ => p_ret None) input ↦ None.
Proof.
 apply literal_result_map_spec. exists None. split;[apply hasdef_ret|reflexivity].
Qed.

Example raw_arity_only_nat_is_not_usable :
 template_literal_resolve [(nr_nat,RE.InductiveDecl tr_nat_arity)] nr_requests LiteralNat = None.
Proof. vm_compute. reflexivity. Qed.
Example raw_nat_arity_keeps_completed_bool :
 template_literal_resolve [(nr_nat,RE.InductiveDecl tr_nat_arity);(nr_bool,RE.InductiveDecl tr_bool)]
 nr_requests LiteralBool = Some nr_bool.
Proof. vm_compute. reflexivity. Qed.
