(* Distributed under the terms of the MIT license. *)
(** These controls exercise the compact node and declarative rule, not the
    still-unwired Template inference entry point. *)
From Stdlib Require Import NArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSize PCUICReflect
 PCUICCumulSize PCUICOnFreeVars PCUICUnivSubst PCUICNatRegistration PCUICNatRegistrationTests
 PCUICNatLiteralShape PCUICInductiveRenaming PCUICNatLiteralRenaming.

Definition node_nat_view : literal_block_view LiteralNat nr_nat nr_nat_decl.
Proof.
 refine {| literal_body := nr_body "Nat" [nr_zero;nr_succ] (Some IntoAny);
   literal_zero := nr_zero;literal_next := nr_succ |};try reflexivity.
 - apply PCUICLiteralRegistration.header_spec. reflexivity.
 - split;reflexivity.
 - refine {| literal_field := nr_arg |};try reflexivity. constructor.
Defined.

Definition node_large := NatLit.of_N (N.shiftl 1 4096).
Definition node_term := tNat (mkInd nr_nat 0) node_large.

Example compact_literal_has_constant_tree_size : size node_term = 1.
Proof. reflexivity. Qed.
Example compact_literal_has_no_free_variables p : on_free_vars p node_term = true.
Proof. reflexivity. Qed.
Example compact_literal_lift_identity n k : lift n k node_term = node_term.
Proof. reflexivity. Qed.
Example compact_literal_substitution_identity s k : subst s k node_term = node_term.
Proof. reflexivity. Qed.
Example compact_literal_universe_substitution_identity u : subst_instance u node_term = node_term.
Proof. reflexivity. Qed.
Example compact_literal_keeps_named_dependency : no_ind_occ nr_nat node_term = false.
Proof. vm_compute. reflexivity. Qed.
Example compact_literal_has_no_foreign_dependency : no_ind_occ nr_bool node_term = true.
Proof. vm_compute. reflexivity. Qed.
Example compact_literal_payloads_distinguished :
 eqb_term (tNat (mkInd nr_nat 0) (NatLit.of_N 1))
          (tNat (mkInd nr_nat 0) (NatLit.of_N 2)) = false.
Proof. vm_compute. reflexivity. Qed.
Example compact_literal_families_distinguished :
 eqb_term (tNat (mkInd nr_nat 0) (NatLit.of_N 1))
          (tNat (mkInd nr_bool 0) (NatLit.of_N 1)) = false.
Proof. vm_compute. reflexivity. Qed.
Example compact_literal_large_node_typing {cf : checker_flags} {gc : GuardChecker} :
 typing (nr_after_nat,Monomorphic_ctx) [] node_term nr_Nat.
Proof.
 eapply (@type_Nat cf gc (nr_after_nat,Monomorphic_ctx) [] nr_nat node_large
   nr_nat_decl (literal_nat_rule_view_of_block _ _ node_nat_view));[constructor|reflexivity].
Qed.

Definition compact_literal_derivation {cf : checker_flags} {gc : GuardChecker} value :
 typing (nr_after_nat,Monomorphic_ctx) [] (tNat (mkInd nr_nat 0) value) nr_Nat.
Proof.
 eapply (@type_Nat cf gc (nr_after_nat,Monomorphic_ctx) [] nr_nat value
   nr_nat_decl (literal_nat_rule_view_of_block _ _ node_nat_view));[constructor|reflexivity].
Defined.
Example compact_literal_derivation_sizes {cf : checker_flags} {gc : GuardChecker} value :
 typing_size (compact_literal_derivation value) = 2 /\
 typing_size' (compact_literal_derivation value) = 2.
Proof. split;reflexivity. Qed.

(** A renaming may append an unrelated member without changing Nat's member. *)
Definition node_extended_decl : mutual_inductive_body :=
 {| ind_finite := Finite;ind_npars := 0;ind_npars_rec := 0;ind_params := [];
    ind_bodies := nr_nat_decl.(ind_bodies) ++ [nr_body "Empty" [] (Some IntoAny)];
    ind_universes := Monomorphic_ctx;ind_variance := None |}.
Definition node_append_agreement :
 rename_mib_agree (fun key => key) nr_nat_decl node_extended_decl.
Proof.
 constructor;try reflexivity. intros i b found.
 destruct i as [|i];cbn in found.
 - injection found as <-. reflexivity.
 - destruct i;discriminate.
Defined.
Definition node_extended_view : literal_nat_rule_view nr_nat node_extended_decl :=
 literal_rule_rename (fun key => key) nr_nat nr_nat_decl node_extended_decl
  (literal_nat_rule_view_of_block _ _ node_nat_view) node_append_agreement.
Example strict_registration_remains_singleton :
 PCUICLiteralRegistration.shapeb LiteralNat nr_nat node_extended_decl = false.
Proof. reflexivity. Qed.
Example compact_literal_with_unrelated_trailing_member {cf : checker_flags} {gc : GuardChecker} :
 typing (add_global_decl nr_before (nr_nat,InductiveDecl node_extended_decl),Monomorphic_ctx)
  [] (tNat (mkInd nr_nat 0) (NatLit.of_N 7)) nr_Nat.
Proof.
 eapply (@type_Nat cf gc _ [] nr_nat _ node_extended_decl node_extended_view);
 [constructor|reflexivity].
Qed.
Example compact_literal_renames_its_family :
 nested_map_names (fun _ => nr_other) node_term = tNat (mkInd nr_other 0) node_large.
Proof. reflexivity. Qed.
Example temporary_arities_have_no_literal_typing_witness :
 literal_nat_rule_view nr_nat (arities_decl nr_nat_decl) -> False.
Proof. apply literal_rule_arities_rejected. Qed.
