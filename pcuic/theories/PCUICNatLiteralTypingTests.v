(* Distributed under the terms of the MIT license. *)
(** Exact constructor recognition and declarative typing controls. These do
    not claim that the environment checker has accepted the fixture itself. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes NatRegistration NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatRegistration
 PCUICNatRegistrationTests PCUICNatLiteralView PCUICNatLiteralSyntax PCUICNatLiteralTyping.

Definition nt_view : literal_block_view LiteralNat nr_nat nr_nat_decl.
Proof.
 refine {| literal_body := nr_body "Nat" [nr_zero;nr_succ] (Some IntoAny);
   literal_zero := nr_zero;literal_next := nr_succ |};try reflexivity.
 - apply PCUICLiteralRegistration.header_spec. reflexivity.
 - split;reflexivity.
 - refine {| literal_field := nr_arg |};try reflexivity. constructor.
Defined.

Example literal_zero_recognized :
 literal_readback nr_nat (literal_nat_zero nr_nat) = Some (NatLit.of_N 0).
Proof. vm_compute. reflexivity. Qed.
Example literal_three_recognized :
 literal_readback nr_nat (literal_denotation nr_nat (NatLit.of_N 3)) = Some (NatLit.of_N 3).
Proof. apply literal_readback_denotation. Qed.
Example literal_foreign_family_rejected :
 literal_readback nr_nat (literal_nat_zero nr_bool) = None.
Proof. vm_compute. reflexivity. Qed.
Example literal_nonzero_member_rejected :
 literal_readback nr_nat (tConstruct (mkInd nr_nat 1) 0 [] []) = None.
Proof. vm_compute. reflexivity. Qed.
Example literal_universe_instance_rejected :
 literal_readback nr_nat (tConstruct (mkInd nr_nat 0) 0 [Universe.make LevelExpr.type1] []) = None.
Proof. vm_compute. reflexivity. Qed.
Example literal_zero_with_argument_rejected :
 literal_readback nr_nat (tConstruct (mkInd nr_nat 0) 0 [] [literal_nat_zero nr_nat]) = None.
Proof. vm_compute. reflexivity. Qed.
Example literal_successor_without_argument_rejected :
 literal_readback nr_nat (tConstruct (mkInd nr_nat 0) 1 [] []) = None.
Proof. vm_compute. reflexivity. Qed.
Example literal_successor_extra_argument_rejected :
 literal_readback nr_nat (tConstruct (mkInd nr_nat 0) 1 []
   [literal_nat_zero nr_nat;literal_nat_zero nr_nat]) = None.
Proof. vm_compute. reflexivity. Qed.
Example literal_invalid_constructor_rejected :
 literal_readback nr_nat (tConstruct (mkInd nr_nat 0) 2 [] []) = None.
Proof. vm_compute. reflexivity. Qed.
Example literal_foreign_successor_field_rejected :
 literal_readback nr_nat (literal_nat_next nr_nat (literal_nat_zero nr_bool)) = None.
Proof. vm_compute. reflexivity. Qed.
Example literal_variable_rejected : literal_readback nr_nat (tRel 0) = None.
Proof. reflexivity. Qed.

Lemma literal_fixture_typing {cf : checker_flags} {gc : GuardChecker} n :
 typing (nr_after_nat,Monomorphic_ctx) [] (literal_nat_expansion nr_nat n) nr_Nat.
Proof.
 induction n.
 - eapply (literal_nat_zero_typing _ _ _ nt_view);[constructor|reflexivity].
 - cbn [literal_nat_expansion literal_nat_next].
   replace nr_Nat with (cstr_node_type (mkInd nr_nat 0) nr_nat_decl nr_succ []
     [literal_nat_expansion nr_nat n]) by reflexivity.
   eapply type_Construct.
   + constructor.
   + eapply (literal_declared_next _ _ _ nt_view). reflexivity.
   + apply literal_empty_instance. reflexivity.
   + change (ctx_inst (typing (nr_after_nat,Monomorphic_ctx)) []
       [literal_nat_expansion nr_nat n] [vass nr_arg.(decl_name) Sort.type1@[[]] nr_Nat]).
     apply ctx_inst_ass;[exact IHn|constructor].
Qed.
Example literal_three_has_nat_type {cf : checker_flags} {gc : GuardChecker} :
 typing (nr_after_nat,Monomorphic_ctx) [] (literal_denotation nr_nat (NatLit.of_N 3)) nr_Nat.
Proof. apply literal_fixture_typing. Qed.
