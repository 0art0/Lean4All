(* Distributed under the terms of the MIT license. *)
(** Structural data for the literal typing rule, independent of typing itself.
    Explicit lifts are retained rather than inverted through erasure. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICNatRegistration.

Inductive literal_self_view (key : kername) : term -> Type :=
| literal_self_head : literal_self_view key (tInd (mkInd key 0) [] [])
| literal_self_up s s' A : literal_self_view key A ->
    literal_self_view key (tUp s s' A).
Arguments literal_self_head key : assert.
Arguments literal_self_up {key} s s' {A} _.

Record literal_constructor_view key (c : constructor_body) : Type := {
 literal_field : context_decl;
 literal_field_arguments : c.(cstr_args) = [literal_field];
 literal_field_body : literal_field.(decl_body) = None;
 literal_field_indices : c.(cstr_indices) = [];
 literal_field_self : literal_self_view key literal_field.(decl_type) }.

Record literal_block_view kind key (md : mutual_inductive_body) : Type := {
 literal_body : one_inductive_body;
 literal_zero : constructor_body;
 literal_next : constructor_body;
 literal_bodies : md.(ind_bodies) = [literal_body];
 literal_header : PCUICLiteralRegistration.header md literal_body;
 literal_constructors : literal_body.(ind_ctors) = [literal_zero;literal_next];
 literal_zero_empty : PCUICLiteralRegistration.nullary literal_zero;
 literal_next_view : match kind with
   | LiteralNat => literal_constructor_view key literal_next
   | LiteralBool => Box (PCUICLiteralRegistration.nullary literal_next) end }.

(** This structural registry is used alongside the environment's typing
    witness, not as a replacement for it. *)
Definition literal_registry_view (Σ : global_env) requests : Prop :=
 forall kind key, requested requests kind = Some key ->
 ∥ ∑ md, ProofProduct (lookup_env Σ key = Some (InductiveDecl md))
     (literal_block_view kind key md) ∥.


(** Typing only needs the named member and its constructors. Other members
    may be appended by an inductive renaming, unlike the deliberately stricter
    singleton registration format. *)
Record literal_nat_rule_view key (md : mutual_inductive_body) : Type := {
 literal_rule_body : one_inductive_body;
 literal_rule_zero : constructor_body;
 literal_rule_next : constructor_body;
 literal_rule_body_lookup : nth_error md.(ind_bodies) 0 = Some literal_rule_body;
 literal_rule_header : PCUICLiteralRegistration.header md literal_rule_body;
 literal_rule_constructors : literal_rule_body.(ind_ctors) =
   [literal_rule_zero;literal_rule_next];
 literal_rule_zero_empty : PCUICLiteralRegistration.nullary literal_rule_zero;
 literal_rule_next_view : literal_constructor_view key literal_rule_next }.

Definition literal_nat_rule_view_of_block key md
 (view : literal_block_view LiteralNat key md) : literal_nat_rule_view key md.
Proof.
 refine {| literal_rule_body := literal_body _ _ _ view;
   literal_rule_zero := literal_zero _ _ _ view;
   literal_rule_next := literal_next _ _ _ view;
   literal_rule_header := literal_header _ _ _ view;
   literal_rule_constructors := literal_constructors _ _ _ view;
   literal_rule_zero_empty := literal_zero_empty _ _ _ view;
   literal_rule_next_view := literal_next_view _ _ _ view |}.
 now rewrite (literal_bodies _ _ _ view).
Defined.

Lemma literal_rule_arities_rejected key md :
 literal_nat_rule_view key (arities_decl md) -> False.
Proof.
 intros [body zero next found header ctors empty successor].
 change (nth_error (map arities_body md.(ind_bodies)) 0 = Some body) in found.
 destruct md.(ind_bodies) as [|original remaining];cbn in found;[discriminate|].
 injection found as <-. change ([] = [zero;next]) in ctors. discriminate.
Qed.
