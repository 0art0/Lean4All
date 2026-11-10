(* Distributed under the terms of the MIT license. *)
(** The recursive field of a natural number may contain explicit universe
    lifts, which Template erases. This view retains those lifts and proves
    that their Tarski typing rules preserve the constructor argument. It is
    data in Type, so typing proofs can consume it without eliminating an
    existential proposition into Type. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICConversionBoundary PCUICNatRegistration.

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
   | LiteralBool => PCUICLiteralRegistration.nullary literal_next end }.

(** This structural registry is used alongside the environment's typing
    witness, not as a replacement for it. *)
Definition literal_registry_view (Σ : global_env) requests : Prop :=
 forall kind key, requested requests kind = Some key ->
 ∥ ∑ md, (lookup_env Σ key = Some (InductiveDecl md)) *
     literal_block_view kind key md ∥.

Section Typing.
Context {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.

Lemma literal_self_argument Γ key A (view : literal_self_view key A) :
 forall T t, typing Σ Γ A T ->
 typing Σ Γ t (tInd (mkInd key 0) [] []) -> typing Σ Γ t A.
Proof.
 induction view as [|s s' A view ih];intros T t sorted typed;[exact typed|].
 destruct (inversion_tUp sorted) as [inner [target ordered]].
 exact (type_Raise _ _ _ _ _ _ (ih _ _ inner typed) inner target ordered).
Qed.

Lemma literal_self_argument_back Γ key A (view : literal_self_view key A) :
 forall T t, typing Σ Γ A T -> typing Σ Γ t A ->
 typing Σ Γ t (tInd (mkInd key 0) [] []).
Proof.
 induction view as [|s s' A view ih];intros T t sorted typed;[exact typed|].
 destruct (inversion_tUp sorted) as [inner [target ordered]].
 apply (ih _ t inner). exact (type_Lower _ _ _ _ _ _ typed inner target ordered).
Qed.
End Typing.
