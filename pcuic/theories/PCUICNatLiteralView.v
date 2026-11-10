(* Distributed under the terms of the MIT license. *)
(** The recursive field of a natural number may contain explicit universe
    lifts, which Template erases. This view retains those lifts and proves
    that their Tarski typing rules preserve the constructor argument. It is
    data in Type, so typing proofs can consume it without eliminating an
    existential proposition into Type. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.PCUIC Require Export PCUICNatLiteralShape.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICConversionBoundary PCUICNatRegistration.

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
