(* Distributed under the terms of the MIT license. *)
(** End-to-end model of the generated rose/list mutual declaration. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory ModelNestedChecking
 NestedMutualSyntaxTests NestedMutualDeclarations NestedMutualDeclarationsTests
 NestedMutualCheckingTests.

Module ModelNestedCheckingTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedChecking.ModelNestedChecking Z C.
Set Default Goal Selector "!".

Definition rose_environment univs retro rest :=
 mk_global_env univs ((nm_target, InductiveDecl nmd_rose) :: rest) retro.

Theorem rose_environment_model {cf : checker_flags} univs retro rest :
 let base := mk_global_env univs rest retro in
 wf base -> env_model base -> fresh_global nm_target rest ->
 wf (rose_environment univs retro rest) × env_model (rose_environment univs retro rest).
Proof.
 intros base wellformed model fresh.
 destruct (on_global_env_ext_empty_ext (lift_typing typing) base wellformed) as [_ universes_wf].
 apply (nested_declaration_model univs retro rest nm_source nm_target Monomorphic_ctx [] [nmd_tree_view] [nmd_list_view]);
 [exact wellformed|exact model|exact fresh|exact (unbox universes_wf)|constructor|
 constructor; constructor|constructor; constructor|apply nmc_rose_bodies|reflexivity|reflexivity].
Qed.

(** This covers constructors, cases and guarded recursive eliminators through
    the existing soundness theorem, without assuming output well-formedness. *)
Theorem rose_environment_sound {cf : checker_flags} univs retro rest φ :
 let base := mk_global_env univs rest retro in
 let extended := rose_environment univs retro rest in
 wf base -> env_model base -> fresh_global nm_target rest ->
 (forall Γ t T, typing (extended, φ) Γ t T ->
   Pty (extended, φ) (genv_of extended.(declarations)) Γ t T) ×
 (forall Γ pb t u A, cumulSpec0 typing (extended, φ) Γ pb t u A ->
   Pcm (extended, φ) (genv_of extended.(declarations)) Γ pb t u A).
Proof.
 intros base extended wellformed model fresh.
 destruct (rose_environment_model univs retro rest wellformed model fresh) as [checked interpreted].
 exact (sound_in extended φ extended interpreted checked eq_refl).
Qed.
End ModelNestedCheckingTests.
