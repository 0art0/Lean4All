(* Distributed under the terms of the MIT license. *)
(** A computed compiler output enters the model after shared-parameter
    restoration. No checking certificate for an arbitrary candidate is assumed. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory ModelBlocks SupportedSpec SupportedDec
 NestedSharedParametersTests NestedMutualSyntaxTests NestedMutualDeclarationsTests.
Module ModelSharedParametersTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelBlocks.ModelBlocks Z C.
Set Default Goal Selector "!".
Theorem shared_parameter_compiler_model {cf : checker_flags} univs rest retro
 (wellformed : wf (mk_global_env univs rest retro)) generated :
 nsp_assembled (mk_global_env univs rest retro,Monomorphic_ctx) wellformed = Some generated ->
 env_model (mk_global_env univs rest retro) -> fresh_global nm_target rest ->
 wf (mk_global_env univs ((nm_target,InductiveDecl generated)::rest) retro) ×
 env_model (mk_global_env univs ((nm_target,InductiveDecl generated)::rest) retro).
Proof.
 intros compiled modeled fresh.
 pose proof (nsp_pipeline_checked (mk_global_env univs rest retro,Monomorphic_ctx) wellformed) as checked.
 rewrite compiled in checked.
 rewrite nsp_pipeline_restores_declaration in compiled. inversion compiled; subst generated.
 pose proof (on_global_env_ext_empty_ext (lift_typing typing) _ wellformed).2 as universe_valid.
 assert (supported : supported_decl nm_target nmd_parameter_block).
 { apply supported_declb_spec. reflexivity. }
 assert (plain : plain_decl nm_target nmd_parameter_block).
 { apply plain_declb_spec. reflexivity. }
 split.
 - destruct wellformed as [universes declarations]. split; [exact universes|].
   constructor; [exact declarations|]. constructor; [exact fresh|exact (unbox universe_valid)|exact checked].
 - apply (env_model_cons univs retro nm_target (InductiveDecl nmd_parameter_block) rest
     (mk_global_env univs rest retro) wellformed eq_refl fresh modeled).
   split; [exact supported|].
   exact (block_ok_of univs retro nm_target nmd_parameter_block rest wellformed fresh modeled
     (unbox universe_valid) checked supported plain).
Qed.
Theorem shared_parameter_compiler_sound {cf : checker_flags} univs rest retro φ
 (wellformed : wf (mk_global_env univs rest retro)) generated :
 nsp_assembled (mk_global_env univs rest retro,Monomorphic_ctx) wellformed = Some generated ->
 env_model (mk_global_env univs rest retro) -> fresh_global nm_target rest ->
 let extended := mk_global_env univs ((nm_target,InductiveDecl generated)::rest) retro in
 (forall Γ t T, typing (extended,φ) Γ t T -> Pty (extended,φ) (genv_of extended.(declarations)) Γ t T) ×
 (forall Γ pb t u A, cumulSpec0 typing (extended,φ) Γ pb t u A ->
   Pcm (extended,φ) (genv_of extended.(declarations)) Γ pb t u A).
Proof.
 intros compiled modeled fresh extended.
 destruct (shared_parameter_compiler_model _ _ _ wellformed _ compiled modeled fresh) as [checked interpreted].
 exact (sound_in extended φ extended interpreted checked eq_refl).
Qed.
End ModelSharedParametersTests.
