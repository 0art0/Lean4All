(* Distributed under the terms of the MIT license. *)
(** Checked specialization views enter the existing PCUIC set model. This
    theorem is about the generated environment. It does not transport typing
    or interpretation from the nested source environment. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory ModelBlocks SupportedDec
 NestedMutualDeclarations NestedMutualTyping NestedMutualChecking.

Module ModelNestedChecking (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelBlocks.ModelBlocks Z C.
Set Default Goal Selector "!".

Theorem nested_declaration_model {cf : checker_flags}
 univs retro rest source target universes params originals copies :
 let base := mk_global_env univs rest retro in
 let Σ := (base, universes) in
 let md := nested_declaration_block target universes params originals copies in
 wf base -> env_model base -> fresh_global target rest -> on_udecl univs universes ->
 nested_binders_valid source target [] params ->
 nested_binders_typed Σ [] params ->
 nested_binders_typed (arities_env Σ target md) [] params ->
 Alli (nested_body_check Σ source target md #|originals| params) 0 (originals ++ copies) ->
 supported_declb target md = true -> plain_declb target md = true ->
 wf (mk_global_env univs ((target, InductiveDecl md) :: rest) retro) ×
 env_model (mk_global_env univs ((target, InductiveDecl md) :: rest) retro).
Proof.
 intros base Σ md wellformed model fresh universes_wf valid typed staged bodies supported plain.
 pose proof (nested_declaration_block_checked Σ source target universes params originals copies
   valid typed staged bodies) as checked.
 apply supported_declb_spec in supported. apply plain_declb_spec in plain.
 split.
 - exact (nested_declaration_environment_checked univs retro rest source target universes params originals copies
     wellformed fresh universes_wf valid typed staged bodies).
 - apply (env_model_cons univs retro target (InductiveDecl md) rest base wellformed eq_refl fresh model).
   split; [exact supported|].
   exact (block_ok_of univs retro target md rest wellformed fresh model universes_wf checked supported plain).
Qed.
End ModelNestedChecking.
