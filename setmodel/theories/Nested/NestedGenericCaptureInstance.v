(* Distributed under the terms of the MIT license. *)
(** Capture compression commutes with generic opening, including its residual
    parameter telescope. The original formal constructor remains unchanged. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICClosed PCUICOnFreeVars PCUICLiftSubst PCUICSigmaCalculus.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedUniformInstantiation NestedGenericPositivity
 NestedCapturePruning NestedCaptureInstantiation.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Lemma nested_generic_instance_prefix u nrec args container body abstracted :
 nrec <= container.(ind_npars) -> container.(ind_npars) <= #|args| ->
 container.(ind_npars) = context_assumptions container.(ind_params) ->
 nested_generic_constructor_instance u nrec args container body abstracted =
 nested_constructor_instance u (firstn nrec args)
   (nested_uniform_source nrec container.(ind_params) body.(ind_sort) abstracted).
Proof.
 intros prefix enough parameters. unfold nested_generic_constructor_instance.
 have count : #|firstn container.(ind_npars) args| = context_assumptions container.(ind_params).
 { rw length_firstn (Nat.min_l _ _ enough). exact parameters. }
 rw -(nested_uniform_source_instance u nrec (firstn container.(ind_npars) args)
   container.(ind_params) body.(ind_sort) abstracted count).
 now rw firstn_firstn (Nat.min_l _ _ prefix).
Qed.

Lemma nested_generic_capture_source_scoped nrec (args:list term) container body abstracted :
 nrec <= container.(ind_npars) -> container.(ind_npars) <= #|args| ->
 container.(ind_npars) = context_assumptions container.(ind_params) ->
 closedn_ctx 0 (smash_context [] container.(ind_params)) ->
 closedn container.(ind_npars) abstracted ->
 closedn #|firstn nrec args| (nested_uniform_source nrec container.(ind_params) body.(ind_sort) abstracted).
Proof.
 intros prefix enough parameters context_scope source_scope.
 rw length_firstn (Nat.min_l nrec #|args| ltac:(lia)).
 apply nested_uniform_source_scoped; rw ?smash_context_length -?parameters; assumption.
Qed.

Theorem capture_generic_constructor_instance mask u nrec args container body abstracted :
 nrec <= container.(ind_npars) -> container.(ind_npars) <= #|args| ->
 container.(ind_npars) = context_assumptions container.(ind_params) ->
 closedn_ctx 0 (smash_context [] container.(ind_params)) ->
 closedn container.(ind_npars) abstracted ->
 capture_term mask (nested_generic_constructor_instance u nrec args container body abstracted) =
 nested_generic_constructor_instance u nrec (map (capture_term mask) args) container body abstracted.
Proof.
 intros prefix enough parameters context_scope source_scope.
 rw (nested_generic_instance_prefix u nrec args container body abstracted prefix enough parameters).
 have mapped_count : container.(ind_npars) <= #|map (capture_term mask) args| by now rw length_map.
 rw (nested_generic_instance_prefix u nrec (map (capture_term mask) args) container body abstracted
   prefix mapped_count parameters).
 rw firstn_map. apply capture_constructor_instance.
 eapply nested_generic_capture_source_scoped; eassumption.
Qed.

Theorem capture_generic_constructor_support mask u nrec args container body abstracted :
 nrec <= container.(ind_npars) -> container.(ind_npars) <= #|args| ->
 container.(ind_npars) = context_assumptions container.(ind_params) ->
 closedn_ctx 0 (smash_context [] container.(ind_params)) ->
 closedn container.(ind_npars) abstracted ->
 forallb (on_free_vars (capture_selected mask)) (firstn nrec args) ->
 on_free_vars (capture_selected mask) (nested_generic_constructor_instance u nrec args container body abstracted).
Proof.
 intros prefix enough parameters context_scope source_scope supported.
 rw (nested_generic_instance_prefix u nrec args container body abstracted prefix enough parameters).
 apply capture_constructor_support.
 - exact supported.
 - eapply nested_generic_capture_source_scoped; eassumption.
Qed.

Lemma nested_generic_constructor_scoped u nrec args container body abstracted depth :
 nrec <= container.(ind_npars) -> container.(ind_npars) <= #|args| ->
 container.(ind_npars) = context_assumptions container.(ind_params) ->
 closedn_ctx 0 (smash_context [] container.(ind_params)) ->
 closedn container.(ind_npars) abstracted -> forallb (closedn depth) args ->
 closedn depth (nested_generic_constructor_instance u nrec args container body abstracted).
Proof.
 intros prefix enough parameters context_scope source_scope actual_scope.
 rw (nested_generic_instance_prefix u nrec args container body abstracted prefix enough parameters).
 pose proof (nested_generic_capture_source_scoped nrec args container body abstracted
   prefix enough parameters context_scope source_scope) as scoped.
 unfold nested_constructor_instance. apply closedn_subst0.
 - rw forallb_rev. apply All_forallb, All_firstn, forallb_All, actual_scope.
 - rw closedn_subst_instance List.length_rev.
   eapply closed_upwards; [exact scoped|lia].
Qed.

Definition generic_capture_instance_certificate mask Γ u nrec args container body abstracted :=
 let instance := nested_generic_constructor_instance u nrec args container body abstracted in
 ((closedn_ctx 0 (capture_context mask Γ) = true) *
  (closedn (capture_count mask) (capture_term mask instance) = true) *
  (rename (capture_up mask) (capture_term mask instance) = instance) *
  (capture_term mask instance = nested_generic_constructor_instance u nrec
     (map (capture_term mask) args) container body abstracted))%type.

Theorem generic_capture_instance_correct mask Γ protected u nrec args container body abstracted :
 nrec <= container.(ind_npars) -> container.(ind_npars) <= #|args| ->
 container.(ind_npars) = context_assumptions container.(ind_params) ->
 closedn_ctx 0 (smash_context [] container.(ind_params)) ->
 closedn container.(ind_npars) abstracted ->
 capture_prune Γ (firstn nrec args) protected = Some mask ->
 generic_capture_instance_certificate mask Γ u nrec args container body abstracted.
Proof.
 intros prefix enough parameters context_scope source_scope computed.
 pose proof (capture_prune_valid _ _ _ _ computed) as checked.
 move/andP: checked=> [/andP [dependencies roots] protection].
 pose proof (capture_generic_constructor_support mask u nrec args container body abstracted
   prefix enough parameters context_scope source_scope roots) as support.
 unfold generic_capture_instance_certificate. repeat split.
 - now apply capture_context_scoped.
 - now apply capture_term_scoped.
 - now apply capture_term_restore.
 - eapply capture_generic_constructor_instance; eassumption.
Qed.
