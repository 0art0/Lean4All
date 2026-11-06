(* Distributed under the terms of the MIT license. *)
(** Capture transport for parameter-scoped constructor syntax, independent of
    the positivity rule used to open the container. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICClosed PCUICOnFreeVars
 PCUICRenameConv PCUICSigmaCalculus.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedCapturePruning.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Lemma capture_constructor_instance mask u parameters abstracted :
 closedn #|parameters| abstracted ->
 capture_term mask (nested_constructor_instance u parameters abstracted) =
 nested_constructor_instance u (map (capture_term mask) parameters) abstracted.
Proof.
 intro scoped. unfold capture_term, nested_constructor_instance.
 rw rename_subst0 List.length_rev rename_closedn.
 - now rw closedn_subst_instance.
 - now rw map_rev.
Qed.
Lemma capture_constructor_support mask u parameters abstracted :
 forallb (on_free_vars (capture_selected mask)) parameters -> closedn #|parameters| abstracted ->
 on_free_vars (capture_selected mask) (nested_constructor_instance u parameters abstracted).
Proof.
 intros parameters_ok scoped. unfold nested_constructor_instance. apply on_free_vars_subst.
 - now rw forallb_rev.
 - rw List.length_rev on_free_vars_subst_instance.
   rw closedP_on_free_vars in scoped.
   eapply on_free_vars_impl; [|exact scoped]. intros i hi.
   unfold closedP, shiftnP in *. destruct (i <? #|parameters|); cbn in *; auto.
Qed.

Definition capture_instance_certificate mask Γ u parameters abstracted :=
 let instance := nested_constructor_instance u parameters abstracted in
 ((closedn_ctx 0 (capture_context mask Γ) = true) *
  (closedn (capture_count mask) (capture_term mask instance) = true) *
  (rename (capture_up mask) (capture_term mask instance) = instance) *
  (capture_term mask instance = nested_constructor_instance u
     (map (capture_term mask) parameters) abstracted))%type.
