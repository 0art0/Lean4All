(* Distributed under the terms of the MIT license. *)
(** Partial parameter instantiation beneath constructor fields. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICUnivSubst PCUICCaseInstantiation PCUICContextSubst PCUICClosed.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedUniformInstantiation.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".

Definition nested_uniform_fields u nrec actual (fields : context) :=
 subst_context (List.rev (firstn nrec actual)) #|skipn nrec actual|
   (subst_instance u fields).
Definition nested_uniform_result u nrec actual k t :=
 subst (List.rev (firstn nrec actual)) (k + #|skipn nrec actual|) (subst_instance u t).

Lemma nested_uniform_fields_complete u nrec actual fields :
 subst_context (List.rev (skipn nrec actual)) 0 (nested_uniform_fields u nrec actual fields) =
 subst_context (List.rev actual) 0 (subst_instance u fields).
Proof.
 unfold nested_uniform_fields. rw -(List.length_rev (skipn nrec actual)).
 rw -subst_app_context -List.rev_app_distr firstn_skipn. reflexivity.
Qed.
Lemma nested_uniform_result_complete u nrec actual k t :
 subst (List.rev (skipn nrec actual)) k (nested_uniform_result u nrec actual k t) =
 subst (List.rev actual) k (subst_instance u t).
Proof.
 unfold nested_uniform_result. rw -(List.length_rev (skipn nrec actual)).
 rw -subst_app_simpl -List.rev_app_distr firstn_skipn. reflexivity.
Qed.
Lemma nested_uniform_fields_length u nrec actual fields :
 #|nested_uniform_fields u nrec actual fields| = #|fields|.
Proof. unfold nested_uniform_fields. now rw subst_context_length subst_instance_length. Qed.
Lemma nested_uniform_fields_assumptions u nrec actual fields :
 context_assumptions (nested_uniform_fields u nrec actual fields) = context_assumptions fields.
Proof.
 unfold nested_uniform_fields.
 now rw context_assumptions_subst_context context_assumptions_subst_instance.
Qed.

Lemma nested_uniform_parameter_substitution params actual :
 #|actual| = context_assumptions params ->
 context_subst (smash_context [] params) actual (List.rev actual).
Proof.
 intro count. apply context_subst_assumption_context.
 - apply assumption_context_smash_nil.
 - now rw smash_context_length count.
Qed.
