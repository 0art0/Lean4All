(* Distributed under the terms of the MIT license. *)
(** Parameter definitions are expanded before generic uniform instantiation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICUnivSubst
 PCUICContextSubst PCUICSigmaCalculus.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Lemma nested_parameter_lets_fields u params actual s fields :
 context_subst (subst_instance u params) actual s ->
 subst_context s 0 (subst_instance u fields) =
 subst_context (List.rev actual) 0 (subst_instance u (expand_lets_ctx params fields)).
Proof.
 intro substituted. rw (context_subst_subst_extended_subst _ _ _ substituted).
 rw subst_context_map_subst_expand_lets.
 - rw List.length_rev. symmetry. exact (context_subst_length2 substituted).
 - now rw subst_instance_expand_lets_ctx.
Qed.
Lemma nested_parameter_lets_instance u params k t :
 subst_instance u (expand_lets_k params k t) =
 expand_lets_k (subst_instance u params) k (subst_instance u t).
Proof.
 unfold expand_lets_k. rw subst_instance_subst subst_instance_extended_subst subst_instance_lift.
 now rw context_assumptions_subst_instance subst_instance_length.
Qed.
Lemma nested_parameter_lets_result u params actual s k t :
 context_subst (subst_instance u params) actual s ->
 subst s k (subst_instance u t) =
 subst (List.rev actual) k (subst_instance u (expand_lets_k params k t)).
Proof.
 intro substituted. rw (context_subst_subst_expand_lets _ _ _ _ _ substituted).
 now rw nested_parameter_lets_instance.
Qed.

Lemma nested_parameter_lets_telescope params fields s t :
 expand_lets params (it_mkProd_or_LetIn fields s t) =
 it_mkProd_or_LetIn (expand_lets_ctx params fields) s (expand_lets_k params #|fields| t).
Proof.
 unfold expand_lets, expand_lets_k, expand_lets_ctx, expand_lets_k_ctx.
 rw lift_it_mkProd_or_LetIn subst_it_mkProd_or_LetIn.
 rw lift_context_length. cbn. now rw Nat.add_comm.
Qed.
