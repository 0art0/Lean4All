(* Distributed under the terms of the MIT license. *)
(** Repeated source specialization closes the Box(active) covariance gap for
    the checked three-family regression. No foreign-container variance premise
    is used: the actual emitted constructor types are ordinary mutual shapes. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory ModelNestedJointPositivity
 NestedRepeatedSpecializationTests NestedRepeatedCheckingTests NestedParameterViewsTests.
From Stdlib Require Import ssreflect ssrbool.
Module ModelNestedRepeatedSpecializationTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedJointPositivity.ModelNestedJointPositivity Z C.
Import L.
Set Default Goal Selector "!".
Definition repeated_heads : list nesting_head :=
 [(mkInd nrs_target 0,[]);(mkInd nrs_target 1,[]);(mkInd nrs_target 2,[])].
Definition repeated_prefix c := negb (nrs_target == c).
Section Compiled.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition repeated_emitted_sources := flat_map (fun result => match result with
 | Some sources => sources | None => [] end) nrs_emitted.
Lemma repeated_emitted_check : forallb (joint_constructor_check repeated_prefix repeated_heads 0) repeated_emitted_sources = true.
Proof. reflexivity. Qed.
Lemma repeated_emitted_covariant g g' :
 genv_agree repeated_prefix g g' ->
 (forall ind u, In (ind,u) repeated_heads -> forall v args,
   g_ind g ind u v args ⊂ g_ind g' ind u v args) ->
 forall v E result x,
 joint_observed_values g v E repeated_emitted_sources result x ->
 joint_observed_values g' v E repeated_emitted_sources result x.
Proof.
 intros same grow. apply (joint_checked_values_mono repeated_prefix repeated_heads g g'
   repeated_emitted_sources 0 same grow). exact repeated_emitted_check.
Qed.
(** The structured-parameter opener computes the same target in one revisit.
    Reuse the checked emission theorem rather than assume foreign covariance. *)
Definition parameter_view_emitted_sources := flat_map (fun result => match result with
 | Some sources => sources | None => [] end) npvt_emitted.
Lemma parameter_view_emitted_covariant g g' :
 genv_agree repeated_prefix g g' ->
 (forall ind u, In (ind,u) repeated_heads -> forall v args,
   g_ind g ind u v args ⊂ g_ind g' ind u v args) ->
 forall v E result x,
 joint_observed_values g v E parameter_view_emitted_sources result x ->
 joint_observed_values g' v E parameter_view_emitted_sources result x.
Proof.
 unfold parameter_view_emitted_sources. rw npvt_emission_matches.
 exact (repeated_emitted_covariant g g').
Qed.
End Compiled.
Lemma repeated_joint_sources j body : nth_error nrs_mutual.(ind_bodies) j = Some body ->
 All (fun cd => joint_constructor repeated_prefix repeated_heads 0
   (joint_constructor_source (mkInd nrs_target j) [] body cd)) body.(ind_ctors).
Proof.
 destruct j as [|[|[|j]]]; intro found.
 - inversion found; subst. constructor; [|constructor; [|constructor]];
   apply joint_constructor_check_sound; reflexivity.
 - inversion found; subst. constructor; [|constructor; [|constructor]];
   apply joint_constructor_check_sound; reflexivity.
 - inversion found; subst. constructor; [|constructor]; apply joint_constructor_check_sound; reflexivity.
 - destruct j; discriminate.
Qed.
Theorem repeated_block_operator_monotone g R S : vfam_le R S ->
 vfam_le (blockΨ g nrs_target nrs_mutual R) (blockΨ g nrs_target nrs_mutual S).
Proof.
 apply (joint_block_monotone g nrs_target nrs_mutual repeated_heads); [reflexivity|].
 exact repeated_joint_sources.
Qed.
End ModelNestedRepeatedSpecializationTests.
