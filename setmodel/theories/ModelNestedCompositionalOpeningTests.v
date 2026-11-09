(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SetTheory ModelNestedRepeatedSpecializationTests
 NestedCompositionalOpeningTests NestedEnvironmentCatalogTests NestedSourceExtractionTests NestedRepeatedSpecializationTests NestedRepeatedCheckingTests.
From Stdlib Require Import ssreflect.
Module ModelNestedCompositionalOpeningTests (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedRepeatedSpecializationTests.ModelNestedRepeatedSpecializationTests Z C.
Import L.
Set Default Goal Selector "!".
Section Source.
Context {cf : checker_flags} {gc : GuardChecker}.
Definition compositional_emitted_sources := flat_map (fun result => match result with
 | Some sources => sources | None => [] end) nco_emitted.
Lemma compositional_emitted_covariant g g' :
 genv_agree repeated_prefix g g' ->
 (forall ind u, In (ind,u) repeated_heads -> forall v args,
   g_ind g ind u v args ⊂ g_ind g' ind u v args) ->
 forall v E result x, joint_observed_values g v E compositional_emitted_sources result x ->
 joint_observed_values g' v E compositional_emitted_sources result x.
Proof.
 unfold compositional_emitted_sources. rw nco_matches_checked_emission.
 exact (repeated_emitted_covariant g g').
Qed.
Definition extracted_emitted_sources := flat_map (fun result => match result with
 | Some sources => sources | None => [] end) nse_emitted.
Lemma extracted_emitted_covariant g g' :
 genv_agree repeated_prefix g g' ->
 (forall ind u, In (ind,u) repeated_heads -> forall v args,
   g_ind g ind u v args ⊂ g_ind g' ind u v args) ->
 forall v E result x, joint_observed_values g v E extracted_emitted_sources result x ->
 joint_observed_values g' v E extracted_emitted_sources result x.
Proof.
 unfold extracted_emitted_sources. rw nse_extracted_emission_matches.
 exact (compositional_emitted_covariant g g').
Qed.
Definition catalog_emitted_sources := flat_map (fun result => match result with
 | Some sources => sources | None => [] end) nec_emitted.
Lemma catalog_emitted_covariant g g' :
 genv_agree repeated_prefix g g' ->
 (forall ind u, In (ind,u) repeated_heads -> forall v args,
   g_ind g ind u v args ⊂ g_ind g' ind u v args) ->
 forall v E result x, joint_observed_values g v E catalog_emitted_sources result x ->
 joint_observed_values g' v E catalog_emitted_sources result x.
Proof.
 unfold catalog_emitted_sources. rw nec_emission_matches.
 exact (compositional_emitted_covariant g g').
Qed.
(** The emitted constructor metadata agrees with [nrs_mutual], whose full
    checking/supportedness and actual block monotonicity are already proved. *)
End Source.
End ModelNestedCompositionalOpeningTests.
