(* Distributed under the terms of the MIT license. *)
(** Reuse the kernel-checked SProp cycle under its explicit test guard.
    Certification must not require evaluating this proof or proving its
    head reduction accessible. This does not change the production guard. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPositivityReduction.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityTests.
From MetaRocq.SetModel Require Import ModelNestedStagedUniformity.
Module StagedProofOpacity.
Import NestedSPropCycle.
#[local] Existing Instance sprop_checker_flags.
#[local] Existing Instance loop_guard.
Lemma cyclic_proof_certificate n parameters :
 staged_uniform_source (cumulSpec0 typing) cycle_env cycle_N [] n parameters [] loop_term.
Proof.
 apply sus_proof. exists cycle_U. split; apply cumul_Refl.
 - exact (loop_typed I eq_refl).
 - exact (loop_P [] localenv_nil).
Qed.
Lemma cyclic_proof_mentions_owner : no_ind_occ cycle_N.(inductive_mind) loop_term = false.
Proof. reflexivity. Qed.
Theorem cyclic_certificate_without_reduction_accessibility n parameters :
 staged_uniform_source (cumulSpec0 typing) cycle_env cycle_N [] n parameters [] loop_term *
 (~Acc (fun next source => ∥positivity_step cycle_env [] source next∥) loop_term).
Proof. split; [apply cyclic_proof_certificate|apply loop_inaccessible]. Qed.
End StagedProofOpacity.
