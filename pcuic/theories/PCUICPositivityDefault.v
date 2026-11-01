(* Distributed under the terms of the MIT license. *)
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICGuard PCUICTyping.

(** * Production positivity criterion

    The typing judgment and its metatheory are parametric in the
    [PositivityCriterion], as they are in the [GuardChecker]. This module
    provides the production instance, which follows the typed, proof-opaque
    nested checker; import it only where that specific criterion is meant. *)

#[export] Instance pcuic_positivity_criterion {cf : checker_flags} {gc : GuardChecker} :
    PositivityCriterion := comparison_positivity_criterion (cumulSpec0 typing).

(** A criterion that accepts every constructor the production criterion
    accepts inherits well-formedness from it. Kernels proved sound for the
    production criterion are thereby sound for any such criterion, as kernels
    proved sound for an executable guard are for any [GuardChecker] it meets. *)
Definition accepts_production_positivity {cf : checker_flags} {gc : GuardChecker}
    (pc : PositivityCriterion) :=
  forall Σ kn md i T,
    positive_constructor (PositivityCriterion:=pcuic_positivity_criterion) Σ kn md i T ->
    positive_constructor (PositivityCriterion:=pc) Σ kn md i T.

Lemma wf_production_transfer {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    (accepts : accepts_production_positivity pc) (Σ : global_env) :
  wf (positivity_criterion:=pcuic_positivity_criterion) Σ -> wf (positivity_criterion:=pc) Σ.
Proof. apply on_global_env_criterion_transfer, accepts. Qed.

Lemma wf_ext_production_transfer {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
    (accepts : accepts_production_positivity pc) (Σ : global_env_ext) :
  wf_ext (positivity_criterion:=pcuic_positivity_criterion) Σ -> wf_ext (positivity_criterion:=pc) Σ.
Proof. intros [wfΣ udecl]. split; [exact (wf_production_transfer accepts _ wfΣ)|exact udecl]. Qed.
