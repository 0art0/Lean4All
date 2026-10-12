(* Distributed under the terms of the MIT license. *)
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import FuelSearch TemplateQuoteCheck
  TemplateUnboundedChecker.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

(** The definedness proof is opaque; evaluation still finds the first
    success. Later successful runs deliberately return different values. *)
Definition delayed_answer fuel : option nat := if Nat.ltb fuel 3 then None else Some fuel.

Lemma delayed_answer_defined : defined (search_fuel delayed_answer).
Proof. exact (search_fuel_defined_at delayed_answer 5 5 eq_refl). Qed.

Example unbounded_search_uses_first_success :
  value (search_fuel delayed_answer) delayed_answer_defined = 3.
Proof. vm_compute. reflexivity. Qed.

#[local] Existing Instance sprop_checker_flags.
Definition unbounded_quoted_resources := resources_without_fuel quoted_resources.

Lemma quoted_identity_search_defined :
  defined (check_template_environment unbounded_quoted_resources quoted_identity.1).
Proof.
  pose proof (accepted_run := identity_is_accepted).
  unfold checked_identity in accepted_run.
  destruct (TemplateIndCheck.check_template_environment_bounded quoted_resources quoted_identity.1)
    as [result|] eqn:found; [|discriminate accepted_run].
  exact (check_template_environment_defined unbounded_quoted_resources quoted_identity.1
    1000 result found).
Qed.

Example unbounded_identity_environment_computes :
  #|(value (check_template_environment unbounded_quoted_resources quoted_identity.1)
    quoted_identity_search_defined).π1.(declarations)| =
  #|quoted_identity.1.(Ast.Env.declarations)|.
Proof. Timeout 60 vm_compute. reflexivity. Qed.

Lemma quoted_nat_search_defined :
  defined (check_template_environment unbounded_quoted_resources quoted_nat.1).
Proof.
  pose proof (accepted_run := nat_is_accepted). unfold checked_nat in accepted_run.
  destruct (TemplateIndCheck.check_template_environment_bounded quoted_resources quoted_nat.1)
    as [result|] eqn:found; [|discriminate accepted_run].
  exact (check_template_environment_defined unbounded_quoted_resources quoted_nat.1
    1000 result found).
Qed.

Example unbounded_inductive_environment_computes :
  #|(value (check_template_environment unbounded_quoted_resources quoted_nat.1)
    quoted_nat_search_defined).π1.(declarations)| = #|quoted_nat.1.(Ast.Env.declarations)|.
Proof. Timeout 60 vm_compute. reflexivity. Qed.

Example unbounded_inductive_environment_is_well_formed :
  ∥ wf (value (check_template_environment unbounded_quoted_resources quoted_nat.1)
    quoted_nat_search_defined).π1 ∥.
Proof. exact (check_template_environment_sound _ _ _). Qed.
