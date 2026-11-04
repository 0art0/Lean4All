(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICUniformParameters PCUICUniformParametersTests.
From MetaRocq.SafeChecker Require Import UniformPrefixSelection.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Section NonuniformSuffix.
  Context (Σ : global_env_ext).
  Definition changed_partial_check n : partial bool :=
    p_ret (match changed_prefix_check Σ n with Some _ => true | None => false end).

  Lemma changed_partial_check_sound n :
    changed_partial_check n ↦ true -> ∥ changed_prefix_certificate Σ n ∥.
  Proof.
    unfold changed_partial_check. intro checked.
    apply uniform_return_observation in checked.
    destruct (changed_prefix_check Σ n) as [cert|]; [now apply sq | discriminate].
  Qed.

  Lemma changed_partial_check_rejection n : n <= 2 ->
    changed_partial_check n ↦ false -> changed_prefix_certificate Σ n -> False.
  Proof.
    intros bounded checked cert. unfold changed_partial_check in checked.
    apply uniform_return_observation in checked.
    destruct (changed_prefix_check Σ n) eqn:observation; [discriminate |].
    eapply changed_prefix_check_complete; eassumption.
  Qed.

  Example partial_selector_retains_uniform_parameter :
    uniform_prefix_select changed_partial_check 2 ↦ Some 1.
  Proof.
    cbn [uniform_prefix_select].
    eapply hasdef_bind with (w := false); [apply hasdef_ret |].
    eapply hasdef_bind with (w := true); [apply hasdef_ret | apply hasdef_ret].
  Qed.

  Example partial_selected_count_is_maximal n : n <= 2 ->
    changed_prefix_certificate Σ n -> n <= 1.
  Proof.
    destruct (uniform_prefix_select_maximal changed_partial_check
      (changed_prefix_certificate Σ) 2 1
      (fun m _ => changed_partial_check_sound m) changed_partial_check_rejection
      partial_selector_retains_uniform_parameter) as [_ [_ largest]].
    exact (largest n).
  Qed.
End NonuniformSuffix.

(** Lack of a completed check must not silently become a smaller count. *)
Definition incomplete_prefix_check n : partial bool :=
  match n with 2 => undefined | _ => p_ret true end.

Example smaller_check_is_defined : incomplete_prefix_check 1 ↦ true.
Proof. apply hasdef_ret. Qed.

Example undefined_larger_check_remains_undefined result :
  uniform_prefix_select incomplete_prefix_check 2 ↦ result -> False.
Proof.
  intro execution. cbn [uniform_prefix_select] in execution.
  destruct (uniform_bind_observation _ _ _ execution) as [answer [[impossible _] _]].
  exact impossible.
Qed.
