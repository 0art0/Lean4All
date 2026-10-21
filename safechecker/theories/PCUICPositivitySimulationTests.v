(* Distributed under the terms of the MIT license. *)
(** A substitution invariant must observe the uses of its substituted values. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICLiftSubst
  PCUICSigmaCalculus PCUICPositivityReduction.
From MetaRocq.SafeChecker Require Import PCUICPositivitySimulation
  PCUICPositivityInstantiation PCUICPositivityPreservation PCUICRecursiveSubstitution
  PCUICPositivityCheck PCUICPositivityCompleteness PCUICPositivityCheckTests.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Definition simulation_identity :=
  tLambda test_anon Sort.type1 Sort.type1 (tSort Sort.type0)
    (tSort Sort.type0) (tRel 0).
Definition simulation_negative :=
  tLambda test_anon Sort.type1 Sort.type1 (tSort Sort.type0)
    (tSort Sort.type0)
    (tProd test_anon Sort.type0 Sort.type0 (tRel 0) (tRel 1)).
Definition simulation_open_application :=
  tApp test_anon Sort.type1 Sort.type1 (tSort Sort.type0)
    (tSort Sort.type0) (tRel 0) test_self.

Section Regression.
Context {cf : checker_flags}.

Example positivity_observations_do_not_determine_function_behaviour :
  positive_value_simulation test_env test_kn test_mdecl 0
    simulation_identity simulation_negative.
Proof.
  split; [easy|]. split; intros k Γ Γ' closed positive.
  - apply pos_arg_closed. unfold no_block_occ. rw no_ind_occ_lift.
    change (closedn #|Γ'| (lift0 k simulation_negative) && true).
    now rw andb_true_r.
  - cbn [simulation_identity lift0 lift] in positive. depelim positive.
Qed.

Example identity_application_is_positive :
  positive_cstr_arg test_env test_kn test_mdecl []
    (subst0 [simulation_identity] simulation_open_application).
Proof.
  eapply pos_arg_red with (ty' := test_self).
  - eapply pos_red_step; [apply pos_beta|apply pos_red_refl].
  - apply pos_arg_concl with (idecl := test_body).
    + reflexivity.
    + constructor.
    + split; reflexivity.
Qed.

Lemma negative_application_is_rejected fuel :
  check_positive_arg test_env test_kn test_mdecl fuel []
    (subst0 [simulation_negative] simulation_open_application) = None.
Proof. destruct fuel as [|[|fuel]]; reflexivity. Qed.

Example negative_application_is_not_positive :
  positive_cstr_arg test_env test_kn test_mdecl []
    (subst0 [simulation_negative] simulation_open_application) -> False.
Proof.
  intro positive.
  destruct (positive_argument_complete test_env test_kn test_mdecl positive)
    as [bound complete].
  destruct (complete bound (Nat.le_refl bound)) as [answer found].
  rw negative_application_is_rejected in found. discriminate found.
Qed.

Example positivity_observations_do_not_imply_contextual_replacement :
  positive_value_replacement test_env test_kn test_mdecl 0
    simulation_identity simulation_negative -> False.
Proof.
  intro replacement. apply negative_application_is_not_positive.
  exact (replacement.2.1 simulation_open_application 0 [] []
    eq_refl identity_application_is_positive).
Qed.
(** Without a recovered value pair, binder and lift operations cannot
    introduce the unrelated functions used by the counterexample above. *)
Lemma recovery_without_value_pairs σ τ
    (compatible : positive_recovery_substitution test_env (fun _ _ => False)
      test_kn test_mdecl 0 σ τ) :
  forall n, σ n = τ n.
Proof.
  induction compatible.
  - reflexivity.
  - intros n. unfold up. destruct (1 <=? n); [now rw IHcompatible|reflexivity].
  - intros n. now rw IHcompatible.
  - contradiction.
Qed.

Example positivity_observations_cannot_introduce_recovered_values :
  positive_recovery_substitution test_env (fun _ _ => False) test_kn test_mdecl 0
    (subst_cons simulation_identity ids) (subst_cons simulation_negative ids) -> False.
Proof.
  intro compatible.
  pose proof (same := recovery_without_value_pairs _ _ compatible 0).
  discriminate same.
Qed.
End Regression.
