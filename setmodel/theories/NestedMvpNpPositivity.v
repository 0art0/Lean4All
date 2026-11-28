(* Distributed under the terms of the MIT license. *)
(** * Run 135 (A5): positivity of the regrouped block

    The production positivity criterion ([comparison_positivity_criterion])
    reads the declared block [md] only through the bodies it names
    ([mdecl_at_i], with the number of arguments [ind_realargs] of the body,
    computed from [ind_type]) and its abstract instance.  So a derivation
    for [md] is one for any [md'] with the same abstract instance whose
    bodies, at the same positions, have the same [ind_realargs]
    ([cpa_transfer], [cpc_transfer], [cpcons_transfer]).  The regrouped block
    [mvp_np_md md] is such a block ([mvp_np_positive]). *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityDefault.
From MetaRocq.SetModel Require Import NestedMvpNonUniform.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Section Transfer.
Context {cf : checker_flags} {gc : GuardChecker}.
Context {pred : PositivityReduction} (pr : global_env_ext -> context -> term -> term -> term -> Type) (Σ : global_env_ext) (kn : kername) (md md' : mutual_inductive_body).
Context (hinst : abstract_ind_instance md' = abstract_ind_instance md)
  (hbody : forall body ind, mdecl_at_i kn md body ind ->
     ∑ body', mdecl_at_i kn md' body' ind × ind_realargs body' = ind_realargs body).

Fixpoint cpa_transfer heads Γ t (h : comparison_positive_argument pr Σ kn md heads Γ t) {struct h} :
  comparison_positive_argument pr Σ kn md' heads Γ t
with cpc_transfer heads Γ marker u t (h : comparison_positive_container pr Σ kn md heads Γ marker u t) {struct h} :
  comparison_positive_container pr Σ kn md' heads Γ marker u t.
Proof.
  - destruct h.
    + now eapply cpa_closed.
    + match goal with hm0 : mdecl_at_i _ _ _ _ |- _ => destruct (hbody _ _ hm0) as [body' [hm hr]] end.
      rw -hinst. eapply cpa_recursive; [|eassumption|exact hm]. now rw hr.
    + eapply cpa_product; [eassumption|exact (cpa_transfer _ _ _ h)].
    + eapply cpa_let; exact (cpa_transfer _ _ _ h).
    + eapply cpa_reduction; [eassumption|exact (cpa_transfer _ _ _ h)].
    + eapply cpa_head; eassumption.
    + eapply cpa_nested; try eassumption.
      intros marker h1 h2 h3 h4 h5 h6.
      match goal with a0 : forall marker, _ |- _ => specialize (a0 marker h1 h2 h3 h4 h5 h6); rename a0 into A0 end.
      clear -A0 cpc_transfer.
      induction A0 as [|cd l [ab [hab hc]] rest IH].
      * exact All_nil.
      * exact (All_cons (ab; (hab, cpc_transfer _ _ _ _ _ hc)) IH).
    + eapply cpa_up; exact (cpa_transfer _ _ _ h).
    + eapply cpa_upA; exact (cpa_transfer _ _ _ h).
  - destruct h.
    + now eapply cpc_conclusion.
    + eapply cpc_product; [apply cpa_transfer; eassumption|exact (cpc_transfer _ _ _ _ _ h)].
    + eapply cpc_let; exact (cpc_transfer _ _ _ _ _ h).
    + eapply cpc_reduction; [eassumption|exact (cpc_transfer _ _ _ _ _ h)].
Defined.

Lemma cpcons_transfer i Γ t :
  comparison_positive_constructor pr Σ kn md i Γ t -> comparison_positive_constructor pr Σ kn md' i Γ t.
Proof.
  induction 1.
  - rw -hinst. now eapply cpc_outer_conclusion.
  - eapply cpc_outer_product; [apply cpa_transfer; eassumption|exact IHX].
  - eapply cpc_outer_let; exact IHX.
Qed.
End Transfer.

(** The regrouped block. *)
Lemma mvp_np_mdecl_at_i kn md body ind :
  mdecl_at_i kn md body ind ->
  ∑ body', mdecl_at_i kn (mvp_np_md md) body' ind × ind_realargs body' = ind_realargs body.
Proof.
  intros [hk hn]. destruct (mvp_np_okb md) eqn:hok.
  - exists (mvp_np_body (mvp_np_gs md) body). split; [split; [exact hk|]|].
    + rw (mvp_np_md_bodies md hok) nth_error_map hn. reflexivity.
    + rw /ind_realargs mvp_np_body_type. reflexivity.
  - rw (mvp_np_md_id md hok). exists body. split; [split; assumption|reflexivity].
Defined.

Lemma mvp_np_abstract_inst md : abstract_ind_instance (mvp_np_md md) = abstract_ind_instance md.
Proof. rw /abstract_ind_instance mvp_np_md_universes. reflexivity. Qed.

Theorem mvp_np_positive {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) kn md :
  positive_inductive (PositivityCriterion := pcuic_positivity_criterion) Σ kn md ->
  positive_inductive (PositivityCriterion := pcuic_positivity_criterion) Σ kn (mvp_np_md md).
Proof.
  intro positive.
  destruct (mvp_np_okb md) eqn:regrouped; [|now rw (mvp_np_md_id md regrouped)].
  change (positive_mutual_inductive_body
    (fun i cd => comparison_positive_constructor (convSpec0 typing) Σ kn
      (mvp_np_md md) i [] cd.(cstr_type)) (mvp_np_md md)).
  unfold positive_mutual_inductive_body, positive_inductive_body.
  rewrite (mvp_np_md_bodies md regrouped).
  change (Alli (fun i b => All (fun cd =>
    comparison_positive_constructor (convSpec0 typing) Σ kn md i [] cd.(cstr_type))
    b.(ind_ctors)) 0 md.(ind_bodies)) in positive.
  induction positive as [|i body bodies accepted rest ih]; constructor; [|exact ih].
  cbn [mvp_np_body ind_ctors]. apply All_map.
  eapply All_impl; [exact accepted|]. intros ctor proof.
  rewrite mvp_np_ctor_type.
  exact (cpcons_transfer (convSpec0 typing) Σ kn md (mvp_np_md md) (mvp_np_abstract_inst md)
    (mvp_np_mdecl_at_i kn md) i [] _ proof).
Qed.
