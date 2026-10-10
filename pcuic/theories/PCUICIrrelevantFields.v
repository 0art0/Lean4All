(* Distributed under the terms of the MIT license. *)
(** Sort annotations of the fields used by singleton elimination. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
  PCUICTyping PCUICCumulativitySpec PCUICGlobalEnv PCUICWeakeningEnvTyp
  PCUICEquality PCUICRenameTyp PCUICUnivSubst PCUICLiftSubst.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Definition assumptions_prop (Δ : context) :=
  Forall (fun d => d.(decl_body) = None -> d.(decl_sort) = sSProp) Δ.

Lemma sorts_local_ctx_assumptions_prop {cf : checker_flags} {Σ Γ Δ us} :
  sorts_local_ctx (lift_typing typing) Σ Γ Δ us ->
  forallb Sort.is_sprop us -> assumptions_prop Δ.
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in us |- *; intros h hp; [constructor| |].
  - destruct h as [h _]. constructor; [discriminate|exact (ih _ h hp)].
  - destruct us as [|u us]; [contradiction|].
    destruct h as [h [ht he]]. move/andP: hp => [hu hus].
    constructor; [|exact (ih _ h hus)]. cbn in he |- *. intros _.
    subst sd. destruct u; [reflexivity|discriminate hu|discriminate hu].
Qed.

Lemma assumptions_prop_fold f Δ :
  assumptions_prop Δ -> assumptions_prop (fold_context_k f Δ).
Proof.
  unfold assumptions_prop. induction Δ as [|[na [b|] A sd] Δ ih]; intros h;
    inversion h; subst; [constructor| |];
    rw fold_context_k_snoc0 /snoc /= /map_decl /=;
    constructor; [discriminate|now apply ih|assumption|now apply ih].
Qed.

Lemma assumptions_prop_instance u Δ :
  assumptions_prop Δ -> assumptions_prop (subst_instance u Δ).
Proof.
  unfold assumptions_prop. induction Δ as [|[na [b|] A sd] Δ ih]; intros h;
    inversion h; subst; [constructor| |]; cbn; constructor.
  - discriminate.
  - now apply ih.
  - intros _. match goal with H : decl_body _ = None -> _ |- _ => specialize (H eq_refl) end.
    cbn in *. subst sd. reflexivity.
  - now apply ih.
Qed.

Lemma assumptions_prop_alpha {Δ Δ'} :
  eq_context_upto_names Δ Δ' -> assumptions_prop Δ -> assumptions_prop Δ'.
Proof.
  intros ha. induction ha; intro hp; [constructor|].
  inversion hp; subst. destruct r; constructor; cbn in *; auto.
  all: apply IHha; assumption.
Qed.

Lemma assumptions_prop_expand Δ Δ' :
  assumptions_prop Δ' -> assumptions_prop (expand_lets_ctx Δ Δ').
Proof.
  unfold expand_lets_ctx, expand_lets_k_ctx, subst_context, lift_context.
  intro h. repeat apply assumptions_prop_fold. exact h.
Qed.

Section Fields.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma irrelevant_ind_sort {ind md id} :
  declared_inductive Σ ind md id ->
  id.(ind_relevance) = Irrelevant -> id.(ind_sort) = sSProp.
Proof using wfΣ.
  intros hd hr. pose proof (h := ind_relevance_compat (on_declared_inductive hd).2).
  rw hr in h. destruct id.(ind_sort); [reflexivity|discriminate h|discriminate h].
Qed.

Lemma irrelevant_ind_singleton {ind md id cd} :
  declared_inductive Σ ind md id ->
  id.(ind_relevance) = Irrelevant ->
  (forall s, is_allowed_ind_elimination id.(ind_kelim) s) ->
  nth_error id.(ind_ctors) 0 = Some cd -> id.(ind_ctors) = [cd].
Proof using wfΣ.
  intros hd hr helim hn.
  pose proof (hsort := irrelevant_ind_sort hd hr).
  assert (hkelim : id.(ind_kelim) = Some IntoAny).
  { pose proof (h := helim Sort.type0). destruct id.(ind_kelim) as [[| |]|]; try discriminate h; reflexivity. }
  pose proof (oib := (on_declared_inductive hd).2).
  pose proof (hs := (ind_sorts oib).2). pose proof (hc := onConstructors oib).
  rw hsort in hs. cbn in hs. rw hkelim in hs.
  pose proof (hlen := All2_length hc).
  destruct (ind_cunivs oib) as [|c0 [|c1 rest]]; cbn in hs, hlen.
  - destruct id.(ind_ctors); [discriminate hn|cbn in hlen; lia].
  - destruct id.(ind_ctors) as [|x [|y l]]; cbn in hlen, hn; try lia.
    now injection hn as <-.
  - discriminate hs.
Qed.

Lemma irrelevant_constructor_fields {ind md id cd} :
  declared_inductive Σ ind md id ->
  id.(ind_relevance) = Irrelevant ->
  (forall s, is_allowed_ind_elimination id.(ind_kelim) s) ->
  nth_error id.(ind_ctors) 0 = Some cd -> assumptions_prop cd.(cstr_args).
Proof using wfΣ.
  intros hd hr helim hn.
  pose proof (hctors := irrelevant_ind_singleton hd hr helim hn).
  pose proof (hsort := irrelevant_ind_sort hd hr).
  assert (hkelim : id.(ind_kelim) = Some IntoAny).
  { pose proof (h := helim Sort.type0). destruct id.(ind_kelim) as [[| |]|]; try discriminate h; reflexivity. }
  assert (hdc : declared_constructor Σ (ind, 0) md id cd) by exact (conj hd hn).
  destruct (on_declared_constructor hdc) as [[_ _] [cs [ecs onc]]].
  apply (sorts_local_ctx_assumptions_prop (on_cargs onc)).
  cbn zeta in ecs.
  match type of ecs with context [ind_cunivs ?o] =>
    pose proof (hs := (ind_sorts o).2); pose proof (hc := onConstructors o);
    revert ecs hs hc; generalize (ind_cunivs o) end.
  intros cunivs ecs hs hc.
  rw hsort in hs. cbn in hs. rw hkelim in hs.
  unfold on_constructors in hc. rw hctors in hc.
  destruct cunivs as [|c0 [|c1 rest]]; cbn in ecs; try discriminate ecs.
  2:{ exfalso. inversion hc as [|? ? ? ? _ hc']. inversion hc'. }
  injection ecs as ->. cbn in hs.
  destruct (forallb Sort.is_sprop cs); [reflexivity|discriminate hs].
Qed.

Lemma irrelevant_branch_fields {ind md id cd p br} :
  declared_inductive Σ ind md id ->
  id.(ind_relevance) = Irrelevant ->
  (forall s, is_allowed_ind_elimination id.(ind_kelim) s) ->
  nth_error id.(ind_ctors) 0 = Some cd ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ind md cd) ->
  assumptions_prop (case_branch_context ind md p (forget_types br.(bcontext)) cd).
Proof using wfΣ.
  intros hd hr helim hn ha.
  rw (case_branch_context_eq ha) /inst_case_branch_context /inst_case_context /subst_context.
  apply assumptions_prop_fold, assumptions_prop_instance.
  eapply assumptions_prop_alpha; [symmetry; exact ha|].
  unfold cstr_branch_context. apply assumptions_prop_expand.
  exact (irrelevant_constructor_fields hd hr helim hn).
Qed.

End Fields.
