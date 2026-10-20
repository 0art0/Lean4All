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
  pose proof (hs := (ind_sorts (on_declared_inductive hd).2).2).
  rw hsort in hs. cbn in hs. rw hkelim in hs.
  destruct id.(ind_ctors) as [|x [|y l]]; cbn in hn, hs; try discriminate hn; try contradiction.
  now injection hn as <-.
Qed.

Lemma irrelevant_constructor_indices_cover {ind md id cd} :
  declared_inductive Σ ind md id -> id.(ind_relevance) = Irrelevant ->
  (forall s, is_allowed_ind_elimination id.(ind_kelim) s) ->
  nth_error id.(ind_ctors) 0 = Some cd -> constructor_indices_cover cd.
Proof using wfΣ.
  intros hd hr helim hn.
  pose proof (hsort := irrelevant_ind_sort hd hr).
  pose proof (hctors := irrelevant_ind_singleton hd hr helim hn).
  pose proof (hs := (ind_sorts (on_declared_inductive hd).2).2).
  rw hsort in hs. cbn in hs.
  assert (hkelim : id.(ind_kelim) = Some IntoAny).
  { pose proof (h := helim Sort.type0). destruct id.(ind_kelim) as [[| |]|]; try discriminate h; reflexivity. }
  now rw hkelim hctors in hs.
Qed.

Lemma sorted_proof_fields {Σ' Γ Δ us} :
  sorts_local_ctx (lift_typing typing) Σ' Γ Δ us ->
  forallb (fun d => match d.(decl_body) with
    | Some _ => true
    | None => match d.(decl_name).(binder_relevance) with
      | Irrelevant => true | Relevant => false end
    end) Δ = true -> assumptions_prop Δ.
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in us |- *; intros sorted proofs; [constructor| |].
  - destruct sorted as [tail typed]. constructor; [discriminate|now apply (ih _ tail)].
  - destruct us as [|u us]; [contradiction|].
    destruct sorted as [tail [typed equal]]. move/andP: proofs => [proofs rest].
    constructor; [|exact (ih _ tail rest)]. intros _. cbn in equal. subst sd.
    destruct typed as [_ [v [_ [same relevance]]]]. cbn in same. subst v.
    destruct na as [name [|]]; try discriminate proofs.
    destruct u; [reflexivity|discriminate relevance|discriminate relevance].
Qed.

Lemma irrelevant_constructor_fields {ind md id cd} :
  declared_inductive Σ ind md id ->
  id.(ind_relevance) = Irrelevant ->
  (forall s, is_allowed_ind_elimination id.(ind_kelim) s) ->
  nth_error id.(ind_ctors) 0 = Some cd ->
  constructor_fields_are_proofs cd = true -> assumptions_prop cd.(cstr_args).
Proof using wfΣ.
  intros hd hr helim hn fields.
  assert (hdc : declared_constructor Σ (ind, 0) md id cd) by exact (conj hd hn).
  destruct (on_declared_constructor hdc) as [[_ _] [cs [ecs onc]]].
  exact (sorted_proof_fields (on_cargs onc) fields).
Qed.

Lemma irrelevant_branch_fields {ind md id cd p br} :
  declared_inductive Σ ind md id ->
  id.(ind_relevance) = Irrelevant ->
  (forall s, is_allowed_ind_elimination id.(ind_kelim) s) ->
  nth_error id.(ind_ctors) 0 = Some cd ->
  constructor_fields_are_proofs cd = true ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ind md cd) ->
  assumptions_prop (case_branch_context ind md p (forget_types br.(bcontext)) cd).
Proof using wfΣ.
  intros hd hr helim hn fields ha.
  rw (case_branch_context_eq ha) /inst_case_branch_context /inst_case_context /subst_context.
  apply assumptions_prop_fold, assumptions_prop_instance.
  eapply assumptions_prop_alpha; [symmetry; exact ha|].
  unfold cstr_branch_context. apply assumptions_prop_expand.
  exact (irrelevant_constructor_fields hd hr helim hn fields).
Qed.

Lemma irrelevant_constructor_fields_no_indices {ind md id cd} :
  declared_inductive Σ ind md id -> id.(ind_relevance) = Irrelevant ->
  (forall s, is_allowed_ind_elimination id.(ind_kelim) s) ->
  nth_error id.(ind_ctors) 0 = Some cd -> id.(ind_indices) = [] ->
  assumptions_prop cd.(cstr_args).
Proof using wfΣ.
  intros hd hr helim hn noindices.
  pose proof (covered := irrelevant_constructor_indices_cover hd hr helim hn).
  assert (hdc : declared_constructor Σ (ind, 0) md id cd) by exact (conj hd hn).
  destruct (on_declared_constructor hdc) as [[_ _] [cs [ecs onc]]].
  pose proof (size := ctx_inst_length onc.(on_cindices)).
  rw context_assumptions_rev context_assumptions_lift_context noindices in size.
  assert (empty : cd.(cstr_indices) = []) by (destruct cd.(cstr_indices); [reflexivity|cbn in size; lia]).
  apply (sorted_proof_fields onc.(on_cargs)).
  apply forallb_forall. intros d present.
  destruct d.(decl_body) eqn:body; [reflexivity|].
  destruct d.(decl_name).(binder_relevance) eqn:relevance; [|reflexivity].
  destruct (In_nth_error _ _ present) as [k selected].
  pose proof (impossible := covered k d selected body relevance).
  now rw empty in impossible.
Qed.

Lemma assumptions_prop_sorts {Σ' Γ Δ us} :
  sorts_local_ctx (lift_typing typing) Σ' Γ Δ us -> assumptions_prop Δ ->
  forallb Sort.is_sprop us = true.
Proof.
  induction Δ as [|[na [b|] A sd] Δ ih] in us |- *; intros sorted proofs.
  - destruct us; [reflexivity|contradiction].
  - exact (ih _ sorted.1 (Forall_inv_tail proofs)).
  - destruct us as [|u us]; [contradiction|].
    destruct sorted as [tail [typed equal]].
    pose proof (field := Forall_inv proofs eq_refl). cbn in field, equal. subst sd u.
    cbn. exact (ih _ tail (Forall_inv_tail proofs)).
Qed.

End Fields.
