(* Distributed under the terms of the MIT license. *)
(** * Run 135 (A5): the sort condition of a regrouped body

    For a body in [Type], [check_ind_sorts] of [mvp_np_body gs b] (with the
    constructor universes read off the regrouped fields) follows from that
    of [b] and the moved parameters' sorts being smaller than the
    inductive's sort ([np_check_ind_sorts]). *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICGuardSpecification.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpNonUniform NestedMvpNonUniformCheck2 NestedMvpNonUniformCheck2Sound NestedMvpNpOnInd.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Lemma mvp_np_sorts_app (Δ Δ' : context) : mvp_np_sorts (Δ ++ Δ') = mvp_np_sorts Δ ++ mvp_np_sorts Δ'.
Proof. induction Δ as [|[na [b|] t s] Δ IH]; cbn; [reflexivity|exact IH|f_equal; exact IH]. Qed.

Lemma sorts_local_ctx_sorts {cf : checker_flags} P (Σ : global_env_ext) Γ Δ us :
  sorts_local_ctx P Σ Γ Δ us -> us = mvp_np_sorts Δ.
Proof.
  induction Δ as [|[na [b|] t s] Δ IH] in us |- *; cbn.
  - destruct us; [reflexivity|intros []].
  - intros [h _]. exact (IH _ h).
  - destruct us as [|u us]; [intros []|]. intros [h1 [_ [e]]]. subst u. f_equal. exact (IH _ h1).
Qed.

Lemma np_forall_app {A} (P : A -> Prop) (l l' : list A) : Forall P l -> Forall P l' -> Forall P (l ++ l').
Proof. intros h h'. induction h; cbn; [exact h'|constructor; assumption]. Qed.

Section Sorts.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}.
Context (Σ : global_env_ext) (kn : kername) (md : mutual_inductive_body) (i : nat) (b : one_inductive_body)
  (X : on_ind_body (lift_typing typing) Σ kn md i b) (gs : context).

Lemma np_cunivs_eq : ind_cunivs X = map (fun c => mvp_np_sorts c.(cstr_args)) b.(ind_ctors).
Proof.
  have h := onConstructors X. clear -h. induction h as [|c cu l cus oc _ IH]; cbn; [reflexivity|].
  f_equal; [|exact IH]. exact (sorts_local_ctx_sorts _ _ _ _ _ (on_cargs oc)).
Qed.

Theorem np_check_ind_sorts (fin : recursivity_kind) :
  Sort.to_family b.(ind_sort) = Sort.fType ->
  Forall (fun s => constructor_arg_smaller Σ s b.(ind_sort)) (mvp_np_sorts gs) ->
  md.(ind_finite) = fin ->
  check_ind_sorts Σ b.(ind_kelim) (map (mvp_np_ctor gs) b.(ind_ctors))
    (map (fun c => mvp_np_sorts (mvp_np_ctor gs c).(cstr_args)) b.(ind_ctors)) fin b.(ind_sort).
Proof.
  intros hf hg <-. have [[h1] [h2]] := ind_sorts X. rw np_cunivs_eq in h1 h2. split.
  - constructor. destruct h1 as [h1|[hk he]]; [left; exact h1|right; split; [exact hk|]].
    destruct (ind_ctors b); [reflexivity|discriminate he].
  - constructor. rw hf in h2 |- *. rw /check_constructors_smaller in h2 |- *.
    clear -h2 hg. induction (ind_ctors b) as [|c l IH]; cbn in h2 |- *; [constructor|].
    inversion h2 as [|x y hc hl]; subst. constructor; [|exact (IH hl)].
    rw mvp_np_sorts_app. exact (np_forall_app _ _ _ hc hg).
Qed.
End Sorts.

(** The regrouped block is well formed when every body lives in [Type] and
    the moved parameters' sorts are smaller than each body's sort. *)
Section OnIndT.
Context {orc : mvp_orc} {cf : checker_flags} {gc : GuardChecker} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
#[local] Existing Instance pcuic_positivity_criterion.
Context (Σ0 : global_env) (kn : kername) (md : mutual_inductive_body) (hok : mvp_np_okb md = true).
Context {hup : mvp_up_sound (global_constraints Σ0)}
  (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) md.(ind_universes))
  (fkn : fresh_global kn Σ0.(declarations))
  (onI : on_inductive (lift_typing typing) (Σ0, md.(ind_universes)) kn md)
  (hvar : md.(ind_variance) = None)
  (hchk : mvp_np_checkb2 Σ0.(declarations) kn md)
  (hwu : mvp_np_wfub (arities_env (Σ0, md.(ind_universes)) kn (mvp_np_md md)) (mvp_np_md md))
  (hprojs : forall b, In b md.(ind_bodies) -> b.(ind_projs) = [])
  (hfam : forall b, In b md.(ind_bodies) -> Sort.to_family b.(ind_sort) = Sort.fType)
  (hgs : forall b, In b md.(ind_bodies) ->
     Forall (fun s => constructor_arg_smaller (global_ext_constraints (Σ0, md.(ind_universes))) s b.(ind_sort)) (mvp_np_sorts (mvp_np_gs md))).

Theorem np_on_inductive_t : on_inductive (lift_typing typing) (Σ0, md.(ind_universes)) kn (mvp_np_md md).
Proof.
  apply (np_on_inductive_chk Σ0 kn md hok wfΣ0 hud fkn onI hvar hchk hwu hprojs).
  intros i b e X. have hin := nth_error_In _ _ e.
  exact (np_check_ind_sorts _ kn md i b X _ _ (hfam b hin) (hgs b hin) eq_refl).
Qed.
End OnIndT.
