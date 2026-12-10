(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia MetaRocq.Utils.utils.
Require MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment.
Require MetaRocq.Common.EnvironmentTyping MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICPositivityDefault.
Require MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.SetModel.Nested.NestedMvpInfer.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniform MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniformCheck2.
Require MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniformCheck2Sound MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpOnInd.

Module NestedMvpNpIndSorts.
(** * Run 135 (A5): the sort condition of a regrouped body

    For a body in [Type], [check_ind_sorts] of [mvp_np_body gs b] (with the
    constructor universes read off the regrouped fields) follows from that
    of [b] and the moved parameters' sorts being smaller than the
    inductive's sort ([np_check_ind_sorts]). *)
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping.
Import MetaRocq.PCUIC.PCUICPositivityDefault MetaRocq.PCUIC.PCUICGuardSpecification.
Import MetaRocq.SetModel.Nested.NestedMvpInfer MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniform MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniformCheck2 MetaRocq.SetModel.Nested.Pipeline.NestedMvpNonUniformCheck2Sound MetaRocq.SetModel.Nested.Pipeline.NestedMvpNpOnInd.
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
Context {orc : mvp_orc} {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {hnpos : MvpNpPos pc} {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn : kername) (md : mutual_inductive_body) (hok : mvp_np_okbw md = true).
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
End NestedMvpNpIndSorts.

(* ---- run 212: host file NestedMvpNpIndSortsB.v ---- *)
(** * Run 135 (A5): a decidable form of the side conditions of [np_on_inductive_t]

    [mvp_np_sideb φ md] checks that the block has no variance, that every
    body has no projections and a sort in [Type], and that every moved
    parameter's sort is propositional or below the body's sort by the
    universe checker [leq0_universe_check φ].  With [φ] the global
    constraints of the source extension it gives [np_on_inductive_b]. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes UniversesDec Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICGuardSpecification.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpNonUniform NestedMvpNonUniformCheck2 NestedMvpNonUniformCheck2Sound NestedMvpNpOnInd.
Import NestedMvpNpIndSortsB.NestedMvpNpIndSorts.
Set Default Goal Selector "!".
Import PCUICEnvironment.

Definition mvp_np_typeb (s : sort) : bool :=
  match Sort.to_family s with Sort.fType => true | _ => false end.

Definition mvp_np_sideb (ϕ : UnivConstraintSet.t) (md : mutual_inductive_body) : bool :=
  match md.(ind_variance) with None => true | Some _ => false end &&
  forallb (fun b =>
    match b.(ind_projs) with [] => true | _ => false end && mvp_np_typeb b.(ind_sort) &&
    forallb (fun s => Sort.is_propositional s || mvp_sort_leqb (leq0_universe_check ϕ) s b.(ind_sort))
      (mvp_np_sorts (mvp_np_gs md))) md.(ind_bodies).

Lemma mvp_np_sort_leqb_sound ϕ s s' :
  mvp_sort_leqb (leq0_universe_check ϕ) s s' -> leq_sort ϕ s s'.
Proof. exact (mvp_up_check_sound ϕ [] s s'). Qed.

Section Side.
Context (ϕ : UnivConstraintSet.t) (md : mutual_inductive_body) (h : mvp_np_sideb ϕ md).

Lemma np_side_var : md.(ind_variance) = None.
Proof. move: h. rw /mvp_np_sideb. destruct (ind_variance md); [discriminate|reflexivity]. Qed.

Lemma np_side_body b : In b md.(ind_bodies) ->
  b.(ind_projs) = [] /\ Sort.to_family b.(ind_sort) = Sort.fType /\
  Forall (fun s => constructor_arg_smaller ϕ s b.(ind_sort)) (mvp_np_sorts (mvp_np_gs md)).
Proof.
  intros hin. move: h. rw /mvp_np_sideb. move=> /andP [_ hb].
  move: (proj1 (forallb_forall _ _) hb b hin) => /andP [/andP [hp ht] hs].
  split; [destruct (ind_projs b); [reflexivity|discriminate]|split].
  - move: ht. rw /mvp_np_typeb. destruct (Sort.to_family (ind_sort b)); [discriminate|discriminate|reflexivity].
  - apply Forall_forall. intros s hs'. move: (proj1 (forallb_forall _ _) hs s hs') => /orP [hprop|hle].
    + left. exact hprop.
    + right. exact (mvp_np_sort_leqb_sound ϕ s _ hle).
Qed.
End Side.

Section OnIndB.
Context {orc : mvp_orc} {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {hnpos : MvpNpPos pc} {gcc : GuardCheckerCorrect}.
Context (Σ0 : global_env) (kn : kername) (md : mutual_inductive_body) (hok : mvp_np_okbw md = true).
Context {hup : mvp_up_sound (global_constraints Σ0)}
  (wfΣ0 : wf Σ0) (hud : on_udecl Σ0.(universes) md.(ind_universes))
  (fkn : fresh_global kn Σ0.(declarations))
  (onI : on_inductive (lift_typing typing) (Σ0, md.(ind_universes)) kn md)
  (hchk : mvp_np_checkb2 Σ0.(declarations) kn md)
  (hwu : mvp_np_wfub (arities_env (Σ0, md.(ind_universes)) kn (mvp_np_md md)) (mvp_np_md md))
  (hside : mvp_np_sideb (global_ext_constraints (Σ0, md.(ind_universes))) md).

Theorem np_on_inductive_b : on_inductive (lift_typing typing) (Σ0, md.(ind_universes)) kn (mvp_np_md md).
Proof.
  apply (np_on_inductive_t Σ0 kn md hok wfΣ0 hud fkn onI (np_side_var _ _ hside) hchk hwu).
  - intros b hb. exact (proj1 (np_side_body _ _ hside b hb)).
  - intros b hb. exact (proj1 (proj2 (np_side_body _ _ hside b hb))).
  - intros b hb. exact (proj2 (proj2 (np_side_body _ _ hside b hb))).
Qed.
End OnIndB.
