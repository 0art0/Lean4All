(* Distributed under the terms of the MIT license. *)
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
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpNonUniform NestedMvpNonUniformCheck2 NestedMvpNonUniformCheck2Sound NestedMvpNpOnInd NestedMvpNpIndSorts.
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
Proof. move: h. rewrite /mvp_np_sideb. destruct (ind_variance md); [discriminate|reflexivity]. Qed.

Lemma np_side_body b : In b md.(ind_bodies) ->
  b.(ind_projs) = [] /\ Sort.to_family b.(ind_sort) = Sort.fType /\
  Forall (fun s => constructor_arg_smaller ϕ s b.(ind_sort)) (mvp_np_sorts (mvp_np_gs md)).
Proof.
  intros hin. move: h. rewrite /mvp_np_sideb. move=> /andP [_ hb].
  move: (proj1 (forallb_forall _ _) hb b hin) => /andP [/andP [hp ht] hs].
  split; [destruct (ind_projs b); [reflexivity|discriminate]|split].
  - move: ht. rewrite /mvp_np_typeb. destruct (Sort.to_family (ind_sort b)); [discriminate|discriminate|reflexivity].
  - apply Forall_forall. intros s hs'. move: (proj1 (forallb_forall _ _) hs s hs') => /orP [hprop|hle].
    + left. exact hprop.
    + right. exact (mvp_np_sort_leqb_sound ϕ s _ hle).
Qed.
End Side.

Section OnIndB.
Context {orc : mvp_orc} {cf : checker_flags} {gc : GuardChecker} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
#[local] Existing Instance pcuic_positivity_criterion.
Context (Σ0 : global_env) (kn : kername) (md : mutual_inductive_body) (hok : mvp_np_okb md = true).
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
