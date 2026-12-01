(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICEquality
     PCUICAnnotationSkeleton PCUICNamelessDef.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape.
From Equations.Prop Require Import DepElim.

(** * The recursor-shaped guard is invariant under alpha-equivalence

    The guard runs on the nameless annotation skeleton of a block. Alpha
    equivalence ([upto_names]) only changes binder names, which [nl] erases,
    and annotations, which [annotation_skeleton] erases; so alpha-equivalent
    blocks have the same guard skeleton, and the guard accepts them alike. *)

Set Default Goal Selector "!".

Local Lemma map_All2_eq {A C} (P : A -> Type) (R : A -> A -> Type) (f : A -> C) l l' :
  All P l -> All2 R l l' -> (forall x y, P x -> R x y -> f x = f y) -> map f l = map f l'.
Proof.
  intros a r h; induction r in a |- *; depelim a; cbn; f_equal; eauto.
Qed.

Local Lemma Forall2_eq_eq {A} (l l' : list A) : Forall2 eq l l' -> l = l'.
Proof. induction 1; congruence. Qed.

Local Lemma cmp_universe_instance_eq u u' :
  cmp_universe_instance eq u u' -> u = u'.
Proof. apply Forall2_eq_eq. Qed.

Local Lemma anonymize_eq (na na' : aname) :
  eq_binder_annot na na' -> anonymize na = anonymize na'.
Proof. rw /eq_binder_annot /anonymize /map_binder_annot => e. now rw e. Qed.

Local Lemma nl_erased_context Γ Δ :
  eq_context_upto_names Γ Δ ->
  map (map_decl_anon nl) (erased_context Γ) = map (map_decl_anon nl) (erased_context Δ).
Proof.
  induction 1 as [|d d' Γ Δ e _ IH]; cbn; [done|].
  f_equal; [|done].
  destruct e as [na na' s T e|na na' s b T e];
    rw /map_decl_anon /=; now rw (anonymize_eq _ _ e).
Qed.

Lemma nl_skeleton_upto_names_gen t : forall  napp t',
  eq_term_upto_univ_napp empty_global_env eq eq  napp t t' ->
  nl (annotation_skeleton t) = nl (annotation_skeleton t').
Proof.
  induction t using term_forall_list_ind; intros  napp t' e; depelim e; cbn in *; subst;
    try reflexivity.
  - (* Evar *)
    f_equal. rw !map_map. eapply map_All2_eq; tea. cbn. eauto.
  - f_equal; eauto using anonymize_eq.
  - f_equal; eauto using anonymize_eq.
  - f_equal; eauto using anonymize_eq.
  - f_equal; eauto.
  - (* Const *)
    f_equal. now apply cmp_universe_instance_eq.
  - (* Ind *)
    f_equal.
    + (* at the empty environment the variance is [AllEqual] *) now apply cmp_universe_instance_eq.
    + rw !map_map. eapply map_All2_eq; tea. cbn. eauto.
  - (* Construct *)
    f_equal.
    + (* at the empty environment the variance is [AllEqual] *) now apply cmp_universe_instance_eq.
    + rw !map_map. eapply map_All2_eq; tea. cbn. eauto.
  - (* Case *)
    destruct X as [Xpars [Xidx [Xctx Xret]]].
    destruct e as [hpars [hidx [[hsort] [[hinst] [hctx hret]]]]].
    rw /nl_predicate /=. f_equal.
    + f_equal.
      * rw !map_map. eapply map_All2_eq; tea. cbn. eauto.
      * rw !map_map. eapply map_All2_eq; tea. cbn. eauto.
      * now apply cmp_universe_instance_eq.
      * now apply nl_erased_context.
      * eauto.
    + eauto.
    + rw !map_map. eapply map_All2_eq; tea.
      intros x y [hcx hbx] [hcxy hbxy]. rw /nl_branch /=.
      f_equal; eauto using nl_erased_context.
  - (* Proj *)
    f_equal; eauto.
  - (* Fix *)
    f_equal. rw !map_map. eapply map_All2_eq; tea.
    intros x y [hty hbo] (hty' & hbo' & [hr] & [hn] & [hs]).
    rw /map_def_anon /map_def_su /=. f_equal; eauto using anonymize_eq.
  - (* CoFix *)
    f_equal. rw !map_map. eapply map_All2_eq; tea.
    intros x y [hty hbo] (hty' & hbo' & [hr] & [hn] & [hs]).
    rw /map_def_anon /map_def_su /=. f_equal; eauto using anonymize_eq.
  - (* Prim *)
    depelim o; cbn in *; try reflexivity.
    destruct X as [Xty [Xdef Xval]].
    rw /mapu_array_model /=. do 2 f_equal. rw /id !map_map.
    destruct a as [u ty def val], a' as [u' ty' def' val']; cbn in *; subst.
    rw (Xty _ _ e1) (Xdef _ _ e0)
      (map_All2_eq _ _ (fun x => nl (annotation_skeleton x)) val val' Xval a0) //.
    cbn. eauto.
  - (* Up: the skeleton erases the lift *)
    eauto.
  - (* arity lift: the skeleton erases it too *)
    eauto.
  - (* string literal *)
    f_equal; eauto.
Qed.

Lemma nl_skeleton_upto_names t t' :
  upto_names t t' -> nl (annotation_skeleton t) = nl (annotation_skeleton t').
Proof. apply nl_skeleton_upto_names_gen. Qed.

Theorem guard_skeleton_upto_names mfix mfix' idx :
  upto_names (tFix mfix idx) (tFix mfix' idx) ->
  map FixShape.guard_skeleton_def mfix = map FixShape.guard_skeleton_def mfix'.
Proof.
  rw /upto_names => e. depelim e.
  rw /eq_mfixpoint in e.
  induction e as [|d d' mfix mfix' [hty [hbo [[hr] [[hn] [hs]]]]] _ IH]; cbn; [done|].
  f_equal; [|done].
  rw /FixShape.guard_skeleton_def /skeleton_def /map_def_anon /map_def_su /=.
  f_equal; eauto using nl_skeleton_upto_names_gen, anonymize_eq.
Qed.

Corollary skeleton_accepted_upto_names Σ mfix mfix' idx :
  upto_names (tFix mfix idx) (tFix mfix' idx) ->
  FixShape.skeleton_accepted Σ mfix = FixShape.skeleton_accepted Σ mfix'.
Proof.
  move=> e. rw /FixShape.skeleton_accepted (guard_skeleton_upto_names _ _ _ e) //.
Qed.
