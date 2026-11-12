(* Distributed under the terms of the MIT license. *)
(** * Moving the arguments of an inductive node to another instance

    A telescope is MOVABLE ([movable_tel], TO_REVIEW note 126) when it has no
    let entry and each of its entries is a sort, an earlier variable, or a
    type with neither variables nor universe variables.  Arguments walking
    such a telescope at the instance [u] are raised to arguments walking it
    at an instance [uJ] above [u] ([raise_args]): the argument of a sort
    entry gains a lift, every other argument is kept and retyped by
    [type_Raise]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICContextSubst PCUICUnivSubst PCUICClosed
  PCUICCtxInst PCUICConversionBoundary.
From MetaRocq.PCUIC Require Import Conversion.PCUICIndCommutation.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Lia.

(** The argument of a sort entry gains a lift; the other arguments are kept. *)
Definition raise_arg (u uJ : Instance.t) (ty a : term) : term :=
  match ty with
  | tSort l => tUp (subst_instance_sort u l) (subst_instance_sort uJ l) a
  | _ => a
  end.

Fixpoint raise_args (u uJ : Instance.t) (tel : context) (args : list term) : list term :=
  match tel, args with
  | d :: tel, a :: args => raise_arg u uJ d.(decl_type) a :: raise_args u uJ tel args
  | _, _ => []
  end.

Lemma entry_movable_inv k ty :
  entry_movable k ty = true ->
  (∑ l, ty = tSort l) +
  (∑ j, (ty = tRel j) × (j < k)) +
  ((closedn 0 ty × closedu 0 ty) × (forall u uJ a, raise_arg u uJ ty a = a)).
Proof.
  destruct ty; cbn [entry_movable]; intro h.
  all: try (right; apply andb_true_iff in h as [h1 h2];
    split; [split; assumption|reflexivity]).
  - left. right. eexists. split; [reflexivity|]. now apply Nat.ltb_lt.
  - left. left. eexists. reflexivity.
Qed.

Section Movable.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
        {cf : checker_flags} {gc : GuardChecker}
        {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
        {Σ : global_env_ext}.
Context (u uJ : Instance.t).
Context (hleq : forall l : sort,
  leq_sort (global_ext_constraints Σ) (subst_instance_sort u l) (subst_instance_sort uJ l)).

(** How an element of the substitution built so far is raised. *)
Inductive raise_rel (Γ : context) : term -> term -> Type :=
| raise_same x : raise_rel Γ x x
| raise_up a b x :
    Σ ;;; Γ |- x : tSort a -> wf_sort Σ b ->
    leq_sort (global_ext_constraints Σ) a b ->
    raise_rel Γ x (tUp a b x).

Lemma raise_rel_retype Γ x y i :
  raise_rel Γ x y -> Σ ;;; Γ |- i : x -> Σ ;;; Γ |- i : y.
Proof.
  intros [] hi; [exact hi|].
  eapply type_Raise; eassumption.
Qed.

Lemma raise_args_up_shape tel args :
  #|args| = #|tel| -> All2 up_shape args (raise_args u uJ tel args).
Proof.
  revert args. induction tel as [|d tel ih]; intros [|a args] hlen; cbn in hlen |- *;
    try discriminate; constructor.
  - unfold raise_arg. destruct (decl_type d); constructor.
  - apply ih. lia.
Qed.

Lemma movable_ctx_inst Γ (tel : context) :
  forall k s sJ args,
    movable_tel k tel = true -> #|s| = k ->
    All (fun d => forall l, decl_type d = tSort l -> wf_sort Σ (subst_instance_sort uJ l)) tel ->
    All2 (raise_rel Γ) s sJ ->
    ctx_inst (typing Σ) Γ args (subst_telescope s 0 (subst_instance u tel)) ->
    ctx_inst (typing Σ) Γ (raise_args u uJ tel args)
      (subst_telescope sJ 0 (subst_instance uJ tel)).
Proof.
  induction tel as [|d tel0 ih]; intros k s sJ args hm hk hwf hs hc.
  - cbn in hc |- *. depelim hc. constructor.
  - subst k. cbn [movable_tel] in hm. apply andb_true_iff in hm as [hd hm].
    destruct d as [na [b|] ty sd]; cbn in hd; [discriminate|].
    depelim hwf. cbn in w.
    rewrite subst_instance_cons subst_telescope_cons in hc.
    rewrite subst_instance_cons subst_telescope_cons.
    destruct (entry_movable_inv _ _ hd) as [[[l ->]|[j [-> hj]]]|[[hcl hcu] hra]].
    + (* a sort *)
      cbn in hc |- *. depelim hc.
      rewrite -(subst_app_telescope [i] s 0) in hc.
      specialize (w l eq_refl).
      assert (hs' : All2 (raise_rel Γ) (i :: s)
                (tUp (subst_instance_sort u l) (subst_instance_sort uJ l) i :: sJ)).
      { constructor; [|exact hs]. constructor; [eassumption|exact w|apply hleq]. }
      pose proof (ih (S #|s|) (i :: s) _ _ hm eq_refl hwf hs' hc) as hJ.
      constructor.
      * eapply type_Up; [eassumption|exact w|apply hleq].
      * now rewrite -(subst_app_telescope [_] sJ 0).
    + (* an earlier variable *)
      destruct (nth_error s j) as [x|] eqn:hx;
        [|apply nth_error_None in hx; lia].
      destruct (All2_nth_error_Some _ _ hs hx) as [y [hy hxy]].
      cbn in hc |- *. depelim hc.
      match goal with h : _ ;;; _ |- i : _ |- _ =>
        change (Σ ;;; Γ |- i : subst0 s (tRel j)) in h; cbn in h;
        rewrite Nat.sub_0_r hx lift0_id in h; rename h into hi end.
      rewrite -(subst_app_telescope [i] s 0) in hc.
      assert (hs' : All2 (raise_rel Γ) (i :: s) (i :: sJ)).
      { constructor; [constructor|exact hs]. }
      pose proof (ih (S #|s|) (i :: s) _ _ hm eq_refl hwf hs' hc) as hJ.
      constructor.
      * change (Σ ;;; Γ |- i : subst0 sJ (tRel j)). cbn.
        rewrite Nat.sub_0_r hy lift0_id. exact (raise_rel_retype _ _ _ _ hxy hi).
      * now rewrite -(subst_app_telescope [_] sJ 0).
    + (* a type with no variable and no universe variable *)
      cbn in hc |- *. depelim hc.
      match goal with h : _ ;;; _ |- i : _ |- _ =>
        change (Σ ;;; Γ |- i : subst0 s (subst_instance u ty)) in h;
        rewrite (closedu_subst_instance u ty) in h; [assumption|];
        rewrite (subst_closedn s 0 ty) in h; [assumption|]; rename h into hi end.
      rewrite -(subst_app_telescope [i] s 0) in hc.
      assert (hs' : All2 (raise_rel Γ) (i :: s) (i :: sJ)).
      { constructor; [constructor|exact hs]. }
      pose proof (ih (S #|s|) (i :: s) _ _ hm eq_refl hwf hs' hc) as hJ.
      rewrite hra.
      constructor.
      * change (Σ ;;; Γ |- i : subst0 sJ (subst_instance uJ ty)).
        rewrite (closedu_subst_instance uJ ty); [assumption|].
        rewrite (subst_closedn sJ 0 ty); [assumption|]. exact hi.
      * now rewrite -(subst_app_telescope [_] sJ 0).
Qed.

End Movable.

Section MovableInd.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
        {cf : checker_flags} {gc : GuardChecker}
        {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
        {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma sort_typing_wf_sort Γ s X : Σ ;;; Γ |- tSort s : X -> wf_sort Σ s.
Proof.
  intro h. remember (tSort s) as t eqn:e.
  induction h; try discriminate; try exact (IHh1 e); try solve [eauto].
  injection e; intros; subst. assumption.
Qed.

Lemma wf_local_sort_entries Γ (Δ : context) :
  wf_local Σ (Γ ,,, Δ) ->
  All (fun d => forall l, decl_type d = tSort l -> wf_sort Σ l) Δ.
Proof.
  induction Δ as [|d Δ ih]; intro h; constructor.
  - intros l e. apply All_local_env_tip in h as [_ h].
    destruct h as [_ [s [h _]]]. cbn in h. rewrite e in h.
    exact (sort_typing_wf_sort _ _ _ h).
  - apply ih. now apply All_local_env_tip in h as [h _].
Qed.

(** The arguments of a node of a block with a movable telescope, raised to
    the join of two instances. *)
Lemma raise_args_ind Γ i u u' args mdecl idecl :
  let tel := List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices)) in
  let uJ := join_instance u u' in
  wf_local Σ Γ ->
  declared_inductive Σ i mdecl idecl ->
  ind_movable mdecl idecl = true ->
  #|u| = #|u'| ->
  consistent_instance_ext Σ mdecl.(ind_universes) uJ ->
  ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->
  ctx_inst (typing Σ) Γ (raise_args u uJ tel args) (List.rev (ind_telescope mdecl idecl uJ)).
Proof.
  intros tel uJ wfΓ hd hm hlen huJ ha.
  pose proof (conv_boundary_ind_telescope wfΓ hd huJ).1 as hwf.
  apply wf_local_sort_entries in hwf.
  unfold ind_telescope in *.
  rewrite rev_subst_instance in ha. rewrite rev_subst_instance.
  rewrite -(subst_telescope_empty 0 (subst_instance u _)) in ha.
  rewrite -(subst_telescope_empty 0 (subst_instance uJ _)).
  eapply (movable_ctx_inst u uJ (fun l => leq_sort_join_l _ l u u' hlen) Γ tel 0 [] []);
    [exact hm|reflexivity| |constructor|exact ha].
  apply All_rev. apply All_map_inv in hwf.
  eapply All_impl; [exact hwf|]. intros d hd' l e. apply hd'. cbn. now rewrite e.
Qed.

End MovableInd.

