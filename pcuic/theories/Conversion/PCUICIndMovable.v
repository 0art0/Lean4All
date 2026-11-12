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
  PCUICCtxInst PCUICConversionBoundary PCUICAnnotatedTypingBoundary
  PCUICAlphaAdmissible PCUICAnnotatedCumulTyping PCUICWfUniverses.
From MetaRocq.PCUIC Require Import PCUICEquality Typing.PCUICClosedTyp Conversion.PCUICUnivSubstitutionConv Conversion.PCUICIndCommutation.
From MetaRocq.PCUIC Require Typing.PCUICWeakeningEnvTyp.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Lia.

(** The argument of a sort entry gains a lift, the argument of an arity
    entry an arity lift whose stored arity has the raised domain and the
    conclusion of the source instance; the other arguments are kept.  [sJ]
    lists the arguments already raised, the most recent first. *)
Definition raise_arg (u uJ : Instance.t) (sJ : list term) (ty a : term) : term :=
  match ty with
  | tSort l => tUp (subst_instance_sort u l) (subst_instance_sort uJ l) a
  | tProd na sA sB (tRel j) (tSort l) =>
    tUpA (tProd na (subst_instance_sort uJ sA) (subst_instance_sort u sB)
            (nth j sJ (tRel 0)) (tSort (subst_instance_sort u l)))
      (subst_instance_sort uJ l) a
  | _ => a
  end.

Fixpoint raise_args_from (u uJ : Instance.t) (sJ : list term) (tel : context)
    (args : list term) : list term :=
  match tel, args with
  | d :: tel, a :: args =>
    let a' := raise_arg u uJ sJ d.(decl_type) a in
    a' :: raise_args_from u uJ (a' :: sJ) tel args
  | _, _ => []
  end.

Definition raise_args (u uJ : Instance.t) (tel : context) (args : list term) : list term :=
  raise_args_from u uJ [] tel args.

Lemma entry_movable_inv pre ty :
  entry_movable pre ty = true ->
  (∑ l, ty = tSort l) +
  (∑ j lA, (ty = tRel j) × (nth_error pre j = Some (tSort lA))) +
  (∑ na lA l j, (ty = tProd na lA (Sort.super l) (tRel j) (tSort l)) ×
     (nth_error pre j = Some (tSort lA))) +
  ((closedn 0 ty × closedu 0 ty) × (forall u uJ sJ a, raise_arg u uJ sJ ty a = a) ×
   (forall l, ty <> tSort l)).
Proof.
  destruct ty; cbn [entry_movable]; intro h.
  all: try (right; apply andb_true_iff in h as [h1 h2];
    split; [split; assumption|split; [reflexivity|discriminate]]).
  - left. left. right. destruct (nth_error pre n) as [[]|] eqn:e; try discriminate.
    do 2 eexists. split; [reflexivity|exact e].
  - left. left. left. eexists. reflexivity.
  - destruct ty1; try (right; apply andb_true_iff in h as [h1 h2];
      split; [split; assumption|split; [reflexivity|discriminate]]).
    destruct ty2; try (right; apply andb_true_iff in h as [h1 h2];
      split; [split; assumption|split; [reflexivity|discriminate]]).
    left. right. destruct (nth_error pre n) as [[]|] eqn:e; try discriminate.
    apply andb_true_iff in h as [h1 h2].
    apply eqb_eq in h1. apply eqb_eq in h2. subst.
    do 4 eexists. split; [reflexivity|exact e].
Qed.

Lemma is_propositional_super s : Sort.is_propositional (Sort.super s) = false.
Proof. destruct s; reflexivity. Qed.

Lemma subst_instance_sort_super u s :
  subst_instance_sort u (Sort.super s) = Sort.super (subst_instance_sort u s).
Proof. apply subst_instance_univ_super. Qed.

Lemma subst0_rel_nth (s : list term) j x :
  nth_error s j = Some x -> subst0 s (tRel j) = x.
Proof. intro h. cbn. now rewrite Nat.sub_0_r h lift0_id. Qed.

Lemma sort_typing_wf_sort {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
    {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} Γ s X :
  Σ ;;; Γ |- tSort s : X -> wf_sort Σ s.
Proof.
  intro h. remember (tSort s) as t eqn:e.
  induction h; try discriminate; try exact (IHh1 e); try solve [eauto].
  injection e; intros; subst. assumption.
Qed.

(** Raising a family of types [g : forall x : X, Type k] along its domain and
    its conclusion: the same term lives over the lifted domain by [type_Raise]
    and [conv_up_dom], and the arity lift moves its conclusion. *)
Lemma arity_raise_typing {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
    {cf : checker_flags} {gc : GuardChecker}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} {wfΣ : wf Σ} Γ na a J k K X g :
  wf_local Σ Γ ->
  wf_sort Σ J -> leq_sort (global_ext_constraints Σ) a J ->
  wf_sort Σ K -> leq_sort (global_ext_constraints Σ) k K ->
  Σ ;;; Γ |- g : tProd na a (Sort.super k) X (tSort k) ->
  (lift_typing typing Σ Γ (j_vass_s na X a) ×
   lift_typing typing Σ Γ (j_vass_s na (tUp a J X) J) ×
   wf_sort Σ k ×
   (Σ ;;; Γ |- g : tProd na J (Sort.super k) (tUp a J X) (tSort k)) ×
   (Σ ;;; Γ |- tUpA (tProd na J (Sort.super k) (tUp a J X) (tSort k)) K g
      : tProd na J (Sort.super K) (tUp a J X) (tSort K)))%type.
Proof.
  intros wfΓ wJ lJ wK lK hi.
  destruct (annotated_typing_boundary hi) as [sP hP].
  destruct (inversion_tProd hP) as [hjA hB].
  pose proof (lift_typing_vass_up hjA wJ lJ) as hjA'.
  assert (wfΓ' : wf_local Σ (Γ ,, vass na J (tUp a J X))).
  { apply All_local_env_snoc; [exact wfΓ|exact hjA']. }
  assert (wk : wf_sort Σ k) by exact (sort_typing_wf_sort _ _ _ hB).
  pose proof (type_Sort Σ _ k wfΓ' wk) as hB'.
  pose proof (type_Prod Σ Γ na _ _ _ _ hjA' hB') as hT1.
  pose proof (typing_wf_sort wfΣ hT1) as wprod.
  pose proof (conv_up_dom typing Σ Γ na X (tSort k) a J (Sort.super k)
    hjA hB hB' wJ wprod lJ) as cb.
  pose proof (type_Raise _ _ _ _ _ _ hi (type_Prod Σ Γ na _ _ _ _ hjA hB) wprod
    (sort_of_product_mono_dom _ _ _ _ lJ)) as hi1.
  pose proof (type_Conv _ _ _ _ _ _ hi1 hT1 (conv_Sym _ _ _ _ _ _ cb)) as hi2.
  refine (hjA, (hjA', (wk, (hi2, _)))).
  refine (type_UpA Σ Γ na J (Sort.super k) (tUp a J X) (tSort k) k K _ _ g
    hi2 hT1 eq_refl _ wK lK _).
  - cbn. now rewrite is_propositional_super.
  - cbn. exact (type_Prod Σ Γ na _ _ _ _ hjA' (type_Sort Σ _ K wfΓ' wK)).
Qed.

Section Movable.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}
        {cf : checker_flags} {gc : GuardChecker}
        {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
        {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (u uJ : Instance.t).
Context (hleq : forall l : sort,
  leq_sort (global_ext_constraints Σ) (subst_instance_sort u l) (subst_instance_sort uJ l)).

(** The arguments walked so far ([s]), raised ([sJ]), along the declared
    types of their entries ([pre]): the argument of a sort entry is a type at
    the source instance and its raised form is its lift. *)
Inductive raise_inv (Γ : context) : list term -> list term -> list term -> Type :=
| raise_inv_nil : raise_inv Γ [] [] []
| raise_inv_cons ty x y pre s sJ :
    raise_inv Γ pre s sJ ->
    (forall l, ty = tSort l ->
       (Σ ;;; Γ |- x : tSort (subst_instance_sort u l)) ×
       wf_sort Σ (subst_instance_sort uJ l) ×
       (y = tUp (subst_instance_sort u l) (subst_instance_sort uJ l) x)) ->
    raise_inv Γ (ty :: pre) (x :: s) (y :: sJ).

Lemma raise_inv_nth Γ pre s sJ j lA :
  raise_inv Γ pre s sJ -> nth_error pre j = Some (tSort lA) ->
  ∑ x, (nth_error s j = Some x) ×
       (nth_error sJ j = Some (tUp (subst_instance_sort u lA) (subst_instance_sort uJ lA) x)) ×
       (Σ ;;; Γ |- x : tSort (subst_instance_sort u lA)) ×
       wf_sort Σ (subst_instance_sort uJ lA).
Proof.
  intro h. induction h as [|ty x y pre s sJ h ih p] in j |- *; destruct j; cbn; try discriminate.
  - intro e. injection e as ->. destruct (p _ eq_refl) as [tx [w ->]].
    exists x. repeat split; assumption.
  - apply ih.
Qed.

Lemma raise_args_from_up_shape sJ tel args :
  #|args| = #|tel| -> All2 up_shape args (raise_args_from u uJ sJ tel args).
Proof.
  revert sJ args. induction tel as [|d tel ih]; intros sJ [|a args] hlen; cbn in hlen |- *;
    try discriminate; constructor.
  - unfold raise_arg. destruct (decl_type d); try constructor.
    destruct t1; try constructor. destruct t2; constructor.
  - apply ih. lia.
Qed.

Lemma raise_args_up_shape tel args :
  #|args| = #|tel| -> All2 up_shape args (raise_args u uJ tel args).
Proof. apply raise_args_from_up_shape. Qed.

Lemma movable_ctx_inst Γ (tel : context) :
  forall pre s sJ args,
    movable_tel pre tel = true ->
    wf_local Σ Γ ->
    All (fun d => forall l, arity_concl (decl_type d) = Some l ->
           wf_sort Σ (subst_instance_sort uJ l)) tel ->
    raise_inv Γ pre s sJ ->
    ctx_inst (typing Σ) Γ args (subst_telescope s 0 (subst_instance u tel)) ->
    ctx_inst (typing Σ) Γ (raise_args_from u uJ sJ tel args)
      (subst_telescope sJ 0 (subst_instance uJ tel)).
Proof.
  induction tel as [|d tel0 ih]; intros pre s sJ args hm wfΓ hwf hs hc.
  - cbn in hc |- *. depelim hc. constructor.
  - cbn [movable_tel] in hm. apply andb_true_iff in hm as [hd hm].
    destruct d as [na [b|] ty sd]; cbn in hd, hm; [discriminate|].
    apply andb_true_iff in hd as [hd hso].
    depelim hwf. cbn in w.
    rewrite subst_instance_cons subst_telescope_cons in hc.
    rewrite subst_instance_cons subst_telescope_cons.
    destruct (entry_movable_inv _ _ hd)
      as [[[[l ->]|[j [lA [-> hj]]]]|[na' [lA [l [j [-> hj]]]]]]|[[hcl hcu] [hra hns]]].
    + (* a sort *)
      cbn in hc |- *. depelim hc.
      rewrite -(subst_app_telescope [i] s 0) in hc.
      specialize (w l eq_refl).
      assert (hs' : raise_inv Γ (tSort l :: pre) (i :: s)
                (tUp (subst_instance_sort u l) (subst_instance_sort uJ l) i :: sJ)).
      { constructor; [exact hs|]. intros l0 e. injection e as <-.
        split; [eassumption|split; [exact w|reflexivity]]. }
      pose proof (ih _ (i :: s) _ _ hm wfΓ hwf hs' hc) as hJ.
      constructor.
      * eapply type_Up; [eassumption|exact w|apply hleq].
      * now rewrite -(subst_app_telescope [_] sJ 0).
    + (* an earlier variable *)
      destruct (raise_inv_nth _ _ _ _ _ _ hs hj) as [x [hx [hy [tx wA]]]].
      cbn in hc |- *. depelim hc.
      match goal with h : _ ;;; _ |- i : _ |- _ =>
        change (Σ ;;; Γ |- i : subst0 s (tRel j)) in h;
        rewrite (subst0_rel_nth _ _ _ hx) in h; rename h into hi end.
      rewrite -(subst_app_telescope [i] s 0) in hc.
      assert (hs' : raise_inv Γ (tRel j :: pre) (i :: s) (i :: sJ)).
      { constructor; [exact hs|]. intros l0 e. discriminate e. }
      pose proof (ih _ (i :: s) _ _ hm wfΓ hwf hs' hc) as hJ.
      constructor.
      * change (Σ ;;; Γ |- i : subst0 sJ (tRel j)).
        rewrite (subst0_rel_nth _ _ _ hy).
        exact (type_Raise _ _ _ _ _ _ hi tx wA (hleq lA)).
      * now rewrite -(subst_app_telescope [_] sJ 0).
    + (* an arity over an earlier sort entry *)
      destruct (raise_inv_nth _ _ _ _ _ _ hs hj) as [x [hx [hy [tx wA]]]].
      specialize (w l eq_refl).
      cbn in hc |- *. depelim hc.
      match goal with h : _ ;;; _ |- i : _ |- _ =>
        change (Σ ;;; Γ |- i : tProd na' (subst_instance_sort u lA)
                  (subst_instance_sort u (Sort.super l)) (subst0 s (tRel j))
                  (tSort (subst_instance_sort u l))) in h;
        rewrite (subst0_rel_nth _ _ _ hx) subst_instance_sort_super in h;
        rename h into hi end.
      rewrite -(subst_app_telescope [i] s 0) in hc.
      set (a1 := subst_instance_sort u lA) in *.
      set (a1' := subst_instance_sort uJ lA) in *.
      set (lu := subst_instance_sort u l) in *.
      set (lJ := subst_instance_sort uJ l) in *.
      set (y := tUpA (tProd na' a1' (Sort.super lu) (tUp a1 a1' x) (tSort lu)) lJ i).
      assert (hs' : raise_inv Γ (tProd na' lA (Sort.super l) (tRel j) (tSort l) :: pre)
                (i :: s) (y :: sJ)).
      { constructor; [exact hs|]. intros l0 e. discriminate e. }
      pose proof (ih _ (i :: s) _ _ hm wfΓ hwf hs' hc) as hJ.
      destruct (annotated_typing_boundary hi) as [sP hP].
      destruct (inversion_tProd hP) as [hjA hB].
      pose proof (lift_typing_vass_up hjA wA (hleq lA)) as hjA'.
      assert (wfΓ' : wf_local Σ (Γ ,, vass na' a1' (tUp a1 a1' x))).
      { apply All_local_env_snoc; [exact wfΓ|exact hjA']. }
      assert (wlu : wf_sort Σ lu) by exact (sort_typing_wf_sort _ _ _ hB).
      pose proof (type_Sort Σ _ lu wfΓ' wlu) as hB'.
      pose proof (type_Prod Σ Γ na' _ _ _ _ hjA' hB') as hT1.
      pose proof (typing_wf_sort wfΣ hT1) as wprod.
      pose proof (conv_up_dom typing Σ Γ na' x (tSort lu) a1 a1' (Sort.super lu)
        hjA hB hB' wA wprod (hleq lA)) as cb.
      pose proof (type_Raise _ _ _ _ _ _ hi (type_Prod Σ Γ na' _ _ _ _ hjA hB) wprod
        (sort_of_product_mono_dom _ _ _ _ (hleq lA))) as hi1.
      pose proof (type_Conv _ _ _ _ _ _ hi1 hT1 (conv_Sym _ _ _ _ _ _ cb)) as hi2.
      assert (hy' : Σ ;;; Γ |- y : tProd na' a1' (Sort.super lJ) (tUp a1 a1' x) (tSort lJ)).
      { refine (type_UpA Σ Γ na' a1' (Sort.super lu) (tUp a1 a1' x) (tSort lu) lu lJ _ _ i
          hi2 hT1 eq_refl _ w (hleq l) _).
        - cbn. now rewrite is_propositional_super.
        - cbn. exact (type_Prod Σ Γ na' _ _ _ _ hjA' (type_Sort Σ _ lJ wfΓ' w)). }
      assert (ey : raise_arg u uJ sJ (tProd na' lA (Sort.super l) (tRel j) (tSort l)) i = y).
      { cbn [raise_arg]. rewrite subst_instance_sort_super (nth_error_nth _ _ _ hy). reflexivity. }
      cbn [raise_arg] in ey. rewrite ?ey.
      constructor.
      * change (Σ ;;; Γ |- y : tProd na' (subst_instance_sort uJ lA)
                  (subst_instance_sort uJ (Sort.super l)) (subst0 sJ (tRel j))
                  (tSort (subst_instance_sort uJ l))).
        rewrite (subst0_rel_nth _ _ _ hy) subst_instance_sort_super. exact hy'.
      * now rewrite -(subst_app_telescope [_] sJ 0).
    + (* a type with no variable and no universe variable *)
      cbn in hc |- *. depelim hc.
      match goal with h : _ ;;; _ |- i : _ |- _ =>
        change (Σ ;;; Γ |- i : subst0 s (subst_instance u ty)) in h;
        rewrite (closedu_subst_instance u ty) in h; [assumption|];
        rewrite (subst_closedn s 0 ty) in h; [assumption|]; rename h into hi end.
      rewrite -(subst_app_telescope [i] s 0) in hc.
      assert (hs' : raise_inv Γ (ty :: pre) (i :: s) (i :: sJ)).
      { constructor; [exact hs|]. intros l0 e. destruct (hns _ e). }
      pose proof (ih _ (i :: s) _ _ hm wfΓ hwf hs' hc) as hJ.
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

Lemma arity_concl_subst_instance u (T : term) :
  arity_concl (subst_instance u T) = option_map (subst_instance_sort u) (arity_concl T).
Proof. induction T; cbn; auto. Qed.

Lemma typed_arity_concl_wf (T : term) : forall Γ X l,
  Σ ;;; Γ |- T : X -> arity_concl T = Some l -> wf_sort Σ l.
Proof.
  induction T; intros Γ X l0 h e; cbn in e; try discriminate.
  - injection e as <-. exact (sort_typing_wf_sort _ _ _ h).
  - destruct (inversion_tProd h) as [_ hB]. exact (IHT2 _ _ _ hB e).
Qed.

Lemma wf_local_sort_entries Γ (Δ : context) :
  wf_local Σ (Γ ,,, Δ) ->
  All (fun d => forall l, arity_concl (decl_type d) = Some l -> wf_sort Σ l) Δ.
Proof.
  induction Δ as [|d Δ ih]; intro h; constructor.
  - intros l e. apply All_local_env_tip in h as [_ h].
    destruct h as [_ [s [h _]]]. cbn in h.
    exact (typed_arity_concl_wf _ _ _ _ h e).
  - apply ih. now apply All_local_env_tip in h as [h _].
Qed.

(** The sort and arity entries of a block's telescope conclude with a sort
    that is well formed at any consistent instance. *)
Lemma ind_tel_sort_entries Γ i uJ mdecl idecl :
  wf_local Σ Γ ->
  declared_inductive Σ i mdecl idecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) uJ ->
  All (fun d => forall l, arity_concl (decl_type d) = Some l ->
         wf_sort Σ (subst_instance_sort uJ l))
    (List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices))).
Proof.
  intros wfΓ hd huJ.
  pose proof (conv_boundary_ind_telescope wfΓ hd huJ).1 as hwf.
  apply wf_local_sort_entries in hwf.
  unfold ind_telescope in *.
  apply All_rev. apply All_map_inv in hwf.
  eapply All_impl; [exact hwf|]. intros d hd' l e. apply hd'. cbn.
  rewrite arity_concl_subst_instance e. reflexivity.
Qed.

(** The variance list of a declared block has one entry per level of an
    instance. *)
Lemma declared_variance_length i u v mdecl idecl :
  declared_inductive Σ i mdecl idecl ->
  mdecl.(ind_variance) = Some v ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  #|v| = #|u|.
Proof.
  intros [hd _] hv hu.
  pose proof (onVariance (PCUICWeakeningEnvTyp.on_declared_minductive wfΣ hd)) as hok.
  cbn in hok. unfold pcuic_inductive_variance_ok in hok.
  apply andb_true_iff in hok as [hok _].
  unfold variance_universes_ok in hok. rewrite hv in hok.
  unfold consistent_instance_ext, consistent_instance in hu.
  destruct (ind_universes mdecl) as [|[names cst]]; [discriminate|].
  destruct hu as [_ [hl _]]. cbn in hl. apply Nat.eqb_eq in hok. lia.
Qed.

Lemma raise_args_ind_to Γ i u uJ args mdecl idecl :
  let tel := List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices)) in
  wf_local Σ Γ ->
  declared_inductive Σ i mdecl idecl ->
  ind_movable i mdecl idecl = true ->
  (forall l : sort, leq_sort Σ l@[u] l@[uJ]) ->
  consistent_instance_ext Σ mdecl.(ind_universes) uJ ->
  ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->
  ctx_inst (typing Σ) Γ (raise_args u uJ tel args) (List.rev (ind_telescope mdecl idecl uJ)).
Proof.
  intros tel wfΓ hd hm hleq huJ ha.
  pose proof (ind_tel_sort_entries Γ i uJ mdecl idecl wfΓ hd huJ) as hwf.
  unfold ind_telescope in *.
  rewrite rev_subst_instance in ha. rewrite rev_subst_instance.
  rewrite -(subst_telescope_empty 0 (subst_instance u _)) in ha.
  rewrite -(subst_telescope_empty 0 (subst_instance uJ _)).
  exact (movable_ctx_inst u uJ hleq Γ tel [] [] [] args (ind_movable_tel _ _ _ hm) wfΓ hwf (raise_inv_nil u uJ Γ) ha).
Qed.

(** The same, to the join of two instances. *)
Lemma raise_args_ind Γ i u u' args mdecl idecl :
  let tel := List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices)) in
  let uJ := join_instance u u' in
  wf_local Σ Γ ->
  declared_inductive Σ i mdecl idecl ->
  ind_movable i mdecl idecl = true ->
  #|u| = #|u'| ->
  consistent_instance_ext Σ mdecl.(ind_universes) uJ ->
  ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->
  ctx_inst (typing Σ) Γ (raise_args u uJ tel args) (List.rev (ind_telescope mdecl idecl uJ)).
Proof.
  intros tel uJ wfΓ hd hm hlen huJ ha.
  exact (raise_args_ind_to Γ i u uJ args mdecl idecl wfΓ hd hm
    (fun l => leq_sort_join_l _ l u u' hlen) huJ ha).
Qed.

Lemma movable_tel_assumptions pre (tel : context) :
  movable_tel pre tel = true -> context_assumptions tel = #|tel|.
Proof.
  induction tel as [|[na [b|] ty sd] tel ih] in pre |- *; cbn; auto.
  - discriminate.
  - intro h. apply andb_true_iff in h as [_ h]. now rewrite (ih _ h).
Qed.

(** The join is the least instance above both. *)
Lemma leq_sort_join_lub φ (s : sort) u u' U :
  #|u| = #|u'| ->
  leq_sort φ (subst_instance_sort u s) U ->
  leq_sort φ (subst_instance_sort u' s) U ->
  leq_sort φ (subst_instance_sort (join_instance u u') s) U.
Proof.
  intro h. destruct s as [| |l]; cbn; auto.
  destruct U as [| |l']; cbn; auto.
  intros h1 h2 w hw. specialize (h1 w hw). specialize (h2 w hw).
  cbn in *.
  rewrite !subst_instance_universe_val' in h1, h2 |- *.
  rewrite (val_universe_join w u u' l h).
  apply Nat.max_lub; assumption.
Qed.

Lemma ctx_inst_length_args Γ args Δ :
  ctx_inst (typing Σ) Γ args Δ -> #|args| = context_assumptions Δ.
Proof. exact ctx_inst_length. Qed.

(** Two nodes of a cumulative block with a movable telescope, whose arguments
    raised to the join of their instances are convertible there, are equal
    under a lift to any sort above both (TO_REVIEW notes 124 and 126).  This
    is the soundness of the comparison of their normal forms. *)
Lemma conv_Ind_irr_upper Γ i u u' args args' mdecl idecl v U :
  let tel := List.rev (mdecl.(ind_params) ,,, idecl.(ind_indices)) in
  let uJ := join_instance u u' in
  wf_local Σ Γ ->
  declared_inductive Σ i mdecl idecl ->
  mdecl.(ind_variance) = Some v ->
  ind_movable i mdecl idecl = true ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  consistent_instance_ext Σ mdecl.(ind_universes) u' ->
  cmp_universe_instance_variance (eq_universe Σ) v u u' ->
  ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)) ->
  ctx_inst (typing Σ) Γ args' (List.rev (ind_telescope mdecl idecl u')) ->
  conv_ctx_inst (fun Γ t u A => convSpec0 typing Σ Γ t u A) Γ
    (raise_args u uJ tel args) (raise_args u' uJ tel args')
    (List.rev (ind_telescope mdecl idecl uJ)) ->
  wf_sort Σ U ->
  leq_sort Σ idecl.(ind_sort)@[u] U ->
  leq_sort Σ idecl.(ind_sort)@[u'] U ->
  convSpec0 typing Σ Γ (tUp idecl.(ind_sort)@[u] U (tInd i u args))
      (tUp idecl.(ind_sort)@[u'] U (tInd i u' args')) (tSort U).
Proof.
  intros tel uJ wfΓ hd hv hm hu hu' hc ha ha' hconv wU lU lU'.
  pose proof (cmp_variance_length _ _ _ _ hc) as hlen.
  assert (huJ : consistent_instance_ext Σ mdecl.(ind_universes) uJ)
    by now apply consistent_instance_ext_join.
  pose proof (raise_args_ind_to Γ i u uJ args mdecl idecl wfΓ hd hm
    (fun l => leq_sort_join_l _ l u u' hlen) huJ ha) as haJ.
  pose proof (raise_args_ind_to Γ i u' uJ args' mdecl idecl wfΓ hd hm
    (fun l => leq_sort_join_r _ l u u' hlen) huJ ha') as haJ'.
  fold tel in haJ, haJ'.
  pose proof (conv_boundary_ind_telescope wfΓ hd huJ).2 as wJ.
  pose proof (conv_boundary_ind_telescope wfΓ hd hu).2 as wu.
  pose proof (conv_boundary_ind_telescope wfΓ hd hu').2 as wu'.
  set (sJ := idecl.(ind_sort)@[uJ]) in *.
  assert (lJ : leq_sort Σ sJ U)
    by exact (leq_sort_join_lub _ _ u u' U hlen lU lU').
  assert (hty : Σ ;;; Γ |- tInd i u args : tSort idecl.(ind_sort)@[u])
    by (eapply type_Ind; tea).
  assert (hty' : Σ ;;; Γ |- tInd i u' args' : tSort idecl.(ind_sort)@[u'])
    by (eapply type_Ind; tea).
  assert (htyJ : Σ ;;; Γ |- tInd i uJ (raise_args u uJ tel args) : tSort sJ)
    by (eapply type_Ind; tea).
  pose proof (typing_closed_context htyJ) as hcl.
  assert (hlenA : #|args| = #|tel|).
  { rewrite (ctx_inst_length_args _ _ _ ha) context_assumptions_rev.
    unfold ind_telescope. rewrite context_assumptions_subst_instance.
    rewrite -(context_assumptions_rev (ind_params mdecl ,,, ind_indices idecl)).
    exact (movable_tel_assumptions _ _ (ind_movable_tel _ _ _ hm)). }
  assert (hlenA' : #|args'| = #|tel|).
  { rewrite (ctx_inst_length_args _ _ _ ha') context_assumptions_rev.
    unfold ind_telescope. rewrite context_assumptions_subst_instance.
    rewrite -(context_assumptions_rev (ind_params mdecl ,,, ind_indices idecl)).
    exact (movable_tel_assumptions _ _ (ind_movable_tel _ _ _ hm)). }
  assert (c1 : convSpec0 typing Σ Γ (tUp idecl.(ind_sort)@[u] sJ (tInd i u args))
      (tInd i uJ (raise_args u uJ tel args)) (tSort sJ)).
  { exact (conv_up_Ind _ _ _ _ _ _ _ _ _ _ _ _ wfΓ hd hv hm hu huJ
             (cmp_variance_join_l _ _ _ _ hc) ha haJ
             (raise_args_up_shape u uJ tel args hlenA) wJ
             (leq_sort_join_l _ _ _ _ hlen) ltac:(reflexivity)). }
  assert (c3 : convSpec0 typing Σ Γ (tUp idecl.(ind_sort)@[u'] sJ (tInd i u' args'))
      (tInd i uJ (raise_args u' uJ tel args')) (tSort sJ)).
  { exact (conv_up_Ind _ _ _ _ _ _ _ _ _ _ _ _ wfΓ hd hv hm hu' huJ
             (cmp_variance_join_r _ _ _ _ hc) ha' haJ'
             (raise_args_up_shape u' uJ tel args' hlenA') wJ
             (leq_sort_join_r _ _ _ _ hlen) ltac:(reflexivity)). }
  assert (c2 : convSpec0 typing Σ Γ (tInd i uJ (raise_args u uJ tel args))
      (tInd i uJ (raise_args u' uJ tel args')) (tSort sJ)).
  { eapply conv_Ind; tea. reflexivity. }
  assert (c : convSpec0 typing Σ Γ (tUp idecl.(ind_sort)@[u] sJ (tInd i u args))
      (tUp idecl.(ind_sort)@[u'] sJ (tInd i u' args')) (tSort sJ)).
  { eapply conv_Trans; [exact hcl|exact c1|].
    eapply conv_Trans; [exact hcl|exact c2|]. apply conv_Sym. exact c3. }
  eapply conv_Trans; [exact hcl| |].
  - apply conv_Sym.
    exact (conv_up_up _ _ _ _ _ _ _ hty wJ wU (leq_sort_join_l _ _ _ _ hlen) lJ).
  - eapply conv_Trans; [exact hcl| |].
    + exact (conv_Up typing Σ Γ _ _ sJ U sJ U wJ wU wJ wU ltac:(reflexivity)
        ltac:(reflexivity) lJ lJ c).
    + exact (conv_up_up _ _ _ _ _ _ _ hty' wJ wU (leq_sort_join_r _ _ _ _ hlen) lJ).
Qed.

End MovableInd.

