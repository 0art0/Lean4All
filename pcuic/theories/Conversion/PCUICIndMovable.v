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
From MetaRocq.PCUIC Require Import PCUICEraseAnnotations PCUICEquality Typing.PCUICClosedTyp Conversion.PCUICUnivSubstitutionConv Conversion.PCUICIndCommutation.
From MetaRocq.PCUIC Require Typing.PCUICWeakeningEnvTyp.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Lia.

(** The argument of an entry whose type is, under its lifts, a sort gains a
    lift; the argument of an entry whose type is, under its lifts, an arity
    over an earlier entry gains an arity lift at the raised domain; the
    other arguments are kept.  The declared type is read through
    [up_core]: on a typed telescope this is the classification the erased
    test makes (TO_REVIEW notes 152.5 and 153.2). *)
Definition raise_arg (u uJ : Instance.t) (sJ : list term) (ty a : term) : term :=
  match up_core ty with
  | tSort l => tUp (subst_instance_sort u l) (subst_instance_sort uJ l) a
  | tProd na sA sB D C =>
    match up_core D, up_core C with
    | tRel _, tSort l =>
      tUpA (tProd na (subst_instance_sort uJ sA) (Sort.super (subst_instance_sort u l))
              (subst0 sJ D@[uJ]) (tSort (subst_instance_sort u l)))
        (subst_instance_sort uJ l) a
    | _, _ => a
    end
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

Lemma raise_arg_up_shape u uJ sJ ty a : up_shape a (raise_arg u uJ sJ ty a).
Proof.
  unfold raise_arg. destruct (up_core ty); try constructor.
  match goal with |- context [match up_core ?D with _ => _ end] => destruct (up_core D) end;
    try constructor.
  match goal with |- context [match up_core ?C with _ => _ end] => destruct (up_core C) end;
    constructor.
Qed.

Lemma raise_args_from_up_shape u uJ sJ tel args :
  #|args| = #|tel| -> All2 up_shape args (raise_args_from u uJ sJ tel args).
Proof.
  revert sJ args. induction tel as [|d tel ih]; intros sJ [|a args] hlen; cbn in hlen |- *;
    try discriminate; constructor.
  - apply raise_arg_up_shape.
  - apply ih. lia.
Qed.

Lemma raise_args_up_shape u uJ tel args :
  #|args| = #|tel| -> All2 up_shape args (raise_args u uJ tel args).
Proof. apply raise_args_from_up_shape. Qed.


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

End MovableInd.

