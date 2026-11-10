From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICLiftSubst
  PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAnnotatedSpine
  PCUICAnnotatedTypingBoundary PCUICTelescopeWf PCUICSubstitution.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICDeepNormalDeterminism PCUICNormalSyntax PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalSoundVariance PCUICChainCollapse PCUICQuotReductRetyping
  PCUICNormalComparisonInduction PCUICErasureSimulation PCUICErasureDeterminism PCUICFixArgumentRelevance
  PCUICNormalForms PCUICNormalComplete PCUICComputationalNormalSound PCUICComputationalNormalComparison
  PCUICComputationalNormalCertification PCUICErasureMismatch PCUICNormalStructuralComplete
  PCUICNormalFormEquality PCUICNormalComparisonSteps.
From MetaRocq.PCUIC Require Import PCUICIrrelevantFields PCUICWeakeningEnvTyp PCUICAnnotatedProjection.
From MetaRocq.PCUIC Require Import PCUICPositivityReduction PCUICCtxInst PCUICContextSubst.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr PCUICRenameTyp PCUICUnivInstanceCongr.
From MetaRocq.PCUIC Require Import PCUICClosedTyp PCUICUnivSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICAlphaCase.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC.Conversion Require PCUICNormalRenaming.
Set Default Goal Selector "!".

(** * Erasure determinism of computational normal forms (route B, step 3)

    Two computational normal derivations whose subjects have equal erasure,
    in contexts related by [normal_ctx_move] with equal erasure, compute
    forms that agree: type forms up to lifts ([normal_type_el_eqb]), term
    forms strictly ([normal_form_eqb]) when the two types are Chain related. *)

Lemma normal_ctx_shape_sym Δ Γ : normal_ctx_shape Δ Γ -> normal_ctx_shape Γ Δ.
Proof.
  unfold normal_ctx_shape. intro h. induction h; constructor; [|exact IHh].
  destruct r. split; assumption.
Qed.

Lemma normal_ctx_move_sym {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {Δ Γ} :
  wf_local Σ Γ -> normal_ctx_move Σ Δ Γ -> normal_ctx_move Σ Γ Δ.
Proof.
  intros hw [hm [hr [_ hs]]].
  exact (hr, (hm, (hw, normal_ctx_shape_sym _ _ hs))).
Qed.

(** ** Erasure congruences for the parts of an irrelevant match *)
Lemma erase_context_lift_context n k Γ :
  erase_context (lift_context n k Γ) = lift_context n k (erase_context Γ).
Proof.
  induction Γ as [|[na b ty s] Γ IH]; [reflexivity|].
  rw erase_context_cons !lift_context_snoc erase_context_cons IH erase_context_length.
  f_equal. destruct b; unfold map_decl, map_decl_su; cbn; rw !erase_lift; reflexivity.
Qed.

Lemma erase_context_rev Γ : erase_context (List.rev Γ) = List.rev (erase_context Γ).
Proof. unfold erase_context, erase_context_with, map_context_su. now rw map_rev. Qed.

Lemma erase_it_mkLambda_fold_congr l l' (acc acc' : term × (term × sort)) :
  erase_context l = erase_context l' -> ea acc.1 = ea acc'.1 ->
  ea (fst (List.fold_left
     (fun acc d => (mkLambda_or_LetIn d (snd acc).1 (snd acc).2 (fst acc),
                    type_of_lambda_or_LetIn d (snd acc))) l acc)) =
  ea (fst (List.fold_left
     (fun acc d => (mkLambda_or_LetIn d (snd acc).1 (snd acc).2 (fst acc),
                    type_of_lambda_or_LetIn d (snd acc))) l' acc')).
Proof.
  induction l as [|d l IH] in l', acc, acc' |- *;
    destruct l' as [|d' l']; intros e et; try discriminate; [exact et|].
  cbn [List.fold_left]. cbn in e.
  destruct d as [na b ty sd], d' as [na' b' ty' sd'].
  unfold map_decl_su in e; cbn in e. injection e as -> eb ety el.
  apply IH; [exact el|].
  destruct acc as [t [T s]], acc' as [t' [T' s']]. cbn in et |- *.
  unfold mkLambda_or_LetIn; cbn.
  destruct b, b'; cbn in eb; try discriminate; cbn.
  - injection eb as eb. now rw eb ety et.
  - now rw ety et.
Qed.

Lemma erase_it_mkLambda_or_LetIn_congr l l' T T' s s' t t' :
  erase_context l = erase_context l' -> ea t = ea t' ->
  ea (it_mkLambda_or_LetIn l T s t) = ea (it_mkLambda_or_LetIn l' T' s' t').
Proof.
  intros e et. unfold it_mkLambda_or_LetIn.
  exact (erase_it_mkLambda_fold_congr l l' (t, (T, s)) (t', (T', s')) e et).
Qed.

Lemma erase_app_spine_tel_congr Δt Δt' s s' T T' σ σ' args args' :
  erase_context Δt = erase_context Δt' -> map ea args = map ea args' ->
  map erase_annot (app_spine_tel Δt s T σ args) =
  map erase_annot (app_spine_tel Δt' s' T' σ' args').
Proof.
  induction Δt as [|d Δt IH] in Δt', σ, σ', args, args' |- *;
    destruct Δt' as [|d' Δt']; cbn; intros e ea'; try discriminate; [reflexivity|].
  destruct d as [na b ty sd], d' as [na' b' ty' sd'].
  unfold map_decl_su in e; cbn in e. injection e as -> eb ety el.
  destruct b, b'; cbn in eb; try discriminate; cbn.
  - apply IH; assumption.
  - destruct args as [|a args], args' as [|a' args']; cbn in ea'; try discriminate;
      [reflexivity|].
    injection ea' as ea1 ea2. cbn. unfold erase_annot at 1 3; cbn. rw ea1.
    f_equal. apply IH; assumption.
Qed.

Lemma erase_app_spine_congr Δ Δ' s s' T T' args args' :
  erase_context Δ = erase_context Δ' -> map ea args = map ea args' ->
  map erase_annot (app_spine Δ s T args) = map erase_annot (app_spine Δ' s' T' args').
Proof.
  intros e ea'. unfold app_spine. apply erase_app_spine_tel_congr; [|exact ea'].
  now rw !erase_context_rev e.
Qed.

Lemma erase_predicate_parts p p' : erase_predicate p = erase_predicate p' ->
  p.(puinst) = p'.(puinst) × map ea p.(pparams) = map ea p'.(pparams) ×
  map ea p.(pindices) = map ea p'.(pindices) ×
  forget_types p.(pcontext) = forget_types p'.(pcontext) × ea p.(preturn) = ea p'.(preturn).
Proof.
  unfold erase_predicate. intro e. injection e as eu ep ei ec er.
  repeat split; try assumption.
  now rw -(erase_forget_types p.(pcontext)) ec erase_forget_types.
Qed.

Lemma erase_case_predicate_context_gen ind md id params u pctx :
  erase_context (case_predicate_context_gen ind md id params u pctx) =
  map2 set_binder_name pctx (inst_case_context (map ea params) u
    (erase_context (ind_predicate_context ind md id))).
Proof.
  unfold case_predicate_context_gen, pre_case_predicate_context_gen.
  now rw erase_set_binder_names erase_inst_case_context.
Qed.

Lemma erase_case_predicate_context_congr ind md id p p' :
  erase_predicate p = erase_predicate p' ->
  erase_context (case_predicate_context ind md id p) =
  erase_context (case_predicate_context ind md id p').
Proof.
  intro e. destruct (erase_predicate_parts p p' e) as [eu [ep [_ [ec _]]]].
  unfold case_predicate_context. now rw !erase_case_predicate_context_gen eu ep ec.
Qed.

Lemma erase_case_motive_congr Γ Γ' p p' :
  erase_context Γ = erase_context Γ' -> erase_predicate p = erase_predicate p' ->
  ea (case_motive Γ p) = ea (case_motive Γ' p').
Proof.
  intros eΓ e. unfold case_motive. apply erase_it_mkLambda_or_LetIn_congr; [exact eΓ|].
  exact (erase_predicate_parts p p' e).2.2.2.2.
Qed.

Lemma erase_branch_result_ctx_congr ci md id p p' br br' cd :
  erase_predicate p = erase_predicate p' -> erase_branch br = erase_branch br' ->
  erase_context (case_branch_result ci md id p br cd).1 =
  erase_context (case_branch_result ci md id p' br' cd).1.
Proof.
  intros e eb. rw !erase_case_branch_context.
  destruct (erase_predicate_parts p p' e) as [eu [ep _]].
  unfold erase_branch in eb. injection eb as ebc _.
  now rw eu ep -(erase_forget_types br.(bcontext)) ebc erase_forget_types.
Qed.

Lemma erase_ic_left_congr ci md id p p' br br' cd idx idx' c c' :
  erase_predicate p = erase_predicate p' -> erase_branch br = erase_branch br' ->
  map ea idx = map ea idx' -> ea c = ea c' ->
  ea (case_comparison_left ci md id p br cd idx c) =
  ea (case_comparison_left ci md id p' br' cd idx' c').
Proof.
  intros e eb ei ec. unfold case_comparison_left, case_result_type, case_type.
  rw !erase_lift !erase_mkApps.
  rw -(erase_context_length (case_branch_result ci md id p br cd).1)
     -(erase_context_length (case_branch_result ci md id p' br' cd).1)
     (erase_branch_result_ctx_congr ci md id p p' br br' cd e eb).
  f_equal. f_equal.
  - apply erase_case_motive_congr; [|exact e].
    exact (erase_case_predicate_context_congr _ _ _ _ _ e).
  - apply erase_app_spine_congr; [exact (erase_case_predicate_context_congr _ _ _ _ _ e)|].
    now rw !map_app ei /= ec.
Qed.

Lemma map_erase_subst σ k l : map ea (map (subst σ k) l) = map (subst (map ea σ) k) (map ea l).
Proof. rw !map_map. apply map_ext. intro. apply erase_subst. Qed.

Lemma map_erase_lift n k l : map ea (map (lift n k) l) = map (lift n k) (map ea l).
Proof. rw !map_map. apply map_ext. intro. apply erase_lift. Qed.

Lemma erase_ic_right_congr ci md id p p' br br' cd :
  erase_predicate p = erase_predicate p' -> erase_branch br = erase_branch br' ->
  ea (case_branch_result ci md id p br cd).2 =
  ea (case_branch_result ci md id p' br' cd).2.
Proof.
  intros e eb. destruct (erase_predicate_parts p p' e) as [eu [ep [_ [ec _]]]].
  unfold case_branch_result, case_branch_type, case_branch_type_gen, case_predicate_term.
  cbn [snd]. rw !erase_mkApps !erase_lift.
  f_equal; [f_equal|].
  - apply erase_case_motive_congr; [|exact e].
    exact (erase_case_predicate_context_congr _ _ _ _ _ e).
  - apply erase_app_spine_congr.
    + now rw !erase_context_lift_context !erase_case_predicate_context_gen ep eu ec.
    + rw !map_app /= !map_erase_subst !map_rev ep eu. f_equal. f_equal.
      now rw !map_app !map_erase_lift ep.
Qed.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Section ErasureNormalDeterminism.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : DeepTypeCtorInjStatement Σ)
  (headInjectivity : DeclarativeComparisonInjectivity Σ).
Let hHeads : DeclarativeNeutralInjectivity Σ := comparison_neutral_injectivity headInjectivity.

(** Two computational type forms that agree up to lifts, of types in moved
    contexts, give a Chain: certification and the soundness of the
    comparison up to lifts. *)
Lemma computational_type_el_chain {Γ Γ' A B n m s s' s0 s0'} :
  normal_ctx_move Σ Γ' Γ ->
  Σ ;;; Γ |- A : tSort s0 -> Σ ;;; Γ' |- B : tSort s0' ->
  normal_derivation Σ (nj_type Γ A n s) -> normal_derivation Σ (nj_type Γ' B m s') ->
  normal_type_el_eqb Σ s n s' m = true ->
  Chain Σ Γ A B.
Proof.
  intros mv tA tB dA dB e.
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads dA s0 tA) as [tA' cA].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads dB s0' tB) as [tB' cB].
  pose proof (normal_derivation_comparison_sound wfΣ hNorm hInj _ cA) as [_ up].
  pose proof (normal_ctx_move_sym (typing_wf_local tA) mv) as mv'.
  refine (deep_type_el_upper_chain wfΣ n up Γ Γ' A B m s s' _ cA cB e).
  exists Γ'. exact (mv', (normal_ctx_data_eq_refl, typing_wf_local tB)).
Qed.

(** Conversely, types related by a chain have equal normal forms up to
    lifts: completeness along chains. *)
Lemma chain_computational_type_el {Γ Γ' A B n m s s' s0 s0'} :
  normal_ctx_move Σ Γ' Γ ->
  Σ ;;; Γ |- A : tSort s0 -> Σ ;;; Γ' |- B : tSort s0' ->
  normal_derivation Σ (nj_type Γ A n s) -> normal_derivation Σ (nj_type Γ' B m s') ->
  Chain Σ Γ A B -> normal_type_el_eqb Σ s n s' m = true.
Proof.
  intros mv tA tB dA dB ch.
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads dA s0 tA) as [tA' cA].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads dB s0' tB) as [tB' cB].
  pose proof (normal_ctx_move_sym (typing_wf_local tA) mv) as mv'.
  destruct (joint_comparison_induction wfΣ hNorm hInj headInjectivity (S (PCUICNormalRenaming.nf_size n)))
    as [types [terms _]].
  refine (el_comparison_below_of_type wfΣ hNorm hInj _ types terms n ltac:(lia)
    Γ Γ' A B m s s' _ cA cB ch).
  exists Γ'. exact (mv', (normal_ctx_data_eq_refl, typing_wf_local tB)).
Qed.

(** At equal sorts, chain related types have equal normal forms. *)
Lemma chain_computational_type_eq {Γ Γ' A B n m s s'} :
  normal_ctx_move Σ Γ' Γ ->
  Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ' |- B : tSort s' -> normal_sort_eqb Σ s s' = true ->
  normal_derivation Σ (nj_type Γ A n s) -> normal_derivation Σ (nj_type Γ' B m s') ->
  Chain Σ Γ A B -> normal_form_eqb Σ n m = true.
Proof.
  intros mv tA tB es dA dB ch.
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads dA s tA) as [tA' cA].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads dB s' tB) as [tB' cB].
  pose proof (normal_ctx_move_sym (typing_wf_local tA) mv) as mv'.
  pose proof (chain_conversion_at_sort wfΣ hNorm hInj headInjectivity ch tA
    (normal_ctx_move_typing wfΣ mv' tB) es) as cv.
  destruct (joint_comparison_induction wfΣ hNorm hInj headInjectivity (S (PCUICNormalRenaming.nf_size n)))
    as [types _].
  refine (types n ltac:(lia) Γ Γ' A B m s s' s _ cA cB cv).
  exists Γ'. exact (mv', (normal_ctx_data_eq_refl, typing_wf_local tB)).
Qed.

(** The two contexts: the second is a move of the first and both erase to
    the same context. *)
Lemma erase_context_app Γ Δ : erase_context (Γ ,,, Δ) = erase_context Γ ,,, erase_context Δ.
Proof. unfold erase_context, erase_context_with, map_context_su, app_context. now rw map_app. Qed.

(** Erased steps read only the bodies of the context: the types of
    assumptions may differ, as for the domains of two eta expanded
    functions at chain related products. *)
Definition erase_bodies (Γ : context) : list (option term) :=
  map decl_body (erase_context Γ).

Lemma erase_bodies_nth Γ i :
  nth_error (erase_bodies Γ) i =
  option_map (option_map ea) (option_map decl_body (nth_error Γ i)).
Proof. unfold erase_bodies. rw nth_error_map erase_context_body. reflexivity. Qed.

Lemma erase_bodies_of_context {Γ Γ'} : erase_context Γ = erase_context Γ' ->
  erase_bodies Γ = erase_bodies Γ'.
Proof. unfold erase_bodies. intros ->. reflexivity. Qed.

Lemma erased_step_bodies {Δ Δ' e y} : map decl_body Δ = map decl_body Δ' ->
  erased_step Σ Δ e y -> erased_step Σ Δ' e y.
Proof.
  intros eb hs. induction hs; try (econstructor; eauto; fail).
  constructor. pose proof (nth_error_map decl_body i Δ) as h1.
  pose proof (nth_error_map decl_body i Δ') as h2. congruence.
Qed.

Lemma erase_bodies_app Γ Δ : erase_bodies (Γ ,,, Δ) = erase_bodies Γ ,,, erase_bodies Δ.
Proof. unfold erase_bodies, app_context. rw erase_context_app map_app. reflexivity. Qed.

Lemma erase_bodies_cons d Γ : erase_bodies (d :: Γ) = option_map ea d.(decl_body) :: erase_bodies Γ.
Proof. destruct d as [na [b|] ty s]; reflexivity. Qed.

Definition erasure_move (Γ Γ' : context) : Type :=
  normal_ctx_move Σ Γ' Γ × (erase_bodies Γ = erase_bodies Γ').

(** What a derivation in [Γ] says about any derivation of the same judgment
    in a moved context whose subject has the same erasure.

    - A weak head neutral whose type is relevant is stuck through erasure:
      a typed term of equal erasure in the moved context steps only by
      steps erasure does not see (lifts).  Relevance is needed: a
      [Quot.ind] spine stuck because its [Quot.mk] annotations are not
      principal has the erasure of the same spine with principal
      annotations, which steps; such a spine is a proof
      ([quot_ind_spine_irrelevant]).  This is what settles the mismatches of
      [whnf_red_agreement]: an irrelevant match whose guard fails, a
      fixpoint stuck at an irrelevant argument, and the quotient heads.
    - Type forms agree up to lifts.  Equal erasure alone does not relate the
      sorts, so the conclusion is [normal_type_el_eqb].
    - Term forms agree strictly, given typing on both sides and a Chain
      between the two types: without the Chain, [tUp Set Type nat : Type]
      and [nat : Set] have equal erasure but different forms.
    - A neutral's inferred type is related by a Chain (in place of the
      [whred_joinable] of [determinism_property]): the inferred types of
      two neutrals of equal erasure differ by lifts in their annotations,
      so they are not joinable, only Chain related.
    - Spines start from Chain related types and end at Chain related
      types. *)
(** Every typed term whose erasure is [e], or a function prefix of the
    application spine [e], steps in [Γ'] only by steps erasure does not see.
    The prefixes are part of the statement because an applied arity lift is
    an evaluation frame (note 94): a term of erasure [e] may be
    [tApp (tUpA T s' g) a], whose steps include those of [g], a term whose
    erasure is the function part of [e]. *)
Definition stuck_at (Γ' : context) (e : term) : Type :=
  forall l u U u', e = mkApps (ea u) l -> Σ ;;; Γ' |- u : U -> whred1 Σ Γ' u u' ->
    ea u' = ea u.

(** Two telescopes related entry by entry: assumption types by a Chain, and
    the rest after substituting any two convertible instances (definitions
    substitute their bodies).  The second telescope lives in the moved
    context [Γ'], so its instances are typed there. *)
Inductive tel_rel (Γ Γ' : context) : context -> context -> Type :=
| tel_rel_nil : tel_rel Γ Γ' [] []
| tel_rel_ass na s A Δ na' s' A' Δ' :
    Chain Σ Γ A A' ->
    (forall a a', Σ ;;; Γ |- a : A -> Σ ;;; Γ' |- a' : A' ->
      convSpec0 typing Σ Γ  a a' A ->
      tel_rel Γ Γ' (subst_telescope [a] 0 Δ) (subst_telescope [a'] 0 Δ')) ->
    tel_rel Γ Γ' (vass na s A :: Δ) (vass na' s' A' :: Δ')
| tel_rel_def na s b A Δ na' s' b' A' Δ' :
    tel_rel Γ Γ' (subst_telescope [b] 0 Δ) (subst_telescope [b'] 0 Δ') ->
    tel_rel Γ Γ' (vdef na s b A :: Δ) (vdef na' s' b' A' :: Δ').
Derive Signature for tel_rel.

(** Two arguments agree when they have equal erasure, or when they are
    already known to be convertible: the parameters of two eta expanded
    records are only Chain related through their types, so their erasures
    may differ by lifts. *)
Definition args_agree (Γ : context) (a a' : term) : Type :=
  (ea a = ea a') + ∑ T, convSpec0 typing Σ Γ  a a' T.

Lemma args_agree_of_erase {Γ l l'} : map ea l = map ea l' -> All2 (args_agree Γ) l l'.
Proof.
  induction l as [|a l ih] in l' |- *; destruct l' as [|a' l']; cbn; intro e;
    try discriminate; constructor.
  - left. congruence.
  - apply ih. congruence.
Qed.


(** The typings of a match's branches (as [comp_branch_typings]). *)
Definition branch_typings (Γ : context) ci md id (p : predicate term) k ctors brs : Type :=
  All2i (fun i cdecl br =>
    let brctxty := case_branch_type ci.(ci_ind) md id p br (case_predicate_term ci md id p) i cdecl in
    wf_local Σ (Γ ,,, brctxty.1) ×
    Σ ;;; Γ ,,, brctxty.1 |- br.(bbody) : brctxty.2 ×
    Σ ;;; Γ ,,, brctxty.1 |- brctxty.2 : tSort p.(psort))
    k ctors brs.

(** * Typed reductions of equal erasure in moved contexts

    A step in [Γ] keeps the erasure when the other side holds a relevant
    weak head neutral of the same erasure in [Γ']: this is what the main
    induction supplies for the steps of its reductions, from the
    subderivations of the steps. *)
Definition step_keeps (Γ Γ' : context) (t t' : term) : Type :=
  forall T u U, Σ ;;; Γ |- t : T -> Σ ;;; Γ' |- u : U -> is_relevant typing Σ Γ' U ->
    whne Σ Γ' u -> ea t = ea u -> ea t' = ea t.

Inductive kept_red (Γ Γ' : context) : term -> term -> Type :=
| kr_refl t : kept_red Γ Γ' t t
| kr_step t t' t1 : whred1 Σ Γ t t' -> step_keeps Γ Γ' t t' -> kept_red Γ Γ' t' t1 ->
    kept_red Γ Γ' t t1.

Definition erasure_property (j : normalization_judgment) : Type :=
  match j with
  | nj_whne Γ t => forall Γ' T,
      erasure_move Γ Γ' -> Σ ;;; Γ |- t : T -> is_relevant typing Σ Γ T ->
      stuck_at Γ' (ea t)
  | nj_whnf Γ t => forall Γ' T,
      erasure_move Γ Γ' -> Σ ;;; Γ |- t : T -> is_relevant typing Σ Γ T ->
      forall y, erased_step Σ (erase_context Γ') (ea t) y -> stuck_at Γ' (ea t)
  | nj_step Γ t t' => forall Γ', erasure_move Γ Γ' -> step_keeps Γ Γ' t t'
  | nj_red Γ t t1 => forall Γ', erasure_move Γ Γ' -> kept_red Γ Γ' t t1
  | nj_red_type Γ A A' s => forall Γ' B B' s' s0 s0',
      erasure_move Γ Γ' -> ea A = ea B ->
      Σ ;;; Γ |- A : tSort s0 -> Σ ;;; Γ' |- B : tSort s0' ->
      normal_derivation Σ (nj_red_type Γ' B B' s') -> ea A' = ea B'
  | nj_red_term Γ t t' A s => forall Γ' u u' B s' T U,
      erasure_move Γ Γ' -> ea t = ea u ->
      Σ ;;; Γ |- t : T -> is_relevant typing Σ Γ T ->
      Σ ;;; Γ' |- u : U -> is_relevant typing Σ Γ' U ->
      normal_derivation Σ (nj_red_term Γ' u u' B s') -> ea t' = ea u'
  | nj_type Γ A n s | nj_type_whnf Γ A n s => forall Γ' B m s' s0 s0',
      erasure_move Γ Γ' -> ea A = ea B ->
      Σ ;;; Γ |- A : tSort s0 -> Σ ;;; Γ' |- B : tSort s0' ->
      (normal_derivation Σ (nj_type Γ' B m s') +
       normal_derivation Σ (nj_type_whnf Γ' B m s')) ->
      normal_type_el_eqb Σ s n s' m = true
  | nj_normal Γ t n A nA s =>
      forall Γ' u m B mB s',
      erasure_move Γ Γ' -> ea t = ea u ->
      Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ' |- B : tSort s' ->
      Σ ;;; Γ |- t : A -> Σ ;;; Γ' |- u : B -> Chain Σ Γ A B ->
      (normal_derivation Σ (nj_normal Γ' u m B mB s') +
       (normal_derivation Σ (nj_normal_whnf Γ' u m B mB s') × Sort.is_sprop s' = false)) ->
      normal_form_eqb Σ n m = true
  (* Weak head normal forms are read at relevant types only: at a proof
     type the forms are proofs, which [dn_normal_proof] reads. *)
  | nj_normal_whnf Γ t n A nA s =>
      Sort.is_sprop s = false ->
      forall Γ' u m B mB s',
      erasure_move Γ Γ' -> ea t = ea u ->
      Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ' |- B : tSort s' ->
      Σ ;;; Γ |- t : A -> Σ ;;; Γ' |- u : B -> Chain Σ Γ A B ->
      (normal_derivation Σ (nj_normal Γ' u m B mB s') +
       (normal_derivation Σ (nj_normal_whnf Γ' u m B mB s') × Sort.is_sprop s' = false)) ->
      normal_form_eqb Σ n m = true
  | nj_neutral Γ t n A s =>
      (* A neutral is stuck, as its weak head normal form is. *)
      (forall Γ' T,
        erasure_move Γ Γ' -> Σ ;;; Γ |- t : T -> is_relevant typing Σ Γ T ->
        stuck_at Γ' (ea t)) ×
      (forall Γ' u m B s' T U,
      erasure_move Γ Γ' -> ea t = ea u ->
      Σ ;;; Γ |- t : T -> Σ ;;; Γ' |- u : U ->
      normal_derivation Σ (nj_neutral Γ' u m B s') ->
      (normal_form_eqb Σ n m = true) × Chain Σ Γ A B)
  | nj_spine Γ h T args n T' => forall Γ' h' T2 args' m T2' U U',
      erasure_move Γ Γ' -> ea h = ea h' ->
      map erase_annot args = map erase_annot args' ->
      Σ ;;; Γ |- mkApps h args : U -> Σ ;;; Γ |- h : T ->
      Σ ;;; Γ' |- mkApps h' args' : U' -> Σ ;;; Γ' |- h' : T2 ->
      Chain Σ Γ T T2 ->
      normal_derivation Σ (nj_spine Γ' h' T2 args' m T2') ->
      (normal_form_eqb Σ n m = true) × Chain Σ Γ T' T2'
  | nj_args Γ args Δ n => forall Γ' args' Δ' m,
      erasure_move Γ Γ' -> All2 (args_agree Γ) args args' ->
      ComputationalCertification.certification_args_typing (Σ := Σ) Γ args Δ ->
      ComputationalCertification.certification_args_typing (Σ := Σ) Γ' args' Δ' ->
      tel_rel Γ Γ' Δ Δ' ->
      normal_derivation Σ (nj_args Γ' args' Δ' m) ->
      normal_form_eqb Σ n m = true
  | nj_context Γ Δ n => forall Γ' Δ' m,
      erasure_move Γ Γ' -> erase_context Δ = erase_context Δ' ->
      map decl_sort Δ = map decl_sort Δ' ->
      wf_local Σ (Γ ,,, Δ) -> wf_local Σ (Γ' ,,, Δ') ->
      normal_derivation Σ (nj_context Γ' Δ' m) ->
      (normal_form_eqb Σ n m = true) × erasure_move (Γ ,,, Δ) (Γ' ,,, Δ')
  | nj_prims Γ A nA s values n => forall Γ' B mB s' values' m,
      erasure_move Γ Γ' -> map ea values = map ea values' ->
      Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ' |- B : tSort s' ->
      All (fun v => Σ ;;; Γ |- v : A) values -> All (fun v => Σ ;;; Γ' |- v : B) values' ->
      Chain Σ Γ A B ->
      normal_derivation Σ (nj_prims Γ' B mB s' values' m) ->
      normal_form_eqb Σ n m = true
  | nj_branches Γ ci md id p k ctors brs n => forall Γ' p' brs' m,
      erasure_move Γ Γ' -> erase_predicate p = erase_predicate p' ->
      map erase_branch brs = map erase_branch brs' ->
      branch_typings Γ ci md id p k ctors brs ->
      branch_typings Γ' ci md id p' k ctors brs' ->
      normal_derivation Σ (nj_branches Γ' ci md id p' k ctors brs' m) ->
      branches_el_gen (normal_form_eqb Σ) Σ p.(psort) n p'.(psort) m = true
  | nj_mfix Γ Ξ defs n => forall Γ' Ξ' defs' m,
      erasure_move Γ Γ' ->
      map erase_def defs = map erase_def defs' ->
      All (fun d => Σ ;;; Γ |- d.(dtype) : tSort d.(dsort)) defs ->
      All (fun d => Σ ;;; Γ' |- d.(dtype) : tSort d.(dsort)) defs' ->
      normal_derivation Σ (nj_mfix Γ' Ξ' defs' m) ->
      All2 (fun d d' => Chain Σ Γ d.(dtype) d'.(dtype)) defs defs' ×
      (erasure_move (Γ ,,, Ξ) (Γ' ,,, Ξ') -> #|Ξ| = #|Ξ'| ->
      wf_local Σ (Γ ,,, Ξ) ->
      All (fun d => Σ ;;; Γ ,,, Ξ |- d.(dbody) : lift0 #|Ξ| d.(dtype)) defs ->
      All (fun d => Σ ;;; Γ' ,,, Ξ' |- d.(dbody) : lift0 #|Ξ'| d.(dtype)) defs' ->
      normal_form_eqb Σ n m = true)
  end.

(** The code under a lift is typed at the lift's source sort. *)
Lemma up_code_typing {Γ s s' A T} :
  Σ ;;; Γ |- tUp s s' A : T -> Σ ;;; Γ |- A : tSort s.
Proof. clear -Σ. intro h. depind h; eauto. Qed.

(** [not_up] also excludes an arity lift, which is neither a type nor a
    neutral term (note 89). *)
Definition not_up (t : term) : Prop :=
  match t with tUp _ _ _ | tUpA _ _ _ => False | _ => True end.

(** An arity lift is never a type: it is typed at a product. *)
Lemma upA_not_type {Δ T s' f s} : Σ ;;; Δ |- tUpA T s' f : tSort s -> False.
Proof.
  intro h.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.inversion_tUpA_parts h)
    as (na & sA & sB & A & B & s1 & sT & sU & e & hg & hT & hc & hws & hle & hU).
  subst T.
  pose proof (type_UpA _ _ _ _ _ _ _ _ _ _ _ _ hg hT hc (PCUICTyping.typing_tUpA_relevant h) hws hle hU) as h2.
  pose proof (typing_unique wfΣ _ _ _ _ h2 h) as ch. cbn [PCUICAst.arity_up] in ch, hU.
  exact (chain_prod_sort_absurd wfΣ hNorm hInj hU ch).
Qed.

Lemma type_whnf_peel_base {Γ' B m s' s0'} :
  not_up B ->
  Σ ;;; Γ' |- B : tSort s0' ->
  normal_derivation Σ (nj_type_whnf Γ' B m s') ->
  ∑ B0 m0 s0, (ea B0 = ea B) × (Σ ;;; Γ' |- B0 : tSort s0) ×
    normal_derivation Σ (nj_type_whnf Γ' B0 m0 s0) ×
    not_up B0 ×
    (forall phi sx x, normal_type_el_eqb phi sx x s' m = normal_type_el_eqb phi sx x s0 m0).
Proof.
  intros nu tB dB. exists B, m, s'. split; [reflexivity|].
  split; [exact (fst (ComputationalCertification.computational_derivation_certification
      wfΣ hNorm hInj hHeads dB s0' tB))|].
  split; [exact dB|split; [exact nu|reflexivity]].
Qed.

(** A weak head normal type form in the moved context is a tower of lifts
    over a form whose subject is not a lift; the comparison up to lifts
    reads the form below the tower. *)
Lemma type_whnf_peel {Γ' B m s' s0'} :
  Σ ;;; Γ' |- B : tSort s0' ->
  normal_derivation Σ (nj_type_whnf Γ' B m s') ->
  ∑ B0 m0 s0, (ea B0 = ea B) × (Σ ;;; Γ' |- B0 : tSort s0) ×
    normal_derivation Σ (nj_type_whnf Γ' B0 m0 s0) ×
    not_up B0 ×
    (forall phi sx x, normal_type_el_eqb phi sx x s' m = normal_type_el_eqb phi sx x s0 m0).
Proof.
  induction B in m, s', s0' |- *; intros tB dB.
  all: try solve [refine (type_whnf_peel_base _ tB dB); exact I].
  all: try solve [exfalso; exact (upA_not_type tB)].
  depelim dB.
  { exfalso. exact (PCUICDeepNormalDeterminism.whne_not_up _ _ _ _ dB2). }
  pose proof (up_code_typing tB) as tA.
  destruct (IHB _ _ _ tA dB) as [B0 [m0 [s0 [eB [t0 [d0 [nu el]]]]]]].
  exists B0, m0, s0. split; [exact eB|]. split; [exact t0|]. split; [exact d0|].
  split; [exact nu|]. intros phi sx x. rw el_gen_nf_up_r. exact (el phi sx x).
Qed.

(** * Lifts in function position and the peeling of steps under lifts *)

Lemma up_typing_sort {Γ s s' X T} :
  Σ ;;; Γ |- tUp s s' X : T -> Σ ;;; Γ |- tUp s s' X : tSort s'.
Proof. clear -Σ. intro h. depind h; try solve [eauto]. eapply type_Up; eassumption. Qed.

(** A lift is typed at a sort, never at a product, so it is never applied. *)
Lemma app_head_not_up {Γ na sA sB A B f a U} :
  Σ ;;; Γ |- tApp na sA sB A B f a : U -> match f with tUp _ _ _ => False | _ => True end.
Proof.
  intro h. pose proof (annotated_app_head h) as hf.
  destruct f; cbn; try exact I.
  pose proof (up_typing_sort hf) as hs.
  pose proof (typing_unique wfΣ _ _ _ _ hs hf) as ch.
  pose proof (type_Sort _ _ _ (typing_wf_local hs) (typing_wf_sort wfΣ hs)) as hS.
  pose proof (chain_lagree wfΣ hNorm hInj hS (TypingCertificates.dn_whnf_sort _ _ _)
    (TypingCertificates.dn_whnf_prod _ _ _ _ _ _ _) ch) as la.
  depelim la; cbn in *; discriminate.
Qed.

(** An application whose spine has a lift in function position (an arity
    lift, note 89: a type lift is never applied) steps by the lift-beta rule,
    which keeps the erasure, or inside its function (note 94: the applied
    arity lift is an evaluation frame). *)
Lemma spine_up_app_step {Γ na sA sB A B f a U v} :
  (forall T f', Σ ;;; Γ |- f : T -> whred1 Σ Γ f f' -> ea f' = ea f) ->
  spine_up_free f = false -> Σ ;;; Γ |- tApp na sA sB A B f a : U ->
  whred1 Σ Γ (tApp na sA sB A B f a) v -> ea v = ea (tApp na sA sB A B f a).
Proof.
  intros Q sf h hs. destruct f; cbn in sf; try discriminate sf.
  - exfalso. exact (app_head_not_up h).
  - depelim hs.
    all: try solve [cbn in sf; discriminate sf].
    all: try solve [match goal with
      | H : mkApps _ _ = _ |- _ => apply (f_equal spine_up_free) in H
      | H : _ = mkApps _ _ |- _ => apply (f_equal spine_up_free) in H end;
      rw ?spine_up_free_mkApps in H; cbn in H; congruence].
    all: try solve [match goal with
      | H : tApp _ _ _ _ _ (mkApps _ _) _ = _ |- _ => apply (f_equal spine_up_free) in H
      | H : _ = tApp _ _ _ _ _ (mkApps _ _) _ |- _ => apply (f_equal spine_up_free) in H end;
      cbn in H; rw ?spine_up_free_mkApps in H; cbn in H; congruence].
    cbn [ea]. f_equal.
    exact (Q _ _ (annotated_app_head h) ltac:(eassumption)).
  - depelim hs.
    all: try solve [cbn in sf; discriminate sf].
    all: try solve [match goal with
      | H : mkApps _ _ = _ |- _ => apply (f_equal spine_up_free) in H
      | H : _ = mkApps _ _ |- _ => apply (f_equal spine_up_free) in H end;
      rw ?spine_up_free_mkApps in H; cbn in H; congruence].
    all: try solve [match goal with
      | H : tApp _ _ _ _ _ (mkApps _ _) _ = _ |- _ => apply (f_equal spine_up_free) in H
      | H : _ = tApp _ _ _ _ _ (mkApps _ _) _ |- _ => apply (f_equal spine_up_free) in H end;
      cbn in H; rw ?spine_up_free_mkApps in H; cbn in H; congruence].
    + cbn [ea]. f_equal.
      exact (Q _ _ (annotated_app_head h) ltac:(eassumption)).
    + match goal with |- context [up_at ?T _ _] => destruct T; reflexivity end.
Qed.

(** The steps of a lift keep the erasure, except the step of its code; the
    steps of an application whose spine has an arity lift in function
    position keep it, except the steps of the function, whose erasure is a
    prefix of the spine.  So a statement about the steps of the typed terms
    with a spine free of lifts whose erasure is a prefix of [e] extends to
    all typed terms. *)
Lemma stuck_peel {Γ' e}
  (P : forall l u U u', e = mkApps (ea u) l -> Σ ;;; Γ' |- u : U ->
    is_true (spine_up_free u) -> whred1 Σ Γ' u u' -> ea u' = ea u) :
  stuck_at Γ' e.
Proof.
  intros sp u. revert sp. induction u; intros sp U u' eu h hs;
    try exact (P _ _ _ _ eu h eq_refl hs).
  - depelim hs; cbn [ea]; try reflexivity.
    all: try solve [cbn; reflexivity].
    all: try head_absurd.
    all: match goal with ih : forall _ _ _, _ -> _ -> _ -> ea _ = ea _ |- _ =>
      exact (ih _ _ _ eu (up_code_typing h) ltac:(eassumption)) end.
  - destruct (spine_up_free u3) eqn:sf.
    + exact (P _ _ _ _ eu h sf hs).
    + match type of h with _ ;;; _ |- tApp ?na ?sA ?sB ?A ?B _ ?a : _ =>
        exact (spine_up_app_step (fun T f' hT hf' =>
          IHu3 (erase_annot (mk_app_annot na sA sB A B a) :: sp) T f' eu hT hf') sf h hs)
      end.
  - (* a step under an arity lift is a step of the lifted function *)
    depelim hs; try head_absurd.
    destruct (PCUICComputationalNormalSound.ComputationalSoundness.inversion_tUpA_parts h)
      as (? & ? & ? & ? & ? & ? & ? & ? & _ & hg & _).
    cbn [ea]. exact (IHu2 _ _ _ eu hg ltac:(eassumption)).
Qed.

(** An erasure that is not an application has no proper prefix. *)
Lemma stuck_atom {Γ' e} :
  isApp e = false ->
  (forall u U u', e = ea u -> Σ ;;; Γ' |- u : U -> is_true (spine_up_free u) ->
    whred1 Σ Γ' u u' -> ea u' = ea u) ->
  stuck_at Γ' e.
Proof.
  intros na P. apply stuck_peel. intros l u U u' eu h nu hs.
  destruct l as [|x l _] using rev_ind; [exact (P _ _ _ eu h nu hs)|].
  exfalso. rw mkApps_app in eu. rw eu in na. discriminate na.
Qed.

(** The prefixes of a spine whose head is not an application. *)
Lemma mkApps_prefix_inv (hd : term) eargs x l :
  isApp hd = false -> mkApps hd eargs = mkApps x l ->
  ∑ pre, (x = mkApps hd pre) * (eargs = pre ++ l).
Proof.
  intro na. revert eargs. induction l as [|y l ih] using rev_ind; intros eargs e.
  - exists eargs. split; [symmetry; exact e|now rw app_nil_r].
  - destruct eargs as [|z eargs _] using rev_ind.
    + exfalso. rw mkApps_app in e. cbn in e. rw e in na. discriminate na.
    + rw !mkApps_app in e. cbn in e. unfold mkApp in e. noconf e.
      destruct (ih _ ltac:(eassumption)) as [pre [-> ->]].
      exists pre. split; [reflexivity|]. rw -app_assoc. destruct y, z; cbn in *; subst.
      reflexivity.
Qed.


(** * The steps of applications *)

Lemma mkApps_fix_app {mfix idx args na sA sB A B f a} :
  mkApps (tFix mfix idx) args = tApp na sA sB A B f a -> isFixApp f = true.
Proof.
  destruct args as [|x l] using rev_ind; [discriminate|].
  rw mkApps_app. cbn. unfold mkApp. intro e. noconf e. apply isFixApp_mkApps_fix.
Qed.

Lemma quot_lift_headb {c u decl n1 n2 n3 n4 n5} :
  declared_constant Σ c decl -> decl.(cst_quot) = Some QuotLift ->
  quot_eliminator_headb Σ (mkApps (tConst c u) [n1; n2; n3; n4; n5]) = true.
Proof.
  intros d hk. unfold quot_eliminator_headb. rw decompose_app_mkApps; [reflexivity|].
  rw (PCUICDeepNormalDeterminism.quot_kind_of_declared wfΣ (u := u) d) hk. reflexivity.
Qed.

Lemma quot_ind_headb {c u decl n1 n2 n3 n4} :
  declared_constant Σ c decl -> decl.(cst_quot) = Some QuotInd ->
  quot_eliminator_headb Σ (mkApps (tConst c u) [n1; n2; n3; n4]) = true.
Proof.
  intros d hk. unfold quot_eliminator_headb. rw decompose_app_mkApps; [reflexivity|].
  rw (PCUICDeepNormalDeterminism.quot_kind_of_declared wfΣ (u := u) d) hk. reflexivity.
Qed.

Lemma app_step_cases {Γ na sA sB A B f a v} :
  is_true (spine_up_free f) ->
  whred1 Σ Γ (tApp na sA sB A B f a) v ->
  (value_former f = true) + (isFixApp f = true) + (quot_eliminator_headb Σ f = true) +
  ∑ f', whred1 Σ Γ f f' × (v = tApp na sA sB A B f' a).
Proof.
  intros sf hs. depelim hs.
  all: try solve [cbn in sf; discriminate sf].
  all: try solve [left; left; left; reflexivity].
  all: try solve [left; left; right; match goal with
    | H : mkApps (tFix _ _) _ = _ |- _ => exact (mkApps_fix_app H)
    | H : _ = mkApps (tFix _ _) _ |- _ => exact (mkApps_fix_app (eq_sym H)) end].
  all: try solve [left; right; match goal with
    | d : declared_constant _ _ ?dc, hk : cst_quot ?dc = Some QuotLift |- _ =>
      exact (quot_lift_headb (n1 := n1) (n2 := n2) (n3 := n3) (n4 := n4) (n5 := n5) d hk)
    | d : declared_constant _ _ ?dc, hk : cst_quot ?dc = Some QuotInd |- _ =>
      exact (quot_ind_headb (n1 := n1) (n2 := n2) (n3 := n3) (n4 := n4) d hk) end].
  right. eexists. split; [eassumption|reflexivity].
Qed.

(** * The rules of weak head neutrals, stuck through erasure *)

Lemma relevance_sort_of_product sA sB :
  relevance_of_sort (Sort.sort_of_product sA sB) = relevance_of_sort sB.
Proof. destruct sA, sB; reflexivity. Qed.

Lemma relevant_or_irrelevant {Γ t T s} :
  Σ ;;; Γ |- t : T -> is_relevant typing Σ Γ T -> Σ ;;; Γ |- T : tSort s ->
  isSortRel s Relevant.
Proof.
  intros ht hr hs. destruct (relevance_of_sort s) eqn:e; [reflexivity|].
  exfalso. refine (term_relevance_unique wfΣ hNorm hInj ht ht hr _).
  exists s. split; [exact hs|constructor; exact e].
Qed.

(** The function of an application at a relevant type has a relevant type. *)
Lemma app_function_relevant {Γ na sA sB A B f a T} :
  Σ ;;; Γ |- tApp na sA sB A B f a : T -> is_relevant typing Σ Γ T ->
  is_relevant typing Σ Γ (tProd na sA sB A B).
Proof.
  intros h hr.
  destruct (annotated_app_inversion h) as [hA [hB [hf ha]]].
  pose proof (type_App _ _ _ _ _ _ _ _ _ hA hB hf ha) as h'.
  pose proof (substitution0 hB ha) as hBa. cbn in hBa.
  assert (rB : isSortRel sB Relevant).
  { destruct (relevance_of_sort sB) eqn:e; [reflexivity|].
    exfalso. refine (term_relevance_unique wfΣ hNorm hInj h h' hr _).
    exists sB. split; [exact hBa|constructor; exact e]. }
  exists (Sort.sort_of_product sA sB). split; [exact (type_Prod _ _ _ _ _ _ _ hA hB)|].
  constructor. rw relevance_sort_of_product. exact rB.
Qed.

Lemma whne_rel_stuck {Γ Γ' i} :
  option_map decl_body (nth_error Γ i) = Some None -> erasure_move Γ Γ' ->
  stuck_at Γ' (ea (tRel i)).
Proof.
  intros hb [_ ec]. apply stuck_atom; [reflexivity|]. intros u U u' eu h nu hs.
  destruct u; cbn in eu, nu; try discriminate; try contradiction. noconf eu.
  depelim hs; try head_absurd.
  match goal with e : option_map decl_body (nth_error Γ' _) = _ |- _ =>
    pose proof (erase_bodies_nth Γ i) as e1; pose proof (erase_bodies_nth Γ' i) as e2;
    rw ec hb in e1; rw e1 e in e2; discriminate e2 end.
Qed.

Lemma whne_const_stuck {Γ' c u decl} :
  declared_constant Σ c decl -> decl.(cst_body) = None ->
  stuck_at Γ' (ea (tConst c u)).
Proof.
  intros d hb. apply stuck_atom; [reflexivity|]. intros v U v' ev h nv hs.
  destruct v; cbn in ev, nv; try discriminate; try contradiction. noconf ev.
  depelim hs; try head_absurd.
  pose proof d as dg. pose proof d0 as dg0.
  unshelve eapply declared_constant_to_gen in dg, dg0; tea.
  rw (declared_constant_inj _ _ dg dg0) in hb. congruence.
Qed.

Lemma whne_app_stuck {Γ Γ' na sA sB A B f a T} :
  whne Σ Γ f -> isFixApp f = false -> quot_eliminator_headb Σ f = false ->
  (forall T', Σ ;;; Γ |- f : T' -> is_relevant typing Σ Γ T' -> stuck_at Γ' (ea f)) ->
  Σ ;;; Γ |- tApp na sA sB A B f a : T -> is_relevant typing Σ Γ T ->
  stuck_at Γ' (ea (tApp na sA sB A B f a)).
Proof.
  intros wf hfix hq ih ht hr. refine (stuck_peel _). intros l v U v' ev h nv hs.
  destruct l as [|x l _] using rev_ind.
  2:{ (* a proper prefix: a prefix of the function *)
    assert (ef : ea f = mkApps (ea v) l).
    { rw mkApps_app in ev. cbn in ev. unfold mkApp in ev. congruence. }
    exact (ih _ (annotated_app_head ht) (app_function_relevant ht hr) _ _ _ _ ef h hs). }
  cbn [mkApps] in ev.
  destruct v; cbn in ev, nv; try discriminate; try contradiction. noconf ev.
  rename v3 into g. assert (ef : ea f = ea g) by congruence.
  pose proof (whne_spine_up_free _ _ wf) as sf.
  pose proof nv as sg.
  destruct (app_step_cases sg hs) as [[[hv|hv]|hv]|[g' [hs' ->]]].
  - exfalso. rw -(erase_value_former _ sg) -ef (erase_value_former _ sf) in hv.
    rw (PCUICDeepNormalDeterminism.whne_not_value_former _ _ wf) in hv. discriminate hv.
  - exfalso. rw -(erase_isFixApp _ sg) -ef (erase_isFixApp _ sf) hfix in hv. discriminate hv.
  - exfalso. rw -(erase_quot_eliminator_headb _ _ sg) -ef (erase_quot_eliminator_headb _ _ sf) hq in hv.
    discriminate hv.
  - cbn [ea]. f_equal.
    exact (ih _ (annotated_app_head ht) (app_function_relevant ht hr) [] _ _ _ ef
      (annotated_app_head h) hs').
Qed.

(** * The rules of case analyses *)

Lemma whne_case_stuck {Γ Γ' ci p c brs mdecl idecl T} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_relevance) = Relevant ->
  whne Σ Γ c ->
  (forall T', Σ ;;; Γ |- c : T' -> is_relevant typing Σ Γ T' -> stuck_at Γ' (ea c)) ->
  Σ ;;; Γ |- tCase ci p c brs : T ->
  stuck_at Γ' (ea (tCase ci p c brs)).
Proof.
  intros d hrel wc ih ht. apply stuck_atom; [reflexivity|]. intros v U v' ev h nv hs.
  destruct v; cbn in ev, nv; try discriminate; try contradiction.
  noconf ev.
  depelim hs; try head_absurd.
  - exfalso. pose proof (whne_isConstruct_erase _ _ wc) as hc.
    match goal with H : ea c = _ |- _ => rw H in hc end. cbn in hc. discriminate hc.
  - exfalso. destruct d0 as [md' id' cd' br' dd' rr' ?????]. cbn in *.
    pose proof d as dg. pose proof dd' as dg'.
    unshelve eapply declared_inductive_to_gen in dg, dg'; tea.
    destruct (declared_inductive_inj dg dg') as [-> ->]. congruence.
  - cbn [ea]. f_equal.
    destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hdi [hp [hc [hs' hb]]]]]]].
    pose proof (annotated_typing_boundary hc) as [rI hI].
    pose proof d as dg. pose proof hdi as dg'.
    unshelve eapply declared_inductive_to_gen in dg, dg'; tea.
    destruct (declared_inductive_inj dg dg') as [-> ->].
    destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts h) as [? [? [? [_ [_ [hv _]]]]]].
    refine (ih _ hc (PCUICComputationalNormalSound.ComputationalSoundness.annotated_ind_is_relevant wfΣ hdi hrel hI) [] _ _ _ _
      hv ltac:(eassumption)).
    first [assumption | symmetry; assumption | congruence].
Qed.

(** A case analysis on an empty irrelevant inductive never steps. *)
Lemma whne_case_empty_stuck {Γ' ci p c brs mdecl idecl} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_relevance) = Irrelevant ->
  idecl.(ind_ctors) = [] ->
  stuck_at Γ' (ea (tCase ci p c brs)).
Proof.
  intros d hirr hc. apply stuck_atom; [reflexivity|]. intros v U v' ev h nv hs.
  destruct v; cbn in ev, nv; try discriminate; try contradiction.
  noconf ev.
  exfalso. depelim hs; try head_absurd.
  all: try (pose proof (ic_declared d0) as dd'; pose proof (ic_relevance d0);
    pose proof (ic_one_constructor d0)).
  all: match goal with dd : declared_inductive _ _ ?m _ |- _ =>
    assert_fails (constr_eq m mdecl); pose proof dd as dg' end.
  all: pose proof d as dg.
  all: unshelve eapply declared_inductive_to_gen in dg, dg'; tea.
  all: destruct (declared_inductive_inj dg dg') as [em ei]; rewrite <- ?em, <- ?ei in *; congruence.
Qed.

(** * The rules of projections *)

Definition is_assumption (d : context_decl) :=
  match d.(decl_body) with None => true | Some _ => false end.

Lemma subst_context_sorts s k Γ :
  map decl_sort (subst_context s k Γ) = map decl_sort Γ.
Proof.
  induction Γ as [|d Γ ih]; [reflexivity|].
  rw subst_context_snoc. cbn. rw ih. reflexivity.
Qed.

Lemma smash_context_sorts Γ Γ' :
  map decl_sort (smash_context Γ Γ') =
  map decl_sort Γ ++ map decl_sort (filter is_assumption Γ').
Proof.
  induction Γ' as [|[na [b|] A sd] Γ' ih] in Γ |- *; cbn.
  - rw app_nil_r. reflexivity.
  - rw ih subst_context_sorts. reflexivity.
  - rw ih map_app -app_assoc. reflexivity.
Qed.

Lemma filter_assumption_length Γ : #|filter is_assumption Γ| = context_assumptions Γ.
Proof.
  induction Γ as [|[na [b|] A sd] Γ ih]; cbn; [reflexivity|exact ih|now rw ih].
Qed.


Lemma irrelevant_projection_sort {p md id cd pd} :
  declared_projection Σ p md id cd pd -> id.(ind_relevance) = Irrelevant ->
  pd.(proj_sort) = sSProp.
Proof.
  intros hd hr.
  destruct (on_declared_projection hd) as [[_ hctors] [[[_ hps] hk] hp]].
  pose proof (hn := proj2 (proj1 hd)). cbn in hn.
  assert (helim : forall s, is_allowed_ind_elimination id.(ind_kelim) s).
  { intro s. rw (on_projs_elim _ _ _ _ _ _ hps). reflexivity. }
  assert (hnoidx : id.(ind_indices) = []).
  { pose proof (on_projs_noidx _ _ _ _ _ _ hps). destruct id.(ind_indices); [reflexivity|discriminate]. }
  pose proof (hprop := irrelevant_constructor_fields_no_indices (proj1 (proj1 hd)) hr helim hn hnoidx).
  unfold on_projection in hp.
  destruct nth_error as [d|] eqn:hfield; [|contradiction hp].
  rw (on_proj_sort _ _ _ _ _ _ _ hp).
  pose proof (hm := map_nth_error decl_sort _ _ hfield).
  rw smash_context_sorts /= filter_app map_app in hm.
  rw nth_error_app_lt in hm.
  { rw length_map filter_assumption_length. lia. }
  pose proof (hin := nth_error_In _ _ hm).
  apply in_map_iff in hin as [d' [<- hin]].
  apply filter_In in hin as [hin ha].
  unfold assumptions_prop in hprop. rw Forall_forall in hprop.
  apply hprop; [exact hin|]. move: ha. rewrite /is_assumption. destruct d' as [na [b|] A sd]; cbn; [discriminate|reflexivity].
Qed.

(** A projection at a relevant type projects out of a relevant record: the
    fields of an [SProp] record are proofs, since a record has no indices to
    cover a data field. *)
Lemma projection_record_relevant {Γ p u pars s c T} :
  Σ ;;; Γ |- tProj p u pars s c : T -> is_relevant typing Σ Γ T ->
  is_relevant typing Σ Γ (tInd p.(proj_ind) u pars).
Proof.
  intros h hr.
  destruct (annotated_projection_inversion h) as [md [id [cd [pd [hd [hu [hc [hlen [hi [hf [hcmp _]]]]]]]]]]].
  pose proof (annotated_typing_boundary hc) as [rI hI].
  destruct (ind_relevance id) eqn:er.
  - exact (PCUICComputationalNormalSound.ComputationalSoundness.annotated_ind_is_relevant wfΣ (proj1 (proj1 hd)) er hI).
  - exfalso.
    assert (hp : Σ ;;; Γ |- tProj p u pars s c : subst0 (c :: List.rev pars) pd.(proj_type)@[u])
      by (eapply type_Proj; eassumption).
    rw (irrelevant_projection_sort hd er) in hcmp.
    refine (term_relevance_unique wfΣ hNorm hInj h hp hr _).
    exists s. split; [exact hf|constructor].
    rw -(PCUICConversionBoundary.compare_sort_relevance hcmp). reflexivity.
Qed.

Lemma whne_proj_stuck {Γ Γ' p u pars s c T} :
  whne Σ Γ c ->
  (forall T', Σ ;;; Γ |- c : T' -> is_relevant typing Σ Γ T' -> stuck_at Γ' (ea c)) ->
  Σ ;;; Γ |- tProj p u pars s c : T -> is_relevant typing Σ Γ T ->
  stuck_at Γ' (ea (tProj p u pars s c)).
Proof.
  intros wc ih ht hr. apply stuck_atom; [reflexivity|]. intros v U v' ev h nv hs.
  destruct v; cbn in ev, nv; try discriminate; try contradiction.
  noconf ev.
  depelim hs; try head_absurd.
  - exfalso. pose proof (whne_head_cofix_erase _ _ wc) as hc.
    match goal with H : ea c = _ |- _ => rw H in hc end.
    rw erase_mkApps in hc. unfold head_cofix in hc. rw head_mkApps in hc. discriminate hc.
  - exfalso. pose proof (whne_isConstruct_erase _ _ wc) as hc.
    match goal with H : ea c = _ |- _ => rw H in hc end. cbn in hc. discriminate hc.
  - cbn [ea]. f_equal.
    destruct (annotated_projection_inversion ht) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
    destruct (annotated_projection_inversion h) as [md' [id' [cd' [pd' [_ [_ [hv _]]]]]]].
    refine (ih _ hc (projection_record_relevant ht hr) [] _ _ _ _ hv ltac:(eassumption)).
    first [assumption | symmetry; assumption | congruence].
Qed.

(** * The rules of fixpoints *)

Lemma erase_fix_spine_inv u m i l :
  spine_up_free u -> ea u = mkApps (tFix m i) l ->
  ∑ mfix args, (u = mkApps (tFix mfix i) args) * (erase_defs mfix = m) *
    (map erase_annot args = l).
Proof.
  revert u. induction l as [|x l ih] using rev_ind; intros u hs e.
  - destruct u; cbn in hs, e; try discriminate. noconf e.
    exists mfix, []. split; [split; reflexivity|reflexivity].
  - rw mkApps_app in e. cbn in e. unfold mkApp in e.
    destruct u; cbn in hs, e; try discriminate. noconf e.
    match goal with |- context [tApp ?na ?sA ?sB ?A ?B ?f ?a] =>
      destruct (ih f hs ltac:(assumption)) as [mf [args [[-> em] ea']]];
      exists mf, (args ++ [mk_app_annot na sA sB A B a]) end.
    split; [split|].
    + rw mkApps_app. reflexivity.
    + exact em.
    + rw map_app ea'. destruct x; cbn in *. subst. reflexivity.
Qed.

Definition fix_step_property (j : normalization_judgment) : Type :=
  match j with
  | nj_step Γ t v => forall mfix idx args, t = mkApps (tFix mfix idx) args ->
      ∑ narg fn a, (unfold_fix mfix idx = Some (narg, fn)) * (nth_error args narg = Some a) *
        (isSortRel a.(aa_sdom) Relevant) *
        ((is_constructor narg (map aa_arg args) = true) +
         ∑ a', whred1 Σ Γ a.(aa_arg) a' × (ea a' = ea a.(aa_arg) -> ea v = ea t))
  | _ => unit
  end.

Lemma fix_step_property_holds j (h : normal_derivation Σ j) : fix_step_property j.
Proof.
  induction h; cbn [fix_step_property] in *; try exact tt; intros mfix' idx' args' hargs.
  all: try head_absurd.
  - apply mkApps_notApp_inj in hargs as [he <-]; [| reflexivity | reflexivity].
    noconf he. exists narg, fn, a. split; [split; [split|]|]; try assumption.
    left. assumption.
  - apply mkApps_notApp_inj in hargs as [he <-]; [| reflexivity | reflexivity].
    noconf he. exists narg, fn, a. split; [split; [split|]|]; try assumption.
    + subst narg. rw nth_error_app_ge; [lia|]. now rw Nat.sub_diag.
    + right. exists a'. split; [assumption|]. intro ee.
      rw !erase_mkApps !map_app. cbn. unfold erase_annot. cbn. rw ee. reflexivity.
  - destruct args' as [|x args'] using rev_ind; [discriminate hargs|clear IHargs'].
    rw mkApps_app in hargs. cbn in hargs. unfold mkApp in hargs. noconf hargs.
    destruct (IHh _ _ _ eq_refl) as [narg [fn [a0 [[[hu hn] hr] hc]]]].
    exists narg, fn, a0. split; [split; [split|]|]; try assumption.
    + rw nth_error_app_lt; [apply nth_error_Some_length in hn; lia|]. exact hn.
    + destruct hc as [hc|[a' [ha hev]]].
      * left. unfold is_constructor in *. rw map_app nth_error_app_lt;
          [apply nth_error_Some_length in hn; len; lia|]. exact hc.
      * right. exists a'. split; [assumption|]. intro ee. cbn [ea].
        rw (hev ee). reflexivity.
Qed.

Lemma fix_step_cases {Γ mfix idx args v} :
  whred1 Σ Γ (mkApps (tFix mfix idx) args) v ->
  ∑ narg fn a, (unfold_fix mfix idx = Some (narg, fn)) * (nth_error args narg = Some a) *
    (isSortRel a.(aa_sdom) Relevant) *
    ((is_constructor narg (map aa_arg args) = true) +
     ∑ a', whred1 Σ Γ a.(aa_arg) a' ×
       (ea a' = ea a.(aa_arg) -> ea v = ea (mkApps (tFix mfix idx) args))).
Proof. intro hs. exact (fix_step_property_holds _ hs _ _ _ eq_refl). Qed.

Lemma whne_fix_undef_stuck {Γ' mfix idx} :
  unfold_fix mfix idx = None -> stuck_at Γ' (ea (tFix mfix idx)).
Proof.
  intros hu. apply stuck_atom; [reflexivity|]. intros v U v' ev h nv hs. exfalso.
  destruct (erase_fix_spine_inv v (erase_defs mfix) idx [] nv (eq_sym ev))
    as [mf [args' [[-> em] _]]].
  destruct (fix_step_cases hs) as [narg [fn [a [[[hu' _] _] _]]]].
  apply erase_unfold_fix in hu'. rw em (erase_unfold_fix_none _ _ hu) in hu'. discriminate hu'.
Qed.

Lemma whne_fix_short_stuck {Γ' mfix idx args narg fn} :
  unfold_fix mfix idx = Some (narg, fn) -> nth_error (map aa_arg args) narg = None ->
  stuck_at Γ' (ea (mkApps (tFix mfix idx) args)).
Proof.
  intros hu hn. refine (stuck_peel _). intros l v U v' ev h nv hs. exfalso.
  rw erase_mkApps in ev.
  destruct (mkApps_prefix_inv (ea (tFix mfix idx)) _ _ _ eq_refl ev) as [pre [ev' epl]].
  destruct (erase_fix_spine_inv v (erase_defs mfix) idx _ nv ev')
    as [mf [args' [[-> em] el]]].
  destruct (fix_step_cases hs) as [narg' [fn' [a [[[hu' hn'] _] _]]]].
  apply erase_unfold_fix in hu, hu'. rw em hu in hu'. noconf hu'.
  apply nth_error_None in hn. apply nth_error_Some_length in hn'.
  apply (f_equal (@List.length _)) in el, epl. rw length_app in epl.
  rw !length_map in el, hn, epl. lia.
Qed.

Lemma fix_spine_relevance {Γ Γ' mfix mfix' idx args args' T T' narg fn a a'} :
  Σ ;;; Γ |- mkApps (tFix mfix idx) args : T ->
  Σ ;;; Γ' |- mkApps (tFix mfix' idx) args' : T' ->
  erase_defs mfix' = erase_defs mfix ->
  unfold_fix mfix idx = Some (narg, fn) ->
  nth_error args narg = Some a -> nth_error args' narg = Some a' ->
  isSortRel a'.(aa_sdom) Relevant -> isSortRel a.(aa_sdom) Relevant.
Proof.
  intros ht h em hu hn hn' hr.
  rw (fix_argument_relevance_erasure wfΣ hNorm hInj ht h (eq_sym em) hu hn hn'). exact hr.
Qed.

Lemma whne_fix_stuck_stuck {Γ Γ' mfix idx args narg fn a T} :
  unfold_fix mfix idx = Some (narg, fn) -> nth_error (map aa_arg args) narg = Some a ->
  whne Σ Γ a ->
  (forall T', Σ ;;; Γ |- a : T' -> is_relevant typing Σ Γ T' -> stuck_at Γ' (ea a)) ->
  Σ ;;; Γ |- mkApps (tFix mfix idx) args : T ->
  stuck_at Γ' (ea (mkApps (tFix mfix idx) args)).
Proof.
  intros hu hn wa ih ht. refine (stuck_peel _). intros l v U v' ev h nv hs.
  rw erase_mkApps in ev.
  destruct (mkApps_prefix_inv (ea (tFix mfix idx)) _ _ _ eq_refl ev) as [pre [ev' epl]].
  destruct (erase_fix_spine_inv v (erase_defs mfix) idx _ nv ev')
    as [mf [args' [[-> em] el]]].
  destruct (fix_step_cases hs) as [narg' [fn' [a' [[[hu' hn'] hr] hc]]]].
  pose proof hu as hu0. apply erase_unfold_fix in hu0, hu'. rw em hu0 in hu'. noconf hu'.
  rw nth_error_map in hn. destruct (nth_error args narg) as [a0|] eqn:ha0; noconf hn.
  assert (eaa : ea a'.(aa_arg) = ea a0.(aa_arg)).
  { subst pre. apply (f_equal (fun l => nth_error l narg)) in epl.
    rw nth_error_app_lt in epl; [rw length_map; exact (nth_error_Some_length hn')|].
    rw !nth_error_map hn' ha0 in epl.
    cbn in epl. noconf epl. symmetry. assumption. }
  destruct hc as [hc|[a'' [ha hev]]].
  - exfalso. unfold is_constructor in hc. rw nth_error_map hn' in hc. cbn in hc.
    apply erase_isConstruct_app in hc. rw eaa (whne_isConstruct_erase _ _ wa) in hc.
    discriminate hc.
  - apply hev.
    destruct (spine_argument_typing ht ha0) as [hta hda].
    destruct (spine_argument_typing h hn') as [hta' _].
    refine (ih _ hta _ [] _ _ _ (eq_sym eaa) hta' ha).
    exists a0.(aa_sdom). split; [exact hda|constructor].
    exact (fix_spine_relevance ht h em hu ha0 hn' hr).
Qed.

Lemma whne_fix_irrel_stuck {Γ Γ' mfix idx args narg fn a T} :
  unfold_fix mfix idx = Some (narg, fn) -> nth_error args narg = Some a ->
  isSortRel a.(aa_sdom) Irrelevant ->
  Σ ;;; Γ |- mkApps (tFix mfix idx) args : T ->
  stuck_at Γ' (ea (mkApps (tFix mfix idx) args)).
Proof.
  intros hu hn hirr ht. refine (stuck_peel _). intros l v U v' ev h nv hs. exfalso.
  rw erase_mkApps in ev.
  destruct (mkApps_prefix_inv (ea (tFix mfix idx)) _ _ _ eq_refl ev) as [pre [ev' epl]].
  destruct (erase_fix_spine_inv v (erase_defs mfix) idx _ nv ev')
    as [mf [args' [[-> em] el]]].
  destruct (fix_step_cases hs) as [narg' [fn' [a' [[[hu' hn'] hr] _]]]].
  pose proof hu as hu0. apply erase_unfold_fix in hu0, hu'. rw em hu0 in hu'. noconf hu'.
  pose proof (fix_spine_relevance ht h em hu hn hn' hr) as hr'. congruence.
Qed.

(** * The rules of quotient eliminators *)

Lemma erase_const_spine_inv v c u l :
  spine_up_free v -> ea v = mkApps (tConst c u) l ->
  ∑ args, (v = mkApps (tConst c u) args) * (map erase_annot args = l).
Proof.
  revert v. induction l as [|x l ih] using rev_ind; intros v hs e.
  - destruct v; cbn in hs, e; try discriminate. noconf e.
    exists []. split; reflexivity.
  - rw mkApps_app in e. cbn in e. unfold mkApp in e.
    destruct v; cbn in hs, e; try discriminate. noconf e.
    match goal with |- context [tApp ?na ?sA ?sB ?A ?B ?f ?a] =>
      destruct (ih f hs ltac:(assumption)) as [args [-> ea']];
      exists (args ++ [mk_app_annot na sA sB A B a]) end.
    split.
    + rw mkApps_app. reflexivity.
    + rw map_app ea'. destruct x; cbn in *. subst. reflexivity.
Qed.

Definition quot_lift_step_property (j : normalization_judgment) : Type :=
  match j with
  | nj_step Γ t v => forall c u decl l, t = mkApps (tConst c u) l ->
      declared_constant Σ c decl -> decl.(cst_quot) = Some QuotLift -> #|l| <= 6 ->
      ∑ n1 n2 n3 n4 n5 n6, (l = [n1; n2; n3; n4; n5; n6]) *
        ((∑ mk u' decl' m1 m2 m3, declared_constant Σ mk decl' *
            (decl'.(cst_quot) = Some QuotMk) * (n6.(aa_arg) = mkApps (tConst mk u') [m1; m2; m3])) +
         ∑ q', whred1 Σ Γ n6.(aa_arg) q' * (ea q' = ea n6.(aa_arg) -> ea v = ea t))
  | _ => unit
  end.

Lemma quot_lift_step_property_holds j (h : normal_derivation Σ j) : quot_lift_step_property j.
Proof.
  induction h; cbn [quot_lift_step_property] in *; try exact tt;
    intros cq uq declq l hargs dc hk hl.
  all: try solve [exfalso; apply (f_equal head) in hargs; rw ?head_mkApps in hargs;
    cbn in hargs; discriminate hargs].
  - (* delta *) exfalso. destruct l as [|x l] using rev_ind.
    + cbn in hargs. noconf hargs.
      pose proof (PCUICDeepNormalDeterminism.quot_constant_body wfΣ dc hk) as hb.
      rw -(declared_constant_unique wfΣ dc d) in hb. congruence.
    + rw mkApps_app in hargs. discriminate hargs.
  - apply mkApps_notApp_inj in hargs as [he <-]; [| reflexivity | reflexivity].
    noconf he. exists n1, n2, n3, n4, n5, n6. split; [reflexivity|].
    left. exists mk, u', decl', mk1, mk2, mk3. split; [split|]; assumption.
  - apply mkApps_notApp_inj in hargs as [he <-]; [| reflexivity | reflexivity].
    noconf he. exists n1, n2, n3, n4, n5, n6. split; [reflexivity|].
    right. exists q'. split; [assumption|]. intro ee. cbn. unfold erase_annot. cbn.
    rw ee. reflexivity.
  - exfalso. apply mkApps_notApp_inj in hargs as [he <-]; [| reflexivity | reflexivity].
    noconf he. rw -(declared_constant_unique wfΣ dc d) in hk. congruence.
  - exfalso. apply mkApps_notApp_inj in hargs as [he <-]; [| reflexivity | reflexivity].
    noconf he. rw -(declared_constant_unique wfΣ dc d) in hk. congruence.
  - exfalso. destruct l as [|x l] using rev_ind; [discriminate hargs|clear IHl].
    rw mkApps_app in hargs. cbn in hargs. unfold mkApp in hargs. noconf hargs.
    rw length_app in hl. cbn in hl.
    destruct (IHh _ _ _ _ eq_refl dc hk ltac:(lia)) as [? [? [? [? [? [? [-> _]]]]]]].
    cbn in hl. lia.
Qed.

Lemma whne_quot_lift_stuck {Γ Γ' lift u decl n1 n2 n3 n4 n5 n6 T} :
  declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
  whne Σ Γ n6.(aa_arg) -> quot_mk_spineb Σ n6.(aa_arg) = false ->
  (forall T', Σ ;;; Γ |- n6.(aa_arg) : T' -> is_relevant typing Σ Γ T' ->
    stuck_at Γ' (ea n6.(aa_arg))) ->
  Σ ;;; Γ |- mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6] : T ->
  stuck_at Γ' (ea (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6])).
Proof.
  intros d hk wn hmk ih ht. refine (stuck_peel _). intros l v U v' ev h nv hs.
  rw erase_mkApps in ev.
  destruct (mkApps_prefix_inv (ea (tConst lift u)) _ _ _ eq_refl ev) as [pre [ev' epl]].
  destruct (erase_const_spine_inv v lift u _ nv ev')
    as [args [-> el]].
  assert (hl : #|args| <= 6).
  { apply (f_equal (@List.length _)) in el, epl. rw length_app in epl.
    rw length_map in el. cbn in epl. lia. }
  destruct (quot_lift_step_property_holds _ hs _ _ _ _ eq_refl d hk hl)
    as [m1 [m2 [m3 [m4 [m5 [m6 [-> hc]]]]]]].
  subst pre. cbn in epl. noconf epl.
  assert (e6 : ea m6.(aa_arg) = ea n6.(aa_arg)) by (symmetry; assumption).
  destruct hc as [[mk [u' [decl' [k1 [k2 [k3 [[dm hm] heq]]]]]]]|[q' [hq hev]]].
  - exfalso.
    assert (ht' : quot_mk_spineb Σ (ea n6.(aa_arg)) = true).
    { rw -e6 heq erase_mkApps. exact (PCUICDeepNormalDeterminism.quot_mk_spineb_true wfΣ dm hm). }
    rw erase_quot_mk_spineb in ht'; [exact (whne_spine_up_free _ _ wn)|]. congruence.
  - apply hev.
    destruct (spine_argument_typing (n := 5) ht eq_refl) as [hta hda].
    destruct (spine_argument_typing (n := 5) h eq_refl) as [hta' _].
    refine (ih _ hta _ [] _ _ _ (eq_sym e6) hta' hq).
    exists n6.(aa_sdom). split; [exact hda|constructor].
    exact (quot_lift_argument_relevant wfΣ hNorm hInj d hk ht).
Qed.

Lemma whne_quot_lift_irrel_stuck {Γ Γ' lift u decl n1 n2 n3 n4 n5 n6 T} :
  declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
  isSortRel n6.(aa_sdom) Irrelevant ->
  Σ ;;; Γ |- mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6] : T ->
  stuck_at Γ' (ea (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6])).
Proof.
  intros d hk hi ht. exfalso. exact (quot_lift_irrelevant_absurd wfΣ hNorm hInj d hk ht hi).
Qed.

(** A [Quot.ind] spine is a proof, so the stuck clause, which asks for a
    relevant type, holds vacuously. *)
Lemma quot_ind_relevant_absurd {Γ ind u decl n1 n2 n3 n4 n5 T} :
  declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
  Σ ;;; Γ |- mkApps (tConst ind u) [n1; n2; n3; n4; n5] : T ->
  is_relevant typing Σ Γ T -> False.
Proof.
  intros d hk ht [s [hs [hr]]].
  destruct (quot_ind_spine_irrelevant wfΣ hNorm hInj _ _ _ _ _ _ _ _ _ _ d hk ht)
    as [s' [hs' [hi]]].
  pose proof (sort_relevance_unique wfΣ hInj hNorm hs hs') as e. congruence.
Qed.


(** * Argument lists over related telescopes *)

(** Two instances whose computational forms agree are convertible. *)
Lemma type_sort_typing {Γ A n s s0} :
  normal_derivation Σ (nj_type Γ A n s) -> Σ ;;; Γ |- A : tSort s0 -> Σ ;;; Γ |- A : tSort s.
Proof.
  intros d h.
  exact (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads d s0 h).1.
Qed.

Lemma type_whnf_sort_typing {Γ A n s s0} :
  normal_derivation Σ (nj_type_whnf Γ A n s) -> Σ ;;; Γ |- A : tSort s0 -> Σ ;;; Γ |- A : tSort s.
Proof.
  intros d h.
  exact (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads d s0 h).1.
Qed.

Lemma computational_normal_conv {Γ Γ' a a' A A' n m nA nA' s s'} :
  normal_ctx_move Σ Γ' Γ ->
  Σ ;;; Γ |- a : A -> Σ ;;; Γ' |- a' : A' ->
  normal_derivation Σ (nj_type Γ A nA s) -> normal_derivation Σ (nj_normal Γ a n A nA s) ->
  normal_derivation Σ (nj_type Γ' A' nA' s') -> normal_derivation Σ (nj_normal Γ' a' m A' nA' s') ->
  normal_form_eqb Σ n m = true ->
  convSpec0 typing Σ Γ  a a' A.
Proof.
  intros mv ha ha' dA da dA' da' e.
  destruct (annotated_typing_boundary ha) as [s0 hA].
  destruct (annotated_typing_boundary ha') as [s0' hA'].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads dA s0 hA) as [tA _].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads dA' s0' hA') as [tA' _].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads da tA ha) as ca.
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads da' tA' ha') as ca'.
  pose proof (normal_derivation_comparison_sound wfΣ hNorm hInj _ ca) as cmp. cbn in cmp.
  pose proof (normal_ctx_move_sym (typing_wf_local ha) mv) as mv'.
  refine (cmp Γ Γ' a a' A A' m nA nA' s s' A _ ca ca' e ha).
  exists Γ'. exact (mv', (normal_ctx_data_eq_refl, typing_wf_local ha')).
Qed.

(** Two neutral forms compared equal are convertible, at the left type. *)
Lemma computational_neutral_conv {Γ Γ' t u n m A B s s' T U} :
  normal_ctx_move Σ Γ' Γ ->
  Σ ;;; Γ |- t : T -> Σ ;;; Γ' |- u : U ->
  normal_derivation Σ (nj_neutral Γ t n A s) ->
  normal_derivation Σ (nj_neutral Γ' u m B s') ->
  normal_form_eqb Σ n m = true ->
  convSpec0 typing Σ Γ  t u A.
Proof.
  intros mv ht hu dt du e.
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads dt _ ht) as [_ [_ ct]].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads du _ hu) as [_ [_ cu]].
  pose proof (normal_derivation_comparison_sound wfΣ hNorm hInj _ ct) as cmp. cbn in cmp.
  pose proof (normal_ctx_move_sym (typing_wf_local ht) mv) as mv'.
  refine (cmp Γ Γ' t u A B s s' m _ ct cu e).
  exists Γ'. exact (mv', (normal_ctx_data_eq_refl, typing_wf_local hu)).
Qed.


(** Completeness: convertible terms have equal computational forms. *)
Lemma conv_computational_normal_eq {Γ Γ' a a' A A' n m nA nA' s s' T} :
  normal_ctx_move Σ Γ' Γ ->
  Σ ;;; Γ |- a : A -> Σ ;;; Γ' |- a' : A' ->
  normal_derivation Σ (nj_type Γ A nA s) -> normal_derivation Σ (nj_normal Γ a n A nA s) ->
  normal_derivation Σ (nj_type Γ' A' nA' s') -> normal_derivation Σ (nj_normal Γ' a' m A' nA' s') ->
  convSpec0 typing Σ Γ  a a' T ->
  normal_form_eqb Σ n m = true.
Proof.
  intros mv ha ha' dA da dA' da' cv.
  destruct (annotated_typing_boundary ha) as [s0 hA].
  destruct (annotated_typing_boundary ha') as [s0' hA'].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads dA s0 hA) as [tA _].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads dA' s0' hA') as [tA' _].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads da tA ha) as ca.
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads da' tA' ha') as ca'.
  pose proof (normal_ctx_move_sym (typing_wf_local ha) mv) as mv'.
  destruct (joint_comparison_induction wfΣ hNorm hInj headInjectivity (S (PCUICNormalRenaming.nf_size n)))
    as [_ [terms _]].
  refine (terms n ltac:(lia) Γ Γ' a a' A A' m nA nA' s s' T _ ca ca' cv).
  exists Γ'. exact (mv', (normal_ctx_data_eq_refl, typing_wf_local ha')).
Qed.

Lemma args_nil_erasure {Γ} : erasure_property (nj_args Γ [] [] nfNil).
Proof.
  cbn. intros Γ' args' Δ' m _ ea' _ _ tr dm.
  depelim tr. depelim ea'. depelim dm. reflexivity.
Qed.

Lemma args_ass_erasure {Γ na s A a args Δ nA na' nargs} :
  normal_derivation Σ (nj_type Γ A nA s) ->
  normal_derivation Σ (nj_normal Γ a na' A nA s) ->
  erasure_property (nj_normal Γ a na' A nA s) ->
  erasure_property (nj_args Γ args (subst_telescope [a] 0 Δ) nargs) ->
  erasure_property (nj_args Γ (a :: args) (vass na s A :: Δ) (nfCons na' nargs)).
Proof.
  intros dA da iha iht. cbn in iha, iht |- *.
  intros Γ' args' Δ' m em eargs ci ci' tr dm.
  depelim tr. destruct args' as [|a' args']; [depelim eargs|].
  depelim eargs.
  depelim ci. depelim ci'. depelim dm.
  lazymatch goal with
  | ha : Σ ;;; Γ |- a : _, ha' : Σ ;;; Γ' |- a' : _,
    tA : Σ ;;; Γ |- A : tSort s, tA' : Σ ;;; Γ' |- ?A1 : tSort _,
    dB : normal_derivation Σ (nj_type Γ' ?A1 ?nB _),
    db : normal_derivation Σ (nj_normal Γ' _ ?nb _ _ _),
    dt : normal_derivation Σ (nj_args Γ' _ ?Dt ?mt),
    hag : args_agree Γ a a' |- _ =>
    assert (eh : normal_form_eqb Σ na' nb = true);
    [ destruct hag as [eh|[T cvT]];
      [ exact (iha Γ' a' nb _ _ _ em eh tA tA' ha ha' ltac:(assumption) (inl db))
      | exact (conv_computational_normal_eq em.1 ha ha' dA da dB db cvT) ]
    |];
    pose proof (computational_normal_conv em.1 ha ha' dA da dB db eh) as cv;
    cbn [normal_form_eqb]; rw eh;
    refine (iht Γ' args' Dt mt em _ _ _ _ dt); eauto
  end.
Qed.

Lemma args_def_erasure {Γ na s b A args Δ nargs} :
  erasure_property (nj_args Γ args (subst_telescope [b] 0 Δ) nargs) ->
  erasure_property (nj_args Γ args (vdef na s b A :: Δ) nargs).
Proof.
  intros iht. cbn in iht |- *.
  intros Γ' args' Δ' m em eargs ci ci' tr dm.
  depelim tr. depelim ci. depelim ci'. depelim dm.
  exact (iht Γ' args' _ m em eargs ci ci' tr dm).
Qed.

(** A telescope is related to itself under two convertible substitutions. *)
Lemma tel_rel_conv_subslet {Γ Γ'} (mv : normal_ctx_move Σ Γ' Γ) (tel : context) :
  forall Δ ss ss',
  wf_local Σ (Γ ,,, Δ ,,, List.rev tel) ->
  conv_subslet (Σ := Σ) Γ ss ss' Δ ->
  tel_rel Γ Γ' (subst_telescope ss 0 tel) (subst_telescope ss' 0 tel).
Proof.
  induction tel as [|[na [b|] T sd] tel ih]; intros Δ ss ss' hw hsub.
  - cbn. constructor.
  - rw !subst_telescope_cons. cbn.
    cbn in hw. rw /app_context -app_assoc in hw.
    assert (hwhead : wf_local Σ (Γ ,,, Δ ,, vdef na sd b T))
      by exact (All_local_env_app_inv hw).1.
    destruct (All_local_env_tip hwhead) as [hwΔ hj].
    pose proof (All_local_env_app_inv hwΔ).1 as wfΓ.
    pose proof (unlift_TermTyp hj) as hb. pose proof (unlift_TypUniv hj) as hT.
    pose proof (substitution (Δ := []) (conv_subslet_left hsub) hb) as hbs. cbn in hbs.
    pose proof (substitution (Δ := []) (conv_subslet_right hsub) hb) as hbs'. cbn in hbs'.
    pose proof (typing_subst_congr_list (wfΣ := wfΣ) wfΓ hsub hb) as cb.
    constructor.
    rw -!(subst_app_telescope [_] _ 0 tel).
    exact (ih (Δ ,, vdef na sd b T) _ _ hw (conv_subslet_def _ _ _ _ _ _ _ _ hsub hbs hbs' cb)).
  - rw !subst_telescope_cons. cbn.
    cbn in hw. rw /app_context -app_assoc in hw.
    assert (hwhead : wf_local Σ (Γ ,,, Δ ,, vass na sd T))
      by exact (All_local_env_app_inv hw).1.
    destruct (All_local_env_tip hwhead) as [hwΔ hj].
    pose proof (All_local_env_app_inv hwΔ).1 as wfΓ.
    pose proof (unlift_TypUniv hj) as hT.
    pose proof (typing_subst_congr_list (wfΣ := wfΣ) wfΓ hsub hT) as cT. cbn in cT.
    constructor; [exact (chain_cons (existT _ sd cT) (chain_nil _ _ _))|].
    intros a a' ha ha' cv.
    rw -!(subst_app_telescope [_] _ 0 tel).
    refine (ih (Δ ,, vass na sd T) _ _ hw (conv_subslet_ass _ _ _ _ _ _ _ _ _ hsub ha _ cv)).
    exact (normal_ctx_move_typing wfΣ (normal_ctx_move_sym (typing_wf_local ha) mv) ha').
Qed.

(** A declared telescope at two convertible universe instances, under two
    convertible substitutions, is related to itself. *)
Lemma tel_rel_instances {c decl u v}
  (look : lookup_env Σ.1 c = Some decl)
  (cu : consistent_instance_ext Σ (universes_decl_of_decl decl) u)
  (cv : consistent_instance_ext Σ (universes_decl_of_decl decl) v)
  (hcmp : cmp_universe_instance (eq_universe Σ ) u v)
  {Γ Γ'} (mv : normal_ctx_move Σ Γ' Γ) (wfΓ : wf_local Σ Γ) (tel : context) :
  forall Δ ss ss',
  wf_local (Σ.1, universes_decl_of_decl decl) (Δ ,,, List.rev tel) ->
  conv_subslet2 (Σ := Σ) Γ ss ss' Δ@[u] Δ@[v] ->
  tel_rel Γ Γ' (subst_telescope ss 0 tel@[u]) (subst_telescope ss' 0 tel@[v]).
Proof.
  induction tel as [|d tel0 ih]; intros Δ s s' hwd hsub.
  - cbn. constructor.
  - assert (hwd' : wf_local (Σ.1, universes_decl_of_decl decl)
              ((Δ ,, d) ,,, List.rev tel0)).
    { cbn in hwd. rw -app_assoc in hwd. exact hwd. }
    pose proof (hwΔd := (All_local_env_app_inv hwd').1).
    destruct (All_local_env_tip hwΔd) as [hwΔ hjd].
    destruct (ctx_instances_cc look hwΔ cv cu ltac:(now symmetry) wfΓ) as [wv ccv].
    pose proof (hcl := wf_local_closed_context wfΓ).
    pose proof (hsl := conv_subslet2_left hsub).
    pose proof (hsr := conv_subslet2_right hsub).
    rw !subst_instance_context_cons !subst_telescope_cons.
    destruct d as [na [b|] ty sd]; cbn in hjd |- *.
    + destruct hjd as [hb (s0 & hty & [[es rel]])]. cbn in hb, hty, es. subst s0.
      assert (cbd : convSpec0 typing Σ Γ  (subst0 s b@[u])
                      (subst0 s' b@[v]) (subst0 s ty@[u])).
      { eapply conv_Trans; [exact hcl| |].
        - exact (subst_instance_conv_decl look hb cu cv hcmp wfΓ hsl).
        - exact (typing_subst_congr_list2 wfΓ wv ccv hsub
                   (decl_term_at_left look hb hty cu cv hcmp wfΓ)). }
      assert (hbu : Σ ;;; Γ |- subst0 s b@[u] : subst0 s ty@[u])
        by exact (substitution (Δ := []) hsl (conv_boundary_decl_typing look hb cu wfΓ)).
      assert (hbv : Σ ;;; Γ |- subst0 s' b@[v] : subst0 s' ty@[v])
        by exact (substitution (Δ := []) hsr (conv_boundary_decl_typing look hb cv wfΓ)).
      assert (hsub' : conv_subslet2 (Σ := Σ) Γ
                (subst0 s b@[u] :: s) (subst0 s' b@[v] :: s')
                ((Δ ,, vdef na sd b ty)@[u]) ((Δ ,, vdef na sd b ty)@[v])).
      { rw !subst_instance_context_cons. cbn.
        exact (conv_subslet2_def Γ _ _ _ _ na na _ _ _ _ _ _ hsub hbu hbv cbd). }
      constructor.
      rw -(subst_app_telescope [subst0 s b@[u]] s 0 tel0@[u]).
      rw -(subst_app_telescope [subst0 s' b@[v]] s' 0 tel0@[v]).
      exact (ih (Δ ,, vdef na sd b ty) _ _ hwd' hsub').
    + destruct hjd as [_ (s0 & hty & [[es rel]])]. cbn in hty, es. subst s0.
      assert (cty : convSpec0 typing Σ Γ  (subst0 s ty@[u])
                      (subst0 s' ty@[v]) (subst0 s (tSort sd@[u]))).
      { eapply conv_Trans; [exact hcl| |].
        - exact (subst_instance_conv_decl look hty cu cv hcmp wfΓ hsl).
        - exact (typing_subst_congr_list2 wfΓ wv ccv hsub
                   (decl_type_at_left look hty cu cv hcmp wfΓ)). }
      cbn in cty.
      assert (htyv' : Σ ;;; Γ |- subst0 s' ty@[v] : tSort sd@[u]).
      { eapply type_Conv with (A := tSort sd@[v]) (s := Sort.super sd@[u]).
        - pose proof (h := substitution (Δ := []) hsr
                             (conv_boundary_decl_typing look hty cv wfΓ)).
          cbn in h. exact h.
        - apply type_Sort; [exact wfΓ|exact (wfsort_decl look hty cu)].
        - apply conv_Sort;
            [exact wfΓ|exact (wfsort_decl look hty cv)
            |exact (wfsort_decl look hty cu)|].
          symmetry. exact (sort_decl hcmp). }
      constructor; [exact (chain_cons (existT _ sd@[u] cty) (chain_nil _ _ _))|].
      intros a a' ha ha' cva.
      assert (hiv : Σ ;;; Γ |- a' : subst0 s' ty@[v]).
      { exact (normal_ctx_move_typing wfΣ (normal_ctx_move_sym wfΓ mv) ha'). }
      assert (hsub' : conv_subslet2 (Σ := Σ) Γ (a :: s) (a' :: s')
                ((Δ ,, vass na sd ty)@[u]) ((Δ ,, vass na sd ty)@[v])).
      { rw !subst_instance_context_cons. cbn.
        exact (conv_subslet2_ass Γ _ _ _ _ na na _ _ _ _ a a' hsub ha hiv cva). }
      rw -(subst_app_telescope [a] s 0 tel0@[u]).
      rw -(subst_app_telescope [a'] s' 0 tel0@[v]).
      exact (ih (Δ ,, vass na sd ty) _ _ hwd' hsub').
Qed.

(** ** Two irrelevant matches of equal erasure

    Equal parameter forms make the parameters convertible, so the branch
    contexts the two matches compare in are convertible over the source
    context; the move between the sources extends to them. *)
Lemma normal_ctx_transport_app {Δ Γ} Θ :
  normal_ctx_transport Σ Δ Γ -> normal_ctx_transport Σ (Δ ,,, Θ) (Γ ,,, Θ).
Proof.
  intros [w [t c]]. split; [|split]; intros *; rw -!app_context_assoc; auto.
Qed.



Lemma normal_ctx_shape_of_bodies {Δ Γ} : erase_bodies Δ = erase_bodies Γ -> normal_ctx_shape Δ Γ.
Proof.
  induction Δ as [|[na b ty s] Δ IH] in Γ |- *; destruct Γ as [|[na' b' ty' s'] Γ];
    cbn; intro e; try discriminate; constructor.
  - injection e as eb _. cbn in eb.
    destruct b, b'; cbn in *; try discriminate; split; congruence.
  - injection e as _ e. exact (IH _ e).
Qed.

Lemma normal_ctx_shape_of_erase {Δ Γ} : erase_context Δ = erase_context Γ -> normal_ctx_shape Δ Γ.
Proof. intro e. exact (normal_ctx_shape_of_bodies (erase_bodies_of_context e)). Qed.

Lemma irrel_case_move {Γ Γ' ci p p' c c' brs brs' T T'}
    (d : irrelevant_case_data Σ Γ ci p c brs) (d' : irrelevant_case_data Σ Γ' ci p' c' brs') {np np'} :
  erasure_move Γ Γ' -> ea (tCase ci p c brs) = ea (tCase ci p' c' brs') ->
  Σ ;;; Γ |- tCase ci p c brs : T -> Σ ;;; Γ' |- tCase ci p' c' brs' : T' ->
  normal_derivation Σ (nj_args Γ (p.(pparams) ++ p.(pindices))
    (List.rev (ind_telescope d.(ic_mdecl) d.(ic_idecl) p.(puinst))) np) ->
  erasure_property (nj_args Γ (p.(pparams) ++ p.(pindices))
    (List.rev (ind_telescope d.(ic_mdecl) d.(ic_idecl) p.(puinst))) np) ->
  normal_derivation Σ (nj_args Γ' (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope d'.(ic_mdecl) d'.(ic_idecl) p'.(puinst))) np') ->
  erasure_move (ic_context d) (ic_context d') ×
  (ea (ic_left d) = ea (ic_left d')) × (ea (ic_right d) = ea (ic_right d')) ×
  (ic_cdecl d' = ic_cdecl d).
Proof.
  intros em e ht ht' hargs ih hargs'.
  destruct (ComputationalComparison.comp_irrelevant_iota_guard_sorts wfΣ d ht)
    as [hw _].
  destruct (ComputationalComparison.comp_irrelevant_iota_guard_sorts wfΣ d' ht')
    as [hw' _].
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts ht)
    as [ps [md0 [id0 [hd0 [_ [hc [hside _]]]]]]].
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts ht')
    as [ps' [md0' [id0' [hd0' [_ [hc' [hside' _]]]]]]].
  destruct d as [md id cd br hd hrel hel hone hbr hcons hbc].
  destruct d' as [md' id' cd' br' hd' hrel' hel' hone' hbr' hcons' hbc'].
  unfold ic_context, ic_left, ic_right in *; cbn [ic_mdecl ic_idecl ic_cdecl ic_branch] in *.
  assert (md' = md × id' = id) as [-> ->].
  { pose proof hd as hg. pose proof hd' as hg'.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    destruct (declared_inductive_inj hg' hg) as [-> ->]. now split. }
  assert (md0 = md × id0 = id) as [-> ->].
  { pose proof hd as hg. pose proof hd0 as hg'.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    destruct (declared_inductive_inj hg' hg) as [-> ->]. now split. }
  assert (md0' = md × id0' = id) as [-> ->].
  { pose proof hd as hg. pose proof hd0' as hg'.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    destruct (declared_inductive_inj hg' hg) as [-> ->]. now split. }
  rw hone in hone'. injection hone' as <-.
  rw !erase_case in e. subst brs brs'. cbn [map] in e.
  assert (ep : erase_predicate p = erase_predicate p') by congruence.
  assert (ec : ea c = ea c') by congruence.
  assert (ebr : erase_branch br = erase_branch br') by congruence.
  destruct (erase_predicate_parts p p' ep) as [eu [epars [eidx [ectx eret]]]].
  destruct hside as [eqnp wfpred cu wfpctx convpctx _ _ indinst _ _ eind esrt].
  destruct hside' as [eqnp' wfpred' cu' wfpctx' convpctx' _ _ indinst' _ _ eind' esrt'].
  pose proof (wfΓ := typing_wf_local hc).
  pose proof (wfΓ' := typing_wf_local hc').
  destruct (conv_boundary_ind_telescope wfΓ hd cu) as [hwtel _].
  destruct (conv_boundary_ind_telescope wfΓ' hd cu') as [hwtel' _].
  (* Equal parameter forms *)
  assert (etel : tel_rel Γ Γ' (List.rev (ind_telescope md id p.(puinst)))
                   (List.rev (ind_telescope md id p'.(puinst)))).
  { rw -eu. pose proof (tel_rel_conv_subslet em.1 (List.rev (ind_telescope md id p.(puinst))) [] [] [])
      as h. rw !subst_telescope_empty in h. apply h; [|constructor].
    rw List.rev_involutive. exact hwtel. }
  assert (eargs : map ea (p.(pparams) ++ p.(pindices)) = map ea (p'.(pparams) ++ p'.(pindices)))
    by now rw !map_app epars eidx.
  pose proof (ComputationalCertification.certification_args_typing_of_ctx_inst wfΣ hwtel indinst) as cti.
  pose proof (ComputationalCertification.certification_args_typing_of_ctx_inst wfΣ hwtel' indinst') as cti'.
  pose proof (ih Γ' _ _ np' em (args_agree_of_erase eargs) cti cti' etel hargs') as enp.
  (* Convertible parameters *)
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads hargs cti) as ca.
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads hargs' cti') as ca'.
  pose proof (normal_derivation_comparison_sound wfΣ hNorm hInj _ ca) as cmp. cbn in cmp.
  pose proof (deep_args_sound_pairwise Σ Γ Γ' _ _ _ _ np np' ca ca' enp cmp) as hpairs.
  pose proof (mvs := normal_ctx_move_sym wfΓ em.1).
  assert (hbr : normal_ctx_bridge Σ Γ Γ')
    by (exists Γ'; exact (mvs, (normal_ctx_data_eq_refl, wfΓ'))).
  pose proof (conv_ctx_inst_typed_of_sound_arg_pairs wfΣ Γ Γ' _ _ _ hbr indinst hpairs) as hcum.
  assert (hnp : context_assumptions (ind_params md) = #|p.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 hd)).
    symmetry. exact (proj1 wfpred). }
  assert (hnp' : context_assumptions (ind_params md) = #|p'.(pparams)|).
  { rw -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 hd)).
    symmetry. exact (proj1 wfpred'). }
  assert (hi : cmp_universe_instance (eq_universe Σ ) p.(puinst) p.(puinst))
    by (apply cmp_universe_instance_refl; intro x; reflexivity).
  destruct (alpha_case_params_conv_subslet (wfΣ := wfΣ) wfΓ hd cu cu hi hnp hnp' hcum)
    as [sp [sp' [hsp [hsp' hsub]]]].
  (* Convertible branch contexts *)
  assert (hdc : declared_constructor Σ (ci.(ci_ind), 0) md id cd)
    by (split; [exact hd|rw hone; reflexivity]).
  rw !case_branch_type_fst !(case_branch_context_eq (ci := ci.(ci_ind))) in hw, hw' |- *;
    try first [exact hbc|exact hbc'].
  pose proof (hwT := em.1.2.1.1 _ hw').
  rewrite /inst_case_branch_context -eu in hwT |- *.
  pose proof (cc := alpha_branch_ctx_cc_names (wfΣ := wfΣ) wfΓ hdc cu cu hi hnp hnp' hsp hsp' hsub
    hbc hbc' hw hwT).
  split; [split|split; [|split]].
  - split; [|split; [|split]].
    + refine (normal_ctx_transport_trans (normal_ctx_transport_app _ em.1.1) _).
      exact (normal_ctx_transport_conv_ctx wfΣ (PCUICContextConversionTyp.conv_ctx_sym (wfΣ := wfΣ) hw hwT cc) hwT).
    + refine (normal_ctx_transport_trans _ (normal_ctx_transport_app _ em.1.2.1)).
      exact (normal_ctx_transport_conv_ctx wfΣ cc hw).
    + rewrite /inst_case_branch_context -eu in hw'. exact hw'.
    + apply normal_ctx_shape_of_bodies. unfold erase_branch in ebr. injection ebr as ebc _.
      rw !erase_bodies_app em.2. f_equal. apply erase_bodies_of_context.
      rw !erase_inst_case_context eu epars ebc. reflexivity.
  - unfold erase_branch in ebr. injection ebr as ebc _.
    rw !erase_bodies_app em.2. f_equal. apply erase_bodies_of_context.
    rw !erase_inst_case_context eu epars ebc. reflexivity.
  - exact (erase_ic_left_congr ci md id p p' br br' cd _ _ c c' ep ebr eidx ec).
  - exact (erase_ic_right_congr ci md id p p' br br' cd ep ebr).
  - reflexivity.
Qed.

(** A match on an irrelevant singleton whose guard fails does not step on the
    other side: the other side's iota would carry a guard that holds, and the
    guard transports along the moved branch context. *)
Lemma whne_case_irrel_stuck {Γ Γ' ci p c brs T} (d : irrelevant_case_data Σ Γ ci p c brs)
    {nl nr np} :
  erasure_move Γ Γ' -> Σ ;;; Γ |- tCase ci p c brs : T ->
  normal_derivation Σ (nj_type (ic_context d) (ic_left d) nl p.(psort)) ->
  erasure_property (nj_type (ic_context d) (ic_left d) nl p.(psort)) ->
  normal_derivation Σ (nj_type (ic_context d) (ic_right d) nr p.(psort)) ->
  erasure_property (nj_type (ic_context d) (ic_right d) nr p.(psort)) ->
  normal_case_guard Σ (ic_cdecl d) nl nr = false ->
  normal_derivation Σ (nj_args Γ (p.(pparams) ++ p.(pindices))
    (List.rev (ind_telescope d.(ic_mdecl) d.(ic_idecl) p.(puinst))) np) ->
  erasure_property (nj_args Γ (p.(pparams) ++ p.(pindices))
    (List.rev (ind_telescope d.(ic_mdecl) d.(ic_idecl) p.(puinst))) np) ->
  stuck_at Γ' (ea (tCase ci p c brs)).
Proof.
  intros em ht dl ihl dr ihr hg da iha. apply stuck_atom; [reflexivity|]. intros v U v' ev h nv hs.
  destruct v; cbn in nv; try (cbn in ev; discriminate); try contradiction.
  pose proof ev as ev0. cbn in ev. noconf ev.
  depelim hs; try head_absurd; exfalso.
  { pose proof (ic_declared d) as dg. pose proof (ic_relevance d) as hirr.
    pose proof d0 as dg'.
    unshelve eapply declared_inductive_to_gen in dg, dg'; tea.
    destruct (declared_inductive_inj dg dg') as [-> ->]. congruence. }
  { destruct (irrel_case_move d d0 em ev0 ht h da iha hs3) as [em' [el [er ecd]]].
    destruct (ComputationalComparison.comp_irrelevant_iota_guard_sorts wfΣ d ht)
      as [hw [tl tr]].
    destruct (ComputationalComparison.comp_irrelevant_iota_guard_sorts wfΣ d0 h)
      as [hw' [tl' tr']].
    pose proof (ihl _ _ _ _ _ _ em' el tl tl' (inl hs1)) as eql.
    pose proof (ihr _ _ _ _ _ _ em' er tr tr' (inl hs2)) as eqr.
    pose proof (computational_type_el_chain em'.1 tl tl' dl hs1 eql) as chl.
    pose proof (computational_type_el_chain em'.1 tr tr' dr hs2 eqr) as chr.
    destruct (case_guard_conversion wfΣ hNorm hInj headInjectivity d0 h hs1 hs2 e)
      as [hf hc].
    pose proof (normal_ctx_move_conv wfΣ (normal_ctx_move_sym hw em'.1) hc) as hc'.
    rw ecd in hf.
    pose proof (case_guard_transport wfΣ hNorm hInj headInjectivity
      (chain_sym chl) (chain_sym chr) tl tr hc' dl dr hf) as hg2.
    congruence. }
  { pose proof (ic_declared d) as dg. pose proof (ic_relevance d) as hirr.
    pose proof d0 as dg'.
    unshelve eapply declared_inductive_to_gen in dg, dg'; tea.
    destruct (declared_inductive_inj dg dg') as [-> ->]. congruence. }
Qed.

(** ** Contexts

    Two local contexts of equal erasure and equal declaration sorts, both
    well formed over moved contexts: the context forms agree strictly and
    the move extends to them.  The conversions the move needs come from the
    agreeing forms themselves, so callers supply no conversion. *)

Lemma bridge_of_move {Γ Γ'} : normal_ctx_move Σ Γ Γ' -> wf_local Σ Γ' -> normal_ctx_bridge Σ Γ Γ'.
Proof. intros mv w. exists Γ'. exact (mv, (normal_ctx_data_eq_refl, w)). Qed.

Lemma context_type_strict {Γ Γ' A A' nA nA' s} :
  erasure_move Γ Γ' -> ea A = ea A' ->
  Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ' |- A' : tSort s ->
  normal_derivation Σ (nj_type Γ A nA s) -> erasure_property (nj_type Γ A nA s) ->
  normal_derivation Σ (nj_type Γ' A' nA' s) ->
  normal_form_eqb Σ nA nA' = true.
Proof.
  intros em e tA tA' d ih d'.
  pose proof (ih _ _ _ _ _ _ em e tA tA' (inl d')) as el.
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads d s tA) as [_ cA].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads d' s tA') as [_ cA'].
  exact (el_eqb_strict_at_sort cA cA' (normal_sort_eqb_refl _ _) el).
Qed.

Lemma context_type_conv {Γ Γ' A A' nA nA' s} :
  normal_ctx_move Σ Γ' Γ -> wf_local Σ Γ ->
  Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ' |- A' : tSort s ->
  normal_derivation Σ (nj_type Γ A nA s) -> normal_derivation Σ (nj_type Γ' A' nA' s) ->
  normal_form_eqb Σ nA nA' = true ->
  convSpec0 typing Σ Γ'  A' A (tSort s).
Proof.
  intros mv w tA tA' d d' e.
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads d s tA) as [_ cA].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads d' s tA') as [_ cA'].
  exact ((normal_derivation_comparison_sound wfΣ hNorm hInj _ cA').1 _ _ _ _ _ _ _
    (bridge_of_move mv w) cA' cA (normal_form_eqb_sym _ _ _ e)).
Qed.

Lemma context_body_conv {Γ Γ' A A' b b' nA nA' nb nb' s} :
  normal_ctx_move Σ Γ' Γ -> wf_local Σ Γ ->
  Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ' |- A' : tSort s ->
  Σ ;;; Γ |- b : A -> Σ ;;; Γ' |- b' : A' ->
  normal_derivation Σ (nj_normal Γ b nb A nA s) ->
  normal_derivation Σ (nj_normal Γ' b' nb' A' nA' s) ->
  normal_form_eqb Σ nb nb' = true ->
  convSpec0 typing Σ Γ'  b' b A'.
Proof.
  intros mv w tA tA' tb tb' d d' e.
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads d tA tb) as cb.
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads d' tA' tb') as cb'.
  exact ((normal_derivation_comparison_sound wfΣ hNorm hInj _ cb') _ _ _ _ _ _ _ _ _ _ _ _
    (bridge_of_move mv w) cb' cb (normal_form_eqb_sym _ _ _ e) tb').
Qed.

Lemma context_nil_erasure {Γ} : erasure_property (nj_context Γ [] nfNil).
Proof.
  intros Γ' Δ' m em e es hw hw' d'.
  destruct Δ' as [|d Δ']; [|discriminate es].
  depelim d'. split; [reflexivity|exact em].
Qed.

Lemma context_assum_erasure {Γ Δ na s A nΔ nA} :
  isSortRel s na.(binder_relevance) ->
  normal_derivation Σ (nj_context Γ Δ nΔ) -> erasure_property (nj_context Γ Δ nΔ) ->
  normal_derivation Σ (nj_type (Γ ,,, Δ) A nA s) -> erasure_property (nj_type (Γ ,,, Δ) A nA s) ->
  erasure_property (nj_context Γ (vass na s A :: Δ)
    (nfCons (nfAssum na.(binder_relevance) s nA) nΔ)).
Proof.
  intros hs dΔ ihΔ dA ihA Γ' Δ' m em e es hw hw' d'.
  destruct Δ' as [|[na' [b'|] A' s'] Δ']; [discriminate es| |].
  { rw !erase_context_cons in e. unfold map_decl_su in e; cbn in e. discriminate e. }
  cbn in es. injection es as <- es.
  depelim d'.
  rw !erase_context_cons in e. pose proof e as e'. injection e' as en eA eΔ.
  cbn in hw, hw'.
  destruct (ihΔ _ _ _ em eΔ es (All_local_env_tip hw).1 (All_local_env_tip hw').1 d'1)
    as [eqΔ emΔ].
  pose proof (unlift_TypUniv (All_local_env_tip hw).2) as tA.
  pose proof (unlift_TypUniv (All_local_env_tip hw').2) as tA'.
  cbn in tA, tA'.
  pose proof (context_type_strict emΔ eA tA tA' dA ihA d'2) as eqA.
  split.
  - cbn [normal_form_eqb]. rw en normal_sort_eqb_refl eqb_refl eqA eqΔ. reflexivity.
  - split; [|rw !erase_bodies_app em.2; f_equal; apply erase_bodies_of_context;
      rw !erase_context_cons e; reflexivity].
    refine (normal_ctx_move_vass_chain wfΣ emΔ.1 hw' hw _).
    refine (chain_cons (existT _ s _) (chain_nil _ _ _)).
    exact (context_type_conv emΔ.1 (All_local_env_tip hw).1 tA tA' dA d'2 eqA).
Qed.

Lemma context_def_erasure {Γ Δ na s b A nΔ nA nb} :
  isSortRel s na.(binder_relevance) ->
  normal_derivation Σ (nj_context Γ Δ nΔ) -> erasure_property (nj_context Γ Δ nΔ) ->
  normal_derivation Σ (nj_type (Γ ,,, Δ) A nA s) -> erasure_property (nj_type (Γ ,,, Δ) A nA s) ->
  normal_derivation Σ (nj_normal (Γ ,,, Δ) b nb A nA s) ->
  erasure_property (nj_normal (Γ ,,, Δ) b nb A nA s) ->
  erasure_property (nj_context Γ (vdef na s b A :: Δ)
    (nfCons (nfDef na.(binder_relevance) s nA nb) nΔ)).
Proof.
  intros hs dΔ ihΔ dA ihA db ihb Γ' Δ' m em e es hw hw' d'.
  destruct Δ' as [|[na' [b'|] A' s'] Δ']; [discriminate es| |].
  2:{ rw !erase_context_cons in e. unfold map_decl_su in e; cbn in e. discriminate e. }
  cbn in es. injection es as <- es.
  depelim d'.
  rw !erase_context_cons in e. pose proof e as e'. injection e' as en eb eA eΔ.
  cbn in hw, hw'.
  destruct (ihΔ _ _ _ em eΔ es (All_local_env_tip hw).1 (All_local_env_tip hw').1 d'1)
    as [eqΔ emΔ].
  pose proof (wΔ := (All_local_env_tip hw).1).
  pose proof (unlift_TypUniv (All_local_env_tip hw).2) as tA.
  pose proof (unlift_TypUniv (All_local_env_tip hw').2) as tA'.
  pose proof (unlift_TermTyp (All_local_env_tip hw).2) as tb.
  pose proof (unlift_TermTyp (All_local_env_tip hw').2) as tb'.
  cbn in tA, tA', tb, tb'.
  pose proof (context_type_strict emΔ eA tA tA' dA ihA d'2) as eqA.
  pose proof (cA := context_type_conv emΔ.1 wΔ tA tA' dA d'2 eqA).
  assert (ch : Chain Σ (Γ ,,, Δ) A A').
  { apply chain_sym. refine (chain_cons (existT _ s _) (chain_nil _ _ _)).
    exact (normal_ctx_move_conv wfΣ (normal_ctx_move_sym wΔ emΔ.1) cA). }
  pose proof (ihb _ _ _ _ _ _ emΔ eb tA tA' tb tb' ch (inl d'3)) as eqb0.
  split.
  - cbn [normal_form_eqb]. rw en normal_sort_eqb_refl eqb_refl eqA eqb0 eqΔ. reflexivity.
  - split; [|rw !erase_bodies_app em.2; f_equal; apply erase_bodies_of_context;
      rw !erase_context_cons e; reflexivity].
    refine (normal_ctx_move_vdef wfΣ emΔ.1 hw' hw _ _ cA _).
    + rw en. reflexivity.
    + exact (context_body_conv emΔ.1 wΔ tA tA' tb tb' db d'3 eqb0).
    + exact (normal_ctx_move_typing wfΣ emΔ.1 tA).
Qed.

(** ** Primitive array values *)

Lemma prims_nil_erasure {Γ A nA s} : erasure_property (nj_prims Γ A nA s [] nfNil).
Proof.
  intros Γ' B mB s' vs' m em e tA tB hv hv' ch d'.
  destruct vs'; [|discriminate e]. depelim d'. reflexivity.
Qed.

Lemma prims_cons_erasure {Γ A nA s v vs nv nvs} :
  normal_derivation Σ (nj_normal Γ v nv A nA s) -> erasure_property (nj_normal Γ v nv A nA s) ->
  normal_derivation Σ (nj_prims Γ A nA s vs nvs) -> erasure_property (nj_prims Γ A nA s vs nvs) ->
  erasure_property (nj_prims Γ A nA s (v :: vs) (nfCons nv nvs)).
Proof.
  intros dv ihv dvs ihvs Γ' B mB s' vs' m em e tA tB hv hv' ch d'.
  destruct vs' as [|v' vs']; [discriminate e|]. cbn in e. injection e as ev evs.
  depelim hv. depelim hv'. depelim d'.
  cbn [normal_form_eqb].
  rw (ihv _ _ _ _ _ _ em ev tA tB t t0 ch (inl d'1)) (ihvs _ _ _ _ _ _ em evs tA tB hv hv' ch d'2).
  reflexivity.
Qed.

(** ** Branches *)

Lemma branch_type_fst_result ci md id p br ptm k cd :
  (case_branch_type ci.(ci_ind) md id p br ptm k cd).1 = (case_branch_result ci md id p br cd).1.
Proof. reflexivity. Qed.

Lemma map2_set_binder_name_sorts (names : list aname) Γ Γ' :
  map decl_sort Γ = map decl_sort Γ' ->
  map decl_sort (map2 set_binder_name names Γ) = map decl_sort (map2 set_binder_name names Γ').
Proof.
  induction names in Γ, Γ' |- *; destruct Γ as [|d Γ], Γ' as [|d' Γ']; cbn; auto;
    try discriminate.
  intro e. injection e as ed e. f_equal; [exact ed|exact (IHnames _ _ e)].
Qed.

Lemma branch_ctx_sorts ci md id p p' br br' cd :
  erase_predicate p = erase_predicate p' -> erase_branch br = erase_branch br' ->
  map decl_sort (case_branch_result ci md id p br cd).1 =
  map decl_sort (case_branch_result ci md id p' br' cd).1.
Proof.
  intros e eb. destruct (erase_predicate_parts p p' e) as [eu _].
  unfold erase_branch in eb. injection eb as ebc _.
  unfold case_branch_result. rw !case_branch_type_fst.
  unfold case_branch_context, case_branch_context_gen, pre_case_branch_context_gen.
  rw eu -(erase_forget_types br.(bcontext)) ebc erase_forget_types.
  apply map2_set_binder_name_sorts. unfold inst_case_context. rw !subst_context_sorts. reflexivity.
Qed.

Lemma erase_branch_type_congr ci md id p p' br br' k cd :
  erase_predicate p = erase_predicate p' -> erase_branch br = erase_branch br' ->
  ea (case_branch_type ci.(ci_ind) md id p br (case_predicate_term ci md id p) k cd).2 =
  ea (case_branch_type ci.(ci_ind) md id p' br' (case_predicate_term ci md id p') k cd).2.
Proof.
  intros e eb. destruct (erase_predicate_parts p p' e) as [eu [ep [_ [ec _]]]].
  unfold case_branch_type, case_branch_type_gen, case_predicate_term.
  cbn [snd]. rw !erase_mkApps !erase_lift.
  f_equal; [f_equal|].
  - apply erase_case_motive_congr; [|exact e].
    exact (erase_case_predicate_context_congr _ _ _ _ _ e).
  - apply erase_app_spine_congr.
    + now rw !erase_context_lift_context !erase_case_predicate_context_gen ep eu ec.
    + rw !map_app /= !map_erase_subst !map_rev ep eu. f_equal. f_equal.
      now rw !map_app !map_erase_lift ep.
Qed.

Lemma branches_nil_erasure {Γ ci md id p k} :
  erasure_property (nj_branches Γ ci md id p k [] [] nfNil).
Proof.
  intros Γ' p' brs' m em ep ebrs ht ht' d'.
  destruct brs'; [|discriminate ebrs]. depelim d'. reflexivity.
Qed.

Lemma branches_cons_erasure {Γ ci md id p k cd ctors br brs s nctx nty nb nbs} :
  normal_sort_eqb Σ s p.(psort) = true ->
  let cbty := case_branch_type ci.(ci_ind) md id p br (case_predicate_term ci md id p) k cd in
  normal_derivation Σ (nj_context Γ cbty.1 nctx) -> erasure_property (nj_context Γ cbty.1 nctx) ->
  normal_derivation Σ (nj_type (Γ ,,, cbty.1) cbty.2 nty s) ->
  erasure_property (nj_type (Γ ,,, cbty.1) cbty.2 nty s) ->
  normal_derivation Σ (nj_normal (Γ ,,, cbty.1) br.(bbody) nb cbty.2 nty s) ->
  erasure_property (nj_normal (Γ ,,, cbty.1) br.(bbody) nb cbty.2 nty s) ->
  normal_derivation Σ (nj_branches Γ ci md id p (S k) ctors brs nbs) ->
  erasure_property (nj_branches Γ ci md id p (S k) ctors brs nbs) ->
  erasure_property (nj_branches Γ ci md id p k (cd :: ctors) (br :: brs)
    (nfCons (nfBranch nctx nty nb) nbs)).
Proof.
  intros hs cbty dc ihc dt iht db ihb dr ihr Γ' p' brs' m em ep ebrs ht ht' d'.
  destruct brs' as [|br' brs']; [discriminate ebrs|]. cbn [map] in ebrs.
  pose proof (f_equal (hd (erase_branch br)) ebrs) as ebr. cbn [hd] in ebr.
  pose proof (f_equal (@tl _) ebrs) as ebrs'. cbn [tl] in ebrs'. clear ebrs. rename ebrs' into ebrs.
  depelim ht. depelim ht'. depelim d'.
  destruct p0 as [hw [hb hT]]. destruct p1 as [hw' [hb' hT']].
  rename d'1 into dc', d'2 into dt', d'3 into db', d'4 into dr'.
  subst cbty. cbn zeta in *.
  rw !branch_type_fst_result in hw, hb, hT, dc, ihc, dt, iht, db, ihb, hw', hb', hT', dc', dt', db'.
  destruct (ihc _ _ _ em (erase_branch_result_ctx_congr ci md id p p' br br' cd ep ebr)
    (branch_ctx_sorts ci md id p p' br br' cd ep ebr) hw hw' dc') as [eqc emΔ].
  pose proof (eT := erase_branch_type_congr ci md id p p' br br' k cd ep ebr).
  pose proof (iht _ _ _ _ _ _ emΔ eT hT hT' (inl dt')) as elT.
  pose proof (computational_type_el_chain emΔ.1 hT hT' dt dt' elT) as ch.
  assert (eb : ea br.(bbody) = ea br'.(bbody)).
  { unfold erase_branch in ebr. injection ebr as _ eb. exact eb. }
  pose proof (type_sort_typing dt hT) as hTs.
  pose proof (type_sort_typing dt' hT') as hTs'.
  pose proof (ihb _ _ _ _ _ _ emΔ eb hTs hTs' hb hb' ch (inl db')) as eqb0.
  rw branches_el_gen_cons. cbn [branch_el_gen].
  rw eqc eqb0 (ihr _ _ _ _ em ep ebrs ht ht' dr') andb_true_r.
  rw andb_true_r /=. eapply (el_gen_sorts_eqb_steps _ _ _ _ _ _ _ _ hs); [eassumption|exact elT].
Qed.

(** ** Fixpoint blocks *)

Lemma mfix_nil_erasure {Γ Ξ} : erasure_property (nj_mfix Γ Ξ [] nfNil).
Proof.
  intros Γ' Ξ' defs' m em e ht ht' d'.
  destruct defs'; [|discriminate e]. depelim d'.
  split; [constructor|]. intros. reflexivity.
Qed.

Lemma mfix_cons_erasure {Γ Ξ d ds nty nty_lift nb nds} :
  isSortRel d.(dsort) d.(dname).(binder_relevance) ->
  normal_derivation Σ (nj_type Γ d.(dtype) nty d.(dsort)) ->
  erasure_property (nj_type Γ d.(dtype) nty d.(dsort)) ->
  erasure_property (nj_normal (Γ ,,, Ξ) d.(dbody) nb (lift0 #|Ξ| d.(dtype)) nty_lift d.(dsort)) ->
  erasure_property (nj_mfix Γ Ξ ds nds) ->
  erasure_property (nj_mfix Γ Ξ (d :: ds)
    (nfCons (nfMfix d.(dname).(binder_relevance) d.(rarg) d.(dsort) nty nb) nds)).
Proof.
  intros hr dt iht ihb ihr Γ' Ξ' defs' m em e ht ht' dd.
  destruct defs' as [|d' ds']; [discriminate e|]. cbn [map] in e.
  pose proof (f_equal (hd (erase_def d)) e) as ed. cbn [hd] in ed.
  pose proof (f_equal (@tl _) e) as eds. cbn [tl] in eds. clear e.
  depelim ht. depelim ht'. depelim dd.
  rename dd1 into dt', dd2 into db', dd3 into dr'.
  pose proof (f_equal dname ed) as en. pose proof (f_equal rarg ed) as er.
  pose proof (f_equal dtype ed) as eT. pose proof (f_equal dbody ed) as eb.
  cbn in en, er, eT, eb.
  pose proof (iht _ _ _ _ _ _ em eT t t0 (inl dt')) as elT.
  pose proof (computational_type_el_chain em.1 t t0 dt dt' elT) as ch.
  destruct (ihr _ _ _ _ em eds ht ht' dr') as [chs ihr'].
  split; [constructor; [exact ch|exact chs]|].
  intros emΞ hl hw hb hb'. depelim hb. depelim hb'.
  pose proof (chain_weakening_0 wfΣ (Γ' := Ξ) hw ch) as chl.
  replace (lift0 #|Ξ| (dtype d')) with (lift0 #|Ξ'| (dtype d')) in chl by now rw hl.
  pose proof (PCUICWeakeningTyp.weakening Σ Γ Ξ _ _ wfΣ hw t) as tl.
  pose proof (PCUICWeakeningTyp.weakening Σ Γ' Ξ' _ _ wfΣ (typing_wf_local t2) t0) as tl'.
  cbn in tl, tl'.
  pose proof (ihb _ _ _ _ _ _ emΞ eb tl tl' t1 t2 chl (inl db')) as ebd.
  cbn [normal_form_eqb].
  match goal with h : relevance_of_sort (dsort d') = _ |- _ => rw h end.
  rw en er hr elT ebd (ihr' emΞ hl hw hb hb').
  rw en !eqb_refl. reflexivity.
Qed.

(** ** Reductions through a stuck erasure *)

(** A typed reduction whose erasure is headed for a stuck erasure [e] either
    has reached [e] or is strictly before it. *)
Definition red_track_property (j : normalization_judgment) : Type :=
  match j with
  | nj_red Γ' u u1 => forall U e,
      Σ ;;; Γ' |- u : U ->
      erased_red Σ (erase_context Γ') (ea u) e -> stuck_at Γ' e ->
      (ea u1 = e) +
      (∑ y, erased_step Σ (erase_context Γ') (ea u1) y × erased_red Σ (erase_context Γ') y e)
  | _ => unit
  end.

Lemma red_track_holds j (hr : normal_derivation Σ j) : red_track_property j.
Proof.
  induction hr; cbn [red_track_property] in *; try exact tt.
  - intros U e _ he _.
    destruct (erased_red_case _ _ _ _ he) as [->|[y [st r]]]; [left; reflexivity|].
    right. exists y. exact (st, r).
  - intros U e hu he hs.
    pose proof (fst (ComputationalCertification.computation_step_sound wfΣ hNorm hInj hHeads hr1 hu)) as hv.
    destruct (erased_red_case _ _ _ _ he) as [<-|[y [st r]]].
    + assert (ev : ea u = ea t) by exact (hs [] t U u eq_refl hu hr1).
      apply (IHhr2 U); [exact hv|rw ev; apply er_refl|exact hs].
    + destruct (erase_step Σ (nj_step Γ t u) hr1) as [ev|st'].
      * apply (IHhr2 U); [exact hv| |exact hs].
        rw -ev. exact (er_step _ _ _ _ _ st r).
      * rw (erased_step_unique wfΣ _ _ _ _ st st') in r.
        exact (IHhr2 U _ hv r hs).
Qed.

Lemma red_track {Γ' u u1 U e} :
  whred Σ Γ' u u1 -> Σ ;;; Γ' |- u : U ->
  erased_red Σ (erase_context Γ') (ea u) e -> stuck_at Γ' e ->
  (ea u1 = e) +
  (∑ y, erased_step Σ (erase_context Γ') (ea u1) y × erased_red Σ (erase_context Γ') y e).
Proof. intro hr. exact (red_track_holds _ hr U e). Qed.


Lemma sort_relevant {Γ A s} : Σ ;;; Γ |- A : tSort s -> is_relevant typing Σ Γ (tSort s).
Proof.
  intro h. exists (Sort.super s). split.
  - apply type_Sort; [exact (typing_wf_local h)|exact (typing_wf_sort wfΣ h)].
  - constructor. destruct s; reflexivity.
Qed.

(** The pieces of a typed product. *)
Lemma inversion_Prod_pieces {Γ na sA sB A B X} :
  Σ ;;; Γ |- tProd na sA sB A B : X ->
  lift_typing typing Σ Γ (j_vass_s na A sA) × (Σ ;;; Γ ,, vass na sA A |- B : tSort sB).
Proof.
  intro h. remember (tProd na sA sB A B) as t eqn:e.
  induction h; try discriminate; try exact (IHh1 e); try solve [eauto].
  injection e; intros; subst. split; assumption.
Qed.

Lemma inversion_Sort_wf {Γ s X} : Σ ;;; Γ |- tSort s : X -> wf_sort Σ s.
Proof.
  intro h. remember (tSort s) as t eqn:e.
  induction h; try discriminate; try exact (IHh1 e); try solve [eauto].
  injection e; intros; subst. assumption.
Qed.

(** A typed arity is a relevant type: its sort is a product ending in the
    successor of a sort. *)
Lemma arity_relevant {Γ B s X} :
  PCUICAst.arity_concl B = Some s -> Σ ;;; Γ |- B : X -> is_relevant typing Σ Γ B.
Proof.
  induction B in Γ, s, X |- *; cbn; intros hc hB; try discriminate.
  - match goal with |- is_relevant _ _ _ (tSort ?u) =>
      exists (Sort.super u); split;
      [apply type_Sort; [exact (typing_wf_local hB)|exact (inversion_Sort_wf hB)]
      |constructor; destruct u; reflexivity] end.
  - destruct (inversion_Prod_pieces hB) as [hj hB2].
    destruct (IHB2 _ _ _ hc hB2) as [S [hS [rS]]].
    match goal with |- is_relevant _ _ _ (tProd _ ?u ?v _ _) =>
      exists (Sort.sort_of_product u v) end. split.
    + eapply type_Prod; eassumption.
    + constructor. cbn in rS |- *. rw relevance_sort_of_product.
      rw -rS. symmetry.
      exact (chain_sort_relevance wfΣ hNorm hInj (chain_nil _ _ _) hS hB2).
Qed.

(** A relevant weak head normal form erases as one that is not an arity
    lift: the erasure of an arity lift is that of its function, itself a
    relevant weak head normal form (note 89). *)
Lemma whnf_upA_peel {Γ u U} :
  whnf Σ Γ u -> Σ ;;; Γ |- u : U -> is_relevant typing Σ Γ U ->
  ∑ u0 U0, whnf Σ Γ u0 × (Σ ;;; Γ |- u0 : U0) × is_relevant typing Σ Γ U0
    × (ea u0 = ea u) × (match u0 with tUpA _ _ _ => False | _ => True end).
Proof.
  induction u in U |- *; intros hw hu hr.
  18:{ depelim hw; try solve [exfalso; eapply PCUICDeepNormalDeterminism.whne_not_upA; eassumption];
       try solve [exfalso; match goal with
         | H : mkApps _ ?l = _ |- _ =>
             destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
         | H : _ = mkApps _ ?l |- _ =>
             destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
         end].
       destruct (PCUICComputationalNormalSound.ComputationalSoundness.inversion_tUpA_parts hu)
         as (na & sA & sB & A & B & s & sT & sU & e & hg & hT & hc & _).
       subst u1.
       destruct (IHu2 _ ltac:(eassumption) hg (arity_relevant (B := tProd na sA sB A B) hc hT))
         as (u0 & U0 & h1 & h2 & h3 & h4 & h5).
       exists u0, U0. repeat split; try assumption. all: cbn [ea]; exact h4. }
  all: match goal with hw : whnf _ _ ?t |- _ => exists t, U end; repeat split; first [assumption | reflexivity | exact I].
Qed.

(** A step that a relevant weak head normal form of the same erasure in [Γ']
    sees through erasure keeps the erasure. *)
Lemma whnf_step_keeps {Γ Γ' t t' u U e T} :
  step_keeps Γ Γ' t t' -> Σ ;;; Γ |- t : T ->
  whnf Σ Γ' u -> Σ ;;; Γ' |- u : U -> is_relevant typing Σ Γ' U ->
  erased_step Σ (erase_context Γ') (ea u) e -> ea t = ea u -> ea t' = ea t.
Proof.
  intros hk ht hw0 hu0 hr0 hs et.
  destruct (whnf_upA_peel hw0 hu0 hr0) as (u0 & U0 & hw & hu & hr & e0 & nu).
  rw -e0 in hs, et. clear hw0 hu0 hr0 e0.
  pose proof (es_not_value_former _ _ _ _ hs) as hv.
  depelim hw; cbn in hv; try discriminate hv; try (cbn in nu; contradiction).
  - exact (hk _ _ _ ht hu hr ltac:(eassumption) et).
  - exfalso. rw erase_mkApps in hs. exact (es_not_mkApps_cofix _ _ _ _ _ _ hs).
  - pose proof (up_code_typing hu) as hA.
    exact (hk _ _ _ ht hA (sort_relevant hA) ltac:(eassumption) et).
Qed.

Lemma red_refl_agreement {Γ' u u1 U e} :
  whred Σ Γ' u u1 -> Σ ;;; Γ' |- u : U -> e = ea u ->
  (forall y, erased_step Σ (erase_context Γ') e y -> stuck_at Γ' e) -> e = ea u1.
Proof.
  unfold whred. intro hred. remember (nj_red Γ' u u1) as j eqn:ej.
  revert u u1 U ej. induction hred; intros u0 u2 U0 ej; try discriminate ej; noconf ej.
  - intros _ ->. reflexivity.
  - intros hu eu hst.
    match goal with h1 : normal_derivation _ (nj_step _ ?x ?y),
                    ih : forall _ _ _, nj_red _ ?y _ = _ -> _ |- _ =>
      pose proof (fst (ComputationalCertification.computation_step_sound wfΣ hNorm hInj hHeads h1 hu)) as hv;
      assert (ev : e = ea y) by
        (destruct (erase_step Σ _ h1) as [ev|st]; [congruence|];
         rw -eu in st; pose proof (hst _ st [] _ _ _ eu hu h1) as h; congruence);
      exact (ih _ _ _ eq_refl hv ev hst) end.
Qed.

Lemma kept_red_agreement {Γ Γ' t t1} (kr : kept_red Γ Γ' t t1) :
  forall T u u1 U, erase_bodies Γ = erase_bodies Γ' ->
  Σ ;;; Γ |- t : T -> Σ ;;; Γ' |- u : U -> is_relevant typing Σ Γ' U ->
  whred Σ Γ' u u1 -> whnf Σ Γ' u1 -> ea t = ea u ->
  (forall y, erased_step Σ (erase_context Γ') (ea t1) y -> stuck_at Γ' (ea t1)) ->
  ea t1 = ea u1.
Proof.
  induction kr as [t|t t' t1 hs hk kr IH]; intros T u u1 U ec ht hu hr hred hw et hst.
  - exact (red_refl_agreement hred hu et hst).
  - pose proof (fst (ComputationalCertification.computation_step_sound wfΣ hNorm hInj hHeads hs ht)) as ht'.
    unfold whred in hred. remember (nj_red Γ' u u1) as j eqn:ej.
    revert u u1 U ej hu hr hw et. induction hred; intros u0 u2 U0 ej hu hr hw et;
      try discriminate ej; noconf ej.
    + match goal with hu : Σ ;;; Γ' |- ?x : _ |- _ =>
      destruct (erase_step Σ (nj_step Γ t t') hs) as [e1|st];
      [ exact (IH _ _ _ _ ec ht' hu hr (dn_red_refl Σ Γ' x) hw (eq_trans (eq_sym e1) et) hst)
      | rw et in st; apply (erased_step_bodies ec) in st;
        pose proof (whnf_step_keeps hk ht hw hu hr st et) as e1;
        exact (IH _ _ _ _ ec ht' hu hr (dn_red_refl Σ Γ' x) hw (eq_trans e1 et) hst) ] end.
    + match goal with h1 : normal_derivation _ (nj_step Γ' ?x ?y),
                      h2 : normal_derivation _ (nj_red Γ' ?y ?z),
                      ih : forall _ _ _, nj_red _ ?y _ = _ -> _ |- _ =>
      pose proof (fst (ComputationalCertification.computation_step_sound wfΣ hNorm hInj hHeads h1 hu)) as hw';
      destruct (erase_step Σ _ h1) as [e2|st2];
      [ exact (ih _ _ _ eq_refl hw' hr hw (eq_trans et e2))
      | destruct (erase_step Σ (nj_step Γ t t') hs) as [e1|st1];
        [ exact (IH _ _ _ _ ec ht' hu hr (dn_red_step Σ Γ' x y z h1 h2) hw
             (eq_trans (eq_sym e1) et) hst)
        | rw et in st1; apply (erased_step_bodies ec) in st1; pose proof (erased_step_unique wfΣ _ _ _ _ st1 st2) as e12;
          exact (IH _ _ _ _ ec ht' hw' hr h2 hw e12 hst) ] ] end.
Qed.


(** ** Weak head normal forms and reductions *)

Lemma whnf_ne_erasure {Γ t} :
  erasure_property (nj_whne Γ t) -> erasure_property (nj_whnf Γ t).
Proof. intros ih Γ' T em ht hr y _. exact (ih Γ' T em ht hr). Qed.

Lemma whnf_up_ne_erasure {Γ s s' A} :
  erasure_property (nj_whne Γ A) -> erasure_property (nj_whnf Γ (tUp s s' A)).
Proof.
  intros ih Γ' T em ht hr y _. pose proof (up_code_typing ht) as hA.
  exact (ih Γ' _ em hA (sort_relevant hA)).
Qed.

(** The other weak head normal forms have erasures that do not step. *)
Lemma whnf_value_erasure {Γ t} :
  value_former (ea t) = true -> erasure_property (nj_whnf Γ t).
Proof.
  intros hv Γ' T em ht hr y hs. exfalso.
  rw (es_not_value_former _ _ _ _ hs) in hv. discriminate hv.
Qed.

Lemma whnf_cofix_app_erasure {Γ mfix idx args} :
  erasure_property (nj_whnf Γ (mkApps (tCoFix mfix idx) args)).
Proof.
  intros Γ' T em ht hr y hs. exfalso.
  rw erase_mkApps in hs. exact (es_not_mkApps_cofix _ _ _ _ _ _ hs).
Qed.

Lemma red_refl_erasure {Γ t} : erasure_property (nj_red Γ t t).
Proof. intros Γ' _. apply kr_refl. Qed.

Lemma red_step_erasure {Γ t u v} (hs : whred1 Σ Γ t u) :
  erasure_property (nj_step Γ t u) -> erasure_property (nj_red Γ u v) ->
  erasure_property (nj_red Γ t v).
Proof. intros ih1 ih2 Γ' em. exact (kr_step _ _ _ _ _ hs (ih1 Γ' em) (ih2 Γ' em)). Qed.


(** Two typed reductions of equal erasure to weak head normal forms end at
    equal erasures. *)
Lemma red_whnf_erasure {Γ Γ' t t1 u u1 T U} :
  erasure_property (nj_red Γ t t1) -> erasure_property (nj_whnf Γ t1) ->
  whred Σ Γ t t1 -> erasure_move Γ Γ' -> ea t = ea u ->
  Σ ;;; Γ |- t : T -> is_relevant typing Σ Γ T ->
  Σ ;;; Γ' |- u : U -> is_relevant typing Σ Γ' U ->
  whred Σ Γ' u u1 -> whnf Σ Γ' u1 -> ea t1 = ea u1.
Proof.
  intros ihr ihw hr em et ht hrt hu hru hr' hw'.
  pose proof (fst (ComputationalCertification.computation_red_sound wfΣ hNorm hInj hHeads hr ht)) as ht1.
  exact (kept_red_agreement (ihr Γ' em) _ _ _ _ em.2 ht hu hru hr' hw' et
    (ihw Γ' _ em ht1 hrt)).
Qed.

Lemma red_type_erasure {Γ A A' s} :
  normal_derivation Σ (nj_red Γ A A') ->
  erasure_property (nj_red Γ A A') -> erasure_property (nj_whnf Γ A') ->
  erasure_property (nj_red_type Γ A A' s).
Proof.
  intros hr ihr ihw Γ' B B' s' s0 s0' em e hA hB hd.
  depelim hd.
  exact (red_whnf_erasure ihr ihw hr em e hA (sort_relevant hA) hB (sort_relevant hB)
    ltac:(eassumption) ltac:(eassumption)).
Qed.

Lemma red_term_erasure {Γ t t' A s} :
  normal_derivation Σ (nj_red Γ t t') ->
  erasure_property (nj_red Γ t t') -> erasure_property (nj_whnf Γ t') ->
  erasure_property (nj_red_term Γ t t' A s).
Proof.
  intros hr ihr ihw Γ' u u' B s' T U em e ht hrt hu hru hd.
  depelim hd.
  exact (red_whnf_erasure ihr ihw hr em e ht hrt hu hru
    ltac:(eassumption) ltac:(eassumption)).
Qed.

(** * Inversions of weak head neutrals for the steps of the other side *)

(** The partial spines of a quotient eliminator are neutral. *)
Lemma quot_partial_whne {Γ c u decl k} l :
  declared_constant Σ c decl -> decl.(cst_quot) = Some k ->
  (k = QuotLift -> #|l| <= 5) -> (k = QuotInd -> #|l| <= 4) ->
  whne Σ Γ (mkApps (tConst c u) l).
Proof.
  intros d hk. induction l as [|x l ih] using rev_ind; intros hl hi.
  - eapply dn_whne_const; [exact d|exact (PCUICDeepNormalDeterminism.quot_constant_body wfΣ d hk)].
  - rw mkApps_app. cbn. unfold mkApp. eapply dn_whne_app.
    + apply ih; intro e; [specialize (hl e)|specialize (hi e)]; rw length_app in hl hi; cbn in *; lia.
    + unfold isFixApp. rw head_mkApps. reflexivity.
    + unfold quot_eliminator_headb. rw decompose_app_mkApps; [reflexivity|].
      rw (PCUICDeepNormalDeterminism.quot_kind_of_declared wfΣ (u := u) d) hk.
      destruct k; try reflexivity; [specialize (hl eq_refl)|specialize (hi eq_refl)];
        rw length_app in hl hi; cbn in *; apply Nat.eqb_neq; lia.
Qed.

Lemma whne_app_fun {Γ na sA sB A B f a} :
  whne Σ Γ (tApp na sA sB A B f a) -> whne Σ Γ f.
Proof.
  unfold whne. intro h. depelim h.
  all: try assumption.
  4-5: refine (quot_partial_whne [_; _; _; _; _] ltac:(eassumption) ltac:(eassumption) _ _);
    intro ek; first [cbn; lia | discriminate ek].
  4-5: refine (quot_partial_whne [_; _; _; _] ltac:(eassumption) ltac:(eassumption) _ _);
    intro ek; first [cbn; lia | discriminate ek].
  all: destruct args as [|x l] using rev_ind; [discriminate H|]; clear IHl.
  all: rw mkApps_app in H; cbn in H; unfold mkApp in H; noconf H.
  - eapply dn_whne_fix_short; [eassumption|]. apply nth_error_None.
    apply nth_error_None in e0. rw length_map length_app in e0. rw length_map. cbn in e0. lia.
  - destruct (lt_dec narg #|l|) as [hl|hl].
    + eapply dn_whne_fix_stuck; [eassumption| |eassumption].
      rw map_app nth_error_app_lt in e0; [rw length_map; lia|]. exact e0.
    + eapply dn_whne_fix_short; [eassumption|]. apply nth_error_None. rw length_map. lia.
  - destruct (lt_dec narg #|l|) as [hl|hl].
    + eapply dn_whne_fix_irrel; [eassumption| |eassumption].
      rw nth_error_app_lt in e0; [lia|]. exact e0.
    + eapply dn_whne_fix_short; [eassumption|]. apply nth_error_None. rw length_map. lia.
Qed.

Lemma whne_fix_inv {Γ mfix idx l} :
  whne Σ Γ (mkApps (tFix mfix idx) l) ->
  (unfold_fix mfix idx = None) +
  ∑ narg fn, (unfold_fix mfix idx = Some (narg, fn)) *
    ((nth_error (map aa_arg l) narg = None) +
     (∑ a, (nth_error (map aa_arg l) narg = Some a) * whne Σ Γ a) +
     (∑ a, (nth_error l narg = Some a) * isSortRel a.(aa_sdom) Irrelevant)).
Proof.
  unfold whne. intro h. depelim h.
  all: try head_absurd.
  - exfalso. match goal with
    | H : tApp _ _ _ _ _ _ _ = mkApps _ _ |- _ => pose proof (mkApps_fix_app (eq_sym H)) as hf
    | H : mkApps _ _ = tApp _ _ _ _ _ _ _ |- _ => pose proof (mkApps_fix_app H) as hf end.
    congruence.
  - destruct l as [|x l] using rev_ind.
    + cbn in H. noconf H. left. assumption.
    + rw mkApps_app in H. discriminate H.
  - apply mkApps_notApp_inj in H as [he <-]; [|reflexivity|reflexivity]. noconf he.
    right. exists narg, fn. split; [assumption|]. left; left. assumption.
  - apply mkApps_notApp_inj in H as [he <-]; [|reflexivity|reflexivity]. noconf he.
    right. exists narg, fn. split; [assumption|]. left; right. eexists; split; eassumption.
  - apply mkApps_notApp_inj in H as [he <-]; [|reflexivity|reflexivity]. noconf he.
    right. exists narg, fn. split; [assumption|]. right. eexists; split; eassumption.
Qed.

Lemma whne_quot_lift_inv {Γ lift u decl n1 n2 n3 n4 n5 n6} :
  declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
  whne Σ Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]) ->
  (whne Σ Γ n6.(aa_arg) × quot_mk_spineb Σ n6.(aa_arg) = false) +
  isSortRel n6.(aa_sdom) Irrelevant.
Proof.
  unfold whne. intros d hk h. cbn in h. depelim h.
  all: try head_absurd.
  1: { exfalso. pose proof (quot_lift_headb (u := u) (n1 := n1) (n2 := n2) (n3 := n3) (n4 := n4)
      (n5 := n5) d hk) as hq.
    change (quot_eliminator_headb Σ (mkApps (tConst lift u) [n1; n2; n3; n4; n5]) = false) in e0.
    congruence. }
  all: repeat match goal with x : app_annot |- _ => destruct x end; cbn in *; subst.
  all: first [left; split; assumption | right; assumption].
Qed.


(** * The step clause, rule by rule

    The other side is a relevant weak head neutral [u] in [Γ'] of the same
    erasure.  Its leaf kinds are the stuck lemmas above with the roles of the
    two contexts swapped; its congruence kinds meet the step's subderivation. *)

Lemma swap_stuck {Γ t t' T e} :
  whred1 Σ Γ t t' -> Σ ;;; Γ |- t : T -> stuck_at Γ e -> ea t = e -> ea t' = ea t.
Proof. intros hs ht st et. exact (st [] t T t' (eq_sym et) ht hs). Qed.

Lemma erasure_move_sym {Γ Γ' T t} :
  Σ ;;; Γ |- t : T -> erasure_move Γ Γ' -> erasure_move Γ' Γ.
Proof.
  intros ht em. exact (normal_ctx_move_sym (typing_wf_local ht) em.1, eq_sym em.2).
Qed.

Ltac leaf_kind hs ht hu hr emr e :=
  first
  [ refine (swap_stuck hs ht (whne_rel_stuck _ emr) e); eassumption
  | refine (swap_stuck hs ht (whne_const_stuck _ _) e); eassumption
  | refine (swap_stuck hs ht (whne_case_empty_stuck _ _ _) e); eassumption
  | refine (swap_stuck hs ht (whne_fix_undef_stuck _) e); eassumption
  | refine (swap_stuck hs ht (whne_fix_short_stuck _ _) e); eassumption
  | refine (swap_stuck hs ht (whne_fix_irrel_stuck _ _ _ hu) e); eassumption
  | exfalso; refine (quot_lift_irrelevant_absurd wfΣ hNorm hInj _ _ hu _); eassumption
  | exfalso; refine (quot_ind_relevant_absurd _ _ hu hr); eassumption ].

Ltac shape_absurd e :=
  cbn [ea] in e; rewrite ?erase_mkApps in e;
  first [ discriminate e
        | exfalso; apply (f_equal head) in e; rewrite ?head_mkApps in e; cbn in e;
          discriminate e ].

Ltac step_prelude := intros Γ' em TT uu UU ht hu hr wu eu.

Lemma beta_keeps {Γ na sA sB A B na' sA' sB' A' B' b a} :
  erasure_property (nj_step Γ (tApp na sA sB A B (tLambda na' sA' sB' A' B' b) a) (b{0 := a})).
Proof.
  cbn [erasure_property]. step_prelude.
  pose proof (dn_beta Σ Γ na sA sB A B na' sA' sB' A' B' b a) as hs.
  pose proof (erasure_move_sym ht em) as emr.
  unfold whne in wu. revert hu hr eu. depelim wu; intros hu hr eu.
  all: try leaf_kind hs ht hu hr emr eu; try shape_absurd eu.
  exfalso. cbn [ea] in eu. noconf eu.
  pose proof (whne_value_former_erase _ _ wu) as hv.
  match goal with H : _ = ea f |- _ => rw -H in hv end. discriminate hv.
Qed.


Ltac other_side hs ht em wu hu hr eu :=
  let emr := fresh "emr" in
  pose proof (erasure_move_sym ht em) as emr;
  unfold whne in wu; revert hu hr eu; depelim wu; intros hu hr eu;
  try leaf_kind hs ht hu hr emr eu; try shape_absurd eu.

Lemma zeta_keeps {Γ na sB b B t T} :
  erasure_property (nj_step Γ (tLetIn na sB b B t T) (t{0 := b})).
Proof.
  cbn [erasure_property]. step_prelude.
  pose proof (dn_zeta Σ Γ na sB b B t T) as hs. other_side hs ht em wu hu hr eu.
Qed.

Lemma rel_keeps {Γ i body} :
  option_map decl_body (nth_error Γ i) = Some (Some body) ->
  erasure_property (nj_step Γ (tRel i) (lift0 (S i) body)).
Proof.
  intros hb. cbn [erasure_property]. step_prelude.
  pose proof (dn_rel Σ Γ i body hb) as hs. other_side hs ht em wu hu hr eu.
Qed.

Lemma delta_keeps {Γ c decl body u} :
  declared_constant Σ c decl -> decl.(cst_body) = Some body ->
  erasure_property (nj_step Γ (tConst c u) body@[u]).
Proof.
  intros d hb. cbn [erasure_property]. step_prelude.
  pose proof (dn_delta Σ Γ c decl body u d hb) as hs. other_side hs ht em wu hu hr eu.
Qed.

Lemma up_refl_keeps {Γ s s' A} : erasure_property (nj_step Γ (tUp s s' A) A).
Proof. cbn [erasure_property]. step_prelude. reflexivity. Qed.

Lemma up_up_keeps {Γ s s' s'' A} :
  erasure_property (nj_step Γ (tUp s' s'' (tUp s s' A)) (tUp s s'' A)).
Proof. cbn [erasure_property]. step_prelude. reflexivity. Qed.

Lemma up_prod_keeps {Γ s s' na sA sB A B} :
  erasure_property (nj_step Γ (tUp s s' (tProd na sA sB A B)) (tProd na sA s' A (tUp sB s' B))).
Proof. cbn [erasure_property]. step_prelude. reflexivity. Qed.

Lemma step_up_keeps {Γ s s' A A'} :
  erasure_property (nj_step Γ A A') ->
  erasure_property (nj_step Γ (tUp s s' A) (tUp s s' A')).
Proof.
  cbn [erasure_property]. intros ih. step_prelude. cbn [ea].
  exact (ih Γ' em _ _ _ (up_code_typing ht) hu hr wu eu).
Qed.

(** The arity lift steps (notes 87 to 89): the erasure drops the lift. *)
Lemma upA_beta_keeps {Γ na sA sB A B na' sA' sB' A' B' s s' f a} :
  PCUICAst.arity_concl B' = Some s ->
  erasure_property (nj_step Γ (tApp na sA sB A B (tUpA (tProd na' sA' sB' A' B') s' f) a)
    (up_at (B' {0 := a}) s' (tApp na' sA' sB' A' B' f a))).
Proof.
  intros _. cbn [erasure_property]. step_prelude.
  match goal with |- context [up_at ?T _ _] => destruct T; reflexivity end.
Qed.

Lemma step_upA_keeps {Γ T s' f f'} :
  erasure_property (nj_step Γ f f') ->
  erasure_property (nj_step Γ (tUpA T s' f) (tUpA T s' f')).
Proof.
  cbn [erasure_property]. intros ih. step_prelude. cbn [ea].
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.inversion_tUpA_parts ht)
    as (? & ? & ? & ? & ? & ? & ? & ? & _ & hg & _).
  exact (ih Γ' em _ _ _ hg hu hr wu eu).
Qed.

Lemma whnf_upA_erasure {Γ T s' f} :
  erasure_property (nj_whnf Γ f) -> erasure_property (nj_whnf Γ (tUpA T s' f)).
Proof.
  intros ih Γ' X em ht hr y hs.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.inversion_tUpA_parts ht)
    as (na & sA & sB & A & B & s & sT & sU & e & hg & hT & hc & _).
  subst T.
  exact (ih Γ' _ em hg (arity_relevant (B := tProd na sA sB A B) hc hT) y hs).
Qed.

Lemma step_app_keeps {Γ na sA sB A B f f' a} :
  erasure_property (nj_step Γ f f') ->
  erasure_property (nj_step Γ (tApp na sA sB A B f a) (tApp na sA sB A B f' a)).
Proof.
  cbn [erasure_property]. intros ih. step_prelude.
  destruct uu; try solve [exfalso; exact (PCUICDeepNormalDeterminism.whne_not_up _ _ _ _ wu)];
    try solve [exfalso; eapply PCUICDeepNormalDeterminism.whne_not_upA; eassumption];
    cbn [ea] in eu; try discriminate eu.
  noconf eu. cbn [ea]. f_equal.
  exact (ih Γ' em _ _ _ (annotated_app_head ht) (annotated_app_head hu)
    (app_function_relevant hu hr) (whne_app_fun wu) ltac:(eassumption)).
Qed.

Lemma cofix_proj_keeps {Γ p u pars s mfix idx args narg fn} :
  unfold_cofix mfix idx = Some (narg, fn) ->
  erasure_property (nj_step Γ
      (tProj p u pars s (mkApps (tCoFix mfix idx) args))
      (tProj p u pars s (mkApps fn args))).
Proof.
  intros hc. cbn [erasure_property]. step_prelude.
  pose proof (dn_cofix_proj Σ Γ p u pars s mfix idx args narg fn hc) as hs. other_side hs ht em wu hu hr eu.
  exfalso. cbn [ea] in eu. noconf eu.
  match goal with w : normal_derivation _ (PCUICDeepNormal.nj_whne _ ?c), H : _ = ea ?c |- _ =>
    pose proof (whne_head_cofix_erase _ _ w) as hh; rw -H in hh end.
  rw erase_mkApps in hh. unfold head_cofix in hh. rw head_mkApps in hh. discriminate hh.
Qed.

Lemma proj_keeps {Γ p u pars s args u' arg} :
  nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
  normal_form_eqb Σ (normal_instance u) (normal_instance u') = true ->
  erasure_property (nj_step Γ (tProj p u pars s (tConstruct p.(proj_ind) 0 u' args)) arg).
Proof.
  intros hn hi. cbn [erasure_property]. step_prelude.
  pose proof (dn_proj Σ Γ p u pars s args u' arg hn hi) as hs. other_side hs ht em wu hu hr eu.
  exfalso. cbn [ea] in eu. noconf eu.
  match goal with w : normal_derivation _ (PCUICDeepNormal.nj_whne _ ?c), H : _ = ea ?c |- _ =>
    pose proof (whne_isConstruct_erase _ _ w) as hh; rw -H in hh end.
  cbn in hh. discriminate hh.
Qed.

Lemma step_proj_keeps {Γ p u pars s c c'} :
  erasure_property (nj_step Γ c c') ->
  erasure_property (nj_step Γ (tProj p u pars s c) (tProj p u pars s c')).
Proof.
  cbn [erasure_property]. intros ih. step_prelude.
  destruct uu; try solve [exfalso; exact (PCUICDeepNormalDeterminism.whne_not_up _ _ _ _ wu)];
    try solve [exfalso; eapply PCUICDeepNormalDeterminism.whne_not_upA; eassumption];
    cbn [ea] in eu; try discriminate eu.
  noconf eu. cbn [ea]. f_equal.
  assert (wc : whne Σ Γ' uu).
  { unfold whne in wu |- *. depelim wu; try head_absurd. assumption. }
  destruct (annotated_projection_inversion ht) as [md [id [cd [pd [_ [_ [hc _]]]]]]].
  destruct (annotated_projection_inversion hu) as [md' [id' [cd' [pd' [_ [_ [hv _]]]]]]].
  exact (ih Γ' em _ _ _ hc hv (projection_record_relevant hu hr) wc ltac:(eassumption)).
Qed.

Lemma iota_keeps {Γ ci k u args p brs br mdecl idecl} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  idecl.(ind_relevance) = Relevant ->
  nth_error brs k = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  iota_instance_eqb Σ ci.(ci_ind) mdecl idecl u p.(puinst) = true ->
  erasure_property (nj_step Γ
      (tCase ci p (tConstruct ci.(ci_ind) k u args) brs)
      (iota_red ci.(ci_npar) p args br)).
Proof.
  intros d hrel hb hl hi. cbn [erasure_property]. step_prelude.
  pose proof (dn_iota Σ Γ ci k u args p brs br mdecl idecl d hrel hb hl hi) as hs.
  other_side hs ht em wu hu hr eu.
  all: exfalso; cbn [ea] in eu; noconf eu.
  - match goal with w : normal_derivation _ (PCUICDeepNormal.nj_whne _ ?c), H : _ = ea ?c |- _ =>
      pose proof (whne_isConstruct_erase _ _ w) as hh; rw -H in hh end.
    cbn in hh. discriminate hh.
  - exact (PCUICDeepNormalDeterminism.relevance_absurd wfΣ d (ic_declared d0) hrel (ic_relevance d0)).
Qed.

Lemma step_case_keeps {Γ ci p c c' brs mdecl idecl} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  idecl.(ind_relevance) = Relevant ->
  whred1 Σ Γ c c' -> erasure_property (nj_step Γ c c') ->
  erasure_property (nj_step Γ (tCase ci p c brs) (tCase ci p c' brs)).
Proof.
  intros d hrel sc ih. cbn [erasure_property] in ih |- *. step_prelude.
  pose proof (dn_step_case Σ Γ ci p c c' brs mdecl idecl d hrel sc) as hs.
  other_side hs ht em wu hu hr eu.
  2: exfalso; cbn [ea] in eu; noconf eu;
    exact (PCUICDeepNormalDeterminism.relevance_absurd wfΣ d (ic_declared d0) hrel (ic_relevance d0)).
  cbn [ea] in eu. noconf eu. cbn [ea]. f_equal.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts ht) as [ps [md [id [hdi [hp [hc [hs' hb]]]]]]].
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_case_parts hu) as [ps' [md' [id' [hdi' [_ [hv _]]]]]].
  pose proof (annotated_typing_boundary hv) as [rI hI].
  destruct (ind_relevance id') eqn:er.
  2: exfalso; exact (PCUICDeepNormalDeterminism.relevance_absurd wfΣ d hdi' hrel er).
  refine (ih Γ' em _ _ _ hc hv
    (PCUICComputationalNormalSound.ComputationalSoundness.annotated_ind_is_relevant wfΣ hdi' er hI)
    ltac:(eassumption) ltac:(eassumption)).
Qed.


(** A relevant neutral of the erasure of a fixpoint spine whose recursive
    argument is relevant is stuck at that argument. *)
Lemma fix_other_side {Γ Γ' mfix idx args narg fn a uu UU T} :
  unfold_fix mfix idx = Some (narg, fn) -> nth_error args narg = Some a ->
  isSortRel a.(aa_sdom) Relevant ->
  Σ ;;; Γ |- mkApps (tFix mfix idx) args : T -> Σ ;;; Γ' |- uu : UU ->
  whne Σ Γ' uu -> ea (mkApps (tFix mfix idx) args) = ea uu ->
  ∑ b, (whne Σ Γ' b.(aa_arg)) * (ea b.(aa_arg) = ea a.(aa_arg)) *
    (Σ ;;; Γ' |- b.(aa_arg) : b.(aa_dom)) * is_relevant typing Σ Γ' b.(aa_dom).
Proof.
  intros hf hn hrel ht hu wu eu.
  rw erase_mkApps in eu.
  destruct (erase_fix_spine_inv uu (erase_defs mfix) idx _ (whne_spine_up_free _ _ wu) (eq_sym eu))
    as [mf [args' [[-> emf] el]]].
  pose proof hf as hf0. apply erase_unfold_fix in hf0.
  destruct (whne_fix_inv wu) as [hn'|[narg' [fn' [hu' [[hsh|[a0 [ha0 wa0]]]|[a0 [ha0 hirr]]]]]]].
  - exfalso. apply erase_unfold_fix_none in hn'. rw emf hf0 in hn'. discriminate hn'.
  - exfalso. pose proof hu' as hu0. apply erase_unfold_fix in hu0. rw emf hf0 in hu0. noconf hu0.
    apply nth_error_None in hsh. apply nth_error_Some_length in hn.
    apply (f_equal (@List.length _)) in el. rw !length_map in el, hsh. lia.
  - pose proof hu' as hu0. apply erase_unfold_fix in hu0. rw emf hf0 in hu0. noconf hu0.
    rw nth_error_map in ha0. destruct (nth_error args' narg) as [b|] eqn:hb; noconf ha0.
    exists b.
    assert (eb : ea b.(aa_arg) = ea a.(aa_arg)).
    { apply (f_equal (fun l => nth_error l narg)) in el. rw !nth_error_map hb hn in el.
      cbn in el. noconf el. assumption. }
    destruct (spine_argument_typing hu hb) as [htb hdb].
    split; [split; [split|]|]; try assumption.
    exists b.(aa_sdom). split; [exact hdb|constructor].
    exact (fix_spine_relevance hu ht (eq_sym emf) hu' hb hn hrel).
  - exfalso. pose proof hu' as hu0. apply erase_unfold_fix in hu0. rw emf hf0 in hu0. noconf hu0.
    pose proof (fix_spine_relevance hu ht (eq_sym emf) hu' ha0 hn hrel) as hr'. congruence.
Qed.

Lemma fix_keeps {Γ mfix idx args narg fn a} :
  unfold_fix mfix idx = Some (narg, fn) ->
  is_constructor narg (map aa_arg args) = true ->
  nth_error args narg = Some a ->
  isSortRel a.(aa_sdom) Relevant ->
  erasure_property (nj_step Γ (mkApps (tFix mfix idx) args) (mkApps fn args)).
Proof.
  intros hf hc hn hrel. cbn [erasure_property]. step_prelude. exfalso.
  destruct (fix_other_side hf hn hrel ht hu wu eu) as [b [[[wb eb] _] _]].
  unfold is_constructor in hc. rw nth_error_map hn in hc. cbn in hc.
  apply erase_isConstruct_app in hc. rw -eb (whne_isConstruct_erase _ _ wb) in hc.
  discriminate hc.
Qed.

Lemma fix_arg_keeps {Γ mfix idx pre a suffix a' narg fn} :
  unfold_fix mfix idx = Some (narg, fn) ->
  #|pre| = narg -> isSortRel a.(aa_sdom) Relevant ->
  erasure_property (nj_step Γ a.(aa_arg) a') ->
  erasure_property (nj_step Γ
      (mkApps (tFix mfix idx) (pre ++ a :: suffix))
      (mkApps (tFix mfix idx)
        (pre ++ mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod)
          a.(aa_dom) a.(aa_cod) a' :: suffix))).
Proof.
  intros hf hl hrel ih. cbn [erasure_property] in ih |- *. step_prelude.
  assert (hn : nth_error (pre ++ a :: suffix) narg = Some a).
  { rw nth_error_app2; [lia|]. rw -hl Nat.sub_diag. reflexivity. }
  destruct (fix_other_side hf hn hrel ht hu wu eu) as [b [[[wb eb] htb] hrb]].
  destruct (spine_argument_typing ht hn) as [hta _].
  pose proof (ih Γ' em _ _ _ hta htb hrb wb (eq_sym eb)) as E.
  rw !erase_mkApps !map_app. cbn [map].
  match goal with |- context [erase_annot (mk_app_annot ?n ?s1 ?s2 ?d ?c a')] =>
    replace (erase_annot (mk_app_annot n s1 s2 d c a')) with (erase_annot a)
      by (unfold erase_annot; cbn; rw E; reflexivity) end.
  reflexivity.
Qed.


Lemma quot_lift_other_side {Γ' lift u decl n1 n2 n3 n4 n5 n6 uu UU} :
  declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
  Σ ;;; Γ' |- uu : UU -> whne Σ Γ' uu ->
  ea (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]) = ea uu ->
  ∑ m6, (whne Σ Γ' m6.(aa_arg)) * (quot_mk_spineb Σ m6.(aa_arg) = false) *
    (ea m6.(aa_arg) = ea n6.(aa_arg)) *
    (Σ ;;; Γ' |- m6.(aa_arg) : m6.(aa_dom)) * is_relevant typing Σ Γ' m6.(aa_dom).
Proof.
  intros d hk hu wu eu. rw erase_mkApps in eu.
  destruct (erase_const_spine_inv uu lift u _ (whne_spine_up_free _ _ wu) (eq_sym eu))
    as [args [-> el]].
  destruct args as [|m1 [|m2 [|m3 [|m4 [|m5 [|m6 [|? ?]]]]]]]; cbn in el; try discriminate el.
  noconf el.
  destruct (whne_quot_lift_inv d hk wu) as [[w6 hmk]|hirr].
  2: exfalso; exact (quot_lift_irrelevant_absurd wfΣ hNorm hInj d hk hu hirr).
  exists m6. destruct (spine_argument_typing (n := 5) hu eq_refl) as [htb hdb].
  split; [split; [split; [split|]|]|]; try assumption.
  exists m6.(aa_sdom). split; [exact hdb|constructor].
  exact (quot_lift_argument_relevant wfΣ hNorm hInj d hk hu).
Qed.

Lemma quot_lift_keeps {Γ lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 mk1 mk2 mk3 na sA sB A B} :
  declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
  declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
  n6.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
  erasure_property (nj_step Γ
      (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6])
      (tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg))).
Proof.
  intros d hk dm hm heq. cbn [erasure_property]. step_prelude. exfalso.
  destruct (quot_lift_other_side d hk hu wu eu) as [m6 [[[[w6 hmk] e6] _] _]].
  assert (ht' : quot_mk_spineb Σ (ea n6.(aa_arg)) = true).
  { rw heq erase_mkApps. exact (PCUICDeepNormalDeterminism.quot_mk_spineb_true wfΣ dm hm). }
  rw -e6 erase_quot_mk_spineb in ht'; [exact (whne_spine_up_free _ _ w6)|]. congruence.
Qed.

Lemma quot_lift_arg_keeps {Γ lift u decl n1 n2 n3 n4 n5 n6 q'} :
  declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
  erasure_property (nj_step Γ n6.(aa_arg) q') ->
  erasure_property (nj_step Γ
      (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6])
      (mkApps (tConst lift u)
        [n1; n2; n3; n4; n5; mk_app_annot n6.(aa_name) n6.(aa_sdom) n6.(aa_scod)
          n6.(aa_dom) n6.(aa_cod) q'])).
Proof.
  intros d hk ih. cbn [erasure_property] in ih |- *. step_prelude.
  destruct (quot_lift_other_side d hk hu wu eu) as [m6 [[[[w6 _] e6] htb] hrb]].
  destruct (spine_argument_typing (n := 5) ht eq_refl) as [hta _].
  pose proof (ih Γ' em _ _ _ hta htb hrb w6 (eq_sym e6)) as E.
  rw !erase_mkApps. cbn [map].
  match goal with |- context [erase_annot (mk_app_annot ?n ?s1 ?s2 ?d ?c q')] =>
    replace (erase_annot (mk_app_annot n s1 s2 d c q')) with (erase_annot n6)
      by (unfold erase_annot; cbn; rw E; reflexivity) end.
  reflexivity.
Qed.

Lemma quot_ind_other_side {Γ' ind u decl n1 n2 n3 n4 n5 uu UU} :
  declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
  Σ ;;; Γ' |- uu : UU -> is_relevant typing Σ Γ' UU -> whne Σ Γ' uu ->
  ea (mkApps (tConst ind u) [n1; n2; n3; n4; n5]) = ea uu -> False.
Proof.
  intros d hk hu hr wu eu. rw erase_mkApps in eu.
  destruct (erase_const_spine_inv uu ind u _ (whne_spine_up_free _ _ wu) (eq_sym eu))
    as [args [-> el]].
  destruct args as [|m1 [|m2 [|m3 [|m4 [|m5 [|? ?]]]]]]; cbn in el; try discriminate el.
  exact (quot_ind_relevant_absurd d hk hu hr).
Qed.

Lemma quot_ind_keeps {Γ ind u decl n1 n2 n3 n4 n5 t'} :
  declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
  erasure_property (nj_step Γ (mkApps (tConst ind u) [n1; n2; n3; n4; n5]) t').
Proof.
  intros d hk. cbn [erasure_property]. step_prelude. exfalso.
  exact (quot_ind_other_side d hk hu hr wu eu).
Qed.


(** An irrelevant match whose guard holds steps; the other side cannot be the
    same match with a failing guard, since the guard transports along the
    erasure (as in [whne_case_irrel_stuck], with the two sides exchanged). *)
Lemma iota_irrel_keeps {Γ ci p c brs} (d : irrelevant_case_data Σ Γ ci p c brs) {nl nr np} :
  normal_derivation Σ (nj_type (ic_context d) (ic_left d) nl p.(psort)) ->
  erasure_property (nj_type (ic_context d) (ic_left d) nl p.(psort)) ->
  normal_derivation Σ (nj_type (ic_context d) (ic_right d) nr p.(psort)) ->
  erasure_property (nj_type (ic_context d) (ic_right d) nr p.(psort)) ->
  normal_case_guard Σ (ic_cdecl d) nl nr = true ->
  normal_derivation Σ (nj_args Γ (p.(pparams) ++ p.(pindices))
    (List.rev (ind_telescope d.(ic_mdecl) d.(ic_idecl) p.(puinst))) np) ->
  erasure_property (nj_args Γ (p.(pparams) ++ p.(pindices))
    (List.rev (ind_telescope d.(ic_mdecl) d.(ic_idecl) p.(puinst))) np) ->
  erasure_property (nj_step Γ (tCase ci p c brs) (ic_reduct d)).
Proof.
  intros dl ihl dr ihr hg da iha. cbn [erasure_property]. step_prelude.
  pose proof (dn_iota_irrel Σ Γ ci p c brs d nl nr np dl dr hg da) as hs.
  other_side hs ht em wu hu hr eu.
  all: exfalso; pose proof eu as eu0; cbn [ea] in eu; noconf eu.
  - match goal with dd : declared_inductive _ _ _ _, hrr : ind_relevance _ = Relevant |- _ =>
      exact (PCUICDeepNormalDeterminism.relevance_absurd wfΣ dd (ic_declared d) hrr (ic_relevance d)) end.
  - rename wu1 into h1, wu2 into h2, e into g0, wu3 into a0.
    destruct (irrel_case_move d d0 em eu0 ht hu da iha a0) as [em' [el [er ecd]]].
    destruct (ComputationalComparison.comp_irrelevant_iota_guard_sorts wfΣ d ht) as [hw [tl tr]].
    destruct (ComputationalComparison.comp_irrelevant_iota_guard_sorts wfΣ d0 hu) as [hw' [tl' tr']].
    pose proof (ihl _ _ _ _ _ _ em' el tl tl' (inl h1)) as eql.
    pose proof (ihr _ _ _ _ _ _ em' er tr tr' (inl h2)) as eqr.
    pose proof (computational_type_el_chain (normal_ctx_move_sym hw em'.1) tl' tl h1 dl
      (normal_type_el_eqb_sym _ _ _ _ _ eql)) as chl.
    pose proof (computational_type_el_chain (normal_ctx_move_sym hw em'.1) tr' tr h2 dr
      (normal_type_el_eqb_sym _ _ _ _ _ eqr)) as chr.
    destruct (case_guard_conversion wfΣ hNorm hInj headInjectivity d ht dl dr hg) as [hf hc].
    pose proof (normal_ctx_move_conv wfΣ em'.1 hc) as hc'.
    rw -ecd in hf.
    pose proof (case_guard_transport wfΣ hNorm hInj headInjectivity
      (chain_sym chl) (chain_sym chr) tl' tr' hc' h1 h2 hf) as hg2.
    congruence.
Qed.

(** * The weak head neutral rules *)

Lemma rel_whne_erasure {Γ i} :
  option_map decl_body (nth_error Γ i) = Some None -> erasure_property (nj_whne Γ (tRel i)).
Proof. intros h Γ' T em _ _. exact (whne_rel_stuck h em). Qed.

Lemma const_whne_erasure {Γ c u decl} :
  declared_constant Σ c decl -> decl.(cst_body) = None ->
  erasure_property (nj_whne Γ (tConst c u)).
Proof. intros d hb Γ' T _ _ _. exact (whne_const_stuck d hb). Qed.

Lemma app_whne_erasure {Γ na sA sB A B f a} :
  normal_derivation Σ (nj_whne Γ f) -> erasure_property (nj_whne Γ f) ->
  isFixApp f = false -> quot_eliminator_headb Σ f = false ->
  erasure_property (nj_whne Γ (tApp na sA sB A B f a)).
Proof.
  intros df ih hf hq Γ' T em ht hr.
  exact (whne_app_stuck df hf hq (fun T' h r => ih Γ' T' em h r) ht hr).
Qed.

Lemma case_whne_erasure {Γ ci p c brs mdecl idecl} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_relevance) = Relevant ->
  normal_derivation Σ (nj_whne Γ c) -> erasure_property (nj_whne Γ c) ->
  erasure_property (nj_whne Γ (tCase ci p c brs)).
Proof.
  intros d hrel dc ih Γ' T em ht _.
  exact (whne_case_stuck d hrel dc (fun T' h r => ih Γ' T' em h r) ht).
Qed.

Lemma case_irrel_whne_erasure {Γ ci p c brs} (d : irrelevant_case_data Σ Γ ci p c brs)
    {nl nr np} :
  normal_derivation Σ (nj_type (ic_context d) (ic_left d) nl p.(psort)) ->
  erasure_property (nj_type (ic_context d) (ic_left d) nl p.(psort)) ->
  normal_derivation Σ (nj_type (ic_context d) (ic_right d) nr p.(psort)) ->
  erasure_property (nj_type (ic_context d) (ic_right d) nr p.(psort)) ->
  normal_case_guard Σ (ic_cdecl d) nl nr = false ->
  normal_derivation Σ (nj_args Γ (p.(pparams) ++ p.(pindices))
    (List.rev (ind_telescope d.(ic_mdecl) d.(ic_idecl) p.(puinst))) np) ->
  erasure_property (nj_args Γ (p.(pparams) ++ p.(pindices))
    (List.rev (ind_telescope d.(ic_mdecl) d.(ic_idecl) p.(puinst))) np) ->
  erasure_property (nj_whne Γ (tCase ci p c brs)).
Proof.
  intros dl ihl dr ihr hg da iha Γ' T em ht _.
  exact (whne_case_irrel_stuck d em ht dl ihl dr ihr hg da iha).
Qed.

Lemma case_empty_whne_erasure {Γ ci p c brs mdecl idecl} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_relevance) = Irrelevant ->
  idecl.(ind_ctors) = [] -> erasure_property (nj_whne Γ (tCase ci p c brs)).
Proof. intros d hrel hc Γ' T _ _ _. exact (whne_case_empty_stuck d hrel hc). Qed.

Lemma proj_whne_erasure {Γ p u pars s c} :
  normal_derivation Σ (nj_whne Γ c) -> erasure_property (nj_whne Γ c) ->
  erasure_property (nj_whne Γ (tProj p u pars s c)).
Proof.
  intros dc ih Γ' T em ht hr.
  exact (whne_proj_stuck dc (fun T' h r => ih Γ' T' em h r) ht hr).
Qed.

Lemma fix_undef_whne_erasure {Γ mfix idx} :
  unfold_fix mfix idx = None -> erasure_property (nj_whne Γ (tFix mfix idx)).
Proof. intros h Γ' T _ _ _. exact (whne_fix_undef_stuck h). Qed.

Lemma fix_short_whne_erasure {Γ mfix idx args narg fn} :
  unfold_fix mfix idx = Some (narg, fn) -> nth_error (map aa_arg args) narg = None ->
  erasure_property (nj_whne Γ (mkApps (tFix mfix idx) args)).
Proof. intros h hn Γ' T _ _ _. exact (whne_fix_short_stuck h hn). Qed.

Lemma fix_stuck_whne_erasure {Γ mfix idx args narg fn a} :
  unfold_fix mfix idx = Some (narg, fn) -> nth_error (map aa_arg args) narg = Some a ->
  normal_derivation Σ (nj_whne Γ a) -> erasure_property (nj_whne Γ a) ->
  erasure_property (nj_whne Γ (mkApps (tFix mfix idx) args)).
Proof.
  intros h hn da ih Γ' T em ht _.
  exact (whne_fix_stuck_stuck h hn da (fun T' h r => ih Γ' T' em h r) ht).
Qed.

Lemma fix_irrel_whne_erasure {Γ mfix idx args narg fn a} :
  unfold_fix mfix idx = Some (narg, fn) -> nth_error args narg = Some a ->
  isSortRel a.(aa_sdom) Irrelevant ->
  erasure_property (nj_whne Γ (mkApps (tFix mfix idx) args)).
Proof. intros h hn hi Γ' T _ ht _. exact (whne_fix_irrel_stuck h hn hi ht). Qed.

Lemma quot_lift_stuck_whne_erasure {Γ lift u decl n1 n2 n3 n4 n5 n6} :
  declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
  normal_derivation Σ (nj_whne Γ n6.(aa_arg)) -> erasure_property (nj_whne Γ n6.(aa_arg)) ->
  quot_mk_spineb Σ n6.(aa_arg) = false ->
  erasure_property (nj_whne Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6])).
Proof.
  intros d hk dn ih hm Γ' T em ht _.
  exact (whne_quot_lift_stuck d hk dn hm (fun T' h r => ih Γ' T' em h r) ht).
Qed.

Lemma quot_lift_irrel_whne_erasure {Γ lift u decl n1 n2 n3 n4 n5 n6} :
  declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
  isSortRel n6.(aa_sdom) Irrelevant ->
  erasure_property (nj_whne Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6])).
Proof. intros d hk hi Γ' T _ ht _. exact (whne_quot_lift_irrel_stuck d hk hi ht). Qed.

(** Both quotient induction kinds: a relevant [Quot.ind] spine is absurd. *)
Lemma quot_ind_whne_erasure {Γ ind u decl n1 n2 n3 n4 n5} :
  declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
  erasure_property (nj_whne Γ (mkApps (tConst ind u) [n1; n2; n3; n4; n5])).
Proof.
  intros d hk Γ' T _ ht hr. exfalso. exact (quot_ind_relevant_absurd d hk ht hr).
Qed.

(** * Types reduced to weak head normal forms *)

(** A weak head normal type form whose subject is not a lift is a weak head
    normal form. *)
Lemma type_whnf_not_up_whnf {Γ B m s} :
  normal_derivation Σ (nj_type_whnf Γ B m s) -> not_up B -> whnf Σ Γ B.
Proof.
  intros d nu. depelim d.
  - apply dn_whnf_sort.
  - apply dn_whnf_prod.
  - apply dn_whnf_ind.
  - apply dn_whnf_ind.
  - apply dn_whnf_ne. assumption.
  - destruct nu.
Qed.

Lemma type_red_erasure {Γ A A' nA s} :
  normal_derivation Σ (nj_red_type Γ A A' s) -> erasure_property (nj_red_type Γ A A' s) ->
  normal_derivation Σ (nj_type_whnf Γ A' nA s) -> erasure_property (nj_type_whnf Γ A' nA s) ->
  erasure_property (nj_type Γ A nA s).
Proof.
  intros dr ihr dw ihw Γ' B m s' s0 s0' em e hA hB d'.
  pose proof (fst (ComputationalCertification.computation_type_red_sound
    wfΣ hNorm hInj hHeads dr hA)) as hA'.
  destruct d' as [d'|d'].
  - depelim d'. rename d'1 into dr', d'2 into dw'.
    pose proof (fst (ComputationalCertification.computation_type_red_sound
      wfΣ hNorm hInj hHeads dr' hB)) as hB'.
    pose proof (ihr Γ' B _ s' s0 s0' em e hA hB dr') as eA.
    exact (ihw Γ' _ m s' s0 s0' em eA hA' hB' (inr dw')).
  - destruct (type_whnf_peel hB d') as [B0 [m0 [sB0 [eB0 [tB0 [d0 [nu el]]]]]]].
    pose proof (type_whnf_not_up_whnf d0 nu) as wB0.
    assert (e0 : ea A = ea B0) by (rw eB0; exact e).
    pose proof (ihr Γ' B0 B0 sB0 s0 sB0 em e0 hA tB0
      (dn_red_type Σ Γ' B0 B0 sB0 (dn_red_refl Σ Γ' B0) wB0)) as eA.
    pose proof (ihw Γ' B0 m0 sB0 s0 sB0 em eA hA' tB0 (inr d0)) as h.
    rw (el Σ s nA). exact h.
Qed.

(** * Weak head normal type forms *)

Lemma type_of_whnf {Γ B m s} :
  whnf Σ Γ B -> normal_derivation Σ (nj_type_whnf Γ B m s) ->
  normal_derivation Σ (nj_type Γ B m s).
Proof.
  intros w d. exact (dn_type_red Σ Γ B B m s (dn_red_type Σ Γ B B s (dn_red_refl Σ Γ B) w) d).
Qed.

(** Types of exactly equal normal forms in moved contexts have comparable
    sorts. *)
Lemma type_exact_sorts {Γ Γ' A B n m s s' s0 s0'} :
  erasure_move Γ Γ' ->
  Σ ;;; Γ |- A : tSort s0 -> Σ ;;; Γ' |- B : tSort s0' ->
  normal_derivation Σ (nj_type Γ A n s) -> normal_derivation Σ (nj_type Γ' B m s') ->
  normal_form_eqb Σ n m = true -> normal_sort_eqb Σ s s' = true.
Proof.
  intros em tA tB dA dB e.
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads dA s0 tA) as [tA' cA].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads dB s0' tB) as [tB' cB].
  pose proof (normal_derivation_comparison_sound wfΣ hNorm hInj _ cA) as [cmp _].
  pose proof (mv' := normal_ctx_move_sym (typing_wf_local tA) em.1).
  pose proof (cmp Γ Γ' A B m s s' ltac:(exists Γ'; exact (mv', (normal_ctx_data_eq_refl, typing_wf_local tB)))
    cA cB e) as cv.
  exact (conv_sorts_agree wfΣ hNorm hInj tA' (normal_ctx_move_typing wfΣ mv' tB') cv).
Qed.

Lemma nf_el_core_strip m s : nf_el_core m = true ->
  nf_strip_up m = m × nf_core_sort s m = s.
Proof. destruct m; cbn; try discriminate; split; reflexivity. Qed.

Lemma type_core_finish {Γ Γ' A B n m s s' s0 s0'} :
  erasure_move Γ Γ' ->
  Σ ;;; Γ |- A : tSort s0 -> Σ ;;; Γ' |- B : tSort s0' ->
  whnf Σ Γ A -> whnf Σ Γ' B ->
  normal_derivation Σ (nj_type_whnf Γ A n s) -> normal_derivation Σ (nj_type_whnf Γ' B m s') ->
  nf_el_core n = true -> nf_el_core m = true -> normal_form_eqb Σ n m = true ->
  normal_type_el_eqb Σ s n s' m = true.
Proof.
  intros em tA tB wA wB dA dB cn cm e.
  rw el_gen_generic; [exact cn|].
  destruct (nf_el_core_strip m s' cm) as [-> ->].
  rw e andb_true_r.
  exact (type_exact_sorts em tA tB (type_of_whnf wA dA) (type_of_whnf wB dB) e).
Qed.

(** The rules of weak head normal type forms compare against forms of the
    other side whose subject is not a lift: the other side reduces to a
    weak head normal form and peels its lifts. *)
Definition type_whnf_core Γ A n s : Type :=
  forall Γ' B m s' s0 s0',
    erasure_move Γ Γ' -> ea A = ea B ->
    Σ ;;; Γ |- A : tSort s0 -> Σ ;;; Γ' |- B : tSort s0' ->
    normal_derivation Σ (nj_type_whnf Γ' B m s') -> not_up B -> whnf Σ Γ' B ->
    normal_type_el_eqb Σ s n s' m = true.

(** An arity lift is never a type in weak head normal form: its type is an
    arity product or a sort lift, and it is not neutral. *)
Lemma type_whnf_not_upA {Γ T s' f m S} :
  normal_derivation Σ (nj_type_whnf Γ (tUpA T s' f) m S) -> False.
Proof.
  intro d. depelim d.
  all: try solve [exfalso; eapply PCUICDeepNormalDeterminism.whne_not_upA; eassumption].
  all: try solve [match goal with
    | H : mkApps _ ?l = _ |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    | H : _ = mkApps _ ?l |- _ =>
        destruct l using rev_ind; [discriminate|rewrite mkApps_app in H; discriminate]
    end].
Qed.

Lemma type_whnf_of_core {Γ A n s} :
  erasure_property (nj_whnf Γ A) -> type_whnf_core Γ A n s ->
  erasure_property (nj_type_whnf Γ A n s).
Proof.
  intros ihw core Γ' B m s' s0 s0' em e hA hB d'.
  assert (inr_case : forall B1 m1 s1 s01, ea A = ea B1 -> Σ ;;; Γ' |- B1 : tSort s01 ->
    normal_derivation Σ (nj_type_whnf Γ' B1 m1 s1) -> normal_type_el_eqb Σ s n s1 m1 = true).
  { intros B1 m1 s1 s01 e1 hB1 d1.
    destruct (type_whnf_peel hB1 d1) as [B0 [m0 [sB0 [eB0 [tB0 [d0 [nu el]]]]]]].
    rw (el Σ s n).
    refine (core Γ' B0 m0 sB0 s0 sB0 em _ hA tB0 d0 nu (type_whnf_not_up_whnf d0 nu)).
    rw eB0. exact e1. }
  destruct d' as [d'|d']; [|exact (inr_case _ _ _ _ e hB d')].
  depelim d'. rename d'1 into dr', d'2 into dw'.
  pose proof (fst (ComputationalCertification.computation_type_red_sound
    wfΣ hNorm hInj hHeads dr' hB)) as hB'.
  depelim dr'. rename dr'1 into hr', dr'2 into hw'.
  pose proof (red_whnf_erasure red_refl_erasure ihw (dn_red_refl Σ Γ A) em e hA (sort_relevant hA)
    hB (sort_relevant hB) hr' hw') as eB'.
  exact (inr_case _ _ _ _ eB' hB' dw').
Qed.

Lemma type_sort_erasure {Γ s S} :
  wf_sort Σ s -> wf_sort Σ S -> normal_sort_eqb Σ S (Sort.super s) = true ->
  erasure_property (nj_type_whnf Γ (tSort s) (nfSort s) S).
Proof.
  intros ws wS eS. refine (type_whnf_of_core (whnf_value_erasure (t := tSort s) eq_refl) _).
  intros Γ' B m s' s0 s0' em e hA hB d' nu wB.
  destruct B; cbn in e; try discriminate e;
    try solve [exfalso; exact (type_whnf_not_upA d') | destruct nu].
  injection e as <-.
  pose proof d' as d''. depelim d''.
  - exact (type_core_finish em hA hB (dn_whnf_sort Σ Γ s) wB
      (dn_type_sort Σ Γ s S ws wS eS) d' eq_refl eq_refl (normal_form_eqb_refl Σ _)).
  - exfalso. pose proof (PCUICDeepNormalDeterminism.whne_not_value_former _ _ d''2) as hv.
    discriminate hv.
Qed.

Lemma type_up_erasure {Γ s s' A nA S} :
  wf_sort Σ S -> wf_sort Σ s' -> normal_sort_eqb Σ S s' = true ->
  normal_sort_eqb Σ s s' = false -> leq_sort (global_ext_constraints Σ) s s' ->
  normal_derivation Σ (nj_type_whnf Γ A nA s) -> erasure_property (nj_type_whnf Γ A nA s) ->
  erasure_property (nj_type_whnf Γ (tUp s s' A) (nf_up s s' nA) S).
Proof.
  intros _ _ _ _ _ _ ih Γ' B m s1 s0 s0' em e hA hB d'. rw el_gen_nf_up_l.
  exact (ih Γ' B m s1 s s0' em e (up_code_typing hA) hB d').
Qed.

Lemma nd_neutral_nf {j} (h : normal_derivation Σ j) :
  match j with nj_neutral _ _ n _ _ => neutral_nf n = true | _ => unit end.
Proof. induction h; cbn [neutral_nf] in *; auto. Qed.

Lemma neutral_el_core n : neutral_nf n = true -> nf_el_core n = true.
Proof. destruct n; cbn; try discriminate; reflexivity. Qed.

Lemma type_neutral_erasure {Γ A nA s A' nA' S} :
  wf_sort Σ s ->
  normal_derivation Σ (nj_type Γ A' nA' S) -> erasure_property (nj_type Γ A' nA' S) ->
  normal_derivation Σ (nj_whne Γ A) -> erasure_property (nj_whne Γ A) ->
  normal_derivation Σ (nj_neutral Γ A nA A' S) -> erasure_property (nj_neutral Γ A nA A' S) ->
  normal_type_el_eqb Σ (Sort.super s) (nfSort s) S nA' = true ->
  erasure_property (nj_type_whnf Γ A nA s).
Proof.
  intros ws dA' _ dne ihne dn ihn eS.
  refine (type_whnf_of_core (whnf_ne_erasure ihne) _).
  intros Γ' B m s' s0 s0' em e hA hB d' nu wB.
  pose proof (whne_value_former_erase _ _ dne) as hv. rw e in hv.
  pose proof d' as d''. depelim d''.
  all: try solve [cbn in hv; discriminate hv | destruct nu].
  pose proof (fst (snd ihn Γ' B m _ _ _ _ em e hA hB d''3)) as en.
  exact (type_core_finish em hA hB (dn_whnf_ne Σ Γ A dne) wB
    (dn_type_neutral Σ Γ A nA s A' nA' S ws dA' dne dn eS) d'
    (neutral_el_core _ (nd_neutral_nf dn)) (neutral_el_core _ (nd_neutral_nf d''3)) en).
Qed.

Lemma type_ind_erasure {Γ i u args md id S nargs} :
  declared_inductive Σ i md id ->
  ind_var i md id = None ->
  consistent_instance_ext Σ md.(ind_universes) u -> wf_sort Σ S ->
  normal_sort_eqb Σ S id.(ind_sort)@[u] = true ->
  normal_derivation Σ (nj_args Γ args (List.rev (ind_telescope md id u)) nargs) ->
  erasure_property (nj_args Γ args (List.rev (ind_telescope md id u)) nargs) ->
  erasure_property (nj_type_whnf Γ (tInd i u args) (nfInd i (normal_instance u) nargs) S).
Proof.
  intros hd hv0 cu wS eS da iha.
  refine (type_whnf_of_core (whnf_value_erasure (t := tInd i u args) eq_refl) _).
  intros Γ' B m s' s0 s0' em e hA hB d' nu wB.
  pose proof d' as d''. depelim d''.
  all: try solve [cbn in e; discriminate e | destruct nu].
  all: try solve [exfalso; match goal with hn : normal_derivation _ (nj_whne _ _) |- _ =>
    pose proof (whne_value_former_erase _ _ hn) as hv end; rw -e in hv; discriminate hv].
  all: cbn in e; injection e as <- <- eargs.
  all: assert (mdecl = md × idecl = id) as [-> ->] by
    (pose proof hd as hg; pose proof d as hg';
     unshelve eapply declared_inductive_to_gen in hg; tea;
     unshelve eapply declared_inductive_to_gen in hg'; tea;
     destruct (declared_inductive_inj hg' hg) as [-> ->]; now split).
  2: { exfalso. congruence. }
  pose proof (wfΓ := typing_wf_local hA).
  destruct (conv_boundary_ind_telescope wfΓ hd cu) as [hwtel _].
  assert (etel : tel_rel Γ Γ' (List.rev (ind_telescope md id u))
                   (List.rev (ind_telescope md id u))).
  { pose proof (tel_rel_conv_subslet em.1 (List.rev (ind_telescope md id u)) [] [] [])
      as h. rw !subst_telescope_empty in h. apply h; [|constructor].
    rw List.rev_involutive. exact hwtel. }
  pose proof (iha Γ' args0 _ nargs0 em (args_agree_of_erase eargs)
    (ComputationalCertification.certification_ind_args wfΣ hd hA)
    (ComputationalCertification.certification_ind_args wfΣ hd hB) etel d'') as en.
  refine (type_core_finish em hA hB (dn_whnf_ind Σ Γ i u args) wB
    (dn_type_ind Σ Γ i u args md id S nargs hd hv0 cu wS eS da) d' eq_refl eq_refl _).
  cbn [normal_form_eqb]. rw eqb_refl normal_form_eqb_refl en. reflexivity.
Qed.

Lemma type_indV_erasure {Γ i u args md id v S nargs} :
  declared_inductive Σ i md id ->
  ind_var i md id = Some v ->
  consistent_instance_ext Σ md.(ind_universes) u -> wf_sort Σ S ->
  normal_sort_eqb Σ S id.(ind_sort)@[u] = true ->
  normal_derivation Σ (nj_args Γ args (List.rev (ind_telescope md id u)) nargs) ->
  erasure_property (nj_args Γ args (List.rev (ind_telescope md id u)) nargs) ->
  erasure_property (nj_type_whnf Γ (tInd i u args) 
    (nfIndV i id.(ind_sort)@[u] (masked_instance v u)
      (el_args u (ind_declared_telescope md id) nargs)) S).
Proof.
  intros hd hv0 cu wS eS da iha.
  refine (type_whnf_of_core (whnf_value_erasure (t := tInd i u args) eq_refl) _).
  intros Γ' B m s' s0 s0' em e hA hB d' nu wB.
  pose proof d' as d''. depelim d''.
  all: try solve [cbn in e; discriminate e | destruct nu].
  all: try solve [exfalso; match goal with hn : normal_derivation _ (nj_whne _ _) |- _ =>
    pose proof (whne_value_former_erase _ _ hn) as hv end; rw -e in hv; discriminate hv].
  all: cbn in e; injection e as <- <- eargs.
  all: assert (mdecl = md × idecl = id) as [-> ->] by
    (pose proof hd as hg; pose proof d as hg';
     unshelve eapply declared_inductive_to_gen in hg; tea;
     unshelve eapply declared_inductive_to_gen in hg'; tea;
     destruct (declared_inductive_inj hg' hg) as [-> ->]; now split).
  1: { exfalso. congruence. }
  pose proof (wfΓ := typing_wf_local hA).
  destruct (conv_boundary_ind_telescope wfΓ hd cu) as [hwtel _].
  assert (etel : tel_rel Γ Γ' (List.rev (ind_telescope md id u))
                   (List.rev (ind_telescope md id u))).
  { pose proof (tel_rel_conv_subslet em.1 (List.rev (ind_telescope md id u)) [] [] [])
      as h. rw !subst_telescope_empty in h. apply h; [|constructor].
    rw List.rev_involutive. exact hwtel. }
  pose proof (iha Γ' args0 _ nargs0 em (args_agree_of_erase eargs)
    (ComputationalCertification.certification_ind_args wfΣ hd hA)
    (ComputationalCertification.certification_ind_args wfΣ hd hB) etel d'') as en.
  assert (v0 = v) as -> by congruence.
  eapply el_gen_indV_intro; [cbn [nf_strip_up]; reflexivity| |].
  - apply normal_form_eqb_refl.
  - exact (el_args_eqb _ _ _ _ _ en).
Qed.

Lemma prod_parts_typing {Γ na sA sB A B T} :
  Σ ;;; Γ |- tProd na sA sB A B : T ->
  (Σ ;;; Γ |- A : tSort sA) × (Σ ;;; Γ ,, vass na sA A |- B : tSort sB).
Proof.
  intro h.
  assert (hB : Σ ;;; Γ ,, vass na sA A |- B : tSort sB).
  { clear -h. depind h; eauto. }
  split; [|exact hB].
  pose proof (unlift_TypUniv (All_local_env_tip (typing_wf_local hB)).2) as tA.
  exact tA.
Qed.

Lemma type_prod_erasure {Γ na sA sB A B S nA nB} :
  wf_sort Σ S -> isSortRel sA na.(binder_relevance) ->
  normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
  normal_derivation Σ (nj_type Γ A nA sA) -> erasure_property (nj_type Γ A nA sA) ->
  normal_derivation Σ (nj_type (Γ ,, vass na sA A) B nB sB) ->
  erasure_property (nj_type (Γ ,, vass na sA A) B nB sB) ->
  erasure_property (nj_type_whnf Γ (tProd na sA sB A B)
    (nfProd na.(binder_relevance) sA sB nA nB) S).
Proof.
  intros wS hr eS dA ihA dB ihB.
  refine (type_whnf_of_core (whnf_value_erasure (t := tProd na sA sB A B) eq_refl) _).
  intros Γ' P m s' s0 s0' em e hP hP' d' nu wB.
  pose proof d' as d''. depelim d''.
  all: try solve [cbn in e; discriminate e | destruct nu].
  2: { exfalso. pose proof (whne_value_former_erase _ _ d''2) as hv. rw -e in hv.
       discriminate hv. }
  cbn in e. injection e as <- eA eB.
  destruct (prod_parts_typing hP) as [tA tB].
  destruct (prod_parts_typing hP') as [tA0 tB0].
  pose proof (ihA Γ' A0 nA0 sA0 sA sA0 em eA tA tA0 (inl d''1)) as elA.
  pose proof (mvs := normal_ctx_move_sym (typing_wf_local tA) em.1).
  pose proof (computational_type_el_chain mvs tA0 tA d''1 dA
    (normal_type_el_eqb_sym _ _ _ _ _ elA)) as chA.
  pose proof (mvx := normal_ctx_move_vass_chain wfΣ em.1 (typing_wf_local tB0)
    (typing_wf_local tB) chA).
  assert (emx : erasure_move (Γ ,, vass na sA A) (Γ' ,, vass na sA0 A0)).
  { split; [exact mvx|]. rw !erase_bodies_cons em.2. reflexivity. }
  pose proof (ihB _ B0 nB0 sB0 sB sB0 emx eB tB tB0 (inl d''2)) as elB.
  pose proof (computational_type_el_chain mvx tB tB0 dB d''2 elB) as chB.
  pose proof (mvxs := normal_ctx_move_sym (typing_wf_local tB) mvx).
  pose proof (chain_sort_relevance wfΣ hNorm hInj chB tB
    (normal_ctx_move_typing wfΣ mvxs tB0)) as rB.
  assert (rA : relevance_of_sort sA = relevance_of_sort sA0).
  { rw hr e0. reflexivity. }
  apply (el_gen_prod_intro _ _ _ _ _ _ _ _ _ _ sA0 sB0 nA0 nB0);
    [reflexivity| | |exact elA|exact elB].
  - rw rA. apply eqb_refl.
  - rw rB. apply eqb_refl.
Qed.

(** * Weak head normal forms of terms *)

Lemma chain_move {Δ Γ X Y} :
  normal_ctx_move Σ Δ Γ -> Chain Σ Γ X Y -> Chain Σ Δ X Y.
Proof.
  intros mv ch.
  induction ch as [X|X Y W [r st] ch IH|X s s' W h w l ch IH|X s s' W h w l ch IH].
  - exact (chain_nil _ _ _).
  - exact (chain_cons (existT _ r (normal_ctx_move_conv wfΣ mv st)) IH).
  - exact (chain_raise (normal_ctx_move_typing wfΣ mv h) w l IH).
  - exact (chain_lower (normal_ctx_move_typing wfΣ mv h) w l IH).
Qed.

Lemma relevant_type {Γ A s} :
  Σ ;;; Γ |- A : tSort s -> Sort.is_sprop s = false -> is_relevant typing Σ Γ A.
Proof.
  intros h hs. exists s. split; [exact h|]. constructor.
  destruct s; cbn in *; try reflexivity; discriminate hs.
Qed.

Lemma normal_sort_eqb_is_sprop {s s'} :
  normal_sort_eqb Σ s s' = true -> Sort.is_sprop s = Sort.is_sprop s'.
Proof.
  intro e. destruct s, s'; cbn in *; try reflexivity; discriminate e.
Qed.

(** The other side's weak head normal form at a tower of lifts is read at
    the type under the tower. *)
Lemma normal_whnf_peel {Γ' Δ} (mv : forall X T, Σ ;;; Γ' |- X : T -> Σ ;;; Δ |- X : T)
    B : forall u m mB s',
  Σ ;;; Γ' |- B : tSort s' -> Sort.is_sprop s' = false ->
  normal_derivation Σ (nj_normal_whnf Γ' u m B mB s') ->
  ∑ B0 mB0 s0, (Σ ;;; Γ' |- B0 : tSort s0) × Sort.is_sprop s0 = false ×
    normal_derivation Σ (nj_normal_whnf Γ' u m B0 mB0 s0) × not_up B0 ×
    Chain Σ Δ B B0.
Proof.
  induction B; intros uu1 mm1 mB1 sB1 hB1 hs1 dd1.
  all: try solve [exact (existT _ _ (existT _ mB1 (existT _ sB1
    (hB1, (hs1, (dd1, (I, chain_nil _ _ _)))))))].
  all: try solve [exfalso; exact (upA_not_type hB1)].
  depelim dd1.
  all: try solve [simp prim_type in H; discriminate H | contradiction].
  - rename dd1_1 into dw, dd1_2 into din.
    pose proof (up_code_typing hB1) as tB0.
    assert (hs0 : Sort.is_sprop s = false).
    { rw (leq_sort_is_sprop l) -(normal_sort_eqb_is_sprop e) . exact hs1. }
    destruct (IHB _ _ _ _ tB0 hs0 din) as [B2 [mB2 [s2 [tB2 [hs2 [d2 [nu ch]]]]]]].
    exists B2, mB2, s2. exact (tB2, (hs2, (d2, (nu, chain_lower (mv _ _ tB0) w0 l ch)))).
Qed.

Definition normal_whnf_core Γ t n A (nA : normal_form) s : Type :=
  forall Γ' u m B mB s',
    erasure_move Γ Γ' -> ea t = ea u ->
    Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ' |- B : tSort s' ->
    Σ ;;; Γ |- t : A -> Σ ;;; Γ' |- u : B -> Chain Σ Γ A B ->
    normal_derivation Σ (nj_normal_whnf Γ' u m B mB s') -> Sort.is_sprop s' = false ->
    not_up B -> normal_form_eqb Σ n m = true.

Lemma normal_whnf_of_core {Γ t n A nA s} :
  erasure_property (nj_whnf Γ t) ->
  normal_whnf_core Γ t n A nA s -> erasure_property (nj_normal_whnf Γ t n A nA s).
Proof.
  intros ihw core hs Γ' u m B mB s' em e tA tB tt tu ch d'.
  pose proof (mvs := normal_ctx_move_sym (typing_wf_local tA) em.1).
  assert (inr_case : forall u1 B1 mB1 s1, ea t = ea u1 -> Σ ;;; Γ' |- B1 : tSort s1 ->
    Σ ;;; Γ' |- u1 : B1 -> Chain Σ Γ A B1 ->
    normal_derivation Σ (nj_normal_whnf Γ' u1 m B1 mB1 s1) -> Sort.is_sprop s1 = false ->
    normal_form_eqb Σ n m = true).
  { intros u1 B1 mB1 s1 e1 tB1 tu1 ch1 d1 hs1.
    destruct (normal_whnf_peel (fun X T h => normal_ctx_move_typing wfΣ mvs h) B1 u1 m mB1 s1
      tB1 hs1 d1) as [B0 [mB0 [s0 [tB0 [hs0 [d0 [nu ch0]]]]]]].
    pose proof (chain_retype wfΣ (chain_move em.1 ch0) tu1) as tu0.
    exact (core Γ' u1 m B0 mB0 s0 em e1 tA tB0 tt tu0 (chain_trans ch1 ch0) d0 hs0 nu). }
  destruct d' as [d'|[d' hs']]; [|exact (inr_case _ _ _ _ e tB tu ch d' hs')].
  depelim d'.
  - rename d'1 into drt, d'2 into drm, d'3 into dwn.
    pose proof (ComputationalCertification.computation_type_red_sound
      wfΣ hNorm hInj hHeads drt tB) as [tB' cB].
    pose proof (fst (ComputationalCertification.computation_term_red_sound
      wfΣ hNorm hInj hHeads drm tu)) as tu'.
    pose proof (chB := chain_cons (existT _ s' cB) (chain_nil Σ Γ' _)).
    pose proof (chain_retype wfΣ chB tu') as tu''.
    pose proof drm as drm'. depelim drm'. rename drm'1 into hr', drm'2 into hw'.
    pose proof (red_whnf_erasure red_refl_erasure ihw (dn_red_refl Σ Γ t) em e tt
      (relevant_type tA hs) tu (relevant_type tB e0) hr' hw') as eu.
    exact (inr_case _ _ _ _ eu tB' tu'' (chain_trans ch (chain_move mvs chB)) dwn e0).
  - exfalso.
    pose proof (chain_sort_relevance wfΣ hNorm hInj ch tA
      (normal_ctx_move_typing wfΣ mvs tB)) as r.
    destruct s; cbn in r, hs; discriminate.
Qed.

(** ** Sorts of erasure equal type codes *)

Lemma ind_sort_of {Γ i u args s} :
  Σ ;;; Γ |- tInd i u args : tSort s ->
  ∑ md id, declared_inductive Σ i md id × normal_sort_eqb Σ s id.(ind_sort)@[u] = true.
Proof.
  intro h.
  pose proof (wfΓ := typing_wf_local h).
  assert (inv : ∑ md id, declared_inductive Σ i md id
    × consistent_instance_ext Σ md.(ind_universes) u
    × ctx_inst (typing Σ) Γ args (List.rev (ind_telescope md id u))).
  { clear -h wfΓ. remember (tSort s) as T eqn:eT. clear eT wfΓ.
    depind h; eauto. }
  destruct inv as [md [id [hd [cu ci]]]].
  exists md, id. split; [exact hd|].
  apply normal_sort_eqb_spec.
  exact (sort_of_type_compare wfΣ hNorm hInj h (type_Ind _ _ _ _ _ _ _ wfΓ hd cu ci)).
Qed.

(** Two type codes in one context with equal erasures, one a sort or an
    inductive and the other no lift, live at comparable sorts. *)
Lemma code_sorts_agree {Δ X Y sX sY} :
  Σ ;;; Δ |- X : tSort sX -> Σ ;;; Δ |- Y : tSort sY ->
  ea X = ea Y -> not_up X -> not_up Y ->
  match X with tSort _ | tInd _ _ _ => True | _ => False end ->
  normal_sort_eqb Σ sX sY = true.
Proof.
  intros hX hY e nX nY f.
  destruct X; try contradiction; destruct Y; cbn in e; try discriminate e; try contradiction;
    try solve [exfalso; exact (upA_not_type hY)].
  - injection e as <-. apply normal_sort_eqb_spec. exact (sort_of_type_compare wfΣ hNorm hInj hX hY).
  - injection e as <- <- _.
    destruct (ind_sort_of hX) as [md [id [hd e1]]].
    destruct (ind_sort_of hY) as [md' [id' [hd' e2]]].
    pose proof hd as hg. pose proof hd' as hg'.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    destruct (declared_inductive_inj hg' hg) as [-> ->].
    exact (normal_sort_eqb_trans _ _ _ _ e1 (normal_sort_eqb_sym _ _ _ e2)).
Qed.

(** A stuck lift at a sort cannot have the erasure of a sort or an inductive
    read at the same sort: its code sits at the source sort, strictly below. *)
Lemma up_code_clash {Δ t S s1 s2 A1 S2} :
  Σ ;;; Δ |- t : tSort S -> not_up t -> value_former (ea t) = true ->
  Chain Σ Δ (tSort S) (tSort S2) -> normal_sort_eqb Σ S2 s2 = true ->
  normal_sort_eqb Σ s1 s2 = false -> whnf Σ Δ (tUp s1 s2 A1) ->
  Σ ;;; Δ |- A1 : tSort s1 -> ea A1 = ea t -> False.
Proof.
  intros ht nt vt ch e2 ne w hA1 e.
  assert (ef : match A1 with tSort _ | tInd _ _ _ => True | _ => False end).
  { depelim w; try exact I; exfalso.
    all: try solve [exact (PCUICDeepNormalDeterminism.whne_not_up _ _ _ _ w)
                   |apply mkApps_eq_up in H; discriminate H
                   |symmetry in H; apply mkApps_eq_up in H; discriminate H].
    pose proof (whne_value_former_erase _ _ w) as hv. rw e0 vt in hv. discriminate hv. }
  pose proof (code_sorts_agree hA1 ht e ltac:(destruct A1; cbn; tauto) nt ef) as e1.
  pose proof (chain_sorts_collapse wfΣ hNorm hInj (typing_wf_local ht)
    (typing_wf_sort wfΣ ht) ch) as cS.
  assert (eS : normal_sort_eqb Σ S S2 = true) by now apply normal_sort_eqb_spec.
  pose proof (normal_sort_eqb_trans _ _ _ _ e1 (normal_sort_eqb_trans _ _ _ _ eS e2)) as h.
  rw h in ne. discriminate ne.
Qed.

Lemma not_up_core {T} : not_up T -> lift_core T = T.
Proof. destruct T; cbn; try reflexivity; contradiction. Qed.

(** A weak head normal type chained to a sort is a sort. *)
Lemma sort_chain_sort {Δ S B sB} :
  Σ ;;; Δ |- tSort S : tSort (Sort.super S) -> Σ ;;; Δ |- B : tSort sB ->
  TypingCertificates.whnf Σ Δ B -> not_up B -> Chain Σ Δ (tSort S) B -> ∑ S2, B = tSort S2.
Proof.
  intros hS hB wB nB ch.
  pose proof (chain_ctor_agree wfΣ hNorm hInj hS hB (TypingCertificates.dn_whnf_sort Σ Δ S) wB eq_refl
    (not_up_core nB) ch) as ag.
  depelim ag.
  - exists s'. reflexivity.
  - exfalso. exact (certified_whne_not_sort w).
  - exfalso. match goal with h : lift_pair _ _ _ _ |- _ => depelim h end.
Qed.

Lemma neutral_erase_not_value {Γ t n A s} :
  normal_derivation Σ (nj_neutral Γ t n A s) -> value_former (ea t) = false.
Proof.
  intro h. exact (whne_value_former_erase _ _
    (PCUICDeepNormalDeterminism.normal_derivation_neutral_whne h)).
Qed.

(** The other side's normal form of a stuck lift at a sort, against a sort or
    an inductive. *)
Ltac up_side_clash :=
  match goal with
  | em : erasure_move _ _, e : ea ?t = ea (tUp _ _ ?A1), tt : _ ;;; _ |- ?t : _,
    tu : _ ;;; _ |- tUp _ _ ?A1 : _, ch : Chain _ _ _ _,
    hw : normal_derivation _ (PCUICDeepNormal.nj_whnf _ (tUp _ _ ?A1)),
    e1 : normal_sort_eqb _ _ _ = true, e2 : normal_sort_eqb _ _ _ = false |- _ =>
    exfalso; refine (up_code_clash (normal_ctx_move_typing wfΣ em.1 tt) I eq_refl
      (chain_move em.1 ch) e1 e2 hw (up_code_typing tu) (eq_sym e))
  end.

Lemma normal_sort_erasure {Γ s S U} :
  wf_sort Σ s -> normal_derivation Σ (nj_type_whnf Γ (tSort S) (nfSort S) U) ->
  normal_sort_eqb Σ S (Sort.super s) = true ->
  erasure_property (nj_normal_whnf Γ (tSort s) (nfSort s) (tSort S) (nfSort S) U).
Proof.
  intros ws dS eS.
  refine (normal_whnf_of_core (whnf_value_erasure (t := tSort s) eq_refl) _).
  intros Γ' u m B mB s' em e tA tB tt tu ch d' hs' nu.
  pose proof (mvs := normal_ctx_move_sym (typing_wf_local tA) em.1).
  pose proof (hS := type_Sort _ _ _ (typing_wf_local tA) (typing_wf_sort wfΣ tt)).
  assert (shape : TypingCertificates.whnf Σ Γ B -> ∑ S2, B = tSort S2).
  { intro wB. exact (sort_chain_sort hS (normal_ctx_move_typing wfΣ mvs tB) wB nu ch). }
  pose proof d' as d''. depelim d''.
  all: try solve [cbn in e; discriminate e | destruct nu].
  all: try solve [exfalso; destruct (shape (TypingCertificates.dn_whnf_prod _ _ _ _ _ _ _)) as [? ex];
    discriminate ex].
  all: try solve [exfalso; destruct (shape (TypingCertificates.dn_whnf_ind _ _ _ _ _)) as [? ex];
    discriminate ex].
  - cbn in e. injection e as <-. cbn. apply normal_sort_eqb_refl.
  - exfalso. match goal with hn : normal_derivation _ (nj_neutral _ u _ _ _) |- _ =>
      pose proof (neutral_erase_not_value hn) as hv end.
    rw -e in hv. discriminate hv.
  - up_side_clash.
Qed.

Lemma normal_ind_erasure {Γ i u args md id S U nargs} :
  declared_inductive Σ i md id ->
  ind_var i md id = None ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  normal_derivation Σ (nj_type_whnf Γ (tSort S) (nfSort S) U) ->
  normal_sort_eqb Σ S id.(ind_sort)@[u] = true ->
  normal_derivation Σ (nj_args Γ args (List.rev (ind_telescope md id u)) nargs) ->
  erasure_property (nj_args Γ args (List.rev (ind_telescope md id u)) nargs) ->
  erasure_property (nj_normal_whnf Γ (tInd i u args) (nfInd i (normal_instance u) nargs)
    (tSort S) (nfSort S) U).
Proof.
  intros hd hv0 cu dS eS da iha.
  refine (normal_whnf_of_core (whnf_value_erasure (t := tInd i u args) eq_refl) _).
  intros Γ' u' m B mB s' em e tA tB tt tu ch d' hs' nu.
  pose proof (mvs := normal_ctx_move_sym (typing_wf_local tA) em.1).
  pose proof (hS := type_Sort _ _ _ (typing_wf_local tA) (typing_wf_sort wfΣ tt)).
  assert (shape : TypingCertificates.whnf Σ Γ B -> ∑ S2, B = tSort S2).
  { intro wB. exact (sort_chain_sort hS (normal_ctx_move_typing wfΣ mvs tB) wB nu ch). }
  pose proof d' as d''. depelim d''.
  all: try solve [cbn in e; discriminate e | destruct nu].
  all: try solve [exfalso; destruct (shape (TypingCertificates.dn_whnf_prod _ _ _ _ _ _ _)) as [? ex];
    discriminate ex].
  all: try solve [exfalso; destruct (shape (TypingCertificates.dn_whnf_ind _ _ _ _ _)) as [? ex];
    discriminate ex].
  all: try solve [up_side_clash].
  all: try solve [exfalso; match goal with hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (neutral_erase_not_value hn) as hv end; rw -e in hv; discriminate hv].
  all: cbn in e; injection e as <- <- eargs.
  all: assert (mdecl = md × idecl = id) as [-> ->] by
    (pose proof hd as hg; pose proof d as hg';
     unshelve eapply declared_inductive_to_gen in hg; tea;
     unshelve eapply declared_inductive_to_gen in hg'; tea;
     destruct (declared_inductive_inj hg' hg) as [-> ->]; now split).
  2: { exfalso. congruence. }
  pose proof (wfΓ := typing_wf_local tA).
  destruct (conv_boundary_ind_telescope wfΓ hd cu) as [hwtel _].
  assert (etel : tel_rel Γ Γ' (List.rev (ind_telescope md id u))
                   (List.rev (ind_telescope md id u))).
  { pose proof (tel_rel_conv_subslet em.1 (List.rev (ind_telescope md id u)) [] [] [])
      as h. rw !subst_telescope_empty in h. apply h; [|constructor].
    rw List.rev_involutive. exact hwtel. }
  pose proof (iha Γ' args0 _ nargs0 em (args_agree_of_erase eargs)
    (ComputationalCertification.certification_ind_args wfΣ hd tt)
    (ComputationalCertification.certification_ind_args wfΣ hd tu) etel d''2) as en.
  cbn [normal_form_eqb]. rw eqb_refl normal_form_eqb_refl en. reflexivity.
Qed.

Lemma normal_indV_erasure {Γ i u args md id v S U nargs} :
  declared_inductive Σ i md id ->
  ind_var i md id = Some v ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  normal_derivation Σ (nj_type_whnf Γ (tSort S) (nfSort S) U) ->
  normal_sort_eqb Σ S id.(ind_sort)@[u] = true ->
  normal_derivation Σ (nj_args Γ args (List.rev (ind_telescope md id u)) nargs) ->
  erasure_property (nj_args Γ args (List.rev (ind_telescope md id u)) nargs) ->
  erasure_property (nj_normal_whnf Γ (tInd i u args) 
    (nfIndV i id.(ind_sort)@[u] (masked_instance v u)
      (el_args u (ind_declared_telescope md id) nargs))
    (tSort S) (nfSort S) U).
Proof.
  intros hd hv0 cu dS eS da iha.
  refine (normal_whnf_of_core (whnf_value_erasure (t := tInd i u args) eq_refl) _).
  intros Γ' u' m B mB s' em e tA tB tt tu ch d' hs' nu.
  pose proof (mvs := normal_ctx_move_sym (typing_wf_local tA) em.1).
  pose proof (hS := type_Sort _ _ _ (typing_wf_local tA) (typing_wf_sort wfΣ tt)).
  assert (shape : TypingCertificates.whnf Σ Γ B -> ∑ S2, B = tSort S2).
  { intro wB. exact (sort_chain_sort hS (normal_ctx_move_typing wfΣ mvs tB) wB nu ch). }
  pose proof d' as d''. depelim d''.
  all: try solve [cbn in e; discriminate e | destruct nu].
  all: try solve [exfalso; destruct (shape (TypingCertificates.dn_whnf_prod _ _ _ _ _ _ _)) as [? ex];
    discriminate ex].
  all: try solve [exfalso; destruct (shape (TypingCertificates.dn_whnf_ind _ _ _ _ _)) as [? ex];
    discriminate ex].
  all: try solve [up_side_clash].
  all: try solve [exfalso; match goal with hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (neutral_erase_not_value hn) as hv end; rw -e in hv; discriminate hv].
  all: cbn in e; injection e as <- <- eargs.
  all: assert (mdecl = md × idecl = id) as [-> ->] by
    (pose proof hd as hg; pose proof d as hg';
     unshelve eapply declared_inductive_to_gen in hg; tea;
     unshelve eapply declared_inductive_to_gen in hg'; tea;
     destruct (declared_inductive_inj hg' hg) as [-> ->]; now split).
  1: { exfalso. congruence. }
  pose proof (wfΓ := typing_wf_local tA).
  destruct (conv_boundary_ind_telescope wfΓ hd cu) as [hwtel _].
  assert (etel : tel_rel Γ Γ' (List.rev (ind_telescope md id u))
                   (List.rev (ind_telescope md id u))).
  { pose proof (tel_rel_conv_subslet em.1 (List.rev (ind_telescope md id u)) [] [] [])
      as h. rw !subst_telescope_empty in h. apply h; [|constructor].
    rw List.rev_involutive. exact hwtel. }
  pose proof (iha Γ' args0 _ nargs0 em (args_agree_of_erase eargs)
    (ComputationalCertification.certification_ind_args wfΣ hd tt)
    (ComputationalCertification.certification_ind_args wfΣ hd tu) etel d''2) as en.
  assert (v0 = v) as -> by congruence.
  cbn [normal_form_eqb]. rw eqb_refl normal_sort_eqb_refl normal_form_eqb_refl.
  cbn [andb]. exact (el_args_eqb _ _ _ _ _ en).
Qed.

Lemma normal_prod_erasure {Γ na sA sB A B S U nA nB} :
  isSortRel sA na.(binder_relevance) ->
  normal_derivation Σ (nj_type_whnf Γ (tSort S) (nfSort S) U) ->
  normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
  normal_derivation Σ (nj_type Γ A nA sA) -> erasure_property (nj_type Γ A nA sA) ->
  normal_derivation Σ (nj_type (Γ ,, vass na sA A) B nB sB) ->
  erasure_property (nj_type (Γ ,, vass na sA A) B nB sB) ->
  erasure_property (nj_normal_whnf Γ (tProd na sA sB A B)
    (nfProd na.(binder_relevance) sA sB nA nB) (tSort S) (nfSort S) U).
Proof.
  intros hr dS eS dA ihA dB ihB.
  refine (normal_whnf_of_core (whnf_value_erasure (t := tProd na sA sB A B) eq_refl) _).
  intros Γ' u' m Bt mB s' em e tSA tB hP hP' ch d' hs' nu.
  pose proof (mvs := normal_ctx_move_sym (typing_wf_local tSA) em.1).
  pose proof (hS := type_Sort _ _ _ (typing_wf_local tSA) (typing_wf_sort wfΣ hP)).
  assert (shape : TypingCertificates.whnf Σ Γ Bt -> ∑ S2, Bt = tSort S2).
  { intro wB. exact (sort_chain_sort hS (normal_ctx_move_typing wfΣ mvs tB) wB nu ch). }
  pose proof d' as d''. depelim d''.
  all: try solve [cbn in e; discriminate e | destruct nu].
  all: try solve [exfalso; destruct (shape (TypingCertificates.dn_whnf_prod _ _ _ _ _ _ _)) as [? ex];
    discriminate ex].
  all: try solve [exfalso; destruct (shape (TypingCertificates.dn_whnf_ind _ _ _ _ _)) as [? ex];
    discriminate ex].
  all: try solve [exfalso; match goal with hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (neutral_erase_not_value hn) as hv end; rw -e in hv; discriminate hv].
  all: try solve [up_side_clash].
  cbn in e. injection e as <- eA eB.
  destruct (prod_parts_typing hP) as [tA tB'].
  destruct (prod_parts_typing hP') as [tA0 tB0].
  pose proof (ihA Γ' A0 nA0 sA0 sA sA0 em eA tA tA0 (inl d''2)) as elA.
  pose proof (computational_type_el_chain mvs tA0 tA d''2 dA
    (normal_type_el_eqb_sym _ _ _ _ _ elA)) as chA.
  pose proof (mvx := normal_ctx_move_vass_chain wfΣ em.1 (typing_wf_local tB0)
    (typing_wf_local tB') chA).
  assert (emx : erasure_move (Γ ,, vass na sA A) (Γ' ,, vass na sA0 A0)).
  { split; [exact mvx|]. rw !erase_bodies_cons em.2. reflexivity. }
  pose proof (ihB _ B0 nB0 sB0 sB sB0 emx eB tB' tB0 (inl d''3)) as elB.
  pose proof (computational_type_el_chain mvx tB' tB0 dB d''3 elB) as chB.
  pose proof (mvxs := normal_ctx_move_sym (typing_wf_local tB') mvx).
  pose proof (chain_sort_relevance wfΣ hNorm hInj chB tB'
    (normal_ctx_move_typing wfΣ mvxs tB0)) as rB.
  assert (rA : relevance_of_sort sA = relevance_of_sort sA0).
  { rw hr e0. reflexivity. }
  pose proof (chain_sorts_collapse wfΣ hNorm hInj (typing_wf_local tSA)
    (typing_wf_sort wfΣ hP) ch) as cS.
  assert (eS2 : normal_sort_eqb Σ S S0 = true) by now apply normal_sort_eqb_spec.
  assert (esop : normal_sort_eqb Σ (Sort.sort_of_product sA sB)
    (Sort.sort_of_product sA0 sB0) = true).
  { exact (normal_sort_eqb_trans _ _ _ _ (normal_sort_eqb_sym _ _ _ eS)
      (normal_sort_eqb_trans _ _ _ _ eS2 e1)). }
  cbn [normal_form_eqb]. rw rA rB elA elB esop !eqb_refl. reflexivity.
Qed.

(** The form of a weak head normal type that is neither a product nor a lift
    is compared exactly. *)
Lemma type_whnf_form_cases {Γ A n s} :
  normal_derivation Σ (nj_type_whnf Γ A n s) ->
  (match A with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end) ->
  (nf_el_core n = true) + (∑ i s0 m a, n = nfIndV i s0 m a).
Proof.
  intros d h. depelim d; try contradiction.
  all: first [left; reflexivity|right; do 4 eexists; reflexivity|
    left; match goal with hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      exact (neutral_el_core _ (nd_neutral_nf hn)) end].
Qed.

Lemma nf_up_core s s' n : nf_el_core n = true -> nf_up s s' n = nfUp s s' n.
Proof. destruct n; cbn; try discriminate; reflexivity. Qed.

(** The code of a stuck lift is weak head neutral, an inductive or a sort. *)
Lemma whnf_up_inv {Γ s s' A} : normal_derivation Σ (PCUICDeepNormal.nj_whnf Γ (tUp s s' A)) ->
  normal_derivation Σ (nj_whne Γ A) + (∑ i u args, A = tInd i u args) + (∑ k, A = tSort k).
Proof.
  intro w. depelim w.
  all: try solve [exfalso; first [exact (PCUICDeepNormalDeterminism.whne_not_up _ _ _ _ w)
                   |apply mkApps_eq_up in H; discriminate H
                   |symmetry in H; apply mkApps_eq_up in H; discriminate H]].
  - left; left. exact w.
  - left; right. exists i, u, args. reflexivity.
  - right. exists k. reflexivity.
Qed.

Lemma whnf_up_code_shape {Γ s s' A} : normal_derivation Σ (PCUICDeepNormal.nj_whnf Γ (tUp s s' A)) ->
  match A with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end.
Proof.
  intro w. destruct (whnf_up_inv w) as [[wA|[i [u [args ->]]]]|[k ->]]; cbn; try exact I.
  destruct A; try exact I.
  all: first [exact (PCUICDeepNormalDeterminism.whne_not_up _ _ _ _ wA)
             |pose proof (PCUICDeepNormalDeterminism.whne_not_value_former _ _ wA) as hv;
              cbn in hv; discriminate hv].
Qed.

(** A weak head neutral code and a neutral of equal erasure read at a sort
    live at comparable sorts. *)
Lemma neutral_code_sort {Γ Γ' A nA s u m S2 mS sU A' nA' s''} :
  erasure_move Γ Γ' -> ea A = ea u ->
  Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ' |- u : tSort S2 ->
  normal_derivation Σ (nj_type_whnf Γ A nA s) -> erasure_property (nj_type_whnf Γ A nA s) ->
  match A with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end ->
  normal_derivation Σ (nj_type_whnf Γ' (tSort S2) mS sU) ->
  normal_derivation Σ (nj_neutral Γ' u m A' s'') ->
  normal_derivation Σ (nj_type Γ' A' nA' s'') ->
  normal_type_el_eqb Σ sU mS s'' nA' = true ->
  normal_sort_eqb Σ s S2 = true.
Proof.
  intros em e tA tu dA ihA shA dS dn dA' el.
  pose proof (dne := PCUICDeepNormalDeterminism.normal_derivation_neutral_whne dn).
  cbn [neutral_whne_property] in dne.
  depelim dS.
  2: { exfalso. pose proof (PCUICDeepNormalDeterminism.whne_not_value_former _ _ dS2) as hv.
       discriminate hv. }
  rename e0 into eU.
  assert (el' : normal_type_el_eqb Σ (Sort.super S2) (nfSort S2) s'' nA' = true).
  { rw (el_gen_generic (normal_form_eqb Σ) Σ sU (nfSort S2) s'' nA' eq_refl) in el.
    rw (el_gen_generic (normal_form_eqb Σ) Σ (Sort.super S2) (nfSort S2) s'' nA' eq_refl).
    apply andb_true_iff in el as [e1 e2]. apply andb_true_iff; split; [|exact e2].
    exact (normal_sort_eqb_trans _ _ _ _ (normal_sort_eqb_sym _ _ _ eU) e1). }
  pose proof (dt := dn_type_neutral Σ Γ' u m S2 A' nA' s'' (typing_wf_sort wfΣ tu) dA' dne dn el').
  pose proof (ihA Γ' u m S2 s S2 em e tA tu (inr dt)) as h.
  destruct (type_whnf_form_cases dA shA) as [core|[i0 [s1 [m1 [a1 ->]]]]].
  2:{ exfalso. destruct (el_gen_indV_inv _ _ _ _ _ _ _ _ _ h) as [s2 [m2 [a2 [es _]]]].
      pose proof (nd_neutral_nf dn) as hn. cbn in hn.
      destruct m; cbn in hn, es; discriminate. }
  rw (el_gen_generic (normal_form_eqb Σ) Σ s nA S2 m core) in h.
  destruct (nf_el_core_strip m S2 (neutral_el_core _ (nd_neutral_nf dn))) as [_ hc].
  rw hc in h. apply andb_true_iff in h as [h _]. exact h.
Qed.

Lemma normal_up_erasure {Γ s s' A nA S U} :
  wf_sort Σ S -> normal_derivation Σ (nj_type_whnf Γ (tSort S) (nfSort S) U) ->
  normal_sort_eqb Σ S s' = true -> normal_sort_eqb Σ s s' = false ->
  leq_sort (global_ext_constraints Σ) s s' ->
  normal_derivation Σ (PCUICDeepNormal.nj_whnf Γ (tUp s s' A)) ->
  erasure_property (PCUICDeepNormal.nj_whnf Γ (tUp s s' A)) ->
  normal_derivation Σ (nj_type_whnf Γ A nA s) -> erasure_property (nj_type_whnf Γ A nA s) ->
  erasure_property (nj_normal_whnf Γ (tUp s s' A) (nf_up s s' nA) (tSort S) (nfSort S) U).
Proof.
  intros wS dS eS ne le dw ihw dA ihA.
  refine (normal_whnf_of_core ihw _).
  intros Γ' u m B mB s1 em e tA tB tt tu ch d' hs' nu.
  pose proof (mvs := normal_ctx_move_sym (typing_wf_local tA) em.1).
  pose proof (hS := type_Sort _ _ _ (typing_wf_local tA) (typing_wf_sort wfΣ tt)).
  assert (shape : TypingCertificates.whnf Σ Γ B -> ∑ S2, B = tSort S2).
  { intro wB. exact (sort_chain_sort hS (normal_ctx_move_typing wfΣ mvs tB) wB nu ch). }
  pose proof (tA0 := up_code_typing tt).
  pose proof (shA := whnf_up_code_shape dw).
  cbn in e.
  assert (clash : forall S2, Σ ;;; Γ' |- u : tSort S2 -> Chain Σ Γ (tSort S) (tSort S2) ->
    not_up u -> value_former (ea u) = true -> False).
  { intros S2 tu2 ch2 nu2 vu.
    exact (up_code_clash (normal_ctx_move_typing wfΣ mvs tu2) nu2 vu (chain_sym ch2) eS ne dw
      tA0 e). }
  pose proof d' as d''. depelim d''.
  all: try solve [destruct nu].
  all: try solve [exfalso; destruct (shape (TypingCertificates.dn_whnf_prod _ _ _ _ _ _ _)) as [? ex];
    discriminate ex].
  all: try solve [exfalso; destruct (shape (TypingCertificates.dn_whnf_ind _ _ _ _ _)) as [? ex];
    discriminate ex].
  all: try solve [exfalso; exact (clash _ tu ch I eq_refl)].
  all: try solve [exfalso; destruct (whnf_up_inv dw) as [[wA|[? [? [? ->]]]]|[? ->]];
    [pose proof (whne_value_former_erase _ _ wA) as hv; rw e in hv; discriminate hv
    |cbn in e; discriminate e|cbn in e; discriminate e]].
  all: pose proof (cS0 := fun S2 (ch2 : Chain Σ Γ (tSort S) (tSort S2)) =>
    chain_sorts_collapse wfΣ hNorm hInj (typing_wf_local tA) wS ch2).
  - exfalso. rename d''1 into dB, d''2 into dn, d''3 into dA', e2 into el.
    pose proof (ComputationalCertification.computational_derivation_certification
      wfΣ hNorm hInj hHeads (type_whnf_not_up_whnf dB nu) _ tB) as wB.
    destruct (sort_chain_sort (normal_ctx_move_typing wfΣ em.1 hS) tB wB nu
      (chain_move em.1 ch)) as [S2 ->].
    pose proof (neutral_code_sort em e tA0 tu dA ihA shA dB dn dA' el) as h1.
    assert (h2 : normal_sort_eqb Σ S S2 = true) by (apply normal_sort_eqb_spec; exact (cS0 _ ch)).
    pose proof (normal_sort_eqb_trans _ _ _ _ h1
      (normal_sort_eqb_trans _ _ _ _ (normal_sort_eqb_sym _ _ _ h2) eS)) as h.
    rw h in ne. discriminate ne.
  - rename d''2 into hw0, d''3 into dA0, e0 into eS0.
    cbn in e.
    pose proof (ihA Γ' A0 nA0 s0 s s0 em e tA0 (up_code_typing tu) (inr dA0)) as h.
    assert (eSS : normal_sort_eqb Σ S S0 = true) by (apply normal_sort_eqb_spec; exact (cS0 _ ch)).
    pose proof (normal_sort_eqb_trans _ _ _ _ (normal_sort_eqb_sym _ _ _ eS)
      (normal_sort_eqb_trans _ _ _ _ eSS eS0)) as hs2.
    destruct (type_whnf_form_cases dA shA) as [core|[iL [sL [mL [aL ->]]]]];
      destruct (type_whnf_form_cases dA0 (whnf_up_code_shape hw0))
        as [core0|[iR [sR [mR [aR ->]]]]].
    + rw (el_gen_generic (normal_form_eqb Σ) Σ s nA s0 nA0 core) in h.
      destruct (nf_el_core_strip nA0 s0 core0) as [h1 h2].
      rw h1 h2 in h. apply andb_true_iff in h as [hs hn].
      rw (nf_up_core _ _ _ core) (nf_up_core _ _ _ core0).
      cbn [normal_form_eqb]. rw hs hs2 hn. reflexivity.
    + exfalso. rw (el_gen_generic (normal_form_eqb Σ) Σ s nA s0 _ core) in h.
      cbn [nf_strip_up] in h. apply andb_true_iff in h as [_ hn].
      destruct nA; cbn in core, hn; first [discriminate core|discriminate hn].
    + exfalso. destruct (el_gen_indV_inv _ _ _ _ _ _ _ _ _ h) as [sR [mR [aR [es _]]]].
      rw (nf_el_core_strip nA0 s0 core0).1 in es. subst nA0. discriminate core0.
    + destruct (el_gen_indV_inv _ _ _ _ _ _ _ _ _ h) as [sR' [mR' [aR' [es [emask eargs]]]]].
      cbn [nf_strip_up] in es. injection es as <- <- <- <-.
      cbn [nf_up normal_form_eqb]. rw eqb_refl hs2 emask eargs. reflexivity.
Qed.

(** ** Constructor classes of weak-head normal types

    The head constructor of the core of a weak-head normal type is kept by a
    chain: a sort, a product, an inductive (with its name) or a neutral. *)
Definition core_class (T : term) : nat * option inductive :=
  match T with
  | tSort _ => (0, None)
  | tProd _ _ _ _ _ => (1, None)
  | tInd i _ _ => (2, Some i)
  | _ => (3, None)
  end.

Definition type_class (T : term) : nat * option inductive := core_class (lift_core T).

(** A typed type that is not a sort lift is not a lift at all: an arity lift
    is never a type. *)
Lemma not_up_of_type {Δ X s} :
  match X with tUp _ _ _ => False | _ => True end -> Σ ;;; Δ |- X : tSort s -> not_up X.
Proof.
  intros n h. destruct X; cbn in *; try exact I; try exact n.
  exact (upA_not_type h).
Qed.

Lemma whnf_lift_core {Δ X} : TypingCertificates.whnf Σ Δ X ->
  TypingCertificates.whnf Σ Δ (lift_core X)
  × (match lift_core X with tUp _ _ _ => False | _ => True end : Prop).
Proof.
  intro h. destruct X; cbn; try solve [split; [exact h|exact I]].
  unfold TypingCertificates.whnf in h. inversion h; subst.
  all: try solve [exfalso; eapply certified_whne_not_up; eassumption].
  all: try match goal with H : mkApps _ _ = _ |- _ =>
    apply mkApps_eq_up in H; discriminate H end.
  - split; [apply TypingCertificates.dn_whnf_ne; assumption|].
    destruct X; try exact I. exfalso; eapply certified_whne_not_up; eassumption.
  - split; [apply TypingCertificates.dn_whnf_ind|exact I].
  - split; [apply TypingCertificates.dn_whnf_sort|exact I].
Qed.

Lemma dtca_class {Δ X Y} : deep_type_ctor_agree Σ Δ  X Y ->
  not_up X -> not_up Y -> core_class X = core_class Y.
Proof.
  intros ag nX nY. destruct ag; cbn; try reflexivity; try contradiction.
  all: try solve [match goal with l : lift_pair _ _ _ _ |- _ =>
    destruct l; cbn in *; first [reflexivity|contradiction] end].
  all: destruct A; try reflexivity; try contradiction.
  all: try solve [exfalso; exact (certified_whne_not_sort w)].
  all: try solve [exfalso; eapply certified_whne_not_prod; exact w].
  all: try solve [exfalso; eapply deep_whne_not_ind; exact w].
  all: destruct B; try reflexivity; try contradiction.
  all: try solve [exfalso; exact (certified_whne_not_sort w0)].
  all: try solve [exfalso; eapply certified_whne_not_prod; exact w0].
  all: exfalso; eapply deep_whne_not_ind; exact w0.
Qed.

Lemma chain_type_class {Δ X Y sX} :
  Σ ;;; Δ |- X : tSort sX -> TypingCertificates.whnf Σ Δ X -> TypingCertificates.whnf Σ Δ Y ->
  Chain Σ Δ X Y -> type_class X = type_class Y.
Proof.
  intros h wX wY ch.
  destruct (chain_lagree wfΣ hNorm hInj h wX wY ch)
    as [|T U r pT pU c|T U i u u' args args' md id v eT eU hdV hvV hcV hargsV].
  - reflexivity.
  - destruct (whnf_lift_core wX) as [wT nT]. destruct (whnf_lift_core wY) as [wU nU].
    pose proof (conv_typing wfΣ _  _ _ _ c) as [tT tU].
    exact (dtca_class (hInj Δ  _ _ r r r wT wU tT tU c)
      (not_up_of_type (X := lift_core T) nT tT) (not_up_of_type (X := lift_core U) nU tU)).
  - unfold type_class. rw eT eU. reflexivity.
Qed.


(** The stored type of a weak head normal form that is not a lift is a
    certified weak head normal form. *)
Lemma normal_whnf_type_cert {Δ u m B mB s'} :
  normal_derivation Σ (nj_normal_whnf Δ u m B mB s') -> not_up B ->
  Σ ;;; Δ |- B : tSort s' -> TypingCertificates.whnf Σ Δ B.
Proof.
  intros d nu tB. depelim d; try solve [destruct nu].
  all: try solve [apply TypingCertificates.dn_whnf_sort | apply TypingCertificates.dn_whnf_prod
                 | apply TypingCertificates.dn_whnf_ind].
  all: match goal with dB : normal_derivation _ (PCUICDeepNormal.nj_type_whnf _ _ _ _) |- _ =>
    exact (ComputationalCertification.computational_derivation_certification
      wfΣ hNorm hInj hHeads (type_whnf_not_up_whnf dB nu) _ tB) end.
Qed.

Lemma normal_fun_erasure {Γ na sA sB f A B S nA nB nf} :
  normal_derivation Σ (nj_whnf Γ f) -> erasure_property (nj_whnf Γ f) ->
  wf_sort Σ S -> isSortRel sA na.(binder_relevance) ->
  normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true ->
  normal_derivation Σ (nj_type Γ A nA sA) -> erasure_property (nj_type Γ A nA sA) ->
  normal_derivation Σ (nj_type (Γ ,, vass na sA A) B nB sB) ->
  erasure_property (nj_type (Γ ,, vass na sA A) B nB sB) ->
  normal_derivation Σ (nj_normal (Γ ,, vass na sA A)
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0)) nf B nB sB) ->
  erasure_property (nj_normal (Γ ,, vass na sA A)
    (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0)) nf B nB sB) ->
  erasure_property (nj_normal_whnf Γ f
    (nfLambda na.(binder_relevance) sA sB nA nB nf)
    (tProd na sA sB A B) (nfProd na.(binder_relevance) sA sB nA nB) S).
Proof.
  intros dw ihw wS hr eS dA ihA dB ihB db ihb.
  refine (normal_whnf_of_core ihw _).
  intros Γ' u m Bt mB s' em e hP tB tt tu ch d' hs' nu.
  pose proof (mvs := normal_ctx_move_sym (typing_wf_local hP) em.1).
  assert (cls : type_class (tProd na sA sB A B) = type_class Bt).
  { exact (chain_type_class (normal_ctx_move_typing wfΣ em.1 hP)
      (TypingCertificates.dn_whnf_prod _ _ _ _ _ _ _) (normal_whnf_type_cert d' nu tB)
      (chain_move em.1 ch)). }
  pose proof d' as d''. depelim d''.
  all: try solve [destruct nu].
  all: try solve [cbn in cls; discriminate cls].
  1: { destruct (prod_parts_typing hP) as [tA tB'].
    destruct (prod_parts_typing tB) as [tA0 tB0].
    destruct (chain_product_collapse wfΣ hNorm hInj hP ch) as [chA _].
    pose proof (elA := chain_computational_type_el em.1 tA tA0 dA d''2 chA).
    pose proof (mvx := normal_ctx_move_vass_chain wfΣ em.1 (typing_wf_local tB0)
      (typing_wf_local tB') (chain_sym (chain_move em.1 chA))).
    assert (emx : erasure_move (Γ ,, vass na sA A) (Γ' ,, vass na0 sA0 A0)).
    { split; [exact mvx|]. rw !erase_bodies_cons em.2. reflexivity. }
    pose proof (chB := chain_product_codomains wfΣ hNorm hInj hP ch).
    pose proof (elB := chain_computational_type_el mvx tB' tB0 dB d''3 chB).
    pose proof (mvxs := normal_ctx_move_sym (typing_wf_local tB') mvx).
    pose proof (chain_sort_relevance wfΣ hNorm hInj chB tB'
      (normal_ctx_move_typing wfΣ mvxs tB0)) as rB.
    pose proof (chain_sort_relevance wfΣ hNorm hInj chA tA
      (normal_ctx_move_typing wfΣ mvs tA0)) as rA.
    assert (ebody : ea (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0)) =
      ea (tApp na0 sA0 sB0 (lift0 1 A0) (lift 1 1 B0) (lift0 1 u) (tRel 0))).
    { cbn [erase_annotations]. rw !erase_lift e. reflexivity. }
    pose proof (ihb _ _ _ _ _ _ emx ebody tB' tB0
      (ComputationalComparison.comp_eta_expansion_typing wfΣ hP tt)
      (ComputationalComparison.comp_eta_expansion_typing wfΣ tB tu) chB (inl d''4)) as eb.
    assert (er : binder_relevance na = binder_relevance na0).
    { rw -hr -e0. exact rA. }
    cbn [normal_form_eqb]. rw er rA rB elA elB eb !eqb_refl. reflexivity. }
  destruct Bt; cbn in cls; try discriminate cls; contradiction.
Qed.


Lemma normal_construct_erasure {Γ i k u args md id cd v params nI s nargs} :
  declared_constructor Σ (i, k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  eta_record id = false ->
  ind_var i md id = None ->
  normal_derivation Σ (nj_args Γ args (List.rev (cstr_telescope i md cd u)) nargs) ->
  erasure_property (nj_args Γ args (List.rev (cstr_telescope i md cd u)) nargs) ->
  erasure_property (nj_normal_whnf Γ (tConstruct i k u args)
    (nfConstruct i k (normal_instance u) nargs) (tInd i v params) nI s).
Proof.
  intros hd cu er hv0 da iha.
  refine (normal_whnf_of_core (whnf_value_erasure (t := tConstruct i k u args) eq_refl) _).
  intros Γ' u' m B mB s' em e tA tB tt tu ch d' hs' nu.
  pose proof (mvs := normal_ctx_move_sym (typing_wf_local tA) em.1).
  assert (cls : type_class (tInd i v params) = type_class B).
  { exact (chain_type_class (normal_ctx_move_typing wfΣ em.1 tA)
      (TypingCertificates.dn_whnf_ind _ _ _ _ _) (normal_whnf_type_cert d' nu tB)
      (chain_move em.1 ch)). }
  pose proof d' as d''. depelim d''.
  all: try solve [cbn in e; discriminate e | destruct nu].
  all: try solve [cbn in cls; discriminate cls].
  all: try solve [exfalso; match goal with hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (neutral_erase_not_value hn) as hv end; rw -e in hv; discriminate hv].
  1: { cbn in e. injection e as <- <- <- eargs.
    assert (hg : declared_constructor_gen (lookup_env Σ) (i, k) md id cd).
    { pose proof hd as hg. unshelve eapply declared_constructor_to_gen in hg; tea. }
    assert (hg' : declared_constructor_gen (lookup_env Σ) (i, k) mdecl idecl cdecl).
    { pose proof d as hg'. unshelve eapply declared_constructor_to_gen in hg'; tea. }
    destruct (declared_constructor_inj hg hg') as [-> [-> <-]].
    pose proof (hwtel := conv_boundary_cstr_telescope (typing_wf_local tA) hd cu).
    pose proof (hwtel' := conv_boundary_cstr_telescope (typing_wf_local tB) hd cu).
    assert (etel : tel_rel Γ Γ' (List.rev (cstr_telescope i md cd u))
                     (List.rev (cstr_telescope i md cd u))).
    { pose proof (tel_rel_conv_subslet em.1 (List.rev (cstr_telescope i md cd u)) [] [] [])
        as h. rw !subst_telescope_empty in h. apply h; [|constructor].
      rw List.rev_involutive. exact hwtel. }
    pose proof (iha Γ' args0 _ nargs0 em (args_agree_of_erase eargs)
      (ComputationalCertification.certification_args_typing_of_ctx_inst wfΣ hwtel
        (ComputationalSoundness.constructor_telescope_typing wfΣ hd tt))
      (ComputationalCertification.certification_args_typing_of_ctx_inst wfΣ hwtel'
        (ComputationalSoundness.constructor_telescope_typing wfΣ hd tu)) etel d''2) as en.
    cbn [normal_form_eqb]. rw !eqb_refl normal_form_eqb_refl en. reflexivity. }
  1: { exfalso. cbn in e. injection e as <- <- <- eargs.
    pose proof hd as hg. pose proof d as hg'.
    unshelve eapply declared_constructor_to_gen in hg, hg'; tea.
    destruct (declared_constructor_inj hg hg') as [-> [-> <-]]. congruence. }
  1: { exfalso. cbn in cls. injection cls as ei. subst ind.
    assert (hg : declared_inductive_gen (lookup_env Σ) i md id).
    { pose proof (proj1 hd) as hg. unshelve eapply declared_inductive_to_gen in hg; tea. }
    assert (hg' : declared_inductive_gen (lookup_env Σ) i mdecl idecl).
    { pose proof (proj1 d) as hg'. unshelve eapply declared_inductive_to_gen in hg'; tea. }
    destruct (declared_inductive_inj hg hg') as [_ eid]. congruence. }
  exfalso. rw erase_mkApps in e. induction args0 using rev_ind; cbn in e; [discriminate e|].
  rw map_app mkApps_app in e. cbn in e. discriminate e.
Qed.

Lemma normal_constructV_erasure {Γ i k u args md id cd vr v params nI s nargs nT sT} :
  declared_constructor Σ (i, k) md id cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  eta_record id = false ->
  ind_var i md id = Some vr ->
  normal_derivation Σ (nj_type Γ (cstr_node_type i md cd u args) nT sT) ->
  normal_derivation Σ (nj_args Γ args (List.rev (cstr_telescope i md cd u)) nargs) ->
  erasure_property (nj_args Γ args (List.rev (cstr_telescope i md cd u)) nargs) ->
  erasure_property (nj_normal_whnf Γ (tConstruct i k u args)

    (nfConstruct i k (ctor_mask vr u)
      (nfCons (nfEl sT nT) (nf_skipn md.(ind_npars) nargs))) (tInd i v params) nI s).
Proof.
  intros hd cu er hv0 dNT da iha.
  refine (normal_whnf_of_core (whnf_value_erasure (t := tConstruct i k u args) eq_refl) _).
  intros Γ' u' m B mB s' em e tA tB tt tu ch d' hs' nu.
  pose proof (mvs := normal_ctx_move_sym (typing_wf_local tA) em.1).
  assert (cls : type_class (tInd i v params) = type_class B).
  { exact (chain_type_class (normal_ctx_move_typing wfΣ em.1 tA)
      (TypingCertificates.dn_whnf_ind _ _ _ _ _) (normal_whnf_type_cert d' nu tB)
      (chain_move em.1 ch)). }
  pose proof d' as d''. depelim d''.
  all: try solve [cbn in e; discriminate e | destruct nu].
  all: try solve [cbn in cls; discriminate cls].
  all: try solve [exfalso; match goal with hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (neutral_erase_not_value hn) as hv end; rw -e in hv; discriminate hv].
  1: { exfalso. cbn in e. injection e as <- <- <- eargs.
    pose proof hd as hg. pose proof d as hg'.
    unshelve eapply declared_constructor_to_gen in hg, hg'; tea.
    destruct (declared_constructor_inj hg hg') as [-> [-> <-]]. congruence. }
  1: { cbn in e. injection e as <- <- <- eargs.
    assert (hg : declared_constructor_gen (lookup_env Σ) (i, k) md id cd).
    { pose proof hd as hg. unshelve eapply declared_constructor_to_gen in hg; tea. }
    assert (hg' : declared_constructor_gen (lookup_env Σ) (i, k) mdecl idecl cdecl).
    { pose proof d as hg'. unshelve eapply declared_constructor_to_gen in hg'; tea. }
    destruct (declared_constructor_inj hg hg') as [-> [-> <-]].
    pose proof (hwtel := conv_boundary_cstr_telescope (typing_wf_local tA) hd cu).
    pose proof (hwtel' := conv_boundary_cstr_telescope (typing_wf_local tB) hd cu).
    assert (etel : tel_rel Γ Γ' (List.rev (cstr_telescope i md cd u))
                     (List.rev (cstr_telescope i md cd u))).
    { pose proof (tel_rel_conv_subslet em.1 (List.rev (cstr_telescope i md cd u)) [] [] [])
        as h. rw !subst_telescope_empty in h. apply h; [|constructor].
      rw List.rev_involutive. exact hwtel. }
    pose proof (iha Γ' args0 _ nargs0 em (args_agree_of_erase eargs)
      (ComputationalCertification.certification_args_typing_of_ctx_inst wfΣ hwtel
        (ComputationalSoundness.constructor_telescope_typing wfΣ hd tt))
      (ComputationalCertification.certification_args_typing_of_ctx_inst wfΣ hwtel'
        (ComputationalSoundness.constructor_telescope_typing wfΣ hd tu)) etel d''2) as en.
    assert (vr0 = vr) as -> by congruence.
    pose proof (ca := ComputationalSoundness.constructor_telescope_typing wfΣ hd tt).
    pose proof (cb := ComputationalSoundness.constructor_telescope_typing wfΣ hd tu).
    pose proof (tL := type_Construct Σ Γ i k u args md id cd (typing_wf_local tA) hd cu ca).
    pose proof (tR := type_Construct Σ Γ' i k u args0 md id cd (typing_wf_local tB) hd cu cb).
    destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary tL) as [sL hL].
    destruct (PCUICAnnotatedTypingBoundary.annotated_typing_boundary tR) as [sR hR].
    pose proof (chN := chain_trans (typing_unique wfΣ _ _ _ _ tL tt)
      (chain_trans ch (chain_move mvs (typing_unique wfΣ _ _ _ _ tu tR)))).
    pose proof (elN := chain_computational_type_el em.1 hL hR dNT d''3 chN).
    cbn [normal_form_eqb]. rw !eqb_refl. cbn [andb].
    repeat (apply andb_true_iff; split);
      first [exact elN|exact (nf_skipn_eqb _ _ _ _ en)|apply normal_form_eqb_refl|reflexivity]. }
  1: { exfalso. cbn in cls. injection cls as ei. subst ind.
    assert (hg : declared_inductive_gen (lookup_env Σ) i md id).
    { pose proof (proj1 hd) as hg. unshelve eapply declared_inductive_to_gen in hg; tea. }
    assert (hg' : declared_inductive_gen (lookup_env Σ) i mdecl idecl).
    { pose proof (proj1 d) as hg'. unshelve eapply declared_inductive_to_gen in hg'; tea. }
    destruct (declared_inductive_inj hg hg') as [_ eid]. congruence. }
  exfalso. rw erase_mkApps in e. induction args0 using rev_ind; cbn in e; [discriminate e|].
  rw map_app mkApps_app in e. cbn in e. discriminate e.
Qed.

Lemma args_agree_of_conv_ctx_inst {Γ l l' Δ} :
  conv_ctx_inst (fun Δ t v A => convSpec0 typing Σ Δ  t v A) Γ l l' Δ ->
  All2 (args_agree Γ) l l'.
Proof.
  induction 1; [constructor| |assumption].
  constructor; [|assumption]. right. eexists. eassumption.
Qed.

Lemma record_projections_erase {ind md id u u' params params' x x'} :
  ea x = ea x' ->
  map ea (PCUICCumulativitySpec.record_projections ind md id u params x)
  = map ea (PCUICCumulativitySpec.record_projections ind md id u' params' x').
Proof.
  intro e. unfold PCUICCumulativitySpec.record_projections. rw !map_mapi.
  apply mapi_ext. intros. cbn. rw e. reflexivity.
Qed.

(** An eta expanded record: the other side is an eta expansion of the same
    record type, whose parameters are only Chain related. *)
Lemma normal_record_erasure {Γ t ind md id cd u params nI s nargs} :
  declared_constructor Σ (ind, 0) md id cd ->
  erasure_property (nj_whnf Γ t) ->
  eta_record id = true ->
  erasure_property (nj_args Γ (params ++ PCUICCumulativitySpec.record_projections ind md id u params t)
    (List.rev (cstr_telescope ind md cd u)) nargs) ->
  erasure_property (nj_normal_whnf Γ t
    (nfConstruct ind 0 (normal_instance u) nargs) (tInd ind u params) nI s).
Proof.
  intros hd ihw er iha.
  refine (normal_whnf_of_core ihw _).
  intros Γ' u' m B mB s' em e tA tB tt tu ch d' hs' nu.
  pose proof (mvs := normal_ctx_move_sym (typing_wf_local tA) em.1).
  assert (cls : type_class (tInd ind u params) = type_class B).
  { exact (chain_type_class (normal_ctx_move_typing wfΣ em.1 tA)
      (TypingCertificates.dn_whnf_ind _ _ _ _ _) (normal_whnf_type_cert d' nu tB)
      (chain_move em.1 ch)). }
  assert (hgi : declared_inductive_gen (lookup_env Σ) ind md id).
  { pose proof (proj1 hd) as hg. unshelve eapply declared_inductive_to_gen in hg; tea. }
  pose proof d' as d''. depelim d''.
  all: try solve [destruct nu].
  all: try solve [cbn in cls; discriminate cls].
  all: try solve [exfalso; cbn in cls; injection cls as ei; subst;
    match goal with
    | h : declared_constructor Σ _ ?m ?i _, ef : eta_record ?i = false |- _ =>
      let hg := fresh in pose proof (proj1 h) as hg;
      unshelve eapply declared_inductive_to_gen in hg; tea;
      destruct (declared_inductive_inj hgi hg) as [_ eid]; congruence
    | h : declared_inductive Σ _ ?m ?i, ef : eta_record ?i = false |- _ =>
      let hg := fresh in pose proof h as hg;
      unshelve eapply declared_inductive_to_gen in hg; tea;
      destruct (declared_inductive_inj hgi hg) as [_ eid]; congruence
    end].
  1: { exfalso. cbn in cls. injection cls as ei. subst.
    pose proof (proj1 d) as hg. unshelve eapply declared_inductive_to_gen in hg; tea.
    destruct (declared_inductive_inj hgi hg) as [_ eid]. congruence. }
  1: { exfalso. cbn in cls. injection cls as ei. subst.
    pose proof (proj1 d) as hg. unshelve eapply declared_inductive_to_gen in hg; tea.
    destruct (declared_inductive_inj hgi hg) as [_ eid]. congruence. }
  2: { exfalso. cbn in cls. injection cls as ei. subst.
    pose proof d as hg. unshelve eapply declared_inductive_to_gen in hg; tea.
    destruct (declared_inductive_inj hgi hg) as [_ eid]. congruence. }
  2: { exfalso. unfold type_class in cls. rw (not_up_core nu) in cls.
    destruct B; cbn in cls; try discriminate cls. injection cls as ei. subst.
    pose proof (e1 _ _ _ _ _ eq_refl (proj1 hd)). congruence. }
  cbn in cls. injection cls as ei. subst ind0.
  assert (hg' : declared_constructor_gen (lookup_env Σ) (ind, 0) mdecl idecl cdecl)
    by (pose proof d as hg'; unshelve eapply declared_constructor_to_gen in hg'; tea).
  assert (hg : declared_constructor_gen (lookup_env Σ) (ind, 0) md id cd)
    by (pose proof hd as hg; unshelve eapply declared_constructor_to_gen in hg; tea).
  destruct (declared_constructor_inj hg hg') as [ee1 [ee2 ee3]]. subst mdecl idecl cdecl.
  pose proof (normal_ctx_move_typing wfΣ mvs tB) as tBΓ.
  destruct (ComputationalSoundness.chain_ind_agree wfΣ hNorm hInj tA tBΓ ch)
    as [[md1 [id1 [hd1 [cu [cu' [hcmp cw]]]]]]|(md1 & id1 & v1 & hd1 & hv1 & _)].
  2: { exfalso.
    assert (hg1 : declared_inductive_gen (lookup_env Σ) ind md1 id1)
      by (pose proof hd1 as hg1; unshelve eapply declared_inductive_to_gen in hg1; tea).
    destruct (declared_inductive_inj hgi hg1) as [ee4 ee5]. subst md1 id1.
    pose proof (ind_movable_no_eta _ _ _ (ind_var_movable _ _ _ _ hv1).1). congruence. }
  assert (hg1 : declared_inductive_gen (lookup_env Σ) ind md1 id1)
    by (pose proof hd1 as hg1; unshelve eapply declared_inductive_to_gen in hg1; tea).
  destruct (declared_inductive_inj hgi hg1) as [ee4 ee5]. subst md1 id1.
  assert (agree : All2 (args_agree Γ)
            (params ++ PCUICCumulativitySpec.record_projections ind md id u params t)
            (params0 ++ PCUICCumulativitySpec.record_projections ind md id u0 params0 u')).
  { apply All2_app.
    - exact (args_agree_of_conv_ctx_inst cw).
    - apply args_agree_of_erase. exact (record_projections_erase e). }
  pose proof (hwd := conv_boundary_cstr_telescope_decl hd).
  assert (etel : tel_rel Γ Γ' (List.rev (cstr_telescope ind md cd u))
                   (List.rev (cstr_telescope ind md cd u0))).
  { pose proof (tel_rel_instances (conv_boundary_ind_lookup (proj1 hd)) cu cu' hcmp em.1
      (typing_wf_local tA) (List.rev (md.(ind_params) ,,, cd.(cstr_args))) [] [] [])
      as h.
    rw !subst_telescope_empty in h.
    unfold cstr_telescope.
    rw -!PCUICUnivSubstitutionConv.subst_instance_app_ctx !rev_subst_instance.
    apply h; [|constructor].
    rw app_context_nil_l List.rev_involutive. exact hwd. }
  pose proof (cti := ComputationalCertification.certification_args_typing_of_ctx_inst wfΣ
    (conv_boundary_cstr_telescope (typing_wf_local tA) hd cu)
    (ComputationalComparison.comp_record_eta_instantiation wfΣ Γ ind md id cd u params t s
       hd er tA tt)).
  pose proof (cti' := ComputationalCertification.certification_args_typing_of_ctx_inst wfΣ
    (conv_boundary_cstr_telescope (typing_wf_local tB) hd cu')
    (ComputationalComparison.comp_record_eta_instantiation wfΣ Γ' ind md id cd u0 params0 u' s'
       hd er tB tu)).
  pose proof (iha Γ' _ _ nargs0 em agree cti cti' etel d''3) as en.
  cbn [normal_form_eqb]. rw !eqb_refl en.
  rw (proj2 (normal_instance_eqb_spec Σ _ _) hcmp). reflexivity.
Qed.

(** The stored type of a primitive is a certified weak head normal form. *)
Lemma prim_type_cert {Δ p c nA s s0} :
  normal_derivation Σ (nj_type_whnf Δ (prim_type p c) nA s) ->
  Σ ;;; Δ |- prim_type p c : tSort s0 -> TypingCertificates.whnf Σ Δ (prim_type p c).
Proof.
  intros d t.
  refine (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads (type_whnf_not_up_whnf d _) _ t).
  destruct p as [[] []]; simp prim_type; exact I.
Qed.

Lemma prim_type_class p c : type_class (prim_type p c) = (3, None).
Proof. destruct p as [[] []]; simp prim_type; reflexivity. Qed.

Lemma prim_class_clash {Γ p c nA s B s0} :
  normal_derivation Σ (nj_type_whnf Γ (prim_type p c) nA s) ->
  Σ ;;; Γ |- prim_type p c : tSort s0 -> TypingCertificates.whnf Σ Γ B ->
  Chain Σ Γ (prim_type p c) B -> type_class B = (3, None).
Proof.
  intros d t w ch. rw -(prim_type_class p c).
  exact (eq_sym (chain_type_class t (prim_type_cert d t) w ch)).
Qed.

Lemma normal_prim_int_erasure {Γ i c nA s} :
  primitive_constant Σ primInt = Some c ->
  normal_derivation Σ (nj_type_whnf Γ (prim_type (primInt; primIntModel i) c) nA s) ->
  erasure_property (nj_normal_whnf Γ (tPrim (primInt; primIntModel i))
    (nfPrimInt i) (prim_type (primInt; primIntModel i) c) nA s).
Proof.
  intros hc dA.
  refine (normal_whnf_of_core (whnf_value_erasure (t := tPrim _) eq_refl) _).
  intros Γ' u m B mB s' em e tA tB tt tu ch d' hs' nu.
  pose proof d' as d''. depelim d''.
  all: try solve [destruct nu].
  all: try solve [cbn in e; discriminate e].
  all: try solve [exfalso; match goal with hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (neutral_erase_not_value hn) as hv end; rw -e in hv; discriminate hv].
  all: try solve [exfalso; refine (_ (prim_class_clash dA tA _ ch));
    [cbn; discriminate|first [apply TypingCertificates.dn_whnf_prod
      |apply TypingCertificates.dn_whnf_ind|apply TypingCertificates.dn_whnf_sort]]].
  cbn in e. injection e as ei. subst. cbn [normal_form_eqb]. apply eqb_refl.
Qed.

Lemma normal_prim_float_erasure {Γ i c nA s} :
  primitive_constant Σ primFloat = Some c ->
  normal_derivation Σ (nj_type_whnf Γ (prim_type (primFloat; primFloatModel i) c) nA s) ->
  erasure_property (nj_normal_whnf Γ (tPrim (primFloat; primFloatModel i))
    (nfPrimFloat i) (prim_type (primFloat; primFloatModel i) c) nA s).
Proof.
  intros hc dA.
  refine (normal_whnf_of_core (whnf_value_erasure (t := tPrim _) eq_refl) _).
  intros Γ' u m B mB s' em e tA tB tt tu ch d' hs' nu.
  pose proof d' as d''. depelim d''.
  all: try solve [destruct nu].
  all: try solve [cbn in e; discriminate e].
  all: try solve [exfalso; match goal with hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (neutral_erase_not_value hn) as hv end; rw -e in hv; discriminate hv].
  all: try solve [exfalso; refine (_ (prim_class_clash dA tA _ ch));
    [cbn; discriminate|first [apply TypingCertificates.dn_whnf_prod
      |apply TypingCertificates.dn_whnf_ind|apply TypingCertificates.dn_whnf_sort]]].
  cbn in e. injection e as ei. subst. cbn [normal_form_eqb]. apply eqb_refl.
Qed.

Lemma normal_prim_string_erasure {Γ i c nA s} :
  primitive_constant Σ primString = Some c ->
  normal_derivation Σ (nj_type_whnf Γ (prim_type (primString; primStringModel i) c) nA s) ->
  erasure_property (nj_normal_whnf Γ (tPrim (primString; primStringModel i))
    (nfPrimString i) (prim_type (primString; primStringModel i) c) nA s).
Proof.
  intros hc dA.
  refine (normal_whnf_of_core (whnf_value_erasure (t := tPrim _) eq_refl) _).
  intros Γ' u m B mB s' em e tA tB tt tu ch d' hs' nu.
  pose proof d' as d''. depelim d''.
  all: try solve [destruct nu].
  all: try solve [cbn in e; discriminate e].
  all: try solve [exfalso; match goal with hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (neutral_erase_not_value hn) as hv end; rw -e in hv; discriminate hv].
  all: try solve [exfalso; refine (_ (prim_class_clash dA tA _ ch));
    [cbn; discriminate|first [apply TypingCertificates.dn_whnf_prod
      |apply TypingCertificates.dn_whnf_ind|apply TypingCertificates.dn_whnf_sort]]].
  cbn in e. injection e as ei. subst. cbn [normal_form_eqb]. apply prim_string_eqb_refl.
Qed.

Lemma normal_prim_array_erasure {Γ a c nA s nTy nDef nVals} :
  primitive_constant Σ primArray = Some c ->
  normal_derivation Σ (nj_type_whnf Γ (prim_type (primArray; primArrayModel a) c) nA s) ->
  normal_derivation Σ (nj_type Γ a.(array_type) nTy (sType a.(array_universe))) ->
  erasure_property (nj_type Γ a.(array_type) nTy (sType a.(array_universe))) ->
  normal_derivation Σ (nj_normal Γ a.(array_default) nDef a.(array_type) nTy (sType a.(array_universe))) ->
  erasure_property (nj_normal Γ a.(array_default) nDef a.(array_type) nTy (sType a.(array_universe))) ->
  normal_derivation Σ (nj_prims Γ a.(array_type) nTy (sType a.(array_universe)) a.(array_value) nVals) ->
  erasure_property (nj_prims Γ a.(array_type) nTy (sType a.(array_universe)) a.(array_value) nVals) ->
  erasure_property (nj_normal_whnf Γ (tPrim (primArray; primArrayModel a))
    (nfPrimArray (nfUniverse a.(array_universe)) nTy nDef nVals)
    (prim_type (primArray; primArrayModel a) c) nA s).
Proof.
  intros hc dA dTy ihTy dDef ihDef dVals ihVals.
  refine (normal_whnf_of_core (whnf_value_erasure (t := tPrim _) eq_refl) _).
  intros Γ' u m B mB s' em e tA tB tt tu ch d' hs' nu.
  pose proof d' as d''. depelim d''.
  all: try solve [destruct nu].
  all: try solve [cbn in e; discriminate e].
  all: try solve [exfalso; match goal with hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (neutral_erase_not_value hn) as hv end; rw -e in hv; discriminate hv].
  all: try solve [exfalso; refine (_ (prim_class_clash dA tA _ ch));
    [cbn; discriminate|first [apply TypingCertificates.dn_whnf_prod
      |apply TypingCertificates.dn_whnf_ind|apply TypingCertificates.dn_whnf_sort]]].
  cbn in e. injection e as ei eTy eDef eVals. cbv [id] in ei.
  destruct (prim_typing_hyps_of tt) as (c1 & cd1 & _ & _ & _ & hyps1).
  destruct (prim_typing_hyps_of tu) as (c2 & cd2 & _ & _ & _ & hyps2).
  depelim hyps1. depelim hyps2.
  pose proof (elTy := ihTy Γ' _ _ _ _ _ em eTy hty hty0 (inl d''2)).
  pose proof (chTy := computational_type_el_chain em.1 hty hty0 dTy d''2 elTy).
  assert (es : normal_sort_eqb Σ (sType (array_universe a)) (sType (array_universe a0)) = true).
  { rw ei. apply normal_sort_eqb_refl. }
  pose proof (qTy := chain_computational_type_eq em.1 hty hty0 es dTy d''2 chTy).
  pose proof (qDef := ihDef Γ' _ _ _ _ _ em eDef hty hty0 hdef hdef0 chTy (inl d''3)).
  pose proof (qVals := ihVals Γ' _ _ _ _ _ em eVals hty hty0 hvalue hvalue0 chTy d''4).
  change (normal_form_eqb Σ (nfUniverse (array_universe a)) (nfUniverse (array_universe a0))
    && normal_form_eqb Σ nTy nTy0 && normal_form_eqb Σ nDef nDef0
    && normal_form_eqb Σ nVals nVals0 = true).
  rw ei normal_form_eqb_refl qTy qDef qVals. reflexivity.
Qed.

(** ** Cofixpoints *)

(** The block's own contexts move along chains of the declared types. *)
Lemma fix_context_gen_move {Γ Γ'} : forall mfix mfix' Θ Θ',
  normal_ctx_move Σ (Γ' ,,, Θ') (Γ ,,, Θ) -> #|Θ| = #|Θ'| ->
  wf_local Σ (Γ ,,, Θ ,,, fix_context_gen #|Θ| mfix) ->
  wf_local Σ (Γ' ,,, Θ' ,,, fix_context_gen #|Θ'| mfix') ->
  All2 (fun d d' => Chain Σ Γ' d'.(dtype) d.(dtype)) mfix mfix' ->
  normal_ctx_move Σ (Γ' ,,, Θ' ,,, fix_context_gen #|Θ'| mfix')
    (Γ ,,, Θ ,,, fix_context_gen #|Θ| mfix).
Proof.
  induction mfix as [|d ds ih]; intros mfix' Θ Θ' hm hl hwL hwR hall.
  - depelim hall. exact hm.
  - depelim hall.
    rw app_context_fix_context_gen_cons in hwL.
    rw app_context_fix_context_gen_cons in hwR.
    pose proof (hwdL := wf_local_app_l _ _ _ hwL).
    pose proof (hwdR := wf_local_app_l _ _ _ hwR).
    pose proof (hwΓΘ := (All_local_env_tip hwdR).1).
    pose proof (cty := chain_weakening_0 wfΣ (Γ' := Θ') hwΓΘ c).
    replace (lift0 #|Θ'| (dtype d)) with (lift0 #|Θ| (dtype d)) in cty by now rw hl.
    pose proof (hmStep := normal_ctx_move_vass_chain wfΣ hm hwdR hwdL cty).
    rw !app_context_fix_context_gen_cons.
    refine (ih l' (Θ ,, vass d.(dname) d.(dsort) (lift0 #|Θ| d.(dtype)))
      (Θ' ,, vass y.(dname) y.(dsort) (lift0 #|Θ'| y.(dtype)))
      hmStep _ hwL hwR hall).
    cbn. now rw hl.
Qed.

Lemma erase_bodies_fix_context_gen : forall ds ds' k k', #|ds| = #|ds'| ->
  erase_bodies (fix_context_gen k ds) = erase_bodies (fix_context_gen k' ds').
Proof.
  induction ds as [|d ds ih]; intros [|d' ds'] k k' hl; try discriminate hl.
  - reflexivity.
  - rw !fix_context_gen_cons. unfold erase_bodies. rw !erase_context_app !map_app.
    pose proof (ih ds' (S k) (S k') (f_equal Nat.pred hl)) as e.
    unfold erase_bodies in e. rw e. reflexivity.
Qed.

Lemma fix_context_erasure_move {Γ Γ' mfix mfix'} :
  erasure_move Γ Γ' ->
  wf_local Σ (Γ ,,, fix_context mfix) ->
  wf_local Σ (Γ' ,,, fix_context mfix') ->
  All2 (fun d d' => Chain Σ Γ d.(dtype) d'.(dtype)) mfix mfix' ->
  erasure_move (Γ ,,, fix_context mfix) (Γ' ,,, fix_context mfix').
Proof.
  intros em hw hw' hall. split.
  - refine (fix_context_gen_move mfix mfix' [] [] em.1 eq_refl hw hw' _).
    eapply All2_impl; [exact hall|]. intros d d' ch.
    exact (chain_sym (chain_move em.1 ch)).
  - rw !erase_bodies_app em.2. f_equal.
    apply erase_bodies_fix_context_gen. exact (All2_length hall).
Qed.

Lemma cofix_typing_parts {Γ mfix idx U} :
  Σ ;;; Γ |- tCoFix mfix idx : U ->
  wf_local Σ Γ × cofix_guard Σ Γ mfix ×
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ×
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ×
  wf_cofixpoint Σ mfix.
Proof using.
  intro h. clear hHeads headInjectivity hInj hNorm wfΣ. remember (tCoFix mfix idx) as t eqn:et.
  induction h; try discriminate et; try solve [match goal with ih : _ = _ -> _ |- _ => exact (ih et) end].
  injection et as <- <-. repeat split; assumption.
Qed.

Lemma def_body_typing {Γ mfix} :
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  All (fun d => Σ ;;; Γ ,,, fix_context mfix |- d.(dbody)
    : lift0 #|fix_context mfix| d.(dtype)) mfix.
Proof.
  intro h. eapply All_impl; [exact h|]. intros d hd. exact (unlift_TermTyp hd).
Qed.

Lemma normal_cofix_erasure {Γ mfix idx decl args i u params mdecl idecl
    nds nargs T nI s} :
  nth_error mfix idx = Some decl ->
  declared_inductive Σ i mdecl idecl -> eta_record idecl = false ->
  normal_derivation Σ (nj_mfix Γ (fix_context mfix) mfix nds) ->
  erasure_property (nj_mfix Γ (fix_context mfix) mfix nds) ->
  normal_derivation Σ (nj_spine Γ (tCoFix mfix idx) decl.(dtype) args nargs T) ->
  erasure_property (nj_spine Γ (tCoFix mfix idx) decl.(dtype) args nargs T) ->
  erasure_property (nj_normal_whnf Γ (mkApps (tCoFix mfix idx) args)
    (nfCoFix idx nds nargs) (tInd i u params) nI s).
Proof.
  intros hn hdi er dm ihm dsp ihs.
  refine (normal_whnf_of_core whnf_cofix_app_erasure _).
  intros Γ' u' m B mB s' em e tA tB tt tu ch d' hs' nu.
  assert (cls : type_class (tInd i u params) = type_class B).
  { exact (chain_type_class (normal_ctx_move_typing wfΣ em.1 tA)
      (TypingCertificates.dn_whnf_ind _ _ _ _ _) (normal_whnf_type_cert d' nu tB)
      (chain_move em.1 ch)). }
  pose proof (hc := f_equal head_cofix e).
  rw erase_mkApps head_cofix_mkApps in hc.
  pose proof d' as d''. depelim d''.
  all: try solve [destruct nu].
  all: try solve [cbn in hc; discriminate hc].
  all: try solve [cbn in cls; discriminate cls].
  all: try solve [exfalso; match goal with hn : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (PCUICDeepNormalDeterminism.normal_derivation_neutral_whne hn) as hw end;
      rw (whne_head_cofix_erase _ _ hw) in hc; discriminate hc].
  1: { exfalso. cbn in cls. injection cls as ei. subst ind.
    assert (hg : declared_inductive_gen (lookup_env Σ) i mdecl idecl).
    { pose proof hdi as hg. unshelve eapply declared_inductive_to_gen in hg; tea. }
    assert (hg' : declared_inductive_gen (lookup_env Σ) i mdecl0 idecl0).
    { pose proof (proj1 d) as hg'. unshelve eapply declared_inductive_to_gen in hg'; tea. }
    destruct (declared_inductive_inj hg hg') as [_ eid]. congruence. }
  clear hc. rw !erase_mkApps in e.
  apply mkApps_eq_inj in e; [|reflexivity|reflexivity].
  destruct e as [eh eargs]. cbn in eh. injection eh as edefs <-.
  destruct (annotated_mkApps_head tt) as [U hU].
  destruct (annotated_mkApps_head tu) as [U' hU'].
  destruct (cofix_typing_parts hU) as [wΓ [gd [tys [bds wc]]]].
  destruct (cofix_typing_parts hU') as [wΓ' [gd' [tys' [bds' wc']]]].
  destruct (ihm Γ' (fix_context mfix0) mfix0 nds0 em edefs
    (ltac:(eapply on_def_type_typing; exact tys)) (ltac:(eapply on_def_type_typing; exact tys')) d''2) as [chs ihm'].
  pose proof (wfx := wf_local_fix_context wΓ bds).
  pose proof (wfx' := wf_local_fix_context wΓ' bds').
  pose proof (emx := fix_context_erasure_move em wfx wfx' chs).
  assert (hl : #|fix_context mfix| = #|fix_context mfix0|).
  { rw !fix_context_length. exact (All2_length chs). }
  pose proof (ihm' emx hl wfx (def_body_typing bds) (def_body_typing bds')) as en.
  pose proof (All2_nth_error _ _ _ chs hn e0) as chD. cbn in chD.
  pose proof (type_CoFix _ _ _ _ _ wΓ gd hn tys bds wc) as th.
  pose proof (type_CoFix _ _ _ _ _ wΓ' gd' e0 tys' bds' wc') as th'.
  assert (eh : ea (tCoFix mfix idx) = ea (tCoFix mfix0 idx)) by (cbn; rw edefs; reflexivity).
  destruct (ihs Γ' _ _ _ _ _ _ _ em eh eargs tt th tu th' chD d''3) as [es _].
  cbn [normal_form_eqb]. rw eqb_refl en es. reflexivity.
Qed.

(** ** Neutral terms at their types *)

Lemma normal_neutral_erasure {Γ t n A nA s A' nA' s'} :
  normal_derivation Σ (nj_type_whnf Γ A nA s) ->
  (match A with tProd _ _ _ _ _ | tUp _ _ _ => False | _ => True end) ->
  (forall i u args mdecl idecl, A = tInd i u args ->
    declared_inductive Σ i mdecl idecl -> eta_record idecl = false) ->
  normal_derivation Σ (nj_neutral Γ t n A' s') ->
  erasure_property (nj_neutral Γ t n A' s') ->
  normal_derivation Σ (nj_type Γ A' nA' s') ->
  normal_type_el_eqb Σ s nA s' nA' = true ->
  erasure_property (nj_normal_whnf Γ t n A nA s).
Proof.
  intros dA shA etA dn ihn dA' el.
  refine (normal_whnf_of_core (whnf_ne_erasure (fst ihn)) _).
  intros Γ' u m B mB s0 em e tA tB tt tu ch d' hs' nu.
  pose proof (hv := neutral_erase_not_value dn). rw e in hv.
  pose proof (hw := PCUICDeepNormalDeterminism.normal_derivation_neutral_whne dn).
  pose proof (hc := whne_head_cofix_erase _ _ hw). rw e in hc.
  assert (cA : TypingCertificates.whnf Σ Γ A).
  { refine (ComputationalCertification.computational_derivation_certification
      wfΣ hNorm hInj hHeads (type_whnf_not_up_whnf dA _) _ tA).
    destruct A; try contradiction; first [exact I | exact (type_whnf_not_upA dA)]. }
  pose proof d' as d''. depelim d''.
  all: try solve [destruct nu].
  all: try solve [cbn in hv; discriminate hv].
  all: try solve [rw erase_mkApps head_cofix_mkApps in hc; discriminate hc].
  all: try solve [exfalso; pose proof (chain_type_class tA cA
      (TypingCertificates.dn_whnf_prod _ _ _ _ _ _ _) ch) as cls;
    destruct A; try contradiction; cbn in cls; discriminate cls].
  all: try solve [match goal with h : normal_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      exact (fst (snd ihn Γ' u m _ _ _ _ em e tt tu h)) end].
  1: { exfalso. pose proof (chain_type_class tA cA
      (TypingCertificates.dn_whnf_ind _ _ _ _ _) ch) as cls.
    destruct A; try contradiction; cbn in cls; try discriminate cls.
    injection cls as ei. subst ind0.
    pose proof (etA _ _ _ _ _ eq_refl (proj1 d)) as ef. congruence. }
  exfalso. rename d''2 into hw0, d''3 into dA0, e0 into eS, e1 into ne.
  destruct (whnf_up_inv hw0) as [[wA0|[? [? [? ->]]]]|[? ->]];
    [|cbn in hv; discriminate hv|cbn in hv; discriminate hv].
  depelim dA0.
  1-4: exfalso; pose proof (PCUICDeepNormalDeterminism.whne_not_value_former _ _ wA0) as hv0;
       discriminate hv0.
  2: exfalso; exact (PCUICDeepNormalDeterminism.whne_not_up _ _ _ _ wA0).
  rename dA0_1 into dA'', dA0_3 into dn0, e0 into el0.
  pose proof (tA0 := up_code_typing tu).
  cbn [erase_annotations] in e.
  destruct (snd ihn Γ' A0 nA0 A'0 S0 _ _ em e tt tA0 dn0) as [_ chAA].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads dn _ tt) as [_ [tA' _]].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads dn0 _ tA0) as [_ [tA'' _]].
  pose proof (mvs := normal_ctx_move_sym (typing_wf_local tA) em.1).
  pose proof (wA := ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads (type_whnf_not_up_whnf dA ltac:(destruct A; try contradiction; first [exact I | exact (type_whnf_not_upA dA)])) _ tA).
  pose proof (ch1 := computational_type_el_chain (normal_ctx_move_refl (typing_wf_local tA))
    tA tA' (type_of_whnf (type_whnf_not_up_whnf dA ltac:(destruct A; try contradiction; first [exact I | exact (type_whnf_not_upA dA)])) dA)
    dA' el).
  pose proof (hS1 := type_Sort _ _ _ (typing_wf_local tA0) (typing_wf_sort wfΣ tA0)).
  pose proof (ch2 := computational_type_el_chain (normal_ctx_move_refl (typing_wf_local tA0))
    hS1 tA'' (type_of_whnf (dn_whnf_sort Σ Γ' s1)
      (dn_type_sort Σ Γ' s1 (Sort.super s1) (typing_wf_sort wfΣ tA0)
        (typing_wf_sort wfΣ hS1) (normal_sort_eqb_refl _ _)))
    dA'' el0).
  pose proof (ch3 := chain_trans (chain_trans (chain_sym ch) ch1)
    (chain_trans chAA (chain_move mvs (chain_sym ch2)))).
  pose proof (chain_sorts_collapse wfΣ hNorm hInj (typing_wf_local tA) w ch3) as c.
  assert (h1 : normal_sort_eqb Σ S s1 = true) by (apply normal_sort_eqb_spec; exact c).
  pose proof (normal_sort_eqb_trans _ _ _ _ (normal_sort_eqb_sym _ _ _ h1) eS) as h2.
  congruence.
Qed.

Lemma normal_at_up_erasure {Γ t n s s' A nA S} :
  wf_sort Σ S -> wf_sort Σ s' -> normal_sort_eqb Σ S s' = true ->
  leq_sort (global_ext_constraints Σ) s s' ->
  erasure_property (nj_normal_whnf Γ t n A nA s) ->
  erasure_property (nj_normal_whnf Γ t n (tUp s s' A) (nf_up s s' nA) S).
Proof.
  intros wS ws' eS l ih hs Γ' u m B mB s'' em e tA tB tt tu ch d'.
  pose proof (tA0 := up_code_typing tA).
  assert (hs0 : Sort.is_sprop s = false).
  { rw (leq_sort_is_sprop l) -(normal_sort_eqb_is_sprop eS). exact hs. }
  exact (ih hs0 Γ' u m B mB s'' em e tA0 tB
    (chain_retype wfΣ (chain_lower tA0 ws' l (chain_nil _ _ _)) tt) tu
    (chain_raise tA0 ws' l ch) d').
Qed.

Lemma normal_whnf_term_whnf {Γ B} : forall x m mB s,
  normal_derivation Σ (nj_normal_whnf Γ x m B mB s) -> whnf Σ Γ x.
Proof.
  induction B; intros x m mB s0 d; depelim d.
  all: try solve [assumption | constructor | apply dn_whnf_cofix_app
    | eapply IHB; eassumption].
  all: apply dn_whnf_ne; match goal with
    h : normal_derivation _ (PCUICDeepNormal.nj_neutral _ _ _ _ _) |- _ =>
      exact (PCUICDeepNormalDeterminism.normal_derivation_neutral_whne h) end.
Qed.

Lemma normal_red_erasure {Γ t t' A A' n nA s} :
  normal_derivation Σ (nj_red_type Γ A A' s) ->
  normal_derivation Σ (nj_red_term Γ t t' A' s) -> erasure_property (nj_red_term Γ t t' A' s) ->
  erasure_property (nj_normal_whnf Γ t' n A' nA s) ->
  Sort.is_sprop s = false ->
  erasure_property (nj_normal Γ t n A nA s).
Proof.
  intros drt drm ihrm ihw hsp Γ' u m B mB s' em e tA tB tt tu ch d'.
  pose proof (mvs := normal_ctx_move_sym (typing_wf_local tA) em.1).
  pose proof (ComputationalCertification.computation_type_red_sound
    wfΣ hNorm hInj hHeads drt tA) as [tA' cA].
  pose proof (chA := chain_cons (existT _ s cA) (chain_nil Σ Γ _)).
  pose proof (chain_retype wfΣ chA (fst (ComputationalCertification.computation_term_red_sound
    wfΣ hNorm hInj hHeads drm tt))) as tt'.
  destruct d' as [d'|[d' hs']].
  - depelim d'.
    + rename d'1 into drt', d'2 into drm', d'3 into dwn'.
      pose proof (ComputationalCertification.computation_type_red_sound
        wfΣ hNorm hInj hHeads drt' tB) as [tB' cB].
      pose proof (chB := chain_cons (existT _ s' cB) (chain_nil Σ Γ' _)).
      pose proof (chain_retype wfΣ chB (fst (ComputationalCertification.computation_term_red_sound
        wfΣ hNorm hInj hHeads drm' tu))) as tu'.
      pose proof (ihrm Γ' _ _ _ _ _ _ em e tt (relevant_type tA hsp) tu (relevant_type tB e0) drm') as e'.
      exact (ihw hsp Γ' _ m _ mB s' em e' tA' tB' tt' tu'
        (chain_trans (chain_sym chA) (chain_trans ch (chain_move mvs chB))) (inr (dwn', e0))).
    + exfalso.
      pose proof (chain_sort_relevance wfΣ hNorm hInj ch tA
        (normal_ctx_move_typing wfΣ mvs tB)) as r.
      destruct s; cbn in r, hsp; discriminate.
  - pose proof (dn_red_term Σ Γ' u u B s' (dn_red_refl Σ Γ' u) (normal_whnf_term_whnf _ _ _ _ d')) as dr'.
    pose proof (ihrm Γ' _ _ _ _ _ _ em e tt (relevant_type tA hsp) tu (relevant_type tB hs') dr') as e'.
    exact (ihw hsp Γ' u m B mB s' em e' tA' tB tt' tu (chain_trans (chain_sym chA) ch) (inr (d', hs'))).
Qed.

Lemma normal_proof_erasure {Γ t A nA} :
  normal_derivation Σ (nj_type Γ A nA sSProp) ->
  erasure_property (nj_normal Γ t (nfProof nA) A nA sSProp).
Proof.
  intros dA Γ' u m B mB s' em e tA tB tt tu ch d'.
  pose proof (mvs := normal_ctx_move_sym (typing_wf_local tA) em.1).
  pose proof (chain_sort_relevance wfΣ hNorm hInj ch tA
    (normal_ctx_move_typing wfΣ mvs tB)) as r.
  destruct d' as [d'|[d' hs']].
  - depelim d'.
    + exfalso. destruct s'; cbn in r, e0; discriminate.
    + cbn [normal_form_eqb].
      exact (chain_computational_type_eq em.1 tA tB (normal_sort_eqb_refl _ _) dA d' ch).
  - exfalso. destruct s'; cbn in r, hs'; discriminate.
Qed.

(** ** Neutral rules *)

Ltac fix_app_clash H :=
  let args := match type of H with
    | context [mkApps (tFix _ _) ?l] => l end in
  destruct args using rev_ind; cbn in H; [discriminate H|];
  rw mkApps_app in H; cbn in H; discriminate H.

Lemma neutral_rel_nf {Γ i m B s} :
  normal_derivation Σ (PCUICDeepNormal.nj_neutral Γ (tRel i) m B s) -> m = nfRel i.
Proof.
  intro d.
  remember (PCUICDeepNormal.nj_neutral Γ (tRel i) m B s) as j eqn:ej.
  induction d in B, s, ej |- *; try discriminate ej.
  all: injection ej as ? ? ? ? ?; subst.
  all: try discriminate.
  all: try reflexivity.
  all: try solve [match goal with H : _ |- _ => fix_app_clash H end].
  all: try solve [match goal with IH : forall B s, _ -> _ = _ |- _ => eapply IH; reflexivity end].
  all: reflexivity.
Qed.

Lemma neutral_const_nf {Γ c u m B s} :
  normal_derivation Σ (PCUICDeepNormal.nj_neutral Γ (tConst c u) m B s) ->
  m = nfConst c (normal_instance u).
Proof.
  intro d.
  remember (PCUICDeepNormal.nj_neutral Γ (tConst c u) m B s) as j eqn:ej.
  induction d in B, s, ej |- *; try discriminate ej.
  all: injection ej as ? ? ? ? ?; subst.
  all: try discriminate.
  all: try (injection H; intros; subst; reflexivity).
  all: try solve [match goal with H : _ |- _ => fix_app_clash H end].
  all: try solve [match goal with IH : forall B s, _ -> _ = _ |- _ => eapply IH; reflexivity end].
  all: reflexivity.
Qed.

Lemma neutral_spine_up_free {Γ u m B s} :
  normal_derivation Σ (PCUICDeepNormal.nj_neutral Γ u m B s) -> spine_up_free u.
Proof.
  intro d. pose proof (PCUICDeepNormalDeterminism.normal_derivation_neutral_whne d) as w.
  cbn [neutral_whne_property] in w. exact (whne_spine_up_free _ _ w).
Qed.

Lemma neutral_not_up {Γ u m B s} :
  normal_derivation Σ (PCUICDeepNormal.nj_neutral Γ u m B s) -> not_up u.
Proof.
  intro d. pose proof (PCUICDeepNormalDeterminism.normal_derivation_neutral_whne d) as w.
  cbn [neutral_whne_property] in w.
  destruct u; cbn; try exact I.
  - exact (PCUICDeepNormalDeterminism.whne_not_up _ _ _ _ w).
  - exact (PCUICDeepNormalDeterminism.whne_not_upA w).
Qed.

Lemma neutral_rel_erasure {Γ i decl s nA} :
  nth_error Γ i = Some decl ->
  normal_sort_eqb Σ s decl.(decl_sort) = true ->
  normal_derivation Σ (nj_whne Γ (tRel i)) -> erasure_property (nj_whne Γ (tRel i)) ->
  normal_derivation Σ (nj_type Γ (lift0 (S i) decl.(decl_type)) nA s) ->
  erasure_property (nj_neutral Γ (tRel i) (nfRel i) (lift0 (S i) decl.(decl_type)) s).
Proof.
  intros hn es dw ihw dA. split; [exact ihw|].
  intros Γ' u m B s' T U em e tt tu d'.
  pose proof (nu := neutral_not_up d').
  destruct u; cbn in e; try discriminate e; try contradiction.
  injection e as <-.
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads (dn_neutral_rel Σ Γ i decl s nA hn es dw dA) _ tt) as [ttA _].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads d' _ tu) as [tuB _].
  pose proof (mvs := normal_ctx_move_sym (typing_wf_local tt) em.1).
  rw (neutral_rel_nf d'). split; [apply normal_form_eqb_refl|].
  exact (typing_unique wfΣ _ _ _ _ ttA (normal_ctx_move_typing wfΣ mvs tuB)).
Qed.

Lemma neutral_const_erasure {Γ c u decl s nA} :
  declared_constant Σ c decl ->
  consistent_instance_ext Σ decl.(cst_universes) u ->
  normal_derivation Σ (nj_whne Γ (tConst c u)) -> erasure_property (nj_whne Γ (tConst c u)) ->
  normal_derivation Σ (nj_type Γ decl.(cst_type)@[u] nA s) ->
  erasure_property (nj_neutral Γ (tConst c u) (nfConst c (normal_instance u)) decl.(cst_type)@[u] s).
Proof.
  intros hd cu dw ihw dA. split; [exact ihw|].
  intros Γ' x m B s' T U em e tt tu d'.
  pose proof (nu := neutral_not_up d').
  destruct x; cbn in e; try discriminate e; try contradiction.
  injection e as <- <-.
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads (dn_neutral_const Σ Γ c u decl s nA hd cu dw dA) _ tt) as [ttA _].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads d' _ tu) as [tuB _].
  pose proof (mvs := normal_ctx_move_sym (typing_wf_local tt) em.1).
  rw (neutral_const_nf d'). split; [apply normal_form_eqb_refl|].
  exact (typing_unique wfΣ _ _ _ _ ttA (normal_ctx_move_typing wfΣ mvs tuB)).
Qed.

Lemma neutral_red_erasure {Γ t A A' s n} :
  normal_derivation Σ (nj_neutral Γ t n A s) -> erasure_property (nj_neutral Γ t n A s) ->
  normal_derivation Σ (nj_red_type Γ A A' s) ->
  erasure_property (nj_neutral Γ t n A' s).
Proof.
  intros dn ihn drt. split; [exact (fst ihn)|].
  intros Γ' u m B s' T U em e tt tu d'.
  destruct (snd ihn Γ' u m B s' T U em e tt tu d') as [en ch].
  split; [exact en|].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads dn _ tt) as [_ [tA _]].
  pose proof (ComputationalCertification.computation_type_red_sound
    wfΣ hNorm hInj hHeads drt tA) as [_ cA].
  exact (chain_trans (chain_sym (chain_cons (existT _ s cA) (chain_nil Σ Γ _))) ch).
Qed.

(** A lowering of a neutral's lifted inductive type (TO_REVIEW note 44)
    extends the chain by a raise. *)
Lemma neutral_lower_erasure {Γ t n s s' i u args} :
  normal_derivation Σ (nj_neutral Γ t n (tUp s s' (tInd i u args)) s') ->
  erasure_property (nj_neutral Γ t n (tUp s s' (tInd i u args)) s') ->
  erasure_property (nj_neutral Γ t n (tInd i u args) s).
Proof.
  intros dn ihn. split; [exact (fst ihn)|].
  intros Γ' u0 m B s0 T U em e tt tu d'.
  destruct (snd ihn Γ' u0 m B s0 T U em e tt tu d') as [en ch].
  split; [exact en|].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads dn _ tt) as [_ [tA _]].
  destruct (inversion_tUp tA) as [hI [w l]].
  exact (chain_raise hI w l ch).
Qed.

(** The other side of a neutral comparison may first reduce its type; the
    comparison against its underlying derivation extends along that
    reduction. *)
Definition neutral_root_not_red {j} (d : normal_derivation Σ j) : Prop :=
  match d with dn_neutral_red _ _ _ _ _ _ _ _ => False
  | dn_neutral_lower _ _ _ _ _ _ _ _ _ => False | _ => True end.

Definition neutral_base Γ t n A :=
  forall Γ' u m B s' T U,
    erasure_move Γ Γ' -> ea t = ea u ->
    Σ ;;; Γ |- t : T -> Σ ;;; Γ' |- u : U ->
    forall d' : normal_derivation Σ (nj_neutral Γ' u m B s'), neutral_root_not_red d' ->
    (normal_form_eqb Σ n m = true) × Chain Σ Γ A B.

Lemma neutral_of_base {Γ t n A} :
  neutral_base Γ t n A ->
  forall Γ' u m B s' T U,
    erasure_move Γ Γ' -> ea t = ea u ->
    Σ ;;; Γ |- t : T -> Σ ;;; Γ' |- u : U ->
    normal_derivation Σ (nj_neutral Γ' u m B s') ->
    (normal_form_eqb Σ n m = true) × Chain Σ Γ A B.
Proof.
  intros base Γ' u m B s' T U em e tt tu d'.
  pose proof (mvs := normal_ctx_move_sym (typing_wf_local tt) em.1).
  remember (PCUICDeepNormal.nj_neutral Γ' u m B s') as j eqn:ej.
  revert B s' ej.
  induction d'; intros B0 s0 ej; try discriminate ej.
  all: injection ej as ? ? ? ? ?; subst.
  all: try solve [exact (base _ _ _ _ _ _ _ em e tt tu ltac:(econstructor; eassumption) I)].
  1:{ (* a lowering (note 44): the chain ends with a lower *)
    destruct (IHd' _ _ eq_refl) as [en ch]. split; [exact en|].
    pose proof (ComputationalCertification.computational_derivation_certification
      wfΣ hNorm hInj hHeads d' _ tu) as [_ [tA _]].
    destruct (inversion_tUp tA) as [hI [w l]].
    exact (chain_trans ch (chain_move mvs (chain_lower hI w l (chain_nil Σ _ _)))). }
  rename d'1 into dn, d'2 into drt.
  destruct (IHd'1 _ _ eq_refl) as [en ch]. split; [exact en|].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads dn _ tu) as [_ [tA _]].
  pose proof (ComputationalCertification.computation_type_red_sound
    wfΣ hNorm hInj hHeads drt tA) as [_ cA].
  exact (chain_trans ch (chain_move mvs (chain_cons (existT _ _ cA) (chain_nil Σ _ _)))).
Qed.

Lemma app_fix_clash {Γ na sA sB A B f a U mfix idx args} :
  Σ ;;; Γ |- tApp na sA sB A B f a : U -> isFixApp f = false -> spine_up_free f ->
  ea (tApp na sA sB A B f a) = ea (mkApps (tFix mfix idx) args) -> False.
Proof.
  intros h hfx hs e.
  destruct args as [|x l] using rev_ind; [cbn in e; discriminate e|].
  rw mkApps_app in e. cbn in e. injection e as ef _.
  rw erase_mkApps in ef. cbn in ef.
  destruct (erase_fix_spine_inv f _ _ _ hs ef) as [mf [args' [[ef' _] _]]].
  subst f. rw isFixApp_mkApps_fix in hfx. discriminate hfx.
Qed.

Lemma neutral_app_erasure {Γ na sA sB A B f a S nf nA nB narg na' sA' sB' A' B' nTf} :
  isFixApp f = false ->
  erasure_property (nj_whne Γ (tApp na sA sB A B f a)) ->
  normal_derivation Σ (nj_neutral Γ f nf (tProd na' sA' sB' A' B') S) ->
  erasure_property (nj_neutral Γ f nf (tProd na' sA' sB' A' B') S) ->
  normal_derivation Σ (nj_type Γ (tProd na' sA' sB' A' B') nTf S) ->
  normal_derivation Σ (nj_type Γ A nA sA) ->
  normal_form_eqb Σ nTf (nfProd na.(binder_relevance) sA sB nA nB) = true ->
  normal_derivation Σ (nj_normal Γ a narg A nA sA) ->
  erasure_property (nj_normal Γ a narg A nA sA) ->
  erasure_property (nj_neutral Γ (tApp na sA sB A B f a)
    (nfApp na.(binder_relevance) sA sB nf nA nB narg) (B' {0 := a}) sB').
Proof.
  intros hfx ihw df ihf dTf dA enT da iha.
  split; [exact ihw|].
  apply neutral_of_base. intros Γ' u m B0 s' T U em e tt tu d' nr.
  pose proof (mvs := normal_ctx_move_sym (typing_wf_local tt) em.1).
  depelim d'; try solve [cbn in e; discriminate e | destruct nr].
  2: { exfalso. exact (app_fix_clash tt hfx (neutral_spine_up_free df) e). }
  cbn in e. injection e as ef ea0.
  destruct (annotated_app_inversion tt) as [hA [hB [hf ha]]].
  destruct (annotated_app_inversion tu) as [hA0 [hB0 [hf0 ha0]]].
  rename d'2 into df0, d'3 into dTf0, d'4 into dA0, e3 into enT0, d'6 into da0.
  destruct (snd ihf Γ' _ _ _ _ _ _ em ef hf hf0 df0) as [enf chf].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads df _ hf) as [tfP [tP _]].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads df0 _ hf0) as [tfP0 [tP0 _]].
  pose proof (chain_computational_type_el em.1 tP tP0 dTf dTf0 chf) as elT.
  pose proof (normal_type_el_eqb_trans _ _ _ _ _ _ _
    (normal_type_el_eqb_sym _ _ _ _ _
      (normal_form_eqb_el _ _ _ _ _ enT (normal_sort_eqb_refl _ _)))
    (normal_type_el_eqb_trans _ _ _ _ _ _ _ elT
      (normal_form_eqb_el _ _ _ _ _ enT0 (normal_sort_eqb_refl _ _)))) as elP.
  destruct (el_gen_prod_inv _ _ _ _ _ _ _ _ _ _ elP)
    as [sa1 [sb1 [a1 [b1 [es [r1 [r2 [elA elB]]]]]]]].
  cbn in es. injection es as er esa esb ena enb. subst sa1 sb1 a1 b1.
  pose proof (tA := unlift_TypUniv hA). pose proof (tA0 := unlift_TypUniv hA0).
  pose proof (chA := computational_type_el_chain em.1 tA tA0 dA dA0 elA).
  pose proof (ena := iha Γ' _ _ _ _ _ em ea0 tA tA0 ha ha0 chA (inl da0)).
  pose proof (cva := computational_normal_conv em.1 ha ha0 dA da dA0 da0 ena).
  pose proof (hP := type_Prod _ _ _ _ _ _ _ hA hB).
  pose proof (chP := typing_unique wfΣ _ _ _ _ hf tfP).
  destruct (chain_product_collapse wfΣ hNorm hInj hP chP) as [cAA' _].
  destruct (chain_product_collapse wfΣ hNorm hInj tP chf) as [cA' cB'].
  pose proof (cAA0' := chain_trans cAA' cA').
  pose proof (haA' := type_chain_with_sortings _ (chain_target_sortings_of wfΣ cAA') _ ha).
  pose proof (haA0' := type_chain_with_sortings _ (chain_target_sortings_of wfΣ cAA0') _ ha).
  pose proof (tP0Γ := normal_ctx_move_typing wfΣ mvs tP0).
  destruct (prod_parts_typing tP0Γ) as [tA0'Γ tB0'Γ].
  pose proof (hP0 := type_Prod _ _ _ _ _ _ _ hA0 hB0).
  destruct (chain_product_collapse wfΣ hNorm hInj hP0 (typing_unique wfΣ _ _ _ _ hf0 tfP0))
    as [cA0 _].
  pose proof (ha0Γ := normal_ctx_move_typing wfΣ mvs
    (type_chain_with_sortings _ (chain_target_sortings_of wfΣ cA0) _ ha0)).
  split.
  - cbn [normal_form_eqb].
    rw er eqb_refl r1 r2 enf elA elB ena. reflexivity.
  - refine (chain_trans (cB' _ haA') _).
    eapply chain_cons; [|apply chain_nil]. eexists.
    exact (conv_subst0 tB0'Γ haA0' ha0Γ (conversion_retype wfΣ cva haA0')).
Qed.


Lemma neutral_proj_erasure {Γ p u params s c mdecl idecl cdecl pdecl
    sr nI nparams nc nfield u' args src nfield'} :
  declared_projection Σ p mdecl idecl cdecl pdecl ->
  consistent_instance_ext Σ mdecl.(ind_universes) u ->
  #|params| = mdecl.(ind_npars) ->
  erasure_property (nj_whne Γ (tProj p u params s c)) ->
  normal_derivation Σ (nj_type Γ (tInd p.(proj_ind) u params) nI sr) ->
  normal_derivation Σ (nj_args Γ params
    (List.rev (subst_instance u (ind_params mdecl : context))) nparams) ->
  erasure_property (nj_args Γ params
    (List.rev (subst_instance u (ind_params mdecl : context))) nparams) ->
  normal_derivation Σ (nj_neutral Γ c nc (tInd p.(proj_ind) u' args) src) ->
  erasure_property (nj_neutral Γ c nc (tInd p.(proj_ind) u' args) src) ->
  normal_derivation Σ (nj_type Γ (subst0 (c :: List.rev params) pdecl.(proj_type)@[u]) nfield s) ->
  eq_sort Σ  (subst_instance_sort u pdecl.(proj_sort)) s ->
  #|args| = mdecl.(ind_npars) ->
  normal_derivation Σ (nj_type Γ
    (subst0 (c :: List.rev args) pdecl.(proj_type)@[u']) nfield' s) ->
  normal_derivation Σ (nj_neutral Γ (tProj p u params s c)
    (nfProj p (normal_instance u) nparams s nc)
    (subst0 (c :: List.rev args) pdecl.(proj_type)@[u']) s) ->
  erasure_property (nj_neutral Γ (tProj p u params s c)
    (nfProj p (normal_instance u) nparams s nc)
    (subst0 (c :: List.rev args) pdecl.(proj_type)@[u']) s).
Proof.
  intros hd cu hlen ihw dI dpar ihpar dc ihc dfield csort hlenargs dfield' dfull.
  split; [exact ihw|].
  apply neutral_of_base. intros Γ' u0 m B0 s' T U em e tt tu d' nr.
  pose proof (mvs := normal_ctx_move_sym (typing_wf_local tt) em.1).
  pose proof d' as dfull0.
  depelim d'; try solve [cbn in e; discriminate e | destruct nr].
  2: { exfalso. fix_app_clash e. }
  cbn in e. injection e as ep ec. subst p0.
  assert (hg : declared_projection_gen (lookup_env Σ) p mdecl idecl cdecl pdecl)
    by (pose proof hd as hg; unshelve eapply declared_projection_to_gen in hg; tea).
  assert (hg0 : declared_projection_gen (lookup_env Σ) p mdecl0 idecl0 cdecl0 pdecl0)
    by (pose proof d as hg0; unshelve eapply declared_projection_to_gen in hg0; tea).
  destruct (declared_projection_inj hg hg0) as [ee1 [ee2 [ee3 ee4]]].
  subst mdecl0 idecl0 cdecl0 pdecl0.
  destruct (annotated_projection_inversion tt)
    as (md1 & id1 & cd1 & pd1 & hd1 & cu1' & hc & hlen1 & hi & hfield & hcs & _).
  assert (hg1 : declared_projection_gen (lookup_env Σ) p md1 id1 cd1 pd1)
    by (pose proof hd1 as hg1; unshelve eapply declared_projection_to_gen in hg1; tea).
  destruct (declared_projection_inj hg hg1) as [ee1 [ee2 [ee3 ee4]]].
  subst md1 id1 cd1 pd1.
  destruct (annotated_projection_inversion tu)
    as (md1 & id1 & cd1 & pd1 & hd2 & cu2' & hc0 & hlen2 & hi0 & hfield0 & hcs0 & _).
  assert (hg2 : declared_projection_gen (lookup_env Σ) p md1 id1 cd1 pd1)
    by (pose proof hd2 as hg2; unshelve eapply declared_projection_to_gen in hg2; tea).
  destruct (declared_projection_inj hg hg2) as [ee1 [ee2 [ee3 ee4]]].
  subst md1 id1 cd1 pd1.
  destruct (snd ihc Γ' c0 nc0 _ _ _ _ em ec hc hc0 d'4) as [enc chc].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads dc _ hc) as [tcA _].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads d'4 _ hc0) as [tc0A _].
  pose proof (ch1 := typing_unique wfΣ _ _ _ _ hc tcA).
  pose proof (ch2 := chain_move mvs (typing_unique wfΣ _ _ _ _ tc0A hc0)).
  pose proof (chI := chain_trans (chain_trans ch1 chc) ch2).
  destruct (annotated_typing_boundary hc) as [sI hI].
  pose proof (hc0Γ := normal_ctx_move_typing wfΣ mvs hc0).
  destruct (annotated_typing_boundary hc0Γ) as [sI0 hI0].
  assert (hgi : declared_inductive_gen (lookup_env Σ) (proj_ind p) mdecl idecl)
    by (pose proof (proj1 (proj1 hd)) as hgi; unshelve eapply declared_inductive_to_gen in hgi; tea).
  destruct (ComputationalSoundness.chain_ind_agree wfΣ hNorm hInj hI hI0 chI)
    as [[md1 [id1 [hd1' [cuu [cuu1 [hcmp cw]]]]]]|(md1 & id1 & v1 & hd1' & hv1 & _)].
  2: { exfalso.
    assert (hgi1 : declared_inductive_gen (lookup_env Σ) (proj_ind p) md1 id1)
      by (pose proof hd1' as hgi1; unshelve eapply declared_inductive_to_gen in hgi1; tea).
    destruct (declared_inductive_inj hgi hgi1) as [ee5 ee6]. subst md1 id1.
    pose proof (proj1 (proj2 hd)) as hn.
    rw (ind_movable_no_projs _ _ _ (ind_var_movable _ _ _ _ hv1).1) in hn.
    destruct (proj_arg p); discriminate hn. }
  assert (hgi1 : declared_inductive_gen (lookup_env Σ) (proj_ind p) md1 id1)
    by (pose proof hd1' as hgi1; unshelve eapply declared_inductive_to_gen in hgi1; tea).
  destruct (declared_inductive_inj hgi hgi1) as [ee5 ee6]. subst md1 id1.
  destruct (on_declared_projection hd) as [[_ _] [[[_ hps] _] _]].
  pose proof (hnoidx := on_projs_noidx _ _ _ _ _ _ hps).
  apply length_zero_iff_nil in hnoidx.
  assert (htel : forall v, ind_telescope mdecl idecl v = (ind_params mdecl)@[v])
    by (intro v; now rw /ind_telescope hnoidx /app_context /=).
  rw htel in cw.
  pose proof (agree := args_agree_of_conv_ctx_inst cw).
  pose proof (hwd := conv_boundary_ind_telescope_decl (proj1 (proj1 hd))).
  assert (etel : tel_rel Γ Γ' (List.rev (ind_params mdecl)@[u])
                   (List.rev (ind_params mdecl)@[u1])).
  { pose proof (tel_rel_instances (conv_boundary_ind_lookup (proj1 (proj1 hd)))
      cuu cuu1 hcmp em.1 (typing_wf_local tt) (List.rev (ind_params mdecl)) [] [] [])
      as h.
    rw !subst_telescope_empty in h. rw !rev_subst_instance. apply h; [|constructor].
    rw app_context_nil_l List.rev_involutive. rw hnoidx in hwd. exact hwd. }
  pose proof (hwp := (conv_boundary_ind_telescope (typing_wf_local tt) (proj1 (proj1 hd)) cu).1).
  rw htel in hwp.
  pose proof (hwp0 := (conv_boundary_ind_telescope (typing_wf_local tu) (proj1 (proj1 hd)) c1).1).
  rw htel in hwp0.
  pose proof (cti := ComputationalCertification.certification_args_typing_of_ctx_inst wfΣ hwp hi).
  pose proof (cti0 := ComputationalCertification.certification_args_typing_of_ctx_inst wfΣ hwp0 hi0).
  pose proof (enpar := ihpar Γ' params0 _ nparams0 em agree cti cti0 etel d'3).
  assert (es : eq_sort Σ  s s0).
  { pose proof (PCUICUnivSubstitutionConv.compare_sort_instances_agree (proj_sort pdecl) hcmp) as h.
    etransitivity; [exact (compare_sort_sym' csort)|].
    etransitivity; [exact h|assumption]. }
  assert (esb : normal_sort_eqb Σ s s0 = true) by (apply normal_sort_eqb_spec; exact es).
  split.
  - cbn [normal_form_eqb].
    rw eqb_refl enpar enc esb (proj2 (normal_instance_eqb_spec _ _ _) hcmp). reflexivity.
  - pose proof (cvc := computational_neutral_conv em.1 hc hc0 dc d'4 enc).
    pose proof (cvc' := conversion_retype wfΣ cvc hc).
    assert (cvp : convSpec0 typing Σ Γ  (tProj p u params s c)
      (tProj p u1 params0 s0 c0) (subst0 (c :: List.rev params) pdecl.(proj_type)@[u])).
    { eapply conv_Proj; [exact hd|exact es|exact (typing_wf_sort wfΣ hfield0)|exact hcmp
        |exact cu|exact c1|exact hlen|exact hfield|exact cw|exact cvc'|exact csort]. }
    pose proof (ComputationalCertification.computational_derivation_certification
      wfΣ hNorm hInj hHeads dfull _ tt) as [tA _].
    pose proof (ComputationalCertification.computational_derivation_certification
      wfΣ hNorm hInj hHeads dfull0 _ tu) as [tA0 _].
    pose proof (chA := typing_unique wfΣ _ _ _ _ tA (conv_typing wfΣ _  _ _ _ cvp).1).
    pose proof (chB := typing_unique wfΣ _ _ _ _ (conv_typing wfΣ _  _ _ _ cvp).2
      (normal_ctx_move_typing wfΣ mvs tA0)).
    exact (chain_trans chA chB).
Qed.

(** Two neutrals of agreeing forms have Chain related types: the forms give
    a conversion of the two subjects, and both types are types of it. *)
Lemma neutral_eqb_chain {Γ Γ' t u n m A B s s' T U} :
  erasure_move Γ Γ' ->
  Σ ;;; Γ |- t : T -> Σ ;;; Γ' |- u : U ->
  normal_derivation Σ (nj_neutral Γ t n A s) ->
  normal_derivation Σ (nj_neutral Γ' u m B s') ->
  normal_form_eqb Σ n m = true -> Chain Σ Γ A B.
Proof.
  intros em ht hu dt du e.
  pose proof (mvs := normal_ctx_move_sym (typing_wf_local ht) em.1).
  pose proof (cv := computational_neutral_conv em.1 ht hu dt du e).
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads dt _ ht) as [tA _].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads du _ hu) as [tB _].
  pose proof (cv' := conversion_retype wfΣ cv tA).
  pose proof (chA := typing_unique wfΣ _ _ _ _ tA (conv_typing wfΣ _  _ _ _ cv').1).
  pose proof (chB := typing_unique wfΣ _ _ _ _ (conv_typing wfΣ _  _ _ _ cv').2
    (normal_ctx_move_typing wfΣ mvs tB)).
  exact (chain_trans chA chB).
Qed.

Lemma case_predicate_context_sorts ind md id p p' :
  erase_predicate p = erase_predicate p' ->
  map decl_sort (case_predicate_context ind md id p) =
  map decl_sort (case_predicate_context ind md id p').
Proof.
  intro e. destruct (erase_predicate_parts p p' e) as [eu [_ [_ [ec _]]]].
  unfold case_predicate_context, case_predicate_context_gen, pre_case_predicate_context_gen.
  rw eu ec. apply map2_set_binder_name_sorts.
  unfold inst_case_context. rw !subst_context_sorts. reflexivity.
Qed.

Lemma neutral_case_erasure {Γ ci p c brs mdecl idecl ps nparams nctx nret nbs nc Tc si} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_relevance) = Relevant ->
  normal_case_constraints Σ ci p ps mdecl idecl ->
  erasure_property (nj_whne Γ (tCase ci p c brs)) ->
  normal_derivation Σ (nj_args Γ (p.(pparams) ++ p.(pindices))
    (List.rev (ind_telescope mdecl idecl p.(puinst))) nparams) ->
  erasure_property (nj_args Γ (p.(pparams) ++ p.(pindices))
    (List.rev (ind_telescope mdecl idecl p.(puinst))) nparams) ->
  normal_derivation Σ (nj_context Γ (case_predicate_context ci.(ci_ind) mdecl idecl p) nctx) ->
  erasure_property (nj_context Γ (case_predicate_context ci.(ci_ind) mdecl idecl p) nctx) ->
  normal_derivation Σ (nj_type (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p)
    p.(preturn) nret ps) ->
  erasure_property (nj_type (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p)
    p.(preturn) nret ps) ->
  normal_derivation Σ (nj_branches Γ ci mdecl idecl p 0 idecl.(ind_ctors) brs nbs) ->
  erasure_property (nj_branches Γ ci mdecl idecl p 0 idecl.(ind_ctors) brs nbs) ->
  normal_derivation Σ (nj_neutral Γ c nc Tc si) ->
  erasure_property (nj_neutral Γ c nc Tc si) ->
  normal_derivation Σ (nj_neutral Γ (tCase ci p c brs)
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) nparams nctx nret nbs nc nfNil)
    (case_result_type ci mdecl idecl p p.(pindices) c) ps) ->
  erasure_property (nj_neutral Γ (tCase ci p c brs)
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) nparams nctx nret nbs nc nfNil)
    (case_result_type ci mdecl idecl p p.(pindices) c) ps).
Proof.
  intros hd hrel ncc ihw dpar ihpar dctx ihctx dret ihret dbrs ihbrs dc ihc dfull.
  split; [exact ihw|].
  apply neutral_of_base. intros Γ' u0 m B0 s' T U em e tt tu d' nr.
  pose proof (mvs := normal_ctx_move_sym (typing_wf_local tt) em.1).
  pose proof d' as dfull0.
  depelim d'; try solve [cbn in e; discriminate e | destruct nr].
  2: { exfalso. rw !erase_case in e. injection e as eci _ _ _. subst ci0.
    exact (PCUICDeepNormalDeterminism.relevance_absurd wfΣ hd (ic_declared d) hrel (ic_relevance d)). }
  2: { exfalso. rw !erase_case in e. injection e as eci _ _ _. subst ci0.
    exact (PCUICDeepNormalDeterminism.relevance_absurd wfΣ hd d hrel e1). }
  2: { exfalso. rw !erase_case in e. fix_app_clash e. }
  rename d into hd0, n into ncc0.
  rw !erase_case in e.
  assert (ci0 = ci) as -> by congruence.
  assert (ep : erase_predicate p = erase_predicate p0) by congruence.
  assert (ec : ea c = ea c0) by congruence.
  assert (ebr : map erase_branch brs = map erase_branch brs0) by congruence.
  assert (mdecl0 = mdecl × idecl0 = idecl) as [-> ->].
  { pose proof hd as hg. pose proof hd0 as hg'.
    unshelve eapply declared_inductive_to_gen in hg; tea.
    unshelve eapply declared_inductive_to_gen in hg'; tea.
    destruct (declared_inductive_inj hg' hg) as [-> ->]. now split. }
  destruct (erase_predicate_parts p p0 ep) as [eu [epars [eidx [ectx eret]]]].
  destruct (ComputationalCertification.certification_case_parts wfΣ hd ncc tt)
    as [hret [hc [hside [hbr _]]]].
  destruct (ComputationalCertification.certification_case_parts wfΣ hd ncc0 tu)
    as [hret0 [hc0 [hside0 [hbr0 _]]]].
  pose proof (ncc_sort _ _ _ _ _ _ ncc) as eps. pose proof (ncc_sort _ _ _ _ _ _ ncc0) as eps0.
  assert (eqb_all : normal_form_eqb Σ
    (nfCase ci (ci_npar ci) (ci_relevance ci) (psort p)
       (normal_instance (puinst p)) nparams nctx nret nbs nc nfNil)
    (nfCase ci (ci_npar ci) (ci_relevance ci) (psort p0)
       (normal_instance (puinst p0)) nparams0 nctx0 nret0 nbs0 nc0 nfNil) = true).
  2: { split; [exact eqb_all|].
    exact (neutral_eqb_chain em tt tu dfull dfull0 eqb_all). }
  (* Parameters *)
  destruct hside as [eqnp wfpred cu wfpctx convpctx _ _ indinst _ _ eind esrt].
  destruct hside0 as [eqnp0 wfpred0 cu0 wfpctx0 convpctx0 _ _ indinst0 _ _ eind0 esrt0].
  pose proof (wfΓ := typing_wf_local hc).
  pose proof (wfΓ' := typing_wf_local hc0).
  destruct (conv_boundary_ind_telescope wfΓ hd cu) as [hwtel _].
  destruct (conv_boundary_ind_telescope wfΓ' hd cu0) as [hwtel' _].
  assert (etel : tel_rel Γ Γ' (List.rev (ind_telescope mdecl idecl p.(puinst)))
                   (List.rev (ind_telescope mdecl idecl p0.(puinst)))).
  { rw -eu. pose proof (tel_rel_conv_subslet em.1 (List.rev (ind_telescope mdecl idecl p.(puinst))) [] [] [])
      as h. rw !subst_telescope_empty in h. apply h; [|constructor].
    rw List.rev_involutive. exact hwtel. }
  assert (eargs : map ea (p.(pparams) ++ p.(pindices)) = map ea (p0.(pparams) ++ p0.(pindices)))
    by now rw !map_app epars eidx.
  pose proof (ComputationalCertification.certification_args_typing_of_ctx_inst wfΣ hwtel indinst) as cti.
  pose proof (ComputationalCertification.certification_args_typing_of_ctx_inst wfΣ hwtel' indinst0) as cti'.
  pose proof (hpar := ihpar Γ' _ _ nparams0 em (args_agree_of_erase eargs) cti cti' etel d'2).
  (* Predicate context *)
  destruct (ihctx Γ' _ nctx0 em
    (erase_case_predicate_context_congr ci mdecl idecl p p0 ep)
    (case_predicate_context_sorts ci mdecl idecl p p0 ep)
    (typing_wf_local hret) (typing_wf_local hret0) d'3) as [hctx emc].
  (* Return type *)
  pose proof (hretq := ihret _ (preturn p0) nret0 s' ps s' emc eret hret hret0 (inl d'4)).
  (* Branches *)
  rw -eps in hbr. rw -eps0 in hbr0.
  pose proof (hbrs := ihbrs Γ' p0 brs0 nbs0 em ep ebr
    (ComputationalCertification.certification_case_branches hbr)
    (ComputationalCertification.certification_case_branches hbr0) d'5).
  (* Scrutinee *)
  destruct (snd ihc Γ' c0 nc0 _ _ _ _ em ec hc hc0 d'7) as [hscr _].
  pose proof (ncc_relevance _ _ _ _ _ _ ncc) as er.
  pose proof (ncc_relevance _ _ _ _ _ _ ncc0) as er0.
  rw -eps -eps0 in hretq. rw -eps in er. rw -eps0 in er0.
  cbn [normal_form_eqb]. rw er er0 eu !eqb_refl
    (normal_form_eqb_refl _ (normal_instance (puinst p0))) hpar hctx hretq hbrs hscr.
  reflexivity.
Qed.

Lemma comp_branch_typings_one {Γ ci md id p ptm brs cd br} :
  brs = [br] -> id.(ind_ctors) = [cd] ->
  ComputationalComparison.comp_branch_typings (Σ := Σ) Γ ci md id p ptm 0 id.(ind_ctors) brs ->
  ComputationalComparison.comp_branch_typings (Σ := Σ) Γ ci md id p ptm 0 [cd] [br].
Proof. intros -> e. rw e. exact. Qed.

Lemma neutral_case_irrel_erasure {Γ ci p c brs} (d : irrelevant_case_data Σ Γ ci p c brs)
    {nl nr nparams nctx nret nbs nc nI ps} :
  normal_derivation Σ (nj_type (ic_context d) (ic_left d) nl p.(psort)) ->
  erasure_property (nj_type (ic_context d) (ic_left d) nl p.(psort)) ->
  normal_derivation Σ (nj_type (ic_context d) (ic_right d) nr p.(psort)) ->
  erasure_property (nj_type (ic_context d) (ic_right d) nr p.(psort)) ->
  normal_case_guard Σ (ic_cdecl d) nl nr = false ->
  normal_case_constraints Σ ci p ps d.(ic_mdecl) d.(ic_idecl) ->
  normal_derivation Σ (nj_args Γ (p.(pparams) ++ p.(pindices))
    (List.rev (ind_telescope d.(ic_mdecl) d.(ic_idecl) p.(puinst))) nparams) ->
  erasure_property (nj_args Γ (p.(pparams) ++ p.(pindices))
    (List.rev (ind_telescope d.(ic_mdecl) d.(ic_idecl) p.(puinst))) nparams) ->
  normal_derivation Σ (nj_context Γ
    (case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p) nctx) ->
  erasure_property (nj_context Γ
    (case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p) nctx) ->
  normal_derivation Σ (nj_type
    (Γ ,,, case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p)
    p.(preturn) nret ps) ->
  erasure_property (nj_type
    (Γ ,,, case_predicate_context ci.(ci_ind) d.(ic_mdecl) d.(ic_idecl) p)
    p.(preturn) nret ps) ->
  normal_derivation Σ (nj_branches Γ ci d.(ic_mdecl) d.(ic_idecl) p 0
    [d.(ic_cdecl)] [d.(ic_branch)] nbs) ->
  erasure_property (nj_branches Γ ci d.(ic_mdecl) d.(ic_idecl) p 0
    [d.(ic_cdecl)] [d.(ic_branch)] nbs) ->
  normal_derivation Σ (nj_normal Γ c nc
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sSProp) ->
  erasure_property (nj_normal Γ c nc
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sSProp) ->
  normal_derivation Σ (nj_neutral Γ (tCase ci p c brs)
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) nparams nctx nret nbs nc
      (nfCons nl (nfCons nr nfNil)))
    (case_result_type ci d.(ic_mdecl) d.(ic_idecl) p p.(pindices) c) ps) ->
  erasure_property (nj_neutral Γ (tCase ci p c brs)
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) nparams nctx nret nbs nc
      (nfCons nl (nfCons nr nfNil)))
    (case_result_type ci d.(ic_mdecl) d.(ic_idecl) p p.(pindices) c) ps).
Proof.
  intros dl ihl dr ihr hg ncc dpar ihpar dctx ihctx dret ihret dbrs ihbrs dc ihc dfull.
  split; [exact (case_irrel_whne_erasure d dl ihl dr ihr hg dpar ihpar)|].
  apply neutral_of_base. intros Γ' u0 m B0 s' T U em e tt tu d' nr0.
  pose proof d' as dfull0.
  depelim d'; try solve [cbn in e; discriminate e | destruct nr0].
  1: { exfalso. rw !erase_case in e. injection e as eci _ _ _. subst ci0.
    exact (PCUICDeepNormalDeterminism.relevance_absurd wfΣ d0 (ic_declared d) e0 (ic_relevance d)). }
  2: { exfalso. rw !erase_case in e. injection e as eci _ _ _. subst ci0.
    pose proof (ic_declared d) as hgd. pose proof d0 as hgd'.
    unshelve eapply declared_inductive_to_gen in hgd; tea.
    unshelve eapply declared_inductive_to_gen in hgd'; tea.
    destruct (declared_inductive_inj hgd' hgd) as [_ eid].
    pose proof (ic_one_constructor d) as h1. congruence. }
  2: { exfalso. rw !erase_case in e. fix_app_clash e. }
  rename n into ncc0, nr1 into nrr. clear nrr.
  assert (ci0 = ci) as -> by (rw !erase_case in e; congruence).
  destruct (irrel_case_move d d0 em e tt tu dpar ihpar d'3) as [emc [eleft [eright ecd]]].
  rw !erase_case in e.
  assert (ep : erase_predicate p = erase_predicate p0) by congruence.
  assert (ec : ea c = ea c0) by congruence.
  assert (ebr : map erase_branch [ic_branch d] = map erase_branch [ic_branch d0]).
  { rw -(ic_one_branch d) -(ic_one_branch d0). congruence. }
  destruct (ComputationalComparison.comp_irrelevant_iota_guard_sorts wfΣ d tt)
    as [_ [tl tr]].
  destruct (ComputationalComparison.comp_irrelevant_iota_guard_sorts wfΣ d0 tu)
    as [_ [tl0 tr0]].
  pose proof (hlq := ihl _ _ nl0 _ _ _ emc eleft tl tl0 (inl d'1)).
  pose proof (hrq := ihr _ _ nr0 _ _ _ emc eright tr tr0 (inl d'2)).
  pose proof (ic_declared d) as hd. pose proof (ic_declared d0) as hd0.
  pose proof (ic_one_constructor d) as hone.
  pose proof (ic_one_branch d) as hob. pose proof (ic_one_branch d0) as hob0.
  pose proof (ic_relevance d) as hirr.
  assert (ic_mdecl d0 = ic_mdecl d × ic_idecl d0 = ic_idecl d) as [emd eid].
  { pose proof (ic_declared d) as hgd. pose proof (ic_declared d0) as hgd'.
    unshelve eapply declared_inductive_to_gen in hgd; tea.
    unshelve eapply declared_inductive_to_gen in hgd'; tea.
    destruct (declared_inductive_inj hgd' hgd) as [a b]. now split. }
  rw emd eid in ncc0. rw emd eid in d'3. rw emd eid in d'4. rw emd eid in d'5.
  rw emd eid in d'6. rw emd eid in hd0.
  rw ecd in d'6.
  destruct (erase_predicate_parts p p0 ep) as [eu [epars [eidx [ectx eret]]]].
  destruct (ComputationalCertification.certification_case_parts wfΣ hd ncc tt)
    as [hret [hc [hside [hbr _]]]].
  destruct (ComputationalCertification.certification_case_parts wfΣ hd0 ncc0 tu)
    as [hret0 [hc0 [hside0 [hbr0 _]]]].
  pose proof (ncc_sort _ _ _ _ _ _ ncc) as eps. pose proof (ncc_sort _ _ _ _ _ _ ncc0) as eps0.
  (* Parameters *)
  destruct hside as [eqnp wfpred cu wfpctx convpctx _ _ indinst _ _ eind esrt].
  destruct hside0 as [eqnp0 wfpred0 cu0 wfpctx0 convpctx0 _ _ indinst0 _ _ eind0 esrt0].
  pose proof (wfΓ := typing_wf_local hc).
  pose proof (wfΓ' := typing_wf_local hc0).
  destruct (conv_boundary_ind_telescope wfΓ hd cu) as [hwtel wfS].
  destruct (conv_boundary_ind_telescope wfΓ' hd cu0) as [hwtel' wfS0].
  assert (etel : tel_rel Γ Γ' (List.rev (ind_telescope (ic_mdecl d) (ic_idecl d) p.(puinst)))
                   (List.rev (ind_telescope (ic_mdecl d) (ic_idecl d) p0.(puinst)))).
  { rw -eu. pose proof (tel_rel_conv_subslet em.1
      (List.rev (ind_telescope (ic_mdecl d) (ic_idecl d) p.(puinst))) [] [] []) as h.
    rw !subst_telescope_empty in h. apply h; [|constructor].
    rw List.rev_involutive. exact hwtel. }
  assert (eargs : map ea (p.(pparams) ++ p.(pindices)) = map ea (p0.(pparams) ++ p0.(pindices)))
    by now rw !map_app epars eidx.
  pose proof (ComputationalCertification.certification_args_typing_of_ctx_inst wfΣ hwtel indinst) as cti.
  pose proof (ComputationalCertification.certification_args_typing_of_ctx_inst wfΣ hwtel' indinst0) as cti'.
  pose proof (hpar := ihpar Γ' _ _ nparams0 em (args_agree_of_erase eargs) cti cti' etel d'3).
  (* Predicate context *)
  destruct (ihctx Γ' _ nctx0 em
    (erase_case_predicate_context_congr ci (ic_mdecl d) (ic_idecl d) p p0 ep)
    (case_predicate_context_sorts ci (ic_mdecl d) (ic_idecl d) p p0 ep)
    (typing_wf_local hret) (typing_wf_local hret0) d'4) as [hctx emc'].
  (* Return type *)
  pose proof (hretq := ihret _ (preturn p0) nret0 s' ps s' emc' eret hret hret0 (inl d'5)).
  (* Branches *)
  rw -eps in hbr. rw -eps0 in hbr0.
  pose proof (bt := ComputationalCertification.certification_case_branches hbr).
  pose proof (bt0 := ComputationalCertification.certification_case_branches hbr0).
  pose proof (bt1 := comp_branch_typings_one hob hone bt).
  pose proof (bt2 := comp_branch_typings_one hob0 hone bt0).
  pose proof (hbrs := ihbrs Γ' p0 [ic_branch d0] nbs0 em ep ebr bt1 bt2 d'6).
  (* Scrutinee *)
  destruct (annotated_typing_boundary hc) as [sI hI].
  destruct (annotated_typing_boundary hc0) as [sI0 hI0].
  pose proof (ComputationalCertification.certification_irrelevant_ind_sort wfΣ hd hirr hI) as hIs.
  pose proof (ComputationalCertification.certification_irrelevant_ind_sort wfΣ hd hirr hI0) as hIs0.
  set (A := tInd ci (puinst p) (pparams p ++ pindices p)) in *.
  set (A0 := tInd ci (puinst p0) (pparams p0 ++ pindices p0)) in *.
  assert (chI : Chain Σ Γ A A0).
  { destruct (ind_var ci (ic_mdecl d) (ic_idecl d)) as [vI|] eqn:hvI.
    - pose proof (dn_type_red Σ Γ A A _ _ (dn_red_type Σ Γ A A _ (dn_red_refl Σ Γ A)
        (dn_whnf_ind Σ Γ ci _ _))
        (dn_type_indV Σ Γ ci _ _ _ _ _ _ nparams hd hvI cu wfS (normal_sort_eqb_refl _ _) dpar)) as dA.
      pose proof (dn_type_red Σ Γ' A0 A0 _ _ (dn_red_type Σ Γ' A0 A0 _ (dn_red_refl Σ Γ' A0)
        (dn_whnf_ind Σ Γ' ci _ _))
        (dn_type_indV Σ Γ' ci _ _ _ _ _ _ nparams0 hd hvI cu0 wfS0 (normal_sort_eqb_refl _ _) d'3)) as dA0.
      refine (computational_type_el_chain em.1 hIs hIs0 dA dA0 _).
      rw -eu. eapply el_gen_indV_intro; [cbn [nf_strip_up]; reflexivity| |].
      + apply normal_form_eqb_refl.
      + exact (el_args_eqb _ _ _ _ _ hpar).
    - pose proof (dn_type_red Σ Γ A A _ _ (dn_red_type Σ Γ A A _ (dn_red_refl Σ Γ A)
        (dn_whnf_ind Σ Γ ci _ _))
        (dn_type_ind Σ Γ ci _ _ _ _ _ nparams hd hvI cu wfS (normal_sort_eqb_refl _ _) dpar)) as dA.
      pose proof (dn_type_red Σ Γ' A0 A0 _ _ (dn_red_type Σ Γ' A0 A0 _ (dn_red_refl Σ Γ' A0)
        (dn_whnf_ind Σ Γ' ci _ _))
        (dn_type_ind Σ Γ' ci _ _ _ _ _ nparams0 hd hvI cu0 wfS0 (normal_sort_eqb_refl _ _) d'3)) as dA0.
      refine (computational_type_el_chain em.1 hIs hIs0 dA dA0 _).
      rw -eu. apply normal_form_eqb_el; [|apply normal_sort_eqb_refl].
      cbn [normal_form_eqb]. rw !eqb_refl (normal_form_eqb_refl _ (normal_instance (puinst p))) hpar.
      reflexivity. }
  pose proof (hscr := ihc Γ' c0 nc0 A0 nI0 sSProp em ec hIs hIs0 hc hc0 chI (inl d'7)).
  pose proof (ncc_relevance _ _ _ _ _ _ ncc) as er.
  pose proof (ncc_relevance _ _ _ _ _ _ ncc0) as er0.
  rw -eps -eps0 in hretq. rw -eps in er. rw -eps0 in er0.
  assert (eqb_all : normal_form_eqb Σ
    (nfCase ci (ci_npar ci) (ci_relevance ci) (psort p)
       (normal_instance (puinst p)) nparams nctx nret nbs nc
       (nfCons nl (nfCons nr nfNil)))
    (nfCase ci (ci_npar ci) (ci_relevance ci) (psort p0)
       (normal_instance (puinst p0)) nparams0 nctx0 nret0 nbs0 nc0
       (nfCons nl0 (nfCons nr0 nfNil))) = true).
  { cbn [normal_form_eqb list_el_gen]. rw er er0 eu !eqb_refl
      (normal_form_eqb_refl _ (normal_instance (puinst p0))) hpar hctx hretq hbrs hscr.
    rw hlq hrq. reflexivity. }
  split; [exact eqb_all|].
  exact (neutral_eqb_chain em tt tu dfull dfull0 eqb_all).
Qed.

Lemma neutral_case_empty_erasure {Γ ci p c mdecl idecl ps nparams nctx nret nc nI} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  idecl.(ind_ctors) = [] -> idecl.(ind_relevance) = Irrelevant ->
  normal_case_constraints Σ ci p ps mdecl idecl ->
  normal_derivation Σ (nj_args Γ (p.(pparams) ++ p.(pindices))
    (List.rev (ind_telescope mdecl idecl p.(puinst))) nparams) ->
  erasure_property (nj_args Γ (p.(pparams) ++ p.(pindices))
    (List.rev (ind_telescope mdecl idecl p.(puinst))) nparams) ->
  normal_derivation Σ (nj_context Γ
    (case_predicate_context ci.(ci_ind) mdecl idecl p) nctx) ->
  erasure_property (nj_context Γ
    (case_predicate_context ci.(ci_ind) mdecl idecl p) nctx) ->
  normal_derivation Σ (nj_type
    (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) nret ps) ->
  erasure_property (nj_type
    (Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn) nret ps) ->
  normal_derivation Σ (nj_normal Γ c nc
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sSProp) ->
  erasure_property (nj_normal Γ c nc
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sSProp) ->
  normal_derivation Σ (nj_neutral Γ (tCase ci p c [])
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) nparams nctx nret nfNil nc nfNil)
    (case_result_type ci mdecl idecl p p.(pindices) c) ps) ->
  erasure_property (nj_neutral Γ (tCase ci p c [])
    (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
      (normal_instance p.(puinst)) nparams nctx nret nfNil nc nfNil)
    (case_result_type ci mdecl idecl p p.(pindices) c) ps).
Proof.
  intros hd hctors hirr ncc dpar ihpar dctx ihctx dret ihret dc ihc dfull.
  split; [exact (case_empty_whne_erasure hd hirr hctors)|].
  apply neutral_of_base. intros Γ' u0 m B0 s' T U em e tt tu d' nrr.
  pose proof d' as dfull0.
  depelim d'; try solve [cbn in e; discriminate e | destruct nrr].
  1: { exfalso. rw !erase_case in e. injection e as eci _ _ _. subst ci0.
    exact (PCUICDeepNormalDeterminism.relevance_absurd wfΣ d hd e0 hirr). }
  1: { exfalso. rw !erase_case in e. injection e as eci _ _ _. subst ci0.
    pose proof hd as hgd. pose proof (ic_declared d) as hgd'.
    unshelve eapply declared_inductive_to_gen in hgd; tea.
    unshelve eapply declared_inductive_to_gen in hgd'; tea.
    destruct (declared_inductive_inj hgd' hgd) as [_ eid].
    pose proof (ic_one_constructor d) as h1. congruence. }
  2: { exfalso. rw !erase_case in e. fix_app_clash e. }
  rename d into hd0, n into ncc0. clear nrr.
  rw !erase_case in e.
  assert (ci0 = ci) as -> by congruence.
  assert (ep : erase_predicate p = erase_predicate p0) by congruence.
  assert (ec : ea c = ea c0) by congruence.
  assert (mdecl0 = mdecl × idecl0 = idecl) as [-> ->].
  { pose proof hd as hgd. pose proof hd0 as hgd'.
    unshelve eapply declared_inductive_to_gen in hgd; tea.
    unshelve eapply declared_inductive_to_gen in hgd'; tea.
    destruct (declared_inductive_inj hgd' hgd) as [-> ->]. now split. }
  destruct (erase_predicate_parts p p0 ep) as [eu [epars [eidx [ectx eret]]]].
  destruct (ComputationalCertification.certification_case_parts wfΣ hd ncc tt)
    as [hret [hc [hside _]]].
  destruct (ComputationalCertification.certification_case_parts wfΣ hd ncc0 tu)
    as [hret0 [hc0 [hside0 _]]].
  pose proof (ncc_sort _ _ _ _ _ _ ncc) as eps. pose proof (ncc_sort _ _ _ _ _ _ ncc0) as eps0.
  destruct hside as [eqnp wfpred cu wfpctx convpctx _ _ indinst _ _ eind esrt].
  destruct hside0 as [eqnp0 wfpred0 cu0 wfpctx0 convpctx0 _ _ indinst0 _ _ eind0 esrt0].
  pose proof (wfΓ := typing_wf_local hc).
  pose proof (wfΓ' := typing_wf_local hc0).
  destruct (conv_boundary_ind_telescope wfΓ hd cu) as [hwtel wfS].
  destruct (conv_boundary_ind_telescope wfΓ' hd cu0) as [hwtel' wfS0].
  assert (etel : tel_rel Γ Γ' (List.rev (ind_telescope mdecl idecl p.(puinst)))
                   (List.rev (ind_telescope mdecl idecl p0.(puinst)))).
  { rw -eu. pose proof (tel_rel_conv_subslet em.1
      (List.rev (ind_telescope mdecl idecl p.(puinst))) [] [] []) as h.
    rw !subst_telescope_empty in h. apply h; [|constructor].
    rw List.rev_involutive. exact hwtel. }
  assert (eargs : map ea (p.(pparams) ++ p.(pindices)) = map ea (p0.(pparams) ++ p0.(pindices)))
    by now rw !map_app epars eidx.
  pose proof (ComputationalCertification.certification_args_typing_of_ctx_inst wfΣ hwtel indinst) as cti.
  pose proof (ComputationalCertification.certification_args_typing_of_ctx_inst wfΣ hwtel' indinst0) as cti'.
  pose proof (hpar := ihpar Γ' _ _ nparams0 em (args_agree_of_erase eargs) cti cti' etel d'1).
  destruct (ihctx Γ' _ nctx0 em
    (erase_case_predicate_context_congr ci mdecl idecl p p0 ep)
    (case_predicate_context_sorts ci mdecl idecl p p0 ep)
    (typing_wf_local hret) (typing_wf_local hret0) d'2) as [hctx emc'].
  pose proof (hretq := ihret _ (preturn p0) nret0 s' ps s' emc' eret hret hret0 (inl d'3)).
  destruct (annotated_typing_boundary hc) as [sI hI].
  destruct (annotated_typing_boundary hc0) as [sI0 hI0].
  pose proof (ComputationalCertification.certification_irrelevant_ind_sort wfΣ hd hirr hI) as hIs.
  pose proof (ComputationalCertification.certification_irrelevant_ind_sort wfΣ hd hirr hI0) as hIs0.
  set (A := tInd ci (puinst p) (pparams p ++ pindices p)) in *.
  set (A0 := tInd ci (puinst p0) (pparams p0 ++ pindices p0)) in *.
  assert (chI : Chain Σ Γ A A0).
  { destruct (ind_var ci mdecl idecl) as [vI|] eqn:hvI.
    - pose proof (dn_type_red Σ Γ A A _ _ (dn_red_type Σ Γ A A _ (dn_red_refl Σ Γ A)
        (dn_whnf_ind Σ Γ ci _ _))
        (dn_type_indV Σ Γ ci _ _ _ _ _ _ nparams hd hvI cu wfS (normal_sort_eqb_refl _ _) dpar)) as dA.
      pose proof (dn_type_red Σ Γ' A0 A0 _ _ (dn_red_type Σ Γ' A0 A0 _ (dn_red_refl Σ Γ' A0)
        (dn_whnf_ind Σ Γ' ci _ _))
        (dn_type_indV Σ Γ' ci _ _ _ _ _ _ nparams0 hd hvI cu0 wfS0 (normal_sort_eqb_refl _ _) d'1)) as dA0.
      refine (computational_type_el_chain em.1 hIs hIs0 dA dA0 _).
      rw -eu. eapply el_gen_indV_intro; [cbn [nf_strip_up]; reflexivity| |].
      + apply normal_form_eqb_refl.
      + exact (el_args_eqb _ _ _ _ _ hpar).
    - pose proof (dn_type_red Σ Γ A A _ _ (dn_red_type Σ Γ A A _ (dn_red_refl Σ Γ A)
        (dn_whnf_ind Σ Γ ci _ _))
        (dn_type_ind Σ Γ ci _ _ _ _ _ nparams hd hvI cu wfS (normal_sort_eqb_refl _ _) dpar)) as dA.
      pose proof (dn_type_red Σ Γ' A0 A0 _ _ (dn_red_type Σ Γ' A0 A0 _ (dn_red_refl Σ Γ' A0)
        (dn_whnf_ind Σ Γ' ci _ _))
        (dn_type_ind Σ Γ' ci _ _ _ _ _ nparams0 hd hvI cu0 wfS0 (normal_sort_eqb_refl _ _) d'1)) as dA0.
      refine (computational_type_el_chain em.1 hIs hIs0 dA dA0 _).
      rw -eu. apply normal_form_eqb_el; [|apply normal_sort_eqb_refl].
      cbn [normal_form_eqb]. rw !eqb_refl (normal_form_eqb_refl _ (normal_instance (puinst p))) hpar.
      reflexivity. }
  pose proof (hscr := ihc Γ' c0 nc0 A0 nI0 sSProp em ec hIs hIs0 hc hc0 chI (inl d'4)).
  pose proof (ncc_relevance _ _ _ _ _ _ ncc) as er.
  pose proof (ncc_relevance _ _ _ _ _ _ ncc0) as er0.
  rw -eps -eps0 in hretq. rw -eps in er. rw -eps0 in er0.
  assert (eqb_all : normal_form_eqb Σ
    (nfCase ci (ci_npar ci) (ci_relevance ci) (psort p)
       (normal_instance (puinst p)) nparams nctx nret nfNil nc nfNil)
    (nfCase ci (ci_npar ci) (ci_relevance ci) (psort p0)
       (normal_instance (puinst p0)) nparams0 nctx0 nret0 nfNil nc0 nfNil) = true).
  { cbn [normal_form_eqb list_el_gen branches_el_gen]. rw er er0 eu !eqb_refl
      (normal_form_eqb_refl _ (normal_instance (puinst p0))) hpar hctx hretq hscr.
    reflexivity. }
  split; [exact eqb_all|].
  exact (neutral_eqb_chain em tt tu dfull dfull0 eqb_all).
Qed.

Lemma fix_typing_parts {Γ mfix idx U} :
  Σ ;;; Γ |- tFix mfix idx : U ->
  wf_local Σ Γ × fix_guard Σ Γ mfix ×
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ×
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ×
  wf_fixpoint Σ mfix × All (on_obligation (typing Σ) Γ) (guard_obligations Σ mfix).
Proof using.
  intro h. clear hHeads headInjectivity hInj hNorm wfΣ. remember (tFix mfix idx) as t eqn:et.
  induction h; try discriminate et; try solve [match goal with ih : _ = _ -> _ |- _ => exact (ih et) end].
  injection et as <- <-. repeat split; assumption.
Qed.

Lemma neutral_fix_erasure {Γ mfix idx decl args A nds nargs s nA} :
  nth_error mfix idx = Some decl ->
  erasure_property (nj_whne Γ (mkApps (tFix mfix idx) args)) ->
  normal_derivation Σ (nj_mfix Γ (fix_context mfix) mfix nds) ->
  erasure_property (nj_mfix Γ (fix_context mfix) mfix nds) ->
  normal_derivation Σ (nj_spine Γ (tFix mfix idx) decl.(dtype) args nargs A) ->
  erasure_property (nj_spine Γ (tFix mfix idx) decl.(dtype) args nargs A) ->
  normal_derivation Σ (nj_type Γ A nA s) ->
  normal_derivation Σ (nj_neutral Γ (mkApps (tFix mfix idx) args) (nfFix idx nds nargs) A s) ->
  erasure_property (nj_neutral Γ (mkApps (tFix mfix idx) args) (nfFix idx nds nargs) A s).
Proof.
  intros hn ihw dm ihm dsp ihs dA dfull.
  split; [exact ihw|].
  apply neutral_of_base. intros Γ' u0 m B0 s' T U em e tt tu d' nr.
  pose proof d' as dfull0.
  depelim d'; try solve [destruct nr | cbn in e; discriminate e | exfalso; fix_app_clash e
    | exfalso; refine (app_fix_clash tu _ (neutral_spine_up_free ltac:(eassumption)) (eq_sym e)); assumption].
  rename d'2 into dm0, d'3 into dsp0.
  rw !erase_mkApps in e.
  apply mkApps_eq_inj in e; [|reflexivity|reflexivity].
  destruct e as [eh eargs]. cbn in eh. injection eh as edefs <-.
  destruct (annotated_mkApps_head tt) as [V hV].
  destruct (annotated_mkApps_head tu) as [V' hV'].
  destruct (fix_typing_parts hV) as [wΓ [gd [tys [bds [wx ob]]]]].
  destruct (fix_typing_parts hV') as [wΓ' [gd' [tys' [bds' [wx' ob']]]]].
  destruct (ihm Γ' (fix_context mfix0) mfix0 nds0 em edefs
    (ltac:(eapply on_def_type_typing; exact tys)) (ltac:(eapply on_def_type_typing; exact tys')) dm0) as [chs ihm'].
  pose proof (wfx := wf_local_fix_context wΓ bds).
  pose proof (wfx' := wf_local_fix_context wΓ' bds').
  pose proof (emx := fix_context_erasure_move em wfx wfx' chs).
  assert (hl : #|fix_context mfix| = #|fix_context mfix0|).
  { rw !fix_context_length. exact (All2_length chs). }
  pose proof (ihm' emx hl wfx (def_body_typing bds) (def_body_typing bds')) as en.
  pose proof (All2_nth_error _ _ _ chs hn e0) as chD. cbn in chD.
  pose proof (type_Fix _ _ _ _ _ wΓ gd hn tys bds wx ob) as th.
  pose proof (type_Fix _ _ _ _ _ wΓ' gd' e0 tys' bds' wx' ob') as th'.
  assert (eh : ea (tFix mfix idx) = ea (tFix mfix0 idx)) by (cbn; rw edefs; reflexivity).
  destruct (ihs Γ' _ _ _ _ _ _ _ em eh eargs tt th tu th' chD dsp0) as [es ch].
  split; [|exact ch].
  cbn [normal_form_eqb]. rw eqb_refl en es. reflexivity.
Qed.

Lemma spine_nil_erasure {Γ h T} : erasure_property (nj_spine Γ h T [] nfNil T).
Proof.
  intros Γ' h' T2 args' m T2' U U' em eh eargs tt th tu th' ch d'.
  destruct args' as [|a' args']; [|discriminate eargs].
  depelim d'. split; [reflexivity|exact ch].
Qed.

Lemma spine_cons_erasure {Γ h a args nA nB narg nargs T' T nT sT na' sA' sB' A' B'} :
  relevance_of_sort sT =
    relevance_of_sort (Sort.sort_of_product a.(aa_sdom) a.(aa_scod)) ->
  normal_derivation Σ (nj_type Γ T nT sT) ->
  isSortRel a.(aa_sdom) a.(aa_name).(binder_relevance) ->
  normal_derivation Σ (nj_type Γ a.(aa_dom) nA a.(aa_sdom)) ->
  normal_derivation Σ (nj_type (Γ ,, vass a.(aa_name) a.(aa_sdom) a.(aa_dom))
    a.(aa_cod) nB a.(aa_scod)) ->
  normal_type_el_eqb Σ sT nT (Sort.sort_of_product a.(aa_sdom) a.(aa_scod))
    (nfProd a.(aa_name).(binder_relevance) a.(aa_sdom) a.(aa_scod) nA nB) = true ->
  normal_derivation Σ (nj_normal Γ a.(aa_arg) narg a.(aa_dom) nA a.(aa_sdom)) ->
  erasure_property (nj_normal Γ a.(aa_arg) narg a.(aa_dom) nA a.(aa_sdom)) ->
  normal_derivation Σ (nj_red_type Γ T (tProd na' sA' sB' A' B') sT) ->
  normal_derivation Σ (nj_spine Γ
    (tApp a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) h a.(aa_arg))
    (B'{0 := a.(aa_arg)}) args nargs T') ->
  erasure_property (nj_spine Γ
    (tApp a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) h a.(aa_arg))
    (B'{0 := a.(aa_arg)}) args nargs T') ->
  erasure_property (nj_spine Γ h T (a :: args)
    (nfCons (nfArg a.(aa_name).(binder_relevance)
      a.(aa_sdom) a.(aa_scod) nA nB narg) nargs) T').
Proof.
  intros relS dT isr dA dB elT da iha dred dsp ihs.
  intros Γ' h' T2 args0 m T2' U U' em eh eargs tt th tu th' ch d'.
  destruct args0 as [|a' args']; [discriminate eargs|].
  cbn in eargs. injection eargs as earg eargs.
  pose proof (mvs := normal_ctx_move_sym (typing_wf_local th) em.1).
  depelim d'.
  rename e1 into elT0, d'1 into dT0, d'2 into dA0, d'4 into da0, d'5 into dred0, d'8 into dsp0.
  cbn [mkApps] in tt, tu.
  destruct (annotated_mkApps_head tt) as [V happ].
  destruct (annotated_app_inversion happ) as [hj [hB [hf ha]]].
  destruct (annotated_mkApps_head tu) as [V0 happ0].
  destruct (annotated_app_inversion happ0) as [hj0 [hB0 [hf0 ha0]]].
  destruct (annotated_typing_boundary th) as [s0 hT].
  destruct (annotated_typing_boundary th') as [s1 hT0].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads dT _ hT) as [hTs _].
  pose proof (ComputationalCertification.computational_derivation_certification
    wfΣ hNorm hInj hHeads dT0 _ hT0) as [hTs0 _].
  pose proof (ComputationalCertification.computation_type_red_sound
    wfΣ hNorm hInj hHeads dred hTs) as [hP' hcP].
  pose proof (ComputationalCertification.computation_type_red_sound
    wfΣ hNorm hInj hHeads dred0 hTs0) as [hP'0 hcP0].
  pose proof (hfP := type_Conv Σ Γ _ _ _ _ th hP' hcP).
  pose proof (hfP0 := type_Conv Σ Γ' _ _ _ _ th' hP'0 hcP0).
  pose proof (hProd := type_Prod _ _ _ _ _ _ _ hj hB).
  pose proof (hProd0 := type_Prod _ _ _ _ _ _ _ hj0 hB0).
  destruct (chain_product_collapse wfΣ hNorm hInj hProd
    (typing_unique wfΣ Γ h _ _ hf hfP)) as [cA cB].
  destruct (chain_product_collapse wfΣ hNorm hInj hProd0
    (typing_unique wfΣ Γ' h' _ _ hf0 hfP0)) as [cA0 cB0].
  pose proof (hc := type_App _ _ _ _ _ _ _ _ _ hj hB hf ha).
  pose proof (hc' := type_chain_with_sortings (cB _ ha)
    (chain_target_sortings_of wfΣ _) _ hc).
  pose proof (hc0 := type_App _ _ _ _ _ _ _ _ _ hj0 hB0 hf0 ha0).
  pose proof (hc0' := type_chain_with_sortings (cB0 _ ha0)
    (chain_target_sortings_of wfΣ _) _ hc0).
  (* the stored products agree *)
  pose proof (elTT := chain_computational_type_el em.1 hTs hTs0 dT dT0 ch).
  pose proof (normal_type_el_eqb_trans _ _ _ _ _ _ _
    (normal_type_el_eqb_sym _ _ _ _ _ elT)
    (normal_type_el_eqb_trans _ _ _ _ _ _ _ elTT elT0)) as elP.
  destruct (el_gen_prod_inv _ _ _ _ _ _ _ _ _ _ elP)
    as [sa1 [sb1 [a1 [b1 [es [r1 [r2 [elA elB]]]]]]]].
  cbn in es. injection es as er esa esb ena enb. subst sa1 sb1 a1 b1.
  pose proof (tA := unlift_TypUniv hj). pose proof (tA0 := unlift_TypUniv hj0).
  pose proof (chA := computational_type_el_chain em.1 tA tA0 dA dA0 elA).
  pose proof (ena := iha Γ' _ _ _ _ _ em earg tA tA0 ha ha0 chA (inl da0)).
  (* the continuation types are chained *)
  pose proof (chP := chain_cons (existT _ sT hcP) (chain_nil Σ Γ _)).
  pose proof (chP0 := chain_cons (existT _ sT0 hcP0) (chain_nil Σ Γ' _)).
  pose proof (chPP := chain_trans (chain_sym chP) (chain_trans ch (chain_move mvs chP0))).
  destruct (chain_product_collapse wfΣ hNorm hInj hP' chPP) as [cAA cBB].
  pose proof (haA' := type_chain_with_sortings cA (chain_target_sortings_of wfΣ cA) _ ha).
  pose proof (cAA0 := chain_trans cA cAA).
  pose proof (haA0' := type_chain_with_sortings cAA0 (chain_target_sortings_of wfΣ cAA0) _ ha).
  pose proof (ha0' := type_chain_with_sortings cA0 (chain_target_sortings_of wfΣ cA0) _ ha0).
  pose proof (ha0Γ := normal_ctx_move_typing wfΣ mvs ha0').
  destruct (prod_parts_typing (normal_ctx_move_typing wfΣ mvs hP'0)) as [_ tB0'Γ].
  pose proof (cva := computational_normal_conv em.1 ha ha0 dA da dA0 da0 ena).
  assert (chB : Chain Σ Γ (B' {0 := aa_arg a}) (B'0 {0 := aa_arg a'})).
  { refine (chain_trans (cBB _ haA') _).
    eapply chain_cons; [|apply chain_nil]. eexists.
    exact (conv_subst0 tB0'Γ haA0' ha0Γ (conversion_retype wfΣ cva haA0')). }
  assert (eh' : ea (tApp (aa_name a) (aa_sdom a) (aa_scod a) (aa_dom a) (aa_cod a) h (aa_arg a))
    = ea (tApp (aa_name a') (aa_sdom a') (aa_scod a') (aa_dom a') (aa_cod a') h' (aa_arg a'))).
  { cbn [erase_annotations]. rw eh earg. reflexivity. }
  destruct (ihs Γ' _ _ _ _ _ _ _ em eh' eargs tt hc' tu hc0' chB dsp0) as [es chT].
  split; [|exact chT].
  cbn [normal_form_eqb]. rw er eqb_refl r1 r2 elA elB ena es. reflexivity.
Qed.

Lemma nat_literal_keeps Γ ind value :
 erasure_property (nj_step Γ (tNat ind value) (nat_literal_view ind value)).
Proof.
 cbn [erasure_property]. step_prelude.
 pose proof (dn_nat_literal Σ Γ ind value) as hs.
 other_side hs ht em wu hu hr eu.
Qed.

Theorem erasure_normal_determinism j (h : normal_derivation Σ j) : erasure_property j.
Proof.
  induction h.
  all: try solve [apply nat_literal_keeps].
  all: try first [ solve [eapply args_nil_erasure; eassumption] | solve [eapply args_ass_erasure; eassumption] | solve [eapply args_def_erasure; eassumption] | solve [eapply context_nil_erasure; eassumption] | solve [eapply context_assum_erasure; eassumption] | solve [eapply context_def_erasure; eassumption] | solve [eapply prims_nil_erasure; eassumption] | solve [eapply prims_cons_erasure; eassumption] | solve [eapply branches_nil_erasure; eassumption] | solve [eapply branches_cons_erasure; eassumption] | solve [eapply mfix_nil_erasure; eassumption] | solve [eapply mfix_cons_erasure; eassumption] | solve [eapply whnf_ne_erasure; eassumption] | solve [eapply whnf_up_ne_erasure; eassumption] | solve [eapply whnf_value_erasure; eassumption] | solve [eapply whnf_cofix_app_erasure; eassumption] | solve [eapply red_refl_erasure; eassumption] | solve [eapply red_step_erasure; eassumption] | solve [eapply red_whnf_erasure; eassumption] | solve [eapply red_type_erasure; eassumption] | solve [eapply red_term_erasure; eassumption] | solve [eapply beta_keeps; eassumption] | solve [eapply zeta_keeps; eassumption] | solve [eapply rel_keeps; eassumption] | solve [eapply delta_keeps; eassumption] | solve [eapply up_refl_keeps; eassumption] | solve [eapply up_up_keeps; eassumption] | solve [eapply up_prod_keeps; eassumption] | solve [eapply step_up_keeps; eassumption] | solve [eapply step_app_keeps; eassumption] | solve [eapply upA_beta_keeps; eassumption] | solve [eapply step_upA_keeps; eassumption] | solve [eapply whnf_upA_erasure; eassumption] | solve [eapply cofix_proj_keeps; eassumption] | solve [eapply proj_keeps; eassumption] | solve [eapply step_proj_keeps; eassumption] | solve [eapply iota_keeps; eassumption] | solve [eapply step_case_keeps; eassumption] | solve [eapply fix_keeps; eassumption] | solve [eapply fix_arg_keeps; eassumption] | solve [eapply quot_lift_keeps; eassumption] | solve [eapply quot_lift_arg_keeps; eassumption] | solve [eapply quot_ind_keeps; eassumption] | solve [eapply iota_irrel_keeps; eassumption] | solve [eapply rel_whne_erasure; eassumption] | solve [eapply const_whne_erasure; eassumption] | solve [eapply app_whne_erasure; eassumption] | solve [eapply case_whne_erasure; eassumption] | solve [eapply case_irrel_whne_erasure; eassumption] | solve [eapply case_empty_whne_erasure; eassumption] | solve [eapply proj_whne_erasure; eassumption] | solve [eapply fix_undef_whne_erasure; eassumption] | solve [eapply fix_short_whne_erasure; eassumption] | solve [eapply fix_stuck_whne_erasure; eassumption] | solve [eapply fix_irrel_whne_erasure; eassumption] | solve [eapply quot_lift_stuck_whne_erasure; eassumption] | solve [eapply quot_lift_irrel_whne_erasure; eassumption] | solve [eapply quot_ind_whne_erasure; eassumption] | solve [eapply type_red_erasure; eassumption] | solve [eapply type_sort_erasure; eassumption] | solve [eapply type_up_erasure; eassumption] | solve [eapply type_neutral_erasure; eassumption] | solve [eapply type_ind_erasure; eassumption] | solve [eapply type_indV_erasure; eassumption] | solve [eapply normal_indV_erasure; eassumption] | solve [eapply normal_constructV_erasure; eassumption] | solve [eapply type_prod_erasure; eassumption] | solve [eapply normal_sort_erasure; eassumption] | solve [eapply normal_ind_erasure; eassumption] | solve [eapply normal_prod_erasure; eassumption] | solve [eapply normal_up_erasure; eassumption] | solve [eapply normal_fun_erasure; eassumption] | solve [eapply normal_construct_erasure; eassumption] | solve [eapply normal_record_erasure; eassumption] | solve [eapply normal_prim_int_erasure; eassumption] | solve [eapply normal_prim_float_erasure; eassumption] | solve [eapply normal_prim_string_erasure; eassumption] | solve [eapply normal_prim_array_erasure; eassumption] | solve [eapply normal_cofix_erasure; eassumption] | solve [eapply normal_neutral_erasure; eassumption] | solve [eapply normal_at_up_erasure; eassumption] | solve [eapply normal_red_erasure; eassumption] | solve [eapply normal_proof_erasure; eassumption] | solve [eapply neutral_rel_erasure; eassumption] | solve [eapply neutral_const_erasure; eassumption] | solve [eapply neutral_red_erasure; eassumption] | solve [eapply neutral_lower_erasure; eassumption] | solve [eapply neutral_app_erasure; eassumption] | solve [eapply neutral_proj_erasure; eassumption] | solve [eapply neutral_case_erasure; eassumption] | solve [eapply neutral_case_irrel_erasure; eassumption] | solve [eapply neutral_case_empty_erasure; eassumption] | solve [eapply neutral_fix_erasure; eassumption] | solve [eapply spine_nil_erasure; eassumption] | solve [eapply spine_cons_erasure; eassumption] ].
  all: try solve [apply whnf_value_erasure; reflexivity].
  all: try solve [eapply neutral_proj_erasure with (u' := u') (args := args)
    (nfield' := nfield') (src := src) (sr := sr);try eassumption;
    eapply dn_neutral_proj;eassumption].
  all: first [ solve [eapply neutral_case_empty_erasure; try eassumption; econstructor; eassumption]
    | solve [first [eapply neutral_proj_erasure | eapply neutral_case_erasure
    | eapply neutral_case_irrel_erasure | eapply neutral_fix_erasure];
      try eassumption; econstructor; eassumption]].
Qed.

End ErasureNormalDeterminism.
End AbstractPositivity.
