From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICLiftSubst
  PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAnnotatedSpine
  PCUICAnnotatedTypingBoundary PCUICTelescopeWf PCUICSubstitution.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICDeepNormalDeterminism PCUICNormalSyntax PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICChainCollapse PCUICQuotReductRetyping
  PCUICNormalComparisonInduction PCUICErasureSimulation PCUICErasureDeterminism PCUICFixArgumentRelevance
  PCUICNormalForms PCUICNormalComplete PCUICComputationalNormalSound PCUICComputationalNormalComparison
  PCUICComputationalNormalCertification PCUICErasureMismatch.
From MetaRocq.PCUIC Require Import PCUICIrrelevantFields PCUICWeakeningEnvTyp PCUICAnnotatedProjection.
From MetaRocq.PCUIC Require Import PCUICPositivityReduction PCUICCtxInst PCUICContextSubst.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr.
From Stdlib Require Import ssreflect ssrbool.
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

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Section ErasureNormalDeterminism.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : Property1 Σ)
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
  pose proof (normal_derivation_comparison_sound wfΣ _ cA) as [_ up].
  pose proof (normal_ctx_move_sym (typing_wf_local tA) mv) as mv'.
  refine (deep_type_el_upper_chain wfΣ n up Γ Γ' A B m s s' _ cA cB e).
  exists Γ'. exact (mv', (normal_ctx_data_eq_refl, typing_wf_local tB)).
Qed.

(** The two contexts: the second is a move of the first and both erase to
    the same context. *)
Definition erasure_move (Γ Γ' : context) : Type :=
  normal_ctx_move Σ Γ' Γ × (erase_context Γ = erase_context Γ').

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
(** Every typed term of erasure [e] in [Γ'] steps only by steps erasure
    does not see. *)
Definition stuck_at (Γ' : context) (e : term) : Type :=
  forall u U u', e = ea u -> Σ ;;; Γ' |- u : U -> whred1 Σ Γ' u u' -> ea u' = ea u.

(** Two telescopes related entry by entry: assumption types by a Chain, and
    the rest after substituting any two convertible instances (definitions
    substitute their bodies).  The second telescope lives in the moved
    context [Γ'], so its instances are typed there. *)
Inductive tel_rel (Γ Γ' : context) : context -> context -> Type :=
| tel_rel_nil : tel_rel Γ Γ' [] []
| tel_rel_ass na s A Δ na' s' A' Δ' :
    Chain Σ Γ A A' ->
    (forall a a', Σ ;;; Γ |- a : A -> Σ ;;; Γ' |- a' : A' ->
      cumulSpec0 typing Σ Γ Conv a a' A ->
      tel_rel Γ Γ' (subst_telescope [a] 0 Δ) (subst_telescope [a'] 0 Δ')) ->
    tel_rel Γ Γ' (vass na s A :: Δ) (vass na' s' A' :: Δ')
| tel_rel_def na s b A Δ na' s' b' A' Δ' :
    tel_rel Γ Γ' (subst_telescope [b] 0 Δ) (subst_telescope [b'] 0 Δ') ->
    tel_rel Γ Γ' (vdef na s b A :: Δ) (vdef na' s' b' A' :: Δ').
Derive Signature for tel_rel.

Definition erasure_property (j : normalization_judgment) : Type :=
  match j with
  | nj_whne Γ t => forall Γ' T,
      erasure_move Γ Γ' -> Σ ;;; Γ |- t : T -> is_relevant typing Σ Γ T ->
      stuck_at Γ' (ea t)
  | nj_type Γ A n s | nj_type_whnf Γ A n s => forall Γ' B m s' s0 s0',
      erasure_move Γ Γ' -> ea A = ea B ->
      Σ ;;; Γ |- A : tSort s0 -> Σ ;;; Γ' |- B : tSort s0' ->
      (normal_derivation Σ (nj_type Γ' B m s') +
       normal_derivation Σ (nj_type_whnf Γ' B m s')) ->
      normal_type_el_eqb Σ s n s' m = true
  | nj_normal Γ t n A nA s | nj_normal_whnf Γ t n A nA s =>
      forall Γ' u m B mB s',
      erasure_move Γ Γ' -> ea t = ea u ->
      Σ ;;; Γ |- t : A -> Σ ;;; Γ' |- u : B -> Chain Σ Γ A B ->
      (normal_derivation Σ (nj_normal Γ' u m B mB s') +
       normal_derivation Σ (nj_normal_whnf Γ' u m B mB s')) ->
      normal_form_eqb Σ n m = true
  | nj_neutral Γ t n A s => forall Γ' u m B s' T U,
      erasure_move Γ Γ' -> ea t = ea u ->
      Σ ;;; Γ |- t : T -> Σ ;;; Γ' |- u : U ->
      normal_derivation Σ (nj_neutral Γ' u m B s') ->
      (normal_form_eqb Σ n m = true) × Chain Σ Γ A B
  | nj_spine Γ h T args n T' => forall Γ' h' T2 args' m T2' U U',
      erasure_move Γ Γ' -> ea h = ea h' ->
      map erase_annot args = map erase_annot args' ->
      Σ ;;; Γ |- mkApps h args : U -> Σ ;;; Γ |- h : T ->
      Σ ;;; Γ' |- mkApps h' args' : U' -> Σ ;;; Γ' |- h' : T2 ->
      Chain Σ Γ T T2 ->
      normal_derivation Σ (nj_spine Γ' h' T2 args' m T2') ->
      (normal_form_eqb Σ n m = true) × Chain Σ Γ T' T2'
  | nj_args Γ args Δ n => forall Γ' args' Δ' m,
      erasure_move Γ Γ' -> map ea args = map ea args' ->
      ctx_inst (typing Σ) Γ args Δ -> ctx_inst (typing Σ) Γ' args' Δ' ->
      tel_rel Γ Γ' Δ Δ' ->
      normal_derivation Σ (nj_args Γ' args' Δ' m) ->
      normal_form_eqb Σ n m = true
  | _ => unit
  end.

(** The code under a lift is typed at the lift's source sort. *)
Lemma up_code_typing {Γ s s' A T} :
  Σ ;;; Γ |- tUp s s' A : T -> Σ ;;; Γ |- A : tSort s.
Proof. clear -Σ. intro h. depind h; eauto. Qed.

Definition not_up (t : term) : Prop :=
  match t with tUp _ _ _ => False | _ => True end.

Lemma type_whnf_peel_base {Γ' B m s' s0'} :
  not_up B ->
  Σ ;;; Γ' |- B : tSort s0' ->
  normal_derivation Σ (nj_type_whnf Γ' B m s') ->
  ∑ B0 m0 s0, (ea B0 = ea B) × (Σ ;;; Γ' |- B0 : tSort s0) ×
    normal_derivation Σ (nj_type_whnf Γ' B0 m0 s0) ×
    not_up B0 ×
    (forall eqf phi sx x, el_gen eqf phi sx x s' m = el_gen eqf phi sx x s0 m0).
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
    (forall eqf phi sx x, el_gen eqf phi sx x s' m = el_gen eqf phi sx x s0 m0).
Proof.
  induction B in m, s', s0' |- *; intros tB dB.
  all: try solve [refine (type_whnf_peel_base _ tB dB); exact I].
  depelim dB.
  { exfalso. exact (PCUICDeepNormalDeterminism.whne_not_up _ _ _ _ dB2). }
  pose proof (up_code_typing tB) as tA.
  destruct (IHB _ _ _ tA dB) as [B0 [m0 [s0 [eB [t0 [d0 [nu el]]]]]]].
  exists B0, m0, s0. split; [exact eB|]. split; [exact t0|]. split; [exact d0|].
  split; [exact nu|]. intros eqf phi sx x. rw el_gen_up_r. exact (el eqf phi sx x).
Qed.

(** * Lifts in function position and the peeling of steps under lifts *)

Lemma up_typing_sort {Γ s s' X T} :
  Σ ;;; Γ |- tUp s s' X : T -> Σ ;;; Γ |- tUp s s' X : tSort s'.
Proof. clear -Σ. intro h. depind h; try solve [eauto]. eapply type_Up; eassumption. Qed.

(** A lift is typed at a sort, never at a product, so it is never applied. *)
Lemma app_head_not_up {Γ na sA sB A B f a U} :
  Σ ;;; Γ |- tApp na sA sB A B f a : U -> not_up f.
Proof.
  intro h. pose proof (annotated_app_head h) as hf.
  destruct f; cbn; try exact I.
  pose proof (up_typing_sort hf) as hs.
  pose proof (typing_unique wfΣ _ _ _ _ hs hf) as ch.
  pose proof (type_Sort _ _ _ (typing_wf_local hs) (typing_wf_sort wfΣ hs)) as hS.
  pose proof (chain_lagree wfΣ hNorm hInj hS (TypingCertificates.dn_whnf_sort _ _ _)
    (TypingCertificates.dn_whnf_prod _ _ _ _ _ _ _) ch) as la.
  depelim la. cbn in *. discriminate.
Qed.

Lemma typed_spine_up_free {Γ u U} : Σ ;;; Γ |- u : U -> not_up u -> spine_up_free u.
Proof.
  induction u in U |- *; intros h nu; cbn; try reflexivity; try contradiction.
  match goal with |- is_true (spine_up_free ?f) =>
    match goal with ih : forall _, typing _ _ f _ -> _ |- _ =>
      exact (ih _ (annotated_app_head h) (app_head_not_up h)) end end.
Qed.

(** The steps of a lift keep the erasure, except the step of its code; so a
    statement about the steps of typed terms that are not lifts extends to all
    typed terms. *)
Lemma stuck_peel {Γ' e}
  (P : forall u U u', e = ea u -> Σ ;;; Γ' |- u : U -> not_up u ->
    whred1 Σ Γ' u u' -> ea u' = ea u) :
  forall u U u', e = ea u -> Σ ;;; Γ' |- u : U ->
    whred1 Σ Γ' u u' -> ea u' = ea u.
Proof.
  intro u. induction u; intros U u' eu h hs;
    try exact (P _ _ _ eu h I hs).
  depelim hs; cbn [ea]; try reflexivity.
  all: try solve [cbn; reflexivity].
  all: try head_absurd.
  all: match goal with ih : forall _ _, _ -> _ -> _ -> ea _ = ea _ |- _ =>
    exact (ih _ _ eu (up_code_typing h) ltac:(eassumption)) end.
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
  whred1 Σ Γ (tApp na sA sB A B f a) v ->
  (value_former f = true) + (isFixApp f = true) + (quot_eliminator_headb Σ f = true) +
  ∑ f', whred1 Σ Γ f f' × (v = tApp na sA sB A B f' a).
Proof.
  intro hs. depelim hs.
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
  intros hb [_ ec]. refine (stuck_peel _). intros u U u' eu h nu hs.
  destruct u; cbn in eu, nu; try discriminate; try contradiction. noconf eu.
  depelim hs; try head_absurd.
  match goal with e : option_map decl_body (nth_error Γ' _) = _ |- _ =>
    pose proof (erase_context_body Γ i) as e1; pose proof (erase_context_body Γ' i) as e2;
    rw ec in e1; rw e1 hb e in e2; discriminate e2 end.
Qed.

Lemma whne_const_stuck {Γ' c u decl} :
  declared_constant Σ c decl -> decl.(cst_body) = None ->
  stuck_at Γ' (ea (tConst c u)).
Proof.
  intros d hb. refine (stuck_peel _). intros v U v' ev h nv hs.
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
  intros wf hfix hq ih ht hr. refine (stuck_peel _). intros v U v' ev h nv hs.
  destruct v; cbn in ev, nv; try discriminate; try contradiction. noconf ev.
  rename v3 into g. assert (ef : ea f = ea g) by congruence.
  pose proof (whne_spine_up_free _ _ wf) as sf.
  pose proof (typed_spine_up_free (annotated_app_head h) (app_head_not_up h)) as sg.
  destruct (app_step_cases hs) as [[[hv|hv]|hv]|[g' [hs' ->]]].
  - exfalso. rw -(erase_value_former _ sg) -ef (erase_value_former _ sf) in hv.
    rw (PCUICDeepNormalDeterminism.whne_not_value_former _ _ wf) in hv. discriminate hv.
  - exfalso. rw -(erase_isFixApp _ sg) -ef (erase_isFixApp _ sf) hfix in hv. discriminate hv.
  - exfalso. rw -(erase_quot_eliminator_headb _ _ sg) -ef (erase_quot_eliminator_headb _ _ sf) hq in hv.
    discriminate hv.
  - cbn [ea]. f_equal.
    exact (ih _ (annotated_app_head ht) (app_function_relevant ht hr) _ _ _ ef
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
  intros d hrel wc ih ht. refine (stuck_peel _). intros v U v' ev h nv hs.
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
    refine (ih _ hc (PCUICComputationalNormalSound.ComputationalSoundness.annotated_ind_is_relevant wfΣ hdi hrel hI) _ _ _ _
      hv ltac:(eassumption)).
    first [assumption | symmetry; assumption | congruence].
Qed.

(** A case analysis on an empty irrelevant inductive never steps. *)
Lemma whne_case_empty_stuck {Γ' ci p c brs mdecl idecl} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl -> idecl.(ind_relevance) = Irrelevant ->
  idecl.(ind_ctors) = [] ->
  stuck_at Γ' (ea (tCase ci p c brs)).
Proof.
  intros d hirr hc. refine (stuck_peel _). intros v U v' ev h nv hs.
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
  intros wc ih ht hr. refine (stuck_peel _). intros v U v' ev h nv hs.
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
    refine (ih _ hc (projection_record_relevant ht hr) _ _ _ _ hv ltac:(eassumption)).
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
  intros hu. refine (stuck_peel _). intros v U v' ev h nv hs. exfalso.
  destruct (erase_fix_spine_inv v (erase_defs mfix) idx [] (typed_spine_up_free h nv) (eq_sym ev))
    as [mf [args' [[-> em] _]]].
  destruct (fix_step_cases hs) as [narg [fn [a [[[hu' _] _] _]]]].
  apply erase_unfold_fix in hu'. rw em (erase_unfold_fix_none _ _ hu) in hu'. discriminate hu'.
Qed.

Lemma whne_fix_short_stuck {Γ' mfix idx args narg fn} :
  unfold_fix mfix idx = Some (narg, fn) -> nth_error (map aa_arg args) narg = None ->
  stuck_at Γ' (ea (mkApps (tFix mfix idx) args)).
Proof.
  intros hu hn. refine (stuck_peel _). intros v U v' ev h nv hs. exfalso.
  rw erase_mkApps in ev.
  destruct (erase_fix_spine_inv v (erase_defs mfix) idx _ (typed_spine_up_free h nv) (eq_sym ev))
    as [mf [args' [[-> em] el]]].
  destruct (fix_step_cases hs) as [narg' [fn' [a [[[hu' hn'] _] _]]]].
  apply erase_unfold_fix in hu, hu'. rw em hu in hu'. noconf hu'.
  apply nth_error_None in hn. apply nth_error_Some_length in hn'.
  apply (f_equal (@List.length _)) in el. rw !length_map in el, hn. lia.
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
  intros hu hn wa ih ht. refine (stuck_peel _). intros v U v' ev h nv hs.
  rw erase_mkApps in ev.
  destruct (erase_fix_spine_inv v (erase_defs mfix) idx _ (typed_spine_up_free h nv) (eq_sym ev))
    as [mf [args' [[-> em] el]]].
  destruct (fix_step_cases hs) as [narg' [fn' [a' [[[hu' hn'] hr] hc]]]].
  pose proof hu as hu0. apply erase_unfold_fix in hu0, hu'. rw em hu0 in hu'. noconf hu'.
  rw nth_error_map in hn. destruct (nth_error args narg) as [a0|] eqn:ha0; noconf hn.
  assert (eaa : ea a'.(aa_arg) = ea a0.(aa_arg)).
  { apply (f_equal (fun l => nth_error l narg)) in el. rw !nth_error_map hn' ha0 in el.
    cbn in el. noconf el. assumption. }
  destruct hc as [hc|[a'' [ha hev]]].
  - exfalso. unfold is_constructor in hc. rw nth_error_map hn' in hc. cbn in hc.
    apply erase_isConstruct_app in hc. rw eaa (whne_isConstruct_erase _ _ wa) in hc.
    discriminate hc.
  - apply hev.
    destruct (spine_argument_typing ht ha0) as [hta hda].
    destruct (spine_argument_typing h hn') as [hta' _].
    refine (ih _ hta _ _ _ _ (eq_sym eaa) hta' ha).
    exists a0.(aa_sdom). split; [exact hda|constructor].
    exact (fix_spine_relevance ht h em hu ha0 hn' hr).
Qed.

Lemma whne_fix_irrel_stuck {Γ Γ' mfix idx args narg fn a T} :
  unfold_fix mfix idx = Some (narg, fn) -> nth_error args narg = Some a ->
  isSortRel a.(aa_sdom) Irrelevant ->
  Σ ;;; Γ |- mkApps (tFix mfix idx) args : T ->
  stuck_at Γ' (ea (mkApps (tFix mfix idx) args)).
Proof.
  intros hu hn hirr ht. refine (stuck_peel _). intros v U v' ev h nv hs. exfalso.
  rw erase_mkApps in ev.
  destruct (erase_fix_spine_inv v (erase_defs mfix) idx _ (typed_spine_up_free h nv) (eq_sym ev))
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
  intros d hk wn hmk ih ht. refine (stuck_peel _). intros v U v' ev h nv hs.
  rw erase_mkApps in ev.
  destruct (erase_const_spine_inv v lift u _ (typed_spine_up_free h nv) (eq_sym ev))
    as [args [-> el]].
  assert (hl : #|args| <= 6).
  { apply (f_equal (@List.length _)) in el. rw length_map in el. cbn in el. lia. }
  destruct (quot_lift_step_property_holds _ hs _ _ _ _ eq_refl d hk hl)
    as [m1 [m2 [m3 [m4 [m5 [m6 [-> hc]]]]]]].
  cbn in el. noconf el.
  assert (e6 : ea m6.(aa_arg) = ea n6.(aa_arg)) by assumption.
  destruct hc as [[mk [u' [decl' [k1 [k2 [k3 [[dm hm] heq]]]]]]]|[q' [hq hev]]].
  - exfalso.
    assert (ht' : quot_mk_spineb Σ (ea n6.(aa_arg)) = true).
    { rw -e6 heq erase_mkApps. exact (PCUICDeepNormalDeterminism.quot_mk_spineb_true wfΣ dm hm). }
    rw erase_quot_mk_spineb in ht'; [exact (whne_spine_up_free _ _ wn)|]. congruence.
  - apply hev.
    destruct (spine_argument_typing (n := 5) ht eq_refl) as [hta hda].
    destruct (spine_argument_typing (n := 5) h eq_refl) as [hta' _].
    refine (ih _ hta _ _ _ _ (eq_sym e6) hta' hq).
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
Lemma computational_normal_conv {Γ Γ' a a' A A' n m nA nA' s s'} :
  normal_ctx_move Σ Γ' Γ ->
  Σ ;;; Γ |- a : A -> Σ ;;; Γ' |- a' : A' ->
  normal_derivation Σ (nj_type Γ A nA s) -> normal_derivation Σ (nj_normal Γ a n A nA s) ->
  normal_derivation Σ (nj_type Γ' A' nA' s') -> normal_derivation Σ (nj_normal Γ' a' m A' nA' s') ->
  normal_form_eqb Σ n m = true ->
  cumulSpec0 typing Σ Γ Conv a a' A.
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
  pose proof (normal_derivation_comparison_sound wfΣ _ ca) as cmp. cbn in cmp.
  pose proof (normal_ctx_move_sym (typing_wf_local ha) mv) as mv'.
  refine (cmp Γ Γ' a a' A A' m nA nA' s s' A _ ca ca' e ha).
  exists Γ'. exact (mv', (normal_ctx_data_eq_refl, typing_wf_local ha')).
Qed.

Lemma args_nil_erasure {Γ} : erasure_property (nj_args Γ [] [] nfNil).
Proof.
  cbn. intros Γ' args' Δ' m _ ea' _ _ tr dm.
  depelim tr. destruct args'; [|discriminate]. depelim dm. reflexivity.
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
  depelim tr.
  destruct args' as [|a' args']; [discriminate|]. cbn in eargs. noconf eargs.
  depelim ci. depelim ci'. depelim dm.
  lazymatch goal with
  | ha : Σ ;;; Γ |- a : _, ha' : Σ ;;; Γ' |- a' : _,
    dB : normal_derivation Σ (nj_type Γ' ?A1 ?nB _),
    db : normal_derivation Σ (nj_normal Γ' _ ?nb _ _ _),
    dt : normal_derivation Σ (nj_args Γ' _ ?Dt ?mt) |- _ =>
    assert (eh : normal_form_eqb Σ na' nb = true)
      by exact (iha Γ' a' nb _ _ _ em ltac:(assumption) ha ha' ltac:(assumption) (inl db));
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

End ErasureNormalDeterminism.
End AbstractPositivity.
