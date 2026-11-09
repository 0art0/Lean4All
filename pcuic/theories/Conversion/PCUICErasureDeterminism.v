(* Distributed under the terms of the MIT license. *)
(** Route B, step 2 (TO_REVIEW note 38): weak head progress under erasure.

    [PCUICErasureSimulation] shows that two erasure-equal terms that both
    step reach erasure-equal reducts, up to lift steps.  This file treats the
    case where one side is weak head neutral: if the erasure of a weak head
    neutral term takes an erased step, the term exhibits a [head_mismatch],
    a position where the step reads erased data (a relevance annotation, the
    principal annotations of a [Quot.mk] spine, or the irrelevant iota
    guard).  Each such position is an irrelevant or proof position. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICTyping PCUICGlobalEnv PCUICAst PCUICAstUtils
  PCUICLiftSubst PCUICCases.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSyntax PCUICDeepNormal
  PCUICDeepNormalDeterminism PCUICErasureSimulation.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** * Spines without lifts in function position *)

Fixpoint spine_up_free (t : term) : bool :=
  match t with
  | tApp _ _ _ _ _ f _ => spine_up_free f
  | tUp _ _ _ => false
  | tUpA _ _ _ => false
  | _ => true
  end.

Lemma spine_up_free_mkApps f l : spine_up_free (mkApps f l) = spine_up_free f.
Proof.
  induction l in f |- *; [reflexivity|]. cbn. rw IHl. reflexivity.
Qed.

Lemma erase_not_app h : isApp h = false -> spine_up_free h -> isApp (ea h) = false.
Proof. destruct h; cbn; congruence. Qed.

Lemma erase_decompose_app t : spine_up_free t ->
  decompose_app (ea t) = (ea (decompose_app t).1, map erase_annot (decompose_app t).2).
Proof.
  intro hs.
  destruct (decompose_app t) as [h l] eqn:hd. cbn.
  pose proof (decompose_app_notApp _ _ _ hd) as hna.
  assert (ht : t = mkApps h l).
  { pose proof (mkApps_decompose_app_rec t []) as e.
    unfold decompose_app in hd. rw hd in e. exact e. }
  subst t. rw spine_up_free_mkApps in hs.
  rw erase_mkApps decompose_app_mkApps; [|reflexivity].
  rw erase_not_app //.
Qed.

Lemma erase_head t : spine_up_free t -> head (ea t) = ea (head t).
Proof. intro hs. unfold head. now rw erase_decompose_app. Qed.

Lemma spine_up_free_head t : spine_up_free t -> spine_up_free (head t) * (isApp (head t) = false).
Proof.
  unfold head. destruct (decompose_app t) as [h l] eqn:hd. cbn.
  pose proof (decompose_app_notApp _ _ _ hd) as hna.
  assert (ht : t = mkApps h l).
  { pose proof (mkApps_decompose_app_rec t []) as e.
    unfold decompose_app in hd. rw hd in e. exact e. }
  subst t. rw spine_up_free_mkApps. intro hs. split; [exact hs|]. now destruct h.
Qed.

Lemma erase_isFixApp t : spine_up_free t -> isFixApp (ea t) = isFixApp t.
Proof.
  intro hs. unfold isFixApp. rw erase_head //.
  destruct (spine_up_free_head t hs) as [hu ha].
  destruct (head t); cbn in *; congruence.
Qed.

Lemma erase_head_cofix t : spine_up_free t -> head_cofix (ea t) = head_cofix t.
Proof.
  intro hs. unfold head_cofix. rw erase_head //.
  destruct (spine_up_free_head t hs) as [hu ha].
  destruct (head t); cbn in *; congruence.
Qed.

Lemma erase_value_former t : spine_up_free t -> value_former (ea t) = value_former t.
Proof. destruct t; cbn; congruence. Qed.

Lemma erase_quot_kind_of Σ h : spine_up_free h -> quot_kind_of Σ (ea h) = quot_kind_of Σ h.
Proof. destruct h; cbn; congruence. Qed.

Lemma erase_quot_mk_spineb Σ t : spine_up_free t -> quot_mk_spineb Σ (ea t) = quot_mk_spineb Σ t.
Proof.
  intro hs. unfold quot_mk_spineb. rw erase_decompose_app //.
  destruct (spine_up_free_head t hs) as [hu _]. unfold head in hu.
  destruct (decompose_app t) as [h l]. cbn in *.
  rw erase_quot_kind_of // length_map. reflexivity.
Qed.

Lemma erase_quot_eliminator_headb Σ t : spine_up_free t ->
  quot_eliminator_headb Σ (ea t) = quot_eliminator_headb Σ t.
Proof.
  intro hs. unfold quot_eliminator_headb. rw erase_decompose_app //.
  destruct (spine_up_free_head t hs) as [hu _]. unfold head in hu.
  destruct (decompose_app t) as [h l]. cbn in *.
  rw erase_quot_kind_of // length_map. reflexivity.
Qed.

Lemma erase_unfold_fix_none mfix idx :
  unfold_fix mfix idx = None -> unfold_fix (erase_defs mfix) idx = None.
Proof.
  unfold unfold_fix, erase_defs. rw nth_error_map.
  destruct nth_error; cbn; congruence.
Qed.

Lemma erase_context_body Γ i :
  option_map decl_body (nth_error (erase_context Γ) i) =
  option_map (option_map ea) (option_map decl_body (nth_error Γ i)).
Proof.
  unfold erase_context, erase_context_with. rw nth_error_map.
  destruct nth_error as [[na [b|] ty s]|]; reflexivity.
Qed.

Lemma isFixApp_mkApps_fix mfix idx l : isFixApp (mkApps (tFix mfix idx) l) = true.
Proof. unfold isFixApp. rw head_mkApps. reflexivity. Qed.

Lemma isFixApp_tApp na sA sB A B f a : isFixApp (tApp na sA sB A B f a) = isFixApp f.
Proof. unfold isFixApp. now rw (head_tapp (mk_app_annot na sA sB A B a) f). Qed.

Lemma head_cofix_mkApps mfix idx l : head_cofix (mkApps (tCoFix mfix idx) l) = true.
Proof. unfold head_cofix. rw head_mkApps. reflexivity. Qed.

Section ErasedFixCases.
Context {cf : checker_flags} (Σ : global_env_ext).

(** An erased step at a fixpoint spine unfolds it on a constructor, or steps
    its recursive argument. *)
Lemma es_fix_cases Γ t v :
  erased_step Σ Γ t v ->
  forall mfix idx l, t = mkApps (tFix mfix idx) l ->
  ∑ narg fn x, (unfold_fix mfix idx = Some (narg, fn)) * (nth_error l narg = Some x)
    * ((is_constructor narg (map aa_arg l) = true)
       + ∑ y, erased_step Σ Γ x.(aa_arg) y).
Proof.
  induction 1; intros mfix' idx' l hargs.
  all: try head_absurd.
  - apply mkApps_notApp_inj in hargs as [he <-]; [| reflexivity | reflexivity].
    noconf he. pose proof e0 as hc.
    unfold is_constructor in e0. rw nth_error_map in e0.
    destruct (nth_error args narg) as [x|] eqn:hn; cbn in e0; [|discriminate].
    exists narg, fn, x. repeat split; [exact e|exact hn|left; exact hc].
  - apply mkApps_notApp_inj in hargs as [he <-]; [| reflexivity | reflexivity].
    noconf he. subst narg. exists #|pre|, fn, a. repeat split; [exact e| |].
    + rw nth_error_app_ge; [lia|]. rw Nat.sub_diag. reflexivity.
    + right. exists a'. exact X.
  - destruct l as [|x l] using rev_ind; [discriminate hargs|clear IHl].
    rw mkApps_app in hargs. cbn in hargs. unfold mkApp in hargs. noconf hargs.
    destruct (IHX _ _ _ eq_refl) as [narg [fn [y [[hu hn] hcase]]]].
    exists narg, fn, y. repeat split; [exact hu| |].
    + rw nth_error_app_lt; [|exact hn]. apply nth_error_Some_length in hn. exact hn.
    + destruct hcase as [hc|hs]; [left|right; exact hs].
      unfold is_constructor in *. apply nth_error_Some_length in hn.
      rw map_app nth_error_app_lt; [rw length_map; exact hn|exact hc].
Qed.

End ErasedFixCases.

Section Progress.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ).

Definition suf_property (j : normalization_judgment) : Type :=
  match j with
  | nj_whne _ t => spine_up_free t = true
  | _ => unit
  end.

Lemma normal_derivation_suf j (h : normal_derivation Σ j) : suf_property j.
Proof.
  induction h; cbn [suf_property] in *; try exact tt; rw ?spine_up_free_mkApps;
    try reflexivity.
  cbn. exact IHh.
Qed.

Lemma whne_spine_up_free Γ t : whne Σ Γ t -> spine_up_free t.
Proof. intro h. exact (normal_derivation_suf _ h). Qed.

(** The positions where an erased step reads data the erasure dropped. *)
Inductive head_mismatch (Γ : context) : term -> Type :=
| hm_case_irrel ci p c brs :
    irrelevant_case_data Σ Γ ci p c brs -> head_mismatch Γ (tCase ci p c brs)
| hm_fix_irrel mfix idx args narg fn a :
    unfold_fix mfix idx = Some (narg, fn) ->
    nth_error args narg = Some a -> isSortRel a.(aa_sdom) Irrelevant ->
    head_mismatch Γ (mkApps (tFix mfix idx) args)
| hm_quot_lift_irrel lift u decl n1 n2 n3 n4 n5 n6 :
    declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
    isSortRel n6.(aa_sdom) Irrelevant ->
    head_mismatch Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6])
| hm_quot_ind ind u decl n1 n2 n3 n4 n5 :
    declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
    head_mismatch Γ (mkApps (tConst ind u) [n1; n2; n3; n4; n5])
| hm_app na sA sB A B f a :
    head_mismatch Γ f -> head_mismatch Γ (tApp na sA sB A B f a)
| hm_case ci p c brs :
    head_mismatch Γ c -> head_mismatch Γ (tCase ci p c brs)
| hm_proj p u pars s c :
    head_mismatch Γ c -> head_mismatch Γ (tProj p u pars s c)
| hm_fix_arg mfix idx args narg fn a :
    unfold_fix mfix idx = Some (narg, fn) ->
    nth_error args narg = Some a -> head_mismatch Γ a.(aa_arg) ->
    head_mismatch Γ (mkApps (tFix mfix idx) args)
| hm_quot_lift_arg lift u decl n1 n2 n3 n4 n5 n6 :
    declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
    head_mismatch Γ n6.(aa_arg) ->
    head_mismatch Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6]).

Definition progress_property (j : normalization_judgment) : Type :=
  match j with
  | nj_whne Γ t =>
      forall e, erased_step Σ (erase_context Γ) (ea t) e -> head_mismatch Γ t
  | _ => unit
  end.

Ltac fixapp_absurd H :=
  apply (f_equal isFixApp) in H; rw isFixApp_mkApps_fix in H; cbn in H;
  discriminate H.

Lemma whne_value_former_erase Γ t : whne Σ Γ t -> value_former (ea t) = false.
Proof.
  intro h. rw erase_value_former; [exact (whne_spine_up_free _ _ h)|].
  exact (fst (normal_derivation_whne_value _ h)).
Qed.

Lemma whne_isConstruct_erase Γ t : whne Σ Γ t -> isConstruct_app (ea t) = false.
Proof.
  intro h. destruct (isConstruct_app (ea t)) eqn:hc; [|reflexivity].
  apply isConstruct_app_value_former in hc. rw (whne_value_former_erase _ _ h) in hc.
  discriminate hc.
Qed.

Lemma whne_head_cofix_erase Γ t : whne Σ Γ t -> head_cofix (ea t) = false.
Proof.
  intro h. rw erase_head_cofix; [exact (whne_spine_up_free _ _ h)|].
  exact (snd (normal_derivation_whne_value _ h)).
Qed.

Ltac quot_shape hs d hq :=
  rw erase_mkApps in hs;
  destruct (es_quot_shape _ _ _ _ hs _ _ _ _ eq_refl d
    (fun _ d' => declared_constant_unique wfΣ d d') (quot_constant_body wfΣ d hq))
    as [m [hk [x [hx hcase]]]].

Lemma normal_derivation_progress j (h : normal_derivation Σ j) : progress_property j.
Proof.
  induction h; cbn [progress_property] in *; try exact tt.
  (* a free variable *)
  1:{ intros e' hs. remember (ea (tRel i)) as et eqn:Het. cbn in Het.
      destruct hs; try discriminate Het; try fixapp_absurd Het.
      noconf Het. rw erase_context_body e in e0. discriminate e0. }
  (* an opaque constant *)
  1:{ intros e' hs. remember (ea (tConst c u)) as et eqn:Het. cbn in Het.
      destruct hs; try discriminate Het; try fixapp_absurd Het.
      noconf Het. rw (declared_constant_unique wfΣ d d0) in e0. congruence. }
  (* an application *)
  1:{ intros e' hs. pose proof (whne_spine_up_free _ _ h) as hsf.
      rename e into hfix, e0 into hquot.
      remember (ea (tApp na sA sB A B f a)) as et eqn:Het. cbn [erase_annotations] in Het.
      destruct hs; try discriminate Het.
      all: try (apply (f_equal isFixApp) in Het;
        rw isFixApp_mkApps_fix isFixApp_tApp erase_isFixApp // hfix in Het;
        discriminate Het).
      all: try (injection Het; intros; subst; apply hm_app; now eapply IHh).
      all: exfalso; cbn [mkApps mkApp] in Het; injection Het; intros; subst.
      all: match goal with H : _ = ea ?g |- _ => rename H into hfa; rename g into fh end.
      all: try (pose proof (whne_value_former_erase _ _ h) as hv;
        rw -hfa in hv; discriminate hv).
      all: assert (hq : quot_eliminator_headb Σ (ea fh) = true);
          [ rw -hfa; first [ eapply quot_eliminator_headb_lift | eapply quot_eliminator_headb_ind ];
            eassumption
          | rw erase_quot_eliminator_headb // in hq; congruence ]. }
  (* a relevant case *)
  1:{ intros e' hs. remember (ea (tCase ci p c brs)) as et eqn:Het. cbn in Het.
      destruct hs; try discriminate Het; try fixapp_absurd Het.
      all: noconf Het.
      - exfalso. pose proof (whne_value_former_erase _ _ h) as hv.
        match goal with H : tConstruct _ _ _ _ = ea c |- _ => rw -H in hv end.
        discriminate hv.
      - exfalso. exact (relevance_absurd wfΣ d d0 e e0).
      - apply hm_case. now eapply IHh. }
  (* an irrelevant case *)
  1:{ intros. now apply hm_case_irrel. }
  (* an empty case *)
  1:{ intros e' hs. remember (ea (tCase ci p c brs)) as et eqn:Het. cbn in Het.
      subst brs. exfalso.
      destruct hs; try discriminate Het; try fixapp_absurd Het.
      all: noconf Het.
      - exact (relevance_absurd wfΣ d0 d e1 e).
      - match goal with d' : declared_inductive _ _ _ _, hr : ind_relevance _ = Relevant |- _ =>
          exact (relevance_absurd wfΣ d' d hr e) end. }
  (* a projection *)
  1:{ intros e' hs. remember (ea (tProj p u pars s c)) as et eqn:Het. cbn in Het.
      destruct hs; try discriminate Het; try fixapp_absurd Het.
      all: noconf Het.
      - exfalso. pose proof (whne_head_cofix_erase _ _ h) as hv.
        match goal with H : mkApps (tCoFix _ _) _ = ea c |- _ => rw -H in hv end.
        rw head_cofix_mkApps in hv. discriminate hv.
      - exfalso. pose proof (whne_value_former_erase _ _ h) as hv.
        match goal with H : tConstruct _ _ _ _ = ea c |- _ => rw -H in hv end.
        discriminate hv.
      - apply hm_proj. now eapply IHh. }
  (* an undefined fixpoint *)
  1:{ intros e' hs. exfalso. cbn [erase_annotations] in hs.
      destruct (es_fix_cases _ _ _ _ hs (erase_defs mfix) idx [] eq_refl)
        as [narg [fn [x [[hu hn] _]]]].
      rw erase_unfold_fix_none in hu; [assumption|]. discriminate hu. }
  (* a short fixpoint *)
  1:{ intros e' hs. exfalso. rw erase_mkApps in hs.
      destruct (es_fix_cases _ _ _ _ hs (erase_defs mfix) idx _ eq_refl)
        as [narg' [fn' [x [[hu hn] _]]]].
      rw (erase_unfold_fix _ _ _ _ e) in hu. noconf hu.
      rw nth_error_map in e0. rw nth_error_map in hn.
      destruct nth_error; discriminate. }
  (* a fixpoint stuck on its recursive argument *)
  1:{ intros e' hs. rw erase_mkApps in hs.
      destruct (es_fix_cases _ _ _ _ hs (erase_defs mfix) idx _ eq_refl)
        as [narg' [fn' [x [[hu hn] hcase]]]].
      rw (erase_unfold_fix _ _ _ _ e) in hu. noconf hu.
      rw nth_error_map in e0. rw nth_error_map in hn.
      destruct (nth_error args narg) as [y|] eqn:hy; cbn in e0, hn; noconf e0; noconf hn.
      destruct hcase as [hc|[z hz]].
      - exfalso. unfold is_constructor in hc. rw !nth_error_map hy in hc. cbn in hc.
        rw (whne_isConstruct_erase _ _ h) in hc. discriminate hc.
      - eapply hm_fix_arg; [exact e|exact hy|]. now eapply IHh. }
  (* a fixpoint at an irrelevant argument *)
  1:{ intros. eapply hm_fix_irrel; eassumption. }
  (* Quot.lift stuck *)
  1:{ intros e' hs. quot_shape hs d e.
      destruct hk as [[hk ->]|[hk _]]; [|congruence].
      cbn in hx. noconf hx. destruct hcase as [[mk [u' [decl' [m1 [m2 [m3 [[dm hm] heq]]]]]]]|[z hz]].
      - exfalso. cbn in heq.
        assert (ht : quot_mk_spineb Σ (ea n6.(aa_arg)) = true).
        { rw heq. exact (quot_mk_spineb_true wfΣ dm hm). }
        rw erase_quot_mk_spineb in ht; [exact (whne_spine_up_free _ _ h)|]. congruence.
      - eapply hm_quot_lift_arg; [exact d|exact e|]. now eapply IHh. }
  1:{ intros. eapply hm_quot_lift_irrel; eassumption. }
  1:{ intros. eapply hm_quot_ind; eassumption. }
  1:{ intros. eapply hm_quot_ind; eassumption. }
Qed.

Lemma whne_progress Γ t e :
  whne Σ Γ t -> erased_step Σ (erase_context Γ) (ea t) e -> head_mismatch Γ t.
Proof. intros h. exact (normal_derivation_progress _ h e). Qed.

(** A weak head normal form whose erasure steps is neutral, possibly under a
    lift, with a head mismatch. *)
Definition whnf_mismatch Γ t :=
  head_mismatch Γ t + (∑ s s' A, (t = tUp s s' A) * head_mismatch Γ A)
  (* An arity lift is a value whatever its body is (note 89), while its erasure
     is the body's, which may still compute. *)
  + ∑ T s' f, t = tUpA T s' f.

Lemma whnf_progress Γ t e :
  whnf Σ Γ t -> erased_step Σ (erase_context Γ) (ea t) e -> whnf_mismatch Γ t.
Proof.
  intros h hs. pose proof (es_not_value_former _ _ _ _ hs) as hv.
  depelim h; cbn in hv; try discriminate hv.
  - left. left. exact (whne_progress _ _ _ h hs).
  - exfalso. rw erase_mkApps in hs. exact (es_not_mkApps_cofix _ _ _ _ _ _ hs).
  - left. right. exists s, s', A. split; [reflexivity|]. exact (whne_progress _ _ _ h hs).
  - right. exists T, s', f. reflexivity.
Qed.

End Progress.

(** * Reductions to weak head normal form agree under erasure *)

Section ErasedRed.
Context {cf : checker_flags} (Σ : global_env_ext).

Inductive erased_red (Γ : context) : term -> term -> Type :=
| er_refl t : erased_red Γ t t
| er_step t u v : erased_step Σ Γ t u -> erased_red Γ u v -> erased_red Γ t v.

Lemma erased_red_case Γ a b :
  erased_red Γ a b -> (a = b) + ∑ y, erased_step Σ Γ a y * erased_red Γ y b.
Proof. destruct 1; [left; reflexivity|right; eexists; split; eassumption]. Qed.

End ErasedRed.

Section RedAgreement.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ).

Definition red_erase_property (j : normalization_judgment) : Type :=
  match j with
  | nj_red Γ t u => erased_red Σ (erase_context Γ) (ea t) (ea u)
  | _ => unit
  end.

Lemma normal_derivation_red_erase j (h : normal_derivation Σ j) : red_erase_property j.
Proof.
  induction h; cbn [red_erase_property] in *; try exact tt.
  - apply er_refl.
  - destruct (erase_step Σ (nj_step Γ t u) h1) as [e|st].
    + rw e. exact IHh2.
    + exact (er_step _ _ _ _ _ st IHh2).
Qed.

Lemma red_erase Γ t u : whred Σ Γ t u -> erased_red Σ (erase_context Γ) (ea t) (ea u).
Proof. intro h. exact (normal_derivation_red_erase _ h). Qed.

(** Two erased reductions from one term: one extends the other. *)
Lemma erased_red_prefix Γ a b c :
  erased_red Σ Γ a b -> erased_red Σ Γ a c ->
  erased_red Σ Γ b c + erased_red Σ Γ c b.
Proof.
  intro h; induction h in c |- *; intro hc.
  - left. exact hc.
  - destruct hc as [|a' b' c' st' hc'].
    + right. exact (er_step _ _ _ _ _ e h).
    + rw -(erased_step_unique wfΣ _ _ _ _ e st') in hc'. exact (IHh _ hc').
Qed.

(** The two weak head normal forms reached from terms with equal erasure have
    equal erasure, unless one of them is stuck on dropped data that the other
    side's erasure reduces. *)
Theorem whnf_red_agreement Γ Γ' t t1 u u1 :
  whred Σ Γ t t1 -> whnf Σ Γ t1 ->
  whred Σ Γ' u u1 -> whnf Σ Γ' u1 ->
  erase_context Γ = erase_context Γ' -> ea t = ea u ->
  (ea t1 = ea u1)
  + (whnf_mismatch (Σ := Σ) Γ t1 * erased_red Σ (erase_context Γ) (ea t1) (ea u1))
  + (whnf_mismatch (Σ := Σ) Γ' u1 * erased_red Σ (erase_context Γ) (ea u1) (ea t1)).
Proof.
  intros ht wt hu wu eΓ e.
  pose proof (red_erase _ _ _ ht) as et.
  pose proof (red_erase _ _ _ hu) as eu. rw -eΓ -e in eu.
  destruct (erased_red_prefix _ _ _ _ et eu) as [h|h].
  - destruct (erased_red_case _ _ _ _ h) as [->|[y [st r]]].
    + left. left. reflexivity.
    + left. right. split; [exact (whnf_progress wfΣ _ _ _ wt st)|exact (er_step _ _ _ _ _ st r)].
  - destruct (erased_red_case _ _ _ _ h) as [->|[y [st r]]].
    + left. left. reflexivity.
    + right. split; [|exact (er_step _ _ _ _ _ st r)].
      rw eΓ in st. exact (whnf_progress wfΣ _ _ _ wu st).
Qed.

End RedAgreement.
