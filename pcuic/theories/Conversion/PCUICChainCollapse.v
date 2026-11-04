(* Distributed under the terms of the MIT license. *)
(** Collapsing a conversion chain with explicit lifts.

    A [Chain] between types mixes conversions with raise and lower steps
    ([type_Raise], [type_Lower]).  Its endpoints agree once both are read in
    weak-head normal form: two products have convertible domains and
    codomains related by a chain, and two non products have convertible
    cores, the core of a lift being its body.  The invariant carried along
    the chain is a weak-head normal form of the current point that agrees
    with the start in this sense ([lagree]).  A conversion step keeps it; a
    raise or lower step reads the lift of a weak-head normal form as another
    one ([lift_whnf]) and moves the agreement along one conversion between
    weak-head normal forms ([lagree_conv]), the only use of Property 1.  See
    TO_REVIEW 1.12, note 11. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICClosedTyp PCUICLiftSubst PCUICUnivSubst
  PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAnnotatedSpine
  PCUICAnnotatedTypingBoundary PCUICSubstitution PCUICSubslet PCUICTelescopeWf PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalForms PCUICNormalSyntax PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalSound.
From Stdlib Require Import ssreflect ssrbool.

Import TypingCertificates.

Set Default Goal Selector "!".

(** The body of a lift; any other type is its own core. *)
Definition lift_core (T : term) : term :=
  match T with tUp _ _ R => R | _ => T end.

Definition is_prod (T : term) : bool :=
  match T with tProd _ _ _ _ _ => true | _ => false end.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Section ChainCollapse.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : DeepNormalizationIn Σ) (hInj : Property1 Σ).

Local Notation conv Γ t u A := (cumulSpec0 typing Σ Γ Conv t u A).

(** Two conversions sharing a middle term compose at the type of the second. *)
Lemma conv_comp {Γ X Y Z A B} :
  conv Γ X Y A -> conv Γ Y Z B -> conv Γ X Z B.
Proof.
  intros h1 h2.
  pose proof (cumul_typing wfΣ Γ Conv _ _ _ h2) as [hY _].
  pose proof (conversion_retype wfΣ (cumul_Sym typing Σ Γ Conv X Y A h1) hY) as h1'.
  eapply cumul_Trans; [exact (typing_closed_context hY)| |exact h2].
  exact (cumul_Sym typing Σ Γ Conv Y X B h1').
Qed.

Lemma conv_sym {Γ X Y A} : conv Γ X Y A -> conv Γ Y X A.
Proof. exact (cumul_Sym typing Σ Γ Conv X Y A). Qed.

Lemma conv_trans {Γ X Y Z A} : conv Γ X Y A -> conv Γ Y Z A -> conv Γ X Z A.
Proof.
  intros h1 h2. exact (conv_comp h1 h2).
Qed.

Lemma whne_not_prod {Γ T} : whne Σ Γ T -> is_prod T = false.
Proof.
  intro h. destruct T; try reflexivity.
  exfalso. exact (certified_whne_not_prod Σ Γ _ _ _ _ _ h).
Qed.

Lemma whne_core {Γ T} : whne Σ Γ T -> lift_core T = T.
Proof.
  intro h. destruct T; try reflexivity.
  exfalso. exact (certified_whne_not_up Σ Γ _ _ _ h).
Qed.

(** ** The sort index of a weak-head normal type

    Normalizing a weak-head normal type as a term of its sort records the
    sort of a product or the target of a lift ([dn_normal_prod],
    [dn_normal_up]).  This is not sort uniqueness, which is itself a chain
    collapse. *)
Definition sort_index (s1 : sort) (W : term) : Prop :=
  match W with
  | tProd _ sA sB _ _ => normal_sort_eqb Σ s1 (Sort.sort_of_product sA sB) = true
  | tUp _ b _ => normal_sort_eqb Σ s1 b = true
  | _ => True
  end.

Lemma sort_index_whne {Γ s1 W} : whne Σ Γ W -> sort_index s1 W.
Proof.
  intro h. destruct W; cbn; trivial; exfalso.
  all: first [exact (certified_whne_not_prod Σ Γ _ _ _ _ _ h)
             |exact (certified_whne_not_up Σ Γ _ _ _ h)].
Qed.

Lemma sort_index_neutral {Γ s1 W n A s} :
  certified_derivation Σ (nj_neutral Γ W n A s) -> sort_index s1 W.
Proof.
  intro h. destruct W; cbn; trivial; exfalso; dependent induction h.
  all: try solve [eauto].
  all: try match goal with H : mkApps _ _ = _ |- _ =>
    first [apply mkApps_eq_prod in H|apply mkApps_eq_up in H]; discriminate H end.
  all: try match goal with H : _ = mkApps _ _ |- _ =>
    symmetry in H;
    first [apply mkApps_eq_prod in H|apply mkApps_eq_up in H]; discriminate H end.
Qed.

Lemma cert_step_not_value_former Γ t u :
  whred1 Σ Γ t u -> value_former t = false.
Proof.
  intro h. depelim h; try reflexivity; apply value_former_mkApps_fix.
Qed.

Lemma red_from_sort {Γ s X} :
  whred Σ Γ (tSort s) X -> X = tSort s.
Proof.
  intro h. depelim h; [reflexivity|].
  exfalso. pose proof (cert_step_not_value_former _ _ _ h1) as hv.
  discriminate hv.
Qed.

(** (M1) A type has a weak-head normal form at its sort, with its index. *)
Lemma whnf_at_sort {Γ Z s1} (hZ : typing Σ Γ Z (tSort s1)) :
  ∑ W, whnf Σ Γ W * conv Γ Z W (tSort s1) * sort_index s1 W.
Proof.
  assert (hS : typing Σ Γ (tSort s1) (tSort (Sort.super s1))).
  { apply type_Sort; [exact (typing_wf_local hZ)|exact (typing_wf_sort wfΣ hZ)]. }
  destruct (deep_type_normalization_in hZ hS) as [nA [n hd]].
  unfold deep_normal in hd.
  destruct s1; depelim hd.
  all: match goal with
       | H : certified_derivation Σ (nj_red_type _ (tSort _) _ _) |- _ =>
           depelim H
       end.
  all: match goal with
       | H : certified_derivation Σ (nj_red _ (tSort _) _) |- _ =>
           pose proof (red_from_sort H) as ->
       end.
  all: match goal with
       | H : certified_derivation Σ (nj_red_term _ _ ?t' _ _) |- _ =>
           exists t'; depelim H
       end.
  all: split; [split; eassumption|].
  all: match goal with
       | H : certified_derivation Σ (nj_normal_whnf _ _ _ (tSort _) _ _) |- _ =>
           depelim H
       end.
  all: cbn; try exact I; try assumption.
  all: try (eapply sort_index_whne; eassumption).
  all: try (eapply sort_index_neutral; eassumption).
Qed.

(** A weak-head normal lift with a different target is still one. *)
Lemma whnf_up_retarget {Γ a b c R} :
  whnf Σ Γ (tUp a b R) -> normal_sort_eqb Σ a c = false -> whnf Σ Γ (tUp a c R).
Proof.
  intros h hc. unfold whnf in h |- *. inversion h; subst.
  all: try solve [exfalso; eapply certified_whne_not_up; eassumption].
  all: try match goal with H : mkApps _ _ = _ |- _ =>
    apply mkApps_eq_up in H; discriminate H end.
  - apply dn_whnf_up_ne; assumption.
  - apply dn_whnf_up_ind; assumption.
  - apply dn_whnf_up_sort; assumption.
Qed.

(** ** Agreement up to lifts *)
Inductive lagree (Γ : context) : term -> term -> Type :=
| lagree_prod na sA sB A B na' sA' sB' A' B' r :
    eq_binder_annot na na' ->
    conv Γ A A' (tSort r) ->
    (forall a, typing Σ Γ a A -> Chain Σ Γ (B {0 := a}) (B' {0 := a})) ->
    lagree Γ (tProd na sA sB A B) (tProd na' sA' sB' A' B')
| lagree_core T U r :
    is_prod T = false -> is_prod U = false ->
    conv Γ (lift_core T) (lift_core U) (tSort r) ->
    lagree Γ T U.

Lemma lagree_refl {Γ W s} : typing Σ Γ W (tSort s) -> lagree Γ W W.
Proof.
  intro h. destruct W.
  all: try solve [eapply lagree_core with (r := s); [reflexivity|reflexivity|];
    cbn; exact (cumul_Refl typing Σ Γ Conv _ _ h)].
  all: try solve [destruct (inversion_tUp h) as [hW _];
    eapply lagree_core; [reflexivity|reflexivity|];
    cbn; exact (cumul_Refl typing Σ Γ Conv _ _ hW)].
  eapply lagree_prod; [reflexivity|..].
  + exact (cumul_Refl typing Σ Γ Conv _ _ (conv_boundary_vass_typ (annotated_prod_decl h))).
  + intros. constructor.
Qed.

(** Two non products with the same core agree with the same types. *)
Lemma lagree_same_core {Γ W0 W V} :
  is_prod W = false -> is_prod V = false -> lift_core W = lift_core V ->
  lagree Γ W0 W -> lagree Γ W0 V.
Proof.
  intros pW pV e la. depelim la; [discriminate|].
  eapply lagree_core with (r := r); [assumption|assumption|].
  rewrite <- e. assumption.
Qed.

(** A chain under a binder substitutes along a term of the binder's type. *)
Lemma chain_substitution_0 {Γ na sA A a B B'} :
  typing Σ Γ a A ->
  Chain Σ (Γ ,, vass na sA A) B B' ->
  Chain Σ Γ (B {0 := a}) (B' {0 := a}).
Proof.
  intros ha ch.
  induction ch as [X|X Y Z [s st] ch IH|X s s' Z h w l ch IH|X s s' Z h w l ch IH].
  - apply chain_nil.
  - eapply chain_cons; [|exact IH]. exists s.
    exact (substitution_cumulSpec0 (Γ' := [vass na sA A]) (Δ := []) (s := [a])
      (subslet_ass_tip ha) (typing_wf_local (cumul_typing wfΣ _ _ _ _ _ st).1) st).
  - pose proof (substitution0 h ha) as h'. cbn in h'.
    cbn in IH. exact (chain_raise h' w l IH).
  - pose proof (substitution0 h ha) as h'. cbn in h'.
    cbn. exact (chain_lower h' w l IH).
Qed.

(** (E1) Agreement moves along one conversion between weak-head normal
    forms.  This is the only use of Property 1. *)
Lemma lagree_conv {Γ W0 T T' S} :
  lagree Γ W0 T -> whnf Σ Γ T -> whnf Σ Γ T' -> conv Γ T T' (tSort S) ->
  lagree Γ W0 T'.
Proof.
  intros la hT hT' hc.
  pose proof (cumul_typing wfΣ Γ Conv _ _ _ hc) as [tT tT'].
  pose proof (hInj Γ Conv T T' S S S hT hT' tT tT' hc) as ag.
  Ltac core_close hc :=
    eapply lagree_core; [assumption|reflexivity|];
    match goal with H : conv _ (lift_core _) _ _ |- _ => exact (conv_comp H hc) end.
  depelim ag.
  - depelim la. core_close hc.
  - depelim la; [|discriminate].
    match goal with
    | H : sconv _ _ _ _ _ |- _ => destruct H as [tA [tA' cA]]
    end.
    match goal with
    | H : PbChain _ _ _ _ _ |- _ => pose proof (pbchain_chain H) as cB
    end.
    match goal with
    | hd : conv _ _ _ (tSort ?r), hcod : forall a, _ -> Chain _ _ _ _ |- _ =>
      eapply lagree_prod;
      [match goal with a1 : eq_binder_annot ?x ?y, a2 : eq_binder_annot ?y ?z |- eq_binder_annot ?x ?z =>
         exact (eq_trans a1 a2) end
      |exact (conv_comp hd cA)|];
      intros a ha;
      pose proof (cumul_typing wfΣ Γ Conv _ _ _ hd) as [_ hA];
      pose proof (type_Conv _ _ _ _ _ _ ha hA hd) as haA;
      exact (chain_trans (hcod a ha) (chain_substitution_0 haA cB))
    end.
  - depelim la. core_close hc.
  - depelim la.
    + exfalso. eapply certified_whne_not_prod. eassumption.
    + match goal with
      | w : whne _ _ ?X, w' : whne _ _ ?Y, H : conv _ (lift_core _) (lift_core ?X) _ |- lagree _ _ ?Y =>
        eapply lagree_core; [assumption|exact (whne_not_prod w')|];
        rewrite (whne_core w'); rewrite (whne_core w) in H;
        exact (conv_comp H hc)
      end.
  - match goal with H : sconv _ _ _ _ _ |- _ => destruct H as [_ [_ cA]] end.
    depelim la.
    eapply lagree_core; [assumption|reflexivity|].
    match goal with H : conv _ (lift_core _) _ _ |- _ => exact (conv_comp H cA) end.
Qed.

Lemma conv_refl_sort {Γ W s} : typing Σ Γ W (tSort s) -> conv Γ W W (tSort s).
Proof. exact (cumul_Refl typing Σ Γ Conv W (tSort s)). Qed.

(** (M2) The lift of a type with a weak-head normal form has one, and it
    agrees with the same types up to a raise on product codomains. *)
Lemma lift_whnf {Γ Z s1 s' W} :
  typing Σ Γ Z (tSort s1) -> wf_sort Σ s' ->
  leq_sort (global_ext_constraints Σ) s1 s' ->
  whnf Σ Γ W -> conv Γ Z W (tSort s1) -> sort_index s1 W ->
  ∑ V, whnf Σ Γ V × conv Γ (tUp s1 s' Z) V (tSort s') ×
    (forall W0, lagree Γ W0 W -> lagree Γ W0 V) ×
    (forall W0, lagree Γ W0 V -> lagree Γ W0 W).
Proof.
  intros hZ ws' l hw hc idx.
  pose proof (cumul_typing wfΣ Γ Conv _ _ _ hc) as [_ hW].
  pose proof (typing_wf_sort wfΣ hZ) as ws1.
  assert (up : conv Γ (tUp s1 s' Z) (tUp s1 s' W) (tSort s')).
  { exact (cumul_Up typing Σ Γ Conv _ _ _ _ _ _ ws1 ws' ws1 ws'
      ltac:(reflexivity) ltac:(reflexivity) l l hc). }
  destruct (normal_sort_eqb Σ s1 s') eqn:e.
  { exists W. refine (hw, (_, (fun _ la => la, fun _ la => la))).
    refine (conv_trans up _).
    exact (cumul_up_refl typing Σ Γ Conv _ _ _ hW ws'
      (proj1 (normal_sort_eqb_spec _ _ _) e)). }
  pose proof (hInj Γ Conv W W s1 s1 s1 hw hw hW hW (conv_refl_sort hW)) as ag.
  depelim ag.
  - (* sort *)
    exists (tUp s1 s' (tSort s)).
    refine (dn_whnf_up_sort _ _ _ _ _ e, (up, (_, _))).
    all: intros W0 la; refine (lagree_same_core _ _ _ la); reflexivity.
  - (* product *)
    cbn in idx.
    pose proof (proj1 (normal_sort_eqb_spec _ _ _) idx) as eqp.
    assert (lp : leq_sort (global_ext_constraints Σ) (Sort.sort_of_product sA sB) s').
    { etransitivity; [|exact l]. apply eq_leq_sort. symmetry. exact eqp. }
    pose proof (fst (sort_of_product_up _ _ _ _ lp)) as lB.
    pose proof (inversion_Prod_codom hW) as hB.
    pose proof (annotated_prod_decl hW) as hdA.
    pose proof (conv_boundary_vass_typ hdA) as hA.
    assert (wp : wf_sort Σ (Sort.sort_of_product sA sB)).
    { exact (wf_sort_product (typing_wf_sort wfΣ hA) (typing_wf_sort wfΣ hB)). }
    exists (tProd na sA s' A (tUp sB s' B)).
    refine (dn_whnf_prod _ _ _ _ _ _ _, (_, (_, _))).
    + refine (conv_trans up (conv_trans _ _)).
      * exact (cumul_Up typing Σ Γ Conv _ _ _ _ _ _ ws1 ws' wp ws'
          eqp ltac:(reflexivity) l lp (conv_refl_sort hW)).
      * exact (cumul_up_Prod typing Σ Γ Conv _ _ _ _ _ _ hdA hB ws' lp).
    + intros W0 la. depelim la; [|discriminate].
      match goal with
      | hd : conv _ _ _ (tSort ?r), hcod : forall a, _ -> Chain _ _ _ _ |- _ =>
        eapply lagree_prod; [assumption|exact hd|];
        intros a ha;
        pose proof (cumul_typing wfΣ Γ Conv _ _ _ hd) as [_ hA'];
        pose proof (type_Conv _ _ _ _ _ _ ha hA' hd) as haA;
        pose proof (substitution0 hB haA) as hBa; cbn in hBa;
        refine (chain_trans (hcod a ha) (chain_raise hBa ws' lB _)); constructor
      end.
    + intros W0 la. depelim la; [|discriminate].
      match goal with
      | hd : conv _ _ _ (tSort ?r), hcod : forall a, _ -> Chain _ _ _ _ |- _ =>
        eapply lagree_prod; [assumption|exact hd|];
        intros a ha;
        pose proof (cumul_typing wfΣ Γ Conv _ _ _ hd) as [_ hA'];
        pose proof (type_Conv _ _ _ _ _ _ ha hA' hd) as haA;
        pose proof (substitution0 hB haA) as hBa; cbn in hBa;
        refine (chain_trans (hcod a ha) (chain_lower hBa ws' lB _)); constructor
      end.
  - (* inductive *)
    exists (tUp s1 s' (tInd i u args)).
    refine (dn_whnf_up_ind _ _ _ _ _ _ _ e, (up, (_, _))).
    all: intros W0 la; refine (lagree_same_core _ _ _ la); reflexivity.
  - (* neutral *)
    lazymatch goal with hw : whnf _ _ ?W, w : whne _ _ ?W |- _ =>
      exists (tUp s1 s' W); rename w into wne end.
    refine (dn_whnf_up_ne _ _ _ _ _ e wne, (up, (_, _))).
    + intros W0 la. refine (lagree_same_core (whne_not_prod wne) _ _ la);
      [reflexivity|exact (whne_core wne)].
    + intros W0 la. refine (lagree_same_core _ (whne_not_prod wne) _ la);
      [reflexivity|exact (eq_sym (whne_core wne))].
  - (* lift *)
    rename s into a, s'0 into b, A into R.
    cbn in idx.
    pose proof (proj1 (normal_sort_eqb_spec _ _ _) idx) as eq1b.
    destruct (inversion_tUp hW) as [hR [wb lab]].
    assert (lbs : leq_sort (global_ext_constraints Σ) b s').
    { etransitivity; [|exact l]. apply eq_leq_sort. symmetry. exact eq1b. }
    assert (c1 : conv Γ (tUp s1 s' Z) (tUp a s' R) (tSort s')).
    { refine (conv_trans up (conv_trans _ _)).
      - exact (cumul_Up typing Σ Γ Conv _ _ _ _ _ _ ws1 ws' wb ws'
          eq1b ltac:(reflexivity) l lbs (conv_refl_sort hW)).
      - exact (cumul_up_up typing Σ Γ Conv _ _ _ _ hR wb ws' lab lbs). }
    destruct (certified_whnf_up_body Σ Γ a b R hw) as [hwR _].
    pose proof (whnf_up_not_intro Σ Γ a b R hw) as niR.
    assert (pR : is_prod R = false) by (destruct R; cbn in *; tauto).
    assert (cR : lift_core R = R) by (destruct R; cbn in *; tauto).
    destruct (normal_sort_eqb Σ a s') eqn:e2.
    + exists R. refine (hwR, (_, (_, _))).
      * refine (conv_trans c1 _).
        exact (cumul_up_refl typing Σ Γ Conv _ _ _ hR ws'
          (proj1 (normal_sort_eqb_spec _ _ _) e2)).
      * intros W0 la. refine (lagree_same_core _ pR _ la); [reflexivity|exact (eq_sym cR)].
      * intros W0 la. refine (lagree_same_core pR _ _ la); [reflexivity|exact cR].
    + exists (tUp a s' R). refine (whnf_up_retarget hw e2, (c1, (_, _))).
      all: intros W0 la; refine (lagree_same_core _ _ _ la); reflexivity.
Qed.

(** ** The collapse

    Along a chain, the current point converts to a weak-head normal form
    that agrees with the start.  A conversion step composes; a raise or a
    lower step reads the lift through [lift_whnf] and moves the agreement
    once through [lagree_conv]. *)
Theorem chain_collapse {Γ X Z} (ch : Chain Σ Γ X Z) :
  forall W0 T0 r0, whnf Σ Γ T0 -> conv Γ X T0 (tSort r0) -> lagree Γ W0 T0 ->
  ∑ T r, whnf Σ Γ T × conv Γ Z T (tSort r) × lagree Γ W0 T.
Proof.
  induction ch as [X|X Y Z st ch IH|X s s' Z h w l ch IH|X s s' Z h w l ch IH];
    intros W0 T0 r0 hT0 hXT la.
  - exists T0, r0. exact (hT0, (hXT, la)).
  - destruct st as [s h].
    exact (IH W0 T0 r0 hT0 (conv_comp (conv_sym h) hXT) la).
  - destruct (whnf_at_sort h) as [W [[hW hXW] idx]].
    pose proof (lagree_conv la hT0 hW (conv_comp (conv_sym hXT) hXW)) as laW.
    destruct (lift_whnf h w l hW hXW idx) as [V [hV [hUV [fwd _]]]].
    exact (IH W0 V s' hV hUV (fwd _ laW)).
  - destruct (whnf_at_sort h) as [W [[hW hXW] idx]].
    destruct (lift_whnf h w l hW hXW idx) as [V [hV [hUV [_ bwd]]]].
    pose proof (lagree_conv la hT0 hV (conv_comp (conv_sym hXT) hUV)) as laV.
    exact (IH W0 W s hW hXW (bwd _ laV)).
Qed.

(** The two weak-head normal ends of a chain agree. *)
Corollary chain_lagree {Γ W0 Z s0} :
  typing Σ Γ W0 (tSort s0) -> whnf Σ Γ W0 -> whnf Σ Γ Z ->
  Chain Σ Γ W0 Z -> lagree Γ W0 Z.
Proof.
  intros h hW0 hZ ch.
  destruct (chain_collapse ch W0 W0 s0 hW0 (conv_refl_sort h) (lagree_refl h))
    as [T [r [hT [hZT la]]]].
  exact (lagree_conv la hT hZ (conv_sym hZT)).
Qed.

(** Products related by a chain: the domains convert and the codomains are
    related by chains. *)
Corollary chain_product_collapse {Γ na sA sB A B na' sA' sB' A' B' s0} :
  typing Σ Γ (tProd na sA sB A B) (tSort s0) ->
  Chain Σ Γ (tProd na sA sB A B) (tProd na' sA' sB' A' B') ->
  (∑ r, conv Γ A A' (tSort r)) ×
  (forall a, typing Σ Γ a A -> Chain Σ Γ (B {0 := a}) (B' {0 := a})).
Proof.
  intros h ch.
  pose proof (chain_lagree h ltac:(apply dn_whnf_prod) ltac:(apply dn_whnf_prod) ch) as la.
  depelim la; [|discriminate].
  split; [eexists; eassumption|assumption].
Qed.

(** Neutral types related by a chain convert. *)
Corollary chain_neutral_collapse {Γ Q1 Q2 s0} :
  typing Σ Γ Q1 (tSort s0) -> whne Σ Γ Q1 -> whne Σ Γ Q2 ->
  Chain Σ Γ Q1 Q2 -> ∑ r, conv Γ Q1 Q2 (tSort r).
Proof.
  intros h w1 w2 ch.
  pose proof (chain_lagree h (dn_whnf_ne _ _ _ w1) (dn_whnf_ne _ _ _ w2) ch) as la.
  revert w1 w2. destruct la as [na sA sB A B na' sA' sB' A' B' r hd hcod|T U r pT pU c];
    intros w1 w2.
  - exfalso. exact (certified_whne_not_prod Σ Γ _ _ _ _ _ w1).
  - rewrite (whne_core w1) (whne_core w2) in c. exists r. exact c.
Qed.

Lemma certified_whne_not_sort {Γ s} : whne Σ Γ (tSort s) -> False.
Proof.
  intro h. dependent destruction h.
  all: match goal with H : _ = mkApps _ _ |- _ =>
    destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
  end.
Qed.

(** Sorts related by a chain compare. *)
Corollary chain_sorts_collapse {Γ s0 S} :
  wf_local Σ Γ -> wf_sort Σ s0 ->
  Chain Σ Γ (tSort s0) (tSort S) -> compare_sort Σ Conv s0 S.
Proof.
  intros wfΓ ws ch.
  pose proof (type_Sort _ _ _ wfΓ ws) as h.
  pose proof (chain_lagree h ltac:(apply dn_whnf_sort) ltac:(apply dn_whnf_sort) ch) as la.
  depelim la. cbn in c.
  pose proof (cumul_typing wfΣ Γ Conv _ _ _ c) as [t0 t1].
  pose proof (hInj Γ Conv _ _ r r r ltac:(apply dn_whnf_sort) ltac:(apply dn_whnf_sort) t0 t1 c)
    as ag.
  depelim ag; [assumption|].
  exfalso. exact (certified_whne_not_sort w).
Qed.

(** Weak-head normal types that are neither products nor lifts, related by a
    chain, convert at the sort of the first. *)
Corollary chain_core_collapse {Γ X Y s0} :
  typing Σ Γ X (tSort s0) -> whnf Σ Γ X -> whnf Σ Γ Y ->
  is_prod X = false -> lift_core X = X -> lift_core Y = Y ->
  Chain Σ Γ X Y -> conv Γ X Y (tSort s0).
Proof.
  intros h wX wY pX cX cY ch.
  pose proof (chain_lagree h wX wY ch) as la.
  destruct la as [na sA sB A B na' sA' sB' A' B' r hd hcod|T U r pT pU c].
  - discriminate pX.
  - rewrite cX cY in c. exact (conversion_retype wfΣ c h).
Qed.

Corollary chain_ind_collapse {Γ i u l i' u' l' s0} :
  typing Σ Γ (tInd i u l) (tSort s0) -> Chain Σ Γ (tInd i u l) (tInd i' u' l') ->
  conv Γ (tInd i u l) (tInd i' u' l') (tSort s0).
Proof.
  intros h ch.
  exact (chain_core_collapse h ltac:(apply dn_whnf_ind) ltac:(apply dn_whnf_ind)
    eq_refl eq_refl eq_refl ch).
Qed.

Lemma chain_ind_prod_absurd {Γ i u l na sA sB A B s0} :
  typing Σ Γ (tInd i u l) (tSort s0) ->
  Chain Σ Γ (tInd i u l) (tProd na sA sB A B) -> False.
Proof.
  intros h ch.
  pose proof (chain_lagree h ltac:(apply dn_whnf_ind) ltac:(apply dn_whnf_prod) ch) as la.
  depelim la. cbn in *. discriminate.
Qed.

Lemma chain_prod_ind_absurd {Γ i u l na sA sB A B s0} :
  typing Σ Γ (tProd na sA sB A B) (tSort s0) ->
  Chain Σ Γ (tProd na sA sB A B) (tInd i u l) -> False.
Proof.
  intros h ch.
  pose proof (chain_lagree h ltac:(apply dn_whnf_prod) ltac:(apply dn_whnf_ind) ch) as la.
  depelim la. cbn in *. discriminate.
Qed.

(** Sorts of one type compare. *)
Lemma sort_of_type_compare {Γ X s s'} :
  typing Σ Γ X (tSort s) -> typing Σ Γ X (tSort s') -> compare_sort Σ Conv s s'.
Proof.
  intros h h'.
  exact (chain_sorts_collapse (typing_wf_local h) (typing_wf_sort wfΣ h)
    (typing_unique wfΣ Γ X _ _ h h')).
Qed.

(** Along a chain the sorts of the points change only by lifts, which keep the
    relevance: the ends of a chain have sorts of the same relevance.  This
    replaces the comparison of the two sorts, which lifts falsify (TO_REVIEW
    1.12, note 4). *)
Lemma chain_sort_relevance {Γ A B s s'} :
  Chain Σ Γ A B -> typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s') ->
  relevance_of_sort s = relevance_of_sort s'.
Proof.
  intro ch. induction ch as [A|A X B [r st] ch IH|A s0 s1 B h w l ch IH
    |A s0 s1 B h w l ch IH] in s, s' |- *; intros hA hB.
  - exact (compare_sort_relevance (sort_of_type_compare hA hB)).
  - destruct (cumul_typing wfΣ Γ Conv _ _ _ st) as [hAr hXr].
    rw (compare_sort_relevance (sort_of_type_compare hA hAr)).
    exact (IH _ _ hXr hB).
  - pose proof (type_Up _ _ _ _ _ h w l) as hU.
    rw (compare_sort_relevance (sort_of_type_compare hA h)).
    rw (leq_relevance_eq l).
    exact (IH _ _ hU hB).
  - pose proof (type_Up _ _ _ _ _ h w l) as hU.
    rw (compare_sort_relevance (sort_of_type_compare hA hU)).
    rw -(leq_relevance_eq l).
    exact (IH _ _ h hB).
Qed.

Lemma relevance_irrelevant_sprop (s : sort) :
  relevance_of_sort s = Irrelevant -> s = sSProp.
Proof. destruct s; cbn; try reflexivity; discriminate. Qed.

(** A chain starting at a type of [SProp] stays in [SProp], where every lift
    is trivial, so it collapses to one conversion. *)
Lemma chain_sprop_conv {Γ A B} :
  Chain Σ Γ A B -> typing Σ Γ A (tSort sSProp) ->
  conv Γ A B (tSort sSProp) × typing Σ Γ B (tSort sSProp).
Proof.
  intro ch. induction ch as [A|A X B [r st] ch IH|A s0 s1 B h w l ch IH
    |A s0 s1 B h w l ch IH]; intros hA.
  - split; [now apply cumul_Refl|exact hA].
  - pose proof (conversion_retype wfΣ st hA) as c.
    pose proof ((cumul_typing wfΣ Γ Conv _ _ _ c).2) as hX.
    destruct (IH hX) as [c' hB].
    split; [|exact hB].
    eapply cumul_Trans; [exact (typing_closed_context hA)|exact c|exact c'].
  - pose proof (relevance_irrelevant_sprop s0 (eq_sym
      (compare_sort_relevance (sort_of_type_compare hA h)))) as ->.
    pose proof (relevance_irrelevant_sprop s1 (eq_sym (leq_relevance_eq l))) as ->.
    pose proof (type_Up _ _ _ _ _ h w l) as hU.
    destruct (IH hU) as [c' hB]. split; [|exact hB].
    assert (c : conv Γ A (tUp sSProp sSProp A) (tSort sSProp)).
    { apply cumul_Sym. apply cumul_up_refl; [exact h|exact w|reflexivity]. }
    eapply cumul_Trans; [exact (typing_closed_context hA)|exact c|exact c'].
  - pose proof (type_Up _ _ _ _ _ h w l) as hU.
    pose proof (relevance_irrelevant_sprop s1 (eq_sym
      (compare_sort_relevance (sort_of_type_compare hA hU)))) as ->.
    pose proof (relevance_irrelevant_sprop s0 (leq_relevance_eq l)) as ->.
    destruct (IH h) as [c' hB]. split; [|exact hB].
    assert (c : conv Γ (tUp sSProp sSProp A) A (tSort sSProp)).
    { apply cumul_up_refl; [exact h|exact w|reflexivity]. }
    eapply cumul_Trans; [exact (typing_closed_context hA)|exact c|exact c'].
Qed.

(** Two types convertible at some sort have comparable sorts: both are typed
    at the conversion sort, and sortings of one type are comparable. *)
Lemma conv_sorts_agree {Γ A B sa sb r} :
  typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
  conv Γ A B (tSort r) -> normal_sort_eqb Σ sa sb = true.
Proof.
  intros hA hB c.
  destruct (cumul_typing wfΣ _ _ _ _ _ c) as [hAr hBr].
  assert (e1 : normal_sort_eqb Σ sa r = true).
  { apply normal_sort_eqb_spec. exact (sort_of_type_compare hA hAr). }
  assert (e2 : normal_sort_eqb Σ r sb = true).
  { apply normal_sort_eqb_spec. exact (sort_of_type_compare hBr hB). }
  exact (normal_sort_eqb_trans _ _ _ _ e1 e2).
Qed.

(** The codomains of chain related products are chain related under the
    left binder: weaken the chain under that binder, collapse it there, and
    instantiate the codomains at the bound variable. *)
Corollary chain_product_codomains {Γ na sA sB A B na' sA' sB' A' B' s0} :
  typing Σ Γ (tProd na sA sB A B) (tSort s0) ->
  Chain Σ Γ (tProd na sA sB A B) (tProd na' sA' sB' A' B') ->
  Chain Σ (Γ ,, vass na sA A) B B'.
Proof.
  intros h ch.
  pose proof (typing_wf_local (inversion_Prod_codom h)) as hw.
  pose proof (chain_weakening_0 wfΣ (Γ' := [vass na sA A]) hw ch) as ch1.
  pose proof (weakening Σ Γ [vass na sA A] _ _ wfΣ hw h) as h1.
  cbn in ch1, h1.
  destruct (chain_product_collapse h1 ch1) as [_ hcod].
  pose proof (type_Rel Σ _ 0 (vass na sA A) hw eq_refl) as hRel.
  cbn in hRel.
  pose proof (hcod _ hRel) as ch2.
  rw !normal_lift_subst_rel0 in ch2. exact ch2.
Qed.

(** Weak-head normal types that are not stuck lifts and are related by a
    chain agree by constructor, whatever their sorts: the products through
    [dtca_Prod], whose codomain sorts agree in relevance only, and the other
    types through Property 1 on the conversion of their cores. *)
Corollary chain_ctor_agree {Γ X Y sX sY} :
  typing Σ Γ X (tSort sX) -> typing Σ Γ Y (tSort sY) -> whnf Σ Γ X -> whnf Σ Γ Y ->
  lift_core X = X -> lift_core Y = Y -> Chain Σ Γ X Y ->
  deep_type_ctor_agree Σ Γ Conv X Y.
Proof.
  intros hX hY wX wY cX cY ch.
  pose proof (chain_lagree hX wX wY ch) as la.
  revert hX hY wX wY cX cY ch.
  destruct la as [na sA sB A B na' sA' sB' A' B' r an hd hcod|T U r pT pU c];
    intros hX hY wX wY cX cY ch.
  - pose proof (conv_boundary_vass_typ (annotated_prod_decl hX)) as hA.
    pose proof (conv_boundary_vass_typ (annotated_prod_decl hY)) as hA'.
    pose proof (inversion_Prod_codom hX) as hB.
    pose proof (inversion_Prod_codom hY) as hB'.
    assert (prodrel : forall a b, relevance_of_sort (Sort.sort_of_product a b) = relevance_of_sort b)
      by (intros [] []; reflexivity).
    pose proof (cA := conversion_retype wfΣ hd hA).
    apply dtca_Prod.
    + exact an.
    + exact (proj1 (normal_sort_eqb_spec _ _ _) (conv_sorts_agree hA hA' hd)).
    + exact (typing_wf_sort wfΣ hA').
    + pose proof (chain_sort_relevance ch hX hY) as rel.
      pose proof (chain_sort_relevance (chain_nil Σ Γ _) hX
        (type_Prod Σ Γ na A B sA sB (annotated_prod_decl hX) hB)) as relX.
      pose proof (chain_sort_relevance (chain_nil Σ Γ _) hY
        (type_Prod Σ Γ na' A' B' sA' sB' (annotated_prod_decl hY) hB')) as relY.
      rewrite prodrel in relX. rewrite prodrel in relY.
      rewrite <- relX, <- relY. exact rel.
    + exact (typing_wf_sort wfΣ hB').
    + exact (hA, ((cumul_typing wfΣ Γ Conv _ _ _ cA).2, cA)).
    + exact (chain_pbchain Conv (chain_product_codomains hX ch)).
  - rewrite cX cY in c.
    pose proof (cumul_typing wfΣ Γ Conv _ _ _ c) as [tT tU].
    exact (hInj Γ Conv T U r r r wX wY tT tU c).
Qed.

End ChainCollapse.
End AbstractPositivity.
