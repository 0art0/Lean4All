(* Distributed under the terms of the MIT license. *)
(** Joint completeness induction and type comparison steps. Certificate
    induction handles changes of assigned type; normal-form size handles
    recursive children. Context conversion transports declarative agreement. *)
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICConversionBoundary PCUICEquality PCUICAlphaAdmissible
  PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICContextConversionTyp
  PCUICAstUtils PCUICWfUniverses PCUICAnnotatedTypingUnique
  PCUICAnnotatedTypingBoundary PCUICConversionChain PCUICBranchInstantiation PCUICSubstitution
  PCUICSubslet PCUICLiftSubst PCUICRenameDef PCUICSigmaCalculus PCUICAnnotatedSpine PCUICClosed PCUICClosedTyp PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalSound PCUICNormalSoundVariance PCUICNormalComplete PCUICNormalInjectivity
  PCUICNormalRenaming PCUICNormalFormEquality PCUICNormalComparisonSteps
  PCUICNormalStructuralComplete PCUICNormalValueInjectivity PCUICConstructorObserver
  PCUICNormalCertificateRename PCUICWeakeningConv PCUICRenameConv PCUICChainCollapse.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalSound.
From MetaRocq.PCUIC Require PCUICWeakeningEnv.
From Stdlib Require Import ssreflect ssrbool Lia Arith.Wf_nat.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.
Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** The nonrecord coinductive fragment has no case eliminator. Its
    constructor injectivity is a declarative hypothesis at relevant types. *)
Record CoinductiveConstructorInjectivity {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) : Type := {
  coinductive_constructor_arguments :
    forall Γ i k k' u u' args args' md id cd T,
      declared_constructor Σ (i, k) md id cd ->
      isCoFinite md.(ind_finite) = true -> eta_record id = false ->
      is_relevant typing Σ Γ T ->
      convSpec0 typing Σ Γ  (tConstruct i k u args) (tConstruct i k' u' args') T ->
      (k = k') × All2 (fun a b => ∑ A, convSpec0 typing Σ Γ  a b A) args args';
  coinductive_constructor_not_opaque :
    forall Γ i k u args md id cd t T,
      declared_constructor Σ (i, k) md id cd ->
      isCoFinite md.(ind_finite) = true -> eta_record id = false ->
      is_relevant typing Σ Γ T -> declarative_opaque_head Σ Γ t ->
      convSpec0 typing Σ Γ  (tConstruct i k u args) t T -> False
}.

(** Declarative injectivity needed by general comparison: neutral and opaque
    heads, together with constructors of nonrecord coinductive families. *)
Record DeclarativeComparisonInjectivity {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) : Type := {
  comparison_neutral_injectivity : DeclarativeNeutralInjectivity Σ;
  comparison_coinductive_constructor_injectivity : CoinductiveConstructorInjectivity Σ
}.

Arguments comparison_neutral_injectivity {cf gc Σ} _.
Arguments comparison_coinductive_constructor_injectivity {cf gc Σ} _.

Section ComparisonInduction.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).
Context (normalizes : DeepNormalizationIn Σ) (injective : DeepTypeCtorInjStatement Σ).

Lemma declared_constructor_self_elimination {i k md id cd} :
  declared_constructor Σ (i, k) md id cd ->
  is_allowed_ind_elimination id.(ind_kelim) id.(ind_sort) = true.
Proof.
  intro declared.
  pose proof (on_declared_inductive (proj1 declared)).2 as body.
  eapply check_ind_elimination; [|exact (ind_sorts body)].
  intro empty.
  pose proof (All2_length (onConstructors body)) as lengths.
  destruct declared as [_ selected]. cbn in selected.
  rw empty in lengths. destruct id.(ind_ctors); cbn in lengths, selected; [|lia].
  destruct k; discriminate selected.
Qed.

Lemma declared_type_constructor_elimination {i k md id cd} :
  declared_constructor Σ (i, k) md id cd ->
  Sort.to_family id.(ind_sort) = Sort.fType -> id.(ind_kelim) = Some IntoAny.
Proof.
  intros declared predicative.
  pose proof (declared_constructor_self_elimination declared) as allowed.
  destruct id.(ind_sort); cbn in predicative; try discriminate predicative;
    destruct id.(ind_kelim) as [[| |]|]; cbn in allowed; try discriminate allowed; reflexivity.
Qed.

Lemma declared_prop_constructor_elimination {i k md id cd} :
  declared_constructor Σ (i, k) md id cd -> id.(ind_sort) = sProp ->
  is_allowed_ind_elimination id.(ind_kelim) sProp = true.
Proof.
  intros declared prop.
  pose proof (declared_constructor_self_elimination declared) as allowed.
  now rw prop in allowed.
Qed.

Lemma comparison_whne_weakening {Γ Δ t} :
  wf_local Σ (Γ ,,, Δ) -> whne Σ Γ t -> whne Σ (Γ ,,, Δ) (lift0 #|Δ| t).
Proof.
  intros wfExtended neutral.
  assert (shift : nren (Σ := Σ) Γ (Γ ,,, Δ) (rshiftk #|Δ|)).
  { split.
    - split; [exact wfExtended|].
      pose proof (weakening_renaming Γ [] Δ) as ren.
      change (urenaming xpredT Γ (Γ ,,, Δ) (lift_renaming #|Δ| 0)) in ren.
      eapply urenaming_ext; [..|exact ren];
        [reflexivity|exact (lift_renaming_0_rshift #|Δ|)].
    - split; [intros i j same; unfold rshiftk in same; lia|].
      assert (lookup : forall i, nth_error (Γ ,,, Δ) (rshiftk #|Δ| i) = nth_error Γ i).
      { intro i. unfold app_context, rshiftk. rw (nth_error_app_ge Δ Γ (#|Δ| + i) ltac:(lia)).
        f_equal. lia. }
      split.
      + intros i assumption. now rw lookup.
      + intro i. now rw lookup. }
  pose proof (certified_derivation_rename (wfΣ := wfΣ) neutral _ _ shift) as renamed.
  change (whne Σ (Γ ,,, Δ) (rename (rshiftk #|Δ|) t)) in renamed.
  now rw -lift0_rename in renamed.
Qed.
Lemma type_comparison_below_mono {k l} :
  k <= l -> type_comparison_below Σ l -> type_comparison_below Σ k.
Proof.
  intros smaller complete n size Γ Δ A B m s s' R bridge left right converted.
  eapply complete; [lia|exact bridge|exact left|exact right|exact converted].
Qed.

Lemma term_comparison_below_mono {k l} :
  k <= l -> term_comparison_below Σ l -> term_comparison_below Σ k.
Proof.
  intros smaller complete n size Γ Δ t u A B m nA mA s s' T bridge left right converted.
  eapply complete; [lia|exact bridge|exact left|exact right|exact converted].
Qed.

(** A certified type has a canonical type head, a neutral head, or is a
    stuck lift (TO_REVIEW 1.12, note 23). In the inductive case the universe
    instance is the encoding of an instance. *)
Definition certified_type_shape_property (j : normalization_judgment) : Type :=
  match j with
  | nj_type _ _ n _ | nj_type_whnf _ _ n _ =>
      (canonical_type_head n + (neutral_nf n = true)) +
      (∑ s s' n', n = nfUp s s' n')
  | _ => unit
  end.

Lemma certified_type_shape {j} (h : certified_derivation Σ j) :
  certified_type_shape_property j.
Proof.
  induction h; cbn [certified_type_shape_property] in *; try exact tt.
  - exact IHh2.
  - left. left. constructor.
  - left. left. constructor.
  - left. left. constructor.
  - left. left. constructor.
  - left. right. exact (normal_derivation_neutral_nf Σ _ h2).
  - match goal with |- context [nf_up _ _ ?n0] => destruct n0 end; cbn [nf_up];
      first [left; left; constructor|right; do 3 eexists; reflexivity].
Qed.

Lemma deep_type_whnf_whne_certificate {Γ A n s} :
  whne Σ Γ A -> deep_type_whnf Σ Γ A n s ->
  ∑ U S, deep_neutral Σ Γ A n U S.
Proof.
  intros neutral cert. unfold deep_type_whnf in cert. depelim cert.
  - exfalso. exact (deep_whne_not_sort Σ _ _ neutral).
  - exfalso. exact (deep_whne_not_product Σ _ _ _ _ _ _ neutral).
  - exfalso. exact (deep_whne_not_ind Σ _ _ _ _ neutral).
  - exfalso. exact (deep_whne_not_ind Σ _ _ _ _ neutral).
  - do 2 eexists. eassumption.
  - exfalso. exact (deep_whne_not_up Σ _ _ _ _ neutral).
Qed.

(** Context conversion preserves whether a variable is an assumption.
    Convertible definition bodies need not be equal. *)
Lemma normal_ctx_bridge_assumption {Γ Δ i} :
  normal_ctx_bridge Σ Γ Δ ->
  option_map decl_body (nth_error Γ i) = Some None ->
  option_map decl_body (nth_error Δ i) = Some None.
Proof.
  intros [Ξ [[_ [_ [_ shape]]] [data wfΞ]]] variable.
  destruct (nth_error Γ i) as [d|] eqn:lookup; cbn in variable;
    try discriminate.
  destruct (All2_nth_error_Some _ _ shape lookup) as [d' [lookup' same]].
  destruct (All2_nth_error_Some _ _ (normal_ctx_data_eq_sym data) lookup')
    as [d'' [lookup'' [types bodies]]].
  rw lookup''. cbn. rw -bodies. f_equal. apply same.
  now injection variable.
Qed.

(** Declarative comparisons transport under the same telescope extension;
    their typing boundaries supply its well formedness. *)
Lemma normal_ctx_bridge_conv_app {Γ Δ Θ  t u T} :
  normal_ctx_bridge Σ Γ Δ ->
  convSpec0 typing Σ (Δ ,,, Θ)  t u T ->
  convSpec0 typing Σ (Γ ,,, Θ)  t u T.
Proof.
  intros [Ξ [[forward _] [data wfΞ]]] comparison.
  pose proof (typing_wf_local (conv_typing wfΣ _  _ _ _ comparison).1)
    as wfRight.
  pose proof (wf_local_data_eq_app wfΣ Θ data wfΞ wfRight) as wfMiddle.
  assert (extendedData : normal_ctx_data_eq (Δ ,,, Θ) (Ξ ,,, Θ)).
  { unfold app_context. apply All2_app;
      [apply normal_ctx_data_eq_refl|exact data]. }
  pose proof (normal_ctx_data_eq_conv wfΣ extendedData wfMiddle comparison)
    as middleComparison.
  exact (forward.2.2 Θ _ _ _ middleComparison).
Qed.

(** Chains transport under the same telescope extension: each conversion
    step goes through [normal_ctx_bridge_conv_app] and each lift step
    retypes its subject through [normal_ctx_bridge_typing_app]. *)
Lemma normal_ctx_bridge_chain_app {Γ Δ Θ X Z} :
  normal_ctx_bridge Σ Γ Δ ->
  Chain Σ (Δ ,,, Θ) X Z -> Chain Σ (Γ ,,, Θ) X Z.
Proof.
  intros bridge ch.
  pose proof bridge as [Ξ [[_ [_ [wfΓ _]]] [data wfΞ]]].
  induction ch as [X|X Y W [s step] ch IH|X s s' W h w l ch IH|X s s' W h w l ch IH].
  - apply chain_nil.
  - eapply chain_cons; [|exact IH].
    exists s. exact (normal_ctx_bridge_conv_app bridge step).
  - eapply chain_raise; [|exact w|exact l|exact IH].
    exact (normal_ctx_bridge_typing_app wfΣ bridge wfΓ (typing_wf_local h) h).
  - eapply chain_lower; [|exact w|exact l|exact IH].
    exact (normal_ctx_bridge_typing_app wfΣ bridge wfΓ (typing_wf_local h) h).
Qed.

Lemma comparison_conv_ctx_same_extension {Γ Δ} Θ :
  wf_local Σ (Γ ,,, Θ) -> conv_ctx Σ Γ Δ ->
  conv_ctx Σ (Γ ,,, Θ) (Δ ,,, Θ).
Proof.
  induction Θ as [|d Θ IH]; cbn [app_context].
  - intros local converted. exact converted.
  - intros local converted.
    destruct (All_local_env_tip local) as [tail declaration].
    constructor.
    + exact (IH tail converted).
    + exact (conv_decls_refl declaration).
Qed.

Lemma comparison_transport_app {Δ Γ} Θ :
  normal_ctx_transport Σ Δ Γ ->
  normal_ctx_transport Σ (Δ ,,, Θ) (Γ ,,, Θ).
Proof.
  intros [w [t c]]. split; [|split]; intros *; unfold app_context;
    rw !app_assoc; [apply (w (_ ++ _))|apply (t (_ ++ _))|apply (c (_ ++ _))].
Qed.

Lemma normal_ctx_bridge_same_extension {Γ Δ} Θ :
  normal_ctx_bridge Σ Γ Δ -> wf_local Σ (Δ ,,, Θ) ->
  normal_ctx_bridge Σ (Γ ,,, Θ) (Δ ,,, Θ).
Proof.
  intros [Ξ [[forward [backward [wfΓ shape]]] [data wfΞ]]] wfRight.
  pose proof (wf_local_data_eq_app wfΣ Θ data wfΞ wfRight) as wfMiddle.
  pose proof (forward.1 Θ wfMiddle) as wfLeft.
  exists (Ξ ,,, Θ). split.
  - refine (comparison_transport_app Θ forward,
      (comparison_transport_app Θ backward, (wfLeft, _))).
    unfold app_context. apply All2_app; [|exact shape].
    apply All2_refl. intro d. reflexivity.
  - split; [|exact wfMiddle].
    unfold app_context. apply All2_app;
      [apply normal_ctx_data_eq_refl|exact data].
Qed.

Lemma normal_ctx_bridge_wf_local_app_reverse {Γ Δ} Θ :
  normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ ->
  wf_local Σ (Γ ,,, Θ) -> wf_local Σ (Δ ,,, Θ).
Proof.
  intros [Ξ [[_ [[back _] wfΓ]] [data wfΞ]]] wfΔ wfLeft.
  pose proof (back Θ wfLeft) as wfMiddle.
  exact (wf_local_data_eq_app wfΣ Θ (normal_ctx_data_eq_sym data) wfΔ wfMiddle).
Qed.

Lemma normal_ctx_bridge_typing_app_reverse {Γ Δ Θ t T} :
  normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ ->
  typing Σ (Γ ,,, Θ) t T -> typing Σ (Δ ,,, Θ) t T.
Proof.
  intros bridge wfΔ typed.
  pose proof (normal_ctx_bridge_wf_local_app_reverse Θ bridge wfΔ
    (typing_wf_local typed)) as wfRight.
  exact (normal_ctx_bridge_typing_reverse wfΣ
    (normal_ctx_bridge_same_extension Θ bridge wfRight) wfRight typed).
Qed.

(** Changing the ambient context preserves the singleton case's metadata.
    The guard types are then available for normalization in the target. *)
Definition irrelevant_case_data_bridge {Γ Δ ci p c brs}
    (bridge : normal_ctx_bridge Σ Γ Δ) (wfΔ : wf_local Σ Δ)
    (d : irrelevant_case_data Σ Γ ci p c brs) :
    irrelevant_case_data Σ Δ ci p c brs.
Proof.
  refine {| ic_mdecl := ic_mdecl d; ic_idecl := ic_idecl d;
    ic_cdecl := ic_cdecl d; ic_branch := ic_branch d; ic_sort := ic_sort d;
    ic_declared := ic_declared d; ic_relevance := ic_relevance d;
    ic_elimination := ic_elimination d;
    ic_one_constructor := ic_one_constructor d; ic_one_branch := ic_one_branch d |}.
  - exact (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ (ic_scrutinee d)).
  - destruct (ic_irrelevant d) as [s [typed irrelevant]].
    exists s. exact (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ typed, irrelevant).
  - exact (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ (ic_case_typing d)).
  - exact (normal_ctx_bridge_wf_local_app_reverse _ bridge wfΔ (ic_context_wf d)).
  - exact (normal_ctx_bridge_typing_app_reverse bridge wfΔ (ic_left_typing d)).
  - exact (normal_ctx_bridge_typing_app_reverse bridge wfΔ (ic_right_typing d)).
Defined.

Lemma comparison_type_normalization {Γ A s} :
  typing Σ Γ A (tSort s) -> { n : normal_form & deep_type Σ Γ A n s }.
Proof.
  intro typed.
  pose proof (type_Sort Σ Γ s (typing_wf_local typed)
    (typing_wf_sort wfΣ typed)) as sorted.
  destruct (@deep_type_normalization_in cf gc Σ normalizes Γ A (tSort s) (Sort.super s)
    typed sorted) as [nS [n normalized]].
  exists n. exact (deep_normal_sort_type wfΣ normalized).
Qed.

(** A spine's annotation domain agrees with an explicit product domain in
    a type of its head. Product injectivity recovers typing at that domain. *)
Lemma comparison_spine_head_typing {Γ h T a args n A} :
  deep_spine Σ Γ h T (a :: args) n A -> typing Σ Γ h T.
Proof. intro spine. unfold deep_spine in spine. depelim spine. assumption. Qed.

Lemma comparison_spine_product_argument
    {Γ h T na sa sb X Y a args n A} :
  typing Σ Γ h (tProd na sa sb X Y) ->
  deep_spine Σ Γ h T (a :: args) n A ->
  typing Σ Γ a.(aa_arg) X ×
  typing Σ Γ
    (tApp a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) h a.(aa_arg))
    (Y{0 := a.(aa_arg)}).
Proof.
  intros typed spine. unfold deep_spine in spine. depelim spine.
  pose proof (typing_unique wfΣ Γ h (tProd na sa sb X Y)
    (tProd a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod)) typed t0) as types.
  (* The two products are chain related: collapse the chain to a chain of
     the domains and a chain of the substituted codomains
     (TO_REVIEW 1.12, notes 23 and 37). *)
  destruct (chain_product_collapse wfΣ normalizes injective
    (annotated_typing_boundary (wfΣ := wfΣ) typed).π2 types)
    as [domains codomains].
  assert (argument : typing Σ Γ a.(aa_arg) X).
  { pose proof (chain_sym domains) as back.
    exact (type_chain_with_sortings back (chain_target_sortings_of wfΣ back) _
      (deep_normal_soundness Σ _ _ _ _ _ _ spine3)). }
  split; [exact argument|].
  pose proof (chain_sym (codomains _ argument)) as results.
  refine (type_chain_with_sortings results (chain_target_sortings_of wfΣ results) _ _).
  eapply type_App; [| |exact t0|].
  - exact (All_local_env_tip
      (typing_wf_local (deep_type_has_type Σ _ _ _ _ spine2))).2.
  - exact (deep_type_has_type Σ _ _ _ _ spine2).
  - exact (deep_normal_soundness Σ _ _ _ _ _ _ spine3).
Qed.

Lemma comparison_spine_let_head {Γ h na sd b X Y R} :
  typing Σ Γ h (tLetIn na sd b X Y R) -> typing Σ Γ h (Y{0 := b}).
Proof.
  intro t.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) t) as [sT sorted].
  destruct (annotated_let_body sorted) as [declaration body].
  destruct (annotated_typing_boundary body) as [sR resultSorted].
  assert (zeta : convSpec0 typing Σ Γ  (tLetIn na sd b X Y R)
    (Y{0 := b}) (R{0 := b})).
  { eapply conv_zeta; eassumption. }
  pose proof (conversion_retype wfΣ zeta sorted) as converted.
  eapply type_Conv; [exact t| |exact converted].
  exact (conv_typing wfΣ _  _ _ _ converted).2.
Qed.

(** A let-headed incoming type reduces first by zeta, so its reduction to the
    weak-head form a spine step reads continues from the zeta reduct. *)
Lemma comparison_red_type_zeta {Γ na sd b X Y R W s} :
  deep_red_type Σ Γ (tLetIn na sd b X Y R) W s ->
  deep_red_type Σ Γ (Y{0 := b}) W s.
Proof.
  intro red. unfold deep_red_type in red. depelim red.
  match goal with steps : certified_derivation _ (nj_red _ _ _) |- _ => depelim steps end.
  - exfalso.
    match goal with stop : certified_derivation _ (nj_whnf _ _) |- _ => depelim stop end.
    all: try (match goal with ne : certified_derivation _ (nj_whne _ _) |- _ => depelim ne end).
    all: match goal with shape : tLetIn _ _ _ _ _ _ = mkApps _ _ |- _ =>
      pose proof (f_equal head shape) as heads; rw head_mkApps in heads; discriminate heads
    end.
  - match goal with step : certified_derivation _ (nj_step _ _ _) |- _ =>
      pose proof (weak_head_step_unique wfΣ normalizes injective _ _ _ _ step (dn_zeta Σ Γ na sd b X Y R)) as same
    end.
    subst.
    rename t into sorted.
    destruct (annotated_let_body sorted) as [declaration body].
    destruct (annotated_typing_boundary body) as [sR resultSorted].
    assert (zeta : convSpec0 typing Σ Γ  (tLetIn na sd b X Y R)
      (Y{0 := b}) (R{0 := b})).
    { eapply conv_zeta; eassumption. }
    pose proof (converted := conversion_retype wfΣ zeta sorted).
    eapply dn_red_type; [| eassumption | eassumption |].
    + exact (conv_typing wfΣ _  _ _ _ converted).2.
    + eapply conv_Trans; [exact (typing_closed_context (wfΣ := wfΣ) (conv_typing wfΣ _  _ _ _ converted).1)
        |apply conv_Sym; exact converted|eassumption].
Qed.

Lemma comparison_type_zeta {Γ na sd b X Y R n s} :
  deep_type Σ Γ (tLetIn na sd b X Y R) n s -> deep_type Σ Γ (Y{0 := b}) n s.
Proof.
  intro h. unfold deep_type in h. depelim h.
  eapply dn_type_red; [eapply comparison_red_type_zeta; eassumption|eassumption].
Qed.

(** A spine over a let-headed incoming type is also a spine over the zeta
    reduct: each step reads the weak-head form, which the two share. *)
Lemma comparison_spine_zeta {Γ h na sd b X Y R a args n A} :
  deep_spine Σ Γ h (tLetIn na sd b X Y R) (a :: args) n A ->
  typing Σ Γ h (Y{0 := b}) ->
  deep_spine Σ Γ h (Y{0 := b}) (a :: args) n A.
Proof.
  intros spine typed. unfold deep_spine in spine. depelim spine.
  eapply dn_spine_cons with (na' := na') (sA' := sA') (sB' := sB') (A' := A') (B' := B')
    (nA' := nA') (narg' := narg');
    [exact typed|exact t0|exact spine1|exact spine2|exact spine3
    |exact (comparison_red_type_zeta spine4)|exact spine5|exact spine6|exact t1
    |exact spine7|eassumption|exact (comparison_type_zeta spine8)].
Qed.

(** Read a declared product/let telescope while substituting earlier
    arguments. This relation describes syntax alone, independently of the
    application's annotations and of normalization. *)
Inductive instantiated_telescope_argument :
    term -> list app_annot -> nat -> app_annot -> term -> Type :=
| ita_here na sa sb X Y a args :
    instantiated_telescope_argument (tProd na sa sb X Y) (a :: args) 0 a X
| ita_next na sa sb X Y a args k selected A :
    instantiated_telescope_argument (Y{0 := a.(aa_arg)}) args k selected A ->
    instantiated_telescope_argument (tProd na sa sb X Y) (a :: args) (S k) selected A
| ita_let na sd b X Y R args k selected A :
    instantiated_telescope_argument (Y{0 := b}) args k selected A ->
    instantiated_telescope_argument (tLetIn na sd b X Y R) args k selected A
(** The telescope is read through lifts (TO_REVIEW note 57). *)
| ita_up s s' X args k selected A :
    instantiated_telescope_argument X args k selected A ->
    instantiated_telescope_argument (tUp s s' X) args k selected A.
Derive Signature for instantiated_telescope_argument.

Lemma instantiated_telescope_argument_lookup {T args k selected A} :
  instantiated_telescope_argument T args k selected A ->
  nth_error args k = Some selected.
Proof. induction 1; cbn; assumption || reflexivity. Qed.

Lemma comparison_rev_subst_context_lookup (ctx : context) σ k d :
  nth_error (List.rev ctx) k = Some d ->
  nth_error (List.rev (subst_context σ 0 ctx)) k =
    Some (subst_decl σ k d).
Proof.
  intro selected.
  assert (inside : k < #|ctx|).
  { apply nth_error_Some_length in selected. now rw List.length_rev in selected. }
  rw (nth_error_rev_inv (subst_context σ 0 ctx) k (ltac:(rw subst_context_length; exact inside))).
  rw subst_context_length nth_error_subst_context.
  rw -(nth_error_rev_inv ctx k inside).
  rw selected. replace (#|ctx| - S (#|ctx| - S k) + 0)%nat with k by lia.
  reflexivity.
Qed.

Lemma comparison_subst_let σ k b T :
  subst σ k (subst [b] k T) = subst (subst σ 0 b :: σ) k T.
Proof.
  pose proof (distr_subst_rec T [b] σ 0 k) as composed.
  cbn [map length] in composed. rw !Nat.add_0_r in composed.
  rw composed.
  rw (subst_app_simpl [subst σ 0 b] σ k T).
  cbn [length]. now replace (1 + k)%nat with (k + 1)%nat by lia.
Qed.

Lemma comparison_rev_subst_context_lookup_inv (ctx : context) σ k d :
  nth_error (List.rev (subst_context σ 0 ctx)) k = Some d ->
  ∑ original, nth_error (List.rev ctx) k = Some original × d = subst_decl σ k original.
Proof.
  intro selected.
  assert (inside : k < #|ctx|).
  { apply nth_error_Some_length in selected.
    now rw List.length_rev subst_context_length in selected. }
  destruct (nth_error (List.rev ctx) k) as [original|] eqn:lookup.
  - exists original. split; [reflexivity|].
    pose proof (comparison_rev_subst_context_lookup ctx σ k original lookup) as mapped.
    congruence.
  - apply nth_error_None in lookup. rw List.length_rev in lookup. lia.
Qed.

Lemma comparison_smash_subst σ ctx :
  smash_context [] (subst_context σ 0 ctx) = subst_context σ 0 (smash_context [] ctx).
Proof.
  pose proof (smash_context_subst [] σ 0 ctx) as commutes.
  now rw subst_context_nil in commutes.
Qed.

(** A substitution keeps the lifts at the head of a type and the inductive
    under them ([check_one_fix] reads the domain through them). *)
Lemma comparison_strip_up_subst_destInd σ k t x :
  destInd (strip_up t) = Some x -> destInd (strip_up (subst σ k t)) = Some x.
Proof. induction t => //=. Qed.

Lemma comparison_smashed_telescope_inductive T :
  forall σ args k selected d ind u,
  nth_error (List.rev (smash_context [] (decompose_prod_assum_up [] T).1)) k = Some d ->
  nth_error args k = Some selected ->
  destInd (strip_up (subst σ k d.(decl_type))) = Some (ind, u) ->
  ∑ D, instantiated_telescope_argument (subst σ 0 T) args k selected D ×
    destInd (strip_up D) = Some (ind, u).
Proof.
  induction T; intros σ apps slot chosen decl head instance lookup argument domain;
    cbn [decompose_prod_assum_up] in lookup; try (destruct slot; discriminate lookup).
  - destruct (IHT _ _ _ _ _ _ _ lookup argument domain) as [D [next headed]].
    exists D. split; [|exact headed]. cbn [subst]. now apply ita_up.
  - rw decompose_prod_assum_up_ctx in lookup.
    destruct (decompose_prod_assum_up [] T2) as [ctx result] eqn:telescope.
    cbn in lookup. rw smash_context_app_ass List.rev_app_distr in lookup.
    cbn in lookup. destruct apps as [|a apps];
      [rw nth_error_nil in argument; discriminate argument|].
    destruct slot as [|slot]; cbn in argument, lookup.
    + injection argument as <-. injection lookup as <-. cbn in domain.
      eexists. split; [cbn [subst]; constructor|exact domain].
    + assert (nextDomain : destInd (strip_up (subst (a.(aa_arg) :: σ) slot decl.(decl_type))) =
          Some (head, instance)).
      { rw (subst_app_simpl [a.(aa_arg)] σ slot decl.(decl_type)).
        cbn [length]. replace (slot + 1)%nat with (S slot) by lia.
        now apply comparison_strip_up_subst_destInd. }
      destruct (IHT2 _ _ _ _ _ _ _ lookup argument nextDomain) as [D [next headed]].
      exists D. split; [|exact headed]. cbn [subst]. apply ita_next.
      change (instantiated_telescope_argument
        (subst [a.(aa_arg)] 0 (subst σ 1 T2)) apps slot chosen D).
      rw -(subst_app_simpl [a.(aa_arg)] σ 0 T2). exact next.
  - rw decompose_prod_assum_up_ctx in lookup.
    destruct (decompose_prod_assum_up [] T3) as [ctx result] eqn:telescope.
    cbn in lookup. rw smash_context_app_def comparison_smash_subst in lookup.
    destruct (comparison_rev_subst_context_lookup_inv _ _ _ _ lookup)
      as [original [raw same]]. subst decl.
    cbn [subst_decl map_decl] in domain.
    rw comparison_subst_let in domain.
    destruct (IHT3 _ _ _ _ _ _ _ raw argument domain) as [D [next headed]].
    exists D. split; [|exact headed]. cbn [subst]. apply ita_let.
    change (instantiated_telescope_argument
      (subst [subst σ 0 T1] 0 (subst σ 1 T3)) apps slot chosen D).
    rw -(subst_app_simpl [subst σ 0 T1] σ 0 T3). exact next.
Qed.

(** Replaying a certified application along a declared telescope of its
    head recovers typing at the actual substituted domain, not just its
    stored annotation. Only the head's typing follows the telescope: the
    spine itself may read any type of the head, such as the declared type of
    a fixpoint under the lifts of a raise (TO_REVIEW note 37). *)
Theorem comparison_spine_declared_argument {T args k selected A} :
  instantiated_telescope_argument T args k selected A ->
  forall Γ h T' n B, typing Σ Γ h T -> deep_spine Σ Γ h T' args n B ->
  typing Σ Γ selected.(aa_arg) A.
Proof.
  intro path. induction path; intros Γ h T' n B typed spine.
  - exact (comparison_spine_product_argument typed spine).1.
  - pose proof (comparison_spine_product_argument typed spine).2 as next.
    unfold deep_spine in spine. depelim spine.
    match goal with tail : certified_derivation _ (nj_spine _ _ _ _ _ _) |- _ =>
      exact (IHpath _ _ _ _ _ next tail) end.
  - exact (IHpath _ _ _ _ _ (comparison_spine_let_head typed) spine).
  - destruct (annotated_typing_boundary typed) as [sD sorted].
    destruct (inversion_tUp sorted) as (code & target & order).
    exact (IHpath _ _ _ _ _ (type_Lower _ _ _ _ _ _ typed code target order) spine).
Qed.

Definition spine_selected_normal_property (j : normalization_judgment) : Type :=
  match j with
  | nj_spine Γ h T args n B =>
      forall k selected, nth_error args k = Some selected ->
      ∑ nA narg,
        deep_type Σ Γ selected.(aa_dom) nA selected.(aa_sdom) ×
        deep_normal Σ Γ selected.(aa_arg) narg selected.(aa_dom) nA selected.(aa_sdom) ×
        (nf_size nA < nf_size n) × (nf_size narg < nf_size n)
  | _ => unit
  end.

(** The recursive argument's existing domain and term certificates are
    strict children of the spine form, even after retyping its incoming type. *)
Theorem comparison_spine_selected_normal {j} (h : certified_derivation Σ j) :
  spine_selected_normal_property j.
Proof.
  induction h; cbn [spine_selected_normal_property] in *; try exact tt.
  - intros k selected lookup. destruct k; discriminate lookup.
  - intros k selected lookup. destruct k as [|k]; cbn in lookup.
    + injection lookup as <-. exists nA, narg.
      repeat split; try eassumption; cbn [nf_size]; lia.
    + destruct (IHh7 _ _ lookup) as [nA0 [narg0 [domain [argument [domSize argSize]]]]].
      exists nA0, narg0. repeat split; try eassumption; cbn [nf_size]; lia.
Qed.

Lemma comparison_map_option_out_member {D} (choices : list (option D)) values :
  map_option_out choices = Some values ->
  forall k choice, nth_error choices k = Some choice -> { value : D & choice = Some value }.
Proof.
  induction choices as [|choice choices IH] in values |- *;
    cbn; intros success k selected lookup.
  - destruct k; discriminate lookup.
  - destruct choice as [value|]; [|discriminate success].
    destruct (map_option_out choices) as [tail|] eqn:rest; [|discriminate success].
    destruct k as [|k]; cbn in lookup.
    + injection lookup as <-. exists value. reflexivity.
    + exact (IH tail eq_refl k selected lookup).
Qed.

Lemma comparison_wf_fixpoint_selected_checks {defs idx decl mind} :
  wf_fixpoint Σ defs -> nth_error defs idx = Some decl ->
  check_one_fix decl = Some mind ->
  check_recursivity_kind (lookup_env Σ) mind Finite = true ×
  check_no_projections (lookup_env Σ) mind = true.
Proof.
  unfold wf_fixpoint, wf_fixpoint_gen.
  move/andP => [_ guarded] selected checked.
  destruct (map_option_out (map check_one_fix defs)) as [checks|] eqn:valid;
    [|discriminate guarded].
  destruct checks as [|first rest]; [discriminate guarded|].
  move/andP: guarded => [/andP [same finite] nonrecord].
  assert (lookup : nth_error (map check_one_fix defs) idx = Some (check_one_fix decl)).
  { now rw nth_error_map selected. }
  destruct (All2_nth_error_Some idx _ (map_option_Some _ _ _ valid) lookup)
    as [chosen [position value]].
  rw checked in value. injection value as <-.
  assert (first = mind) as ->.
  { destruct idx as [|idx]; cbn in position; [now injection position|].
    pose proof (forallb_nth_error _ _ idx same) as agrees.
    rw position in agrees. cbn in agrees. now apply ReflectEq.eqb_eq. }
  split; assumption.
Qed.

Lemma comparison_check_one_fix_domain {decl argument ind u} :
  nth_error (List.rev (smash_context [] (decompose_prod_assum_up [] decl.(dtype)).1))
    decl.(rarg) = Some argument ->
  destInd (strip_up argument.(decl_type)) = Some (ind, u) ->
  check_one_fix decl = Some ind.(inductive_mind).
Proof.
  intros lookup domain. destruct decl as [name ty body recursive sort].
  cbn [check_one_fix].
  destruct (decompose_prod_assum_up [] ty) as [ctx result] eqn:telescope.
  cbn in lookup. rw telescope in lookup. cbn in lookup |- *.
  rw lookup domain. destruct ind. reflexivity.
Qed.

Lemma comparison_fixpoint_inductive_checks {ind md id} :
  declared_inductive Σ ind md id ->
  check_recursivity_kind (lookup_env Σ) ind.(inductive_mind) Finite = true ->
  check_no_projections (lookup_env Σ) ind.(inductive_mind) = true ->
  md.(ind_finite) = Finite × eta_record id = false ×
  is_allowed_ind_elimination id.(ind_kelim) sSProp = true.
Proof.
  intros declared finite nonrecord.
  unshelve eapply declared_inductive_to_gen in declared; tea.
  destruct declared as [lookup body].
  unfold check_recursivity_kind in finite. rw lookup in finite.
  move/andP: finite => [kind completed].
  apply ReflectEq.eqb_eq in kind.
  unfold check_no_projections in nonrecord. rw lookup in nonrecord.
  pose proof (forallb_nth_error _ _ ind.(inductive_ind) completed) as elimination.
  rw body in elimination. cbn in elimination.
  pose proof (forallb_nth_error _ _ ind.(inductive_ind) nonrecord) as noEta.
  rw body in noEta. cbn in noEta. apply negb_true_iff in noEta.
  repeat split; assumption.
Qed.

(** The guard checker selects an assumption whose type is a syntactic
    inductive type under lifts in the smashed declared telescope. *)
Lemma comparison_wf_fixpoint_domain {defs idx decl} :
  wf_fixpoint Σ defs -> nth_error defs idx = Some decl ->
  ∑ argument ind u,
    nth_error (List.rev (smash_context [] (decompose_prod_assum_up [] decl.(dtype)).1))
      decl.(rarg) = Some argument ×
    destInd (strip_up argument.(decl_type)) = Some (ind, u).
Proof.
  unfold wf_fixpoint, wf_fixpoint_gen.
  move/andP => [_ guarded] selected.
  destruct (map_option_out (map check_one_fix defs)) as [checks|] eqn:checksValid;
    [|discriminate guarded].
  assert (lookup : nth_error (map check_one_fix defs) idx = Some (check_one_fix decl)).
  { now rw nth_error_map selected. }
  destruct (comparison_map_option_out_member _ _ checksValid _ _ lookup) as [mind checked].
  destruct decl as [name ty body recursive sort].
  cbn [check_one_fix] in checked. cbn.
  destruct (decompose_prod_assum_up [] ty) as [ctx result] eqn:telescope.
  cbn in checked |- *.
  destruct (nth_error (List.rev (smash_context [] ctx)) recursive)
    as [argument|] eqn:domain; [|discriminate checked].
  destruct (destInd (strip_up argument.(decl_type))) as [[ind u]|] eqn:inductive;
    [|discriminate checked].
  exists argument, ind, u. split; [reflexivity|exact inductive].
Qed.

(** The guard's lookup and the application lookup select the same domain
    after products are instantiated and local definitions are unfolded. *)
Theorem comparison_wf_fixpoint_argument_path {defs idx decl args selected} :
  wf_fixpoint Σ defs -> nth_error defs idx = Some decl ->
  nth_error args decl.(rarg) = Some selected ->
  ∑ ind u D, instantiated_telescope_argument decl.(dtype) args decl.(rarg)
    selected D × destInd (strip_up D) = Some (ind, u) ×
    check_recursivity_kind (lookup_env Σ) ind.(inductive_mind) Finite = true ×
    check_no_projections (lookup_env Σ) ind.(inductive_mind) = true.
Proof.
  intros guarded definition argument.
  destruct (comparison_wf_fixpoint_domain guarded definition)
    as [domain [ind [u [lookup inductive]]]].
  assert (substituted : destInd (strip_up (subst [] decl.(rarg) domain.(decl_type))) =
    Some (ind, u)).
  { now rw subst_empty inductive. }
  destruct (comparison_smashed_telescope_inductive decl.(dtype) [] args decl.(rarg)
    selected domain ind u lookup argument substituted) as [actual [path headed]].
  rw subst_empty in path.
  pose proof (comparison_check_one_fix_domain lookup inductive) as checked.
  destruct (comparison_wf_fixpoint_selected_checks guarded definition checked)
    as [finite nonrecord].
  exists ind, u, actual. exact (path, (headed, (finite, nonrecord))).
Qed.

(** A term typed at a lift of [A] is typed at [A] ([type_Lower]). *)
Lemma comparison_typing_strip_up {Γ t D} :
  typing Σ Γ t D -> typing Σ Γ t (strip_up D).
Proof.
  induction D in t |- *; intros typed; cbn [strip_up]; try exact typed.
  apply IHD.
  destruct (annotated_typing_boundary typed) as [sD sorted].
  destruct (inversion_tUp sorted) as (code & target & order).
  exact (type_Lower _ _ _ _ _ _ typed code target order).
Qed.

(** A certified application supplies typing for the recursive argument at
    the guard's declared inductive domain, regardless of its stored domain. *)
Theorem comparison_wf_fixpoint_argument_typing {defs idx decl Γ args selected n B} :
  wf_fixpoint Σ defs -> nth_error defs idx = Some decl ->
  nth_error args decl.(rarg) = Some selected ->
  deep_spine Σ Γ (tFix defs idx) decl.(dtype) args n B ->
  ∑ ind u params, typing Σ Γ selected.(aa_arg) (tInd ind u params) ×
    check_recursivity_kind (lookup_env Σ) ind.(inductive_mind) Finite = true ×
    check_no_projections (lookup_env Σ) ind.(inductive_mind) = true.
Proof.
  intros guarded definition argument spine.
  destruct (comparison_wf_fixpoint_argument_path guarded definition argument)
    as [ind [u [D [path [headed [finite nonrecord]]]]]].
  destruct args as [|a rest]; [rw nth_error_nil in argument; discriminate argument|].
  pose proof (comparison_spine_head_typing spine) as head.
  pose proof (comparison_typing_strip_up
    (comparison_spine_declared_argument path _ _ _ _ _ head spine)) as typed.
  destruct (strip_up D) eqn:stripped; cbn [destInd] in headed; try discriminate headed.
  noconf headed. eexists _, _, _. exact (typed, (finite, nonrecord)).
Qed.

(** The arguments of a typed inductive type have normal forms against its
    telescope: normalize the type, which reduces to itself. *)
Lemma comparison_ind_args_normalization {Γ i u args md id s} :
  declared_inductive Σ i md id -> typing Σ Γ (tInd i u args) (tSort s) ->
  { n : normal_form & deep_args Σ Γ args (List.rev (ind_telescope md id u)) n }.
Proof.
  intros hd ht.
  destruct (comparison_type_normalization ht) as [m hm].
  destruct (deep_type_reduction_certificate Σ Γ _ m s hm) as [B [hr hw]].
  assert (eB : B = tInd i u args).
  { unfold deep_red_type in hr. depelim hr.
    match goal with h : certified_derivation Σ (nj_red _ _ _) |- _ => depelim h end.
    - reflexivity.
    - match goal with h : certified_derivation Σ (nj_step _ _ _) |- _ =>
        pose proof (step_not_value_former _ _ _ h) as hv; discriminate hv end. }
  subst B. unfold deep_type_whnf in hw. depelim hw.
  all: try (match goal with h : certified_derivation Σ (nj_whne _ _) |- _ =>
         pose proof (whne_not_value_former _ _ h) as hv; discriminate hv end).
  all: assert (mdecl = md /\ idecl = id) as [-> ->]
    by (pose proof d as hg; pose proof hd as hg';
        unshelve eapply declared_inductive_to_gen in hg; tea;
        unshelve eapply declared_inductive_to_gen in hg'; tea;
        pose proof (declared_inductive_inj hg hg'); intuition congruence).
  all: eexists; eassumption.
Qed.

(** The guard's two forms are strict children of the case form. Comparing
    each with its target-context normalization preserves a negative test. *)
Theorem irrelevant_case_whne_bridge
    {bound Γ Δ ci p c brs nl nr}
    (d : irrelevant_case_data Σ Γ ci p c brs) :
  type_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ ->
  deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort) ->
  deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort) ->
  normal_case_guard Σ (ic_cdecl d) nl nr = false -> nf_size nl < bound -> nf_size nr < bound ->
  whne Σ Δ (tCase ci p c brs).
Proof.
  intros types bridge wfΔ left right unequal smallerLeft smallerRight.
  pose (d' := irrelevant_case_data_bridge bridge wfΔ d).
  destruct (comparison_type_normalization (ic_left_typing d')) as [ml left'].
  destruct (comparison_type_normalization (ic_right_typing d')) as [mr right'].
  pose proof (normal_ctx_bridge_same_extension
    (case_branch_result ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_branch) d.(ic_cdecl)).1
    bridge (ic_context_wf d')) as extended.
  assert (leftEqual : normal_form_eqb Σ nl ml = true).
  { eapply types; [exact smallerLeft|exact extended|exact left|exact left'|].
    apply conv_spec_refl. exact (ic_left_typing d). }
  assert (rightEqual : normal_form_eqb Σ nr mr = true).
  { eapply types; [exact smallerRight|exact extended|exact right|exact right'|].
    apply conv_spec_refl. exact (ic_right_typing d). }
  destruct (annotated_typing_boundary (ic_scrutinee d')) as [s0 hI].
  destruct (comparison_ind_args_normalization (ic_declared d') hI) as [nparams hargs].
  eapply (dn_whne_case_irrel Σ Δ ci p c brs d' ml mr nparams);
    [exact left'|exact right'| |exact hargs].
  unfold normal_case_guard in *.
  rw -(normal_form_eqb_compat Σ nl ml nr mr leftEqual rightEqual).
  exact unequal.
Qed.

Lemma normal_ctx_bridge_declarative_agreement {Γ Δ t u} :
  normal_ctx_bridge Σ Γ Δ -> declarative_neutral_agree Σ Δ t u ->
  declarative_neutral_agree Σ Γ t u.
Proof.
  intros bridge agreement.
  induction agreement as [i|c u u' instances|
    na na' sa sa' sb sb' A A' B B' f g a b binders domainSort codomainSort
      domains codomains functions arguments headAgreement IH|
    ci p p' c c' brs brs' typs indices md id declared sorts predicate scrutinee branches|
    p u u' args args' s s' c c' md id cd pd declared sorts instances parameters
      scrutinees headAgreement IH|
    defs defs' idx blocks|defs defs' idx blocks|p p' prims].
  - constructor.
  - constructor. assumption.
  - eapply dna_app; try eassumption.
    + change (Chain Σ (Γ ,,, []) A A').
      exact (normal_ctx_bridge_chain_app (Θ := []) bridge domains).
    + change (Chain Σ (Γ ,,, [vass na sa A]) B B').
      exact (normal_ctx_bridge_chain_app (Θ := [vass na sa A]) bridge codomains).
    + exact (normal_ctx_bridge_conv wfΣ bridge functions).
    + exact (normal_ctx_bridge_conv wfΣ bridge arguments).
  - eapply dna_case; try eassumption.
    + destruct predicate as [parameters [instances [contexts returns]]].
      split.
      * eapply conv_ctx_inst_impl; [exact parameters|].
        intros x y T comparison. exact (normal_ctx_bridge_conv wfΣ bridge comparison).
      * exact (instances, (contexts, normal_ctx_bridge_chain_app bridge returns)).
    + exact (normal_ctx_bridge_conv wfΣ bridge scrutinee).
    + eapply All3_impl; [exact branches|].
      intros br br' T [contexts bodies].
      exact (contexts, normal_ctx_bridge_conv_app bridge bodies).
  - eapply dna_proj; try eassumption.
    + eapply conv_ctx_inst_impl; [exact parameters|].
      intros x y T comparison. exact (normal_ctx_bridge_conv wfΣ bridge comparison).
    + exact (normal_ctx_bridge_conv wfΣ bridge scrutinees).
  - apply dna_fix. eapply All2_impl; [exact blocks|].
    intros d d' [types [bodies rest]].
    exact ((normal_ctx_bridge_chain_app (Θ := []) bridge types : Chain Σ Γ _ _),
      (normal_ctx_bridge_conv_app bridge bodies, rest)).
  - apply dna_cofix. eapply All2_impl; [exact blocks|].
    intros d d' [types [bodies rest]].
    exact ((normal_ctx_bridge_chain_app (Θ := []) bridge types : Chain Σ Γ _ _),
      (normal_ctx_bridge_conv_app bridge bodies, rest)).
  - apply dna_prim. destruct prims as [i|f|st|a a' hu hty hdef hvals].
    1-3: constructor.
    constructor.
    + exact hu.
    + exact (normal_ctx_bridge_conv wfΣ bridge hty).
    + exact (normal_ctx_bridge_conv wfΣ bridge hdef).
    + eapply All2_impl; [exact hvals|]. intros x y h. exact (normal_ctx_bridge_conv wfΣ bridge h).
Qed.

(** * Types assigned to constant spines

    A neutral derivation of [mkApps (tConst c u) args] types the spine by
    instantiating the declared type along the arguments; [dn_neutral_red]
    may weak head reduce the type at any point. The relation records such a
    path from a starting type: each argument consumes a product reached by
    weak head reduction. *)
Inductive whred_instantiate (Γ : context) : term -> list app_annot -> term -> Type :=
| wi_nil ty T : whred Σ Γ ty T -> whred_instantiate Γ ty [] T
| wi_cons ty na sA sB A B a args T :
    whred Σ Γ ty (tProd na sA sB A B) ->
    whred_instantiate Γ (B {0 := a.(aa_arg)}) args T ->
    whred_instantiate Γ ty (a :: args) T.
Derive Signature for whred_instantiate.

Lemma whred_instantiate_red {Γ ty args T T'} :
  whred_instantiate Γ ty args T -> whred Σ Γ T T' -> whred_instantiate Γ ty args T'.
Proof.
  intros h hr. induction h.
  - apply wi_nil. exact (whred_trans w hr).
  - exact (wi_cons _ _ _ _ _ _ _ _ _ _ w (IHh hr)).
Qed.

Lemma whred_instantiate_snoc {Γ ty args T na sA sB A B a} :
  whred_instantiate Γ ty args T -> T = tProd na sA sB A B ->
  whred_instantiate Γ ty (args ++ [a]) (B {0 := a.(aa_arg)}).
Proof.
  intro h. revert na sA sB A B. induction h; intros na' sA' sB' A' B' ->.
  - cbn. exact (wi_cons _ _ _ _ _ _ _ _ _ _ w (wi_nil _ _ _ (dn_red_refl _ _ _))).
  - cbn. exact (wi_cons _ _ _ _ _ _ _ _ _ _ w (IHh _ _ _ _ _ eq_refl)).
Qed.

Definition constant_spine_type_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral Γ t _ T _ =>
      forall c u args, t = mkApps (tConst c u) args ->
      ∑ decl T', declared_constant Σ c decl ×
        whred_instantiate Γ decl.(cst_type)@[u] args T' ×
        (* a lowering (note 44) reads [tUp _ _ (tInd ..)] at [tInd ..] *)
        ((T' = T) + (∑ s0 s1 i ui ia, (T' = tUp s0 s1 (tInd i ui ia)) × (T = tInd i ui ia)))
  | _ => unit
  end.

Lemma certified_constant_spine_type {j} (h : certified_derivation Σ j) :
  constant_spine_type_property j.
Proof.
  induction h; cbn [constant_spine_type_property] in *; try exact tt.
  all: intros cq uq argsq hargs.
  all: try (apply (f_equal head) in hargs; rw ?head_mkApps in hargs; cbn in hargs; discriminate hargs).
  - change (mkApps (tConst c u) [] = mkApps (tConst cq uq) argsq) in hargs.
    apply mkApps_notApp_inj in hargs as [he <-]; [|reflexivity|reflexivity]. noconf he.
    exists decl, (cst_type decl)@[u]. split; [assumption|]. split; [apply wi_nil; apply dn_red_refl|left; reflexivity].
  - destruct argsq as [|x argsq _] using rev_ind; [discriminate hargs|].
    rw mkApps_app in hargs. cbn in hargs. unfold mkApp in hargs. noconf hargs.
    destruct (IHh2 cq uq argsq eq_refl) as [decl [T' [hd [hw [eT0|(? & ? & ? & ? & ? & _ & eT)]]]]];
      [|discriminate eT].
    subst T'. exists decl. eexists. split; [exact hd|].
    split; [exact (whred_instantiate_snoc hw eq_refl)|left; reflexivity].
  - destruct (IHh cq uq argsq hargs) as [decl [T' [hd [hw [eT0|(? & ? & ? & ? & ? & _ & eT)]]]]];
      [|discriminate eT].
    subst T'. exists decl. eexists. split; [exact hd|]. split; [exact hw|].
    right. do 5 eexists. split; reflexivity.
  - destruct (IHh1 cq uq argsq hargs) as [decl [T' [hd [hw [eT|(s0 & s1 & i0 & ui0 & ia0 & e0 & eT)]]]]].
    + subst T'. exists decl. eexists. split; [exact hd|]. split; [|left; reflexivity].
      eapply whred_instantiate_red; [exact hw|]. depelim h2. assumption.
    + subst. exists decl. eexists. split; [exact hd|]. split; [exact hw|].
      depelim h2. apply red_from_value_former in h2_1; [|reflexivity]. subst.
      right. do 5 eexists. split; reflexivity.
Qed.

(** The declared type of a quotient eliminator is the schema, and the
    schema's quotient former is a declared constant of kind [QuotType]. *)
Lemma quot_eliminator_schema {c decl k} :
  declared_constant Σ c decl -> decl.(cst_quot) = Some k ->
  match k with QuotLift | QuotInd => True | _ => False end ->
  ∑ quot mk eq declq, declared_constant Σ quot declq × declq.(cst_quot) = Some QuotType
    × decl.(cst_type) = quot_type quot mk eq k.
Proof.
  intros d hk hkind.
  unshelve eapply declared_constant_to_gen in d; tea.
  destruct (lookup_on_global_env wfΣ d) as [Σ' [wfΣ' [ext [_ hq]]]].
  destruct hq as [hq]. unfold on_quot_decl in hq. rw hk in hq. destruct hq as [_ [_ [hs hn]]].
  unfold quot_schema in hs.
  assert (look : forall q dq, lookup_env Σ' q = Some (ConstantDecl dq) -> declared_constant Σ q dq).
  { intros q dq lq. apply declared_constant_from_gen.
    exact (PCUICWeakeningEnv.extends_lookup Σ' Σ q _ wfΣ
      ltac:(now apply extends_decls_extends, strictly_extends_decls_extends_decls) lq). }
  destruct k; try contradiction; destruct hn as [hquot _]; unfold quot_name_kind in hquot.
  all: destruct (Retroknowledge.retro_quot _) as [quot|]; [|contradiction].
  all: destruct (Retroknowledge.retro_quot_mk _) as [mk|]; [|discriminate hs].
  all: destruct (Retroknowledge.retro_eq _) as [eq|]; [|discriminate hs].
  all: destruct (lookup_env Σ'.1 quot) as [[declq|]|] eqn:lq; try contradiction.
  all: exists quot, mk, eq, declq; split; [exact (look _ _ lq)|split; [exact hquot|congruence]].
Qed.

Lemma quot_type_app2_whne Γ q ι declq na sA sB A B x na' sA' sB' A' B' y :
  declared_constant Σ q declq -> declq.(cst_quot) = Some QuotType ->
  whne Σ Γ (tApp na' sA' sB' A' B' (tApp na sA sB A B (tConst q ι) x) y).
Proof.
  intros d hq.
  exact (quot_spine_whne wfΣ Γ q ι declq QuotType
    [mk_app_annot na sA sB A B x; mk_app_annot na' sA' sB' A' B' y] d hq I).
Qed.

Lemma quot_lift_spine_domain Γ lift u decl n1 n2 n3 n4 n5 n na sA sB A B s :
  declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
  deep_neutral Σ Γ (mkApps (tConst lift u) [n1; n2; n3; n4; n5]) n (tProd na sA sB A B) s ->
  whne Σ Γ A × Sort.is_sprop sA = false.
Proof.
  intros d hk h.
  destruct (certified_constant_spine_type h _ _ _ eq_refl)
    as [decl' [T' [d' [hw [->|(? & ? & ? & ? & ? & _ & e)]]]]]; [|discriminate e].
  rw (declared_constant_unique wfΣ d d') in hw.
  destruct (quot_eliminator_schema d hk I) as [quot [mk [eq [declq [dq [hq hty]]]]]].
  rw hty in hw. unfold quot_type in hw. cbn in hw.
  depelim hw. apply red_from_value_former in w; [|reflexivity]. noconf w. cbn in hw.
  depelim hw. apply red_from_value_former in w; [|reflexivity]. noconf w. cbn in hw.
  depelim hw. apply red_from_value_former in w; [|reflexivity]. noconf w. cbn in hw.
  depelim hw. apply red_from_value_former in w; [|reflexivity]. noconf w. cbn in hw.
  depelim hw. apply red_from_value_former in w; [|reflexivity]. noconf w. cbn in hw.
  depelim hw. apply red_from_value_former in w; [|reflexivity]. noconf w.
  split; [|reflexivity].
  eapply quot_type_app2_whne; [exact dq|exact hq].
Qed.


Lemma quot_ind_spine_domain Γ ind u decl n1 n2 n3 n4 n na sA sB A B s :
  declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
  deep_neutral Σ Γ (mkApps (tConst ind u) [n1; n2; n3; n4]) n (tProd na sA sB A B) s ->
  whne Σ Γ A × Sort.is_sprop sA = false.
Proof.
  intros d hk h.
  destruct (certified_constant_spine_type h _ _ _ eq_refl)
    as [decl' [T' [d' [hw [->|(? & ? & ? & ? & ? & _ & e)]]]]]; [|discriminate e].
  rw (declared_constant_unique wfΣ d d') in hw.
  destruct (quot_eliminator_schema d hk I) as [quot [mk [eq [declq [dq [hq hty]]]]]].
  rw hty in hw. unfold quot_type in hw. cbn in hw.
  depelim hw. apply red_from_value_former in w; [|reflexivity]. noconf w. cbn in hw.
  depelim hw. apply red_from_value_former in w; [|reflexivity]. noconf w. cbn in hw.
  depelim hw. apply red_from_value_former in w; [|reflexivity]. noconf w. cbn in hw.
  depelim hw. apply red_from_value_former in w; [|reflexivity]. noconf w. cbn in hw.
  depelim hw. apply red_from_value_former in w; [|reflexivity]. noconf w.
  split; [|reflexivity].
  eapply quot_type_app2_whne; [exact dq|exact hq].
Qed.

(** A quotient eliminator head is a constant spine of the matching length. *)
Lemma quot_eliminator_headb_inv f :
  quot_eliminator_headb Σ f = true ->
  ∑ c u decl, declared_constant Σ c decl ×
    ((∑ n1 n2 n3 n4 n5, f = mkApps (tConst c u) [n1; n2; n3; n4; n5]
        × decl.(cst_quot) = Some QuotLift)
     + (∑ n1 n2 n3 n4, f = mkApps (tConst c u) [n1; n2; n3; n4]
        × decl.(cst_quot) = Some QuotInd)).
Proof.
  unfold quot_eliminator_headb. destruct (decompose_app f) as [h args] eqn:df.
  apply decompose_app_inv in df. subst f.
  unfold quot_kind_of. destruct h; try discriminate.
  destruct (lookup_constant Σ k) as [decl|] eqn:hl; [|discriminate].
  destruct (cst_quot decl) as [[]|] eqn:hq; try discriminate.
  all: intro hlen; apply Nat.eqb_eq in hlen.
  all: exists k, ui, decl; split;
    [apply declared_constant_from_gen; exact (lookup_constant_declared_gen hl)|].
  - left. destruct args as [|n1 [|n2 [|n3 [|n4 [|n5 [|n6 args]]]]]];
      try (cbn in hlen; discriminate hlen).
    exists n1, n2, n3, n4, n5. split; [reflexivity|exact hq].
  - right. destruct args as [|n1 [|n2 [|n3 [|n4 [|n5 args]]]]];
      try (cbn in hlen; discriminate hlen).
    exists n1, n2, n3, n4. split; [reflexivity|exact hq].
Qed.

(** The matched argument of a quotient eliminator blocks it: [Quot.lift]
    is stuck unless the argument is a [Quot.mk] spine, [Quot.ind] unless it
    is a principal [Quot.mk] spine (TO_REVIEW 1.12, note 8). *)
Definition quot_eliminator_stuckb (f a : term) : bool :=
  let '(h, _) := decompose_app f in
  match quot_kind_of Σ h with
  | Some QuotLift => quot_mk_spineb Σ a
  | _ => quot_mk_principal_spineb Σ a
  end.

Lemma quot_eliminator_stuckb_lift {c u decl} l a :
  declared_constant Σ c decl -> decl.(cst_quot) = Some QuotLift ->
  quot_eliminator_stuckb (mkApps (tConst c u) l) a = quot_mk_spineb Σ a.
Proof.
  intros d hk. unfold quot_eliminator_stuckb.
  rw decompose_app_mkApps; [reflexivity|].
  rw (quot_kind_of_declared wfΣ d) hk. reflexivity.
Qed.

Lemma quot_eliminator_stuckb_ind {c u decl} l a :
  declared_constant Σ c decl -> decl.(cst_quot) = Some QuotInd ->
  quot_eliminator_stuckb (mkApps (tConst c u) l) a = quot_mk_principal_spineb Σ a.
Proof.
  intros d hk. unfold quot_eliminator_stuckb.
  rw decompose_app_mkApps; [reflexivity|].
  rw (quot_kind_of_declared wfΣ d) hk. reflexivity.
Qed.

Lemma quot_eliminator_stuckb_lift_false {c u decl} l a :
  declared_constant Σ c decl -> decl.(cst_quot) = Some QuotLift ->
  quot_mk_spineb Σ a = false ->
  quot_eliminator_stuckb (mkApps (tConst c u) l) a = false.
Proof. intros d hk e. now rw (quot_eliminator_stuckb_lift l a d hk). Qed.

Lemma quot_eliminator_stuckb_ind_false {c u decl} l a :
  declared_constant Σ c decl -> decl.(cst_quot) = Some QuotInd ->
  quot_mk_principal_spineb Σ a = false ->
  quot_eliminator_stuckb (mkApps (tConst c u) l) a = false.
Proof. intros d hk e. now rw (quot_eliminator_stuckb_ind l a d hk). Qed.

(** An application of a quotient eliminator to its matched argument is
    neutral when that argument is neutral and blocks the eliminator. *)
Lemma quot_eliminator_whne_stuck Γ f na sA sB A B a :
  quot_eliminator_headb Σ f = true ->
  whne Σ Γ a -> quot_eliminator_stuckb f a = false ->
  whne Σ Γ (tApp na sA sB A B f a).
Proof.
  intros hf ha hmk.
  destruct (quot_eliminator_headb_inv f hf)
    as [c [u [decl [d [[n1 [n2 [n3 [n4 [n5 [ef hk]]]]]]|[n1 [n2 [n3 [n4 [ef hk]]]]]]]]]]; subst f.
  - rw (quot_eliminator_stuckb_lift _ _ d hk) in hmk.
    exact (dn_whne_quot_lift_stuck Σ Γ c u decl n1 n2 n3 n4 n5
      (mk_app_annot na sA sB A B a) d hk ha hmk).
  - rw (quot_eliminator_stuckb_ind _ _ d hk) in hmk.
    exact (dn_whne_quot_ind_stuck Σ Γ c u decl n1 n2 n3 n4
      (mk_app_annot na sA sB A B a) d hk ha hmk).
Qed.

(** Inversion of neutrality at a quotient eliminator application. *)
Lemma quot_eliminator_app_whne_inv Γ f na sA sB A B a :
  whne Σ Γ (tApp na sA sB A B f a) -> quot_eliminator_headb Σ f = true ->
  (whne Σ Γ a × quot_eliminator_stuckb f a = false)
  + (∑ Tq, typing Σ Γ a Tq × is_irrelevant typing Σ Γ Tq).
Proof.
  intros h hf. unfold whne in h. depelim h.
  1: congruence.
  all: try (apply (f_equal head) in H;
    rw head_mkApps (head_tapp (mk_app_annot na sA sB A B a) f) in H;
    unfold quot_eliminator_headb in hf; unfold head in H;
    destruct (decompose_app f) as [hd l]; cbn in H; subst hd; discriminate hf).
  all: try (left; split; [assumption|];
    first [apply (quot_eliminator_stuckb_lift_false [n1; n2; n3; n4; n5] _ d e)
          |apply (quot_eliminator_stuckb_ind_false [n1; n2; n3; n4] _ d e)];
    assumption).
  all: right; eexists; split; eassumption.
Qed.

Lemma relevant_sort_not_sprop (s : sort) : relevance_of_sort s = Relevant -> Sort.is_sprop s = false.
Proof. intro h. destruct s; cbn in *; try reflexivity; discriminate h. Qed.


Lemma compared_sort_relevant (s s' : sort) :
  eq_sort Σ  s s' -> Sort.is_sprop s = false -> relevance_of_sort s' = Relevant.
Proof.
  intros h hs. pose proof (compare_sort_relevance  _ _ h) as r.
  destruct s, s'; cbn in *; try reflexivity; try discriminate; congruence.
Qed.

(** The matched argument of a typed quotient eliminator application has a
    type whose weak head normal form is neutral up to one outer lift, at a
    relevant sort: the eliminator's domain is a [Quot] spine, related to the
    stored domain by a chain (TO_REVIEW note 37). *)
Lemma eliminator_argument_domain_whne Γ f na sA sB A B na' sA' sB' A' B' nf S nA :
  quot_eliminator_headb Σ f = true ->
  convSpec0 typing Σ Γ  (tProd na' sA' sB' A' B') (tProd na sA sB A B)
    (tSort (Sort.sort_of_product sA sB)) ->
  deep_neutral Σ Γ f nf (tProd na' sA' sB' A' B') S ->
  deep_type Σ Γ A nA sA ->
  ∑ A0, whred Σ Γ A A0 × whnf Σ Γ A0 × whne Σ Γ (lift_core A0) ×
    relevance_of_sort sA = Relevant.
Proof.
  intros eliminator converted headCert domainCert.
  assert (domain : whne Σ Γ A' × Sort.is_sprop sA' = false).
  { destruct (quot_eliminator_headb_inv f eliminator)
      as [c [u [decl [d [[n1 [n2 [n3 [n4 [n5 [ef hk]]]]]]|[n1 [n2 [n3 [n4 [ef hk]]]]]]]]]]; subst f.
    - exact (quot_lift_spine_domain Γ c u decl n1 n2 n3 n4 n5 _ _ _ _ _ _ _ d hk headCert).
    - exact (quot_ind_spine_domain Γ c u decl n1 n2 n3 n4 _ _ _ _ _ _ _ d hk headCert). }
  destruct domain as [opaque' relevant'].
  destruct (conv_typing wfΣ _  _ _ _ converted) as [sortedLeft sortedRight].
  destruct (type_ctor_inj_product_injective injective Γ na' na sA' sA sB' sB A' A B' B _ _ _
    sortedLeft sortedRight converted) as [_ [sorts [_ [_ [_ [domains _]]]]]].
  destruct (deep_type_reduction_certificate Σ Γ A nA sA domainCert) as [A0 [redA headA]].
  pose proof (deep_type_red_whnf redA) as whnfA0.
  assert (reduced : whred Σ Γ A A0 × convSpec0 typing Σ Γ  A A0 (tSort sA)).
  { unfold deep_red_type in redA. depelim redA. split; assumption. }
  destruct reduced as [redA' convA].
  pose proof (annotated_prod_decl sortedLeft) as declLeft.
  pose proof (chain_trans domains (chain_cons (existT _ sA convA) (chain_nil _ _ _)))
    as toA0.
  pose proof (chain_lagree wfΣ normalizes injective (PCUICConversionBoundary.conv_boundary_vass_typ declLeft)
    (dn_whnf_ne Σ Γ A' opaque') whnfA0 toA0) as la.
  exists A0. split; [exact redA'|]. split; [exact whnfA0|].
  split; [|destruct sA'; cbn in relevant', sorts |- *; try discriminate;
    rewrite <- sorts; reflexivity].
  destruct la as [na1 sA1 sB1 A1 B1 na2 sA2 sB2 A2 B2 hd hcod|T U r pT pU c
    |T U i u u' args args' md id v eT eU hdV hvV hcV hargsV].
  { exfalso. exact (deep_whne_not_product Σ _ _ _ _ _ _ opaque'). }
  2:{ exfalso. rewrite (whne_core opaque') in eT. subst T.
      exact (deep_whne_not_ind Σ _ _ _ _ opaque'). }
  rewrite (whne_core opaque') in c.
  assert (whnfCore : whnf Σ Γ (lift_core U)).
  { destruct U; try exact whnfA0. exact (certified_whnf_up_body Σ Γ _ _ _ whnfA0).1. }
  pose proof (injective Γ  T (lift_core U) r r r (dn_whnf_ne Σ Γ T opaque') whnfCore
    (conv_typing wfΣ _  _ _ _ c).1 (conv_typing wfΣ _  _ _ _ c).2 c) as agreement.
  depelim agreement.
  - exfalso. exact (deep_whne_not_sort Σ _ _ opaque').
  - exfalso. exact (deep_whne_not_product Σ _ _ _ _ _ _ opaque').
  - exfalso. exact (deep_whne_not_ind Σ _ _ _ _ opaque').
  - assumption.
  - exfalso. exact (deep_whne_not_up Σ _ _ _ _ opaque').
  - exfalso. match goal with h : lift_pair _ _ _ _ |- _ => depelim h end.
    all: first [exact (deep_whne_not_ind Σ _ _ _ _ opaque')
               |exact (deep_whne_not_up Σ _ _ _ _ opaque')].
Qed.

(** These neutral spines have no reduction guards. Their domains, arguments,
    and projection parameters may have arbitrary normal forms. *)
Inductive unguarded_neutral_form : normal_form -> Type :=
| unf_rel i : unguarded_neutral_form (nfRel i)
| unf_const c u :
    match quot_kind_of Σ (tConst c u) with
    | Some QuotLift | Some QuotInd => False | _ => True end ->
    unguarded_neutral_form (nfConst c (normal_instance u))
| unf_app r sa sb nf nA nB na :
    unguarded_neutral_form nf ->
    unguarded_neutral_form (nfApp r sa sb nf nA nB na)
| unf_proj p u pars s nc :
    unguarded_neutral_form nc ->
    unguarded_neutral_form (nfProj p u pars s nc).
Derive Signature for unguarded_neutral_form.

Lemma unguarded_neutral_not_fix {n} :
  unguarded_neutral_form n ->
  forall Γ t A s, deep_neutral Σ Γ t n A s -> isFixApp t = false.
Proof.
  intro shape. induction shape;
    intros Γ t A sort cert.
  - pose proof (normal_derivation_neutral_atom Σ _ cert (tRel i) eq_refl) as <-.
    reflexivity.
  - assert (atom : normal_atom (nfConst c (normal_instance u)) = Some (tConst c u)).
    { cbn [normal_atom]. now rw read_normal_instance_encode. }
    pose proof (normal_derivation_neutral_atom Σ _ cert _ atom) as <-.
    reflexivity.
  - destruct (normal_derivation_neutral_app_inv cert)
      as (na0 & X & Y & f & a & S0 & Tf & node & relevance & binder
        & function & headCert & domain & codomain & argument).
    subst t. unfold isFixApp, PCUICAstUtils.head, decompose_app.
    cbn [decompose_app_rec]. rw fst_decompose_app_rec.
    eapply IHshape. exact headCert.
  - destruct (normal_derivation_neutral_proj_inv cert)
      as (u0 & params & c & md & id & cd & pd & sr & nI & nfield & Tc & src
        & node & instance & declared & npars & recordType & parameters
        & scrutineeType & scrutinee & fieldType & fieldSort).
    subst t. reflexivity.
Qed.

(** Unguarded spines are not headed by a quotient eliminator. *)
Lemma unguarded_neutral_plain_head {n} :
  unguarded_neutral_form n ->
  forall Γ t A s, deep_neutral Σ Γ t n A s ->
    match quot_kind_of Σ (head t) with
    | Some QuotLift | Some QuotInd => False | _ => True end.
Proof.
  intro shape. induction shape; intros Γ t A sort cert.
  - pose proof (normal_derivation_neutral_atom Σ _ cert (tRel i) eq_refl) as <-. exact I.
  - assert (atom : normal_atom (nfConst c (normal_instance u)) = Some (tConst c u)).
    { cbn [normal_atom]. now rw read_normal_instance_encode. }
    pose proof (normal_derivation_neutral_atom Σ _ cert _ atom) as <-. cbn. assumption.
  - destruct (normal_derivation_neutral_app_inv cert)
      as (na0 & X & Y & f & a & S0 & Tf & node & relevance & binder
        & function & headCert & domain & codomain & argument).
    subst t. rw (head_tapp (mk_app_annot na0 sa sb X Y a) f).
    eapply IHshape. exact headCert.
  - destruct (normal_derivation_neutral_proj_inv cert)
      as (u0 & params & c & md & id & cd & pd & sr & nI & nfield & Tc & src
        & node & instance & declared & npars & recordType & parameters
        & scrutineeType & scrutinee & fieldType & fieldSort).
    subst t. exact I.
Qed.

Lemma plain_head_not_eliminator t :
  match quot_kind_of Σ (head t) with
  | Some QuotLift | Some QuotInd => False | _ => True end ->
  quot_eliminator_headb Σ t = false.
Proof.
  unfold quot_eliminator_headb, head. intro plain.
  destruct (decompose_app t) as [h l]. cbn in plain.
  destruct (quot_kind_of Σ h) as [[]|]; try reflexivity; contradiction.
Qed.

Lemma unguarded_neutral_whne_bridge {n} :
  unguarded_neutral_form n ->
  forall Γ Δ t A s, normal_ctx_bridge Σ Γ Δ ->
    deep_neutral Σ Γ t n A s -> whne Σ Δ t.
Proof.
  intro shape. induction shape; intros Γ Δ t A sort bridge cert.
  - pose proof (normal_derivation_neutral_atom Σ _ cert (tRel i) eq_refl) as <-.
    pose proof (normal_derivation_neutral_whne wfΣ cert) as opaque.
    unfold whne in opaque. depelim opaque.
    { apply dn_whne_rel. exact (normal_ctx_bridge_assumption bridge e). }
    all: match goal with H : _ = mkApps _ _ |- _ =>
      destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
    end.
  - assert (atom : normal_atom (nfConst c (normal_instance u)) = Some (tConst c u)).
    { cbn [normal_atom]. now rw read_normal_instance_encode. }
    pose proof (normal_derivation_neutral_atom Σ _ cert _ atom) as <-.
    pose proof (normal_derivation_neutral_whne wfΣ cert) as opaque.
    unfold whne in opaque. depelim opaque.
    { eapply dn_whne_const; eassumption. }
    all: match goal with H : _ = mkApps _ _ |- _ =>
      destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
    end.
  - destruct (normal_derivation_neutral_app_inv cert)
      as (na0 & X & Y & f & a & S0 & Tf & node & relevance & binder
        & function & headCert & domain & codomain & argument).
    subst t. eapply dn_whne_app.
    + eapply IHshape; [exact bridge|exact headCert].
    + exact (unguarded_neutral_not_fix shape _ _ _ _ headCert).
    + exact (plain_head_not_eliminator _ (unguarded_neutral_plain_head shape _ _ _ _ headCert)).
  - destruct (normal_derivation_neutral_proj_inv cert)
      as (u0 & params & c & md & id & cd & pd & sr & nI & nfield & Tc & src
        & node & instance & declared & npars & recordType & parameters
        & scrutineeType & scrutinee & fieldType & fieldSort).
    subst t. apply dn_whne_proj.
    eapply IHshape; [exact bridge|exact scrutinee].
Qed.

(** These spines retain opacity in the target context. Head injectivity
    there supplies agreement, which transports back to the source context. *)
Theorem unguarded_type_comparison_step
    (heads : DeclarativeNeutralInjectivity Σ) {bound Γ Δ A B n m s s' R} :
  neutral_comparison_below Σ (S bound) -> unguarded_neutral_form n ->
  normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A n s -> deep_type Σ Δ B m s' ->
  convSpec0 typing Σ Γ  A B (tSort R) -> nf_size n <= bound ->
  normal_form_eqb Σ n m = true.
Proof.
  intros neutrals shape bridge left right converted smaller.
  assert (neutralForm : neutral_nf n = true) by (destruct shape; reflexivity).
  destruct (deep_type_reduction_certificate Σ Γ A n s left)
    as [A0 [redLeft headLeft]].
  destruct (deep_type_reduction_certificate Σ Δ B m s' right)
    as [B0 [redRight headRight]].
  pose proof (deep_type_reduct_conversion wfΣ bridge redLeft redRight converted)
    as headConverted.
  destruct (deep_type_whnf_neutral_inv Γ A0 n s neutralForm headLeft)
    as [sn [U leftNeutral]].
  pose proof (unguarded_neutral_whne_bridge shape _ _ _ _ _ bridge leftNeutral)
    as leftWhneΔ.
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ right)) as wfΔ.
  pose proof (normal_ctx_bridge_conv_reverse wfΣ bridge wfΔ headConverted)
    as headConvertedΔ.
  pose proof (injective Δ  A0 B0 s s' s
    (dn_whnf_ne Σ Δ A0 leftWhneΔ) (deep_type_red_whnf redRight)
    (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ
      (normal_derivation_type_sorting Σ _ headLeft))
    (normal_derivation_type_sorting Σ _ headRight) headConvertedΔ) as agreement.
  depelim agreement.
  - exfalso. exact (deep_whne_not_sort Σ _ _ leftWhneΔ).
  - exfalso. exact (deep_whne_not_product Σ _ _ _ _ _ _ leftWhneΔ).
  - exfalso. exact (deep_whne_not_ind Σ _ _ _ _ leftWhneΔ).
  - pose proof (declarative_neutral_injectivity heads Δ A0 B0 (tSort s)
      (dpt_sort Σ Δ s) leftWhneΔ w0 headConvertedΔ) as agreementΔ.
    destruct (deep_type_whnf_whne_certificate w0 headRight)
      as [sm [V rightNeutral]].
    eapply neutrals.
    + lia.
    + exact bridge.
    + exact leftNeutral.
    + exact rightNeutral.
    + exact (normal_ctx_bridge_declarative_agreement bridge agreementΔ).
  - exfalso. exact (deep_whne_not_up Σ _ _ _ _ leftWhneΔ).
  - exfalso. match goal with h : lift_pair _ _ _ _ |- _ => depelim h end.
    all: first [exact (deep_whne_not_ind Σ _ _ _ _ leftWhneΔ)
               |exact (deep_whne_not_up Σ _ _ _ _ leftWhneΔ)].
Qed.

Lemma comparison_typed_ind_declared {Γ i u params T} :
  typing Σ Γ (tInd i u params) T ->
  ∑ md id, declared_inductive Σ i md id.
Proof.
  intro typed.
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.typing_principal typed)
    as [A [head [principal chain]]].
  depelim head. exists mdecl, idecl. exact d.
Qed.

Lemma comparison_whne_red_identity {Γ t t'} :
  whne Σ Γ t -> whred Σ Γ t t' -> t' = t.
Proof.
  intros neutral reduced.
  unfold whred in reduced. depelim reduced; [reflexivity|].
  exfalso. exact (deep_whnf_nostep wfΣ normalizes injective
    (dn_whnf_ne Σ Γ t neutral) reduced1).
Qed.

(** Ruling C (TO_REVIEW 1.12, note 23): a stuck lift over an inductive is
    a weak head normal form, so the assigned type is inductive only up to
    its lift core. *)
Lemma comparison_assigned_inductive_head {Γ t A s i u params} :
  typing Σ Γ t A -> typing Σ Γ t (tInd i u params) ->
  typing Σ Γ A (tSort s) -> whnf Σ Γ A ->
  ∑ u' params', lift_core A = tInd i u' params'.
Proof.
  intros assigned inductive sorted head.
  destruct (annotated_typing_boundary inductive) as [r sortInd].
  pose proof (typing_unique wfΣ Γ t _ _ inductive assigned) as chain.
  pose proof (chain_lagree wfΣ normalizes injective sortInd
    (dn_whnf_ind Σ Γ i u params) head chain) as agree.
  depelim agree.
  2:{ match goal with e : lift_core A = tInd _ _ _ |- _ => rewrite e end.
      match goal with e : lift_core (tInd _ _ _) = tInd _ _ _ |- _ =>
        cbn [lift_core] in e; noconf e end.
      do 2 eexists. reflexivity. }
  pose proof (c) as converted. cbn [lift_core] in converted.
  assert (coreHead : whnf Σ Γ (lift_core A)).
  { destruct A; cbn [lift_core]; try exact head.
    exact (certified_whnf_up_body Σ Γ _ _ _ head).1. }
  destruct (conv_typing wfΣ _  _ _ _ converted) as [sortedInd sortedCore].
  destruct (type_ctor_inj_ind_left injective Γ  i u params (lift_core A) r0 r0 r0
    (dn_whnf_ind Σ Γ i u params) coreHead sortedInd sortedCore converted)
    as [[u' [params' [md [id [same rest]]]]]
       |(u' & params' & md & id & v & _ & _ & _ & _ & _ & _ & [same|(sb & s1 & same)])].
  - exists u', params'. exact same.
  - exists u', params'. exact same.
  - exfalso. pose proof (whnf_lift_core head).2 as notUp.
    rewrite same in notUp. discriminate notUp.
Qed.

Lemma comparison_relevant_ind_normal_sort {Γ t A n nA s i u params md id} :
  declared_inductive Σ i md id -> id.(ind_relevance) = Relevant ->
  typing Σ Γ t (tInd i u params) -> deep_normal Σ Γ t n A nA s ->
  Sort.is_sprop s = false.
Proof.
  intros declared relevant typed normal.
  destruct (annotated_typing_boundary typed) as [r sorted].
  destruct (PCUICComputationalNormalSound.ComputationalSoundness.annotated_ind_is_relevant
    wfΣ declared relevant sorted) as [r' [sorted' [relevance]]].
  pose proof (chain_sort_indices wfΣ normalizes injective
    (typing_unique wfΣ Γ t _ _ typed (deep_normal_soundness Σ _ _ _ _ _ _ normal))
    sorted' (deep_type_has_type Σ _ _ _ _ (deep_normal_boundary Σ _ _ _ _ _ _ normal)))
    as sorts.
  rw relevance in sorts.
  destruct s; cbn in sorts |- *; try reflexivity; discriminate.
Qed.
(** A stuck argument at a relevant nonrecord inductive retains its weak head.
    Normalizations at other assigned types are tracked by the same induction. *)
Definition inductive_argument_whne_bridge (Γ : context) (t : term) (n : normal_form) : Type :=
  forall bound, type_comparison_below Σ bound ->
  forall Δ, normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ ->
  forall i u params md id, declared_inductive Σ i md id ->
  id.(ind_relevance) = Relevant -> eta_record id = false ->
  typing Σ Γ t (tInd i u params) -> whne Σ Γ t -> nf_size n <= bound -> whne Σ Δ t.

(** Arguments of quotient eliminators are typed at a quotient, a neutral
    type at a relevant sort. Neutral forms transport at such types. *)
Definition neutral_argument_whne_bridge (Γ : context) (t : term) (n : normal_form)
    (A : term) (s : sort) : Type :=
  forall bound, type_comparison_below Σ bound ->
  forall Δ, normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ ->
  forall A0, whred Σ Γ A A0 -> whnf Σ Γ A0 -> whne Σ Γ (lift_core A0) ->
  Sort.is_sprop s = false ->
  whne Σ Γ t -> nf_size n <= bound -> whne Σ Δ t.

Definition neutral_whne_bridge_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral Γ t n A s =>
      forall bound, type_comparison_below Σ bound ->
      forall Δ, normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ ->
      nf_size n <= bound -> whne Σ Δ t
  | nj_normal Γ t n A nA s | nj_normal_whnf Γ t n A nA s =>
      inductive_argument_whne_bridge Γ t n × neutral_argument_whne_bridge Γ t n A s
  | nj_spine Γ h T args n A =>
      forall k selected, nth_error args k = Some selected ->
        inductive_argument_whne_bridge Γ selected.(aa_arg) n
  | _ => unit
  end.

(** Guard forms and recursive arguments are smaller than their enclosing
    neutral form. Fixpoint transport reads the declared recursive domain. *)
Theorem certified_neutral_whne_bridge {j} (h : certified_derivation Σ j) :
  neutral_whne_bridge_property j.
Proof.
  induction h; cbn [neutral_whne_bridge_property inductive_argument_whne_bridge] in *;
    try exact tt.

  - split.
    + intros bound types Δ bridge wfΔ i u params md id declared relevant nonrecord typed opaque smaller.
      pose proof (comparison_whne_red_identity opaque (deep_red_term_parts h2).1) as <-.
      exact ((fst IHh3) bound types Δ bridge wfΔ i u params md id declared relevant nonrecord typed opaque smaller).
    + intros bound types Δ bridge wfΔ A0 redA whnfA0 opaqueA sprop opaque smaller.
      pose proof (comparison_whne_red_identity opaque (deep_red_term_parts h2).1) as <-.
      assert (reduced : whred Σ Γ A A' × whnf Σ Γ A').
      { unfold deep_red_type in h1. depelim h1. split; assumption. }
      destruct reduced as [redA' whnfA'].
      pose proof (red_whnf_unique (weak_head_step_unique wfΣ normalizes injective)
        (fun Γ t u => deep_whnf_nostep wfΣ normalizes injective)
        Γ A A0 A' redA whnfA0 redA' whnfA') as <-.
      exact ((snd IHh3) bound types Δ bridge wfΔ A0 (dn_red_refl Σ Γ A0) whnfA0 opaqueA sprop opaque smaller).

  - split.
    + intros bound types Δ bridge wfΔ i u params md id declared relevant nonrecord typed opaque smaller.
      pose proof (comparison_relevant_ind_normal_sort declared relevant typed
        (dn_normal_proof Σ Γ t A nA t0 h)) as impossible.
      discriminate impossible.
    + intros bound types Δ bridge wfΔ A0 redA whnfA0 opaqueA sprop opaque smaller.
      discriminate sprop.

  - split.
    + intros bound types Δ bridge wfΔ i u params md id declared relevant nonrecord typed opaque smaller.
      exfalso. exact (deep_whne_not_sort Σ _ _ opaque).
    + intros bound types Δ bridge wfΔ A0 redA whnfA0 opaqueA sprop opaque smaller.
      exfalso. exact (deep_whne_not_sort Σ _ _ opaque).

  - split.
    + intros bound types Δ bridge wfΔ i u params md id declared relevant nonrecord typed opaque smaller.
      exfalso. exact (deep_whne_not_product Σ _ _ _ _ _ _ opaque).
    + intros bound types Δ bridge wfΔ A0 redA whnfA0 opaqueA sprop opaque smaller.
      exfalso. exact (deep_whne_not_product Σ _ _ _ _ _ _ opaque).

  - split.
    + intros bound types Δ bridge wfΔ i u params md id declared relevant nonrecord typed opaque smaller.
      destruct (comparison_assigned_inductive_head t typed t0 (dn_whnf_prod Σ Γ na sA sB A B))
        as [u' [params' impossible]]. cbn [lift_core] in impossible. discriminate impossible.
    + intros bound types Δ bridge wfΔ A0 redA whnfA0 opaqueA sprop opaque smaller.
      exfalso. apply red_from_value_former in redA; [|reflexivity]. subst A0.
      exact (deep_whne_not_product Σ _ _ _ _ _ _ opaqueA).

  - split.
    + intros bound types Δ bridge wfΔ j u' params md id declared relevant nonrecord typed opaque smaller.
      exfalso. exact (deep_whne_not_ind Σ _ _ _ _ opaque).
    + intros bound types Δ bridge wfΔ A0 redA whnfA0 opaqueA sprop opaque smaller.
      exfalso. exact (deep_whne_not_ind Σ _ _ _ _ opaque).

  - split.
    + intros bound types Δ bridge wfΔ j u' params md id declared relevant nonrecord typed opaque smaller.
      exfalso. exact (deep_whne_not_ind Σ _ _ _ _ opaque).
    + intros bound types Δ bridge wfΔ A0 redA whnfA0 opaqueA sprop opaque smaller.
      exfalso. exact (deep_whne_not_ind Σ _ _ _ _ opaque).

  - split.
    + intros bound types Δ bridge wfΔ j u' pars md id declared relevant nonrecord typed opaque smaller.
      exfalso. pose proof (whne_not_value_former _ _ opaque) as impossible. discriminate impossible.
    + intros bound types Δ bridge wfΔ A0 redA whnfA0 opaqueA sprop opaque smaller.
      exfalso. pose proof (whne_not_value_former _ _ opaque) as impossible. discriminate impossible.

  - split.
    + intros bound types Δ bridge wfΔ j u' pars md id declared relevant nonrecord typed opaque smaller.
      exfalso. pose proof (whne_not_value_former _ _ opaque) as impossible. discriminate impossible.
    + intros bound types Δ bridge wfΔ A0 redA whnfA0 opaqueA sprop opaque smaller.
      exfalso. pose proof (whne_not_value_former _ _ opaque) as impossible. discriminate impossible.

  - split.
    + intros bound types Δ bridge wfΔ j u' pars md id declared relevant nonrecord typed opaque smaller.
      exfalso. pose proof (whne_not_value_former _ _ opaque) as impossible. discriminate impossible.
    + intros bound types Δ bridge wfΔ A0 redA whnfA0 opaqueA sprop opaque smaller.
      exfalso. pose proof (whne_not_value_former _ _ opaque) as impossible. discriminate impossible.

  - split.
    + intros bound types Δ bridge wfΔ j u' pars md id declared relevant nonrecord typed opaque smaller.
      exfalso. pose proof (whne_not_value_former _ _ opaque) as impossible. discriminate impossible.
    + intros bound types Δ bridge wfΔ A0 redA whnfA0 opaqueA sprop opaque smaller.
      exfalso. pose proof (whne_not_value_former _ _ opaque) as impossible. discriminate impossible.

  - split.
    + intros bound types Δ bridge wfΔ j u' pars md id declared relevant nonrecord typed opaque smaller.
      exfalso. pose proof (whne_not_value_former _ _ opaque) as impossible. discriminate impossible.
    + intros bound types Δ bridge wfΔ A0 redA whnfA0 opaqueA sprop opaque smaller.
      exfalso. pose proof (whne_not_value_former _ _ opaque) as impossible. discriminate impossible.

  - split.
    + intros bound types Δ bridge wfΔ j u' pars md id declared relevant nonrecord typed opaque smaller.
      exfalso. pose proof (whne_not_value_former _ _ opaque) as impossible. discriminate impossible.
    + intros bound types Δ bridge wfΔ A0 redA whnfA0 opaqueA sprop opaque smaller.
      exfalso. pose proof (whne_not_value_former _ _ opaque) as impossible. discriminate impossible.

  - split.
    + intros bound types Δ bridge wfΔ i u' pars md id declared relevant nonrecord typed opaque smaller.
      destruct (comparison_assigned_inductive_head t0 typed
        (normal_derivation_type_sorting Σ _ h1) (dn_whnf_ind Σ Γ ind u params))
        as [v [params' same]]. cbn [lift_core] in same. noconf same.
      pose proof (proj1 d) as recordDeclared.
      unshelve eapply declared_inductive_to_gen in recordDeclared, declared; tea.
      destruct (declared_inductive_inj recordDeclared declared) as [<- <-].
      congruence.
    + intros bound types Δ bridge wfΔ A0 redA whnfA0 opaqueA sprop opaque smaller.
      exfalso. apply red_from_value_former in redA; [|reflexivity]. subst A0.
      exact (deep_whne_not_ind Σ _ _ _ _ opaqueA).

  - split.
    + intros bound types Δ bridge wfΔ j u' pars md id declared relevant nonrecord typed opaque smaller.
      exfalso. exact (whne_not_mkApps_cofix _ _ _ _ opaque).
    + intros bound types Δ bridge wfΔ A0 redA whnfA0 opaqueA sprop opaque smaller.
      exfalso. exact (whne_not_mkApps_cofix _ _ _ _ opaque).

  - split.
    + intros bound types Δ bridge wfΔ i u params md id declared relevant nonrecord typed opaque smaller.
      exact (IHh2 bound types Δ bridge wfΔ smaller).
    + intros bound types Δ bridge wfΔ A0 redA whnfA0 opaqueA sprop opaque smaller.
      exact (IHh2 bound types Δ bridge wfΔ smaller).

  - intros bound types Δ bridge wfΔ smaller.
    eapply (unguarded_neutral_whne_bridge (unf_rel i)); [exact bridge|].
    eapply dn_neutral_rel; eassumption.
  - intros bound types Δ bridge wfΔ smaller.
    match goal with opaque : certified_derivation _ (nj_whne _ (tConst _ _)) |- _ =>
      unfold whne; depelim opaque end.
    { eapply dn_whne_const; eassumption. }
    all: match goal with H : _ = mkApps _ _ |- _ =>
      destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
    end.
  - intros bound types Δ bridge wfΔ smaller.
    destruct (quot_eliminator_headb Σ f) eqn:eliminator.
    2:{ eapply dn_whne_app; [|eassumption|exact eliminator].
        eapply IHh2; try eassumption. cbn [nf_size] in smaller. lia. }
    destruct (eliminator_argument_domain_whne Γ f na sA sB A B na' sA' sB' A' B' nf S nA
      eliminator ltac:(eassumption) h2 h3) as [A0 [redA [whnfA0 [opaqueA relevant]]]].
    destruct (quot_eliminator_app_whne_inv Γ f na sA sB A B a h1 eliminator)
      as [[opaque notMk]|[Tq [argTq irrelevant]]].
    2:{ exfalso.
        exact (term_relevance_unique wfΣ normalizes injective
          (normal_derivation_typing Σ _ h5) argTq
          (sA; (normal_derivation_type_sorting Σ _ h3, box relevant)) irrelevant). }
    apply (quot_eliminator_whne_stuck Δ f na sA sB A B a eliminator); [|exact notMk].
    eapply (snd IHh5); try eassumption.
    + exact (relevant_sort_not_sprop sA relevant).
    + cbn [nf_size] in smaller. lia.
  - intros bound types Δ bridge wfΔ smaller.
    apply dn_whne_proj.
    eapply IHh4; try eassumption. cbn [nf_size] in smaller. lia.
  - intros bound types Δ bridge wfΔ smaller.
    eapply dn_whne_case; [eassumption|eassumption| |].
    + exact (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ t0).
    + eapply IHh7; try eassumption. cbn [nf_size] in smaller. lia.
  - intros bound types Δ bridge wfΔ smaller.
    eapply (irrelevant_case_whne_bridge); try eassumption;
      cbn [nf_size] in smaller; lia.
  - intros bound types Δ bridge wfΔ smaller.
    eapply dn_whne_case_empty; try eassumption; try reflexivity.
    exact (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ t0).
  - intros bound types Δ bridge wfΔ smaller.
    depelim h1; try head_absurd.
    + apply (f_equal head) in H.
      rw head_mkApps (head_tapp (mk_app_annot na sA sB A0 B a2) f0) in H.
      unfold isFixApp in e0. rw -H in e0. discriminate e0.
    + apply (f_equal head) in H. rw head_mkApps in H. cbn in H. noconf H.
      unfold unfold_fix in e0. rw e in e0. discriminate e0.
    + apply mkApps_notApp_inj in H as [same argsSame]; [|reflexivity|reflexivity].
      noconf same. subst args0.
      eapply dn_whne_fix_short; eassumption.
    + apply mkApps_notApp_inj in H as [same argsSame]; [|reflexivity|reflexivity].
      noconf same. subst args0.
      assert (narg = decl.(rarg)) as ->.
      { unfold unfold_fix in e0. rw e in e0. congruence. }
      rw nth_error_map in e1.
      destruct (nth_error args decl.(rarg)) as [selected|] eqn:selectedLookup;
        [|discriminate e1]. cbn in e1. noconf e1.
      destruct (comparison_wf_fixpoint_argument_typing
        i e selectedLookup h3) as [ind [u [params [argTyped [finite nonrecord]]]]].
      destruct (annotated_typing_boundary argTyped) as [argSort argSorted].
      destruct (comparison_typed_ind_declared argSorted) as [md [id declared]].
      destruct (comparison_fixpoint_inductive_checks declared finite nonrecord)
        as [kind [noEta completed]].
      destruct id.(ind_relevance) eqn:relevant.
      * eapply dn_whne_fix_stuck; [exact e0| |].
        -- now rw nth_error_map selectedLookup.
        -- eapply (IHh3 _ _ selectedLookup bound types Δ bridge wfΔ
             ind u params md id declared relevant noEta argTyped h1).
           cbn [nf_size] in smaller. lia.
      * eapply dn_whne_fix_irrel; [exact e0|exact selectedLookup| |].
        -- exact (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ argTyped).
        -- exact (PCUICComputationalNormalSound.ComputationalSoundness.annotated_ind_is_irrelevant
             wfΣ declared relevant (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ argSorted)).
    + apply mkApps_notApp_inj in H as [same argsSame]; [|reflexivity|reflexivity].
      noconf same. subst args0.
      eapply dn_whne_fix_irrel; [exact e0|exact e1| |].
      * exact (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ t1).
      * destruct i0 as [sarg [sorted irrelevant]]. exists sarg.
        exact (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ sorted, irrelevant).
  - exact IHh.
  - exact IHh1.
  - intros k selected lookup. destruct k; discriminate lookup.
  - intros k selected lookup bound types Δ bridge wfΔ i u params md id declared
      relevant nonrecord typed opaque smaller.
    destruct k as [|k]; cbn in lookup.
    + injection lookup as <-.
      eapply (fst IHh3); try eassumption. cbn [nf_size] in smaller. lia.
    + eapply (IHh7 _ _ lookup); try eassumption. cbn [nf_size] in smaller. lia.
  - (* A stuck lift is never neutral. *)
    split.
    + intros bound types Δ bridge wfΔ i u params md id declared relevant nonrecord typed opaque smaller.
      exfalso. exact (certified_whne_not_up Σ Γ _ _ _ opaque).
    + intros bound types Δ bridge wfΔ A0 redA whnfA0 opaqueA sprop opaque smaller.
      exfalso. exact (certified_whne_not_up Σ Γ _ _ _ opaque).
  - (* A term at a stuck lift transports as at the lifted type; the stuck
       lift itself has no neutral reduct. *)
    split.
    + intros bound types Δ bridge wfΔ i u params md id declared relevant nonrecord typed opaque smaller.
      match goal with IH : inductive_argument_whne_bridge _ _ _ × _ |- _ =>
        eapply (fst IH); try eassumption end;
        try (cbn [nf_size] in smaller; lia).
    + intros bound types Δ bridge wfΔ A0 redA whnfA0 opaqueA sprop opaque smaller.
      unfold whred in redA. depelim redA.
      * (* The stuck lift is its own weak head form; its body is the neutral
           type the term is normalized at (TO_REVIEW note 37). *)
        cbn [lift_core] in opaqueA.
        assert (inner : Sort.is_sprop s = false).
        { match goal with
          | l : leq_sort _ s s', e : normal_sort_eqb _ ?S s' = true |- _ =>
              destruct s; try reflexivity; exfalso;
              pose proof (relevance_irrelevant_sprop s' (eq_sym (leq_relevance_eq l))) as ->;
              pose proof (normal_sort_eqb_relevance _ _ _ e) as r;
              destruct S; cbn in r, sprop; discriminate
          end. }
        match goal with IH : inductive_argument_whne_bridge _ _ _ × _ |- _ =>
          eapply (snd IH) with (A0 := A); try eassumption end.
        all: try apply dn_red_refl.
        all: try exact (certified_whnf_up_body Σ Γ _ _ _ whnfA0).1.
        all: try exact smaller.
        all: try (cbn [nf_size] in smaller; lia).
        all: rewrite (whne_core opaqueA); exact opaqueA.
      * exfalso. match goal with
          step : certified_derivation _ (nj_step _ (tUp _ _ _) _) |- _ =>
          first [ match goal with stuck : certified_derivation _ (nj_whnf _ (tUp _ _ _)) |- _ =>
                    exact (deep_whnf_nostep wfΣ normalizes injective stuck step) end
                | match goal with stuck : whnf _ _ (tUp _ _ _) |- _ =>
                    exact (deep_whnf_nostep wfΣ normalizes injective stuck step) end ] end.
Qed.


(** Completeness of the lift erasing comparison below a bound, as the
    size bounded instance of [chain_el_comparison_complete_in]: the whnf
    oracle is the neutral bridge and the comparison oracle is the strict
    completeness below the bound (TO_REVIEW 1.12, notes 20 and 23). *)
Lemma el_comparison_below_of_type bound :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  el_comparison_below Σ bound.
Proof.
  intros types terms n smaller.
  refine (chain_el_comparison_complete_in wfΣ normalizes injective
    (fun n => nf_size n < bound) _ _ _ _ _ n smaller).
  - intros s s' n0 h. cbn [nf_size] in h. lia.
  - intros r sa sb nA nB h. cbn [nf_size] in h. split; lia.
  - intros Γ Δ A n0 s h core bridge wfΔ cert.
    unfold deep_type_whnf in cert. depelim cert;
      cbn [nf_el_core] in core; try discriminate core.
    + apply dn_whnf_sort.
    + apply dn_whnf_ind.
    + apply dn_whnf_ne.
      match goal with H : certified_derivation Σ (nj_neutral _ _ _ _ _) |- _ =>
        exact (certified_neutral_whne_bridge H bound types Δ bridge wfΔ ltac:(lia)) end.
    + exfalso. destruct nA; cbn [nf_up nf_el_core] in core; discriminate core.
  - intros Γ Δ A B n0 m s s' R h core bridge hA hB conv.
    exact (types n0 h Γ Δ A B m s s' R bridge hA hB conv).
  - (* a node of a cumulative block: the chain comparison of its mask and
       arguments (TO_REVIEW note 134) *)
    intros i s0 mi ma h below Γ Δ A B m s s' bridge wfΔ whA whB hA hB ch.
    refine (indV_el_comparison_step wfΣ normalizes injective _ _ Γ Δ A B m s s'
      bridge wfΔ whB hA hB ch).
    + intros n' small. exact (below n' small ltac:(lia)).
    + intros n' small. exact (terms n' ltac:(lia)).
Qed.

(** All neutral heads compare across context bridges, including fixpoints
    and singleton SProp cases. *)
Theorem neutral_type_comparison_step
    (heads : DeclarativeNeutralInjectivity Σ) {bound Γ Δ A B n m s s' R} :
  type_comparison_below Σ bound -> neutral_comparison_below Σ (S bound) ->
  neutral_nf n = true ->
  normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A n s -> deep_type Σ Δ B m s' ->
  convSpec0 typing Σ Γ  A B (tSort R) -> nf_size n <= bound ->
  normal_form_eqb Σ n m = true.
Proof.
  intros types neutrals neutralForm bridge left right converted smaller.
  destruct (deep_type_reduction_certificate Σ Γ A n s left)
    as [A0 [redLeft headLeft]].
  destruct (deep_type_reduction_certificate Σ Δ B m s' right)
    as [B0 [redRight headRight]].
  pose proof (deep_type_reduct_conversion wfΣ bridge redLeft redRight converted)
    as headConverted.
  destruct (deep_type_whnf_neutral_inv Γ A0 n s neutralForm headLeft)
    as [sn [U leftNeutral]].
  pose proof (typing_wf_local (deep_type_has_type Σ _ _ _ _ right)) as wfΔ.
  pose proof (certified_neutral_whne_bridge leftNeutral bound types Δ bridge wfΔ smaller)
    as leftWhneΔ.
  pose proof (normal_ctx_bridge_conv_reverse wfΣ bridge wfΔ headConverted)
    as headConvertedΔ.
  pose proof (injective Δ  A0 B0 s s' s
    (dn_whnf_ne Σ Δ A0 leftWhneΔ) (deep_type_red_whnf redRight)
    (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ
      (normal_derivation_type_sorting Σ _ headLeft))
    (normal_derivation_type_sorting Σ _ headRight) headConvertedΔ) as agreement.
  depelim agreement.
  - exfalso. exact (deep_whne_not_sort Σ _ _ leftWhneΔ).
  - exfalso. exact (deep_whne_not_product Σ _ _ _ _ _ _ leftWhneΔ).
  - exfalso. exact (deep_whne_not_ind Σ _ _ _ _ leftWhneΔ).
  - pose proof (declarative_neutral_injectivity heads Δ A0 B0 (tSort s)
      (dpt_sort Σ Δ s) leftWhneΔ w0 headConvertedΔ) as agreementΔ.
    destruct (deep_type_whnf_whne_certificate w0 headRight)
      as [sm [V rightNeutral]].
    eapply neutrals.
    + lia.
    + exact bridge.
    + exact leftNeutral.
    + exact rightNeutral.
    + exact (normal_ctx_bridge_declarative_agreement bridge agreementΔ).
  - exfalso. exact (deep_whne_not_up Σ _ _ _ _ leftWhneΔ).
  - exfalso. match goal with h : lift_pair _ _ _ _ |- _ => depelim h end.
    all: first [exact (deep_whne_not_ind Σ _ _ _ _ leftWhneΔ)
               |exact (deep_whne_not_up Σ _ _ _ _ leftWhneΔ)].
Qed.

Definition neutral_comparison_step_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral Γ t n A s =>
      forall bound,
        type_comparison_below Σ bound -> term_comparison_below Σ bound ->
        neutral_comparison_below Σ bound ->
        forall Δ u m B s', normal_ctx_bridge Σ Γ Δ ->
          declarative_neutral_agree Σ Γ t u -> deep_neutral Σ Δ u m B s' ->
          nf_size n <= bound -> normal_form_eqb Σ n m = true
  | _ => unit
  end.

(** A change of inferred type retains its term form and uses the certificate
    induction hypothesis at the same size. Other neutral nodes use their
    component comparison steps. *)
Theorem certified_neutral_comparison_step {j}
    (h : certified_derivation Σ j) : neutral_comparison_step_property j.
Proof.
  induction h; cbn [neutral_comparison_step_property] in *; try exact tt.
  - intros bound types terms neutrals Δ u m B s' bridge agreement right smaller.
    pose proof (declarative_neutral_rel_left agreement) as ->.
    rw (normal_derivation_neutral_rel_form _ right).
    apply normal_form_eqb_refl.
  - intros bound types terms neutrals Δ v m B s' bridge agreement right smaller.
    destruct (declarative_neutral_const_left agreement) as [u' [-> instances]].
    rw (normal_derivation_neutral_const_form _ right).
    cbn [normal_form_eqb]. rw eqb_refl.
    now apply normal_instance_eqb_spec.
  - intros bound types terms neutrals Δ u m Bu su bridge agreement right smaller.
    eapply (neutral_app_declarative_comparison_step wfΣ);
      try eassumption; try exact (el_comparison_below_of_type bound types terms).
    eapply dn_neutral_app; eassumption.
  - intros bound types terms neutrals Δ v m B s' bridge agreement right smaller.
    eapply (neutral_proj_declarative_comparison_step wfΣ);
      try eassumption.
    eapply dn_neutral_proj; eassumption.
  - intros bound types terms neutrals Δ u m B s' bridge agreement right smaller.
    eapply (neutral_case_declarative_comparison_step wfΣ normalizes injective);
      try eassumption; try exact (el_comparison_below_of_type bound types terms).
    eapply dn_neutral_case; eassumption.
  - intros bound types terms neutrals Δ u m B s' bridge agreement right smaller.
    eapply (neutral_case_declarative_comparison_step wfΣ normalizes injective);
      try eassumption; try exact (el_comparison_below_of_type bound types terms).
    + exact (ic_declared d).
    + eapply dn_neutral_case_irrel; eassumption.
  - intros bound types terms neutrals Δ u m B s' bridge agreement right smaller.
    eapply (neutral_case_declarative_comparison_step wfΣ normalizes injective);
      try eassumption; try exact (el_comparison_below_of_type bound types terms).
    eapply dn_neutral_case_empty; eassumption.
  - intros bound types terms neutrals Δ u m B s' bridge agreement right smaller.
    eapply (neutral_fix_declarative_comparison_step wfΣ);
      try eassumption; try exact (el_comparison_below_of_type bound types terms).
    eapply dn_neutral_fix; eassumption.
  - exact IHh.
  - exact IHh1.
Qed.

(** Recursive neutral comparison follows from type and term comparison at
    smaller sizes. No independent neutral comparison hypothesis is needed. *)
Theorem neutral_comparison_below_of_type_term bound :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  neutral_comparison_below Σ bound.
Proof.
  induction bound as [bound IH] using lt_wf_rect.
  intros types terms n smaller Γ Δ t u A B m s s' bridge left right agreement.
  pose proof (type_comparison_below_mono (k := nf_size n) (l := bound) ltac:(lia) types)
    as childTypes.
  pose proof (term_comparison_below_mono (k := nf_size n) (l := bound) ltac:(lia) terms)
    as childTerms.
  pose proof (IH (nf_size n) smaller childTypes childTerms) as childNeutrals.
  exact (certified_neutral_comparison_step left (nf_size n)
    childTypes childTerms childNeutrals Δ u m B s' bridge agreement right (Nat.le_refl _)).
Qed.

(** Neutral comparison at the next size is available before type and term
    comparison at that size, since its children are strictly smaller. *)
Theorem neutral_comparison_below_successor bound :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  neutral_comparison_below Σ (S bound).
Proof.
  intros types terms n smaller Γ Δ t u A B m s s' bridge left right agreement.
  exact (certified_neutral_comparison_step left bound types terms
    (neutral_comparison_below_of_type_term _ types terms)
    Δ u m B s' bridge agreement right ltac:(lia)).
Qed.

(** A stuck lift compares through its body: the body is strictly smaller
    and chain related to the right side after lowering, so the lift erasing
    comparison applies and is strict at the agreeing sorts. *)
Theorem lifted_type_comparison_step {bound Γ Δ A B s0 s1 n' m s s' R} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A (nfUp s0 s1 n') s -> deep_type Σ Δ B m s' ->
  convSpec0 typing Σ Γ  A B (tSort R) -> nf_size (nfUp s0 s1 n') <= bound ->
  normal_form_eqb Σ (nfUp s0 s1 n') m = true.
Proof.
  intros types terms bridge left right converted smaller.
  exact (type_up_declarative_comparison_step wfΣ normalizes injective
    (el_comparison_below_of_type bound types terms) bridge left right converted smaller).
Qed.

(** Canonical type heads compare using the strictly smaller domain,
    codomain, or inductive arguments. *)
Theorem canonical_type_comparison_step {bound Γ Δ A B n m s s' R} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  canonical_type_head n -> normal_ctx_bridge Σ Γ Δ ->
  deep_type Σ Γ A n s -> deep_type Σ Δ B m s' ->
  convSpec0 typing Σ Γ  A B (tSort R) -> nf_size n <= bound ->
  normal_form_eqb Σ n m = true.
Proof.
  intros types terms shape bridge left right converted smaller.
  destruct shape.
  - eapply (structural_type_comparison_complete wfΣ normalizes injective).
    + constructor.
    + exact bridge.
    + exact left.
    + exact right.
    + exact converted.
  - exact (type_product_declarative_comparison_step wfΣ normalizes injective types
      (el_comparison_below_of_type bound types terms) bridge left right converted smaller).
  - eapply (type_ind_declarative_comparison_step wfΣ injective);
      eassumption.
  - exact (type_indV_declarative_comparison_step wfΣ normalizes injective
      (el_comparison_below_of_type bound types terms) terms bridge left right
      converted smaller).
  - exact (lifted_type_comparison_step types terms bridge left right converted smaller).
Qed.

(** In a common context, head injectivity also closes the neutral type
    case. This lemma does not require transport of neutral certificates. *)
Theorem common_context_type_comparison_step
    (heads : DeclarativeNeutralInjectivity Σ) {bound Γ A B n m s s' R} :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  neutral_comparison_below Σ (S bound) ->
  deep_type Σ Γ A n s -> deep_type Σ Γ B m s' ->
  convSpec0 typing Σ Γ  A B (tSort R) -> nf_size n <= bound ->
  normal_form_eqb Σ n m = true.
Proof.
  intros types terms neutrals left right converted smaller.
  pose proof (normal_ctx_bridge_refl
    (typing_wf_local (deep_type_has_type Σ _ _ _ _ left))) as bridge.
  destruct (certified_type_shape left) as [[canonical|neutralForm]|[s0 [s1 [n' ->]]]].
  - eapply canonical_type_comparison_step; eassumption.
  - destruct (deep_type_reduction_certificate Σ Γ A n s left)
      as [A0 [redLeft headLeft]].
    destruct (deep_type_reduction_certificate Σ Γ B m s' right)
      as [B0 [redRight headRight]].
    pose proof (deep_type_reduct_conversion wfΣ bridge redLeft redRight converted)
      as headConverted.
    destruct (deep_type_whnf_neutral_inv Γ A0 n s neutralForm headLeft)
      as [sn [U leftNeutral]].
    pose proof (normal_derivation_neutral_whne wfΣ leftNeutral) as leftWhne.
    pose proof (injective Γ  A0 B0 s s' s
      (deep_type_red_whnf redLeft) (deep_type_red_whnf redRight)
      (normal_derivation_type_sorting Σ _ headLeft)
      (normal_derivation_type_sorting Σ _ headRight) headConverted) as agreement.
    depelim agreement.
    + exfalso. exact (deep_whne_not_sort Σ _ _ leftWhne).
    + exfalso. exact (deep_whne_not_product Σ _ _ _ _ _ _ leftWhne).
    + exfalso. exact (deep_whne_not_ind Σ _ _ _ _ leftWhne).
    + destruct (deep_type_whnf_whne_certificate w0 headRight)
        as [sm [V rightNeutral]].
      eapply neutrals.
      * lia.
      * exact bridge.
      * exact leftNeutral.
      * exact rightNeutral.
      * exact (declarative_neutral_injectivity heads Γ A0 B0 (tSort s)
          (dpt_sort Σ Γ s) leftWhne w0 headConverted).
    + exfalso. exact (deep_whne_not_up Σ _ _ _ _ leftWhne).
    + exfalso. match goal with h : lift_pair _ _ _ _ |- _ => depelim h end.
      all: first [exact (deep_whne_not_ind Σ _ _ _ _ leftWhne)
                 |exact (deep_whne_not_up Σ _ _ _ _ leftWhne)].
  - eapply lifted_type_comparison_step; eassumption.
Qed.

Theorem type_comparison_below_successor
    (heads : DeclarativeNeutralInjectivity Σ) bound :
  type_comparison_below Σ bound -> term_comparison_below Σ bound ->
  neutral_comparison_below Σ (S bound) -> type_comparison_below Σ (S bound).
Proof.
  intros types terms neutrals n smaller Γ Δ A B m s s' R
    bridge left right converted.
  destruct (certified_type_shape left) as [[canonical|neutralForm]|[s0 [s1 [n' ->]]]].
  - eapply canonical_type_comparison_step; try eassumption. lia.
  - eapply (neutral_type_comparison_step heads); try eassumption. lia.
  - eapply lifted_type_comparison_step; try eassumption. lia.
Qed.

(** A neutral term may be certified at a stuck lift of a positive type
    ([dn_normal_at_up]); the positive type is then reached by lowering the
    lift along a chain (TO_REVIEW 1.12, note 23). *)
Definition positive_under_lift (Γ : context) (T : term) : Type :=
  ∑ T', declarative_positive_type Σ Γ T' × Chain Σ Γ T T'.

Lemma positive_under_lift_conv {Γ T x y} :
  positive_under_lift Γ T -> convSpec0 typing Σ Γ  x y T ->
  ∑ T', declarative_positive_type Σ Γ T' × convSpec0 typing Σ Γ  x y T'.
Proof.
  intros [T' [positive ch]] converted. exists T'. split; [exact positive|].
  exact (conversion_retype wfΣ converted
    (type_chain_with_sortings ch (chain_target_sortings_of wfΣ ch) _
      (conv_typing wfΣ _  _ _ _ converted).1)).
Qed.

(** The neutral normalization rule excludes proof erasure and function or
    record eta, giving a positive comparison type at its reduct. *)
Lemma comparison_neutral_whnf_positive_core {Γ t n A nA s} :
  neutral_nf n = true -> Sort.is_sprop s = false -> is_up A = false ->
  deep_normal_whnf Σ Γ t n A nA s -> declarative_positive_type Σ Γ A.
Proof.
  intros shape relevant notUp cert. unfold deep_normal_whnf in cert. depelim cert;
    cbn [neutral_nf] in shape; try discriminate shape;
    try solve [cbn [is_up] in notUp; discriminate notUp];
    try solve [exfalso; match goal with H : neutral_nf (nf_up _ _ ?n0) = true |- _ =>
      destruct n0; discriminate H end].
  pose proof cert1 as typeCert.
  unfold deep_type_whnf in cert1. depelim cert1.
  - constructor.
  - contradiction.
  - eapply (nonrecord_ind_type_positive wfΣ); [exact d| |exact relevant|exact typeCert].
    match goal with noEta : forall i0 u0 args0 mdecl idecl, _ = _ -> _ -> _ |- _ =>
      eapply noEta; [reflexivity|exact d] end.
  - eapply (nonrecord_ind_type_positive wfΣ); [exact d| |exact relevant|exact typeCert].
    match goal with noEta : forall i0 u0 args0 mdecl idecl, _ = _ -> _ -> _ |- _ =>
      eapply noEta; [reflexivity|exact d] end.
  - eapply dpt_neutral; [exact cert1_1|exact t0|].
    destruct s; cbn in relevant; try discriminate; reflexivity.
  - contradiction.
Qed.

Lemma comparison_neutral_whnf_positive {Γ t n A nA s} :
  neutral_nf n = true -> Sort.is_sprop s = false ->
  deep_normal_whnf Σ Γ t n A nA s -> positive_under_lift Γ A.
Proof.
  intros shape relevant cert.
  destruct (is_up A) eqn:lifted.
  - destruct A; cbn [is_up] in lifted; try discriminate lifted.
    unfold deep_normal_whnf in cert. depelim cert;
      cbn [neutral_nf] in shape; try discriminate shape; [contradiction|].
    destruct (certified_whnf_up_body Σ Γ _ _ _ cert1) as [_ notUp].
    assert (relevant0 : Sort.is_sprop s0 = false).
    { rw (leq_sort_is_sprop (Σ := Σ) l). rw -relevant.
      symmetry. apply (leq_sort_is_sprop (Σ := Σ)). eapply eq_leq_sort.
      now apply normal_sort_eqb_spec. }
    exists A. split.
    + exact (comparison_neutral_whnf_positive_core shape relevant0 notUp cert2).
    + exact (chain_lower (PCUICConversionBoundary.inversion_tUp t2).1 w l (chain_nil _ _ _)).
  - exists A. split; [|apply chain_nil].
    exact (comparison_neutral_whnf_positive_core shape relevant lifted cert).
Qed.


Lemma comparison_neutral_positive_reduct {Γ t n A nA s} :
  neutral_nf n = true -> deep_normal Σ Γ t n A nA s ->
  ∑ t' T Tc si, deep_red_term Σ Γ t t' T s ×
    deep_neutral Σ Γ t' n Tc si × positive_under_lift Γ T.
Proof.
  intros shape cert. unfold deep_normal in cert. depelim cert; try discriminate shape.
  destruct (deep_normal_whnf_neutral_certificate Σ Γ t' n A' nA s shape cert3)
    as [Tc [nTc [si [neutral rest]]]].
  exists t', A', Tc, si.
  exact (cert2, (neutral, comparison_neutral_whnf_positive shape e cert3)).
Qed.

Theorem neutral_normal_forms_declarative_comparison_step
    (heads : DeclarativeNeutralInjectivity Σ) {bound Γ Δ t u n m A B nA mA s s' T} :
  type_comparison_below Σ bound -> neutral_comparison_below Σ (S bound) ->
  neutral_nf n = true -> neutral_nf m = true ->
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ u m B mA s' ->
  convSpec0 typing Σ Γ  t u T -> nf_size n <= bound ->
  normal_form_eqb Σ n m = true.
Proof.
  intros types neutrals shape shape' bridge left right converted smaller.
  destruct (comparison_neutral_positive_reduct shape left)
    as [t' [TL [Tc [si [redLeft [leftNeutral positiveLeft]]]]]].
  destruct (comparison_neutral_positive_reduct shape' right)
    as [u' [TR [Uc [sj [redRight [rightNeutral positiveRight]]]]]].
  pose proof (normal_reduct_conversion wfΣ bridge redLeft redRight converted) as headConverted.
  pose proof (typing_wf_local (deep_normal_soundness Σ _ _ _ _ _ _ right)) as wfΔ.
  pose proof (certified_neutral_whne_bridge
    leftNeutral bound types Δ bridge wfΔ smaller) as opaqueLeft.
  pose proof (normal_ctx_bridge_conv_reverse wfΣ bridge wfΔ headConverted) as convertedΔ.
  destruct (normal_derivation_atom_sound wfΣ _ redRight) as [typedRight reductRight].
  pose proof (conversion_retype wfΣ (conv_Sym typing Σ Δ  _ _ _ convertedΔ)
    (conv_typing wfΣ _  _ _ _ reductRight).2) as atTR.
  destruct (positive_under_lift_conv positiveRight (conv_Sym typing Σ Δ  _ _ _ atTR))
    as [TR' [positiveRight' atTR']].
  pose proof (declarative_neutral_injectivity heads Δ t' u' TR' positiveRight' opaqueLeft
    (normal_derivation_neutral_whne wfΣ rightNeutral) atTR')
    as agreement.
  eapply neutrals; [lia|exact bridge|exact leftNeutral|exact rightNeutral|].
  exact (normal_ctx_bridge_declarative_agreement bridge agreement).
Qed.

Theorem neutral_canonical_normal_forms_no_confusion {bound Γ Δ t u n m A B nA mA s s' T} :
  type_comparison_below Σ (S bound) -> neutral_nf n = true -> canonical_type_head m ->
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ u m B mA s' ->
  convSpec0 typing Σ Γ  t u T -> nf_size n <= bound -> False.
Proof.
  intros types neutral canonical bridge left right converted smaller.
  destruct (normal_canonical_type_certificate wfΣ canonical right) as [R rightType].
  pose proof (normal_ctx_bridge_typing wfΣ bridge (deep_type_has_type Σ _ _ _ _ rightType))
    as rightSorted.
  pose proof (conversion_retype wfΣ (conv_Sym typing Σ Γ  _ _ _ converted) rightSorted)
    as atSort.
  destruct (deep_normal_typed_at_sort wfΣ normalizes injective left
    (conv_typing wfΣ _  _ _ _ atSort).2) as [R' leftType].
  pose proof (types n ltac:(lia) Γ Δ t u m R' R R bridge leftType rightType
    (conv_Sym typing Σ Γ  _ _ _ atSort)) as equal.
  pose proof (neutral_nf_eqb Σ n m neutral equal) as impossible.
  destruct canonical; discriminate impossible.
Qed.

Theorem neutral_lambda_normal_forms_no_confusion {Γ Δ t u n r sa sb nD nC nf A B nA mA s s' T} :
  neutral_nf n = true -> normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t n A nA s ->
  deep_normal Σ Δ u (nfLambda r sa sb nD nC nf) B mA s' ->
  convSpec0 typing Σ Γ  t u T -> False.
Proof.
  intros shape bridge left right converted.
  destruct (comparison_neutral_positive_reduct shape left)
    as [t' [TL [Tc [si [redLeft [neutral positive]]]]]].
  destruct (deep_normal_lambda_reduction_certificate Σ _ _ _ _ _ _ _ _ _ _ _ right)
    as [u' [TR [redRight form]]].
  destruct (deep_normal_whnf_lambda_inv Σ _ _ _ _ _ _ _ _ _ _ _ form)
    as [na [Dom [Cod [same rest]]]]. subst TR.
  pose proof (normal_reduct_conversion wfΣ bridge redLeft redRight converted) as atPositive0.
  destruct (positive_under_lift_conv positive atPositive0) as [TL' [positive' atPositive]].
  eapply (positive_type_not_product wfΣ injective normalizes positive').
  - exact (conv_typing wfΣ _  _ _ _ atPositive).2.
  - exact (normal_ctx_bridge_typing wfΣ bridge (normal_derivation_typing Σ _ form)).
Qed.

Theorem neutral_proof_normal_forms_no_confusion {Γ Δ t u n p A B nA mA s s' T} :
  neutral_nf n = true -> normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ u (nfProof p) B mA s' ->
  convSpec0 typing Σ Γ  t u T -> False.
Proof.
  intros shape bridge left right converted.
  destruct (comparison_neutral_positive_reduct shape left)
    as [t' [TL [Tc [si [reduced [neutral positive]]]]]].
  destruct (normal_derivation_atom_sound wfΣ _ reduced) as [typed reduction].
  pose proof (conversion_retype wfΣ converted typed) as atPositive0.
  destruct (positive_under_lift_conv positive atPositive0) as [TL' [positive' atPositive]].
  pose proof (normal_ctx_bridge_typing wfΣ bridge
    (deep_normal_soundness Σ _ _ _ _ _ _ right)) as rightTyped.
  destruct (proof_form_type_irrelevant right) as [sp [sorted irrelevant]].
  eapply (positive_type_not_irrelevant wfΣ injective normalizes positive').
  - exact (conv_typing wfΣ _  _ _ _ atPositive).2.
  - exact rightTyped.
  - exists sp. exact (normal_ctx_bridge_typing wfΣ bridge sorted, irrelevant).
Qed.

Theorem neutral_cofix_normal_forms_no_confusion
    (heads : DeclarativeNeutralInjectivity Σ) {bound Γ Δ t u n idx nds nargs A B nA mA s s' T} :
  type_comparison_below Σ bound -> neutral_nf n = true -> normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ u (nfCoFix idx nds nargs) B mA s' ->
  convSpec0 typing Σ Γ  t u T -> nf_size n <= bound -> False.
Proof.
  intros types shape bridge left right converted smaller.
  destruct (comparison_neutral_positive_reduct shape left)
    as [t' [TL [Tc [si [redLeft [neutral positive]]]]]].
  unfold deep_normal in right. depelim right; try discriminate.
  destruct (cofix_whnf_positive_type wfΣ right3 e) as (A0 & typedPositive & positiveRight).
  pose proof (normal_derivation_typing Σ _ right3) as typedRight.
  destruct (deep_normal_whnf_cofix_shape right3)
    as [defs [decl [args [R [node rest]]]]]. subst t'.
  pose proof (normal_reduct_conversion wfΣ bridge redLeft right2 converted) as headConverted.
  pose proof (typing_wf_local typedRight) as wfΔ.
  pose proof (certified_neutral_whne_bridge
    neutral bound types Δ bridge wfΔ smaller) as opaqueLeft.
  pose proof (normal_ctx_bridge_conv_reverse wfΣ bridge wfΔ headConverted) as convertedΔ.
  pose proof (conversion_retype wfΣ (conv_Sym typing Σ Δ  _ _ _ convertedΔ) typedPositive)
    as atPositive.
  exact (converted_cofix_not_neutral heads positiveRight opaqueLeft atPositive).
Qed.

Theorem cofix_neutral_bridge_no_confusion (heads : DeclarativeNeutralInjectivity Σ)
    {Γ Δ t u idx nds nargs m A B nA mA s s' T} :
  neutral_nf m = true -> normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t (nfCoFix idx nds nargs) A nA s -> deep_normal Σ Δ u m B mA s' ->
  convSpec0 typing Σ Γ  t u T -> False.
Proof.
  intros shape bridge left right converted.
  destruct (deep_normal_cofix_certificate left)
    as [defs [decl [args [R [TL [redLeft rest]]]]]].
  destruct (comparison_neutral_positive_reduct shape right)
    as [u' [TR [Uc [sj [redRight [neutral positive]]]]]].
  pose proof (normal_reduct_conversion wfΣ bridge redLeft redRight converted) as headConverted.
  pose proof (typing_wf_local (deep_normal_soundness Σ _ _ _ _ _ _ right)) as wfΔ.
  pose proof (normal_ctx_bridge_conv_reverse wfΣ bridge wfΔ headConverted) as convertedΔ.
  destruct (normal_derivation_atom_sound wfΣ _ redRight) as [typed reduction].
  pose proof (conversion_retype wfΣ (conv_Sym typing Σ Δ  _ _ _ convertedΔ)
    (conv_typing wfΣ _  _ _ _ reduction).2) as atPositive0.
  destruct (positive_under_lift_conv positive atPositive0) as [TR' [positive' atPositive]].
  exact (converted_cofix_not_neutral heads positive'
    (normal_derivation_neutral_whne wfΣ neutral) (conv_Sym typing Σ Δ  _ _ _ atPositive)).
Qed.

(** Normal certificates exclude list and declaration forms at term heads. *)
Inductive comparison_term_shape : normal_form -> Type :=
| cts_proof p : comparison_term_shape (nfProof p)
| cts_type n : canonical_type_head n -> comparison_term_shape n
| cts_lambda r sa sb dom cod body : comparison_term_shape (nfLambda r sa sb dom cod body)
| cts_construct i k u args : comparison_term_shape (nfConstruct i k u args)
| cts_cofix idx defs args : comparison_term_shape (nfCoFix idx defs args)
| cts_prim n : prim_nf n = true -> comparison_term_shape n
| cts_neutral n : neutral_nf n = true -> comparison_term_shape n.
Derive Signature for comparison_term_shape.

Definition comparison_term_shape_property (j : normalization_judgment) : Type :=
  match j with
  | nj_normal _ _ n _ _ _ | nj_normal_whnf _ _ n _ _ _ => comparison_term_shape n
  | _ => unit
  end.

Lemma certified_comparison_term_shape {j} (h : certified_derivation Σ j) :
  comparison_term_shape_property j.
Proof.
  induction h; cbn [comparison_term_shape_property] in *; try exact tt.
  - exact IHh3.
  - apply cts_proof.
  - apply cts_type. constructor.
  - apply cts_type. constructor.
  - apply cts_lambda.
  - apply cts_type. constructor.
  - apply cts_type. constructor.
  - apply cts_construct.
  - apply cts_construct.
  - apply cts_prim. reflexivity.
  - apply cts_prim. reflexivity.
  - apply cts_prim. reflexivity.
  - apply cts_prim. reflexivity.
  - apply cts_construct.
  - apply cts_cofix.
  - apply cts_neutral. exact (normal_derivation_neutral_nf Σ _ h2).
  - apply cts_type.
    try match goal with |- context [nf_up _ _ ?n0] => destruct n0; cbn [nf_up] end.
    all: constructor.
  - match goal with IH : comparison_term_shape _ |- _ => exact IH end.
Qed.

Lemma comparison_proof_form_sort {Γ t p A nA s} :
  deep_normal Σ Γ t (nfProof p) A nA s -> Sort.is_sprop s = true.
Proof.
  intro cert. unfold deep_normal in cert. depelim cert; [|reflexivity].
  unfold deep_normal_whnf in cert3. depelim cert3; try discriminate; try nf_up_absurd.
  all: try (match goal with ne : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
    pose proof (normal_derivation_neutral_nf Σ _ ne) as impossible;
    discriminate impossible end).
  (* The proof form at a stuck lift: the proof is certified at the inner
     sort, which is a proposition sort, and the lift preserves that. *)
  assert (innerSprop : Sort.is_sprop s0 = true).
  { depelim cert3_2; try discriminate; try nf_up_absurd; try assumption; try reflexivity.
    all: try (match goal with ne : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
      pose proof (normal_derivation_neutral_nf Σ _ ne) as impossible;
      discriminate impossible end).
    all: match goal with stuck : certified_derivation _ (nj_whnf _ (tUp _ _ (tUp _ _ _))) |- _ =>
      exfalso; exact (whnf_up_not_intro Σ _ _ _ _ stuck) end. }
  rw (leq_sort_is_sprop (Σ := Σ) l) in innerSprop. rw -innerSprop.
  apply (leq_sort_is_sprop (Σ := Σ)). eapply eq_leq_sort.
  now apply normal_sort_eqb_spec.
Qed.

(** All term-head cases are closed except comparisons involving a constructor.
    Child terms remain unrestricted and use the smaller-size hypothesis. *)
(** ** Primitive values against every other shape

    A primitive value reduces to [tPrim p] typed at the positive type
    [prim_type p c]; it is an opaque head for the declarative injectivity
    hypothesis, which rules out every other head and compares two primitive
    values componentwise. *)
Lemma prim_positive_reduct {Γ t n A nA s} :
  prim_nf n = true -> deep_normal Σ Γ t n A nA s ->
  ∑ p c A1 nA1 s0, deep_red_term Σ Γ t (tPrim p) A1 s ×
    typing Σ Γ t (prim_type p c) × typing Σ Γ (tPrim p) (prim_type p c) ×
    declarative_positive_type Σ Γ (prim_type p c) ×
    deep_normal_whnf Σ Γ (tPrim p) n (prim_type p c) nA1 s0.
Proof.
  intros shape cert.
  destruct (prim_nf_certificate wfΣ shape cert)
    as (p & c & cd & A1 & nA1 & s0 & red & typed & hc & hd & hinv & hyps & node).
  exists p, c, A1, nA1, s0.
  pose proof (hT := normal_derivation_typing Σ _ node); cbn [normalization_typing] in hT.
  repeat split; try assumption.
  exact (prim_type_positive wfΣ (typing_wf_local hT) hd hinv hyps).
Qed.

Ltac refute_prim_whnf_node :=
  try solve [exfalso; match goal with
    (* A primitive type is a constant or an application, never a stuck
       lift, so the lifted-type normal rule does not apply to it. *)
    | H : prim_type _ _ = tUp _ _ _ |- _ =>
        simp prim_type in H; cbn zeta in H; discriminate H
    | H : tUp _ _ _ = prim_type _ _ |- _ =>
        simp prim_type in H; cbn zeta in H; discriminate H
    | H : mkApps (tCoFix _ _) _ = tPrim _ |- _ =>
        apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H
    | H : tPrim _ = mkApps (tCoFix _ _) _ |- _ =>
        apply (f_equal head) in H; rw head_mkApps in H; cbn in H; discriminate H
    | H : certified_derivation _ (nj_neutral _ _ _ _ _) |- _ =>
        pose proof (whne_not_value_former _ _ (normal_derivation_neutral_whne wfΣ H)) as hv;
        cbn in hv; discriminate hv
    | H : typing _ _ (tPrim _) (tInd _ _ _), HI : certified_derivation _ (nj_type_whnf _ (tInd _ _ _) _ _) |- _ =>
        exact (prim_not_at_ind wfΣ normalizes injective _ _ _ _ _ _ (normal_derivation_type_sorting Σ _ HI) H)
    end].

Lemma prim_proof_normal_forms_no_confusion {Γ Δ t u n q A B nA mA s s' T} :
  prim_nf n = true -> normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ u (nfProof q) B mA s' ->
  convSpec0 typing Σ Γ  t u T -> False.
Proof.
  intros shape bridge left right converted.
  destruct (prim_positive_reduct shape left) as (p & c & ?A1 & ?nA1 & ?s0 & _ & typed & _ & positive & _).
  pose proof (conversion_retype wfΣ converted typed) as convertedAtPositive.
  pose proof (normal_ctx_bridge_typing wfΣ bridge
    (deep_normal_soundness Σ _ _ _ _ _ _ right)) as rightTyped.
  destruct (proof_form_type_irrelevant right) as [sp [sorted irrelevant]].
  eapply (positive_type_not_irrelevant wfΣ injective normalizes positive).
  - exact (conv_typing wfΣ _  _ _ _ convertedAtPositive).2.
  - exact rightTyped.
  - exists sp. split; [exact (normal_ctx_bridge_typing wfΣ bridge sorted)|exact irrelevant].
Qed.

Lemma prim_canonical_normal_forms_no_confusion {bound Γ Δ t u n m A B nA mA s s' T} :
  type_comparison_below Σ (S bound) -> prim_nf n = true -> canonical_type_head m ->
  normal_ctx_bridge Σ Γ Δ -> deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ u m B mA s' ->
  convSpec0 typing Σ Γ  t u T -> nf_size n <= bound -> False.
Proof.
  intros types shape canonical bridge left right converted smaller.
  destruct (normal_canonical_type_certificate wfΣ canonical right) as [R rightType].
  pose proof (normal_ctx_bridge_typing wfΣ bridge (deep_type_has_type Σ _ _ _ _ rightType))
    as rightSorted.
  pose proof (conversion_retype wfΣ (conv_Sym typing Σ Γ  _ _ _ converted) rightSorted)
    as atSort.
  destruct (deep_normal_typed_at_sort wfΣ normalizes injective left
    (conv_typing wfΣ _  _ _ _ atSort).2) as [R' leftType].
  pose proof (types n ltac:(lia) Γ Δ t u m R' R R bridge leftType rightType
    (conv_Sym typing Σ Γ  _ _ _ atSort)) as equal.
  destruct n; try discriminate shape; destruct canonical; cbn in equal; discriminate equal.
Qed.

Lemma prim_lambda_normal_forms_no_confusion {Γ Δ t u n r sa sb nD nC nf A B nA mA s s' T} :
  prim_nf n = true -> normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ u (nfLambda r sa sb nD nC nf) B mA s' ->
  convSpec0 typing Σ Γ  t u T -> False.
Proof.
  intros shape bridge left right converted.
  destruct (prim_positive_reduct shape left) as (p & c & ?A1 & ?nA1 & ?s0 & reduced & _ & typedPrim & positive & _).
  destruct (deep_normal_lambda_reduction_certificate Σ _ _ _ _ _ _ _ _ _ _ _ right)
    as (u' & B' & reduced' & form).
  destruct (deep_normal_whnf_lambda_inv Σ _ _ _ _ _ _ _ _ _ _ _ form)
    as (na & Dom & Cod & node & rest). subst B'.
  pose proof (conversion_retype wfΣ
    (normal_reduct_conversion wfΣ bridge reduced reduced' converted) typedPrim) as headsConverted.
  eapply (positive_type_not_product wfΣ injective normalizes positive).
  - exact (conv_typing wfΣ _  _ _ _ headsConverted).2.
  - exact (normal_ctx_bridge_typing wfΣ bridge (normal_derivation_typing Σ _ form)).
Qed.

Lemma prim_cofix_normal_forms_no_confusion (heads : DeclarativeNeutralInjectivity Σ)
    {Γ Δ t u n idx nds nargs A B nA mA s s' T} :
  prim_nf n = true -> normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ u (nfCoFix idx nds nargs) B mA s' ->
  convSpec0 typing Σ Γ  t u T -> False.
Proof.
  intros shape bridge left right converted.
  destruct (prim_positive_reduct shape left) as (p & c & ?A1 & ?nA1 & ?s0 & reduced & _ & typedPrim & positive & _).
  destruct (deep_normal_cofix_certificate right) as [defs [decl [args [R [TL [reduced' rest]]]]]].
  pose proof (conversion_retype wfΣ
    (normal_reduct_conversion wfΣ bridge reduced reduced' converted) typedPrim) as headsConverted.
  destruct (declarative_neutral_prim_left (heads Γ _ _ _ positive (doh_prim Σ Γ p)
    (doh_cofix Σ Γ defs idx args) headsConverted)) as (p' & impossible & _).
  apply (f_equal head) in impossible. rw head_mkApps in impossible. cbn in impossible.
  discriminate impossible.
Qed.

Lemma cofix_prim_normal_forms_no_confusion (heads : DeclarativeNeutralInjectivity Σ)
    {Γ Δ t u idx nds nargs m A B nA mA s s' T} :
  prim_nf m = true -> normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t (nfCoFix idx nds nargs) A nA s -> deep_normal Σ Δ u m B mA s' ->
  convSpec0 typing Σ Γ  t u T -> False.
Proof.
  intros shape bridge left right converted.
  destruct (deep_normal_cofix_certificate left) as [defs [decl [args [R [TL [redLeft rest]]]]]].
  destruct (prim_positive_reduct shape right) as (p & c & ?A1 & ?nA1 & ?s0 & redRight & _ & _ & positive & node).
  pose proof (normal_reduct_conversion wfΣ bridge redLeft redRight converted) as headConverted.
  pose proof (typing_wf_local (deep_normal_soundness Σ _ _ _ _ _ _ right)) as wfΔ.
  pose proof (normal_ctx_bridge_conv_reverse wfΣ bridge wfΔ headConverted) as convertedΔ.
  pose proof (hT := normal_derivation_typing Σ _ node); cbn [normalization_typing] in hT.
  pose proof (conversion_retype wfΣ (conv_Sym typing Σ Δ  _ _ _ convertedΔ) hT) as atPositive.
  destruct (declarative_neutral_prim_left (heads Δ _ _ _ positive (doh_prim Σ Δ p)
    (doh_cofix Σ Δ defs idx args) atPositive)) as (p' & impossible & _).
  apply (f_equal head) in impossible. rw head_mkApps in impossible. cbn in impossible.
  discriminate impossible.
Qed.

Lemma prim_neutral_normal_forms_no_confusion (heads : DeclarativeNeutralInjectivity Σ)
    {Γ Δ t u n m A B nA mA s s' T} :
  prim_nf n = true -> neutral_nf m = true -> normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ u m B mA s' ->
  convSpec0 typing Σ Γ  t u T -> False.
Proof.
  intros shape shape' bridge left right converted.
  destruct (prim_positive_reduct shape left) as (p & c & ?A1 & ?nA1 & ?s0 & reduced & _ & _ & _ & _).
  destruct (comparison_neutral_positive_reduct shape' right)
    as [u' [TR [Uc [sj [reduced' [neutral _]]]]]].
  pose proof (normal_reduct_conversion wfΣ bridge reduced reduced' converted) as headsConverted.
  pose proof (typing_wf_local (deep_normal_soundness Σ _ _ _ _ _ _ right)) as wfΔ.
  pose proof (normal_ctx_bridge_conv_reverse wfΣ bridge wfΔ headsConverted) as convertedΔ.
  pose proof (conv_typing wfΣ _  _ _ _ convertedΔ).1 as typedΔ.
  destruct (inversion_tPrim typedΔ) as (c' & cd & _ & hc & hd & hinv & hyps).
  pose proof (type_Prim _ _ _ _ _ wfΔ hc hd hinv hyps) as typedΔ'.
  pose proof (prim_type_positive wfΣ wfΔ hd hinv hyps) as positive.
  pose proof (conversion_retype wfΣ convertedΔ typedΔ') as atPositive.
  destruct (declarative_neutral_prim_left (heads Δ _ _ _ positive (doh_prim Σ Δ p)
    (doh_neutral Σ Δ u' (normal_derivation_neutral_whne wfΣ neutral)) atPositive))
    as (p' & impossible & _).
  subst u'.
  pose proof (whne_not_value_former _ _ (normal_derivation_neutral_whne wfΣ neutral)) as hv.
  cbn in hv. discriminate hv.
Qed.

Lemma neutral_prim_normal_forms_no_confusion (heads : DeclarativeNeutralInjectivity Σ)
    {Γ Δ t u n m A B nA mA s s' T} :
  neutral_nf n = true -> prim_nf m = true -> normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ u m B mA s' ->
  convSpec0 typing Σ Γ  t u T -> False.
Proof.
  intros shape shape' bridge left right converted.
  destruct (comparison_neutral_positive_reduct shape left)
    as [t' [TL [Tc [si [reduced [neutral positive]]]]]].
  destruct (prim_positive_reduct shape' right) as (p & c & ?A1 & ?nA1 & ?s0 & reduced' & _ & _ & _ & _).
  pose proof (normal_reduct_conversion wfΣ bridge reduced reduced' converted) as headsConverted.
  destruct (positive_under_lift_conv positive (conv_Sym typing Σ Γ  _ _ _ headsConverted))
    as [TL' [positive' headsConverted']].
  destruct (declarative_neutral_prim_left (heads Γ _ _ _ positive' (doh_prim Σ Γ p)
    (doh_neutral Σ Γ t' (normal_derivation_neutral_whne wfΣ neutral))
    headsConverted')) as (p' & impossible & _).
  subst t'.
  pose proof (whne_not_value_former _ _ (normal_derivation_neutral_whne wfΣ neutral)) as hv.
  cbn in hv. discriminate hv.
Qed.

Lemma prim_normal_forms_comparison_from_injectivity (heads : DeclarativeNeutralInjectivity Σ)
    {bound Γ Δ t u n m A B nA mA s s' T} :
  type_comparison_below Σ (S bound) -> term_comparison_below Σ bound ->
  prim_nf n = true -> prim_nf m = true -> normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ u m B mA s' ->
  convSpec0 typing Σ Γ  t u T -> nf_size n <= bound ->
  normal_form_eqb Σ n m = true.
Proof.
  intros types terms shape shape' bridge left right converted smaller.
  destruct (prim_positive_reduct shape left) as (p & c & ?A1 & ?nA1 & ?s0 & reduced & _ & typedPrim & positive & node).
  destruct (prim_positive_reduct shape' right) as (p' & c' & ?A1 & ?nA1 & ?s0 & reduced' & _ & _ & _ & node').
  pose proof (conversion_retype wfΣ
    (normal_reduct_conversion wfΣ bridge reduced reduced' converted) typedPrim) as headsConverted.
  destruct (declarative_neutral_prim_left (heads Γ _ _ _ positive (doh_prim Σ Γ p)
    (doh_prim Σ Γ p') headsConverted)) as (p'' & e & prims).
  injection e as <-.
  destruct prims as [i|f|st|a a' hu hty hdef hvals].
  all: unfold deep_normal_whnf in node, node'.
  all: depelim node; refute_prim_whnf_node; try discriminate shape.
  all: depelim node'; refute_prim_whnf_node; try discriminate shape'.
  1-3: cbn [normal_form_eqb]; rw ?eqb_refl ?prim_string_eqb_refl; reflexivity.
  cbn [normal_form_eqb nf_size] in smaller |- *.
  assert (values : forall vs ws nv nw, nf_size nv <= bound ->
      All2 (fun x y => convSpec0 typing Σ Γ  x y a.(array_type)) vs ws ->
      certified_derivation Σ (nj_prims Γ a.(array_type) nTy (sType a.(array_universe)) vs nv) ->
      certified_derivation Σ (nj_prims Δ a'.(array_type) nTy0 (sType a'.(array_universe)) ws nw) ->
      normal_form_eqb Σ nv nw = true).
  { intros vs; induction vs as [|v vs IH]; intros ws nv nw small all hv hw;
      depelim all; depelim hv; depelim hw; cbn [normal_form_eqb]; [reflexivity|].
    cbn [nf_size] in small. apply andb_true_iff. split.
    - exact (terms nv0 ltac:(lia) Γ Δ _ _ _ _ _ _ _ _ _ _ bridge hv1 hw1 c2).
    - apply (IH _ nvs _ ltac:(lia) all hv2 hw2). }
  repeat (apply andb_true_iff; split).
  - pose proof (proj2 (normal_universe_eqb_spec _ _ _) hu) as eU. unfold normal_universe_eqb in eU.
    destruct (UniversesDec.eq_universe_dec _ _ _); [reflexivity|discriminate eU].
  - reflexivity.
  - exact (types nTy ltac:(lia) Γ Δ _ _ _ _ _ _ bridge node2 node'2 hty).
  - exact (terms nDef ltac:(lia) Γ Δ _ _ _ _ _ _ _ _ _ _ bridge node3 node'3 hdef).
  - exact (values _ _ nVals _ ltac:(lia) hvals node4 node'4).
Qed.

Theorem nonconstructor_term_comparison_step (heads : DeclarativeNeutralInjectivity Σ)
    {bound Γ Δ t u n m A B nA mA s s' T} :
  type_comparison_below Σ (S bound) -> term_comparison_below Σ bound ->
  neutral_comparison_below Σ (S bound) ->
  (forall i k ui args, n <> nfConstruct i k ui args) ->
  (forall i k ui args, m <> nfConstruct i k ui args) ->
  normal_ctx_bridge Σ Γ Δ ->
  deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ u m B mA s' ->
  convSpec0 typing Σ Γ  t u T -> nf_size n <= bound ->
  normal_form_eqb Σ n m = true.
Proof.
  intros types terms neutrals nonconstruct nonconstruct' bridge left right converted smaller.
  pose proof (type_comparison_below_mono (Nat.le_succ_diag_r bound) types) as smallerTypes.
  destruct (certified_comparison_term_shape left).
  - eapply (proof_declarative_comparison_step wfΣ normalizes injective);
      [exact types|exact bridge|exact (comparison_proof_form_sort left)|exact left|exact right|
       exact converted|lia].
  - eapply (canonical_type_term_comparison_step wfΣ normalizes injective);
      [exact smallerTypes|exact terms|exact (el_comparison_below_of_type _ smallerTypes terms)|
       eassumption|exact bridge|exact left|exact right|
       exact converted|exact smaller].
  - eapply (lambda_declarative_comparison_step wfΣ normalizes injective);
      [exact smallerTypes|exact terms|exact (el_comparison_below_of_type _ smallerTypes terms)|exact bridge|exact left|exact right|exact converted|exact smaller].
  - exfalso. exact (nonconstruct _ _ _ _ eq_refl).
  - destruct (certified_comparison_term_shape right).
    + exfalso. eapply (cofix_proof_normal_forms_no_confusion wfΣ normalizes injective); eassumption.
    + exfalso. eapply (cofix_canonical_type_normal_forms_no_confusion wfΣ normalizes injective); eassumption.
    + exfalso. eapply (cofix_lambda_normal_forms_no_confusion wfΣ normalizes injective); eassumption.
    + exfalso. exact (nonconstruct' _ _ _ _ eq_refl).
    + eapply (cofix_normal_forms_comparison_from_injectivity wfΣ heads);
        [exact smallerTypes|exact (el_comparison_below_of_type _ smallerTypes terms)|exact terms|
         exact bridge|exact converted|exact left|exact right|exact smaller].
    + exfalso. eapply (cofix_prim_normal_forms_no_confusion heads); eassumption.
    + exfalso. eapply cofix_neutral_bridge_no_confusion; eassumption.
  - destruct (certified_comparison_term_shape right).
    + exfalso. eapply prim_proof_normal_forms_no_confusion; eassumption.
    + exfalso. eapply prim_canonical_normal_forms_no_confusion; eassumption.
    + exfalso. eapply prim_lambda_normal_forms_no_confusion; eassumption.
    + exfalso. exact (nonconstruct' _ _ _ _ eq_refl).
    + exfalso. eapply (prim_cofix_normal_forms_no_confusion heads); eassumption.
    + eapply (prim_normal_forms_comparison_from_injectivity heads);
        [exact types|exact terms|eassumption|eassumption|exact bridge|exact left|exact right|exact converted|exact smaller].
    + exfalso. eapply (prim_neutral_normal_forms_no_confusion heads); eassumption.
  - destruct (certified_comparison_term_shape right).
    + exfalso. eapply neutral_proof_normal_forms_no_confusion; eassumption.
    + exfalso. eapply neutral_canonical_normal_forms_no_confusion; eassumption.
    + exfalso. eapply neutral_lambda_normal_forms_no_confusion; eassumption.
    + exfalso. exact (nonconstruct' _ _ _ _ eq_refl).
    + exfalso. eapply neutral_cofix_normal_forms_no_confusion; eassumption.
    + exfalso. eapply (neutral_prim_normal_forms_no_confusion heads); eassumption.
    + eapply neutral_normal_forms_declarative_comparison_step;
        [exact heads|exact smallerTypes|exact neutrals|eassumption|eassumption|
         exact bridge|exact left|exact right|exact converted|exact smaller].
Qed.

Definition constructor_normal_head (n : normal_form) : bool :=
  match n with nfConstruct _ _ _ _ => true | _ => false end.

(** Constructor certificates retain the declaration and distinguish record
    eta expansion from ordinary constructor normalization. *)
Inductive comparison_constructor_shape : normal_form -> Type :=
| ccs_other n : constructor_normal_head n = false -> comparison_constructor_shape n
| ccs_nonrecord i k X args md id cd :
    declared_constructor Σ (i, k) md id cd -> eta_record id = false ->
    comparison_constructor_shape (nfConstruct i k X args)
| ccs_record i u args md id cd :
    declared_constructor Σ (i, 0) md id cd -> eta_record id = true ->
    comparison_constructor_shape (nfConstruct i 0 (normal_instance u) args).
Derive Signature for comparison_constructor_shape.

Definition comparison_constructor_shape_property (j : normalization_judgment) : Type :=
  match j with
  | nj_normal _ _ n _ _ _ | nj_normal_whnf _ _ n _ _ _ => comparison_constructor_shape n
  | _ => unit
  end.

Lemma certified_comparison_constructor_shape {j} (h : certified_derivation Σ j) :
  comparison_constructor_shape_property j.
Proof.
  induction h; cbn [comparison_constructor_shape_property] in *; try exact tt.
  all: try solve [apply ccs_other; reflexivity].
  all: try solve [eapply ccs_nonrecord; eassumption].
  all: try solve [eapply ccs_record; eassumption].
  all: try assumption.
  2:{ apply ccs_other. destruct nA; reflexivity. }
  apply ccs_other. pose proof (normal_derivation_neutral_nf Σ _ h2) as shape.
  destruct n; cbn [neutral_nf constructor_normal_head] in *; try reflexivity; discriminate shape.
Qed.

Lemma nonrecord_constructor_whnf_positive_type_core
    {Γ t i k X args md id cd A nA s} :
  declared_constructor Σ (i, k) md id cd -> eta_record id = false ->
  Sort.is_sprop s = false -> is_up A = false ->
  deep_normal_whnf Σ Γ t (nfConstruct i k X args) A nA s ->
  declarative_positive_type Σ Γ A.
Proof.
  intros declared nonrecord relevant notUp cert.
  unfold deep_normal_whnf in cert. depelim cert; try discriminate; try nf_up_absurd.
  - eapply (nonrecord_ind_type_positive wfΣ); [exact (proj1 d)|eassumption|exact relevant|eassumption].
  - eapply (nonrecord_ind_type_positive wfΣ); [exact (proj1 d)|eassumption|exact relevant|eassumption].
  - exfalso. injection H as sameInd sameCtor sameInstance sameArgs. subst ind.
    pose proof (proj1 declared) as di. pose proof (proj1 d) as di'.
    unshelve eapply declared_inductive_to_gen in di, di'; tea.
    destruct (declared_inductive_inj di di') as [_ ->]. congruence.
  - pose proof (normal_derivation_neutral_nf Σ _ cert2) as impossible.
    discriminate impossible.
Qed.

(** A constructor may be read at a stuck lift of its inductive type; the
    positive type then sits under the lift (TO_REVIEW 1.12, note 23). *)
Lemma nonrecord_constructor_whnf_positive_type
    {Γ t i k X args md id cd A nA s} :
  declared_constructor Σ (i, k) md id cd -> eta_record id = false ->
  Sort.is_sprop s = false ->
  deep_normal_whnf Σ Γ t (nfConstruct i k X args) A nA s ->
  positive_under_lift Γ A.
Proof.
  intros declared nonrecord relevant cert.
  destruct (is_up A) eqn:lifted.
  - destruct A; cbn [is_up] in lifted; try discriminate lifted.
    unfold deep_normal_whnf in cert. depelim cert; try discriminate.
    + exfalso. pose proof (normal_derivation_neutral_nf Σ _ cert2) as impossible.
      discriminate impossible.
    + destruct (certified_whnf_up_body Σ Γ _ _ _ cert1) as [_ notUp].
      assert (relevant0 : Sort.is_sprop s0 = false).
      { rw (leq_sort_is_sprop (Σ := Σ) l). rw -relevant.
        symmetry. apply (leq_sort_is_sprop (Σ := Σ)). eapply eq_leq_sort.
        now apply normal_sort_eqb_spec. }
      exists A. split.
      * exact (nonrecord_constructor_whnf_positive_type_core declared nonrecord relevant0 notUp cert2).
      * exact (chain_lower (PCUICConversionBoundary.inversion_tUp t2).1 w l (chain_nil _ _ _)).
  - exists A. split; [|apply chain_nil].
    exact (nonrecord_constructor_whnf_positive_type_core declared nonrecord relevant lifted cert).
Qed.

Lemma nonrecord_constructor_positive_reduct
    {Γ t i k X args md id cd A nA s} :
  declared_constructor Σ (i, k) md id cd -> eta_record id = false ->
  deep_normal Σ Γ t (nfConstruct i k X args) A nA s ->
  ∑ t' A', deep_red_term Σ Γ t t' A' s × positive_under_lift Γ A'.
Proof.
  intros declared nonrecord cert. unfold deep_normal in cert. depelim cert; try discriminate.
  exists t', A'. split; [exact cert2|].
  exact (nonrecord_constructor_whnf_positive_type declared nonrecord e cert3).
Qed.

Theorem nonrecord_constructor_proof_normal_forms_no_confusion
    {Γ Δ t w i k X args md id cd p A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) md id cd -> eta_record id = false ->
  deep_normal Σ Γ t (nfConstruct i k X args) A nA s ->
  deep_normal Σ Δ w (nfProof p) B mA s' ->
  convSpec0 typing Σ Γ  t w T -> False.
Proof.
  intros bridge declared nonrecord left right converted.
  destruct (nonrecord_constructor_positive_reduct declared nonrecord left)
    as [t' [TL [reduced positive]]].
  destruct (normal_derivation_atom_sound wfΣ _ reduced) as [typed reduction].
  pose proof (conversion_retype wfΣ converted typed) as atPositive0.
  destruct (positive_under_lift_conv positive atPositive0) as [TL' [positive' atPositive]].
  destruct (proof_form_type_irrelevant right) as [sp [sorted irrelevant]].
  eapply (positive_type_not_irrelevant wfΣ injective normalizes positive').
  - exact (conv_typing wfΣ _  _ _ _ atPositive).2.
  - exact (normal_ctx_bridge_typing wfΣ bridge (deep_normal_soundness Σ _ _ _ _ _ _ right)).
  - exists sp. exact (normal_ctx_bridge_typing wfΣ bridge sorted, irrelevant).
Qed.

Theorem nonrecord_constructor_lambda_normal_forms_no_confusion
    {Γ Δ t w i k X args md id cd r sa sb dom cod body A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) md id cd -> eta_record id = false ->
  deep_normal Σ Γ t (nfConstruct i k X args) A nA s ->
  deep_normal Σ Δ w (nfLambda r sa sb dom cod body) B mA s' ->
  convSpec0 typing Σ Γ  t w T -> False.
Proof.
  intros bridge declared nonrecord left right converted.
  destruct (nonrecord_constructor_positive_reduct declared nonrecord left)
    as [t' [TL [redLeft positive]]].
  destruct (deep_normal_lambda_reduction_certificate Σ _ _ _ _ _ _ _ _ _ _ _ right) as [w' [TR [redRight form]]].
  destruct (deep_normal_whnf_lambda_inv Σ _ _ _ _ _ _ _ _ _ _ _ form)
    as [na [Dom [Cod [same rest]]]]. subst TR.
  pose proof (normal_reduct_conversion wfΣ bridge redLeft redRight converted) as atPositive0.
  destruct (positive_under_lift_conv positive atPositive0) as [TL' [positive' atPositive]].
  eapply (positive_type_not_product wfΣ injective normalizes positive').
  - exact (conv_typing wfΣ _  _ _ _ atPositive).2.
  - exact (normal_ctx_bridge_typing wfΣ bridge (normal_derivation_typing Σ _ form)).
Qed.

Theorem nonrecord_constructor_record_normal_forms_no_confusion
    {Γ Δ t w i k X nargs md id cd ind u args mdR idR cdR A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) md id cd -> eta_record id = false ->
  declared_constructor Σ (ind, 0) mdR idR cdR -> eta_record idR = true ->
  deep_normal Σ Γ t (nfConstruct i k X nargs) A nA s ->
  deep_normal Σ Δ w (nfConstruct ind 0 (normal_instance u) args) B mA s' ->
  convSpec0 typing Σ Γ  t w T -> False.
Proof.
  intros bridge declared nonrecord declaredR record left right converted.
  destruct (nonrecord_constructor_positive_reduct declared nonrecord left)
    as [t' [TL [redLeft positive]]].
  destruct (deep_normal_record_certificate wfΣ Δ w B mA s' ind u args mdR idR cdR
    declaredR record right)
    as [w' [AR [params [md' [id' [cd' [nIR [sIR [redRight [_ [declared' [typed rest]]]]]]]]]]]].
  pose proof (normal_reduct_conversion wfΣ bridge redLeft redRight converted) as atPositive0.
  destruct (positive_under_lift_conv positive atPositive0) as [TL' [positive' atPositive]].
  eapply (positive_type_not_eta_record wfΣ injective normalizes positive' (proj1 declaredR) record).
  - exact (conv_typing wfΣ _  _ _ _ atPositive).2.
  - exact (normal_ctx_bridge_typing wfΣ bridge typed).
Qed.

Theorem neutral_record_normal_forms_no_confusion
    {Γ Δ t w n ind u args md id cd A B nA mA s s' T} :
  neutral_nf n = true -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (ind, 0) md id cd -> eta_record id = true ->
  deep_normal Σ Γ t n A nA s ->
  deep_normal Σ Δ w (nfConstruct ind 0 (normal_instance u) args) B mA s' ->
  convSpec0 typing Σ Γ  t w T -> False.
Proof.
  intros shape bridge declared record left right converted.
  destruct (comparison_neutral_positive_reduct shape left)
    as [t' [TL [Tc [si [redLeft [neutral positive]]]]]].
  destruct (deep_normal_record_certificate wfΣ Δ w B mA s' ind u args md id cd
    declared record right)
    as [w' [AR [params [md' [id' [cd' [nIR [sIR [redRight [_ [declared' [typed rest]]]]]]]]]]]].
  pose proof (normal_reduct_conversion wfΣ bridge redLeft redRight converted) as atPositive0.
  destruct (positive_under_lift_conv positive atPositive0) as [TL' [positive' atPositive]].
  eapply (positive_type_not_eta_record wfΣ injective normalizes positive' (proj1 declared) record).
  - exact (conv_typing wfΣ _  _ _ _ atPositive).2.
  - exact (normal_ctx_bridge_typing wfΣ bridge typed).
Qed.

Theorem cofix_record_normal_forms_no_confusion
    {Γ Δ t w idx defs nargs ind u args md id cd A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (ind, 0) md id cd -> eta_record id = true ->
  deep_normal Σ Γ t (nfCoFix idx defs nargs) A nA s ->
  deep_normal Σ Δ w (nfConstruct ind 0 (normal_instance u) args) B mA s' ->
  convSpec0 typing Σ Γ  t w T -> False.
Proof.
  intros bridge declared record left right converted.
  unfold deep_normal in left. depelim left; try discriminate.
  destruct (cofix_whnf_positive_type wfΣ left3 e) as (A0 & typedPositive & positive).
  destruct (deep_normal_record_certificate wfΣ Δ w B mA s' ind u args md id cd
    declared record right)
    as [w' [AR [params [md' [id' [cd' [nIR [sIR [redRight [_ [declared' [typed rest]]]]]]]]]]]].
  pose proof (normal_reduct_conversion wfΣ bridge left2 redRight converted) as atPositive.
  eapply (positive_type_not_eta_record wfΣ injective normalizes positive (proj1 declared) record).
  - exact (conv_typing wfΣ _  _ _ _ (conversion_retype wfΣ atPositive typedPositive)).2.
  - exact (normal_ctx_bridge_typing wfΣ bridge typed).
Qed.

(** Restricted Prop elimination can discriminate constructors at a fresh
    neutral proposition. The two branch values are distinct local variables. *)
Theorem constructor_prop_tags_equal_from_case
    (heads : DeclarativeNeutralInjectivity Σ)
    {Γ ci p k k' u u' args args' brs oldT md id U X a b} :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) oldT ->
  is_allowed_ind_elimination id.(ind_kelim) sProp ->
  typing Σ Γ X (tSort sProp) -> whne Σ Γ X ->
  typing Σ Γ (tRel a) X -> typing Σ Γ (tRel b) X ->
  whne Σ Γ (tRel a) -> whne Σ Γ (tRel b) -> a <> b ->
  convSpec0 typing Σ Γ
    (tConstruct ci.(ci_ind) k u args) (tConstruct ci.(ci_ind) k' u' args') U ->
  k = k'.
Proof.
  intros declared relevant typed allowed typedX neutralX typedA typedB neutralA neutralB
    distinct converted.
  destruct (Nat.eq_dec k k') as [same|different]; [exact same|exfalso].
  assert (typedValues : forall j,
      typing Σ Γ (if Nat.eqb j k then tRel a else tRel b) X).
  { intro j. destruct (Nat.eqb j k); assumption. }
  pose proof (constructor_observer_values_convert injective normalizes
    (fun j => if Nat.eqb j k then tRel a else tRel b)
    declared relevant typed allowed typedX typedValues converted) as results.
  assert (differentTag : Nat.eqb k' k = false) by (apply Nat.eqb_neq; lia).
  rw Nat.eqb_refl differentTag in results.
  pose proof (declarative_neutral_injectivity heads Γ (tRel a) (tRel b) X
    (dpt_neutral Σ Γ X sProp neutralX typedX eq_refl) neutralA neutralB results) as agreement.
  pose proof (declarative_neutral_rel_left agreement) as sameVariable.
  injection sameVariable as sameIndex. congruence.
Qed.

Theorem prop_constructor_tags_equal
    (heads : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor ctor' md id cd u u' args args' U} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  id.(ind_sort) = sProp ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  convSpec0 typing Σ Γ
    (tConstruct ind ctor u args) (tConstruct ind ctor' u' args') U ->
  ctor = ctor'.
Proof.
  intros declared relevant prop finite noEta converted.
  pose proof (declared_prop_constructor_elimination declared prop) as allowed.
  pose proof (conv_typing wfΣ _  _ _ _ converted).1 as typed.
  pose proof (constructor_instance_consistent declared typed) as consistent.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.constructor_telescope_typing
    wfΣ declared typed) as walk.
  pose proof (type_Construct Σ Γ ind ctor u args md id cd (typing_wf_local typed)
    declared consistent walk) as principal.
  pose proof (PCUICConversionBoundary.conv_boundary_cstr_type_sorting
    (typing_wf_local typed) declared consistent walk) as sorted.
  rw prop in sorted.
  destruct (fresh_observer_proposition wfΣ sorted principal)
    as [wfFresh [typedVariableP [typedVariablep substitution]]].
  set (declarations :=
    [vass observer_proof_name sProp (tRel 0);
     vass observer_proposition_name (Sort.super sProp) (tSort sProp)]) in *.
  assert (judge : lift_typing typing Σ (Γ ,,, declarations)
    (j_vass_s observer_proof_name (tRel 1) sProp)).
  { split; [exact tt|]. exists sProp.
    split; [exact typedVariableP|]. now split. }
  pose proof (localenv_cons_abs wfFresh judge) as wfTwoProofs.
  set (extended := vass observer_proof_name sProp (tRel 1) :: declarations) in *.
  assert (typedP : typing Σ (Γ ,,, extended) (tRel 2) (tSort sProp)).
  { exact (type_Rel Σ _ 2 _ wfTwoProofs eq_refl). }
  assert (typedA : typing Σ (Γ ,,, extended) (tRel 0) (tRel 2)).
  { exact (type_Rel Σ _ 0 _ wfTwoProofs eq_refl). }
  assert (typedB : typing Σ (Γ ,,, extended) (tRel 1) (tRel 2)).
  { exact (type_Rel Σ _ 1 _ wfTwoProofs eq_refl). }
  pose proof (weakening_convSpec0_0 (wfΣ := wfΣ) (Γ' := extended)
    wfTwoProofs (typing_closed_context typed) converted) as liftedConversion.
  change (convSpec0 typing Σ (Γ ,,, extended)
    (tConstruct ind ctor u (map (lift0 3) args))
    (tConstruct ind ctor' u' (map (lift0 3) args')) (lift0 3 U)) in liftedConversion.
  pose proof (conv_typing wfΣ _  _ _ _ liftedConversion).1 as liftedTyped.
  destruct (constructor_at_parameterized_family declared liftedTyped)
    as [consistentLift [countLift principalLift]].
  pose proof (parameterized_case_observer_typing_with_lets
    (fun _ : nat => tRel 0) (proj1 declared) consistentLift countLift
    finite noEta allowed principalLift typedP (fun _ => typedA)) as observed.
  exact (constructor_prop_tags_equal_from_case
    (ci := mk_case_info ind md.(ind_npars) (relevance_of_sort (sProp : sort)))
    heads (proj1 declared) relevant observed
    allowed typedP (dn_whne_rel Σ (Γ ,,, extended) 2 eq_refl) typedA typedB
    (dn_whne_rel Σ (Γ ,,, extended) 0 eq_refl) (dn_whne_rel Σ (Γ ,,, extended) 1 eq_refl) ltac:(lia) liftedConversion).
Qed.

Theorem prop_constructor_normal_forms_comparison_step
    (heads : DeclarativeNeutralInjectivity Σ)
    {bound Γ Δ t v i k k' u u' nargs margs md id cd cd' A B nA mA s s' T} :
  term_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) md id cd ->
  declared_constructor Σ (i, k') md id cd' ->
  id.(ind_relevance) = Relevant -> id.(ind_sort) = sProp ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) nargs) A nA s ->
  deep_normal Σ Δ v (nfConstruct i k' (normal_instance u') margs) B mA s' ->
  convSpec0 typing Σ Γ  t v T ->
  nf_size (nfConstruct i k (normal_instance u) nargs) <= bound ->
  normal_form_eqb Σ (nfConstruct i k (normal_instance u) nargs)
    (nfConstruct i k' (normal_instance u') margs) = true.
Proof.
  intros terms bridge declared declared' relevant prop finite noEta
    left right converted smaller.
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Γ t A nA s
    i k u nargs md id cd declared noEta left)
    as (args & mdL & idL & cdL & TL & reduced & declaredL & formsL & typedL).
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Δ v B mA s'
    i k' u' margs md id cd' declared' noEta right)
    as (args' & mdR & idR & cdR & TR & reduced' & declaredR & formsR & typedR).
  pose proof (normal_reduct_conversion wfΣ bridge reduced reduced' converted) as atHeads.
  pose proof (prop_constructor_tags_equal heads declared relevant prop
    finite noEta atHeads) as tags. subst k'.
  pose proof (deep_normal_construct_plain_no_variance wfΣ declared noEta left) as plain.
  pose proof (prop_constructor_arguments_convert_with_lets wfΣ normalizes injective heads declared relevant
    prop finite noEta plain (declared_prop_constructor_elimination declared prop)
    atHeads) as agreement.
  pose proof (args_declarative_comparison_step terms bridge agreement formsL formsR
    ltac:(cbn [nf_size] in smaller; lia)) as argumentsEqual.
  pose proof (plain_constructor_instances wfΣ normalizes injective declared plain atHeads) as instances.
  cbn [normal_form_eqb]. rw !eqb_refl argumentsEqual andb_true_r.
  now apply normal_instance_eqb_spec.
Qed.

Theorem constructor_prop_neutral_distinct_from_case
    (heads : DeclarativeNeutralInjectivity Σ)
    {Γ ci p k u args brs oldT md id U neutral X a} :
  declared_inductive Σ ci.(ci_ind) md id -> id.(ind_relevance) = Relevant ->
  typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) oldT ->
  is_allowed_ind_elimination id.(ind_kelim) sProp ->
  typing Σ Γ X (tSort sProp) -> whne Σ Γ X ->
  typing Σ Γ (tRel a) X -> whne Σ Γ (tRel a) ->
  convSpec0 typing Σ Γ  (tConstruct ci.(ci_ind) k u args) neutral U ->
  whne Σ Γ neutral -> False.
Proof.
  intros declared relevant typed allowed typedX neutralX typedA neutralA converted neutralHead.
  set (values := fun _ : nat => tRel a).
  set (predctx := case_predicate_context ci.(ci_ind) md id p).
  set (q := constant_observer_predicate predctx p X sProp).
  set (ci' := mk_case_info ci.(ci_ind) ci.(ci_npar) Relevant).
  pose proof (constant_case_observer_typing values declared typed allowed
    typedX (fun _ => typedA)) as observed.
  pose proof (constructor_observer_reduction injective normalizes values declared relevant
    typed allowed typedX (fun _ => typedA)) as reduced.
  assert (matches : convSpec0 typing Σ Γ
    (tCase ci' q (tConstruct ci.(ci_ind) k u args) (constant_observer_branches brs values))
    (tCase ci' q neutral (constant_observer_branches brs values)) X).
  { apply (PCUICComputationalNormalSound.ComputationalSoundness.case_scrutinee_comparison_sound
      wfΣ observed).
    intros A atA. exact (PCUICNormalSound.conversion_retype wfΣ converted atA). }
  assert (results : convSpec0 typing Σ Γ  (tRel a)
    (tCase ci' q neutral (constant_observer_branches brs values)) X).
  { eapply conv_Trans;
      [exact (typing_closed_context typed)|now apply conv_Sym|exact matches]. }
  assert (stuck : whne Σ Γ (tCase ci' q neutral (constant_observer_branches brs values))).
  { eapply dn_whne_case;
      [exact declared|exact relevant|exact (conv_typing wfΣ _  _ _ _ converted).2
      |exact neutralHead]. }
  pose proof (declarative_neutral_injectivity heads Γ _ _ X
    (dpt_neutral Σ Γ X sProp neutralX typedX eq_refl) neutralA stuck results) as agreement.
  discriminate (declarative_neutral_rel_left agreement).
Qed.

Theorem prop_constructor_neutral_distinct
    (heads : DeclarativeNeutralInjectivity Σ)
    {Γ ind ctor md id cd u args neutral U} :
  declared_constructor Σ (ind, ctor) md id cd -> id.(ind_relevance) = Relevant ->
  id.(ind_sort) = sProp ->
  isCoFinite md.(ind_finite) = false -> eta_record id = false ->
  convSpec0 typing Σ Γ  (tConstruct ind ctor u args) neutral U ->
  whne Σ Γ neutral -> False.
Proof.
  intros declared relevant prop finite noEta converted neutralHead.
  pose proof (declared_prop_constructor_elimination declared prop) as allowed.
  pose proof (conv_typing wfΣ _  _ _ _ converted).1 as typed.
  pose proof (constructor_instance_consistent declared typed) as consistent.
  pose proof (PCUICComputationalNormalSound.ComputationalSoundness.constructor_telescope_typing
    wfΣ declared typed) as walk.
  pose proof (type_Construct Σ Γ ind ctor u args md id cd (typing_wf_local typed)
    declared consistent walk) as principal.
  pose proof (PCUICConversionBoundary.conv_boundary_cstr_type_sorting
    (typing_wf_local typed) declared consistent walk) as sorted.
  rw prop in sorted.
  destruct (fresh_observer_proposition wfΣ sorted principal)
    as [wfFresh [typedVariableP [typedVariablep substitution]]].
  set (declarations :=
    [vass observer_proof_name sProp (tRel 0);
     vass observer_proposition_name (Sort.super sProp) (tSort sProp)]) in *.
  pose proof (weakening_convSpec0_0 (wfΣ := wfΣ) (Γ' := declarations)
    wfFresh (typing_closed_context typed) converted) as liftedConversion.
  change (convSpec0 typing Σ (Γ ,,, declarations)
    (tConstruct ind ctor u (map (lift0 2) args)) (lift0 2 neutral) (lift0 2 U))
    in liftedConversion.
  pose proof (comparison_whne_weakening wfFresh neutralHead) as neutralLift.
  pose proof (conv_typing wfΣ _  _ _ _ liftedConversion).1 as liftedTyped.
  destruct (constructor_at_parameterized_family declared liftedTyped)
    as [consistentLift [countLift principalLift]].
  pose proof (parameterized_case_observer_typing_with_lets
    (fun _ : nat => tRel 0) (proj1 declared) consistentLift countLift
    finite noEta allowed principalLift typedVariableP (fun _ => typedVariablep))
    as observed.
  exact (constructor_prop_neutral_distinct_from_case
    (ci := mk_case_info ind md.(ind_npars) (relevance_of_sort (sProp : sort)))
    heads (proj1 declared) relevant observed
    allowed typedVariableP (dn_whne_rel Σ (Γ ,,, declarations) 1 eq_refl) typedVariablep
    (dn_whne_rel Σ (Γ ,,, declarations) 0 eq_refl) liftedConversion neutralLift).
Qed.

Lemma comparison_reduct_type_relevant {Γ t t' A s} :
  deep_red_term Σ Γ t t' A s -> Sort.is_sprop s = false -> is_relevant typing Σ Γ A.
Proof.
  intros cert relevant. unfold deep_red_term in cert. depelim cert.
  exists s. split; [assumption|]. constructor.
  destruct s; [discriminate relevant|reflexivity|reflexivity].
Qed.

Lemma comparison_relevance_bridge {Γ Δ A} :
  normal_ctx_bridge Σ Γ Δ -> is_relevant typing Σ Δ A -> is_relevant typing Σ Γ A.
Proof.
  intros bridge [s [sorted relevant]]. exists s.
  exact (normal_ctx_bridge_typing wfΣ bridge sorted, relevant).
Qed.

Lemma comparison_relevance_bridge_reverse {Γ Δ A} :
  normal_ctx_bridge Σ Γ Δ -> wf_local Σ Δ ->
  is_relevant typing Σ Γ A -> is_relevant typing Σ Δ A.
Proof.
  intros bridge wfΔ [s [sorted relevant]]. exists s.
  exact (normal_ctx_bridge_typing_reverse wfΣ bridge wfΔ sorted, relevant).
Qed.

Theorem coinductive_constructor_normal_forms_comparison_step
    (coinductive : CoinductiveConstructorInjectivity Σ)
    {bound Γ Δ t w i k u args md id cd j l v args' md' id' cd' A B nA mA s s' T} :
  term_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) md id cd -> eta_record id = false ->
  isCoFinite md.(ind_finite) = true ->
  declared_constructor Σ (j, l) md' id' cd' -> eta_record id' = false ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) args) A nA s ->
  deep_normal Σ Δ w (nfConstruct j l (normal_instance v) args') B mA s' ->
  convSpec0 typing Σ Γ  t w T ->
  nf_size (nfConstruct i k (normal_instance u) args) <= bound ->
  normal_form_eqb Σ (nfConstruct i k (normal_instance u) args)
    (nfConstruct j l (normal_instance v) args') = true.
Proof.
  intros terms bridge declared nonrecord finite declared' nonrecord' left right converted smaller.
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Γ t A nA s i k u args md id cd
    declared nonrecord left) as [xs [mdL [idL [cdL [TL [redLeft [declaredL [formsL typedL]]]]]]]].
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Δ w B mA s' j l v args' md' id' cd'
    declared' nonrecord' right) as [ys [mdR [idR [cdR [TR [redRight [declaredR [formsR typedR]]]]]]]].
  pose proof (normal_reduct_conversion wfΣ bridge redLeft redRight converted) as atHeads.
  pose proof (converted_constructor_inductives wfΣ injective normalizes atHeads) as same. subst j.
  pose proof (comparison_reduct_type_relevant redLeft (normal_construct_relevant_sort left)) as relevant.
  destruct (coinductive_constructor_arguments Σ coinductive Γ i k l u v xs ys md id cd TL
    declared finite nonrecord relevant atHeads) as [sameTag argumentConversions]. subst l.
  pose proof (args_declarative_comparison_step terms bridge argumentConversions formsL formsR
    ltac:(cbn [nf_size] in smaller; lia)) as argumentForms.
  pose proof (plain_constructor_instances wfΣ normalizes injective declared
    (deep_normal_construct_plain_no_variance wfΣ declared nonrecord left) atHeads) as instances.
  cbn [normal_form_eqb]. rw !eqb_refl argumentForms andb_true_r.
  now apply normal_instance_eqb_spec.
Qed.

Theorem coinductive_constructor_neutral_bridge_no_confusion
    (coinductive : CoinductiveConstructorInjectivity Σ)
    {Γ Δ t w i k X args md id cd m A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ -> declared_constructor Σ (i, k) md id cd ->
  eta_record id = false -> isCoFinite md.(ind_finite) = true ->
  deep_normal Σ Γ t (nfConstruct i k X args) A nA s ->
  neutral_nf m = true -> deep_normal Σ Δ w m B mA s' ->
  convSpec0 typing Σ Γ  t w T -> False.
Proof.
  intros bridge declared nonrecord finite left shape right converted.
  destruct (deep_normal_construct_head_certificate wfΣ declared nonrecord left) as [uC [xs [md' [id' [cd' [TL [redLeft rest]]]]]]].
  destruct (comparison_neutral_positive_reduct shape right)
    as [w' [TR [Tc [si [redRight [neutral positive]]]]]].
  pose proof (normal_reduct_conversion wfΣ bridge redLeft redRight converted) as atHeads.
  pose proof (typing_wf_local (deep_normal_soundness Σ _ _ _ _ _ _ right)) as wfΔ.
  pose proof (comparison_reduct_type_relevant redLeft (normal_construct_relevant_sort left)) as relevant.
  exact (coinductive_constructor_not_opaque Σ coinductive Δ i k uC xs md id cd w' TL
    declared finite nonrecord (comparison_relevance_bridge_reverse bridge wfΔ relevant)
    (doh_neutral Σ Δ w' (normal_derivation_neutral_whne wfΣ neutral))
    (normal_ctx_bridge_conv_reverse wfΣ bridge wfΔ atHeads)).
Qed.

Theorem neutral_coinductive_constructor_bridge_no_confusion
    (coinductive : CoinductiveConstructorInjectivity Σ)
    {Γ Δ t w n i k X args md id cd A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ -> declared_constructor Σ (i, k) md id cd ->
  eta_record id = false -> isCoFinite md.(ind_finite) = true ->
  neutral_nf n = true -> deep_normal Σ Γ t n A nA s ->
  deep_normal Σ Δ w (nfConstruct i k X args) B mA s' ->
  convSpec0 typing Σ Γ  t w T -> False.
Proof.
  intros bridge declared nonrecord finite shape left right converted.
  destruct (comparison_neutral_positive_reduct shape left)
    as [t' [TL [Tc [si [redLeft [neutral positive]]]]]].
  destruct (deep_normal_construct_head_certificate wfΣ declared nonrecord right) as [uC [xs [md' [id' [cd' [TR [redRight rest]]]]]]].
  pose proof (normal_reduct_conversion wfΣ bridge redLeft redRight converted) as atHeads.
  destruct (normal_derivation_atom_sound wfΣ _ redRight) as [typed reduction].
  pose proof (normal_ctx_bridge_typing wfΣ bridge (conv_typing wfΣ _  _ _ _ reduction).2) as typedHere.
  pose proof (conversion_retype wfΣ (conv_Sym typing Σ Γ  _ _ _ atHeads) typedHere) as atTR.
  pose proof (comparison_reduct_type_relevant redRight (normal_construct_relevant_sort right)) as relevant.
  exact (coinductive_constructor_not_opaque Σ coinductive Γ i k uC xs md id cd t' TR
    declared finite nonrecord (comparison_relevance_bridge bridge relevant)
    (doh_neutral Σ Γ t' (normal_derivation_neutral_whne wfΣ neutral)) atTR).
Qed.

Theorem coinductive_constructor_cofix_bridge_no_confusion
    (coinductive : CoinductiveConstructorInjectivity Σ)
    {Γ Δ t w i k X args md id cd idx defs nargs A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ -> declared_constructor Σ (i, k) md id cd ->
  eta_record id = false -> isCoFinite md.(ind_finite) = true ->
  deep_normal Σ Γ t (nfConstruct i k X args) A nA s ->
  deep_normal Σ Δ w (nfCoFix idx defs nargs) B mA s' ->
  convSpec0 typing Σ Γ  t w T -> False.
Proof.
  intros bridge declared nonrecord finite left right converted.
  destruct (deep_normal_construct_head_certificate wfΣ declared nonrecord left) as [uC [xs [md' [id' [cd' [TL [redLeft rest]]]]]]].
  destruct (deep_normal_cofix_certificate right)
    as [defs' [decl [ys [R [TR [redRight rest']]]]]].
  pose proof (normal_reduct_conversion wfΣ bridge redLeft redRight converted) as atHeads.
  exact (coinductive_constructor_not_opaque Σ coinductive Γ i k uC xs md id cd _ TL
    declared finite nonrecord
    (comparison_reduct_type_relevant redLeft (normal_construct_relevant_sort left))
    (doh_cofix Σ Γ defs' idx ys) atHeads).
Qed.

Theorem cofix_coinductive_constructor_bridge_no_confusion
    (coinductive : CoinductiveConstructorInjectivity Σ)
    {Γ Δ t w idx defs nargs i k X args md id cd A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ -> declared_constructor Σ (i, k) md id cd ->
  eta_record id = false -> isCoFinite md.(ind_finite) = true ->
  deep_normal Σ Γ t (nfCoFix idx defs nargs) A nA s ->
  deep_normal Σ Δ w (nfConstruct i k X args) B mA s' ->
  convSpec0 typing Σ Γ  t w T -> False.
Proof.
  intros bridge declared nonrecord finite left right converted.
  destruct (deep_normal_cofix_certificate left)
    as [defs' [decl [ys [R [TL [redLeft rest']]]]]].
  destruct (deep_normal_construct_head_certificate wfΣ declared nonrecord right) as [uC [xs [md' [id' [cd' [TR [redRight rest]]]]]]].
  pose proof (normal_reduct_conversion wfΣ bridge redLeft redRight converted) as atHeads.
  destruct (normal_derivation_atom_sound wfΣ _ redRight) as [typed reduction].
  pose proof (normal_ctx_bridge_typing wfΣ bridge (conv_typing wfΣ _  _ _ _ reduction).2) as typedHere.
  pose proof (conversion_retype wfΣ (conv_Sym typing Σ Γ  _ _ _ atHeads) typedHere) as atTR.
  exact (coinductive_constructor_not_opaque Σ coinductive Γ i k uC xs md id cd _ TR
    declared finite nonrecord
    (comparison_relevance_bridge bridge
      (comparison_reduct_type_relevant redRight (normal_construct_relevant_sort right)))
    (doh_cofix Σ Γ defs' idx ys) atTR).
Qed.

(** These are exactly the declaration checks used by the generated
    constructor discriminators and field observers. *)
Definition constructor_observer_ready (md : mutual_inductive_body) (id : one_inductive_body) : bool :=
  (match id.(ind_relevance) with Relevant => true | Irrelevant => false end) &&
  negb (isCoFinite md.(ind_finite)) &&
  (is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) ||
   Sort.is_prop id.(ind_sort)).

Lemma type_constructor_observer_ready {i k md id cd} :
  declared_constructor Σ (i, k) md id cd ->
  Sort.to_family id.(ind_sort) = Sort.fType -> id.(ind_relevance) = Relevant ->
  isCoFinite md.(ind_finite) = false -> constructor_observer_ready md id = true.
Proof.
  intros declared predicative relevant finite.
  pose proof (declared_type_constructor_elimination declared predicative) as allowed.
  unfold constructor_observer_ready.
  rw relevant finite allowed. reflexivity.
Qed.

Lemma prop_constructor_observer_ready md id :
  id.(ind_sort) = sProp -> id.(ind_relevance) = Relevant ->
  isCoFinite md.(ind_finite) = false -> constructor_observer_ready md id = true.
Proof.
  intros prop relevant finite.
  unfold constructor_observer_ready.
  rw prop relevant finite. now rw orb_true_r.
Qed.

Lemma constructor_observer_ready_spec md id :
  constructor_observer_ready md id = true ->
  (id.(ind_relevance) = Relevant) ×
  (isCoFinite md.(ind_finite) = false) ×
  ((is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort) = true) +
   (id.(ind_sort) = sProp)).
Proof.
  unfold constructor_observer_ready.
  move/andP=> [/andP [relevant finite] allowed].
  split; [destruct id.(ind_relevance); [reflexivity|discriminate relevant]|].
  split; [now apply negb_true_iff|].
  destruct (is_allowed_ind_elimination id.(ind_kelim) (Sort.super observer_tag_sort)) eqn:large.
  - left. reflexivity.
  - right. cbn in allowed.
    destruct id.(ind_sort); try discriminate allowed; reflexivity.
Qed.

Theorem observable_constructor_neutral_bridge_no_confusion
    (heads : DeclarativeNeutralInjectivity Σ)
    {Γ Δ t w i k X args md id cd m A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ -> declared_constructor Σ (i, k) md id cd ->
  eta_record id = false -> constructor_observer_ready md id = true ->
  deep_normal Σ Γ t (nfConstruct i k X args) A nA s ->
  neutral_nf m = true -> deep_normal Σ Δ w m B mA s' ->
  convSpec0 typing Σ Γ  t w T -> False.
Proof.
  intros bridge declared nonrecord ready left shape right converted.
  destruct (constructor_observer_ready_spec md id ready)
    as [relevant [finite allowed]].
  destruct (deep_normal_construct_head_certificate wfΣ declared nonrecord left) as [uC [xs [md' [id' [cd' [TL [redLeft rest]]]]]]].
  destruct (comparison_neutral_positive_reduct shape right)
    as [w' [TR [Tc [si [redRight [neutral positive]]]]]].
  pose proof (normal_reduct_conversion wfΣ bridge redLeft redRight converted) as atHeads.
  pose proof (typing_wf_local (deep_normal_soundness Σ _ _ _ _ _ _ right)) as wfΔ.
  pose proof (normal_ctx_bridge_conv_reverse wfΣ bridge wfΔ atHeads) as atHeadsΔ.
  destruct allowed as [allowed|prop].
  - exact (parameterized_constructor_neutral_distinct_with_lets injective normalizes declared relevant
      finite nonrecord allowed atHeadsΔ (normal_derivation_neutral_whne wfΣ neutral)).
  - exact (prop_constructor_neutral_distinct heads declared relevant prop
      finite nonrecord atHeadsΔ (normal_derivation_neutral_whne wfΣ neutral)).
Qed.

Theorem neutral_observable_constructor_bridge_no_confusion
    (heads : DeclarativeNeutralInjectivity Σ)
    {Γ Δ t w n i k X args md id cd A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ -> declared_constructor Σ (i, k) md id cd ->
  eta_record id = false -> constructor_observer_ready md id = true ->
  neutral_nf n = true -> deep_normal Σ Γ t n A nA s ->
  deep_normal Σ Δ w (nfConstruct i k X args) B mA s' ->
  convSpec0 typing Σ Γ  t w T -> False.
Proof.
  intros bridge declared nonrecord ready shape left right converted.
  destruct (constructor_observer_ready_spec md id ready)
    as [relevant [finite allowed]].
  destruct (comparison_neutral_positive_reduct shape left)
    as [t' [TL [Tc [si [redLeft [neutral positive]]]]]].
  destruct (deep_normal_construct_head_certificate wfΣ declared nonrecord right) as [uC [xs [md' [id' [cd' [TR [redRight rest]]]]]]].
  pose proof (normal_reduct_conversion wfΣ bridge redLeft redRight converted) as atHeads.
  destruct allowed as [allowed|prop].
  - exact (parameterized_constructor_neutral_distinct_with_lets injective normalizes declared relevant
      finite nonrecord allowed (conv_Sym typing Σ Γ  _ _ _ atHeads)
      (normal_derivation_neutral_whne wfΣ neutral)).
  - exact (prop_constructor_neutral_distinct heads declared relevant prop
      finite nonrecord (conv_Sym typing Σ Γ  _ _ _ atHeads)
      (normal_derivation_neutral_whne wfΣ neutral)).
Qed.

Theorem cofix_finite_constructor_bridge_no_confusion
    {Γ Δ t w idx defs nargs i k X args md id cd A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ -> declared_constructor Σ (i, k) md id cd ->
  eta_record id = false -> isCoFinite md.(ind_finite) = false ->
  deep_normal Σ Γ t (nfCoFix idx defs nargs) A nA s ->
  deep_normal Σ Δ w (nfConstruct i k X args) B mA s' ->
  convSpec0 typing Σ Γ  t w T -> False.
Proof.
  intros bridge declared nonrecord finite left right converted.
  destruct (deep_normal_cofix_certificate left)
    as [defs' [decl [xs [R [TL [redLeft rest]]]]]].
  destruct (deep_normal_construct_head_certificate wfΣ declared nonrecord right) as [uC [ys [md' [id' [cd' [TR [redRight rest']]]]]]].
  pose proof (normal_reduct_conversion wfΣ bridge redLeft redRight converted) as atHeads.
  exact (finite_constructor_not_cofix wfΣ injective normalizes declared finite
    (conv_Sym typing Σ Γ  _ _ _ atHeads)).
Qed.

Theorem observable_constructor_normal_forms_comparison_step
    (heads : DeclarativeNeutralInjectivity Σ)
    {bound Γ Δ t w i k u args md id cd j l v args' md' id' cd' A B nA mA s s' T} :
  term_comparison_below Σ bound -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) md id cd -> eta_record id = false ->
  constructor_observer_ready md id = true ->
  declared_constructor Σ (j, l) md' id' cd' -> eta_record id' = false ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) args) A nA s ->
  deep_normal Σ Δ w (nfConstruct j l (normal_instance v) args') B mA s' ->
  convSpec0 typing Σ Γ  t w T ->
  nf_size (nfConstruct i k (normal_instance u) args) <= bound ->
  normal_form_eqb Σ (nfConstruct i k (normal_instance u) args)
    (nfConstruct j l (normal_instance v) args') = true.
Proof.
  intros terms bridge declared nonrecord ready declared' nonrecord' left right converted smaller.
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Γ t A nA s i k u args md id cd
    declared nonrecord left) as [xs [mdL [idL [cdL [TL [redLeft rest]]]]]].
  destruct (deep_normal_construct_nonrecord_certificate wfΣ Δ w B mA s' j l v args' md' id' cd'
    declared' nonrecord' right) as [ys [mdR [idR [cdR [TR [redRight rest']]]]]].
  pose proof (normal_reduct_conversion wfΣ bridge redLeft redRight converted) as atHeads.
  pose proof (converted_constructor_inductives wfΣ injective normalizes atHeads) as same. subst j.
  pose proof (proj1 declared) as di. pose proof (proj1 declared') as di'.
  unshelve eapply declared_inductive_to_gen in di, di'; tea.
  destruct (declared_inductive_inj di di') as [sameMd sameId]. subst md' id'.
  destruct (constructor_observer_ready_spec md id ready)
    as [relevant [finite allowed]].
  destruct allowed as [allowed|prop].
  - eapply (parameterized_constructor_normal_forms_comparison_step_with_lets wfΣ normalizes injective heads);
      [exact terms|exact bridge|exact declared|exact declared'|exact relevant|
       exact finite|exact nonrecord|exact allowed|exact left|exact right|exact converted|exact smaller].
  - eapply (prop_constructor_normal_forms_comparison_step heads);
      [exact terms|exact bridge|exact declared|exact declared'|exact relevant|exact prop|exact finite|exact nonrecord|exact left|exact right|exact converted|exact smaller].
Qed.

Lemma constructor_whnf_relevance_core {Γ t i k X args md id cd A nA s} :
 declared_constructor Σ (i,k) md id cd -> eta_record id = false ->
 Sort.is_sprop s = false -> is_up A = false ->
 deep_normal_whnf Σ Γ t (nfConstruct i k X args) A nA s ->
 id.(ind_relevance) = Relevant.
Proof.
 intros declared nonrecord relevant notUp cert.
 unfold deep_normal_whnf in cert. depelim cert; try discriminate; try nf_up_absurd.
 - injection H as sameInd sameCtor sameInstance sameArgs. subst i0.
   pose proof (nonrecord_ind_type_positive wfΣ (proj1 d) e relevant cert1) as positive.
   depelim positive.
   + pose proof (proj1 declared) as di. pose proof d0 as di'.
     unshelve eapply declared_inductive_to_gen in di, di'; tea.
     destruct (declared_inductive_inj di di') as [sameMd sameId]. subst mdecl0 idecl0.
     pose proof (ind_relevance_compat (on_declared_inductive (proj1 declared)).2) as rel.
     destruct id.(ind_sort), id.(ind_relevance); cbn in *; try discriminate; reflexivity.
   + exfalso. now eapply deep_whne_not_ind.
 - injection H as sameInd sameCtor sameInstance sameArgs. subst i0.
   pose proof (nonrecord_ind_type_positive wfΣ (proj1 d) e relevant cert1) as positive.
   depelim positive.
   + pose proof (proj1 declared) as di. pose proof d0 as di'.
     unshelve eapply declared_inductive_to_gen in di, di'; tea.
     destruct (declared_inductive_inj di di') as [sameMd sameId]. subst mdecl0 idecl0.
     pose proof (ind_relevance_compat (on_declared_inductive (proj1 declared)).2) as rel.
     destruct id.(ind_sort), id.(ind_relevance); cbn in *; try discriminate; reflexivity.
   + exfalso. now eapply deep_whne_not_ind.
 - exfalso. injection H as sameInd sameCtor sameInstance sameArgs. subst ind.
   pose proof (proj1 declared) as di. pose proof (proj1 d) as di'.
   unshelve eapply declared_inductive_to_gen in di, di'; tea.
   destruct (declared_inductive_inj di di') as [_ ->]. congruence.
 - pose proof (normal_derivation_neutral_nf Σ _ cert2) as impossible.
   discriminate impossible.
Qed.

(** The constructor may be read at a stuck lift of its inductive type; the
    inner reading is at a relevant sort as well (TO_REVIEW 1.12, note 23). *)
Lemma constructor_whnf_relevance {Γ t i k X args md id cd A nA s} :
 declared_constructor Σ (i,k) md id cd -> eta_record id = false ->
 Sort.is_sprop s = false ->
 deep_normal_whnf Σ Γ t (nfConstruct i k X args) A nA s ->
 id.(ind_relevance) = Relevant.
Proof.
  intros declared nonrecord relevant cert.
  destruct (is_up A) eqn:lifted.
  - destruct A; cbn [is_up] in lifted; try discriminate lifted.
    unfold deep_normal_whnf in cert. depelim cert; try discriminate.
    + exfalso. pose proof (normal_derivation_neutral_nf Σ _ cert2) as impossible.
      discriminate impossible.
    + destruct (certified_whnf_up_body Σ Γ _ _ _ cert1) as [_ notUp].
      assert (relevant0 : Sort.is_sprop s0 = false).
      { rw (leq_sort_is_sprop (Σ := Σ) l). rw -relevant.
        symmetry. apply (leq_sort_is_sprop (Σ := Σ)). eapply eq_leq_sort.
        now apply normal_sort_eqb_spec. }
      exact (constructor_whnf_relevance_core declared nonrecord relevant0 notUp cert2).
  - exact (constructor_whnf_relevance_core declared nonrecord relevant lifted cert).
Qed.

Lemma constructor_normal_relevance {Γ t i k X args md id cd A nA s} :
  declared_constructor Σ (i, k) md id cd -> eta_record id = false ->
  deep_normal Σ Γ t (nfConstruct i k X args) A nA s ->
  id.(ind_relevance) = Relevant.
Proof.
  intros declared nonrecord cert.
  unfold deep_normal in cert. depelim cert; try discriminate.
  eapply constructor_whnf_relevance; eassumption.
Qed.

Lemma declared_finite_relevant_constructor_observer_ready {i k md id cd} :
  declared_constructor Σ (i, k) md id cd -> id.(ind_relevance) = Relevant ->
  isCoFinite md.(ind_finite) = false -> constructor_observer_ready md id = true.
Proof.
  intros declared relevant finite.
  pose proof (ind_relevance_compat (on_declared_inductive (proj1 declared)).2) as rel.
  rw relevant in rel.
  destruct id.(ind_sort) eqn:sort.
  - discriminate rel.
  - exact (prop_constructor_observer_ready md id sort relevant finite).
  - exact (type_constructor_observer_ready declared ltac:(rw sort; reflexivity) relevant finite).
Qed.

(** A block compared up to its variance has the masked constructor form on
    both sides: the form is fixed by the declaration (note 132.4). *)
Lemma plain_masked_constructor_forms_no_confusion
    {Γ Δ t w i j k l u X Y args md id cd A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) md id cd -> eta_record id = false ->
  deep_normal Σ Γ t (nfConstruct i k (normal_instance u) args) A nA s ->
  deep_normal Σ Δ w (nfConstruct j l (nfCons nfNil X) Y) B mA s' ->
  convSpec0 typing Σ Γ t w T -> False.
Proof.
  intros bridge declared nonrecord left right converted.
  pose proof (deep_normal_construct_plain_no_variance wfΣ declared nonrecord left) as plain.
  destruct (deep_normal_construct_head_certificate wfΣ declared nonrecord left)
    as (u1 & xs & mdL & idL & cdL & TL & redLeft & _).
  destruct (PCUICNormalSoundVariance.deep_normal_constructV_certificate _ _ _ _ _ _ _ _ _ right)
    as (u2 & ys & mdR & idR & cdR & vr & nargs & nT & sT & TR & redRight & _ & declaredR
        & variance & _).
  pose proof (normal_reduct_conversion wfΣ bridge redLeft redRight converted) as atHeads.
  pose proof (converted_constructor_inductives wfΣ injective normalizes atHeads) as same. subst j.
  pose proof (proj1 declared) as di. pose proof (proj1 declaredR) as di'.
  unshelve eapply declared_inductive_to_gen in di, di'; tea.
  destruct (declared_inductive_inj di di') as [sameMd sameId]. subst mdR idR. congruence.
Qed.

Lemma masked_plain_constructor_forms_no_confusion
    {Γ Δ t w i j k l u X Y args md id cd A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (j, l) md id cd -> eta_record id = false ->
  deep_normal Σ Γ t (nfConstruct i k (nfCons nfNil X) Y) A nA s ->
  deep_normal Σ Δ w (nfConstruct j l (normal_instance u) args) B mA s' ->
  convSpec0 typing Σ Γ t w T -> False.
Proof.
  intros bridge declared nonrecord left right converted.
  pose proof (deep_normal_construct_plain_no_variance wfΣ declared nonrecord right) as plain.
  destruct (deep_normal_construct_head_certificate wfΣ declared nonrecord right)
    as (u1 & xs & mdR & idR & cdR & TR & redRight & _).
  destruct (PCUICNormalSoundVariance.deep_normal_constructV_certificate _ _ _ _ _ _ _ _ _ left)
    as (u2 & ys & mdL & idL & cdL & vr & nargs & nT & sT & TL & redLeft & _ & declaredL
        & variance & _).
  pose proof (normal_reduct_conversion wfΣ bridge redLeft redRight converted) as atHeads.
  pose proof (converted_constructor_inductives wfΣ injective normalizes atHeads) as same. subst j.
  pose proof (proj1 declared) as di. pose proof (proj1 declaredL) as di'.
  unshelve eapply declared_inductive_to_gen in di, di'; tea.
  destruct (declared_inductive_inj di di') as [sameMd sameId]. subst mdL idL. congruence.
Qed.

(** Two converted constructors of a block compared up to its variance: the
    tags and the fields agree by the observers, which never read the
    parameters; the masked instances agree by the variance; the node types
    are related by a chain, since both type the same converted terms, and are
    compared as elements (notes 129, 132.4, 135). *)
Theorem masked_constructor_normal_forms_comparison_step
    (heads : DeclarativeNeutralInjectivity Σ)
    {bound Γ Δ t w i j k l X Y X' Y' md id cd A B nA mA s s' T} :
  el_comparison_below Σ bound -> term_comparison_below Σ bound ->
  normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) md id cd -> eta_record id = false ->
  deep_normal Σ Γ t (nfConstruct i k (nfCons nfNil X) Y) A nA s ->
  deep_normal Σ Δ w (nfConstruct j l (nfCons nfNil X') Y') B mA s' ->
  convSpec0 typing Σ Γ t w T ->
  nf_size (nfConstruct i k (nfCons nfNil X) Y) <= bound ->
  normal_form_eqb Σ (nfConstruct i k (nfCons nfNil X) Y)
    (nfConstruct j l (nfCons nfNil X') Y') = true.
Proof.
  intros els terms bridge declared nonrecord left right converted smaller.
  pose proof (constructor_normal_relevance declared nonrecord left) as relevant.
  destruct (PCUICNormalSoundVariance.deep_normal_constructV_certificate _ _ _ _ _ _ _ _ _ left)
    as (u & args & mdL & idL & cdL & vr & nargs & nT & sT & TL & redLeft & typedL & declaredL
        & variance & eX & eY & formsL & nodeL).
  destruct (PCUICNormalSoundVariance.deep_normal_constructV_certificate _ _ _ _ _ _ _ _ _ right)
    as (u' & args' & mdR & idR & cdR & vr' & nargs' & nT' & sT' & TR & redRight & typedR
        & declaredR & variance' & eX' & eY' & formsR & nodeR).
  subst X Y X' Y'.
  pose proof (normal_reduct_conversion wfΣ bridge redLeft redRight converted) as atHeads.
  pose proof (converted_constructor_inductives wfΣ injective normalizes atHeads) as same. subst j.
  pose proof declared as dg. pose proof declaredL as dgL.
  unshelve eapply declared_constructor_to_gen in dg, dgL; tea.
  destruct (declared_constructor_inj dg dgL) as [eMd [eId eCd]]. subst mdL idL cdL.
  clear dg dgL.
  pose proof (proj1 declared) as di. pose proof (proj1 declaredR) as di'.
  unshelve eapply declared_inductive_to_gen in di, di'; tea.
  destruct (declared_inductive_inj di di') as [sameMd sameId]. subst mdR idR. clear di di'.
  assert (vr' = vr) as -> by congruence.
  destruct (ind_var_movable _ _ _ _ variance) as [movable declaredVariance].
  pose proof (ind_movable_finite _ _ _ movable) as finite.
  pose proof (declared_finite_relevant_constructor_observer_ready declared relevant finite)
    as ready.
  destruct (constructor_observer_ready_spec md id ready) as [_ [_ allowed]].
  assert (tags : k = l).
  { destruct allowed as [allowed|prop].
    - exact (parameterized_constructor_tags_equal_with_lets injective normalizes declared
        relevant finite nonrecord allowed atHeads).
    - exact (prop_constructor_tags_equal heads declared relevant prop finite nonrecord atHeads). }
  subst l.
  pose proof declared as dg. pose proof declaredR as dgR.
  unshelve eapply declared_constructor_to_gen in dg, dgR; tea.
  destruct (declared_constructor_inj dg dgR) as [_ [_ eCd]]. subst cdR. clear dg dgR.
  assert (fields : All2 (fun a b => ∑ T, convSpec0 typing Σ Γ a b T)
    (skipn md.(ind_npars) args) (skipn md.(ind_npars) args')).
  { destruct allowed as [allowed|prop].
    - exact (parameterized_constructor_fields_convert_with_lets wfΣ normalizes injective heads
        declared relevant finite nonrecord allowed atHeads).
    - exact (prop_constructor_fields_convert_with_lets wfΣ normalizes injective heads
        declared relevant prop finite nonrecord
        (declared_prop_constructor_elimination declared prop) atHeads). }
  destruct (typing_construct_origin typedL i k u args eq_refl) as [md1 [id1 [cd1 [hd1 cu]]]].
  destruct (typing_construct_origin typedR i k u' args' eq_refl) as [md2 [id2 [cd2 [hd2 cu']]]].
  pose proof declared as dg. pose proof hd1 as dg1. pose proof hd2 as dg2.
  unshelve eapply declared_constructor_to_gen in dg, dg1, dg2; tea.
  destruct (declared_constructor_inj dg dg1) as [eMd [eId eCd]]. subst md1 id1 cd1.
  destruct (declared_constructor_inj dg dg2) as [eMd [eId eCd]]. subst md2 id2 cd2.
  clear dg dg1 dg2.
  pose proof (PCUICIndMovable.declared_variance_length i u vr md id (proj1 declared) declaredVariance cu) as hlv.
  assert (instances : cmp_universe_instance_variance (eq_universe Σ) vr u u').
  { destruct (converted_constructor_instances wfΣ injective normalizes atHeads)
      as [equal|(md0 & id0 & v0 & declared0 & variance0 & related)].
    - exact (cmp_variance_of_eq vr u u' hlv equal).
    - pose proof (proj1 declared) as di. pose proof declared0 as di'.
      unshelve eapply declared_inductive_to_gen in di, di'; tea.
      destruct (declared_inductive_inj di di') as [sameMd sameId]. subst md0 id0.
      assert (v0 = vr) as -> by congruence. exact related. }
  pose proof (masked_instance_cmp_eqb vr u u' instances) as masks.
  pose proof (normal_derivation_typing Σ _ formsL) as ca. cbn in ca.
  pose proof (normal_derivation_typing Σ _ formsR) as cb0. cbn in cb0.
  pose proof (normal_ctx_bridge_ctx_inst wfΣ bridge cb0) as cb.
  pose proof (typing_wf_local typedL) as wfΓ.
  pose proof (type_Construct Σ Γ i k u args md id cd wfΓ declared cu ca) as tL.
  pose proof (type_Construct Σ Γ i k u' args' md id cd wfΓ declared cu' cb) as tR.
  destruct (conv_typing wfΣ _ _ _ _ atHeads) as [atL atR].
  pose proof (chain_trans (typing_unique wfΣ _ _ _ _ tL atL)
    (chain_sym (typing_unique wfΣ _ _ _ _ tR atR))) as nodes.
  assert (sizeT : nf_size nT < bound) by (cbn [nf_size] in smaller; lia).
  pose proof (els nT sizeT Γ Δ _ _ nT' sT sT' bridge nodeL nodeR nodes) as nodeForms.
  destruct (PCUICNormalSoundVariance.deep_args_skipn Γ md.(ind_npars) _ _ _ formsL) as [Ξ1 ha1].
  destruct (PCUICNormalSoundVariance.deep_args_skipn Δ md.(ind_npars) _ _ _ formsR) as [Ξ2 hb1].
  assert (sizeF : nf_size (nf_skipn md.(ind_npars) nargs) <= bound)
    by (cbn [nf_size] in smaller; lia).
  pose proof (args_declarative_comparison_step terms bridge fields ha1 hb1 sizeF)
    as fieldForms.
  cbn [normal_form_eqb].
  rw !eqb_refl. cbn [andb].
  repeat (apply andb_true_iff; split);
    first [exact masks|exact fieldForms|exact nodeForms|reflexivity|apply eqb_refl].
Qed.

(** Finite constructor declarations outside observer coverage are excluded
    by certified normalization and the checked elimination metadata. *)
Definition unobserved_constructor_normal_head (n : normal_form) : Prop :=
  exists i k X args md id cd,
    n = nfConstruct i k X args /\
    declared_constructor Σ (i, k) md id cd /\ eta_record id = false /\
    isCoFinite md.(ind_finite) = false /\
    constructor_observer_ready md id = false.

Definition unobserved_constructor_term_comparison_below (bound : nat) : Type :=
  forall n, nf_size n < bound -> forall Γ Δ t u A B m nA mA s s' T,
    normal_ctx_bridge Σ Γ Δ ->
    deep_normal Σ Γ t n A nA s -> deep_normal Σ Δ u m B mA s' ->
    convSpec0 typing Σ Γ  t u T ->
    unobserved_constructor_normal_head n + unobserved_constructor_normal_head m ->
    normal_form_eqb Σ n m = true.

Lemma unobserved_constructor_normal_head_impossible {Γ t n A nA s} :
  deep_normal Σ Γ t n A nA s -> unobserved_constructor_normal_head n -> False.
Proof.
  intros cert [i [k [u [args [md [id [cd [same [declared [nonrecord [finite unavailable]]]]]]]]]]].
  subst n.
  pose proof (constructor_normal_relevance declared nonrecord cert) as relevant.
  pose proof (declared_finite_relevant_constructor_observer_ready declared relevant finite) as ready.
  congruence.
Qed.

Lemma unobserved_constructor_term_comparison_closed bound :
  unobserved_constructor_term_comparison_below bound.
Proof.
  intros n smaller Γ Δ t u A B m nA mA s s' T bridge left right converted missing.
  exfalso. destruct missing as [missing|missing].
  - exact (unobserved_constructor_normal_head_impossible left missing).
  - exact (unobserved_constructor_normal_head_impossible right missing).
Qed.

Theorem prim_record_normal_forms_no_confusion
    {Γ Δ t w n ind u args md id cd A B nA mA s s' T} :
  prim_nf n = true -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (ind, 0) md id cd -> eta_record id = true ->
  deep_normal Σ Γ t n A nA s ->
  deep_normal Σ Δ w (nfConstruct ind 0 (normal_instance u) args) B mA s' ->
  convSpec0 typing Σ Γ  t w T -> False.
Proof.
  intros shape bridge declared record left right converted.
  destruct (prim_positive_reduct shape left) as (p & c & ?A1 & ?nA1 & ?s0 & reduced & _ & typedPrim & positive & _).
  destruct (deep_normal_record_certificate wfΣ Δ w B mA s' ind u args md id cd
    declared record right)
    as [w' [AR [params [md' [id' [cd' [nIR [sIR [redRight [_ [declared' [typed rest]]]]]]]]]]]].
  pose proof (conversion_retype wfΣ
    (normal_reduct_conversion wfΣ bridge reduced redRight converted) typedPrim) as atPositive.
  eapply (positive_type_not_eta_record wfΣ injective normalizes positive (proj1 declared) record).
  - exact (conv_typing wfΣ _  _ _ _ atPositive).2.
  - exact (normal_ctx_bridge_typing wfΣ bridge typed).
Qed.

Theorem nonconstructor_record_target_comparison_step
    {bound Γ Δ t w n ind u args md id cd A B nA mA s s' T} :
  type_comparison_below Σ (S bound) -> term_comparison_below Σ bound ->
  constructor_normal_head n = false -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (ind, 0) md id cd -> eta_record id = true ->
  deep_normal Σ Γ t n A nA s ->
  deep_normal Σ Δ w (nfConstruct ind 0 (normal_instance u) args) B mA s' ->
  convSpec0 typing Σ Γ  t w T -> nf_size n <= bound ->
  normal_form_eqb Σ n (nfConstruct ind 0 (normal_instance u) args) = true.
Proof.
  intros types terms nonconstruct bridge declared record left right converted smaller.
  pose proof (type_comparison_below_mono (Nat.le_succ_diag_r bound) types) as smallerTypes.
  destruct (certified_comparison_term_shape left).
  - eapply (proof_declarative_comparison_step wfΣ normalizes injective);
      [exact types|exact bridge|exact (comparison_proof_form_sort left)|exact left|exact right|
       exact converted|lia].
  - eapply (canonical_type_term_comparison_step wfΣ normalizes injective);
      [exact smallerTypes|exact terms|exact (el_comparison_below_of_type _ smallerTypes terms)|
       eassumption|exact bridge|exact left|exact right|
       exact converted|exact smaller].
  - eapply (lambda_declarative_comparison_step wfΣ normalizes injective);
      [exact smallerTypes|exact terms|exact (el_comparison_below_of_type _ smallerTypes terms)|exact bridge|exact left|exact right|exact converted|exact smaller].
  - discriminate nonconstruct.
  - exfalso. eapply cofix_record_normal_forms_no_confusion; eassumption.
  - exfalso. eapply prim_record_normal_forms_no_confusion; eassumption.
  - exfalso. eapply neutral_record_normal_forms_no_confusion; eassumption.
Qed.

Theorem prim_nonrecord_constructor_normal_forms_no_confusion
    {Γ Δ t w n i k X args md id cd A B nA mA s s' T} :
  prim_nf n = true -> normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) md id cd -> eta_record id = false ->
  deep_normal Σ Γ t n A nA s ->
  deep_normal Σ Δ w (nfConstruct i k X args) B mA s' ->
  convSpec0 typing Σ Γ  t w T -> False.
Proof.
  intros shape bridge declared nonrecord left right converted.
  destruct (prim_positive_reduct shape left) as (p & c & ?A1 & ?nA1 & ?s0 & reduced & _ & typedPrim & positive & _).
  destruct (deep_normal_construct_head_certificate wfΣ declared nonrecord right) as [uC [ys [md' [id' [cd' [TR [redRight rest']]]]]]].
  pose proof (conversion_retype wfΣ
    (normal_reduct_conversion wfΣ bridge reduced redRight converted) typedPrim) as atPositive.
  destruct rest' as [_ typedΔ].
  destruct (inversion_tConstruct typedΔ) as (md'' & id'' & cd'' & wfΔ & decl'' & cons'' & inst'').
  pose proof (type_Construct Σ Δ i k uC ys md'' id'' cd'' wfΔ decl'' cons'' inst'') as atInd.
  unfold cstr_node_type in atInd.
  pose proof (normal_ctx_bridge_typing wfΣ bridge atInd) as atIndΓ.
  pose proof (conversion_retype wfΣ (conv_Sym typing Σ Γ  _ _ _ atPositive) atIndΓ) as atIndConv.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) atIndΓ) as [r sortedInd].
  exact (prim_not_at_ind wfΣ normalizes injective _ _ _ _ _ _ sortedInd
    (conv_typing wfΣ _  _ _ _ atIndConv).2).
Qed.

Theorem nonrecord_constructor_prim_normal_forms_no_confusion
    {Γ Δ t w i k X args m md id cd A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (i, k) md id cd -> eta_record id = false -> prim_nf m = true ->
  deep_normal Σ Γ t (nfConstruct i k X args) A nA s ->
  deep_normal Σ Δ w m B mA s' ->
  convSpec0 typing Σ Γ  t w T -> False.
Proof.
  intros bridge declared nonrecord shape left right converted.
  destruct (deep_normal_construct_head_certificate wfΣ declared nonrecord left) as [uC [ys [md' [id' [cd' [TL [redLeft [_ typedΓ]]]]]]]].
  destruct (prim_positive_reduct shape right) as (q & c & ?A1 & ?nA1 & ?s0 & redRight & _ & _ & _ & _).
  pose proof (normal_reduct_conversion wfΣ bridge redLeft redRight converted) as atHeads.
  destruct (inversion_tConstruct typedΓ) as (md'' & id'' & cd'' & wfΓ & decl'' & cons'' & inst'').
  pose proof (type_Construct Σ Γ i k uC ys md'' id'' cd'' wfΓ decl'' cons'' inst'') as atInd.
  unfold cstr_node_type in atInd.
  pose proof (conversion_retype wfΣ atHeads atInd) as atIndConv.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) atInd) as [r sortedInd].
  exact (prim_not_at_ind wfΣ normalizes injective _ _ _ _ _ _ sortedInd
    (conv_typing wfΣ _  _ _ _ atIndConv).2).
Qed.

Theorem record_prim_normal_forms_no_confusion
    {Γ Δ t w ind u args m md id cd A B nA mA s s' T} :
  normal_ctx_bridge Σ Γ Δ ->
  declared_constructor Σ (ind, 0) md id cd -> eta_record id = true -> prim_nf m = true ->
  deep_normal Σ Γ t (nfConstruct ind 0 (normal_instance u) args) A nA s ->
  deep_normal Σ Δ w m B mA s' ->
  convSpec0 typing Σ Γ  t w T -> False.
Proof.
  intros bridge declared record shape left right converted.
  destruct (deep_normal_record_certificate wfΣ Γ t A nA s ind u args md id cd
    declared record left)
    as [t' [AL [params [md' [id' [cd' [nIL [sIL [redLeft [_ [declared' [typed rest]]]]]]]]]]]].
  destruct (prim_positive_reduct shape right) as (q & c & ?A1 & ?nA1 & ?s0 & redRight & _ & _ & _ & _).
  pose proof (normal_reduct_conversion wfΣ bridge redLeft redRight converted) as atHeads.
  pose proof (conversion_retype wfΣ atHeads typed) as atIndConv.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [r sortedInd].
  exact (prim_not_at_ind wfΣ normalizes injective _ _ _ _ _ _ sortedInd
    (conv_typing wfΣ _  _ _ _ atIndConv).2).
Qed.

Theorem term_comparison_below_successor
    (headInjectivity : DeclarativeComparisonInjectivity Σ) bound :
  type_comparison_below Σ (S bound) -> term_comparison_below Σ bound ->
  neutral_comparison_below Σ (S bound) -> unobserved_constructor_term_comparison_below (S bound) ->
  term_comparison_below Σ (S bound).
Proof.
  destruct headInjectivity as [heads coinductive].
  intros types terms neutrals constructors n smaller Γ Δ t u A B m nA mA s s' T
    bridge left right converted.
  destruct (certified_comparison_constructor_shape left) as
    [n nonconstruct|i k ui args md id cd declared nonrecord|i ui args md id cd declared record].
  - destruct (certified_comparison_constructor_shape right) as
      [m nonconstruct'|i k ui args md id cd declared nonrecord|i ui args md id cd declared record].
    + eapply (nonconstructor_term_comparison_step heads);
        [exact types|exact terms|exact neutrals| | |exact bridge|exact left|exact right|exact converted|lia].
      * intros i k ui args same. subst n. discriminate nonconstruct.
      * intros i k ui args same. subst m. discriminate nonconstruct'.
    + pose proof (type_comparison_below_mono (Nat.le_succ_diag_r bound) types) as smallerTypes.
      destruct (certified_comparison_term_shape left).
      * eapply (proof_declarative_comparison_step wfΣ normalizes injective);
          [exact types|exact bridge|exact (comparison_proof_form_sort left)|exact left|exact right|
           exact converted|lia].
      * eapply (canonical_type_term_comparison_step wfΣ normalizes injective);
          [exact smallerTypes|exact terms|exact (el_comparison_below_of_type _ smallerTypes terms)|
           eassumption|exact bridge|exact left|exact right|
           exact converted|lia].
      * eapply (lambda_declarative_comparison_step wfΣ normalizes injective);
          [exact smallerTypes|exact terms|exact (el_comparison_below_of_type _ smallerTypes terms)|exact bridge|exact left|exact right|exact converted|lia].
      * discriminate nonconstruct.
      * destruct (isCoFinite md.(ind_finite)) eqn:finite.
        -- exfalso. eapply (cofix_coinductive_constructor_bridge_no_confusion coinductive);
             [exact bridge|exact declared|exact nonrecord|exact finite|
              exact left|exact right|exact converted].
        -- exfalso. eapply cofix_finite_constructor_bridge_no_confusion;
             [exact bridge|exact declared|exact nonrecord|exact finite|
              exact left|exact right|exact converted].
      * exfalso. eapply prim_nonrecord_constructor_normal_forms_no_confusion; eassumption.
      * destruct (isCoFinite md.(ind_finite)) eqn:finite.
        -- exfalso. eapply (neutral_coinductive_constructor_bridge_no_confusion coinductive);
             [exact bridge|exact declared|exact nonrecord|exact finite|eassumption|
              exact left|exact right|exact converted].
        -- destruct (constructor_observer_ready md id) eqn:ready.
           ++ exfalso. eapply (neutral_observable_constructor_bridge_no_confusion heads);
             [exact bridge|exact declared|exact nonrecord|exact ready|eassumption|
              exact left|exact right|exact converted].
           ++ eapply constructors; [exact smaller|exact bridge|exact left|exact right|exact converted|].
              right. exists i, k, ui, args, md, id, cd. auto.
    + eapply nonconstructor_record_target_comparison_step;
        [exact types|exact terms|exact nonconstruct|exact bridge|exact declared|exact record|
         exact left|exact right|exact converted|lia].
  - destruct (certified_comparison_constructor_shape right) as
      [m nonconstruct'|j l uj args' md' id' cd' declared' nonrecord'|
       j uj args' md' id' cd' declared' record'].
    + destruct (certified_comparison_term_shape right).
      * exfalso. eapply nonrecord_constructor_proof_normal_forms_no_confusion; eassumption.
      * exfalso. eapply (constructor_canonical_type_normal_forms_no_confusion wfΣ normalizes injective);
          eassumption.
      * exfalso. eapply nonrecord_constructor_lambda_normal_forms_no_confusion; eassumption.
      * discriminate nonconstruct'.
      * destruct (isCoFinite md.(ind_finite)) eqn:finite.
        -- exfalso. eapply (coinductive_constructor_cofix_bridge_no_confusion coinductive);
             [exact bridge|exact declared|exact nonrecord|exact finite|
              exact left|exact right|exact converted].
        -- exfalso. eapply (finite_constructor_cofix_normal_forms_no_confusion wfΣ normalizes injective);
             [exact bridge|exact declared|exact finite|exact nonrecord|exact left|exact right|exact converted].
      * exfalso. eapply nonrecord_constructor_prim_normal_forms_no_confusion; eassumption.
      * destruct (isCoFinite md.(ind_finite)) eqn:finite.
        -- exfalso. eapply (coinductive_constructor_neutral_bridge_no_confusion coinductive);
             [exact bridge|exact declared|exact nonrecord|exact finite|exact left|eassumption|
              exact right|exact converted].
        -- destruct (constructor_observer_ready md id) eqn:ready.
           ++ exfalso. eapply (observable_constructor_neutral_bridge_no_confusion heads);
             [exact bridge|exact declared|exact nonrecord|exact ready|exact left|eassumption|
              exact right|exact converted].
           ++ eapply constructors; [exact smaller|exact bridge|exact left|exact right|exact converted|].
              left. exists i, k, ui, args, md, id, cd. auto.
    + destruct (deep_normal_construct_form_cases left) as [[ul eul]|[Xl eXl]];
        destruct (deep_normal_construct_form_cases right) as [[ur eur]|[Xr eXr]]; subst.
      * destruct (isCoFinite md.(ind_finite)) eqn:finite.
        -- eapply (coinductive_constructor_normal_forms_comparison_step coinductive);
             [exact terms|exact bridge|exact declared|exact nonrecord|exact finite|exact declared'|
              exact nonrecord'|exact left|exact right|exact converted|lia].
        -- destruct (constructor_observer_ready md id) eqn:ready.
           ++ eapply (observable_constructor_normal_forms_comparison_step heads);
                [exact terms|exact bridge|exact declared|exact nonrecord|exact ready|exact declared'|
                 exact nonrecord'|exact left|exact right|exact converted|lia].
           ++ eapply constructors; [exact smaller|exact bridge|exact left|exact right|exact converted|].
              left. exists i, k, (normal_instance ul), args, md, id, cd. auto.
      * exfalso. exact (plain_masked_constructor_forms_no_confusion bridge declared nonrecord
          left right converted).
      * exfalso. exact (masked_plain_constructor_forms_no_confusion bridge declared' nonrecord'
          left right converted).
      * eapply (masked_constructor_normal_forms_comparison_step heads);
          [exact (el_comparison_below_of_type _
             (type_comparison_below_mono (Nat.le_succ_diag_r bound) types) terms)|
           exact terms|exact bridge|exact declared|exact nonrecord|exact left|exact right|
           exact converted|lia].
    + exfalso. eapply nonrecord_constructor_record_normal_forms_no_confusion;
        [exact bridge|exact declared|exact nonrecord|exact declared'|exact record'|
         exact left|exact right|exact converted].
  - eapply (record_declarative_comparison_step wfΣ normalizes injective);
      [exact terms|exact bridge|exact declared|exact record|exact left|exact right|exact converted|lia].
Qed.

(** At each size, neutrals are proved first, then types, then terms.
    Certified finite constructors are covered by the generated observers. *)
Theorem joint_comparison_induction
    (headInjectivity : DeclarativeComparisonInjectivity Σ) :
  forall bound, type_comparison_below Σ bound ×
    term_comparison_below Σ bound × neutral_comparison_below Σ bound.
Proof.
  pose proof (comparison_neutral_injectivity headInjectivity) as heads.
  intro bound. induction bound as [|bound [types [terms neutrals]]].
  - split; [intros n smaller; lia|].
    split; intros n smaller; lia.
  - pose proof (neutral_comparison_below_successor bound types terms) as nextNeutrals.
    pose proof (type_comparison_below_successor heads bound types terms nextNeutrals) as nextTypes.
    pose proof (term_comparison_below_successor headInjectivity bound nextTypes terms nextNeutrals
      (unobserved_constructor_term_comparison_closed (S bound))) as nextTerms.
    exact (nextTypes, (nextTerms, nextNeutrals)).
Qed.

Theorem neutral_declarative_comparison_from_children
    {Γ Δ t u n m A B s s'} :
  type_comparison_below Σ (nf_size n) -> term_comparison_below Σ (nf_size n) ->
  normal_ctx_bridge Σ Γ Δ -> declarative_neutral_agree Σ Γ t u ->
  deep_neutral Σ Γ t n A s -> deep_neutral Σ Δ u m B s' ->
  normal_form_eqb Σ n m = true.
Proof.
  intros types terms bridge agreement left right.
  exact (certified_neutral_comparison_step left (nf_size n) types terms
    (neutral_comparison_below_of_type_term _ types terms)
    Δ u m B s' bridge agreement right (Nat.le_refl _)).
Qed.

(** At a universe, declarative injectivity supplies source agreement. Only
    the type and term children remain for the joint induction to compare. *)
Theorem neutral_universe_comparison_from_children
    (heads : DeclarativeNeutralInjectivity Σ)
    {Γ x y r n m Tx Ty sx sy} :
  type_comparison_below Σ (nf_size n) -> term_comparison_below Σ (nf_size n) ->
  whne Σ Γ x -> whne Σ Γ y ->
  convSpec0 typing Σ Γ  x y (tSort r) ->
  deep_neutral Σ Γ x n Tx sx -> deep_neutral Σ Γ y m Ty sy ->
  normal_form_eqb Σ n m = true.
Proof.
  intros types terms neutral neutral' converted left right.
  pose proof (declarative_neutral_injectivity heads Γ x y (tSort r)
    (dpt_sort Σ Γ r) neutral neutral' converted) as agreement.
  eapply neutral_declarative_comparison_from_children;
    [exact types|exact terms| |exact agreement|exact left|exact right].
  exact (normal_ctx_bridge_refl (typing_wf_local (conv_typing wfΣ _  _ _ _ converted).1)).
Qed.

(** Joint comparison derives the certified application contract from
    the combined declarative injectivity hypothesis. *)
Theorem joint_steps_certified_neutral_app
    (headInjectivity : DeclarativeComparisonInjectivity Σ) :
  CertifiedNeutralAppComparison Σ.
Proof.
  intros Γ x y r n m Tx Ty sx sy app app' neutral neutral' converted
    left right relevant relevant'.
  destruct (joint_comparison_induction headInjectivity (nf_size n))
    as [types [terms neutrals]].
  exact (neutral_universe_comparison_from_children
    (comparison_neutral_injectivity headInjectivity) types terms
    neutral neutral' converted left right).
Qed.

(** General completeness follows from declarative head injectivity. *)
Theorem deep_normal_comparison_complete_from_injectivity
    (headInjectivity : DeclarativeComparisonInjectivity Σ) :
  @DeepNormalComparisonComplete cf gc Σ.
Proof.
  exact (deep_normal_comparison_complete wfΣ normalizes injective
    (joint_steps_certified_neutral_app headInjectivity)).
Qed.

(** Two types related up to lifts and typed at equal sorts are convertible.
    The lift erasing comparison is complete along chains and strict at equal
    sorts, so the deep normal forms are equal and soundness gives the
    conversion (TO_REVIEW 1.12, note 28). *)
Theorem chain_conversion_at_sort
    (headInjectivity : DeclarativeComparisonInjectivity Σ) {Γ A B s s'} :
  Chain Σ Γ A B -> typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s') ->
  normal_sort_eqb Σ s s' = true ->
  convSpec0 typing Σ Γ  A B (tSort s).
Proof.
  intros chain hA hB sorts.
  pose proof (type_Sort Σ Γ s (typing_wf_local hA) (typing_wf_sort wfΣ hA)) as hS.
  pose proof (type_Sort Σ Γ s' (typing_wf_local hB) (typing_wf_sort wfΣ hB)) as hS'.
  destruct (@deep_type_normalization_in cf gc Σ normalizes Γ A (tSort s)
    (Sort.super s) hA hS) as [mS [nA left]].
  destruct (@deep_type_normalization_in cf gc Σ normalizes Γ B (tSort s')
    (Sort.super s') hB hS') as [mS' [nB right]].
  pose proof (deep_normal_sort_type wfΣ left) as left'.
  pose proof (deep_normal_sort_type wfΣ right) as right'.
  pose proof (normal_ctx_bridge_refl (Σ := Σ) (typing_wf_local hA)) as bridge.
  destruct (joint_comparison_induction headInjectivity (S (nf_size nA)))
    as [types [terms _]].
  pose proof (el_comparison_below_of_type _ types terms nA ltac:(lia) Γ Γ A B nB s s'
    bridge left' right' chain) as el.
  pose proof (el_eqb_strict_at_sort left' right' sorts el) as equal.
  exact ((normal_derivation_comparison_sound wfΣ normalizes injective _ left').1
    Γ Γ A B nB s s' bridge left' right' equal).
Qed.

End ComparisonInduction.

End AbstractPositivity.

Set Default Goal Selector "!".

Arguments comparison_neutral_injectivity {cf gc Σ} _.
Arguments comparison_coinductive_constructor_injectivity {cf gc Σ} _.
