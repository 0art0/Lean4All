(* Distributed under the terms of the MIT license. *)
(** Quotient reducts keep the type of their redex.

    A quotient eliminator applied to a [Quot.mk] spine reduces to an
    application of its function or its case to the element the spine
    carries.  The eliminator's type is its schema, so walking the redex
    spine along the schema types every node, and the result type of the
    reduct is the result type of the spine.  The two sides disagree only
    where the [Quot.mk] spine's annotations meet the schema's, and the
    comparison injectivity of neutral [Quot] spines and of products closes
    that gap. *)

From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICCumulativitySpec
  PCUICGlobalEnv PCUICWfUniverses PCUICClosedTyp PCUICLiftSubst PCUICUnivSubst
  PCUICConversionBoundary PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAnnotatedSpine
  PCUICAnnotatedTypingBoundary PCUICSubstitution PCUICSubslet PCUICTelescopeWf
  PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICDeepNormalDeterminism PCUICNormalSyntax PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalSound PCUICChainCollapse PCUICUnivSubstitutionConv.
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

Section QuotReductRetyping.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ).
Context (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : Property1 Σ) (opaqueInjective : DeclarativeNeutralInjectivity Σ).

(** The declared type of a quotient constant is its schema; the schema's
    quotient former is the retroknowledge's, declared with kind [QuotType],
    and a constant of kind [QuotMk] is the retroknowledge's [Quot.mk]. *)
Lemma quot_declared_schema {c decl k} :
  declared_constant Σ c decl -> decl.(cst_quot) = Some k ->
  ∑ quot mk eq declq,
    [× declared_constant Σ quot declq, declq.(cst_quot) = Some QuotType,
       decl.(cst_type) = quot_type quot mk eq k,
       quot_universes k decl.(cst_universes),
       k = QuotMk -> c = mk,
       Σ.1.(retroknowledge).(Retroknowledge.retro_quot) = Some quot &
       Σ.1.(retroknowledge).(Retroknowledge.retro_quot_mk) = Some mk].
Proof.
  intros d hk. pose proof d as d0.
  unshelve eapply declared_constant_to_gen in d; tea.
  destruct (lookup_on_global_env wfΣ d) as [Σ' [wfΣ' [ext [_ hq]]]].
  destruct hq as [hq]. unfold on_quot_decl in hq. rw hk in hq. destruct hq as [_ [hun [hs hn]]].
  unfold quot_schema in hs.
  assert (look : forall q dq, lookup_env Σ' q = Some (ConstantDecl dq) -> declared_constant Σ q dq).
  { intros q dq lq. apply declared_constant_from_gen.
    exact (PCUICWeakeningEnv.extends_lookup Σ' Σ q _ wfΣ
      ltac:(now apply extends_decls_extends, strictly_extends_decls_extends_decls) lq). }
  assert (hretro : Σ'.1.(retroknowledge) = Σ.1.(retroknowledge)).
  { destruct ext as [_ _ e]. exact e. }
  destruct k; unfold quot_names_kinds, quot_name_kind in hn.
  all: destruct (Retroknowledge.retro_quot _) as [quot|] eqn:hrq; try (contradiction || discriminate hs).
  all: destruct (Retroknowledge.retro_quot_mk _) as [mk|] eqn:hrm; try (contradiction || discriminate hs).
  all: destruct (Retroknowledge.retro_eq _) as [eq|]; [|discriminate hs].
  - injection hn as ->. exists c, mk, eq, decl.
    split; [exact d0|exact hk|congruence|exact hun|discriminate|now rewrite <- hretro|now rewrite <- hretro].
  - destruct hn as [hmk hquot]. injection hmk as ->.
    destruct (lookup_env Σ'.1 quot) as [[declq|]|] eqn:lq; try contradiction.
    exists quot, c, eq, declq.
    split; [exact (look _ _ lq)|exact hquot|congruence|exact hun|reflexivity|now rewrite <- hretro|now rewrite <- hretro].
  - destruct hn as [hquot _].
    destruct (lookup_env Σ'.1 quot) as [[declq|]|] eqn:lq; try contradiction.
    exists quot, mk, eq, declq.
    split; [exact (look _ _ lq)|exact hquot|congruence|exact hun|discriminate|now rewrite <- hretro|now rewrite <- hretro].
  - destruct hn as [hquot _].
    destruct (lookup_env Σ'.1 quot) as [[declq|]|] eqn:lq; try contradiction.
    exists quot, mk, eq, declq.
    split; [exact (look _ _ lq)|exact hquot|congruence|exact hun|discriminate|now rewrite <- hretro|now rewrite <- hretro].
Qed.

(** Walking a spine along a product type of its head: the argument is typed
    at the product's domain and the node at the instantiated codomain,
    whatever the node's own annotations say, since they are convertible to
    the product's components by product injectivity. *)
Lemma spine_step {Γ na sA sB A B f a U na' sA' sB' A' B'} :
  Σ ;;; Γ |- tApp na sA sB A B f a : U ->
  Σ ;;; Γ |- f : tProd na' sA' sB' A' B' ->
  Σ ;;; Γ |- a : A' × Σ ;;; Γ |- tApp na sA sB A B f a : B' {0 := a}.
Proof.
  intros h hf'.
  pose proof (annotated_app_head h) as hf.
  pose proof (annotated_app_argument h) as ha.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hf) as [r hp].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hf') as [r' hp'].
  pose proof (typing_unique wfΣ Γ f _ _ hf hf') as ch.
  destruct (chain_product_collapse wfΣ hNorm hInj hp ch) as [[r1 hA] hcod].
  assert (ha' : Σ ;;; Γ |- a : A').
  { eapply type_Conv; [exact ha| |exact hA]. exact (cumul_typing wfΣ _ _ _ _ _ hA).2. }
  split; [exact ha'|].
  assert (happ : Σ ;;; Γ |- tApp na sA sB A B f a : B {0 := a}).
  { eapply type_App; [exact (annotated_prod_decl hp)|exact (inversion_Prod_codom hp)|exact hf|exact ha]. }
  exact (type_chain_with_sortings (hcod a ha) (chain_target_sortings_of wfΣ _) _ happ).
Qed.

(** The conversion congruence for an application node whose right-hand side
    is typed at a product of its own: the annotations the left node stores
    are convertible to that product's components. *)
Lemma vass_relevance {Γ} {na : aname} {A s} :
  lift_typing typing Σ Γ (j_vass_s na A s) -> relevance_of_sort s = binder_relevance na.
Proof. intros [_ [s0 [_ [[e er]]]]]. cbn in *. subst. exact er. Qed.

(** A single conversion is a chain. *)
Lemma chain_of_conv {Γ X Y s} :
  cumulSpec0 typing Σ Γ Conv X Y (tSort s) -> Chain Σ Γ X Y.
Proof. intro c. exact (chain_cons (existT _ s c) (chain_nil _ _ _)). Qed.

(** An application step along a chain of products: the two application
    nodes carry the annotations of their own products, which agree in
    binder and domain and whose codomains are chain related, so the node
    with the left annotations is first compared at its own annotations and
    then re-annotated through [normal_app_codomain_transport]. *)
Lemma conv_app_step {Γ na sA sB A B f a U na' na'' sA' sB' A' B' f' a'} :
  Σ ;;; Γ |- tApp na sA sB A B f a : U ->
  Σ ;;; Γ |- f' : tProd na' sA' sB' A' B' ->
  Chain Σ Γ (tProd na sA sB A B) (tProd na'' sA' sB' A' B') ->
  cumulSpec0 typing Σ Γ Conv f f' (tProd na sA sB A B) ->
  cumulSpec0 typing Σ Γ Conv a a' A ->
  cumulSpec0 typing Σ Γ Conv (tApp na sA sB A B f a) (tApp na' sA' sB' A' B' f' a') (B {0 := a}).
Proof.
  intros h hf' hc hff haa.
  destruct (cumul_typing wfΣ _ _ _ _ _ hff) as [hf hf'L].
  destruct (cumul_typing wfΣ _ _ _ _ _ haa) as [ha ha'].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hf) as [r hp].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hf') as [r' hp'].
  pose proof (annotated_prod_decl hp) as hj.
  pose proof (annotated_prod_decl hp') as hj'.
  pose proof (inversion_Prod_codom hp) as hB.
  pose proof (inversion_Prod_codom hp') as hB'.
  destruct (chain_product_collapse wfΣ hNorm hInj hp hc) as [[r0 hA] _].
  pose proof (chain_product_codomains wfΣ hNorm hInj hp hc) as chB.
  pose proof (unlift_TypUniv hj) as hAs.
  pose proof (unlift_TypUniv hj') as hA's.
  pose proof (conv_sorts_agree wfΣ hNorm hInj hAs hA's hA) as eS.
  assert (hna' : eq_binder_annot na na').
  { pose proof (vass_relevance hj) as e1.
    pose proof (vass_relevance hj') as e2.
    pose proof (normal_sort_eqb_relevance _ _ _ eS) as e3.
    unfold eq_binder_annot in *. congruence. }
  pose proof (typing_wf_local ha) as wfΓ.
  pose proof (normal_ctx_bridge_vass wfΣ (normal_ctx_bridge_refl wfΓ)
    (typing_wf_local hB) (typing_wf_local hB') hna'
    (conversion_retype wfΣ hA hAs) eS) as bridge.
  pose proof (cumul_App typing Σ Γ Conv na na f f' a a' A A B B sA sA sB sB
    eq_refl (compare_sort_refl Σ Conv sA)
    (typing_wf_sort wfΣ hAs)
    (compare_sort_refl Σ Conv sB) (typing_wf_sort wfΣ hB)
    hj (cumul_Refl typing Σ Γ Conv A (tSort sA) hAs)
    (cumul_Refl typing Σ _ Conv B (tSort sB) hB) hff haa) as c1.
  pose proof (normal_app_codomain_transport wfΣ Γ Γ na na' sA sA' sB sB' A A' B B' f' a'
    (normal_ctx_bridge_refl wfΓ) bridge hj hB hj' hB' hf'L hf' ha' (chain_sym chB)) as c2.
  pose proof (conversion_retype wfΣ c2 (cumul_typing wfΣ _ _ _ _ _ c1).2) as c2'.
  exact (cumul_Trans typing Σ Γ Conv _ _ _ _ (typing_closed_context ha) c1 c2').
Qed.

(** Chain related products have chain related codomains at converting
    arguments. *)
Lemma prod_cod_chain {Γ na sA sB A B na' sA' sB' A' B' s0 a a'} :
  Σ ;;; Γ |- tProd na sA sB A B : tSort s0 ->
  Chain Σ Γ (tProd na sA sB A B) (tProd na' sA' sB' A' B') ->
  cumulSpec0 typing Σ Γ Conv a a' A ->
  Chain Σ Γ (B {0 := a}) (B' {0 := a'}).
Proof.
  intros hp hc haa.
  destruct (cumul_typing wfΣ _ _ _ _ _ haa) as [ha ha'].
  destruct (chain_product_collapse wfΣ hNorm hInj hp hc) as [_ hcod].
  pose proof (conv_subst0 (wfΣ := wfΣ) (inversion_Prod_codom hp) ha ha' haa) as x1.
  exact (chain_cons (existT _ _ x1) (hcod a' ha')).
Qed.

(** A spine on the quotient former is neutral, in the typing-certified sense
    the comparison injectivity assumption speaks about. *)
Lemma quot_type_spine_whne Γ c u decl args :
  declared_constant Σ c decl -> decl.(cst_quot) = Some QuotType ->
  TypingCertificates.whne Σ Γ (mkApps (tConst c u) args).
Proof.
  intros d hk.
  induction args as [|x args IH] using rev_ind.
  - exact (TypingCertificates.dn_whne_const Σ Γ c u decl d (quot_constant_body wfΣ d hk)).
  - rw mkApps_app. cbn. unfold mkApp. apply TypingCertificates.dn_whne_app.
    + exact IH.
    + unfold isFixApp. rw head_mkApps. reflexivity.
    + unfold quot_eliminator_headb. rw decompose_app_mkApps; [reflexivity|].
      rw (quot_kind_of_declared wfΣ d) hk. reflexivity.
Qed.

(** Two [Quot] spines typing one term agree on their instances and on their
    two arguments: the spines are neutral and compare at a sort. *)
Lemma quot_spine_injective {Γ t quot declq ι ι' na1 sa1 sb1 A1 B1 a1 na2 sa2 sb2 A2 B2 a2
    na1' sa1' sb1' A1' B1' a1' na2' sa2' sb2' A2' B2' a2'} :
  declared_constant Σ quot declq -> declq.(cst_quot) = Some QuotType ->
  Σ ;;; Γ |- t : tApp na2 sa2 sb2 A2 B2 (tApp na1 sa1 sb1 A1 B1 (tConst quot ι) a1) a2 ->
  Σ ;;; Γ |- t : tApp na2' sa2' sb2' A2' B2' (tApp na1' sa1' sb1' A1' B1' (tConst quot ι') a1') a2' ->
  [× cmp_universe_instance (compare_universe Σ Conv) ι ι',
     cumulSpec0 typing Σ Γ Conv a1 a1' A1 &
     cumulSpec0 typing Σ Γ Conv a2 a2' A2].
Proof.
  intros dq hq h h'.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) h) as [s hs].
  destruct (chain_neutral_collapse wfΣ hNorm hInj hs
    (quot_type_spine_whne Γ quot ι declq
      [mk_app_annot na1 sa1 sb1 A1 B1 a1; mk_app_annot na2 sa2 sb2 A2 B2 a2] dq hq)
    (quot_type_spine_whne Γ quot ι' declq
      [mk_app_annot na1' sa1' sb1' A1' B1' a1'; mk_app_annot na2' sa2' sb2' A2' B2' a2'] dq hq)
    (typing_unique wfΣ Γ t _ _ h h')) as [r hc].
  pose proof (declarative_neutral_injectivity opaqueInjective Γ _ _ _ (dpt_sort _ _ _)
    (quot_type_spine_whne Γ quot ι declq
      [mk_app_annot na1 sa1 sb1 A1 B1 a1; mk_app_annot na2 sa2 sb2 A2 B2 a2] dq hq)
    (quot_type_spine_whne Γ quot ι' declq
      [mk_app_annot na1' sa1' sb1' A1' B1' a1'; mk_app_annot na2' sa2' sb2' A2' B2' a2'] dq hq) hc)
    as agree.
  destruct (declarative_neutral_app_left agree)
    as [nb2 [tb2 [ub2 [C2 [D2 [g2 [b2 [e [_ [_ [_ [_ [_ [_ [hb2 agree1]]]]]]]]]]]]]]].
  noconf e.
  destruct (declarative_neutral_app_left agree1)
    as [nb1 [tb1 [ub1 [C1 [D1 [g1 [b1 [e [_ [_ [_ [_ [_ [_ [hb1 agree0]]]]]]]]]]]]]]].
  noconf e.
  destruct (declarative_neutral_const_left agree0) as [ι'' [e hι]].
  noconf e.
  split; assumption.
Qed.

(** Substitutions accumulate while a spine is walked. *)
Lemma subst_cons_simpl a σ t : subst [a] 0 (subst σ 1 t) = subst (a :: σ) 0 t.
Proof. change (a :: σ) with ([a] ++ σ). now rewrite subst_app_simpl. Qed.

Lemma spine_step_subst {Γ na sA sB A B f a U σ na' sA' sB' A' B'} :
  Σ ;;; Γ |- tApp na sA sB A B f a : U ->
  Σ ;;; Γ |- f : subst0 σ (tProd na' sA' sB' A' B') ->
  Σ ;;; Γ |- a : subst0 σ A' × Σ ;;; Γ |- tApp na sA sB A B f a : subst0 (a :: σ) B'.
Proof.
  intros h hf. cbn in hf. destruct (spine_step h hf) as [ha happ].
  split; [exact ha|]. now rewrite <- subst_cons_simpl.
Qed.

(** The [Quot.lift] half. *)
Lemma quot_lift_reduct_retyping Γ lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 mk1 mk2 mk3 na sA sB A B T :
  declared_constant Σ lift decl -> decl.(cst_quot) = Some QuotLift ->
  declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
  n6.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
  quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B) ->
  Σ ;;; Γ |- mkApps (tConst lift u) [n1; n2; n3; n4; n5; n6] : T ->
  Σ ;;; Γ |- tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg) : T.
Proof.
  intros d hk d' hk' e6 hdom h.
  destruct (quot_declared_schema d hk) as [quot [mkr [eq [declq [dq hq hty _ _ hrq hrm]]]]].
  destruct (quot_declared_schema d' hk') as [quot' [mkr' [eq' [declq' [dq' hq' hty' _ emk hrq' hrm']]]]].
  assert (quot' = quot) as -> by congruence.
  rw (declared_constant_unique wfΣ dq dq') in hq'.
  specialize (emk eq_refl). subst mkr'.
  cbn in h.
  pose proof (annotated_app_head h) as h5.
  pose proof (annotated_app_head h5) as h4.
  pose proof (annotated_app_head h4) as h3.
  pose proof (annotated_app_head h3) as h2.
  pose proof (annotated_app_head h2) as h1.
  pose proof (annotated_app_head h1) as h0.
  destruct (inversion_Const_parts h0) as [decl0 [d0 hu]].
  rw (declared_constant_unique wfΣ d d0) in hu.
  pose proof (type_Const Σ Γ lift u decl (typing_wf_local h0) d hu) as hc.
  rw hty in hc. unfold quot_type in hc. rewrite <- (subst_empty 0) in hc.
  destruct (spine_step_subst h1 hc) as [t1 h1'].
  destruct (spine_step_subst h2 h1') as [t2 h2'].
  destruct (spine_step_subst h3 h2') as [t3 h3'].
  destruct (spine_step_subst h4 h3') as [t4 h4'].
  destruct (spine_step_subst h5 h4') as [t5 h5'].
  destruct (spine_step_subst h h5') as [t6 h6'].
  clear h1' h2' h3' h4' h5' t2 t3 t5.
  simpl in t1, t4, t6, h6'. rewrite !lift0_id in t4, t6, h6'.
  unfold quot_function_domain in hdom. rw hty in hdom. unfold quot_type in hdom. simpl in hdom.
  rewrite !lift0_id in hdom. injection hdom as e1 e2 e3 e4 e5. subst na sA sB A B.
  rw e6 in t6. cbn in t6.
  pose proof (annotated_app_head t6) as m2.
  pose proof (annotated_app_head m2) as m1.
  pose proof (annotated_app_head m1) as m0.
  destruct (inversion_Const_parts m0) as [decl0' [d0' hu']].
  rw (declared_constant_unique wfΣ d' d0') in hu'.
  pose proof (type_Const Σ Γ mk u' decl' (typing_wf_local m0) d' hu') as hc'.
  rw hty' in hc'. unfold quot_type in hc'. rewrite <- (subst_empty 0) in hc'.
  destruct (spine_step_subst m1 hc') as [s1 m1'].
  destruct (spine_step_subst m2 m1') as [s2 m2'].
  destruct (spine_step_subst t6 m2') as [s3 t6'].
  clear m1' m2' s1 s2.
  simpl in s3, t6'. rewrite !lift0_id in s3, t6'.
  destruct (quot_spine_injective dq hq t6' t6) as [hι c1 c2].
  assert (hmk3 : Σ ;;; Γ |- mk3.(aa_arg) : n1.(aa_arg)).
  { eapply type_Conv; [exact s3|exact (cumul_typing wfΣ _ _ _ _ _ c1).2|exact c1]. }
  destruct (annotated_typing_boundary (wfΣ := wfΣ) t4) as [r4 hp4].
  unshelve epose proof (type_App Σ Γ _ _ _ _ _ _ _ (annotated_prod_decl hp4) (inversion_Prod_codom hp4) t4 hmk3) as hred.
  unfold subst1 in hred. rewrite (simpl_subst_k [mk3.(aa_arg)] n3.(aa_arg) 0 1 eq_refl) in hred.
  exact (typing_along_cumul_path Γ _ _ _ (typing_unique_path wfΣ Γ _ _ _ h6' h) hred).
Qed.

(** The schema instance of the retroknowledge [Quot.mk], read off a
    one-level instance, compares with that instance. *)
Lemma retro_instance_cmp (u' : Instance.t) : #|u'| = 1 ->
  cmp_universe_instance (compare_universe Σ Conv)
    ([Universe.make (LevelExpr.make (Level.lvar 0))]@[u']) u'.
Proof.
  destruct u' as [|l [|]]; try discriminate; intros _.
  constructor; [|constructor].
  unfold compare_universe, eq_universe, eq0_universe. intros v _. cbn.
  rewrite val_plus. cbn. lia.
Qed.

(** A consistent instance of a quotient constant has the schema's length. *)
Lemma quot_instance_length {k univs u} :
  quot_universes k univs -> consistent_instance_ext Σ univs u -> #|u| = quot_nlevels k.
Proof.
  unfold quot_universes, consistent_instance_ext, consistent_instance.
  destruct univs as [|c]; [contradiction|]. intros [hl _] [_ [hu _]]. congruence.
Qed.

(** A quotient constant's instance fits any quotient constant with as many
    levels: both have no constraints. *)
Lemma quot_consistent_transfer {k k' univs univs' u} :
  quot_universes k univs -> quot_universes k' univs' -> quot_nlevels k = quot_nlevels k' ->
  consistent_instance_ext Σ univs u -> consistent_instance_ext Σ univs' u.
Proof.
  unfold quot_universes, consistent_instance_ext, consistent_instance.
  destruct univs as [|c]; [contradiction|]. destruct univs' as [|c']; [contradiction|].
  intros [hl he] [hl' he'] en [hlev [hlen _]].
  split; [exact hlev|split; [congruence|]].
  intros v _ x hx. apply In_subst_instance_cstrs in hx as [x' [_ hx']]. destruct (he' x' hx').
Qed.

Lemma subst_lift_succ x p y : subst [x] p (lift0 (S p) y) = lift0 p y.
Proof. exact (simpl_subst' [x] y p p 1 eq_refl (le_n p)). Qed.

(** A principal three node spine: the walk's products are the nodes'. *)
Lemma principal3 {ty n1 n2 n3} :
  principal_annotsb ty [n1; n2; n3] = true ->
  ∑ na1 na2 na3,
    [× ty = tProd na1 n1.(aa_sdom) n1.(aa_scod) n1.(aa_dom) n1.(aa_cod),
       n1.(aa_cod) {0 := n1.(aa_arg)} = tProd na2 n2.(aa_sdom) n2.(aa_scod) n2.(aa_dom) n2.(aa_cod) &
       n2.(aa_cod) {0 := n2.(aa_arg)} = tProd na3 n3.(aa_sdom) n3.(aa_scod) n3.(aa_dom) n3.(aa_cod)].
Proof.
  cbn. destruct ty; try discriminate. intro hp.
  move/andP: hp => [e1 h]. apply eqb_eq in e1. injection e1 as ea eb ec ed. subst.
  destruct (subst10 _ n1.(aa_cod)) as [] eqn:E2; try discriminate.
  move/andP: h => [e2 h]. apply eqb_eq in e2. injection e2 as ea eb ec ed. subst.
  destruct (subst10 _ n2.(aa_cod)) as [] eqn:E3; try discriminate.
  move/andP: h => [e3 _]. apply eqb_eq in e3. injection e3 as ea eb ec ed. subst.
  do 3 eexists. split; [reflexivity|exact E2 + reflexivity|exact E3 + reflexivity].
Qed.

(** The [Quot.ind] half. *)
Lemma quot_ind_reduct_retyping Γ ind u decl mk u' decl' n1 n2 n3 n4 n5 mk1 mk2 mk3 na sA sB A B T :
  declared_constant Σ ind decl -> decl.(cst_quot) = Some QuotInd ->
  declared_constant Σ mk decl' -> decl'.(cst_quot) = Some QuotMk ->
  n5.(aa_arg) = mkApps (tConst mk u') [mk1; mk2; mk3] ->
  principal_annotsb decl'.(cst_type)@[u'] [mk1; mk2; mk3] = true ->
  quot_function_domain decl.(cst_type) u n1 n2 n3 = Some (tProd na sA sB A B) ->
  Σ ;;; Γ |- mkApps (tConst ind u) [n1; n2; n3; n4; n5] : T ->
  Σ ;;; Γ |- tApp na sA sB A B n4.(aa_arg) mk3.(aa_arg) : T.
Proof.
  intros d hk d' hk' e5 hpr hdom h.
  destruct (quot_declared_schema d hk) as [quot [mkr [eq [declq [dq hq hty hun _ hrq hrm]]]]].
  destruct (quot_declared_schema d' hk') as [quot' [mkr' [eq' [declq' [dq' hq' hty' hun' emk hrq' hrm']]]]].
  assert (quot' = quot) as -> by congruence.
  rw (declared_constant_unique wfΣ dq dq') in hq'.
  specialize (emk eq_refl). subst mkr'.
  assert (mkr = mk) as -> by congruence.
  cbn in h.
  pose proof (annotated_app_head h) as h4.
  pose proof (annotated_app_head h4) as h3.
  pose proof (annotated_app_head h3) as h2.
  pose proof (annotated_app_head h2) as h1.
  pose proof (annotated_app_head h1) as h0.
  destruct (inversion_Const_parts h0) as [decl0 [d0 hu]].
  rw (declared_constant_unique wfΣ d d0) in hu.
  pose proof (type_Const Σ Γ ind u decl (typing_wf_local h0) d hu) as hc.
  rw hty in hc. unfold quot_type in hc. rewrite <- (subst_empty 0) in hc.
  destruct (spine_step_subst h1 hc) as [t1 h1'].
  destruct (spine_step_subst h2 h1') as [t2 h2'].
  destruct (spine_step_subst h3 h2') as [t3 h3'].
  destruct (spine_step_subst h4 h3') as [t4 h4'].
  destruct (spine_step_subst h h4') as [t5 h5'].
  clear h1' h2' h3' h4' t2.
  simpl in t1, t3, t4, t5, h5'. rewrite !lift0_id in t3, t4, t5, h5'.
  unfold quot_function_domain in hdom. rw hty in hdom. unfold quot_type in hdom. simpl in hdom.
  rewrite !lift0_id in hdom. injection hdom as e1 e2 e3 e4 e5'. subst na sA sB A B.
  (* The matched [Quot.mk] spine. *)
  rw e5 in t5. cbn in t5.
  pose proof (annotated_app_head t5) as m2.
  pose proof (annotated_app_head m2) as m1.
  pose proof (annotated_app_head m1) as m0.
  destruct (inversion_Const_parts m0) as [decl0' [d0' hu']].
  rw (declared_constant_unique wfΣ d' d0') in hu'.
  pose proof (type_Const Σ Γ mk u' decl' (typing_wf_local m0) d' hu') as hc'.
  rw hty' in hc'. unfold quot_type in hc'. rewrite <- (subst_empty 0) in hc'.
  destruct (spine_step_subst m1 hc') as [s1 m1'].
  destruct (spine_step_subst m2 m1') as [s2 m2'].
  destruct (spine_step_subst t5 m2') as [s3 t5'].
  clear m1' m2' s1 s2.
  simpl in s3, t5'. rewrite !lift0_id in s3, t5'.
  (* The two [Quot] spines agree. *)
  destruct (quot_spine_injective dq hq t5 t5') as [hι c1 c2].
  assert (hmk3 : Σ ;;; Γ |- mk3.(aa_arg) : n1.(aa_arg)).
  { eapply type_Conv; [exact s3|exact (cumul_typing wfΣ _ _ _ _ _ c1).1|exact (cumul_Sym typing Σ Γ Conv _ _ _ c1)]. }
  (* The reduct and its type. *)
  destruct (annotated_typing_boundary (wfΣ := wfΣ) t4) as [r4 hp4].
  unshelve epose proof (type_App Σ Γ _ _ _ _ _ _ _ (annotated_prod_decl hp4) (inversion_Prod_codom hp4) t4 hmk3) as hred.
  unfold subst1 in hred. simpl in hred.
  rewrite !(simpl_subst_k [mk3.(aa_arg)] _ 0 1 eq_refl) in hred. rewrite !lift0_id in hred.
  rewrite ?subst_lift_succ in hred.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hred) as [r5 hredT].
  pose proof (annotated_app_argument hredT) as hms.
  pose proof (annotated_app_head hms) as k2.
  pose proof (annotated_app_head k2) as k1.
  pose proof (annotated_app_head k1) as k0.
  destruct (inversion_Const_parts k0) as [declι [dι huι]].
  rw (declared_constant_unique wfΣ d' dι) in huι.
  (* The schema [Quot.mk] spine converts to the matched one. *)
  assert (hιu : cmp_universe_instance (compare_universe Σ Conv) ([Universe.make (LevelExpr.make (Level.lvar 0))]@[u]) u').
  { etransitivity; [exact hι|]. apply retro_instance_cmp. exact (quot_instance_length hun' hu'). }
  assert (cc : cumulSpec0 typing Σ Γ Conv (tConst mk ([Universe.make (LevelExpr.make (Level.lvar 0))]@[u])) (tConst mk u') (decl'.(cst_type)@[[Universe.make (LevelExpr.make (Level.lvar 0))]@[u]])).
  { eapply cumul_Const; [exact (typing_wf_local h)|exact d'|exact huι|exact hu'|exact hιu]. }
  pose proof (conversion_retype wfΣ cc k0) as cc0.
  (* The declared type of [Quot.mk] at the two instances, and the matched
     spine's principal products. *)
  assert (hcu : consistent_instance_ext Σ (cst_universes decl') u).
  { exact (quot_consistent_transfer hun hun' eq_refl hu). }
  assert (huu' : cmp_universe_instance (compare_universe Σ Conv) u u').
  { etransitivity; [|exact hιu]. symmetry. apply retro_instance_cmp.
    exact (quot_instance_length hun hu). }
  destruct (on_declared_constant wfΣ d') as ((_ & sd & hsd & _) & _). cbn in hsd.
  assert (hl : lookup_env Σ.1 mk = Some (ConstantDecl decl')).
  { pose proof d' as d''. unshelve eapply declared_constant_to_gen in d''; tea. }
  pose proof (cumul_Sym typing Σ Γ Conv _ _ _
    (conv_boundary_decl_type_conv (wfΣ := wfΣ) (typing_wf_local h) hl hsd hcu hu' huu')) as p1.
  destruct (principal3 hpr) as [pa1 [pa2 [pa3 [ep1 ep2 ep3]]]].
  rewrite ep1 in p1. rewrite hty' in p1.
  pose proof (conversion_retype wfΣ c1 (annotated_app_argument k1)) as c1'.
  pose proof (conv_app_step k1 m0 (chain_of_conv p1) cc0 c1') as cs1.
  pose proof (conversion_retype wfΣ cs1 k1) as cs1'.
  pose proof (prod_cod_chain (annotated_typing_boundary (wfΣ := wfΣ) (annotated_app_head k1)).π2
    (chain_of_conv p1) c1') as p2. rewrite ep2 in p2. unfold subst1 in p2. simpl in p2. rewrite ?lift0_id in p2.
  pose proof (conversion_retype wfΣ c2 (annotated_app_argument k2)) as c2'.
  pose proof (conv_app_step k2 m1 p2 cs1' c2') as cs2.
  pose proof (conversion_retype wfΣ cs2 k2) as cs2'.
  pose proof (prod_cod_chain (annotated_typing_boundary (wfΣ := wfΣ) (annotated_app_head k2)).π2
    p2 c2') as p3. rewrite ep3 in p3. unfold subst1 in p3. simpl in p3. rewrite ?subst_lift_succ ?lift0_id in p3.
  pose proof (conv_app_step hms m2 p3 cs2' (cumul_Refl typing Σ Γ Conv _ _ (annotated_app_argument hms))) as cs3.
  pose proof (conversion_retype wfΣ cs3 hms) as cs3'.
  (* The motive applied to the two spines. *)
  destruct (annotated_typing_boundary (wfΣ := wfΣ) t3) as [rm hpm].
  pose proof (conv_app_step hredT t3 (chain_nil _ _ _)
    (cumul_Refl typing Σ Γ Conv _ _ (annotated_app_head hredT)) cs3') as cm.
  pose proof (conversion_retype wfΣ cm hredT) as cm'.
  pose proof (type_Conv _ _ _ _ _ _ hred (cumul_typing wfΣ _ _ _ _ _ cm').2 cm') as hred'.
  pose proof (typing_unique_path wfΣ Γ _ _ _ h5' h) as path.
  rw e5 in path.
  rewrite ?subst_lift_succ in path.
  exact (typing_along_cumul_path Γ _ _ _ path hred').
Qed.

End QuotReductRetyping.

(** The retyping statement the comparison and the checker rely on, proved
    from the injectivity assumptions alone. *)
Theorem quot_reduct_retyping {cf : checker_flags} {gc : GuardChecker}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hInj : Property1 Σ)
    (opaqueInjective : DeclarativeNeutralInjectivity Σ) :
  QuotReductRetyping Σ.
Proof.
  split.
  - intros Γ lift u decl mk u' decl' n1 n2 n3 n4 n5 n6 mk1 mk2 mk3 na sA sB A B T d hk d' hk' e hdom h.
    exact (quot_lift_reduct_retyping wfΣ hNorm hInj opaqueInjective Γ lift u decl mk u' decl'
      n1 n2 n3 n4 n5 n6 mk1 mk2 mk3 na sA sB A B T d hk d' hk' e hdom h).
  - intros Γ ind u decl mk u' decl' n1 n2 n3 n4 n5 mk1 mk2 mk3 na sA sB A B T d hk d' hk' e hpr hdom h.
    exact (quot_ind_reduct_retyping wfΣ hNorm hInj opaqueInjective Γ ind u decl mk u' decl'
      n1 n2 n3 n4 n5 mk1 mk2 mk3 na sA sB A B T d hk d' hk' e hpr hdom h).
Qed.

End AbstractPositivity.
