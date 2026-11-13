From MetaRocq.SafeChecker Require Import TemplateConversionTwoContexts.
(** * Completeness of the untyped checker on fixpoint heads
    A stuck fixpoint spine is compared by [Untyped.neutral_step] through
    [Untyped.recursive_block] on the two blocks, then as values on the
    arguments. The blocks' types and bodies are child value tasks, whose
    certificates come from the [nj_mfix] certificate of the lifted block in
    the extended context and are brought back by strengthening. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible PCUICWfUniverses PCUICGuardSpecification
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICCtxInst
  PCUICContextSubst PCUICGlobalEnv PCUICSigmaCalculus PCUICRenameDef PCUICEquality.
From MetaRocq.PCUIC.Syntax Require Import PCUICOnFreeVars PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICAstUtils.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSyntax.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalRenaming
  PCUICNormalCertificateRename PCUICNormalSound PCUICNormalSoundVariance PCUICComputationalNormalSound PCUICNormalComparisonSteps
  PCUICNormalComparisonInduction PCUICNormalComplete PCUICNormalReductionComplete PCUICWeakeningConv PCUICRenameConv.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp PCUICContextConversionTyp PCUICSubstCongr PCUICWeakeningTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionFoundations TemplateConversionSimulations TemplateConversionAgreements PCUICConversionCongruence.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import TemplateCheckCompleteness.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
  UntypedConversionSoundness UntypedConversionStepSoundness UntypedCaseAssembly UntypedLocalSoundness
  UntypedNeutralSoundness UntypedCompleteness UntypedCompletenessSteps
  UntypedHeadCompleteness UntypedRecordCompleteness UntypedFixSoundness UntypedNeutralCompleteness.
From MetaRocq.Template Require Ast AstUtils.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.

From MetaRocq.PCUIC.Conversion Require PCUICNormalCoreSize.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.

Set Default Goal Selector "!".
Module C := TypingCertificates.

(** ** Lifted blocks *)

Definition lift_mfix k (mfix : mfixpoint) : mfixpoint :=
  map (map_def (lift0 k) (lift k (#|mfix| + 0))) mfix.

Lemma lift_tFix k mfix idx : lift0 k (tFix mfix idx) = tFix (lift_mfix k mfix) idx.
Proof. reflexivity. Qed.

Lemma lift_mfix_length k mfix : #|lift_mfix k mfix| = #|mfix|.
Proof. apply length_map. Qed.

Lemma lift_mfix_context k mfix : fix_context (lift_mfix k mfix) = lift_context k 0 (fix_context mfix).
Proof. apply lift_fix_context. Qed.

Lemma lift_fix_inv k W mfix idx :
  lift0 k W = tFix mfix idx -> ∑ mfix0, W = tFix mfix0 idx × mfix = lift_mfix k mfix0.
Proof.
  destruct W; try discriminate. cbn. intro e. injection e as <- <-.
  eexists. split; reflexivity.
Qed.

Lemma isFixApp_fix_spine mfix idx xs : isFixApp (mkApps (tFix mfix idx) xs) = true.
Proof. unfold isFixApp. rewrite head_mkApps. reflexivity. Qed.

Ltac refute_fix_spine :=
  match goal with
  | e : mkApps (tFix _ _) ?args = _ |- _ =>
      destruct args using rev_ind; [discriminate e|rewrite mkApps_snoc in e; discriminate e]
  | e : _ = mkApps (tFix _ _) ?args |- _ =>
      destruct args using rev_ind; [discriminate e|rewrite mkApps_snoc in e; discriminate e]
  | e : mkApps (tCoFix _ _) ?args = _ |- _ =>
      destruct args using rev_ind; [discriminate e|rewrite mkApps_snoc in e; discriminate e]
  | e : _ = mkApps (tCoFix _ _) ?args |- _ =>
      destruct args using rev_ind; [discriminate e|rewrite mkApps_snoc in e; discriminate e]
  end.

(** ** Template shapes *)

Lemma template_mkApps_fix_app ds i f ys bs :
  T.mkApps (T.tFix ds i) bs = T.tApp f ys -> f = T.tFix ds i /\ ys = bs.
Proof. destruct bs; cbn; intro e; [discriminate e|injection e as <- <-; split; reflexivity]. Qed.

Lemma template_mkApps_fix_cons ds i b bs :
  T.mkApps (T.tFix ds i) (b :: bs) = T.tApp (T.tFix ds i) (b :: bs).
Proof. reflexivity. Qed.

(** ** The same shapes for cofixpoints *)

Lemma lift_tCoFix k mfix idx : lift0 k (tCoFix mfix idx) = tCoFix (lift_mfix k mfix) idx.
Proof. reflexivity. Qed.

Lemma lift_cofix_inv k W mfix idx :
  lift0 k W = tCoFix mfix idx -> ∑ mfix0, W = tCoFix mfix0 idx × mfix = lift_mfix k mfix0.
Proof.
  destruct W; try discriminate. cbn. intro e. injection e as <- <-.
  eexists. split; reflexivity.
Qed.

Lemma template_mkApps_cofix_cons ds i b bs :
  T.mkApps (T.tCoFix ds i) (b :: bs) = T.tApp (T.tCoFix ds i) (b :: bs).
Proof. reflexivity. Qed.

Section Fix.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
  .

Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Context (translated : untyped_source_contract Σ declarations backend).
Context {engine : untyped_execution declarations universes}
 {engine_correct : untyped_execution_correct (Σ := Σ) (declarations := declarations)}.
Local Abbreviation body := (@execution_step declarations universes backend engine).
Local Abbreviation exec := (orec_returns body).
Local Abbreviation nf_core_size := PCUICNormalCoreSize.nf_core_size.

(** ** Certificates of a fixpoint spine *)

Lemma spine_arg_certificates j (cert : C.certified_derivation Σ j) :
  forall Γ h T xs nargs T', j = C.nj_spine Γ h T xs nargs T' ->
  All (spine_certificate (Σ := Σ) Γ (S (nf_core_size nargs))) xs.
Proof.
  induction cert; intros Γ0 h0 T0 xs0 nargs0 T0' shape; try discriminate shape.
  - injection shape as <- <- <- <- <- <-. constructor.
  - injection shape as <- <- <- <- <- <-. constructor.
    + exists a.(aa_dom), nA, a.(aa_sdom), narg. split; [exact cert3|cbn [nf_core_size]; lia].
    + eapply All_impl; [exact (IHcert7 _ _ _ _ _ _ eq_refl)|].
      intros x hx. eapply spine_certificate_weaken; [|exact hx]. cbn [nf_core_size]; lia.
Qed.

(** The definitions' certificates, each smaller than the block's form. *)
Definition definition_certificate Γ Ξ bound (d : BasicAst.def Universes.Sort.t PCUICAst.term) : Type :=
  ∑ nty nb nty_lift,
    C.deep_type Σ Γ d.(dtype) nty d.(dsort) ×
    C.deep_normal Σ (Γ ,,, Ξ) d.(dbody) nb (lift0 #|Ξ| d.(dtype)) nty_lift d.(dsort) ×
    nf_core_size nty < bound × nf_core_size nb < bound.

Lemma definition_certificate_weaken Γ Ξ bound bound' d :
  bound <= bound' -> definition_certificate Γ Ξ bound d -> definition_certificate Γ Ξ bound' d.
Proof.
  intros le (nty & nb & nty_lift & ty & bd & lt1 & lt2). exists nty, nb, nty_lift.
  split; [exact ty|split; [exact bd|split; lia]].
Qed.

Lemma mfix_certificates j (cert : C.certified_derivation Σ j) :
  forall Γ Ξ ds nds, j = C.nj_mfix Γ Ξ ds nds ->
  All (definition_certificate Γ Ξ (nf_core_size nds)) ds.
Proof.
  induction cert; intros Γ0 Ξ0 ds0 nds0 shape; try discriminate shape.
  - injection shape as <- <- <- <-. constructor.
  - injection shape as <- <- <- <-. constructor.
    + exists nty, nb, nty_lift. split; [exact cert1|split; [exact cert2|cbn [nf_core_size]; split; lia]].
    + eapply All_impl; [exact (IHcert3 _ _ _ _ eq_refl)|].
      intros x hx. eapply definition_certificate_weaken; [|exact hx]. cbn [nf_core_size]; lia.
Qed.

(** A fixpoint spine's certificate: the block and the arguments. *)
Lemma fix_spine_certificates j (cert : C.certified_derivation Σ j) :
  forall Γ mfix idx xs n T S, j = C.nj_neutral Γ (mkApps (tFix mfix idx) xs) n T S ->
  All (spine_certificate (Σ := Σ) Γ (nf_core_size n)) xs ×
  ∑ nds, All (definition_certificate Γ (fix_context mfix) (nf_core_size nds)) mfix × nf_core_size nds < nf_core_size n.
Proof.
  induction cert; intros Γ0 mfix0 idx0 xs0 n0 T0 S0 shape; try discriminate shape.
  - injection shape as <- split _ _ _. refute_fix_spine.
  - injection shape as <- split _ _ _. refute_fix_spine.
  - injection shape as <- split _ _ _.
    destruct xs0 as [|x xs0 _] using rev_ind; [discriminate split|].
    rewrite mkApps_snoc in split. unfold mkApp in split. injection split as _ _ _ _ _ ef _.
    rewrite ef, isFixApp_fix_spine in e. discriminate e.
  - injection shape as <- split _ _ _. refute_fix_spine.
  - injection shape as <- split _ _ _. refute_fix_spine.
  - injection shape as <- split _ _ _. refute_fix_spine.
  - injection shape as <- split _ _ _. refute_fix_spine.
  - injection shape as <- split <- <- <-.
    destruct (mkApps_notApp_inj (tFix mfix idx) (tFix mfix0 idx0) _ _ eq_refl eq_refl split) as [e' <-].
    injection e' as <- <-.
    split.
    + eapply All_impl; [exact (spine_arg_certificates _ cert3 _ _ _ _ _ _ eq_refl)|].
      intros x hx. eapply spine_certificate_weaken; [|exact hx]. cbn [nf_core_size]; lia.
    + exists nds. split; [exact (mfix_certificates _ cert2 _ _ _ _ eq_refl)|cbn [nf_core_size]; lia].
  - injection shape as <- -> <- <- <-;
    match goal with IH : forall _ _ _ _ _ _ _, C.nj_neutral _ _ _ _ _ = _ -> _ |- _ => exact (IH _ _ _ _ _ _ _ eq_refl) end.
  - injection shape as <- -> <- <- <-;
    match goal with IH : forall _ _ _ _ _ _ _, C.nj_neutral _ _ _ _ _ = _ -> _ |- _ => exact (IH _ _ _ _ _ _ _ eq_refl) end.
Qed.

(** ** Strengthening *)

(** A value's certificate under a lifted telescope. *)
Lemma certificate_strengthening_ctx Γ Δ Ξ a A s m T nT sT :
  wf_local Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 Ξ) ->
  typing Σ (Γ ,,, Ξ) a A -> typing Σ (Γ ,,, Ξ) A (tSort s) ->
  C.deep_normal Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 Ξ) (lift #|Δ| #|Ξ| a) m T nT sT ->
  ∑ m' nA, C.deep_normal Σ (Γ ,,, Ξ) a m' A nA s × nf_core_size m' = nf_core_size m.
Proof.
  intros wfExtended typeda sorted lifted.
  destruct (hNorm.(C.deep_type_normalization_in) typeda sorted) as [nA [n certa]].
  pose proof (ren := nren_weaken Γ Δ Ξ wfExtended).
  pose proof (certified_derivation_rename (wfΣ := wfΣ) certa _ _ ren) as ra.
  cbn [nj_rename_goal nj_rename nj_ctx] in ra.
  rewrite <- !lift_rename in ra.
  destruct (joint_comparison_induction wfΣ hNorm hInj hComparison (S (nf_size (rename_nf (lift_renaming #|Δ| #|Ξ|) n))))
    as [_ [terms _]].
  pose proof (agree := terms _ (Nat.lt_succ_diag_r _) _ _ _ _ _ _ _ _ _ _ _ _
    (normal_ctx_bridge_refl wfExtended) ra lifted
    (conv_Refl _ _ _  _ _ (C.deep_normal_soundness Σ _ _ _ _ _ _ lifted))).
  exists n, nA. split; [exact certa|].
  rewrite <- (nf_core_size_rename (lift_renaming #|Δ| #|Ξ|) n). exact (normal_form_eqb_size _ _ _ agree).
Qed.

(** A type's certificate, from the type certificate of its lifting. *)
Lemma type_certificate_strengthening Γ Δ A s m s' :
  wf_local Σ (Γ ,,, Δ) -> typing Σ Γ A (tSort s) ->
  C.deep_type Σ (Γ ,,, Δ) (lift0 #|Δ| A) m s' ->
  ∑ m' nA, C.deep_normal Σ Γ A m' (tSort s) nA (Sort.super s) × nf_core_size m' = nf_core_size m.
Proof.
  intros wfExtended typedA lifted.
  pose proof (sortA := type_Sort _ _ _ (typing_wf_local typedA) (typing_wf_sort wfΣ typedA)).
  destruct (hNorm.(C.deep_type_normalization_in) typedA sortA) as [nA [n certa]].
  pose proof (ren := nren_weaken Γ Δ [] wfExtended : nren (Σ := Σ) Γ (Γ ,,, Δ) (lift_renaming #|Δ| 0)).
  pose proof (certified_derivation_rename (wfΣ := wfΣ) certa _ _ ren) as ra.
  cbn [nj_rename_goal nj_rename nj_ctx] in ra.
  rewrite <- !lift_rename in ra. cbn [lift] in ra.
  pose proof (typedLift := weakening Σ Γ Δ A (tSort s) wfΣ wfExtended typedA). cbn [lift] in typedLift.
  destruct (deep_normal_typed_at_sort wfΣ hNorm hInj ra typedLift) as [R ra'].
  destruct (joint_comparison_induction wfΣ hNorm hInj hComparison (S (nf_size (rename_nf (lift_renaming #|Δ| 0) n))))
    as [typesBelow _].
  pose proof (agree := typesBelow _ (Nat.lt_succ_diag_r _) _ _ _ _ _ _ _ _
    (normal_ctx_bridge_refl wfExtended) ra' lifted (conv_Refl _ _ _  _ _ typedLift)).
  exists n, nA. split; [exact certa|].
  rewrite <- (nf_core_size_rename (lift_renaming #|Δ| 0) n). exact (normal_form_eqb_size _ _ _ agree).
Qed.

(** Two types whose liftings are related by a chain are related by a chain:
    their type certificates, weakened along the same renaming, are compared
    up to lifts by the chain of the liftings; that comparison is invariant
    under an injective renaming; and its soundness gives the chain. *)
Lemma chain_strengthening Γ Δ Ξ A B s s' :
  wf_local Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 Ξ) -> typing Σ (Γ ,,, Ξ) A (tSort s) -> typing Σ (Γ ,,, Ξ) B (tSort s') ->
  PCUICConversionChain.Chain Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 Ξ) (lift #|Δ| #|Ξ| A) (lift #|Δ| #|Ξ| B) ->
  PCUICConversionChain.Chain Σ (Γ ,,, Ξ) A B.
Proof.
  intros wfExtended typedA typedB lifted.
  pose proof (sortA := type_Sort _ _ _ (typing_wf_local typedA) (typing_wf_sort wfΣ typedA)).
  pose proof (sortB := type_Sort _ _ _ (typing_wf_local typedB) (typing_wf_sort wfΣ typedB)).
  destruct (hNorm.(C.deep_type_normalization_in) typedA sortA) as [mA [nA certa]].
  destruct (hNorm.(C.deep_type_normalization_in) typedB sortB) as [mB [nB certb]].
  pose proof (deep_normal_sort_type wfΣ certa) as ta.
  pose proof (deep_normal_sort_type wfΣ certb) as tb.
  pose proof (ren := nren_weaken Γ Δ Ξ wfExtended : nren (Σ := Σ) (Γ ,,, Ξ) (Γ ,,, Δ ,,, lift_context #|Δ| 0 Ξ) (lift_renaming #|Δ| #|Ξ|)).
  pose proof (certified_derivation_rename (wfΣ := wfΣ) ta _ _ ren) as ra.
  pose proof (certified_derivation_rename (wfΣ := wfΣ) tb _ _ ren) as rb.
  cbn [nj_rename_goal nj_rename nj_ctx] in ra, rb.
  rewrite <- !lift_rename in ra, rb.
  destruct (joint_comparison_induction wfΣ hNorm hInj hComparison (S (nf_size (rename_nf (lift_renaming #|Δ| #|Ξ|) nA))))
    as [typesBelow [termsBelow _]].
  pose proof (el := el_comparison_below_of_type wfΣ hNorm hInj _ typesBelow termsBelow _ (Nat.lt_succ_diag_r _) _ _ _ _ _ _ _
    (normal_ctx_bridge_refl wfExtended) ra rb lifted).
  assert (inj : injective (lift_renaming #|Δ| #|Ξ|)).
  { intros i j same. unfold lift_renaming in same.
    destruct (Nat.leb_spec #|Ξ| i); destruct (Nat.leb_spec #|Ξ| j); lia. }
  rewrite ((rename_nf_eqb_gen Σ (S (nf_size nA)) nA (Nat.lt_succ_diag_r _) _ nB inj).2.2.2) in el.
  pose proof (normal_derivation_comparison_sound wfΣ hNorm hInj _ ta) as [_ up].
  exact (deep_type_el_upper_chain wfΣ nA up (Γ ,,, Ξ) (Γ ,,, Ξ) A B nB s s' (normal_ctx_bridge_refl (typing_wf_local typedA)) ta tb el).
Qed.

Lemma chain_strengthening0 Γ Δ A B s s' :
  wf_local Σ (Γ ,,, Δ) -> typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s') ->
  PCUICConversionChain.Chain Σ (Γ ,,, Δ) (lift0 #|Δ| A) (lift0 #|Δ| B) -> PCUICConversionChain.Chain Σ Γ A B.
Proof. intros w a b ch. exact (chain_strengthening Γ Δ [] A B s s' w a b ch). Qed.

(** A lifted operand never agrees with a neutral spine; the checker sees its
    lifted type through the erasure of [tUp]. *)
Lemma spine_progress_lift_cases Γ Δ extra Z args Y TY :
  isApp Z = false -> typing Σ Γ Y TY -> C.whnf Σ Γ Y ->
  (forall Y' TY', typing Σ Γ Y' TY' -> C.whnf Σ Γ Y' -> PCUICErasureNormalDeterminism.not_up Y' -> not_upA Y' ->
    neutral_progress (Σ := Σ) (declarations := declarations) Γ Δ extra (mkApps Z args) Y') ->
  neutral_progress (Σ := Σ) (declarations := declarations) Γ Δ extra (mkApps Z args) Y.
Proof.
  intros nonapp typedY normalY plain.
  refine (whnf_lift_cases wfΣ hInj hNorm Γ Y TY
    (fun y answer => exec (Untyped.neutral (trans_local Γ) (trans (mkApps Z args)) y) (Some answer))
    (fun Y' => declarative_neutral_agree Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| (mkApps Z args)) extra) (mkApps (lift0 #|Δ| Y') extra))
    typedY normalY _ _ plain).
  - intros s0 s0' N agree.
    change (mkApps (lift0 #|Δ| (tUp s0 s0' N)) extra) with (mkApps (lift0 #|Δ| (mkApps (tUp s0 s0' N) [])) extra) in agree.
    destruct (agree_spine_lifted _ _ Z args (tUp s0 s0' N) [] extra nonapp eq_refl agree)
      as [_ [heads _]].
    cbn [lift] in heads. depelim heads.
  - intros T0 s1 f0 agree.
    change (mkApps (lift0 #|Δ| (tUpA T0 s1 f0)) extra) with (mkApps (lift0 #|Δ| (mkApps (tUpA T0 s1 f0) [])) extra) in agree.
    destruct (agree_spine_lifted _ _ Z args (tUpA T0 s1 f0) [] extra nonapp eq_refl agree)
      as [_ [heads _]].
    cbn [lift] in heads. depelim heads.
Qed.

(** ** The block comparison *)

Definition type_check (Γ' : Ast.Env.context) (d e : TemplateBasicAst.def T.term) : Untyped.action bool :=
  if Nat.eqb d.(TemplateBasicAst.rarg) e.(TemplateBasicAst.rarg) &&
     eqb d.(TemplateBasicAst.dname).(binder_relevance) e.(TemplateBasicAst.dname).(binder_relevance)
  then Untyped.conv Γ' d.(TemplateBasicAst.dtype) e.(TemplateBasicAst.dtype) else Untyped.pure (Some false).

Definition body_check (Γ' : Ast.Env.context) (ds : TemplateBasicAst.mfixpoint T.term) (d e : TemplateBasicAst.def T.term) : Untyped.action bool :=
  Untyped.conv (template_fix_context ds ++ Γ') d.(TemplateBasicAst.dbody) e.(TemplateBasicAst.dbody).

Lemma recursive_block_unfold Γ' ds es :
  Untyped.recursive_block Γ' ds es =
  if Nat.eqb #|ds| #|es|
  then Untyped.and_then (Untyped.all_pairs (type_check Γ') ds es) (fun _ => Untyped.all_pairs (body_check Γ' ds) ds es)
  else Untyped.pure (Some false).
Proof. reflexivity. Qed.

(** What a successful comparison of two types establishes. *)
Definition types_relation Γ (d e : BasicAst.def Universes.Sort.t PCUICAst.term) : Type :=
  d.(rarg) = e.(rarg) × PCUICConversionChain.Chain Σ Γ d.(dtype) e.(dtype) ×
  eq_binder_annot d.(dname) e.(dname) × (relevance_of_sort d.(dsort) = relevance_of_sort e.(dsort)).

Lemma types_walk bound (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child) Γ Δ
  (wfExtended : wf_local Σ (Γ ,,, Δ)) :
  forall ds es,
  All (on_def_type (lift_typing1 (typing Σ)) Γ) ds -> All (on_def_type (lift_typing1 (typing Σ)) Γ) es ->
  All (fun d => ∑ nty, C.deep_type Σ (Γ ,,, Δ) (lift0 #|Δ| d.(dtype)) nty d.(dsort) × nf_core_size nty < bound) ds ->
  exists answer,
    exec (Untyped.all_pairs (type_check (trans_local Γ))
      (map template_erased_definition ds) (map template_erased_definition es)) (Some answer) /\
    (answer = true -> ∥ All2 (types_relation Γ) ds es ∥) /\
    (All2 (fun d e => PCUICConversionChain.Chain Σ (Γ ,,, Δ) (lift0 #|Δ| d.(dtype)) (lift0 #|Δ| e.(dtype)) ×
       d.(rarg) = e.(rarg) × eq_binder_annot d.(dname) e.(dname)) ds es -> answer = true).
Proof.
  intros ds. induction ds as [|d ds IH]; intros es typedL typedR certs.
  - destruct es as [|e es].
    + exists true. split; [constructor|split; [intros _; exact (sq All2_nil)|reflexivity]].
    + exists false. split; [constructor|split; [discriminate|intro agree; depelim agree]].
  - destruct es as [|e es].
    + exists false. split; [constructor|split; [discriminate|intro agree; depelim agree]].
    + depelim typedL. depelim typedR. depelim certs.
      match goal with h : on_def_type _ _ d |- _ => rename h into onTypeL end.
      match goal with h : on_def_type _ _ e |- _ => rename h into onTypeR end.
      match goal with h : ∑ _, _ |- _ => destruct h as (nty & certLifted & lt) end.
      destruct (def_type_typing (sq onTypeL)) as [typeL]. destruct (def_type_typing (sq onTypeR)) as [typeR].
      cbn [map Untyped.all_pairs]. unfold type_check at 1.
      cbn [template_erased_definition TemplateBasicAst.rarg TemplateBasicAst.dname TemplateBasicAst.dtype].
      pose proof (sortL := type_Sort _ _ _ (typing_wf_local typeL) (typing_wf_sort wfΣ typeL)).
      pose proof (sortR := type_Sort _ _ _ (typing_wf_local typeR) (typing_wf_sort wfΣ typeR)).
      destruct (Nat.eqb_spec d.(rarg) e.(rarg)) as [er|ner]; cbn [andb].
      2:{ exists false. split; [|split].
          - unfold Untyped.and_then. refine (graph_bind _ _ _ _ (returns_ret _) _).
            cbv beta iota. unfold Untyped.pure. apply returns_ret.
          - discriminate.
          - intro agree. depelim agree.
            match goal with h : PCUICConversionChain.Chain _ _ _ _ × _ |- _ => destruct h as (_ & er & _) end.
            exfalso. exact (ner er). }
      destruct (eqb_spec d.(dname).(binder_relevance) e.(dname).(binder_relevance)) as [en|nen].
      2:{ exists false. split; [|split].
          - unfold Untyped.and_then. refine (graph_bind _ _ _ _ (returns_ret _) _).
            cbv beta iota. unfold Untyped.pure. apply returns_ret.
          - discriminate.
          - intro agree. depelim agree.
            match goal with h : PCUICConversionChain.Chain _ _ _ _ × _ |- _ => destruct h as (_ & _ & en) end.
            exfalso. exact (nen en). }
      destruct (type_certificate_strengthening _ _ _ _ _ _ wfExtended typeL certLifted) as (m' & nA & certA & size).
      assert (smaller : task_size (utask_values Γ d.(dtype) e.(dtype) (tSort d.(dsort)) (tSort e.(dsort)) (Sort.super d.(dsort)) (Sort.super e.(dsort)) m' nA certA) < bound)
        by (cbn [task_size]; lia).
      destruct (ih _ smaller typeL typeR sortL sortR (inr (_; _; (eq_refl, eq_refl)))) as [answer [graphC correct]].
      destruct answer.
      * pose proof (join := proj1 correct eq_refl).
        destruct (join _ _ typeL typeR
          (inl (inr (_; _; (eq_refl, eq_refl))))) as [ch].
        destruct (IH es typedL typedR certs) as [answer [graphRest [soundRest correctRest]]].
        exists answer. split; [|split].
        -- unfold Untyped.and_then. exact (graph_bind _ _ _ _ (exec_conv _ _ _ _ graphC) graphRest).
        -- intro e'. destruct (soundRest e') as [tail]. apply sq. constructor; [|exact tail].
           exact (er, (ch, (en, PCUICChainCollapse.chain_sort_relevance wfΣ hNorm hInj ch typeL typeR))).
        -- intro agree. depelim agree. apply correctRest. assumption.
      * exists false. split; [|split].
        -- unfold Untyped.and_then. exact (graph_bind _ _ _ _ (exec_conv _ _ _ _ graphC) (returns_ret _)).
        -- discriminate.
        -- intro agree. depelim agree.
           match goal with h : PCUICConversionChain.Chain _ _ _ _ × _ |- _ => destruct h as (chLifted & _) end.
           pose proof (ch := chain_strengthening0 Γ Δ _ _ _ _ wfExtended typeL typeR chLifted).
           exact (proj2 correct (inr (_; _; (typeL, (typeR, sq ch))))).
Qed.

(** Comparing the bodies, once the types agree. *)
Lemma bodies_walk bound (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child) Γ Δ
  ds0 es0
  (hwL : wf_local Σ (Γ ,,, fix_context ds0))
  (wfΞ : wf_local Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 (fix_context ds0))) :
  forall ds es,
  All2 (fun d e => typing Σ (Γ ,,, fix_context ds0) e.(dbody) (lift0 #|fix_context ds0| d.(dtype))) ds es ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds0) Γ) ds ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context es0) Γ) es ->
  All (fun d => ∑ nb T nT sT, C.deep_normal Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 (fix_context ds0))
     (lift #|Δ| #|fix_context ds0| d.(dbody)) nb T nT sT × nf_core_size nb < bound) ds ->
  exists answer,
    exec (Untyped.all_pairs (body_check (trans_local Γ) (map template_erased_definition ds0))
      (map template_erased_definition ds) (map template_erased_definition es)) (Some answer) /\
    (All2 (fun d e => ∑ T, convSpec0 typing Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 (fix_context ds0))
       (lift #|Δ| #|fix_context ds0| d.(dbody)) (lift #|Δ| #|fix_context ds0| e.(dbody)) T) ds es -> answer = true).
Proof.
  assert (context : template_fix_context (map template_erased_definition ds0) ++ trans_local Γ
    = trans_local (Γ ,,, fix_context ds0)).
  { rewrite <- trans_fix_context. unfold trans_local, app_context. symmetry. apply map_app. }
  intros ds es relation. induction relation as [|d e ds es moved _ IH];
    intros typedL bodiesL bodiesR certs.
  - exists true. split; [constructor|reflexivity].
  - depelim typedL. depelim bodiesL. depelim bodiesR. depelim certs.
    match goal with h : on_def_type _ _ d |- _ => rename h into onTypeL end.
    match goal with h : on_def_body _ _ _ d |- _ => rename h into onBodyL end.
    match goal with h : on_def_body _ _ _ e |- _ => rename h into onBodyR end.
    match goal with h : ∑ _, _ |- _ => destruct h as (nb & T & nT & sT & certLifted & lt) end.
    pose proof (typeL := def_type_typing (sq onTypeL)).
    pose proof (bodyL := def_body_typing (sq onBodyL)).
    pose proof (bodyR := def_body_typing (sq onBodyR)).
    destruct (def_lifted_sorting (sq wfΣ) bodyL typeL) as [sorted].
    destruct bodyL as [bodyL].
    cbn [map Untyped.all_pairs]. unfold body_check at 1. rewrite context.
    cbn [template_erased_definition TemplateBasicAst.dbody].
    destruct (certificate_strengthening_ctx _ _ _ _ _ _ _ _ _ _ wfΞ bodyL sorted certLifted) as (m' & nA & certA & size).
    assert (smaller : task_size (utask_values (Γ ,,, fix_context ds0) d.(dbody) e.(dbody)
      (lift0 #|fix_context ds0| d.(dtype)) (lift0 #|fix_context ds0| d.(dtype)) d.(dsort) d.(dsort) m' nA certA) < bound)
      by (cbn [task_size]; lia).
    destruct (ih _ smaller bodyL moved sorted sorted (inl (PCUICConversionChain.chain_nil _ _ _)))
      as [answer [graphC correct]].
    destruct answer.
    + destruct (IH typedL bodiesL bodiesR certs) as [answer [graphRest correctRest]].
      exists answer. split.
      * unfold Untyped.and_then. exact (graph_bind _ _ _ _ (exec_conv _ _ _ _ graphC) graphRest).
      * intro agree. depelim agree. apply correctRest. assumption.
    + exists false. split.
      * unfold Untyped.and_then. exact (graph_bind _ _ _ _ (exec_conv _ _ _ _ graphC) (returns_ret _)).
      * intro agree. depelim agree.
        match goal with h : ∑ _, convSpec0 _ _ _  _ _ _ |- _ => destruct h as (T' & convLifted) end.
        pose proof (unlifted := conversion_strengthening wfΣ hInj hNorm hComparison _ _ _ _ _ _ _ _
          wfΞ bodyL moved sorted convLifted).
        exact (proj2 correct (inl (conversion_join wfΣ unlifted))).
Qed.

(** The whole block: the checker's [recursive_block] against the declarative [chain_mfixpoint]
    of the lifted blocks. *)
Lemma block_complete bound (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
  Γ Δ (wfExtended : wf_local Σ (Γ ,,, Δ)) (wfΓ : wf_local Σ Γ) ds0 es0
  (typedL : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds0)
  (bodiesL : All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds0) Γ) ds0)
  (typedR : All (on_def_type (lift_typing1 (typing Σ)) Γ) es0)
  (bodiesR : All (on_def_body (lift_typing1 (typing Σ)) (fix_context es0) Γ) es0)
  (certs : All (definition_certificate (Γ ,,, Δ) (fix_context (lift_mfix #|Δ| ds0)) bound) (lift_mfix #|Δ| ds0)) :
  exists answer,
    exec (Untyped.recursive_block (trans_local Γ)
      (map template_erased_definition ds0) (map template_erased_definition es0)) (Some answer) /\
    (chain_mfixpoint Σ (Γ ,,, Δ) (lift_mfix #|Δ| ds0) (lift_mfix #|Δ| es0) -> answer = true).
Proof.
  pose proof (certs' := All_map_inv _ _ _ certs).
  assert (typeCerts : All (fun d => ∑ nty, C.deep_type Σ (Γ ,,, Δ) (lift0 #|Δ| d.(dtype)) nty d.(dsort)
    × nf_core_size nty < bound) ds0).
  { eapply All_impl; [exact certs'|]. intros d (nty & nb & nty_lift & certT & _ & lt & _).
    cbn [map_def dtype dsort] in certT. exists nty. split; [exact certT|exact lt]. }
  assert (bodyCerts : All (fun d => ∑ nb T nT sT, C.deep_normal Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 (fix_context ds0))
    (lift #|Δ| #|fix_context ds0| d.(dbody)) nb T nT sT × nf_core_size nb < bound) ds0).
  { eapply All_impl; [exact certs'|]. intros d (nty & nb & nty_lift & _ & certB & _ & lt).
    rewrite lift_mfix_context in certB. cbn [map_def dbody dtype dsort] in certB.
    rewrite fix_context_length. rewrite Nat.add_0_r in certB.
    do 4 eexists. split; [exact certB|exact lt]. }
  rewrite recursive_block_unfold, !length_map.
  destruct (Nat.eqb_spec #|ds0| #|es0|) as [len|nlen].
  2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
      intro agree. exfalso. apply nlen. pose proof (l := All2_length agree).
      rewrite !lift_mfix_length in l. exact l. }
  destruct (types_walk bound ih Γ Δ wfExtended ds0 es0 typedL typedR typeCerts) as [a [graphT [soundT correctT]]].
  assert (agreeTypes : chain_mfixpoint Σ (Γ ,,, Δ) (lift_mfix #|Δ| ds0) (lift_mfix #|Δ| es0) ->
    All2 (fun d e => PCUICConversionChain.Chain Σ (Γ ,,, Δ) (lift0 #|Δ| d.(dtype)) (lift0 #|Δ| e.(dtype)) ×
       d.(rarg) = e.(rarg) × eq_binder_annot d.(dname) e.(dname)) ds0 es0).
  { intro agree. unfold chain_mfixpoint, lift_mfix in agree. apply All2_map_inv in agree.
    eapply All2_impl; [exact agree|]. intros d e (convT & _ & er & en & _).
    cbn [map_def dtype dsort rarg dname] in *. exact (convT, (unbox er, unbox en)). }
  destruct a.
  2:{ exists false. split.
      - unfold Untyped.and_then. exact (graph_bind _ _ _ _ graphT (returns_ret _)).
      - intro agree. apply correctT. exact (agreeTypes agree). }
  destruct (soundT eq_refl) as [relation].
  pose proof (hwL := alpha_wf_local_fix_context wfΓ bodiesL).
  pose proof (hwR := alpha_wf_local_fix_context wfΓ bodiesR).
  pose proof (movedAll := PCUICSafeConversionView.recursive_right_bodies wfΣ hwL hwR
    (All2_impl relation (fun d e r => r.2.1)) bodiesR).
  assert (wfΞ : wf_local Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 (fix_context ds0))).
  { exact (weakening_wf_local (wfΣ := wfΣ) hwL wfExtended). }
  destruct (bodies_walk bound ih Γ Δ ds0 es0 hwL wfΞ ds0 es0 movedAll
    typedL bodiesL bodiesR bodyCerts) as [b [graphB correctB]].
  exists b. split.
  - unfold Untyped.and_then. exact (graph_bind _ _ _ _ graphT graphB).
  - intro agree. apply correctB.
    unfold chain_mfixpoint in agree. rewrite lift_mfix_context in agree. unfold lift_mfix in agree.
    apply All2_map_inv in agree.
    eapply All2_impl; [exact agree|]. intros d e (_ & convB & _).
    cbn [map_def dbody dtype dsort] in convB. rewrite fix_context_length. rewrite !Nat.add_0_r, <- len in convB.
    eexists. exact convB.
Qed.

(** ** The fixpoint heads *)

(** Two bare fixpoints: the checker's [recursive_block] against the agreement of the lifted heads. *)
Lemma fix_heads_complete_plain bound (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
  Γ Δ (wfExtended : wf_local Σ (Γ ,,, Δ)) mfix idx Y TX TY :
  typing Σ Γ (tFix mfix idx) TX -> typing Σ Γ Y TY -> C.whnf Σ Γ Y -> PCUICErasureNormalDeterminism.not_up Y -> not_upA Y ->
  All (definition_certificate (Γ ,,, Δ) (fix_context (lift_mfix #|Δ| mfix)) bound) (lift_mfix #|Δ| mfix) ->
  exists answer,
    exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans (tFix mfix idx)) (trans Y)) (Some answer) /\
    (declarative_neutral_agree Σ (Γ ,,, Δ) (tFix (lift_mfix #|Δ| mfix) idx) (lift0 #|Δ| Y) -> answer = true).
Proof.
  intros typedX typedY normalY nuY rootY certs.
  assert (eY0 : strip_up Y = Y) by (clear - nuY; destruct Y; first [contradiction|reflexivity]).
  pose proof (spY := whnf_spine_plain _ _ normalY nuY rootY).
  pose proof (plainY := whnf_trans_plain _ _ _ typedY normalY).
  unfold Untyped.neutral_step. destruct (template_partial_shortcut _ _ && Untyped.untyped_stuck _ && Untyped.untyped_stuck _); cbv beta iota.
  { exists true. split; [apply returns_ret|reflexivity]. }
  cbn [trans]. destruct (trans Y) eqn:eY; cbv beta iota.
  all: try (cbn in plainY; discriminate plainY).
  all: try (exists false; split; [unfold Untyped.pure; apply returns_ret|];
    intro agree; destruct (declarative_neutral_fix_left agree) as (mfix' & e & _);
    destruct (lift_fix_inv _ _ _ _ e) as (mfixY & -> & _); cbn in eY; discriminate eY).
  match type of eY with _ = T.tFix ?a ?b => rename a into es; rename b into l end.
  destruct (trans_fix_inv _ _ _ spY eY) as (es0 & eS & ->). rewrite eY0 in eS. subst Y.
  destruct (Nat.eqb_spec idx l) as [<-|neq]; cbv beta iota.
  2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
      intro agree. destruct (declarative_neutral_fix_left agree) as (mfix' & e & _).
      destruct (lift_fix_inv _ _ _ _ e) as (mfix0 & e' & _). exfalso. injection e' as _ e'.
      exact (neq (eq_sym e')). }
  destruct (inversion_tFix (wfΣ := wfΣ) typedX) as [decl [wfΓ [guard [nth [typedL [bodiesL [wff obs]]]]]]].
  destruct (inversion_tFix (wfΣ := wfΣ) typedY) as [decl' [_ [guard' [_ [typedR [bodiesR [wff' obs']]]]]]].
  destruct (block_complete bound ih Γ Δ wfExtended wfΓ mfix es0 typedL bodiesL typedR bodiesR certs)
    as [b [graphB correctB]].
  exists b. split; [exact graphB|].
  intro agree. destruct (declarative_neutral_fix_left agree) as (mfix' & e & block).
  destruct (lift_fix_inv _ _ _ _ e) as (mfix0 & e' & ->). injection e' as <-.
  exact (correctB block).
Qed.

Lemma fix_heads_complete bound (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
  Γ Δ (wfExtended : wf_local Σ (Γ ,,, Δ)) mfix idx Y TX TY :
  typing Σ Γ (tFix mfix idx) TX -> typing Σ Γ Y TY -> C.whnf Σ Γ Y ->
  All (definition_certificate (Γ ,,, Δ) (fix_context (lift_mfix #|Δ| mfix)) bound) (lift_mfix #|Δ| mfix) ->
  exists answer,
    exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans (tFix mfix idx)) (trans Y)) (Some answer) /\
    (declarative_neutral_agree Σ (Γ ,,, Δ) (tFix (lift_mfix #|Δ| mfix) idx) (lift0 #|Δ| Y) -> answer = true).
Proof.
  intros typedX typedY normalY certs.
  refine (whnf_lift_cases wfΣ hInj hNorm Γ Y TY
    (fun y answer => exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans (tFix mfix idx)) y) (Some answer))
    (fun Y' => declarative_neutral_agree Σ (Γ ,,, Δ) (tFix (lift_mfix #|Δ| mfix) idx) (lift0 #|Δ| Y'))
    typedY normalY _ _ _).
  - intros s0 s0' N agree. destruct (declarative_neutral_fix_left agree) as (mfix' & e & _). cbn in e. discriminate e.
  - intros T0 s1 f0 agree. destruct (declarative_neutral_fix_left agree) as (mfix' & e & _). cbn in e. discriminate e.
  - intros Y' TY' typedY' normalY' nuY' rootY'.
    exact (fix_heads_complete_plain bound ih Γ Δ wfExtended mfix idx Y' TX TY' typedX typedY' normalY' nuY' rootY' certs).
Qed.

(** The [shape_fix] obligation: a fixpoint spine against any whnf. *)
Lemma fix_shape_complete_plain bound (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
  k (IHk : neutral_ih (Σ := Σ) (declarations := declarations) bound k) Γ Δ mfix idx args Y extra n T S TX TY :
  wf_local Σ (Γ ,,, Δ) ->
  typing Σ Γ (mkApps (tFix mfix idx) args) TX -> typing Σ Γ Y TY ->
  C.whne Σ Γ (mkApps (tFix mfix idx) args) -> C.whnf Σ Γ Y -> PCUICErasureNormalDeterminism.not_up Y -> not_upA Y ->
  C.deep_neutral Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| (mkApps (tFix mfix idx) args)) extra) n T S ->
  nf_core_size n <= k -> nf_core_size n <= bound ->
  neutral_progress (Σ := Σ) (declarations := declarations) Γ Δ extra (mkApps (tFix mfix idx) args) Y.
Proof.
  intros wfExtended typedX typedY neutralX normalY nuY rootY cert lt small.
  assert (eY0 : strip_up Y = Y) by (clear - nuY; destruct Y; first [contradiction|reflexivity]).
  pose proof (spY := whnf_spine_plain _ _ normalY nuY rootY).
  set (Z := tFix mfix idx) in *.
  set (X := mkApps Z args) in *.
  pose proof (splitY := spine_mkApps Y). pose proof (nonappW := spine_head Y).
  destruct (spine Y) as [W bargs] eqn:spineY. cbn in splitY, nonappW.
  assert (nonappZ : isApp Z = false) by reflexivity.
  pose proof (plainY := whnf_trans_plain _ _ _ typedY normalY).
  assert (certSpine : C.deep_neutral Σ (Γ ,,, Δ)
    (mkApps (tFix (lift_mfix #|Δ| mfix) idx) (map (map_annot_k (lift #|Δ|) 0) args ++ extra)) n T S).
  { unfold X, Z in cert. rewrite lift_mkApps, <- mkApps_app in cert. exact cert. }
  destruct (fix_spine_certificates _ certSpine _ _ _ _ _ _ _ eq_refl) as [argCerts (nds & defCerts & ltDefs)].
  pose proof (defCerts' := All_impl defCerts (fun d c => definition_certificate_weaken _ _ (nf_core_size nds) bound d ltac:(lia) c)).
  destruct (typing_spine_head _ _ _ _ typedX) as [TZ' typedZ].
  assert (typedY' : typing Σ Γ (mkApps W bargs) TY) by (rewrite splitY; exact typedY).
  destruct (typing_spine_head _ _ _ _ typedY') as [TW typedW].
  assert (normalW : C.whnf Σ Γ W) by (apply (whnf_spine_head wfΣ _ _ bargs); rewrite splitY; exact normalY).
  assert (agreeInv : declarative_neutral_agree Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| X) extra) (mkApps (lift0 #|Δ| Y) extra) ->
    (#|args| = #|bargs|) × declarative_neutral_agree Σ (Γ ,,, Δ) (lift0 #|Δ| Z) (lift0 #|Δ| W) ×
    All2 (fun a b => ∑ A, convSpec0 typing Σ (Γ ,,, Δ)  (lift0 #|Δ| a.(aa_arg)) (lift0 #|Δ| b.(aa_arg)) A) args bargs).
  { intro agree. rewrite <- splitY in agree. exact (agree_spine_lifted _ _ _ _ _ _ extra nonappZ nonappW agree). }
  assert (headW : declarative_neutral_agree Σ (Γ ,,, Δ) (lift0 #|Δ| Z) (lift0 #|Δ| W) -> ∑ mfix0, W = tFix mfix0 idx).
  { intro agree. destruct (declarative_neutral_fix_left agree) as (mfix' & e & _).
    destruct (lift_fix_inv _ _ _ _ e) as (mfix0 & -> & _). exists mfix0. reflexivity. }
  destruct (fix_heads_complete bound ih Γ Δ wfExtended mfix idx W _ _ typedZ typedW normalW defCerts')
    as [b [execHead correctHead]].
  change (trans (tFix mfix idx)) with (trans Z) in execHead.
  change (tFix (lift_mfix #|Δ| mfix) idx) with (lift0 #|Δ| Z) in correctHead.
  assert (typedX' : typing Σ Γ (mkApps Z args) TX) by exact typedX.
  enough (stepped : exists answer,
    exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans X) (trans Y)) (Some answer) /\
    (declarative_neutral_agree Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| X) extra) (mkApps (lift0 #|Δ| Y) extra) -> answer = true)).
  { destruct stepped as [answer [e c]]. exact (neutral_progress_of_step _ _ _ _ _ _ e c). }
  destruct args as [|a args].
  { (* A bare fixpoint. *)
    destruct (fix_heads_complete bound ih Γ Δ wfExtended mfix idx Y _ _ typedZ typedY normalY defCerts')
      as [b0 [exec0 correct0]].
    exists b0. split; [exact exec0|].
    intro agree. destruct (agree_bare _ _ extra Z Y nonappZ agree) as [_ agree']. exact (correct0 agree'). }
  assert (erasedX : trans X = T.tApp (trans Z) (map (fun a => trans a.(aa_arg)) (a :: args))).
  { unfold X. rewrite trans_mkApps. unfold Z. cbn [trans map]. apply template_mkApps_fix_cons. }
  destruct (All_app argCerts) as [certs _].
  assert (globalZ : template_global_head (trans Z) = false) by reflexivity.
  assert (nuZ : PCUICErasureNormalDeterminism.not_up Z) by exact I.
  clearbody X. clearbody Z.
  unfold Untyped.neutral_step.
  destruct (template_partial_shortcut (trans X) (trans Y) && Untyped.untyped_stuck (trans X) && Untyped.untyped_stuck (trans Y)); cbv beta iota.
  { exists true. split; [constructor|reflexivity]. }
  rewrite erasedX.
  destruct (trans Y) eqn:eY; cbv beta iota.
  all: try (cbn in plainY; discriminate plainY).
  all: try (exists false; split; [unfold Untyped.pure; apply returns_ret|];
    intro agree; destruct (agreeInv agree) as [len _]; exfalso;
    destruct bargs as [|b' bs]; [cbn in len; discriminate len|];
    rewrite <- splitY, trans_mkApps in eY; cbn [map] in eY;
    destruct (template_mkApps_cons_app (trans W) (trans b'.(aa_arg)) (map (fun a => trans a.(aa_arg)) bs))
      as (f' & ys' & e'); rewrite e' in eY; discriminate eY).
  match type of eY with _ = T.tApp ?h ?l => rename h into g; rename l into ys end.
  destruct (template_global_head g) eqn:globalG.
  - rewrite (global_heads_right_global _ _ globalZ globalG).
    exists false. split.
    { destruct (Nat.eqb _ _); cbv beta iota; constructor. }
    intro agree. destruct (agreeInv agree) as [len [heads _]]. exfalso.
    destruct (headW heads) as (mfix0 & ->).
    destruct bargs as [|b' bs]; [cbn in len; discriminate len|].
    rewrite <- splitY, trans_mkApps in eY. cbn [map trans] in eY. rewrite template_mkApps_fix_cons in eY.
    injection eY as eHead _. rewrite <- eHead in globalG. discriminate globalG.
  - destruct (ordinary_application_origin wfΣ hInj hNorm typedY spY eY globalG) as [nonemptyB [headEq argsEq]].
    rewrite eY0, spineY in nonemptyB, headEq, argsEq. cbn in nonemptyB, headEq, argsEq.
    subst g ys.
    rewrite (global_heads_none _ _ globalZ globalG).
    destruct (Nat.eqb_spec #|map (fun a => trans a.(aa_arg)) (a :: args)| #|map (fun a => trans a.(aa_arg)) bargs|)
      as [len|len]; cbv beta iota.
    + rewrite !length_map in len.
      destruct b.
      * pose proof (headsRelated := neutral_answer_sound Γ Z W
          (neutral_graph _ _ _ _ execHead) (not_up_unlifted _ nuZ)
          ltac:(destruct bargs as [|b0 bs0]; [cbn in len; lia|exact (spine_head_not_up wfΣ hInj hNorm _ _ _ _ _ typedY')])
          ltac:(revert nuZ nonappZ; generalize Z; intros z0 nu0 na0; unfold UntypedSpineNormal.plain; destruct z0; first [discriminate na0|exact nu0|exact I])
          ltac:(pose proof (pw := spine_head_plain _ spY eY0); rewrite spineY in pw; exact pw)).
        destruct (neutral_ordinary_head wfΣ hInj hNorm typedX' ltac:(discriminate)
          ltac:(destruct Z; first [exact nuZ|exact I]) globalZ headsRelated
          _ _ typedZ typedW) as [headsConv].
        destruct (spine_walk wfΣ hInj hHeads hNorm hComparison bound ih Γ Δ wfExtended (a :: args) bargs Z W _ _ typedX' typedY'
          (All_impl certs (fun x => spine_certificate_weaken _ _ _ x small)) len (_; headsConv))
          as [answer [walk correct]].
        exists answer. split.
        { unfold Untyped.and_then. exact (graph_bind _ _ _ _ (exec_neutral _ _ _ _ (neutral_graph _ _ _ _ execHead)) walk). }
        intro agree. destruct (agreeInv agree) as [_ [_ argsAgree]]. exact (correct argsAgree).
      * exists false. split.
        { unfold Untyped.and_then.
          exact (graph_bind _ _ _ _ (exec_neutral _ _ _ _ (neutral_graph _ _ _ _ execHead)) (returns_ret _)). }
        intro agree. destruct (agreeInv agree) as [_ [heads _]]. discriminate (correctHead heads).
    + exists false. split; [constructor|].
      intro agree. destruct (agreeInv agree) as [len' _]. rewrite !length_map in len. exact (False_ind _ (len len')).
Qed.

Lemma fix_shape_complete bound (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
  k (IHk : neutral_ih (Σ := Σ) (declarations := declarations) bound k) Γ Δ mfix idx args Y extra n T S TX TY :
  wf_local Σ (Γ ,,, Δ) ->
  typing Σ Γ (mkApps (tFix mfix idx) args) TX -> typing Σ Γ Y TY ->
  C.whne Σ Γ (mkApps (tFix mfix idx) args) -> C.whnf Σ Γ Y ->
  C.deep_neutral Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| (mkApps (tFix mfix idx) args)) extra) n T S ->
  nf_core_size n <= k -> nf_core_size n <= bound ->
  neutral_progress (Σ := Σ) (declarations := declarations) Γ Δ extra (mkApps (tFix mfix idx) args) Y.
Proof.
  intros wfExtended typedX typedY whneX normalY cert lt small.
  apply (spine_progress_lift_cases Γ Δ extra (tFix mfix idx) args Y TY eq_refl typedY normalY).
  intros Y' TY' typedY' normalY' nuY' rootY'.
  eapply fix_shape_complete_plain; eassumption.
Qed.


(** The certificates carried by a cofixpoint node: the block and the spine. *)
Lemma cofix_node_certificates Γ t idx nds nargs T nT s :
  C.deep_normal_whnf Σ Γ t (nfCoFix idx nds nargs) T nT s ->
  ∑ mfix args, (t = mkApps (tCoFix mfix idx) args) ×
    All (spine_certificate (Σ := Σ) Γ (S (nf_core_size nargs))) args ×
    All (definition_certificate Γ (fix_context mfix) (nf_core_size nds)) mfix.
Proof.
  intro node. unfold C.deep_normal_whnf in node.
  Local Ltac cofix_node_finish :=
    match goal with h : nfCoFix _ _ _ = nfCoFix _ _ _ |- _ => injection h as <- <- <- end;
    match goal with hm : C.certified_derivation _ (C.nj_mfix _ _ _ _), hs : C.certified_derivation _ (C.nj_spine _ _ _ _ _ _) |- _ =>
      eexists; eexists; split; [reflexivity|split;
        [exact (spine_arg_certificates _ hs _ _ _ _ _ _ eq_refl)|exact (mfix_certificates _ hm _ _ _ _ eq_refl)]] end.
  Local Ltac cofix_node_refute :=
    try discriminate;
    try nf_up_absurd;
    try refute_prim_type_node;
    try (exfalso; match goal with h : C.certified_derivation _ (C.nj_neutral _ _ _ _ _) |- _ =>
      pose proof (q := normal_derivation_neutral_nf Σ _ h); cbn in q; discriminate q end).
  depelim node; cofix_node_refute.
  all: try solve [cofix_node_finish].
  (* A cofixpoint at a stuck lift: the inner node sits at a type that is no lift. *)
  all: match goal with
    | hw : C.certified_derivation _ (C.nj_whnf _ (tUp _ _ _)),
      inner : C.certified_derivation _ (C.nj_normal_whnf _ _ _ _ _ _) |- _ =>
        pose proof (shapeA := whnf_up_inner _ _ _ _ hw); clear hw; depelim inner; cofix_node_refute
    end.
  all: try solve [cofix_node_finish].
  all: exfalso; destruct shapeA as [[wne|(? & ? & ? & eA)]|(? & eA)]; try discriminate eA.
  all: exact (whne_not_up _ wne _ _ _ _ eq_refl).
Qed.

Lemma cofix_heads_complete_plain bound (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
  Γ Δ (wfExtended : wf_local Σ (Γ ,,, Δ)) mfix idx Y TX TY :
  typing Σ Γ (tCoFix mfix idx) TX -> typing Σ Γ Y TY -> C.whnf Σ Γ Y -> PCUICErasureNormalDeterminism.not_up Y -> not_upA Y ->
  All (definition_certificate (Γ ,,, Δ) (fix_context (lift_mfix #|Δ| mfix)) bound) (lift_mfix #|Δ| mfix) ->
  exists answer,
    exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans (tCoFix mfix idx)) (trans Y)) (Some answer) /\
    (declarative_neutral_agree Σ (Γ ,,, Δ) (tCoFix (lift_mfix #|Δ| mfix) idx) (lift0 #|Δ| Y) -> answer = true).
Proof.
  intros typedX typedY normalY nuY rootY certs.
  assert (eY0 : strip_up Y = Y) by (clear - nuY; destruct Y; first [contradiction|reflexivity]).
  pose proof (spY := whnf_spine_plain _ _ normalY nuY rootY).
  pose proof (plainY := whnf_trans_plain _ _ _ typedY normalY).
  unfold Untyped.neutral_step. destruct (template_partial_shortcut _ _ && Untyped.untyped_stuck _ && Untyped.untyped_stuck _); cbv beta iota.
  { exists true. split; [apply returns_ret|reflexivity]. }
  cbn [trans]. destruct (trans Y) eqn:eY; cbv beta iota.
  all: try (cbn in plainY; discriminate plainY).
  all: try (exists false; split; [unfold Untyped.pure; apply returns_ret|];
    intro agree; destruct (declarative_neutral_cofix_left agree) as (mfix' & e & _);
    destruct (lift_cofix_inv _ _ _ _ e) as (mfixY & -> & _); cbn in eY; discriminate eY).
  match type of eY with _ = T.tCoFix ?a ?b => rename a into es; rename b into l end.
  destruct (trans_cofix_inv _ _ _ spY eY) as (es0 & eS & ->). rewrite eY0 in eS. subst Y.
  destruct (Nat.eqb_spec idx l) as [<-|neq]; cbv beta iota.
  2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
      intro agree. destruct (declarative_neutral_cofix_left agree) as (mfix' & e & _).
      destruct (lift_cofix_inv _ _ _ _ e) as (mfix0 & e' & _). exfalso. injection e' as _ e'.
      exact (neq (eq_sym e')). }
  destruct (inversion_tCoFix (wfΣ := wfΣ) typedX) as [decl [wfΓ [guard [nth [typedL [bodiesL wff]]]]]].
  destruct (inversion_tCoFix (wfΣ := wfΣ) typedY) as [decl' [_ [guard' [_ [typedR [bodiesR wff']]]]]].
  destruct (block_complete bound ih Γ Δ wfExtended wfΓ mfix es0 typedL bodiesL typedR bodiesR certs)
    as [b [graphB correctB]].
  exists b. split; [exact graphB|].
  intro agree. destruct (declarative_neutral_cofix_left agree) as (mfix' & e & block).
  destruct (lift_cofix_inv _ _ _ _ e) as (mfix0 & e' & ->). injection e' as <-.
  exact (correctB block).
Qed.

Lemma cofix_heads_complete bound (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
  Γ Δ (wfExtended : wf_local Σ (Γ ,,, Δ)) mfix idx Y TX TY :
  typing Σ Γ (tCoFix mfix idx) TX -> typing Σ Γ Y TY -> C.whnf Σ Γ Y ->
  All (definition_certificate (Γ ,,, Δ) (fix_context (lift_mfix #|Δ| mfix)) bound) (lift_mfix #|Δ| mfix) ->
  exists answer,
    exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans (tCoFix mfix idx)) (trans Y)) (Some answer) /\
    (declarative_neutral_agree Σ (Γ ,,, Δ) (tCoFix (lift_mfix #|Δ| mfix) idx) (lift0 #|Δ| Y) -> answer = true).
Proof.
  intros typedX typedY normalY certs.
  refine (whnf_lift_cases wfΣ hInj hNorm Γ Y TY
    (fun y answer => exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans (tCoFix mfix idx)) y) (Some answer))
    (fun Y' => declarative_neutral_agree Σ (Γ ,,, Δ) (tCoFix (lift_mfix #|Δ| mfix) idx) (lift0 #|Δ| Y'))
    typedY normalY _ _ _).
  - intros s0 s0' N agree. destruct (declarative_neutral_cofix_left agree) as (mfix' & e & _). cbn in e. discriminate e.
  - intros T0 s1 f0 agree. destruct (declarative_neutral_cofix_left agree) as (mfix' & e & _). cbn in e. discriminate e.
  - intros Y' TY' typedY' normalY' nuY' rootY'.
    exact (cofix_heads_complete_plain bound ih Γ Δ wfExtended mfix idx Y' TX TY' typedX typedY' normalY' nuY' rootY' certs).
Qed.

Lemma cofix_shape_complete_plain bound (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
  Γ Δ mfix idx args Y extra TX TY :
  wf_local Σ (Γ ,,, Δ) ->
  typing Σ Γ (mkApps (tCoFix mfix idx) args) TX -> typing Σ Γ Y TY -> C.whnf Σ Γ Y -> PCUICErasureNormalDeterminism.not_up Y -> not_upA Y ->
  All (spine_certificate (Σ := Σ) (Γ ,,, Δ) bound) (map (map_annot_k (lift #|Δ|) 0) args) ->
  All (definition_certificate (Γ ,,, Δ) (fix_context (lift_mfix #|Δ| mfix)) bound) (lift_mfix #|Δ| mfix) ->
  neutral_progress (Σ := Σ) (declarations := declarations) Γ Δ extra (mkApps (tCoFix mfix idx) args) Y.
Proof.
  intros wfExtended typedX typedY normalY nuY rootY certs defCerts'.
  assert (eY0 : strip_up Y = Y) by (clear - nuY; destruct Y; first [contradiction|reflexivity]).
  pose proof (spY := whnf_spine_plain _ _ normalY nuY rootY).
  set (Z := tCoFix mfix idx) in *.
  set (X := mkApps Z args) in *.
  pose proof (splitY := spine_mkApps Y). pose proof (nonappW := spine_head Y).
  destruct (spine Y) as [W bargs] eqn:spineY. cbn in splitY, nonappW.
  assert (nonappZ : isApp Z = false) by reflexivity.
  pose proof (plainY := whnf_trans_plain _ _ _ typedY normalY).
  destruct (typing_spine_head _ _ _ _ typedX) as [TZ' typedZ].
  assert (typedY' : typing Σ Γ (mkApps W bargs) TY) by (rewrite splitY; exact typedY).
  destruct (typing_spine_head _ _ _ _ typedY') as [TW typedW].
  assert (normalW : C.whnf Σ Γ W) by (apply (whnf_spine_head wfΣ _ _ bargs); rewrite splitY; exact normalY).
  assert (agreeInv : declarative_neutral_agree Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| X) extra) (mkApps (lift0 #|Δ| Y) extra) ->
    (#|args| = #|bargs|) × declarative_neutral_agree Σ (Γ ,,, Δ) (lift0 #|Δ| Z) (lift0 #|Δ| W) ×
    All2 (fun a b => ∑ A, convSpec0 typing Σ (Γ ,,, Δ)  (lift0 #|Δ| a.(aa_arg)) (lift0 #|Δ| b.(aa_arg)) A) args bargs).
  { intro agree. rewrite <- splitY in agree. exact (agree_spine_lifted _ _ _ _ _ _ extra nonappZ nonappW agree). }
  assert (headW : declarative_neutral_agree Σ (Γ ,,, Δ) (lift0 #|Δ| Z) (lift0 #|Δ| W) -> ∑ mfix0, W = tCoFix mfix0 idx).
  { intro agree. destruct (declarative_neutral_cofix_left agree) as (mfix' & e & _).
    destruct (lift_cofix_inv _ _ _ _ e) as (mfix0 & -> & _). exists mfix0. reflexivity. }
  destruct (cofix_heads_complete bound ih Γ Δ wfExtended mfix idx W _ _ typedZ typedW normalW defCerts')
    as [b [execHead correctHead]].
  change (trans (tCoFix mfix idx)) with (trans Z) in execHead.
  change (tCoFix (lift_mfix #|Δ| mfix) idx) with (lift0 #|Δ| Z) in correctHead.
  assert (typedX' : typing Σ Γ (mkApps Z args) TX) by exact typedX.
  enough (stepped : exists answer,
    exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans X) (trans Y)) (Some answer) /\
    (declarative_neutral_agree Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| X) extra) (mkApps (lift0 #|Δ| Y) extra) -> answer = true)).
  { destruct stepped as [answer [e c]]. exact (neutral_progress_of_step _ _ _ _ _ _ e c). }
  destruct args as [|a args].
  { (* A bare fixpoint. *)
    destruct (cofix_heads_complete bound ih Γ Δ wfExtended mfix idx Y _ _ typedZ typedY normalY defCerts')
      as [b0 [exec0 correct0]].
    exists b0. split; [exact exec0|].
    intro agree. destruct (agree_bare _ _ extra Z Y nonappZ agree) as [_ agree']. exact (correct0 agree'). }
  assert (erasedX : trans X = T.tApp (trans Z) (map (fun a => trans a.(aa_arg)) (a :: args))).
  { unfold X. rewrite trans_mkApps. unfold Z. cbn [trans map]. apply template_mkApps_cofix_cons. }
  assert (globalZ : template_global_head (trans Z) = false) by reflexivity.
  assert (nuZ : PCUICErasureNormalDeterminism.not_up Z) by exact I.
  clearbody X. clearbody Z.
  unfold Untyped.neutral_step.
  destruct (template_partial_shortcut (trans X) (trans Y) && Untyped.untyped_stuck (trans X) && Untyped.untyped_stuck (trans Y)); cbv beta iota.
  { exists true. split; [constructor|reflexivity]. }
  rewrite erasedX.
  destruct (trans Y) eqn:eY; cbv beta iota.
  all: try (cbn in plainY; discriminate plainY).
  all: try (exists false; split; [unfold Untyped.pure; apply returns_ret|];
    intro agree; destruct (agreeInv agree) as [len _]; exfalso;
    destruct bargs as [|b' bs]; [cbn in len; discriminate len|];
    rewrite <- splitY, trans_mkApps in eY; cbn [map] in eY;
    destruct (template_mkApps_cons_app (trans W) (trans b'.(aa_arg)) (map (fun a => trans a.(aa_arg)) bs))
      as (f' & ys' & e'); rewrite e' in eY; discriminate eY).
  match type of eY with _ = T.tApp ?h ?l => rename h into g; rename l into ys end.
  destruct (template_global_head g) eqn:globalG.
  - rewrite (global_heads_right_global _ _ globalZ globalG).
    exists false. split.
    { destruct (Nat.eqb _ _); cbv beta iota; constructor. }
    intro agree. destruct (agreeInv agree) as [len [heads _]]. exfalso.
    destruct (headW heads) as (mfix0 & ->).
    destruct bargs as [|b' bs]; [cbn in len; discriminate len|].
    rewrite <- splitY, trans_mkApps in eY. cbn [map trans] in eY. rewrite template_mkApps_cofix_cons in eY.
    injection eY as eHead _. rewrite <- eHead in globalG. discriminate globalG.
  - destruct (ordinary_application_origin wfΣ hInj hNorm typedY spY eY globalG) as [nonemptyB [headEq argsEq]].
    rewrite eY0, spineY in nonemptyB, headEq, argsEq. cbn in nonemptyB, headEq, argsEq.
    subst g ys.
    rewrite (global_heads_none _ _ globalZ globalG).
    destruct (Nat.eqb_spec #|map (fun a => trans a.(aa_arg)) (a :: args)| #|map (fun a => trans a.(aa_arg)) bargs|)
      as [len|len]; cbv beta iota.
    + rewrite !length_map in len.
      destruct b.
      * pose proof (headsRelated := neutral_answer_sound Γ Z W
          (neutral_graph _ _ _ _ execHead) (not_up_unlifted _ nuZ)
          ltac:(destruct bargs as [|b0 bs0]; [cbn in len; lia|exact (spine_head_not_up wfΣ hInj hNorm _ _ _ _ _ typedY')])
          ltac:(revert nuZ nonappZ; generalize Z; intros z0 nu0 na0; unfold UntypedSpineNormal.plain; destruct z0; first [discriminate na0|exact nu0|exact I])
          ltac:(pose proof (pw := spine_head_plain _ spY eY0); rewrite spineY in pw; exact pw)).
        destruct (neutral_ordinary_head wfΣ hInj hNorm typedX' ltac:(discriminate)
          ltac:(destruct Z; first [exact nuZ|exact I]) globalZ headsRelated
          _ _ typedZ typedW) as [headsConv].
        destruct (spine_walk wfΣ hInj hHeads hNorm hComparison bound ih Γ Δ wfExtended (a :: args) bargs Z W _ _ typedX' typedY'
          certs len (_; headsConv))
          as [answer [walk correct]].
        exists answer. split.
        { unfold Untyped.and_then. exact (graph_bind _ _ _ _ (exec_neutral _ _ _ _ (neutral_graph _ _ _ _ execHead)) walk). }
        intro agree. destruct (agreeInv agree) as [_ [_ argsAgree]]. exact (correct argsAgree).
      * exists false. split.
        { unfold Untyped.and_then.
          exact (graph_bind _ _ _ _ (exec_neutral _ _ _ _ (neutral_graph _ _ _ _ execHead)) (returns_ret _)). }
        intro agree. destruct (agreeInv agree) as [_ [heads _]]. discriminate (correctHead heads).
    + exists false. split; [constructor|].
      intro agree. destruct (agreeInv agree) as [len' _]. rewrite !length_map in len. exact (False_ind _ (len len')).
Qed.

Lemma cofix_shape_complete bound (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
  Γ Δ mfix idx args Y extra TX TY :
  wf_local Σ (Γ ,,, Δ) ->
  typing Σ Γ (mkApps (tCoFix mfix idx) args) TX -> typing Σ Γ Y TY -> C.whnf Σ Γ Y ->
  All (spine_certificate (Σ := Σ) (Γ ,,, Δ) bound) (map (map_annot_k (lift #|Δ|) 0) args) ->
  All (definition_certificate (Γ ,,, Δ) (fix_context (lift_mfix #|Δ| mfix)) bound) (lift_mfix #|Δ| mfix) ->
  neutral_progress (Σ := Σ) (declarations := declarations) Γ Δ extra (mkApps (tCoFix mfix idx) args) Y.
Proof.
  intros wfExtended typedX typedY normalY certs defCerts.
  apply (spine_progress_lift_cases Γ Δ extra (tCoFix mfix idx) args Y TY eq_refl typedY normalY).
  intros Y' TY' typedY' normalY' nuY' rootY'.
  eapply cofix_shape_complete_plain; eassumption.
Qed.

End Fix.
