From MetaRocq.SafeChecker Require Import TemplateConversionTwoContexts.
(** * Completeness of the untyped checker on global heads

    The left operand is a saturated inductive type or constructor node.
    [Untyped.neutral_step] compares the two heads by name and universe
    instance and the arguments as values ([Untyped.all_conv]); the argument
    certificates come from the [nj_args] certificate of the node, and the
    completeness direction gets the pairwise conversions from the
    injectivity of inductive types ([type_ctor_inj_ind_left]) or from the equal
    argument forms of two convertible constructor nodes
    ([deep_args_sound_pairwise]). *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.UntypedSafeChecker Require Import UntypedSource.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible PCUICWfUniverses PCUICGuardSpecification
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICCtxInst
  PCUICContextSubst PCUICGlobalEnv PCUICSigmaCalculus PCUICRenameDef PCUICEquality PCUICIrrelevantFields
  PCUICAlphaCase.
From MetaRocq.PCUIC.Syntax Require Import PCUICOnFreeVars PCUICLiftSubst PCUICCases.
From MetaRocq.PCUIC Require Import PCUICAstUtils.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSyntax.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalRenaming
  PCUICNormalCertificateRename PCUICNormalSound PCUICNormalSoundVariance PCUICComputationalNormalSound PCUICNormalComparisonSteps
  PCUICNormalComparisonInduction PCUICNormalComplete PCUICNormalReductionComplete PCUICWeakeningConv PCUICRenameConv.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp PCUICContextConversionTyp PCUICSubstCongr PCUICWeakeningTyp
  PCUICRenameTyp PCUICWeakeningEnvTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionFoundations TemplateConversionSimulations TemplateConversionAgreements TemplateCaseContextTransport PCUICConversionCongruence.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.SafeChecker Require Import TemplateCheckCompleteness.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
  UntypedConversionSoundness UntypedConversionStepSoundness UntypedCaseSoundness UntypedCaseAssembly UntypedRecordSoundness
  UntypedLocalSoundness UntypedNeutralSoundness UntypedCompleteness UntypedCompletenessSteps
  UntypedHeadCompleteness UntypedRecordCompleteness UntypedNeutralCompleteness UntypedFixCompleteness
  UntypedCaseCompleteness UntypedMovableCompleteness UntypedMovableInductives UntypedMovableConstructors.

From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalValueInjectivity PCUICNormalStructuralComplete.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCoreSize.
From MetaRocq.SafeChecker Require TemplateConversionSplitMovable.

Set Default Goal Selector "!".

Module C := TypingCertificates.

Section Global.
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

(** ** Typing shapes of the saturated nodes *)

Lemma ind_sorted {Γ ind ui args T} : Σ ⨾ Γ ⊢ tInd ind ui args : T -> ∑ s, Σ ⨾ Γ ⊢ tInd ind ui args : tSort s.
Proof. intro h. depind h; try solve [eexists; econstructor; eassumption]; eauto. Qed.

Lemma construct_at_ind {Γ i k u args T} :
  Σ ⨾ Γ ⊢ tConstruct i k u args : T -> ∑ v params, Σ ⨾ Γ ⊢ tConstruct i k u args : tInd i v params.
Proof using Type. intro h. clear - h. depind h; try solve [do 2 eexists; eapply type_Construct; eassumption]; eauto. Qed.

Lemma ind_not_product Γ t i u args na sA sB A B :
  Σ ⨾ Γ ⊢ t : tInd i u args -> Σ ⨾ Γ ⊢ t : tProd na sA sB A B -> False.
Proof.
  intros hI hP.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hI) as [r hI'].
  exact (PCUICChainCollapse.chain_ind_prod_absurd wfΣ hNorm hInj hI'
    (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ hI hP)).
Qed.

(** ** Template shapes of the translated nodes *)

Lemma trans_ind_shape ind ui args : trans (tInd ind ui args) = T.mkApps (T.tInd ind ui) (map trans args).
Proof. reflexivity. Qed.

Lemma trans_construct_shape i k u args : trans (tConstruct i k u args) = T.mkApps (T.tConstruct i k u) (map trans args).
Proof. reflexivity. Qed.

Lemma template_mkApps_ind_inv ind ui args : forall f ys, T.mkApps (T.tInd ind ui) (map trans args) = T.tApp f ys ->
  (f = T.tInd ind ui) /\ (ys = map trans args) /\ (args <> []).
Proof. destruct args; cbn; intros f ys e; [discriminate e|injection e as <- <-; repeat split; discriminate]. Qed.

Lemma template_mkApps_construct_inv i k u args : forall f ys,
  T.mkApps (T.tConstruct i k u) (map trans args) = T.tApp f ys ->
  (f = T.tConstruct i k u) /\ (ys = map trans args) /\ (args <> []).
Proof. destruct args; cbn; intros f ys e; [discriminate e|injection e as <- <-; repeat split; discriminate]. Qed.

Lemma normal_form_eqb_construct_inv i k u a m :
  normal_form_eqb Σ (nfConstruct i k u a) m = true ->
  ∑ u' a', (m = nfConstruct i k u' a') × (normal_form_eqb Σ u u' = true) × (normal_form_eqb Σ a a' = true).
Proof.
  destruct m; cbn; try discriminate. intro e.
  repeat match type of e with (?x && ?y)%bool = true => apply andb_true_iff in e as [e ?]; try rename e into e' end.
  all: repeat match goal with h : (_ && _)%bool = true |- _ => apply andb_true_iff in h as [? ?] end.
  match goal with h : eqb i _ = true |- _ => apply ReflectEq.eqb_eq in h; subst end.
  match goal with h : eqb k _ = true |- _ => apply ReflectEq.eqb_eq in h; subst end.
  eexists _, _. split; [reflexivity|split; assumption].
Qed.

(** ** Inductive nodes *)

Lemma ind_exact_masked ind md id u u'
 (declared : declared_inductive Σ ind md id)
 (consistent : consistent_instance_ext Σ md.(ind_universes) u)
 (cmp : cmp_universe_instance (eq_universe Σ) u u') :
 template_masked_compare universes ind u u' = Some true.
Proof.
 destruct (ind_var ind md id) as [v|] eqn:variance.
 - apply (proj2 (TemplateConversionSplitMovable.TemplateConversionTwoContextsMovableEntries.template_masked_some
     wfΣ ind md id v u u' declared variance)).
   apply masked_instance_cmp_eqb. apply PCUICChainCollapse.cmp_variance_of_eq; [|exact cmp].
   exact (@PCUICIndMovable.declared_variance_length pc pst cf gc gcc Σ wfΣ
     ind u v md id declared (PCUICChainCollapse.ind_var_movable _ _ _ _ variance).2 consistent).
 - apply (proj2 (TemplateConversionSplitMovable.TemplateConversionTwoContextsMovableEntries.template_masked_none
     wfΣ ind md id u u' declared variance)). exact cmp.
Qed.

Lemma ind_movable_accepted bound
 (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
 Γ ind u u' args args' md id v s s'
 (declared : declared_inductive Σ ind md id) (variance : ind_var ind md id = Some v)
 (typedL : Σ ⨾ Γ ⊢ tInd ind u args : tSort s)
 (typedR : Σ ⨾ Γ ⊢ tInd ind u' args' : tSort s')
 (bounds : All (fun x => ∑ A nA so m, C.deep_normal Σ Γ x m A nA so × nf_core_size m < bound) args)
 (related : PCUICConversionChain.Chain Σ Γ (tInd ind u args) (tInd ind u' args')) :
 exec (Untyped.neutral_step declarations universes (trans_local Γ)
   (trans (tInd ind u args)) (trans (tInd ind u' args'))) (Some true).
Proof.
 destruct (comparison_ind_args_normalization wfΣ hNorm declared typedL) as [nL deepL].
 destruct (comparison_ind_args_normalization wfΣ hNorm declared typedR) as [nR deepR].
 destruct (movable_ind_arguments_complete wfΣ hInj hHeads hNorm hComparison bound ih
   Γ ind u u' args args' md id v s s' nL nR declared variance typedL typedR deepL deepR bounds)
   as [answer [run complete]].
 specialize (complete (sq related)). subst answer.
 destruct (PCUICSafeConversionElChains.ind_nodes_goal wfΣ hNorm hInj declared variance typedL typedR related)
   as [cmp goal].
 destruct (PCUICSafeConversionElChains.args_goal_lengths goal) as [lenL lenR].
 assert (masked : template_masked_compare universes ind u u' = Some true).
 { apply (proj2 (TemplateConversionSplitMovable.TemplateConversionTwoContextsMovableEntries.template_masked_some
     wfΣ ind md id v u u' declared variance)). exact (masked_instance_cmp_eqb _ _ _ cmp). }
 unfold Untyped.neutral_step.
 destruct (template_partial_shortcut _ _ && Untyped.untyped_stuck _ && Untyped.untyped_stuck _);
   [apply returns_ret|].
 rewrite !trans_ind_shape. destruct args as [|a args], args' as [|b args'];
   try (cbn in lenL, lenR; lia).
 - cbn [map T.mkApps]. rewrite ReflectEq.eqb_refl, masked. apply returns_ret.
 - cbn [map T.mkApps Untyped.global_heads].
   rewrite ReflectEq.eqb_refl, masked.
   assert (len : #|trans a :: map trans args| = #|trans b :: map trans args'|)
     by (cbn; rewrite !length_map; cbn in lenL, lenR; lia).
   rewrite (proj2 (Nat.eqb_eq _ _) len). exact run.
Qed.

Lemma ind_complete bound (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
  Γ ind ui args Y TX TY mdecl idecl :
  declared_inductive Σ ind mdecl idecl ->
  Σ ⨾ Γ ⊢ tInd ind ui args : TX -> Σ ⨾ Γ ⊢ Y : TY -> C.whnf Σ Γ Y ->
  All (fun x => ∑ A nA s m, C.deep_normal Σ Γ x m A nA s × nf_core_size m < bound) args ->
  exists answer,
    exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans (tInd ind ui args)) (trans Y)) (Some answer) /\
    ((∑ ui' args', (Y = tInd ind ui' args') × cmp_universe_instance (compare_universe Σ Conv) ui ui' ×
       conv_ctx_inst (fun Δ t v A => Σ ⨾ Δ ⊢ t ≡ v : A) Γ args args'
         (List.rev (ind_telescope mdecl idecl ui))) -> answer = true).
Proof.
  intros declared typedX typedY normalY certs.
  refine (whnf_lift_cases wfΣ hInj hNorm Γ Y TY
    (fun y answer => exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans (tInd ind ui args)) y) (Some answer))
    (fun Y' => ∑ ui' args', (Y' = tInd ind ui' args') × cmp_universe_instance (eq_universe Σ) ui ui' ×
       conv_ctx_inst (fun Δ t v A => convSpec0 typing Σ Δ t v A) Γ args args'
         (List.rev (ind_telescope mdecl idecl ui)))
    typedY normalY _ _ _).
  1,2: intros ? ? ? (ui' & args' & e & _); discriminate e.
  clear Y TY typedY normalY. intros Y TY typedY normalY nuY rootY.
  pose proof (plainY := whnf_trans_plain _ _ _ typedY normalY).
  destruct (inversion_tInd typedX) as [mdecl' [idecl' [wfΓ [declared' [consistent walkL]]]]].
  destruct (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) declared')
    (declared_inductive_to_gen (wfΣ := wfΣ) declared)) as [<- <-].
  (* The completeness premise forces the shape of the translated right operand. *)
  assert (shapeY : (∑ ui' args', (Y = tInd ind ui' args') × cmp_universe_instance (compare_universe Σ Conv) ui ui' ×
      conv_ctx_inst (fun Δ t v A => convSpec0 typing Σ Δ  t v A) Γ args args' (List.rev (ind_telescope mdecl idecl ui))) ->
    ∑ ui' args', (Y = tInd ind ui' args') × (trans Y = T.mkApps (T.tInd ind ui') (map trans args')) × (#|args| = #|args'|) ×
      cmp_universe_instance (compare_universe Σ Conv) ui ui' ×
      All2 (fun x y => ∑ A, convSpec0 typing Σ (Γ ,,, [])  (lift0 #|@nil context_decl| x) (lift0 #|@nil context_decl| y) A)
        args args').
  { intros (ui' & args' & -> & inst & walk). exists ui', args'. split; [reflexivity|]. split; [reflexivity|].
    pose proof (pairs := conv_ctx_inst_pairs _ _ _ _ _ walk).
    split; [exact (All2_length pairs)|split; [exact inst|]].
    eapply All2_impl; [exact pairs|]. intros x y [A c]. exists A. cbn [List.length]. rewrite !lift0_id. exact c. }
  unfold Untyped.neutral_step. destruct (template_partial_shortcut _ _ && Untyped.untyped_stuck _ && Untyped.untyped_stuck _); cbv beta iota.
  { exists true. split; [apply returns_ret|reflexivity]. }
  rewrite trans_ind_shape.
  destruct args as [|a args]; cbn [map T.mkApps].
  - (* A bare inductive. *)
    destruct (trans Y) eqn:eY; cbv beta iota.
    all: try (cbn in plainY; discriminate plainY).
    all: try (exists false; split; [unfold Untyped.pure; apply returns_ret|];
      intro premise; destruct (shapeY premise) as (ui' & args' & _ & e & len & _); exfalso;
      destruct args'; [cbn in e; congruence|cbn in len; discriminate len]).
    match type of eY with _ = T.tInd ?a ?b => rename a into ind'; rename b into ui' end.
    destruct (eqb_spec ind ind') as [<-|neq]; cbv beta iota.
    + destruct (template_masked_compare universes ind ui ui') as [[|]|] eqn:inst.
      * exists true. split; [unfold Untyped.pure; apply returns_ret|reflexivity].
      * exists false. split; [unfold Untyped.pure; apply returns_ret|].
        intro premise. destruct (shapeY premise) as (ui2 & args' & _ & e & len & cmp & _). exfalso.
        destruct args'; [|cbn in len; discriminate len]. cbn in e.
        assert (e' : ui' = ui2) by congruence. subst ui2.
        rewrite (ind_exact_masked ind mdecl idecl ui ui' declared consistent cmp) in inst. discriminate inst.
      * destruct (TemplateConversionGlobalPositive.template_masked_compare_some (Σ := Σ) ind ui ui') as [ans h]; rewrite h in inst; discriminate inst.
    + exists false. split; [unfold Untyped.pure; apply returns_ret|].
      intro premise. destruct (shapeY premise) as (ui2 & args' & _ & e & len & _). exfalso.
      destruct args'; [|cbn in len; discriminate len]. cbn in e. apply neq. congruence.
  - (* An applied inductive. *)
    destruct (trans Y) eqn:eY; cbv beta iota.
    all: try (cbn in plainY; discriminate plainY).
    all: try (exists false; split; [unfold Untyped.pure; apply returns_ret|];
      intro premise; destruct (shapeY premise) as (ui' & args' & _ & e & len & _); exfalso;
      destruct args'; [cbn in len; discriminate len|cbn in e; congruence]).
    match type of eY with _ = T.tApp ?h ?l => rename h into g; rename l into ys end.
    assert (shapeG : (∑ ui' args', (Y = tInd ind ui' args') × cmp_universe_instance (compare_universe Σ Conv) ui ui' ×
        conv_ctx_inst (fun Δ t v A => convSpec0 typing Σ Δ  t v A) Γ (a :: args) args' (List.rev (ind_telescope mdecl idecl ui))) ->
      ∑ ui' args', (Y = tInd ind ui' args') × (g = T.tInd ind ui') × (ys = map trans args') × (#|a :: args| = #|args'|) ×
        cmp_universe_instance (compare_universe Σ Conv) ui ui' ×
        All2 (fun x y => ∑ A, convSpec0 typing Σ (Γ ,,, [])  (lift0 #|@nil context_decl| x) (lift0 #|@nil context_decl| y) A)
          (a :: args) args').
    { intro premise. destruct (shapeY premise) as (ui' & args' & eYind & e & len & cmp & pairs).
      assert (eY' : T.mkApps (T.tInd ind ui') (map trans args') = T.tApp g ys) by congruence.
      destruct (template_mkApps_ind_inv _ _ _ _ _ eY') as [-> [-> _]].
      exists ui', args'. repeat split; assumption. }
    destruct (Nat.eqb_spec #|trans a :: map trans args| #|ys|) as [len|len]; cbv beta iota.
    2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
        intro premise. destruct (shapeG premise) as (ui' & args' & _ & _ & -> & len' & _).
        cbn in len, len'. rewrite !length_map in len. exact (False_ind _ (len len')). }
    destruct g; cbn [Untyped.global_heads]; cbv beta iota.
    all: try (exists false; split; [unfold Untyped.pure; apply returns_ret|];
      intro premise; destruct (shapeG premise) as (ui' & args' & _ & e & _); discriminate e).
    match goal with |- context [eqb ind ?b] => rename b into ind' end.
    match goal with |- context [template_masked_compare _ ind ui ?b] => rename b into ui' end.
    destruct (eqb_spec ind ind') as [<-|neq]; cbv beta iota.
    2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
        intro premise. destruct (shapeG premise) as (ui2 & args' & _ & e & _). injection e as e _. exact (False_ind _ (neq (eq_sym e))). }
    destruct (template_masked_compare universes ind ui ui') as [[|]|] eqn:inst; cbv beta iota.
    3:{ destruct (TemplateConversionGlobalPositive.template_masked_compare_some (Σ := Σ) ind ui ui') as [ans h]; rewrite h in inst; discriminate inst. }
    2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
        intro premise. destruct (shapeG premise) as (ui2 & args' & _ & e & _ & _ & cmp & _). injection e as <-.
        rewrite (ind_exact_masked ind mdecl idecl ui ui' declared consistent cmp) in inst. discriminate inst. }
    (* The mask selects either the ordinary telescope or the movable walk. *)
    destruct (template_trans_inductive_inv wfΣ hInj hNorm typedY ltac:(rewrite eY; reflexivity)) as [args' [eSY eargs]].
    rewrite (surface_core_strip_up _ (whnf_spine_plain _ _ normalY nuY rootY)) in eSY.
    destruct (PCUICNormalCoreSize.strip_up_typed (Σ := Σ) typedY) as [TY0 typedY0].
    rewrite eSY in typedY0.
    destruct (inversion_tInd typedY0) as [mdecl2 [idecl2 [_ [declared2 [consistent' walkR]]]]].
    destruct (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) declared2)
      (declared_inductive_to_gen (wfΣ := wfΣ) declared)) as [<- <-].
    destruct (ind_var ind mdecl idecl) as [v|] eqn:variance.
    { destruct (ind_sorted typedX) as [sL sortedL].
      destruct (ind_sorted typedY0) as [sR sortedR].
      destruct (comparison_ind_args_normalization wfΣ hNorm declared sortedL) as [nL deepL].
      destruct (comparison_ind_args_normalization wfΣ hNorm declared sortedR) as [nR deepR].
      destruct (movable_ind_arguments_complete wfΣ hInj hHeads hNorm hComparison bound ih
        Γ ind ui ui' (a :: args) args' mdecl idecl v sL sR nL nR
        declared variance sortedL sortedR deepL deepR certs) as [answer [run complete]].
      exists answer. rewrite <- eargs. split; [exact run|].
      intro premise. destruct premise as (ui2 & args2 & e & cmp & walk).
      subst Y. cbn [strip_up] in eSY. injection eSY as insteq argseq.
      subst ui2 args2. apply complete. constructor.
      eapply PCUICConversionChain.chain_cons; [|apply PCUICConversionChain.chain_nil].
      exists (idecl.(ind_sort)@[ui]). eapply conv_Ind; eassumption. }
    apply (proj1 (TemplateConversionSplitMovable.TemplateConversionTwoContextsMovableEntries.template_masked_none
      wfΣ ind mdecl idecl ui ui' declared variance)) in inst.
    pose proof (look := declared_minductive_to_gen (wfΣ := wfΣ) (proj1 declared)).
    pose proof (walkR' := ctx_inst_instances (wfΣ := wfΣ) look consistent' consistent
      (cmp_instance_sym _ _ inst) wfΓ (conv_boundary_ind_telescope_decl (wfΣ := wfΣ) declared) walkR).
    destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared consistent) as [hw _].
    assert (hw' : wf_local Σ (Γ ,,, [] ,,, List.rev (List.rev (ind_telescope mdecl idecl ui))))
      by (rewrite List.rev_involutive; exact hw).
    destruct (telescope_walk wfΣ hInj hHeads hNorm hComparison bound ih Γ [] wfΓ (List.rev (ind_telescope mdecl idecl ui))
      [] [] [] (a :: args) args' hw' (conv_subslet2_nil Γ)
      ltac:(rewrite subst_telescope_empty; exact walkL) ltac:(rewrite subst_telescope_empty; exact walkR') certs)
      as [answer [walk correct]].
    exists answer. rewrite <- eargs. split; [exact walk|].
    intro premise. destruct (shapeG premise) as (ui2 & args2 & e & _ & _ & _ & _ & pairs).
    subst Y. cbn [strip_up] in eSY. injection eSY as _ eA. rewrite eA in pairs. exact (correct pairs).
Qed.

(** ** Constructor nodes *)

(** The runtime constructor comparison uses full argument agreement for an
    ordinary block, and field agreement for a movable block. Common result
    typing supplies the movable parameter agreement. *)
Definition construct_positive Γ i k ui args Y
  (md : mutual_inductive_body) (id : one_inductive_body) :=
  ∑ ui' args', (Y = tConstruct i k ui' args') ×
    (template_masked_compare universes i ui ui' = Some true) ×
    match ind_var i md id with
    | None => All2 (fun x y => ∑ A, convSpec0 typing Σ Γ x y A) args args'
    | Some _ => All2 (fun x y => ∑ A, convSpec0 typing Σ Γ x y A)
        (skipn md.(ind_npars) args) (skipn md.(ind_npars) args')
    end.

Lemma construct_complete bound (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
  Γ i k ui args Y mdecl idecl cdecl A s :
  declared_constructor Σ (i,k) mdecl idecl cdecl ->
  Σ ⨾ Γ ⊢ tConstruct i k ui args : A -> Σ ⨾ Γ ⊢ Y : A ->
  Σ ⨾ Γ ⊢ A : tSort s -> Sort.is_sprop s = false -> C.whnf Σ Γ Y ->
  All (fun x => ∑ A nA s m, C.deep_normal Σ Γ x m A nA s × nf_core_size m < bound) args ->
  exists answer,
    exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans (tConstruct i k ui args)) (trans Y)) (Some answer) /\
    (construct_positive Γ i k ui args Y mdecl idecl -> answer = true).
Proof.
  intros declared typedX typedY sortedA nonproof normalY certs.
  pose proof (plainY := whnf_trans_plain _ _ _ typedY normalY).
  destruct (inversion_tConstruct (wfΣ := wfΣ) typedX) as [mdecl0 [idecl0 [cdecl0 [wfΓ [declared0 [consistent walkL]]]]]].
  destruct (declared_constructor_inj (declared_constructor_to_gen (wfΣ := wfΣ) declared0)
    (declared_constructor_to_gen (wfΣ := wfΣ) declared)) as [sameMD [sameID sameCD]].
  subst mdecl0 idecl0 cdecl0.
  assert (lengthCtor : forall w xs, typing Σ Γ (tConstruct i k w xs) A -> #|args| = #|xs|).
  { intros w xs typed.
    destruct (inversion_tConstruct (wfΣ := wfΣ) typed) as [md [id [cd [_ [hd [_ walk]]]]]].
    destruct (declared_constructor_inj (declared_constructor_to_gen (wfΣ := wfΣ) hd)
      (declared_constructor_to_gen (wfΣ := wfΣ) declared)) as [sameMD [sameID sameCD]].
    subst md id cd.
    pose proof (leftLength := ctx_inst_length walkL).
    pose proof (rightLength := ctx_inst_length walk).
    unfold cstr_telescope, app_context in leftLength, rightLength.
    rewrite !context_assumptions_rev, !context_assumptions_app,
      !context_assumptions_subst_instance in leftLength, rightLength.
    congruence. }
  assert (shapeY : construct_positive Γ i k ui args Y mdecl idecl ->
    ∑ ui' args', (Y = tConstruct i k ui' args') ×
      (trans Y = T.mkApps (T.tConstruct i k ui') (map trans args')) ×
      (#|args| = #|args'|) × (template_masked_compare universes i ui ui' = Some true) ×
      match ind_var i mdecl idecl with
      | None => All2 (fun x y => ∑ A, convSpec0 typing Σ Γ x y A) args args'
      | Some _ => All2 (fun x y => ∑ A, convSpec0 typing Σ Γ x y A)
          (skipn mdecl.(ind_npars) args) (skipn mdecl.(ind_npars) args')
      end).
  { intros (ui' & args' & -> & inst & pairs). exists ui', args'.
    split; [reflexivity|]. split; [reflexivity|]. split; [exact (lengthCtor _ _ typedY)|].
    split; assumption. }
  unfold Untyped.neutral_step.
  destruct (template_partial_shortcut _ _ && Untyped.untyped_stuck _ && Untyped.untyped_stuck _); cbv beta iota.
  { exists true. split; [apply returns_ret|reflexivity]. }
  rewrite trans_construct_shape.
  destruct args as [|a args]; cbn [map T.mkApps].
  - destruct (trans Y) eqn:eY; cbv beta iota.
    all: try (cbn in plainY; discriminate plainY).
    all: try (exists false; split; [unfold Untyped.pure; apply returns_ret|];
      intro premise; destruct (shapeY premise) as (ui' & args' & _ & e & len & _); exfalso;
      destruct args'; [cbn in e; congruence|cbn in len; discriminate len]).
    match type of eY with _ = T.tConstruct ?a ?b ?c => rename a into ind'; rename b into k'; rename c into ui' end.
    destruct (eqb_spec i ind') as [<-|neq]; cbv beta iota.
    2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
        intro premise. destruct (shapeY premise) as (ui2 & args' & _ & e & len & _). exfalso.
        destruct args'; [|cbn in len; discriminate len]. cbn in e. apply neq. congruence. }
    destruct (Nat.eqb_spec k k') as [<-|neq]; cbv beta iota.
    2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
        intro premise. destruct (shapeY premise) as (ui2 & args' & _ & e & len & _). exfalso.
        destruct args'; [|cbn in len; discriminate len]. cbn in e. apply neq. congruence. }
    destruct (template_masked_compare universes i ui ui') as [[|]|] eqn:inst.
    + exists true. split; [unfold Untyped.pure; apply returns_ret|reflexivity].
    + exists false. split; [unfold Untyped.pure; apply returns_ret|].
      intro premise. destruct (shapeY premise) as (ui2 & args' & _ & e & len & cmp & _).
      destruct args'; [|cbn in len; discriminate len]. cbn in e.
      assert (e' : ui' = ui2) by congruence. subst ui2. congruence.
    + destruct (TemplateConversionGlobalPositive.template_masked_compare_some (Σ := Σ) i ui ui') as [b accepted].
      rewrite accepted in inst. discriminate inst.
  - destruct (trans Y) eqn:eY; cbv beta iota.
    all: try (cbn in plainY; discriminate plainY).
    all: try (exists false; split; [unfold Untyped.pure; apply returns_ret|];
      intro premise; destruct (shapeY premise) as (ui' & args' & _ & e & len & _); exfalso;
      destruct args'; [cbn in len; discriminate len|cbn in e; congruence]).
    match type of eY with _ = T.tApp ?h ?l => rename h into g; rename l into ys end.
    assert (shapeG : construct_positive Γ i k ui (a :: args) Y mdecl idecl ->
      ∑ ui' args', (Y = tConstruct i k ui' args') × (g = T.tConstruct i k ui') × (ys = map trans args') ×
        (#|a :: args| = #|args'|) × (template_masked_compare universes i ui ui' = Some true) ×
        match ind_var i mdecl idecl with
        | None => All2 (fun x y => ∑ A, convSpec0 typing Σ Γ x y A) (a :: args) args'
        | Some _ => All2 (fun x y => ∑ A, convSpec0 typing Σ Γ x y A)
            (skipn mdecl.(ind_npars) (a :: args)) (skipn mdecl.(ind_npars) args')
        end).
    { intro premise. destruct (shapeY premise) as (ui' & args' & eYc & e & len & cmp & pairs).
      assert (eY' : T.mkApps (T.tConstruct i k ui') (map trans args') = T.tApp g ys) by congruence.
      destruct (template_mkApps_construct_inv _ _ _ _ _ _ eY') as [-> [-> _]].
      exists ui', args'. repeat split; assumption. }
    destruct (Nat.eqb_spec #|trans a :: map trans args| #|ys|) as [len|len]; cbv beta iota.
    2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
        intro premise. destruct (shapeG premise) as (ui' & args' & _ & _ & -> & len' & _).
        cbn in len, len'. rewrite !length_map in len. exact (False_ind _ (len len')). }
    destruct g; cbn [Untyped.global_heads]; cbv beta iota.
    all: try (exists false; split; [unfold Untyped.pure; apply returns_ret|];
      intro premise; destruct (shapeG premise) as (ui' & args' & _ & e & _); discriminate e).
    match goal with |- context [eqb i ?b] => rename b into ind' end.
    match goal with |- context [Nat.eqb k ?b] => rename b into k' end.
    match goal with |- context [template_masked_compare _ _ ui ?b] => rename b into ui' end.
    destruct (eqb_spec i ind') as [<-|neq]; cbv beta iota.
    2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
        intro premise. destruct (shapeG premise) as (ui2 & args' & _ & e & _). exfalso. apply neq. congruence. }
    destruct (Nat.eqb_spec k k') as [<-|neq]; cbv beta iota.
    2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
        intro premise. destruct (shapeG premise) as (ui2 & args' & _ & e & _). exfalso. apply neq. congruence. }
    destruct (template_masked_compare universes i ui ui') as [[|]|] eqn:inst; cbv beta iota.
    3:{ destruct (TemplateConversionGlobalPositive.template_masked_compare_some (Σ := Σ) i ui ui') as [b accepted].
        rewrite accepted in inst. discriminate inst. }
    2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
        intro premise. destruct (shapeG premise) as (ui2 & args' & _ & e & _ & _ & cmp & _).
        assert (e' : ui' = ui2) by congruence. subst ui2. congruence. }
    destruct (template_trans_constructor_inv wfΣ hInj hNorm typedY ltac:(rewrite eY; reflexivity)) as [args' [-> eargs]].
    destruct (inversion_tConstruct (wfΣ := wfΣ) typedY) as [mdecl2 [idecl2 [cdecl2 [_ [declared2 [consistent' walkR]]]]]].
    destruct (declared_constructor_inj (declared_constructor_to_gen (wfΣ := wfΣ) declared2)
      (declared_constructor_to_gen (wfΣ := wfΣ) declared)) as [sameMD [sameID sameCD]].
    subst mdecl2 idecl2 cdecl2.
    destruct (ind_var i mdecl idecl) as [v|] eqn:variance.
    { pose proof (nonrecord := ind_movable_no_eta _ _ _ (PCUICChainCollapse.ind_var_movable _ _ _ _ variance).1).
      destruct (movable_construct_args_normalization wfΣ hInj hHeads hNorm hComparison
        (declarations := declarations) Γ i k ui (a :: args)
        mdecl idecl cdecl A s declared nonrecord typedX sortedA nonproof) as [[nL deepL]].
      destruct (movable_construct_args_normalization wfΣ hInj hHeads hNorm hComparison
        (declarations := declarations) Γ i k ui' args'
        mdecl idecl cdecl A s declared nonrecord typedY sortedA nonproof) as [[nR deepR]].
      destruct (movable_construct_arguments_complete wfΣ hInj hHeads hNorm hComparison bound ih
        Γ i k ui ui' (a :: args) args' mdecl idecl cdecl v A nL nR
        declared variance consistent consistent' typedX typedY deepL deepR certs)
        as [answer [run complete]].
      exists answer. rewrite <- eargs. split; [exact run|].
      intro premise. destruct (shapeG premise) as (ui2 & args2 & e & _ & _ & _ & _ & pairs).
      injection e as <- <-. exact (complete pairs). }
    apply (proj1 (TemplateConversionSplitMovable.TemplateConversionTwoContextsMovableEntries.template_masked_none
      wfΣ i mdecl idecl ui ui' (proj1 declared) variance)) in inst.
    pose proof (look := declared_minductive_to_gen (wfΣ := wfΣ) (proj1 (proj1 declared))).
    unfold cstr_telescope in walkR. rewrite <- subst_instance_app_ctx in walkR.
    pose proof (walkR' := ctx_inst_instances (wfΣ := wfΣ) look consistent' consistent
      (cmp_instance_sym _ _ inst) wfΓ (conv_boundary_cstr_telescope_decl (wfΣ := wfΣ) declared) walkR).
    rewrite subst_instance_app_ctx in walkR'.
    pose proof (hw := conv_boundary_cstr_telescope (wfΣ := wfΣ) wfΓ declared consistent).
    assert (hw' : wf_local Σ (Γ ,,, [] ,,, List.rev (List.rev (cstr_telescope i mdecl cdecl ui))))
      by (rewrite List.rev_involutive; exact hw).
    destruct (telescope_walk wfΣ hInj hHeads hNorm hComparison bound ih Γ [] wfΓ (List.rev (cstr_telescope i mdecl cdecl ui))
      [] [] [] (a :: args) args' hw' (conv_subslet2_nil Γ)
      ltac:(rewrite subst_telescope_empty; exact walkL) ltac:(rewrite subst_telescope_empty; exact walkR') certs)
      as [answer [walk correct]].
    exists answer. rewrite <- eargs. split; [exact walk|].
    intro premise. destruct (shapeG premise) as (ui2 & args2 & e & _ & _ & _ & _ & pairs).
    injection e as <- <-. apply correct.
    eapply All2_impl; [exact pairs|]. intros x y [T converted].
    exists T. cbn [List.length]. rewrite !lift0_id. exact converted.
Qed.
(** A cofixpoint spine is never a syntactic inductive or constructor node. *)
Ltac refute_cofix_spine :=
  exfalso;
  match goal with
  | h : _ = mkApps (tCoFix _ _) ?xs |- _ =>
      destruct xs as [|? ?] using rev_ind; [discriminate h|rewrite mkApps_snoc in h; unfold mkApp in h; discriminate h]
  | h : mkApps (tCoFix _ _) ?xs = _ |- _ =>
      destruct xs as [|? ?] using rev_ind; [discriminate h|rewrite mkApps_snoc in h; unfold mkApp in h; discriminate h]
  end.

(** ** The top obligations: the left operand is a saturated global node *)

(** The weak-head node of the left operand at the weak-head type [H], with
    the size of the parent's form and a relevant sort. *)
Lemma top_node (i : head_input (Σ := Σ) (declarations := declarations)) H :
  Σ ⨾ i.(hi_Γ) ⊢ i.(hi_A) ≡ H : tSort i.(hi_s) ->
  Σ ⨾ i.(hi_Γ) ⊢ H : tSort i.(hi_s) -> C.whnf Σ i.(hi_Γ) H ->
  ∑ n nH s, C.deep_normal_whnf Σ i.(hi_Γ) i.(hi_t) n H nH s × (nf_core_size n = nf_core_size i.(hi_n)) × (Sort.is_sprop s = false).
Proof.
  intros convH sortedH normalH.
  pose proof (left := i.(hi_left)). pose proof (stop := i.(hi_whnf)).
  pose proof (sprop := i.(hi_sprop)). pose proof (red := i.(hi_red)). pose proof (cert0 := i.(hi_cert0)).
  pose proof (leftH := type_Conv _ _ _ _ _ _ left sortedH convH).
  destruct (@C.deep_type_normalization_in cf gc Σ hNorm _ _ _ _ leftH sortedH) as [nH [m certF]].
  pose proof (happ := joint_steps_certified_neutral_app wfΣ hNorm hInj hComparison).
  pose proof (sizes := normal_form_eqb_size _ _ _
    (comparison_complete_observe wfΣ hNorm hInj happ convH red cert0 certF)).
  unfold C.deep_normal in certF. depelim certF.
  all: try (exfalso; match goal with h : C.certified_derivation _ (C.nj_type _ _ _ _) |- _ =>
    rewrite (sort_sprop_agree wfΣ hInj hNorm _ _ _ _ sortedH (C.deep_type_has_type Σ _ _ _ _ h)) in sprop;
    discriminate sprop end).
  all: try discriminate sprop.
  match goal with h : C.certified_derivation _ (C.nj_red_type _ _ _ _) |- _ => depelim h end.
  match goal with h : C.certified_derivation _ (C.nj_red _ _ _) |- _ =>
    pose proof (eH := whnf_whred_identity wfΣ hNorm hInj normalH h) end.
  subst.
  match goal with h : C.certified_derivation _ (C.nj_red_term _ _ _ _ _) |- _ => depelim h end.
  match goal with h : C.certified_derivation _ (C.nj_red _ (hi_t i) _) |- _ =>
    pose proof (eT := whnf_whred_identity wfΣ hNorm hInj stop h) end.
  subst.
  match goal with h : C.certified_derivation _ (C.nj_normal_whnf _ _ _ _ _ _), r : Sort.is_sprop _ = false |- _ =>
    exact (_; _; _; (h, (eq_sym sizes, r))) end.
Qed.

Lemma head_answer_of_step (i : head_input (Σ := Σ) (declarations := declarations)) answer :
  exec (Untyped.neutral_step declarations universes (trans_local i.(hi_Γ)) (trans i.(hi_t)) (trans i.(hi_u))) (Some answer) ->
  (∥ Σ ⨾ i.(hi_Γ) ⊢ i.(hi_t) ≡ i.(hi_u) : i.(hi_A) ∥ -> answer = true) ->
  head_answer i (Untyped.neutral (trans_local i.(hi_Γ)) (trans i.(hi_t)) (trans i.(hi_u))).
Proof.
  intros e c. exists answer. split; [exact (exec_neutral _ _ _ _ (neutral_graph _ _ _ _ e))|exact c].
Qed.

Lemma ind_head_bounds (i : head_input (Σ := Σ) (declarations := declarations)) ind ui args
 (et : i.(hi_t) = tInd ind ui args) :
 All (fun x => ∑ A nA s0 m, C.deep_normal Σ i.(hi_Γ) x m A nA s0 ×
   nf_core_size m < nf_core_size i.(hi_n)) args.
Proof.
 pose proof (left := i.(hi_left)). pose proof (node := i.(hi_certT)).
 rewrite et in left, node. destruct (ind_sorted left) as [r sortedT].
  unfold C.deep_normal_whnf in node. depelim node.
  all: try refute_prim_type_node.
  all: try (exfalso; match goal with h : C.certified_derivation _ (C.nj_neutral _ _ _ _ _) |- _ =>
    pose proof (q := whne_shape _ _ (normal_derivation_neutral_whne wfΣ h)); discriminate q end).
  all: try (exfalso; match goal with h : typing _ _ (tInd _ _ _) (tProd _ _ _ _ _) |- _ =>
    exact (sorted_not_at_product wfΣ hInj hNorm _ _ _ _ _ _ _ _ _ sortedT h ltac:(eassumption)) end).
  all: try (exfalso; match goal with h : typing _ _ (tInd _ _ _) (tInd _ _ _) |- _ =>
    exact (sorted_not_at_ind wfΣ hInj hNorm _ _ _ _ _ _ sortedT h) end).
  all: try refute_cofix_spine.
  (* A lifted type: the node below the lift. *)
  all: try (match goal with hw : C.certified_derivation _ (C.nj_whnf _ (tUp _ _ _)),
    inner : C.certified_derivation _ (C.nj_normal_whnf _ _ _ _ _ _) |- _ =>
    pose proof (shapeA := whnf_up_inner _ _ _ _ hw); clear hw; depelim inner end).
  all: try refute_prim_type_node.
  all: try (exfalso; match goal with h : C.certified_derivation _ (C.nj_neutral _ _ _ _ _) |- _ =>
    pose proof (q := whne_shape _ _ (normal_derivation_neutral_whne wfΣ h)); discriminate q end).
  all: try (exfalso; match goal with h : typing _ _ (tInd _ _ _) (tProd _ _ _ _ _) |- _ =>
    exact (sorted_not_at_product wfΣ hInj hNorm _ _ _ _ _ _ _ _ _ sortedT h ltac:(eassumption)) end).
  all: try (exfalso; match goal with h : typing _ _ (tInd _ _ _) (tInd _ _ _) |- _ =>
    exact (sorted_not_at_ind wfΣ hInj hNorm _ _ _ _ _ _ sortedT h) end).
  all: try refute_cofix_spine.
  all: try (exfalso; destruct shapeA as [[wne|(? & ? & ? & eA)]|(? & eA)]; try discriminate eA;
    exact (whne_not_up _ wne _ _ _ _ eq_refl)).
  (* The plain node and the node below a lift close alike. *)
  all: (
  match goal with h : C.certified_derivation _ (C.nj_args _ _ _ _) |- _ =>
    pose proof (certs := args_certificates _ h _ _ _ _ eq_refl) end;
  match goal with h : declared_inductive _ _ _ _ |- _ => rename h into declared end;
  eapply All_impl; [exact certs|]; intros x (A0 & nA0 & s1 & m & cx & lt);
  exists A0, nA0, s1, m; split; [exact cx|];
  match goal with e : hi_n ?input = _ |- _ => rewrite e end;
  cbn [nf_core_size PCUICNormalForms.nf_up];
  try match goal with |- context [el_args ?u ?tel ?n] =>
    pose proof (PCUICNormalCoreSize.nf_core_size_el_args_le u tel n) end;
  lia).
Qed.

Lemma top_movable_complete (i : head_input (Σ := Σ) (declarations := declarations)) :
 movable_head_related (Σ := Σ) i.(hi_Γ) i.(hi_t) i.(hi_u) ->
 exec (Untyped.head_step declarations universes (trans_local i.(hi_Γ))
   (trans i.(hi_t)) (trans i.(hi_u))) (Some true).
Proof.
 intros [(ind & u & u' & args & args' & md & id & v & et & eu & declared & variance & cmp & walk) [related]].
 pose proof (bounded := ind_head_bounds i ind u args et).
 pose proof (left := i.(hi_left)). pose proof (right := i.(hi_right)). rewrite et in left. rewrite eu in right.
 destruct (ind_sorted left) as [sL sortedL]. destruct (ind_sorted right) as [sR sortedR].
 rewrite et, eu in related.
 pose proof (neutralRun := ind_movable_accepted (nf_core_size i.(hi_n)) i.(hi_ih)
   _ ind u u' args args' md id v sL sR declared variance sortedL sortedR bounded related).
 destruct (infer_total translated _ _ _ sortedL)
   as [t1 [X [[[_ typedX] raisedX] inferG]]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typedX) as [sX sortedX].
 destruct (type_head_total translated _ X sX sortedX)
   as [H [[convXH whnfH] whnfG]].
 destruct (conv_typing wfΣ _ _ _ _ convXH) as [_ sortedH].
 set (Hc := PCUICChainCollapse.lift_core H).
 destruct (lift_core_whnf _ H whnfH (sorted_not_upA wfΣ hInj hNorm _ _ _ sortedH)) as [whnfHc nuHc].
 fold Hc in whnfHc, nuHc.
 destruct (PCUICRaiseJoin.lift_core_typing sortedH) as [sHc sortedHc]. fold Hc in sortedHc.
 assert (eHc : trans Hc = trans H) by (unfold Hc; destruct H; reflexivity).
 pose proof (chHX := PCUICConversionChain.chain_cons (sX; conv_Sym _ _ _ _ _ _ convXH)
   (PCUICConversionChain.chain_nil _ _ _)).
 destruct (PCUICArityRaise.raise_to_sort wfΣ hNorm hInj (typing_wf_local sortedL)
   (typing_wf_sort wfΣ sortedL) raisedX) as [a [chXS below]].
 pose proof (chHS := PCUICConversionChain.chain_trans
   (PCUICConversionChain.chain_sym (PCUICRaiseJoin.lift_core_chain sortedH))
   (PCUICConversionChain.chain_trans chHX chXS)).
 fold Hc in chHS.
 pose proof (shape := PCUICRaiseJoin.chain_to_sort_head wfΣ hNorm hInj sortedHc whnfHc nuHc chHS).
 assert (isSort : exists k, Hc = tSort k).
 { clearbody Hc. destruct Hc; cbn in shape; try discriminate shape; eauto. }
 destruct isSort as [k eSort].
 assert (defaultRun : exec (Untyped.head_default declarations (trans_local i.(hi_Γ))
   (trans (tInd ind u args)) (trans (tInd ind u' args'))) (Some true)).
 { unfold Untyped.head_default.
   eapply graph_bind; [exact (graph_infer _ _ _ inferG)|]. cbn beta.
   eapply graph_bind; [exact (graph_whnf _ _ _ whnfG)|]. cbn beta.
   rewrite <- eHc, eSort. cbn [trans Untyped.record_projections_of AstUtils.decompose_app].
   exact (exec_neutral _ _ _ _ (neutral_graph _ _ _ _ neutralRun)). }
 rewrite et, eu. rewrite !trans_ind_shape in defaultRun |- *.
 destruct args, args'; cbn [map T.mkApps Untyped.head_step]; exact defaultRun.
Qed.

Lemma top_ind_complete i H ind ui args : i.(hi_t) = tInd ind ui args -> neutral_case_goal (Σ := Σ) (declarations := declarations) i H.
Proof.
 intros et plain convH sortedH normalH notProd nonrecord.
 pose proof (left := i.(hi_left)). pose proof (right := i.(hi_right)).
 rewrite et in left. destruct (ind_sorted left) as [r sortedT].
 destruct (inversion_tInd left) as [md [id [_ [declared _]]]].
 pose proof (bounded := ind_head_bounds i ind ui args et).
 destruct (ind_complete (nf_core_size i.(hi_n)) i.(hi_ih) _ ind ui args _ _ _ _ _
   declared left right i.(hi_whnf') bounded) as [answer [execI correct]].
 apply (head_answer_of_step i answer); [rewrite et; exact execI|].
 intros [converted]. rewrite et in converted.
 pose proof (convS := conversion_retype wfΣ converted sortedT).
 destruct (conv_typing wfΣ _ _ _ _ convS) as [_ typedU].
 destruct (type_ctor_inj_ind_left hInj _ _ _ _ _ _ _ _
   ltac:(apply C.dn_whnf_ind) i.(hi_whnf') sortedT typedU convS)
   as [exactNode|movableNode].
 - destruct exactNode as (ui' & args' & md' & id' & shape & declared' & _ & _ & cmp & walk).
   destruct (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) declared')
     (declared_inductive_to_gen (wfΣ := wfΣ) declared)) as [<- <-].
   apply correct. exists ui', args'. repeat split; assumption.
 - destruct movableNode as (ui' & args' & md' & id' & v & declared' & variance & _ & _ & cmp & walk & shape).
   destruct shape as [shape|(sb & sb' & shape)].
   + rewrite shape in typedU, convS, execI.
     pose proof (accepted := ind_movable_accepted (nf_core_size i.(hi_n)) i.(hi_ih) _ ind ui ui'
       args args' md' id' v r r declared' variance sortedT typedU bounded
       (PCUICConversionChain.chain_cons (r; convS) (PCUICConversionChain.chain_nil _ _ _))).
     assert (same : Some answer = Some true) by
       (eapply (@orec_graph_functional untyped_request untyped_response body
          (untyped_neutral (trans_local i.(hi_Γ)) (trans (tInd ind ui args))
            (trans (tInd ind ui' args'))) _ _ _);
        [eapply orec_returns_graph; exact execI|eapply orec_returns_graph; exact accepted]).
     congruence.
   + pose proof (notLift := i.(hi_nu')). rewrite shape in notLift. exact (False_rect _ notLift).
Qed.

Lemma top_construct_observation i H ind k ui args :
  i.(hi_t) = tConstruct ind k ui args ->
  Σ ⨾ i.(hi_Γ) ⊢ i.(hi_A) ≡ H : tSort i.(hi_s) ->
  Σ ⨾ i.(hi_Γ) ⊢ H : tSort i.(hi_s) ->
  C.whnf Σ i.(hi_Γ) H ->
  (forall I u a md id, PCUICChainCollapse.lift_core H = tInd I u a -> declared_inductive Σ I md id -> eta_record id = false) ->
  exists answer,
    exec (Untyped.neutral_step declarations universes (trans_local i.(hi_Γ))
      (trans (tConstruct ind k ui args)) (trans i.(hi_u))) (Some answer) /\
    (∥ Σ ⨾ i.(hi_Γ) ⊢ i.(hi_t) ≡ i.(hi_u) : i.(hi_A) ∥ -> answer = true).
Proof using Type wfΣ hInj hHeads hNorm hComparison gcc.
  intros et convH sortedH normalH nonrecord.
  pose proof (left := i.(hi_left)). pose proof (right := i.(hi_right)). pose proof (stop' := i.(hi_whnf')).
  pose proof (ih := i.(hi_ih)). pose proof (comparable := i.(hi_comparable)). pose proof (sorted := i.(hi_sorted)).
  pose proof (wfΓ := typing_wf_local left).
  destruct (top_node i H convH sortedH normalH) as (n & nH & s & node & sizes & relevant).
  rewrite et in left, node.
  (* The right operand is typed at [H]: two constructors are never both types. *)
  assert (typedU : typing Σ i.(hi_Γ) i.(hi_u) H).
  { destruct comparable as [ch|[s0 [s0' [eA eA2]]]].
    - exact (PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_trans (PCUICConversionChain.chain_sym ch)
        (PCUICConversionChain.chain_cons (_; convH) (PCUICConversionChain.chain_nil _ _ _))) right).
    - exfalso. rewrite eA in left. destruct (construct_at_ind left) as [v [params atInd]].
      exact (sorted_not_at_ind wfΣ hInj hNorm _ _ _ _ _ _ left atInd). }
  pose proof (leftH := type_Conv _ _ _ _ _ _ left sortedH convH).
  (* The node of the left operand. *)
  unfold C.deep_normal_whnf in node. depelim node.
  all: try refute_prim_type_node.
  all: try (exfalso; match goal with h : C.certified_derivation _ (C.nj_neutral _ _ _ _ _) |- _ =>
    pose proof (q := whne_shape _ _ (normal_derivation_neutral_whne wfΣ h)); discriminate q end).
  all: try (exfalso; match goal with h : typing _ _ (tConstruct _ _ _ _) (tProd _ _ _ _ _) |- _ =>
    destruct (construct_at_ind h) as [v [params atInd]];
    exact (ind_not_product _ _ _ _ _ _ _ _ _ _ atInd h) end).
  (* The record node: [H] is an eta record. *)
  all: try (exfalso; match goal with hd : declared_constructor _ (_, 0) _ _ _, heta : eta_record _ = true |- _ =>
    rewrite (nonrecord _ _ _ _ _ eq_refl (proj1 hd)) in heta; discriminate heta end).
  all: try refute_cofix_spine.
  (* A constructor at a lifted inductive: the node below the lift, at the inductive. *)
  all: try (match goal with hw : C.certified_derivation _ (C.nj_whnf _ (tUp _ _ _)),
    inner : C.certified_derivation _ (C.nj_normal_whnf _ _ _ _ _ _) |- _ =>
    pose proof (shapeA := whnf_up_inner _ _ _ _ hw); clear hw; depelim inner end).
  all: try refute_prim_type_node.
  all: try (exfalso; match goal with h : C.certified_derivation _ (C.nj_neutral _ _ _ _ _) |- _ =>
    pose proof (q := whne_shape _ _ (normal_derivation_neutral_whne wfΣ h)); discriminate q end).
  all: try (exfalso; match goal with h : typing _ _ (tConstruct _ _ _ _) (tProd _ _ _ _ _) |- _ =>
    destruct (construct_at_ind h) as [v [params atInd]];
    exact (ind_not_product _ _ _ _ _ _ _ _ _ _ atInd h) end).
  (* The record node: [H] is an eta record. *)
  all: try (exfalso; match goal with hd : declared_constructor _ (_, 0) _ _ _, heta : eta_record _ = true |- _ =>
    rewrite (nonrecord _ _ _ _ _ eq_refl (proj1 hd)) in heta; discriminate heta end).
  all: try refute_cofix_spine.
  all: try (match goal with shapeA : (_ + _) + _ |- _ =>
    destruct shapeA as [[wne|(I0 & uI & aI & eA)]|(? & eA)];
    [exfalso; exact (whne_not_up _ wne _ _ _ _ eq_refl)|first [discriminate eA|subst]|discriminate eA] end).
  all: try (match goal with tu : typing _ _ (tUp ?a ?b (tInd ?I0 ?uI ?aI)) (tSort ?S) |- _ =>
    destruct (inversion_tUp tu) as [sortedA0 [wA0 lA0]];
    assert (relevant0 : Sort.is_sprop a = false)
      by (clear - relevant e e0 lA0; destruct a, b, S; cbn in *; try contradiction; try discriminate; reflexivity);
    pose proof (typedU0 := type_Lower _ _ _ _ _ _ typedU sortedA0 wA0 lA0);
    assert (normalA0 : C.whnf Σ i.(hi_Γ) (tInd I0 uI aI)) by apply C.dn_whnf_ind;
    clear sortedH normalH typedU relevant;
    rename sortedA0 into sortedH; rename normalA0 into normalH; rename typedU0 into typedU; rename relevant0 into relevant end).
  (* The plain node and the node below a lift close alike. *)
  all: match goal with h : C.certified_derivation _ (C.nj_args _ _ _ _) |- _ => rename h into certArgsL end.
  all: match goal with h : declared_constructor _ _ _ _ _ |- _ => rename h into declared end.
  all: match goal with h : typing _ _ (tConstruct _ _ _ _) (tInd _ _ _) |- _ => rename h into atIndL end.
  all: try (match type of atIndL with typing _ _ (tConstruct ?I _ _ _) _ => rename I into ind end).
  all: match type of atIndL with typing _ _ _ ?A =>
    match goal with hT : C.certified_derivation _ (C.nj_type_whnf _ A _ _) |- _ =>
      pose proof (sortedNode := C.deep_type_has_type Σ _ _ _ _
        (deep_type_whnf_to_type Σ _ _ _ _ normalH hT)) end end.
  all: clear sortedH; rename sortedNode into sortedH.
  all: first [
    match goal with
    | hv : ind_var ?I ?md ?id = Some ?vr,
      hT : C.certified_derivation _ (C.nj_type ?Γ (cstr_node_type ?I ?md ?cd ?U ?Args) ?nT ?sT),
      hd : declared_constructor _ (?I, ?K) ?md ?id ?cd |- _ =>
      pose proof (certs := movable_constructV_args_bounds wfΣ hInj hNorm Γ I K U Args md id cd vr _ nT sT
        declared hv certArgsL hT)
    end
    | pose proof (certs := args_certificates _ certArgsL _ _ _ _ eq_refl)].
  all: cbn [nf_core_size] in sizes.
  all: assert (bounded : All (fun x => ∑ A nA s0 m, C.deep_normal Σ i.(hi_Γ) x m A nA s0 × nf_core_size m < nf_core_size i.(hi_n)) args)
    by (eapply All_impl; [exact certs|]; intros x (A0 & nA0 & s1 & m & cx & lt); exists A0, nA0, s1, m; split; [exact cx|cbn [nf_core_size] in lt; lia]).
  all: destruct (construct_complete (nf_core_size i.(hi_n)) ih _ ind k ui args i.(hi_u)
    _ _ _ _ _ declared atIndL typedU sortedH relevant stop' bounded)
    as [answer [execC correct]].
  all: exists answer; split; [exact execC|].
  all: intros [converted]; rewrite et in converted; apply correct; unfold construct_positive.
  all: pose proof (convH' := conversion_retype wfΣ converted atIndL).
  (* The left node as a normal certificate, compared with a fresh certificate of the right operand. *)
  all: lazymatch goal with hv : ind_var ?I ?md ?id = Some ?vr,
    hType : C.certified_derivation _ (C.nj_type _ (cstr_node_type ?I ?md ?cd ?U ?Args) ?nT ?sT) |- _ =>
    lazymatch type of sortedH with typing _ _ ?H _ =>
    lazymatch type of certArgsL with C.certified_derivation _ (C.nj_args _ _ _ ?na) =>
    lazymatch goal with hT : C.certified_derivation _ (C.nj_type_whnf _ H ?nI ?sI) |- _ =>
    pose proof (sortedS := C.deep_type_has_type Σ _ _ _ _ (deep_type_whnf_to_type Σ _ _ _ _ normalH hT));
    assert (certL : C.deep_normal Σ i.(hi_Γ) (tConstruct ind k ui args)
      (nfConstruct ind k (ctor_mask vr ui) (nfCons (nfEl sT nT) (nf_skipn md.(ind_npars) na))) H nI sI)
    by (unfold C.deep_normal; eapply C.dn_normal_red with (t' := tConstruct ind k ui args) (A' := H);
      [eapply C.dn_red_type; [exact sortedS|apply C.dn_red_refl|exact normalH|exact (conv_Refl _ _ _ _ _ sortedS)]
      |eapply C.dn_red_term; [exact sortedS|exact atIndL|apply C.dn_red_refl|apply C.dn_whnf_construct|
        exact (conv_Refl _ _ _ _ _ atIndL)]
      |eapply C.dn_normal_constructV; eassumption
      |exact relevant]);
    destruct (movable_constructV_positive wfΣ hInj hNorm hComparison i.(hi_Γ) ind k ui args md id cd vr na nT sT H nI sI i.(hi_u)
      declared hv certArgsL certL typedU sortedH relevant stop' convH') as (uR & argsR & shapeR & cmpR & fieldsR);
    exists uR, argsR; split; [exact shapeR|]; split;
    [apply (proj2 (TemplateConversionSplitMovable.TemplateConversionTwoContextsMovableEntries.template_masked_some
       wfΣ ind md id vr ui uR (proj1 declared) hv)); exact (masked_instance_cmp_eqb _ _ _ cmpR)
    |rewrite hv; exact fieldsR]
    end end end
  | _ => idtac end.
  all: idtac; match type of sortedH with typing _ _ ?H _ =>
    match type of certArgsL with C.certified_derivation _ (C.nj_args _ _ _ ?na) =>
    match goal with hT : C.certified_derivation _ (C.nj_type_whnf _ H ?nI ?sI) |- _ =>
    pose proof (sortedS := C.deep_type_has_type Σ _ _ _ _ (deep_type_whnf_to_type Σ _ _ _ _ normalH hT));
    assert (certL : C.deep_normal Σ i.(hi_Γ) (tConstruct ind k ui args) (nfConstruct ind k (normal_instance ui) na) H nI sI)
    by (unfold C.deep_normal; eapply C.dn_normal_red with (t' := tConstruct ind k ui args) (A' := H);
      [eapply C.dn_red_type; [exact sortedS|apply C.dn_red_refl|exact normalH|exact (conv_Refl _ _ _  _ _ sortedS)]
      |eapply C.dn_red_term; [exact sortedS|exact atIndL|apply C.dn_red_refl|apply C.dn_whnf_construct|
        exact (conv_Refl _ _ _  _ _ atIndL)]
      |eapply C.dn_normal_construct; eassumption
      |exact relevant]) end end end.
  all: destruct (@C.deep_type_normalization_in cf gc Σ hNorm _ _ _ _ typedU sortedH) as [nHU [mU certU]].
  all: pose proof (happ := joint_steps_certified_neutral_app wfΣ hNorm hInj hComparison).
  all: pose proof (forms := comparison_complete_observe wfΣ hNorm hInj happ (conv_Refl _ _ _  _ _ sortedH) convH' certL certU).
  all: destruct (normal_form_eqb_construct_inv _ _ _ _ _ forms) as (uF & aF & -> & eqbInst & eqbArgs).
  (* The right node. *)
  all: unfold C.deep_normal in certU; depelim certU.
  all: try discriminate.
  all: idtac; match goal with h : C.certified_derivation _ (C.nj_red_type _ _ _ _) |- _ => depelim h end.
  all: idtac; match goal with h : C.certified_derivation _ (C.nj_red _ _ _) |- _ =>
    pose proof (eH := whnf_whred_identity wfΣ hNorm hInj normalH h) end.
  all: subst.
  all: idtac; match goal with h : C.certified_derivation _ (C.nj_red_term _ _ _ _ _) |- _ => depelim h end.
  all: idtac; match goal with h : C.certified_derivation _ (C.nj_red _ _ _) |- _ =>
    pose proof (eU := whnf_whred_identity wfΣ hNorm hInj stop' h) end.
  all: subst.
  all: idtac; match goal with h : C.certified_derivation _ (C.nj_normal_whnf _ _ _ _ _ _) |- _ => depelim h end.
  all: try refute_prim_type_node.
  all: try discriminate.
  all: try (exfalso; match goal with h : C.certified_derivation _ (C.nj_neutral _ _ _ _ _) |- _ =>
    pose proof (q := normal_derivation_neutral_nf Σ _ h); cbn in q; discriminate q end).
  all: try (exfalso; match goal with hd : declared_constructor _ (_, 0) _ _ _, heta : eta_record _ = true |- _ =>
    rewrite (nonrecord _ _ _ _ _ eq_refl (proj1 hd)) in heta; discriminate heta end).
  all: idtac; match goal with h : C.certified_derivation _ (C.nj_args _ _ _ _) |- _ => rename h into certArgsR end.
  all: idtac; match goal with h : nfConstruct _ _ _ _ = nfConstruct _ _ _ _ |- _ => injection h as ek eInst eArgs end.
  all: subst.
  all: try (exfalso; match goal with
    hn : ind_var ?I ?mdL ?idL = None,
    hs : ind_var ?I ?mdR ?idR = Some _,
    dl : declared_constructor _ (?I, ?K) ?mdL ?idL ?cdL,
    dr : declared_constructor _ (?I, ?K) ?mdR ?idR ?cdR |- _ =>
    destruct (declared_constructor_inj
      (declared_constructor_to_gen (wfΣ := wfΣ) dl)
      (declared_constructor_to_gen (wfΣ := wfΣ) dr)) as [em [ei ec]];
    subst; congruence end).
  all: idtac; match goal with h : _ = tConstruct _ _ ?u ?a |- _ => exists u, a; split; [exact h|] end.
  all: split;
  [ eapply ind_exact_masked; [exact (proj1 declared)|
      exact (PCUICBranchInstantiation.constructor_instance_consistent (wfΣ := wfΣ) declared atIndL)|
      exact (proj1 (normal_instance_eqb_spec _ _ _) eqbInst)] |].
  all: match goal with hv : ind_var _ _ _ = None |- _ => rewrite hv end.
  all: pose proof (pairs := deep_args_sound_pairwise Σ _ _ _ _ _ _ _ _ certArgsL certArgsR eqbArgs
    (normal_derivation_comparison_sound wfΣ hNorm hInj _ certArgsL)).
  all: destruct (inversion_tConstruct (wfΣ := wfΣ) left) as [? [? [? [_ [_ [_ walkL]]]]]].
  all: pose proof (typed := ctx_inst_typed _ _ _ walkL).
  all: eapply All2_impl; [exact (All2_All_mix_left typed pairs)|].
  all: intros a b [[A ta] pair]; exists A.
  all: exact (normal_sound_arg_pair_sound _ _ _ _ _ (normal_ctx_bridge_refl wfΓ) pair ta).
Qed.

Lemma top_construct_complete i H ind k ui args :
  i.(hi_t) = tConstruct ind k ui args -> neutral_case_goal (Σ := Σ) (declarations := declarations) i H.
Proof.
  intros shape plain converted sorted normal notProd nonrecord.
  destruct (top_construct_observation i H ind k ui args shape converted sorted normal nonrecord)
    as [answer [observed accepts]].
  apply (head_answer_of_step i answer); [now rewrite shape|exact accepts].
Qed.

(** ** Cofixpoint spines *)

Lemma normal_form_eqb_cofix_inv i a b m :
  normal_form_eqb Σ (nfCoFix i a b) m = true ->
  ∑ a' b', (m = nfCoFix i a' b') × (normal_form_eqb Σ a a' = true) × (normal_form_eqb Σ b b' = true).
Proof.
  destruct m; cbn; try discriminate. intro e.
  repeat match goal with h : (_ && _)%bool = true |- _ => apply andb_true_iff in h as [? ?] end.
  match goal with h : eqb i _ = true |- _ => apply ReflectEq.eqb_eq in h; subst end.
  eexists _, _. split; [reflexivity|split; assumption].
Qed.

(** A cofixpoint spine as the left operand: the eta descent either ends at a
    coinductive type, where the checker compares the blocks and the spines, or
    at an eta record under products, which is the same gap as for neutrals. *)
Lemma top_cofix_complete
  i H mfix idx args : i.(hi_t) = mkApps (tCoFix mfix idx) args ->
  neutral_case_goal (Σ := Σ) (declarations := declarations) i H.
Proof.
  intros et plain convH sortedH normalH notProd nonrecord.
  pose proof (left := i.(hi_left)). pose proof (right := i.(hi_right)).
  pose proof (sorted := i.(hi_sorted)). pose proof (stop' := i.(hi_whnf')).
  pose proof (ih := i.(hi_ih)). pose proof (comparable := i.(hi_comparable)).
  pose proof (sprop := i.(hi_sprop)). pose proof (red := i.(hi_red)). pose proof (cert0 := i.(hi_cert0)).
  pose proof (leftH := type_Conv _ _ _ _ _ _ left sortedH convH).
  destruct (@C.deep_type_normalization_in cf gc Σ hNorm _ _ _ _ leftH sortedH) as [nH [m certF]].
  pose proof (happ := joint_steps_certified_neutral_app wfΣ hNorm hInj hComparison).
  pose proof (sizes := normal_form_eqb_size _ _ _
    (comparison_complete_observe wfΣ hNorm hInj happ convH red cert0 certF)).
  assert (typedY : typing Σ (i.(hi_Γ) ,,, []) (mkApps (lift0 #|@nil context_decl| i.(hi_u)) []) H +
    (∑ s0, convSpec0 typing Σ (i.(hi_Γ) ,,, [])  H (tSort s0) (tSort i.(hi_s)))).
  { destruct comparable as [ch|[s0 [s0' [eA eA2]]]].
    - left. apply (cast_top (fun x => typing Σ (i.(hi_Γ) ,,, []) x H)).
      exact (PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_trans (PCUICConversionChain.chain_sym ch)
        (PCUICConversionChain.chain_cons (_; convH) (PCUICConversionChain.chain_nil _ _ _))) right).
    - right. exists s0. rewrite eA in convH. exact (conv_Sym _ _ _  _ _ _ convH). }
  assert (rootU : match i.(hi_u) with tUpA _ _ _ => False | _ => True end).
  { destruct comparable as [ch|[s0 [s0' [eA eA2]]]].
    - exact (nonproduct_not_upA wfΣ hInj hNorm _ _ _ _ _
        (PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_trans (PCUICConversionChain.chain_sym ch)
          (PCUICConversionChain.chain_cons (_; convH) (PCUICConversionChain.chain_nil _ _ _))) right)
        (conv_Refl _ _ _ _ _ sortedH) normalH notProd).
    - rewrite eA2 in right. exact (sorted_not_upA wfΣ hInj hNorm _ _ _ right). }
  assert (transfer0 : ∥ convSpec0 typing Σ i.(hi_Γ)  i.(hi_t) i.(hi_u) i.(hi_A) ∥ ->
    ∥ convSpec0 typing Σ (i.(hi_Γ) ,,, [])  (mkApps (lift0 #|@nil context_decl| i.(hi_t)) [])
        (mkApps (lift0 #|@nil context_decl| i.(hi_u)) []) H ∥).
  { intros [converted]. apply sq.
    apply (cast_top (fun x => convSpec0 typing Σ (i.(hi_Γ) ,,, [])  x (mkApps (lift0 #|@nil context_decl| i.(hi_u)) []) H)).
    apply (cast_top (fun y => convSpec0 typing Σ (i.(hi_Γ) ,,, [])  i.(hi_t) y H)).
    exact (conversion_retype wfΣ converted leftH). }
  destruct (eta_descent wfΣ hInj hNorm hComparison (nf_core_size i.(hi_n)) _ _ _ i.(hi_A) False
    (S (nf_core_size m)) m (Nat.lt_succ_diag_r _) [] [] H nH _ sprop
    (typing_wf_local left)
    (inr (mfix; idx; args; et))
    (cast_top (fun x => C.deep_normal Σ (i.(hi_Γ) ,,, []) x m H nH _) _ certF)
    ltac:(lia)
    (cast_top (fun x => C.whnf Σ (i.(hi_Γ) ,,, []) x) _ stop')
    (cast_top (fun x => isLambda x = false) _ (plain_not_lambda _ _ plain))
    (cast_top (fun x => (match x with tUpA _ _ _ => False | _ => True end : Prop)) i.(hi_u) rootU)
    typedY
    (fun _ => (normalH, (nonrecord, notProd))) (fun ne => ne eq_refl) transfer0)
    as [Δ extra idxC ndsC nargsC T nT sN wfΔ relevant _ node (iT & uT & paramsT & eT) small normalR typedR transfer
       |Δ extra nb T sN wfΔ certB small transfer
       |Δ extra ind ui params mdecl idecl cdecl nonempty absurd wfΔ declared record typedR].
  2:{ exfalso. rewrite et, cofix_spine_lift in certB.
      exact (whne_not_mkApps_cofix _ _ _ _ (normal_derivation_neutral_whne wfΣ certB)). }
  2:{ destruct absurd. }
  (* The cofixpoint bottom. *)
  subst T.
  rewrite et, cofix_spine_lift in node.
  change (map (map_def (lift0 #|Δ|) (lift #|Δ| (#|mfix| + 0))) mfix) with (lift_mfix #|Δ| mfix) in node.
  destruct (cofix_node_certificates _ _ _ _ _ _ _ _ node)
    as (mfixL & argsL & eL & argCerts & defCerts).
  destruct (mkApps_notApp_inj (tCoFix (lift_mfix #|Δ| mfix) idx) (tCoFix mfixL idxC) _ _ eq_refl eq_refl eL) as [eHead eArgs].
  injection eHead as eM eI. subst mfixL idxC argsL.
  cbn [nf_core_size] in small.
  destruct (All_app argCerts) as [argCerts' _].
  pose proof (argCerts'' := All_impl argCerts' (fun a c => spine_certificate_weaken _ (S (nf_core_size nargsC)) (nf_core_size i.(hi_n)) a ltac:(lia) c)).
  pose proof (defCerts' := All_impl defCerts (fun d c => definition_certificate_weaken _ _ (nf_core_size ndsC) (nf_core_size i.(hi_n)) d ltac:(lia) c)).
  assert (typedX : typing Σ i.(hi_Γ) (mkApps (tCoFix mfix idx) args) i.(hi_A)) by (rewrite <- et; exact left).
  destruct (cofix_shape_complete wfΣ hInj hHeads hNorm hComparison (nf_core_size i.(hi_n)) ih i.(hi_Γ) Δ mfix idx args
    i.(hi_u) extra _ _ wfΔ typedX right stop' argCerts'' defCerts') as [answer [e correct]].
  unfold head_answer. exists answer. split; [rewrite et; exact e|].
  intro converted. destruct (transfer converted) as [convExp].
  apply correct. rewrite cofix_spine_lift.
  change (map (map_def (lift0 #|Δ|) (lift #|Δ| (#|mfix| + 0))) mfix) with (lift_mfix #|Δ| mfix).
  rewrite et, cofix_spine_lift in convExp.
  change (map (map_def (lift0 #|Δ|) (lift #|Δ| (#|mfix| + 0))) mfix) with (lift_mfix #|Δ| mfix) in convExp.
  (* Both operands are cofixpoint spines at a positive type. *)
  pose proof (positive := cofix_whnf_positive_type wfΣ node relevant).
  pose proof (whnfT := C.dn_whnf_ind Σ (i.(hi_Γ) ,,, Δ) iT uT paramsT).
  pose proof (sortedT := C.deep_type_has_type Σ _ _ _ _
    (deep_type_whnf_to_type Σ _ _ _ _ whnfT (C.deep_normal_whnf_boundary Σ _ _ _ _ _ _ node))).
  destruct (conv_typing wfΣ _  _ _ _ convExp) as [typedL _].
  assert (certL : C.deep_normal Σ (i.(hi_Γ) ,,, Δ)
    (mkApps (tCoFix (lift_mfix #|Δ| mfix) idx) (map (map_annot_k (lift #|Δ|) 0) args ++ extra))
    (nfCoFix idx ndsC nargsC) (tInd iT uT paramsT) nT sN).
  { eapply C.dn_normal_red.
    - eapply C.dn_red_type; [exact sortedT|apply C.dn_red_refl|exact whnfT|exact (conv_Refl _ _ _  _ _ sortedT)].
    - eapply C.dn_red_term; [exact sortedT|exact typedL|apply C.dn_red_refl|apply C.dn_whnf_cofix_app|
        exact (conv_Refl _ _ _  _ _ typedL)].
    - exact node.
    - exact relevant. }
  destruct (@C.deep_type_normalization_in cf gc Σ hNorm _ _ _ _ typedR sortedT) as [nTU [mU certU]].
  pose proof (forms := comparison_complete_observe wfΣ hNorm hInj happ (conv_Refl _ _ _  _ _ sortedT) convExp certL certU).
  destruct (normal_form_eqb_cofix_inv _ _ _ _ forms) as (aF & bF & -> & _ & _).
  unfold C.deep_normal in certU. depelim certU.
  all: try discriminate.
  match goal with h : C.certified_derivation _ (C.nj_red_type _ _ _ _) |- _ => depelim h end.
  match goal with h : C.certified_derivation _ (C.nj_red _ (tInd _ _ _) _) |- _ =>
    pose proof (eT' := whnf_whred_identity wfΣ hNorm hInj whnfT h) end.
  subst.
  match goal with h : C.certified_derivation _ (C.nj_red_term _ _ _ _ _) |- _ => depelim h end.
  match goal with h : C.certified_derivation _ (C.nj_red _ (mkApps (lift0 _ (hi_u i)) extra) _) |- _ =>
    pose proof (eU := whnf_whred_identity wfΣ hNorm hInj normalR h) end.
  subst.
  match goal with h : C.certified_derivation _ (C.nj_normal_whnf _ _ _ _ _ _) |- _ => rename h into nodeU end.
  destruct (deep_normal_whnf_cofix_shape nodeU) as (mfixU & declU & argsU & TU & eRight & _).
  assert (opaqueR : declarative_opaque_head Σ (i.(hi_Γ) ,,, Δ) (mkApps (lift0 #|Δ| i.(hi_u)) extra))
    by (rewrite eRight; apply doh_cofix).
  destruct positive as [A0 [typedA0 positive]].
  exact (hComparison.(comparison_neutral_injectivity) _ _ _ _ positive ltac:(apply doh_cofix) opaqueR
    (conversion_retype wfΣ convExp typedA0)).
Qed.

(** ** Assembly *)

(** ** Primitive literals *)

(** The value certificates of an array's elements. *)
Lemma prims_certificates j (cert : C.certified_derivation Σ j) :
  forall Γ A nA s vs n, j = C.nj_prims Γ A nA s vs n ->
  All (fun v => ∑ m, C.deep_normal Σ Γ v m A nA s × nf_core_size m < nf_core_size n) vs.
Proof.
  induction cert; intros Γ0 A0 nA0 s0 vs0 n0 shape; try discriminate shape.
  - injection shape as <- <- <- <- <- <-. constructor.
  - injection shape as <- <- <- <- <- <-. constructor.
    + exists nv. split; [exact cert1|cbn [nf_core_size]; lia].
    + eapply All_impl; [exact (IHcert2 _ _ _ _ _ _ eq_refl)|].
      intros v0 (m & c & lt). exists m. split; [exact c|cbn [nf_core_size]; lia].
Qed.

(** A literal is never a type. *)
Lemma prim_not_at_sort Γ p r : Σ ⨾ Γ ⊢ tPrim p : tSort r -> False.
Proof.
  intro h. destruct (prim_typing_hyps_of h) as (c & cd & hc & hd & hinv & hyps).
  pose proof (wfΓ := typing_wf_local h).
  pose proof (hP := type_Prim _ _ _ _ _ wfΓ hc hd hinv hyps).
  pose proof (positive := prim_type_positive wfΣ wfΓ hd hinv hyps).
  destruct (PCUICAnnotatedTypingBoundary.prim_type_sorting (wfΣ := wfΣ) wfΓ hd hinv hyps) as [sP sortedP].
  pose proof (ch := PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ hP h).
  pose proof (cls := PCUICRaiseJoin.chain_to_sort_head wfΣ hNorm hInj sortedP (positive_type_whnf positive)
    ltac:(destruct p as [tag m]; destruct m; rewrite ?prim_type_equation_1, ?prim_type_equation_2, ?prim_type_equation_3, ?prim_type_equation_4; exact I) ch).
  destruct p as [tag m]; destruct m; rewrite ?prim_type_equation_1, ?prim_type_equation_2, ?prim_type_equation_3, ?prim_type_equation_4 in cls; cbn in cls; discriminate cls.
Qed.

(** Comparing the elements of two arrays, all at the two (convertible) element types. *)
Lemma values_walk bound (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
  Γ A A' s s' (sortedA : Σ ⨾ Γ ⊢ A : tSort s) (sortedA' : Σ ⨾ Γ ⊢ A' : tSort s')
  (chT : PCUICConversionChain.Chain Σ Γ A A') :
  forall xs ys, All (fun x => Σ ⨾ Γ ⊢ x : A) xs -> All (fun y => Σ ⨾ Γ ⊢ y : A') ys ->
  All (fun x => ∑ nA m, C.deep_normal Σ Γ x m A nA s × nf_core_size m < bound) xs ->
  exists answer,
    exec (Untyped.all_conv (trans_local Γ) (map trans xs) (map trans ys)) (Some answer) /\
    (All2 (fun x y => Σ ⨾ Γ ⊢ x ≡ y : A) xs ys -> answer = true).
Proof.
  induction xs as [|x xs IH]; intros ys typedL typedR certs; destruct ys as [|y ys]; cbn [map Untyped.all_conv].
  - exists true. split; [unfold Untyped.pure; apply returns_ret|reflexivity].
  - exists false. split; [unfold Untyped.pure; apply returns_ret|]. intro h. depelim h.
  - exists false. split; [unfold Untyped.pure; apply returns_ret|]. intro h. depelim h.
  - depelim typedL. depelim typedR. depelim certs.
    match goal with h : ∑ _ _, C.deep_normal _ _ _ _ _ _ _ × _ |- _ => destruct h as (nA & m & cert & lt) end.
    destruct (ih (utask_values Γ x y A A' s s' m nA cert) lt t t0 sortedA sortedA' (inl chT))
      as [answer [graphC correct]].
    destruct answer.
    + destruct (IH ys typedL typedR certs) as [rest [graphR correctR]].
      exists rest. split.
      * unfold Untyped.and_then. eapply graph_bind; [exact (exec_conv _ _ _ _ graphC)|]. cbv beta iota. exact graphR.
      * intro h. depelim h. exact (correctR h).
    + exists false. split.
      * unfold Untyped.and_then. eapply graph_bind; [exact (exec_conv _ _ _ _ graphC)|]. cbv beta iota.
        unfold Untyped.pure. apply returns_ret.
      * intro h. depelim h. discriminate (proj2 correct (inl (conversion_join wfΣ c))).
Qed.

(** Comparing a literal with a weak head normal form through [neutral_step]. *)
Lemma prim_complete bound (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
  Γ p Y TX TY :
  Σ ⨾ Γ ⊢ tPrim p : TX -> Σ ⨾ Γ ⊢ Y : TY -> C.whnf Σ Γ Y ->
  (forall a, p = (primArray; primArrayModel a) ->
    (∑ nTy m, C.deep_normal Σ Γ a.(array_type) m (tSort (sType a.(array_universe))) nTy
       (Sort.super (sType a.(array_universe))) × nf_core_size m < bound) ×
    (∑ nD m, C.deep_normal Σ Γ a.(array_default) m a.(array_type) nD (sType a.(array_universe)) × nf_core_size m < bound) ×
    All (fun v => ∑ nV m, C.deep_normal Σ Γ v m a.(array_type) nV (sType a.(array_universe)) × nf_core_size m < bound)
      a.(array_value)) ->
  exists answer,
    exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans (tPrim p)) (trans Y)) (Some answer) /\
    ((∑ p', (Y = tPrim p') ×
        conv_prims (fun Δ t v A => Σ ⨾ Δ ⊢ t ≡ v : A) (compare_universe Σ Conv) Γ p p') ->
      answer = true).
Proof.
  intros typedX typedY normalY certs.
  refine (whnf_lift_cases wfΣ hInj hNorm Γ Y TY
    (fun y answer => exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans (tPrim p)) y) (Some answer))
    (fun Y' => ∑ p', (Y' = tPrim p') ×
      conv_prims (fun Δ t v A => convSpec0 typing Σ Δ t v A) (eq_universe Σ) Γ p p')
    typedY normalY _ _ _).
  1,2: intros ? ? ? (p' & e & _); discriminate e.
  clear Y TY typedY normalY. intros Y TY typedY normalY nuY rootY.
  pose proof (plainY := whnf_trans_plain _ _ _ typedY normalY).
  unfold Untyped.neutral_step. destruct (template_partial_shortcut _ _ && Untyped.untyped_stuck _ && Untyped.untyped_stuck _); cbv beta iota.
  { exists true. split; [apply returns_ret|reflexivity]. }
  destruct p as [tag [i|f|st|a]]; cbn [trans trans_prim].
  (* Scalars. *)
  1-3: destruct (trans Y) eqn:eY; cbv beta iota.
  all: try (cbn in plainY; discriminate plainY).
  all: try (exists false; split; [unfold Untyped.pure; apply returns_ret|];
    intros (p' & -> & prims); depelim prims; cbn in eY; discriminate eY).
  1-3: eexists; split; [unfold Untyped.pure; apply returns_ret|];
    intros (p' & -> & prims); depelim prims; cbn in eY; injection eY as <-; apply ReflectEq.eqb_refl.
  (* Arrays. *)
  destruct (trans Y) eqn:eY; cbv beta iota.
  all: try (cbn in plainY; discriminate plainY).
  all: try (exists false; split; [unfold Untyped.pure; apply returns_ret|];
    intros (p' & -> & prims); depelim prims; cbn in eY; discriminate eY).
  destruct (certs a eq_refl) as [(nTy & mT & certT & ltT) [(nD & mD & certD & ltD) certsV]]. clear certs.
  destruct (trans_array_inv _ _ _ _ _ (whnf_spine_plain _ _ normalY nuY rootY) eY) as (a' & eS & <- & <- & <- & <-).
  (* A literal is never below a lift in weak head normal form. *)
  assert (eYp : Y = tPrim (primArray; primArrayModel a')).
  { destruct Y; cbn [strip_up] in eS; try discriminate eS; try exact eS.
    exfalso. destruct (whnf_up_inner _ _ _ _ normalY) as [[wne|(? & ? & ? & eA)]|(? & eA)];
      try (subst; cbn [strip_up] in eS; discriminate eS).
    pose proof (sh := whne_shape _ _ wne).
    destruct Y; cbn [strip_up] in eS; try discriminate eS;
      first [exact (whne_not_up _ wne _ _ _ _ eq_refl)|subst; discriminate sh]. }
  subst Y.
  destruct (prim_typing_hyps_of typedX) as (c & cd & hc & hd & hinv & hyps).
  destruct (prim_typing_hyps_of typedY) as (c' & cd' & hc' & hd' & hinv' & hyps').
  pose proof (hyps0 := hyps). pose proof (hyps0' := hyps'). depelim hyps0. depelim hyps0'.
  pose proof (wfΓ := typing_wf_local typedX).
  assert (premise : (∑ p', (tPrim (primArray; primArrayModel a') = tPrim p') ×
      conv_prims (fun Δ t v A => convSpec0 typing Σ Δ  t v A) (compare_universe Σ Conv) Γ
        (primArray; primArrayModel a) p') ->
    compare_universe Σ Conv a.(array_universe) a'.(array_universe) ×
    convSpec0 typing Σ Γ  a.(array_type) a'.(array_type) (tSort (sType a.(array_universe))) ×
    convSpec0 typing Σ Γ  a.(array_default) a'.(array_default) a.(array_type) ×
    All2 (fun x y => convSpec0 typing Σ Γ  x y a.(array_type)) a.(array_value) a'.(array_value)).
  { intros (p' & e & prims). depelim prims. noconf e. refine (_, (_, (_, _))); assumption. }
  change (trans_prim trans (primArray; primArrayModel a)) with (Ast.tArray a.(array_universe) (List.map trans a.(array_value)) (trans a.(array_default)) (trans a.(array_type))). cbv beta iota.
  destruct (universes.(template_instance_compare) [a.(array_universe)] [a'.(array_universe)]) as [[|]|] eqn:inst.
  3:{ rewrite template_universes_instance_eqb in inst. discriminate inst. }
  2:{ rewrite and_then_false. exists false. split; [unfold Untyped.pure; apply returns_ret|].
      intro h. destruct (premise h) as [hu _].
      rewrite (instance_complete _ _ ltac:(constructor; [exact hu|constructor])) in inst. discriminate inst. }
  rewrite and_then_true.
  destruct (ih (utask_values Γ a.(array_type) a'.(array_type) (tSort (sType a.(array_universe)))
      (tSort (sType a'.(array_universe))) (Sort.super (sType a.(array_universe)))
      (Sort.super (sType a'.(array_universe))) mT nTy certT) ltT hty hty0
      (type_Sort _ _ _ wfΓ (typing_wf_sort wfΣ hty)) (type_Sort _ _ _ wfΓ (typing_wf_sort wfΣ hty0))
      (inr (_; _; (eq_refl, eq_refl)))) as [bT [graphT correctT]].
  destruct bT.
  2:{ exists false. split.
      - unfold Untyped.and_then. eapply graph_bind; [exact (exec_conv _ _ _ _ graphT)|]. cbv beta iota.
        unfold Untyped.pure. apply returns_ret.
      - intro h. destruct (premise h) as [_ [cT _]]. discriminate (proj2 correctT (inl (conversion_join wfΣ cT))). }
  destruct (proj1 correctT eq_refl _ _ hty hty0
    (inl (inr (_; _; (eq_refl, eq_refl))))) as [chT].
  destruct (ih (utask_values Γ a.(array_default) a'.(array_default) a.(array_type) a'.(array_type)
      (sType a.(array_universe)) (sType a'.(array_universe)) mD nD certD) ltD hdef hdef0 hty hty0
      (inl chT)) as [bD [graphD correctD]].
  destruct bD.
  2:{ exists false. split.
      - unfold Untyped.and_then. eapply graph_bind; [exact (exec_conv _ _ _ _ graphT)|]. cbv beta iota.
        eapply graph_bind; [exact (exec_conv _ _ _ _ graphD)|]. cbv beta iota.
        unfold Untyped.pure. apply returns_ret.
      - intro h. destruct (premise h) as [_ [_ [cD _]]]. discriminate (proj2 correctD (inl (conversion_join wfΣ cD))). }
  destruct (values_walk bound ih Γ _ _ _ _ hty hty0 chT _ _ hvalue hvalue0 certsV) as [answer [walk correctV]].
  exists answer. split.
  - unfold Untyped.and_then. eapply graph_bind; [exact (exec_conv _ _ _ _ graphT)|]. cbv beta iota.
    eapply graph_bind; [exact (exec_conv _ _ _ _ graphD)|]. cbv beta iota. exact walk.
  - intro h. destruct (premise h) as [_ [_ [_ vals]]]. exact (correctV vals).
Qed.

(** The top-level case of a literal left operand. *)
Lemma top_prim_complete i H p :
  i.(hi_t) = tPrim p -> neutral_case_goal (Σ := Σ) (declarations := declarations) i H.
Proof.
  intros et plain convH sortedH normalH notProd nonrecord.
  pose proof (left := i.(hi_left)). pose proof (right := i.(hi_right)). pose proof (stop' := i.(hi_whnf')).
  pose proof (ih := i.(hi_ih)). pose proof (comparable := i.(hi_comparable)). pose proof (sorted := i.(hi_sorted)).
  pose proof (wfΓ := typing_wf_local left).
  destruct (top_node i H convH sortedH normalH) as (n & nH & s & node & sizes & relevant).
  rewrite et in left, node |- *.
  assert (typedU : typing Σ i.(hi_Γ) i.(hi_u) H).
  { destruct comparable as [ch|[s0 [s0' [eA eA2]]]].
    - exact (PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_trans (PCUICConversionChain.chain_sym ch)
        (PCUICConversionChain.chain_cons (_; convH) (PCUICConversionChain.chain_nil _ _ _))) right).
    - exfalso. rewrite eA in left. exact (prim_not_at_sort _ _ _ left). }
  pose proof (leftH := type_Conv _ _ _ _ _ _ left sortedH convH).
  destruct (prim_typing_hyps_of left) as (c0 & cd0 & hc0 & hd0 & hinv0 & hyps0).
  (* The node of the left operand is a literal node. *)
  unfold C.deep_normal_whnf in node. depelim node.
  all: try (exfalso; match goal with h : C.certified_derivation _ (C.nj_neutral _ _ _ _ _) |- _ =>
    pose proof (q := whne_shape _ _ (normal_derivation_neutral_whne wfΣ h)); discriminate q end).
  all: try (exfalso; match goal with h : typing _ _ (tPrim _) (tProd _ _ _ _ _), hs : typing _ _ (tProd _ _ _ _ _) (tSort _) |- _ =>
    exact (prim_not_at_product wfΣ hNorm hInj _ _ _ _ _ _ _ _ hs h) end).
  all: try (exfalso; match goal with h : typing _ _ (tPrim _) (tInd _ _ _),
    hI : C.certified_derivation _ (C.nj_type_whnf _ (tInd _ _ _) _ _) |- _ =>
    exact (prim_not_at_ind wfΣ hNorm hInj _ _ _ _ _ _ (normal_derivation_type_sorting Σ _ hI) h) end).
  (* The record node: [H] is an eta record. *)
  all: try (exfalso; match goal with hd : declared_constructor _ (_, 0) _ _ _, heta : eta_record _ = true |- _ =>
    rewrite (nonrecord _ _ _ _ _ eq_refl (proj1 hd)) in heta; discriminate heta end).
  all: try refute_cofix_spine.
  (* A literal at a lift: lower the type to the literal's own type. *)
  all: try (match goal with hw : C.certified_derivation _ (C.nj_whnf _ (tUp _ _ _)),
      inner : C.certified_derivation _ (C.nj_normal_whnf _ _ _ _ _ _) |- _ =>
    pose proof (shapeA := whnf_up_inner _ _ _ _ hw); clear hw; depelim inner end).
  all: try (exfalso; match goal with h : C.certified_derivation _ (C.nj_neutral _ _ _ _ _) |- _ =>
    pose proof (q := whne_shape _ _ (normal_derivation_neutral_whne wfΣ h)); discriminate q end).
  all: try discriminate.
  all: try refute_cofix_spine.
  all: try (exfalso; match goal with h : typing _ _ (tPrim _) (tProd _ _ _ _ _), hs : typing _ _ (tProd _ _ _ _ _) (tSort _) |- _ =>
    exact (prim_not_at_product wfΣ hNorm hInj _ _ _ _ _ _ _ _ hs h) end).
  all: try (exfalso; match goal with h : typing _ _ (tPrim _) (tInd _ _ _),
    hI : C.certified_derivation _ (C.nj_type_whnf _ (tInd _ _ _) _ _) |- _ =>
    exact (prim_not_at_ind wfΣ hNorm hInj _ _ _ _ _ _ (normal_derivation_type_sorting Σ _ hI) h) end).
  all: try (exfalso; match goal with hd : declared_constructor _ (_, 0) _ _ _, heta : eta_record _ = true |- _ =>
    rewrite (nonrecord _ _ _ _ _ eq_refl (proj1 hd)) in heta; discriminate heta end).
  all: try (match goal with shapeA : (_ + _) + _ |- _ =>
    destruct shapeA as [[wne|(I0 & uI & aI & eA)]|(? & eA)];
    [|exfalso; try discriminate eA|exfalso; try discriminate eA] end).
  all: try (match goal with eA : tUp _ _ _ = tInd _ _ _ |- _ => discriminate eA end).
  all: try (match goal with eA : prim_type _ _ = tInd _ _ _ |- _ =>
    revert eA; clear; intro eA; destruct p as [? []]; rewrite ?prim_type_equation_1, ?prim_type_equation_2,
      ?prim_type_equation_3, ?prim_type_equation_4 in eA; discriminate eA end).
  all: try (match goal with eA : prim_type _ _ = tSort _ |- _ =>
    revert eA; clear; intro eA; destruct p as [? []]; rewrite ?prim_type_equation_1, ?prim_type_equation_2,
      ?prim_type_equation_3, ?prim_type_equation_4 in eA; discriminate eA end).
  all: try (match goal with wne : C.whne _ _ (tUp _ _ _) |- _ => exfalso; exact (whne_not_up _ wne _ _ _ _ eq_refl) end).
  all: try (match goal with tu : typing _ _ (tUp ?a ?b ?A0) (tSort ?S), wne : UntypedNeutralCompleteness.C.whne _ _ ?A0 |- _ =>
    destruct (inversion_tUp tu) as [sortedA0 [wA0 lA0]];
    assert (relevant0 : Sort.is_sprop a = false)
      by (clear - relevant e e0 lA0; destruct a, b, S; cbn in *; try contradiction; try discriminate; reflexivity);
    pose proof (typedU0 := type_Lower _ _ _ _ _ _ typedU sortedA0 wA0 lA0);
    pose proof (leftH0 := type_Lower _ _ _ _ _ _ leftH sortedA0 wA0 lA0);
    assert (normalA0 : C.whnf Σ i.(hi_Γ) A0) by (apply C.dn_whnf_ne; exact wne);
    clear sortedH normalH typedU relevant leftH;
    rename sortedA0 into sortedH; rename normalA0 into normalH; rename typedU0 into typedU;
    rename relevant0 into relevant; rename leftH0 into leftH end).
  (* Identify the type constant of the node with the one of the inversion. *)
  all: match goal with hc : primitive_constant _ (prim_val_tag (?t; ?m)) = Some ?c0, e1 : primitive_constant _ ?t = Some ?c1 |- _ =>
    change (prim_val_tag (t; m)) with t in hc; assert (ec : c0 = c1) by congruence; subst c0 end.
  (* Run the checker on the literal. *)
  all: cbn [nf_core_size] in sizes.
  all: match goal with hT : C.certified_derivation _ (C.nj_type_whnf _ (prim_type _ _) _ _) |- _ =>
    pose proof (sortedS := C.deep_type_has_type Σ _ _ _ _ (deep_type_whnf_to_type Σ _ _ _ _ normalH hT)) end.
  all: unshelve (epose proof (prim_complete (nf_core_size i.(hi_n)) ih _ _ _ _ _ left right stop' _) as HP);
    [intros a' ea; noconf ea|].
  (* The array node: strengthen the type certificate and collect the value certificates. *)
  9: clear node2_1; rename node2_2 into node2; rename node2_3 into node3; rename node2_4 into node4.
  9: { pose proof (sortedA := C.deep_type_has_type Σ _ _ _ _ node2).
       destruct (type_certificate_strengthening wfΣ hInj hNorm hComparison i.(hi_Γ) [] _ _ _ _ wfΓ sortedA
         ltac:(cbn [List.length]; rewrite lift0_id; exact node2)) as (mT & nAT & certT & sizeT).
       pose proof (certsV := prims_certificates _ node4 _ _ _ _ _ _ eq_refl).
       split; [|split].
       - exists nAT, mT. split; [exact certT|lia].
       - eexists _, _. split; [exact node3|lia].
       - eapply All_impl; [exact certsV|]. intros v (m & cv & lt). eexists _, m. split; [exact cv|lia]. }
  4: { pose proof (sortedA := C.deep_type_has_type Σ _ _ _ _ node2).
       destruct (type_certificate_strengthening wfΣ hInj hNorm hComparison i.(hi_Γ) [] _ _ _ _ wfΓ sortedA
         ltac:(cbn [List.length]; rewrite lift0_id; exact node2)) as (mT & nAT & certT & sizeT).
       pose proof (certsV := prims_certificates _ node4 _ _ _ _ _ _ eq_refl).
       split; [|split].
       - exists nAT, mT. split; [exact certT|lia].
       - eexists _, _. split; [exact node3|lia].
       - eapply All_impl; [exact certsV|]. intros v (m & cv & lt). eexists _, m. split; [exact cv|lia]. }
  all: destruct HP as [answer [execP correct]].
  all: rewrite <- et; apply (head_answer_of_step i answer); [rewrite et; exact execP|].
  all: intros [converted]; rewrite et in converted; apply correct.
  all: pose proof (convH' := conversion_retype wfΣ converted leftH).
  (* A fresh certificate of the right operand has a literal form, so the right operand is a literal. *)
  all: match type of sortedH with typing _ _ ?T _ => set (H := T) in * end.
  all: match goal with hT : C.certified_derivation _ (C.nj_type_whnf _ ?T ?nI ?sI), t0 : typing _ _ (tPrim ?q) ?T |- _ =>
    eassert (certL : C.deep_normal Σ i.(hi_Γ) (tPrim q) _ T nI sI) end;
    [ unfold C.deep_normal; eapply C.dn_normal_red;
      [ eapply C.dn_red_type; [exact sortedS|apply C.dn_red_refl|exact normalH|exact (conv_Refl _ _ _  _ _ sortedS)]
      | eapply C.dn_red_term; [exact sortedS|exact leftH|apply C.dn_red_refl|apply C.dn_whnf_prim|
          exact (conv_Refl _ _ _  _ _ leftH)]
      | first [eapply C.dn_normal_prim_int|eapply C.dn_normal_prim_float|eapply C.dn_normal_prim_string|
               eapply C.dn_normal_prim_array]; eassumption
      | exact relevant ]
    | ].
  all: destruct (@C.deep_type_normalization_in cf gc Σ hNorm _ _ _ _ typedU sortedH) as [nHU [mU certU]].
  all: pose proof (happ := joint_steps_certified_neutral_app wfΣ hNorm hInj hComparison).
  all: pose proof (forms := comparison_complete_observe wfΣ hNorm hInj happ (conv_Refl _ _ _  _ _ sortedH) convH' certL certU).
  all: destruct mU; try discriminate forms.
  all: unshelve epose proof (prim_nf_certificate wfΣ _ certU) as PN; [reflexivity|];
    destruct PN as (p' & c' & cd' & red & hc' & hd' & hinv' & hyps' & nodeU).
  all: match goal with r : C.deep_red_term _ _ _ _ _ _ |- _ => unfold C.deep_red_term in r; depelim r end.
  all: match goal with h : C.certified_derivation _ (C.nj_red _ ?u _), st : C.whnf _ _ ?u |- _ =>
    pose proof (eU := whnf_whred_identity wfΣ hNorm hInj st h) end.
  all: subst.
  all: rewrite <- eU in convH'.
  all: pose proof (positive := prim_type_positive wfΣ wfΓ hd0 hinv0 hyps0).
  all: pose proof (agree := hComparison.(comparison_neutral_injectivity) _ _ _ _ positive
    (doh_prim Σ _ _) (doh_prim Σ _ _) convH').
  all: destruct (declarative_neutral_prim_left agree) as (p'' & ep & prims).
  all: noconf ep; eexists; split; [exact (eq_sym eU)|exact prims].
Qed.

Definition tops_complete : untyped_neutral_top_obligations (Σ := Σ) (declarations := declarations) :=
  {| top_ind := top_ind_complete; top_movable := top_movable_complete; top_construct := top_construct_complete; top_cofix := top_cofix_complete;
     top_prim := top_prim_complete |}.

(** Completeness of the untyped checker. *)
Theorem untyped_engine_complete Γ t u A s (left : Σ ⨾ Γ ⊢ t : A) (right : Σ ⨾ Γ ⊢ u : A) (sorted : Σ ⨾ Γ ⊢ A : tSort s) :
  exists answer,
    hasdef (computational_pfix body (untyped_conv (trans_local Γ) (trans t) (trans u))) (Some answer) /\
    (answer = true <-> ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥).
Proof.
  exact (untyped_complete_from_tops wfΣ hInj hHeads hNorm hComparison translated tops_complete Γ t u A s left right sorted).
Qed.

End Global.

Section Reference.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
  .
Context `{backend : template_split_backend declarations (template_universes Σ)}.
Context (translated : untyped_source_contract Σ declarations backend).
Theorem untyped_reference_complete Γ t u A s (left : Σ ⨾ Γ ⊢ t : A)
 (right : Σ ⨾ Γ ⊢ u : A) (sorted : Σ ⨾ Γ ⊢ A : tSort s) :
 exists answer, untyped_reference_conversion declarations (template_universes Σ)
   (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
   (answer = true <-> ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥).
Proof.
 exact (untyped_engine_complete (pst := pst)
   (engine := reference_execution declarations (template_universes Σ))
   (engine_correct := UntypedCompletenessSteps.reference_execution_correct wfΣ hInj hHeads hNorm hComparison translated)
   wfΣ hInj hHeads hNorm hComparison translated Γ t u A s left right sorted).
Qed.
End Reference.
