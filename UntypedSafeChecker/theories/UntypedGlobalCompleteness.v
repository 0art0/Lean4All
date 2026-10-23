(** * Completeness of the untyped checker on global heads

    The left operand is a saturated inductive type or constructor node.
    [Untyped.neutral_step] compares the two heads by name and universe
    instance and the arguments as values ([Untyped.all_conv]); the argument
    certificates come from the [nj_args] certificate of the node, and the
    completeness direction gets the pairwise conversions from the
    injectivity of inductive types ([property1_ind_left]) or from the equal
    argument forms of two convertible constructor nodes
    ([deep_args_sound_pairwise]). *)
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
  PCUICNormalCertificateRename PCUICNormalSound PCUICComputationalNormalSound PCUICNormalComparisonSteps
  PCUICNormalComparisonInduction PCUICNormalComplete PCUICNormalReductionComplete PCUICWeakeningConv PCUICRenameConv.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp PCUICContextConversionTyp PCUICSubstCongr PCUICWeakeningTyp
  PCUICRenameTyp PCUICWeakeningEnvTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateSyntaxEquality TemplateConversion TemplateConversionPartial
  TemplateConversionFoundations TemplateConversionSimulations TemplateConversionAgreements
  TemplateCaseContextTransport
  PCUICConversionCongruence PartialFixpoint PartialFixpointGraph TemplateElaborationCompleteness.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
  UntypedConversionSoundness UntypedConversionStepSoundness UntypedCaseSoundness UntypedCaseAssembly UntypedRecordSoundness
  UntypedLocalSoundness UntypedNeutralSoundness UntypedCompleteness UntypedCompletenessSteps
  UntypedHeadCompleteness UntypedRecordCompleteness UntypedNeutralCompleteness UntypedFixCompleteness
  UntypedCaseCompleteness.

From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".

Module C := TypingCertificates.

Section Global.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation body := (Untyped.step declarations universes).
Local Abbreviation exec := (orec_returns body).

(** ** Typing shapes of the saturated nodes *)

Lemma ind_sorted {Γ ind ui args T} : typing Σ Γ (tInd ind ui args) T -> ∑ s, typing Σ Γ (tInd ind ui args) (tSort s).
Proof. intro h. depind h; [eexists; econstructor; eassumption|eauto]. Qed.

Lemma construct_at_ind {Γ i k u args T} :
  typing Σ Γ (tConstruct i k u args) T -> ∑ v params, typing Σ Γ (tConstruct i k u args) (tInd i v params).
Proof. intro h. depind h; [do 2 eexists; eapply type_Construct; eassumption|eauto]. Qed.

Lemma ind_not_product Γ t i u args na sA sB A B :
  typing Σ Γ t (tInd i u args) -> typing Σ Γ t (tProd na sA sB A B) -> False.
Proof.
  intros hI hP.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hI) as [r hI'].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hP) as [r' hP'].
  destruct (property1_ind_left hInj _ Conv _ _ _ _ _ _ _ (C.dn_whnf_ind _ _ _ _ _) (C.dn_whnf_prod _ _ _ _ _ _ _) hI' hP'
    (ComputationalSoundness.typing_types_comparison wfΣ hI hP hI')) as (? & ? & ? & ? & shape & _).
  discriminate shape.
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

Lemma ind_complete bound (ih : forall child, task_size child < bound -> @task_progress cf gc Σ declarations child)
  Γ ind ui args Y TX TY mdecl idecl :
  declared_inductive Σ ind mdecl idecl ->
  typing Σ Γ (tInd ind ui args) TX -> typing Σ Γ Y TY -> C.whnf Σ Γ Y ->
  All (fun x => ∑ A nA s m, C.deep_normal Σ Γ x m A nA s × nf_size m < bound) args ->
  exists answer,
    exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans (tInd ind ui args)) (trans Y)) (Some answer) /\
    ((∑ ui' args', (Y = tInd ind ui' args') × cmp_universe_instance (compare_universe Σ Conv) ui ui' ×
       cumul_ctx_inst (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A) Γ args args'
         (List.rev (ind_telescope mdecl idecl ui))) -> answer = true).
Proof.
  intros declared typedX typedY normalY certs.
  pose proof (plainY := whnf_trans_plain _ _ normalY).
  destruct (inversion_tInd (wfΣ := wfΣ) typedX) as [mdecl' [idecl' [wfΓ [declared' [consistent walkL]]]]].
  destruct (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) declared')
    (declared_inductive_to_gen (wfΣ := wfΣ) declared)) as [<- <-].
  (* The completeness premise forces the shape of the translated right operand. *)
  assert (shapeY : (∑ ui' args', (Y = tInd ind ui' args') × cmp_universe_instance (compare_universe Σ Conv) ui ui' ×
      cumul_ctx_inst (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A) Γ args args' (List.rev (ind_telescope mdecl idecl ui))) ->
    ∑ ui' args', (Y = tInd ind ui' args') × (trans Y = T.mkApps (T.tInd ind ui') (map trans args')) × (#|args| = #|args'|) ×
      cmp_universe_instance (compare_universe Σ Conv) ui ui' ×
      All2 (fun x y => ∑ A, cumulSpec0 typing Σ (Γ ,,, []) Conv (lift0 #|@nil context_decl| x) (lift0 #|@nil context_decl| y) A)
        args args').
  { intros (ui' & args' & -> & inst & walk). exists ui', args'. split; [reflexivity|]. split; [reflexivity|].
    pose proof (pairs := cumul_ctx_inst_pairs _ _ _ _ _ walk).
    split; [exact (All2_length pairs)|split; [exact inst|]].
    eapply All2_impl; [exact pairs|]. intros x y [A c]. exists A. cbn [List.length]. rewrite !lift0_id. exact c. }
  unfold Untyped.neutral_step. destruct (template_partial_shortcut _ _); cbv beta iota.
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
    + destruct (universes.(template_instance_compare) ui ui') as [[|]|] eqn:inst.
      * exists true. split; [unfold Untyped.pure; apply returns_ret|reflexivity].
      * exists false. split; [unfold Untyped.pure; apply returns_ret|].
        intro premise. destruct (shapeY premise) as (ui2 & args' & _ & e & len & cmp & _). exfalso.
        destruct args'; [|cbn in len; discriminate len]. cbn in e.
        assert (e' : ui' = ui2) by congruence. subst ui2.
        rewrite (instance_complete _ _ cmp) in inst. discriminate inst.
      * rewrite template_constraint_instance_eqb in inst. discriminate inst.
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
        cumul_ctx_inst (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A) Γ (a :: args) args' (List.rev (ind_telescope mdecl idecl ui))) ->
      ∑ ui' args', (Y = tInd ind ui' args') × (g = T.tInd ind ui') × (ys = map trans args') × (#|a :: args| = #|args'|) ×
        cmp_universe_instance (compare_universe Σ Conv) ui ui' ×
        All2 (fun x y => ∑ A, cumulSpec0 typing Σ (Γ ,,, []) Conv (lift0 #|@nil context_decl| x) (lift0 #|@nil context_decl| y) A)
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
    match goal with |- context [template_instance_compare _ ui ?b] => rename b into ui' end.
    destruct (eqb_spec ind ind') as [<-|neq]; cbv beta iota.
    2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
        intro premise. destruct (shapeG premise) as (ui2 & args' & _ & e & _). injection e as e _. exact (False_ind _ (neq (eq_sym e))). }
    destruct (universes.(template_instance_compare) ui ui') as [[|]|] eqn:inst; cbv beta iota.
    3:{ rewrite template_constraint_instance_eqb in inst. discriminate inst. }
    2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
        intro premise. destruct (shapeG premise) as (ui2 & args' & _ & e & _ & _ & cmp & _). injection e as <-.
        rewrite (instance_complete _ _ cmp) in inst. discriminate inst. }
    (* Same inductive and instance: the arguments are compared as values. *)
    apply template_constraint_instance_accepts in inst.
    destruct (template_trans_inductive_inv wfΣ hInj typedY ltac:(rewrite eY; reflexivity)) as [args' [-> eargs]].
    destruct (inversion_tInd (wfΣ := wfΣ) typedY) as [mdecl2 [idecl2 [_ [declared2 [consistent' walkR]]]]].
    destruct (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) declared2)
      (declared_inductive_to_gen (wfΣ := wfΣ) declared)) as [<- <-].
    pose proof (look := declared_minductive_to_gen (wfΣ := wfΣ) (proj1 declared)).
    pose proof (walkR' := ctx_inst_instances (wfΣ := wfΣ) look consistent' consistent
      (cmp_instance_sym _ _ inst) wfΓ (conv_boundary_ind_telescope_decl (wfΣ := wfΣ) declared) walkR).
    destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared consistent) as [hw _].
    assert (hw' : wf_local Σ (Γ ,,, [] ,,, List.rev (List.rev (ind_telescope mdecl idecl ui))))
      by (rewrite List.rev_involutive; exact hw).
    destruct (telescope_walk wfΣ hInj hNorm hComparison bound ih Γ [] wfΓ (List.rev (ind_telescope mdecl idecl ui))
      [] [] [] (a :: args) args' hw' (conv_subslet2_nil Γ)
      ltac:(rewrite subst_telescope_empty; exact walkL) ltac:(rewrite subst_telescope_empty; exact walkR') certs)
      as [answer [walk correct]].
    exists answer. rewrite <- eargs. split; [exact walk|].
    intro premise. destruct (shapeG premise) as (ui2 & args2 & e & _ & _ & _ & _ & pairs).
    injection e as _ <-. exact (correct pairs).
Qed.

(** ** Constructor nodes *)

Lemma construct_complete bound (ih : forall child, task_size child < bound -> @task_progress cf gc Σ declarations child)
  Γ i k ui args Y TX TY :
  typing Σ Γ (tConstruct i k ui args) TX -> typing Σ Γ Y TY -> C.whnf Σ Γ Y ->
  All (fun x => ∑ A nA s m, C.deep_normal Σ Γ x m A nA s × nf_size m < bound) args ->
  exists answer,
    exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans (tConstruct i k ui args)) (trans Y)) (Some answer) /\
    ((∑ ui' args', (Y = tConstruct i k ui' args') × cmp_universe_instance (compare_universe Σ Conv) ui ui' ×
       All2 (fun x y => ∑ A, cumulSpec0 typing Σ Γ Conv x y A) args args') -> answer = true).
Proof.
  intros typedX typedY normalY certs.
  pose proof (plainY := whnf_trans_plain _ _ normalY).
  destruct (inversion_tConstruct (wfΣ := wfΣ) typedX) as [mdecl [idecl [cdecl [wfΓ [declared [consistent walkL]]]]]].
  assert (shapeY : (∑ ui' args', (Y = tConstruct i k ui' args') × cmp_universe_instance (compare_universe Σ Conv) ui ui' ×
      All2 (fun x y => ∑ A, cumulSpec0 typing Σ Γ Conv x y A) args args') ->
    ∑ ui' args', (Y = tConstruct i k ui' args') × (trans Y = T.mkApps (T.tConstruct i k ui') (map trans args')) ×
      (#|args| = #|args'|) × cmp_universe_instance (compare_universe Σ Conv) ui ui' ×
      All2 (fun x y => ∑ A, cumulSpec0 typing Σ (Γ ,,, []) Conv (lift0 #|@nil context_decl| x) (lift0 #|@nil context_decl| y) A)
        args args').
  { intros (ui' & args' & -> & inst & pairs). exists ui', args'. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (All2_length pairs)|split; [exact inst|]].
    eapply All2_impl; [exact pairs|]. intros x y [A c]. exists A. cbn [List.length]. rewrite !lift0_id. exact c. }
  unfold Untyped.neutral_step. destruct (template_partial_shortcut _ _); cbv beta iota.
  { exists true. split; [apply returns_ret|reflexivity]. }
  rewrite trans_construct_shape.
  destruct args as [|a args]; cbn [map T.mkApps].
  - (* A bare constructor. *)
    destruct (trans Y) eqn:eY; cbv beta iota.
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
    destruct (universes.(template_instance_compare) ui ui') as [[|]|] eqn:inst.
    + exists true. split; [unfold Untyped.pure; apply returns_ret|reflexivity].
    + exists false. split; [unfold Untyped.pure; apply returns_ret|].
      intro premise. destruct (shapeY premise) as (ui2 & args' & _ & e & len & cmp & _). exfalso.
      destruct args'; [|cbn in len; discriminate len]. cbn in e.
      assert (e' : ui' = ui2) by congruence. subst ui2.
      rewrite (instance_complete _ _ cmp) in inst. discriminate inst.
    + rewrite template_constraint_instance_eqb in inst. discriminate inst.
  - (* An applied constructor. *)
    destruct (trans Y) eqn:eY; cbv beta iota.
    all: try (cbn in plainY; discriminate plainY).
    all: try (exists false; split; [unfold Untyped.pure; apply returns_ret|];
      intro premise; destruct (shapeY premise) as (ui' & args' & _ & e & len & _); exfalso;
      destruct args'; [cbn in len; discriminate len|cbn in e; congruence]).
    match type of eY with _ = T.tApp ?h ?l => rename h into g; rename l into ys end.
    assert (shapeG : (∑ ui' args', (Y = tConstruct i k ui' args') × cmp_universe_instance (compare_universe Σ Conv) ui ui' ×
        All2 (fun x y => ∑ A, cumulSpec0 typing Σ Γ Conv x y A) (a :: args) args') ->
      ∑ ui' args', (Y = tConstruct i k ui' args') × (g = T.tConstruct i k ui') × (ys = map trans args') ×
        (#|a :: args| = #|args'|) × cmp_universe_instance (compare_universe Σ Conv) ui ui' ×
        All2 (fun x y => ∑ A, cumulSpec0 typing Σ (Γ ,,, []) Conv (lift0 #|@nil context_decl| x) (lift0 #|@nil context_decl| y) A)
          (a :: args) args').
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
    match goal with |- context [template_instance_compare _ ui ?b] => rename b into ui' end.
    destruct (eqb_spec i ind') as [<-|neq]; cbv beta iota.
    2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
        intro premise. destruct (shapeG premise) as (ui2 & args' & _ & e & _). exfalso. apply neq. congruence. }
    destruct (Nat.eqb_spec k k') as [<-|neq]; cbv beta iota.
    2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
        intro premise. destruct (shapeG premise) as (ui2 & args' & _ & e & _). exfalso. apply neq. congruence. }
    destruct (universes.(template_instance_compare) ui ui') as [[|]|] eqn:inst; cbv beta iota.
    3:{ rewrite template_constraint_instance_eqb in inst. discriminate inst. }
    2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
        intro premise. destruct (shapeG premise) as (ui2 & args' & _ & e & _ & _ & cmp & _).
        assert (e' : ui' = ui2) by congruence. subst ui2.
        rewrite (instance_complete _ _ cmp) in inst. discriminate inst. }
    apply template_constraint_instance_accepts in inst.
    destruct (template_trans_constructor_inv wfΣ hInj typedY ltac:(rewrite eY; reflexivity)) as [args' [-> eargs]].
    destruct (inversion_tConstruct (wfΣ := wfΣ) typedY) as [mdecl2 [idecl2 [cdecl2 [_ [declared2 [consistent' walkR]]]]]].
    destruct (declared_constructor_inj (declared_constructor_to_gen (wfΣ := wfΣ) declared2)
      (declared_constructor_to_gen (wfΣ := wfΣ) declared)) as [<- [<- ->]].
    pose proof (look := declared_minductive_to_gen (wfΣ := wfΣ) (proj1 (proj1 declared))).
    unfold cstr_telescope in walkR. rewrite <- subst_instance_app_ctx in walkR.
    pose proof (walkR' := ctx_inst_instances (wfΣ := wfΣ) look consistent' consistent
      (cmp_instance_sym _ _ inst) wfΓ (conv_boundary_cstr_telescope_decl (wfΣ := wfΣ) declared) walkR).
    rewrite subst_instance_app_ctx in walkR'.
    pose proof (hw := conv_boundary_cstr_telescope (wfΣ := wfΣ) wfΓ declared consistent).
    assert (hw' : wf_local Σ (Γ ,,, [] ,,, List.rev (List.rev (cstr_telescope i mdecl cdecl ui))))
      by (rewrite List.rev_involutive; exact hw).
    destruct (telescope_walk wfΣ hInj hNorm hComparison bound ih Γ [] wfΓ (List.rev (cstr_telescope i mdecl cdecl ui))
      [] [] [] (a :: args) args' hw' (conv_subslet2_nil Γ)
      ltac:(rewrite subst_telescope_empty; exact walkL) ltac:(rewrite subst_telescope_empty; exact walkR') certs)
      as [answer [walk correct]].
    exists answer. rewrite <- eargs. split; [exact walk|].
    intro premise. destruct (shapeG premise) as (ui2 & args2 & e & _ & _ & _ & _ & pairs).
    injection e as _ <-. exact (correct pairs).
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
  cumulSpec0 typing Σ i.(hi_Γ) Conv i.(hi_A) H (tSort i.(hi_s)) ->
  typing Σ i.(hi_Γ) H (tSort i.(hi_s)) -> C.whnf Σ i.(hi_Γ) H ->
  ∑ n nH s, C.deep_normal_whnf Σ i.(hi_Γ) i.(hi_t) n H nH s × (nf_size n = nf_size i.(hi_n)) × (Sort.is_sprop s = false).
Proof.
  intros convH sortedH normalH.
  pose proof (left := i.(hi_left)). pose proof (stop := i.(hi_whnf)).
  pose proof (sprop := i.(hi_sprop)). pose proof (red := i.(hi_red)). pose proof (cert0 := i.(hi_cert0)).
  pose proof (leftH := type_Cumul _ _ _ _ _ _ left sortedH convH).
  destruct (@C.deep_type_normalization_in cf gc Σ hNorm _ _ _ _ leftH sortedH) as [nH [m certF]].
  pose proof (happ := joint_steps_certified_neutral_app wfΣ hNorm hInj hComparison).
  pose proof (sizes := normal_form_eqb_size _ _ _
    (comparison_complete_observe wfΣ hNorm hInj happ convH red cert0 certF)).
  unfold C.deep_normal in certF. depelim certF.
  all: try (exfalso; match goal with h : C.certified_derivation _ (C.nj_type _ _ _ _) |- _ =>
    rewrite (sort_sprop_agree wfΣ hInj _ _ _ _ sortedH (C.deep_type_has_type Σ _ _ _ _ h)) in sprop;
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
  (∥ cumulSpec0 typing Σ i.(hi_Γ) Conv i.(hi_t) i.(hi_u) i.(hi_A) ∥ -> answer = true) ->
  head_answer i (Untyped.neutral (trans_local i.(hi_Γ)) (trans i.(hi_t)) (trans i.(hi_u))).
Proof.
  intros e c. exists answer. split; [exact (exec_neutral _ _ _ _ (neutral_graph _ _ _ _ e))|exact c].
Qed.

Lemma top_ind_complete i H ind ui args : i.(hi_t) = tInd ind ui args -> neutral_case_goal (Σ := Σ) (declarations := declarations) i H.
Proof.
  intros et plain convH sortedH normalH nonrecord.
  pose proof (left := i.(hi_left)). pose proof (right := i.(hi_right)). pose proof (stop' := i.(hi_whnf')).
  pose proof (ih := i.(hi_ih)).
  destruct (top_node i H convH sortedH normalH) as (n & nH & s & node & sizes & relevant).
  rewrite et in left, node |- *.
  destruct (ind_sorted left) as [r sortedT].
  unfold C.deep_normal_whnf in node. depelim node.
  all: try (exfalso; match goal with h : C.certified_derivation _ (C.nj_neutral _ _ _ _ _) |- _ =>
    pose proof (q := whne_shape _ _ (normal_derivation_neutral_whne wfΣ h)); discriminate q end).
  all: try (exfalso; match goal with h : typing _ _ (tInd _ _ _) (tProd _ _ _ _ _) |- _ =>
    exact (sorted_not_at_product wfΣ hInj _ _ _ _ _ _ _ _ _ sortedT h ltac:(eassumption)) end).
  all: try (exfalso; match goal with h : typing _ _ (tInd _ _ _) (tInd _ _ _) |- _ =>
    exact (sorted_not_at_ind wfΣ hInj _ _ _ _ _ _ sortedT h) end).
  all: try refute_cofix_spine.
  match goal with h : C.certified_derivation _ (C.nj_args _ _ _ _) |- _ =>
    pose proof (certs := args_certificates _ h _ _ _ _ eq_refl) end.
  match goal with h : declared_inductive _ _ _ _ |- _ => rename h into declared end.
  cbn [nf_size] in sizes.
  assert (bounded : All (fun x => ∑ A nA s0 m, C.deep_normal Σ i.(hi_Γ) x m A nA s0 × nf_size m < nf_size i.(hi_n)) args).
  { eapply All_impl; [exact certs|]. intros x (A & nA & s0 & m & cx & lt). exists A, nA, s0, m. split; [exact cx|lia]. }
  destruct (ind_complete (nf_size i.(hi_n)) ih _ ind ui args _ _ _ _ _ declared left right stop' bounded)
    as [answer [execI correct]].
  rewrite <- et. apply (head_answer_of_step i answer); [rewrite et; exact execI|].
  intros [converted]. rewrite et in converted. apply correct.
  pose proof (convS := conversion_retype wfΣ converted sortedT).
  destruct (cumul_typing wfΣ _ _ _ _ _ convS) as [_ typedU].
  destruct (property1_ind_left hInj _ Conv ind ui args _ r r r (C.dn_whnf_ind _ _ _ _ _) stop' sortedT typedU convS)
    as (ui' & args' & mdecl' & idecl' & -> & declared' & _ & _ & cmp & walk).
  destruct (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) declared')
    (declared_inductive_to_gen (wfΣ := wfΣ) declared)) as [<- <-].
  exists ui', args'. split; [reflexivity|split; [exact cmp|exact walk]].
Qed.

Lemma top_construct_complete i H ind k ui args :
  i.(hi_t) = tConstruct ind k ui args -> neutral_case_goal (Σ := Σ) (declarations := declarations) i H.
Proof.
  intros et plain convH sortedH normalH nonrecord.
  pose proof (left := i.(hi_left)). pose proof (right := i.(hi_right)). pose proof (stop' := i.(hi_whnf')).
  pose proof (ih := i.(hi_ih)). pose proof (comparable := i.(hi_comparable)). pose proof (sorted := i.(hi_sorted)).
  pose proof (wfΓ := typing_wf_local left).
  destruct (top_node i H convH sortedH normalH) as (n & nH & s & node & sizes & relevant).
  rewrite et in left, node |- *.
  (* The right operand is typed at [H]: two constructors are never both types. *)
  assert (typedU : typing Σ i.(hi_Γ) i.(hi_u) H).
  { destruct comparable as [[s1 convA]|[s0 [s0' [eA eA2]]]].
    - refine (type_Cumul _ _ _ _ _ _ right sortedH _).
      eapply cumul_Trans; [exact (wf_local_closed_context (wfΣ := wfΣ) wfΓ)|
        exact (cumul_Sym _ _ _ _ _ _ _ (conversion_retype wfΣ convA sorted))|exact convH].
    - exfalso. rewrite eA in left. destruct (construct_at_ind left) as [v [params atInd]].
      exact (sorted_not_at_ind wfΣ hInj _ _ _ _ _ _ left atInd). }
  pose proof (leftH := type_Cumul _ _ _ _ _ _ left sortedH convH).
  (* The node of the left operand. *)
  unfold C.deep_normal_whnf in node. depelim node.
  all: try (exfalso; match goal with h : C.certified_derivation _ (C.nj_neutral _ _ _ _ _) |- _ =>
    pose proof (q := whne_shape _ _ (normal_derivation_neutral_whne wfΣ h)); discriminate q end).
  all: try (exfalso; match goal with h : typing _ _ (tConstruct _ _ _ _) (tProd _ _ _ _ _) |- _ =>
    destruct (construct_at_ind h) as [v [params atInd]];
    exact (ind_not_product _ _ _ _ _ _ _ _ _ _ atInd h) end).
  (* The record node: [H] is an eta record. *)
  all: try (exfalso; match goal with hd : declared_constructor _ (_, 0) _ _ _, heta : eta_record _ = true |- _ =>
    rewrite (nonrecord _ _ _ _ _ eq_refl (proj1 hd)) in heta; discriminate heta end).
  all: try refute_cofix_spine.
  match goal with h : C.certified_derivation _ (C.nj_args _ _ _ _) |- _ => rename h into certArgsL end.
  match goal with h : declared_constructor _ _ _ _ _ |- _ => rename h into declared end.
  match goal with h : typing _ _ (tConstruct _ _ _ _) (tInd _ _ _) |- _ => rename h into atIndL end.
  pose proof (certs := args_certificates _ certArgsL _ _ _ _ eq_refl).
  cbn [nf_size] in sizes.
  assert (bounded : All (fun x => ∑ A nA s0 m, C.deep_normal Σ i.(hi_Γ) x m A nA s0 × nf_size m < nf_size i.(hi_n)) args).
  { eapply All_impl; [exact certs|]. intros x (A & nA & s0 & m & cx & lt). exists A, nA, s0, m. split; [exact cx|lia]. }
  destruct (construct_complete (nf_size i.(hi_n)) ih _ ind k ui args _ _ _ left right stop' bounded)
    as [answer [execC correct]].
  rewrite <- et. apply (head_answer_of_step i answer); [rewrite et; exact execC|].
  intros [converted]. rewrite et in converted. apply correct.
  pose proof (convH' := conversion_retype wfΣ converted atIndL).
  (* The left node as a normal certificate, compared with a fresh certificate of the right operand. *)
  match type of sortedH with typing _ _ ?T _ => set (H := T) in * end.
  match type of certArgsL with C.certified_derivation _ (C.nj_args _ _ _ ?na) =>
  match goal with hT : C.certified_derivation _ (C.nj_type_whnf _ H ?nI ?sI) |- _ =>
  pose proof (sortedS := C.deep_type_has_type Σ _ _ _ _ (deep_type_whnf_to_type Σ _ _ _ _ normalH hT));
  assert (certL : C.deep_normal Σ i.(hi_Γ) (tConstruct ind k ui args) (nfConstruct ind k (normal_instance ui) na) H nI sI) end end.
  { unfold C.deep_normal. eapply C.dn_normal_red with (t' := tConstruct ind k ui args) (A' := H).
    - eapply C.dn_red_type; [exact sortedS|apply C.dn_red_refl|exact normalH|exact (cumul_Refl _ _ _ _ _ _ sortedS)].
    - eapply C.dn_red_term; [exact sortedS|exact atIndL|apply C.dn_red_refl|apply C.dn_whnf_construct|
        exact (cumul_Refl _ _ _ _ _ _ atIndL)].
    - eapply C.dn_normal_construct; eassumption.
    - exact relevant. }
  destruct (@C.deep_type_normalization_in cf gc Σ hNorm _ _ _ _ typedU sortedH) as [nHU [mU certU]].
  pose proof (happ := joint_steps_certified_neutral_app wfΣ hNorm hInj hComparison).
  pose proof (forms := comparison_complete_observe wfΣ hNorm hInj happ (cumul_Refl _ _ _ _ _ _ sortedH) convH' certL certU).
  destruct (normal_form_eqb_construct_inv _ _ _ _ _ forms) as (uF & aF & -> & eqbInst & eqbArgs).
  (* The right node. *)
  unfold C.deep_normal in certU. depelim certU.
  all: try discriminate.
  match goal with h : C.certified_derivation _ (C.nj_red_type _ _ _ _) |- _ => depelim h end.
  match goal with h : C.certified_derivation _ (C.nj_red _ H _) |- _ =>
    pose proof (eH := whnf_whred_identity wfΣ hNorm hInj normalH h) end.
  subst.
  match goal with h : C.certified_derivation _ (C.nj_red_term _ _ _ _ _) |- _ => depelim h end.
  match goal with h : C.certified_derivation _ (C.nj_red _ (hi_u i) _) |- _ =>
    pose proof (eU := whnf_whred_identity wfΣ hNorm hInj stop' h) end.
  subst.
  match goal with h : C.certified_derivation _ (C.nj_normal_whnf _ _ _ _ _ _) |- _ => depelim h end.
  all: try discriminate.
  all: try (exfalso; match goal with h : C.certified_derivation _ (C.nj_neutral _ _ _ _ _) |- _ =>
    pose proof (q := normal_derivation_neutral_nf Σ _ h); cbn in q; discriminate q end).
  all: try (exfalso; match goal with hd : declared_constructor _ (_, 0) _ _ _, heta : eta_record _ = true |- _ =>
    rewrite (nonrecord _ _ _ _ _ eq_refl (proj1 hd)) in heta; discriminate heta end).
  match goal with h : C.certified_derivation _ (C.nj_args _ _ _ _) |- _ => rename h into certArgsR end.
  match goal with h : nfConstruct _ _ _ _ = nfConstruct _ _ _ _ |- _ => injection h as ek eInst eArgs end.
  subst.
  match goal with h : _ = tConstruct _ _ ?u ?a |- _ => exists u, a; split; [exact h|] end.
  split.
  { match goal with |- cmp_universe_instance _ ui ?v => change (cmp_universe_instance (eq_universe Σ) ui v) end.
    exact (proj1 (normal_instance_eqb_spec _ _ _) eqbInst). }
  pose proof (pairs := deep_args_sound_pairwise Σ _ _ _ _ _ _ _ _ certArgsL certArgsR eqbArgs
    (normal_derivation_comparison_sound wfΣ _ certArgsL)).
  destruct (inversion_tConstruct (wfΣ := wfΣ) left) as [? [? [? [_ [_ [_ walkL]]]]]].
  pose proof (typed := ctx_inst_typed _ _ _ walkL).
  eapply All2_impl; [exact (All2_All_mix_left typed pairs)|].
  intros a b [[A ta] pair]. exists A.
  exact (normal_sound_arg_pair_sound _ _ _ _ _ (normal_ctx_bridge_refl wfΓ) pair ta).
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
  (gapC : forall i H Δ extra ind ui params mdecl idecl cdecl,
    (∑ mfix idx args, i.(hi_t) = mkApps (tCoFix mfix idx) args) -> Δ <> [] -> wf_local Σ (i.(hi_Γ) ,,, Δ) ->
    declared_constructor Σ (ind, 0) mdecl idecl cdecl -> eta_record idecl = true ->
    typing Σ (i.(hi_Γ) ,,, Δ) (mkApps (lift0 #|Δ| i.(hi_t)) extra) (tInd ind ui params) ->
    neutral_case_goal (Σ := Σ) (declarations := declarations) i H)
  i H mfix idx args : i.(hi_t) = mkApps (tCoFix mfix idx) args ->
  neutral_case_goal (Σ := Σ) (declarations := declarations) i H.
Proof.
  intros et plain convH sortedH normalH nonrecord.
  pose proof (left := i.(hi_left)). pose proof (right := i.(hi_right)).
  pose proof (sorted := i.(hi_sorted)). pose proof (stop' := i.(hi_whnf')).
  pose proof (ih := i.(hi_ih)). pose proof (comparable := i.(hi_comparable)).
  pose proof (sprop := i.(hi_sprop)). pose proof (red := i.(hi_red)). pose proof (cert0 := i.(hi_cert0)).
  pose proof (leftH := type_Cumul _ _ _ _ _ _ left sortedH convH).
  destruct (@C.deep_type_normalization_in cf gc Σ hNorm _ _ _ _ leftH sortedH) as [nH [m certF]].
  pose proof (happ := joint_steps_certified_neutral_app wfΣ hNorm hInj hComparison).
  pose proof (sizes := normal_form_eqb_size _ _ _
    (comparison_complete_observe wfΣ hNorm hInj happ convH red cert0 certF)).
  assert (typedY : typing Σ (i.(hi_Γ) ,,, []) (mkApps (lift0 #|@nil context_decl| i.(hi_u)) []) H +
    (∑ s0, cumulSpec0 typing Σ (i.(hi_Γ) ,,, []) Conv H (tSort s0) (tSort i.(hi_s)))).
  { destruct comparable as [[s1 convA]|[s0 [s0' [eA eA2]]]].
    - left. apply (cast_top (fun x => typing Σ (i.(hi_Γ) ,,, []) x H)).
      refine (type_Cumul _ _ _ _ _ _ right sortedH _).
      eapply cumul_Trans; [exact (wf_local_closed_context (wfΣ := wfΣ) (typing_wf_local left))|
        exact (cumul_Sym _ _ _ _ _ _ _ (conversion_retype wfΣ convA sorted))|exact convH].
    - right. exists s0. rewrite eA in convH. exact (cumul_Sym _ _ _ _ _ _ _ convH). }
  assert (transfer0 : ∥ cumulSpec0 typing Σ i.(hi_Γ) Conv i.(hi_t) i.(hi_u) i.(hi_A) ∥ ->
    ∥ cumulSpec0 typing Σ (i.(hi_Γ) ,,, []) Conv (mkApps (lift0 #|@nil context_decl| i.(hi_t)) [])
        (mkApps (lift0 #|@nil context_decl| i.(hi_u)) []) H ∥).
  { intros [converted]. apply sq.
    apply (cast_top (fun x => cumulSpec0 typing Σ (i.(hi_Γ) ,,, []) Conv x (mkApps (lift0 #|@nil context_decl| i.(hi_u)) []) H)).
    apply (cast_top (fun y => cumulSpec0 typing Σ (i.(hi_Γ) ,,, []) Conv i.(hi_t) y H)).
    exact (conversion_retype wfΣ converted leftH). }
  destruct (eta_descent wfΣ hInj hNorm hComparison translated (nf_size i.(hi_n)) _ _ _ i.(hi_A)
    (S (nf_size m)) m (Nat.lt_succ_diag_r _) [] [] H nH _ sprop
    (typing_wf_local left)
    (inr (mfix; idx; args; et))
    (cast_top (fun x => C.deep_normal Σ (i.(hi_Γ) ,,, []) x m H nH _) _ certF)
    ltac:(lia)
    (cast_top (fun x => C.whnf Σ (i.(hi_Γ) ,,, []) x) _ stop')
    (cast_top (fun x => isLambda x = false) _ (plain_not_lambda _ _ plain))
    typedY
    (fun _ => (normalH, nonrecord)) transfer0)
    as [Δ extra idxC ndsC nargsC T nT sN wfΔ relevant _ node (iT & uT & paramsT & eT) small normalR typedR transfer
       |Δ extra nb T sN wfΔ certB small transfer
       |Δ extra ind ui params mdecl idecl cdecl nonempty wfΔ declared record typedR].
  2:{ exfalso. rewrite et, cofix_spine_lift in certB.
      exact (whne_not_mkApps_cofix _ _ _ _ (normal_derivation_neutral_whne wfΣ certB)). }
  2:{ exact (gapC i H Δ extra ind ui params mdecl idecl cdecl (mfix; idx; args; et) nonempty wfΔ declared record typedR
        plain convH sortedH normalH nonrecord). }
  (* The cofixpoint bottom. *)
  subst T.
  rewrite et, cofix_spine_lift in node.
  change (map (map_def (lift0 #|Δ|) (lift #|Δ| (#|mfix| + 0))) mfix) with (lift_mfix #|Δ| mfix) in node.
  destruct (cofix_node_certificates _ _ _ _ _ _ _ _ node)
    as (mfixL & argsL & eL & argCerts & defCerts).
  destruct (mkApps_notApp_inj (tCoFix (lift_mfix #|Δ| mfix) idx) (tCoFix mfixL idxC) _ _ eq_refl eq_refl eL) as [eHead eArgs].
  injection eHead as eM eI. subst mfixL idxC argsL.
  cbn [nf_size] in small.
  destruct (All_app argCerts) as [argCerts' _].
  pose proof (argCerts'' := All_impl argCerts' (fun a c => spine_certificate_weaken _ (S (nf_size nargsC)) (nf_size i.(hi_n)) a ltac:(lia) c)).
  pose proof (defCerts' := All_impl defCerts (fun d c => definition_certificate_weaken _ _ (nf_size ndsC) (nf_size i.(hi_n)) d ltac:(lia) c)).
  assert (typedX : typing Σ i.(hi_Γ) (mkApps (tCoFix mfix idx) args) i.(hi_A)) by (rewrite <- et; exact left).
  destruct (cofix_shape_complete wfΣ hInj hNorm hComparison translated (nf_size i.(hi_n)) ih i.(hi_Γ) Δ mfix idx args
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
  destruct (cumul_typing wfΣ _ _ _ _ _ convExp) as [typedL _].
  assert (certL : C.deep_normal Σ (i.(hi_Γ) ,,, Δ)
    (mkApps (tCoFix (lift_mfix #|Δ| mfix) idx) (map (map_annot_k (lift #|Δ|) 0) args ++ extra))
    (nfCoFix idx ndsC nargsC) (tInd iT uT paramsT) nT sN).
  { eapply C.dn_normal_red.
    - eapply C.dn_red_type; [exact sortedT|apply C.dn_red_refl|exact whnfT|exact (cumul_Refl _ _ _ _ _ _ sortedT)].
    - eapply C.dn_red_term; [exact sortedT|exact typedL|apply C.dn_red_refl|apply C.dn_whnf_cofix_app|
        exact (cumul_Refl _ _ _ _ _ _ typedL)].
    - exact node.
    - exact relevant. }
  destruct (@C.deep_type_normalization_in cf gc Σ hNorm _ _ _ _ typedR sortedT) as [nTU [mU certU]].
  pose proof (forms := comparison_complete_observe wfΣ hNorm hInj happ (cumul_Refl _ _ _ _ _ _ sortedT) convExp certL certU).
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
  exact (hComparison.(comparison_neutral_injectivity) _ _ _ _ positive ltac:(apply doh_cofix) opaqueR convExp).
Qed.

(** ** Assembly *)

Definition tops_from_gaps
  (gapC : forall i H Δ extra ind ui params mdecl idecl cdecl,
    (∑ mfix idx args, i.(hi_t) = mkApps (tCoFix mfix idx) args) -> Δ <> [] -> wf_local Σ (i.(hi_Γ) ,,, Δ) ->
    declared_constructor Σ (ind, 0) mdecl idecl cdecl -> eta_record idecl = true ->
    typing Σ (i.(hi_Γ) ,,, Δ) (mkApps (lift0 #|Δ| i.(hi_t)) extra) (tInd ind ui params) ->
    neutral_case_goal (Σ := Σ) (declarations := declarations) i H)
  (gap : forall i H Δ extra ind ui params mdecl idecl cdecl,
    C.whne Σ i.(hi_Γ) i.(hi_t) -> Δ <> [] -> wf_local Σ (i.(hi_Γ) ,,, Δ) ->
    declared_constructor Σ (ind, 0) mdecl idecl cdecl -> eta_record idecl = true ->
    typing Σ (i.(hi_Γ) ,,, Δ) (mkApps (lift0 #|Δ| i.(hi_t)) extra) (tInd ind ui params) ->
    neutral_case_goal (Σ := Σ) (declarations := declarations) i H) :
  untyped_neutral_top_obligations (Σ := Σ) (declarations := declarations) :=
  {| top_ind := top_ind_complete; top_construct := top_construct_complete; top_cofix := top_cofix_complete gapC; top_record_gap := gap |}.

(** Completeness of the untyped checker, modulo the eta-record gap: two
    operands whose eta descent ends at an eta record under products are
    declaratively convertible but compared structurally by the checker. *)
Theorem untyped_complete_from_gaps
  (gapC : forall i H Δ extra ind ui params mdecl idecl cdecl,
    (∑ mfix idx args, i.(hi_t) = mkApps (tCoFix mfix idx) args) -> Δ <> [] -> wf_local Σ (i.(hi_Γ) ,,, Δ) ->
    declared_constructor Σ (ind, 0) mdecl idecl cdecl -> eta_record idecl = true ->
    typing Σ (i.(hi_Γ) ,,, Δ) (mkApps (lift0 #|Δ| i.(hi_t)) extra) (tInd ind ui params) ->
    neutral_case_goal (Σ := Σ) (declarations := declarations) i H)
  (gap : forall i H Δ extra ind ui params mdecl idecl cdecl,
    C.whne Σ i.(hi_Γ) i.(hi_t) -> Δ <> [] -> wf_local Σ (i.(hi_Γ) ,,, Δ) ->
    declared_constructor Σ (ind, 0) mdecl idecl cdecl -> eta_record idecl = true ->
    typing Σ (i.(hi_Γ) ,,, Δ) (mkApps (lift0 #|Δ| i.(hi_t)) extra) (tInd ind ui params) ->
    neutral_case_goal (Σ := Σ) (declarations := declarations) i H)
  Γ t u A s (left : typing Σ Γ t A) (right : typing Σ Γ u A) (sorted : typing Σ Γ A (tSort s)) :
  exists answer,
    hasdef (untyped_conversion declarations universes (trans_local Γ) (trans t) (trans u)) (Some answer) /\
    (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
  exact (untyped_complete_from_tops wfΣ hInj hNorm hComparison translated (tops_from_gaps gapC gap) Γ t u A s left right sorted).
Qed.

End Global.
