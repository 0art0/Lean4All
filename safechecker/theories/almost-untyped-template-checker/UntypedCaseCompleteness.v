From MetaRocq.SafeChecker Require Import TemplateConversionEnvironmentModel.
From MetaRocq.SafeChecker Require Import TemplateConversionTwoContexts.
(** * Completeness of the untyped checker on case heads

    A stuck case is compared by [Untyped.neutral_step] through
    [Untyped.case_step]: instance, parameters, indices and scrutinee as
    values, the return type under the left predicate context, then the
    branch bodies under the left branch contexts ([Untyped.case_branches]).
    The certificates of the sub-terms come from the [nj_neutral] certificate
    of the lifted case in the extended context and are brought back by
    strengthening; the right operand is typed in the left contexts by
    context conversion, exactly as in the soundness proof
    ([UntypedCaseAssembly]). *)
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
  PCUICNormalCertificateRename PCUICNormalSound PCUICComputationalNormalSound PCUICNormalComparisonSteps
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
  UntypedHeadCompleteness UntypedRecordCompleteness UntypedNeutralCompleteness UntypedFixCompleteness.
From MetaRocq.Template Require Ast AstUtils.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From MetaRocq.UntypedSafeChecker Require UntypedCaseBranchChain.

From MetaRocq.PCUIC.Conversion Require PCUICNormalCoreSize.

Set Default Goal Selector "!".

Module C := TypingCertificates.
Local Abbreviation nf_core_size := PCUICNormalCoreSize.nf_core_size.

(** ** Lifted cases *)

Definition lift_predicate k (p : predicate term) : predicate term := map_predicate_k id (lift k) 0 p.
Definition lift_branch k (b : branch term) : branch term := map_branch_k (lift k) id 0 b.

Lemma lift_tCase k ci p c brs :
  lift0 k (tCase ci p c brs) = tCase ci (lift_predicate k p) (lift0 k c) (map (lift_branch k) brs).
Proof. reflexivity. Qed.

Lemma lift_case_inv k W ci p c brs :
  lift0 k W = tCase ci p c brs ->
  ∑ p0 c0 brs0, (W = tCase ci p0 c0 brs0) × (p = lift_predicate k p0) × (c = lift0 k c0)
    × (brs = map (lift_branch k) brs0).
Proof.
  destruct W; try discriminate. cbn. intros [= <- <- <- <-].
  eexists _, _, _. repeat split.
Qed.

Lemma lift_predicate_rename k p : lift_predicate k p = rename_predicate (lift_renaming k 0) p.
Proof.
  unfold lift_predicate, map_predicate_k, map_predicate_shift. f_equal.
  - apply map_ext. intro. apply lift_rename.
  - apply map_ext. intro. apply lift_rename.
  - rewrite lift_rename. apply rename_ext. intro i. symmetry. apply shiftn_lift_renaming.
Qed.

Lemma lift_branch_rename k b : lift_branch k b = rename_branch (lift_renaming k 0) b.
Proof.
  unfold lift_branch, map_branch_k. try unfold rename_branch. unfold map_branch_shift. f_equal.
  rewrite lift_rename. apply rename_ext. intro i. symmetry. apply shiftn_lift_renaming.
Qed.

Lemma lift_predicate_fields k p :
  (lift_predicate k p).(pparams) = map (lift0 k) p.(pparams) /\
  (lift_predicate k p).(pindices) = map (lift0 k) p.(pindices) /\
  (lift_predicate k p).(puinst) = p.(puinst) /\
  (lift_predicate k p).(pcontext) = p.(pcontext) /\
  (lift_predicate k p).(psort) = p.(psort) /\
  (lift_predicate k p).(preturn) = lift k #|p.(pcontext)| p.(preturn).
Proof. cbn. rewrite Nat.add_0_r. repeat split. Qed.

(** ** Walking two lists with [Untyped.all_conv] *)

Section Lists.
Context {Σ : global_env_ext} {declarations : Ast.Env.global_declarations}.

Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Context {engine : untyped_execution declarations universes}.
Local Abbreviation body := (@execution_step declarations universes backend engine).
Local Abbreviation exec := (orec_returns body).

Lemma exec_conv_then_inv Γ' x y (k : unit -> Untyped.action bool) answer :
  exec (Untyped.and_then (Untyped.conv Γ' x y) k) (Some answer) ->
  exists b, exec (Untyped.conv Γ' x y) (Some b) /\ (b = true -> exec (k tt) (Some answer))
    /\ (b = false -> answer = false).
Proof.
  intro e. unfold Untyped.and_then, Untyped.conv in e. cbn [Untyped.bind] in e.
  depelim e. destruct value as [[|]|]; cbn [Untyped.bind] in e.
  - exists true. split; [econstructor; [eassumption|constructor]|]. split; [intros _; exact e|discriminate].
  - exists false. split; [econstructor; [eassumption|constructor]|]. split; [discriminate|].
    intros _. unfold Untyped.pure in e. depelim e. reflexivity.
  - depelim e.
Qed.

Lemma exec_all_conv_app Γ' xs : forall ys zs zs' answer, #|xs| = #|ys| ->
  exec (Untyped.all_conv Γ' (xs ++ zs) (ys ++ zs')) (Some answer) ->
  exists a, exec (Untyped.all_conv Γ' xs ys) (Some a) /\
    (a = true -> exec (Untyped.all_conv Γ' zs zs') (Some answer)) /\ (a = false -> answer = false).
Proof.
  induction xs as [|x xs ih]; intros [|y ys] zs zs' answer len e; try discriminate len.
  - exists true. split; [constructor|]. split; [intros _; exact e|discriminate].
  - cbn [app Untyped.all_conv] in e |- *.
    destruct (exec_conv_then_inv _ _ _ _ _ e) as [b [head [rest short]]].
    destruct b.
    + destruct (ih ys zs zs' answer ltac:(cbn in len; lia) (rest eq_refl)) as [a [tail [restA shortA]]].
      exists a. split; [|split; [exact restA|exact shortA]].
      unfold Untyped.and_then. exact (graph_bind _ _ _ _ head tail).
    + exists false. split; [|split; [discriminate|intros _; exact (short eq_refl)]].
      unfold Untyped.and_then. refine (graph_bind _ _ _ _ head _). cbv beta iota. unfold Untyped.pure. apply returns_ret.
Qed.

End Lists.

Lemma conv_ctx_inst_pairs cumul Γ xs ys Δ :
  conv_ctx_inst cumul Γ xs ys Δ -> All2 (fun x y => ∑ A, cumul Γ x y A) xs ys.
Proof.
  induction 1.
  - constructor.
  - constructor; [eexists; eassumption|assumption].
  - assumption.
Qed.

Lemma context_relevances_complete Γ Δ :
  eq_context_upto_names Γ Δ -> Untyped.context_relevances (map decl_name Γ) (map decl_name Δ) = true.
Proof.
  intro names. induction names; [reflexivity|]. depelim r;
    cbn [map Untyped.context_relevances lazy_forallb2];
    change (binder_relevance na = binder_relevance na') in e;
    cbn [decl_name vass vdef]; rewrite e, ReflectEq.eqb_refl; exact IHnames.
Qed.

Lemma ctx_inst_typed {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {Σ : global_env_ext} Γ xs Δ :
  ctx_inst (typing Σ) Γ xs Δ -> All (fun x => ∑ A, Σ ⨾ Γ ⊢ x : A) xs.
Proof.
  induction 1.
  - constructor.
  - constructor; [eexists; eassumption|assumption].
  - assumption.
Qed.

Section Case.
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

(** ** Soundness of executed value comparisons *)

Lemma exec_under {X} (tree : Untyped.action X) result :
  exec tree result ->
  returns_under declarations universes (sound_request (Σ := Σ) (declarations := declarations)) tree result.
Proof.
  induction 1.
  - constructor.
  - econstructor. eassumption.
  - econstructor; [|eassumption].
    eapply execution_sound. eassumption.
Qed.

Lemma all_conv_sound Γ xs ys :
  exec (Untyped.all_conv (trans_local Γ) (map trans xs) (map trans ys)) (Some true) ->
  All2 (untyped_convertible (Σ := Σ) Γ) xs ys.
Proof.
  intro e. apply (accepted_all2 (declarations := declarations)).
  exact (under_all_conv_true _ _ _ _ _ _ (exec_under _ _ e)).
Qed.

Lemma conv_sound Γ t u :
  exec (Untyped.conv (trans_local Γ) (trans t) (trans u)) (Some true) ->
  untyped_convertible (Σ := Σ) Γ t u.
Proof.
  intro e. apply (accepted_convertible (declarations := declarations)).
  exact (under_conv_true _ _ _ _ _ _ (exec_under _ _ e)).
Qed.

(** ** Relevant inductives are not in [SProp] *)

Lemma relevant_ind_sort {ind md id} u :
  declared_inductive Σ ind md id -> id.(ind_relevance) = Relevant ->
  Sort.is_sprop (id.(ind_sort)@[u]) = false.
Proof.
  intros hd hr. pose proof (h := ind_relevance_compat (on_declared_inductive (wfΣ := wfΣ) hd).2).
  rewrite hr in h. destruct id.(ind_sort); [discriminate h|reflexivity|reflexivity].
Qed.

(** ** Lifted case contexts *)

Lemma lift_case_predicate_context k {ind md id p} :
  declared_inductive Σ ind md id -> wf_predicate md id p ->
  lift_context k 0 (case_predicate_context ind md id p) = case_predicate_context ind md id (lift_predicate k p).
Proof.
  intros hd wfp. rewrite <- rename_context_lift_context, lift_predicate_rename.
  exact (rename_case_predicate_context (wfΣ := wfΣ) hd wfp).
Qed.

Lemma lift_case_branch_type k ci i md id p br cd :
  declared_constructor Σ (ci.(ci_ind), i) md id cd -> wf_predicate md id p -> wf_branch cd br ->
  case_branch_type ci.(ci_ind) md id (lift_predicate k p) (lift_branch k br)
    (case_motive (case_predicate_context ci.(ci_ind) md id (lift_predicate k p)) (lift_predicate k p)) i cd =
  (lift_context k 0 (case_branch_type ci.(ci_ind) md id p br
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) i cd).1,
   lift k #|br.(bcontext)| (case_branch_type ci.(ci_ind) md id p br
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) i cd).2).
Proof.
  intros hd wfp wfb.
  rewrite <- rename_context_lift_context, lift_predicate_rename, lift_branch_rename, lift_rename.
  rewrite <- (rename_closed_constructor_body md cd (lift_renaming k 0) (declared_constructor_closed (wfΣ := wfΣ) hd)) at 1.
  rewrite (rename_case_branch_type (wfΣ := wfΣ) (lift_renaming k 0) ci i md id p br cd hd wfp wfb).
  unfold map_pair. cbn [fst snd]. f_equal. apply rename_ext. intro j.
  rewrite (shiftn_lift_renaming k #|br.(bcontext)| 0 j), Nat.add_0_r. reflexivity.
Qed.

(** ** Certificates of the parts of a case *)

Ltac refute_fix_spine :=
  match goal with
  | e : mkApps (tFix _ _) ?args = _ |- _ =>
      destruct args using rev_ind; [discriminate e|rewrite mkApps_snoc in e; discriminate e]
  | e : _ = mkApps (tFix _ _) ?args |- _ =>
      destruct args using rev_ind; [discriminate e|rewrite mkApps_snoc in e; discriminate e]
  end.

Record case_certs (Γ : context) (bound : nat) (ci : case_info) (p : predicate term) (c : term)
  (brs : list (branch term)) := {
  cc_mdecl : mutual_inductive_body;
  cc_idecl : one_inductive_body;
  cc_declared : declared_inductive Σ ci.(ci_ind) cc_mdecl cc_idecl;
  cc_args : All (fun x => ∑ A nA s m, C.deep_normal Σ Γ x m A nA s × nf_core_size m < bound)
    (p.(pparams) ++ p.(pindices));
  cc_scrutinee : ∑ A nA s m, C.deep_normal Σ Γ c m A nA s × nf_core_size m < bound;
  cc_return : ∑ nret, C.deep_type Σ (Γ ,,, case_predicate_context ci.(ci_ind) cc_mdecl cc_idecl p)
    p.(preturn) nret p.(psort) × nf_core_size nret < bound;
  cc_branches : All2i (fun k cdecl br =>
    let cbty := case_branch_type ci.(ci_ind) cc_mdecl cc_idecl p br (case_predicate_term ci cc_mdecl cc_idecl p) k cdecl in
    ∑ nb nty s, C.deep_normal Σ (Γ ,,, cbty.1) br.(bbody) nb cbty.2 nty s × nf_core_size nb < bound)
    0 cc_idecl.(ind_ctors) brs }.

Lemma branch_certificates j (cert : C.certified_derivation Σ j) : forall Γ ci mdecl idecl p k ctors brs nbs,
  j = C.nj_branches Γ ci mdecl idecl p k ctors brs nbs ->
  All2i (fun k cdecl br =>
    let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br (case_predicate_term ci mdecl idecl p) k cdecl in
    ∑ nb nty s, C.deep_normal Σ (Γ ,,, cbty.1) br.(bbody) nb cbty.2 nty s × nf_core_size nb < nf_core_size nbs) k ctors brs.
Proof.
  induction cert; intros Γ0 ci0 mdecl0 idecl0 p0 k0 ctors0 brs0 nbs0 shape; try discriminate shape.
  - injection shape as <- <- <- <- <- <- <- <- <-. constructor.
  - injection shape as <- <- <- <- <- <- <- <- <-. cbn zeta in *. constructor.
    + do 3 eexists. split; [eassumption|cbn [nf_core_size]; lia].
    + match goal with ih : forall _ _ _ _ _ _ _ _ _, C.nj_branches _ _ _ _ _ _ _ _ _ = _ -> _ |- _ =>
        pose proof (rest := ih _ _ _ _ _ _ _ _ _ eq_refl) end.
      eapply All2i_impl; [exact rest|]. intros i x y (nb' & nty' & s' & c' & lt).
      exists nb', nty', s'. split; [exact c'|cbn [nf_core_size]; lia].
Qed.

Lemma case_certificates j (cert : C.certified_derivation Σ j) : forall Γ ci p c brs n T S,
  j = C.nj_neutral Γ (tCase ci p c brs) n T S -> case_certs Γ (nf_core_size n) ci p c brs.
Proof.
  induction cert; intros Γ0 ci0 p0 cc0 brs0 n0 T0 S0 shape; try discriminate shape.
  - (* relevant *)
    injection shape as <- <- <- <- <- <- <- <-.
    match goal with h : case_side_conditions _ _ _ _ _ _ _ _ _ _ _ |- _ => rename h into side end.
    match goal with h : declared_inductive _ _ _ _ |- _ => rename h into declared end.
    match goal with h : typing _ _ c (tInd _ _ _) |- _ => rename h into typedC end.
    match goal with h : C.certified_derivation _ (C.nj_args _ _ _ _) |- _ => rename h into certArgs end.
    match goal with h : C.certified_derivation _ (C.nj_type (_ ,,, _) _ _ _) |- _ => rename h into certRet end.
    match goal with h : C.certified_derivation _ (C.nj_branches _ _ _ _ _ _ _ _ _) |- _ => rename h into certBrs end.
    match goal with h : C.certified_derivation _ (C.nj_type_whnf _ _ _ _) |- _ => rename h into certI end.
    match goal with h : C.certified_derivation _ (C.nj_neutral _ _ _ _ _) |- _ => rename h into certC end.
    match goal with h : C.certified_derivation _ (C.nj_type _ _ _ _) |- _ => rename h into certTc end.
    match goal with h : normal_form_eqb _ _ _ = true |- _ => rename h into eqbI end.
    match goal with h : normal_sort_eqb _ _ _ = true |- _ => rename h into sortsI end.
    match goal with h : _.(ind_relevance) = Relevant |- _ => rename h into relevant end.
    pose proof side as side0. destruct side0 as [_ wfpred consistent wfpctx cache _ _ ind_inst _ noeta _ sortEq].
    subst ps.
    pose proof (typedI := C.deep_type_has_type Σ _ _ _ _
      (deep_type_whnf_to_type Σ _ _ _ _ (C.dn_whnf_ind _ _ _ _ _) certI)).
    pose proof (typedI' := type_Ind Σ _ _ _ _ _ _ (typing_wf_local typedC) declared consistent ind_inst).
    assert (relevantI : Sort.is_sprop sI = false).
    { rewrite (sort_sprop_agree wfΣ hInj hNorm _ _ _ _ typedI typedI'). exact (relevant_ind_sort _ declared relevant). }
    assert (valueC : C.deep_normal Σ Γ c nc (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sI).
    { unfold C.deep_normal.
      eapply C.dn_normal_red with (t' := c) (A' := tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))).
      - eapply C.dn_red_type; [exact typedI|apply C.dn_red_refl|apply C.dn_whnf_ind|exact (conv_Refl _ _ _  _ _ typedI)].
      - eapply C.dn_red_term; [exact typedI|exact typedC|apply C.dn_red_refl| |exact (conv_Refl _ _ _  _ _ typedC)].
        exact (C.dn_whnf_ne _ _ _ (normal_derivation_neutral_whne wfΣ certC)).
      - eapply C.dn_normal_neutral; [exact typedC|exact certI|exact I| |exact certC|exact certTc|exact (normal_form_eqb_el _ _ _ _ _ eqbI ltac:(exact (normal_sort_eqb_sym _ _ _ sortsI)))|exact (normal_sort_eqb_relevance _ _ _ ltac:(exact (normal_sort_eqb_sym _ _ _ sortsI)))].
        intros i u args md' id' e decl. injection e as <- <- <-.
        destruct (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) decl)
          (declared_inductive_to_gen (wfΣ := wfΣ) declared)) as [<- <-].
        exact noeta.
      - exact relevantI. }
    refine {| cc_mdecl := mdecl; cc_idecl := idecl; cc_declared := declared |}.
    + eapply All_impl; [exact (args_certificates _ certArgs _ _ _ _ eq_refl)|].
      intros x (A & nA & s & m & c' & lt). exists A, nA, s, m. split; [exact c'|cbn [nf_core_size]; lia].
    + exists (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))), nI, sI, nc. split; [exact valueC|cbn [nf_core_size]; lia].
    + exists nret. split; [exact certRet|cbn [nf_core_size]; lia].
    + eapply All2i_impl; [exact (branch_certificates _ certBrs _ _ _ _ _ _ _ _ _ eq_refl)|].
      cbn zeta. intros i x0 y0 (nb & nty & s' & c' & lt). exists nb, nty, s'. split; [exact c'|cbn [nf_core_size]; lia].
  - (* irrelevant, one constructor *)
    injection shape as <- <- <- <- <- <- <- <-.
    match goal with h : case_side_conditions _ _ _ _ _ _ _ _ _ _ _ |- _ => rename h into side end.
    match goal with h : C.certified_derivation _ (C.nj_args _ _ _ _) |- _ => rename h into certArgs end.
    match goal with h : C.certified_derivation _ (C.nj_type (_ ,,, _) _ _ _) |- _ => rename h into certRet end.
    match goal with h : C.certified_derivation _ (C.nj_branches _ _ _ _ _ _ _ _ _) |- _ => rename h into certBrs end.
    match goal with h : C.certified_derivation _ (C.nj_normal _ _ _ _ _ _) |- _ => rename h into certC end.
    pose proof side as side0. destruct side0 as [_ _ _ _ _ _ _ _ _ _ _ sortEq]. subst ps.
    refine {| cc_mdecl := d.(C.ic_mdecl); cc_idecl := d.(C.ic_idecl); cc_declared := d.(C.ic_declared) |}.
    + eapply All_impl; [exact (args_certificates _ certArgs _ _ _ _ eq_refl)|].
      intros x (A & nA & s & m & c' & lt). exists A, nA, s, m. split; [exact c'|cbn [nf_core_size]; lia].
    + exists (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))), nI, sSProp, nc. split; [exact certC|cbn [nf_core_size]; lia].
    + exists nret. split; [exact certRet|cbn [nf_core_size]; lia].
    + rewrite d.(C.ic_one_constructor), d.(C.ic_one_branch).
      eapply All2i_impl; [exact (branch_certificates _ certBrs _ _ _ _ _ _ _ _ _ eq_refl)|].
      cbn zeta. intros i x0 y0 (nb & nty & s' & c' & lt). exists nb, nty, s'. split; [exact c'|cbn [nf_core_size]; lia].
  - (* irrelevant, no constructor *)
    injection shape as <- <- <- <- <- <- <- <-.
    match goal with h : case_side_conditions _ _ _ _ _ _ _ _ _ _ _ |- _ => rename h into side end.
    match goal with h : declared_inductive _ _ _ _ |- _ => rename h into declared end.
    match goal with h : _.(ind_ctors) = [] |- _ => rename h into noctors end.
    match goal with h : C.certified_derivation _ (C.nj_args _ _ _ _) |- _ => rename h into certArgs end.
    match goal with h : C.certified_derivation _ (C.nj_type (_ ,,, _) _ _ _) |- _ => rename h into certRet end.
    match goal with h : C.certified_derivation _ (C.nj_normal _ _ _ _ _ _) |- _ => rename h into certC end.
    pose proof side as side0. destruct side0 as [_ _ _ _ _ _ _ _ _ _ _ sortEq]. subst ps.
    refine {| cc_mdecl := mdecl; cc_idecl := idecl; cc_declared := declared |}.
    + eapply All_impl; [exact (args_certificates _ certArgs _ _ _ _ eq_refl)|].
      intros x (A & nA & s & m & c' & lt). exists A, nA, s, m. split; [exact c'|cbn [nf_core_size]; lia].
    + exists (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))), nI, sSProp, nc. split; [exact certC|cbn [nf_core_size]; lia].
    + exists nret. split; [exact certRet|cbn [nf_core_size]; lia].
    + rewrite noctors. constructor.
  - (* fixpoint spine *)
    injection shape as _ split _ _ _. refute_fix_spine.
  - (* lowered type *)
    injection shape as <- -> <- <- <-.
    match goal with ih : forall _ _ _ _ _ _ _ _, C.nj_neutral _ _ _ _ _ = _ -> _ |- _ =>
      exact (ih _ _ _ _ _ _ _ _ eq_refl) end.
  - (* type reduction *)
    injection shape as <- -> <- <- <-.
    match goal with ih : forall _ _ _ _ _ _ _ _, C.nj_neutral _ _ _ _ _ = _ -> _ |- _ =>
      exact (ih _ _ _ _ _ _ _ _ eq_refl) end.
Qed.

(** ** Strengthening a type certificate under a telescope *)

Lemma type_certificate_strengthening_ctx Γ Δ Ξ A s m s' :
  wf_local Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 Ξ) -> Σ ⨾ Γ ,,, Ξ ⊢ A : tSort s ->
  C.deep_type Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 Ξ) (lift #|Δ| #|Ξ| A) m s' ->
  ∑ m' nA, C.deep_normal Σ (Γ ,,, Ξ) A m' (tSort s) nA (Sort.super s) × nf_core_size m' = nf_core_size m.
Proof.
  intros wfExtended typedA lifted.
  pose proof (sortA := type_Sort _ _ _ (typing_wf_local typedA) (typing_wf_sort wfΣ typedA)).
  destruct (hNorm.(C.deep_type_normalization_in) typedA sortA) as [nA [n certa]].
  pose proof (ren := nren_weaken Γ Δ Ξ wfExtended).
  pose proof (certified_derivation_rename (wfΣ := wfΣ) certa _ _ ren) as ra.
  cbn [nj_rename_goal nj_rename nj_ctx] in ra.
  rewrite <- !lift_rename in ra. cbn [lift] in ra.
  pose proof (wfΔ := (All_local_env_app_inv wfExtended).1).
  pose proof (typedLift := weakening_typing (wfΣ := wfΣ) (Γ' := Ξ) (Γ'' := Δ) wfΔ typedA). cbn [lift] in typedLift.
  destruct (deep_normal_typed_at_sort wfΣ hNorm hInj ra typedLift) as [R ra'].
  destruct (joint_comparison_induction wfΣ hNorm hInj hComparison (S (nf_size (rename_nf (lift_renaming #|Δ| #|Ξ|) n))))
    as [typesBelow _].
  pose proof (agree := typesBelow _ (Nat.lt_succ_diag_r _) _ _ _ _ _ _ _ _
    (normal_ctx_bridge_refl wfExtended) ra' lifted (conv_Refl _ _ _  _ _ typedLift)).
  exists n, nA. split; [exact certa|].
  rewrite <- (nf_core_size_rename (lift_renaming #|Δ| #|Ξ|) n). exact (normal_form_eqb_size _ _ _ agree).
Qed.

(** ** Walking a telescope with a lifted completeness premise

    As [record_walk_complete], but completeness is assumed pairwise on the
    liftings of the arguments to the extended context [Γ ,,, Δ0], as the
    agreement of two neutral cases provides it; each pair is brought back by
    strengthening. *)
Lemma telescope_walk bound
 (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child) Γ Δ0
 (wfExt : wf_local Σ (Γ ,,, Δ0)) Ξ :
 forall Δ σ σ' xs ys,
 wf_local Σ (Γ ,,, Δ ,,, List.rev Ξ) ->
 conv_subslet2 (Σ := Σ) Γ σ σ' Δ Δ ->
 ctx_inst (typing Σ) Γ xs (subst_telescope σ 0 Ξ) ->
 ctx_inst (typing Σ) Γ ys (subst_telescope σ' 0 Ξ) ->
 All (fun x => ∑ A nA s m, C.deep_normal Σ Γ x m A nA s × nf_core_size m < bound) xs ->
 exists answer, exec (Untyped.all_conv (trans_local Γ) (map trans xs) (map trans ys)) (Some answer) /\
   (All2 (fun x y => ∑ A, Σ ⨾ Γ ,,, Δ0 ⊢ (lift0 #|Δ0| x) ≡ (lift0 #|Δ0| y) : A) xs ys -> answer = true).
Proof.
 induction Ξ as [|[na [b|] T sd] Ξ ihΞ]; intros Δ σ σ' xs ys hw hsub typed typed' certs.
 - cbn in typed, typed'. inversion typed; inversion typed'. subst.
   exists true. split; [cbn [map Untyped.all_conv]; constructor|reflexivity].
 - rewrite subst_telescope_cons in typed, typed'. cbn [map_decl decl_body decl_type] in typed, typed'.
   inversion typed; subst. inversion typed'; subst.
   cbn [List.rev] in hw. unfold app_context in hw. rewrite <- app_assoc in hw.
   pose proof (hwhead := (All_local_env_app_inv hw).1).
   pose proof (hwΔ := (All_local_env_tip hwhead).1).
   pose proof (hb := unlift_TermTyp (All_local_env_tip hwhead).2).
   pose proof (hT := unlift_TypUniv (All_local_env_tip hwhead).2).
   pose proof (hwbase := (All_local_env_app_inv hwΔ).1).
   pose proof (bodies := typing_subst_congr_list2 hwbase hwΔ (conv_ctx_refl hwΔ) hsub hb).
   pose proof (types := typing_subst_congr_list2 hwbase hwΔ (conv_ctx_refl hwΔ) hsub hT).
   cbn [subst0 subst] in types.
   destruct (conv_typing wfΣ _  _ _ _ bodies) as [leftBody rightBody].
   destruct (conv_typing wfΣ _  _ _ _ types) as [_ rightType].
   assert (extended : conv_subslet2 (Σ := Σ) Γ (subst0 σ b :: σ) (subst0 σ' b :: σ')
     (Δ ,, vdef na sd b T) (Δ ,, vdef na sd b T)).
   { econstructor; [exact hsub|exact leftBody|exact (type_Conv _ _ _ _ _ _ rightBody rightType types)|exact bodies]. }
   repeat match goal with h : ctx_inst _ _ _ (subst_telescope [_] 0 (subst_telescope _ 1 Ξ)) |- _ =>
     rewrite telescope_cons_subst in h end.
   destruct (ihΞ (Δ ,, vdef na sd b T) _ _ xs ys hw extended ltac:(eassumption) ltac:(eassumption) certs)
     as [answer [graph complete]].
   exists answer. split; [exact graph|exact complete].
 - rewrite subst_telescope_cons in typed, typed'. cbn [map_decl decl_body decl_type] in typed, typed'.
   cbn [List.rev] in hw. unfold app_context in hw. rewrite <- app_assoc in hw.
   pose proof (hwhead := (All_local_env_app_inv hw).1).
   pose proof (hwΔ := (All_local_env_tip hwhead).1).
   pose proof (hT := unlift_TypUniv (All_local_env_tip hwhead).2).
   pose proof (hwbase := (All_local_env_app_inv hwΔ).1).
   pose proof (types := typing_subst_congr_list2 hwbase hwΔ (conv_ctx_refl hwΔ) hsub hT).
   cbn [subst0 subst] in types.
   destruct (conv_typing wfΣ _  _ _ _ types) as [leftType rightType].
   destruct xs as [|x xs]; [inversion typed|]. destruct ys as [|y ys]; [inversion typed'|].
   inversion typed; subst. inversion typed'; subst.
   match goal with hx : typing Σ Γ x (subst0 σ T), hy : typing Σ Γ y (subst0 σ' T) |- _ =>
     rename hx into tx; rename hy into ty end.
   repeat match goal with h : ctx_inst _ _ _ (subst_telescope [_] 0 (subst_telescope _ 1 Ξ)) |- _ =>
     rewrite telescope_cons_subst in h end.
   depelim certs. match goal with h : ∑ _ _ _ _, _ |- _ => destruct h as (A & nA & s & m & cert & lt) end.
   pose proof (typedA := C.deep_normal_soundness Σ _ _ _ _ _ _ cert).
   pose proof (sortedA := C.deep_type_has_type Σ _ _ _ _ (C.deep_normal_boundary Σ _ _ _ _ _ _ cert)).
   pose proof (chA := PCUICConversionChain.chain_trans (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ typedA tx)
     (PCUICConversionChain.chain_cons (_; types) (PCUICConversionChain.chain_nil _ _ _))).
   destruct (ih (utask_values Γ x y A (subst0 σ' T) s sd m nA cert) lt typedA ty sortedA rightType
     (inl chA)) as [answer [graphC correct]].
   destruct answer.
   + destruct (untyped_convertible_conversion
       wfΣ hInj hHeads hNorm hComparison (proj1 correct eq_refl) typedA ty chA) as [convA].
     pose proof (convT := conversion_retype wfΣ convA tx).
     assert (extended : conv_subslet2 (Σ := Σ) Γ (x :: σ) (y :: σ') (Δ ,, vass na sd T) (Δ ,, vass na sd T))
       by (econstructor; [exact hsub|exact tx|exact ty|exact convT]).
     destruct (ihΞ (Δ ,, vass na sd T) _ _ xs ys hw extended ltac:(eassumption) ltac:(eassumption) certs)
       as [answer [graph complete]].
     exists answer. split.
     { cbn [map Untyped.all_conv]. unfold Untyped.and_then.
       eapply graph_bind; [exact (exec_conv _ _ _ _ graphC)|]. cbn beta iota. exact graph. }
     intro walk. depelim walk. exact (complete walk).
   + exists false. split.
     { cbn [map Untyped.all_conv]. unfold Untyped.and_then.
       eapply graph_bind; [exact (exec_conv _ _ _ _ graphC)|]. constructor. }
     intro walk. depelim walk.
     match goal with h : ∑ _, convSpec0 _ _ _  _ _ _ |- _ => destruct h as [A1 convLifted] end.
     pose proof (tyA := PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_sym chA) ty).
     pose proof (unlifted := conversion_strengthening0 wfΣ hInj hNorm hComparison Γ Δ0 x y A s _ wfExt typedA tyA
       sortedA convLifted).
     discriminate (proj2 correct (inl (conversion_join wfΣ unlifted))).
Qed.

(** ** Branches *)

Lemma constructor_translated kn ninds npars u id rid k cd :
  trans_one_ind_body kn ninds npars u id = Some rid ->
  nth_error id.(ind_ctors) k = Some cd ->
  nth_error rid.(Ast.Env.ind_ctors) k = Some (trans_constructor_body kn ninds npars u cd).
Proof.
  unfold trans_one_ind_body. destruct (ind_kelim id); [|discriminate].
  intros [= <-] e. cbn [Ast.Env.ind_ctors]. rewrite nth_error_map, e. reflexivity.
Qed.

Lemma and_then_true (k : unit -> Untyped.action bool) : Untyped.and_then (Untyped.pure (Some true)) k = k tt.
Proof. reflexivity. Qed.

Lemma and_then_false (k : unit -> Untyped.action bool) :
  Untyped.and_then (Untyped.pure (Some false)) k = Untyped.pure (Some false).
Proof. reflexivity. Qed.

Lemma lift_inst_case_branch_context k ci i md id p br cd :
  declared_constructor Σ (ci.(ci_ind), i) md id cd -> wf_predicate md id p -> wf_branch cd br ->
  eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd) ->
  inst_case_branch_context (lift_predicate k p) (lift_branch k br) = lift_context k 0 (inst_case_branch_context p br).
Proof.
  intros hd wfp wfb cache.
  rewrite <- (case_branch_context_eq (p := lift_predicate k p) (br := lift_branch k br) cache).
  rewrite <- (case_branch_context_eq (p := p) (br := br) cache).
  pose proof (e := f_equal fst (lift_case_branch_type k ci i md id p br cd hd wfp wfb)).
  rewrite !case_branch_type_fst in e. cbn [fst] in e. exact e.
Qed.

Lemma lift_inst_case_predicate_context k {ind md id p} :
  declared_inductive Σ ind md id -> wf_predicate md id p ->
  eq_context_upto_names p.(pcontext) (ind_predicate_context ind md id) ->
  inst_case_predicate_context (lift_predicate k p) = lift_context k 0 (inst_case_predicate_context p).
Proof.
  intros hd wfp cache.
  rewrite <- (case_predicate_context_eq (p := lift_predicate k p) cache), <- (case_predicate_context_eq (p := p) cache).
  symmetry. exact (lift_case_predicate_context k hd wfp).
Qed.


Lemma branch_types_chain Γ ci md id p p' c c' brs brs' T U k cd br br'
 (hd : declared_constructor Σ (ci.(ci_ind), k) md id cd)
 (ht : Σ ⨾ Γ ⊢ tCase ci p c brs : T) (hu : Σ ⨾ Γ ⊢ tCase ci p' c' brs' : U)
 (cacheP : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
 (cacheP' : eq_context_upto_names p'.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
 (hret : Σ ⨾ Γ ,,, case_predicate_context ci.(ci_ind) md id p ⊢ p.(preturn) : tSort p.(psort))
 (hret' : Σ ⨾ Γ ,,, case_predicate_context ci.(ci_ind) md id p' ⊢ p'.(preturn) : tSort p'.(psort))
 (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
 (walk : conv_ctx_inst (typed_conv (Σ := Σ)) Γ (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
   (List.rev (ind_telescope md id p.(puinst))))
 (retChain : PCUICConversionChain.Chain Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) p'.(preturn))
 (cache : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
 (cache' : eq_context_upto_names br'.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
 (wL : wf_local Σ (Γ ,,, case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd))
 (wR : wf_local Σ (Γ ,,, case_branch_context ci.(ci_ind) md p' (forget_types br'.(bcontext)) cd))
 (sortL : Σ ⨾ Γ ,,, case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd ⊢
   (case_branch_type ci.(ci_ind) md id p br (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2 :
   tSort p.(psort))
 (sortR : Σ ⨾ Γ ,,, case_branch_context ci.(ci_ind) md p' (forget_types br'.(bcontext)) cd ⊢
   (case_branch_type ci.(ci_ind) md id p' br' (case_motive (case_predicate_context ci.(ci_ind) md id p') p') k cd).2 :
   tSort p'.(psort))
 (ccb : conv_ctx Σ (Γ ,,, case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd)
   (Γ ,,, case_branch_context ci.(ci_ind) md p' (forget_types br'.(bcontext)) cd)) :
 ∥ PCUICConversionChain.Chain Σ (Γ ,,, case_branch_context ci.(ci_ind) md p (forget_types br.(bcontext)) cd)
   (case_branch_type ci.(ci_ind) md id p br (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2
   (case_branch_type ci.(ci_ind) md id p' br' (case_motive (case_predicate_context ci.(ci_ind) md id p') p') k cd).2 ∥.
Proof.
 pose proof (wptelL := weakening_wf_local_eq (wfΣ := wfΣ) (Γ' := case_predicate_context ci.(ci_ind) md id p)
   (typing_wf_local hret) wL (eq_sym (case_branch_length (p := p) cache))).
 pose proof (wptelR := weakening_wf_local_eq (wfΣ := wfΣ) (Γ' := case_predicate_context ci.(ci_ind) md id p')
   (typing_wf_local hret') wR (eq_sym (case_branch_length (p := p') cache'))).
 destruct (case_branch_spine_params (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) wfΣ instances hd (sq ht) (sq hu) (sq walk) (sq cache) (sq cache')
   (sq wL) (sq wR) (sq wptelL) (sq wptelR) (sq sortL) (sq sortR)) as [[ccp hsub]].
 destruct (case_predicate_length (sq wfΣ) (proj1 hd) (sq ht)) as [elenL].
 destruct (case_predicate_length (sq wfΣ) (proj1 hd) (sq hu)) as [elenR].
 exact (sq (UntypedCaseBranchChain.case_branch_type_params_chain wfΣ (eq_trans elenR (eq_sym elenL)) hd cacheP cacheP' cache wL
   (ccb) ccp hret hret' retChain sortL sortR hsub)).
Qed.

Lemma branches_walk bound
 (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
 Γ Δ (wfExtended : wf_local Σ (Γ ,,, Δ)) ci md id p p' c c' brsAll brsAll' T U rmd rid
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (ht : Σ ⨾ Γ ⊢ tCase ci p c brsAll : T) (hu : Σ ⨾ Γ ⊢ tCase ci p' c' brsAll' : U)
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rmd)
 (one : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid)
 (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
   (case_predicate_context ci.(ci_ind) md id p))
 (side' : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p' p'.(psort) md id p'.(pindices)
   (case_predicate_context ci.(ci_ind) md id p'))
 (hret : Σ ⨾ Γ ,,, case_predicate_context ci.(ci_ind) md id p ⊢ p.(preturn) : tSort p.(psort))
 (hret' : Σ ⨾ Γ ,,, case_predicate_context ci.(ci_ind) md id p' ⊢ p'.(preturn) : tSort p'.(psort))
 (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
 (walk : conv_ctx_inst (typed_conv (Σ := Σ)) Γ (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
   (List.rev (ind_telescope md id p.(puinst))))
 (retChain : PCUICConversionChain.Chain Σ (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) p'.(preturn))
 (hwΓ : wf_local Σ Γ) :
 let ptm := case_motive (case_predicate_context ci.(ci_ind) md id p) p in
 let ptm' := case_motive (case_predicate_context ci.(ci_ind) md id p') p' in
 let pL := lift_predicate #|Δ| p in
 let ptmL := case_motive (case_predicate_context ci.(ci_ind) md id pL) pL in
 forall k ctors brs brs',
 (forall i cd, nth_error ctors i = Some cd -> nth_error id.(ind_ctors) (k + i) = Some cd) ->
 All2i (fun i cdecl br => eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cdecl) ×
   (let brctxty := case_branch_type ci.(ci_ind) md id p br ptm i cdecl in
    wf_local Σ (Γ ,,, brctxty.1) × (Σ ⨾ Γ ,,, brctxty.1 ⊢ br.(bbody) : brctxty.2 ×
    Σ ⨾ Γ ,,, brctxty.1 ⊢ brctxty.2 : tSort p.(psort)))) k ctors brs ->
 All2i (fun i cdecl br => eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cdecl) ×
   (let brctxty := case_branch_type ci.(ci_ind) md id p' br ptm' i cdecl in
    wf_local Σ (Γ ,,, brctxty.1) × (Σ ⨾ Γ ,,, brctxty.1 ⊢ br.(bbody) : brctxty.2 ×
    Σ ⨾ Γ ,,, brctxty.1 ⊢ brctxty.2 : tSort p'.(psort)))) k ctors brs' ->
 Forall2 wf_branch ctors brs ->
 All2i (fun i cdecl br =>
   let cbty := case_branch_type ci.(ci_ind) md id pL br ptmL i cdecl in
   ∑ nb nty s, C.deep_normal Σ (Γ ,,, Δ ,,, cbty.1) br.(bbody) nb cbty.2 nty s × nf_core_size nb < bound)
   k ctors (map (lift_branch #|Δ|) brs) ->
 exists answer,
   exec (Untyped.case_branches (trans_local Γ) ci rmd rid (template_erased_predicate p) k
     (map template_erased_branch brs) (map template_erased_branch brs')) (Some answer) /\
   (forall typs, conv_branches (fun Γ0 t u A => Σ ⨾ Γ0 ⊢ t ≡ u : A) (Γ ,,, Δ) pL
      (map (lift_branch #|Δ|) brs) (map (lift_branch #|Δ|) brs') typs -> answer = true).
Proof.
 intros ptm ptm' pL ptmL k ctors brs brs' nth hL. revert brs' nth.
 pose proof side as side0. destruct side0 as [_ wfpred consistent _ cacheP _ _ _ _ _ _ _].
 pose proof side' as side0'. destruct side0' as [_ _ consistent' _ cacheP' _ _ _ _ _ _ _].
 pose proof (parameters := template_case_parameters wfΣ declared side).
 pose proof (parameters' := template_case_parameters wfΣ declared side').
 induction hL as [|k cd br ctors brs headL tailL ih']; intros brs' nth hR wfbrs certs; depelim hR.
 - exists true. split; [cbn [map Untyped.case_branches]; apply returns_ret|reflexivity].
 - depelim wfbrs. match goal with h : wf_branch cd br |- _ => rename h into wfb end.
   cbn [map] in certs. depelim certs.
   match goal with h : ∑ _ _ _, C.deep_normal _ _ _ _ _ _ _ × _ |- _ =>
     change (∑ nb nty s, C.deep_normal Σ
       (Γ ,,, Δ ,,, (case_branch_type ci.(ci_ind) md id pL (lift_branch #|Δ| br) ptmL k cd).1)
       (lift_branch #|Δ| br).(bbody) nb (case_branch_type ci.(ci_ind) md id pL (lift_branch #|Δ| br) ptmL k cd).2 nty s
       × nf_core_size nb < bound) in h;
     destruct h as (nb & nty & sB & certLifted & lt) end.
   unfold ptmL, pL in certLifted.
   pose proof (nthK := nth 0 cd eq_refl). rewrite Nat.add_0_r in nthK.
   assert (hd : declared_constructor Σ (ci.(ci_ind), k) md id cd) by (split; [exact declared|exact nthK]).
   destruct headL as [cache [hwL [hbodyL sortL]]].
   destruct p0 as [cache' [hwR [hbodyR sortR]]].
   cbn zeta in hwL, hbodyL, hwR, hbodyR, sortL, sortR.
   try rewrite case_branch_type_fst in hwL. try rewrite case_branch_type_fst in hbodyL. try rewrite case_branch_type_fst in sortL.
   try rewrite case_branch_type_fst in hwR. try rewrite case_branch_type_fst in hbodyR. try rewrite case_branch_type_fst in sortR.
   change (case_branch_context_gen ci.(ci_ind) md p'.(pparams) p'.(puinst) (forget_types y.(bcontext)) cd)
     with (case_branch_context ci.(ci_ind) md p' (forget_types y.(bcontext)) cd) in hwR, hbodyR, sortR.
   pose proof (wL := hwL). pose proof (wR := hwR).
   rewrite (case_branch_context_eq cache) in hwL, hbodyL, sortL.
   rewrite (case_branch_context_eq cache') in hwR, hbodyR, sortR.
   pose proof (contexts := reconstructed_branch_context_conversion wfΣ hwΓ hd consistent consistent' instances
     parameters parameters' walk cache cache').
   pose proof (ccb := contexts).
   rewrite (case_branch_context_eq cache), (case_branch_context_eq cache') in contexts.
   pose proof (hbodyRL := context_conversion_typing (wfΣ := wfΣ) contexts hwL hbodyR).
   pose proof (sortRL := context_conversion_typing (wfΣ := wfΣ) contexts hwL sortR).
   destruct (branch_types_chain Γ ci md id p p' c c' brsAll brsAll' T U k cd br y hd ht hu cacheP cacheP'
     hret hret' instances walk retChain cache cache' wL wR ltac:(rewrite (case_branch_context_eq cache); exact sortL)
     ltac:(rewrite (case_branch_context_eq cache'); exact sortR) ccb) as [types].
   rewrite (case_branch_context_eq cache) in types.
   (* the certificate of the left body, strengthened under the branch context *)
   rewrite (lift_case_branch_type #|Δ| ci k md id p br cd hd wfpred wfb) in certLifted. cbn [fst snd] in certLifted.
   rewrite case_branch_type_fst in certLifted.
   cbn [lift_branch map_branch_k bbody] in certLifted. rewrite Nat.add_0_r in certLifted.
   rewrite <- (case_branch_context_length (ind := ci.(ci_ind)) (mdecl := md) (p := p) wfb) in certLifted.
   pose proof (wfLifted := weakening_wf_local (wfΣ := wfΣ) wL wfExtended).
   destruct (certificate_strengthening_ctx wfΣ hInj hNorm hComparison Γ Δ _ _ _ _ _ _ _ _ wfLifted
     ltac:(rewrite <- (case_branch_context_eq cache) in hbodyL; exact hbodyL)
     ltac:(rewrite <- (case_branch_context_eq cache) in sortL; exact sortL) certLifted) as (m' & nA & cert & sizes).
   rewrite (case_branch_context_eq cache) in cert.
   (* the step *)
   cbn [map Untyped.case_branches]. cbn [template_erased_branch Ast.bcontext Ast.bbody].
   destruct (Untyped.context_relevances (map decl_name br.(bcontext)) (map decl_name y.(bcontext))) eqn:rel; cbv beta iota.
   2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
       intros typs agree. cbn [map] in agree. depelim agree. match goal with h : conv_branch _ _ _ _ _ _ |- _ => destruct h as [names _] | h : (eq_context_upto_names _ _ × _) |- _ => destruct h as [names _] end. exfalso.
       cbn [lift_branch map_branch_k bcontext] in names. unfold Datatypes.id in names.
       rewrite (context_relevances_complete _ _ names) in rel. discriminate rel. }
   rewrite (constructor_translated _ _ _ _ _ _ _ _ one nthK).
   rewrite (template_case_branch_application wfΣ hd side block one cache). cbv beta iota.
   assert (ectx : trans_local (inst_case_branch_context p br) ++ trans_local Γ
     = trans_local (Γ ,,, inst_case_branch_context p br)).
   { unfold trans_local, app_context. symmetry. apply map_app. }
   rewrite ectx.
   destruct (ih (utask_values (Γ ,,, inst_case_branch_context p br) br.(bbody) y.(bbody) _ _ p.(psort) p'.(psort) m' nA cert)
     ltac:(cbn [task_size]; lia) hbodyL hbodyRL sortL sortRL (inl types)) as [b [graphC correct]].
   destruct b.
   + destruct (ih' _ (fun i cd' e => ltac:(rewrite Nat.add_succ_comm; exact (nth (S i) cd' e))) hR wfbrs certs)
       as [answer [graph complete]].
     exists answer. split.
     { unfold Untyped.and_then. eapply graph_bind; [exact (exec_conv _ _ _ _ graphC)|]. cbn beta iota. exact graph. }
     intros typs agree. cbn [map] in agree. depelim agree. exact (complete _ agree).
   + exists false. split.
     { unfold Untyped.and_then. eapply graph_bind; [exact (exec_conv _ _ _ _ graphC)|]. constructor. }
     intros typs agree. cbn [map] in agree. depelim agree. match goal with h : conv_branch _ _ _ _ _ _ |- _ => destruct h as [names' convLifted] | h : (eq_context_upto_names _ _ × _) |- _ => destruct h as [names' convLifted] end.
     unfold pL in convLifted.
     rewrite (lift_inst_case_branch_context #|Δ| ci k md id p br cd hd wfpred wfb cache) in convLifted.
     cbn [lift_branch map_branch_k bbody] in convLifted. rewrite !Nat.add_0_r in convLifted.
     cbn [lift_branch map_branch_k bcontext] in names'. unfold Datatypes.id in names'.
     rewrite <- (All2_length names') in convLifted.
     rewrite <- (case_branch_context_length (ind := ci.(ci_ind)) (mdecl := md) (p := p) wfb), (case_branch_context_eq cache) in convLifted.
     pose proof (hbodyRL' := PCUICChainCollapse.chain_retype wfΣ (PCUICConversionChain.chain_sym types) hbodyRL).
     rewrite (case_branch_context_eq cache) in wfLifted.
     pose proof (unlifted := conversion_strengthening wfΣ hInj hNorm hComparison Γ Δ _ _ _ _ _ _ wfLifted
       hbodyL hbodyRL' sortL convLifted).
     discriminate (proj2 correct (inl (conversion_join wfΣ unlifted))).
Qed.

(** ** Two case heads *)

Lemma args_strengthen bound Γ Δ xs :
  wf_local Σ (Γ ,,, Δ) ->
  All (fun x => ∑ A, Σ ⨾ Γ ⊢ x : A) xs ->
  All (fun x => ∑ A nA s m, C.deep_normal Σ (Γ ,,, Δ) x m A nA s × nf_core_size m < bound) (map (lift0 #|Δ|) xs) ->
  All (fun x => ∑ A nA s m, C.deep_normal Σ Γ x m A nA s × nf_core_size m < bound) xs.
Proof.
  intros wfExtended typed certs. apply All_map_inv in certs.
  induction xs as [|x xs ih]; [constructor|].
  depelim typed. depelim certs. constructor; [|exact (ih typed certs)].
  destruct s as [A typedx]. destruct s0 as (T & nT & sT & m & cert & lt).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typedx) as [sA sortedA].
  destruct (certificate_strengthening wfΣ hInj hNorm hComparison Γ Δ x A sA m T nT sT wfExtended typedx sortedA cert)
    as (m' & nA & cert' & sizes).
  exists A, nA, sA, m'. split; [exact cert'|lia].
Qed.

Lemma case_pair_components_complete bound
    (ih : forall child, task_size child < bound ->
      @task_progress cf gc pc pst Σ declarations backend engine child)
    (view : @template_environment_view cf Σ declarations)
    (arguments_sound : forall Γ xs ys,
      exec (Untyped.all_conv (trans_local Γ) (map trans xs) (map trans ys)) (Some true) ->
      ∥ All2 (untyped_convertible (Σ := Σ) Γ) xs ys ∥)
    Γ Δ (wfExtended : wf_local Σ (Γ ,,, Δ)) ci p c brs p1 c1 brs1 TX TY :
  Σ ⨾ Γ ⊢ tCase ci p c brs : TX -> Σ ⨾ Γ ⊢ tCase ci p1 c1 brs1 : TY ->
  case_certs (Γ ,,, Δ) bound ci (lift_predicate #|Δ| p) (lift0 #|Δ| c) (map (lift_branch #|Δ|) brs) ->
  exists answer,
    exec (Untyped.case_step declarations universes (trans_local Γ) ci
      (template_erased_predicate p) (template_erased_predicate p1)
      (trans c) (trans c1) (map template_erased_branch brs) (map template_erased_branch brs1))
      (Some answer) /\
    (declarative_neutral_agree Σ (Γ ,,, Δ)
       (tCase ci (lift_predicate #|Δ| p) (lift0 #|Δ| c) (map (lift_branch #|Δ|) brs))
       (lift0 #|Δ| (tCase ci p1 c1 brs1)) -> answer = true).
Proof.
  intros typedX typedY certs.
  (* typing of both cases *)
  destruct (inversion_tCase (wfΣ := wfΣ) typedX) as (md & id & indL & ps & declared & hret & hc & side & hbr & hcase).
  destruct (inversion_tCase (wfΣ := wfΣ) typedY) as (md' & id' & indR & ps' & declared' & hret' & hc' & side' & hbr' & hcase').
  destruct (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) declared')
    (declared_inductive_to_gen (wfΣ := wfΣ) declared)) as [<- <-].
  pose proof side as side0. destruct side0 as [_ wfpred consistent wfpctx cache _ _ ind_inst _ _ indicesEq sortEq].
  pose proof side' as side0'. destruct side0' as [_ wfpred' consistent' wfpctx' cache' _ _ ind_inst' _ _ indicesEq' sortEq'].
  subst indL indR ps ps'.
  pose proof (hwΓ := typing_wf_local typedX).
  pose proof (look := declared_minductive_to_gen (wfΣ := wfΣ) (proj1 declared)).
  destruct (template_view_eliminable _ _ view ci.(ci_ind) md id declared
     (template_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ typedX declared))
    as [rmd' [rid' [[block one] found']]].
  (* the certificates *)
  destruct certs as [cmd cid cdeclared cargs cscrut cret cbrs].
  destruct (declared_inductive_inj (declared_inductive_to_gen (wfΣ := wfΣ) cdeclared)
    (declared_inductive_to_gen (wfΣ := wfΣ) declared)) as [e1 e2]. subst cmd cid.
  cbn [lift_predicate map_predicate_k pparams pindices preturn psort puinst pcontext] in cargs, cret.
  rewrite <- map_app in cargs.
  pose proof (certsArgs := args_strengthen bound Γ Δ _ wfExtended (ctx_inst_typed _ _ _ ind_inst) cargs).
  destruct cscrut as (Tc & nTc & sTc & mc & certcL & ltc).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [sc sortedC].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc') as [sc' sortedC'].
  destruct (certificate_strengthening wfΣ hInj hNorm hComparison Γ Δ c _ sc mc Tc nTc sTc wfExtended hc sortedC certcL)
    as (mc' & nAc & certC & sizesC).
  destruct cret as (nret & certRetL & ltRet).
  rewrite <- (lift_case_predicate_context #|Δ| declared wfpred) in certRetL.
  rewrite Nat.add_0_r, <- (case_predicate_context_length (ci := ci) wfpred) in certRetL.
  pose proof (wfLift := weakening_wf_local (wfΣ := wfΣ) wfpctx wfExtended).
  destruct (type_certificate_strengthening_ctx Γ Δ _ _ _ _ _ wfLift hret certRetL) as (mret & nAret & certRet & sizesRet).
  (* the step *)
  unfold Untyped.case_step. rewrite found'.
  rewrite (template_predicate_context_source wfΣ declared side block one).
  cbn [Ast.pparams Ast.pinvert Ast.puinst Ast.pcontext Ast.preturn template_erased_predicate].
  rewrite template_universes_instance_eqb.
  (* agreement, when it holds *)
  assert (agreeInv : declarative_neutral_agree Σ (Γ ,,, Δ)
      (tCase ci (lift_predicate #|Δ| p) (lift0 #|Δ| c) (map (lift_branch #|Δ|) brs)) (lift0 #|Δ| (tCase ci p1 c1 brs1)) ->
    cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p1.(puinst) ×
    All2 (fun x y => ∑ A, convSpec0 typing Σ (Γ ,,, Δ)  (lift0 #|Δ| x) (lift0 #|Δ| y) A)
      (p.(pparams) ++ p.(pindices)) (p1.(pparams) ++ p1.(pindices)) ×
    (∑ A, convSpec0 typing Σ (Γ ,,, Δ)  (lift0 #|Δ| c) (lift0 #|Δ| c1) A) ×
    eq_context_upto_names p.(pcontext) p1.(pcontext) ×
    relevance_of_sort p.(psort) = relevance_of_sort p1.(psort) ×
    PCUICConversionChain.Chain Σ (Γ ,,, Δ ,,, lift_context #|Δ| 0 (case_predicate_context ci.(ci_ind) md id p))
      (lift #|Δ| #|case_predicate_context ci.(ci_ind) md id p| p.(preturn))
      (lift #|Δ| #|case_predicate_context ci.(ci_ind) md id p| p1.(preturn)) ×
    (∑ typs, conv_branches (fun Γ0 t u A => convSpec0 typing Σ Γ0  t u A) (Γ ,,, Δ) (lift_predicate #|Δ| p)
      (map (lift_branch #|Δ|) brs) (map (lift_branch #|Δ|) brs1) typs)).
  { intro agree.
    destruct (declarative_neutral_case_left agree) as (pA & cA & brsA & typs & indices & md0 & id0 & e & _ & esort & cpred & convC & cbranches).
    rewrite lift_tCase in e. inversion e. subst pA cA brsA.
    destruct cpred as [walk [[inst] [names ret]]].
    cbn [lift_predicate map_predicate_k pparams pindices preturn psort puinst pcontext] in walk, inst, names, ret, esort, cbranches.
    rewrite <- !map_app in walk.
    rewrite (lift_inst_case_predicate_context #|Δ| declared wfpred cache) in ret.
    rewrite <- (case_predicate_context_eq cache) in ret.
    rewrite !Nat.add_0_r in ret.
    pose proof (lenCtx := All2_length names). rewrite <- lenCtx in ret.
    rewrite <- (case_predicate_context_length (ci := ci) wfpred) in ret.
    repeat split.
    - exact inst.
    - exact (All2_map_inv (conv_ctx_inst_pairs _ _ _ _ _ walk)).
    - eexists. exact convC.
    - exact names.
    - exact esort.
    - exact ret.
    - exists typs. exact cbranches. }
  (* the universe instance *)
  destruct (normal_form_eqb Σ (normal_instance p.(puinst)) (normal_instance p1.(puinst))) eqn:eInst.
  2:{ rewrite and_then_false. exists false. split; [unfold Untyped.pure; apply returns_ret|].
      intro agree. destruct (agreeInv agree) as [inst _]. exfalso.
      pose proof (accepted := instance_complete _ _ inst). rewrite template_universes_instance_eqb in accepted.
      injection accepted as accepted. rewrite accepted in eInst. discriminate eInst. }
  rewrite and_then_true.
  pose proof (instance := template_constraint_instance_accepts _ _ ltac:(rewrite template_universes_instance_eqb, eInst; reflexivity)).
  (* parameters and indices *)
  pose proof (walkR := ctx_inst_instances (wfΣ := wfΣ) look consistent' consistent
    (cmp_instance_sym _ _ instance) hwΓ (conv_boundary_ind_telescope_decl (wfΣ := wfΣ) declared) ind_inst').
  destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) hwΓ declared consistent) as [hw _].
  assert (hw' : wf_local Σ (Γ ,,, [] ,,, List.rev (List.rev (ind_telescope md id p.(puinst)))))
    by (rewrite List.rev_involutive; exact hw).
  destruct (telescope_walk bound ih Γ Δ wfExtended (List.rev (ind_telescope md id p.(puinst))) [] [] [] _ _ hw'
    (conv_subslet2_nil Γ) ltac:(rewrite subst_telescope_empty; exact ind_inst)
    ltac:(rewrite subst_telescope_empty; exact walkR) certsArgs) as [answerW [execW completeW]].
  pose proof (execW' := execW). rewrite !map_app in execW'.
  assert (lenParams : #|map trans p.(pparams)| = #|map trans p1.(pparams)|).
  { rewrite !length_map, (proj1 wfpred), (proj1 wfpred'). reflexivity. }
  destruct (exec_all_conv_app _ _ _ _ _ _ lenParams execW') as [a [execP [restP shortP]]].
  destruct a.
  2:{ exists false. split.
      { unfold Untyped.and_then. eapply graph_bind; [exact execP|]. cbv beta iota. unfold Untyped.pure. apply returns_ret. }
      intro agree. destruct (agreeInv agree) as [_ [pairs _]].
      rewrite (completeW pairs) in shortP. discriminate (shortP eq_refl). }
  pose proof (execI := restP eq_refl).
  destruct answerW.
  2:{ exists false. split.
      { unfold Untyped.and_then. eapply graph_bind; [exact execP|]. cbv beta iota.
        eapply graph_bind; [exact execI|]. cbv beta iota. unfold Untyped.pure. apply returns_ret. }
      intro agree. destruct (agreeInv agree) as [_ [pairs _]]. discriminate (completeW pairs). }
  destruct (arguments_sound _ _ _ execW) as [pairs].
  destruct (untyped_telescope_walk wfΣ hInj hHeads hNorm hComparison Γ (List.rev (ind_telescope md id p.(puinst))) [] [] [] _ _ hw'
    (conv_subslet2_nil Γ) ltac:(rewrite subst_telescope_empty; exact ind_inst)
    ltac:(rewrite subst_telescope_empty; exact walkR) pairs) as [walk].
  rewrite subst_telescope_empty in walk.
  (* the scrutinees *)
  destruct (inductive_nodes_conversion wfΣ hInj hHeads hNorm hComparison Γ _ _ _ _ _ _ _ instance pairs sortedC sortedC') as [types].
  destruct (ih (utask_values Γ c c1 _ _ sc sc' mc' nAc certC) ltac:(cbn [task_size]; lia) hc hc' sortedC sortedC'
    (inl (PCUICConversionChain.chain_cons (_; types) (PCUICConversionChain.chain_nil _ _ _)))) as [b [graphC correctC]].
  destruct b.
  2:{ exists false. split.
      { unfold Untyped.and_then. eapply graph_bind; [exact execP|]. cbv beta iota.
        eapply graph_bind; [exact execI|]. cbv beta iota.
        eapply graph_bind; [exact (exec_conv _ _ _ _ graphC)|]. cbv beta iota. unfold Untyped.pure. apply returns_ret. }
      intro agree. destruct (agreeInv agree) as [_ [_ [[A1 convC] _]]].
      pose proof (hc1 := type_Conv _ _ _ _ _ _ hc' sortedC (conv_Sym typing Σ _  _ _ _ types)).
      pose proof (unlifted := conversion_strengthening0 wfΣ hInj hNorm hComparison Γ Δ c c1 _ sc _ wfExtended hc hc1 sortedC convC).
      discriminate (proj2 correctC (inl (conversion_join wfΣ unlifted))). }
  (* the predicate contexts *)
  destruct (Untyped.context_relevances (map decl_name p.(pcontext)) (map decl_name p1.(pcontext))) eqn:rel; cbv beta iota.
  2:{ exists false. split.
      { unfold Untyped.and_then. eapply graph_bind; [exact execP|]. cbv beta iota.
        eapply graph_bind; [exact execI|]. cbv beta iota.
        eapply graph_bind; [exact (exec_conv _ _ _ _ graphC)|]. cbv beta iota. unfold Untyped.pure. apply returns_ret. }
      intro agree. destruct (agreeInv agree) as [_ [_ [_ [names _]]]].
      rewrite (context_relevances_complete _ _ names) in rel. discriminate rel. }
  (* the returns, in the left predicate context *)
  pose proof (contexts := predicate_context_conversion_from_spines wfΣ declared wfpred wfpred' consistent consistent'
    wfpctx wfpctx' cache cache' instance walk).
  pose proof (hretL := context_conversion_typing (wfΣ := wfΣ) contexts wfpctx hret').
  pose proof (sortP := type_Sort _ _ _ wfpctx (typing_wf_sort wfΣ hret)).
  pose proof (sortP' := type_Sort _ _ _ wfpctx (typing_wf_sort wfΣ hretL)).
  assert (ectx : trans_local (case_predicate_context ci.(ci_ind) md id p) ++ trans_local Γ
    = trans_local (Γ ,,, case_predicate_context ci.(ci_ind) md id p)).
  { unfold trans_local, app_context. symmetry. apply map_app. }
  rewrite ectx.
  destruct (ih (utask_values (Γ ,,, case_predicate_context ci.(ci_ind) md id p) p.(preturn) p1.(preturn)
    (tSort p.(psort)) (tSort p1.(psort)) (Sort.super p.(psort)) (Sort.super p1.(psort)) mret nAret certRet)
    ltac:(cbn [task_size]; lia) hret hretL sortP sortP' (inr (_; _; (eq_refl, eq_refl)))) as [r [graphR correctR]].
  destruct r.
  2:{ exists false. split.
      { unfold Untyped.and_then. eapply graph_bind; [exact execP|]. cbv beta iota.
        eapply graph_bind; [exact execI|]. cbv beta iota.
        eapply graph_bind; [exact (exec_conv _ _ _ _ graphC)|]. cbv beta iota.
        eapply graph_bind; [exact (exec_conv _ _ _ _ graphR)|]. cbv beta iota. unfold Untyped.pure. apply returns_ret. }
      intro agree. destruct (agreeInv agree) as [_ [_ [_ [_ [_ [ret _]]]]]].
      pose proof (unlifted := chain_strengthening wfΣ hInj hNorm hComparison Γ Δ _ _ _ _ _ wfLift hret hretL ret).
      discriminate (proj2 correctR (inr (_; _; (hret, (hretL, sq unlifted))))). }
  destruct (proj1 correctR eq_refl (tSort p.(psort)) (tSort p1.(psort)) hret hretL
    (inl (inr (_; _; (eq_refl, eq_refl))))) as [chRet].
  (* the branches *)
  destruct hbr as [wfbrs brsty]. destruct hbr' as [wfbrs' brsty'].
  destruct (branches_walk bound ih Γ Δ wfExtended ci md id p p1 c c1 brs brs1 TX TY rmd' rid' declared typedX typedY
    block one side side' hret hret' instance walk chRet hwΓ 0 id.(ind_ctors) brs brs1 (fun i cd e => e) brsty brsty' wfbrs cbrs)
    as [bAns [execB completeB]].
  exists bAns. split.
  { unfold Untyped.and_then. eapply graph_bind; [exact execP|]. cbv beta iota.
    eapply graph_bind; [exact execI|]. cbv beta iota.
    eapply graph_bind; [exact (exec_conv _ _ _ _ graphC)|]. cbv beta iota.
    eapply graph_bind; [exact (exec_conv _ _ _ _ graphR)|]. cbv beta iota. exact execB. }
  intro agree. destruct (agreeInv agree) as [_ [_ [_ [_ [_ [_ [typs cbranches]]]]]]].
  exact (completeB _ cbranches).
Qed.

Lemma case_heads_complete_plain bound (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
  Γ Δ (wfExtended : wf_local Σ (Γ ,,, Δ)) ci p c brs Y TX TY :
  Σ ⨾ Γ ⊢ tCase ci p c brs : TX -> Σ ⨾ Γ ⊢ Y : TY -> C.whnf Σ Γ Y -> PCUICErasureNormalDeterminism.not_up Y -> not_upA Y ->
  case_certs (Γ ,,, Δ) bound ci (lift_predicate #|Δ| p) (lift0 #|Δ| c) (map (lift_branch #|Δ|) brs) ->
  exists answer,
    exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans (tCase ci p c brs)) (trans Y)) (Some answer) /\
    (declarative_neutral_agree Σ (Γ ,,, Δ) (tCase ci (lift_predicate #|Δ| p) (lift0 #|Δ| c) (map (lift_branch #|Δ|) brs))
       (lift0 #|Δ| Y) -> answer = true).
Proof.
  intros typedX typedY normalY nuY rootY certs.
  assert (eY0 : strip_up Y = Y) by (clear - nuY; destruct Y; first [contradiction|reflexivity]).
  pose proof (spY := whnf_spine_plain _ _ normalY nuY rootY).
  pose proof (plainY := whnf_trans_plain _ _ _ typedY normalY).
  unfold Untyped.neutral_step. destruct (template_partial_shortcut _ _ && Untyped.untyped_stuck _ && Untyped.untyped_stuck _); cbv beta iota.
  { exists true. split; [apply returns_ret|reflexivity]. }
  change (trans (tCase ci p c brs)) with (T.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs)).
  destruct (trans Y) eqn:eY; cbv beta iota.
  all: try (cbn in plainY; discriminate plainY).
  all: try (exists false; split; [unfold Untyped.pure; apply returns_ret|];
    intro agree; destruct (declarative_neutral_case_left agree) as (pA & cA & brsA & typs & indices & md0 & id0 & e & _);
    destruct (lift_case_inv _ _ _ _ _ _ e) as (pB & cB & brsB & -> & _); cbn in eY; discriminate eY).
  match type of eY with _ = T.tCase ?a ?b ?c ?d => rename a into ci'; rename b into pY; rename c into cY; rename d into brsY end.
  destruct (trans_case_inv _ _ _ _ _ spY eY) as (p1 & c1 & brs1 & eS & -> & -> & ->).
  rewrite eY0 in eS. subst Y.
  destruct (eqb_spec ci ci') as [<-|neq]; cbv beta iota.
  2:{ exists false. split; [unfold Untyped.pure; apply returns_ret|].
      intro agree. destruct (declarative_neutral_case_left agree) as (pA & cA & brsA & typs & indices & md0 & id0 & e & _).
      rewrite lift_tCase in e. injection e as e _ _ _. exact (False_ind _ (neq (eq_sym e))). }
  exact (case_pair_components_complete bound ih (source_environment _ _ _ translated)
    (fun Γ xs ys observed => sq (all_conv_sound Γ xs ys observed)) Γ Δ wfExtended ci p c brs p1 c1 brs1 TX TY typedX typedY certs).
Qed.

Lemma case_heads_complete bound (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
  Γ Δ (wfExtended : wf_local Σ (Γ ,,, Δ)) ci p c brs Y TX TY :
  Σ ⨾ Γ ⊢ tCase ci p c brs : TX -> Σ ⨾ Γ ⊢ Y : TY -> C.whnf Σ Γ Y ->
  case_certs (Γ ,,, Δ) bound ci (lift_predicate #|Δ| p) (lift0 #|Δ| c) (map (lift_branch #|Δ|) brs) ->
  exists answer,
    exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans (tCase ci p c brs)) (trans Y)) (Some answer) /\
    (declarative_neutral_agree Σ (Γ ,,, Δ) (tCase ci (lift_predicate #|Δ| p) (lift0 #|Δ| c) (map (lift_branch #|Δ|) brs))
       (lift0 #|Δ| Y) -> answer = true).
Proof.
  intros typedX typedY normalY certs.
  refine (whnf_lift_cases wfΣ hInj hNorm Γ Y TY
    (fun y answer => exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans (tCase ci p c brs)) y) (Some answer))
    (fun Y' => declarative_neutral_agree Σ (Γ ,,, Δ) (tCase ci (lift_predicate #|Δ| p) (lift0 #|Δ| c) (map (lift_branch #|Δ|) brs)) (lift0 #|Δ| Y'))
    typedY normalY _ _ _).
  - intros s0 s0' N agree. destruct (declarative_neutral_case_left agree) as (pA & cA & brsA & typs & indices & md0 & id0 & e & _). cbn in e. discriminate e.
  - intros T0 s1 f0 agree. destruct (declarative_neutral_case_left agree) as (pA & cA & brsA & typs & indices & md0 & id0 & e & _). cbn in e. discriminate e.
  - intros Y' TY' typedY' normalY' nuY' rootY'.
    exact (case_heads_complete_plain bound ih Γ Δ wfExtended ci p c brs Y' TX TY' typedX typedY' normalY' nuY' rootY' certs).
Qed.

(** ** The case spine against any whnf *)

Lemma case_certs_weaken Γ bound bound' ci p c brs :
  bound <= bound' -> case_certs Γ bound ci p c brs -> case_certs Γ bound' ci p c brs.
Proof.
  intros le [md id hd args scrut ret brsC].
  refine {| cc_mdecl := md; cc_idecl := id; cc_declared := hd |}.
  - eapply All_impl; [exact args|]. intros x (A & nA & s & m & c' & lt). exists A, nA, s, m. split; [exact c'|lia].
  - destruct scrut as (A & nA & s & m & c' & lt). exists A, nA, s, m. split; [exact c'|lia].
  - destruct ret as (nret & c' & lt). exists nret. split; [exact c'|lia].
  - eapply All2i_impl; [exact brsC|]. cbn zeta. intros i x y (nb & nty & s & c' & lt). exists nb, nty, s. split; [exact c'|lia].
Qed.

(** The [shape_case] obligation. *)
Lemma case_shape_complete_plain bound (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
  k (IHk : neutral_ih (Σ := Σ) (declarations := declarations) bound k) Γ Δ ci p c brs args Y extra n T S TX TY :
  wf_local Σ (Γ ,,, Δ) ->
  Σ ⨾ Γ ⊢ mkApps (tCase ci p c brs) args : TX -> Σ ⨾ Γ ⊢ Y : TY ->
  C.whne Σ Γ (mkApps (tCase ci p c brs) args) -> C.whnf Σ Γ Y -> PCUICErasureNormalDeterminism.not_up Y -> not_upA Y ->
  C.deep_neutral Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| (mkApps (tCase ci p c brs) args)) extra) n T S ->
  nf_core_size n <= k -> nf_core_size n <= bound ->
  neutral_progress (Σ := Σ) (declarations := declarations) Γ Δ extra (mkApps (tCase ci p c brs) args) Y.
Proof.
  intros wfExtended typedX typedY neutralX normalY nuY rootY cert lt small.
  assert (eY0 : strip_up Y = Y) by (clear - nuY; destruct Y; first [contradiction|reflexivity]).
  pose proof (spY := whnf_spine_plain _ _ normalY nuY rootY).
  set (Z := tCase ci p c brs) in *.
  set (X := mkApps Z args) in *.
  pose proof (splitY := spine_mkApps Y). pose proof (nonappW := spine_head Y).
  destruct (spine Y) as [W bargs] eqn:spineY. cbn in splitY, nonappW.
  assert (nonappZ : isApp Z = false) by reflexivity.
  pose proof (plainY := whnf_trans_plain _ _ _ typedY normalY).
  assert (certSpine : C.deep_neutral Σ (Γ ,,, Δ)
    (mkApps (lift0 #|Δ| Z) (map (map_annot_k (lift #|Δ|) 0) args ++ extra)) n T S).
  { unfold X in cert. rewrite lift_mkApps, <- mkApps_app in cert. exact cert. }
  destruct (spine_certificates _ certSpine _ _ _ _ _ eq_refl (lift0 #|Δ| Z) _ eq_refl eq_refl eq_refl) as [argCerts _].
  destruct (head_certificate _ _ _ _ _ _ certSpine eq_refl eq_refl) as (nZ & TZ & SZ & certZ & leZ).
  assert (certsZ : case_certs (Γ ,,, Δ) bound ci (lift_predicate #|Δ| p) (lift0 #|Δ| c) (map (lift_branch #|Δ|) brs)).
  { unfold Z in certZ. rewrite lift_tCase in certZ.
    refine (case_certs_weaken _ (nf_core_size nZ) bound _ _ _ _ _ (case_certificates _ certZ _ _ _ _ _ _ _ _ eq_refl)). lia. }
  destruct (typing_spine_head _ _ _ _ typedX) as [TZ' typedZ].
  assert (typedY' : typing Σ Γ (mkApps W bargs) TY) by (rewrite splitY; exact typedY).
  destruct (typing_spine_head _ _ _ _ typedY') as [TW typedW].
  assert (normalW : C.whnf Σ Γ W) by (apply (whnf_spine_head wfΣ _ _ bargs); rewrite splitY; exact normalY).
  assert (agreeInv : declarative_neutral_agree Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| X) extra) (mkApps (lift0 #|Δ| Y) extra) ->
    (#|args| = #|bargs|) × declarative_neutral_agree Σ (Γ ,,, Δ) (lift0 #|Δ| Z) (lift0 #|Δ| W) ×
    All2 (fun a b => ∑ A, convSpec0 typing Σ (Γ ,,, Δ)  (lift0 #|Δ| a.(aa_arg)) (lift0 #|Δ| b.(aa_arg)) A) args bargs).
  { intro agree. rewrite <- splitY in agree. exact (agree_spine_lifted _ _ _ _ _ _ extra nonappZ nonappW agree). }
  assert (headW : declarative_neutral_agree Σ (Γ ,,, Δ) (lift0 #|Δ| Z) (lift0 #|Δ| W) ->
    ∑ pW cW brsW, W = tCase ci pW cW brsW).
  { intro agree. destruct (declarative_neutral_case_left agree) as (pA & cA & brsA & typs & indices & md0 & id0 & e & _).
    destruct (lift_case_inv _ _ _ _ _ _ e) as (pB & cB & brsB & -> & _). exists pB, cB, brsB. reflexivity. }
  destruct (case_heads_complete bound ih Γ Δ wfExtended ci p c brs W _ _ typedZ typedW normalW certsZ)
    as [b [execHead correctHead]].
  change (trans (tCase ci p c brs)) with (trans Z) in execHead.
  change (tCase ci (lift_predicate #|Δ| p) (lift0 #|Δ| c) (map (lift_branch #|Δ|) brs)) with (lift0 #|Δ| Z) in correctHead.
  assert (typedX' : typing Σ Γ (mkApps Z args) TX) by exact typedX.
  enough (stepped : exists answer,
    exec (Untyped.neutral_step declarations universes (trans_local Γ) (trans X) (trans Y)) (Some answer) /\
    (declarative_neutral_agree Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| X) extra) (mkApps (lift0 #|Δ| Y) extra) -> answer = true)).
  { destruct stepped as [answer [e cc]]. exact (neutral_progress_of_step _ _ _ _ _ _ e cc). }
  destruct args as [|a args].
  { (* A bare case. *)
    destruct (case_heads_complete bound ih Γ Δ wfExtended ci p c brs Y _ _ typedZ typedY normalY certsZ)
      as [b0 [exec0 correct0]].
    exists b0. split; [exact exec0|].
    intro agree. destruct (agree_bare _ _ extra Z Y nonappZ agree) as [_ agree']. exact (correct0 agree'). }
  assert (erasedX : trans X = T.tApp (trans Z) (map (fun a => trans a.(aa_arg)) (a :: args))).
  { unfold X. rewrite trans_mkApps. reflexivity. }
  destruct (All_app argCerts) as [certs _].
  assert (globalZ : template_global_head (trans Z) = false) by reflexivity.
  assert (caseW : forall pW cW brsW b' bs, trans (mkApps (tCase ci pW cW brsW) (b' :: bs)) =
    T.tApp (trans (tCase ci pW cW brsW)) (map (fun a => trans a.(aa_arg)) (b' :: bs))).
  { intros. rewrite trans_mkApps. reflexivity. }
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
    destruct (headW heads) as (pW & cW & brsW & ->).
    destruct bargs as [|b' bs]; [cbn in len; discriminate len|].
    rewrite <- splitY, caseW in eY.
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
          ltac:(pose proof (pw := spine_head_plain _ spY eY0); rewrite spineY in pw; exact pw)
          ).
        destruct (neutral_ordinary_head wfΣ hInj hNorm typedX' ltac:(discriminate)
          ltac:(destruct Z; try contradiction; exact I) globalZ headsRelated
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

Lemma case_shape_complete bound (ih : forall child, task_size child < bound -> @task_progress cf gc pc pst Σ declarations backend engine child)
  k (IHk : neutral_ih (Σ := Σ) (declarations := declarations) bound k) Γ Δ ci p c brs args Y extra n T S TX TY :
  wf_local Σ (Γ ,,, Δ) ->
  Σ ⨾ Γ ⊢ mkApps (tCase ci p c brs) args : TX -> Σ ⨾ Γ ⊢ Y : TY ->
  C.whne Σ Γ (mkApps (tCase ci p c brs) args) -> C.whnf Σ Γ Y ->
  C.deep_neutral Σ (Γ ,,, Δ) (mkApps (lift0 #|Δ| (mkApps (tCase ci p c brs) args)) extra) n T S ->
  nf_core_size n <= k -> nf_core_size n <= bound ->
  neutral_progress (Σ := Σ) (declarations := declarations) Γ Δ extra (mkApps (tCase ci p c brs) args) Y.
Proof.
  intros wfExtended typedX typedY whneX normalY cert lt small.
  apply (spine_progress_lift_cases wfΣ hInj hNorm Γ Δ extra (tCase ci p c brs) args Y TY eq_refl typedY normalY).
  intros Y' TY' typedY' normalY' nuY' rootY'.
  eapply case_shape_complete_plain; eassumption.
Qed.

(** ** The shape obligations, discharged *)

Definition neutral_shapes_complete : untyped_neutral_shape_obligations (Σ := Σ) (declarations := declarations) :=
  {| shape_case := fun bound ih k IHk Γ Δ ci p c brs args Y extra n T S TX TY =>
       case_shape_complete bound ih k IHk Γ Δ ci p c brs args Y extra n T S TX TY;
     shape_fix := fun bound ih k IHk Γ Δ mfix idx args Y extra n T S TX TY =>
       fix_shape_complete wfΣ hInj hHeads hNorm hComparison bound ih k IHk Γ Δ mfix idx args Y extra n T S TX TY |}.

(** Completeness of the checker, up to the global-head obligations. *)
Theorem untyped_complete_from_tops (tops : untyped_neutral_top_obligations (Σ := Σ) (declarations := declarations))
  Γ t u A s (left : Σ ⨾ Γ ⊢ t : A) (right : Σ ⨾ Γ ⊢ u : A) (sorted : Σ ⨾ Γ ⊢ A : tSort s) :
  exists answer, hasdef (computational_pfix body (untyped_conv (trans_local Γ) (trans t) (trans u))) (Some answer) /\
    (answer = true <-> ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥).
Proof.
  exact (untyped_complete_from_obligations wfΣ hInj hHeads hNorm hComparison translated neutral_shapes_complete tops
    Γ t u A s left right sorted).
Qed.

End Case.
