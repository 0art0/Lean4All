(* Distributed under the terms of the MIT license. *)
(** Reuse reference inference, joining and sorting. Select the local
    comparison only after those operations produce a common carrier. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.SafeChecker Require Import TemplateConversionEnvironmentModel TemplateConversionBackend.
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes Reflect.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICGlobalEnv PCUICCases PCUICConversionBoundary PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require PCUICArityRaise PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete PCUICNormalSound.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionPartial TemplateConversionPartialProofs TemplateConversionOrigins TemplateConversionComparisonRanks TemplateConversionTwoContexts TemplateConversionSplitValues TemplateConversionSplitTypes TemplateConversionSplitNeutrals TemplateConversionVerdicts.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require PCUICSafeConversionComplete PCUICSafeConversionView PCUICSafeConversionAttemptProperties PCUICSafeConversionHeadProgress PCUICSafeConversionHeadComparison.
From MetaRocq.SafeChecker Require Import TemplateConversionSplitTotality.
From MetaRocq.SafeChecker Require Import TemplateLNAlpha TemplateConversionSimulations.
From MetaRocq.UntypedSafeChecker Require UntypedConversionStepSoundness UntypedRecordSoundness
  UntypedConversionSoundness OracleWhnfStatement.
From MetaRocq.SafeChecker Require PCUICConversionCongruence TemplateConversionDeltaFreeSoundness.
From MetaRocq.SafeChecker Require Import TemplateConversionAgreements.
From MetaRocq.PCUIC Require Import PCUICCtxInst.
From MetaRocq.PCUIC.Typing Require PCUICSubstCongr.
From Equations Require Equations.
From Stdlib Require ssreflect Logic.Eqdep_dec.
(** * [TemplateConversionTwoContextsInferredTotal] *)
From MetaRocq.PCUIC.Conversion Require PCUICRaiseJoin PCUICErasureNormalDeterminism PCUICNormalStructuralComplete PCUICChainCollapse PCUICArityRaise.
From MetaRocq.PCUIC Require PCUICConversionChain.
From MetaRocq.Utils Require PartialFixpoint.
From MetaRocq.SafeChecker Require TemplateConversionCumulSound PCUICRaiseConversion PCUICSafeConversionElChains.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require Import TemplateLNConversion TemplateLNAtomicInference
  TemplateConversionSplitInferred.

Module TemplateLNInferenceComparison.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICAlphaAdmissible PCUICClosedTyp.
Import PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound PCUICComputationalNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionOrigins.TemplateConversionTypeOrigins TemplateConversionPartialProofs.TemplateConversionPartialOrder TemplateConversionPrincipalReaders.TemplateConversionPrincipalOrder TemplateConversionTwoContexts TemplateConversionOrigins.TemplateConversionTwoContextsGraph TemplateConversionSplitNeutrals.TemplateConversionTwoContextsArgumentAgreement TemplateConversionSplitNeutrals.TemplateConversionTwoContextsProgress TemplateConversionTwoContextsJoint TemplateConversionTwoContextsTotal TemplateConversionTwoContextsReaderTotal PCUICSafeConversionView PCUICSafeConversionComplete.
Import TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionPartialProofs.TemplateConversionPartialHeadProgress TemplateConversionSplitTotality.TemplateConversionTwoContextsReaderTotal TemplateConversionSplitTypes.TemplateConversionTwoContextsLocalModel.
Import Util Partial PFix.
Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Import PCUICConversionChain PCUICArityRaise PCUICChainCollapse.
Import TemplateConversionTwoContextsInferredTotal.

Definition eta_template_body (raw : Ast.term) : Ast.term :=
  match raw with
  | Ast.tLambda _ _ body => body
  | _ => Ast.mkApps (Ast.lift 1 0 raw) [Ast.tRel 0]
  end.

Definition eta_at_product (carrier left right : Ast.term) : bool :=
  match carrier with
  | Ast.tProd _ _ _ =>
      if xorb (Ast.isLambda left) (Ast.isLambda right) then
        TemplateLNAlpha.equal (eta_template_body left) (eta_template_body right)
      else false
  | _ => false
  end.

Definition record_projection_field (p : projection) (receiver : Ast.term) : option Ast.term :=
  let '(head, args) := AstUtils.decompose_app receiver in
  match head with
  | Ast.tConstruct ind 0 _ =>
      if ReflectEq.eqb ind p.(proj_ind)
      then nth_error args (p.(proj_npars) + p.(proj_arg)) else None
  | _ => None
  end.

Definition record_projection_view (raw : Ast.term) : Ast.term :=
  match raw with
  | Ast.tProj p receiver => option_default (fun field => field) (record_projection_field p receiver) raw
  | _ => raw
  end.

Definition record_eta_fields declarations (carrier left right : Ast.term) : bool :=
  match fst (AstUtils.decompose_app carrier) with
  | Ast.tInd ind _ =>
      match template_inductive declarations ind with
      | Some (block, body) =>
          let fields := body.(Ast.Env.ind_projs) in
          if template_eta_record body &&
             forallb (fun field => ReflectEq.eqb field.(Ast.Env.proj_relevance) Relevant) fields
          then
            let projections := template_record_projections ind block.(Ast.Env.ind_npars) fields in
            lazy_forallb2
              (fun l r => TemplateLNAlpha.equal (record_projection_view l) (record_projection_view r))
              (projections left) (projections right)
          else false
      | None => false
      end
  | _ => false
  end.

(** Only the typed entry can call these rules. It checks the common sort
    before looking at the operands. Record eta compares the projections
    from the declared carrier, including the empty list for unit records. *)
Definition compare_at_sorted_carrier declarations unfolds fuel Γ carrier s left right
    (reference : unit -> partial (option bool)) : partial (option bool) :=
  if Sort.is_sprop s then p_ret (Some true)
  else if eta_at_product carrier left right || record_eta_fields declarations carrier left right
       then p_ret (Some true)
  else TemplateLNConversion.with_fallback declarations unfolds fuel Γ s left right (reference tt).

(** Preserve each reference inference outcome. Try LN only at the final
    comparison, after reference inference has established a common carrier. *)
Definition infer_using declarations unfolds fuel
 (run : forall q, partial (template_split_response q))
 (initial : Ast.Env.context -> Ast.term -> partial (option Ast.term))
 Γ t u : partial (option bool) :=
 p_bind (initial Γ t) (fun inferred =>
 match inferred with
 | None => p_ret None
 | Some A => p_bind (initial Γ u) (fun inferred' =>
   match inferred' with
   | None => p_ret None
   | Some B => p_bind (template_join_with run Γ A B) (fun joined =>
     match joined with
     | None => p_ret None
     | Some None => p_ret (Some false)
     | Some (Some J) => p_bind (run (split_local (request_sort Γ J))) (fun sorted =>
       match sorted with
       | None => p_ret None
       | Some sJ =>
           compare_at_sorted_carrier declarations unfolds fuel Γ J sJ t u
             (fun _ => run (split_compare Γ J sJ Γ J sJ t u))
       end)
     end)
   end)
 end).

Definition infer declarations unfolds fuel run :=
  infer_using declarations unfolds fuel run
    (fun Γ raw => run (split_local (request_infer Γ raw))).

Definition infer_completed declarations universes unfolds fuel :=
  infer declarations unfolds fuel (template_split_run declarations universes).

Definition infer_atomic_completed declarations universes unfolds fuel valid_sort valid_instance :=
  infer_using declarations unfolds fuel (template_split_run declarations universes)
    (fun Γ raw => TemplateLNAtomicInference.run declarations universes valid_sort valid_instance
      (split_local (request_infer Γ raw))).

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (environment : template_environment_view Σ declarations)
 (translated : trans_global_decls (PCUICEnvironment.declarations (fst_ctx Σ)) =
    Some declarations).
Local Abbreviation universes := (template_universes Σ).
Context `{backend : template_split_backend declarations universes}.
Context {source_reader : template_split_source_reader Σ declarations universes backend}.
Context (head_rule : forall Γ t (parent : template_head_task (Σ := Σ) Γ t),
  (forall child, template_task_lt child (task_head Γ t parent) ->
    template_partial_head_call_progress
      (model := template_split_local_model declarations universes) child) ->
  template_partial_head_call_progress
    (model := template_split_local_model declarations universes) (task_head Γ t parent)).
Let body := @template_split_body declarations universes backend.
Local Abbreviation run := (@template_backend_run declarations universes backend).
Context (leaves : forall Γ t T, typing Σ Γ t T -> template_split_leaf t ->
  {X : term & typing Σ Γ t X *
    graph body (split_local (request_infer (trans_local Γ) (trans t))) (Some (trans X))}).
Context (value_total : forall Γ t u A s, ∥ typing Σ Γ t A ∥ -> ∥ typing Σ Γ u A ∥ ->
  ∥ typing Σ Γ A (tSort s) ∥ -> exists answer,
  run (split_compare (trans_local Γ) (trans A) s (trans_local Γ) (trans A) s (trans t) (trans u)) ↦ Some answer /\
  (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥)).

Lemma eta_at_product_sound Γ P s t u :
  Σ ⨾ Γ ⊢ P : tSort s ->
  Σ ⨾ Γ ⊢ t : P ->
  Σ ⨾ Γ ⊢ u : P ->
  eta_at_product (trans P) (trans t) (trans u) = true ->
  ∥ Σ ⨾ Γ ⊢ t ≡ u : P ∥.
Proof.
  intros sorted left right. unfold eta_at_product.
  destruct (trans P) eqn:erased;
    try discriminate.
  destruct (xorb (Ast.isLambda (trans t)) (Ast.isLambda (trans u))); [|discriminate].
  intro same. apply TemplateLNAlpha.equal_shortcut in same.
  destruct (TemplateConversionSimulation.template_trans_product_inv _ _ _ _ erased)
    as (sa & sb & C0 & D & [[core _] _]).
  destruct (TemplateConversionVerdicts.TemplateConversionErasureCoherence.core_typed sorted)
    as [k product]. rw core in product.
  destruct (inversion_tProd product) as [domain codomain].
  pose proof (product_sorted := type_Prod Σ Γ _ _ _ _ _ domain codomain).
  destruct (UntypedConversionStepSoundness.surface_product_sorted wfΣ hInj hNorm sorted core)
    as [_ [_ ch]].
  pose proof (left_core := chain_retype wfΣ (chain_sym ch) left).
  pose proof (right_core := chain_retype wfΣ (chain_sym ch) right).
  unfold eta_template_body in same.
  rewrite <- (UntypedConversionStepSoundness.eta_body_trans wfΣ hInj hNorm _ _ na sa sb C0 D t left),
    <- (UntypedConversionStepSoundness.eta_body_trans wfΣ hInj hNorm _ _ na sa sb C0 D u right) in same.
  pose proof (bodies := TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.template_partial_shortcut_sound
    wfΣ hInj hNorm _ _ (Γ ,, vass na sa C0) (Γ ,, vass na sa C0) same).
  destruct (UntypedConversionStepSoundness.eta_sound wfΣ hInj hHeads hNorm hComparison
    _ _ _ _ _ _ _ _ _ product_sorted left_core right_core bodies) as [converted].
  exact (sq (conversion_retype wfΣ converted left)).
Qed.

Local Ltac discriminate_erased_projection e :=
  cbn in e; try discriminate e;
  try (match type of e with context [trans ?f] => destruct (trans f) end; discriminate e);
  try (match type of e with context [map trans ?args] => destruct args end; discriminate e);
  try (match goal with prim : prim_val |- _ => destruct prim as [? []]; discriminate e end).

Lemma record_projection_field_reaches Γ source p receiver field :
  trans source = Ast.tProj p receiver ->
  record_projection_field p receiver = Some field ->
  OracleWhnfStatement.reaches (Σ := Σ) Γ source field.
Proof.
  intros shape selected. induction source; try solve [discriminate_erased_projection shape].
  - intros A typed. exact (OracleWhnfStatement.reaches_up wfΣ Γ _ _ _ _ A typed
      (IHsource shape) A typed).
  - cbn in shape. injection shape as equal_projection equal_receiver.
    subst p receiver.
    unfold record_projection_field in selected.
    destruct (AstUtils.decompose_app (trans source)) as [head args] eqn:decomposed.
    destruct head; try discriminate.
    destruct idx; try discriminate.
    cbn in selected.
    destruct (ReflectEq.eqb _ _) eqn:family; [|discriminate].
    apply ReflectEq.eqb_eq in family. subst ind.
    intros A typed.
    destruct (TemplateConversionDeltaFreeSoundness.TemplateDeltaFreeSource.result_projection wfΣ hNorm hInj hHeads
      _ _ _ _ _ _ _ _ _ _ typed decomposed selected)
      as [[target [same [_ converted]]]].
    constructor. exists target. split; [now inversion same|exact converted].
  - intros A typed. exact (OracleWhnfStatement.reaches_upA wfΣ Γ _ _ _ _ A typed
      (IHsource2 shape) A typed).
Qed.

Lemma record_projection_view_reaches Γ source :
  OracleWhnfStatement.reaches (Σ := Σ) Γ source (record_projection_view (trans source)).
Proof.
  unfold record_projection_view.
  destruct (trans source) eqn:raw.
  all: try solve [exact (eq_rect _ (OracleWhnfStatement.reaches (Σ := Σ) Γ source)
    (OracleWhnfStatement.reaches_refl Γ source) _ raw)].
  destruct (record_projection_field proj t) eqn:field.
  - eapply record_projection_field_reaches; eassumption.
  - exact (eq_rect _ (OracleWhnfStatement.reaches (Σ := Σ) Γ source)
      (OracleWhnfStatement.reaches_refl Γ source) _ raw).
Qed.

Lemma record_projection_views_convertible Γ p q :
  TemplateLNAlpha.equal (record_projection_view (trans p))
    (record_projection_view (trans q)) = true ->
  UntypedConversionSoundness.untyped_convertible (Σ := Σ) Γ p q.
Proof.
  intro same. apply TemplateLNAlpha.equal_shortcut in same.
  apply (UntypedConversionSoundness.convertible_of_joins wfΣ hInj hHeads hNorm hComparison).
  intros A B left right.
  destruct (record_projection_view_reaches Γ p _ left) as [[p' [ep cp]]].
  destruct (record_projection_view_reaches Γ q _ right) as [[q' [eq cq]]].
  rewrite <- ep, <- eq in same.
  pose proof (join := TemplateConversionSplitNeutrals.TemplateConversionPartialSoundness.template_partial_shortcut_sound
    wfΣ hInj hNorm _ _ Γ Γ same).
  destruct (conv_typing wfΣ _ _ _ _ cp) as [_ tp'].
  destruct (conv_typing wfΣ _ _ _ _ cq) as [_ tq'].
  destruct (join _ _ tp' tq') as [[p'' [q'' [cpl [cqr erased]]]]].
  constructor. exists p'', q''. split; [|split; [|exact erased]].
  - exact (conv_Trans _ _ _ _ _ _ _ (wf_local_closed_context (typing_wf_local left)) cp cpl).
  - exact (conv_Trans _ _ _ _ _ _ _ (wf_local_closed_context (typing_wf_local right)) cq cqr).
Qed.

Lemma record_eta_fields_sound Γ P s t u :
  Σ ⨾ Γ ⊢ P : tSort s ->
  Σ ⨾ Γ ⊢ t : P ->
  Σ ⨾ Γ ⊢ u : P ->
  record_eta_fields declarations (trans P) (trans t) (trans u) = true ->
  ∥ Σ ⨾ Γ ⊢ t ≡ u : P ∥.
Proof.
  intros sorted left right. unfold record_eta_fields.
  destruct (AstUtils.decompose_app (trans P)) as [head rawargs] eqn:decomposed.
  destruct head; cbn [fst]; try discriminate.
  match goal with inst : Instance.t |- _ => rename inst into ui end.
  destruct (template_inductive declarations ind) as [[rmd rid]|] eqn:found; [|discriminate].
  destruct (template_eta_record rid &&
    forallb (fun field => ReflectEq.eqb field.(Ast.Env.proj_relevance) Relevant)
      rid.(Ast.Env.ind_projs)) eqn:eligible; [|discriminate].
  intro compared.
  apply Bool.andb_true_iff in eligible as [record _].
  destruct (TemplateConversionSimulation.template_trans_inductive_inv wfΣ hInj hNorm sorted decomposed)
    as [args [core _]].
  rw (UntypedRecordSoundness.surface_core_strip_up_sorted wfΣ hInj hNorm _ sorted) in core.
  destruct (UntypedRecordSoundness.chain_strip_up _ _ _ sorted) as [r [ind_sorted ch]].
  rw core in ind_sorted, ch.
  pose proof (left_ind := chain_retype wfΣ ch left).
  pose proof (right_ind := chain_retype wfΣ ch right).
  destruct (inversion_tInd ind_sorted) as [md [id [_ [declared _]]]].
  assert (heta : eta_record id = true).
  { destruct (eta_record id) eqn:heta; [reflexivity|].
    pose proof (template_view_nonrecord _ _ environment _ _ _ declared heta) as no.
    rw found in no. cbn in no. congruence. }
  destruct (eta_record_inv heta) as [cd [ctors _]].
  assert (hd : declared_constructor Σ (ind, 0) md id cd).
  { split; [exact declared|cbn; rw ctors; reflexivity]. }
  destruct (template_view_constructor _ _ environment ind 0 md id cd hd)
    as [rmd' [rid' [[block one] found']]].
  rw found' in found. injection found as e1 e2. subst rmd' rid'.
  rewrite <- (TemplateConversionRecordTelescope.template_record_projections_trans ind md id
    rmd rid ui args t _ _ _ _ block one),
    <- (TemplateConversionRecordTelescope.template_record_projections_trans ind md id
    rmd rid ui args u _ _ _ _ block one) in compared.
  rw lazy_forallb2_forallb2 in compared.
  apply forallb2_All2, All2_map_inv in compared.
  pose proof (pairs := All2_impl compared
    (fun l r equal => record_projection_views_convertible Γ l r (unbox equal))).
  destruct (PCUICConversionCongruence.record_eta_walk (sq wfΣ) hd heta (sq left_ind)) as [walkL].
  destruct (PCUICConversionCongruence.record_eta_walk (sq wfΣ) hd heta (sq right_ind)) as [walkR].
  destruct (PCUICConversionCongruence.record_eta_telescope_wf (sq wfΣ) hd (sq left_ind)) as [local].
  destruct (UntypedRecordSoundness.untyped_telescope_walk wfΣ hInj hHeads hNorm hComparison
    Γ (List.rev (cstr_telescope ind md cd ui)) [] [] [] _ _ local
    (PCUICSubstCongr.conv_subslet2_nil Γ) ltac:(rw subst_telescope_empty; exact walkL)
    ltac:(rw subst_telescope_empty; exact walkR)
    (All2_app _ _ _ _ _ _ _
      (UntypedRecordSoundness.all2_untyped_refl wfΣ hInj hHeads hNorm hComparison Γ args) pairs))
    as [walk].
  rw subst_telescope_empty in walk.
  destruct (PCUICConversionCongruence.record_eta_conversion_walk (sq wfΣ) hd heta
    (sq left_ind) (sq right_ind) (sq walk)) as [converted].
  exact (sq (conversion_retype wfΣ converted left)).
Qed.

Theorem infer_using_correct unfolds fuel initial
 (initial_agrees : forall Γ raw result,
   run (split_local (request_infer Γ raw)) ↦ result -> initial Γ raw ↦ result)
 {Γ t u A s}
 (left : ∥ Σ ⨾ Γ ⊢ t : A ∥) (right : ∥ Σ ⨾ Γ ⊢ u : A ∥)
 (sorted : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) :
 exists answer,
 infer_using declarations unfolds fuel run initial (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
 (answer = true <-> ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥).
Proof.
 destruct left as [left], right as [right], sorted as [sorted].
 destruct (template_backend_reader_full_total wfΣ hInj hHeads hNorm hComparison environment head_rule leaves t Γ A left)
   as [t' [X [[[[et tX] rXA] readL] interpL]]].
 destruct (template_backend_reader_full_total wfΣ hInj hHeads hNorm hComparison environment head_rule leaves u Γ A right)
   as [u' [Y [[[[eu tY] rYA] readR] interpR]]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) tX) as [sX sortedX].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) tY) as [sY sortedY].
 destruct (comparison_type_normalization wfΣ hNorm sorted) as [n cert].
 destruct (template_join_complete wfΣ hInj hHeads hNorm hComparison
   environment head_rule n Γ Γ X Y A sX sY s
   (normal_ctx_move_refl (typing_wf_local left)) sortedX sortedY sorted cert rXA rYA)
   as [P [joinGraph [[sP [hP [rXP [rYP rPA]]]]]]].
 destruct (template_backend_sort_total wfΣ hInj hHeads hNorm hComparison environment head_rule leaves hP)
   as [P' [k [[[eP hP'] _] sortG]]].
 pose proof (TemplateConversionVerdicts.TemplateConversionErasureCoherence.template_erasure_agreement
   wfΣ hInj hNorm P P' Γ Γ _ _ (eq_sym eP) hP hP') as eaP.
 pose proof (TemplateConversionSplitTypes.TemplateConversionTwoContextsShortcuts.erased_type_chain
   wfΣ hInj hHeads hNorm hComparison eaP hP hP') as chP.
 destruct (interpL P sP hP rXP rPA) as [t'' [et'' ht'']].
 destruct (interpR P sP hP rYP rPA) as [u'' [eu'' hu'']].
 pose proof (chain_retype wfΣ chP ht'') as htP.
 pose proof (chain_retype wfΣ chP hu'') as huP.
 pose proof (rP'A := raise_chain_left Σ (chain_sym chP) rPA).
 destruct (value_total _ _ _ _ _
   (sq htP) (sq huP) (sq hP')) as [answer [reference agrees]].
 assert (compared : compare_at_sorted_carrier declarations unfolds fuel (trans_local Γ) (trans P')
   k (trans t'') (trans u'')
   (fun _ => run (split_compare (trans_local Γ) (trans P') k
     (trans_local Γ) (trans P') k (trans t'') (trans u''))) ↦ Some answer).
 { unfold compare_at_sorted_carrier. destruct (Sort.is_sprop k) eqn:proof_sort.
   - assert (answer = true).
     { apply agrees, sq. apply conv_PI; [exact htP|exact huP|].
       exists k. split; [exact hP'|].
       constructor. destruct k; try discriminate proof_sort; reflexivity. }
     now subst; apply hasdef_ret.
   - destruct (eta_at_product (trans P') (trans t'') (trans u'') ||
       record_eta_fields declarations (trans P') (trans t'') (trans u'')) eqn:eta.
     + assert (answer = true).
       { apply agrees. apply Bool.orb_true_iff in eta. destruct eta.
         - eapply eta_at_product_sound; eassumption.
         - eapply record_eta_fields_sound; eassumption. }
       now subst; apply hasdef_ret.
     + exact (TemplateLNConversion.with_fallback_agrees wfΣ translated
       hInj hHeads hNorm hComparison unfolds fuel Γ P' k t'' u'' _ answer
       (typing_wf_local htP) hP' htP huP reference agrees). }
 rw eP et'' eu'' in compared.
 pose proof (eat := TemplateConversionVerdicts.TemplateConversionErasureCoherence.template_erasure_agreement
   wfΣ hInj hNorm t'' t Γ Γ _ _ et'' htP left).
 pose proof (eau := TemplateConversionVerdicts.TemplateConversionErasureCoherence.template_erasure_agreement
   wfΣ hInj hNorm u'' u Γ Γ _ _ eu'' huP right).
 pose proof (back := PCUICRaiseConversion.raise_conversion wfΣ hNorm hInj hHeads hComparison rP'A
   t'' u'' t u htP huP left right eat eau).
 exists answer. split.
 - unfold infer_using.
   eapply hasdef_bind; [apply initial_agrees; exact (template_split_graph_execute _ _ readL)|].
   eapply hasdef_bind; [apply initial_agrees; exact (template_split_graph_execute _ _ readR)|].
   eapply hasdef_bind.
   { exact (proj1 (PartialFixpoint.computational_pfix_graph_iff _ _ _) joinGraph). }
   eapply hasdef_bind; [exact (template_split_graph_execute _ _ sortG)|].
   exact compared.
 - split.
   + intro accepted. destruct (proj1 agrees accepted) as [converted]. exact (sq (fst back converted)).
   + intros [converted]. apply agrees, sq. exact (snd back converted).
Qed.

End Soundness.
Section Completed.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_universes Σ).
Local Instance completed_backend : template_split_backend declarations universes :=
  template_completed_backend declarations universes.
Local Instance completed_source_reader : template_split_source_reader Σ declarations universes
    (template_completed_backend declarations universes) :=
  template_completed_source_reader wfΣ declarations translated universes.
Let completed_view := template_completed_environment_view wfΣ declarations translated.
Let completed_head_rule := TemplateConversionPartialProofs.TemplateConversionPartialHeadProgress.template_partial_head_body wfΣ hInj hHeads hNorm hComparison translated
  (model := TemplateConversionSplitTypes.TemplateConversionTwoContextsLocalModel.template_split_local_model declarations universes) (TemplateConversionFoundations.TemplateConversionEnvironment.template_universes_quot_complete Σ declarations translated).

Theorem infer_completed_correct unfolds fuel {Γ t u A s}
 (left : ∥ Σ ⨾ Γ ⊢ t : A ∥) (right : ∥ Σ ⨾ Γ ⊢ u : A ∥)
 (sorted : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) :
 exists answer,
 infer_completed declarations universes unfolds fuel (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
 (answer = true <-> ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥).
Proof.
 exact (infer_using_correct wfΣ hInj hHeads hNorm hComparison completed_view translated completed_head_rule
   (template_split_completed_leaves wfΣ translated)
   (fun Γ t u A s left right sorted => isconv_template_split_total wfΣ hInj hHeads hNorm hComparison translated left right sorted)
   unfolds fuel _ (fun _ _ _ completed => completed) left right sorted).
Qed.

Theorem infer_atomic_completed_correct unfolds fuel valid_sort valid_instance {Γ t u A s}
 (left : ∥ Σ ⨾ Γ ⊢ t : A ∥) (right : ∥ Σ ⨾ Γ ⊢ u : A ∥)
 (sorted : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) :
 exists answer,
 infer_atomic_completed declarations universes unfolds fuel valid_sort valid_instance
   (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
 (answer = true <-> ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥).
Proof.
 unfold infer_atomic_completed.
 eapply (infer_using_correct wfΣ hInj hHeads hNorm hComparison completed_view translated
   completed_head_rule (template_split_completed_leaves wfΣ translated)).
 - intros. eapply isconv_template_split_total; eassumption.
 - intros. now apply TemplateLNAtomicInference.run_reference.
 - exact left.
 - exact right.
 - exact sorted.
Qed.

End Completed.
End TemplateLNInferenceComparison.
