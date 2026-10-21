(* Distributed under the terms of the MIT license. *)
(** Principal inference over staged declarations follows the existing retained
    certificate order, including cases, projections and recursive spines. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICGlobalEnv PCUICAnnotatedSpine PCUICAlphaAdmissible
  PCUICEquality PCUICCtxInst PCUICUnivSubst PCUICBranchInstantiation
  PCUICAnnotatedCumulTyping PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSound PCUICComputationalNormalSound.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
  TemplateConversionPartial TemplateConversionPartialProofs TemplateConversionVerdicts
  TemplateConversionHeadRanks TemplateConversionTwoContexts TemplateMetadataCompleteness
  TemplateStagedEnvironment TemplateStagedConversion TemplateStagedReaders.
From MetaRocq.PCUIC Require Import PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalCertificate
  PCUICComputationalNormalCertification PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionComplete TemplateSyntaxEquality
  TemplateConversionAgreements TemplateConversionOrigins PCUICCertifiedComparisonOrder
  PCUICCertifiedHeadComputation TemplateConversionSimulations.
From MetaRocq.SafeChecker Require Import TemplateStagedReduction TemplateConversionPrincipalReaders.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Import TemplateConversionTranslation TemplateConversionCase TemplateConversionContexts
  TemplateConversionEnvironment TemplateConversionLocalModel TemplateConversionPartialGraph
  TemplateConversionPartialReduction TemplateConversionPartialSimulation
  TemplateConversionPartialPrefixes TemplateConversionHeadOrder.
Import TemplateConversionSingleton TemplateConversionPartialOrder TemplateConversionPartialTypes
  TemplateConversionRank TemplateConversionTypeOrigins TemplateConversionHeadOrder
  TemplateConversionApplication TemplateConversionHeadProgress TemplateConversionTypeHeadShape
  TemplateConversionPartialEndpoint TemplateConversionHeadReduction.
Module D := PCUICDeepNormal.
Module C := TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.

Import PartialFixpointGraph.
Import TemplateConversionPrincipalReaderOrder TemplateConversionPrincipalSources
  TemplateConversionCertifiedReader TemplateConversionPartialInference
  TemplateConversionPartialSimulation.

Section StagedPrincipalReaders.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (ds : template_staged_declarations)
  (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds)
  (universes : template_universe_comparison).
Let declarations := staged_completed_view ds.
Context `{local_model : template_local_model declarations universes}.
Local Abbreviation exec := (template_local_exec).

Lemma staged_infer_source_constant Γ kn cb inst :
 declared_constant Σ kn cb ->
 template_local_call
   (request_infer (trans_local Γ) (trans (tConst kn inst)))
   (Some (trans (subst_instance inst cb.(cst_type)))).
Proof.
 intro declared. apply (template_local_returns_graph (request_infer (trans_local Γ) (trans (tConst kn inst))) eq_refl).
 change (template_local_exec
   (TemplatePartial.p_infer_step declarations TemplatePartial.call_whnf TemplatePartial.sort_of
     TemplatePartial.infer (trans_local Γ) (trans (tConst kn inst)))
   (Some (trans (subst_instance inst cb.(cst_type))))).
 cbn [TemplatePartial.p_infer_step trans TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw (staged_declared_constant wfΣ ds translated kn cb declared).
 rw trans_subst_instance. template_local_constructor.
Qed.

Lemma staged_infer_projection Γ p u pars s c X md id cd pd v args
 (declared : declared_projection Σ p md id cd pd)
 (count : #|args| = md.(ind_npars))
 (read : template_local_call (request_infer (trans_local Γ) (trans c)) (Some (trans X)))
 (exposed : template_local_call (request_whnf (trans_local Γ) (trans X))
   (Some (trans (tInd p.(proj_ind) v args)))) :
 template_local_call (request_infer (trans_local Γ) (trans (tProj p u pars s c)))
   (Some (trans (subst0 (c :: List.rev args) pd.(proj_type)@[v]))).
Proof.
 apply (template_local_returns_graph (request_infer (trans_local Γ) (trans (tProj p u pars s c))) eq_refl).
 change (template_local_exec
   (TemplatePartial.p_infer_step declarations TemplatePartial.call_whnf
     TemplatePartial.sort_of TemplatePartial.infer (trans_local Γ) (Ast.tProj p (trans c)))
   (Some (trans (subst0 (c :: List.rev args) pd.(proj_type)@[v])))).
 cbn [TemplatePartial.p_infer_step].
 eapply template_generic_bind; [apply template_generic_infer; exact read|].
 eapply template_generic_bind; [apply template_generic_head; exact exposed|].
 destruct (staged_declared_constructor_inductive wfΣ ds translated _ _ _ _ _ (proj1 declared))
   as [rawmd [rawid [[block metadata] lookup]]].
 change (template_local_exec
   (let '(head,arguments) := AstUtils.decompose_app
      (Ast.mkApps (Ast.tInd p.(proj_ind) v) (map trans args)) in
    match head with
    | Ast.tInd ind inst => if eqb ind p.(proj_ind) then
        TemplatePartial.action_bind (TemplatePartial.lift_option (template_inductive declarations ind))
          (fun pair => let '(md,id) := pair in
          TemplatePartial.action_bind
            (TemplatePartial.lift_option (nth_error id.(Ast.Env.ind_projs) p.(proj_arg)))
            (fun pd => TemplatePartial.lift_option
              (Some (template_projection_type inst pd (trans c) (firstn p.(proj_npars) arguments)))))
      else TemplatePartial.lift_option None
    | _ => TemplatePartial.lift_option None end)
   (Some (trans (subst0 (c :: List.rev args) pd.(proj_type)@[v])))).
 rw (AstUtils.decompose_app_mkApps (Ast.tInd p.(proj_ind) v) _ eq_refl)
   ReflectEq.eqb_refl lookup.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw (template_translated_projections _ _ _ _ _ _ metadata)
   nth_error_map (proj1 (proj2 declared)).
 cbn [option_map TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw firstn_map -(proj2 (proj2 declared)) -count firstn_all.
 unfold template_projection_type. cbn [trans_projection_body Ast.Env.proj_type].
 rw -trans_subst_instance trans_subst /= map_rev. template_local_constructor.
Qed.
Lemma staged_principal_case_reader Γ ci p c brs md id T
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (typed : typing Σ Γ (tCase ci p c brs) T) :
 template_local_call (request_infer (trans_local Γ) (trans (tCase ci p c brs)))
   (Some (trans (PCUICNormalSyntax.case_result_type ci md id p p.(pindices) c))).
Proof.
 destruct (ComputationalSoundness.annotated_case_parts typed)
   as [ps [md' [id' [declared' [returned [scrutinee [side branches]]]]]]].
 destruct (declared_inductive_inj
   (declared_inductive_to_gen (wfΣ := wfΣ) declared)
   (declared_inductive_to_gen (wfΣ := wfΣ) declared')) as [-> ->].
 destruct (staged_declared_eliminable_inductive wfΣ ds translated _ _ _ declared'
   (staged_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ typed declared'))
   as [rawmd [rawid [[block metadata] lookup]]].
 apply (template_local_returns_graph
   (request_infer (trans_local Γ) (trans (tCase ci p c brs))) eq_refl).
 change (exec (TemplatePartial.p_infer_step declarations TemplatePartial.call_whnf
   TemplatePartial.sort_of TemplatePartial.infer (trans_local Γ) (trans (tCase ci p c brs)))
   (Some (trans (PCUICNormalSyntax.case_result_type ci md id p p.(pindices) c)))).
 cbn [TemplatePartial.p_infer_step trans Ast.pinvert]. rw lookup.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw (template_case_motive_application wfΣ declared' scrutinee side block metadata).
 template_local_constructor.
Qed.

Definition staged_principal_reader_model : template_reader_model (Σ := Σ).
Proof.
 refine {| reader_head := fun Γ t h => template_local_call
     (request_whnf (trans_local Γ) (trans t)) (Some (trans h));
   reader_infer := fun Γ f T => template_local_call
     (request_infer (trans_local Γ) (trans f)) (Some (trans T));
   reader_spine := fun Γ T args R => exec
     (TemplatePartial.p_apply_type TemplatePartial.call_whnf (trans_local Γ) (trans T)
       (map (fun a => trans a.(aa_arg)) args)) (Some (trans R)) |}.
 - intros Γ f T declared. destruct declared.
   + now apply template_partial_infer_source_rel.
   + now apply staged_infer_source_constant.
 - intros Γ T. template_local_constructor.
 - intros Γ T nb sc sd D E a args R exposed rest.
   apply template_generic_apply_type_cons with (na := nb) (dom := trans D) (cod := trans E).
   + exact exposed.
   + rw -(trans_subst E [a.(aa_arg)] 0). exact rest.
 - intros Γ na sa sb A B f a T nb sc sd D E inferred exposed.
   cbn [trans]. rw trans_subst.
   eapply template_generic_infer_mkApp; eassumption.
 - intros. eapply staged_infer_projection; eassumption.
 - intros. eapply staged_principal_case_reader; eassumption.
 - intros Γ defs idx decl selected.
   apply (template_local_returns_graph (request_infer (trans_local Γ) (trans (tFix defs idx))) eq_refl).
   change (exec (TemplatePartial.p_infer_step declarations TemplatePartial.call_whnf
     TemplatePartial.sort_of TemplatePartial.infer (trans_local Γ) (trans (tFix defs idx))) (Some (trans decl.(dtype)))).
   cbn [TemplatePartial.p_infer_step trans]. rw nth_error_map selected.
   template_local_constructor.
 - intros Γ h T args R inferred applied.
   rw trans_mkApps. eapply template_generic_infer_mkApps; eassumption.
Defined.
End StagedPrincipalReaders.

Section CertifiedReaders.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 (ds : template_staged_declarations)
 (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds)
 (universes : template_universe_comparison).
Local Abbreviation csize c := (certified_derivation_size _ c).
Let declarations := staged_completed_view ds.
Let body := staged_split_step ds universes.
Local Instance principal_staged_model : template_local_model declarations universes :=
  staged_split_local_model ds universes.
Let model := staged_principal_reader_model wfΣ ds translated universes.

(** Every recursive exposure uses a strict subcertificate in the shared
    forest. The inferred type and the retained trace are chosen together. *)
Theorem staged_certified_neutral_reader Γ f n A s
 (cert : C.deep_neutral Σ Γ f n A s) :
 {T : term & {source : template_principal_source (Σ := Σ) Γ f T &
   typing Σ Γ f T *
   {trace : C.whred Σ Γ T A &
     (typing Σ Γ T (tSort s) * (csize trace < csize cert)) *
     (forall evidence : template_partial_evidence (Σ := Σ),
       csize cert <= comparison_forest_size evidence.1 ->
       (forall Δ U (query : template_head_task (Σ := Σ) Δ U),
         template_partial_evidence_lt
           (template_task_forest (task_head Δ U query), template_task_syntax (task_head Δ U query))
           evidence ->
         forall u, typing Σ Δ U (tSort u) ->
         graph body (split_local (request_whnf (trans_local Δ) (trans U)))
           (Some (trans query.(head_task_end)))) ->
       graph body (split_local (request_infer (trans_local Γ) (trans f))) (Some (trans T)))}}}.
Proof.
 destruct (template_neutral_principal_source wfΣ hInj hNorm Γ f n A s cert)
   as [T [source typed]].
 destruct (template_model_reader wfΣ hNorm hInj model _ cert _ source)
   as [trace [[sorted lower] read]].
 exists T, source. split; [exact typed|].
 exists trace. split; [exact (sorted, lower)|].
 intros evidence bounded earlier.
 apply (read _ bounded). intros Δ U query smaller.
 apply earlier. left. cbn [fst]. rw template_task_forest_size. exact smaller.
Qed.

Theorem staged_certified_spine_reader Γ h T args n R
 (cert : C.deep_spine Σ Γ h T args n R) evidence
 (bounded : csize cert <= comparison_forest_size evidence.1)
 (earlier : forall Δ U (query : template_head_task (Σ := Σ) Δ U),
   template_partial_evidence_lt
     (template_task_forest (task_head Δ U query), template_task_syntax (task_head Δ U query)) evidence ->
   forall u, typing Σ Δ U (tSort u) ->
   graph body (split_local (request_whnf (trans_local Δ) (trans U)))
     (Some (trans query.(head_task_end)))) :
 orec_returns body (template_split_import
   (TemplatePartial.p_apply_type TemplatePartial.call_whnf
     (trans_local Γ) (trans T) (map (fun a => trans a.(aa_arg)) args))) (Some (trans R)).
Proof.
 destruct (template_model_spine_reader wfΣ hNorm hInj model _ cert R
   (template_certified_spine_source _ cert)) as [same run].
 apply (run _ bounded). intros Δ U query lower.
 apply earlier. left. cbn [fst]. rw template_task_forest_size. exact lower.
Qed.
End CertifiedReaders.

Import TemplateConversionPrincipalOrder.
Section Induction.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 (ds : template_staged_declarations)
 (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds)
 (universes : template_universe_comparison).
Let body := staged_split_step ds universes.
Variable core_progress : template_partial_obligation (Σ := Σ) -> Prop.

Definition staged_principal_progress (request : template_principal_obligation (Σ := Σ)) : Prop :=
 match request with
 | principal_core q => core_progress q
 | principal_read Γ f =>
     exists T, ∥ template_principal_source (Σ := Σ) Γ f T * typing Σ Γ f T ∥ /\
       graph body (split_local (request_infer (trans_local Γ) (trans f))) (Some (trans T))
 | principal_apply Γ T args =>
     exists R, ∥ template_principal_spine (Σ := Σ) Γ T args R ∥ /\
       orec_returns body (template_split_import (TemplatePartial.p_apply_type TemplatePartial.call_whnf
         (trans_local Γ) (trans T) (map (fun a => trans a.(aa_arg)) args))) (Some (trans R))
 end.

(** Only the core comparison/evaluation cases remain obligations of the
    caller. The inference and spine cases are proved here, using the same
    recursive hypothesis that handles singleton guards. *)
Theorem staged_principal_simulation_induction
 (head_progress : forall Γ U (query : template_head_task (Σ := Σ) Γ U),
   core_progress (partial_evaluation (task_head Γ U query)) ->
   forall u, typing Σ Γ U (tSort u) ->
   graph body (split_local (request_whnf (trans_local Γ) (trans U))) (Some (trans query.(head_task_end))))
 (step : forall parent evidence, template_partial_represents parent evidence ->
   (forall child residual, template_principal_represents child residual ->
      template_partial_evidence_lt residual evidence -> staged_principal_progress child) ->
   core_progress parent) :
 forall request, ∥ {evidence & template_principal_represents request evidence} ∥ ->
   staged_principal_progress request.
Proof.
 assert (progress : forall evidence request,
   template_principal_represents request evidence -> staged_principal_progress request).
 { intro evidence. induction (template_partial_evidence_well_founded evidence)
     as [evidence accessible earlier].
   intros request represented. destruct request as [parent|Γ f|Γ T args].
   - apply (step parent evidence represented). intros child residual selected lower.
     exact (earlier residual lower child selected).
   - cbn [template_principal_represents] in represented.
     destruct represented as [n [A [s [cert ->]]]].
     destruct (staged_certified_neutral_reader wfΣ hNorm hInj ds translated universes Γ f n A s cert)
       as [T [source [typed [trace [[sorted smaller] read]]]]].
     exists T. split; [exact (sq (source, typed))|].
     apply (read ([pack_comparison_certificate cert], 0));
       [change (certified_derivation_size _ cert <= certified_derivation_size _ cert + 0); lia|].
     intros Δ U query lower u typedU. apply (head_progress Δ U query) with (u := u); [|exact typedU].
     exact (earlier _ lower (principal_core (partial_evaluation (task_head Δ U query))) eq_refl).
   - cbn [template_principal_represents] in represented.
     destruct represented as [h [n [A [cert ->]]]].
     exists A. split; [exact (sq (template_certified_spine_source _ cert))|].
     apply (staged_certified_spine_reader wfΣ hNorm hInj ds translated universes Γ h T args n A cert
       ([pack_comparison_certificate cert], 0));
       [change (certified_derivation_size _ cert <= certified_derivation_size _ cert + 0); lia|].
     intros Δ U query lower u typed. apply (head_progress Δ U query) with (u := u); [|exact typed].
     exact (earlier _ lower (principal_core (partial_evaluation (task_head Δ U query))) eq_refl). }
 intros request [[evidence represented]]. exact (progress evidence request represented).
Qed.
End Induction.
