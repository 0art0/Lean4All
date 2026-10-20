(* Distributed under the terms of the MIT license. *)
(** Primitive inference graph rules. Projection inference uses the actual
    scrutinee instance and parameters rather than the stored annotations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
 PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique
 PCUICConversionBoundary PCUICWfUniverses PCUICClosedTyp PCUICCases PCUICGlobalEnv
 PCUICInduction PCUICSize PCUICAnnotatedProjection PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComplete PCUICComputationalNormalSound.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
 TemplateConversionContexts TemplateConversionInference TemplateConversionInferenceSoundness TemplateConversionProjection
 TemplateConversionGlobalSoundness TemplateConversionCase TemplateConversionEnvironment
 TemplateConversionPartial TemplateConversionPartialGraph TemplateConversionPartialProgress
 TemplateConversionPartialInference TemplateConversionPartialSimulation PartialFixpointGraph
 TemplateConversionTwoContexts TemplateConversionTwoContextsGraph TemplateConversionTwoContextsInference
 TemplateConversionPartialReaderProgress TemplateConversionPrincipalReaderOrder
 TemplateConversionPrincipalSources TemplateConversionCertifiedReader
 TemplateConversionRank TemplateConversionPartialOrder PCUICCertifiedComparisonOrder.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Immediate.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplateSplit.step declarations universes.
Local Abbreviation exec tree := (orec_returns body (template_split_import tree)).

Lemma template_split_immediate_inference Γ t A fuel
 (immediate : template_partial_immediate_reader t)
 (computed : template_infer declarations universes fuel Γ t = Some A) :
 graph body (split_local (request_infer Γ t)) (Some A).
Proof.
 destruct fuel as [|fuel]; [discriminate computed|].
 apply (orec_returns_graph body (split_local (request_infer Γ t))).
 change (exec
   (TemplatePartial.p_infer_step declarations TemplatePartial.call_whnf
     TemplatePartial.sort_of TemplatePartial.infer Γ t) (Some A)).
 destruct t; cbn [template_partial_immediate_reader] in immediate; try contradiction.
 all: try match type of immediate with ex _ => destruct immediate as [indices indices_ready] end.
 all: cbn [template_infer template_infer_step] in computed.
 all: cbn [TemplatePartial.p_infer_step TemplatePartial.action_bind
   TemplatePartial.lift_option orec_bind].
 all: try (rw indices_ready in computed |- *).
 all: repeat match type of computed with
   | context [match ?x with _ => _ end] => destruct x eqn:?; try discriminate computed
   end.
 all: try (rw computed; constructor).
 all: try (injection computed as <-); constructor.
Qed.
End Immediate.

Section Sources.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Let body := TemplateSplit.step declarations universes.
Local Abbreviation exec tree := (orec_returns body (template_split_import tree)).
Lemma template_split_infer_source_rel Γ i d :
 nth_error Γ i = Some d ->
 graph (TemplateSplit.step declarations universes)
   (split_local (request_infer (trans_local Γ) (trans (tRel i))))
   (Some (trans (lift (S i) 0 d.(decl_type)))).
Proof.
 intro found. apply (orec_returns_graph _ (split_local (request_infer (trans_local Γ) (trans (tRel i))))).
 change (exec
   (TemplatePartial.p_infer_step declarations TemplatePartial.call_whnf TemplatePartial.sort_of
     TemplatePartial.infer (trans_local Γ) (trans (tRel i)))
   (Some (trans (lift (S i) 0 d.(decl_type))))).
 cbn [TemplatePartial.p_infer_step trans].
 rw /trans_local nth_error_map found /= /trans_decl /= trans_lift.
 constructor.
Qed.
Lemma template_split_infer_source_constant Γ kn cb inst :
 declared_constant Σ kn cb ->
 graph (TemplateSplit.step declarations universes)
   (split_local (request_infer (trans_local Γ) (trans (tConst kn inst))))
   (Some (trans (subst_instance inst cb.(cst_type)))).
Proof.
 intro declared. apply (orec_returns_graph _ (split_local (request_infer (trans_local Γ) (trans (tConst kn inst))))).
 change (exec
   (TemplatePartial.p_infer_step declarations TemplatePartial.call_whnf TemplatePartial.sort_of
     TemplatePartial.infer (trans_local Γ) (trans (tConst kn inst)))
   (Some (trans (subst_instance inst cb.(cst_type))))).
 cbn [TemplatePartial.p_infer_step trans TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw (template_declared_constant wfΣ translated kn cb declared).
 rw trans_subst_instance. constructor.
Qed.

Lemma template_split_infer_projection Γ p u pars s c X md id cd pd v args
 (declared : declared_projection Σ p md id cd pd)
 (count : #|args| = md.(ind_npars))
 (read : graph body (split_local (request_infer (trans_local Γ) (trans c))) (Some (trans X)))
 (exposed : graph body (split_local (request_whnf (trans_local Γ) (trans X)))
   (Some (trans (tInd p.(proj_ind) v args)))) :
 graph body (split_local (request_infer (trans_local Γ) (trans (tProj p u pars s c))))
   (Some (trans (subst0 (c :: List.rev args) pd.(proj_type)@[v]))).
Proof.
 apply (orec_returns_graph body (split_local (request_infer (trans_local Γ) (trans (tProj p u pars s c))))).
 change (exec
   (TemplatePartial.p_infer_step declarations TemplatePartial.call_whnf
     TemplatePartial.sort_of TemplatePartial.infer (trans_local Γ) (Ast.tProj p (trans c)))
   (Some (trans (subst0 (c :: List.rev args) pd.(proj_type)@[v])))).
 cbn [TemplatePartial.p_infer_step].
 eapply template_split_import_action_bind; [apply template_split_import_infer; exact read|].
 eapply template_split_import_action_bind; [apply template_split_import_head; exact exposed|].
 destruct (template_declared_inductive wfΣ translated (proj1 (proj1 declared)))
   as [rawmd [rawid [[block metadata] lookup]]].
 change (exec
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
 rw -trans_subst_instance trans_subst /= map_rev. constructor.
Qed.
Lemma template_split_case_reader Γ ci p c brs md id T
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (typed : typing Σ Γ (tCase ci p c brs) T) :
 graph body (split_local (request_infer (trans_local Γ) (trans (tCase ci p c brs))))
   (Some (trans (C.case_result_type ci md id p p.(pindices) c))).
Proof.
 destruct (ComputationalSoundness.annotated_case_parts typed)
   as [ps [md' [id' [declared' [returned [scrutinee [side branches]]]]]]].
 pose proof (same := declared_inductive_inj
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared')).
 destruct same as [-> ->].
 destruct (template_declared_inductive wfΣ translated declared')
   as [rawmd [rawid [[block body'] lookup]]].
 apply (template_split_immediate_inference declarations universes (trans_local Γ)
   (trans (tCase ci p c brs)) _ 1).
 - eexists. reflexivity.
 - rw template_infer_next /template_infer_step /= lookup.
   exact (template_case_motive_application wfΣ declared' scrutinee side block body').
Qed.


Definition template_split_reader_model : template_reader_model (Σ := Σ).
Proof.
 refine {| reader_head := fun Γ t h => graph body
     (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans h));
   reader_infer := fun Γ f T => graph body
     (split_local (request_infer (trans_local Γ) (trans f))) (Some (trans T));
   reader_spine := fun Γ T args R => exec
     (TemplatePartial.p_apply_type TemplatePartial.call_whnf (trans_local Γ) (trans T)
       (map (fun a => trans a.(aa_arg)) args)) (Some (trans R)) |}.
 - intros Γ f T declared. destruct declared.
   + now apply template_split_infer_source_rel.
   + now apply template_split_infer_source_constant.
 - intros Γ T. constructor.
 - intros Γ T nb sc sd D E a args R exposed rest.
   apply template_split_apply_type_cons with (na := nb) (dom := trans D) (cod := trans E).
   + exact exposed.
   + rw -(trans_subst E [a.(aa_arg)] 0). exact rest.
 - intros Γ na sa sb A B f a T nb sc sd D E inferred exposed.
   cbn [trans]. rw trans_subst.
   eapply template_split_infer_mkApp; eassumption.
 - intros. eapply template_split_infer_projection; eassumption.
 - intros. eapply template_split_case_reader; eassumption.
 - intros Γ ds idx decl selected.
   apply (template_split_immediate_inference declarations universes (trans_local Γ)
     (trans (tFix ds idx)) _ 1 I).
   exact (template_infer_trans_fix declarations universes 0 Γ ds idx decl selected).
 - intros Γ h T args R inferred applied.
   rw trans_mkApps. eapply template_split_infer_mkApps; eassumption.
Defined.
End Sources.

Section CertifiedReaders.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Local Abbreviation csize c := (certified_derivation_size _ c).
Let body := TemplateSplit.step declarations universes.
Let model := template_split_reader_model wfΣ translated universes.

(** Every recursive exposure uses a strict subcertificate in the shared
    forest. The inferred type and the retained trace are chosen together. *)
Theorem template_split_certified_neutral_reader Γ f n A s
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

Theorem template_split_certified_spine_reader Γ h T args n R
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
