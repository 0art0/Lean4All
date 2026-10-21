(* Distributed under the terms of the MIT license. *)
(** Record eta compares the parameters and projections retained by each
    operand's original normalization certificate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection PCUICGlobalEnv PCUICCtxInst
 PCUICConversionBoundary PCUICEquality PCUICLiftSubst PCUICContextSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICNormalSound.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionRank TemplateConversionTypeOrigins TemplateConversionPartialOrder TemplateConversionGlobalPositive
 TemplateConversionEnvironment TemplateConversionRecordTelescope TemplateConversionPartialSimulation
 PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete
 PCUICConversionCongruence TemplateConversionTranslation TemplateConversionCase
 TemplateConversionTwoContexts TemplateConversionTwoContextsGraph
 TemplateConversionTwoContextsLocalModel TemplateConversionTwoContextsNeutralValues
 TemplateConversionTwoContextsFunctions TemplateConversionTwoContextsArgumentAgreement
 TemplateConversionTwoContextsTelescopes TemplateConversionTwoContextsTelescopeArguments
 TemplateConversionTwoContextsValueEndpoints PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Lemma template_split_instance_telescope_shape tel inst inst' :
 Forall2 template_split_telescope_shape (List.rev (subst_instance inst tel))
   (List.rev (subst_instance inst' tel)).
Proof.
 apply Forall2_rev. induction tel as [|[na [b|] A s] tel ih]; constructor; try exact ih;
   split; reflexivity.
Qed.
Lemma template_split_cstr_telescope_shape ind md cd inst inst' :
 Forall2 template_split_telescope_shape (List.rev (cstr_telescope ind md cd inst))
   (List.rev (cstr_telescope ind md cd inst')).
Proof.
 unfold cstr_telescope, app_context. rw !List.rev_app_distr.
 apply Forall2_app; apply template_split_instance_telescope_shape.
Qed.

Section Records.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Let universes := template_constraint_universes Σ.
Let body := TemplateSplit.step declarations universes.
Local Abbreviation exec := (orec_returns body).

Lemma template_split_record_graph Γ Δ ind inst args inst' args' t u f g s r md id cd answer
 (declared : declared_constructor Σ (ind,0) md id cd) (record : eta_record id = true)
 (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
 (consistent' : consistent_instance_ext Σ md.(ind_universes) inst')
 (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst')
 (nonproof : Sort.is_sprop s = false)
 (shortcut : template_partial_shortcut (trans t) (trans u) = false)
 (left_head : graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans f)))
 (right_head : graph body (split_local (request_whnf (trans_local Δ) (trans u))) (Some (trans g)))
 (walk : exec (TemplateSplit.telescope (trans_local Γ) (trans_local Δ) [] []
   (trans_local (List.rev (cstr_telescope ind md cd inst)))
   (trans_local (List.rev (cstr_telescope ind md cd inst')))
   (map trans (args ++ PCUICCumulativitySpec.record_projections ind md id inst args f))
   (map trans (args' ++ PCUICCumulativitySpec.record_projections ind md id inst' args' g))) (Some answer)) :
 graph body (split_compare (trans_local Γ) (trans (tInd ind inst args)) s
   (trans_local Δ) (trans (tInd ind inst' args')) r (trans t) (trans u)) (Some answer).
Proof.
 destruct (template_declared_inductive wfΣ translated (proj1 declared))
   as [rmd [rid [[block one] lookup]]].
 apply (orec_returns_graph body (split_compare _ _ _ _ _ _ _ _)).
 change (exec (TemplateSplit.compare_step declarations universes (trans_local Γ)
   (trans (tInd ind inst args)) s (trans_local Δ) (trans (tInd ind inst' args')) r (trans t) (trans u)) (Some answer)).
 unfold TemplateSplit.compare_step. rw shortcut nonproof. cbn [andb].
 eapply template_split_bind.
 { apply template_split_head. apply (template_partial_simulate_ind declarations universes
     (model := template_split_local_model declarations universes)). }
 eapply template_split_bind.
 { apply template_split_head. apply (template_partial_simulate_ind declarations universes
     (model := template_split_local_model declarations universes)). }
 rw (template_split_nonproduct_match (trans (tInd ind inst args))
   (trans (tInd ind inst' args')) _ _ _ ltac:(destruct args; exact I)
   ltac:(destruct args'; exact I)).
 eapply template_split_bind; [apply template_split_head; exact left_head|].
 eapply template_split_bind; [apply template_split_head; exact right_head|].
 cbn [trans]. rw !AstUtils.decompose_app_mkApps; try reflexivity.
 cbn [fst snd]. rw lookup (template_translated_eta_record _ _ _ _ _ _ one) record.
 cbn [orb]. rw ReflectEq.eqb_refl.
 unfold TemplateSplit.record_step. rw lookup.
 cbn [TemplateSplit.bind TemplateSplit.pure orec_bind].
 rw (template_translated_inductive_constructors _ _ _ _ _ _ one) nth_error_map (proj2 declared).
 cbn [TemplateSplit.bind TemplateSplit.pure orec_bind].
 apply normal_instance_eqb_spec in instances.
 apply template_split_and_true.
 { change (exec (TemplateSplit.pure ((template_constraint_universes Σ).(template_instance_compare) inst inst')) (Some true)).
   rw template_constraint_instance_eqb instances. constructor. }
 rw (template_constructor_telescope_trans ind md cd rmd inst block consistent)
   (template_constructor_telescope_trans ind md cd rmd inst' block consistent').
 rw !map_app in walk.
 rw (template_record_projections_trans ind md id rmd rid inst args f _ _ _ _ block one)
   (template_record_projections_trans ind md id rmd rid inst' args' g _ _ _ _ block one) in walk.
 exact walk.
Qed.

Theorem template_split_record_walk_agreement (parent : origin_view_problem (Σ := Σ))
 ind inst args inst' args' md id cd
 (shape : parent.(origin_request).(problem_type) = tInd ind inst args)
 (own_shape : parent.(request_origin).(origin_type) = tInd ind inst' args')
 (declared : declared_constructor Σ (ind,0) md id cd) (record : eta_record id = true)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (headL : ∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
 (headR : ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
 evidence (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (earlier : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child) :
 exists answer, exec (TemplateSplit.telescope (trans_local parent.(origin_request).(problem_context))
     (trans_local parent.(request_origin).(origin_context)) [] []
     (trans_local (List.rev (cstr_telescope ind md cd inst)))
     (trans_local (List.rev (cstr_telescope ind md cd inst')))
     (map trans (args ++ PCUICCumulativitySpec.record_projections ind md id inst args parent.(origin_request).(problem_left)))
     (map trans (args' ++ PCUICCumulativitySpec.record_projections ind md id inst' args' parent.(origin_request).(problem_right)))) (Some answer) /\
   (answer = true <-> ∥ cumulSpec0 typing Σ parent.(origin_request).(problem_context) Conv
     parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) parent.(origin_request).(problem_type) ∥).
Proof.
 pose proof parent.(origin_request).(problem_left_typed) as ht. rw shape in ht.
 pose proof parent.(origin_request).(problem_right_typed) as hu. rw shape in hu.
 pose proof parent.(request_origin).(origin_right_typed) as own. rw own_shape in own.
 pose proof (origin_typed_common (sq wfΣ) parent.(request_origin)) as commonOwn. rw own_shape in commonOwn.
 pose proof parent.(origin_request).(problem_type_sorted) as [sorted]. rw shape in sorted.
 pose proof (origin_sorted_common (sq wfΣ) parent.(request_origin)) as [ownSorted]. rw own_shape in ownSorted.
 pose proof (origin_assigned_type_conversion (sq wfΣ) parent.(request_origin)) as [converted].
 rw shape own_shape in converted.
 destruct (property1_ind_injective hInj _ _ _ _ _ _ _ _ _ sorted ownSorted converted)
   as [md' [id' [declared' [ci [ci' [instances parameters']]]]]].
 pose (parameters := ind_node_conv_walk_at (sq hInj) wfΣ (proj1 declared) sorted ownSorted converted).
 pose (annotations := record_eta_annotations (sq wfΣ) declared record hu commonOwn instances parameters).
 pose (commonWalk := record_eta_walk (sq wfΣ) declared record hu).
 pose (ownCommonWalk := telescope_change_right (sq wfΣ) _ _ _ _ _
   (map_squash (fun walk => cumul_ctx_inst_refl_typed walk) commonWalk) annotations).
 pose proof (rightTyped := telescope_right_typing (sq wfΣ) _ _ _ _
   (record_eta_telescope_wf (sq wfΣ) declared ht) ownCommonWalk).
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 destruct represented as [[certL [certR [forest [repL repR]]]] syntax].
 destruct (retained_record_arguments (sq wfΣ) (sq hInj) (sq hNorm)
   parent.(origin_request) ind inst args md id cd shape declared record value nonproof headL certL repL)
   as [n [argsL smallerL]].
 destruct (retained_record_arguments (sq wfΣ) (sq hInj) (sq hNorm)
   (origin_problem parent.(request_origin)) ind inst' args' md id cd own_shape declared record value own_nonproof headR certR repR)
   as [m [argsR smallerR]].
 assert (bounded : certified_derivation_size _ argsL + certified_derivation_size _ argsR <=
   comparison_forest_size evidence.1).
 { rw forest. change (certified_derivation_size _ argsL + certified_derivation_size _ argsR <=
     comparison_certificate_size certL + (comparison_certificate_size certR + 0)).
   change (certified_derivation_size _ argsL < comparison_certificate_size certL) in smallerL.
   change (certified_derivation_size _ argsR < comparison_certificate_size certR) in smallerR. lia. }
 destruct (record_eta_telescope_wf (sq wfΣ) declared ht) as [localL].
 destruct (record_eta_telescope_wf (sq wfΣ) declared own) as [localR].
 destruct rightTyped as [rightTyped].
 destruct (template_split_declared_arguments_from_shared_order wfΣ hInj hNorm declarations _ _
   parent.(request_origin).(origin_contexts) evidence earlier _ _ _ _ n m argsL argsR
   Sort.type0 (tSort Sort.type0) Sort.type0 (tSort Sort.type0) localL localR rightTyped bounded)
   as [answer [computed [correct shortcuts]]].
 destruct (template_split_args_reindex _ _ _ _ _ (eq_sym (subst_telescope_empty 0 _)) argsL) as [argsL' sizeL].
 destruct (template_split_args_reindex _ _ _ _ _ (eq_sym (subst_telescope_empty 0 _)) argsR) as [argsR' sizeR].
 assert (walk : exec (TemplateSplit.telescope (trans_local parent.(origin_request).(problem_context))
   (trans_local parent.(request_origin).(origin_context)) [] []
   (trans_local (List.rev (cstr_telescope ind md cd inst)))
   (trans_local (List.rev (cstr_telescope ind md cd inst')))
   (map trans (args ++ PCUICCumulativitySpec.record_projections ind md id inst args parent.(origin_request).(problem_left)))
   (map trans (args' ++ PCUICCumulativitySpec.record_projections ind md id inst' args' parent.(origin_request).(problem_right)))) (Some answer)).
 { apply (template_split_telescope_from_arguments declarations universes _ _ _ _ [] [] _ _ n m argsL' argsR'
     Sort.type0 (tSort Sort.type0) Sort.type0 (tSort Sort.type0) answer).
   - apply template_split_cstr_telescope_shape.
   - now rw !subst_empty. }
 exists answer. split.
 - exact walk.
 - split.
   + intro accepted. pose proof (convertedWalk := proj1 correct accepted).
     assert (typedWalk : ∥ cumul_ctx_inst (typed_cumul (Σ := Σ)) parent.(origin_request).(problem_context)
       (args ++ PCUICCumulativitySpec.record_projections ind md id inst args parent.(origin_request).(problem_left))
       (args' ++ PCUICCumulativitySpec.record_projections ind md id inst' args' parent.(origin_request).(problem_right))
       (List.rev (cstr_telescope ind md cd inst)) ∥).
     { destruct convertedWalk as [w]. apply sq. eapply cumul_ctx_inst_impl; [exact w|].
       intros a b T c. exact (c, cumul_typing wfΣ _ Conv a b T c). }
     rw shape. exact (record_eta_conversion_walk (sq wfΣ) declared record ht hu
       (telescope_change_right (sq wfΣ) _ _ _ _ _ typedWalk (conversion_pairs_sym _ _ _ annotations))).
   + intro conversion. rw shape in conversion. apply correct.
     pose (related := telescope_change_right (sq wfΣ) _ _ _ _ _
       (record_eta_conversion_walk_inverse (sq wfΣ) declared record ht hu conversion) annotations).
     destruct related as [related]. apply sq. eapply cumul_ctx_inst_impl; [exact related|].
     intros a b T c. exact c.1.
Qed.
Theorem template_split_record_agreement (parent : origin_view_problem (Σ := Σ))
 ind inst args inst' args' md id cd
 (shape : parent.(origin_request).(problem_type) = tInd ind inst args)
 (own_shape : parent.(request_origin).(origin_type) = tInd ind inst' args')
 (declared : declared_constructor Σ (ind,0) md id cd) (record : eta_record id = true)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false)
 evidence (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child) :
 template_split_value_agreement declarations parent.
Proof.
 pose proof represented as retained.
 destruct represented as [[left [right [forest [repL repR]]]] syntax].
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 destruct (template_partial_problem_head parent.(origin_request) left value nonproof repL) as [queryL smallerL].
 destruct (template_partial_problem_head (origin_problem parent.(request_origin)) right value own_nonproof repR) as [queryR smallerR].
 destruct (template_split_retained_value_endpoints wfΣ hInj hNorm parent evidence retained value nonproof queryL queryR)
   as [typedL [typedR [convertedR endpoints]]].
 cbn zeta in endpoints. destruct endpoints as [residual [selected [bounded [strict conversion]]]].
 pose (endpoint := template_split_value_endpoints wfΣ parent queryL.(head_task_end) queryR.(head_task_end) typedL typedR convertedR).
 assert (earlier_endpoints : forall child child_evidence, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) child_evidence ->
   template_partial_evidence_lt child_evidence (residual,0) -> template_split_value_agreement declarations child).
 { intros child child_evidence kind child_selected smaller.
   apply (earlier child child_evidence kind child_selected). left.
   unfold template_partial_evidence_lt in smaller. cbn [fst snd] in smaller.
   destruct smaller as [smaller|[same impossible]]; lia. }
 destruct (template_split_record_walk_agreement endpoint ind inst args inst' args' md id cd
   shape own_shape declared record eq_refl nonproof (sq queryL.(head_task_stop)) (sq queryR.(head_task_stop))
   (residual,0) selected earlier_endpoints) as [answer [walk correct]].
 assert (head_lower : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_head_task_size query < comparison_certificate_size left \/
   template_head_task_size query < comparison_certificate_size right ->
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence).
 { intros Γ t query small. left. cbn [fst]. rw template_task_forest_size forest.
   change (template_head_task_size query < comparison_certificate_size left + (comparison_certificate_size right + 0)). lia. }
 destruct parent.(origin_request).(problem_left_typed) as [sourceL].
 destruct parent.(request_origin).(origin_right_typed) as [sourceR].
 pose proof (runL := earlier_heads _ _ queryL (head_lower _ _ queryL (or_introl smallerL)) _ sourceL).
 pose proof (runR := earlier_heads _ _ queryR (head_lower _ _ queryR (or_intror smallerR)) _ sourceR).
 pose proof parent.(origin_request).(problem_type_sorted) as [sorted]. rw shape in sorted.
 pose proof (origin_sorted_common (sq wfΣ) parent.(request_origin)) as [ownSorted]. rw own_shape in ownSorted.
 pose proof (origin_assigned_type_conversion (sq wfΣ) parent.(request_origin)) as [converted].
 rw shape own_shape in converted.
 destruct (property1_ind_injective hInj _ _ _ _ _ _ _ _ _ sorted ownSorted converted)
   as [md' [id' [declared' [ci [ci' [instances parameters]]]]]].
 exists answer. split.
 - rw shape in sourceL. rw own_shape in sourceR. rw shape own_shape.
   exact (template_split_record_graph _ _ ind inst args inst' args'
     parent.(origin_request).(problem_left) parent.(origin_request).(problem_right)
     queryL.(head_task_end) queryR.(head_task_end)
     parent.(origin_request).(problem_sort) parent.(request_origin).(origin_sort) md id cd answer declared record
     (annotated_scrutinee_instance (wfΣ := wfΣ) (proj1 declared) sourceL)
     (annotated_scrutinee_instance (wfΣ := wfΣ) (proj1 declared) sourceR)
     instances nonproof shortcut runL runR walk).
 - exact (iff_trans correct (iff_sym conversion)).
Qed.

End Records.


Record template_split_record_frame {cf : checker_flags} {Σ : global_env_ext}
 (parent : origin_view_problem (Σ := Σ)) : Type := {
 split_record_ind : inductive;
 split_record_instance : Instance.t;
 split_record_arguments : list term;
 split_record_own_instance : Instance.t;
 split_record_own_arguments : list term;
 split_record_block : mutual_inductive_body;
 split_record_body : one_inductive_body;
 split_record_constructor : constructor_body;
 split_record_type_shape : parent.(origin_request).(problem_type) =
   tInd split_record_ind split_record_instance split_record_arguments;
 split_record_own_shape : parent.(request_origin).(origin_type) =
   tInd split_record_ind split_record_own_instance split_record_own_arguments;
 split_record_declared : declared_constructor Σ (split_record_ind,0)
   split_record_block split_record_body split_record_constructor;
 split_record_eta : eta_record split_record_body = true
}.

Definition template_split_record_view {cf : checker_flags} {Σ : global_env_ext}
 (parent : origin_view_problem (Σ := Σ)) : option (template_split_record_frame parent).
Proof.
 refine (match parent.(origin_request).(problem_type) as T return
   parent.(origin_request).(problem_type) = T -> _ with
 | tInd ind inst args => fun shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(request_origin).(origin_type) as T return
   parent.(request_origin).(origin_type) = T -> _ with
 | tInd ind' inst' args' => fun own_shape => _ | _ => fun _ => None end eq_refl).
 destruct (eqb ind' ind) eqn:family; [|exact None].
 apply ReflectEq.eqb_eq in family. subst ind'.
 destruct (lookup_inductive Σ ind) as [[md id]|] eqn:lookup; [|exact None].
 destruct (nth_error id.(ind_ctors) 0) as [cd|] eqn:ctor; [|exact None].
 destruct (eta_record id) eqn:record; [|exact None].
 assert (declared : declared_constructor Σ (ind,0) md id cd).
 { split; [|exact ctor]. apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
 exact (Some {| split_record_type_shape := shape; split_record_own_shape := own_shape;
   split_record_declared := declared; split_record_eta := record |}).
Defined.

Theorem template_split_record_frame_agreement {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (parent : origin_view_problem (Σ := Σ)) (frame : template_split_record_frame parent)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false)
 evidence (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T ->
   graph (TemplateSplit.step declarations (template_constraint_universes Σ))
     (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child) :
 template_split_value_agreement declarations parent.
Proof.
 destruct frame. eapply template_split_record_agreement; eassumption.
Qed.
