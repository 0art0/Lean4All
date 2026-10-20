(* Distributed under the terms of the MIT license. *)
(** Constructor values compare their retained dependent arguments in the
    two source contexts. Nonrecord constructor injectivity supplies rejection. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICAnnotatedCumulTyping PCUICGlobalEnv PCUICCtxInst PCUICConversionBoundary PCUICEquality.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICNormalSound.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTypeOrigins TemplateConversionPartialOrder TemplateConversionGlobalPositive
 TemplateConversionEnvironment TemplateConversionRecordTelescope TemplateConversionPartialSimulation
 PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete
 PCUICConversionCongruence PCUICConstructorComparison
 TemplateConversionTwoContexts TemplateConversionTwoContextsGraph
 TemplateConversionTwoContextsLocalModel TemplateConversionTwoContextsNeutralValues
 TemplateConversionTwoContextsArgumentAgreement TemplateConversionTwoContextsGlobalAgreement PartialFixpointGraph.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Constructors.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Let body := TemplateSplit.step declarations universes.

Lemma template_split_nonrecord_inductive ind md id inst args
 (declared : declared_inductive Σ ind md id) (nonrecord : eta_record id = false) :
 template_split_nonrecord declarations (trans (tInd ind inst args)).
Proof.
 unfold template_split_nonrecord. cbn [trans].
 rw (AstUtils.decompose_app_mkApps (Ast.tInd _ _) _ eq_refl).
 cbn [fst template_split_record_head].
 destruct (template_declared_inductive wfΣ translated declared)
   as [rmd [rid [[block one] lookup]]].
 rw lookup (template_translated_eta_record _ _ _ _ _ _ one). exact nonrecord.
Qed.

Lemma template_split_constructor_value_graph Γ Δ ind inst params own_inst own_params
 k k' u u' args args' s r md id answer
 (declared : declared_inductive Σ ind md id) (nonrecord : eta_record id = false)
 (nonproof : Sort.is_sprop s = false)
 (computed : graph body (split_neutral (trans_local Γ) (trans_local Δ)
   (trans (tConstruct ind k u args)) (trans (tConstruct ind k' u' args'))) (Some answer)) :
 graph body (split_compare (trans_local Γ) (trans (tInd ind inst params)) s
   (trans_local Δ) (trans (tInd ind own_inst own_params)) r
   (trans (tConstruct ind k u args)) (trans (tConstruct ind k' u' args'))) (Some answer).
Proof.
 apply template_split_neutral_value_step.
 - now rw nonproof.
 - destruct params; exact I.
 - destruct own_params; exact I.
 - exact (template_split_nonrecord_inductive _ _ _ _ _ declared nonrecord).
 - exact (template_split_nonrecord_inductive _ _ _ _ _ declared nonrecord).
 - destruct args; exact I.
 - destruct args'; exact I.
 - apply (template_partial_simulate_ind declarations universes (model := template_split_local_model declarations universes)).
 - apply (template_partial_simulate_ind declarations universes (model := template_split_local_model declarations universes)).
 - apply (template_partial_simulate_constructor declarations universes (model := template_split_local_model declarations universes)).
 - apply (template_partial_simulate_constructor declarations universes (model := template_split_local_model declarations universes)).
 - exact computed.
Qed.

Theorem template_split_constructor_agreement (parent : origin_view_problem (Σ := Σ))
 ind k inst args k' inst' args' md id cd cd' result_inst params own_inst own_params
 (shape : parent.(origin_request).(problem_left) = tConstruct ind k inst args)
 (right_shape : parent.(origin_request).(problem_right) = tConstruct ind k' inst' args')
 (type_shape : parent.(origin_request).(problem_type) = tInd ind result_inst params)
 (own_shape : parent.(request_origin).(origin_type) = tInd ind own_inst own_params)
 (declared : declared_constructor Σ (ind,k) md id cd)
 (declared' : declared_constructor Σ (ind,k') md id cd')
 (nonrecord : eta_record id = false)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 evidence (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (earlier : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child) :
 template_split_value_agreement declarations parent.
Proof.
 pose proof parent.(origin_request).(problem_left_typed) as [left]. rw shape in left.
 pose proof parent.(origin_request).(problem_right_typed) as [common]. rw right_shape in common.
 pose proof parent.(request_origin).(origin_right_typed) as [own]. rw right_shape in own.
 destruct (construct_node_data (sq wfΣ) declared (sq left)) as [[consistent _]].
 destruct (construct_node_data (sq wfΣ) declared' (sq own)) as [[consistent' _]].
 assert (own_nonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rw (origin_relevance (sq wfΣ) (sq hInj) (sq hNorm) parent.(request_origin)). exact nonproof. }
 destruct represented as [[certL [certR [forest [representedL representedR]]]] syntax].
 destruct (retained_constructor_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   parent.(origin_request) ind k inst args md id cd result_inst params
   shape type_shape declared nonrecord value nonproof certL representedL) as [n [argsL smallerL]].
 destruct (retained_constructor_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   (origin_problem parent.(request_origin)) ind k' inst' args' md id cd' own_inst own_params
   right_shape own_shape declared' nonrecord value own_nonproof certR representedR) as [m [argsR smallerR]].
 assert (bounded : certified_derivation_size _ argsL + certified_derivation_size _ argsR <=
   comparison_forest_size evidence.1).
 { rw forest. change (certified_derivation_size _ argsL + certified_derivation_size _ argsR <=
     comparison_certificate_size certL + (comparison_certificate_size certR + 0)).
   change (certified_derivation_size _ argsL < comparison_certificate_size certL) in smallerL.
   change (certified_derivation_size _ argsR < comparison_certificate_size certR) in smallerR. lia. }
 destruct (template_split_constructor_node_agreement wfΣ hInj hNorm translated
   parent.(origin_request).(problem_context) parent.(request_origin).(origin_context)
   parent.(request_origin).(origin_contexts) evidence earlier
   ind k inst args md id cd n _ declared consistent left argsL
   ind k' inst' args' md id cd' m _ declared' consistent' common own argsR bounded)
   as [answer [computed correct]].
 exists answer. split.
 - rw shape right_shape type_shape own_shape.
   exact (template_split_constructor_value_graph _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
     (proj1 declared) nonrecord nonproof computed).
 - split.
   + intro accepted. destruct (proj1 correct accepted) as [[family [index instances]] walk].
     cbn in index, instances. subst k'. rw shape right_shape.
     exact (construct_conversion (sq wfΣ) eq_refl eq_refl declared (sq left) (sq common) instances walk).
   + intro converted.
     assert (index : k = k').
     { destruct (Nat.eq_dec k k') as [same|different]; [exact same|]. exfalso.
       pose proof parent.(origin_request).(problem_type_sorted) as sorted.
       rw type_shape in left, common, sorted, converted.
       rw shape right_shape in converted.
       exact (distinct_constructors_refuted (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
         eq_refl eq_refl declared declared' nonrecord different nonproof (sq left) (sq common) sorted converted). }
     subst k'.
     assert (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst').
     { pose proof left as left_at_family. pose proof common as right_at_family.
       rw type_shape in left_at_family, right_at_family.
       pose proof (constructor_instance_at_family (sq wfΣ) (sq hInj) _ _ _ _ _ _ _ left_at_family) as left_instances.
       pose proof (constructor_instance_at_family (sq wfΣ) (sq hInj) _ _ _ _ _ _ _ right_at_family) as right_instances.
       apply normal_instance_eqb_spec in left_instances. apply normal_instance_eqb_spec in right_instances.
       transitivity result_inst; [exact left_instances|now symmetry]. }
     apply (proj2 correct). split.
     * exact (conj eq_refl (conj eq_refl instances)).
     * rw shape right_shape in converted.
       destruct (construct_arguments_conversion_inverse (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
         eq_refl eq_refl declared nonrecord nonproof (sq left) (sq common)
         parent.(origin_request).(problem_type_sorted) converted) as [walk].
       apply sq. exact (cumul_ctx_inst_impl walk (fun _ _ _ d => d.1)).
Qed.
End Constructors.

Record template_split_constructor_frame {cf : checker_flags} {Σ : global_env_ext}
 (parent : origin_view_problem (Σ := Σ)) : Type := {
 split_constructor_ind : inductive;
 split_constructor_index : nat;
 split_constructor_right_index : nat;
 split_constructor_left_instance : Instance.t;
 split_constructor_left_arguments : list term;
 split_constructor_right_instance : Instance.t;
 split_constructor_right_arguments : list term;
 split_constructor_block : mutual_inductive_body;
 split_constructor_body : one_inductive_body;
 split_constructor_decl : constructor_body;
 split_constructor_right_decl : constructor_body;
 split_constructor_result_instance : Instance.t;
 split_constructor_result_arguments : list term;
 split_constructor_own_instance : Instance.t;
 split_constructor_own_arguments : list term;
 split_constructor_left_shape : parent.(origin_request).(problem_left) =
   tConstruct split_constructor_ind split_constructor_index
     split_constructor_left_instance split_constructor_left_arguments;
 split_constructor_right_shape : parent.(origin_request).(problem_right) =
   tConstruct split_constructor_ind split_constructor_right_index
     split_constructor_right_instance split_constructor_right_arguments;
 split_constructor_type_shape : parent.(origin_request).(problem_type) =
   tInd split_constructor_ind split_constructor_result_instance split_constructor_result_arguments;
 split_constructor_own_shape : parent.(request_origin).(origin_type) =
   tInd split_constructor_ind split_constructor_own_instance split_constructor_own_arguments;
 split_constructor_declared : declared_constructor Σ (split_constructor_ind, split_constructor_index)
   split_constructor_block split_constructor_body split_constructor_decl;
 split_constructor_right_declared : declared_constructor Σ (split_constructor_ind, split_constructor_right_index)
   split_constructor_block split_constructor_body split_constructor_right_decl;
 split_constructor_nonrecord : eta_record split_constructor_body = false
}.

(** This classifier only selects proof data. Runtime comparison continues
    to use the erased declarations and the two source contexts. *)
Definition template_split_constructor_view {cf : checker_flags} {Σ : global_env_ext}
 (parent : origin_view_problem (Σ := Σ)) : option (template_split_constructor_frame parent).
Proof.
 refine (match parent.(origin_request).(problem_left) as t return
   parent.(origin_request).(problem_left) = t -> _ with
 | tConstruct ind k inst args => fun shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(origin_request).(problem_right) as t return
   parent.(origin_request).(problem_right) = t -> _ with
 | tConstruct ind' k' inst' args' => fun right_shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(origin_request).(problem_type) as T return
   parent.(origin_request).(problem_type) = T -> _ with
 | tInd result_ind result_inst params => fun type_shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(request_origin).(origin_type) as T return
   parent.(request_origin).(origin_type) = T -> _ with
 | tInd own_ind own_inst own_params => fun own_shape => _ | _ => fun _ => None end eq_refl).
 destruct (eqb ind' ind) eqn:family; [|exact None].
 destruct (eqb result_ind ind) eqn:result_family; [|exact None].
 destruct (eqb own_ind ind) eqn:own_family; [|exact None].
 destruct (lookup_inductive Σ ind) as [[md id]|] eqn:lookup; [|exact None].
 destruct (nth_error id.(ind_ctors) k) as [cd|] eqn:ctor; [|exact None].
 destruct (nth_error id.(ind_ctors) k') as [cd'|] eqn:ctor'; [|exact None].
 destruct (eta_record id) eqn:nonrecord; [exact None|].
 assert (declared : declared_constructor Σ (ind,k) md id cd).
 { split; [|exact ctor]. apply declared_inductive_from_gen. now apply lookup_inductive_declared_gen. }
 assert (declared' : declared_constructor Σ (ind,k') md id cd').
 { split; [exact (proj1 declared)|exact ctor']. }
 apply ReflectEq.eqb_eq in family.
 apply ReflectEq.eqb_eq in result_family. apply ReflectEq.eqb_eq in own_family.
 subst ind' result_ind own_ind.
 exact (Some {| split_constructor_left_shape := shape; split_constructor_right_shape := right_shape;
   split_constructor_type_shape := type_shape; split_constructor_own_shape := own_shape;
   split_constructor_declared := declared; split_constructor_right_declared := declared';
   split_constructor_nonrecord := nonrecord |}).
Defined.

Theorem template_split_constructor_frame_agreement {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (parent : origin_view_problem (Σ := Σ))
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (frame : template_split_constructor_frame parent)
 evidence (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (earlier : forall child residual, child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child) :
 template_split_value_agreement declarations parent.
Proof.
 destruct frame. eapply template_split_constructor_agreement; eassumption.
Qed.
