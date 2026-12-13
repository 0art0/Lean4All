From MetaRocq.SafeChecker Require Import TemplateNatOriginProposal.
From MetaRocq.SafeChecker Require Import TemplateNatZeroHead.
From MetaRocq.UntypedSafeChecker Require Import UntypedNativeBytes.
(* Distributed under the terms of the MIT license. *)
From MetaRocq.SafeChecker Require Import TemplateNatArithmeticIslands TemplateNatDataHoles.

(** Arithmetic algorithms and refinement proofs parameterized by a context
    validator. Algorithms preserve the order of the existing worker; ProofStage0
    through ProofStage8 mirror its existing correctness layers. The concrete
    instance is supplied in TemplateNatStagedContext and calls only the previous
    worker. A validator cannot authorize a result without its typed-context
    contract; no typing/conversion verdict is cached. *)
From MetaRocq.Utils Require Import utils CertifiedShortcut.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICPrimitiveFree
 PCUICNatBoolean PCUICNatBooleanInjectivity PCUICNatLiteralShape PCUICNatLiteralSyntax
 PCUICAnnotatedCumulTyping PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality TemplateNatBooleanType.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateConversion TemplateConversionTwoContexts
 TemplateConversionSplitNeutrals TemplateConversionSplitTotality TemplateDirectCheck
 TemplateNatArithmeticValidation TemplateNatArithmeticBackend TemplateNatArithmeticBackendProofs
 TemplateNatBooleanEvaluator TemplateNatWorkerBooleanEvaluator TemplateNatBooleanBackend TemplateCertifiedStrategy.
From Partial Require Import Partial Util PFix.
From MetaRocq.SafeChecker Require Import TemplateNatBooleanHead TemplateNatBooleanFrameValidation
 TemplateConversionHeadRanks TemplateConversionPartial.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComplete.
From MetaRocq.TemplatePCUIC Require Import TemplateNatBooleanType.
From MetaRocq.Utils Require Import utils PartialFixpoint CertifiedShortcut.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICPrimitiveFree PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping
 PCUICNatLiteralInversion PCUICNatLiteralInjectivity PCUICAnnotatedCumulTyping PCUICClosedTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionOrigins TemplateConversionSplitNeutrals TemplateConversionSplitTotality
 TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectDeclarationCheck
 TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateNatArithmeticValidation
 TemplateNatArithmeticEvaluator TemplateNatArithmeticBackend TemplateCertifiedStrategy.
From MetaRocq.SafeChecker Require Import TemplateNatClosedCertificate.
From MetaRocq.SafeChecker Require Import TemplateNatOracleProposal TemplateNatOracleBooleanHead TemplateNatOracleZeroHead.
From MetaRocq.SafeChecker Require Import TemplateNatCharacterBooleanHeadProposal.
From MetaRocq.SafeChecker Require Import TemplateNatBooleanHeadProposal TemplateNatLocalBooleanHeadProposal.
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICPrimitiveFree PCUICAnnotatedCumulTyping PCUICClosedTyp PCUICNatLiteralShape
 PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICNatLiteralInversion
 PCUICNatLiteralInjectivity PCUICNatBoolean PCUICNatBooleanInjectivity.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionBackend
 TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectDeclarationCheck
 TemplateDirectConversionModel TemplateConversionCumul TemplateConversionEnvironmentModel
 TemplateConversionSplitInferred TemplateConversionSplitTotality TemplateConversionPartialProofs
 TemplateConversionFoundations TemplateConversionSplitTypes TemplateConversionOrigins
 TemplateConversionSplitNeutrals PCUICSafeConversionView TemplateNatArithmeticValidation
 TemplateNatArithmeticEvaluator TemplateNatBooleanEvaluator TemplateNatWorkerEvaluator TemplateNatArithmeticBackend
 TemplateNatArithmeticBackendProofs TemplateNatBooleanBackend TemplateNatBooleanBackendProofs TemplateNatWorkerBackend TemplateNatWorkerBackendProofs TemplateDirectCheckCompleteness TemplateDirectDeclarationCheckCompleteness TemplateCertifiedConversionProbe.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph UntypedSource UntypedGlobalCompleteness UntypedRecursiveCompleteness.
From MetaRocq.SafeChecker Require Import TemplateNatBooleanHeadProposal
 TemplateNatCheckedNumeral TemplateNatBooleanEvaluator TemplateNatWorkerBooleanEvaluator
 TemplateDirectConversionModel TemplateNatBooleanFrameValidation.
From MetaRocq.Template Require Import TemplateSyntaxSharing.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICCumulativitySpec PCUICNatLiteralShape PCUICNatBoolean PCUICNatLiteralSyntax PCUICNatLiteralTyping
 PCUICAnnotatedCumulTyping PCUICClosedTyp PCUICLiftSubst PCUICWeakeningTyp.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionBackend TemplateConversionSplitTotality
 TemplateDirectCheck TemplateNatArithmeticBackend TemplateNatArithmeticBackendProofs
 TemplateNatBooleanHead TemplateCertifiedStrategy TemplateNatArithmeticValidation
 TemplateConversionSplitNeutrals TemplateConversionHeadRanks PCUICSafeConversionView.
From MetaRocq.PCUIC Require Import PCUICWeakeningTyp.
From MetaRocq.SafeChecker Require Import TemplateNatLocalBooleanHeadProposal.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionOrigins TemplateConversionSplitNeutrals TemplateConversionSplitTotality
 TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectDeclarationCheck
 TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateNatArithmeticValidation
 TemplateNatArithmeticEvaluator TemplateNatArithmeticBackend TemplateCertifiedStrategy
 TemplateNatArithmeticBackendProofs TemplateNatBooleanBackend TemplateNatBooleanBackendProofs TemplateNatWorkerEvaluator TemplateNatWorkerBackend.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICCumulativitySpec PCUICNatLiteralShape PCUICNatBoolean PCUICNatLiteralSyntax PCUICNatLiteralTyping
 PCUICAnnotatedCumulTyping PCUICClosedTyp.
From MetaRocq.SafeChecker Require Import TemplateNatCharacterBooleanHeadProposal TemplateNatCharacterArithmetic.
From MetaRocq.SafeChecker Require Import TemplateNatBooleanHeadProposal TemplateNatBooleanEvaluator TemplateNatLocalBooleanHeadProposal TemplateNatClosedCertificate.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import -(notations) Ast.
From MetaRocq.Template Require Import TemplateBasicAst TemplateSyntaxSummary.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateConversionPartial.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateCertifiedStrategy TemplateDirectCheck TemplateDirectDeclarationCheck
 TemplateNatArithmeticEvaluator.
From Partial Require Import Partial Util.
From MetaRocq.SafeChecker Require Import TemplateNatArithmeticBackend TemplateNatBooleanBackend TemplateNatWorkerEvaluator TemplateNatBooleanHeadProposal.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality TemplateNatBooleanType.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateDirectCheck TemplateNatArithmeticBackend TemplateNatBooleanEvaluator TemplateCertifiedStrategy.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateConversion TemplateConversionTwoContexts
 TemplateConversionSplitNeutrals TemplateConversionSplitTotality TemplateDirectCheck
 TemplateNatArithmeticValidation TemplateNatArithmeticBackend TemplateNatArithmeticBackendProofs
 TemplateNatBooleanEvaluator TemplateNatBooleanBackend TemplateCertifiedStrategy.
From MetaRocq.SafeChecker Require Import TemplateNatBasicBooleanHeadProposal TemplateNatCharacterArithmetic.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree PCUICAnnotatedCumulTyping.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionBackend
 TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectDeclarationCheck
 TemplateDirectConversionModel TemplateConversionCumul TemplateConversionEnvironmentModel
 TemplateConversionSplitInferred TemplateConversionSplitTotality TemplateConversionPartialProofs
 TemplateConversionFoundations TemplateConversionSplitTypes PCUICSafeConversionView TemplateNatArithmeticBackend
 TemplateNatArithmeticBackendProofs TemplateNatBooleanBackend TemplateNatBooleanBackendProofs TemplateNatWorkerBackend TemplateNatWorkerBackendProofs TemplateNatArithmeticSource TemplateDirectCheckCompleteness TemplateDirectDeclarationCheckCompleteness.
From MetaRocq.UntypedSafeChecker Require Import UntypedOpaqueConversion UntypedOpaqueCorrectness.
From MetaRocq.SafeChecker Require Import TemplateNatArithmeticBackend TemplateNatBooleanBackend TemplateNatBooleanHeadProposal TemplateNatCharacterBooleanHeadProposal TemplateNatLocalBooleanHeadProposal TemplateNatClosedCertificate TemplateNatWorkerBackend TemplateNatArithmeticBackendProofs TemplateNatBooleanBackendProofs TemplateNatWorkerBackendProofs TemplateNatArithmeticSource TemplateNatArithmeticDeclaration.

From MetaRocq.Utils Require Import utils PartialFixpoint CertifiedShortcut.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICPrimitiveFree PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping
 PCUICNatLiteralInversion PCUICNatLiteralInjectivity PCUICAnnotatedCumulTyping PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionOrigins TemplateConversionSplitNeutrals TemplateConversionSplitTotality
 TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectDeclarationCheck
 TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateNatArithmeticValidation
 TemplateNatArithmeticEvaluator TemplateNatArithmeticBackend TemplateCertifiedStrategy.
From Partial Require Import Partial Util PFix.
Local Open Scope type_scope.


Import TemplateConversionTwoContextsInferredTotal TemplateConversionTwoContextsLocalModel.
Local Open Scope type_scope.
Class arithmetic_context_validation := { arithmetic_stage_validate :
 forall (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
 (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool),
 Ast.Env.context -> partial (option unit) }.
Class arithmetic_context_validation_correct {context_validation : arithmetic_context_validation}
{cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u) : Prop := {
 arithmetic_stage_correct raw : exists result,
 arithmetic_stage_validate declarations (template_universes Σ) valid_sort valid_instance raw ↦ result /\
 match result with Some _ => ∥ ∑ Γ, wf_local Σ Γ * (trans_local Γ = raw) ∥ | None => True end }.

Section Algorithms.
Context {context_validation : arithmetic_context_validation}.
Local Abbreviation arithmetic_context_validate := arithmetic_stage_validate.
Definition arithmetic_compare_proposal declarations universes valid_sort valid_instance
 (q : template_split_request) : partial (option (template_split_response q)) :=
 match q as q return partial (option (template_split_response q)) with
 | split_compare context A s context' B r lhs rhs =>
   if eqb_template_term lhs rhs then p_ret (Some (Some true)) else
   if arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) &&
      eqb_template_term A B then
    match A with
    | Ast.tInd ind [] =>
      match arithmetic_reify lhs, arithmetic_reify rhs with
      | Some left_expression, Some right_expression =>
        if arithmetic_is_call left_expression || arithmetic_is_call right_expression then
         direct_bind (arithmetic_context_validate declarations universes valid_sort valid_instance context)
          (fun _ =>
         direct_bind (arithmetic_evaluate declarations universes valid_sort valid_instance left_expression)
          (fun '(i,a) =>
         direct_bind (arithmetic_evaluate declarations universes valid_sort valid_instance right_expression)
          (fun '(j,b) =>
           if eqb i ind && eqb j ind then p_ret (Some (Some (NatLit.eqb a b))) else p_ret None)))
        else p_ret None
      | _, _ => p_ret None
      end
    | _ => p_ret None
    end
   else p_ret None
 | _ => p_ret None
 end.

(** Pure selection keeps non-arithmetic requests on the exact original body,
    without allocating or forcing a partial proposal. Selection is advisory;
    a selected proposal must still pass all semantic validation. *)

Definition arithmetic_driver declarations universes valid_sort valid_instance :
 template_split_driver declarations universes :=
 template_shortcut_driver declarations universes
   (template_completed_backend declarations universes)
   (arithmetic_compare_proposal declarations universes valid_sort valid_instance)
   (arithmetic_request_selected declarations) (arithmetic_terms_selected declarations).

Definition arithmetic_boolean_proposal declarations universes valid_sort valid_instance
 (q : template_split_request) : partial (option (template_split_response q)) :=
 match q as q return partial (option (template_split_response q)) with
 | split_compare context A s context' B r lhs rhs =>
   if arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) &&
      eqb_template_term A B then
   match A with
   | Ast.tInd ({| inductive_mind := key;inductive_ind := 0 |} as family) [] =>
     match template_boolean_literal_type declarations family,
       arithmetic_boolean_reify lhs,arithmetic_boolean_reify rhs with
     | Some _,Some lhs_recipe,Some rhs_recipe =>
       if arithmetic_boolean_is_call lhs_recipe || arithmetic_boolean_is_call rhs_recipe then
        direct_bind (arithmetic_context_validate declarations universes valid_sort valid_instance context) (fun _ =>
        direct_bind (arithmetic_boolean_evaluate declarations universes valid_sort valid_instance family lhs_recipe) (fun a =>
        direct_bind (arithmetic_boolean_evaluate declarations universes valid_sort valid_instance family rhs_recipe) (fun b =>
         p_ret (Some (Some (Bool.eqb a b))))))
       else p_ret None
     | _,_,_ => p_ret None end
   | _ => p_ret None end
   else p_ret None
 | _ => p_ret None end.

Definition arithmetic_combined_proposal declarations universes valid_sort valid_instance q :=
 p_bind (arithmetic_compare_proposal declarations universes valid_sort valid_instance q) (fun result =>
   match result with Some _ => p_ret result | None =>
     arithmetic_boolean_proposal declarations universes valid_sort valid_instance q end).

Definition arithmetic_boolean_driver declarations universes valid_sort valid_instance :
 template_split_driver declarations universes :=
 template_shortcut_driver declarations universes (template_completed_backend declarations universes)
  (arithmetic_combined_proposal declarations universes valid_sort valid_instance)
  (arithmetic_combined_request_selected declarations) (arithmetic_combined_terms_selected declarations).

(** A Lean export places Bool in the main module. Look up that candidate
    through the declaration index before searching the whole prefix. The
    same literal type check is required for either route, including when
    the input comes from another importer. *)
Definition arithmetic_stage_boolean_family declarations :=
 let key := (MPfile ["LeanDirect"%bs], "[""Bool""]@0"%bs) in
 match template_boolean_literal_type declarations (mkInd key 0) with
 | Some _ => Some key
 | None => arithmetic_head_boolean_family declarations declarations
 end.

Lemma arithmetic_stage_boolean_family_checked declarations key :
 arithmetic_stage_boolean_family declarations = Some key ->
 exists A, template_boolean_literal_type declarations (mkInd key 0) = Some A.
Proof.
 unfold arithmetic_stage_boolean_family.
 destruct (template_boolean_literal_type _ _) as [A|] eqn:checked.
 - intro same. injection same as <-. eauto.
 - apply arithmetic_head_boolean_family_checked.
Qed.

Definition arithmetic_boolean_head_proposal declarations universes valid_sort valid_instance
 (q : template_split_request) : partial (option (template_split_response q)) :=
 match q as q return partial (option (template_split_response q)) with
 | split_local (request_whnf context raw) =>
   match arithmetic_worker_boolean_reify declarations raw, arithmetic_stage_boolean_family declarations with
   | Some expression, Some boolean =>
     if arithmetic_worker_boolean_is_call expression then
      direct_bind (arithmetic_context_validate declarations universes valid_sort valid_instance context) (fun _ =>
      direct_bind (arithmetic_worker_boolean_evaluate declarations universes valid_sort valid_instance (mkInd boolean 0) expression)
        (fun bit => p_ret (Some (Some (arithmetic_raw_boolean (mkInd boolean 0) bit)))))
     else p_ret None
   | _, _ => p_ret None end
 | _ => p_ret None
 end.

Definition arithmetic_character_boolean_head_proposal declarations universes valid_sort valid_instance
 (q : template_split_request) : partial (option (template_split_response q)) :=
 match q as q return partial (option (template_split_response q)) with
 | split_local (request_whnf context raw) =>
   match arithmetic_character_boolean_reify raw, arithmetic_stage_boolean_family declarations with
   | Some expression, Some boolean =>
     if arithmetic_boolean_is_call expression then
      direct_bind (arithmetic_context_validate declarations universes valid_sort valid_instance context) (fun _ =>
      direct_bind (arithmetic_character_boolean_evaluate declarations universes valid_sort valid_instance (mkInd boolean 0) expression)
        (fun bit => p_ret (Some (Some (arithmetic_raw_boolean (mkInd boolean 0) bit)))))
     else p_ret None
   | _, _ => p_ret None end
 | _ => p_ret None
 end.

Definition arithmetic_local_boolean_head_proposal declarations universes valid_sort valid_instance
 (q : template_split_request) : partial (option (template_split_response q)) :=
 match q as q return partial (option (template_split_response q)) with
 | split_local (request_whnf context raw) =>
   if negb (arithmetic_local_boolean_surface raw) || Ast.closedn 0 raw then p_ret None else
   let candidate := arithmetic_local_data_candidate context raw in
   if negb (Ast.closedn 0 candidate) || eqb_template_term raw candidate then p_ret None else
   match arithmetic_worker_boolean_reify declarations candidate,
         arithmetic_stage_boolean_family declarations with
   | Some expression, Some boolean =>
     if arithmetic_worker_boolean_is_call expression then
     direct_bind (arithmetic_context_validate declarations universes valid_sort valid_instance context) (fun _ =>
     direct_bind (arithmetic_worker_boolean_evaluate declarations universes valid_sort valid_instance (mkInd boolean 0) expression) (fun bit =>
     direct_bind (arithmetic_numeral_term_check declarations universes valid_sort valid_instance (mkInd boolean 0) context raw) (fun _ =>
     p_bind (@infer_template_backend_conversion declarations universes
       (template_completed_backend declarations universes) context raw candidate)
       (fun converted => p_ret (match converted with
        | Some true => Some (Some (arithmetic_raw_boolean (mkInd boolean 0) bit))
        | _ => None end)))))
     else p_ret None
   | _, _ => p_ret None end
 | _ => p_ret None
 end.


Definition arithmetic_closed_certificate declarations universes valid_sort valid_instance
 (frozen : template_split_driver declarations universes)
 (q : template_split_request) : partial (option (template_split_response q)) :=
 match q as q return partial (option (template_split_response q)) with
 | split_local (request_whnf context raw) =>
   if arithmetic_certificate_request declarations q then
    let candidate := arithmetic_closed_candidate context raw in
    if negb (Ast.closedn 0 candidate) || eqb_template_term raw candidate then p_ret None else
    match arithmetic_stage_boolean_family declarations with
    | None => p_ret None
    | Some boolean =>
     let ind := mkInd boolean 0 in
     direct_bind (arithmetic_context_validate declarations universes valid_sort valid_instance context) (fun _ =>
     direct_bind (arithmetic_numeral_term_check declarations universes valid_sort valid_instance ind context raw) (fun _ =>
     direct_bind (arithmetic_numeral_term_check declarations universes valid_sort valid_instance ind [] candidate) (fun _ =>
     p_bind (@infer_template_backend_conversion declarations universes
       (template_completed_backend declarations universes) context raw candidate) (fun same =>
       match same with
       | Some true => direct_bind (arithmetic_frozen_boolean declarations universes frozen boolean candidate)
          (fun bit => p_ret (Some (Some (arithmetic_raw_boolean (mkInd boolean 0) bit))))
       | _ => p_ret None end))))
    end
   else p_ret None
 | _ => p_ret None
 end.


Definition arithmetic_worker_compare_proposal declarations universes valid_sort valid_instance
 (q : template_split_request) : partial (option (template_split_response q)) :=
 match q as q return partial (option (template_split_response q)) with
 | split_compare context A s context' B r lhs rhs =>
   if eqb_template_term lhs rhs then p_ret (Some (Some true)) else
   if arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) &&
      eqb_template_term A B then
    match A with
    | Ast.tInd ind [] =>
      match arithmetic_worker_reify_with declarations lhs, arithmetic_worker_reify_with declarations rhs with
      | Some left_expression, Some right_expression =>
        if arithmetic_worker_is_call left_expression || arithmetic_worker_is_call right_expression then
         direct_bind (arithmetic_context_validate declarations universes valid_sort valid_instance context)
          (fun _ =>
         direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance left_expression)
          (fun '(i,a) =>
         direct_bind (arithmetic_worker_evaluate declarations universes valid_sort valid_instance right_expression)
          (fun '(j,b) =>
           if eqb i ind && eqb j ind then p_ret (Some (Some (NatLit.eqb a b))) else p_ret None)))
        else p_ret None
      | _, _ => p_ret None
      end
    | _ => p_ret None
    end
   else p_ret None
 | _ => p_ret None
 end.

(** Pure selection keeps non-arithmetic requests on the exact original body,
    without allocating or forcing a partial proposal. Selection is advisory;
    a selected proposal must still pass all semantic validation. *)

Definition arithmetic_numeric_worker_proposal declarations universes valid_sort valid_instance q :=
 p_bind (arithmetic_combined_proposal declarations universes valid_sort valid_instance q)
  (fun result => match result with Some answer => p_ret (Some answer)
   | None => arithmetic_worker_compare_proposal declarations universes valid_sort valid_instance q end).

Definition arithmetic_remaining_proposal declarations universes valid_sort valid_instance q :=
 p_bind (arithmetic_boolean_head_proposal declarations universes valid_sort valid_instance q)
  (fun result => match result with Some answer => p_ret (Some answer)
   | None => arithmetic_numeric_worker_proposal declarations universes valid_sort valid_instance q end).

Definition arithmetic_global_proposal declarations universes valid_sort valid_instance q :=
 p_bind (arithmetic_character_boolean_head_proposal declarations universes valid_sort valid_instance q)
  (fun result => match result with Some answer => p_ret (Some answer)
   | None => arithmetic_remaining_proposal declarations universes valid_sort valid_instance q end).
(** No extra partial-computation wrapper for unrelated requests. *)

Definition arithmetic_nonzero_proposal declarations universes valid_sort valid_instance q :=
 if arithmetic_local_boolean_request q then
 p_bind (arithmetic_global_proposal declarations universes valid_sort valid_instance q)
  (fun result => match result with Some answer => p_ret (Some answer)
   | None => arithmetic_local_boolean_head_proposal declarations universes valid_sort valid_instance q end)
 else arithmetic_global_proposal declarations universes valid_sort valid_instance q.

(** A zero head is an exact reference WHNF, not a replacement of lazy positive
    constructor fields. A declined validation resumes the unchanged proposals. *)
Definition arithmetic_all_proposal declarations universes valid_sort valid_instance q :=
 if arithmetic_zero_head_selected q then
 p_bind (arithmetic_zero_head_proposal declarations universes valid_sort valid_instance q)
  (fun result => match result with Some answer => p_ret (Some answer)
   | None => arithmetic_nonzero_proposal declarations universes valid_sort valid_instance q end)
 else arithmetic_nonzero_proposal declarations universes valid_sort valid_instance q.
(** Only schedules certified head execution; the proposal still has to prove
    its answer against the unchanged reference body. *)

Definition arithmetic_worker_frozen_driver declarations universes valid_sort valid_instance :
 template_split_driver declarations universes :=
 template_reselect_driver declarations universes
 (template_shortcut_driver declarations universes (template_completed_backend declarations universes)
  (arithmetic_all_proposal declarations universes valid_sort valid_instance)
   (arithmetic_all_selected declarations) (arithmetic_all_terms_selected declarations))
 (arithmetic_execution_selected (arithmetic_all_selected declarations)).

(** Acyclic: closed candidates execute the preceding, certified backend. *)

Definition arithmetic_checked_proposal declarations universes valid_sort valid_instance q :=
 if arithmetic_certificate_request declarations q then
 p_bind (arithmetic_all_proposal declarations universes valid_sort valid_instance q) (fun result =>
  match result with Some _ => p_ret result | None =>
   arithmetic_closed_certificate declarations universes valid_sort valid_instance
    (arithmetic_worker_frozen_driver declarations universes valid_sort valid_instance) q end)
 else arithmetic_all_proposal declarations universes valid_sort valid_instance q.

(** The native weak head evaluator answers comparisons at an inductive type
    whose sides match its trigger.  On a request the earlier proposals were
    already selected for, they keep the first word and the evaluator is tried
    when they decline; on the other requests of the trigger only the evaluator
    is tried, since the earlier proposals are slow to decline there. *)
(* Built with the tail recursive multiplication: the extracted constant is
   evaluated when the program starts, and [Nat.pow 2 20] on unary numbers
   recurses deeper than a default system stack allows. *)
Definition arithmetic_oracle_fuel : nat := Nat.tail_mul 1024 1024.
Definition arithmetic_oracle_request (q : template_split_request) : bool :=
 match q with
 | split_compare _ (Ast.tInd _ []) _ _ _ _ lhs rhs => oracle_trigger lhs rhs
 | _ => false end.
Definition arithmetic_oracle_fallback declarations (q : template_split_request) : bool :=
 arithmetic_checked_selected declarations q ||
 match q with
 | split_compare _ _ _ _ _ _ lhs rhs => arithmetic_all_terms_selected declarations lhs rhs
 | _ => false end.
Definition arithmetic_oracle_comparison_proposal declarations universes valid_sort valid_instance guard q :=
 if arithmetic_oracle_request q then
  if arithmetic_oracle_fallback declarations q then
   p_bind (arithmetic_checked_proposal declarations universes valid_sort valid_instance q) (fun result =>
    match result with Some _ => p_ret result | None =>
     oracle_proposal (arithmetic_context_validate declarations universes valid_sort valid_instance)
      guard declarations universes valid_sort valid_instance arithmetic_oracle_fuel q end)
  else oracle_proposal (arithmetic_context_validate declarations universes valid_sort valid_instance)
   guard declarations universes valid_sort valid_instance arithmetic_oracle_fuel q
 else arithmetic_checked_proposal declarations universes valid_sort valid_instance q.
(** Closed large integer decisions use an independently checked Boolean
    head. Ordinary proposals and their priority remain the fallback. *)
Definition arithmetic_nonzero_oracle_proposal declarations universes valid_sort valid_instance guard q :=
 if oracle_boolean_head_selected q then
  p_bind (oracle_boolean_head_proposal
    (arithmetic_context_validate declarations universes valid_sort valid_instance)
    guard declarations universes valid_sort valid_instance arithmetic_oracle_fuel q)
    (fun answer => match answer with
     | Some _ => p_ret answer
     | None => arithmetic_oracle_comparison_proposal declarations universes valid_sort valid_instance guard q end)
 else arithmetic_oracle_comparison_proposal declarations universes valid_sort valid_instance guard q.
Definition arithmetic_without_origin_proposal declarations universes valid_sort valid_instance guard q :=
 if oracle_zero_head_selected q then
  p_bind (oracle_zero_head_proposal
    (arithmetic_context_validate declarations universes valid_sort valid_instance)
    guard declarations universes valid_sort valid_instance arithmetic_oracle_fuel q)
    (fun answer => match answer with
     | Some _ => p_ret answer
     | None => arithmetic_nonzero_oracle_proposal declarations universes valid_sort valid_instance guard q end)
 else arithmetic_nonzero_oracle_proposal declarations universes valid_sort valid_instance guard q.
Definition arithmetic_oracle_proposal declarations universes valid_sort valid_instance guard q :=
 if origin_request_selected q then
 p_bind (origin_proposal (arithmetic_context_validate declarations universes valid_sort valid_instance)
   guard declarations universes valid_sort valid_instance q)
   (fun answer => match answer with Some _ => p_ret answer
    | None => arithmetic_without_origin_proposal declarations universes valid_sort valid_instance guard q end)
 else arithmetic_without_origin_proposal declarations universes valid_sort valid_instance guard q.

Definition arithmetic_oracle_selected declarations q :=
 arithmetic_checked_selected declarations q || arithmetic_oracle_request q ||
 oracle_boolean_head_selected q || oracle_zero_head_selected q || origin_request_selected q.
Definition arithmetic_oracle_terms_selected declarations lhs rhs :=
 arithmetic_all_terms_selected declarations lhs rhs || oracle_trigger lhs rhs.

(** A specialized OfNat index nominates its carrier. The oracle still checks
    both original terms at that carrier; the nomination is not typing evidence.
    Existing arithmetic requests keep their original probe and priority. *)
Definition arithmetic_specialized_numeral raw :=
 match raw with
 | Ast.tApp (Ast.tConst name _) [Ast.tInd carrier []; Ast.tNat ind _; _] =>
   eq_inductive carrier ind && String.prefix "[""OfNat"",""ofNat""]@" name.2 &&
   negb (eqb name.2 "[""OfNat"",""ofNat""]@0")
 | _ => false end.
Definition arithmetic_literal_carrier lhs rhs :=
 match arithmetic_scalar_numeral lhs with
 | Some (ind, _) => Some ind
 | None => match arithmetic_scalar_numeral rhs with
   | Some (ind, _) => Some ind | None => None end
 end.
(** List equality is already handled by ordinary reduction and comparison.
    Running the arithmetic inference proposal on it can check every element
    twice, once to recover the carrier and again during conversion. These
    names only defer the proposal. *)
Definition arithmetic_list_beq raw :=
 match AstUtils.decompose_app raw with
 | (Ast.tConst key _, carrier :: _) =>
   String.prefix "[""BEq"",""beq""]@"%bs key.2 &&
   match fst (AstUtils.decompose_app carrier) with
   | Ast.tInd ind _ => String.prefix "[""List""]@"%bs ind.(inductive_mind).2
   | _ => false end
 | _ => false end.

Definition arithmetic_inference_selected declarations t u :=
 negb (arithmetic_list_beq t || arithmetic_list_beq u) &&
 arithmetic_oracle_terms_selected declarations t u.

Definition arithmetic_inference_probe declarations universes valid_sort valid_instance guard Γ t u :=
 if arithmetic_inference_selected declarations t u then
  template_conversion_proposal_with
   (@template_split_execute declarations universes (template_completed_backend declarations universes))
   (arithmetic_oracle_proposal declarations universes valid_sort valid_instance guard) Γ t u
 else p_ret None.
(** The proposed carrier is only a hint. Registration and both term
    checks in [oracle_proposal] must still succeed at that carrier. *)
Definition arithmetic_probe_carrier declarations t u :=
 match oracle_fin_pair t u with
 | Some i => Some (oracle_natural i)
 | None =>
   if (arithmetic_specialized_numeral t || arithmetic_specialized_numeral u) &&
      negb (arithmetic_all_terms_selected declarations t u)
   then arithmetic_literal_carrier t u else None
 end.

Definition arithmetic_scalar_literal_frontend declarations universes valid_sort valid_instance guard
 (reference : Ast.Env.context -> Ast.term -> Ast.term -> partial (option bool)) Γ t u :=
 match arithmetic_probe_carrier declarations t u with
  | Some ind =>
    p_bind (oracle_proposal (arithmetic_context_validate declarations universes valid_sort valid_instance)
      guard declarations universes valid_sort valid_instance arithmetic_oracle_fuel
      (split_compare Γ (Ast.tInd ind []) Sort.type1 Γ (Ast.tInd ind []) Sort.type1 t u))
      (fun result => match result with
       | Some (Some true) => p_ret (Some true)
       | _ => reference Γ t u end)
  | None => reference Γ t u
  end.

(** Closed computations retain their previous execution policy. For open
    terms, outer execution is useful for scalar data, not for unfolding arbitrary
    algebraic structures merely because their syntax contains a numeral.
    These name/type observations only defer execution. Every shortcut retains
    its independent source checks and the original comparison fallback. *)
Definition arithmetic_native_execution_name (key : kername) :=
 let name := snd key in
 existsb (fun n => String.prefix n name)
 ["[""Nat""]@"%bs; "[""Bool""]@"%bs; "[""UInt8""]@"%bs;
  "[""UInt16""]@"%bs; "[""UInt32""]@"%bs; "[""UInt64""]@"%bs;
  "[""USize""]@"%bs; "[""BitVec""]@"%bs; "[""Fin""]@"%bs;
  "[""Char""]@"%bs; "[""String""]@"%bs].
Definition arithmetic_native_execution_carrier raw :=
 match fst (AstUtils.decompose_app raw) with
 | Ast.tInd ind _ => arithmetic_native_execution_name ind.(inductive_mind)
 | Ast.tConst key _ => arithmetic_native_execution_name key
 | _ => false end.
Fixpoint arithmetic_native_execution_result bindings ty args :=
 match ty,args with
 | Ast.tProd _ _ body, arg :: rest =>
   arithmetic_native_execution_result (arg :: bindings) body rest
 | Ast.tRel n, _ =>
   match nth_error bindings n with
   | Some raw => arithmetic_native_execution_carrier raw | None => false end
 | _, _ => arithmetic_native_execution_carrier ty end.
(** Complex-valued contexts need lazy exposure of open algebraic methods.
    Other contexts retain the preceding execution policy, including real
    arithmetic certificates. This observation only changes scheduling. *)
Definition arithmetic_complex_execution_context (context : Ast.Env.context) :=
 existsb (fun declaration =>
  let '(head,_) := AstUtils.decompose_app declaration.(TemplateBasicAst.decl_type) in
  match head with
  | Ast.tInd ind _ => String.prefix "[""Complex""]@"%bs ind.(inductive_mind).2
  | _ => false end) context.
Definition arithmetic_data_execution_hint declarations q :=
 match q with
 | split_local (request_whnf context raw) =>
   if negb (arithmetic_complex_execution_context context) || Ast.closedn 0 raw || oracle_zero_head_selected q || arithmetic_zero_head_selected q ||
      arithmetic_fin_projection_hint raw || arithmetic_string_head_selected q then true else
   let '(head,args) := AstUtils.decompose_app raw in
   match head with
   | Ast.tConst key _ =>
     if negb (String.prefix "["%bs key.2) then true else
     match template_lookup declarations key with
     | Some (Ast.Env.ConstantDecl cb) =>
       arithmetic_native_execution_result [] cb.(Ast.Env.cst_type) args
     | _ => false end
   | Ast.tRel _ => true
   | _ => false end
 | _ => true end.
(** Signed-word range identities compare open arithmetic with an equivalent
    range getter. Eager WHNF on either side prevents lazy head exposure. Keep
    closed arithmetic and the independently checked conversion probe, but use
    ordinary lazy conversion for open Int32/ISize certificate terms. This is
    only execution scheduling, never conversion evidence. *)
Definition arithmetic_signed_execution_allowed q :=
 match q with
 | split_local (request_whnf context raw) =>
   if Ast.closedn 0 raw then true else
   negb (existsb (fun declaration =>
    match fst (AstUtils.decompose_app declaration.(TemplateBasicAst.decl_type)) with
    | Ast.tInd ind [] =>
      eqb ind.(inductive_mind).2 "[""Int32""]@0"%bs ||
      eqb ind.(inductive_mind).2 "[""ISize""]@0"%bs
    | _ => false end) context)
 | _ => true end.
(** A word addition can expose a remainder whose divisor is a word
    size. Let conversion compare the sums before expanding that modulus.
    Preserve the existing arithmetic execution for literal fields, such as
    the large UTF-8 bounds in [String.length_utf8EncodeChar]. *)
Definition arithmetic_fin_sum_field q :=
 match q with
 | split_local (request_whnf _
     (Ast.tProj _ (Ast.tApp (Ast.tConstruct i _ _)
       (_ :: Ast.tApp (Ast.tConst rem _)
         (_ :: _ :: _ :: _ :: Ast.tApp (Ast.tConst add _) _ :: _) :: _)))) =>
   String.eqb i.(inductive_mind).2 "[""Fin""]@0"%bs &&
   String.eqb rem.2 "[""HMod"",""hMod""]@0"%bs &&
   String.eqb add.2 "[""HAdd"",""hAdd""]@0"%bs
 | _ => false end.

(** A character offset can occur directly and as the value of a [Fin].
    Leave both sides to lazy conversion to avoid expanding subtraction
    on a large numeral while its first operand is still open. *)
Definition arithmetic_open_subtraction raw :=
 match raw with
 | Ast.tApp (Ast.tConst k _) _ =>
   negb (Ast.closedn 0 raw) && String.eqb k.2 "[""HSub"",""hSub""]@0"%bs
 | _ => false end.

Definition arithmetic_subtraction_field q :=
 match q with
 | split_local (request_whnf _ (Ast.tApp (Ast.tConst k _)
     (_ :: Ast.tApp (Ast.tConstruct _ _ _) (_ :: value :: _) :: nil) as raw)) =>
   arithmetic_open_subtraction raw ||
   (String.eqb k.2 "[""Fin"",""val""]@0"%bs && arithmetic_open_subtraction value)
 | split_local (request_whnf _ raw) => arithmetic_open_subtraction raw
 | _ => false end.

Definition arithmetic_data_execution_selected declarations selected q :=
 if arithmetic_fin_sum_field q || arithmetic_subtraction_field q then false else
 if arithmetic_data_execution_hint declarations q then
  if arithmetic_execution_selected selected q
  then arithmetic_signed_execution_allowed q else false
 else false.


Definition arithmetic_islands_reference_driver declarations universes valid_sort valid_instance guard :=
 template_shortcut_driver declarations universes (template_completed_backend declarations universes)
   (arithmetic_oracle_proposal declarations universes valid_sort valid_instance guard)
   (arithmetic_oracle_selected declarations) (arithmetic_oracle_terms_selected declarations).
Definition arithmetic_without_data_frontend declarations universes valid_sort valid_instance guard fallback :=
 islands_frontend declarations universes
   (arithmetic_islands_reference_driver declarations universes valid_sort valid_instance guard)
   valid_sort valid_instance guard (arithmetic_context_validate declarations universes valid_sort valid_instance)
   arithmetic_oracle_fuel
   (arithmetic_scalar_literal_frontend declarations universes valid_sort valid_instance guard fallback).

Definition arithmetic_literal_frontend declarations universes valid_sort valid_instance guard fallback :=
 let previous := arithmetic_without_data_frontend declarations universes valid_sort valid_instance guard fallback in
 fun context left right => match data_hole_signed_nat context with
 | None => previous context left right
 | Some _ => p_bind
  (data_hole_frontend declarations universes previous valid_sort valid_instance guard
   (arithmetic_context_validate declarations universes valid_sort valid_instance)
   arithmetic_oracle_fuel context left right)
  (fun answer => match answer with Some true => p_ret (Some true) | _ => previous context left right end) end.

Definition arithmetic_worker_driver declarations universes valid_sort valid_instance guard :
 template_split_driver declarations universes :=
 template_reprobe_driver declarations universes
 (template_reselect_driver declarations universes
 (template_shortcut_driver declarations universes (template_completed_backend declarations universes)
  (arithmetic_oracle_proposal declarations universes valid_sort valid_instance guard)
   (arithmetic_oracle_selected declarations) (arithmetic_oracle_terms_selected declarations))
 (arithmetic_data_execution_selected declarations (arithmetic_oracle_selected declarations)))
 (arithmetic_literal_frontend declarations universes valid_sort valid_instance guard
   (arithmetic_inference_probe declarations universes valid_sort valid_instance guard)).

Definition direct_arithmetic_constant_check declarations universes valid_sort valid_instance
 guard retro kn raw :=
 p_bind (direct_constant_declaration declarations universes
  (backend := arithmetic_worker_driver declarations universes valid_sort valid_instance guard)
  valid_sort valid_instance guard retro kn raw) (fun primary => match primary with
 | Some _ => p_ret (Some (direct_constant_view declarations valid_instance raw))
 | None => p_ret None
 end).


End Algorithms.

Module ProofStage0.
Section Stage0.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Context {context_validation : arithmetic_context_validation}.
Context {validation_correct : arithmetic_context_validation_correct
 wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances}.
Local Abbreviation arithmetic_context_validate := arithmetic_stage_validate.
Lemma arithmetic_context_validate_correct raw :
 exists result, arithmetic_context_validate declarations (template_universes Σ)
    valid_sort valid_instance raw ↦ result /\
  match result with
  | Some _ => ∥ ∑ Γ, wf_local Σ Γ * (trans_local Γ = raw) ∥
  | None => True
  end.
Proof. exact (arithmetic_stage_correct raw). Qed.

Lemma arithmetic_context_validated raw :
 arithmetic_context_validate declarations (template_universes Σ) valid_sort valid_instance raw ↦ Some tt ->
 ∥ ∑ Γ, wf_local Σ Γ * (trans_local Γ = raw) ∥.
Proof.
 intros observed. destruct (arithmetic_context_validate_correct raw) as [result [computed sound]].
 destruct computed as [defined get]. destruct observed as [defined' get'].
 assert (same : result = Some tt).
 { rewrite <- (get defined), <- (get' defined). reflexivity. }
 now subst result.
Qed.

Lemma arithmetic_evaluated_comparison Γ context ind lhs rhs a b :
 wf_local Σ Γ -> trans_local Γ = context ->
 arithmetic_value_correct (Σ := Σ) lhs ind a ->
 arithmetic_value_correct (Σ := Σ) rhs ind b ->
 graph (TemplateSplit.step declarations (template_universes Σ))
   (split_compare context (Ast.tInd ind []) Sort.type1 context (Ast.tInd ind []) Sort.type1
      (arithmetic_expression_raw lhs) (arithmetic_expression_raw rhs)) (Some (NatLit.eqb a b)).
Proof.
 intros local erased_context left_value right_value.
 destruct (arithmetic_value_in_context wfΣ _ _ _ _ left_value local)
   as [[left [[typed_left erased_left] converted_left]]].
 destruct (arithmetic_value_in_context wfΣ _ _ _ _ right_value local)
   as [[right [[typed_right erased_right] converted_right]]].
 pose proof (conv_typing wfΣ _ _ _ _ converted_left).2 as typed_native.
 destruct (literal_typed_metadata Σ Γ (tNat ind a) (tInd ind [] []) typed_native)
   as [md [[view found] member]].
 destruct ind as [key index]; cbn in member; subst index.
 pose proof (literal_rule_type_typing Γ key md view local found) as sorted.
 pose (problem := {| PCUICSafeConversionView.problem_context := Γ; PCUICSafeConversionView.problem_left := left; PCUICSafeConversionView.problem_right := right;
   PCUICSafeConversionView.problem_type := tInd (mkInd key 0) [] []; PCUICSafeConversionView.problem_sort := Sort.type1;
   PCUICSafeConversionView.problem_kind := CompareValue; PCUICSafeConversionView.problem_left_typed := sq typed_left;
   PCUICSafeConversionView.problem_right_typed := sq typed_right; PCUICSafeConversionView.problem_type_sorted := sq sorted |}).
 destruct (template_split_value_total wfΣ hInj hHeads hNorm hComparison translated
    (origin_own_request problem) eq_refl) as [answer [execution agreement]].
 change (answer = true <-> ∥ convSpec0 typing Σ Γ left right (literal_nat_type key) ∥) in agreement.
 assert (numeric : (∥ convSpec0 typing Σ Γ left right (literal_nat_type key) ∥) <-> a = b).
 { split.
   - intros [converted]. eapply (literal_conversion_injective wfΣ hNorm hInj hHeads).
     eapply conv_Trans; [exact (typing_closed_context typed_left)| |].
     + now apply conv_Sym.
     + eapply conv_Trans; [exact (typing_closed_context typed_left)|exact converted|exact converted_right].
   - intros same; subst b. apply sq.
     eapply conv_Trans; [exact (typing_closed_context typed_left)|exact converted_left|].
     now apply conv_Sym. }
 assert (answer_equal : answer = NatLit.eqb a b).
 { apply Bool.eq_true_iff_eq. rewrite agreement, numeric. symmetry. apply NatLit.eqb_eq. }
 change (graph (TemplateSplit.step declarations (template_universes Σ))
  (split_compare (trans_local Γ) (trans (tInd (mkInd key 0) [] [])) Sort.type1
   (trans_local Γ) (trans (tInd (mkInd key 0) [] [])) Sort.type1 (trans left) (trans right)) (Some answer)) in execution.
 rewrite answer_equal in execution.
 rewrite erased_context, erased_left, erased_right in execution. exact execution.
Qed.

Lemma arithmetic_compare_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_compare_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q result observed. destruct q as [request|context A s context' B r lhs rhs|context context' lhs rhs];
  cbn [arithmetic_compare_proposal] in observed;
  try (apply arithmetic_validation_return_inv in observed; discriminate observed).
 destruct (eqb_template_term lhs rhs) eqn:identical.
 - apply arithmetic_validation_return_inv in observed. injection observed as <-.
   destruct (eqb_template_term_spec lhs rhs) as [same|different]; [subst rhs|discriminate identical].
   apply (orec_returns_graph (TemplateSplit.step declarations (template_universes Σ))
     (split_compare context A s context' B r lhs lhs)).
   change (orec_returns (TemplateSplit.step declarations (template_universes Σ))
     (TemplateSplit.compare_step declarations (template_universes Σ) context A s context' B r lhs lhs)
     (Some true)).
   unfold TemplateSplit.compare_step. rewrite template_partial_shortcut_reflexive. constructor.
 - destruct (arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) &&
       eqb_template_term A B) eqn:eligible;
     [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   apply andb_true_iff in eligible as [eligible same_type].
   apply andb_true_iff in eligible as [eligible right_sort].
   apply andb_true_iff in eligible as [same_context left_sort].
   apply arithmetic_context_same_sound in same_context. subst context'.
   apply negb_true_iff in left_sort; apply negb_true_iff in right_sort.
   destruct (eqb_template_term_spec A B) as [types|different]; [subst B|discriminate same_type].
   destruct A; try (apply arithmetic_validation_return_inv in observed; discriminate observed).
   destruct u as [|level rest]; [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   destruct (arithmetic_reify lhs) as [left_expression|] eqn:parsed_left;
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   destruct (arithmetic_reify rhs) as [right_expression|] eqn:parsed_right;
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   destruct (arithmetic_is_call left_expression || arithmetic_is_call right_expression);
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   apply arithmetic_validation_bind_inv in observed.
   destruct observed as [[checked|] [context_checked observed]];
    [destruct checked|apply arithmetic_validation_return_inv in observed; discriminate observed].
   apply arithmetic_validation_bind_inv in observed.
   destruct observed as [[[i a]|] [left_checked observed]];
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   apply arithmetic_validation_bind_inv in observed.
   destruct observed as [[[j b]|] [right_checked observed]];
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   cbn in observed. destruct (eqb i ind && eqb j ind) eqn:family;
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   apply andb_true_iff in family as [left_family right_family].
   apply eqb_eq in left_family; apply eqb_eq in right_family. subst i j.
   apply arithmetic_validation_return_inv in observed. injection observed as <-.
   destruct (arithmetic_context_validated context context_checked) as [[Γ [local erased_context]]].
   pose proof (arithmetic_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances left_expression ind a left_checked) as left_value.
   pose proof (arithmetic_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances right_expression ind b right_checked) as right_value.
   rewrite <- (arithmetic_reify_exact lhs left_expression parsed_left),
     <- (arithmetic_reify_exact rhs right_expression parsed_right).
   eapply (TemplateConversionTwoContextsRelevance.template_split_compare_relevance
     declarations (template_universes Σ) (backend := template_completed_backend declarations (template_universes Σ)))
       with (s := Sort.type1) (r := Sort.type1).
   + cbn. now rewrite left_sort.
   + cbn. now rewrite right_sort.
   + exact (arithmetic_evaluated_comparison Γ context ind left_expression right_expression a b
       local erased_context left_value right_value).
Qed.

Lemma arithmetic_compare_proposal_total :
 proposal_total (arithmetic_compare_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q. assert (runs : exists result,
   arithmetic_compare_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ result).
 { destruct q as [request|context A s context' B r lhs rhs|context context' lhs rhs];
   cbn [arithmetic_compare_proposal]; try (eexists; apply hasdef_ret).
   destruct (eqb_template_term lhs rhs); [eexists; apply hasdef_ret|].
   destruct (arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) && eqb_template_term A B);
    [|eexists; apply hasdef_ret].
   destruct A; try (eexists; apply hasdef_ret).
   destruct u as [|level rest]; [|eexists; apply hasdef_ret].
   destruct (arithmetic_reify lhs) as [left_expression|]; [|eexists; apply hasdef_ret].
   destruct (arithmetic_reify rhs) as [right_expression|]; [|eexists; apply hasdef_ret].
   destruct (arithmetic_is_call left_expression || arithmetic_is_call right_expression);
    [|eexists; apply hasdef_ret].
   destruct (arithmetic_context_validate_correct context) as [[[]|] [run_context sound_context]].
   - destruct (arithmetic_evaluate_total wfΣ hInj hHeads hNorm hComparison declarations translated
      valid_sort valid_instance sorts instances left_expression) as [[[i a]|] run_left].
     2: { exists None. eapply direct_bind_some; [exact run_context|]. now apply direct_bind_none. }
     destruct (arithmetic_evaluate_total wfΣ hInj hHeads hNorm hComparison declarations translated
      valid_sort valid_instance sorts instances right_expression) as [[[j b]|] run_right].
     + exists (if eqb i ind && eqb j ind then Some (Some (NatLit.eqb a b)) else None).
       eapply direct_bind_some; [exact run_context|].
       eapply direct_bind_some; [exact run_left|]. eapply direct_bind_some; [exact run_right|].
       cbv beta iota zeta. destruct (eqb i ind && eqb j ind); apply hasdef_ret.
     + exists None. eapply direct_bind_some; [exact run_context|].
       eapply direct_bind_some; [exact run_left|]. now apply direct_bind_none.
   - exists None. now apply direct_bind_none.
 }
 destruct runs as [result [defined result_value]]. exact defined.
Qed.

Definition arithmetic_certified_backend : template_split_backend declarations (template_universes Σ) :=
 template_shortcut_backend declarations (template_universes Σ)
  (template_completed_backend declarations (template_universes Σ))
  (arithmetic_compare_proposal declarations (template_universes Σ) valid_sort valid_instance)
   (arithmetic_request_selected declarations) (arithmetic_terms_selected declarations)
  arithmetic_compare_proposal_sound arithmetic_compare_proposal_total.
End Stage0.
End ProofStage0.
Import ProofStage0.

Module ProofStage1.
Section Stage1.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 {retro : RetroknowledgeWellformed Σ} (hInj : DeepTypeCtorInjStatement Σ)
 (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Context {context_validation : arithmetic_context_validation}.
Context {validation_correct : arithmetic_context_validation_correct
 wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances}.
Local Abbreviation arithmetic_context_validate := arithmetic_stage_validate.
Lemma arithmetic_boolean_evaluated_comparison {boolean bmd}
 (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)) Γ context lhs rhs a b :
 wf_local Σ Γ -> trans_local Γ = context ->
 arithmetic_boolean_value_correct (Σ := Σ) (boolean := boolean) lhs a ->
 arithmetic_boolean_value_correct (Σ := Σ) (boolean := boolean) rhs b ->
 graph (TemplateSplit.step declarations (template_universes Σ))
  (split_compare context (Ast.tInd (mkInd boolean 0) []) Sort.type1
   context (Ast.tInd (mkInd boolean 0) []) Sort.type1
   (arithmetic_boolean_expression_raw lhs) (arithmetic_boolean_expression_raw rhs)) (Some (Bool.eqb a b)).
Proof.
 intros local erased_context left_value right_value.
 destruct (@arithmetic_boolean_value_in_context cf gc pc gcc Σ wfΣ boolean lhs a left_value Γ local)
  as [[l [[typed_left erased_left] converted_left]]].
 destruct (@arithmetic_boolean_value_in_context cf gc pc gcc Σ wfΣ boolean rhs b right_value Γ local)
  as [[r [[typed_right erased_right] converted_right]]].
 pose proof (arithmetic_boolean_type_typing bview bfound Γ local) as sorted.
 pose (problem := {| PCUICSafeConversionView.problem_context := Γ;
  PCUICSafeConversionView.problem_left := l;PCUICSafeConversionView.problem_right := r;
  PCUICSafeConversionView.problem_type := literal_nat_type boolean;PCUICSafeConversionView.problem_sort := Sort.type1;
  PCUICSafeConversionView.problem_kind := CompareValue;PCUICSafeConversionView.problem_left_typed := sq typed_left;
  PCUICSafeConversionView.problem_right_typed := sq typed_right;PCUICSafeConversionView.problem_type_sorted := sq sorted |}).
 destruct (template_split_value_total wfΣ hInj hHeads hNorm hComparison translated
  (origin_own_request problem) eq_refl) as [answer [execution agreement]].
 change (answer = true <-> ∥ convSpec0 typing Σ Γ l r (literal_nat_type boolean) ∥) in agreement.
 assert (numeric : (∥ convSpec0 typing Σ Γ l r (literal_nat_type boolean) ∥) <-> a = b).
 { split.
   - intros [converted];eapply (arithmetic_boolean_injective wfΣ hNorm hInj bview bfound).
     eapply conv_Trans;[exact (typing_closed_context typed_left)| |].
     + now apply conv_Sym.
     + eapply conv_Trans;[exact (typing_closed_context typed_left)|exact converted|exact converted_right].
   - intros same;subst b;apply sq.
     eapply conv_Trans;[exact (typing_closed_context typed_left)|exact converted_left|now apply conv_Sym]. }
 assert (answer_equal : answer = Bool.eqb a b).
 { apply Bool.eq_true_iff_eq;rewrite agreement,numeric;symmetry;apply Bool.eqb_true_iff. }
 change (graph (TemplateSplit.step declarations (template_universes Σ))
  (split_compare (trans_local Γ) (trans (literal_nat_type boolean)) Sort.type1
   (trans_local Γ) (trans (literal_nat_type boolean)) Sort.type1 (trans l) (trans r)) (Some answer)) in execution.
 rewrite answer_equal,erased_context,erased_left,erased_right in execution;exact execution.
Qed.

Lemma arithmetic_boolean_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_boolean_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q result observed;destruct q as [request|context A s context' B r lhs rhs|context context' lhs rhs];
  cbn [arithmetic_boolean_proposal] in observed;
  try (apply arithmetic_validation_return_inv in observed;discriminate observed).
 destruct (arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) &&
   eqb_template_term A B) eqn:eligible;[|apply arithmetic_validation_return_inv in observed;discriminate].
 apply andb_true_iff in eligible as [eligible same_type];apply andb_true_iff in eligible as [eligible right_sort];
 apply andb_true_iff in eligible as [same_context left_sort].
 apply arithmetic_context_same_sound in same_context;subst context'.
 apply negb_true_iff in left_sort;apply negb_true_iff in right_sort.
 destruct (eqb_template_term_spec A B) as [same|different];[subst B|discriminate same_type].
 destruct A;try (apply arithmetic_validation_return_inv in observed;discriminate).
 destruct ind as [boolean [|member]];[|apply arithmetic_validation_return_inv in observed;discriminate].
 destruct u as [|level rest];[|apply arithmetic_validation_return_inv in observed;discriminate].
 destruct (template_boolean_literal_type declarations (mkInd boolean 0)) as [ty|] eqn:checked;
  [|apply arithmetic_validation_return_inv in observed;discriminate].
 destruct (arithmetic_boolean_reify lhs) as [left_expression|] eqn:parsed_left;
  [|apply arithmetic_validation_return_inv in observed;discriminate].
 destruct (arithmetic_boolean_reify rhs) as [right_expression|] eqn:parsed_right;
  [|apply arithmetic_validation_return_inv in observed;discriminate].
 destruct (arithmetic_boolean_is_call left_expression || arithmetic_boolean_is_call right_expression);
  [|apply arithmetic_validation_return_inv in observed;discriminate].
 unfold direct_bind in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[unit|] [context_checked middle]];
  [destruct unit|apply arithmetic_validation_return_inv in middle;discriminate].
 destruct (arithmetic_validation_bind_inv _ _ _ middle) as [[a|] [left_checked remaining]];
  [|apply arithmetic_validation_return_inv in remaining;discriminate].
 destruct (arithmetic_validation_bind_inv _ _ _ remaining) as [[b|] [right_checked returned]];
  [|apply arithmetic_validation_return_inv in returned;discriminate].
 apply arithmetic_validation_return_inv in returned;injection returned as <-.
 destruct (template_boolean_literal_type_metadata _ _ _ translated checked) as [[bmd [bfound bview]]].
 destruct (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances context context_checked) as [[Γ [local erased_context]]].
 pose proof (arithmetic_boolean_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances bview bfound left_expression a left_checked) as left_value.
 pose proof (arithmetic_boolean_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances bview bfound right_expression b right_checked) as right_value.
 rewrite <- (arithmetic_boolean_reify_exact lhs left_expression parsed_left),
   <- (arithmetic_boolean_reify_exact rhs right_expression parsed_right).
 eapply (TemplateConversionTwoContextsRelevance.template_split_compare_relevance declarations
  (template_universes Σ) (backend := template_completed_backend declarations (template_universes Σ)))
   with (s := Sort.type1) (r := Sort.type1).
 - cbn;now rewrite left_sort.
 - cbn;now rewrite right_sort.
 - exact (arithmetic_boolean_evaluated_comparison bview bfound Γ context left_expression right_expression a b
    local erased_context left_value right_value).
Qed.
Lemma arithmetic_boolean_proposal_total :
 proposal_total (arithmetic_boolean_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q;assert (runs : exists result,
  arithmetic_boolean_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ result).
 { destruct q as [request|context A s context' B r lhs rhs|context context' lhs rhs];
    cbn [arithmetic_boolean_proposal];try (eexists;apply hasdef_ret).
   destruct (arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) &&
    eqb_template_term A B);[|eexists;apply hasdef_ret].
   destruct A;try (eexists;apply hasdef_ret).
   destruct ind as [boolean [|member]];[|eexists;apply hasdef_ret].
   destruct u as [|level rest];[|eexists;apply hasdef_ret].
   destruct (template_boolean_literal_type declarations (mkInd boolean 0)) as [ty|] eqn:checked;
    [|eexists;apply hasdef_ret].
   destruct (arithmetic_boolean_reify lhs) as [left_expression|];[|eexists;apply hasdef_ret].
   destruct (arithmetic_boolean_reify rhs) as [right_expression|];[|eexists;apply hasdef_ret].
   destruct (arithmetic_boolean_is_call left_expression || arithmetic_boolean_is_call right_expression);
    [|eexists;apply hasdef_ret].
   destruct (template_boolean_literal_type_metadata _ _ _ translated checked) as [[bmd [bfound bview]]].
   destruct (arithmetic_context_validate_correct wfΣ hInj hHeads hNorm hComparison declarations translated
    valid_sort valid_instance sorts instances context) as [[[]|] [run_context sound_context]].
   - destruct (arithmetic_boolean_evaluate_total wfΣ hInj hHeads hNorm hComparison declarations translated
      valid_sort valid_instance sorts instances bview bfound left_expression) as [[a|] run_left].
     2: { exists None;eapply direct_bind_some;[exact run_context|now apply direct_bind_none]. }
     destruct (arithmetic_boolean_evaluate_total wfΣ hInj hHeads hNorm hComparison declarations translated
      valid_sort valid_instance sorts instances bview bfound right_expression) as [[b|] run_right].
     + exists (Some (Some (Bool.eqb a b)));eapply direct_bind_some;[exact run_context|].
       eapply direct_bind_some;[exact run_left|];eapply direct_bind_some;[exact run_right|apply hasdef_ret].
     + exists None;eapply direct_bind_some;[exact run_context|].
       eapply direct_bind_some;[exact run_left|now apply direct_bind_none].
   - exists None;now apply direct_bind_none. }
 destruct runs as [result [defined get]];exact defined.
Qed.

Lemma arithmetic_combined_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_combined_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q result observed;unfold arithmetic_combined_proposal in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[answer|] [first remaining]].
 - apply arithmetic_validation_return_inv in remaining;injection remaining as <-.
   exact (arithmetic_compare_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances q answer first).
 - exact (arithmetic_boolean_proposal_sound q result remaining).
Qed.
Lemma arithmetic_combined_proposal_total :
 proposal_total (arithmetic_combined_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intro q.
 pose proof (arithmetic_compare_proposal_total wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances q) as defined_first.
 assert (first_run : arithmetic_compare_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦
  value _ defined_first) by (split;[exact defined_first|intro other;apply unique_value]).
 assert (runs : exists result,
  arithmetic_combined_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ result).
 { unfold arithmetic_combined_proposal.
   destruct (value _ defined_first) as [answer|].
   - exists (Some answer);eapply hasdef_bind;[exact first_run|apply hasdef_ret].
   - pose proof (arithmetic_boolean_proposal_total q) as defined_second.
     exists (value _ defined_second);eapply hasdef_bind;[exact first_run|].
     split;[exact defined_second|intro other;apply unique_value]. }
 destruct runs as [result [defined get]];exact defined.
Qed.
Definition arithmetic_boolean_certified_backend : template_split_backend declarations (template_universes Σ) :=
 template_shortcut_backend declarations (template_universes Σ)
  (template_completed_backend declarations (template_universes Σ))
  (arithmetic_combined_proposal declarations (template_universes Σ) valid_sort valid_instance)
  (arithmetic_combined_request_selected declarations) (arithmetic_combined_terms_selected declarations)
  arithmetic_combined_proposal_sound arithmetic_combined_proposal_total.
End Stage1.
End ProofStage1.
Import ProofStage1.

Module ProofStage2.
Section Stage2.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 {retro : RetroknowledgeWellformed Σ} (hInj : DeepTypeCtorInjStatement Σ)
 (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).


Context {context_validation : arithmetic_context_validation}.
Context {validation_correct : arithmetic_context_validation_correct
 wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances}.
Local Abbreviation arithmetic_context_validate := arithmetic_stage_validate.
Lemma arithmetic_boolean_head_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_boolean_head_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q result observed. destruct q as [request| | ];
   cbn [arithmetic_boolean_head_proposal] in observed;
   try (apply arithmetic_validation_return_inv in observed; discriminate).
 destruct request; cbn [arithmetic_boolean_head_proposal] in observed;
   try (apply arithmetic_validation_return_inv in observed; discriminate).
 destruct (arithmetic_worker_boolean_reify declarations t) as [expression|] eqn:parsed;
   [|apply arithmetic_validation_return_inv in observed;discriminate].
 destruct (arithmetic_stage_boolean_family declarations) as [boolean|] eqn:family;
   [|apply arithmetic_validation_return_inv in observed;discriminate].
 destruct arithmetic_worker_boolean_is_call; [|apply arithmetic_validation_return_inv in observed;discriminate].
 unfold direct_bind in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[unit|] [context_checked rest]];
   [destruct unit|apply arithmetic_validation_return_inv in rest;discriminate].
 destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[bit|] [evaluated returned]];
   [|apply arithmetic_validation_return_inv in returned;discriminate].
 apply arithmetic_validation_return_inv in returned. injection returned as <-.
 destruct (arithmetic_stage_boolean_family_checked _ _ family) as [A checked].
 destruct (template_boolean_literal_type_metadata _ _ _ translated checked) as [[bmd [bfound bview]]].
 destruct (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances Γ context_checked) as [[context [local erased_context]]].
 pose proof (arithmetic_worker_boolean_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances bview bfound expression bit evaluated) as correct.
 destruct (@arithmetic_worker_boolean_value_in_context cf gc pc gcc Σ wfΣ boolean expression bit correct context local)
   as [[source [[typed erased] converted]]].
 destruct (boolean_conversion_reduction wfΣ bview bfound hNorm hInj hComparison context source bit local typed converted)
   as [T reduced].
 destruct (deep_red_term_parts reduced) as [red stop].
 pose (task := {| head_task_end := arithmetic_boolean boolean bit; head_task_red := red;head_task_stop := stop |}).
 pose proof (template_split_head_task_total wfΣ hInj hHeads hNorm hComparison translated context source task (literal_nat_type boolean) typed) as run.
 assert (relevant : is_relevant typing Σ context (literal_nat_type boolean)).
 { eexists;split;[exact (arithmetic_boolean_type_typing bview bfound context local)|].
   constructor;reflexivity. }
 specialize (run relevant).
 rewrite (arithmetic_worker_boolean_reify_exact declarations t expression parsed) in erased.
 change (graph (TemplateSplit.step declarations (template_universes Σ))
   (split_local (request_whnf (trans_local context) (trans source)))
   (Some (trans (arithmetic_boolean boolean bit)))) in run.
 rewrite erased_context,erased in run. exact run.
Qed.

Lemma arithmetic_boolean_head_proposal_total :
 proposal_total (arithmetic_boolean_head_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intro q. assert (runs : exists result,
   arithmetic_boolean_head_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ result).
 { destruct q as [request| | ]; cbn [arithmetic_boolean_head_proposal]; try (eexists;apply hasdef_ret).
   destruct request; cbn [arithmetic_boolean_head_proposal]; try (eexists;apply hasdef_ret).
   destruct (arithmetic_worker_boolean_reify declarations t) as [expression|]; [|eexists;apply hasdef_ret].
   destruct (arithmetic_stage_boolean_family declarations) as [boolean|] eqn:family; [|eexists;apply hasdef_ret].
   destruct arithmetic_worker_boolean_is_call; [|eexists;apply hasdef_ret].
   destruct (arithmetic_context_validate_correct wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances Γ) as [result [run accepted]].
   destruct result as [unit|]; [destruct unit|exists None;now apply direct_bind_none].
   destruct (arithmetic_stage_boolean_family_checked _ _ family) as [A checked].
   destruct (template_boolean_literal_type_metadata _ _ _ translated checked) as [[bmd [bfound bview]]].
   destruct (arithmetic_worker_boolean_evaluate_total wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances bview bfound expression) as [answer evaluated].
   destruct answer as [bit|].
   - exists (Some (Some (arithmetic_raw_boolean (mkInd boolean 0) bit))).
     eapply direct_bind_some;[exact run|]. eapply direct_bind_some;[exact evaluated|apply hasdef_ret].
   - exists None;eapply direct_bind_some;[exact run|now apply direct_bind_none]. }
 destruct runs as [result [ready returned]]. exact ready.
Qed.
End Stage2.
End ProofStage2.
Import ProofStage2.

Module ProofStage3.
Section Stage3.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 {retro : RetroknowledgeWellformed Σ} (hInj : DeepTypeCtorInjStatement Σ)
 (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).


Context {context_validation : arithmetic_context_validation}.
Context {validation_correct : arithmetic_context_validation_correct
 wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances}.
Local Abbreviation arithmetic_context_validate := arithmetic_stage_validate.
Lemma arithmetic_character_boolean_head_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_character_boolean_head_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q result observed. destruct q as [request| | ];
   cbn [arithmetic_character_boolean_head_proposal] in observed;
   try (apply arithmetic_validation_return_inv in observed; discriminate).
 destruct request; cbn [arithmetic_character_boolean_head_proposal] in observed;
   try (apply arithmetic_validation_return_inv in observed; discriminate).
 destruct (arithmetic_character_boolean_reify t) as [expression|] eqn:parsed;
   [|apply arithmetic_validation_return_inv in observed;discriminate].
 destruct (arithmetic_stage_boolean_family declarations) as [boolean|] eqn:family;
   [|apply arithmetic_validation_return_inv in observed;discriminate].
 destruct arithmetic_boolean_is_call; [|apply arithmetic_validation_return_inv in observed;discriminate].
 unfold direct_bind in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[unit|] [context_checked rest]];
   [destruct unit|apply arithmetic_validation_return_inv in rest;discriminate].
 destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[bit|] [evaluated returned]];
   [|apply arithmetic_validation_return_inv in returned;discriminate].
 apply arithmetic_validation_return_inv in returned. injection returned as <-.
 destruct (arithmetic_stage_boolean_family_checked _ _ family) as [A checked].
 destruct (template_boolean_literal_type_metadata _ _ _ translated checked) as [[bmd [bfound bview]]].
 destruct (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances Γ context_checked) as [[context [local erased_context]]].
 pose proof (arithmetic_character_boolean_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances bview bfound expression bit evaluated) as correct.
 destruct (@arithmetic_boolean_value_in_context cf gc pc gcc Σ wfΣ boolean expression bit correct context local)
   as [[source [[typed erased] converted]]].
 destruct (boolean_conversion_reduction wfΣ bview bfound hNorm hInj hComparison context source bit local typed converted)
   as [T reduced].
 destruct (deep_red_term_parts reduced) as [red stop].
 pose (task := {| head_task_end := arithmetic_boolean boolean bit; head_task_red := red;head_task_stop := stop |}).
 pose proof (template_split_head_task_total wfΣ hInj hHeads hNorm hComparison translated context source task (literal_nat_type boolean) typed) as run.
 assert (relevant : is_relevant typing Σ context (literal_nat_type boolean)).
 { eexists;split;[exact (arithmetic_boolean_type_typing bview bfound context local)|].
   constructor;reflexivity. }
 specialize (run relevant).
 rewrite (arithmetic_character_boolean_reify_exact t expression parsed) in erased.
 change (graph (TemplateSplit.step declarations (template_universes Σ))
   (split_local (request_whnf (trans_local context) (trans source)))
   (Some (trans (arithmetic_boolean boolean bit)))) in run.
 rewrite erased_context,erased in run. exact run.
Qed.

Lemma arithmetic_character_boolean_head_proposal_total :
 proposal_total (arithmetic_character_boolean_head_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intro q. assert (runs : exists result,
   arithmetic_character_boolean_head_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ result).
 { destruct q as [request| | ]; cbn [arithmetic_character_boolean_head_proposal]; try (eexists;apply hasdef_ret).
   destruct request; cbn [arithmetic_character_boolean_head_proposal]; try (eexists;apply hasdef_ret).
   destruct (arithmetic_character_boolean_reify t) as [expression|]; [|eexists;apply hasdef_ret].
   destruct (arithmetic_stage_boolean_family declarations) as [boolean|] eqn:family; [|eexists;apply hasdef_ret].
   destruct arithmetic_boolean_is_call; [|eexists;apply hasdef_ret].
   destruct (arithmetic_context_validate_correct wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances Γ) as [result [run accepted]].
   destruct result as [unit|]; [destruct unit|exists None;now apply direct_bind_none].
   destruct (arithmetic_stage_boolean_family_checked _ _ family) as [A checked].
   destruct (template_boolean_literal_type_metadata _ _ _ translated checked) as [[bmd [bfound bview]]].
   destruct (arithmetic_character_boolean_evaluate_total wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances bview bfound expression) as [answer evaluated].
   destruct answer as [bit|].
   - exists (Some (Some (arithmetic_raw_boolean (mkInd boolean 0) bit))).
     eapply direct_bind_some;[exact run|]. eapply direct_bind_some;[exact evaluated|apply hasdef_ret].
   - exists None;eapply direct_bind_some;[exact run|now apply direct_bind_none]. }
 destruct runs as [result [ready returned]]. exact ready.
Qed.
End Stage3.
End ProofStage3.
Import ProofStage3.

Module ProofStage4.
Section Stage4.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 {retro : RetroknowledgeWellformed Σ} (hInj : DeepTypeCtorInjStatement Σ)
 (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Context {context_validation : arithmetic_context_validation}.
Context {validation_correct : arithmetic_context_validation_correct
 wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances}.
Local Abbreviation arithmetic_context_validate := arithmetic_stage_validate.
Lemma arithmetic_local_boolean_check_correct boolean bmd
 (view : literal_block_view LiteralBool boolean bmd)
 (found : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)) Γ raw :
 wf_local Σ Γ ->
 exists answer, arithmetic_numeral_term_check declarations (template_universes Σ)
  valid_sort valid_instance (mkInd boolean 0) (trans_local Γ) raw ↦ answer /\
 match answer with None => True | Some _ =>
  ∥ ∑ source, (Σ ⨾ Γ ⊢ source : literal_nat_type boolean) * (trans source = raw) ∥ end.
Proof.
 intro local. unfold arithmetic_numeral_term_check.
 change (Ast.tInd (mkInd boolean 0) []) with (trans (literal_nat_type boolean)).
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 eapply direct_check_correct with (Γ := Γ) (A := literal_nat_type boolean) (s := Sort.type1); eauto.
 - exact (arithmetic_boolean_type_typing view found Γ local).
 - eapply arithmetic_frame_infer_correct; eauto.
Qed.
Lemma arithmetic_local_boolean_head_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_local_boolean_head_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q result observed. destruct q as [request| | ];
   cbn [arithmetic_local_boolean_head_proposal] in observed;
   try (apply arithmetic_validation_return_inv in observed; discriminate).
 destruct request; cbn [arithmetic_local_boolean_head_proposal] in observed;
   try (apply arithmetic_validation_return_inv in observed; discriminate).
 destruct (negb (arithmetic_local_boolean_surface t) || Ast.closedn 0 t); [apply arithmetic_validation_return_inv in observed;discriminate|].
 set (candidate := arithmetic_local_data_candidate Γ t) in *.
 destruct (negb (Ast.closedn 0 candidate) || eqb_template_term t candidate);
   [apply arithmetic_validation_return_inv in observed;discriminate|].
 destruct (arithmetic_worker_boolean_reify declarations candidate) as [expression|] eqn:parsed;
   [|apply arithmetic_validation_return_inv in observed;discriminate].
 destruct (arithmetic_stage_boolean_family declarations) as [boolean|] eqn:family;
   [|apply arithmetic_validation_return_inv in observed;discriminate].
 destruct arithmetic_worker_boolean_is_call; [|apply arithmetic_validation_return_inv in observed;discriminate].
 unfold direct_bind in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[unit|] [context_checked rest]];
   [destruct unit|apply arithmetic_validation_return_inv in rest;discriminate].
 destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[bit|] [evaluated rest2]];
   [|apply arithmetic_validation_return_inv in rest2;discriminate].
 destruct (arithmetic_validation_bind_inv _ _ _ rest2) as [[unit|] [original_checked rest3]];
   [destruct unit|apply arithmetic_validation_return_inv in rest3;discriminate].
 destruct (arithmetic_validation_bind_inv _ _ _ rest3) as [[[]|] [compared returned]];
   try (apply arithmetic_validation_return_inv in returned;discriminate).
 apply arithmetic_validation_return_inv in returned. injection returned as <-.
 destruct (arithmetic_stage_boolean_family_checked _ _ family) as [A checked].
 destruct (template_boolean_literal_type_metadata _ _ _ translated checked) as [[bmd [bfound bview]]].
 destruct (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances Γ context_checked) as [[context [local erased_context]]].
 pose proof (arithmetic_worker_boolean_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances bview bfound expression bit evaluated) as correct.
 destruct (@arithmetic_worker_boolean_value_in_context cf gc pc gcc Σ wfΣ boolean expression bit correct context local)
   as [[source [[typed erased] converted]]].
 rewrite (arithmetic_worker_boolean_reify_exact declarations candidate expression parsed) in erased.
 destruct (arithmetic_local_boolean_check_correct boolean bmd bview bfound context t local)
   as [accepted [ran sound]].
 rewrite erased_context in ran.
 pose proof (direct_hasdef_unique _ _ _ ran original_checked) as same. subst accepted.
 destruct sound as [[original [original_typed original_erased]]].
 rewrite <- erased_context, <- original_erased, <- erased in compared.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 assert (between : ∥ convSpec0 typing Σ context original source (literal_nat_type boolean) ∥).
 { eapply (proj1 (direct_model_conversion_iff comparison (sq original_typed) (sq typed)
     (sq (arithmetic_boolean_type_typing bview bfound context local)))); exact compared. }
 destruct between as [between].
 assert (to_bit : convSpec0 typing Σ context original (arithmetic_boolean boolean bit) (literal_nat_type boolean)).
 { eapply conv_Trans; [exact (typing_closed_context original_typed)|exact between|exact converted]. }
 destruct (boolean_conversion_reduction wfΣ bview bfound hNorm hInj hComparison context original bit local original_typed to_bit)
   as [T reduced].
 destruct (deep_red_term_parts reduced) as [red stop].
 pose (task := {| head_task_end := arithmetic_boolean boolean bit; head_task_red := red;head_task_stop := stop |}).
 pose proof (template_split_head_task_total wfΣ hInj hHeads hNorm hComparison translated context original task (literal_nat_type boolean) original_typed) as run.
 assert (relevant : is_relevant typing Σ context (literal_nat_type boolean)).
 { eexists;split;[exact (arithmetic_boolean_type_typing bview bfound context local)|]. constructor;reflexivity. }
 specialize (run relevant).
 change (graph (TemplateSplit.step declarations (template_universes Σ))
   (split_local (request_whnf (trans_local context) (trans original)))
   (Some (trans (arithmetic_boolean boolean bit)))) in run.
 rewrite erased_context,original_erased in run. exact run.
Qed.

Lemma arithmetic_local_boolean_head_proposal_total :
 proposal_total (arithmetic_local_boolean_head_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intro q. assert (runs : exists result,
   arithmetic_local_boolean_head_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ result).
 { destruct q as [request| | ]; cbn [arithmetic_local_boolean_head_proposal]; try (eexists;apply hasdef_ret).
   destruct request; cbn [arithmetic_local_boolean_head_proposal]; try (eexists;apply hasdef_ret).
   destruct (negb (arithmetic_local_boolean_surface t) || Ast.closedn 0 t); [eexists;apply hasdef_ret|].
   set (candidate := arithmetic_local_data_candidate Γ t).
   destruct (negb (Ast.closedn 0 candidate) || eqb_template_term t candidate); [eexists;apply hasdef_ret|].
   destruct (arithmetic_worker_boolean_reify declarations candidate) as [expression|] eqn:parsed; [|eexists;apply hasdef_ret].
   destruct (arithmetic_stage_boolean_family declarations) as [boolean|] eqn:family; [|eexists;apply hasdef_ret].
   destruct arithmetic_worker_boolean_is_call; [|eexists;apply hasdef_ret].
   destruct (arithmetic_context_validate_correct wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances Γ) as [result [run accepted]].
   destruct result as [unit|]; [destruct unit|exists None;now apply direct_bind_none].
   destruct accepted as [[context [local erased_context]]].
   destruct (arithmetic_stage_boolean_family_checked _ _ family) as [A checked].
   destruct (template_boolean_literal_type_metadata _ _ _ translated checked) as [[bmd [bfound bview]]].
   destruct (arithmetic_worker_boolean_evaluate_total wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances bview bfound expression) as [answer evaluated].
   destruct answer as [bit|]; [|exists None;eapply direct_bind_some;[exact run|now apply direct_bind_none]].
   destruct (arithmetic_local_boolean_check_correct boolean bmd bview bfound context t local)
     as [result [original_checked original_sound]].
   rewrite erased_context in original_checked.
   destruct result as [unit|]; [destruct unit|exists None;eapply direct_bind_some;[exact run|];
     eapply direct_bind_some;[exact evaluated|now apply direct_bind_none]].
   destruct original_sound as [[original [original_typed original_erased]]].
   pose proof (arithmetic_worker_boolean_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances bview bfound expression bit evaluated) as correct.
   destruct (@arithmetic_worker_boolean_value_in_context cf gc pc gcc Σ wfΣ boolean expression bit correct context local)
     as [[source [[typed erased] converted]]].
   rewrite (arithmetic_worker_boolean_reify_exact declarations candidate expression parsed) in erased.
   pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
   destruct (@direct_model_conversion_total cf gc pc pst Σ declarations _ comparison
     context original source (literal_nat_type boolean) Sort.type1
     (sq original_typed) (sq typed) (sq (arithmetic_boolean_type_typing bview bfound context local)))
     as [answer [compared agrees]].
   rewrite erased_context,original_erased,erased in compared.
   eexists. eapply direct_bind_some;[exact run|].
   eapply direct_bind_some;[exact evaluated|]. eapply direct_bind_some;[exact original_checked|].
   eapply hasdef_bind;[exact compared|apply hasdef_ret]. }
 destruct runs as [result [defined observed]]. exact defined.
Qed.

End Stage4.
End ProofStage4.
Import ProofStage4.

Module ProofStage5.
Section Stage5.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext}
 (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ} (hInj : DeepTypeCtorInjStatement Σ)
 (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u)
 (frozen : template_split_backend declarations (template_universes Σ))
 (body_agrees : frozen.(template_split_body) =
   (template_completed_backend declarations (template_universes Σ)).(template_split_body)).

Context {context_validation : arithmetic_context_validation}.
Context {validation_correct : arithmetic_context_validation_correct
 wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances}.
Local Abbreviation arithmetic_context_validate := arithmetic_stage_validate.
Lemma arithmetic_frozen_values {Γ t u A s}
 (left : ∥ Σ ⨾ Γ ⊢ t : A ∥) (right : ∥ Σ ⨾ Γ ⊢ u : A ∥)
 (sorted : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) :
 exists answer,
  frozen.(template_split_execute)
   (split_compare (trans_local Γ) (trans A) s (trans_local Γ) (trans A) s (trans t) (trans u))
    ↦ Some answer /\
  (answer = true <-> ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥).
Proof.
 pose (problem := {| problem_context := Γ;problem_left := t;problem_right := u;
  problem_type := A;problem_sort := s;problem_kind := CompareValue;
  problem_left_typed := left;problem_right_typed := right;problem_type_sorted := sorted |}).
 destruct (template_split_value_total wfΣ hInj hHeads hNorm hComparison translated
   (origin_own_request problem) eq_refl) as [answer [computed agrees]].
 exists answer;split;[|exact agrees].
 apply template_split_graph_execute. rewrite body_agrees. exact computed.
Qed.

Lemma arithmetic_frozen_boolean_correct boolean bmd
 (view : literal_block_view LiteralBool boolean bmd)
 (found : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)) source
 (typed : Σ ⨾ [] ⊢ source : literal_nat_type boolean) :
 exists result, arithmetic_frozen_boolean declarations (template_universes Σ) frozen boolean (trans source) ↦ result /\
 match result with None => True | Some bit =>
   ∥ Σ ⨾ [] ⊢ source ≡ arithmetic_boolean boolean bit : literal_nat_type boolean ∥ end.
Proof.
 destruct (arithmetic_frozen_values (sq typed)
   (sq (arithmetic_boolean_typing view found [] true ltac:(constructor)))
   (sq (arithmetic_boolean_type_typing view found [] ltac:(constructor)))) as [a [first agrees]].
 rewrite arithmetic_boolean_erasure in first.
 unfold arithmetic_frozen_boolean.
 destruct a.
 - exists (Some true);split;[eapply hasdef_bind;[exact first|apply hasdef_ret]|now apply agrees].
 - destruct (arithmetic_frozen_values (sq typed)
     (sq (arithmetic_boolean_typing view found [] false ltac:(constructor)))
     (sq (arithmetic_boolean_type_typing view found [] ltac:(constructor)))) as [b [second agrees']].
   rewrite arithmetic_boolean_erasure in second.
   destruct b;[exists (Some false)|exists None];split.
   + eapply hasdef_bind;[exact first|]. cbn;eapply hasdef_bind;[exact second|apply hasdef_ret].
   + now apply agrees'.
   + eapply hasdef_bind;[exact first|]. cbn;eapply hasdef_bind;[exact second|apply hasdef_ret].
   + exact I.
Qed.

Lemma arithmetic_closed_boolean_value boolean bmd
 (view : literal_block_view LiteralBool boolean bmd)
 (found : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)) candidate bit :
 arithmetic_numeral_term_check declarations (template_universes Σ) valid_sort valid_instance
   (mkInd boolean 0) [] candidate ↦ Some tt ->
 arithmetic_frozen_boolean declarations (template_universes Σ) frozen boolean candidate ↦ Some bit ->
 forall Γ, wf_local Σ Γ ->
 ∥ ∑ source, ((Σ ⨾ Γ ⊢ source : literal_nat_type boolean) * (trans source = candidate)) *
   (Σ ⨾ Γ ⊢ source ≡ arithmetic_boolean boolean bit : literal_nat_type boolean) ∥.
Proof.
 intros checked compared Γ local.
 destruct (arithmetic_local_boolean_check_correct wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances boolean bmd view found [] candidate ltac:(constructor))
  as [answer [ran sound]].
 pose proof (direct_hasdef_unique _ _ _ ran checked) as same. subst answer.
 destruct sound as [[source [typed erased]]].
 destruct (arithmetic_frozen_boolean_correct boolean bmd view found source typed) as [result [evaluated correct]].
 rewrite erased in evaluated.
 pose proof (direct_hasdef_unique _ _ _ evaluated compared) as same;subst result.
 destruct correct as [converted].
 pose proof (subject_closed (wfΣ := wfΣ) typed) as closed.
 assert (extended : wf_local Σ ([] ,,, Γ)) by (now rewrite app_context_nil_l).
 pose proof (weakening (gcc := gcc) Σ [] Γ source (literal_nat_type boolean) wfΣ extended typed) as typed'.
 rewrite app_context_nil_l, (lift_closed _ 0 source closed) in typed'.
 cbn [literal_nat_type lift0 lift] in typed'.
 pose proof (weakening_convSpec0 (wfΣ := wfΣ) (Γ := []) (Γ' := []) (Γ'' := Γ)
   extended eq_refl converted) as converted'.
 rewrite !app_context_nil_l in converted';cbn [app_context] in converted'.
 rewrite (lift_closed _ 0 source closed) in converted'.
 cbn [literal_nat_type arithmetic_boolean lift0 lift map] in converted'.
 apply sq;exists source;exact ((typed',erased),converted').
Qed.

Lemma arithmetic_closed_certificate_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_closed_certificate declarations (template_universes Σ)
    valid_sort valid_instance frozen).
Proof.
 intros q result observed. destruct q as [request| | ];
  cbn [arithmetic_closed_certificate] in observed;
  try (apply arithmetic_validation_return_inv in observed;discriminate).
 destruct request;cbn [arithmetic_closed_certificate] in observed;
  try (apply arithmetic_validation_return_inv in observed;discriminate).
 destruct arithmetic_certificate_request;[|apply arithmetic_validation_return_inv in observed;discriminate].
 set (candidate := arithmetic_closed_candidate Γ t) in *.
 destruct (negb (Ast.closedn 0 candidate) || eqb_template_term t candidate);
  [apply arithmetic_validation_return_inv in observed;discriminate|].
 destruct (arithmetic_stage_boolean_family declarations) as [boolean|] eqn:family;
  [|apply arithmetic_validation_return_inv in observed;discriminate].
 unfold direct_bind in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[unit|] [context_checked rest]];
  [destruct unit|apply arithmetic_validation_return_inv in rest;discriminate].
 destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[unit|] [original_checked rest2]];
  [destruct unit|apply arithmetic_validation_return_inv in rest2;discriminate].
 destruct (arithmetic_validation_bind_inv _ _ _ rest2) as [[unit|] [candidate_checked rest3]];
  [destruct unit|apply arithmetic_validation_return_inv in rest3;discriminate].
 destruct (arithmetic_validation_bind_inv _ _ _ rest3) as [[[]|] [between rest4]];
  try (apply arithmetic_validation_return_inv in rest4;discriminate).
 destruct (arithmetic_validation_bind_inv _ _ _ rest4) as [[bit|] [evaluated returned]];
  try (apply arithmetic_validation_return_inv in returned;discriminate).
 apply arithmetic_validation_return_inv in returned;injection returned as <-.
 destruct (arithmetic_stage_boolean_family_checked _ _ family) as [A checked].
 destruct (template_boolean_literal_type_metadata _ _ _ translated checked) as [[bmd [bfound bview]]].
 destruct (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances Γ context_checked) as [[context [local erased_context]]].
 destruct (arithmetic_closed_boolean_value boolean bmd bview bfound candidate bit candidate_checked evaluated context local)
  as [[source [[typed erased] converted]]].
 destruct (arithmetic_local_boolean_check_correct wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances boolean bmd bview bfound context t local)
  as [accepted [ran sound]].
 rewrite erased_context in ran.
 pose proof (direct_hasdef_unique _ _ _ ran original_checked) as same;subst accepted.
 destruct sound as [[original [original_typed original_erased]]].
 rewrite <- erased_context, <- original_erased, <- erased in between.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 assert (bridge : ∥ convSpec0 typing Σ context original source (literal_nat_type boolean) ∥).
 { eapply (proj1 (direct_model_conversion_iff comparison (sq original_typed) (sq typed)
   (sq (arithmetic_boolean_type_typing bview bfound context local))));exact between. }
 destruct bridge as [bridge].
 assert (to_bit : convSpec0 typing Σ context original (arithmetic_boolean boolean bit) (literal_nat_type boolean)).
 { eapply conv_Trans;[exact (typing_closed_context original_typed)|exact bridge|exact converted]. }
 destruct (boolean_conversion_reduction wfΣ bview bfound hNorm hInj hComparison context original bit local original_typed to_bit)
  as [T reduced].
 destruct (deep_red_term_parts reduced) as [red stop].
 pose (task := {| head_task_end := arithmetic_boolean boolean bit;head_task_red := red;head_task_stop := stop |}).
 pose proof (template_split_head_task_total wfΣ hInj hHeads hNorm hComparison translated context original task
   (literal_nat_type boolean) original_typed) as run.
 assert (relevant : is_relevant typing Σ context (literal_nat_type boolean)).
 { eexists;split;[exact (arithmetic_boolean_type_typing bview bfound context local)|]. constructor;reflexivity. }
 specialize (run relevant).
 change (graph (TemplateSplit.step declarations (template_universes Σ))
   (split_local (request_whnf (trans_local context) (trans original)))
   (Some (trans (arithmetic_boolean boolean bit)))) in run.
 rewrite erased_context,original_erased in run;exact run.
Qed.


Lemma arithmetic_closed_certificate_total :
 proposal_total (arithmetic_closed_certificate declarations (template_universes Σ)
   valid_sort valid_instance frozen).
Proof.
 intro q. assert (runs : exists result,
   arithmetic_closed_certificate declarations (template_universes Σ) valid_sort valid_instance frozen q ↦ result).
 { destruct q as [request| | ];cbn [arithmetic_closed_certificate];try (eexists;apply hasdef_ret).
   destruct request;cbn [arithmetic_closed_certificate];try (eexists;apply hasdef_ret).
   destruct arithmetic_certificate_request;[|eexists;apply hasdef_ret].
   set (candidate := arithmetic_closed_candidate Γ t).
   destruct (negb (Ast.closedn 0 candidate) || eqb_template_term t candidate);[eexists;apply hasdef_ret|].
   destruct (arithmetic_stage_boolean_family declarations) as [boolean|] eqn:family;[|eexists;apply hasdef_ret].
   destruct (arithmetic_context_validate_correct wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances Γ) as [result [context_run context_sound]].
   destruct result as [unit|];[destruct unit|exists None;now apply direct_bind_none].
   destruct context_sound as [[context [local erased_context]]].
   destruct (arithmetic_stage_boolean_family_checked _ _ family) as [A checked].
   destruct (template_boolean_literal_type_metadata _ _ _ translated checked) as [[bmd [bfound bview]]].
   destruct (arithmetic_local_boolean_check_correct wfΣ hInj hHeads hNorm hComparison declarations translated
    valid_sort valid_instance sorts instances boolean bmd bview bfound context t local)
    as [result [original_run original_sound]].
   rewrite erased_context in original_run.
   destruct result as [unit|];[destruct unit|exists None;eapply direct_bind_some;[exact context_run|now apply direct_bind_none]].
   destruct original_sound as [[original [original_typed original_erased]]].
   destruct (arithmetic_local_boolean_check_correct wfΣ hInj hHeads hNorm hComparison declarations translated
    valid_sort valid_instance sorts instances boolean bmd bview bfound [] candidate ltac:(constructor))
    as [result [candidate_run candidate_sound]].
   destruct result as [unit|];[destruct unit|exists None;eapply direct_bind_some;[exact context_run|];
     eapply direct_bind_some;[exact original_run|now apply direct_bind_none]].
   destruct candidate_sound as [[source [typed erased]]].
   pose proof (subject_closed (wfΣ := wfΣ) typed) as closed.
   assert (extended : wf_local Σ ([] ,,, context)) by (now rewrite app_context_nil_l).
   pose proof (weakening (gcc := gcc) Σ [] context source (literal_nat_type boolean) wfΣ extended typed) as typed_here.
   rewrite app_context_nil_l,(lift_closed _ 0 source closed) in typed_here.
   cbn [literal_nat_type lift0 lift] in typed_here.
   pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
   destruct (@direct_model_conversion_total cf gc pc pst Σ declarations _ comparison context original source
     (literal_nat_type boolean) Sort.type1 (sq original_typed) (sq typed_here)
     (sq (arithmetic_boolean_type_typing bview bfound context local))) as [answer [compared agrees]].
   rewrite erased_context,original_erased,erased in compared.
   destruct answer;[|exists None;eapply direct_bind_some;[exact context_run|];
     eapply direct_bind_some;[exact original_run|];eapply direct_bind_some;[exact candidate_run|];
     eapply hasdef_bind;[exact compared|apply hasdef_ret]].
   destruct (arithmetic_frozen_boolean_correct boolean bmd bview bfound source typed)
     as [result [evaluated correct]].
   rewrite erased in evaluated.
   destruct result as [b|].
   all: eexists;eapply direct_bind_some;[exact context_run|];
     eapply direct_bind_some;[exact original_run|];eapply direct_bind_some;[exact candidate_run|];
     eapply hasdef_bind;[exact compared|];cbn;unfold direct_bind;
     eapply hasdef_bind;[exact evaluated|apply hasdef_ret]. }
 destruct runs as [result [defined observed]];exact defined.
Qed.

End Stage5.
End ProofStage5.
Import ProofStage5.

Module ProofStage6.
Section Stage6.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u)
 guard (guard_valid : direct_recursive_guard_spec (Σ := Σ) guard).

Context {context_validation : arithmetic_context_validation}.
Context {validation_correct : arithmetic_context_validation_correct
 wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances}.
Local Abbreviation arithmetic_context_validate := arithmetic_stage_validate.
Lemma arithmetic_worker_evaluated_comparison Γ context ind lhs rhs a b :
 wf_local Σ Γ -> trans_local Γ = context ->
 arithmetic_worker_value_correct (Σ := Σ) lhs ind a ->
 arithmetic_worker_value_correct (Σ := Σ) rhs ind b ->
 graph (TemplateSplit.step declarations (template_universes Σ))
   (split_compare context (Ast.tInd ind []) Sort.type1 context (Ast.tInd ind []) Sort.type1
      (arithmetic_worker_expression_raw lhs) (arithmetic_worker_expression_raw rhs)) (Some (NatLit.eqb a b)).
Proof.
 intros local erased_context left_value right_value.
 destruct (arithmetic_worker_value_in_context wfΣ _ _ _ left_value Γ local)
   as [[left [[typed_left erased_left] converted_left]]].
 destruct (arithmetic_worker_value_in_context wfΣ _ _ _ right_value Γ local)
   as [[right [[typed_right erased_right] converted_right]]].
 pose proof (conv_typing wfΣ _ _ _ _ converted_left).2 as typed_native.
 destruct (literal_typed_metadata Σ Γ (tNat ind a) (tInd ind [] []) typed_native)
   as [md [[view found] member]].
 destruct ind as [key index]; cbn in member; subst index.
 pose proof (literal_rule_type_typing Γ key md view local found) as sorted.
 pose (problem := {| PCUICSafeConversionView.problem_context := Γ; PCUICSafeConversionView.problem_left := left; PCUICSafeConversionView.problem_right := right;
   PCUICSafeConversionView.problem_type := tInd (mkInd key 0) [] []; PCUICSafeConversionView.problem_sort := Sort.type1;
   PCUICSafeConversionView.problem_kind := CompareValue; PCUICSafeConversionView.problem_left_typed := sq typed_left;
   PCUICSafeConversionView.problem_right_typed := sq typed_right; PCUICSafeConversionView.problem_type_sorted := sq sorted |}).
 destruct (template_split_value_total wfΣ hInj hHeads hNorm hComparison translated
    (origin_own_request problem) eq_refl) as [answer [execution agreement]].
 change (answer = true <-> ∥ convSpec0 typing Σ Γ left right (literal_nat_type key) ∥) in agreement.
 assert (numeric : (∥ convSpec0 typing Σ Γ left right (literal_nat_type key) ∥) <-> a = b).
 { split.
   - intros [converted]. eapply (literal_conversion_injective wfΣ hNorm hInj hHeads).
     eapply conv_Trans; [exact (typing_closed_context typed_left)| |].
     + now apply conv_Sym.
     + eapply conv_Trans; [exact (typing_closed_context typed_left)|exact converted|exact converted_right].
   - intros same; subst b. apply sq.
     eapply conv_Trans; [exact (typing_closed_context typed_left)|exact converted_left|].
     now apply conv_Sym. }
 assert (answer_equal : answer = NatLit.eqb a b).
 { apply Bool.eq_true_iff_eq. rewrite agreement, numeric. symmetry. apply NatLit.eqb_eq. }
 change (graph (TemplateSplit.step declarations (template_universes Σ))
  (split_compare (trans_local Γ) (trans (tInd (mkInd key 0) [] [])) Sort.type1
   (trans_local Γ) (trans (tInd (mkInd key 0) [] [])) Sort.type1 (trans left) (trans right)) (Some answer)) in execution.
 rewrite answer_equal in execution.
 rewrite erased_context, erased_left, erased_right in execution. exact execution.
Qed.

Lemma arithmetic_worker_compare_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_worker_compare_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q result observed. destruct q as [request|context A s context' B r lhs rhs|context context' lhs rhs];
  cbn [arithmetic_worker_compare_proposal] in observed;
  try (apply arithmetic_validation_return_inv in observed; discriminate observed).
 destruct (eqb_template_term lhs rhs) eqn:identical.
 - apply arithmetic_validation_return_inv in observed. injection observed as <-.
   destruct (eqb_template_term_spec lhs rhs) as [same|different]; [subst rhs|discriminate identical].
   apply (orec_returns_graph (TemplateSplit.step declarations (template_universes Σ))
     (split_compare context A s context' B r lhs lhs)).
   change (orec_returns (TemplateSplit.step declarations (template_universes Σ))
     (TemplateSplit.compare_step declarations (template_universes Σ) context A s context' B r lhs lhs)
     (Some true)).
   unfold TemplateSplit.compare_step. rewrite template_partial_shortcut_reflexive. constructor.
 - destruct (arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) &&
       eqb_template_term A B) eqn:eligible;
     [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   apply andb_true_iff in eligible as [eligible same_type].
   apply andb_true_iff in eligible as [eligible right_sort].
   apply andb_true_iff in eligible as [same_context left_sort].
   apply arithmetic_context_same_sound in same_context. subst context'.
   apply negb_true_iff in left_sort; apply negb_true_iff in right_sort.
   destruct (eqb_template_term_spec A B) as [types|different]; [subst B|discriminate same_type].
   destruct A; try (apply arithmetic_validation_return_inv in observed; discriminate observed).
   destruct u as [|level rest]; [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   destruct (arithmetic_worker_reify_with declarations lhs) as [left_expression|] eqn:parsed_left;
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   destruct (arithmetic_worker_reify_with declarations rhs) as [right_expression|] eqn:parsed_right;
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   destruct (arithmetic_worker_is_call left_expression || arithmetic_worker_is_call right_expression);
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   apply arithmetic_validation_bind_inv in observed.
   destruct observed as [[checked|] [context_checked observed]];
    [destruct checked|apply arithmetic_validation_return_inv in observed; discriminate observed].
   apply arithmetic_validation_bind_inv in observed.
   destruct observed as [[[i a]|] [left_checked observed]];
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   apply arithmetic_validation_bind_inv in observed.
   destruct observed as [[[j b]|] [right_checked observed]];
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   cbn in observed. destruct (eqb i ind && eqb j ind) eqn:family;
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   apply andb_true_iff in family as [left_family right_family].
   apply eqb_eq in left_family; apply eqb_eq in right_family. subst i j.
   apply arithmetic_validation_return_inv in observed. injection observed as <-.
   destruct (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances context context_checked) as [[Γ [local erased_context]]].
   pose proof (arithmetic_worker_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances left_expression ind a left_checked) as left_value.
   pose proof (arithmetic_worker_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances right_expression ind b right_checked) as right_value.
   rewrite <- (arithmetic_worker_reify_with_exact declarations lhs left_expression parsed_left),
     <- (arithmetic_worker_reify_with_exact declarations rhs right_expression parsed_right).
   eapply (TemplateConversionTwoContextsRelevance.template_split_compare_relevance
     declarations (template_universes Σ) (backend := template_completed_backend declarations (template_universes Σ)))
       with (s := Sort.type1) (r := Sort.type1).
   + cbn. now rewrite left_sort.
   + cbn. now rewrite right_sort.
   + exact (arithmetic_worker_evaluated_comparison Γ context ind left_expression right_expression a b
       local erased_context left_value right_value).
Qed.

Lemma arithmetic_worker_compare_proposal_total :
 proposal_total (arithmetic_worker_compare_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q. assert (runs : exists result,
   arithmetic_worker_compare_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ result).
 { destruct q as [request|context A s context' B r lhs rhs|context context' lhs rhs];
   cbn [arithmetic_worker_compare_proposal]; try (eexists; apply hasdef_ret).
   destruct (eqb_template_term lhs rhs); [eexists; apply hasdef_ret|].
   destruct (arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) && eqb_template_term A B);
    [|eexists; apply hasdef_ret].
   destruct A; try (eexists; apply hasdef_ret).
   destruct u as [|level rest]; [|eexists; apply hasdef_ret].
   destruct (arithmetic_worker_reify_with declarations lhs) as [left_expression|]; [|eexists; apply hasdef_ret].
   destruct (arithmetic_worker_reify_with declarations rhs) as [right_expression|]; [|eexists; apply hasdef_ret].
   destruct (arithmetic_worker_is_call left_expression || arithmetic_worker_is_call right_expression);
    [|eexists; apply hasdef_ret].
   destruct (arithmetic_context_validate_correct wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances context) as [[[]|] [run_context sound_context]].
   - destruct (arithmetic_worker_evaluate_total wfΣ hInj hHeads hNorm hComparison declarations translated
      valid_sort valid_instance sorts instances left_expression) as [[[i a]|] run_left].
     2: { exists None. eapply direct_bind_some; [exact run_context|]. now apply direct_bind_none. }
     destruct (arithmetic_worker_evaluate_total wfΣ hInj hHeads hNorm hComparison declarations translated
      valid_sort valid_instance sorts instances right_expression) as [[[j b]|] run_right].
     + exists (if eqb i ind && eqb j ind then Some (Some (NatLit.eqb a b)) else None).
       eapply direct_bind_some; [exact run_context|].
       eapply direct_bind_some; [exact run_left|]. eapply direct_bind_some; [exact run_right|].
       cbv beta iota zeta. destruct (eqb i ind && eqb j ind); apply hasdef_ret.
     + exists None. eapply direct_bind_some; [exact run_context|].
       eapply direct_bind_some; [exact run_left|]. now apply direct_bind_none.
   - exists None. now apply direct_bind_none.
 }
 destruct runs as [result [defined result_value]]. exact defined.
Qed.

Lemma arithmetic_numeric_worker_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_numeric_worker_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q result observed;unfold arithmetic_numeric_worker_proposal in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest;injection rest as <-.
   exact (arithmetic_combined_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances q answer first).
 - exact (arithmetic_worker_compare_proposal_sound q result rest).
Qed.
Lemma arithmetic_numeric_worker_proposal_total :
 proposal_total (arithmetic_numeric_worker_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q.
 pose proof (arithmetic_combined_proposal_total wfΣ hInj hHeads hNorm hComparison declarations translated
   valid_sort valid_instance sorts instances q) as first.
 assert (run_first : arithmetic_combined_proposal declarations (template_universes Σ)
   valid_sort valid_instance q ↦ value _ first)
   by (split;[exact first|intros other;apply unique_value]).
 assert (runs : exists result,arithmetic_numeric_worker_proposal declarations (template_universes Σ)
   valid_sort valid_instance q ↦ result).
 { unfold arithmetic_numeric_worker_proposal;destruct (value _ first) as [answer|].
   - exists (Some answer);eapply hasdef_bind;[exact run_first|apply hasdef_ret].
   - pose proof (arithmetic_worker_compare_proposal_total q) as second.
     exists (value _ second);eapply hasdef_bind;[exact run_first|].
     split;[exact second|intros other;apply unique_value]. }
 destruct runs as [result [defined get]];exact defined.
Qed.
Lemma arithmetic_remaining_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_remaining_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q result observed. unfold arithmetic_remaining_proposal in observed.
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest. injection rest as <-.
   exact (arithmetic_boolean_head_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances q answer first).
 - exact (arithmetic_numeric_worker_proposal_sound q result rest).
Qed.
Lemma arithmetic_remaining_proposal_total :
 proposal_total (arithmetic_remaining_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intro q.
 pose proof (arithmetic_boolean_head_proposal_total wfΣ hInj hHeads hNorm hComparison declarations translated
   valid_sort valid_instance sorts instances q) as ready.
 assert (first : arithmetic_boolean_head_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ value _ ready)
   by (split;[exact ready|intros other;apply unique_value]).
 assert (runs : exists result, arithmetic_remaining_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ result).
 { unfold arithmetic_remaining_proposal. destruct (value _ ready) as [answer|].
   - exists (Some answer). eapply hasdef_bind;[exact first|apply hasdef_ret].
   - pose proof (arithmetic_numeric_worker_proposal_total q) as second.
     exists (value _ second). eapply hasdef_bind;[exact first|].
     split;[exact second|intros other;apply unique_value]. }
 destruct runs as [result [defined observed]]. exact defined.
Qed.
Lemma arithmetic_global_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_global_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q result observed. unfold arithmetic_global_proposal in observed.
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest. injection rest as <-.
   exact (arithmetic_character_boolean_head_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances q answer first).
 - exact (arithmetic_remaining_proposal_sound q result rest).
Qed.
Lemma arithmetic_global_proposal_total :
 proposal_total (arithmetic_global_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intro q.
 pose proof (arithmetic_character_boolean_head_proposal_total wfΣ hInj hHeads hNorm hComparison declarations translated
   valid_sort valid_instance sorts instances q) as ready.
 assert (first : arithmetic_character_boolean_head_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ value _ ready)
   by (split;[exact ready|intros other;apply unique_value]).
 assert (runs : exists result, arithmetic_global_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ result).
 { unfold arithmetic_global_proposal. destruct (value _ ready) as [answer|].
   - exists (Some answer). eapply hasdef_bind;[exact first|apply hasdef_ret].
   - pose proof (arithmetic_remaining_proposal_total q) as second.
     exists (value _ second). eapply hasdef_bind;[exact first|].
     split;[exact second|intros other;apply unique_value]. }
 destruct runs as [result [defined observed]]. exact defined.
Qed.

Lemma arithmetic_nonzero_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_nonzero_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q result observed. unfold arithmetic_nonzero_proposal in observed.
 destruct (arithmetic_local_boolean_request q);
 [|exact (arithmetic_global_proposal_sound q result observed)].
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest. injection rest as <-.
   exact (arithmetic_global_proposal_sound q answer first).
 - exact (arithmetic_local_boolean_head_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances q result rest).
Qed.
Lemma arithmetic_nonzero_proposal_total :
 proposal_total (arithmetic_nonzero_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intro q. unfold arithmetic_nonzero_proposal.
 destruct (arithmetic_local_boolean_request q) eqn:eligible;
 [|apply arithmetic_global_proposal_total].
 pose proof (arithmetic_global_proposal_total q) as ready.
 assert (first : arithmetic_global_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ value _ ready)
   by (split;[exact ready|intros other;apply unique_value]).
 assert (runs : exists result, arithmetic_nonzero_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ result).
 { unfold arithmetic_nonzero_proposal. rewrite eligible. destruct (value _ ready) as [answer|].
   - exists (Some answer). eapply hasdef_bind;[exact first|apply hasdef_ret].
   - pose proof (arithmetic_local_boolean_head_proposal_total wfΣ hInj hHeads hNorm hComparison declarations translated
       valid_sort valid_instance sorts instances q) as second.
     exists (value _ second). eapply hasdef_bind;[exact first|]. split;[exact second|intros other;apply unique_value]. }
 destruct runs as [result [defined observed]].
 unfold arithmetic_nonzero_proposal in defined. rewrite eligible in defined. exact defined.
Qed.

Lemma arithmetic_all_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_all_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q result observed. unfold arithmetic_all_proposal in observed.
 destruct arithmetic_zero_head_selected; [|exact (arithmetic_nonzero_proposal_sound q result observed)].
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest. injection rest as <-.
   exact (arithmetic_zero_head_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances q answer first).
 - exact (arithmetic_nonzero_proposal_sound q result rest).
Qed.
Lemma arithmetic_all_proposal_total :
 proposal_total (arithmetic_all_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intro q; unfold arithmetic_all_proposal.
 destruct arithmetic_zero_head_selected; [|apply arithmetic_nonzero_proposal_total].
 pose proof (arithmetic_zero_head_proposal_total wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances q) as ready.
 assert (first : arithmetic_zero_head_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ value _ ready)
  by (split;[exact ready|intros other;apply unique_value]).
 assert (runs : exists result,
  p_bind (arithmetic_zero_head_proposal declarations (template_universes Σ) valid_sort valid_instance q)
   (fun result => match result with Some answer => p_ret (Some answer)
    | None => arithmetic_nonzero_proposal declarations (template_universes Σ) valid_sort valid_instance q end) ↦ result).
 { destruct (value _ ready) as [answer|].
   - exists (Some answer). eapply hasdef_bind;[exact first|apply hasdef_ret].
   - pose proof (arithmetic_nonzero_proposal_total q) as second.
     exists (value _ second). eapply hasdef_bind;[exact first|].
     split;[exact second|intros other;apply unique_value]. }
 destruct runs as [result [defined observed]]. exact defined.
Qed.
Definition arithmetic_worker_frozen_backend : template_split_backend declarations (template_universes Σ) :=
 template_reselect_backend declarations (template_universes Σ)
 (template_shortcut_backend declarations (template_universes Σ)
  (template_completed_backend declarations (template_universes Σ))
  (arithmetic_all_proposal declarations (template_universes Σ) valid_sort valid_instance)
   (arithmetic_all_selected declarations) (arithmetic_all_terms_selected declarations)
   arithmetic_all_proposal_sound arithmetic_all_proposal_total)
 (arithmetic_execution_selected (arithmetic_all_selected declarations)).

Lemma arithmetic_checked_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_checked_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q result observed. unfold arithmetic_checked_proposal in observed.
 destruct arithmetic_certificate_request;[|now eapply arithmetic_all_proposal_sound].
 apply arithmetic_validation_bind_inv in observed as [[answer|] [run rest]].
 - apply arithmetic_validation_return_inv in rest;injection rest as <-.
   now eapply arithmetic_all_proposal_sound.
 - eapply (arithmetic_closed_certificate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances arithmetic_worker_frozen_backend eq_refl).
   exact rest.
Qed.
Lemma arithmetic_checked_proposal_total :
 proposal_total (arithmetic_checked_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intro q;unfold arithmetic_checked_proposal.
 destruct arithmetic_certificate_request;[|now apply arithmetic_all_proposal_total].
 pose proof (arithmetic_all_proposal_total q) as ready.
 assert (first : arithmetic_all_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ value _ ready)
  by (split;[exact ready|intros other;apply unique_value]).
 assert (runs : exists result,
   p_bind (arithmetic_all_proposal declarations (template_universes Σ) valid_sort valid_instance q)
    (fun result => match result with Some _ => p_ret result | None =>
      arithmetic_closed_certificate declarations (template_universes Σ) valid_sort valid_instance
       (arithmetic_worker_frozen_driver declarations (template_universes Σ) valid_sort valid_instance) q end) ↦ result).
 { destruct (value _ ready) as [answer|].
   - exists (Some answer);eapply hasdef_bind;[exact first|apply hasdef_ret].
   - pose proof (arithmetic_closed_certificate_total wfΣ hInj hHeads hNorm hComparison declarations translated
       valid_sort valid_instance sorts instances arithmetic_worker_frozen_backend eq_refl q) as second.
     exists (value _ second);eapply hasdef_bind;[exact first|].
     split;[exact second|intros other;apply unique_value]. }
 destruct runs as [result [defined observed]];exact defined.
Qed.
Lemma arithmetic_oracle_layer_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (oracle_proposal (arithmetic_context_validate declarations (template_universes Σ) valid_sort valid_instance)
    guard declarations (template_universes Σ) valid_sort valid_instance arithmetic_oracle_fuel).
Proof.
 exact (oracle_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances _
     (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated
       valid_sort valid_instance sorts instances) guard guard_valid arithmetic_oracle_fuel).
Qed.
Lemma arithmetic_oracle_layer_total :
 proposal_total
  (oracle_proposal (arithmetic_context_validate declarations (template_universes Σ) valid_sort valid_instance)
    guard declarations (template_universes Σ) valid_sort valid_instance arithmetic_oracle_fuel).
Proof.
 exact (oracle_proposal_total wfΣ hInj hHeads hNorm hComparison declarations translated
   valid_sort valid_instance sorts instances _
   (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances)
   (fun raw => let (result, both) := arithmetic_context_validate_correct wfΣ hInj hHeads hNorm hComparison
     declarations translated valid_sort valid_instance sorts instances raw in
     ex_intro _ result (proj1 both)) guard guard_valid arithmetic_oracle_fuel).
Qed.
Lemma arithmetic_boolean_head_layer_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (oracle_boolean_head_proposal (arithmetic_context_validate declarations (template_universes Σ) valid_sort valid_instance)
    guard declarations (template_universes Σ) valid_sort valid_instance arithmetic_oracle_fuel).
Proof.
 exact (oracle_boolean_head_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances _
     (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated
       valid_sort valid_instance sorts instances) guard guard_valid arithmetic_oracle_fuel).
Qed.
Lemma arithmetic_boolean_head_layer_total :
 proposal_total
  (oracle_boolean_head_proposal (arithmetic_context_validate declarations (template_universes Σ) valid_sort valid_instance)
    guard declarations (template_universes Σ) valid_sort valid_instance arithmetic_oracle_fuel).
Proof.
 exact (oracle_boolean_head_proposal_total wfΣ hInj hHeads hNorm hComparison declarations translated
   valid_sort valid_instance sorts instances _
   (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances)
   (fun raw => let (result, both) := arithmetic_context_validate_correct wfΣ hInj hHeads hNorm hComparison
     declarations translated valid_sort valid_instance sorts instances raw in
     ex_intro _ result (proj1 both)) guard guard_valid arithmetic_oracle_fuel).
Qed.
Lemma arithmetic_zero_head_layer_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (oracle_zero_head_proposal (arithmetic_context_validate declarations (template_universes Σ) valid_sort valid_instance)
    guard declarations (template_universes Σ) valid_sort valid_instance arithmetic_oracle_fuel).
Proof.
 exact (oracle_zero_head_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances _
     (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated
       valid_sort valid_instance sorts instances) guard guard_valid arithmetic_oracle_fuel).
Qed.
Lemma arithmetic_zero_head_layer_total :
 proposal_total
  (oracle_zero_head_proposal (arithmetic_context_validate declarations (template_universes Σ) valid_sort valid_instance)
    guard declarations (template_universes Σ) valid_sort valid_instance arithmetic_oracle_fuel).
Proof.
 exact (oracle_zero_head_proposal_total wfΣ hInj hHeads hNorm hComparison declarations translated
   valid_sort valid_instance sorts instances _
   (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances)
   (fun raw => let (result, both) := arithmetic_context_validate_correct wfΣ hInj hHeads hNorm hComparison
     declarations translated valid_sort valid_instance sorts instances raw in
     ex_intro _ result (proj1 both)) guard guard_valid arithmetic_oracle_fuel).
Qed.
Lemma arithmetic_oracle_comparison_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_oracle_comparison_proposal declarations (template_universes Σ) valid_sort valid_instance guard).
Proof.
 intros q result observed. unfold arithmetic_oracle_comparison_proposal in observed.
 destruct arithmetic_oracle_request;[|now eapply arithmetic_checked_proposal_sound].
 destruct arithmetic_oracle_fallback;[|now eapply arithmetic_oracle_layer_sound].
 apply arithmetic_validation_bind_inv in observed as [[answer|] [run rest]].
 - apply arithmetic_validation_return_inv in rest;injection rest as <-.
   now eapply arithmetic_checked_proposal_sound.
 - now eapply arithmetic_oracle_layer_sound.
Qed.
Lemma arithmetic_oracle_comparison_proposal_total :
 proposal_total (arithmetic_oracle_comparison_proposal declarations (template_universes Σ) valid_sort valid_instance guard).
Proof.
 intro q;unfold arithmetic_oracle_comparison_proposal.
 destruct arithmetic_oracle_request;[|now apply arithmetic_checked_proposal_total].
 pose proof (arithmetic_oracle_layer_total q) as second.
 destruct arithmetic_oracle_fallback;[|exact second].
 pose proof (arithmetic_checked_proposal_total q) as first.
 match goal with |- context [p_bind ?p ?k] =>
  assert (runs : exists result, p_bind p k ↦ result) end.
 { match goal with |- exists result, p_bind ?p ?k ↦ result =>
    assert (run_first : p ↦ value _ first) by (split;[exact first|intros other;apply unique_value]) end.
   destruct (value _ first) as [answer|] eqn:first_value.
   - exists (Some answer). eapply hasdef_bind;[exact run_first|]. apply hasdef_ret.
   - exists (value _ second). eapply hasdef_bind;[exact run_first|].
     split;[exact second|intros other;apply unique_value]. }
 destruct runs as [result [defined observed]];exact defined.
Qed.
Lemma arithmetic_nonzero_oracle_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_nonzero_oracle_proposal declarations (template_universes Σ) valid_sort valid_instance guard).
Proof.
 intros q result observed. unfold arithmetic_nonzero_oracle_proposal in observed.
 destruct oracle_boolean_head_selected; [|now eapply arithmetic_oracle_comparison_proposal_sound].
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest; injection rest as <-.
   now eapply arithmetic_boolean_head_layer_sound.
 - now eapply arithmetic_oracle_comparison_proposal_sound.
Qed.
Lemma arithmetic_nonzero_oracle_proposal_total :
 proposal_total (arithmetic_nonzero_oracle_proposal declarations (template_universes Σ) valid_sort valid_instance guard).
Proof.
 intro q. unfold arithmetic_nonzero_oracle_proposal.
 destruct oracle_boolean_head_selected; [|now apply arithmetic_oracle_comparison_proposal_total].
 pose proof (arithmetic_boolean_head_layer_total q) as first.
 pose proof (arithmetic_oracle_comparison_proposal_total q) as second.
 assert (run_first : _ ↦ value _ first) by (split; [exact first|intros other; apply unique_value]).
 match goal with |- context [p_bind ?p ?k] =>
  assert (runs : exists result, p_bind p k ↦ result) end.
 { destruct (value _ first) as [answer|] eqn:first_value.
   - exists (Some answer). eapply hasdef_bind; [exact run_first|]. apply hasdef_ret.
   - exists (value _ second). eapply hasdef_bind; [exact run_first|].
     split; [exact second|intros other; apply unique_value]. }
 destruct runs as [result [ready returned]]. exact ready.
Qed.
Lemma arithmetic_without_origin_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_without_origin_proposal declarations (template_universes Σ) valid_sort valid_instance guard).
Proof.
 intros q result observed. unfold arithmetic_without_origin_proposal in observed.
 destruct oracle_zero_head_selected; [|now eapply arithmetic_nonzero_oracle_proposal_sound].
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest; injection rest as <-.
   now eapply arithmetic_zero_head_layer_sound.
 - now eapply arithmetic_nonzero_oracle_proposal_sound.
Qed.
Lemma arithmetic_origin_layer_sound : proposal_sound (TemplateSplit.step declarations (template_universes Σ))
 (origin_proposal (arithmetic_context_validate declarations (template_universes Σ) valid_sort valid_instance)
 guard declarations (template_universes Σ) valid_sort valid_instance).
Proof. exact (origin_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances _ (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances) (fun raw => let (result,both) := arithmetic_context_validate_correct wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances raw in ex_intro _ result (proj1 both)) guard guard_valid). Qed.
Lemma arithmetic_oracle_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_oracle_proposal declarations (template_universes Σ) valid_sort valid_instance guard).
Proof.
 intros q result observed. unfold arithmetic_oracle_proposal in observed.
 destruct origin_request_selected; [|now eapply arithmetic_without_origin_proposal_sound].
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest; injection rest as <-.
   now eapply arithmetic_origin_layer_sound.
 - now eapply arithmetic_without_origin_proposal_sound.
Qed.
Lemma arithmetic_without_origin_proposal_total :
 proposal_total (arithmetic_without_origin_proposal declarations (template_universes Σ) valid_sort valid_instance guard).
Proof.
 intro q. unfold arithmetic_without_origin_proposal.
 destruct oracle_zero_head_selected; [|now apply arithmetic_nonzero_oracle_proposal_total].
 pose proof (arithmetic_zero_head_layer_total q) as first.
 pose proof (arithmetic_nonzero_oracle_proposal_total q) as second.
 assert (run_first : _ ↦ value _ first) by (split; [exact first|intros other; apply unique_value]).
 match goal with |- context [p_bind ?p ?k] =>
  assert (runs : exists result, p_bind p k ↦ result) end.
 { destruct (value _ first) as [answer|] eqn:first_value.
   - exists (Some answer). eapply hasdef_bind; [exact run_first|]. apply hasdef_ret.
   - exists (value _ second). eapply hasdef_bind; [exact run_first|].
     split; [exact second|intros other; apply unique_value]. }
 destruct runs as [result [ready returned]]. exact ready.
Qed.
Lemma arithmetic_origin_layer_total : proposal_total
 (origin_proposal (arithmetic_context_validate declarations (template_universes Σ) valid_sort valid_instance)
 guard declarations (template_universes Σ) valid_sort valid_instance).
Proof. intro q. destruct (origin_proposal_total wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances _ (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances) (fun raw => let (result,both) := arithmetic_context_validate_correct wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances raw in ex_intro _ result (proj1 both)) guard guard_valid q) as [result [ready returned]]. exact ready. Qed.
Lemma arithmetic_oracle_proposal_total :
 proposal_total (arithmetic_oracle_proposal declarations (template_universes Σ) valid_sort valid_instance guard).
Proof.
 intro q. unfold arithmetic_oracle_proposal.
 destruct origin_request_selected; [|now apply arithmetic_without_origin_proposal_total].
 pose proof (arithmetic_origin_layer_total q) as first.
 pose proof (arithmetic_without_origin_proposal_total q) as second.
 assert (run_first : _ ↦ value _ first) by (split; [exact first|intros other; apply unique_value]).
 match goal with |- context [p_bind ?p ?k] =>
  assert (runs : exists result, p_bind p k ↦ result) end.
 { destruct (value _ first) as [answer|] eqn:first_value.
   - exists (Some answer). eapply hasdef_bind; [exact run_first|]. apply hasdef_ret.
   - exists (value _ second). eapply hasdef_bind; [exact run_first|].
     split; [exact second|intros other; apply unique_value]. }
 destruct runs as [result [ready returned]]. exact ready.
Qed.
Definition arithmetic_worker_certified_backend :
 template_split_backend declarations (template_universes Σ) :=
 template_reprobe_backend declarations (template_universes Σ)
 (template_reselect_backend declarations (template_universes Σ)
 (@template_shortcut_backend declarations (template_universes Σ)
  (template_completed_backend declarations (template_universes Σ))
  (arithmetic_oracle_proposal declarations (template_universes Σ) valid_sort valid_instance guard)
  (arithmetic_oracle_selected declarations) (arithmetic_oracle_terms_selected declarations)
  arithmetic_oracle_proposal_sound arithmetic_oracle_proposal_total)
 (arithmetic_data_execution_selected declarations (arithmetic_oracle_selected declarations)))
 (arithmetic_literal_frontend declarations (template_universes Σ) valid_sort valid_instance guard
   (arithmetic_inference_probe declarations (template_universes Σ) valid_sort valid_instance guard)).
End Stage6.
End ProofStage6.
Import ProofStage6.

Module ProofStage7.
Section Stage7.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u)
 guard (guard_valid : direct_recursive_guard_spec (Σ := Σ) guard).

Context {context_validation : arithmetic_context_validation}.
Context {validation_correct : arithmetic_context_validation_correct
 wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances}.
Local Abbreviation arithmetic_context_validate := arithmetic_stage_validate.
Local Instance certified_backend : template_split_backend declarations (template_universes Σ) :=
 arithmetic_worker_certified_backend wfΣ hInj hHeads hNorm hComparison
   declarations translated valid_sort valid_instance sorts instances guard guard_valid.
Local Instance certified_source_reader : template_split_source_reader Σ declarations
 (template_universes Σ) certified_backend.
Proof.
 constructor. intros Γ ind inst md id declared.
 exact (@template_view_inductive_reader cf Σ declarations (template_universes Σ)
   (template_completed_backend declarations (template_universes Σ))
   (template_completed_source_reader wfΣ declarations translated (template_universes Σ))
   Γ ind inst md id declared).
Defined.
Let environment := template_completed_environment_view wfΣ declarations translated.
Let head_rule := TemplateConversionPartialProofs.TemplateConversionPartialHeadProgress.template_partial_head_body
 wfΣ hInj hHeads hNorm hComparison translated
 (model := template_split_local_model declarations (template_universes Σ) (backend := certified_backend))
 (TemplateConversionFoundations.TemplateConversionEnvironment.template_universes_quot_complete Σ declarations translated).
Let leaves := template_split_completed_leaves wfΣ translated.

Lemma arithmetic_backend_values Γ t u A s
 (left : ∥ Σ ⨾ Γ ⊢ t : A ∥) (right : ∥ Σ ⨾ Γ ⊢ u : A ∥)
 (sorted : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) :
 exists answer, @template_backend_run declarations (template_universes Σ) certified_backend
  (split_compare (trans_local Γ) (trans A) s (trans_local Γ) (trans A) s (trans t) (trans u)) ↦ Some answer /\
 (answer = true <-> ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥).
Proof.
 pose (problem := {| problem_context := Γ; problem_left := t; problem_right := u;
    problem_type := A; problem_sort := s; problem_kind := CompareValue;
    problem_left_typed := left; problem_right_typed := right; problem_type_sorted := sorted |}).
 destruct (template_split_value_total wfΣ hInj hHeads hNorm hComparison translated
   (origin_own_request problem) eq_refl) as [answer [computed agreement]].
 exists answer. split; [|exact agreement].
 exact (@template_split_graph_execute _ _ certified_backend _ _ computed).
Qed.

(** Disable only ordinary conversion probing while retaining the same refined
    local executor. The retained reference worker does not inspect that probe. *)
Let arithmetic_reference_backend := arithmetic_without_conversion_probe declarations
 (template_universes Σ) certified_backend.
Local Instance arithmetic_reference_reader : template_split_source_reader Σ declarations
 (template_universes Σ) arithmetic_reference_backend.
Proof.
 constructor. intros Γ ind inst md id declared.
 exact (@template_view_inductive_reader cf Σ declarations (template_universes Σ)
   (template_completed_backend declarations (template_universes Σ))
   (template_completed_source_reader wfΣ declarations translated (template_universes Σ))
   Γ ind inst md id declared).
Defined.
Definition arithmetic_reference_source : untyped_source_contract Σ declarations arithmetic_reference_backend.
Proof.
 constructor.
 - exact environment.
 - exact arithmetic_reference_reader.
 - exact (template_constants_of_translation wfΣ translated).
 - exact (template_split_head_task_total wfΣ hInj hHeads hNorm hComparison translated).
 - exact (template_split_type_head_total wfΣ hInj hHeads hNorm hComparison translated).
 - exact (template_split_value_head_total wfΣ hInj hHeads hNorm hComparison translated).
 - exact (template_split_reader_total wfΣ hInj hHeads hNorm hComparison translated).
 - intros Γ A s typed.
   exact (template_split_sort_total wfΣ hInj hHeads hNorm hComparison translated typed).
 - intros Γ t u A s left right sorted.
   exact (infer_template_conversion_backend_total wfΣ hInj hHeads hNorm hComparison
     environment head_rule leaves arithmetic_backend_values (sq left) (sq right) (sq sorted)).
 - intros Γ X Y a b left right.
   exact (infer_template_conversion_backend_types wfΣ hInj hHeads hNorm hComparison
     environment head_rule leaves arithmetic_backend_values left right).
 - intros Γ t u answer impossible.
   apply arithmetic_validation_return_inv in impossible. discriminate.
 - intros. exists None. apply hasdef_ret.
 - intros. exists None. apply hasdef_ret.
Defined.
Let retained := @untyped_reference_conversion declarations (template_universes Σ)
 certified_backend.

Lemma arithmetic_reference_reflexive Γ t : retained Γ t t ↦ Some true.
Proof.
 unfold retained, untyped_reference_conversion, untyped_run.
 apply (proj1 (@computational_pfix_graph_iff untyped_request untyped_response
   (Untyped.step declarations (template_universes Σ)) (untyped_conv Γ t t) (Some true))).
 apply (@orec_returns_graph untyped_request untyped_response _ (untyped_conv Γ t t)).
 change (orec_returns (Untyped.step declarations (template_universes Σ))
  (Untyped.conv_step declarations (template_universes Σ) Γ t t) (Some true)).
 unfold Untyped.conv_step. rewrite template_partial_shortcut_reflexive. constructor.
Qed.

Lemma arithmetic_reference_of_split Γ t u A s answer :
 Σ ⨾ Γ ⊢ t : A -> Σ ⨾ Γ ⊢ u : A -> Σ ⨾ Γ ⊢ A : tSort s ->
 graph (TemplateSplit.step declarations (template_universes Σ))
  (split_compare (trans_local Γ) (trans A) s (trans_local Γ) (trans A) s (trans t) (trans u))
  (Some answer) -> retained (trans_local Γ) (trans t) (trans u) ↦ Some answer.
Proof.
 intros left right sorted observed.
 destruct (untyped_reference_complete
   (backend := arithmetic_reference_backend)
   wfΣ hInj hHeads hNorm hComparison arithmetic_reference_source
   Γ t u A s left right sorted) as [actual [computed correct]].
 pose (problem := {| problem_context := Γ; problem_left := t; problem_right := u;
   problem_type := A; problem_sort := s; problem_kind := CompareValue;
   problem_left_typed := sq left; problem_right_typed := sq right;
   problem_type_sorted := sq sorted |}).
 destruct (template_split_value_total wfΣ hInj hHeads hNorm hComparison translated
   (origin_own_request problem) eq_refl) as [expected [executed agrees]].
 assert (same : Some expected = Some answer).
 { exact (@graph_functional template_split_request template_split_response
     (TemplateSplit.step declarations (template_universes Σ))
     (split_compare (trans_local Γ) (trans A) s (trans_local Γ) (trans A) s
       (trans t) (trans u)) _ _ executed observed). }
 injection same as <-.
 assert (actual = expected) by (apply Bool.eq_true_iff_eq; now rewrite correct, agrees).
 subst actual. exact computed.
Qed.

Lemma arithmetic_worker_reference Γ context ind lhs rhs a b :
 wf_local Σ Γ -> trans_local Γ = context ->
 arithmetic_worker_value_correct (Σ := Σ) lhs ind a ->
 arithmetic_worker_value_correct (Σ := Σ) rhs ind b ->
 retained context (arithmetic_worker_expression_raw lhs) (arithmetic_worker_expression_raw rhs)
  ↦ Some (NatLit.eqb a b).
Proof.
 intros local erased_context left_value right_value.
 destruct (arithmetic_worker_value_in_context wfΣ _ _ _ left_value Γ local)
   as [[left [[typed_left erased_left] converted_left]]].
 destruct (arithmetic_worker_value_in_context wfΣ _ _ _ right_value Γ local)
   as [[right [[typed_right erased_right] converted_right]]].
 pose proof (conv_typing wfΣ _ _ _ _ converted_left).2 as typed_native.
 destruct (literal_typed_metadata Σ Γ (tNat ind a) (tInd ind [] []) typed_native)
   as [md [[view found] member]].
 destruct ind as [key index]; cbn in member; subst index.
 pose proof (literal_rule_type_typing Γ key md view local found) as sorted.
 rewrite <- erased_context, <- erased_left, <- erased_right.
 eapply arithmetic_reference_of_split; [exact typed_left|exact typed_right|exact sorted|].
 rewrite erased_context, erased_left, erased_right.
 eapply arithmetic_worker_evaluated_comparison; eassumption.
Qed.

Lemma arithmetic_numeric_reference Γ context ind lhs rhs a b :
 wf_local Σ Γ -> trans_local Γ = context ->
 arithmetic_value_correct (Σ := Σ) lhs ind a ->
 arithmetic_value_correct (Σ := Σ) rhs ind b ->
 retained context (arithmetic_expression_raw lhs) (arithmetic_expression_raw rhs)
  ↦ Some (NatLit.eqb a b).
Proof.
 intros local erased_context left_value right_value.
 destruct (arithmetic_value_in_context wfΣ _ _ _ _ left_value local)
   as [[left [[typed_left erased_left] converted_left]]].
 destruct (arithmetic_value_in_context wfΣ _ _ _ _ right_value local)
   as [[right [[typed_right erased_right] converted_right]]].
 pose proof (conv_typing wfΣ _ _ _ _ converted_left).2 as typed_native.
 destruct (literal_typed_metadata Σ Γ (tNat ind a) (tInd ind [] []) typed_native)
   as [md [[view found] member]].
 destruct ind as [key index]; cbn in member; subst index.
 pose proof (literal_rule_type_typing Γ key md view local found) as sorted.
 rewrite <- erased_context, <- erased_left, <- erased_right.
 eapply arithmetic_reference_of_split; [exact typed_left|exact typed_right|exact sorted|].
 rewrite erased_context, erased_left, erased_right.
 eapply arithmetic_evaluated_comparison; eassumption.
Qed.

Lemma arithmetic_boolean_reference {boolean bmd}
 (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)) Γ context lhs rhs a b :
 wf_local Σ Γ -> trans_local Γ = context ->
 arithmetic_boolean_value_correct (Σ := Σ) (boolean := boolean) lhs a ->
 arithmetic_boolean_value_correct (Σ := Σ) (boolean := boolean) rhs b ->
 retained context (arithmetic_boolean_expression_raw lhs) (arithmetic_boolean_expression_raw rhs)
  ↦ Some (Bool.eqb a b).
Proof.
 intros local erased_context left_value right_value.
 destruct (@arithmetic_boolean_value_in_context cf gc pc gcc Σ wfΣ boolean lhs a left_value Γ local)
   as [[left [[typed_left erased_left] converted_left]]].
 destruct (@arithmetic_boolean_value_in_context cf gc pc gcc Σ wfΣ boolean rhs b right_value Γ local)
   as [[right [[typed_right erased_right] converted_right]]].
 pose proof (arithmetic_boolean_type_typing bview bfound Γ local) as sorted.
 rewrite <- erased_context, <- erased_left, <- erased_right.
 eapply arithmetic_reference_of_split; [exact typed_left|exact typed_right|exact sorted|].
 rewrite erased_context, erased_left, erased_right.
 eapply arithmetic_boolean_evaluated_comparison; eassumption.
Qed.

Definition arithmetic_reference_response q (result : template_split_response q) :=
 match q as q' return template_split_response q' -> Prop with
 | split_compare Γ _ _ _ _ _ t u => fun result => retained Γ t u ↦ result
 | split_local q => fun result => graph (TemplateSplit.step declarations (template_universes Σ)) (split_local q) result
 | _ => fun _ => False
 end result.

Lemma arithmetic_numeric_proposal_reference q result :
 arithmetic_compare_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ Some result ->
 arithmetic_reference_response q result.
Proof.
 intros observed. destruct q as [request|context A s context' B r lhs rhs|context context' lhs rhs];
  cbn [arithmetic_compare_proposal] in observed;
  try (apply arithmetic_validation_return_inv in observed; discriminate observed).
 destruct (eqb_template_term lhs rhs) eqn:identical.
 - apply arithmetic_validation_return_inv in observed. injection observed as <-.
   destruct (eqb_template_term_spec lhs rhs) as [same|different]; [subst rhs|discriminate identical].
   apply arithmetic_reference_reflexive.
 - destruct (arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) &&
       eqb_template_term A B) eqn:eligible;
     [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   apply andb_true_iff in eligible as [eligible same_type].
   apply andb_true_iff in eligible as [eligible right_sort].
   apply andb_true_iff in eligible as [same_context left_sort].
   apply arithmetic_context_same_sound in same_context. subst context'.
   apply negb_true_iff in left_sort; apply negb_true_iff in right_sort.
   destruct (eqb_template_term_spec A B) as [types|different]; [subst B|discriminate same_type].
   destruct A; try (apply arithmetic_validation_return_inv in observed; discriminate observed).
   destruct u as [|level rest]; [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   destruct (arithmetic_reify lhs) as [left_expression|] eqn:parsed_left;
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   destruct (arithmetic_reify rhs) as [right_expression|] eqn:parsed_right;
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   destruct (arithmetic_is_call left_expression || arithmetic_is_call right_expression);
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   apply arithmetic_validation_bind_inv in observed.
   destruct observed as [[checked|] [context_checked observed]];
    [destruct checked|apply arithmetic_validation_return_inv in observed; discriminate observed].
   apply arithmetic_validation_bind_inv in observed.
   destruct observed as [[[i a]|] [left_checked observed]];
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   apply arithmetic_validation_bind_inv in observed.
   destruct observed as [[[j b]|] [right_checked observed]];
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   cbn in observed. destruct (eqb i ind && eqb j ind) eqn:family;
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   apply andb_true_iff in family as [left_family right_family].
   apply eqb_eq in left_family; apply eqb_eq in right_family. subst i j.
   apply arithmetic_validation_return_inv in observed. injection observed as <-.
   destruct (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances context context_checked)
     as [[Γ [local erased_context]]].
   pose proof (arithmetic_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances left_expression ind a left_checked) as left_value.
   pose proof (arithmetic_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances right_expression ind b right_checked) as right_value.
   rewrite <- (arithmetic_reify_exact lhs left_expression parsed_left),
     <- (arithmetic_reify_exact rhs right_expression parsed_right).
   eapply arithmetic_numeric_reference; eassumption.
Qed.

Lemma arithmetic_boolean_proposal_reference q result :
 arithmetic_boolean_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ Some result ->
 arithmetic_reference_response q result.
Proof.
 intros observed;destruct q as [request|context A s context' B r lhs rhs|context context' lhs rhs];
  cbn [arithmetic_boolean_proposal] in observed;
  try (apply arithmetic_validation_return_inv in observed;discriminate observed).
 destruct (arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) &&
   eqb_template_term A B) eqn:eligible;[|apply arithmetic_validation_return_inv in observed;discriminate].
 apply andb_true_iff in eligible as [eligible same_type];apply andb_true_iff in eligible as [eligible right_sort];
 apply andb_true_iff in eligible as [same_context left_sort].
 apply arithmetic_context_same_sound in same_context;subst context'.
 apply negb_true_iff in left_sort;apply negb_true_iff in right_sort.
 destruct (eqb_template_term_spec A B) as [same|different];[subst B|discriminate same_type].
 destruct A;try (apply arithmetic_validation_return_inv in observed;discriminate).
 destruct ind as [boolean [|member]];[|apply arithmetic_validation_return_inv in observed;discriminate].
 destruct u as [|level rest];[|apply arithmetic_validation_return_inv in observed;discriminate].
 destruct (template_boolean_literal_type declarations (mkInd boolean 0)) as [ty|] eqn:checked;
  [|apply arithmetic_validation_return_inv in observed;discriminate].
 destruct (arithmetic_boolean_reify lhs) as [left_expression|] eqn:parsed_left;
  [|apply arithmetic_validation_return_inv in observed;discriminate].
 destruct (arithmetic_boolean_reify rhs) as [right_expression|] eqn:parsed_right;
  [|apply arithmetic_validation_return_inv in observed;discriminate].
 destruct (arithmetic_boolean_is_call left_expression || arithmetic_boolean_is_call right_expression);
  [|apply arithmetic_validation_return_inv in observed;discriminate].
 unfold direct_bind in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[unit|] [context_checked middle]];
  [destruct unit|apply arithmetic_validation_return_inv in middle;discriminate].
 destruct (arithmetic_validation_bind_inv _ _ _ middle) as [[a|] [left_checked remaining]];
  [|apply arithmetic_validation_return_inv in remaining;discriminate].
 destruct (arithmetic_validation_bind_inv _ _ _ remaining) as [[b|] [right_checked returned]];
  [|apply arithmetic_validation_return_inv in returned;discriminate].
 apply arithmetic_validation_return_inv in returned;injection returned as <-.
 destruct (template_boolean_literal_type_metadata _ _ _ translated checked) as [[bmd [bfound bview]]].
 destruct (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances context context_checked) as [[Γ [local erased_context]]].
 pose proof (arithmetic_boolean_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances bview bfound left_expression a left_checked) as left_value.
 pose proof (arithmetic_boolean_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
  valid_sort valid_instance sorts instances bview bfound right_expression b right_checked) as right_value.
 rewrite <- (arithmetic_boolean_reify_exact lhs left_expression parsed_left),
   <- (arithmetic_boolean_reify_exact rhs right_expression parsed_right).
 eapply arithmetic_boolean_reference; eassumption.
Qed.

Lemma arithmetic_worker_proposal_reference q result :
 arithmetic_worker_compare_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ Some result ->
 arithmetic_reference_response q result.
Proof.
 intros observed. destruct q as [request|context A s context' B r lhs rhs|context context' lhs rhs];
  cbn [arithmetic_worker_compare_proposal] in observed;
  try (apply arithmetic_validation_return_inv in observed; discriminate observed).
 destruct (eqb_template_term lhs rhs) eqn:identical.
 - apply arithmetic_validation_return_inv in observed. injection observed as <-.
   destruct (eqb_template_term_spec lhs rhs) as [same|different]; [subst rhs|discriminate identical].
   apply arithmetic_reference_reflexive.
 - destruct (arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) &&
       eqb_template_term A B) eqn:eligible;
     [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   apply andb_true_iff in eligible as [eligible same_type].
   apply andb_true_iff in eligible as [eligible right_sort].
   apply andb_true_iff in eligible as [same_context left_sort].
   apply arithmetic_context_same_sound in same_context. subst context'.
   apply negb_true_iff in left_sort; apply negb_true_iff in right_sort.
   destruct (eqb_template_term_spec A B) as [types|different]; [subst B|discriminate same_type].
   destruct A; try (apply arithmetic_validation_return_inv in observed; discriminate observed).
   destruct u as [|level rest]; [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   destruct (arithmetic_worker_reify_with declarations lhs) as [left_expression|] eqn:parsed_left;
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   destruct (arithmetic_worker_reify_with declarations rhs) as [right_expression|] eqn:parsed_right;
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   destruct (arithmetic_worker_is_call left_expression || arithmetic_worker_is_call right_expression);
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   apply arithmetic_validation_bind_inv in observed.
   destruct observed as [[checked|] [context_checked observed]];
    [destruct checked|apply arithmetic_validation_return_inv in observed; discriminate observed].
   apply arithmetic_validation_bind_inv in observed.
   destruct observed as [[[i a]|] [left_checked observed]];
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   apply arithmetic_validation_bind_inv in observed.
   destruct observed as [[[j b]|] [right_checked observed]];
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   cbn in observed. destruct (eqb i ind && eqb j ind) eqn:family;
    [|apply arithmetic_validation_return_inv in observed; discriminate observed].
   apply andb_true_iff in family as [left_family right_family].
   apply eqb_eq in left_family; apply eqb_eq in right_family. subst i j.
   apply arithmetic_validation_return_inv in observed. injection observed as <-.
   destruct (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances context context_checked) as [[Γ [local erased_context]]].
   pose proof (arithmetic_worker_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances left_expression ind a left_checked) as left_value.
   pose proof (arithmetic_worker_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances right_expression ind b right_checked) as right_value.
   rewrite <- (arithmetic_worker_reify_with_exact declarations lhs left_expression parsed_left),
     <- (arithmetic_worker_reify_with_exact declarations rhs right_expression parsed_right).
   eapply arithmetic_worker_reference; eassumption.
Qed.

Lemma arithmetic_combined_proposal_reference q result :
 arithmetic_combined_proposal declarations (template_universes Σ) valid_sort valid_instance q
  ↦ Some result -> arithmetic_reference_response q result.
Proof.
 unfold arithmetic_combined_proposal. intros observed.
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest. injection rest as <-.
   now apply arithmetic_numeric_proposal_reference.
 - now apply arithmetic_boolean_proposal_reference.
Qed.
Lemma arithmetic_numeric_worker_proposal_reference q result :
 arithmetic_numeric_worker_proposal declarations (template_universes Σ) valid_sort valid_instance q
  ↦ Some result -> arithmetic_reference_response q result.
Proof.
 unfold arithmetic_numeric_worker_proposal. intros observed.
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest. injection rest as <-.
   now apply arithmetic_combined_proposal_reference.
 - now apply arithmetic_worker_proposal_reference.
Qed.

Lemma arithmetic_remaining_proposal_reference q result :
 arithmetic_remaining_proposal declarations (template_universes Σ) valid_sort valid_instance q
  ↦ Some result -> arithmetic_reference_response q result.
Proof.
 unfold arithmetic_remaining_proposal. intros observed.
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest. injection rest as <-.
   pose proof (arithmetic_boolean_head_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated
      valid_sort valid_instance sorts instances q answer first) as run.
   destruct q as [request| | ]; [exact run| | ];
   cbn [arithmetic_boolean_head_proposal] in first;
   apply arithmetic_validation_return_inv in first; discriminate.
 - now apply arithmetic_numeric_worker_proposal_reference.
Qed.
Lemma arithmetic_global_proposal_reference q result :
 arithmetic_global_proposal declarations (template_universes Σ) valid_sort valid_instance q
  ↦ Some result -> arithmetic_reference_response q result.
Proof.
 unfold arithmetic_global_proposal. intros observed.
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest. injection rest as <-.
   pose proof (arithmetic_character_boolean_head_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated
      valid_sort valid_instance sorts instances q answer first) as run.
   destruct q as [request| | ]; [exact run| | ];
   cbn [arithmetic_character_boolean_head_proposal] in first;
   apply arithmetic_validation_return_inv in first; discriminate.
 - now apply arithmetic_remaining_proposal_reference.
Qed.
Lemma arithmetic_nonzero_proposal_reference q result :
 arithmetic_nonzero_proposal declarations (template_universes Σ) valid_sort valid_instance q
  ↦ Some result -> arithmetic_reference_response q result.
Proof.
 unfold arithmetic_nonzero_proposal. intros observed.
 destruct (arithmetic_local_boolean_request q);
 [|now apply arithmetic_global_proposal_reference].
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest. injection rest as <-.
   now apply arithmetic_global_proposal_reference.
 - pose proof (arithmetic_local_boolean_head_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated
      valid_sort valid_instance sorts instances q result rest) as run.
   destruct q as [request| | ]; [exact run| | ];
   cbn [arithmetic_local_boolean_head_proposal] in rest;
   apply arithmetic_validation_return_inv in rest; discriminate.
Qed.
Lemma arithmetic_all_proposal_reference q result :
 arithmetic_all_proposal declarations (template_universes Σ) valid_sort valid_instance q
  ↦ Some result -> arithmetic_reference_response q result.
Proof.
 unfold arithmetic_all_proposal. intros observed.
 destruct arithmetic_zero_head_selected; [|now apply arithmetic_nonzero_proposal_reference].
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest. injection rest as <-.
   pose proof (arithmetic_zero_head_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated
      valid_sort valid_instance sorts instances q answer first) as run.
   destruct q as [request| | ]; [exact run| | ];
   cbn [arithmetic_zero_head_proposal] in first;
   apply arithmetic_validation_return_inv in first; discriminate.
 - now apply arithmetic_nonzero_proposal_reference.
Qed.
Lemma arithmetic_checked_proposal_reference q result :
 arithmetic_checked_proposal declarations (template_universes Σ) valid_sort valid_instance q
   ↦ Some result -> arithmetic_reference_response q result.
Proof.
 unfold arithmetic_checked_proposal;intro observed.
 destruct arithmetic_certificate_request;[|now apply arithmetic_all_proposal_reference].
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest;injection rest as <-.
   now apply arithmetic_all_proposal_reference.
 - pose proof (arithmetic_closed_certificate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
    valid_sort valid_instance sorts instances
    (arithmetic_worker_frozen_backend wfΣ hInj hHeads hNorm hComparison declarations translated
      valid_sort valid_instance sorts instances) eq_refl q result rest) as run.
   destruct q as [request| | ];[exact run| | ];
   cbn [arithmetic_closed_certificate] in rest;
   apply arithmetic_validation_return_inv in rest;discriminate.
Qed.

Lemma arithmetic_oracle_layer_reference q result :
 oracle_proposal (arithmetic_context_validate declarations (template_universes Σ) valid_sort valid_instance)
   guard declarations (template_universes Σ) valid_sort valid_instance arithmetic_oracle_fuel q
   ↦ Some result -> arithmetic_reference_response q result.
Proof.
 intro first.
 destruct q as [request|context A s context' B r lhs rhs|context context' lhs rhs];
  try (cbn [oracle_proposal] in first; apply arithmetic_validation_return_inv in first; discriminate first).
 destruct (oracle_proposal_inv wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances _
     (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated
       valid_sort valid_instance sorts instances) guard guard_valid _ _ _ _ _ _ _ _ _ _ first)
   as [[Γ [T [left [right [verdict [[[local [typed_left [typed_right sorted]]]]
      [execution [-> [-> [-> [-> ->]]]]]]]]]]] [-> [-> [left_sort right_sort]]]].
 cbn [arithmetic_reference_response].
 eapply arithmetic_reference_of_split; [exact typed_left|exact typed_right|exact sorted|].
 exact execution.
Qed.
Lemma arithmetic_origin_layer_reference q result :
 origin_proposal (arithmetic_context_validate declarations (template_universes Σ) valid_sort valid_instance)
   guard declarations (template_universes Σ) valid_sort valid_instance q
   ↦ Some result -> arithmetic_reference_response q result.
Proof.
 intro first.
 destruct q as [request|context A s context' B r lhs rhs|context context' lhs rhs];
  try (cbn [origin_proposal] in first; apply arithmetic_validation_return_inv in first; discriminate first).
 destruct (origin_proposal_inv wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances _ (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances) (fun raw => let (result,both) := arithmetic_context_validate_correct wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances raw in ex_intro _ result (proj1 both)) guard guard_valid _ _ _ _ _ _ _ _ _ first)
   as [[Γ [T [left [right [verdict [[[local [typed_left [typed_right sorted]]]]
      [execution [-> [-> [-> [-> ->]]]]]]]]]]] [-> [-> [left_sort right_sort]]]].
 cbn [arithmetic_reference_response].
 eapply arithmetic_reference_of_split; [exact typed_left|exact typed_right|exact sorted|].
 exact execution.
Qed.
Lemma arithmetic_oracle_comparison_proposal_reference q result :
 arithmetic_oracle_comparison_proposal declarations (template_universes Σ) valid_sort valid_instance guard q
   ↦ Some result -> arithmetic_reference_response q result.
Proof.
 unfold arithmetic_oracle_comparison_proposal;intro observed.
 destruct arithmetic_oracle_request;[|now apply arithmetic_checked_proposal_reference].
 destruct arithmetic_oracle_fallback;[|now apply arithmetic_oracle_layer_reference].
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest;injection rest as <-.
   now apply arithmetic_checked_proposal_reference.
 - now apply arithmetic_oracle_layer_reference.
Qed.

Lemma arithmetic_boolean_head_layer_reference q result :
 oracle_boolean_head_proposal (arithmetic_context_validate declarations (template_universes Σ) valid_sort valid_instance)
   guard declarations (template_universes Σ) valid_sort valid_instance arithmetic_oracle_fuel q
   ↦ Some result -> arithmetic_reference_response q result.
Proof.
 intro observed.
 pose proof (oracle_boolean_head_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated
   valid_sort valid_instance sorts instances _
   (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances) guard guard_valid arithmetic_oracle_fuel q result observed) as run.
 destruct q as [request| | ]; [exact run| | ];
   cbn [oracle_boolean_head_proposal] in observed;
   apply arithmetic_validation_return_inv in observed; discriminate observed.
Qed.
Lemma arithmetic_zero_head_layer_reference q result :
 oracle_zero_head_proposal (arithmetic_context_validate declarations (template_universes Σ) valid_sort valid_instance)
   guard declarations (template_universes Σ) valid_sort valid_instance arithmetic_oracle_fuel q
   ↦ Some result -> arithmetic_reference_response q result.
Proof.
 intro observed.
 pose proof (oracle_zero_head_proposal_sound wfΣ hInj hHeads hNorm hComparison declarations translated
   valid_sort valid_instance sorts instances _
   (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances) guard guard_valid arithmetic_oracle_fuel q result observed) as run.
 destruct q as [request| | ]; [exact run| | ];
   cbn [oracle_zero_head_proposal] in observed;
   apply arithmetic_validation_return_inv in observed; discriminate observed.
Qed.
Lemma arithmetic_nonzero_oracle_proposal_reference q result :
 arithmetic_nonzero_oracle_proposal declarations (template_universes Σ) valid_sort valid_instance guard q
   ↦ Some result -> arithmetic_reference_response q result.
Proof.
 unfold arithmetic_nonzero_oracle_proposal; intro observed.
 destruct oracle_boolean_head_selected; [|now eapply arithmetic_oracle_comparison_proposal_reference].
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest; injection rest as <-.
   now eapply arithmetic_boolean_head_layer_reference.
 - now eapply arithmetic_oracle_comparison_proposal_reference.
Qed.
Lemma arithmetic_without_origin_proposal_reference q result :
 arithmetic_without_origin_proposal declarations (template_universes Σ) valid_sort valid_instance guard q
   ↦ Some result -> arithmetic_reference_response q result.
Proof.
 unfold arithmetic_without_origin_proposal; intro observed.
 destruct oracle_zero_head_selected; [|now eapply arithmetic_nonzero_oracle_proposal_reference].
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest; injection rest as <-.
   now eapply arithmetic_zero_head_layer_reference.
 - now eapply arithmetic_nonzero_oracle_proposal_reference.
Qed.
Lemma arithmetic_oracle_proposal_reference q result :
 arithmetic_oracle_proposal declarations (template_universes Σ) valid_sort valid_instance guard q
   ↦ Some result -> arithmetic_reference_response q result.
Proof.
 unfold arithmetic_oracle_proposal; intro observed.
 destruct origin_request_selected; [|now eapply arithmetic_without_origin_proposal_reference].
 apply arithmetic_validation_bind_inv in observed as [[answer|] [first rest]].
 - apply arithmetic_validation_return_inv in rest; injection rest as <-.
   now eapply arithmetic_origin_layer_reference.
 - now eapply arithmetic_without_origin_proposal_reference.
Qed.
Lemma arithmetic_inference_probe_reference Γ t u answer :
 arithmetic_inference_probe declarations (template_universes Σ) valid_sort valid_instance guard Γ t u
  ↦ Some answer -> retained Γ t u ↦ Some answer.
Proof.
 change ((if arithmetic_inference_selected declarations t u then
  template_conversion_proposal_with
   (@template_split_execute declarations (template_universes Σ)
    (template_completed_backend declarations (template_universes Σ)))
   (arithmetic_oracle_proposal declarations (template_universes Σ) valid_sort valid_instance guard) Γ t u
  else p_ret None) ↦ Some answer -> retained Γ t u ↦ Some answer).
 destruct (arithmetic_inference_selected declarations t u); [|intro impossible;apply template_probe_return_inv in impossible;discriminate].
 unfold template_conversion_proposal_with. intro observed.
 apply template_probe_bind_inv in observed as [[A|] [left rest]].
 2: { apply template_probe_return_inv in rest. discriminate. }
 apply template_probe_bind_inv in rest as [[B|] [right rest]].
 2: { apply template_probe_return_inv in rest. discriminate. }
 apply template_probe_bind_inv in rest as [[[J|]|] [joined rest]].
 2,3: apply template_probe_return_inv in rest; discriminate.
 apply template_probe_bind_inv in rest as [[s|] [sorted rest]].
 2: { apply template_probe_return_inv in rest. discriminate. }
 apply template_probe_bind_inv in rest as [[[b|]|] [proposed rest]].
 2,3: apply template_probe_return_inv in rest; discriminate.
 apply template_probe_return_inv in rest. injection rest as <-.
 exact (arithmetic_oracle_proposal_reference _ _ proposed).
Qed.

Lemma arithmetic_inference_probe_from_reference Γ t u result :
 infer_template_conversion_split declarations (template_universes Σ) Γ t u ↦ result ->
 exists proposed, arithmetic_inference_probe declarations (template_universes Σ)
  valid_sort valid_instance guard Γ t u ↦ proposed.
Proof.
 intro computed.
 change (exists proposed, (if arithmetic_inference_selected declarations t u then
  template_conversion_proposal_with
   (@template_split_execute declarations (template_universes Σ)
    (template_completed_backend declarations (template_universes Σ)))
   (arithmetic_oracle_proposal declarations (template_universes Σ) valid_sort valid_instance guard) Γ t u
  else p_ret None) ↦ proposed).
 destruct (arithmetic_inference_selected declarations t u).
 - eapply template_conversion_proposal_total; [|exact computed].
   eapply arithmetic_oracle_proposal_total; eassumption.
 - exists None. apply hasdef_ret.
Qed.

Lemma arithmetic_scalar_probe_reference Γ t u answer :
 arithmetic_scalar_literal_frontend declarations (template_universes Σ) valid_sort valid_instance guard
   (arithmetic_inference_probe declarations (template_universes Σ) valid_sort valid_instance guard) Γ t u
  ↦ Some answer -> retained Γ t u ↦ Some answer.
Proof.
 change (arithmetic_scalar_literal_frontend declarations (template_universes Σ) valid_sort valid_instance guard
   (arithmetic_inference_probe declarations (template_universes Σ) valid_sort valid_instance guard)
   Γ t u ↦ Some answer -> retained Γ t u ↦ Some answer).
 unfold arithmetic_scalar_literal_frontend.
 destruct (arithmetic_probe_carrier declarations t u) as [ind|]; [|now apply arithmetic_inference_probe_reference].
 intro observed. apply arithmetic_validation_bind_inv in observed as [result [first rest]].
 destruct result as [[verdict|]|]; try (now apply arithmetic_inference_probe_reference).
 destruct verdict; [|now apply arithmetic_inference_probe_reference].
 apply arithmetic_validation_return_inv in rest; injection rest as <-.
 exact (arithmetic_oracle_layer_reference _ _ first).
Qed.

Lemma arithmetic_scalar_probe_from_reference Γ t u result :
 infer_template_conversion_split declarations (template_universes Σ) Γ t u ↦ result ->
 exists proposed, arithmetic_scalar_literal_frontend declarations (template_universes Σ) valid_sort valid_instance guard
   (arithmetic_inference_probe declarations (template_universes Σ) valid_sort valid_instance guard) Γ t u ↦ proposed.
Proof.
 intro computed.
 change (exists proposed, arithmetic_scalar_literal_frontend declarations (template_universes Σ)
  valid_sort valid_instance guard
  (arithmetic_inference_probe declarations (template_universes Σ) valid_sort valid_instance guard)
  Γ t u ↦ proposed).
 unfold arithmetic_scalar_literal_frontend.
 destruct (arithmetic_probe_carrier declarations t u) as [ind|].
 2: now apply arithmetic_inference_probe_from_reference with (result := result).
 assert (ready : defined (oracle_proposal
  (arithmetic_context_validate declarations (template_universes Σ) valid_sort valid_instance)
  guard declarations (template_universes Σ) valid_sort valid_instance arithmetic_oracle_fuel
  (split_compare Γ (Ast.tInd ind []) Sort.type1 Γ (Ast.tInd ind []) Sort.type1 t u))).
 { eapply arithmetic_oracle_layer_total; eassumption. }
 assert (first : _ ↦ value _ ready) by (split; [exact ready|intros other; apply unique_value]).
 destruct (value _ ready) as [[verdict|]|] eqn:answer.
 - destruct verdict.
   + exists (Some true). eapply hasdef_bind; [exact first|apply hasdef_ret].
   + destruct (arithmetic_inference_probe_from_reference Γ t u result computed) as [out rest].
     exists out. eapply hasdef_bind; eassumption.
 - destruct (arithmetic_inference_probe_from_reference Γ t u result computed) as [out rest].
   exists out. eapply hasdef_bind; eassumption.
 - destruct (arithmetic_inference_probe_from_reference Γ t u result computed) as [out rest].
   exists out. eapply hasdef_bind; eassumption.
Qed.


Lemma arithmetic_islands_layer_correct nat target Γ t u :
 exists result, islands_checked_compare declarations (template_universes Σ)
   (arithmetic_islands_reference_driver declarations (template_universes Σ) valid_sort valid_instance guard)
   valid_sort valid_instance guard (arithmetic_context_validate declarations (template_universes Σ) valid_sort valid_instance)
   arithmetic_oracle_fuel nat target Γ t u ↦ result /\ islands_agreement Σ Γ t u result.
Proof.
 change (exists result, islands_checked_compare declarations (template_universes Σ) certified_backend
   valid_sort valid_instance guard (arithmetic_context_validate declarations (template_universes Σ) valid_sort valid_instance)
   arithmetic_oracle_fuel nat target Γ t u ↦ result /\ islands_agreement Σ Γ t u result).
 exact (islands_checked_compare_correct wfΣ hInj hHeads hNorm hComparison declarations translated
   valid_sort valid_instance sorts instances guard guard_valid certified_backend eq_refl _
   (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances)
   (fun raw => let (result,both) := arithmetic_context_validate_correct wfΣ hInj hHeads hNorm hComparison
      declarations translated valid_sort valid_instance sorts instances raw in ex_intro _ result (proj1 both))
   arithmetic_oracle_fuel nat target Γ t u).
Qed.
Lemma arithmetic_islands_reference Γ t u :
 islands_agreement Σ Γ t u (Some true) -> retained Γ t u ↦ Some true.
Proof.
 intro agreement.
 destruct (agreement eq_refl) as [[context [left [right [T [sort [[[[[[[[local erased_context] sorted]
   relevant] typed_left] typed_right] erased_left] erased_right] converted]]]]]]].
 pose (problem := {| problem_context := context; problem_left := left; problem_right := right;
   problem_type := T; problem_sort := sort; problem_kind := CompareValue;
   problem_left_typed := sq typed_left; problem_right_typed := sq typed_right; problem_type_sorted := sq sorted |}).
 destruct (template_split_value_total wfΣ hInj hHeads hNorm hComparison translated
   (origin_own_request problem) eq_refl) as [answer [graph accepted]].
 assert (answer = true) by (apply (proj2 accepted); exact (sq converted)). subst answer.
 rewrite <- erased_context, <- erased_left, <- erased_right.
 eapply arithmetic_reference_of_split; eassumption.
Qed.
Lemma arithmetic_without_data_probe_reference Γ t u answer :
 arithmetic_without_data_frontend declarations (template_universes Σ) valid_sort valid_instance guard
  (arithmetic_inference_probe declarations (template_universes Σ) valid_sort valid_instance guard) Γ t u
  ↦ Some answer -> retained Γ t u ↦ Some answer.
Proof.
 change (arithmetic_without_data_frontend declarations (template_universes Σ) valid_sort valid_instance guard
   (arithmetic_inference_probe declarations (template_universes Σ) valid_sort valid_instance guard)
   Γ t u ↦ Some answer -> retained Γ t u ↦ Some answer).
 unfold arithmetic_without_data_frontend, islands_frontend.
 destruct (islands_probe_family Γ t u) as [target|]; [|now apply arithmetic_scalar_probe_reference].
 intro observed. destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[verdict|] [first rest]].
 - destruct verdict; [|now apply arithmetic_scalar_probe_reference].
   apply arithmetic_validation_return_inv in rest. injection rest as <-.
   destruct (arithmetic_islands_layer_correct (mkInd (fst target.(inductive_mind),"[""Nat""]@0"%bs) 0)
     target Γ t u) as [result [computed correct]].
   pose proof (direct_hasdef_unique _ _ _ computed first) as same. subst result.
   now apply arithmetic_islands_reference.
 - now apply arithmetic_scalar_probe_reference.
Qed.
Lemma arithmetic_without_data_probe_from_reference Γ t u result :
 infer_template_conversion_split declarations (template_universes Σ) Γ t u ↦ result ->
 exists proposed, arithmetic_without_data_frontend declarations (template_universes Σ) valid_sort valid_instance guard
  (arithmetic_inference_probe declarations (template_universes Σ) valid_sort valid_instance guard) Γ t u ↦ proposed.
Proof.
 intro computed. change (exists proposed, arithmetic_without_data_frontend declarations (template_universes Σ)
   valid_sort valid_instance guard
   (arithmetic_inference_probe declarations (template_universes Σ) valid_sort valid_instance guard) Γ t u ↦ proposed).
 unfold arithmetic_without_data_frontend, islands_frontend.
 destruct (islands_probe_family Γ t u) as [target|].
 2: now apply arithmetic_scalar_probe_from_reference with (result := result).
 destruct (arithmetic_islands_layer_correct (mkInd (fst target.(inductive_mind),"[""Nat""]@0"%bs) 0)
   target Γ t u) as [[verdict|] [first correct]].
 - destruct verdict.
   + exists (Some true). eapply hasdef_bind; [exact first|apply hasdef_ret].
   + destruct (arithmetic_scalar_probe_from_reference Γ t u result computed) as [out rest].
     exists out. eapply hasdef_bind; eassumption.
 - destruct (arithmetic_scalar_probe_from_reference Γ t u result computed) as [out rest].
   exists out. eapply hasdef_bind; eassumption.
Qed.
Lemma arithmetic_old_data_compare_correct Γ left right T sort :
 Σ ⨾ Γ ⊢ left : T -> Σ ⨾ Γ ⊢ right : T -> Σ ⨾ Γ ⊢ T : tSort sort ->
 exists answer, arithmetic_without_data_frontend declarations (template_universes Σ) valid_sort valid_instance guard
  (arithmetic_inference_probe declarations (template_universes Σ) valid_sort valid_instance guard)
  (trans_local Γ) (trans left) (trans right) ↦ answer /\
  (answer = Some true -> ∥ Σ ⨾ Γ ⊢ left ≡ right : T ∥).
Proof.
 intros tl tr sorted.
 destruct (infer_template_conversion_split_total wfΣ hInj hHeads hNorm hComparison translated (sq tl) (sq tr) (sq sorted))
  as [inferred_answer [computed inferred_agreement]].
 destruct (untyped_reference_complete (backend := arithmetic_reference_backend)
  wfΣ hInj hHeads hNorm hComparison arithmetic_reference_source Γ left right T sort tl tr sorted)
  as [answer [reference_run agreement]].
 destruct (arithmetic_without_data_probe_from_reference _ _ _ _ computed) as [proposed run].
 exists proposed. split; [exact run|]. intro positive. subst proposed.
 pose proof (arithmetic_without_data_probe_reference _ _ _ _ run) as retained_run.
 pose proof (direct_hasdef_unique _ _ _ reference_run retained_run) as same.
 injection same as same. apply (proj1 agreement). exact same.
Qed.
Lemma arithmetic_data_layer_correct context left right :
 exists answer, data_hole_frontend declarations (template_universes Σ)
  (arithmetic_without_data_frontend declarations (template_universes Σ) valid_sort valid_instance guard
   (arithmetic_inference_probe declarations (template_universes Σ) valid_sort valid_instance guard))
  valid_sort valid_instance guard
  (arithmetic_context_validate declarations (template_universes Σ) valid_sort valid_instance)
  arithmetic_oracle_fuel context left right ↦ answer /\ islands_agreement Σ context left right answer.
Proof.
 exact (data_hole_frontend_correct wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance
  sorts instances guard guard_valid _ arithmetic_old_data_compare_correct _
  (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances)
  (fun raw => let (result,both) := arithmetic_context_validate_correct wfΣ hInj hHeads hNorm hComparison
    declarations translated valid_sort valid_instance sorts instances raw in ex_intro _ result (proj1 both))
  arithmetic_oracle_fuel context left right).
Qed.
Lemma arithmetic_probe_reference Γ t u answer :
 @template_backend_conversion_probe declarations (template_universes Σ) certified_backend Γ t u
  ↦ Some answer -> retained Γ t u ↦ Some answer.
Proof.
 change (arithmetic_literal_frontend declarations (template_universes Σ) valid_sort valid_instance guard
  (arithmetic_inference_probe declarations (template_universes Σ) valid_sort valid_instance guard) Γ t u
  ↦ Some answer -> retained Γ t u ↦ Some answer).
 unfold arithmetic_literal_frontend.
 destruct (data_hole_signed_nat Γ); [|now apply arithmetic_without_data_probe_reference]. intro observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [result [first rest]].
 destruct result as [[|]|]; try (now apply arithmetic_without_data_probe_reference).
 apply arithmetic_validation_return_inv in rest. injection rest as <-.
 destruct (arithmetic_data_layer_correct Γ t u) as [out [run agrees]].
 pose proof (direct_hasdef_unique _ _ _ first run) as same. subst out.
 now apply arithmetic_islands_reference.
Qed.
Lemma arithmetic_probe_from_reference Γ t u result :
 infer_template_conversion_split declarations (template_universes Σ) Γ t u ↦ result ->
 exists proposed, @template_backend_conversion_probe declarations (template_universes Σ) certified_backend Γ t u ↦ proposed.
Proof.
 intro computed. change (exists proposed, arithmetic_literal_frontend declarations (template_universes Σ)
  valid_sort valid_instance guard
  (arithmetic_inference_probe declarations (template_universes Σ) valid_sort valid_instance guard) Γ t u ↦ proposed).
 unfold arithmetic_literal_frontend.
 destruct (data_hole_signed_nat Γ); [|now apply arithmetic_without_data_probe_from_reference with (result := result)].
 destruct (arithmetic_data_layer_correct Γ t u) as [answer [run agrees]].
 destruct answer as [[|]|].
 - exists (Some true). eapply hasdef_bind; [exact run|apply hasdef_ret].
 - destruct (arithmetic_without_data_probe_from_reference _ _ _ _ computed) as [out tail].
   exists out. eapply hasdef_bind; eassumption.
 - destruct (arithmetic_without_data_probe_from_reference _ _ _ _ computed) as [out tail].
   exists out. eapply hasdef_bind; eassumption.
Qed.
Definition arithmetic_untyped_source : untyped_source_contract Σ declarations certified_backend.
Proof.
 constructor.
 - exact environment.
 - exact certified_source_reader.
 - exact (template_constants_of_translation wfΣ translated).
 - exact (template_split_head_task_total wfΣ hInj hHeads hNorm hComparison translated).
 - exact (template_split_type_head_total wfΣ hInj hHeads hNorm hComparison translated).
 - exact (template_split_value_head_total wfΣ hInj hHeads hNorm hComparison translated).
 - exact (template_split_reader_total wfΣ hInj hHeads hNorm hComparison translated).
 - intros Γ A s typed.
   exact (template_split_sort_total wfΣ hInj hHeads hNorm hComparison translated typed).
 - intros Γ t u A s left right sorted.
   exact (infer_template_conversion_backend_total wfΣ hInj hHeads hNorm hComparison
     environment head_rule leaves arithmetic_backend_values (sq left) (sq right) (sq sorted)).
 - intros Γ X Y a b left right.
   exact (infer_template_conversion_backend_types wfΣ hInj hHeads hNorm hComparison
     environment head_rule leaves arithmetic_backend_values left right).
 - exact arithmetic_probe_reference.
 - intros Γ t u A s left right sorted.
   destruct (infer_template_conversion_split_total wfΣ hInj hHeads hNorm hComparison
     translated (sq left) (sq right) (sq sorted)) as [answer [computed correct]].
   exact (arithmetic_probe_from_reference _ _ _ _ computed).
 - intros Γ X Y a b left right.
   destruct (infer_template_conversion_split_types wfΣ hInj hHeads hNorm hComparison
     translated left right) as [answer [computed correct]].
   exact (arithmetic_probe_from_reference _ _ _ _ computed).
Defined.
End Stage7.
End ProofStage7.
Import ProofStage7.

Module ProofStage8.
Section Stage8.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u)
 guard (guard_valid : direct_recursive_guard_spec (Σ := Σ) guard).

Context {context_validation : arithmetic_context_validation}.
Context {validation_correct : arithmetic_context_validation_correct
 wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances}.
Local Abbreviation arithmetic_context_validate := arithmetic_stage_validate.
Local Instance certified_backend : template_split_backend declarations (template_universes Σ) :=
 arithmetic_worker_certified_backend wfΣ hInj hHeads hNorm hComparison
   declarations translated valid_sort valid_instance sorts instances guard guard_valid.
Local Instance certified_source_reader : template_split_source_reader Σ declarations
 (template_universes Σ) certified_backend.
Proof.
 constructor. intros Γ ind inst md id declared.
 exact (@template_view_inductive_reader cf Σ declarations (template_universes Σ)
   (template_completed_backend declarations (template_universes Σ))
   (template_completed_source_reader wfΣ declarations translated (template_universes Σ))
   Γ ind inst md id declared).
Defined.
Let environment := template_completed_environment_view wfΣ declarations translated.
Let head_rule := TemplateConversionPartialProofs.TemplateConversionPartialHeadProgress.template_partial_head_body
 wfΣ hInj hHeads hNorm hComparison translated
 (model := template_split_local_model declarations (template_universes Σ) (backend := certified_backend))
 (TemplateConversionFoundations.TemplateConversionEnvironment.template_universes_quot_complete Σ declarations translated).
Let leaves := template_split_completed_leaves wfΣ translated.

Lemma arithmetic_backend_values Γ t u A s
 (left : ∥ Σ ⨾ Γ ⊢ t : A ∥) (right : ∥ Σ ⨾ Γ ⊢ u : A ∥)
 (sorted : ∥ Σ ⨾ Γ ⊢ A : tSort s ∥) :
 exists answer, @template_backend_run declarations (template_universes Σ) certified_backend
  (split_compare (trans_local Γ) (trans A) s (trans_local Γ) (trans A) s (trans t) (trans u)) ↦ Some answer /\
 (answer = true <-> ∥ Σ ⨾ Γ ⊢ t ≡ u : A ∥).
Proof.
 pose (problem := {| problem_context := Γ; problem_left := t; problem_right := u;
    problem_type := A; problem_sort := s; problem_kind := CompareValue;
    problem_left_typed := left; problem_right_typed := right; problem_type_sorted := sorted |}).
 destruct (template_split_value_total wfΣ hInj hHeads hNorm hComparison translated
   (origin_own_request problem) eq_refl) as [answer [computed agreement]].
 exists answer. split; [|exact agreement].
 exact (@template_split_graph_execute _ _ certified_backend _ _ computed).
Qed.

Definition arithmetic_direct_conversion_contract : direct_conversion_contract Σ declarations certified_backend.
Proof.
 assert (heads : forall Γ A s, typing Σ Γ A (tSort s) ->
   exists H, @template_backend_run declarations (template_universes Σ) certified_backend
     (split_local (request_whnf (trans_local Γ) (trans A))) ↦ Some (trans H) /\
     ∥ typing Σ Γ H (tSort s) * convSpec0 typing Σ Γ A H (tSort s) *
       TypingCertificates.whnf Σ Γ H ∥).
 { intros Γ A s typed.
   destruct (template_split_type_head_total wfΣ hInj hHeads hNorm hComparison translated Γ A s typed)
    as [H [[converted normal] computed]].
   exists H. split.
   - exact (@template_split_graph_execute _ _ certified_backend _ _ computed).
   - apply sq. split; [split; [exact (conv_typing wfΣ _ _ _ _ converted).2|exact converted]|exact normal]. }
 assert (types : forall Γ X Y a b, typing Σ Γ X (tSort a) -> typing Σ Γ Y (tSort b) ->
   exists answer, @infer_template_backend_conversion declarations (template_universes Σ) certified_backend
     (trans_local Γ) (trans X) (trans Y) ↦ Some answer /\
     (answer = true <-> ∥ PCUICConversionChain.Chain Σ Γ X Y ∥)).
 { intros Γ X Y a b hX hY.
   change (exists answer, native_opaque_conversion declarations (template_universes Σ)
     (trans_local Γ) (trans X) (trans Y) ↦ Some answer /\
     (answer = true <-> ∥ PCUICConversionChain.Chain Σ Γ X Y ∥)).
   exact (UntypedNativeBytes.native_opaque_types_complete wfΣ hInj hHeads hNorm hComparison
     (arithmetic_untyped_source wfΣ hInj hHeads hNorm hComparison declarations translated
       valid_sort valid_instance sorts instances guard guard_valid) Γ X Y a b hX hY). }
 constructor.
 - exact heads.
 - intros Γ t u A s [left] [right] [sorted].
   change (exists answer, native_opaque_conversion declarations (template_universes Σ)
     (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
     (answer = true <-> ∥ convSpec0 typing Σ Γ t u A ∥)).
   exact (UntypedNativeBytes.native_opaque_complete wfΣ hInj hHeads hNorm hComparison
     (arithmetic_untyped_source wfΣ hInj hHeads hNorm hComparison declarations translated
       valid_sort valid_instance sorts instances guard guard_valid) Γ t u A s left right sorted).
 - exact types.
 - exact (direct_cumul_complete wfΣ hInj hNorm declarations certified_backend heads types).
 - exact (direct_cumul_total wfΣ hInj hNorm declarations certified_backend heads types).
 - exact (direct_cumul_sound wfΣ hInj hHeads hNorm hComparison declarations certified_backend heads types).
 - intros Γ t u A s left right sorted.
   exact (infer_template_conversion_backend_total wfΣ hInj hHeads hNorm hComparison
     environment head_rule leaves arithmetic_backend_values left right sorted).
Defined.

Definition arithmetic_direct_check_model : direct_check_model Σ := {|
 direct_model_environment := wfΣ;
 direct_model_injectivity := hInj;
 direct_model_retro := retro;
 direct_model_normalization := hNorm;
 direct_model_comparison := hComparison;
 direct_model_declarations := declarations;
 direct_model_signatures := completed_direct_signatures declarations;
 direct_model_backend := certified_backend;
 direct_model_translation := completed_direct_environment_contract wfΣ declarations translated;
 direct_model_conversion := arithmetic_direct_conversion_contract
|}.

Lemma direct_arithmetic_constant_check_correct
 (eq_surface : quot_eq_surface Σ.1 Σ.1.(retroknowledge).(Retroknowledge.retro_eq)) kn raw :
 exists result, direct_arithmetic_constant_check declarations (template_universes Σ)
   valid_sort valid_instance guard Σ.1.(retroknowledge) kn raw ↦ result /\
 match result with
 | None => True
 | Some c => ∥ ∑ d, on_constant_decl (lift_typing typing) Σ kn d * (trans_constant_body d = c) ∥ /\
    c = direct_constant_view declarations valid_instance raw
 end.
Proof.
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as translated_environment.
 pose proof arithmetic_direct_conversion_contract as comparison.
 destruct (direct_constant_declaration_correct wfΣ hInj hNorm hComparison
   translated_environment comparison valid_sort valid_instance sorts instances _ guard_valid eq_surface kn raw)
   as [[s|] [computed sound]].
 - exists (Some (direct_constant_view declarations valid_instance raw)). split.
   + unfold direct_arithmetic_constant_check. eapply hasdef_bind; [exact computed|apply hasdef_ret].
   + split; [exact sound|reflexivity].
 - exists None. split; [|exact I]. unfold direct_arithmetic_constant_check.
   eapply hasdef_bind; [exact computed|apply hasdef_ret].

Qed.
End Stage8.
End ProofStage8.
Import ProofStage8.
