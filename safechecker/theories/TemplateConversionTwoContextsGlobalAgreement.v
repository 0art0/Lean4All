(* Distributed under the terms of the MIT license. *)
(** Saturated global nodes compose metadata agreement and the dependent
    argument walk in the shared certificate order. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICCtxInst.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTypeOrigins TemplateConversionPartialOrder PCUICSafeConversionView PCUICCertifiedComparisonOrder
 PCUICConversionCongruence TemplateConversionGlobalPositive TemplateConversionTwoContexts
 TemplateConversionTwoContextsDeclaredArguments TemplateConversionTwoContextsArgumentAgreement
 TemplateConversionTwoContextsGlobalHeads PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section GlobalNodes.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (Γ Δ : context) (contexts : ∥ conv_ctx Σ Γ Δ ∥)
 (evidence : template_partial_evidence (Σ := Σ)).
Let universes := template_constraint_universes Σ.
Let body := TemplateSplit.step declarations universes.
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation conversion := (fun Ξ a b A => cumulSpec0 typing Σ Ξ Conv a b A).

Variable earlier : forall child residual,
 child.(origin_request).(problem_kind) = CompareValue ->
 template_partial_represents (partial_comparison (simulation_value child)) residual ->
 template_partial_evidence_lt residual evidence ->
 template_split_value_agreement declarations child.

Theorem template_split_inductive_node_agreement ind inst args md id n T
 (declared : declared_inductive Σ ind md id)
 (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
 (typed : typing Σ Γ (tInd ind inst args) T)
 (left : C.deep_args Σ Γ args (List.rev (ind_telescope md id inst)) n)
 ind' inst' args' md' id' m U
 (declared' : declared_inductive Σ ind' md' id')
 (consistent' : consistent_instance_ext Σ md'.(ind_universes) inst')
 (own : typing Σ Δ (tInd ind' inst' args') U)
 (right : C.deep_args Σ Δ args' (List.rev (ind_telescope md' id' inst')) m)
 (bounded : csize left + csize right <= comparison_forest_size evidence.1) :
 exists answer, graph body (split_neutral (trans_local Γ) (trans_local Δ)
   (trans (tInd ind inst args)) (trans (tInd ind' inst' args'))) (Some answer) /\
   (answer = true <->
     template_global_head_agree Σ (Ast.tInd ind inst) (Ast.tInd ind' inst') /\
     ∥ cumul_ctx_inst conversion Γ args args' (List.rev (ind_telescope md id inst)) ∥).
Proof.
 apply template_split_global_node_agreement; [reflexivity|reflexivity|].
 intros [family instances]. subst ind'.
 assert (common_typed : ∥ typing Σ Γ (tInd ind inst' args') U ∥).
 { destruct contexts as [related]. apply sq.
   exact (context_conversion_typing (wfΣ := wfΣ) related (typing_wf_local typed) own). }
 destruct (ind_right_arguments (sq wfΣ) eq_refl declared instances (sq typed) common_typed) as [common].
 pose proof (localL := (conv_boundary_ind_telescope (wfΣ := wfΣ) (typing_wf_local typed) declared consistent).1).
 pose proof (localR := (conv_boundary_ind_telescope (wfΣ := wfΣ) (typing_wf_local own) declared' consistent').1).
 assert (localL' : wf_local Σ (Γ ,,, List.rev (List.rev (ind_telescope md id inst)))).
 { now rw List.rev_involutive. }
 assert (localR' : wf_local Σ (Δ ,,, List.rev (List.rev (ind_telescope md' id' inst')))).
 { now rw List.rev_involutive. }
 destruct (template_split_declared_arguments_from_shared_order wfΣ hInj hNorm declarations Γ Δ contexts evidence earlier
   _ _ args args' n m left right
   (Sort.super (subst_instance inst id.(ind_sort))) (tSort (subst_instance inst id.(ind_sort)))
   (Sort.super (subst_instance inst' id'.(ind_sort))) (tSort (subst_instance inst' id'.(ind_sort)))
   localL' localR' common bounded) as [answer [computed [correct shortcuts]]].
 rw !List.rev_involutive in computed.
 eexists _, _, answer. split.
 - exact (template_split_infer_bare_inductive wfΣ translated universes Γ ind inst md id declared).
 - split.
   + exact (template_split_infer_bare_inductive wfΣ translated universes Δ ind inst' md' id' declared').
   + split; [exact computed|]. split; [exact correct|].
     intro paired. apply shortcuts. exact (All2_map_inv paired).
Qed.

Theorem template_split_constructor_node_agreement ind k inst args md id cd n T
 (declared : declared_constructor Σ (ind,k) md id cd)
 (consistent : consistent_instance_ext Σ md.(ind_universes) inst)
 (typed : typing Σ Γ (tConstruct ind k inst args) T)
 (left : C.deep_args Σ Γ args (List.rev (cstr_telescope ind md cd inst)) n)
 ind' k' inst' args' md' id' cd' m U
 (declared' : declared_constructor Σ (ind',k') md' id' cd')
 (consistent' : consistent_instance_ext Σ md'.(ind_universes) inst')
 (common_typed : typing Σ Γ (tConstruct ind' k' inst' args') T)
 (own : typing Σ Δ (tConstruct ind' k' inst' args') U)
 (right : C.deep_args Σ Δ args' (List.rev (cstr_telescope ind' md' cd' inst')) m)
 (bounded : csize left + csize right <= comparison_forest_size evidence.1) :
 exists answer, graph body (split_neutral (trans_local Γ) (trans_local Δ)
   (trans (tConstruct ind k inst args)) (trans (tConstruct ind' k' inst' args'))) (Some answer) /\
   (answer = true <->
     template_global_head_agree Σ (Ast.tConstruct ind k inst) (Ast.tConstruct ind' k' inst') /\
     ∥ cumul_ctx_inst conversion Γ args args' (List.rev (cstr_telescope ind md cd inst)) ∥).
Proof.
 apply template_split_global_node_agreement; [reflexivity|reflexivity|].
 intros [family [index instances]]. subst ind' k'.
 destruct (construct_right_arguments (sq wfΣ) eq_refl eq_refl declared instances (sq typed) (sq common_typed)) as [common].
 pose proof (localL := conv_boundary_cstr_telescope (wfΣ := wfΣ) (typing_wf_local typed) declared consistent).
 pose proof (localR := conv_boundary_cstr_telescope (wfΣ := wfΣ) (typing_wf_local own) declared' consistent').
 assert (localL' : wf_local Σ (Γ ,,, List.rev (List.rev (cstr_telescope ind md cd inst)))).
 { now rw List.rev_involutive. }
 assert (localR' : wf_local Σ (Δ ,,, List.rev (List.rev (cstr_telescope ind md' cd' inst')))).
 { now rw List.rev_involutive. }
 destruct (template_split_declared_arguments_from_shared_order wfΣ hInj hNorm declarations Γ Δ contexts evidence earlier
   _ _ args args' n m left right
   (subst_instance inst id.(ind_sort)) (subst_instance inst (cstr_concl ind.(inductive_mind) md ind.(inductive_ind) cd))
   (subst_instance inst' id'.(ind_sort)) (subst_instance inst' (cstr_concl ind.(inductive_mind) md' ind.(inductive_ind) cd'))
   localL' localR' common bounded) as [answer [computed [correct shortcuts]]].
 rw !List.rev_involutive in computed.
 eexists _, _, answer. split.
 - exact (template_split_infer_bare_constructor wfΣ translated universes Γ ind k inst md id cd declared consistent).
 - split.
   + exact (template_split_infer_bare_constructor wfΣ translated universes Δ ind k inst' md' id' cd' declared' consistent').
   + split; [exact computed|]. split; [exact correct|].
     intro paired. apply shortcuts. exact (All2_map_inv paired).
Qed.
End GlobalNodes.
