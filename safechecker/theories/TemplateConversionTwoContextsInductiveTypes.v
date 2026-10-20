(* Distributed under the terms of the MIT license. *)
(** Inductive type comparisons use the argument certificates retained by
    either a type normalization or a value normalization at a sort. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalSound PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTypeOrigins TemplateConversionPartialOrder PCUICCertifiedComparisonOrder
 PCUICSafeConversionView PCUICSafeConversionComplete PCUICConversionCongruence
 TemplateSyntaxEquality TemplateConversionGlobalPositive TemplateConversionTwoContexts TemplateConversionTwoContextsGraph
 TemplateConversionTwoContextsNeutral TemplateConversionTwoContextsLocalModel
 TemplateConversionPartialSimulation TemplateConversionTwoContextsArgumentAgreement
 TemplateConversionTwoContextsGlobalAgreement TemplateConversionTwoContextsProgress PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Graphs.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplateSplit.step declarations universes.

Lemma template_split_compare_inductive_types Γ Δ ind inst args ind' inst' args' answer
 (compared : graph body (split_neutral (trans_local Γ) (trans_local Δ)
   (trans (tInd ind inst args)) (trans (tInd ind' inst' args'))) (Some answer)) :
 graph body (split_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans_local Δ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans (tInd ind inst args)) (trans (tInd ind' inst' args'))) (Some answer).
Proof.
 destruct (template_partial_shortcut (trans (tInd ind inst args)) (trans (tInd ind' inst' args'))) eqn:shortcut.
 - pose proof (accepted := template_split_neutral_shortcut declarations universes
     (trans_local Γ) (trans_local Δ) _ _ shortcut).
   pose proof (graph_functional body (split_neutral (trans_local Γ) (trans_local Δ) _ _)
     _ _ compared accepted) as same.
   injection same as ->. apply template_split_compare_shortcut. exact shortcut.
 - apply orec_returns_graph.
   change (orec_returns body (TemplateSplit.compare_step declarations universes
     (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     (trans_local Δ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
     (trans (tInd ind inst args)) (trans (tInd ind' inst' args'))) (Some answer)).
   unfold TemplateSplit.compare_step. rw shortcut. cbn [Sort.is_sprop Sort.super].
   eapply template_split_bind; [apply template_split_head, template_split_whnf_sort|].
   eapply template_split_bind; [apply template_split_head, template_split_whnf_sort|].
   eapply template_split_bind.
   { apply template_split_head.
     exact (template_partial_simulate_ind declarations universes
       (model := template_split_local_model declarations universes) Γ ind inst args). }
   eapply template_split_bind.
   { apply template_split_head.
     exact (template_partial_simulate_ind declarations universes
       (model := template_split_local_model declarations universes) Δ ind' inst' args'). }
   destruct args, args'; apply template_split_neutral; exact compared.
Qed.
(** A saturated inductive cannot be a sort or a product, even when its
    translated syntax is an application. *)
Definition template_split_sort_or_product (t : term) : bool :=
 match t with tSort _ | tProd _ _ _ _ _ => true | _ => false end.

Lemma template_split_compare_inductive_other Γ Δ ind inst args other (inductive_left : bool)
 (shape : template_split_sort_or_product other = true) :
 graph body (split_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans_local Δ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans (if inductive_left then tInd ind inst args else other))
   (trans (if inductive_left then other else tInd ind inst args))) (Some false).
Proof.
 pose proof (headΓ := template_partial_simulate_ind declarations universes
   (model := template_split_local_model declarations universes) Γ ind inst args).
 pose proof (headΔ := template_partial_simulate_ind declarations universes
   (model := template_split_local_model declarations universes) Δ ind inst args).
 destruct other; try discriminate shape; destruct inductive_left; destruct args as [|a args].
 all: apply (orec_returns_graph body (split_compare _ _ _ _ _ _ _ _)).
 all: cbn [TemplateSplit.step TemplateSplit.compare_step template_partial_shortcut
   eqb_template_term template_surface_step trans Ast.mkApps Sort.is_sprop Sort.super].
 all: eapply template_split_bind; [apply template_split_head, template_split_whnf_sort|].
 all: eapply template_split_bind; [apply template_split_head, template_split_whnf_sort|].
 all: eapply template_split_bind;
   [apply template_split_head; first [apply template_split_whnf_product|apply template_split_whnf_sort|
     exact headΓ|exact headΔ]|].
 all: eapply template_split_bind;
   [apply template_split_head; first [apply template_split_whnf_product|apply template_split_whnf_sort|
     exact headΓ|exact headΔ]|].
 all: apply template_split_neutral.
 all: apply (orec_returns_graph body (split_neutral _ _ _ _)); constructor.
Qed.
End Graphs.

Section Conversion.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

Lemma template_split_inductive_conversion_iff Γ ind inst args ind' inst' args' md id s r
 (declared : declared_inductive Σ ind md id)
 (left : typing Σ Γ (tInd ind inst args) (tSort s))
 (right : typing Σ Γ (tInd ind' inst' args') (tSort r)) :
 ∥ cumulSpec0 typing Σ Γ Conv (tInd ind inst args) (tInd ind' inst' args') (tSort s) ∥ <->
 template_global_head_agree Σ (Ast.tInd ind inst) (Ast.tInd ind' inst') /\
 ∥ cumul_ctx_inst (fun Ξ a b A => cumulSpec0 typing Σ Ξ Conv a b A)
   Γ args args' (List.rev (ind_telescope md id inst)) ∥.
Proof.
 split.
 - intros [converted].
   destruct (property1_ind_left hInj Γ Conv ind inst args (tInd ind' inst' args') s r s
     (C.dn_whnf_ind Σ Γ ind inst args) (C.dn_whnf_ind Σ Γ ind' inst' args') left right converted)
     as [inst0 [args0 [md0 [id0 [shape [declared0 [consistent [consistent' [instances walk]]]]]]]]].
   injection shape as family same_inst same_args. subst ind' inst0 args0.
   split; [exact (conj eq_refl instances)|].
   exact (ind_node_conv_walk_at (sq hInj) wfΣ declared left right converted).
 - intros [[family instances] [walk]]. subst ind'.
   destruct (ind_node_data (sq wfΣ) declared (sq left)) as [[consistent _]].
   destruct (ind_node_data (sq wfΣ) declared (sq right)) as [[consistent' _]].
   apply sq. eapply (conversion_retype wfΣ); [|exact left].
   eapply cumul_Ind; [exact (typing_wf_local left)|exact declared|exact consistent|exact consistent'|exact instances|exact walk].
Qed.
End Conversion.

Section InductiveTypes.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Theorem template_split_type_inductives_agreement (parent : template_type_origin (Σ := Σ))
 ind inst args ind' inst' args'
 (left_shape : parent.(types_left).(problem_left) = tInd ind inst args)
 (right_shape : parent.(types_right).(problem_left) = tInd ind' inst' args')
 evidence (represented : template_partial_represents (partial_comparison (simulation_types parent)) evidence)
 (earlier : forall child residual,
   child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence ->
   template_split_value_agreement declarations child) :
 template_split_type_agreement wfΣ hInj hNorm hComparison declarations parent.
Proof.
 pose proof (template_type_origin_left parent) as [left].
 pose proof (template_type_origin_right parent) as [right].
 pose proof (template_type_origin_right_common wfΣ parent) as [common].
 rw left_shape in left. rw right_shape in right, common.
 destruct (inversion_tInd left) as [md [id [localL [declared [consistent typedArgs]]]]].
 destruct (inversion_tInd right) as [md' [id' [localR [declared' [consistent' typedArgs']]]]].
 destruct represented as [represented syntax].
 destruct represented as [certL [certR [forest [representedL representedR]]]].
 destruct (retained_inductive_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   parent.(types_left) ind inst args md id parent.(types_left_sort)
   left_shape parent.(types_left_shape) declared parent.(types_left_kind)
   (template_sorted_problem_nonproof wfΣ hInj hNorm _ _ parent.(types_left_shape))
   certL representedL) as [n [argsL smallerL]].
 destruct (retained_inductive_arguments (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   parent.(types_right) ind' inst' args' md' id' parent.(types_right_sort)
   right_shape parent.(types_right_shape) declared' parent.(types_right_kind)
   (template_sorted_problem_nonproof wfΣ hInj hNorm _ _ parent.(types_right_shape))
   certR representedR) as [m [argsR smallerR]].
 assert (bounded : certified_derivation_size _ argsL + certified_derivation_size _ argsR <=
   comparison_forest_size evidence.1).
 { rw forest. unfold comparison_certificate_lt, comparison_certificate_size,
     pack_comparison_certificate in smallerL, smallerR.
   change (certified_derivation_size _ argsL + certified_derivation_size _ argsR <=
     comparison_certificate_size certL + (comparison_certificate_size certR + 0)).
   unfold comparison_certificate_size. change (certified_derivation_size _ argsL < comparison_certificate_size certL) in smallerL.
   change (certified_derivation_size _ argsR < comparison_certificate_size certR) in smallerR.
   unfold comparison_certificate_size in smallerL, smallerR. lia. }
 destruct (template_split_inductive_node_agreement wfΣ hInj hNorm translated
   parent.(types_left).(problem_context) parent.(types_right).(problem_context)
   parent.(types_contexts) evidence earlier
   ind inst args md id n _ declared consistent left argsL
   ind' inst' args' md' id' m _ declared' consistent' right argsR bounded)
   as [answer [computed correct]].
 pose proof (parts := template_split_inductive_conversion_iff wfΣ hInj _ _ _ _ _ _ _ _ _ _ _ declared left common).
 assert (verdict : answer = conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison parent)).
 { destruct (template_type_origin_decide wfΣ hInj hNorm hComparison parent) as [yes|error no].
   - apply (proj2 correct), (proj1 parts).
     change (∥ cumulSpec0 typing Σ parent.(types_left).(problem_context) Conv
       parent.(types_left).(problem_left) parent.(types_right).(problem_left)
       (tSort parent.(types_left_sort)) ∥) in yes.
     now rw left_shape right_shape in yes.
   - destruct answer; [|reflexivity]. exfalso. apply no.
     unfold template_type_origin_conversion. rw left_shape right_shape.
     apply (proj2 parts), (proj1 correct). reflexivity. }
 unfold template_split_type_agreement. rw left_shape right_shape -verdict.
 apply template_split_compare_inductive_types. exact computed.
Qed.
End InductiveTypes.

Section InductiveMismatch.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).

Theorem template_split_type_inductive_other_agreement (parent : template_type_origin (Σ := Σ))
 ind inst args other (inductive_left : bool)
 (other_shape : template_split_sort_or_product other = true)
 (left_shape : parent.(types_left).(problem_left) =
   if inductive_left then tInd ind inst args else other)
 (right_shape : parent.(types_right).(problem_left) =
   if inductive_left then other else tInd ind inst args) :
 template_split_type_agreement wfΣ hInj hNorm hComparison declarations parent.
Proof.
 pose proof (template_type_origin_left parent) as [left_typed].
 pose proof (template_type_origin_right_common wfΣ parent) as [right_typed].
 rw left_shape in left_typed. rw right_shape in right_typed.
 assert (rejected : ~ template_type_origin_conversion parent).
 { intros [converted]. rw left_shape right_shape in converted.
   assert (head : C.whnf Σ parent.(types_left).(problem_context) other).
   { destruct other; try discriminate other_shape;
       first [apply C.dn_whnf_sort | apply C.dn_whnf_prod]. }
   destruct inductive_left.
   - destruct (property1_ind_left hInj _ Conv ind inst args other _ _ _
       (C.dn_whnf_ind Σ _ _ _ _) head left_typed right_typed converted)
       as [inst0 [args0 [md [id [same _]]]]].
     destruct other; try discriminate other_shape; discriminate same.
   - destruct (property1_ind_left hInj _ Conv ind inst args other _ _ _
       (C.dn_whnf_ind Σ _ _ _ _) head right_typed left_typed
       (cumul_Sym typing Σ _ Conv _ _ _ converted))
       as [inst0 [args0 [md [id [same _]]]]].
     destruct other; try discriminate other_shape; discriminate same. }
 assert (answer : conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison parent) = false).
 { destruct (template_type_origin_decide wfΣ hInj hNorm hComparison parent) as [yes|error no];
     [contradiction|reflexivity]. }
 unfold template_split_type_agreement. rw answer left_shape right_shape.
 apply template_split_compare_inductive_other. exact other_shape.
Qed.
End InductiveMismatch.
