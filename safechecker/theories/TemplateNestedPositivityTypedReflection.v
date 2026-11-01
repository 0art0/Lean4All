From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
(* Distributed under the terms of the MIT license. *)
(** Typed readers reflect the preferred abstraction and fallback search into
    annotated PCUIC judgments, with restoration preserving typing/conversion.
    Well-typed SProp proofs take the opaque branch under the existing kernel
    contract. No proof-head accessibility premise is used. Reflection targets
    the comparison abstraction used by production constructor positivity. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICAnnotatedTypingBoundary
 PCUICClosedTyp PCUICAnnotatedSpine PCUICTelescopeWf PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts
 TemplateConversionSimulations TemplateConversionEnvironmentModel TemplateDirectKernelEnvironment TemplateConversionBackend TemplateConversionSplitTotality TemplateDirectConversionModel
 TemplateNestedPositivityTypedUniform TemplateNestedPositivityTypedAbstractionSpec
 TemplateNestedPositivityTypedAbstraction TemplateNestedPositivityTypedCandidates PartialFixpointGraph TemplateNestedPositivityAbstractionReflection
 PCUICNestedPositivityMarkerRestoration PCUICNestedPositivityTypedAbstraction TemplateDirectPositivityReflection TemplateDirectPositivityReduction
 PCUICPositivityTypedReduction.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionSimulation TemplateConversionEnvironment
 TemplateConversionTwoContextsReaderTotal.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Reflection.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}(hInj:Property1 Σ)(hNorm:TypingCertificates.DeepNormalizationIn Σ)
 (hComparison:DeclarativeComparisonInjectivity Σ)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Let run:=template_split_run declarations(template_universes Σ).
Lemma nested_source_sort_total Γ t T(typed:typing Σ Γ t T):
 ∥∑ A s,typing Σ Γ t A * typing Σ Γ A(tSort s) *
 (nested_source_sort_with run(trans_local Γ)(trans t) ↦ Some s)∥.
Proof.
 destruct(template_split_reader_total wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm hComparison translated _ _ _ typed)
   as[A[inferred read]].
 destruct(annotated_typing_boundary(wfΣ:=wfΣ)inferred)as[s sorted].
 destruct(template_split_sort_total wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm hComparison translated sorted)
   as[r[sortedA readA]].
 apply sq. exists A,r. split;[split;assumption|].
 unfold nested_source_sort_with. eapply hasdef_bind.
 - exact(template_split_graph_value _ _ _ _ read).
 - exact(template_split_graph_value _ _ _ _ readA).
Qed.
Lemma nested_source_sort_reflect Γ t T s(typed:typing Σ Γ t T)
 (classified:nested_source_sort_with run(trans_local Γ)(trans t) ↦ Some s):
 ∥∑ A,typing Σ Γ t A * typing Σ Γ A(tSort s)∥.
Proof.
 destruct(nested_source_sort_total Γ t T typed)as[[A[r[[inferred sorted]execution]]]].
 pose proof(nested_partial_result_unique _ _ _ execution classified)as same.
 injection same as same. subst r. apply sq. exists A. split;assumption.
Qed.
Lemma nested_source_nonproof_reflect Γ t T s(typed:typing Σ Γ t T)
 (classified:nested_source_sort_with run(trans_local Γ)(trans t) ↦ Some s)(nonproof:s<>sSProp):
 ∥nested_typed_nonproof Σ Γ t∥.
Proof.
 destruct(nested_source_sort_reflect Γ t T s typed classified)as[[A[inferred sorted]]].
 apply sq. exists A,s. split;[split;assumption|exact nonproof].
Qed.
Lemma nested_source_proof_classified Γ t P(typed:typing Σ Γ t P)
 (sorted:typing Σ Γ P(tSort sSProp)):
 nested_source_sort_with run(trans_local Γ)(trans t) ↦ Some sSProp.
Proof.
 destruct(nested_source_sort_total Γ t P typed)as[[A[s[[inferred sortedA]computed]]]].
 assert(same:s=sSProp).
 { destruct(eqb_specT s sSProp)as[same|different];[exact same|].
   assert(witness:nested_typed_nonproof Σ Γ t).
   { exists A,s. split;[split;assumption|exact different]. }
   exfalso. exact(nested_typed_nonproof_excludes_proof wfΣ hInj hNorm Γ t P witness typed sorted). }
 now subst s.
Qed.
Lemma nested_typed_uniform_reflect Γ args parameters
 (left:All(fun t=>∑ A,typing Σ Γ t A)args)(right:All(fun t=>∑ A,typing Σ Γ t A)parameters)
 (execution:nested_typed_uniform_with run(trans_local Γ)(map trans args)(map trans parameters) ↦ Some true):
 ∥nested_typed_uniform_parameters Σ Γ args parameters∥.
Proof.
 destruct(nested_typed_uniform_total wfΣ
   (completed_direct_conversion_contract wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm hComparison declarations translated)
   Γ args parameters left right)as[answer[computed correct]].
 pose proof(nested_partial_result_unique _ _ _ computed execution)as same.
 injection same as same. subst answer. destruct(proj1 correct eq_refl)as[converted].
 apply sq. eapply All2_impl;[exact converted|]. intros a b[A[typed same]]. exists A. exact same.
Qed.
Lemma nested_typed_parameters_weaken Γ na s A parameters
 (local:wf_local Σ(vass na s A::Γ))
 (typed:All(fun t=>∑ T,typing Σ Γ t T)parameters):
 All(fun t=>∑ T,typing Σ(vass na s A::Γ)t T)(map(lift 1 0)parameters).
Proof.
 apply All_map. eapply All_impl;[exact typed|]. intros t[T checked].
 exists(lift0 1 T). exact(weakening Σ Γ [vass na s A] t T wfΣ local checked).
Qed.

Lemma nested_formal_variables_typed Γ variables(local:wf_local Σ Γ)
 (bounded:forall index,In index variables->index<#|Γ|):
 All(fun a=>∑ A,typing Σ Γ a A)(map tRel variables).
Proof.
 induction variables as[|index variables ih];cbn;[constructor|]. constructor.
 - destruct(nth_error Γ index)as[decl|]eqn:lookup.
   + eexists. eapply type_Rel;[exact local|exact lookup].
   + apply nth_error_None in lookup. pose proof(bounded index(or_introl eq_refl)). lia.
 - apply ih. intros i member. apply bounded. now right.
Qed.
Lemma nested_formal_prefix_typed Γ count(local:wf_local Σ Γ):
 All(fun a=>∑ A,typing Σ Γ a A)(map tRel(firstn count(List.rev(seq 0 #|Γ|)))).
Proof.
 apply nested_formal_variables_typed;[exact local|]. intros i member.
 assert(whole:In i(List.rev(seq 0 #|Γ|))).
 { rw -(firstn_skipn count(List.rev(seq 0 #|Γ|))). apply in_or_app. now left. }
 pose proof((proj2(in_rev (seq 0 #|Γ|)i))whole)as indexed.
 apply in_seq in indexed. lia.
Qed.
Let view:=template_environment_positivity_view(template_completed_environment_view wfΣ declarations translated).
Context(owner marker:inductive)(u:Instance.t)(nrec:nat).
Theorem nested_typed_raw_abstraction_reflect : forall rawΓ parameters source output,
 nested_typed_raw_abstraction declarations run owner marker u nrec rawΓ parameters source output ->
 forall variables, parameters = map Ast.tRel variables ->
 forall Γ t T, typing Σ Γ t T -> trans t = source -> rawΓ=trans_local Γ ->
 All(fun a=>∑ A,typing Σ Γ a A)(map tRel variables) ->
 ∥ ∑ result, typed_abstract_nested_constructor Σ owner marker u nrec (map tRel variables) Γ t result *
       (trans result = output) ∥.
Proof.
 fix reflect 5. intros rawΓ parameters source output abstracted.
 destruct abstracted as
 [rawΓ parameters raw s classified absent
 |rawΓ parameters raw args s classified nonproof decomposed uniform absent
 |rawΓ parameters raw ind v args output s classified nonproof decomposed different fields
 |rawΓ parameters na A B A' B' s classified nonproof domain body
 |rawΓ parameters na A B A' B' s classified nonproof domain body
 |rawΓ parameters raw next output s classified nonproof step rest];
 intros variables formal Γ original T typed erased ctx params;subst rawΓ.
 - apply sq. exists original. split; [apply tanc_closed|exact erased].
   rw -no_ind_occ_trans erased. exact absent.
 - destruct(nested_source_nonproof_reflect Γ original T _ typed
     ltac:(now rw erased) nonproof)as[notproof].
   rw -erased in decomposed.
   destruct (template_trans_inductive_inv wfΣ hInj typed decomposed)
     as [inputs [shape arguments]]. subst original args parameters.
   rw firstn_map in uniform.
   pose proof (nested_inductive_arguments typed) as typed_inputs.
   assert(uniform':nested_typed_uniform_with run(trans_local Γ)(map trans(firstn nrec inputs))
     (map trans(map tRel variables)) ↦ Some true).
   { rw map_map. exact uniform. }
   destruct(nested_typed_uniform_reflect Γ _ _ (All_firstn typed_inputs)params uniform')as[conversions].
   pose proof (All_map_inv _ _ _ (forallb_All _ _ absent)) as free.
   apply sq. exists (tInd marker u (skipn nrec inputs)). split.
   + apply tanc_recursive; [exact notproof|exact conversions|].
     eapply All_impl; [exact free|]. intros t absent_t. constructor.
     rw -no_ind_occ_trans. exact absent_t.
   + cbn [trans]. rw skipn_map. reflexivity.
 - destruct(nested_source_nonproof_reflect Γ original T _ typed
     ltac:(now rw erased) nonproof)as[notproof].
   rw -erased in decomposed.
   destruct (template_trans_inductive_inv wfΣ hInj typed decomposed)
     as [inputs [shape arguments]]. subst original.
   pose proof (nested_inductive_arguments typed) as typed_inputs.
   assert (converted : ∥ ∑ outputs,
       All2 (typed_abstract_nested_constructor Σ owner marker u nrec (map tRel variables) Γ) inputs outputs *
       (map trans outputs = output) ∥).
   { clear typed erased decomposed classified nonproof notproof.
     revert inputs typed_inputs arguments.
     revert args output fields. fix list_reflect 3.
     intros args output fields. destruct fields as [|a b args output first remaining].
     - intros [|t inputs] checked equal; [|discriminate].
       apply sq. exists []. split; [constructor|reflexivity].
     - intros [|t inputs] checked equal; [discriminate|].
       cbn in equal. injection equal as head tail.
       destruct (nested_all_uncons checked) as [[U typed_t] premises].
       destruct (reflect _ _ _ _ first variables formal Γ t U typed_t head eq_refl params)
         as [[result [abstracted_result erased_result]]].
       destruct (list_reflect _ _ remaining inputs premises tail)
         as [[results [abstracted_results erased_results]]].
       apply sq. exists (result :: results). split.
       + constructor; assumption.
       + cbn. rw erased_result. now rw erased_results. }
   destruct converted as [[outputs [abstracted_outputs erased_outputs]]].
   apply sq. exists (tInd ind v outputs). split.
   + eapply tanc_inductive; eassumption.
   + cbn [trans]. now rw erased_outputs.
 - destruct(nested_source_nonproof_reflect Γ original T _ typed
     ltac:(now rw erased) nonproof)as[notproof].
   destruct (template_trans_product_inv _ _ _ _ erased)
     as [sa [sb [A0 [B0 [[shape left] right]]]]]. subst original.
   destruct (reflect _ _ _ _ domain variables formal Γ A0 _
     (unlift_TypUniv (annotated_prod_decl typed)) left eq_refl params) as [[A1 [abstractA erasedA]]].
   assert (lifted : map (Ast.lift 1 0) parameters = map Ast.tRel (map S variables)).
   { rw formal. now rw nested_raw_lift_variables. }
   destruct (reflect _ _ _ _ body (map S variables) lifted _ B0 _
     (inversion_Prod_codom typed) right ltac:(change(TemplateBasicAst.mkdecl na None A::trans_local Γ=
       TemplateBasicAst.mkdecl na None(trans A0)::trans_local Γ);now rw left)
     ltac:(rw -nested_lift_variables;apply nested_typed_parameters_weaken;
       [exact(typing_wf_local(inversion_Prod_codom typed))|exact params])) as [[B1 [abstractB erasedB]]].
   apply sq. exists (tProd na sa sb A1 B1). split.
   + apply tanc_product; [exact notproof|exact abstractA|]. now rw nested_lift_variables.
   + cbn [trans]. rw erasedA. now rw erasedB.
 - destruct(nested_source_nonproof_reflect Γ original T _ typed
     ltac:(now rw erased) nonproof)as[notproof].
   destruct (nested_trans_lambda_inv _ _ _ _ erased)
     as [sa [sb [A0 [B0 [b0 [[shape left] right]]]]]]. subst original.
   destruct (nested_lambda_inputs typed) as [domain_typed body_typed].
   destruct (reflect _ _ _ _ domain variables formal Γ A0 _
     (unlift_TypUniv domain_typed) left eq_refl params) as [[A1 [abstractA erasedA]]].
   assert (lifted : map (Ast.lift 1 0) parameters = map Ast.tRel (map S variables)).
   { rw formal. now rw nested_raw_lift_variables. }
   destruct (reflect _ _ _ _ body (map S variables) lifted _ b0 _ body_typed right
     ltac:(change(TemplateBasicAst.mkdecl na None A::trans_local Γ=
       TemplateBasicAst.mkdecl na None(trans A0)::trans_local Γ);now rw left)
     ltac:(rw -nested_lift_variables;apply nested_typed_parameters_weaken;
       [exact(typing_wf_local body_typed)|exact params]))
     as [[b1 [abstractB erasedB]]].
   apply sq. exists (tLambda na sa sb A1 B0 b1). split.
   + apply tanc_lambda; [exact notproof|exact abstractA|]. now rw nested_lift_variables.
   + cbn [trans]. rw erasedA. now rw erasedB.
 - destruct(nested_source_nonproof_reflect Γ original T _ typed
     ltac:(now rw erased) nonproof)as[notproof].
   destruct (direct_positivity_reduct_sound wfΣ hInj view _ _ _ _ typed
     ltac:(now rw erased)) as [[next_term [reduced next_erased]]].
   destruct (reflect _ _ _ _ rest variables formal Γ next_term T
     (positivity_step_typing wfΣ hInj (comparison_neutral_injectivity hComparison) _ _ _ reduced _ typed).1 next_erased eq_refl params)
     as [[result [abstract_result result_erased]]].
   apply sq. exists result. split; [|exact result_erased].
   eapply tanc_reduction; [exact notproof|eapply pos_red_step; [exact reduced|apply pos_red_refl]|exact abstract_result].
Qed.

Theorem nested_typed_abstraction_execution_reflect Γ t T variables output
 (typed:typing Σ Γ t T)
 (params:All(fun a=>∑ A,typing Σ Γ a A)(map tRel variables))
 (execution:nested_typed_abstraction declarations run owner marker u nrec
   (trans_local Γ)(map Ast.tRel variables)(trans t) ↦ Some output):
 ∥∑ result,typed_abstract_nested_constructor Σ owner marker u nrec(map tRel variables)Γ t result *
   (trans result=output)∥.
Proof.
 destruct(nested_typed_abstraction_sound declarations run owner marker u nrec _ _ _ _ execution)as[abstracted].
 exact(nested_typed_raw_abstraction_reflect _ _ _ _ abstracted variables eq_refl Γ t T typed eq_refl eq_refl params).
Qed.
Theorem nested_typed_abstraction_execution_common Γ t T variables output
 (typed:typing Σ Γ t T)
 (params:All(fun a=>∑ A,typing Σ Γ a A)(map tRel variables))
 (execution:nested_typed_abstraction declarations run owner marker u nrec
   (trans_local Γ)(map Ast.tRel variables)(trans t) ↦ Some output):
 ∥∑ result,comparison_abstract_nested_constructor(cumulSpec0 typing)
   Σ owner marker u nrec(map tRel variables)Γ t result * (trans result=output)∥.
Proof.
 destruct(nested_typed_abstraction_execution_reflect Γ t T variables output typed params execution)
   as[[result[abstracted erased]]].
 apply sq. exists result. split;[eapply nested_typed_abstraction_to_common;exact abstracted|exact erased].
Qed.
Theorem nested_typed_abstraction_execution_restored Γ t T variables output
 (typed:typing Σ Γ t T)(fresh:lookup_env Σ marker.(inductive_mind)=None)
 (params:All(fun a=>∑ A,typing Σ Γ a A)(map tRel variables))
 (execution:nested_typed_abstraction declarations run owner marker u nrec
   (trans_local Γ)(map Ast.tRel variables)(trans t) ↦ Some output):
 ∥∑ result,(trans result=output) *
   typing Σ Γ(nested_restore_marker marker owner(map tRel variables)result)T *
   cumulSpec0 typing Σ Γ Conv t(nested_restore_marker marker owner(map tRel variables)result)T∥.
Proof.
 destruct(nested_typed_abstraction_execution_reflect Γ t T variables output typed params execution)
   as[[result[abstracted erased]]].
 pose proof(nested_fresh_typed_abstraction_restoration wfΣ hInj (comparison_neutral_injectivity hComparison) owner marker u nrec (map tRel variables) Γ t result T fresh abstracted typed)as converted.
 apply sq. exists result. split;[split;[exact erased|]|exact converted].
 exact(cumul_typing wfΣ _ _ _ _ _ converted).2.
Qed.
Theorem nested_typed_candidate_search_reflect {Q R}(worker:forall q:Q,orec Q R(R q))
 Γ t T variables(check:Ast.term->orec Q R bool)
 (typed:typing Σ Γ t T)
 (params:All(fun a=>∑ A,typing Σ Γ a A)(map tRel variables))
 (execution:orec_returns worker(nested_typed_candidate_preferred declarations run owner marker u nrec
   (trans_local Γ)(map Ast.tRel variables)(trans t)check)true):
 ∥∑ result,typed_abstract_nested_constructor Σ owner marker u nrec(map tRel variables)Γ t result *
   orec_returns worker(check(trans result))true∥.
Proof.
 destruct(nested_typed_candidate_preferred_sound worker declarations run owner marker u nrec _ _ _ check execution)
   as[[output[abstracted accepted]]].
 destruct(nested_typed_raw_abstraction_reflect _ _ _ _ abstracted variables eq_refl Γ t T typed eq_refl eq_refl params)
   as[[result[witness erased]]].
 apply sq. exists result. split;[exact witness|now rw erased].
Qed.
Theorem nested_typed_formal_abstraction_restored Γ t T output
 (typed:typing Σ Γ t T)(fresh:lookup_env Σ marker.(inductive_mind)=None)
 (execution:nested_typed_abstraction declarations run owner marker u nrec
   (trans_local Γ)(map Ast.tRel(firstn nrec(List.rev(seq 0 #|Γ|))))(trans t) ↦ Some output):
 ∥∑ result,(trans result=output) *
   typing Σ Γ(nested_restore_marker marker owner(map tRel(firstn nrec(List.rev(seq 0 #|Γ|))))result)T *
   cumulSpec0 typing Σ Γ Conv t(nested_restore_marker marker owner(map tRel(firstn nrec(List.rev(seq 0 #|Γ|))))result)T∥.
Proof.
 eapply nested_typed_abstraction_execution_restored;[exact typed|exact fresh| |exact execution].
 exact(nested_formal_prefix_typed Γ nrec(typing_wf_local typed)).
Qed.
Theorem nested_typed_proof_abstraction_total Γ t P parameters
 (typed:typing Σ Γ t P)(sorted:typing Σ Γ P(tSort sSProp)):
 nested_typed_abstraction declarations run owner marker u nrec(trans_local Γ)parameters(trans t) ↦
   (if template_no_ind_occ owner.(inductive_mind)(trans t)then Some(trans t)else None).
Proof.
 apply nested_typed_abstraction_proof_leaf.
 exact(nested_source_proof_classified Γ t P typed sorted).
Qed.
End Reflection.



Section Kernel.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ)(assumptions:direct_kernel_assumptions)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
(** Every well-typed SProp proof takes the opaque branch. Only inference and
    normalization of its assigned type are needed; the proof may have no
    selected-head accessibility witness. *)
Theorem nested_kernel_proof_abstraction_total owner marker u nrec Γ t P parameters
 (typed:typing Σ Γ t P)(sorted:typing Σ Γ P(tSort sSProp)):
 nested_typed_abstraction declarations(template_split_run declarations(template_universes Σ))
   owner marker u nrec(trans_local Γ)parameters(trans t) ↦
   (if template_no_ind_occ owner.(inductive_mind)(trans t)then Some(trans t)else None).
Proof.
 destruct(kernel_injectivity assumptions Σ valid)as[injectivity].
 destruct(kernel_normalization assumptions Σ valid)as[normalization].
 destruct(kernel_comparison assumptions Σ valid)as[comparison].
 exact(nested_typed_proof_abstraction_total valid injectivity normalization comparison translated
   owner marker u nrec Γ t P parameters typed sorted).
Qed.
End Kernel.
