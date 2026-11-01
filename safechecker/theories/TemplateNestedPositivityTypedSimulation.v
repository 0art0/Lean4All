From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
(* Distributed under the terms of the MIT license. *)
(** Typed abstraction erases to the executable grammar. Uniformity uses typed
    conversion and classification excludes reduction of proof inhabitants. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
 PCUICGuardSpecification PCUICTelescopeWf PCUICAnnotatedSpine PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate
 PCUICNormalComparisonSteps PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateConversionEnvironmentModel
 TemplateConversionSimulations TemplateConversionTwoContexts TemplateDirectConversionModel
 TemplateDirectPositivityReduction PCUICPositivityTypedReduction PCUICPositivityStaged
 PCUICNestedPositivityTypedAbstraction TemplateNestedPositivityTypedReflection
 TemplateNestedPositivityTypedAbstraction TemplateNestedPositivityTypedAbstractionSpec
 TemplateNestedPositivityTypedUniform TemplateNestedPositivityAbstractionReflection
 TemplateNestedPositivityAbstractionSimulation.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionSimulation.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Simulation.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ}(hInj:Property1 Σ)
 (hNorm:TypingCertificates.DeepNormalizationIn Σ)(hComparison:DeclarativeComparisonInjectivity Σ)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Let run:=template_split_run declarations(template_universes Σ).
Let view:=template_completed_environment_view wfΣ declarations translated.
Lemma nested_source_nonproof_classified Γ t(nonproof:nested_typed_nonproof Σ Γ t):
 ∥∑ s,(nested_source_sort_with run(trans_local Γ)(trans t) ↦ Some s)*(s<>sSProp)∥.
Proof.
 destruct nonproof as [A[s[[typed sorted]relevant]]].
 destruct(nested_source_sort_total wfΣ hInj hNorm hComparison translated Γ t A typed)
   as[[B[r[[typedB sortedB]classified]]]].
 apply sq. exists r. split;[exact classified|]. intro same. subst r.
 eapply(nested_typed_nonproof_excludes_proof wfΣ hInj hNorm Γ t B);[|exact typedB|exact sortedB].
 exists A,s. split;[split;assumption|exact relevant].
Qed.
Lemma nested_typed_uniform_simulate Γ args parameters
 (uniform:nested_typed_uniform_parameters Σ Γ args parameters):
 nested_typed_uniform_with run(trans_local Γ)(map trans args)(map trans parameters) ↦ Some true.
Proof.
 assert(converted:nested_uniform_conversion Σ Γ args parameters).
 { eapply All2_impl;[exact uniform|]. intros a b[A same]. exists A. split;[|exact same].
   exact(cumul_typing wfΣ Γ Conv a b A same).1. }
 assert(left:All(fun t=>∑ A,typing Σ Γ t A)args).
 { eapply All2_All_left;[exact uniform|]. intros a b[A same]. exists A. exact(cumul_typing wfΣ Γ Conv a b A same).1. }
 assert(right:All(fun t=>∑ A,typing Σ Γ t A)parameters).
 { eapply All2_All_right;[exact uniform|]. intros a b[A same]. exists A. exact(cumul_typing wfΣ Γ Conv a b A same).2. }
 destruct(nested_typed_uniform_total wfΣ
   (completed_direct_conversion_contract wfΣ hInj (comparison_neutral_injectivity hComparison) hNorm hComparison declarations translated)
   Γ args parameters left right)as[answer[computed correct]].
 assert(answer=true)by(apply(proj2 correct);exact(sq converted)). now subst answer.
Qed.
Lemma nested_typed_nonproof_step Γ t next(nonproof:nested_typed_nonproof Σ Γ t)
 (step:positivity_step Σ Γ t next):nested_typed_nonproof Σ Γ next.
Proof.
 destruct nonproof as[A[s[[typed sorted]relevant]]]. exists A,s. split;[split|];try assumption.
 exact(positivity_step_typing wfΣ hInj (comparison_neutral_injectivity hComparison) Γ t next step A typed).1.
Qed.
Context(owner marker:inductive)(u:Instance.t)(nrec:nat).
Lemma nested_typed_raw_reduction parameters Γ t next output
 (nonproof:nested_typed_nonproof Σ Γ t)(reduced:positivity_reduction Σ Γ t next)
 (rest:nested_typed_raw_abstraction declarations run owner marker u nrec
   (trans_local Γ)(map trans parameters)(trans next)output):
 ∥nested_typed_raw_abstraction declarations run owner marker u nrec
   (trans_local Γ)(map trans parameters)(trans t)output∥.
Proof.
 induction reduced in nonproof,rest|-*;[exact(sq rest)|].
 destruct(IHreduced(nested_typed_nonproof_step _ _ _ nonproof p) rest)as[following].
 destruct(nested_source_nonproof_classified _ _ nonproof)as[[s[classified relevant]]].
 destruct nonproof as[A[r[[typed sorted]irr]]]. apply sq.
 eapply ntra_reduction;[exact classified|exact relevant| |exact following].
 exact(direct_positivity_step_trans wfΣ view _ _ _ p _ typed).
Qed.
Theorem nested_typed_abstraction_trans:forall parameters Γ source output,
 typed_abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 forall T,typing Σ Γ source T ->
 ∥nested_typed_raw_abstraction declarations run owner marker u nrec
   (trans_local Γ)(map trans parameters)(trans source)(trans output)∥.
Proof.
 fix reflect 5. intros parameters Γ source output abstraction T typed.
 destruct abstraction as[parameters Γ t absent|
   parameters Γ args nonproof uniform absent|
   parameters Γ ind inst args outputs nonproof foreign fields|
   parameters Γ na sA sB A B A' B' nonproof domain body|
   parameters Γ na sA sB A B b A' b' nonproof domain body|
   parameters Γ t next output nonproof reduction rest].
 - destruct(nested_source_sort_total wfΣ hInj hNorm hComparison translated Γ t T typed)
     as[[A[s[[typedA sorted]classified]]]]. apply sq. eapply ntra_closed;[exact classified|].
   now rw no_ind_occ_trans.
 - destruct(nested_source_nonproof_classified _ _ nonproof)as[[s[classified relevant]]].
   apply sq. cbn[trans]. rw -skipn_map. eapply ntra_recursive.
   + exact classified.
   + exact relevant.
   + apply AstUtils.decompose_app_mkApps. reflexivity.
   + rw firstn_map. exact(nested_typed_uniform_simulate _ _ _ uniform).
   + rw forallb_map. apply All_forallb. eapply All_impl;[exact absent|].
     intros a free. now rw no_ind_occ_trans.
 - assert(fields':∥All2(nested_typed_raw_abstraction declarations run owner marker u nrec
       (trans_local Γ)(map trans parameters))(map trans args)(map trans outputs)∥).
   { pose proof(nested_inductive_arguments typed)as typed_args.
     clear typed nonproof foreign. revert args outputs fields typed_args. fix traverse 3.
     intros args outputs fields typed_args. destruct fields as[|a b args outputs first rest].
     - apply sq. constructor.
     - destruct(nested_all_uncons typed_args)as[[U valid]remaining].
       destruct(reflect _ _ _ _ first _ valid)as[head].
       destruct(traverse _ _ rest remaining)as[tail]. apply sq. constructor;assumption. }
   destruct fields' as[fields'].
   destruct(nested_source_nonproof_classified _ _ nonproof)as[[s[classified relevant]]].
   apply sq. cbn[trans]. eapply ntra_inductive.
   + exact classified.
   + exact relevant.
   + apply AstUtils.decompose_app_mkApps. reflexivity.
   + exact foreign.
   + exact fields'.
 - destruct(reflect _ _ _ _ domain _ (unlift_TypUniv(annotated_prod_decl typed)))as[domain'].
   destruct(reflect _ _ _ _ body _ (inversion_Prod_codom typed))as[body'].
   destruct(nested_source_nonproof_classified _ _ nonproof)as[[s[classified relevant]]].
   apply sq. cbn[trans]. eapply ntra_product;[exact classified|exact relevant|exact domain'|].
   rw -nested_trans_lifted_parameters. exact body'.
 - destruct(nested_lambda_inputs typed)as[domain_typed body_typed].
   destruct(reflect _ _ _ _ domain _ (unlift_TypUniv domain_typed))as[domain'].
   destruct(reflect _ _ _ _ body _ body_typed)as[body'].
   destruct(nested_source_nonproof_classified _ _ nonproof)as[[s[classified relevant]]].
   apply sq. cbn[trans]. eapply ntra_lambda;[exact classified|exact relevant|exact domain'|].
   rw -nested_trans_lifted_parameters. exact body'.
 - pose proof(positivity_reduction_typing wfΣ hInj (comparison_neutral_injectivity hComparison) _ _ _ reduction _ typed)as next_typed.
   destruct(reflect _ _ _ _ rest _ next_typed)as[following].
   exact(nested_typed_raw_reduction _ _ _ _ _ nonproof reduction following).
Qed.
End Simulation.
