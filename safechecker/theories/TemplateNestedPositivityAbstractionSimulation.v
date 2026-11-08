(* Distributed under the terms of the MIT license. *)
(** Erase typed declarative abstractions to raw certificates. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICNestedPositivity
 PCUICTelescopeWf PCUICAnnotatedSpine PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.PCUIC Require PCUICConversionBoundary.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateConversionEnvironmentModel
 TemplateConversionSimulations PCUICPositivityStaged PCUICPositivityTypedReduction
 TemplateNestedPositivityAbstraction TemplateNestedPositivityUniformReflection
 TemplateNestedPositivityAbstractionReflection TemplateNestedPositivityUniform
 TemplateNestedPositivity TemplateNestedPositivityAbstractionNormal.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionEnvironment TemplateConversionSimulation.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Lemma nested_raw_abstraction_reduction declarations owner marker u nrec parameters source reduct output :
 nested_uniform_reduction declarations source reduct ->
 nested_raw_abstraction declarations owner marker u nrec parameters reduct output ->
 nested_raw_abstraction declarations owner marker u nrec parameters source output.
Proof. induction 1; intro rest; [exact rest|]. eapply nra_reduction; eauto. Qed.
Lemma nested_trans_lifted_parameters parameters :
 map trans (map(lift 1 0) parameters)=map(Ast.lift 1 0)(map trans parameters).
Proof. rw !map_map. apply map_ext. intro t. apply trans_lift. Qed.

Section Typed.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (hInj:Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
 {declarations:Ast.Env.global_declarations}(view:template_environment_view Σ declarations)
 (owner marker:inductive)(u:Instance.t)(nrec:nat).

Theorem nested_abstraction_trans : forall parameters Γ source output,
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 forall T, typing Σ Γ source T ->
 nested_raw_abstraction declarations owner marker u nrec (map trans parameters) (trans source) (trans output).
Proof.
 fix reflect 5. intros parameters Γ source output abstraction T typed.
 destruct abstraction as [parameters Γ t absent
 |parameters Γ args uniform absent
 |parameters Γ ind inst args outputs foreign fields
 |parameters Γ na sA sB A B A' B' domain body
 |parameters Γ na sA sB A B b A' b' domain body
 |parameters Γ t next output reduction rest
 |parameters Γ s s' A A' rest].
 - apply nra_closed. now rw no_ind_occ_trans.
 - cbn[trans]. rw -skipn_map. eapply nra_recursive.
   + apply AstUtils.decompose_app_mkApps. reflexivity.
   + rw firstn_map. apply All2_map.
     pose proof(All2_All_mix_left (All_firstn (n:=nrec) (nested_inductive_arguments typed)) uniform) as paired.
     eapply All2_impl; [exact paired|]. intros a b [[U valid] [r [reduced up]]].
     have erased := nested_up_of_trans _ _ up.
     rw -erased. exact(nested_up_reduct_simulate wfΣ hInj hHeads hNorm view _ _ _ reduced _ valid).1.
   + rw forallb_map. apply All_box_forallb. eapply All_impl; [exact absent|].
     intros a free. now rw no_ind_occ_trans.
 - cbn[trans]. eapply nra_inductive.
   + apply AstUtils.decompose_app_mkApps. reflexivity.
   + exact foreign.
   + apply All2_map. pose proof(nested_inductive_arguments typed) as typed_args.
     clear typed. revert args outputs fields typed_args. fix traverse 3.
     intros args outputs fields typed_args. destruct fields as [|a b args outputs first rest].
     * constructor.
     * destruct(nested_all_uncons typed_args) as [[U valid] remaining]. constructor.
       -- exact(reflect _ _ _ _ first _ valid).
       -- exact(traverse _ _ rest remaining).
 - cbn[trans]. apply nra_product.
   + exact(reflect _ _ _ _ domain _ (unlift_TypUniv (annotated_prod_decl typed))).
   + rw -nested_trans_lifted_parameters.
     exact(reflect _ _ _ _ body _ (inversion_Prod_codom typed)).
 - cbn[trans]. destruct(nested_lambda_inputs typed) as [domain_typed body_typed].
   apply nra_lambda.
   + exact(reflect _ _ _ _ domain _ (unlift_TypUniv domain_typed)).
   + rw -nested_trans_lifted_parameters. exact(reflect _ _ _ _ body _ body_typed).
 - eapply nested_raw_abstraction_reduction.
   + exact(nested_uniform_reduction_simulate wfΣ hInj hHeads hNorm view _ _ _ reduction _ typed).
   + exact(reflect _ _ _ _ rest _ (positivity_reduction_typing wfΣ hInj hHeads hNorm _ _ _ reduction _ typed)).
 - cbn[trans]. exact(reflect _ _ _ _ rest _ (PCUICConversionBoundary.inversion_tUp typed).1).
Defined.

Corollary nested_typed_normal_abstraction_complete kn instance arities parameters Γ source output T
 (typed:typing Σ Γ source T)
 (normal:nested_abstraction_normal declarations (trans source))
 (witness:abstract_nested_constructor Σ owner marker u nrec parameters Γ source output) :
 template_nested_positivity declarations kn instance arities
   (nt_abstract owner marker u nrec (map trans parameters) (trans source)) ↦ Some(trans output).
Proof.
 apply template_nested_normal_abstraction_complete; [exact normal|].
 exact(nested_abstraction_trans _ _ _ _ witness _ typed).
Qed.

Theorem nested_typed_normal_abstraction_iff kn instance arities variables Γ source T raw_output
 (typed:typing Σ Γ source T)
 (normal:nested_abstraction_normal declarations (trans source)) :
 graph(nested_template_body declarations kn instance arities)
   (nt_abstract owner marker u nrec (map Ast.tRel variables) (trans source))(Some raw_output) <->
 squash(∑ output, abstract_nested_constructor Σ owner marker u nrec (map tRel variables) Γ source output *
   (trans output=raw_output)).
Proof.
 split.
 - exact(nested_template_abstraction_typed_sound wfΣ hInj hHeads hNorm view owner marker u nrec
     kn instance arities variables Γ source T raw_output typed).
 - intros [[output [witness erased]]]. subst raw_output.
   change(map Ast.tRel variables) with (map (fun i=>trans(tRel i)) variables).
   rw -map_map. apply nested_normal_abstraction_complete; [|exact normal].
   exact(nested_abstraction_trans _ _ _ _ witness _ typed).
Qed.
End Typed.
