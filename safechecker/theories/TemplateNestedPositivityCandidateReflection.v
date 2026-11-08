(* Distributed under the terms of the MIT license. *)
(** Exact finite abstraction candidates for typed PCUIC sources. The existing
    Prop-mode normalization contract supplies source accessibility; sources
    may contain reducible children. Candidate membership characterizes the
    annotated abstraction relation with exact output erasure. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateConversionEnvironmentModel
 TemplateNestedPositivityAbstractionCandidates TemplateNestedPositivityAbstractionTotal TemplateNestedPositivityAbstractionReflection
 TemplateNestedPositivityAbstractionSimulation TemplateNestedPositivityNormalization
 PCUICNestedPositivitySourceNormalization PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Typed.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:Property1 Σ)(hHeads:DeclarativeNeutralInjectivity Σ)
 (hNorm:TypingCertificates.DeepNormalizationIn Σ)
 {declarations:Ast.Env.global_declarations}(view:template_environment_view Σ declarations).
Theorem nested_typed_candidates_iff kn instance arities owner marker u nrec variables Γ t T results
 (typed:typing Σ Γ t T)
 (execution:nested_abstraction_candidates declarations kn instance arities owner marker u nrec
   (map Ast.tRel variables)(trans t) ↦ results) output :
 In output results <->
 ∥∑ abstracted,abstract_nested_constructor Σ owner marker u nrec(map tRel variables)Γ t abstracted *
    (trans abstracted=output)∥.
Proof.
 pose proof(proj2(computational_pfix_graph_iff _ _ _)execution)as graph_exec.
 split.
 - intro member. destruct(proj1(nested_abstraction_candidates_iff declarations kn instance arities owner marker u nrec
     _ _ _ graph_exec output)member)as[raw].
   eapply nested_raw_abstraction_reflect;
     [exact wfΣ|exact hInj|exact hHeads|exact hNorm|exact view|exact raw|reflexivity|exact typed|reflexivity].
 - intros[[abstracted [abstraction erased]]].
   apply(proj2(nested_abstraction_candidates_iff declarations kn instance arities owner marker u nrec
     _ _ _ graph_exec output)).
   pose proof(nested_abstraction_trans wfΣ hInj hHeads hNorm view owner marker u nrec _ _ _ _ abstraction _ typed)as raw.
   rw map_map in raw. cbn[trans]in raw. rw erased in raw. exact(sq raw).
Qed.
Context(hCompare:DeclarativeComparisonInjectivity Σ)
 (prop_mode:use_sprop=false).
Theorem nested_typed_prop_candidates_correct kn instance arities owner marker u nrec variables Γ t T
 (typed:typing Σ Γ t T) :
 exists results,nested_abstraction_candidates declarations kn instance arities owner marker u nrec
   (map Ast.tRel variables)(trans t) ↦ results /\
 forall output,In output results <->
 ∥∑ abstracted,abstract_nested_constructor Σ owner marker u nrec(map tRel variables)Γ t abstracted *
    (trans abstracted=output)∥.
Proof.
 assert(accessible:Acc(nested_abstraction_descent declarations)(trans t)).
 { eapply nested_source_accessibility_trans; [exact wfΣ|exact hInj|exact hHeads|exact hNorm|exact view| |exact typed].
   exact(nested_typed_prop_source_accessible wfΣ hInj hHeads hNorm hCompare prop_mode _ _ _ typed). }
 destruct(nested_abstraction_candidates_correct declarations kn instance arities owner marker u nrec
   (map Ast.tRel variables)(trans t)accessible)as[results [execution complete]].
 exists results. split; [exact execution|]. intro output.
 eapply nested_typed_candidates_iff; eassumption.
Qed.
End Typed.
