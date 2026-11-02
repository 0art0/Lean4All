From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
(* Distributed under the terms of the MIT license. *)
(** Recover the typed canonical inputs and formation callback for the nested
    checker from the existing direct constructor checks. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityTypedExhaustive TemplateNestedPositivityTypedCorrectness TemplateDirectKernelEnvironment
 TemplateConversionFoundations TemplateNestedPositivity TemplateNestedPositivityRawSoundness
 TemplateDirectBlockPositivity TemplateDirectBlockConstructors TemplateDirectConstructorCheck
 TemplateDirectInductiveSorts TemplateIndCheck PCUICConstructorType PCUICTelescopeType PCUICNestedPositivityConstructorShape
 TemplateNestedInductiveCheck TemplateNestedPositivityLinks.
From Partial Require Import Util Partial.
Import TemplateConversionEnvironment.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Lemma direct_nested_constructor_evidence_list {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect}
 (Σ:global_env_ext) kn md i body raws datas (wfAr:wf(arities_env Σ kn md))
 (relevant:isSortRel body.(ind_sort) body.(ind_relevance))
 (evidence:All2 (direct_constructor_evidence (arities_env Σ kn md) kn #|md.(ind_bodies)| i
   (abstract_ind_instance md) md.(ind_params) body.(ind_indices) body.(ind_sort)) raws datas) :
 ∑ cds,
   All2 (nested_typed_constructor_input (Σ:=Σ) kn md i) (map direct_constructor_checked datas) cds *
   All2 (direct_constructor_encoding kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md)) cds datas *
   (All (fun cd=>positive_constructor Σ kn md i cd.(cstr_type)) cds ->
     on_constructors (lift_typing typing) Σ kn md i body body.(ind_indices) cds
       (map (fun cd=>assumption_sorts cd.(cstr_args)) cds)) *
   All2 (constructor_readback kn #|md.(ind_bodies)| md.(ind_params) (abstract_ind_instance md)) raws cds.
Proof.
 induction evidence as [|raw data raws datas head tail [cds [[[inputs encoded] formed] readback]]].
 - exists []. repeat split; constructor.
 - exists(constructor_source _ _ _ _ _ _ _ _ _ _ head::cds). repeat split.
   + constructor; [|exact inputs]. split; [split|].
     * eexists. exact(constructor_source_typing _ _ _ _ _ _ _ _ _ _ head).
     * exact(constructor_source_erasure _ _ _ _ _ _ _ _ _ _ head).
     * rw (constructor_source_shape _ _ _ _ _ _ _ _ _ _ head).
       unfold cstr_canonical. apply nested_constructor_telescope_products,
         nested_constructor_telescope_products,nct_conclusion.
   + constructor; [apply direct_constructor_encoding_evidence|exact encoded].
   + intro positive. constructor.
     * exact(direct_evidence_on_nested_constructor Σ kn md #|md.(ind_bodies)| i body raw data wfAr head relevant (All_hd positive)).
     * exact(formed(All_tl positive)).
   + constructor; [exact(constructor_source_readback _ _ _ _ _ _ _ _ _ _ head)|exact readback].
Qed.

Theorem template_nested_checked_constructors_sound
 {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ} (kernel:direct_kernel_assumptions)
 kn md (wfAr:wf(arities_env Σ kn md)) (fresh:lookup_env Σ kn=None)
 declarations (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (positivity:nested_positivity_check) (sound:nested_positivity_sound positivity)
 rawmd i body raws datas
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (relevant:isSortRel body.(ind_sort) body.(ind_relevance))
 (evidence:All2 (direct_constructor_evidence (arities_env Σ kn md) kn #|md.(ind_bodies)| i
   (abstract_ind_instance md) md.(ind_params) body.(ind_indices) body.(ind_sort)) raws datas)
 (execution:positivity declarations (nested_positivity_environment_of Σ.1) kn rawmd
    (map ind_realargs md.(ind_bodies)) i (map direct_constructor_checked datas) ↦ true) :
 ∥ ∑ cds,
   on_constructors (lift_typing typing) Σ kn md i body body.(ind_indices) cds
      (map(fun cd=>assumption_sorts cd.(cstr_args)) cds) *
   All2 (direct_constructor_encoding kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md)) cds datas *
   All2 (constructor_readback kn #|md.(ind_bodies)| md.(ind_params) (abstract_ind_instance md)) raws cds ∥.
Proof.
 destruct(direct_nested_constructor_evidence_list Σ kn md i body raws datas wfAr relevant evidence)
   as [cds [[[inputs encoded] formed] readback]].
 destruct(sound Σ wfΣ hretroW kernel kn md wfAr fresh declarations translated
   rawmd i _ _ instance bodycount inputs execution) as [positive].
 apply sq. exists cds. repeat split; try assumption. exact(formed positive).
Qed.
