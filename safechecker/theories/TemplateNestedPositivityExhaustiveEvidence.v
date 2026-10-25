(* Distributed under the terms of the MIT license. *)
(** Recover the typed canonical inputs and formation callback for the nested
    checker from the existing direct constructor checks. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityCorrectness
 TemplateConversionFoundations TemplateNestedPositivity TemplateNestedPositivityRawSoundness
 TemplateDirectBlockPositivity TemplateDirectBlockConstructors TemplateDirectConstructorCheck
 TemplateDirectInductiveSorts TemplateIndCheck PCUICConstructorType PCUICTelescopeType PCUICNestedPositivityConstructorShape.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityEvidence TemplateNestedPositivityExhaustive TemplateNestedPositivityExhaustiveCorrectness.
From Partial Require Import Util Partial.
Import TemplateConversionEnvironment.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Theorem template_nested_exhaustive_checked_constructors_sound
 {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (hInj:forall universes,∥ Property1(Σ.1,universes) ∥)
 kn md (wfAr:wf(arities_env Σ kn md)) (fresh:lookup_env Σ kn=None)
 declarations (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 rawmd i body raws datas
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (relevant:isSortRel body.(ind_sort) body.(ind_relevance))
 (evidence:All2 (direct_constructor_evidence (arities_env Σ kn md) kn #|md.(ind_bodies)| i
   (abstract_ind_instance md) md.(ind_params) body.(ind_indices) body.(ind_sort)) raws datas)
 (execution:nested_exhaustive_check_constructors declarations kn rawmd
    (map ind_realargs md.(ind_bodies)) i (map direct_constructor_checked datas) ↦ true) :
 ∥ ∑ cds,
   on_constructors (lift_typing typing) Σ kn md i body body.(ind_indices) cds
      (map(fun cd=>assumption_sorts cd.(cstr_args)) cds) *
   All2 (direct_constructor_encoding kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md)) cds datas *
   All2 (constructor_readback kn #|md.(ind_bodies)| md.(ind_params) (abstract_ind_instance md)) raws cds ∥.
Proof.
 destruct(direct_nested_constructor_evidence_list Σ kn md i body raws datas wfAr relevant evidence)
   as [cds [[[inputs encoded] formed] readback]].
 destruct(template_nested_exhaustive_constructors_sound wfΣ hInj kn md wfAr fresh declarations translated
   rawmd i _ _ instance bodycount inputs execution) as [positive].
 apply sq. exists cds. repeat split; try assumption. exact(formed positive).
Qed.
