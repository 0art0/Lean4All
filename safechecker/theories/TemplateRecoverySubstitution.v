(* Distributed under the terms of the MIT license. *)
(** Occurrence preservation for arbitrary recovered bodies after substitution. *)
From MetaRocq.Utils Require Import utils MRPred.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICLiftSubst PCUICClosed PCUICOnFreeVars.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.SafeChecker Require Import PCUICFreshAbsence PCUICPositivityAnnotations
  PCUICSubstitutionSupport TemplateRecoveryVariables TemplateRecoveryOccurrence
  TemplateAnnotationSearch TemplateMetadataCompleteness TemplateGlobalApplicationCompleteness.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section Bodies.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (kn : kername) (block : mutual_inductive_body)
  (prefix_wf : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
  (settings : validation_settings (arities_env Σ kn block)).
Local Abbreviation Ψ := (arities_env Σ kn block).
Local Abbreviation search := (infer_template (sq settings.(validation_environment))
  (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
  (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
 settings.(validation_guard)).

End Bodies.
