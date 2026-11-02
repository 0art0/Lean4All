(* Distributed under the terms of the MIT license. *)
(** Typed uniformity compares arguments by conversion, including proof
    irrelevance, instead of reducing them to formal variables. The context is
    required: inference checks both argument types before value comparison.
    Typed abstraction, exhaustive candidate search, and the certified
    declaration API use this interface. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
 PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICPrimitiveFree.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSound PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts
 TemplateConversionBackend TemplateDirectConversionModel TemplateConversionFoundations TemplateDirectKernelEnvironment PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Fixpoint nested_typed_uniform_with
 (run:forall q,partial(template_split_response q)) Γ
 (args parameters:list Ast.term):partial(option bool):=
 match args,parameters with
 | [],[]=>p_ret(Some true)
 | arg::args,expected::parameters=>
   p_bind(infer_template_conversion_with run Γ arg expected)(fun same=>
    match same with
    | Some true=>nested_typed_uniform_with run Γ args parameters
    | _=>p_ret same
    end)
 | _,_=>p_ret(Some false)
 end.

Definition nested_uniform_conversion {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 (Σ:global_env_ext) Γ :=
 All2(fun arg expected=>∑ A,typing Σ Γ arg A * cumulSpec0 typing Σ Γ Conv arg expected A).

Section Correctness.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ){declarations backend}
 (conversion:direct_conversion_contract Σ declarations backend).
Let run:=@template_backend_run declarations(template_universes Σ)backend.
Theorem nested_typed_uniform_total Γ args parameters
 (left:All(fun t=>∑ A,typing Σ Γ t A)args)
 (right:All(fun t=>∑ A,typing Σ Γ t A)parameters):
 exists answer,
 nested_typed_uniform_with run(trans_local Γ)(map trans args)(map trans parameters) ↦ Some answer /\
 (answer=true <-> ∥nested_uniform_conversion Σ Γ args parameters∥).
Proof.
 induction left as[|arg args[A typed]left ih]in parameters,right|-*;
 destruct right as[|expected parameters[B expected_typed]right].
 - exists true. split;[apply hasdef_ret|]. split;intro;[apply sq;constructor|reflexivity].
 - exists false. split;[apply hasdef_ret|]. split;[discriminate|]. intros[impossible]. depelim impossible.
 - exists false. split;[apply hasdef_ret|]. split;[discriminate|]. intros[impossible]. depelim impossible.
 - destruct(annotated_typing_boundary(wfΣ:=valid)typed)as[s sorted].
   destruct(@direct_model_conversion_total cf gc pc pst Σ declarations backend conversion
     Γ arg expected A B s(sq typed)(sq expected_typed)(sq sorted))as[head[computed correct]].
   destruct head.
   + destruct(ih _ right)as[answer[execution complete]]. exists answer. split.
     * cbn[nested_typed_uniform_with map]. eapply hasdef_bind;[exact computed|exact execution].
     * split.
       -- intro accepted. destruct(proj1 correct eq_refl)as[converted].
          destruct(proj1 complete accepted)as[tail]. apply sq. constructor;[exists A;split;assumption|exact tail].
       -- intros[converted]. depelim converted.
          apply complete. apply sq. assumption.
   + exists false. split.
     * cbn[nested_typed_uniform_with map]. eapply hasdef_bind;[exact computed|apply hasdef_ret].
     * split;[discriminate|]. intros[converted]. depelim converted.
       match goal with h:∑ _,_ |- _=>destruct h as[T[_ same]]end.
       assert(false=true)as impossible.
       { apply correct. apply sq. exact(conversion_retype valid same typed). }
       discriminate impossible.
Qed.
End Correctness.

Definition nested_typed_uniform declarations universes Γ args parameters :=
 nested_typed_uniform_with
 (@template_backend_run declarations universes (template_completed_backend declarations universes))
 Γ args parameters.
Theorem nested_kernel_uniform_total
 {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(valid:wf Σ){hretroW:RetroknowledgeWellformed Σ}(assumptions:direct_kernel_assumptions)
 declarations(translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 Γ args parameters
 (left:All(fun t=>∑ A,typing Σ Γ t A)args)
 (right:All(fun t=>∑ A,typing Σ Γ t A)parameters):
 exists answer,
 nested_typed_uniform declarations(template_universes Σ)(trans_local Γ)
   (map trans args)(map trans parameters) ↦ Some answer /\
 (answer=true <-> ∥nested_uniform_conversion Σ Γ args parameters∥).
Proof.
 destruct(kernel_injectivity assumptions Σ valid)as[injectivity].
 destruct(kernel_normalization assumptions Σ valid)as[normalization].
 destruct(kernel_comparison assumptions Σ valid)as[comparison].
 exact(nested_typed_uniform_total valid
   (completed_direct_conversion_contract valid injectivity (comparison_neutral_injectivity comparison) normalization comparison declarations translated)
   Γ args parameters left right).
Qed.

(** At the value-comparison stage an SProp argument is never unfolded. This
    equation is uniform in both proof bodies, even if their head reduction
    would diverge. Type agreement is checked by the enclosing inference-mode
    comparison before it reaches this stage. *)
Lemma nested_sprop_value_body declarations universes Γ A Δ B t u:
 TemplateSplit.compare_step declarations universes Γ A sSProp Δ B sSProp t u=
 o_ret(Some true).
Proof. unfold TemplateSplit.compare_step. destruct(template_partial_shortcut t u);reflexivity. Qed.
Theorem nested_sprop_value_execution declarations universes Γ A Δ B t u:
 template_split_run declarations universes(split_compare Γ A sSProp Δ B sSProp t u) ↦ Some true.
Proof.
 apply template_split_graph_value,orec_returns_graph.
 cbn[TemplateSplit.step]. rw nested_sprop_value_body. constructor.
Qed.
