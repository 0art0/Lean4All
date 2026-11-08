(* Distributed under the terms of the MIT license. *)
(** Certified Boolean entry points for exhaustive nested positivity. Any proof
    of definedness suffices for exact acceptance/rejection correctness; the older
    source/inspection certificate remains a convenient way to supply it.
    General definedness under the existing kernel contract is still separate. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateNestedPositivity
 TemplateNestedPositivityTotal TemplateNestedPositivityTotalReflection
 TemplateNestedPositivityCorrectness TemplateNestedPositivityAPI TemplateNestedPositivityExhaustive
 TemplateNestedPositivityExhaustiveTotal TemplateNestedPositivityExhaustiveCorrectness TemplateNestedPositivityExhaustiveCompleteness TemplateNestedPositivityExecutionCompleteness TemplateNestedPositivityFixfree.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Local Open Scope type_scope.

Definition check_template_nested_exhaustive_defined_block declarations kn rawmd
 (terminates:defined(template_nested_exhaustive_block declarations kn rawmd)):bool:=
 value(template_nested_exhaustive_block declarations kn rawmd)terminates.
Lemma check_template_nested_exhaustive_defined_block_executes declarations kn rawmd terminates:
 template_nested_exhaustive_block declarations kn rawmd ↦
 check_template_nested_exhaustive_defined_block declarations kn rawmd terminates.
Proof. apply(proj2(hasdef_equiv _ _ terminates)). reflexivity. Qed.

Lemma nested_exhaustive_block_domain declarations kn rawmd
 (certificate:nested_block_termination_certificate declarations kn rawmd) :
 defined(template_nested_exhaustive_block declarations kn rawmd).
Proof.
 destruct certificate as [[sources] [fields]].
 destruct(template_nested_exhaustive_block_terminates declarations kn rawmd sources fields)
   as [result [domain computed]]. exact domain.
Qed.
Definition check_template_nested_exhaustive_block declarations kn rawmd
 (certificate:nested_block_termination_certificate declarations kn rawmd) : bool :=
 value(template_nested_exhaustive_block declarations kn rawmd)
   (nested_exhaustive_block_domain declarations kn rawmd certificate).

Lemma check_template_nested_exhaustive_block_executes declarations kn rawmd certificate :
 template_nested_exhaustive_block declarations kn rawmd ↦
   check_template_nested_exhaustive_block declarations kn rawmd certificate.
Proof. apply(proj2(hasdef_equiv _ _ (nested_exhaustive_block_domain declarations kn rawmd certificate))). reflexivity. Qed.



Section Soundness.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (hInj:forall universes,∥ Property1(Σ.1,universes) ∥)
 (hHeads:forall universes,∥ DeclarativeNeutralInjectivity(Σ.1,universes) ∥)
 (hNorm:forall universes,∥ PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn(Σ.1,universes) ∥)
 (kn:kername) (md:mutual_inductive_body)
 (wfAr:wf(arities_env Σ kn md)) (fresh:lookup_env Σ kn=None)
 (declarations:Ast.Env.global_declarations)
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Theorem check_template_nested_exhaustive_block_sound rawmd certificate
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (arities:map(fun body=>(rawmd.(Ast.Env.ind_npars)+template_assumptions body.(Ast.Env.ind_indices))%nat)
   rawmd.(Ast.Env.ind_bodies)=map ind_realargs md.(ind_bodies))
 (inputs:All2i(fun i raw body=>All2(nested_constructor_input (Σ:=Σ) kn md i)
   raw.(Ast.Env.ind_ctors) body.(ind_ctors)) 0 rawmd.(Ast.Env.ind_bodies) md.(ind_bodies)) :
 check_template_nested_exhaustive_block declarations kn rawmd certificate=true ->
 ∥ Alli(fun i body=>All(fun cd=>nested_positive_constructor Σ kn md i [] cd.(cstr_type))
   body.(ind_ctors)) 0 md.(ind_bodies) ∥.
Proof.
 intro accepted. pose proof(check_template_nested_exhaustive_block_executes declarations kn rawmd certificate) as execution.
 rw accepted in execution.
 exact(template_nested_exhaustive_block_sound wfΣ hInj hHeads hNorm kn md wfAr fresh declarations translated rawmd
   instance bodycount arities inputs execution).
Qed.
Theorem check_template_nested_exhaustive_defined_block_correct rawmd terminates
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (arities:map(fun body=>(rawmd.(Ast.Env.ind_npars)+template_assumptions body.(Ast.Env.ind_indices))%nat)
   rawmd.(Ast.Env.ind_bodies)=map ind_realargs md.(ind_bodies))
 (inputs:All2i(fun i raw body=>All2(nested_constructor_input (Σ:=Σ) kn md i)
   raw.(Ast.Env.ind_ctors) body.(ind_ctors)) 0 rawmd.(Ast.Env.ind_bodies) md.(ind_bodies)) :
 (check_template_nested_exhaustive_defined_block declarations kn rawmd terminates=true ->
  ∥ Alli(fun i body=>All(fun cd=>nested_positive_constructor Σ kn md i [] cd.(cstr_type))
    body.(ind_ctors)) 0 md.(ind_bodies) ∥) /\ (∥ Alli(fun i body=>All(fun cd=>nested_fixfree_constructor Σ kn md declarations i [] cd.(cstr_type))
    body.(ind_ctors)) 0 md.(ind_bodies) ∥ ->
  check_template_nested_exhaustive_defined_block declarations kn rawmd terminates=true).
Proof.
 eapply nested_executed_block_correct;try eassumption.
 apply check_template_nested_exhaustive_defined_block_executes.
Qed.
Theorem check_template_nested_exhaustive_block_correct rawmd certificate
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (arities:map(fun body=>(rawmd.(Ast.Env.ind_npars)+template_assumptions body.(Ast.Env.ind_indices))%nat)
   rawmd.(Ast.Env.ind_bodies)=map ind_realargs md.(ind_bodies))
 (inputs:All2i(fun i raw body=>All2(nested_constructor_input (Σ:=Σ) kn md i)
   raw.(Ast.Env.ind_ctors) body.(ind_ctors)) 0 rawmd.(Ast.Env.ind_bodies) md.(ind_bodies)) :
 (check_template_nested_exhaustive_block declarations kn rawmd certificate=true ->
  ∥ Alli(fun i body=>All(fun cd=>nested_positive_constructor Σ kn md i [] cd.(cstr_type))
    body.(ind_ctors)) 0 md.(ind_bodies) ∥) /\ (∥ Alli(fun i body=>All(fun cd=>nested_fixfree_constructor Σ kn md declarations i [] cd.(cstr_type))
    body.(ind_ctors)) 0 md.(ind_bodies) ∥ ->
  check_template_nested_exhaustive_block declarations kn rawmd certificate=true).
Proof.
 eapply nested_executed_block_correct;try eassumption.
 apply check_template_nested_exhaustive_block_executes.
Qed.
End Soundness.
