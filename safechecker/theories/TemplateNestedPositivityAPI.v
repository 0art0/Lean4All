(* Distributed under the terms of the MIT license. *)
(** A certified Boolean entry point for nested block positivity. Its explicit
    termination certificate is proof-only and erased by extraction. Constructing
    this certificate from the public checker assumptions is a separate obligation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateNestedPositivity
 TemplateNestedPositivityTotal TemplateNestedPositivityTotalReflection
 TemplateNestedPositivityCorrectness.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Local Open Scope type_scope.

Inductive nested_block_termination_certificate declarations kn rawmd : Prop :=
| certify_nested_block :
 ∥ nested_sources_accessible declarations kn ∥ ->
 ∥ nested_block_accessible declarations kn rawmd ∥ ->
 nested_block_termination_certificate declarations kn rawmd.

Lemma nested_block_domain declarations kn rawmd
 (certificate:nested_block_termination_certificate declarations kn rawmd) :
 defined(template_nested_positive_block declarations kn rawmd).
Proof.
 destruct certificate as [[sources] [fields]].
 destruct(template_nested_block_terminates declarations kn rawmd sources fields)
   as [result [domain computed]]. exact domain.
Qed.
Definition check_template_nested_positive_block declarations kn rawmd
 (certificate:nested_block_termination_certificate declarations kn rawmd) : bool :=
 value(template_nested_positive_block declarations kn rawmd)
   (nested_block_domain declarations kn rawmd certificate).

Lemma check_template_nested_positive_block_executes declarations kn rawmd certificate :
 template_nested_positive_block declarations kn rawmd ↦
   check_template_nested_positive_block declarations kn rawmd certificate.
Proof. apply(proj2(hasdef_equiv _ _ (nested_block_domain declarations kn rawmd certificate))). reflexivity. Qed.

Section SourceCertificate.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (hInj:forall universes,∥ Property1(Σ.1,universes) ∥)
 (hHeads:forall universes,∥ DeclarativeNeutralInjectivity(Σ.1,universes) ∥)
 (hNorm:forall universes,∥ PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn(Σ.1,universes) ∥)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Lemma nested_block_source_certificate kn rawmd
 (normal:nested_declared_sources_normal (Σ:=Σ))
 (accessible:nested_block_accessible declarations kn rawmd) :
 nested_block_termination_certificate declarations kn rawmd.
Proof.
 constructor; apply sq; [|exact accessible].
 intros depth ind u args container body lookup opened.
 exact(nested_opened_sources_accessible wfΣ hInj hHeads hNorm translated normal
   kn depth ind u args container body lookup opened).
Qed.
End SourceCertificate.

Section Soundness.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ) (hInj:forall universes,∥ Property1(Σ.1,universes) ∥)
 (hHeads:forall universes,∥ DeclarativeNeutralInjectivity(Σ.1,universes) ∥)
 (hNorm:forall universes,∥ PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn(Σ.1,universes) ∥)
 (kn:kername) (md:mutual_inductive_body)
 (wfAr:wf(arities_env Σ kn md)) (fresh:lookup_env Σ kn=None)
 (declarations:Ast.Env.global_declarations)
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Theorem check_template_nested_positive_block_sound rawmd certificate
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (arities:map(fun body=>(rawmd.(Ast.Env.ind_npars)+template_assumptions body.(Ast.Env.ind_indices))%nat)
   rawmd.(Ast.Env.ind_bodies)=map ind_realargs md.(ind_bodies))
 (inputs:All2i(fun i raw body=>All2(nested_constructor_input (Σ:=Σ) kn md i)
   raw.(Ast.Env.ind_ctors) body.(ind_ctors)) 0 rawmd.(Ast.Env.ind_bodies) md.(ind_bodies)) :
 check_template_nested_positive_block declarations kn rawmd certificate=true ->
 ∥ Alli(fun i body=>All(fun cd=>nested_positive_constructor Σ kn md i [] cd.(cstr_type))
   body.(ind_ctors)) 0 md.(ind_bodies) ∥.
Proof.
 intro accepted. pose proof(check_template_nested_positive_block_executes declarations kn rawmd certificate) as execution.
 rw accepted in execution.
 exact(template_nested_block_sound wfΣ hInj hHeads hNorm kn md wfAr fresh declarations translated rawmd
   instance bodycount arities inputs execution).
Qed.
End Soundness.
