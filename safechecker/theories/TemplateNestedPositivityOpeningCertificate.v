(* Distributed under the terms of the MIT license. *)
(** Checked constructor inputs initialize the represented inspection invariant.
    The existing kernel resources discharge every local computation obligation
    in either sort mode. In Prop mode they also discharge source-helper
    normalization. Opening-frontier accessibility alone
    therefore constructs the existing termination certificate and exhaustive
    block domain. It remains an explicit proof obligation, not an added kernel
    assumption or a claim that all checked inputs have finite opening paths. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateConversionEnvironmentModel
 TemplateNestedPositivityRepresentedInspection TemplateNestedPositivityRepresentedComputation
 TemplateNestedPositivitySymbolicComputation TemplateNestedPositivityOpeningTermination
 TemplateNestedPositivityTotal TemplateNestedPositivityAbstractionReflection TemplateNestedPositivityCorrectness TemplateBlockReadback TemplateIndCheck
 TemplateNestedPositivity TemplateNestedPositivityPropNormalization TemplateNestedPositivityAPI
 TemplateNestedPositivityExhaustive TemplateNestedPositivityExhaustiveAPI TemplateDirectKernelEnvironment.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Program.Equality.
From Equations Require Import Equations.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Definition nested_constructor_request kn(rawmd:Ast.Env.mutual_inductive_body)i(raw:Ast.Env.constructor_body):=
 nt_constructor [] 0(mkInd kn i)(nested_template_instance rawmd)false
  (name_inductive_block kn #|rawmd.(Ast.Env.ind_bodies)| 0(nested_template_instance rawmd)raw.(Ast.Env.cstr_type)).
Definition nested_block_openings_accessible declarations kn(rawmd:Ast.Env.mutual_inductive_body):Type:=
 Alli(fun i body=>All(fun raw=>Acc(nested_opening_frontier declarations kn)
  (nested_constructor_request kn rawmd i raw))body.(Ast.Env.ind_ctors))0 rawmd.(Ast.Env.ind_bodies).
Section Certificate.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (kn:kername)(md:mutual_inductive_body)(wfAr:wf(arities_env Σ kn md))(fresh:lookup_env Σ kn=None)
 (assumptions:direct_kernel_assumptions).
Lemma nested_checked_constructor_represented rawmd i raw cd
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (input:nested_constructor_input(Σ:=Σ)kn md i raw cd):
 nested_represented_inspection Σ kn md(nested_constructor_request kn rawmd i raw).
Proof.
 destruct input as[[[T typed]encoded]shape].
 unfold nested_constructor_request. rw instance bodycount -encoded.
 destruct(translated_constructor_naming kn #|md.(ind_bodies)| #|md.(ind_params)|
  (abstract_ind_instance md)cd)as[args[indices erased]]. rw erased.
 eapply nested_typed_initial_inspection;
 [exact wfΣ|exact wfAr|exact fresh|reflexivity|exact typed|reflexivity|reflexivity].
Qed.
Lemma nested_checked_constructor_local rawmd i raw cd
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (input:nested_constructor_input(Σ:=Σ)kn md i raw cd):
 Acc(nested_computation_descent declarations kn)(nested_constructor_request kn rawmd i raw).
Proof.
 destruct input as[[[T typed]encoded]shape].
 unfold nested_constructor_request. rw instance bodycount -encoded.
 destruct(translated_constructor_naming kn #|md.(ind_bodies)| #|md.(ind_params)|
  (abstract_ind_instance md)cd)as[args[indices erased]]. rw erased.
 eapply nested_typed_constructor_inspection_local;
 [exact wfΣ|exact translated|exact wfAr|exact assumptions|exact fresh|exact shape|exact typed|reflexivity|reflexivity].
Qed.
Theorem nested_checked_constructor_opening_local_normalization rawmd i raw cd
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (input:nested_constructor_input(Σ:=Σ)kn md i raw cd):
 nested_opening_local_normalization declarations kn(nested_constructor_request kn rawmd i raw).
Proof.
 eapply nested_represented_opening_normalization_from_root;
 [exact wfΣ|exact translated|exact wfAr|exact assumptions| |].
 - exact(nested_checked_constructor_represented rawmd i raw cd instance bodycount input).
 - exact(nested_checked_constructor_local rawmd i raw cd instance bodycount input).
Qed.
Lemma nested_checked_constructors_opening_accessibility rawmd i raws constructors
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2(nested_constructor_input(Σ:=Σ)kn md i)raws constructors)
 (openings:All(fun raw=>Acc(nested_opening_frontier declarations kn)(nested_constructor_request kn rawmd i raw))raws):
 All(fun raw=>Acc(nested_inspection_descent declarations kn)(nested_constructor_request kn rawmd i raw))raws.
Proof.
 induction inputs as[|raw cd raws cds input inputs ih].
 - constructor.
 - destruct(nested_all_uncons openings)as[head tail]. constructor;[|exact(ih tail)].
   apply(proj2(nested_represented_inspection_opening_iff_from_root wfΣ translated kn md wfAr assumptions
    (nested_constructor_request kn rawmd i raw)
    (nested_checked_constructor_represented rawmd i raw cd instance bodycount input)
    (nested_checked_constructor_local rawmd i raw cd instance bodycount input))). exact head.
Qed.
Lemma nested_checked_bodies_opening_accessibility rawmd start raws bodies
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2i(fun i raw body=>All2(nested_constructor_input(Σ:=Σ)kn md i)
  raw.(Ast.Env.ind_ctors)body.(ind_ctors))start raws bodies)
 (openings:Alli(fun i body=>All(fun raw=>Acc(nested_opening_frontier declarations kn)
  (nested_constructor_request kn rawmd i raw))body.(Ast.Env.ind_ctors))start raws):
 Alli(fun i body=>All(fun raw=>Acc(nested_inspection_descent declarations kn)
  (nested_constructor_request kn rawmd i raw))body.(Ast.Env.ind_ctors))start raws.
Proof.
 induction inputs as[|start raw body raws bodies head inputs ih].
 - constructor.
 - dependent destruction openings. constructor.
   + eapply nested_checked_constructors_opening_accessibility;eassumption.
   + eapply ih;eassumption.
Qed.
Context(prop_mode:use_sprop=false).
Theorem nested_checked_block_opening_certificate rawmd
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2i(fun i raw body=>All2(nested_constructor_input(Σ:=Σ)kn md i)
  raw.(Ast.Env.ind_ctors)body.(ind_ctors))0 rawmd.(Ast.Env.ind_bodies)md.(ind_bodies))
 (openings:nested_block_openings_accessible declarations kn rawmd):
 nested_block_termination_certificate declarations kn rawmd.
Proof.
 apply(nested_prop_block_certificate assumptions prop_mode wfΣ translated).
 eapply nested_checked_bodies_opening_accessibility;eassumption.
Qed.
Corollary nested_checked_block_opening_domain rawmd
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2i(fun i raw body=>All2(nested_constructor_input(Σ:=Σ)kn md i)
  raw.(Ast.Env.ind_ctors)body.(ind_ctors))0 rawmd.(Ast.Env.ind_bodies)md.(ind_bodies))
 (openings:nested_block_openings_accessible declarations kn rawmd):
 defined(template_nested_exhaustive_block declarations kn rawmd).
Proof.
 apply nested_exhaustive_block_domain.
 eapply nested_checked_block_opening_certificate;eassumption.
Qed.
End Certificate.
