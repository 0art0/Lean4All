From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
(* Distributed under the terms of the MIT license. *)
(** Accepted typed exhaustive executions imply the comparison-based Common
    positivity judgment in the completed prefix. The Boolean entry point retains
    an explicit domain proof. This is the judgment used by constructor
    well-formedness; general termination remains a separate obligation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PartialFixpoint TemplateConversion TemplateConversionFoundations
 TemplateNestedPositivity TemplateNestedPositivityRawSoundness TemplateNestedPositivityTypedFieldInterpretation
 TemplateNestedPositivityTypedRawSoundness TemplateNestedPositivityTypedExhaustive TemplateDirectKernelEnvironment
 TemplateNestedPositivityFieldReadback TemplateDirectBlockConstructors TemplateBlockReadback TemplateConstructorReadback
 PCUICNestedPositivityInitialSignature PCUICNestedPositivitySaturation PCUICNestedPositivityConstructorShape.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Definition check_template_nested_typed_positive_block declarations constraints kn rawmd
 (domain:defined(template_nested_typed_positive_block declarations constraints kn rawmd)) : bool :=
 value(template_nested_typed_positive_block declarations constraints kn rawmd)domain.
Lemma check_template_nested_typed_positive_block_executes declarations constraints kn rawmd domain :
 template_nested_typed_positive_block declarations constraints kn rawmd ↦
   check_template_nested_typed_positive_block declarations constraints kn rawmd domain.
Proof. apply(proj2(hasdef_equiv _ _ domain)). reflexivity. Qed.

Section Correctness.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ} (kernel:direct_kernel_assumptions)
 (kn:kername) (md:mutual_inductive_body)
 (wfAr:wf(arities_env Σ kn md)) (fresh:lookup_env Σ kn=None)
 (declarations:Ast.Env.global_declarations)
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Theorem template_nested_typed_argument_sound Γ t T
 (typed:typing (arities_env Σ kn md) Γ t T)
 (execution:template_nested_typed_exhaustive declarations(nested_positivity_environment_of Σ.1)kn (abstract_ind_instance md)
   (map ind_realargs md.(ind_bodies))(nt_argument [] None (nested_rec_flags Σ Γ) #|Γ| (trans t)) ↦ true) :
 ∥ comparison_positive_argument (cumulSpec0 typing) Σ kn md [] Γ t ∥.
Proof.
 apply (proj2(computational_pfix_graph_iff _ _ _)) in execution.
 destruct(nested_typed_exhaustive_argument_raw_sound _ _ _ _ _ _ _ _ _ _ execution) as [checked].
 exact(nested_typed_raw_argument_reflect wfΣ kernel declarations translated kn md _ _ _ _ checked
   Γ t _ eq_refl eq_refl eq_refl (subject_closed (wfΣ:=wfAr) typed)
   (nested_typed_head_saturated wfAr typed)
   (nested_arities_symbolic_signature wfΣ kn md wfAr fresh) All_nil).
Qed.
Theorem template_nested_typed_constructor_sound i t T
 (typed:typing (arities_env Σ kn md) [] t T)
 (shape:nested_constructor_telescope(mkInd kn i) t)
 (execution:template_nested_typed_exhaustive declarations(nested_positivity_environment_of Σ.1)kn (abstract_ind_instance md)
   (map ind_realargs md.(ind_bodies))(nt_constructor [] None [] 0 (mkInd kn i) (abstract_ind_instance md) false (trans t)) ↦ true) :
 ∥ comparison_positive_constructor (cumulSpec0 typing) Σ kn md i [] t ∥.
Proof.
 apply (proj2(computational_pfix_graph_iff _ _ _)) in execution.
 destruct(nested_typed_exhaustive_constructor_raw_sound _ _ _ _ _ _ _ _ _ _ _ _ _ execution) as [checked].
 exact(nested_typed_raw_constructor_reflect wfΣ kernel declarations translated kn md i _ _ _ _ _ _ _ checked
   eq_refl eq_refl eq_refl eq_refl [] t _ eq_refl eq_refl eq_refl (subject_closed (wfΣ:=wfAr) typed)
   (nested_typed_head_saturated wfAr typed)
   (nested_arities_symbolic_signature wfΣ kn md wfAr fresh) shape).
Qed.
Definition nested_typed_constructor_input i (raw:Ast.Env.constructor_body) (cd:constructor_body) : Type :=
 (∑ T, typing (arities_env Σ kn md) [] cd.(cstr_type) T) *
 (trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)|
    (abstract_ind_instance md) cd=raw) *
 nested_constructor_telescope(mkInd kn i) cd.(cstr_type).
Theorem template_nested_typed_constructors_sound rawmd i rawconstructors constructors
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2 (nested_typed_constructor_input i) rawconstructors constructors)
 (execution:nested_typed_exhaustive_check_constructors declarations(nested_positivity_environment_of Σ.1)kn rawmd
   (map ind_realargs md.(ind_bodies)) i rawconstructors ↦ true) :
 ∥ All (fun cd=>comparison_positive_constructor (cumulSpec0 typing) Σ kn md i [] cd.(cstr_type)) constructors ∥.
Proof.
 induction inputs as [|raw cd raws cds [[typed encoded] shape] inputs ih].
 - apply sq. constructor.
 - apply nested_partial_bind_inv in execution as [[|] [head tail]].
   + destruct(ih tail) as [rest]. destruct typed as [T typed].
     cbn in head. rw instance bodycount -encoded in head.
     destruct(translated_constructor_naming kn #|md.(ind_bodies)| #|md.(ind_params)|
       (abstract_ind_instance md) cd) as [args [indices erased]]. rw erased in head.
     destruct(template_nested_typed_constructor_sound i _ _ typed shape head) as [positive].
     apply sq. now constructor.
   + destruct tail as [defined impossible]. discriminate(impossible defined).
Qed.
Theorem template_nested_typed_bodies_sound rawmd start rawbodies bodies
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2i (fun i raw body=>All2 (nested_typed_constructor_input i)
   raw.(Ast.Env.ind_ctors) body.(ind_ctors)) start rawbodies bodies)
 (execution:nested_typed_exhaustive_check_bodies declarations(nested_positivity_environment_of Σ.1)kn rawmd
   (map ind_realargs md.(ind_bodies)) start rawbodies ↦ true) :
 ∥ Alli (fun i body=>All (fun cd=>comparison_positive_constructor (cumulSpec0 typing) Σ kn md i [] cd.(cstr_type))
   body.(ind_ctors)) start bodies ∥.
Proof.
 induction inputs as [|start raw body raws bodies head inputs ih].
 - apply sq. constructor.
 - apply nested_partial_bind_inv in execution as [[|] [first tail]].
   + destruct(ih tail) as [rest].
     destruct(template_nested_typed_constructors_sound rawmd start _ _ instance bodycount head first) as [positive].
     apply sq. now constructor.
   + destruct tail as [defined impossible]. discriminate(impossible defined).
Qed.
Theorem template_nested_typed_block_sound rawmd
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (arities:map (fun body=>(rawmd.(Ast.Env.ind_npars)+template_assumptions body.(Ast.Env.ind_indices))%nat)
    rawmd.(Ast.Env.ind_bodies)=map ind_realargs md.(ind_bodies))
 (inputs:All2i (fun i raw body=>All2 (nested_typed_constructor_input i)
   raw.(Ast.Env.ind_ctors) body.(ind_ctors)) 0 rawmd.(Ast.Env.ind_bodies) md.(ind_bodies))
 (execution:template_nested_typed_positive_block declarations(nested_positivity_environment_of Σ.1)kn rawmd ↦ true) :
 ∥ Alli (fun i body=>All (fun cd=>comparison_positive_constructor (cumulSpec0 typing) Σ kn md i [] cd.(cstr_type))
   body.(ind_ctors)) 0 md.(ind_bodies) ∥.
Proof.
 unfold template_nested_typed_positive_block in execution. rw arities in execution.
 eapply template_nested_typed_bodies_sound; eassumption.
Qed.
Theorem check_template_nested_typed_positive_block_sound rawmd domain
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (arities:map(fun body=>(rawmd.(Ast.Env.ind_npars)+template_assumptions body.(Ast.Env.ind_indices))%nat)
   rawmd.(Ast.Env.ind_bodies)=map ind_realargs md.(ind_bodies))
 (inputs:All2i(fun i raw body=>All2(nested_typed_constructor_input i)
   raw.(Ast.Env.ind_ctors) body.(ind_ctors)) 0 rawmd.(Ast.Env.ind_bodies) md.(ind_bodies)) :
 check_template_nested_typed_positive_block declarations(nested_positivity_environment_of Σ.1)kn rawmd domain=true ->
 ∥ Alli(fun i body=>All(fun cd=>comparison_positive_constructor (cumulSpec0 typing) Σ kn md i [] cd.(cstr_type))
   body.(ind_ctors)) 0 md.(ind_bodies) ∥.
Proof.
 intro accepted.
 pose proof(check_template_nested_typed_positive_block_executes declarations(nested_positivity_environment_of Σ.1)kn rawmd domain)as execution.
 rw accepted in execution. eapply template_nested_typed_block_sound; eassumption.
Qed.
End Correctness.
