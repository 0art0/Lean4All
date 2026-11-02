From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
(* Distributed under the terms of the MIT license. *)
(** Typed generic block executions produce the comparison-based generic
    certificate, preserving residual parameter quantification at every opening.
    Generated declaration typing and model interpretation are separate. *)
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
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityTypedGeneric
 TemplateNestedPositivityTypedGenericSoundness TemplateDirectInductiveAssembly
 TemplateNestedPositivityInstantiation.
From MetaRocq.SetModel Require Import NestedGenericPositivity NestedGenericExpansion
 NestedTypedGenericReflection.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Correctness.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 {Σ:global_env_ext} (wfΣ:wf Σ){hretroW:RetroknowledgeWellformed Σ} (kernel:direct_kernel_assumptions)
 (kn:kername) (md:mutual_inductive_body)
 (wfAr:wf(arities_env Σ kn md)) (fresh:lookup_env Σ kn=None)
 (declarations:Ast.Env.global_declarations)
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations).
Theorem template_nested_typed_generic_argument_sound Γ t T
 (typed:typing (arities_env Σ kn md) Γ t T)
 (execution:template_nested_typed_generic declarations(nested_positivity_environment_of Σ.1)kn (abstract_ind_instance md)
   (map ind_realargs md.(ind_bodies))(nt_argument [] #|Γ| (trans t)) ↦ true) :
 ∥ typed_generic_positive_argument Σ kn md [] Γ t ∥.
Proof.
 apply (proj2(computational_pfix_graph_iff _ _ _)) in execution.
 destruct(nested_typed_generic_argument_raw_sound _ _ _ _ _ _ _ _ execution) as [checked].
 exact(nested_typed_generic_argument_reflect wfΣ kernel declarations translated kn md _ _ _ checked
   Γ t _ eq_refl eq_refl (subject_closed (wfΣ:=wfAr) typed)
   (nested_typed_head_saturated wfAr typed)
   (nested_arities_symbolic_signature wfΣ kn md wfAr fresh) All_nil).
Qed.
Theorem template_nested_typed_generic_constructor_sound i t T
 (typed:typing (arities_env Σ kn md) [] t T)
 (shape:nested_constructor_telescope(mkInd kn i) t)
 (execution:template_nested_typed_generic declarations(nested_positivity_environment_of Σ.1)kn (abstract_ind_instance md)
   (map ind_realargs md.(ind_bodies))(nt_constructor [] 0 (mkInd kn i) (abstract_ind_instance md) false (trans t)) ↦ true) :
 ∥ typed_generic_positive_constructor Σ kn md i [] t ∥.
Proof.
 apply (proj2(computational_pfix_graph_iff _ _ _)) in execution.
 destruct(nested_typed_generic_constructor_raw_sound _ _ _ _ _ _ _ _ _ _ _ execution) as [checked].
 exact(nested_typed_generic_constructor_reflect wfΣ kernel declarations translated kn md i _ _ _ _ _ _ checked
   eq_refl eq_refl eq_refl eq_refl [] t _ eq_refl eq_refl (subject_closed (wfΣ:=wfAr) typed)
   (nested_typed_head_saturated wfAr typed)
   (nested_arities_symbolic_signature wfΣ kn md wfAr fresh) shape).
Qed.
Definition nested_typed_generic_constructor_input i (raw:Ast.Env.constructor_body) (cd:constructor_body) : Type :=
 (∑ T, typing (arities_env Σ kn md) [] cd.(cstr_type) T) *
 (trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)|
    (abstract_ind_instance md) cd=raw) *
 nested_constructor_telescope(mkInd kn i) cd.(cstr_type).
Theorem template_nested_typed_generic_constructors_sound rawmd i rawconstructors constructors
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2 (nested_typed_generic_constructor_input i) rawconstructors constructors)
 (execution:nested_typed_generic_constructors declarations(nested_positivity_environment_of Σ.1)kn rawmd
   (map ind_realargs md.(ind_bodies)) i rawconstructors ↦ true) :
 ∥ All (fun cd=>typed_generic_positive_constructor Σ kn md i [] cd.(cstr_type)) constructors ∥.
Proof.
 induction inputs as [|raw cd raws cds [[typed encoded] shape] inputs ih].
 - apply sq. constructor.
 - apply nested_partial_bind_inv in execution as [[|] [head tail]].
   + destruct(ih tail) as [rest]. destruct typed as [T typed].
     cbn in head. rw instance bodycount -encoded in head.
     destruct(translated_constructor_naming kn #|md.(ind_bodies)| #|md.(ind_params)|
       (abstract_ind_instance md) cd) as [args [indices erased]]. rw erased in head.
     destruct(template_nested_typed_generic_constructor_sound i _ _ typed shape head) as [positive].
     apply sq. now constructor.
   + destruct tail as [defined impossible]. discriminate(impossible defined).
Qed.
Theorem template_nested_typed_generic_bodies_sound rawmd start rawbodies bodies
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (inputs:All2i (fun i raw body=>All2 (nested_typed_generic_constructor_input i)
   raw.(Ast.Env.ind_ctors) body.(ind_ctors)) start rawbodies bodies)
 (execution:nested_typed_generic_bodies declarations(nested_positivity_environment_of Σ.1)kn rawmd
   (map ind_realargs md.(ind_bodies)) start rawbodies ↦ true) :
 ∥ Alli (fun i body=>All (fun cd=>typed_generic_positive_constructor Σ kn md i [] cd.(cstr_type))
   body.(ind_ctors)) start bodies ∥.
Proof.
 induction inputs as [|start raw body raws bodies head inputs ih].
 - apply sq. constructor.
 - apply nested_partial_bind_inv in execution as [[|] [first tail]].
   + destruct(ih tail) as [rest].
     destruct(template_nested_typed_generic_constructors_sound rawmd start _ _ instance bodycount head first) as [positive].
     apply sq. now constructor.
   + destruct tail as [defined impossible]. discriminate(impossible defined).
Qed.
Theorem template_nested_typed_generic_block_sound rawmd
 (instance:nested_template_instance rawmd=abstract_ind_instance md)
 (bodycount:#|rawmd.(Ast.Env.ind_bodies)|=#|md.(ind_bodies)|)
 (arities:map (fun body=>(rawmd.(Ast.Env.ind_npars)+template_assumptions body.(Ast.Env.ind_indices))%nat)
    rawmd.(Ast.Env.ind_bodies)=map ind_realargs md.(ind_bodies))
 (inputs:All2i (fun i raw body=>All2 (nested_typed_generic_constructor_input i)
   raw.(Ast.Env.ind_ctors) body.(ind_ctors)) 0 rawmd.(Ast.Env.ind_bodies) md.(ind_bodies))
 (execution:nested_typed_generic_block declarations(nested_positivity_environment_of Σ.1)kn rawmd ↦ true) :
 ∥ Alli (fun i body=>All (fun cd=>typed_generic_positive_constructor Σ kn md i [] cd.(cstr_type))
   body.(ind_ctors)) 0 md.(ind_bodies) ∥.
Proof.
 unfold nested_typed_generic_block in execution. rw arities in execution.
 eapply template_nested_typed_generic_bodies_sound; eassumption.
Qed.
Lemma typed_generic_checked_body_input i body raw
 (checked : on_ind_body (lift_typing typing) Σ kn md i body)
 (erased : trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
   (abstract_ind_instance md) body = Some raw) :
 All2 (nested_typed_generic_constructor_input i) raw.(Ast.Env.ind_ctors) body.(ind_ctors).
Proof.
 rw (template_translated_inductive_constructors _ _ _ _ _ _ erased).
 pose proof (onConstructors checked) as constructors.
 induction constructors as [|cd sorts cds sortss first rest IH]; cbn; constructor; [|exact IH].
 split; [split; [|reflexivity]|].
 - destruct (on_ctype first) as [_ [s [typed relevance]]]. now exists (tSort s).
 - rw (cstr_eq first). apply nested_constructor_telescope_products,
     nested_constructor_telescope_products. constructor.
Qed.
Lemma typed_generic_checked_inputs raw_npars
 (npars : raw_npars = context_assumptions md.(ind_params)) start bodies raws
 (checked : Alli (on_ind_body (lift_typing typing) Σ kn md) start bodies)
 (erased : map_option_out (map (trans_one_ind_body kn #|md.(ind_bodies)|
   #|md.(ind_params)| (abstract_ind_instance md)) bodies) = Some raws) :
 (All2i (fun i raw body => All2 (nested_typed_generic_constructor_input i)
    raw.(Ast.Env.ind_ctors) body.(ind_ctors)) start raws bodies) *
 (map (fun raw => (raw_npars + template_assumptions raw.(Ast.Env.ind_indices))%nat) raws =
    map ind_realargs bodies).
Proof.
 revert raws erased. induction checked as [start|start body bodies first rest IH]; intros raws erased.
 - cbn in erased. injection erased as <-. split; constructor.
 - cbn in erased.
   destruct (trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
     (abstract_ind_instance md) body) as [raw|] eqn:body_erased; [|discriminate].
   destruct (map_option_out _) as [tail|] eqn:tail_erased; [|discriminate].
   injection erased as <-. destruct (IH tail eq_refl) as [inputs arities].
   split.
   + constructor; [exact (typed_generic_checked_body_input _ _ _ first body_erased)|exact inputs].
   + cbn. rw arities. f_equal.
     rw (template_translated_indices _ _ _ _ _ _ body_erased)
       trans_context_assumptions npars.
     unfold ind_realargs. rw (ind_arity_eq first). symmetry. apply direct_realargs_arity.
Qed.
Theorem template_nested_typed_generic_checked_block_sound rawmd
 (checked : on_inductive (lift_typing typing) Σ kn md)
 (block : trans_minductive_body kn md = Some rawmd)
 (execution : nested_typed_generic_block declarations (nested_positivity_environment_of Σ.1) kn rawmd ↦ true) :
 ∥ typed_generic_block_positive Σ kn md ∥.
Proof.
 pose proof (template_translated_block_length _ _ _ block) as count.
 destruct (nested_translated_block_data _ _ _ block) as [params [instance npars]].
 unfold trans_minductive_body in block.
 destruct (map_option_out _) as [rawbodies|] eqn:bodies; [|discriminate].
 injection block as <-. cbn in count,instance,npars,execution.
 destruct (typed_generic_checked_inputs md.(ind_npars) (eq_sym (onNpars checked)) _ _ _
   (onInductives checked) bodies) as [inputs arities].
 exact (template_nested_typed_generic_block_sound _ instance count arities inputs execution).
Qed.
End Correctness.
