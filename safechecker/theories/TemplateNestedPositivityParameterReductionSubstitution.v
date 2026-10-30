(* Distributed under the terms of the MIT license. *)
(** The local-definition case of annotated parameter substitution. The result
    candidate depends on the actual substituted value. Saturation is proved
    for production inspection and function candidates in ParameterReduction;
    this rule does not postulate that arbitrary typed terms are computable. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
 TemplateNestedPositivityParameterComputability TemplateNestedPositivityParameterKripke
 TemplateNestedPositivityParameterSubstitution TemplateNestedPositivityParameterReduction.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Lemma nested_computable_substitution_let declarations environment domain codomain na sb value A body B
 (closed:forall values,nested_parameter_reduction_closed declarations(codomain values))
 (computed:nested_computable_substitution
   (nested_extend_parameter_environment environment domain)codomain body)
 (admissible:forall values,environment values -> domain values(subst values 0 value)):
 nested_computable_substitution environment
   (fun values=>codomain(subst values 0 value::values))(tLetIn na sb value A body B).
Proof.
 intros values valid. cbn[subst trans].
 eapply nested_computable_let;[apply closed|].
 pose proof(computed(subst values 0 value::values)(conj valid(admissible values valid)))as result.
 change(nested_parameter_holds(codomain(subst values 0 value::values))
   (trans(subst([subst values 0 value]++values)0 body)))in result.
 rw subst_app_simpl trans_subst in result. cbn[map]in result. exact result.
Qed.

Lemma nested_head_substitution_let declarations environment domain codomain na sb value A body B
 (closed:forall values,nested_head_reduction_closed declarations(codomain values))
 (computed:nested_head_computable_substitution
   (fun heads=>nested_extend_parameter_environment(environment heads)(domain heads))codomain body)
 (admissible:forall heads values,environment heads values -> domain heads values(subst values 0 value)):
 nested_head_computable_substitution environment
   (fun values=>codomain(subst values 0 value::values))(tLetIn na sb value A body B).
Proof.
 intros heads values valid. cbn[subst trans].
 eapply nested_computable_let;[apply closed|].
 pose proof(computed heads(subst values 0 value::values)(conj valid(admissible heads values valid)))as result.
 change(nested_parameter_holds(nested_head_candidate_at(codomain(subst values 0 value::values))heads)
   (trans(subst([subst values 0 value]++values)0 body)))in result.
 rw subst_app_simpl trans_subst in result. cbn[map]in result. exact result.
Qed.

Lemma nested_annotated_constant_computable declarations candidate heads name u cb body
 (closed:nested_head_reduction_closed declarations candidate)
 (lookup:template_lookup declarations name=Some(Ast.Env.ConstantDecl cb))
 (defined:cb.(Ast.Env.cst_body)=Some(trans body))
 (computed:nested_parameter_holds(nested_head_candidate_at candidate heads)(trans(subst_instance u body))):
 nested_parameter_holds(nested_head_candidate_at candidate heads)(trans(tConst name u)).
Proof.
 eapply nested_computable_constant;[apply closed|exact lookup|exact defined|].
 now rw -trans_subst_instance.
Qed.
