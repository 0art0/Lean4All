(* Distributed under the terms of the MIT license. *)
(** SProp uniformity boundary without a permissive guard or divergent term.
    Two variables of the same SProp type are convertible, but the selected
    reduction relation does not identify them. The executable helper and its
    recursive-head abstraction caller reject the nonuniform argument.
    Substituting proof-irrelevant conversion for uniformity would therefore
    change the current criterion. All typing results hold for any guard. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuard.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivity TemplateNestedPositivityUniform TemplateNestedPositivityHelperDomain PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Program.Equality.
Local Open Scope type_scope.
Set Default Goal Selector "!".
#[local] Existing Instance sprop_checker_flags.
Section ProofVariables.
Context {gc:GuardChecker}.
Let Σ:global_env_ext:=empty_ext {|universes:=ContextSet.empty;declarations:=[];retroknowledge:=Retroknowledge.empty|}.
Definition proof_type_name:aname:={|binder_name:=nAnon;binder_relevance:=Relevant|}.
Definition proof_value_name:aname:={|binder_name:=nAnon;binder_relevance:=Irrelevant|}.
Definition proof_type_decl:=vass proof_type_name (Sort.super sSProp)(tSort sSProp).
Definition proof_first_decl:=vass proof_value_name sSProp(tRel 0).
Definition proof_second_decl:=vass proof_value_name sSProp(tRel 1).
Definition proof_variables_context:context:=[proof_second_decl;proof_first_decl;proof_type_decl].
Lemma proof_type_context:wf_local Σ[proof_type_decl].
Proof.
 constructor;[constructor|]. split;[exact tt|]. exists(Sort.super sSProp). split.
 - apply type_Sort;[constructor|reflexivity].
 - constructor;split;reflexivity.
Qed.
Lemma proof_first_context:wf_local Σ[proof_first_decl;proof_type_decl].
Proof.
 constructor;[exact proof_type_context|]. split;[exact tt|]. exists sSProp. split.
 - change(typing Σ[proof_type_decl](tRel 0)(lift0 1(tSort sSProp))).
   apply type_Rel with(decl:=proof_type_decl);[exact proof_type_context|reflexivity].
 - constructor;split;reflexivity.
Qed.
Lemma proof_variables_local:wf_local Σ proof_variables_context.
Proof.
 constructor;[exact proof_first_context|]. split;[exact tt|]. exists sSProp. split.
 - change(typing Σ[proof_first_decl;proof_type_decl](tRel 1)(lift0 2(tSort sSProp))).
   apply type_Rel with(decl:=proof_type_decl);[exact proof_first_context|reflexivity].
 - constructor;split;reflexivity.
Qed.
Lemma proof_variables_sorted:typing Σ proof_variables_context(tRel 2)(tSort sSProp).
Proof.
 change(typing Σ proof_variables_context(tRel 2)(lift0 3(tSort sSProp))).
 apply type_Rel with(decl:=proof_type_decl);[exact proof_variables_local|reflexivity].
Qed.
Lemma proof_variables_first:typing Σ proof_variables_context(tRel 1)(tRel 2).
Proof.
 change(typing Σ proof_variables_context(tRel 1)(lift0 2(tRel 0))).
 apply type_Rel with(decl:=proof_first_decl);[exact proof_variables_local|reflexivity].
Qed.
Lemma proof_variables_second:typing Σ proof_variables_context(tRel 0)(tRel 2).
Proof.
 change(typing Σ proof_variables_context(tRel 0)(lift0 1(tRel 1))).
 apply type_Rel with(decl:=proof_second_decl);[exact proof_variables_local|reflexivity].
Qed.
Theorem proof_variables_convertible:
 cumulSpec0 typing Σ proof_variables_context Conv(tRel 0)(tRel 1)(tRel 2).
Proof.
 apply cumul_PI;[exact proof_variables_second|exact proof_variables_first|].
 exists sSProp. split;[exact proof_variables_sorted|constructor;reflexivity].
Qed.
End ProofVariables.
Theorem proof_variables_uniform_rejected declarations kn u arities:
 template_nested_positivity declarations kn u arities(nt_uniform [Ast.tRel 0][Ast.tRel 1]) ↦ false.
Proof. apply template_nested_positivity_graph_value. constructor. Qed.
Theorem proof_variables_not_uniform declarations:
 ~∥nested_uniform_reduction declarations(Ast.tRel 0)(Ast.tRel 1)∥.
Proof.
 intros[reduction]. dependent destruction reduction.
Qed.

Theorem proof_variables_uniform_reflexive declarations kn u arities:
 template_nested_positivity declarations kn u arities(nt_uniform [Ast.tRel 1][Ast.tRel 1]) ↦ true.
Proof.
 apply template_nested_positivity_graph_value,nested_template_uniform_complete.
 constructor;constructor.
Qed.
Theorem proof_irrelevance_changes_uniformity {gc:GuardChecker} declarations kn u arities:
 cumulSpec0 typing (empty_ext {|universes:=ContextSet.empty;declarations:=[];retroknowledge:=Retroknowledge.empty|})
   proof_variables_context Conv(tRel 0)(tRel 1)(tRel 2) *
 ((template_nested_positivity declarations kn u arities(nt_uniform [Ast.tRel 1][Ast.tRel 1]) ↦ true) *
  (template_nested_positivity declarations kn u arities(nt_uniform [Ast.tRel 0][Ast.tRel 1]) ↦ false)).
Proof.
 split;[exact proof_variables_convertible|].
 split;[apply proof_variables_uniform_reflexive|apply proof_variables_uniform_rejected].
Qed.
Theorem proof_variables_abstraction_rejected declarations kn u arities owner marker instance:
 template_nested_positivity declarations kn u arities
   (nt_abstract owner marker instance 1 [Ast.tRel 1]
     (Ast.mkApps(Ast.tInd owner instance)[Ast.tRel 0])) ↦ None.
Proof.
 apply template_nested_positivity_graph_value. unfold graph. apply orec_returns_graph.
 rw(nested_recursive_abstraction_body declarations kn u arities owner marker instance(Ast.tRel 0)1 eq_refl).
 eapply returns_call with(value:=false);[constructor|constructor].
Qed.
