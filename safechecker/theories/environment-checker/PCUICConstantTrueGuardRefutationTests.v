(* Distributed under the terms of the MIT license. *)
(** A constant-true guard satisfies the transport specification but cannot
    satisfy the existing kernel contract. A closed, well-typed fixpoint at a
    nonproof type loops in a well-formed environment. Kernel injectivity and
    normalization would give selected-reduction accessibility, contradicting
    that loop. No contradiction is assumed or used to close a production
    theorem; this regression rejects the permissive guard as an implementation
    of the contract. It does not refute the contract for a genuine guard. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICPositivityReduction.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityTests TemplateDirectInductiveCorrectness
  TemplateNestedPositivityReflection.
From Stdlib Require Import ssreflect ssrbool.
Module ConstantTrueGuardRefutation.
Import NestedSPropCycle.
#[local] Existing Instance sprop_checker_flags.
#[local] Existing Instance loop_guard.
#[local] Existing Instance loop_guard_correct.
Set Default Goal Selector "!".
Definition relevant_loop_type := tProd cycle_name Sort.type0 Sort.type0 cycle_B cycle_B.
Definition relevant_loop_body := tLambda cycle_name Sort.type0 Sort.type0 cycle_B cycle_B
 (tApp cycle_name Sort.type0 Sort.type0 cycle_B cycle_B (tRel 1)(tRel 0)).
Definition relevant_loop_def : BasicAst.def sort term := {|dname:=cycle_name;dtype:=relevant_loop_type;dsort:=Sort.sort_of_product Sort.type0 Sort.type0;dbody:=relevant_loop_body;rarg:=0|}.
Definition relevant_loop_fix := tFix [relevant_loop_def] 0.
Definition relevant_loop_term := tApp cycle_name Sort.type0 Sort.type0 cycle_B cycle_B relevant_loop_fix cycle_value.
Definition relevant_loop_unfolded := tApp cycle_name Sort.type0 Sort.type0 cycle_B cycle_B
 (tLambda cycle_name Sort.type0 Sort.type0 cycle_B cycle_B
   (tApp cycle_name Sort.type0 Sort.type0 cycle_B cycle_B relevant_loop_fix(tRel 0)))cycle_value.
Lemma relevant_loop_fix_step Σ Γ : positivity_step Σ Γ relevant_loop_term relevant_loop_unfolded.
Proof.
 change(positivity_step Σ Γ
   (mkApps relevant_loop_fix [mk_app_annot cycle_name Sort.type0 Sort.type0 cycle_B cycle_B cycle_value])
   (mkApps (tLambda cycle_name Sort.type0 Sort.type0 cycle_B cycle_B
   (tApp cycle_name Sort.type0 Sort.type0 cycle_B cycle_B relevant_loop_fix(tRel 0))) [mk_app_annot cycle_name Sort.type0 Sort.type0 cycle_B cycle_B cycle_value])).
 eapply pos_fix;reflexivity.
Qed.
Lemma relevant_loop_beta_step Σ Γ : positivity_step Σ Γ relevant_loop_unfolded relevant_loop_term.
Proof. change(positivity_step Σ Γ relevant_loop_unfolded
 ((tApp cycle_name Sort.type0 Sort.type0 cycle_B cycle_B relevant_loop_fix(tRel 0)){0:=cycle_value})).
 apply pos_beta.
Qed.
Lemma relevant_loop_inaccessible Σ Γ : ~Acc(fun next source=>∥positivity_step Σ Γ source next∥)relevant_loop_term.
Proof.
 unfold not. fix descend 1. intros [next].
 destruct(next relevant_loop_unfolded(sq(relevant_loop_fix_step Σ Γ)))as[back].
 exact(descend(back relevant_loop_term(sq(relevant_loop_beta_step Σ Γ)))).
Qed.
Lemma relevant_loop_type_typed Γ (local:wf_local cycle_env Γ):
 typing cycle_env Γ relevant_loop_type(tSort(Sort.sort_of_product Sort.type0 Sort.type0)).
Proof. apply type_Prod;[exact(loop_B_judgment _ local)|exact(loop_B _ (loop_B_local _ local))]. Qed.
Lemma relevant_loop_type_judgment Γ (local:wf_local cycle_env Γ):
 lift_typing typing cycle_env Γ(j_vass_s cycle_name relevant_loop_type (Sort.sort_of_product Sort.type0 Sort.type0)).
Proof. split;[exact tt|]. exists(Sort.sort_of_product Sort.type0 Sort.type0). split;[exact(relevant_loop_type_typed _ local)|]. constructor;split;reflexivity. Qed.
Lemma relevant_loop_fix_local : wf_local cycle_env(fix_context [relevant_loop_def]).
Proof. change(wf_local cycle_env [vass cycle_name (Sort.sort_of_product Sort.type0 Sort.type0) relevant_loop_type]).
 constructor;[constructor|exact(relevant_loop_type_judgment _ localenv_nil)]. Qed.
Lemma relevant_loop_body_typed : typing cycle_env(fix_context [relevant_loop_def])relevant_loop_body relevant_loop_type.
Proof.
 apply type_Lambda.
 - exact(loop_B_judgment _ relevant_loop_fix_local).
 - exact(loop_B _ (loop_B_local _ relevant_loop_fix_local)).
 - change(typing cycle_env (fix_context [relevant_loop_def],,vass cycle_name Sort.type0 cycle_B)
    (tApp cycle_name Sort.type0 Sort.type0 cycle_B cycle_B (tRel 1)(tRel 0)) (cycle_B{0:=tRel 0})). apply type_App.
   + exact(loop_B_judgment _ (loop_B_local _ relevant_loop_fix_local)).
   + exact(loop_B _ (loop_B_local _ (loop_B_local _ relevant_loop_fix_local))).
   + change(typing cycle_env (fix_context [relevant_loop_def],,vass cycle_name Sort.type0 cycle_B) (tRel 1)(lift0 2 relevant_loop_type)).
     apply type_Rel with(decl:=vass cycle_name (Sort.sort_of_product Sort.type0 Sort.type0) relevant_loop_type).
     * exact(loop_B_local _ relevant_loop_fix_local).
     * reflexivity.
   + change(typing cycle_env (fix_context [relevant_loop_def],,vass cycle_name Sort.type0 cycle_B) (tRel 0)(lift0 1 cycle_B)).
     apply type_Rel with(decl:=vass cycle_name Sort.type0 cycle_B).
     * exact(loop_B_local _ relevant_loop_fix_local).
     * reflexivity.
Qed.
Lemma relevant_loop_fix_typed : typing cycle_env [] relevant_loop_fix relevant_loop_type.
Proof.
 apply type_Fix with(decl:=relevant_loop_def).
 - constructor.
 - exact I.
 - reflexivity.
 - apply All_def_type_c_of. constructor;[exact(relevant_loop_type_judgment _ localenv_nil)|constructor].
 - apply All_def_body_c_of. constructor;[|constructor]. split;[exact relevant_loop_body_typed|]. exists(Sort.sort_of_product Sort.type0 Sort.type0).
   split;[exact(relevant_loop_type_typed _ relevant_loop_fix_local)|]. constructor;split;[exact I|reflexivity].
 - reflexivity.
 - constructor.
Qed.
Lemma relevant_loop_typed : typing cycle_env [] relevant_loop_term cycle_B.
Proof.
 change(typing cycle_env [] relevant_loop_term(cycle_B{0:=cycle_value})). apply type_App.
 - exact(loop_B_judgment _ localenv_nil).
 - exact(loop_B _ (loop_B_local _ localenv_nil)).
 - exact relevant_loop_fix_typed.
 - exact loop_value_typed.
Qed.

Theorem constant_true_kernel_contract_impossible :
 ~@direct_kernel_assumptions sprop_checker_flags loop_guard _ _.
Proof.
 intro assumptions.
 destruct(kernel_injectivity assumptions cycle_env cycle_env_wf)as[injectivity].
 destruct(kernel_normalization assumptions cycle_env cycle_env_wf)as[normalization].
 destruct(kernel_comparison assumptions cycle_env cycle_env_wf)as[comparison].
 apply(relevant_loop_inaccessible cycle_env []).
 exact(positivity_typed_nonproof_accessible cycle_env_wf injectivity
   (PCUICNormalComparisonInduction.comparison_neutral_injectivity comparison) normalization
   [] relevant_loop_term cycle_B Sort.type0 relevant_loop_typed
   (loop_B [] localenv_nil) eq_refl).
Qed.

End ConstantTrueGuardRefutation.
