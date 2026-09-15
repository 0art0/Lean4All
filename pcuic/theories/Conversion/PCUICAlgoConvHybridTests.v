(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICCases PCUICLiftSubst
  PCUICCumulativitySpec PCUICTyping PCUICEquality PCUICAlgoConv
  PCUICAlgoConvHybrid PCUICAlgoConvHybridCase PCUICAlgoConvHybridSound
  PCUICAlgoConvHybridComplete PCUICNormal PCUICNormalTests.

Local Open Scope type_scope.
Set Default Goal Selector "!".

Section OperationalExamples.
Context {cf : checker_flags} {Σ : global_env_ext} {Γ : context}.

(** Ordinary beta takes just its usual weak-head step. *)
Example hybrid_beta_uses_no_deep_normalization na A b a T :
  typing Σ Γ (tApp (tLambda na A b) a) T -> typing Σ Γ (b {0 := a}) T ->
  hybrid_red_typed Σ Γ T (tApp (tLambda na A b) a) (b {0 := a}).
Proof.
  intros ht hu. eapply hred_step; [exact ht|apply dn_beta|now apply hred_refl].
Qed.

(** Unlike deep normalization of a proof, algorithmic proof comparison
    does not even require a deep normal form of the proposition. *)
Example hybrid_proof_comparison_skips_beta na A b a u P pb :
  typing Σ Γ (tApp (tLambda na A b) a) P -> typing Σ Γ u P ->
  is_irrelevant typing Σ Γ P ->
  hybrid_conv_check Σ Γ pb (tApp (tLambda na A b) a) u P.
Proof. exact (hybrid_complete_PI Γ pb _ _ _). Qed.

(** A proof variable does not block the positive test, even in the typed
    reduction sequence used by the hybrid checker. *)
Example hybrid_case_on_proof_variable_reduces ci p brs
    (d : irrelevant_case_data Σ Γ ci p (tRel 0) brs) n
    (hl : deep_type Σ (ic_context d) (ic_left d) n d.(ic_sort))
    (hr : deep_type Σ (ic_context d) (ic_right d) n d.(ic_sort)) :
  typing Σ Γ (ic_reduct d)
    (case_result_type ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_indices) (tRel 0)) ->
  hybrid_red_typed Σ Γ
    (case_result_type ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_indices) (tRel 0))
    (tCase ci p (tRel 0) brs) (ic_reduct d).
Proof.
  intro ht. eapply hred_step; [exact d.(ic_case_typing)| |now apply hred_refl].
  exact (irrelevant_case_equal d hl hr).
Qed.

(** The negative test sees a difference below a product head and admits
    a neutral match even when the proof scrutinee is a beta redex. *)
Example hybrid_blocked_beta_proof ci p brs na A b a
    (d : irrelevant_case_data Σ Γ ci p (tApp (tLambda na A b) a) brs)
    (hl : deep_type Σ (ic_context d) (ic_left d) example_left d.(ic_sort))
    (hr : deep_type Σ (ic_context d) (ic_right d) example_right d.(ic_sort)) :
  blocked_irrelevant_case Σ Γ ci p (tApp (tLambda na A b) a) brs.
Proof. eapply blocked_singleton; [exact hl|exact hr|reflexivity]. Qed.

(** Exercise the new neutral CASE comparison with a syntactically reducible
    proof on the left and an arbitrary proof on the right. Only predicates
    and branches are compared recursively, never the two scrutinees. The
    data and recursive comparisons are supplied, as in the other open-context
    examples; this is not a construction of a closed global environment. *)
Example hybrid_blocked_cases_compare_non_neutral_proofs ci p brs na A b a c' ps pty typs pb
    (d : irrelevant_case_data Σ Γ ci p (tApp (tLambda na A b) a) brs)
    (hcase : irrelevant_case_spec_data d ps)
    (hl : deep_type Σ (ic_context d) (ic_left d) example_left d.(ic_sort))
    (hr : deep_type Σ (ic_context d) (ic_right d) example_right d.(ic_sort))
    (hb' : blocked_irrelevant_case Σ Γ ci p c' brs)
    (hc' : typing Σ Γ c'
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ d.(ic_indices))))
    (hp : cumul_predicate (fun Γ t u A => hybrid_conv_check Σ Γ Conv t u A)
      (compare_universe Σ Conv) Γ p p pty ps)
    (hb : cumul_branches (fun Γ t u A => hybrid_conv_check Σ Γ Conv t u A)
      Γ p brs brs typs) :
  hybrid_conv_ne Σ Γ pb (tCase ci p (tApp (tLambda na A b) a) brs)
    (tCase ci p c' brs)
    (case_result_type ci d.(ic_mdecl) d.(ic_idecl) p d.(ic_indices)
      (tApp (tLambda na A b) a)).
Proof.
  destruct hcase as [hpred hside hbranches].
  eapply hcn_Case_irrel with (mdecl := d.(ic_mdecl)) (idecl := d.(ic_idecl))
    (indices := d.(ic_indices)) (indices' := d.(ic_indices)) (ps := ps);
    try eassumption.
  - exact d.(ic_declared).
  - eapply blocked_singleton; [exact hl|exact hr|reflexivity].
  - exact d.(ic_irrelevant).
  - exact d.(ic_scrutinee).
Qed.
End OperationalExamples.
