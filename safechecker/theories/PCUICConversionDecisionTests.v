(* Distributed under the terms of the MIT license. *)
(** Acceptance and rejection through the certified comparison interface. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICTypeJoin.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormal
  PCUICAlgoConvHybridCompleteness.
From MetaRocq.SafeChecker Require Import PCUICConversionFragment PCUICConversionDecision
  PCUICCheckInferredType.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section ComparisonTests.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {norm : DeepNormalizationIn Σ}.
Context (hIndLF : ind_telescope_let_free Σ) (hCtorLF : ctor_args_let_free Σ).

(** Proof bodies may differ or contain redexes; only their proposition matters. *)
Example comparison_accepts_erased_proofs Γ t u P
  (ht : typing Σ Γ t P) (hu : typing Σ Γ u P)
  (hP : deep_type Σ Γ P (nfRel 0) sProp) :
  proj1_sig (compare_normalization_witnesses (wfΣ := wfΣ) hIndLF hCtorLF (pb := Conv)
    (dn_normal_irrel Σ Γ t P (nfRel 0) ht hP)
    (dn_normal_irrel Σ Γ u P (nfRel 0) hu hP)) = true.
Proof. reflexivity. Qed.

(** Comparing propositions is distinct from comparing their erased proofs. *)
Example comparison_rejects_distinct_propositions Γ t u
  (ht : deep_normal Σ Γ t (nfRel 0) (tSort sProp) (nfSort sProp) (Sort.super sProp))
  (hu : deep_normal Σ Γ u (nfRel 1) (tSort sProp) (nfSort sProp) (Sort.super sProp)) :
  proj1_sig (compare_normalization_witnesses (wfΣ := wfΣ) hIndLF hCtorLF (pb := Conv) ht hu) = false.
Proof. reflexivity. Qed.

Example rejection_refutes_declarative_conversion Γ t u
  (ht : deep_normal Σ Γ t (nfRel 0) (tSort sProp) (nfSort sProp) (Sort.super sProp))
  (hu : deep_normal Σ Γ u (nfRel 1) (tSort sProp) (nfSort sProp) (Sort.super sProp)) :
  cumulSpec0 typing Σ Γ Conv t u (tSort sProp) -> False.
Proof.
  exact (proj2_sig (compare_normalization_witnesses (wfΣ := wfΣ) hIndLF hCtorLF ht hu)).
Qed.

Example checking_a_different_proposition_rejects Γ t P Q
  (ht : typing Σ Γ t P)
  (hP : deep_type Σ Γ P (nfRel 0) sProp) (hQ : deep_type Σ Γ Q (nfRel 1) sProp) :
  proj1_sig (check_inferred_type_from_normals (wfΣ := wfΣ) hIndLF hCtorLF ht hP hQ) = false.
Proof. reflexivity. Qed.

Example rejected_expected_type_has_no_typing Γ t P Q
  (ht : typing Σ Γ t P)
  (hP : deep_type Σ Γ P (nfRel 0) sProp) (hQ : deep_type Σ Γ Q (nfRel 1) sProp) :
  typing Σ Γ t Q -> False.
Proof.
  exact (proj2_sig (check_inferred_type_from_normals (wfΣ := wfΣ) hIndLF hCtorLF ht hP hQ)).
Qed.

Example unsupported_telescopes_have_no_verdict Γ t u A n m nA nB s s'
  (ht : deep_normal Σ Γ t n A nA s) (hu : deep_normal Σ Γ u m A nB s') :
  check_conversion_telescopes Σ.1 = false ->
  option_map (@proj1_sig _ _) (check_normalized_conversion (wfΣ := wfΣ) (pb := Conv) ht hu) = None.
Proof. intro h. now rewrite check_normalized_conversion_answer h. Qed.
End ComparisonTests.
