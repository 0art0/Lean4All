(* Distributed under the terms of the MIT license. *)
(** Acceptance and rejection through the certified comparison interface. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICTypeJoin PCUICCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormal
  PCUICInstConv PCUICAlgoConv PCUICAlgoConvCompleteness PCUICAlgoConvInversion.
From MetaRocq.SafeChecker Require Import PCUICConversionFragment PCUICConversionDecision
  PCUICCheckInferredType.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Public endpoint typing needs no extra retyping or telescope hypothesis. *)
Example conversion_endpoint_interface :
  forall (cf : checker_flags) (Σ : global_env_ext),
    wf Σ -> DeepNormalizationIn Σ -> forall Γ pb t u A,
    cumulSpec0 typing Σ Γ pb t u A -> typing Σ Γ t A × typing Σ Γ u A.
Proof. exact @cumulSpec0_typing. Qed.

Example conversion_typing_interface :
  forall (cf : checker_flags) (Σ : global_env_ext) Γ t u A,
    wf Σ -> DeepNormalizationIn Σ ->
    Σ ;;; Γ |- t =s u : A -> typing Σ Γ t A × typing Σ Γ u A.
Proof. exact @Conversion_implies_typing. Qed.

Example cumulativity_typing_interface :
  forall (cf : checker_flags) (Σ : global_env_ext) Γ t u A,
    wf Σ -> DeepNormalizationIn Σ ->
    Σ ;;; Γ |- t <=s u : A -> typing Σ Γ t A × typing Σ Γ u A.
Proof. exact @Cumulativity_implies_typing. Qed.

(** The declaration check accepts lets before and after products. *)
Example checked_cofix_type_allows_nested_lets nl b B na A nr c C i u args :
  cofix_telescope (tLetIn nl b B (tProd na A (tLetIn nr c C (mkApps (tInd i u) args)))).
Proof.
  apply (check_one_cofix_telescope
    (mkdef term nl (tLetIn nl b B (tProd na A (tLetIn nr c C (mkApps (tInd i u) args))))
      (tRel 0) 0) i.(inductive_mind)).
  unfold check_one_cofix. cbn [dtype decompose_prod_assum].
  rw decompose_prod_assum_mkApps /= decompose_app_mkApps //.
  now destruct i.
Qed.

Section ComparisonTests.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  {norm : DeepNormalizationIn Σ}.
Context (hIndLF : ind_telescope_let_free Σ) (hCtorLF : ctor_args_let_free Σ).

(** Both directions have the same assumptions, including for applied cofixpoints. *)
Example cofix_conversion_coincidence Γ pb mfix idx args u A :
  (cumulSpec0 typing Σ Γ pb (mkApps (tCoFix mfix idx) args) u A ->
    conv_check Σ Γ pb (mkApps (tCoFix mfix idx) args) u A) ×
  (conv_check Σ Γ pb (mkApps (tCoFix mfix idx) args) u A ->
    cumulSpec0 typing Σ Γ pb (mkApps (tCoFix mfix idx) args) u A).
Proof using wfΣ norm hIndLF hCtorLF.
  exact (coincidence hIndLF hCtorLF Γ pb _ u A).
Qed.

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
Proof. intro h. now rw check_normalized_conversion_answer h. Qed.
End ComparisonTests.
