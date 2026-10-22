(* Distributed under the terms of the MIT license. *)
(** Normalizer-free comparisons, including recursive blocks and dependent walks. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes UnivConstraintType uGraph.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICReflect.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionComplete PCUICComponentRefutationTests PCUICSafeConversionViewTests.
Set Default Goal Selector "!".
#[local] Existing Instance sprop_checker_flags.
Section GuardParameters.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.

Definition family_attempt_answer {Σ : global_env_ext} {Γ t u A s}
    (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
    (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
    (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hs : ∥ typing Σ Γ A (tSort s) ∥) :=
  option_map conversion_answer
    (try_isconv_term_view_congruence wfΣ hInj hNorm hComparison Γ t u A s ht hu hs).


(** The production comparator has no executable normalizer argument. Its
    totality proof remains unevaluated in these computation tests. *)
Definition family_complete_answer {Σ : global_env_ext} {Γ t u A s}
    (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
    (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
    (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hs : ∥ typing Σ Γ A (tSort s) ∥) :=
  Some (conversion_answer (certified_view_comparison wfΣ hInj hNorm hComparison Γ t u A s ht hu hs)).


Section FamilyTests0.
Context (wfΣ : ∥ wf component_env ∥) (hInj : ∥ Property1 component_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_env ∥).

Example attempt_case_return_refutation
    (ht : ∥ typing component_env component_return_context component_return_left (component_I (tRel 0)) ∥)
    (hu : ∥ typing component_env component_return_context component_return_right (component_I (tRel 0)) ∥)
    (hs : ∥ typing component_env component_return_context (component_I (tRel 0)) (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.

Example total_case_return_refutation
    (ht : ∥ typing component_env component_return_context component_return_left (component_I (tRel 0)) ∥)
    (hu : ∥ typing component_env component_return_context component_return_right (component_I (tRel 0)) ∥)
    (hs : ∥ typing component_env component_return_context (component_I (tRel 0)) (tSort Sort.type0) ∥) :
  family_complete_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.

Example attempt_later_case_branch_refutation
    (ht : ∥ typing component_env component_value_context (component_value_case (tRel 0) component_true) component_B ∥)
    (hu : ∥ typing component_env component_value_context (component_value_case (tRel 0) component_false) component_B ∥)
    (hs : ∥ typing component_env component_value_context component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.

Example attempt_parameterized_later_branch_refutation
    (ht : ∥ typing component_env component_param_context
      (component_param_case component_B component_true) component_B ∥)
    (hu : ∥ typing component_env component_param_context
      (component_param_case component_zeta_B component_false) component_B ∥)
    (hs : ∥ typing component_env component_param_context component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.

Example attempt_relevant_iota_left_skips_normalization
    (ht : ∥ typing component_env []
      (component_value_case component_true component_true) component_B ∥)
    (hu : ∥ typing component_env [] component_true component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_relevant_iota_right_skips_normalization
    (ht : ∥ typing component_env [] component_false component_B ∥)
    (hu : ∥ typing component_env []
      (component_value_case component_false component_true) component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_parameterized_iota_substitutes_field
    (ht : ∥ typing component_env [] component_param_iota component_B ∥)
    (hu : ∥ typing component_env [] component_true component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_constructor_against_neutral
    (ht : ∥ typing component_env component_value_context component_true component_B ∥)
    (hu : ∥ typing component_env component_value_context (tRel 0) component_B ∥)
    (hs : ∥ typing component_env component_value_context component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.

Example total_constructor_against_neutral
    (ht : ∥ typing component_env component_value_context component_true component_B ∥)
    (hu : ∥ typing component_env component_value_context (tRel 0) component_B ∥)
    (hs : ∥ typing component_env component_value_context component_B (tSort Sort.type0) ∥) :
  family_complete_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.

Example attempt_neutral_against_constructor
    (ht : ∥ typing component_env component_value_context (tRel 0) component_B ∥)
    (hu : ∥ typing component_env component_value_context component_true component_B ∥)
    (hs : ∥ typing component_env component_value_context component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.

End FamilyTests0.


Section FamilyTests1.
Context (wfΣ : ∥ wf component_recursive_env ∥) (hInj : ∥ Property1 component_recursive_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_recursive_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_recursive_env ∥).

Example attempt_retained_cofix_first_body_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix [component_cofix_def component_false] 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix [component_cofix_def component_true] 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.

Example attempt_retained_cofix_later_body_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_false) 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_true) 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.

Example total_retained_cofix_later_body_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_false) 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_true) 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  family_complete_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.

Example attempt_retained_cofix_later_type_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_false) 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix component_cofix_changed_type 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.

Example attempt_retained_fix_first_body_refutation
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_fix_block component_true) (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.

Example attempt_retained_fix_later_body_refutation
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_true) (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.

Example attempt_retained_fix_later_type_refutation
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply component_fix_changed_type (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.

Example attempt_retained_cofix_spine_body_refutation
    (ht : ∥ typing component_recursive_env [] (component_cofix_apply component_false) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (component_cofix_apply component_true) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.

Example attempt_retained_fix_two_prefix_body_refutation
    (ht : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_false component_false) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_true component_false) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.

Example attempt_retained_fix_spine_argument_refutation
    (ht : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_false component_false) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_false component_true) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.

Example attempt_retained_function_fix_body_refutation
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_block component_false) 0)
      component_function_type ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_block component_true) 0)
      component_function_type ∥)
    (hs : ∥ typing component_recursive_env [] component_function_type (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.

Example attempt_fast_fix_constructor_argument
    (ht : ∥ typing component_recursive_env []
      (component_fix_apply (component_fix_block component_false) component_true) component_B ∥)
    (hu : ∥ typing component_recursive_env [] component_false component_B ∥)
    (hs : ∥ typing component_recursive_env [] component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_fast_fix_beta_recursive_argument
    (ht : ∥ typing component_recursive_env []
      (component_fix_apply (component_fix_block component_false) component_fix_argument_beta) component_B ∥)
    (hu : ∥ typing component_recursive_env [] component_false component_B ∥)
    (hs : ∥ typing component_recursive_env [] component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_fast_fix_nested_recursive_argument
    (ht : ∥ typing component_recursive_env []
      (component_fix_apply (component_fix_block component_true)
        (component_fix_apply (component_fix_block component_false) component_fix_argument_beta)) component_B ∥)
    (hu : ∥ typing component_recursive_env [] component_true component_B ∥)
    (hs : ∥ typing component_recursive_env [] component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_fast_fix_later_recursive_argument
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_binary_apply component_fix_later_block (tRel 0) component_fix_argument_beta) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context component_true component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

End FamilyTests1.


Section FamilyTests2.
Context (wfΣ : ∥ wf component_observed_env ∥) (hInj : ∥ Property1 component_observed_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_observed_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_observed_env ∥).

Example attempt_fast_cofix_projection_left
    (ht : ∥ typing component_observed_env []
      (component_observe (tCoFix (component_observed_cofix component_true) 0)) component_B ∥)
    (hu : ∥ typing component_observed_env [] component_true component_B ∥)
    (hs : ∥ typing component_observed_env [] component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_fast_cofix_projection_right
    (ht : ∥ typing component_observed_env [] component_true component_B ∥)
    (hu : ∥ typing component_observed_env []
      (component_observe (tCoFix (component_observed_cofix component_true) 0)) component_B ∥)
    (hs : ∥ typing component_observed_env [] component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

End FamilyTests2.


Section FamilyTests3.
Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).

Example attempt_singleton_reflexive_guard_skips_normalization
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_singleton_case component_B component_false) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_false component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_singleton_right_guard_skips_normalization
    (ht : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context
      (component_singleton_case component_B component_true) component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_singleton_dependent_guard_uses_proof_irrelevance
    (ht : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_singleton_case (component_ByProof (tRel 0)) (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (hu : ∥ typing component_singleton_env component_singleton_dependent_context
      (tRel 1) (component_ByProof (tRel 0)) ∥)
    (hs : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_ByProof (tRel 0)) (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_singleton_dependent_guard_on_right
    (hu : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_singleton_case (component_ByProof (tRel 0)) (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (ht : ∥ typing component_singleton_env component_singleton_dependent_context
      (tRel 1) (component_ByProof (tRel 0)) ∥)
    (hs : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_ByProof (tRel 0)) (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_singleton_guard_in_application_head
    (ht : ∥ typing component_singleton_env component_singleton_context
      component_singleton_function_application component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_singleton_guard_in_relevant_case_scrutinee
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_value_case (component_singleton_case component_B component_true) component_true) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_singleton_assigned_type_exposes_eta
    (ht : ∥ typing component_singleton_env component_singleton_context
      component_identity component_singleton_type_case ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context
      component_zeta_identity component_singleton_type_case ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context
      component_singleton_type_case (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_guarded_fix_recursive_argument
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_fix_apply (component_fix_block component_false)
        (component_singleton_case component_B component_true)) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_false component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_guarded_fix_later_recursive_argument
    (ht : ∥ typing component_singleton_env
      [vass component_irrelevant_name sSProp component_U; vass component_name Sort.type0 component_B]
      (component_fix_binary_apply component_fix_later_block (tRel 1)
        (component_singleton_case component_B component_true)) component_B ∥)
    (hu : ∥ typing component_singleton_env
      [vass component_irrelevant_name sSProp component_U; vass component_name Sort.type0 component_B]
      component_true component_B ∥)
    (hs : ∥ typing component_singleton_env
      [vass component_irrelevant_name sSProp component_U; vass component_name Sort.type0 component_B]
      component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_nested_guarded_fix_recursive_argument
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_fix_apply (component_fix_block component_true)
        (component_fix_apply (component_fix_block component_false)
          (component_singleton_case component_B component_true))) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

End FamilyTests3.


Section FamilyTests4.
Context (wfΣ : ∥ wf view_record_env ∥) (hInj : ∥ Property1 view_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_record_env ∥).

Example attempt_record_eta_skips_normalization
    (ht : ∥ typing view_record_env view_record_context (tRel 0) view_record_type ∥)
    (hu : ∥ typing view_record_env view_record_context
      view_record_value view_record_type ∥)
    (hAs : ∥ typing view_record_env view_record_context
      view_record_type (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. reflexivity. Qed.

Example attempt_inductive_congruence_skips_normalization {Γ}
    (ht : ∥ typing view_record_env Γ
      (tInd view_box_ind [] [view_beta]) (tSort Sort.type1) ∥)
    (hu : ∥ typing view_record_env Γ
      (tInd view_box_ind [] [tRel 0]) (tSort Sort.type1) ∥)
    (hAs : ∥ typing view_record_env Γ
      (tSort Sort.type1) (tSort (Sort.super Sort.type1)) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. reflexivity. Qed.

Example attempt_retained_inductive_argument_handles_growth
    (ht : ∥ typing view_record_env
      [vass view_name Sort.type1 (tSort Sort.type0)]
      (tInd view_box_ind [] [view_duplicating_type view_name]) (tSort Sort.type1) ∥)
    (hu : ∥ typing view_record_env
      [vass view_name Sort.type1 (tSort Sort.type0)]
      (tInd view_box_ind [] [view_duplicating_type view_other_name]) (tSort Sort.type1) ∥)
    (hAs : ∥ typing view_record_env
      [vass view_name Sort.type1 (tSort Sort.type0)]
      (tSort Sort.type1) (tSort (Sort.super Sort.type1)) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. reflexivity. Qed.

Example attempt_inductive_arguments_rejected_without_normalization {Γ}
    (ht : ∥ typing view_record_env Γ
      (tInd view_box_ind [] [tInd view_record_ind [] []]) (tSort Sort.type1) ∥)
    (hu : ∥ typing view_record_env Γ
      (tInd view_box_ind [] [tInd view_box_ind [] [tInd view_record_ind [] []]])
      (tSort Sort.type1) ∥)
    (hAs : ∥ typing view_record_env Γ (tSort Sort.type1)
      (tSort (Sort.super Sort.type1)) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some false.
Proof. reflexivity. Qed.

Example attempt_constructor_congruence_skips_normalization {Γ}
    (ht : ∥ typing view_record_env Γ
      (tConstruct view_record_ind 0 [] [view_beta]) view_record_type ∥)
    (hu : ∥ typing view_record_env Γ
      (tConstruct view_record_ind 0 [] [tRel 0]) view_record_type ∥)
    (hAs : ∥ typing view_record_env Γ
      view_record_type (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. reflexivity. Qed.

Example attempt_case_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_case_info view_case_predicate
        (view_case_scrutinee view_beta) []) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_case_info view_case_predicate
        (view_case_scrutinee (tRel 0)) []) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. reflexivity. Qed.

Example attempt_retained_projection_handles_growing_argument
    (ht : ∥ typing view_record_env view_app_context
      (view_proj_node (view_record_scrutinee
        (view_duplicating_type_at view_name 1))) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (view_proj_node (view_record_scrutinee
        (view_duplicating_type_at view_other_name 1))) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. reflexivity. Qed.

Example attempt_projection_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (view_proj_node (view_record_scrutinee view_beta)) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (view_proj_node (view_record_scrutinee (tRel 0))) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. reflexivity. Qed.





Example attempt_dependent_arguments_skip_normalization {Γ}
    (ht : ∥ typing view_record_env Γ
      (tInd view_dep_ind [] [view_beta; tRel 1]) (tSort Sort.type1) ∥)
    (hu : ∥ typing view_record_env Γ
      (tInd view_dep_ind [] [tRel 0; tRel 1]) (tSort Sort.type1) ∥)
    (hAs : ∥ typing view_record_env Γ
      (tSort Sort.type1) (tSort (Sort.super Sort.type1)) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. reflexivity. Qed.

Example attempt_branch_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_case_record_info view_case_record_predicate (tRel 0)
        [view_branch view_beta]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_case_record_info view_case_record_predicate (tRel 0)
        [view_branch (tRel 0)]) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. reflexivity. Qed.

Example attempt_indices_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_idx_info (view_idx_pred view_beta) (tRel 0) [])
      (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_idx_info (view_idx_pred (tRel 0)) (tRel 0) [])
      (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. reflexivity. Qed.

Example attempt_frame_body_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_cell_info (view_cell_pred view_beta) (tRel 0)
        [view_branch view_beta]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_cell_info (view_cell_pred (tRel 0)) (tRel 0)
        [view_branch (tRel 0)]) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. reflexivity. Qed.

Example attempt_projection_parameters_rejected_without_normalization
    (ht : ∥ typing view_record_env view_app_context
      (view_par_proj [tInd view_record_ind [] []] (tRel 0))
      view_boxed_record ∥)
    (hu : ∥ typing view_record_env view_app_context
      (view_par_proj [view_boxed_record] (tRel 0)) view_boxed_record ∥)
    (hAs : ∥ typing view_record_env view_app_context view_boxed_record
      (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some false.
Proof. reflexivity. Qed.

Example attempt_case_parameters_rejected_without_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_cell_info (view_cell_pred (tInd view_record_ind [] []))
        (tRel 0) [view_branch (tRel 0)]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_cell_info
        (view_cell_pred (tInd view_box_ind [] [tInd view_record_ind [] []]))
        (tRel 0) [view_branch (tRel 0)]) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context (tSort Sort.type0)
      (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some false.
Proof. reflexivity. Qed.

Example attempt_dependent_frame_body_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_cell_info (view_cell_dep_pred view_beta) (tRel 0)
        [view_branch view_beta]) (tInd view_cell_ind [] [tRel 0]) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_cell_info (view_cell_dep_pred (tRel 0)) (tRel 0)
        [view_branch (tRel 0)]) (tInd view_cell_ind [] [tRel 0]) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tInd view_cell_ind [] [tRel 0]) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. reflexivity. Qed.

Example attempt_frame_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_box_info (view_box_pred view_beta) (tRel 0) [])
      (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_box_info (view_box_pred (tRel 0)) (tRel 0) [])
      (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. reflexivity. Qed.

Example attempt_return_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_case_record_info (view_case_return_predicate view_beta)
        (tRel 0) [view_branch (tRel 0)]) view_beta ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_case_record_info (view_case_return_predicate (tRel 0))
        (tRel 0) [view_branch (tRel 0)]) view_beta ∥)
    (hAs : ∥ typing view_record_env view_app_context
      view_beta (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. reflexivity. Qed.

Example attempt_retained_case_scrutinee_handles_growth
    (ht : ∥ typing view_record_env view_case_function_context
      (tCase view_case_info view_case_predicate
        (view_case_scrutinee (view_duplicating_type_at view_name 1)) []) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_case_function_context
      (tCase view_case_info view_case_predicate
        (view_case_scrutinee (view_duplicating_type_at view_other_name 1)) []) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_case_function_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. reflexivity. Qed.

Example attempt_retained_case_parameter_handles_growth
    (ht : ∥ typing view_record_env view_case_parameter_context
      (tCase view_box_info (view_box_pred (view_duplicating_type_at view_name 1))
        (tRel 0) []) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_case_parameter_context
      (tCase view_box_info (view_box_pred (view_duplicating_type_at view_other_name 1))
        (tRel 0) []) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_case_parameter_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. reflexivity. Qed.

Example attempt_retained_case_branch_handles_growth
    (ht : ∥ typing view_record_env view_case_body_context
      (tCase view_cell_info (view_cell_pred (tSort Sort.type0)) (tRel 0)
        [view_case_field_branch (view_duplicating_type view_name)]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_case_body_context
      (tCase view_cell_info (view_cell_pred (tSort Sort.type0)) (tRel 0)
        [view_case_field_branch (view_duplicating_type view_other_name)]) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_case_body_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. reflexivity. Qed.

Example attempt_retained_case_return_handles_growth
    (ht : ∥ typing view_record_env view_case_return_context
      (tCase view_cell_info (view_case_growing_predicate view_name) (tRel 0)
        [view_case_field_branch (tRel 2)]) view_case_function_type ∥)
    (hu : ∥ typing view_record_env view_case_return_context
      (tCase view_cell_info (view_case_growing_predicate view_other_name) (tRel 0)
        [view_case_field_branch (tRel 2)]) view_case_function_type ∥)
    (hAs : ∥ typing view_record_env view_case_return_context
      view_case_function_type (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. reflexivity. Qed.

Example attempt_retained_fix_body_handles_growth
    (ht : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (tFix (view_fix_growth_block view_name) 0) view_fix_growth_type ∥)
    (hu : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (tFix (view_fix_growth_block view_other_name) 0) view_fix_growth_type ∥)
    (hAs : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      view_fix_growth_type (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. reflexivity. Qed.

Example attempt_retained_fix_spine_argument_handles_growth
    (ht : ∥ typing view_record_env view_fix_argument_context
      (view_fix_applied view_name) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_fix_argument_context
      (view_fix_applied view_other_name) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_fix_argument_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. reflexivity. Qed.

Example attempt_retained_mutual_fix_second_body_skips_normalization
    (ht : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (tFix (view_mutual_fix_block view_name) 1) view_fix_growth_type ∥)
    (hu : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (tFix (view_mutual_fix_block view_other_name) 1) view_fix_growth_type ∥)
    (hAs : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      view_fix_growth_type (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. reflexivity. Qed.

Example attempt_retained_case_parameter_and_branch_reduce_together
    (ht : ∥ typing view_record_env view_case_body_context
      (tCase view_cell_info (view_cell_pred view_beta) (tRel 0)
        [view_case_field_branch (view_duplicating_type view_name)]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_case_body_context
      (tCase view_cell_info (view_cell_pred (tRel 0)) (tRel 0)
        [view_case_field_branch (view_duplicating_type view_other_name)]) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_case_body_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. reflexivity. Qed.

End FamilyTests4.


Section FamilyTests5.
Context (wfΣ : ∥ wf view_dependent_record_env ∥) (hInj : ∥ Property1 view_dependent_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_dependent_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_dependent_record_env ∥).

Example attempt_dependent_record_eta_skips_normalization
    (ht : ∥ typing view_dependent_record_env
      [vass view_name Sort.type1 view_dependent_record_type]
      (tRel 0) view_dependent_record_type ∥)
    (hu : ∥ typing view_dependent_record_env
      [vass view_name Sort.type1 view_dependent_record_type]
      view_dependent_record_value view_dependent_record_type ∥)
    (hAs : ∥ typing view_dependent_record_env
      [vass view_name Sort.type1 view_dependent_record_type]
      view_dependent_record_type (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. reflexivity. Qed.

End FamilyTests5.


Section FamilyTests6.
Context (wfΣ : ∥ wf view_empty_record_env ∥) (hInj : ∥ Property1 view_empty_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_empty_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_empty_record_env ∥).

Example attempt_empty_record_stuck_values_skip_normalization
    (ht : ∥ typing view_empty_record_env
      [vass view_name Sort.type1 view_empty_record_type;
       vass view_name Sort.type1 view_empty_record_type]
      (tRel 0) view_empty_record_type ∥)
    (hu : ∥ typing view_empty_record_env
      [vass view_name Sort.type1 view_empty_record_type;
       vass view_name Sort.type1 view_empty_record_type]
      (tRel 1) view_empty_record_type ∥)
    (hAs : ∥ typing view_empty_record_env
      [vass view_name Sort.type1 view_empty_record_type;
       vass view_name Sort.type1 view_empty_record_type]
      view_empty_record_type (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. reflexivity. Qed.

End FamilyTests6.


Section FamilyTests7.
Context (wfΣ : ∥ wf component_singleton_extra_env ∥) (hInj : ∥ Property1 component_singleton_extra_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_extra_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_extra_env ∥).

Example attempt_stuck_singleton_branch_congruence
    (ht : ∥ typing component_singleton_extra_env component_failed_guard_context
      component_failed_guard_case (component_I component_true) ∥)
    (hu : ∥ typing component_singleton_extra_env component_failed_guard_context
      component_stuck_case_zeta (component_I component_true) ∥)
    (hs : ∥ typing component_singleton_extra_env component_failed_guard_context
      (component_I component_true) (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_stuck_singleton_branch_refutation
    (ht : ∥ typing component_singleton_extra_env component_failed_guard_two_values
      (component_stuck_case (tRel 1)) (component_I component_true) ∥)
    (hu : ∥ typing component_singleton_extra_env component_failed_guard_two_values
      (component_stuck_case (tRel 2)) (component_I component_true) ∥)
    (hs : ∥ typing component_singleton_extra_env component_failed_guard_two_values
      (component_I component_true) (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.

End FamilyTests7.

Section ConstantInstances.
Context (wfΣ : ∥ wf view_const_env ∥) (hInj : ∥ Property1 view_const_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_const_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_const_env ∥).
Example attempt_constant_instances_under_constraints {Γ}
    (ht : ∥ typing view_const_env Γ (tConst view_const_kn [view_univ_a]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_const_env Γ (tConst view_const_kn [view_univ_b]) (tSort Sort.type0) ∥)
    (hs : ∥ typing view_const_env Γ (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.
End ConstantInstances.

Definition attempt_distinct_instance_env : global_env_ext := empty_ext
  {| universes := (levels_of_list [view_level_a; view_level_b], UnivConstraintSet.empty);
     declarations := view_const_env.(declarations);
     retroknowledge := Retroknowledge.empty |}.
Section DistinctInstances.
Context (wfΣ : ∥ wf attempt_distinct_instance_env ∥)
  (hInj : ∥ Property1 attempt_distinct_instance_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_distinct_instance_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_distinct_instance_env ∥).
Example attempt_constant_distinct_instances {Γ}
    (ht : ∥ typing attempt_distinct_instance_env Γ
      (tConst view_const_kn [view_univ_a]) (tSort Sort.type0) ∥)
    (hu : ∥ typing attempt_distinct_instance_env Γ
      (tConst view_const_kn [view_univ_b]) (tSort Sort.type0) ∥)
    (hs : ∥ typing attempt_distinct_instance_env Γ (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.
End DistinctInstances.

Definition attempt_fix_other_rarg : mfixpoint :=
  map (fun d => {| dname := d.(dname); dtype := d.(dtype); dbody := d.(dbody);
    dsort := d.(dsort); rarg := 1 |}) (component_fix_two_block component_false).
Section RecursiveFrames.
Context (wfΣ : ∥ wf component_recursive_env ∥) (hInj : ∥ Property1 component_recursive_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_recursive_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_recursive_env ∥).
Example attempt_fix_different_recursive_arguments
    (ht : ∥ typing component_recursive_env []
      (tFix (component_fix_two_block component_false) 0) component_fix_two_type ∥)
    (hu : ∥ typing component_recursive_env [] (tFix attempt_fix_other_rarg 0) component_fix_two_type ∥)
    (hs : ∥ typing component_recursive_env [] component_fix_two_type (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.
End RecursiveFrames.

(** Universe-equal annotations must not force deep normalization. *)
Definition attempt_metadata_sort := sType view_univ_a.
Definition attempt_metadata_env : global_env_ext := empty_ext
  {| universes := (levels_of_list [view_level_a],
       constraints_of_list [(view_univ_a, ConstraintType.Eq, Universe.make LevelExpr.set)]);
     declarations := component_recursive_env.(declarations);
     retroknowledge := Retroknowledge.empty |}.
Definition attempt_change_sort (s : sort) (d : def sort term) : def sort term :=
  {| dname := d.(dname); dtype := d.(dtype); dsort := s;
     rarg := d.(rarg); dbody := d.(dbody) |}.

Section RecursiveMetadata.
Context (wfΣ : ∥ wf attempt_metadata_env ∥) (hInj : ∥ Property1 attempt_metadata_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_metadata_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_metadata_env ∥).

Example attempt_fix_convertible_stored_sorts
    (ht : ∥ typing attempt_metadata_env component_value_context
      (component_fix_apply [component_fix_def component_false] (tRel 0)) component_B ∥)
    (hu : ∥ typing attempt_metadata_env component_value_context
      (component_fix_apply [attempt_change_sort attempt_metadata_sort
        (component_fix_def component_zeta_false)] (tRel 0)) component_B ∥)
    (hs : ∥ typing attempt_metadata_env component_value_context component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_cofix_convertible_stored_sorts
    (ht : ∥ typing attempt_metadata_env []
      (tCoFix [component_cofix_def component_false] 0) component_C ∥)
    (hu : ∥ typing attempt_metadata_env []
      (tCoFix [attempt_change_sort attempt_metadata_sort
        (component_cofix_def component_zeta_false)] 0) component_C ∥)
    (hs : ∥ typing attempt_metadata_env [] component_C (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_cofix_convertible_sorts_still_refutes_bodies
    (ht : ∥ typing attempt_metadata_env []
      (tCoFix [component_cofix_def component_false] 0) component_C ∥)
    (hu : ∥ typing attempt_metadata_env []
      (tCoFix [attempt_change_sort attempt_metadata_sort
        (component_cofix_def component_true)] 0) component_C ∥)
    (hs : ∥ typing attempt_metadata_env [] component_C (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.
End RecursiveMetadata.

(** Both the type and its stored sort in the instantiated parameter
    telescope change syntax when the instance changes. *)
Definition attempt_poly_instance : Instance.t :=
  [Universe.make (LevelExpr.make (Level.lvar 0))].
Definition attempt_poly_sort := sType (Universe.make (LevelExpr.make (Level.lvar 0))).
Definition attempt_poly_ind : inductive :=
  {| inductive_mind := (MPfile [], "AttemptPoly"); inductive_ind := 0 |}.
Definition attempt_poly_block : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 1;
     ind_params := [vass component_name (Sort.super attempt_poly_sort) (tSort attempt_poly_sort)];
     ind_bodies := [{| ind_name := "AttemptPoly"; ind_indices := []; ind_sort := attempt_poly_sort;
       ind_type := tProd component_name (Sort.super attempt_poly_sort) (Sort.super attempt_poly_sort)
         (tSort attempt_poly_sort) (tSort attempt_poly_sort);
       ind_type_sort := Sort.super attempt_poly_sort; ind_kelim := Some IntoAny;
       ind_ctors := [{| cstr_name := "pack";
         cstr_args := [vass component_name attempt_poly_sort (tRel 0)];
         cstr_indices := [];
         cstr_type := tProd component_name (Sort.super attempt_poly_sort) attempt_poly_sort
           (tSort attempt_poly_sort)
           (tProd component_name attempt_poly_sort attempt_poly_sort (tRel 0)
             (tInd attempt_poly_ind attempt_poly_instance [tRel 1]));
         cstr_arity := 1 |}];
       ind_projs := []; ind_relevance := Relevant |}];
     ind_universes := Polymorphic_ctx ([nNamed "u"], UnivConstraintSet.empty);
     ind_variance := None |}.
Definition attempt_poly_env : global_env_ext := empty_ext
  {| universes := (levels_of_list [view_level_a; view_level_b],
       constraints_of_list [(view_univ_a, ConstraintType.Eq, view_univ_b)]);
     declarations := [(attempt_poly_ind.(inductive_mind), InductiveDecl attempt_poly_block)];
     retroknowledge := Retroknowledge.empty |}.
Definition attempt_poly_context :=
  [vass component_name (Sort.super (sType view_univ_a)) (tSort (sType view_univ_a))].
Definition attempt_poly_value_context :=
  vass component_name (sType view_univ_a) (tRel 0) :: attempt_poly_context.

Section InstantiatedTelescopes.
Context (wfΣ : ∥ wf attempt_poly_env ∥) (hInj : ∥ Property1 attempt_poly_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_poly_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_poly_env ∥).

Example attempt_ind_convertible_telescope_annotations
    (ht : ∥ typing attempt_poly_env attempt_poly_context
      (tInd attempt_poly_ind [view_univ_a] [tRel 0]) (tSort (sType view_univ_a)) ∥)
    (hu : ∥ typing attempt_poly_env attempt_poly_context
      (tInd attempt_poly_ind [view_univ_b] [tRel 0]) (tSort (sType view_univ_a)) ∥)
    (hs : ∥ typing attempt_poly_env attempt_poly_context
      (tSort (sType view_univ_a)) (tSort (Sort.super (sType view_univ_a))) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_constructor_convertible_telescope_annotations
    (ht : ∥ typing attempt_poly_env attempt_poly_value_context
      (tConstruct attempt_poly_ind 0 [view_univ_a] [tRel 1; tRel 0])
      (tInd attempt_poly_ind [view_univ_a] [tRel 1]) ∥)
    (hu : ∥ typing attempt_poly_env attempt_poly_value_context
      (tConstruct attempt_poly_ind 0 [view_univ_b] [tRel 1; tRel 0])
      (tInd attempt_poly_ind [view_univ_a] [tRel 1]) ∥)
    (hs : ∥ typing attempt_poly_env attempt_poly_value_context
      (tInd attempt_poly_ind [view_univ_a] [tRel 1]) (tSort (sType view_univ_a)) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.
End InstantiatedTelescopes.

Section ProjectionInstances.
Context (wfΣ : ∥ wf view_instance_env ∥) (hInj : ∥ Property1 view_instance_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_instance_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_instance_env ∥).

Example attempt_projection_convertible_instances
    (ht : ∥ typing view_instance_env
      [vass view_name Sort.type1 (tInd view_record_ind [view_univ_a] [])]
      (tProj (mkProjection view_record_ind 0 0) [view_univ_a] [] Sort.type1 (tRel 0))
      (tSort Sort.type0) ∥)
    (hu : ∥ typing view_instance_env
      [vass view_name Sort.type1 (tInd view_record_ind [view_univ_a] [])]
      (tProj (mkProjection view_record_ind 0 0) [view_univ_b] [] Sort.type1 (tRel 0))
      (tSort Sort.type0) ∥)
    (hs : ∥ typing view_instance_env
      [vass view_name Sort.type1 (tInd view_record_ind [view_univ_a] [])]
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.
End ProjectionInstances.

Definition attempt_branch_name : aname := {| binder_name := nNamed "renamed"; binder_relevance := Relevant |}.
Definition attempt_alpha_param_case A last :=
  tCase {| ci_ind := component_param; ci_npar := 1; ci_relevance := Relevant |}
    {| pparams := [A]; pindices := []; puinst := []; psort := Sort.type0;
       pcontext := [vass component_name Sort.type1 (component_P (tRel 0))]; preturn := component_B |}
    (tRel 0)
    [{| bcontext := [vass attempt_branch_name Sort.type0 (tRel 0)]; bbody := component_false |};
     {| bcontext := [vass attempt_branch_name Sort.type0 (tRel 0)]; bbody := last |}].

Section BranchNames.
Context (wfΣ : ∥ wf component_env ∥) (hInj : ∥ Property1 component_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_env ∥).

Example attempt_branch_names_do_not_block_acceptance
    (ht : ∥ typing component_env component_param_context
      (component_param_case component_B component_false) component_B ∥)
    (hu : ∥ typing component_env component_param_context
      (attempt_alpha_param_case component_B component_zeta_false) component_B ∥)
    (hs : ∥ typing component_env component_param_context component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_branch_names_do_not_block_refutation
    (ht : ∥ typing component_env component_param_context
      (component_param_case component_B component_false) component_B ∥)
    (hu : ∥ typing component_env component_param_context
      (attempt_alpha_param_case component_zeta_B component_true) component_B ∥)
    (hs : ∥ typing component_env component_param_context component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.
End BranchNames.

Section RecursiveIndices.
Context (wfΣ : ∥ wf component_recursive_env ∥) (hInj : ∥ Property1 component_recursive_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_recursive_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_recursive_env ∥).

Example attempt_distinct_opaque_cofix_indices
    (ht : ∥ typing component_recursive_env []
      (tCoFix (component_mutual_cofix_block component_true) 0) component_C ∥)
    (hu : ∥ typing component_recursive_env []
      (tCoFix (component_mutual_cofix_block component_true) 1) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.
End RecursiveIndices.

(** The predicates have different syntax, so solving one singleton guard
    does not populate the other guard's cache entry. *)
Definition attempt_guard_alias := tLetIn component_name Sort.type1
  (component_ByProof (tRel 0)) (tSort Sort.type0) (tRel 0) (tSort Sort.type0).
Fixpoint attempt_guard_chain (alias : bool) (depth : nat) (body : term) : term :=
  match depth with
  | 0 => body
  | S n => component_singleton_case
      (if alias then attempt_guard_alias else component_ByProof (tRel 0))
      (attempt_guard_chain alias n body)
  end.

Section PairedGuards.
Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).

Example attempt_distinct_dependent_guards
    (ht : ∥ typing component_singleton_env component_singleton_dependent_context
      (attempt_guard_chain false 1 (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (hu : ∥ typing component_singleton_env component_singleton_dependent_context
      (attempt_guard_chain true 1 (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (hs : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_ByProof (tRel 0)) (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_distinct_nested_guards
    (ht : ∥ typing component_singleton_env component_singleton_dependent_context
      (attempt_guard_chain false 3 (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (hu : ∥ typing component_singleton_env component_singleton_dependent_context
      (attempt_guard_chain true 2 (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (hs : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_ByProof (tRel 0)) (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_distinct_guards_preserve_refutations
    (ht : ∥ typing component_singleton_env
      (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_chain false 2 (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (hu : ∥ typing component_singleton_env
      (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_chain true 3 (tRel 2)) (component_ByProof (tRel 0)) ∥)
    (hs : ∥ typing component_singleton_env
      (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (component_ByProof (tRel 0)) (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.
End PairedGuards.

Definition attempt_guard_family_type := tProd component_name Sort.type0 Sort.type1
  (component_ByProof component_unit) (tSort Sort.type0).
Definition attempt_guard_family_context := component_singleton_dependent_context ++
  [vass component_name Sort.type1 attempt_guard_family_type].
Definition attempt_guard_family_application alias :=
  tApp component_name Sort.type0 Sort.type1
    (component_ByProof (tRel 0)) (tSort Sort.type0) (tRel 2)
    (attempt_guard_chain alias 2 (tRel 1)).
Definition attempt_guard_product alias :=
  tProd component_name Sort.type0 Sort.type0 component_B
    (lift0 1 (attempt_guard_family_application alias)).

Definition attempt_guard_function_type :=
  tProd component_name Sort.type0 Sort.type1 component_B (tSort Sort.type0).
Definition attempt_guard_function alias :=
  tLambda component_name Sort.type0 Sort.type1 component_B (tSort Sort.type0)
    (lift0 1 (attempt_guard_family_application alias)).

Definition attempt_guard_constructor alias depth body :=
  tConstruct component_param 0 []
    [component_ByProof (tRel 0); attempt_guard_chain alias depth body].

Section PairedGuardComponents.
Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).

Example attempt_distinct_guards_in_application_arguments
    (ht : ∥ typing component_singleton_env attempt_guard_family_context
      (attempt_guard_family_application false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_family_context
      (attempt_guard_family_application true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_family_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_distinct_guards_under_product_binders
    (ht : ∥ typing component_singleton_env attempt_guard_family_context
      (attempt_guard_product false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_family_context
      (attempt_guard_product true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_family_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_distinct_guards_under_function_eta
    (ht : ∥ typing component_singleton_env attempt_guard_family_context
      (attempt_guard_function false) attempt_guard_function_type ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_family_context
      (attempt_guard_function true) attempt_guard_function_type ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_family_context
      attempt_guard_function_type (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_distinct_guards_in_constructor_arguments
    (ht : ∥ typing component_singleton_env component_singleton_dependent_context
      (attempt_guard_constructor false 2 (tRel 1)) (component_P (component_ByProof (tRel 0))) ∥)
    (hu : ∥ typing component_singleton_env component_singleton_dependent_context
      (attempt_guard_constructor true 3 (tRel 1)) (component_P (component_ByProof (tRel 0))) ∥)
    (hs : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_P (component_ByProof (tRel 0))) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_distinct_constructor_guards_preserve_refutations
    (ht : ∥ typing component_singleton_env
      (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_constructor false 2 (tRel 1)) (component_P (component_ByProof (tRel 0))) ∥)
    (hu : ∥ typing component_singleton_env
      (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_constructor true 3 (tRel 2)) (component_P (component_ByProof (tRel 0))) ∥)
    (hs : ∥ typing component_singleton_env
      (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (component_P (component_ByProof (tRel 0))) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.

Example attempt_distinct_guards_in_inductive_arguments
    (ht : ∥ typing component_singleton_env attempt_guard_family_context
      (component_P (attempt_guard_family_application false)) (tSort Sort.type1) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_family_context
      (component_P (attempt_guard_family_application true)) (tSort Sort.type1) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_family_context
      (tSort Sort.type1) (tSort (Sort.super Sort.type1)) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.
End PairedGuardComponents.

Definition attempt_case_metadata inst ps t :=
  match t with
  | tCase ci p c brs => tCase ci
      {| pparams := p.(pparams); pindices := p.(pindices); puinst := inst; psort := ps;
         pcontext := p.(pcontext); preturn := p.(preturn) |} c brs
  | _ => t
  end.

Section CaseSortMetadata.
Context (wfΣ : ∥ wf attempt_metadata_env ∥) (hInj : ∥ Property1 attempt_metadata_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_metadata_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_metadata_env ∥).

Example attempt_case_convertible_predicate_sorts
    (ht : ∥ typing attempt_metadata_env component_value_context
      (component_value_case (tRel 0) component_true) component_B ∥)
    (hu : ∥ typing attempt_metadata_env component_value_context
      (attempt_case_metadata [] attempt_metadata_sort
        (component_value_case (tRel 0) component_true)) component_B ∥)
    (hs : ∥ typing attempt_metadata_env component_value_context component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_case_convertible_sorts_with_changed_branch
    (ht : ∥ typing attempt_metadata_env component_value_context
      (component_value_case (tRel 0) component_false) component_B ∥)
    (hu : ∥ typing attempt_metadata_env component_value_context
      (attempt_case_metadata [] attempt_metadata_sort
        (component_value_case (tRel 0) component_zeta_false)) component_B ∥)
    (hs : ∥ typing attempt_metadata_env component_value_context component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_case_convertible_sorts_refute_changed_branch
    (ht : ∥ typing attempt_metadata_env component_value_context
      (component_value_case (tRel 0) component_true) component_B ∥)
    (hu : ∥ typing attempt_metadata_env component_value_context
      (attempt_case_metadata [] attempt_metadata_sort
        (component_value_case (tRel 0) component_zeta_false)) component_B ∥)
    (hs : ∥ typing attempt_metadata_env component_value_context component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.
End CaseSortMetadata.

Definition attempt_poly_case_context :=
  vass component_name (sType view_univ_a) (tInd attempt_poly_ind [view_univ_a] [tRel 0]) ::
  attempt_poly_context.
Definition attempt_poly_case inst ps :=
  tCase {| ci_ind := attempt_poly_ind; ci_npar := 1; ci_relevance := Relevant |}
    {| pparams := [tRel 1]; pindices := []; puinst := inst; psort := ps;
       pcontext := [vass component_name attempt_poly_sort
         (tInd attempt_poly_ind attempt_poly_instance [tRel 0])]; preturn := tRel 2 |}
    (tRel 0)
    [{| bcontext := [vass component_name attempt_poly_sort (tRel 0)]; bbody := tRel 0 |}].

Definition attempt_poly_case_zeta_branch inst ps :=
  match attempt_poly_case inst ps with
  | tCase ci p c brs => tCase ci p c
      (map (fun br => {| bcontext := br.(bcontext);
        bbody := tLetIn component_name ps br.(bbody) (tRel 2) (tRel 0) (tRel 3) |}) brs)
  | t => t
  end.

Section CaseInstanceMetadata.
Context (wfΣ : ∥ wf attempt_poly_env ∥) (hInj : ∥ Property1 attempt_poly_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_poly_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_poly_env ∥).

Example attempt_case_convertible_instances_and_sorts
    (ht : ∥ typing attempt_poly_env attempt_poly_case_context
      (attempt_poly_case [view_univ_a] (sType view_univ_a)) (tRel 1) ∥)
    (hu : ∥ typing attempt_poly_env attempt_poly_case_context
      (attempt_poly_case [view_univ_b] (sType view_univ_b)) (tRel 1) ∥)
    (hs : ∥ typing attempt_poly_env attempt_poly_case_context (tRel 1) (tSort (sType view_univ_a)) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_case_convertible_instances_with_changed_branch
    (ht : ∥ typing attempt_poly_env attempt_poly_case_context
      (attempt_poly_case [view_univ_a] (sType view_univ_a)) (tRel 1) ∥)
    (hu : ∥ typing attempt_poly_env attempt_poly_case_context
      (attempt_poly_case_zeta_branch [view_univ_b] (sType view_univ_b)) (tRel 1) ∥)
    (hs : ∥ typing attempt_poly_env attempt_poly_case_context (tRel 1) (tSort (sType view_univ_a)) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.
End CaseInstanceMetadata.

Definition attempt_guard_record_env : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations := view_record_env.(declarations) ++ component_singleton_env.(declarations);
     retroknowledge := Retroknowledge.empty |}.
Definition attempt_guard_record alias :=
  tConstruct view_record_ind 0 [] [attempt_guard_family_application alias].

Section PairedGuardRecord.
Context (wfΣ : ∥ wf attempt_guard_record_env ∥) (hInj : ∥ Property1 attempt_guard_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_guard_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_guard_record_env ∥).

Example attempt_distinct_guards_under_record_eta
    (ht : ∥ typing attempt_guard_record_env attempt_guard_family_context
      (attempt_guard_record false) view_record_type ∥)
    (hu : ∥ typing attempt_guard_record_env attempt_guard_family_context
      (attempt_guard_record true) view_record_type ∥)
    (hs : ∥ typing attempt_guard_record_env attempt_guard_family_context
      view_record_type (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.
End PairedGuardRecord.

Definition attempt_guard_case_context := attempt_guard_family_context ++
  [vass component_name Sort.type0 component_B].
Definition attempt_guard_case first second :=
  tCase {| ci_ind := component_bool; ci_npar := 0; ci_relevance := Relevant |}
    {| pparams := []; pindices := []; puinst := []; psort := Sort.type1;
       pcontext := [vass component_name Sort.type0 component_B]; preturn := tSort Sort.type0 |}
    (tRel 3) [component_branch first; component_branch second].
Definition attempt_guard_other_argument :=
  tApp component_name Sort.type0 Sort.type1 (component_ByProof (tRel 0)) (tSort Sort.type0)
    (tRel 2) (attempt_guard_chain true 3 (tRel 4)).
Definition attempt_guard_param_case_context := attempt_guard_family_context ++
  [vass component_name Sort.type1 (component_P component_B)].
Definition attempt_guard_param_case A alias :=
  tCase {| ci_ind := component_param; ci_npar := 1; ci_relevance := Relevant |}
    {| pparams := [A]; pindices := []; puinst := []; psort := Sort.type1;
       pcontext := [vass component_name Sort.type1 (component_P (tRel 0))]; preturn := tSort Sort.type0 |}
    (tRel 3)
    [{| bcontext := [vass component_name Sort.type0 (tRel 0)]; bbody := tSort sSProp |};
     {| bcontext := [vass view_other_name Sort.type0 (tRel 0)];
         bbody := lift0 1 (attempt_guard_family_application alias) |}].

Section PairedGuardCases.
Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).

Example attempt_distinct_guards_in_case_branches
    (ht : ∥ typing component_singleton_env attempt_guard_case_context
      (attempt_guard_case (attempt_guard_family_application false) (tSort sSProp)) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_case_context
      (attempt_guard_case (attempt_guard_family_application true) (tSort sSProp)) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_case_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_distinct_guards_in_later_case_branch_refute
    (ht : ∥ typing component_singleton_env
      (attempt_guard_case_context ++ [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_case (tSort sSProp) (attempt_guard_family_application false)) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env
      (attempt_guard_case_context ++ [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_case (tSort sSProp) attempt_guard_other_argument) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env
      (attempt_guard_case_context ++ [vass component_name Sort.type0 (component_ByProof component_unit)])
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.

Example attempt_distinct_guards_in_converted_branch_contexts
    (ht : ∥ typing component_singleton_env attempt_guard_param_case_context
      (attempt_guard_param_case component_B false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_param_case_context
      (attempt_guard_param_case component_zeta_B true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_param_case_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.
End PairedGuardCases.

Definition attempt_guard_case_metadata_env : global_env_ext := empty_ext
  {| universes := attempt_metadata_env.(universes);
     declarations := component_singleton_env.(declarations);
     retroknowledge := Retroknowledge.empty |}.

Section PairedGuardCaseMetadata.
Context (wfΣ : ∥ wf attempt_guard_case_metadata_env ∥) (hInj : ∥ Property1 attempt_guard_case_metadata_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_guard_case_metadata_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_guard_case_metadata_env ∥).

Example attempt_distinct_guards_in_cases_with_convertible_sorts
    (ht : ∥ typing attempt_guard_case_metadata_env attempt_guard_case_context
      (attempt_guard_case (attempt_guard_family_application false) (tSort sSProp)) (tSort Sort.type0) ∥)
    (hu : ∥ typing attempt_guard_case_metadata_env attempt_guard_case_context
      (attempt_case_metadata [] (Sort.super attempt_metadata_sort)
        (attempt_guard_case (attempt_guard_family_application true) (tSort sSProp))) (tSort Sort.type0) ∥)
    (hs : ∥ typing attempt_guard_case_metadata_env attempt_guard_case_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.
End PairedGuardCaseMetadata.

Definition attempt_guard_projection_context :=
  vass component_name Sort.type1
    (tInd view_par_ind [] [attempt_guard_family_application false]) :: attempt_guard_family_context.
Definition attempt_guard_parameter_projection alias :=
  view_par_proj [lift0 1 (attempt_guard_family_application alias)] (tRel 0).
Definition attempt_guard_observed_type := tInd view_par_ind [] [component_B].
Definition attempt_guard_observer_type := tProd component_name Sort.type0 Sort.type1
  (component_ByProof component_unit) attempt_guard_observed_type.
Definition attempt_guard_observer_context := component_singleton_dependent_context ++
  [vass component_name Sort.type1 attempt_guard_observer_type;
   vass component_name Sort.type0 (component_ByProof component_unit)].
Definition attempt_guard_observed_projection alias body :=
  view_par_proj [component_B]
    (tApp component_name Sort.type0 Sort.type1 (component_ByProof (tRel 0)) attempt_guard_observed_type
      (tRel 2) (attempt_guard_chain alias 2 body)).

Section PairedGuardProjections.
Context (wfΣ : ∥ wf attempt_guard_record_env ∥) (hInj : ∥ Property1 attempt_guard_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_guard_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_guard_record_env ∥).

Example attempt_distinct_guards_in_projection_parameters
    (ht : ∥ typing attempt_guard_record_env attempt_guard_projection_context
      (attempt_guard_parameter_projection false) (lift0 1 (attempt_guard_family_application false)) ∥)
    (hu : ∥ typing attempt_guard_record_env attempt_guard_projection_context
      (attempt_guard_parameter_projection true) (lift0 1 (attempt_guard_family_application false)) ∥)
    (hs : ∥ typing attempt_guard_record_env attempt_guard_projection_context
      (lift0 1 (attempt_guard_family_application false)) (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_distinct_guards_in_projection_scrutinees
    (ht : ∥ typing attempt_guard_record_env attempt_guard_observer_context
      (attempt_guard_observed_projection false (tRel 1)) component_B ∥)
    (hu : ∥ typing attempt_guard_record_env attempt_guard_observer_context
      (attempt_guard_observed_projection true (tRel 1)) component_B ∥)
    (hs : ∥ typing attempt_guard_record_env attempt_guard_observer_context component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example attempt_distinct_guards_in_projection_scrutinees_refute
    (ht : ∥ typing attempt_guard_record_env attempt_guard_observer_context
      (attempt_guard_observed_projection false (tRel 1)) component_B ∥)
    (hu : ∥ typing attempt_guard_record_env attempt_guard_observer_context
      (attempt_guard_observed_projection true (tRel 3)) component_B ∥)
    (hs : ∥ typing attempt_guard_record_env attempt_guard_observer_context component_B (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.
End PairedGuardProjections.

Definition attempt_guard_bool_function_type := tProd component_name Sort.type0 Sort.type0
  (component_ByProof component_unit) component_B.
Definition attempt_guard_nested_case_context := component_singleton_dependent_context ++
  [vass component_name Sort.type0 attempt_guard_bool_function_type;
   vass component_name Sort.type0 component_B].
Definition attempt_guard_bool_application alias :=
  tApp component_name Sort.type0 Sort.type0 (component_ByProof (tRel 0)) component_B (tRel 2)
    (attempt_guard_chain alias 2 (tRel 1)).
Definition attempt_guard_case_bool alias :=
  tCase {| ci_ind := component_bool; ci_npar := 0; ci_relevance := Relevant |}
    {| pparams := []; pindices := []; puinst := []; psort := Sort.type0;
       pcontext := [vass component_name Sort.type0 component_B]; preturn := component_B |}
    (tRel 3) [component_branch (attempt_guard_bool_application alias); component_branch component_false].

Definition attempt_guard_nested_case alias :=
  tCase {| ci_ind := component_bool; ci_npar := 0; ci_relevance := Relevant |}
    {| pparams := []; pindices := []; puinst := []; psort := Sort.type1;
       pcontext := [vass component_name Sort.type0 component_B]; preturn := tSort Sort.type0 |}
    (attempt_guard_case_bool alias)
    [component_branch component_B; component_branch (tSort sSProp)].

Section PairedGuardNestedCase.
Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).

Example attempt_distinct_guards_in_nested_case_scrutinees
    (ht : ∥ typing component_singleton_env attempt_guard_nested_case_context
      (attempt_guard_nested_case false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_nested_case_context
      (attempt_guard_nested_case true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_nested_case_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.
End PairedGuardNestedCase.

Definition attempt_guard_fix_inner := tProd component_name Sort.type0 Sort.type1
  (component_ByProof component_unit) (tSort Sort.type0).
Definition attempt_guard_fix_type := tProd component_name Sort.type0 Sort.type1 component_B attempt_guard_fix_inner.
Definition attempt_guard_fix_block := [{| dname := component_name; dtype := attempt_guard_fix_type; dsort := Sort.type1;
  rarg := 0; dbody := tLambda component_name Sort.type0 Sort.type1 component_B attempt_guard_fix_inner
    (tLambda component_name Sort.type0 Sort.type1 (component_ByProof component_unit) (tSort Sort.type0) component_B) |}].
Definition attempt_guard_fix_context := component_singleton_dependent_context ++ [vass component_name Sort.type0 component_B].
Definition attempt_guard_fix_application alias :=
  tApp component_name Sort.type0 Sort.type1 (component_ByProof (tRel 0)) (tSort Sort.type0)
    (tApp component_name Sort.type0 Sort.type1 component_B attempt_guard_fix_inner (tFix attempt_guard_fix_block 0) (tRel 2))
    (attempt_guard_chain alias 2 (tRel 1)).

Definition attempt_guard_fix_body_type := tProd component_name Sort.type0 Sort.type1 component_B (tSort Sort.type0).
Definition attempt_guard_fix_body_block alias := [{| dname := component_name;
  dtype := attempt_guard_fix_body_type; dsort := Sort.type1; rarg := 0;
  dbody := tLambda component_name Sort.type0 Sort.type1 component_B (tSort Sort.type0)
    (lift0 2 (attempt_guard_family_application alias)) |}].
Definition attempt_guard_fix_body alias := tApp component_name Sort.type0 Sort.type1 component_B (tSort Sort.type0)
  (tFix (attempt_guard_fix_body_block alias) 0) (tRel 3).

Section PairedGuardFixpoints.
Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).
Example attempt_distinct_guards_in_nonrecursive_fix_argument
    (ht : ∥ typing component_singleton_env attempt_guard_fix_context
      (attempt_guard_fix_application false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_fix_context
      (attempt_guard_fix_application true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_fix_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.
Example attempt_distinct_guards_in_fix_bodies
    (ht : ∥ typing component_singleton_env attempt_guard_case_context
      (attempt_guard_fix_body false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_case_context
      (attempt_guard_fix_body true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_case_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.
Example attempt_distinct_guards_in_fix_arguments_refute
    (ht : ∥ typing component_singleton_env (attempt_guard_fix_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_fix_application false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env (attempt_guard_fix_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (tApp component_name Sort.type0 Sort.type1 (component_ByProof (tRel 0)) (tSort Sort.type0)
        (tApp component_name Sort.type0 Sort.type1 component_B attempt_guard_fix_inner
          (tFix attempt_guard_fix_block 0) (tRel 2))
        (attempt_guard_chain true 2 (tRel 3))) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env (attempt_guard_fix_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.
End PairedGuardFixpoints.

Definition attempt_guard_cofix_env : global_env_ext := empty_ext
  {| universes := ContextSet.empty;
     declarations := (component_coind.(inductive_mind), InductiveDecl component_coind_block) ::
       component_singleton_env.(declarations);
     retroknowledge := Retroknowledge.empty |}.
Definition attempt_guard_cofix_function_type := tProd component_name Sort.type0 Sort.type0
  (component_ByProof component_unit) component_C.
Definition attempt_guard_cofix_function_block := [{| dname := component_name;
  dtype := attempt_guard_cofix_function_type; dsort := Sort.type0; rarg := 0;
  dbody := tLambda component_name Sort.type0 Sort.type0 (component_ByProof component_unit) component_C
    (component_next component_false) |}].
Definition attempt_guard_cofix_application alias body :=
  tApp component_name Sort.type0 Sort.type0 (component_ByProof (tRel 0)) component_C
    (tCoFix attempt_guard_cofix_function_block 0) (attempt_guard_chain alias 2 body).
Definition attempt_guard_cofix_body_block alias := [{| dname := component_name;
  dtype := component_C; dsort := Sort.type0; rarg := 0;
  dbody := component_next (lift0 1 (attempt_guard_bool_application alias)) |}].

Section PairedGuardCofixpoints.
Context (wfΣ : ∥ wf attempt_guard_cofix_env ∥) (hInj : ∥ Property1 attempt_guard_cofix_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_guard_cofix_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_guard_cofix_env ∥).
Example attempt_distinct_guards_in_cofix_arguments
    (ht : ∥ typing attempt_guard_cofix_env component_singleton_dependent_context
      (attempt_guard_cofix_application false (tRel 1)) component_C ∥)
    (hu : ∥ typing attempt_guard_cofix_env component_singleton_dependent_context
      (attempt_guard_cofix_application true (tRel 1)) component_C ∥)
    (hs : ∥ typing attempt_guard_cofix_env component_singleton_dependent_context component_C (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example total_distinct_guards_in_cofix_arguments
    (ht : ∥ typing attempt_guard_cofix_env component_singleton_dependent_context
      (attempt_guard_cofix_application false (tRel 1)) component_C ∥)
    (hu : ∥ typing attempt_guard_cofix_env component_singleton_dependent_context
      (attempt_guard_cofix_application true (tRel 1)) component_C ∥)
    (hs : ∥ typing attempt_guard_cofix_env component_singleton_dependent_context component_C (tSort Sort.type0) ∥) :
  family_complete_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.
Example attempt_distinct_guards_in_cofix_bodies
    (ht : ∥ typing attempt_guard_cofix_env attempt_guard_nested_case_context
      (tCoFix (attempt_guard_cofix_body_block false) 0) component_C ∥)
    (hu : ∥ typing attempt_guard_cofix_env attempt_guard_nested_case_context
      (tCoFix (attempt_guard_cofix_body_block true) 0) component_C ∥)
    (hs : ∥ typing attempt_guard_cofix_env attempt_guard_nested_case_context component_C (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.
Example attempt_distinct_guards_in_cofix_arguments_refute
    (ht : ∥ typing attempt_guard_cofix_env (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_cofix_application false (tRel 1)) component_C ∥)
    (hu : ∥ typing attempt_guard_cofix_env (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_cofix_application true (tRel 2)) component_C ∥)
    (hs : ∥ typing attempt_guard_cofix_env (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)]) component_C (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.
End PairedGuardCofixpoints.

Definition attempt_guard_function_domain (A : term) :=
  tProd component_name Sort.type0 Sort.type1 A (tSort Sort.type0).
Definition attempt_guard_function_observer_type :=
  tProd component_name Sort.type1 Sort.type1
    (attempt_guard_function_domain (component_ByProof component_unit)) (tSort Sort.type0).
Definition attempt_guard_function_observer_context := attempt_guard_family_context ++
  [vass component_name Sort.type1 attempt_guard_function_observer_type].
Definition attempt_guard_function_argument A alias :=
  tLambda component_name Sort.type0 Sort.type1 A (tSort Sort.type0)
    (lift0 1 (attempt_guard_family_application alias)).
Definition attempt_guard_observe_function A alias :=
  tApp component_name Sort.type1 Sort.type1 (attempt_guard_function_domain A) (tSort Sort.type0)
    (tRel 3) (attempt_guard_function_argument A alias).

Section PairedGuardFunctionAnnotations.
Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).
Example attempt_function_eta_with_convertible_assigned_products
    (ht : ∥ typing component_singleton_env attempt_guard_function_observer_context
      (attempt_guard_observe_function (component_ByProof component_unit) false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_function_observer_context
      (attempt_guard_observe_function (component_ByProof (tRel 0)) true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_function_observer_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example total_function_eta_with_convertible_assigned_products
    (ht : ∥ typing component_singleton_env attempt_guard_function_observer_context
      (attempt_guard_observe_function (component_ByProof component_unit) false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_function_observer_context
      (attempt_guard_observe_function (component_ByProof (tRel 0)) true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_function_observer_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_complete_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.
Example attempt_function_eta_with_convertible_products_refutes_bodies
    (ht : ∥ typing component_singleton_env (attempt_guard_function_observer_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_observe_function (component_ByProof component_unit) false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env (attempt_guard_function_observer_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (tApp component_name Sort.type1 Sort.type1
        (attempt_guard_function_domain (component_ByProof (tRel 0))) (tSort Sort.type0) (tRel 3)
        (tLambda component_name Sort.type0 Sort.type1 (component_ByProof (tRel 0)) (tSort Sort.type0)
          (lift0 1 attempt_guard_other_argument))) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env (attempt_guard_function_observer_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.
End PairedGuardFunctionAnnotations.

Definition attempt_guard_parameterized_record A := tInd view_par_ind [] [A].
Definition attempt_guard_record_function_type := tProd component_name Sort.type0 Sort.type1
  (component_ByProof component_unit)
  (attempt_guard_parameterized_record (component_ByProof component_unit)).
Definition attempt_guard_record_observer_type := tProd component_name Sort.type1 Sort.type1
  (attempt_guard_parameterized_record (component_ByProof component_unit)) (tSort Sort.type0).
Definition attempt_guard_record_observer_context := component_singleton_dependent_context ++
  [vass component_name Sort.type1 attempt_guard_record_function_type;
   vass component_name Sort.type1 attempt_guard_record_observer_type].
Definition attempt_guard_record_application (dependent : bool) alias :=
  tApp component_name Sort.type0 Sort.type1 (component_ByProof (tRel 0))
    (attempt_guard_parameterized_record (component_ByProof (if dependent then tRel 1 else component_unit)))
    (tRel 2) (attempt_guard_chain alias 2 (tRel 1)).
Definition attempt_guard_observe_record (dependent : bool) alias :=
  tApp component_name Sort.type1 Sort.type1
    (attempt_guard_parameterized_record (component_ByProof (if dependent then tRel 0 else component_unit)))
    (tSort Sort.type0) (tRel 3) (attempt_guard_record_application dependent alias).

Section PairedGuardRecordAnnotations.
Context (wfΣ : ∥ wf attempt_guard_record_env ∥) (hInj : ∥ Property1 attempt_guard_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_guard_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_guard_record_env ∥).
Example attempt_record_eta_with_convertible_assigned_parameters
    (ht : ∥ typing attempt_guard_record_env attempt_guard_record_observer_context
      (attempt_guard_observe_record false false) (tSort Sort.type0) ∥)
    (hu : ∥ typing attempt_guard_record_env attempt_guard_record_observer_context
      (attempt_guard_observe_record true true) (tSort Sort.type0) ∥)
    (hs : ∥ typing attempt_guard_record_env attempt_guard_record_observer_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.

Example total_record_eta_with_convertible_assigned_parameters
    (ht : ∥ typing attempt_guard_record_env attempt_guard_record_observer_context
      (attempt_guard_observe_record false false) (tSort Sort.type0) ∥)
    (hu : ∥ typing attempt_guard_record_env attempt_guard_record_observer_context
      (attempt_guard_observe_record true true) (tSort Sort.type0) ∥)
    (hs : ∥ typing attempt_guard_record_env attempt_guard_record_observer_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_complete_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. reflexivity. Qed.
Example attempt_record_eta_with_convertible_parameters_refutes_fields
    (ht : ∥ typing attempt_guard_record_env (attempt_guard_record_observer_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_observe_record false false) (tSort Sort.type0) ∥)
    (hu : ∥ typing attempt_guard_record_env (attempt_guard_record_observer_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (tApp component_name Sort.type1 Sort.type1
        (attempt_guard_parameterized_record (component_ByProof (tRel 0))) (tSort Sort.type0) (tRel 3)
        (tApp component_name Sort.type0 Sort.type1 (component_ByProof (tRel 0))
          (attempt_guard_parameterized_record (component_ByProof (tRel 1))) (tRel 2)
          (attempt_guard_chain true 2 (tRel 4)))) (tSort Sort.type0) ∥)
    (hs : ∥ typing attempt_guard_record_env (attempt_guard_record_observer_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.
End PairedGuardRecordAnnotations.

(** A block mismatch must remain decidable after paired comparisons of its
    dependent application annotations. *)
Definition attempt_guard_recursive_result_context :=
  vass component_name Sort.type0 (attempt_guard_family_application false) ::
  (attempt_guard_family_context ++
    [vass component_name Sort.type0 component_B; vass component_name Sort.type0 component_B]).
Definition attempt_guard_recursive_result alias := lift0 1 (attempt_guard_family_application alias).
Definition attempt_guard_recursive_result_type alias :=
  tProd component_name Sort.type0 Sort.type0 component_B
    (tProd component_name Sort.type0 Sort.type0 component_B
      (lift0 2 (attempt_guard_recursive_result alias))).
Definition attempt_guard_recursive_result_block alias recursive_argument :=
  [{| dname := component_name; dtype := attempt_guard_recursive_result_type alias;
      dsort := Sort.type0; rarg := recursive_argument;
      dbody := lift0 1
        (tLambda component_name Sort.type0 Sort.type0 component_B
          (tProd component_name Sort.type0 Sort.type0 component_B
            (lift0 2 (attempt_guard_recursive_result alias)))
          (tLambda component_name Sort.type0 Sort.type0 component_B
            (lift0 2 (attempt_guard_recursive_result alias)) (tRel 2))) |}].
Definition attempt_guard_recursive_result_application alias recursive_argument :=
  tApp component_name Sort.type0 Sort.type0 component_B
    (lift0 1 (attempt_guard_recursive_result alias))
    (tApp component_name Sort.type0 Sort.type0 component_B
      (tProd component_name Sort.type0 Sort.type0 component_B
        (lift0 2 (attempt_guard_recursive_result alias)))
      (tFix (attempt_guard_recursive_result_block alias recursive_argument) 0) (tRel 4)) (tRel 5).

Section PairedGuardRecursiveMetadata.
Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).
Example attempt_recursive_metadata_refutation_after_paired_codomain_guards
    (ht : ∥ typing component_singleton_env attempt_guard_recursive_result_context
      (attempt_guard_recursive_result_application false 0) (attempt_guard_recursive_result false) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_recursive_result_context
      (attempt_guard_recursive_result_application true 1) (attempt_guard_recursive_result false) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_recursive_result_context
      (attempt_guard_recursive_result false) (tSort Sort.type0) ∥) :
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. reflexivity. Qed.
End PairedGuardRecursiveMetadata.

(** Head recognition also works when no singleton guard is available. *)
Section BlockedFixHeadRecognition.
Context (wfΣ : ∥ wf component_recursive_env ∥) (hInj : ∥ Property1 component_recursive_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_recursive_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_recursive_env ∥).
Local Definition no_guards : typed_view_attempt (Σ := component_recursive_env) :=
  fun _ _ _ _ _ _ _ _ => None.
Example attempt_recognizes_bare_unsaturated_fix
    (ht : ∥ typing component_recursive_env []
      (tFix (component_fix_block component_false) 0) component_function_type ∥) :
  match guarded_neutral_head_typed_using wfΣ hInj hNorm hComparison no_guards _ ht with
  | Some _ => true | None => false end = true.
Proof. reflexivity. Qed.
Example attempt_recognizes_partially_applied_fix
    (ht : ∥ typing component_recursive_env []
      (tApp component_name Sort.type0 Sort.type0 component_B component_function_type
        (tFix component_fix_later_block 0) component_true) component_function_type ∥) :
  match guarded_neutral_head_typed_using wfΣ hInj hNorm hComparison no_guards _ ht with
  | Some _ => true | None => false end = true.
Proof. reflexivity. Qed.
End BlockedFixHeadRecognition.

Definition attempt_irrelevant_fix_type :=
  tProd component_irrelevant_name sSProp Sort.type0 component_U component_B.
Definition attempt_irrelevant_fix_block :=
  [{| dname := component_name; dtype := attempt_irrelevant_fix_type;
      dsort := Sort.type0; rarg := 0;
      dbody := tLambda component_irrelevant_name sSProp Sort.type0 component_U component_B component_true |}].
Definition attempt_irrelevant_fix :=
  tApp component_irrelevant_name sSProp Sort.type0 component_U component_B
    (tFix attempt_irrelevant_fix_block 0) component_unit.
Section IrrelevantFixHeadRecognition.
Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).
Example attempt_recognizes_irrelevant_recursive_argument
    (ht : ∥ typing component_singleton_env [] attempt_irrelevant_fix component_B ∥) :
  match guarded_neutral_head_typed_using wfΣ hInj hNorm hComparison
    (fun _ _ _ _ _ _ _ _ => None) _ ht with
  | Some _ => true | None => false end = true.
Proof. reflexivity. Qed.
End IrrelevantFixHeadRecognition.

Section RecursiveEmptyCaseHeadRecognition.
Context (wfΣ : ∥ wf view_empty_sprop_env ∥) (hInj : ∥ Property1 view_empty_sprop_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_empty_sprop_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_empty_sprop_env ∥).
Example attempt_recursive_reader_recognizes_empty_irrelevant_case
    (ht : ∥ typing view_empty_sprop_env view_empty_sprop_context
      (view_empty_sprop_case (tRel 0)) (tSort Sort.type0) ∥) :
  match guarded_neutral_body_using wfΣ hInj hNorm hComparison
    (fun _ _ _ _ _ _ _ _ => None) view_empty_sprop_context _
    (fun _ _ _ _ => None) _ ht with
  | Some _ => true | None => false end = true.
Proof. reflexivity. Qed.
End RecursiveEmptyCaseHeadRecognition.

(** A right guard is cached in its original context. Transporting its neutral
    evidence must not run that guard again in the common context. *)
Local Open Scope string_scope.
Definition attempt_common_guard_context := component_failed_guard_context ++
  [vass component_name Sort.type0 (component_I component_true)].
Definition attempt_own_guard_context := component_failed_guard_context ++
  [vass {| binder_name := nNamed "own"; binder_relevance := Relevant |}
    Sort.type0 (component_I component_true)].
Section NeutralHeadContextTransport.
Context (wfΣ : ∥ wf component_singleton_extra_env ∥) (hInj : ∥ Property1 component_singleton_extra_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_extra_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_extra_env ∥).
Local Definition own_context_guards : typed_view_attempt (Σ := component_singleton_extra_env) :=
  fun Γ t u A s ht hu hs =>
    if eqb Γ attempt_own_guard_context then
      try_isconv_term_view_congruence wfΣ hInj hNorm hComparison Γ t u A s ht hu hs
    else None.
Context
 (ht : ∥ typing component_singleton_extra_env attempt_common_guard_context (tRel 2) (component_I component_true) ∥)
 (hu : ∥ typing component_singleton_extra_env attempt_common_guard_context component_failed_guard_case (component_I component_true) ∥)
 (hs : ∥ typing component_singleton_extra_env attempt_common_guard_context (component_I component_true) (tSort Sort.type0) ∥)
 (own : ∥ typing component_singleton_extra_env attempt_own_guard_context component_failed_guard_case (component_I component_true) ∥)
 (ownSort : ∥ typing component_singleton_extra_env attempt_own_guard_context (component_I component_true) (tSort Sort.type0) ∥)
 (contexts : ∥ conv_ctx component_singleton_extra_env attempt_common_guard_context attempt_own_guard_context ∥).
Local Definition guarded_common_request : view_problem (Σ := component_singleton_extra_env) :=
 {| problem_context := attempt_common_guard_context;
    problem_left := tRel 2; problem_right := component_failed_guard_case;
    problem_type := component_I component_true; problem_sort := Sort.type0;
    problem_kind := CompareValue; problem_left_typed := ht; problem_right_typed := hu;
    problem_type_sorted := hs |}.
Local Definition guarded_origin_request : origin_view_problem (Σ := component_singleton_extra_env) :=
 {| origin_request := guarded_common_request;
    request_origin := @Build_view_problem_origin _ gc component_singleton_extra_env guarded_common_request
      attempt_own_guard_context (component_I component_true) Sort.type0 own ownSort contexts |}.
Example attempt_common_context_has_no_cached_guard :
 guarded_neutral_head_typed_using wfΣ hInj hNorm hComparison own_context_guards _ hu = None.
Proof. reflexivity. Qed.
Example attempt_transports_original_right_neutral_head
 (supported : origin_forest_supported guarded_origin_request) :
 match try_origin_neutral_frame wfΣ hInj hNorm hComparison own_context_guards guarded_origin_request supported with
 | Some _ => true | None => false end = true.
Proof. reflexivity. Qed.
End NeutralHeadContextTransport.

End GuardParameters.
