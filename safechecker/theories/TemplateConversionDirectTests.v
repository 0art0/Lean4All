(* Distributed under the terms of the MIT license. *)
(** Tests of the fuelled direct checker.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

(** * [TemplateConversionParityTests] *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes UnivConstraintType uGraph.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICReflect.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require PCUICSafeConversionComplete PCUICComponentRefutationTests PCUICSafeConversionViewTests TemplateConversion PCUICSafeConversionAttemptTests.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
Module TemplateConversionParityTests.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** The same inputs and expected verdicts as the certified comparison suite.
    Supplied typing witnesses are retained to share fixtures; the raw checker
    does not inspect them. One annotation-erasure collision is asserted as an
    explicit difference, rather than excluded from the suite. *)
Import utils.
Import config BasicAst Universes UnivConstraintType uGraph.
Import PCUICAst PCUICTyping PCUICReflect.
Import PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
Import PCUICSafeConversionComplete PCUICComponentRefutationTests PCUICSafeConversionViewTests.
Import PCUICToTemplate.
Import TemplateConversion PCUICSafeConversionAttemptTests.
Set Default Goal Selector "!".
#[local] Existing Instance sprop_checker_flags.

Definition direct_family_answer {Σ : global_env_ext} {Γ t u A s}
    (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
    (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
    (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hs : ∥ typing Σ Γ A (tSort s) ∥) :=
  match trans_global Σ with
  | Some (env,_) => isconv_template_direct env.(Ast.Env.declarations)
      (template_constraint_universes Σ) 256
      (trans_local Γ) (trans A) s (trans t) (trans u)
  | None => None end.

Example projection_parameter_annotations_have_identical_erasure :
  trans (view_par_proj [tInd view_record_ind [] []] (tRel 0)) =
  trans (view_par_proj [view_boxed_record] (tRel 0)).
Proof. reflexivity. Qed.

Section FamilyTests0.

Context (wfΣ : ∥ wf component_env ∥) (hInj : ∥ Property1 component_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_env ∥).


Example direct_attempt_case_return_refutation
    (ht : ∥ typing component_env component_return_context component_return_left (component_I (tRel 0)) ∥)
    (hu : ∥ typing component_env component_return_context component_return_right (component_I (tRel 0)) ∥)
    (hs : ∥ typing component_env component_return_context (component_I (tRel 0)) (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_total_case_return_refutation
    (ht : ∥ typing component_env component_return_context component_return_left (component_I (tRel 0)) ∥)
    (hu : ∥ typing component_env component_return_context component_return_right (component_I (tRel 0)) ∥)
    (hs : ∥ typing component_env component_return_context (component_I (tRel 0)) (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_complete_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_later_case_branch_refutation
    (ht : ∥ typing component_env component_value_context (component_value_case (tRel 0) component_true) component_B ∥)
    (hu : ∥ typing component_env component_value_context (component_value_case (tRel 0) component_false) component_B ∥)
    (hs : ∥ typing component_env component_value_context component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_parameterized_later_branch_refutation
    (ht : ∥ typing component_env component_param_context
      (component_param_case component_B component_true) component_B ∥)
    (hu : ∥ typing component_env component_param_context
      (component_param_case component_zeta_B component_false) component_B ∥)
    (hs : ∥ typing component_env component_param_context component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_relevant_iota_left_skips_normalization
    (ht : ∥ typing component_env []
      (component_value_case component_true component_true) component_B ∥)
    (hu : ∥ typing component_env [] component_true component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_relevant_iota_right_skips_normalization
    (ht : ∥ typing component_env [] component_false component_B ∥)
    (hu : ∥ typing component_env []
      (component_value_case component_false component_true) component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_parameterized_iota_substitutes_field
    (ht : ∥ typing component_env [] component_param_iota component_B ∥)
    (hu : ∥ typing component_env [] component_true component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_constructor_against_neutral
    (ht : ∥ typing component_env component_value_context component_true component_B ∥)
    (hu : ∥ typing component_env component_value_context (tRel 0) component_B ∥)
    (hs : ∥ typing component_env component_value_context component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_total_constructor_against_neutral
    (ht : ∥ typing component_env component_value_context component_true component_B ∥)
    (hu : ∥ typing component_env component_value_context (tRel 0) component_B ∥)
    (hs : ∥ typing component_env component_value_context component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_complete_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_neutral_against_constructor
    (ht : ∥ typing component_env component_value_context (tRel 0) component_B ∥)
    (hu : ∥ typing component_env component_value_context component_true component_B ∥)
    (hs : ∥ typing component_env component_value_context component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End FamilyTests0.

Section FamilyTests1.

Context (wfΣ : ∥ wf component_recursive_env ∥) (hInj : ∥ Property1 component_recursive_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_recursive_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_recursive_env ∥).


Example direct_attempt_retained_cofix_first_body_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix [component_cofix_def component_false] 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix [component_cofix_def component_true] 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_retained_cofix_later_body_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_false) 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_true) 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_total_retained_cofix_later_body_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_false) 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_true) 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_complete_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_retained_cofix_later_type_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_false) 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix component_cofix_changed_type 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_retained_fix_first_body_refutation
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_fix_block component_true) (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_retained_fix_later_body_refutation
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_true) (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_retained_fix_later_type_refutation
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply component_fix_changed_type (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_retained_cofix_spine_body_refutation
    (ht : ∥ typing component_recursive_env [] (component_cofix_apply component_false) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (component_cofix_apply component_true) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_retained_fix_two_prefix_body_refutation
    (ht : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_false component_false) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_true component_false) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_retained_fix_spine_argument_refutation
    (ht : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_false component_false) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_false component_true) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_retained_function_fix_body_refutation
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_block component_false) 0)
      component_function_type ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_block component_true) 0)
      component_function_type ∥)
    (hs : ∥ typing component_recursive_env [] component_function_type (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_fast_fix_constructor_argument
    (ht : ∥ typing component_recursive_env []
      (component_fix_apply (component_fix_block component_false) component_true) component_B ∥)
    (hu : ∥ typing component_recursive_env [] component_false component_B ∥)
    (hs : ∥ typing component_recursive_env [] component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_fast_fix_beta_recursive_argument
    (ht : ∥ typing component_recursive_env []
      (component_fix_apply (component_fix_block component_false) component_fix_argument_beta) component_B ∥)
    (hu : ∥ typing component_recursive_env [] component_false component_B ∥)
    (hs : ∥ typing component_recursive_env [] component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_fast_fix_nested_recursive_argument
    (ht : ∥ typing component_recursive_env []
      (component_fix_apply (component_fix_block component_true)
        (component_fix_apply (component_fix_block component_false) component_fix_argument_beta)) component_B ∥)
    (hu : ∥ typing component_recursive_env [] component_true component_B ∥)
    (hs : ∥ typing component_recursive_env [] component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_fast_fix_later_recursive_argument
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_binary_apply component_fix_later_block (tRel 0) component_fix_argument_beta) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context component_true component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End FamilyTests1.

Section FamilyTests2.

Context (wfΣ : ∥ wf component_observed_env ∥) (hInj : ∥ Property1 component_observed_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_observed_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_observed_env ∥).


Example direct_attempt_fast_cofix_projection_left
    (ht : ∥ typing component_observed_env []
      (component_observe (tCoFix (component_observed_cofix component_true) 0)) component_B ∥)
    (hu : ∥ typing component_observed_env [] component_true component_B ∥)
    (hs : ∥ typing component_observed_env [] component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_fast_cofix_projection_right
    (ht : ∥ typing component_observed_env [] component_true component_B ∥)
    (hu : ∥ typing component_observed_env []
      (component_observe (tCoFix (component_observed_cofix component_true) 0)) component_B ∥)
    (hs : ∥ typing component_observed_env [] component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End FamilyTests2.

Section FamilyTests3.

Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).


Example direct_attempt_singleton_reflexive_guard_skips_normalization
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_singleton_case component_B component_false) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_false component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_singleton_right_guard_skips_normalization
    (ht : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context
      (component_singleton_case component_B component_true) component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_singleton_dependent_guard_uses_proof_irrelevance
    (ht : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_singleton_case (component_ByProof (tRel 0)) (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (hu : ∥ typing component_singleton_env component_singleton_dependent_context
      (tRel 1) (component_ByProof (tRel 0)) ∥)
    (hs : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_ByProof (tRel 0)) (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_singleton_dependent_guard_on_right
    (hu : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_singleton_case (component_ByProof (tRel 0)) (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (ht : ∥ typing component_singleton_env component_singleton_dependent_context
      (tRel 1) (component_ByProof (tRel 0)) ∥)
    (hs : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_ByProof (tRel 0)) (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_singleton_guard_in_application_head
    (ht : ∥ typing component_singleton_env component_singleton_context
      component_singleton_function_application component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_singleton_guard_in_relevant_case_scrutinee
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_value_case (component_singleton_case component_B component_true) component_true) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_singleton_assigned_type_exposes_eta
    (ht : ∥ typing component_singleton_env component_singleton_context
      component_identity component_singleton_type_case ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context
      component_zeta_identity component_singleton_type_case ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context
      component_singleton_type_case (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_guarded_fix_recursive_argument
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_fix_apply (component_fix_block component_false)
        (component_singleton_case component_B component_true)) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_false component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_guarded_fix_later_recursive_argument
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
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_nested_guarded_fix_recursive_argument
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_fix_apply (component_fix_block component_true)
        (component_fix_apply (component_fix_block component_false)
          (component_singleton_case component_B component_true))) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End FamilyTests3.

Section FamilyTests4.

Context (wfΣ : ∥ wf view_record_env ∥) (hInj : ∥ Property1 view_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_record_env ∥).


Example direct_attempt_record_eta_skips_normalization
    (ht : ∥ typing view_record_env view_record_context (tRel 0) view_record_type ∥)
    (hu : ∥ typing view_record_env view_record_context
      view_record_value view_record_type ∥)
    (hAs : ∥ typing view_record_env view_record_context
      view_record_type (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_inductive_congruence_skips_normalization {Γ}
    (ht : ∥ typing view_record_env Γ
      (tInd view_box_ind [] [view_beta]) (tSort Sort.type1) ∥)
    (hu : ∥ typing view_record_env Γ
      (tInd view_box_ind [] [tRel 0]) (tSort Sort.type1) ∥)
    (hAs : ∥ typing view_record_env Γ
      (tSort Sort.type1) (tSort (Sort.super Sort.type1)) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_retained_inductive_argument_handles_growth
    (ht : ∥ typing view_record_env
      [vass view_name Sort.type1 (tSort Sort.type0)]
      (tInd view_box_ind [] [view_duplicating_type view_name]) (tSort Sort.type1) ∥)
    (hu : ∥ typing view_record_env
      [vass view_name Sort.type1 (tSort Sort.type0)]
      (tInd view_box_ind [] [view_duplicating_type view_other_name]) (tSort Sort.type1) ∥)
    (hAs : ∥ typing view_record_env
      [vass view_name Sort.type1 (tSort Sort.type0)]
      (tSort Sort.type1) (tSort (Sort.super Sort.type1)) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_inductive_arguments_rejected_without_normalization {Γ}
    (ht : ∥ typing view_record_env Γ
      (tInd view_box_ind [] [tInd view_record_ind [] []]) (tSort Sort.type1) ∥)
    (hu : ∥ typing view_record_env Γ
      (tInd view_box_ind [] [tInd view_box_ind [] [tInd view_record_ind [] []]])
      (tSort Sort.type1) ∥)
    (hAs : ∥ typing view_record_env Γ (tSort Sort.type1)
      (tSort (Sort.super Sort.type1)) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hAs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_constructor_congruence_skips_normalization {Γ}
    (ht : ∥ typing view_record_env Γ
      (tConstruct view_record_ind 0 [] [view_beta]) view_record_type ∥)
    (hu : ∥ typing view_record_env Γ
      (tConstruct view_record_ind 0 [] [tRel 0]) view_record_type ∥)
    (hAs : ∥ typing view_record_env Γ
      view_record_type (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_case_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_case_info view_case_predicate
        (view_case_scrutinee view_beta) []) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_case_info view_case_predicate
        (view_case_scrutinee (tRel 0)) []) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_retained_projection_handles_growing_argument
    (ht : ∥ typing view_record_env view_app_context
      (view_proj_node (view_record_scrutinee
        (view_duplicating_type_at view_name 1))) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (view_proj_node (view_record_scrutinee
        (view_duplicating_type_at view_other_name 1))) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_projection_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (view_proj_node (view_record_scrutinee view_beta)) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (view_proj_node (view_record_scrutinee (tRel 0))) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_dependent_arguments_skip_normalization {Γ}
    (ht : ∥ typing view_record_env Γ
      (tInd view_dep_ind [] [view_beta; tRel 1]) (tSort Sort.type1) ∥)
    (hu : ∥ typing view_record_env Γ
      (tInd view_dep_ind [] [tRel 0; tRel 1]) (tSort Sort.type1) ∥)
    (hAs : ∥ typing view_record_env Γ
      (tSort Sort.type1) (tSort (Sort.super Sort.type1)) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_branch_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_case_record_info view_case_record_predicate (tRel 0)
        [view_branch view_beta]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_case_record_info view_case_record_predicate (tRel 0)
        [view_branch (tRel 0)]) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_indices_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_idx_info (view_idx_pred view_beta) (tRel 0) [])
      (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_idx_info (view_idx_pred (tRel 0)) (tRel 0) [])
      (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_frame_body_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_cell_info (view_cell_pred view_beta) (tRel 0)
        [view_branch view_beta]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_cell_info (view_cell_pred (tRel 0)) (tRel 0)
        [view_branch (tRel 0)]) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

(** The two raw inputs are identical: rejecting their erased annotation
    difference would contradict reflexivity. This synthetic certified fixture
    supplies typing assumptions rather than constructing their witnesses. *)
Example direct_attempt_projection_parameters_rejected_without_normalization
    (ht : ∥ typing view_record_env view_app_context
      (view_par_proj [tInd view_record_ind [] []] (tRel 0))
      view_boxed_record ∥)
    (hu : ∥ typing view_record_env view_app_context
      (view_par_proj [view_boxed_record] (tRel 0)) view_boxed_record ∥)
    (hAs : ∥ typing view_record_env view_app_context view_boxed_record
      (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_case_parameters_rejected_without_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_cell_info (view_cell_pred (tInd view_record_ind [] []))
        (tRel 0) [view_branch (tRel 0)]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_cell_info
        (view_cell_pred (tInd view_box_ind [] [tInd view_record_ind [] []]))
        (tRel 0) [view_branch (tRel 0)]) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context (tSort Sort.type0)
      (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hAs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_dependent_frame_body_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_cell_info (view_cell_dep_pred view_beta) (tRel 0)
        [view_branch view_beta]) (tInd view_cell_ind [] [tRel 0]) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_cell_info (view_cell_dep_pred (tRel 0)) (tRel 0)
        [view_branch (tRel 0)]) (tInd view_cell_ind [] [tRel 0]) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tInd view_cell_ind [] [tRel 0]) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_frame_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_box_info (view_box_pred view_beta) (tRel 0) [])
      (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_box_info (view_box_pred (tRel 0)) (tRel 0) [])
      (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_return_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_case_record_info (view_case_return_predicate view_beta)
        (tRel 0) [view_branch (tRel 0)]) view_beta ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_case_record_info (view_case_return_predicate (tRel 0))
        (tRel 0) [view_branch (tRel 0)]) view_beta ∥)
    (hAs : ∥ typing view_record_env view_app_context
      view_beta (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_retained_case_scrutinee_handles_growth
    (ht : ∥ typing view_record_env view_case_function_context
      (tCase view_case_info view_case_predicate
        (view_case_scrutinee (view_duplicating_type_at view_name 1)) []) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_case_function_context
      (tCase view_case_info view_case_predicate
        (view_case_scrutinee (view_duplicating_type_at view_other_name 1)) []) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_case_function_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_retained_case_parameter_handles_growth
    (ht : ∥ typing view_record_env view_case_parameter_context
      (tCase view_box_info (view_box_pred (view_duplicating_type_at view_name 1))
        (tRel 0) []) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_case_parameter_context
      (tCase view_box_info (view_box_pred (view_duplicating_type_at view_other_name 1))
        (tRel 0) []) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_case_parameter_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_retained_case_branch_handles_growth
    (ht : ∥ typing view_record_env view_case_body_context
      (tCase view_cell_info (view_cell_pred (tSort Sort.type0)) (tRel 0)
        [view_case_field_branch (view_duplicating_type view_name)]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_case_body_context
      (tCase view_cell_info (view_cell_pred (tSort Sort.type0)) (tRel 0)
        [view_case_field_branch (view_duplicating_type view_other_name)]) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_case_body_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_retained_case_return_handles_growth
    (ht : ∥ typing view_record_env view_case_return_context
      (tCase view_cell_info (view_case_growing_predicate view_name) (tRel 0)
        [view_case_field_branch (tRel 2)]) view_case_function_type ∥)
    (hu : ∥ typing view_record_env view_case_return_context
      (tCase view_cell_info (view_case_growing_predicate view_other_name) (tRel 0)
        [view_case_field_branch (tRel 2)]) view_case_function_type ∥)
    (hAs : ∥ typing view_record_env view_case_return_context
      view_case_function_type (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_retained_fix_body_handles_growth
    (ht : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (tFix (view_fix_growth_block view_name) 0) view_fix_growth_type ∥)
    (hu : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (tFix (view_fix_growth_block view_other_name) 0) view_fix_growth_type ∥)
    (hAs : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      view_fix_growth_type (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_retained_fix_spine_argument_handles_growth
    (ht : ∥ typing view_record_env view_fix_argument_context
      (view_fix_applied view_name) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_fix_argument_context
      (view_fix_applied view_other_name) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_fix_argument_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_retained_mutual_fix_second_body_skips_normalization
    (ht : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (tFix (view_mutual_fix_block view_name) 1) view_fix_growth_type ∥)
    (hu : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (tFix (view_mutual_fix_block view_other_name) 1) view_fix_growth_type ∥)
    (hAs : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      view_fix_growth_type (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_retained_case_parameter_and_branch_reduce_together
    (ht : ∥ typing view_record_env view_case_body_context
      (tCase view_cell_info (view_cell_pred view_beta) (tRel 0)
        [view_case_field_branch (view_duplicating_type view_name)]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_case_body_context
      (tCase view_cell_info (view_cell_pred (tRel 0)) (tRel 0)
        [view_case_field_branch (view_duplicating_type view_other_name)]) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_case_body_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End FamilyTests4.

Section FamilyTests5.

Context (wfΣ : ∥ wf view_dependent_record_env ∥) (hInj : ∥ Property1 view_dependent_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_dependent_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_dependent_record_env ∥).


Example direct_attempt_dependent_record_eta_skips_normalization
    (ht : ∥ typing view_dependent_record_env
      [vass view_name Sort.type1 view_dependent_record_type]
      (tRel 0) view_dependent_record_type ∥)
    (hu : ∥ typing view_dependent_record_env
      [vass view_name Sort.type1 view_dependent_record_type]
      view_dependent_record_value view_dependent_record_type ∥)
    (hAs : ∥ typing view_dependent_record_env
      [vass view_name Sort.type1 view_dependent_record_type]
      view_dependent_record_type (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End FamilyTests5.

Section FamilyTests6.

Context (wfΣ : ∥ wf view_empty_record_env ∥) (hInj : ∥ Property1 view_empty_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_empty_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_empty_record_env ∥).


Example direct_attempt_empty_record_stuck_values_skip_normalization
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
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End FamilyTests6.

Section FamilyTests7.

Context (wfΣ : ∥ wf component_singleton_extra_env ∥) (hInj : ∥ Property1 component_singleton_extra_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_extra_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_extra_env ∥).


Example direct_attempt_stuck_singleton_branch_congruence
    (ht : ∥ typing component_singleton_extra_env component_failed_guard_context
      component_failed_guard_case (component_I component_true) ∥)
    (hu : ∥ typing component_singleton_extra_env component_failed_guard_context
      component_stuck_case_zeta (component_I component_true) ∥)
    (hs : ∥ typing component_singleton_extra_env component_failed_guard_context
      (component_I component_true) (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_stuck_singleton_branch_refutation
    (ht : ∥ typing component_singleton_extra_env component_failed_guard_two_values
      (component_stuck_case (tRel 1)) (component_I component_true) ∥)
    (hu : ∥ typing component_singleton_extra_env component_failed_guard_two_values
      (component_stuck_case (tRel 2)) (component_I component_true) ∥)
    (hs : ∥ typing component_singleton_extra_env component_failed_guard_two_values
      (component_I component_true) (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End FamilyTests7.

Section ConstantInstances.

Context (wfΣ : ∥ wf view_const_env ∥) (hInj : ∥ Property1 view_const_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_const_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_const_env ∥).


Example direct_attempt_constant_instances_under_constraints {Γ}
    (ht : ∥ typing view_const_env Γ (tConst view_const_kn [view_univ_a]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_const_env Γ (tConst view_const_kn [view_univ_b]) (tSort Sort.type0) ∥)
    (hs : ∥ typing view_const_env Γ (tSort Sort.type0) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End ConstantInstances.

Section DistinctInstances.

Context (wfΣ : ∥ wf attempt_distinct_instance_env ∥)
  (hInj : ∥ Property1 attempt_distinct_instance_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_distinct_instance_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_distinct_instance_env ∥).


Example direct_attempt_constant_distinct_instances {Γ}
    (ht : ∥ typing attempt_distinct_instance_env Γ
      (tConst view_const_kn [view_univ_a]) (tSort Sort.type0) ∥)
    (hu : ∥ typing attempt_distinct_instance_env Γ
      (tConst view_const_kn [view_univ_b]) (tSort Sort.type0) ∥)
    (hs : ∥ typing attempt_distinct_instance_env Γ (tSort Sort.type0) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End DistinctInstances.

Section RecursiveFrames.

Context (wfΣ : ∥ wf component_recursive_env ∥) (hInj : ∥ Property1 component_recursive_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_recursive_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_recursive_env ∥).


Example direct_attempt_fix_different_recursive_arguments
    (ht : ∥ typing component_recursive_env []
      (tFix (component_fix_two_block component_false) 0) component_fix_two_type ∥)
    (hu : ∥ typing component_recursive_env [] (tFix attempt_fix_other_rarg 0) component_fix_two_type ∥)
    (hs : ∥ typing component_recursive_env [] component_fix_two_type (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End RecursiveFrames.

Section RecursiveMetadata.

Context (wfΣ : ∥ wf attempt_metadata_env ∥) (hInj : ∥ Property1 attempt_metadata_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_metadata_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_metadata_env ∥).


Example direct_attempt_fix_convertible_stored_sorts
    (ht : ∥ typing attempt_metadata_env component_value_context
      (component_fix_apply [component_fix_def component_false] (tRel 0)) component_B ∥)
    (hu : ∥ typing attempt_metadata_env component_value_context
      (component_fix_apply [attempt_change_sort attempt_metadata_sort
        (component_fix_def component_zeta_false)] (tRel 0)) component_B ∥)
    (hs : ∥ typing attempt_metadata_env component_value_context component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_cofix_convertible_stored_sorts
    (ht : ∥ typing attempt_metadata_env []
      (tCoFix [component_cofix_def component_false] 0) component_C ∥)
    (hu : ∥ typing attempt_metadata_env []
      (tCoFix [attempt_change_sort attempt_metadata_sort
        (component_cofix_def component_zeta_false)] 0) component_C ∥)
    (hs : ∥ typing attempt_metadata_env [] component_C (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_cofix_convertible_sorts_still_refutes_bodies
    (ht : ∥ typing attempt_metadata_env []
      (tCoFix [component_cofix_def component_false] 0) component_C ∥)
    (hu : ∥ typing attempt_metadata_env []
      (tCoFix [attempt_change_sort attempt_metadata_sort
        (component_cofix_def component_true)] 0) component_C ∥)
    (hs : ∥ typing attempt_metadata_env [] component_C (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End RecursiveMetadata.

Section InstantiatedTelescopes.

Context (wfΣ : ∥ wf attempt_poly_env ∥) (hInj : ∥ Property1 attempt_poly_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_poly_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_poly_env ∥).


Example direct_attempt_ind_convertible_telescope_annotations
    (ht : ∥ typing attempt_poly_env attempt_poly_context
      (tInd attempt_poly_ind [view_univ_a] [tRel 0]) (tSort (sType view_univ_a)) ∥)
    (hu : ∥ typing attempt_poly_env attempt_poly_context
      (tInd attempt_poly_ind [view_univ_b] [tRel 0]) (tSort (sType view_univ_a)) ∥)
    (hs : ∥ typing attempt_poly_env attempt_poly_context
      (tSort (sType view_univ_a)) (tSort (Sort.super (sType view_univ_a))) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_constructor_convertible_telescope_annotations
    (ht : ∥ typing attempt_poly_env attempt_poly_value_context
      (tConstruct attempt_poly_ind 0 [view_univ_a] [tRel 1; tRel 0])
      (tInd attempt_poly_ind [view_univ_a] [tRel 1]) ∥)
    (hu : ∥ typing attempt_poly_env attempt_poly_value_context
      (tConstruct attempt_poly_ind 0 [view_univ_b] [tRel 1; tRel 0])
      (tInd attempt_poly_ind [view_univ_a] [tRel 1]) ∥)
    (hs : ∥ typing attempt_poly_env attempt_poly_value_context
      (tInd attempt_poly_ind [view_univ_a] [tRel 1]) (tSort (sType view_univ_a)) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End InstantiatedTelescopes.

Section ProjectionInstances.

Context (wfΣ : ∥ wf view_instance_env ∥) (hInj : ∥ Property1 view_instance_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_instance_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_instance_env ∥).


Example direct_attempt_projection_convertible_instances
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
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End ProjectionInstances.

Section BranchNames.

Context (wfΣ : ∥ wf component_env ∥) (hInj : ∥ Property1 component_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_env ∥).


Example direct_attempt_branch_names_do_not_block_acceptance
    (ht : ∥ typing component_env component_param_context
      (component_param_case component_B component_false) component_B ∥)
    (hu : ∥ typing component_env component_param_context
      (attempt_alpha_param_case component_B component_zeta_false) component_B ∥)
    (hs : ∥ typing component_env component_param_context component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_branch_names_do_not_block_refutation
    (ht : ∥ typing component_env component_param_context
      (component_param_case component_B component_false) component_B ∥)
    (hu : ∥ typing component_env component_param_context
      (attempt_alpha_param_case component_zeta_B component_true) component_B ∥)
    (hs : ∥ typing component_env component_param_context component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End BranchNames.

Section RecursiveIndices.

Context (wfΣ : ∥ wf component_recursive_env ∥) (hInj : ∥ Property1 component_recursive_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_recursive_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_recursive_env ∥).


Example direct_attempt_distinct_opaque_cofix_indices
    (ht : ∥ typing component_recursive_env []
      (tCoFix (component_mutual_cofix_block component_true) 0) component_C ∥)
    (hu : ∥ typing component_recursive_env []
      (tCoFix (component_mutual_cofix_block component_true) 1) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End RecursiveIndices.

Section PairedGuards.

Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).


Example direct_attempt_distinct_dependent_guards
    (ht : ∥ typing component_singleton_env component_singleton_dependent_context
      (attempt_guard_chain false 1 (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (hu : ∥ typing component_singleton_env component_singleton_dependent_context
      (attempt_guard_chain true 1 (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (hs : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_ByProof (tRel 0)) (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_distinct_nested_guards
    (ht : ∥ typing component_singleton_env component_singleton_dependent_context
      (attempt_guard_chain false 3 (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (hu : ∥ typing component_singleton_env component_singleton_dependent_context
      (attempt_guard_chain true 2 (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (hs : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_ByProof (tRel 0)) (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_distinct_guards_preserve_refutations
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
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End PairedGuards.

Section PairedGuardComponents.

Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).


Example direct_attempt_distinct_guards_in_application_arguments
    (ht : ∥ typing component_singleton_env attempt_guard_family_context
      (attempt_guard_family_application false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_family_context
      (attempt_guard_family_application true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_family_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_distinct_guards_under_product_binders
    (ht : ∥ typing component_singleton_env attempt_guard_family_context
      (attempt_guard_product false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_family_context
      (attempt_guard_product true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_family_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_distinct_guards_under_function_eta
    (ht : ∥ typing component_singleton_env attempt_guard_family_context
      (attempt_guard_function false) attempt_guard_function_type ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_family_context
      (attempt_guard_function true) attempt_guard_function_type ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_family_context
      attempt_guard_function_type (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_distinct_guards_in_constructor_arguments
    (ht : ∥ typing component_singleton_env component_singleton_dependent_context
      (attempt_guard_constructor false 2 (tRel 1)) (component_P (component_ByProof (tRel 0))) ∥)
    (hu : ∥ typing component_singleton_env component_singleton_dependent_context
      (attempt_guard_constructor true 3 (tRel 1)) (component_P (component_ByProof (tRel 0))) ∥)
    (hs : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_P (component_ByProof (tRel 0))) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_distinct_constructor_guards_preserve_refutations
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
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_distinct_guards_in_inductive_arguments
    (ht : ∥ typing component_singleton_env attempt_guard_family_context
      (component_P (attempt_guard_family_application false)) (tSort Sort.type1) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_family_context
      (component_P (attempt_guard_family_application true)) (tSort Sort.type1) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_family_context
      (tSort Sort.type1) (tSort (Sort.super Sort.type1)) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End PairedGuardComponents.

Section CaseSortMetadata.

Context (wfΣ : ∥ wf attempt_metadata_env ∥) (hInj : ∥ Property1 attempt_metadata_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_metadata_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_metadata_env ∥).


Example direct_attempt_case_convertible_predicate_sorts
    (ht : ∥ typing attempt_metadata_env component_value_context
      (component_value_case (tRel 0) component_true) component_B ∥)
    (hu : ∥ typing attempt_metadata_env component_value_context
      (attempt_case_metadata [] attempt_metadata_sort
        (component_value_case (tRel 0) component_true)) component_B ∥)
    (hs : ∥ typing attempt_metadata_env component_value_context component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_case_convertible_sorts_with_changed_branch
    (ht : ∥ typing attempt_metadata_env component_value_context
      (component_value_case (tRel 0) component_false) component_B ∥)
    (hu : ∥ typing attempt_metadata_env component_value_context
      (attempt_case_metadata [] attempt_metadata_sort
        (component_value_case (tRel 0) component_zeta_false)) component_B ∥)
    (hs : ∥ typing attempt_metadata_env component_value_context component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_case_convertible_sorts_refute_changed_branch
    (ht : ∥ typing attempt_metadata_env component_value_context
      (component_value_case (tRel 0) component_true) component_B ∥)
    (hu : ∥ typing attempt_metadata_env component_value_context
      (attempt_case_metadata [] attempt_metadata_sort
        (component_value_case (tRel 0) component_zeta_false)) component_B ∥)
    (hs : ∥ typing attempt_metadata_env component_value_context component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End CaseSortMetadata.

Section CaseInstanceMetadata.

Context (wfΣ : ∥ wf attempt_poly_env ∥) (hInj : ∥ Property1 attempt_poly_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_poly_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_poly_env ∥).


Example direct_attempt_case_convertible_instances_and_sorts
    (ht : ∥ typing attempt_poly_env attempt_poly_case_context
      (attempt_poly_case [view_univ_a] (sType view_univ_a)) (tRel 1) ∥)
    (hu : ∥ typing attempt_poly_env attempt_poly_case_context
      (attempt_poly_case [view_univ_b] (sType view_univ_b)) (tRel 1) ∥)
    (hs : ∥ typing attempt_poly_env attempt_poly_case_context (tRel 1) (tSort (sType view_univ_a)) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_case_convertible_instances_with_changed_branch
    (ht : ∥ typing attempt_poly_env attempt_poly_case_context
      (attempt_poly_case [view_univ_a] (sType view_univ_a)) (tRel 1) ∥)
    (hu : ∥ typing attempt_poly_env attempt_poly_case_context
      (attempt_poly_case_zeta_branch [view_univ_b] (sType view_univ_b)) (tRel 1) ∥)
    (hs : ∥ typing attempt_poly_env attempt_poly_case_context (tRel 1) (tSort (sType view_univ_a)) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End CaseInstanceMetadata.

Section PairedGuardRecord.

Context (wfΣ : ∥ wf attempt_guard_record_env ∥) (hInj : ∥ Property1 attempt_guard_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_guard_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_guard_record_env ∥).


Example direct_attempt_distinct_guards_under_record_eta
    (ht : ∥ typing attempt_guard_record_env attempt_guard_family_context
      (attempt_guard_record false) view_record_type ∥)
    (hu : ∥ typing attempt_guard_record_env attempt_guard_family_context
      (attempt_guard_record true) view_record_type ∥)
    (hs : ∥ typing attempt_guard_record_env attempt_guard_family_context
      view_record_type (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End PairedGuardRecord.

Section PairedGuardCases.

Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).


Example direct_attempt_distinct_guards_in_case_branches
    (ht : ∥ typing component_singleton_env attempt_guard_case_context
      (attempt_guard_case (attempt_guard_family_application false) (tSort sSProp)) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_case_context
      (attempt_guard_case (attempt_guard_family_application true) (tSort sSProp)) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_case_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_distinct_guards_in_later_case_branch_refute
    (ht : ∥ typing component_singleton_env
      (attempt_guard_case_context ++ [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_case (tSort sSProp) (attempt_guard_family_application false)) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env
      (attempt_guard_case_context ++ [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_case (tSort sSProp) attempt_guard_other_argument) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env
      (attempt_guard_case_context ++ [vass component_name Sort.type0 (component_ByProof component_unit)])
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_distinct_guards_in_converted_branch_contexts
    (ht : ∥ typing component_singleton_env attempt_guard_param_case_context
      (attempt_guard_param_case component_B false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_param_case_context
      (attempt_guard_param_case component_zeta_B true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_param_case_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End PairedGuardCases.

Section PairedGuardCaseMetadata.

Context (wfΣ : ∥ wf attempt_guard_case_metadata_env ∥) (hInj : ∥ Property1 attempt_guard_case_metadata_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_guard_case_metadata_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_guard_case_metadata_env ∥).


Example direct_attempt_distinct_guards_in_cases_with_convertible_sorts
    (ht : ∥ typing attempt_guard_case_metadata_env attempt_guard_case_context
      (attempt_guard_case (attempt_guard_family_application false) (tSort sSProp)) (tSort Sort.type0) ∥)
    (hu : ∥ typing attempt_guard_case_metadata_env attempt_guard_case_context
      (attempt_case_metadata [] (Sort.super attempt_metadata_sort)
        (attempt_guard_case (attempt_guard_family_application true) (tSort sSProp))) (tSort Sort.type0) ∥)
    (hs : ∥ typing attempt_guard_case_metadata_env attempt_guard_case_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End PairedGuardCaseMetadata.

Section PairedGuardProjections.

Context (wfΣ : ∥ wf attempt_guard_record_env ∥) (hInj : ∥ Property1 attempt_guard_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_guard_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_guard_record_env ∥).


Example direct_attempt_distinct_guards_in_projection_parameters
    (ht : ∥ typing attempt_guard_record_env attempt_guard_projection_context
      (attempt_guard_parameter_projection false) (lift0 1 (attempt_guard_family_application false)) ∥)
    (hu : ∥ typing attempt_guard_record_env attempt_guard_projection_context
      (attempt_guard_parameter_projection true) (lift0 1 (attempt_guard_family_application false)) ∥)
    (hs : ∥ typing attempt_guard_record_env attempt_guard_projection_context
      (lift0 1 (attempt_guard_family_application false)) (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_distinct_guards_in_projection_scrutinees
    (ht : ∥ typing attempt_guard_record_env attempt_guard_observer_context
      (attempt_guard_observed_projection false (tRel 1)) component_B ∥)
    (hu : ∥ typing attempt_guard_record_env attempt_guard_observer_context
      (attempt_guard_observed_projection true (tRel 1)) component_B ∥)
    (hs : ∥ typing attempt_guard_record_env attempt_guard_observer_context component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_distinct_guards_in_projection_scrutinees_refute
    (ht : ∥ typing attempt_guard_record_env attempt_guard_observer_context
      (attempt_guard_observed_projection false (tRel 1)) component_B ∥)
    (hu : ∥ typing attempt_guard_record_env attempt_guard_observer_context
      (attempt_guard_observed_projection true (tRel 3)) component_B ∥)
    (hs : ∥ typing attempt_guard_record_env attempt_guard_observer_context component_B (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End PairedGuardProjections.

Section PairedGuardNestedCase.

Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).


Example direct_attempt_distinct_guards_in_nested_case_scrutinees
    (ht : ∥ typing component_singleton_env attempt_guard_nested_case_context
      (attempt_guard_nested_case false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_nested_case_context
      (attempt_guard_nested_case true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_nested_case_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End PairedGuardNestedCase.

Section PairedGuardFixpoints.

Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).


Example direct_attempt_distinct_guards_in_nonrecursive_fix_argument
    (ht : ∥ typing component_singleton_env attempt_guard_fix_context
      (attempt_guard_fix_application false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_fix_context
      (attempt_guard_fix_application true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_fix_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_distinct_guards_in_fix_bodies
    (ht : ∥ typing component_singleton_env attempt_guard_case_context
      (attempt_guard_fix_body false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_case_context
      (attempt_guard_fix_body true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_case_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_distinct_guards_in_fix_arguments_refute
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
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End PairedGuardFixpoints.

Section PairedGuardCofixpoints.

Context (wfΣ : ∥ wf attempt_guard_cofix_env ∥) (hInj : ∥ Property1 attempt_guard_cofix_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_guard_cofix_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_guard_cofix_env ∥).


Example direct_attempt_distinct_guards_in_cofix_arguments
    (ht : ∥ typing attempt_guard_cofix_env component_singleton_dependent_context
      (attempt_guard_cofix_application false (tRel 1)) component_C ∥)
    (hu : ∥ typing attempt_guard_cofix_env component_singleton_dependent_context
      (attempt_guard_cofix_application true (tRel 1)) component_C ∥)
    (hs : ∥ typing attempt_guard_cofix_env component_singleton_dependent_context component_C (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_total_distinct_guards_in_cofix_arguments
    (ht : ∥ typing attempt_guard_cofix_env component_singleton_dependent_context
      (attempt_guard_cofix_application false (tRel 1)) component_C ∥)
    (hu : ∥ typing attempt_guard_cofix_env component_singleton_dependent_context
      (attempt_guard_cofix_application true (tRel 1)) component_C ∥)
    (hs : ∥ typing attempt_guard_cofix_env component_singleton_dependent_context component_C (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_complete_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_distinct_guards_in_cofix_bodies
    (ht : ∥ typing attempt_guard_cofix_env attempt_guard_nested_case_context
      (tCoFix (attempt_guard_cofix_body_block false) 0) component_C ∥)
    (hu : ∥ typing attempt_guard_cofix_env attempt_guard_nested_case_context
      (tCoFix (attempt_guard_cofix_body_block true) 0) component_C ∥)
    (hs : ∥ typing attempt_guard_cofix_env attempt_guard_nested_case_context component_C (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_distinct_guards_in_cofix_arguments_refute
    (ht : ∥ typing attempt_guard_cofix_env (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_cofix_application false (tRel 1)) component_C ∥)
    (hu : ∥ typing attempt_guard_cofix_env (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_cofix_application true (tRel 2)) component_C ∥)
    (hs : ∥ typing attempt_guard_cofix_env (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)]) component_C (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End PairedGuardCofixpoints.

Section PairedGuardFunctionAnnotations.

Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).


Example direct_attempt_function_eta_with_convertible_assigned_products
    (ht : ∥ typing component_singleton_env attempt_guard_function_observer_context
      (attempt_guard_observe_function (component_ByProof component_unit) false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_function_observer_context
      (attempt_guard_observe_function (component_ByProof (tRel 0)) true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_function_observer_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_total_function_eta_with_convertible_assigned_products
    (ht : ∥ typing component_singleton_env attempt_guard_function_observer_context
      (attempt_guard_observe_function (component_ByProof component_unit) false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_function_observer_context
      (attempt_guard_observe_function (component_ByProof (tRel 0)) true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_function_observer_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_complete_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_function_eta_with_convertible_products_refutes_bodies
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
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End PairedGuardFunctionAnnotations.

Section PairedGuardRecordAnnotations.

Context (wfΣ : ∥ wf attempt_guard_record_env ∥) (hInj : ∥ Property1 attempt_guard_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_guard_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_guard_record_env ∥).


Example direct_attempt_record_eta_with_convertible_assigned_parameters
    (ht : ∥ typing attempt_guard_record_env attempt_guard_record_observer_context
      (attempt_guard_observe_record false false) (tSort Sort.type0) ∥)
    (hu : ∥ typing attempt_guard_record_env attempt_guard_record_observer_context
      (attempt_guard_observe_record true true) (tSort Sort.type0) ∥)
    (hs : ∥ typing attempt_guard_record_env attempt_guard_record_observer_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_total_record_eta_with_convertible_assigned_parameters
    (ht : ∥ typing attempt_guard_record_env attempt_guard_record_observer_context
      (attempt_guard_observe_record false false) (tSort Sort.type0) ∥)
    (hu : ∥ typing attempt_guard_record_env attempt_guard_record_observer_context
      (attempt_guard_observe_record true true) (tSort Sort.type0) ∥)
    (hs : ∥ typing attempt_guard_record_env attempt_guard_record_observer_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some true /\
  family_complete_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

Example direct_attempt_record_eta_with_convertible_parameters_refutes_fields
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
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End PairedGuardRecordAnnotations.

Section PairedGuardRecursiveMetadata.

Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).


Example direct_attempt_recursive_metadata_refutation_after_paired_codomain_guards
    (ht : ∥ typing component_singleton_env attempt_guard_recursive_result_context
      (attempt_guard_recursive_result_application false 0) (attempt_guard_recursive_result false) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_recursive_result_context
      (attempt_guard_recursive_result_application true 1) (attempt_guard_recursive_result false) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_recursive_result_context
      (attempt_guard_recursive_result false) (tSort Sort.type0) ∥) :
  direct_family_answer wfΣ hInj hNorm hComparison ht hu hs = Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [vm_compute; reflexivity | reflexivity]. Qed.

End PairedGuardRecursiveMetadata.
End TemplateConversionParityTests.

(** * [TemplateConversionCoherenceTests] *)
From MetaRocq.PCUIC Require PCUICCumulativitySpec.
From MetaRocq.SafeChecker Require TemplateFixpointCompleteness TemplateConversionSimulations.
From Stdlib Require ssreflect ssrbool.
Module TemplateConversionCoherenceTests.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** The annotation-only rejection fixture has no pair of typing certificates
    under the existing recovery hypotheses. This is a logical regression, not
    a computation test quantified over possibly inconsistent typing witnesses. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
Import PCUICSafeConversionComplete PCUICSafeConversionViewTests TemplateFixpointCompleteness TemplateConversionSimulations.TemplateConversionCoherence TemplateConversionParityTests.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
#[local] Existing Instance sprop_checker_flags.

Theorem projection_parameter_fixture_has_no_typed_pair
  (wfΣ : wf view_record_env) (hInj : Property1 view_record_env)
  (hNorm : TypingCertificates.DeepNormalizationIn view_record_env)
  (hComparison : DeclarativeComparisonInjectivity view_record_env)
  (guards : forall kind Γ ds, {guard kind view_record_env Γ ds} +
    {~ guard kind view_record_env Γ ds})
  (compatible : @PCUICGuardCondition.GuardCheckerCorrect sprop_checker_flags)
  (ht : ∥ typing view_record_env view_app_context
    (view_par_proj [tInd view_record_ind [] []] (tRel 0)) view_boxed_record ∥)
  (hu : ∥ typing view_record_env view_app_context
    (view_par_proj [view_boxed_record] (tRel 0)) view_boxed_record ∥)
  (hAs : ∥ typing view_record_env view_app_context view_boxed_record (tSort Sort.type1) ∥) :
  False.
Proof.
  pose proof (accepted := certified_view_equal_erasure wfΣ hInj hNorm hComparison
    guards compatible ht hu hAs projection_parameter_annotations_have_identical_erasure).
  assert (rejected : conversion_answer
    (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) ht hu hAs) = false).
  { reflexivity. }
  congruence.
Qed.
End TemplateConversionCoherenceTests.

(** * [TemplateConversionTests] *)
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
Module TemplateConversionTests.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Computation tests of the Template-only prototype. These definitions use
    raw Template syntax and require no PCUIC sources or typing witnesses. *)
Import utils.
Import BasicAst Universes.
Import Ast AstUtils TemplateBasicAst.
Import TemplateConversion.
Import ssreflect ssrbool.
Local Open Scope string_scope.
Module R := Ast.
Module RE := Ast.Env.
Module RB := TemplateBasicAst.
Definition direct_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition direct_other_name : aname := {| binder_name := nNamed "x"; binder_relevance := Relevant |}.
Definition direct_bool := mkInd (MPfile [],"DirectBool") 0.
Definition direct_wrapper := mkInd (MPfile [],"DirectWrapper") 0.
Definition direct_record := mkInd (MPfile [],"DirectRecord") 0.
Definition direct_coind := mkInd (MPfile [],"DirectCoind") 0.
Definition direct_stream := mkInd (MPfile [],"DirectStream") 0.
Definition direct_proof := mkInd (MPfile [],"DirectProof") 0.
Definition direct_B := R.tInd direct_bool [].
Definition direct_W := R.tInd direct_wrapper [].
Definition direct_R := R.tInd direct_record [].
Definition direct_C := R.tInd direct_coind [].
Definition direct_S := R.tInd direct_stream [].
Definition direct_false := R.tConstruct direct_bool 0 [].
Definition direct_true := R.tConstruct direct_bool 1 [].
Definition direct_P := R.mkApps (R.tInd direct_proof []) [direct_true].
Definition direct_arrow A B := R.tProd direct_name A B.
Definition direct_id := R.tLambda direct_name direct_B (R.tRel 0).
Definition direct_box x := R.mkApps (R.tConstruct direct_record 0 []) [x].
Definition direct_projection := mkProjection direct_record 0 0.
Fixpoint direct_constructor_arguments arity ty : RE.context :=
 match arity,ty with
 | S n,R.tProd na A B => direct_constructor_arguments n B ++ [RE.vass na A]
 | _,_ => [] end.
Definition direct_ctor name ty arity : RE.constructor_body :=
 {| RE.cstr_name := name; RE.cstr_args := direct_constructor_arguments arity ty; RE.cstr_indices := [];
    RE.cstr_type := ty; RE.cstr_arity := arity |}.
Definition direct_projection_body name ty : RE.projection_body :=
 {| RE.proj_name := name; RE.proj_relevance := Relevant; RE.proj_type := ty |}.
Definition direct_ind_body name s relevance ctors projs : RE.one_inductive_body :=
 {| RE.ind_name := name; RE.ind_indices := []; RE.ind_sort := s;
    RE.ind_type := R.tSort s; RE.ind_kelim := IntoAny;
    RE.ind_ctors := ctors; RE.ind_projs := projs; RE.ind_relevance := relevance |}.
Definition direct_block finite body : RE.mutual_inductive_body :=
 {| RE.ind_finite := finite; RE.ind_npars := 0; RE.ind_params := [];
    RE.ind_bodies := [body]; RE.ind_universes := Monomorphic_ctx; RE.ind_variance := None |}.
Definition direct_axiom_kn := (MPfile [],"DirectAxiom").
Definition direct_alias_kn := (MPfile [],"DirectAlias").
Definition direct_global_constant body : RE.constant_body :=
 {| RE.cst_type := direct_B; RE.cst_body := body;
    RE.cst_universes := Monomorphic_ctx; RE.cst_relevance := Relevant |}.
Definition direct_env : RE.global_declarations :=
 [(direct_bool.(inductive_mind), RE.InductiveDecl (direct_block Finite
    (direct_ind_body "Bool" Sort.type0 Relevant
      [direct_ctor "false" (R.tRel 0) 0; direct_ctor "true" (R.tRel 0) 0] [])));
  (direct_record.(inductive_mind), RE.InductiveDecl (direct_block BiFinite
    (direct_ind_body "Box" Sort.type0 Relevant
      [direct_ctor "box" (direct_arrow direct_B (R.tRel 1)) 1]
      [direct_projection_body "field" direct_B])));
  (direct_wrapper.(inductive_mind), RE.InductiveDecl (direct_block Finite
    (direct_ind_body "Wrapper" Sort.type0 Relevant
      [direct_ctor "wrap" (direct_arrow direct_B (R.tRel 1)) 1] [])));
  (direct_coind.(inductive_mind), RE.InductiveDecl (direct_block CoFinite
    (direct_ind_body "Coind" Sort.type0 Relevant
      [direct_ctor "next" (direct_arrow direct_B (R.tRel 1)) 1] [])));
  (direct_stream.(inductive_mind), RE.InductiveDecl (direct_block CoFinite
    (direct_ind_body "Stream" Sort.type0 Relevant
      [direct_ctor "cons" (direct_arrow direct_B (direct_arrow (R.tRel 1) (R.tRel 2))) 2]
      [direct_projection_body "head" direct_B; direct_projection_body "tail" direct_S])));
  (direct_proof.(inductive_mind), RE.InductiveDecl (direct_block Finite
    {| RE.ind_name := "Proof"; RE.ind_indices := [RE.vass direct_name direct_B];
       RE.ind_sort := Sort.sSProp; RE.ind_type := direct_arrow direct_B (R.tSort Sort.sSProp);
       RE.ind_kelim := IntoAny; RE.ind_relevance := Irrelevant;
       RE.ind_ctors := [{| RE.cstr_name := "proof"; RE.cstr_args := []; RE.cstr_indices := [direct_true];
         RE.cstr_type := R.mkApps (R.tRel 0) [direct_true]; RE.cstr_arity := 0 |}]; RE.ind_projs := [] |}));
  (direct_axiom_kn,RE.ConstantDecl (direct_global_constant None));
  (direct_alias_kn,RE.ConstantDecl (direct_global_constant (Some direct_true)))].
Definition direct_compare := isconv_template_direct direct_env template_exact_universes.
Definition direct_head := template_whnf direct_env template_exact_universes.
Definition direct_type := template_infer direct_env template_exact_universes.
Definition direct_value_context := [RE.vass direct_name direct_B].
Definition direct_function_context := [RE.vass direct_name (direct_arrow direct_B direct_B)].
Definition direct_case_info : case_info :=
 {| ci_ind := direct_bool; ci_npar := 0; ci_relevance := Relevant |}.
Definition direct_predicate : R.predicate R.term :=
 {| R.puinst := []; R.pparams := []; R.pcontext := [direct_name]; R.preturn := direct_B; R.pinvert := None |}.
Definition direct_branch body : R.branch R.term := {| R.bcontext := []; R.bbody := body |}.
Definition direct_case c last := R.tCase direct_case_info direct_predicate c
 [direct_branch direct_false; direct_branch last].
Definition direct_fix body : RB.mfixpoint R.term :=
 [{| RB.dname := direct_name; RB.dtype := direct_arrow direct_B direct_B;
     RB.dbody := R.tLambda direct_name direct_B body; RB.rarg := 0 |}].
Definition direct_cofix body : RB.mfixpoint R.term :=
 [{| RB.dname := direct_name; RB.dtype := direct_C;
     RB.dbody := R.mkApps (R.tConstruct direct_coind 0 []) [body]; RB.rarg := 0 |}].
Definition direct_stream_block head : RB.mfixpoint R.term :=
 [{| RB.dname := direct_name; RB.dtype := direct_S;
     RB.dbody := R.mkApps (R.tConstruct direct_stream 0 []) [head;R.tRel 0]; RB.rarg := 0 |}].

Example direct_reflexivity_without_budget : direct_compare 0 [] direct_B Sort.type0 direct_true direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_distinct_constructors : direct_compare 32 [] direct_B Sort.type0 direct_true direct_false = Some false.
Proof. vm_compute. reflexivity. Qed.
Example direct_constructor_against_variable :
 direct_compare 32 direct_value_context direct_B Sort.type0 direct_true (R.tRel 0) = Some false.
Proof. vm_compute. reflexivity. Qed.
Example direct_beta : direct_compare 32 [] direct_B Sort.type0 (R.mkApps direct_id [direct_true]) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_nested_applications :
 direct_compare 64 [] direct_B Sort.type0
   (R.tApp (R.tApp (R.tLambda direct_name direct_B direct_id) [direct_false]) [direct_true]) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_zeta : direct_compare 32 [] direct_B Sort.type0
 (R.tLetIn direct_name direct_true direct_B (R.tRel 0)) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_delta : direct_compare 32 [] direct_B Sort.type0 (R.tConst direct_alias_kn []) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_cast : direct_compare 32 [] direct_B Sort.type0 (R.tCast direct_true Cast direct_B) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_local_definition : direct_compare 32 [RE.vdef direct_name direct_true direct_B]
 direct_B Sort.type0 (R.tRel 0) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_opaque_constant_refutation : direct_compare 32 direct_value_context direct_B Sort.type0
 (R.tConst direct_axiom_kn []) (R.tRel 0) = Some false.
Proof. vm_compute. reflexivity. Qed.
Example direct_function_eta : direct_compare 64 direct_function_context (direct_arrow direct_B direct_B) Sort.type0
 (R.tRel 0) (R.tLambda direct_other_name direct_B (R.mkApps (R.tRel 1) [R.tRel 0])) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_function_body_refutation : direct_compare 64 [] (direct_arrow direct_B direct_B) Sort.type0
 (R.tLambda direct_name direct_B direct_true) (R.tLambda direct_name direct_B direct_false) = Some false.
Proof. vm_compute. reflexivity. Qed.
Example direct_product_binder_names : direct_compare 32 [] (R.tSort Sort.type0) Sort.type1
 (R.tProd direct_name direct_B direct_B) (R.tProd direct_other_name direct_B direct_B) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_application_argument_refutation : direct_compare 64 direct_function_context direct_B Sort.type0
 (R.mkApps (R.tRel 0) [direct_true]) (R.mkApps (R.tRel 0) [direct_false]) = Some false.
Proof. vm_compute. reflexivity. Qed.
Example direct_application_argument_beta : direct_compare 64 direct_function_context direct_B Sort.type0
 (R.mkApps (R.tRel 0) [R.mkApps direct_id [direct_true]]) (R.mkApps (R.tRel 0) [direct_true]) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_record_eta : direct_compare 64 [RE.vass direct_name direct_R] direct_R Sort.type0
 (R.tRel 0) (direct_box (R.tProj direct_projection (R.tRel 0))) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_record_fields_refute : direct_compare 64 [] direct_R Sort.type0 (direct_box direct_true) (direct_box direct_false) = Some false.
Proof. vm_compute. reflexivity. Qed.
Example direct_projection_iota : direct_compare 32 [] direct_B Sort.type0
 (R.tProj direct_projection (direct_box direct_true)) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_case_iota : direct_compare 32 [] direct_B Sort.type0 (direct_case direct_true direct_true) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_neutral_case_branches : direct_compare 64 direct_value_context direct_B Sort.type0
 (direct_case (R.tRel 0) direct_true) (direct_case (R.tRel 0) direct_false) = Some false.
Proof. vm_compute. reflexivity. Qed.
Example direct_neutral_case_congruence : direct_compare 64 direct_value_context direct_B Sort.type0
 (direct_case (R.tRel 0) (R.mkApps direct_id [direct_true])) (direct_case (R.tRel 0) direct_true) = Some true.
Proof. vm_compute. reflexivity. Qed.
(** A match that stores its indices is compared at declared types: each
    branch body at its branch's motive application, read off the
    declaration rather than inferred from the body. *)
Definition direct_indexed_case c last := R.tCase direct_case_info
 {| R.puinst := []; R.pparams := []; R.pcontext := [direct_name]; R.preturn := direct_B; R.pinvert := Some [] |}
 c [direct_branch direct_false; direct_branch last].
Definition direct_beta_alias :=
 R.mkApps (R.tLambda direct_name (R.tVar "unknown") (R.tConst direct_alias_kn [])) [direct_true].
Example direct_neutral_case_at_declared_types : direct_compare 64 direct_value_context direct_B Sort.type0
 (direct_indexed_case (R.tRel 0) direct_beta_alias) (direct_indexed_case (R.tRel 0) direct_true) = Some true.
Proof. vm_compute. reflexivity. Qed.
(** Record eta walks the constructor's telescope: the fields are compared
    at their declared types, read off the constructor, not inferred. *)
Example direct_record_fields_at_declared_types : direct_compare 64 [RE.vass direct_name direct_R] direct_R Sort.type0
 (R.tRel 0) (direct_box (R.tProj direct_projection (R.tRel 0))) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_record_field_beta : direct_compare 64 [] direct_R Sort.type0
 (direct_box direct_beta_alias) (direct_box direct_true) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_fix_iota : direct_compare 64 [] direct_B Sort.type0
 (R.mkApps (R.tFix (direct_fix (R.tRel 0)) 0) [direct_true]) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_blocked_fix_body_refutation : direct_compare 96 direct_value_context direct_B Sort.type0
 (R.mkApps (R.tFix (direct_fix direct_true) 0) [R.tRel 0])
 (R.mkApps (R.tFix (direct_fix direct_false) 0) [R.tRel 0]) = Some false.
Proof. vm_compute. reflexivity. Qed.
Example direct_cofix_body_refutation : direct_compare 64 [] direct_C Sort.type0
 (R.tCoFix (direct_cofix direct_true) 0) (R.tCoFix (direct_cofix direct_false) 0) = Some false.
Proof. vm_compute. reflexivity. Qed.
(** Recursive bodies are compared at their declared type, so a body whose
    type cannot be inferred is still compared by reduction. *)
Definition direct_uninferable_cofix : RB.mfixpoint R.term :=
 [{| RB.dname := direct_name; RB.dtype := direct_C;
     RB.dbody := R.mkApps (R.tLambda direct_name (R.tVar "unknown")
       (R.mkApps (R.tConstruct direct_coind 0 []) [direct_true])) [direct_true]; RB.rarg := 0 |}].
Example direct_cofix_body_at_declared_type : direct_compare 64 [] direct_C Sort.type0
 (R.tCoFix direct_uninferable_cofix 0) (R.tCoFix (direct_cofix direct_true) 0) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_cofix_projection : direct_compare 64 [] direct_B Sort.type0
 (R.tProj (mkProjection direct_stream 0 0) (R.tCoFix (direct_stream_block direct_true) 0)) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_sprop_irrelevance : direct_compare 0 [] direct_P Sort.sSProp (R.tRel 0) (R.tRel 1) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_sort_distinction : direct_compare 32 [] (R.tSort Sort.type0) Sort.type1
 (R.tSort Sort.sSProp) (R.tSort Sort.sProp) = Some false.
Proof. vm_compute. reflexivity. Qed.
Example direct_unresolved_universes : direct_compare 32 [] (R.tSort Sort.type1) (Sort.super Sort.type1)
 (R.tSort Sort.type0) (R.tSort Sort.type1) = None.
Proof. vm_compute. reflexivity. Qed.
Example direct_budget_exhaustion : direct_compare 0 [] direct_B Sort.type0 direct_true direct_false = None.
Proof. vm_compute. reflexivity. Qed.
Example direct_type_reader : direct_type 32 [] (R.mkApps direct_id [direct_true]) = Some direct_B.
Proof. vm_compute. reflexivity. Qed.
Example direct_constructor_type_reader : direct_type 32 [] (direct_box direct_true) = Some direct_R.
Proof. vm_compute. reflexivity. Qed.

(** The argument's relevance is read from the binder of the function's type,
    which typing makes irrelevant for a proof. *)
Example direct_proof_arguments_are_irrelevant :
 let Γ := [RE.vass direct_name direct_P; RE.vass direct_name direct_P;
           RE.vass direct_name (R.tProd {| binder_name := nAnon; binder_relevance := Irrelevant |}
             direct_P direct_B)] in
 direct_compare 64 Γ direct_B Sort.type0
   (R.mkApps (R.tRel 2) [R.tRel 0]) (R.mkApps (R.tRel 2) [R.tRel 1]) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_prop_is_proof_relevant :
 direct_compare 32 [RE.vass direct_name (R.tRel 1);RE.vass direct_name (R.tRel 0);
     RE.vass direct_name (R.tSort Sort.sProp)]
   (R.tRel 2) Sort.sProp (R.tRel 0) (R.tRel 1) = Some false.
Proof. vm_compute. reflexivity. Qed.
Example direct_unresolved_instance_is_not_rejected :
 direct_compare 32 [] direct_B Sort.type0 (R.tConst direct_axiom_kn [])
   (R.tConst direct_axiom_kn [Universe.make LevelExpr.set]) = None.
Proof. vm_compute. reflexivity. Qed.
Example direct_missing_global_is_not_rejected :
 direct_compare 32 [] direct_B Sort.type0
   (R.tConst (MPfile [],"Missing") []) direct_true = None.
Proof. vm_compute. reflexivity. Qed.
Definition direct_proof_case_info : case_info :=
 {| ci_ind := direct_proof; ci_npar := 0; ci_relevance := Relevant |}.
Definition direct_proof_predicate : R.predicate R.term :=
 {| R.puinst := []; R.pparams := []; R.pcontext := [direct_name;direct_name]; R.preturn := direct_B;
    R.pinvert := Some [direct_true] |}.
Example direct_singleton_guard_reduces_opaque_proof :
 direct_compare 64 [RE.vass direct_name direct_P] direct_B Sort.type0
   (R.tCase direct_proof_case_info direct_proof_predicate (R.tRel 0) [direct_branch direct_true]) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
(** The guard instantiates the motive at the indices the match stores, as
    Rocq's [CaseInvert] does, so it reads nothing about the scrutinee: an
    unbound one is no obstacle, and a match that stores no indices is left
    undecided rather than guessed. *)
Example direct_singleton_guard_ignores_scrutinee :
 direct_compare 64 [] direct_B Sort.type0
   (R.tCase direct_proof_case_info direct_proof_predicate (R.tVar "unbound")
     [direct_branch direct_true]) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.

(** The guard compares the motive applications unreduced, as the source
    rule states them, so its comparison takes the beta steps itself. *)
Example direct_singleton_guard_needs_no_sort_read :
 direct_head 5 []
   (R.tCase direct_proof_case_info direct_proof_predicate (R.tVar "unbound")
     [direct_branch direct_true]) = Some direct_true.
Proof. vm_compute. reflexivity. Qed.

Example direct_singleton_step_ignores_sort_callback :
 template_case_step direct_env template_exact_universes (direct_head 16)
   (fun _ _ => None)
   (template_compare_with 16 (template_compare_worker direct_env template_exact_universes 16))
   [] direct_proof_case_info direct_proof_predicate (R.tVar "unbound")
   [direct_branch direct_true] = Some direct_true.
Proof. vm_compute. reflexivity. Qed.
Example direct_singleton_guard_needs_stored_indices :
 direct_compare 64 [RE.vass direct_name direct_P] direct_B Sort.type0
   (R.tCase direct_proof_case_info
     {| R.puinst := []; R.pparams := []; R.pcontext := [direct_name;direct_name];
        R.preturn := direct_B; R.pinvert := None |}
     (R.tRel 0) [direct_branch direct_true]) direct_true = None.
Proof. vm_compute. reflexivity. Qed.
(** Inferring the type of a match that stores its indices does not read the
    scrutinee either; without them it reads the scrutinee's type. The type is
    the motive applied to the indices and the scrutinee, unreduced, as the
    source rule states it. *)
Example direct_case_type_ignores_scrutinee :
 direct_type 8 [] (R.tCase direct_proof_case_info direct_proof_predicate (R.tVar "unbound")
   [direct_branch direct_true]) =
 Some (R.mkApps (R.tLambda direct_name direct_B
     (R.tLambda direct_name (R.mkApps (R.tInd direct_proof []) [R.tRel 0]) direct_B))
   [direct_true; R.tVar "unbound"]).
Proof. vm_compute. reflexivity. Qed.
Example direct_case_type_without_indices_reads_scrutinee :
 direct_type 8 [] (R.tCase direct_proof_case_info
   {| R.puinst := []; R.pparams := []; R.pcontext := [direct_name;direct_name];
      R.preturn := direct_B; R.pinvert := None |}
   (R.tVar "unbound") [direct_branch direct_true]) = None.
Proof. vm_compute. reflexivity. Qed.
Example direct_function_type_reader :
 direct_type 32 direct_function_context (R.tLambda direct_name direct_B
   (R.mkApps (R.tRel 1) [R.tRel 0])) = Some (direct_arrow direct_B direct_B).
Proof. vm_compute. reflexivity. Qed.
Definition direct_dependent_function_type :=
 R.tProd direct_name (R.tSort Sort.type0) (R.tProd direct_name (R.tRel 0) (R.tRel 1)).
Example direct_dependent_function_eta :
 direct_compare 128 [RE.vass direct_name direct_dependent_function_type]
 direct_dependent_function_type Sort.type1 (R.tRel 0)
 (R.tLambda direct_name (R.tSort Sort.type0)
   (R.tLambda direct_name (R.tRel 0) (R.mkApps (R.tRel 2) [R.tRel 1;R.tRel 0]))) = Some true.
Proof. vm_compute. reflexivity. Qed.

Example direct_inferred_conversion :
 infer_template_conversion direct_env template_exact_universes 64 []
   (R.mkApps direct_id [direct_true]) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_inferred_type_failure :
 infer_template_conversion direct_env template_exact_universes 32 []
   (R.tEvar 0 []) direct_true = None.
Proof. vm_compute. reflexivity. Qed.
Definition direct_parameterized_record := mkInd (MPfile [],"DirectParameterizedRecord") 0.
Definition direct_parameterized_type A := R.mkApps (R.tInd direct_parameterized_record []) [A].
Definition direct_parameterized_body : RE.one_inductive_body :=
 {| RE.ind_name := "ParameterizedRecord"; RE.ind_indices := []; RE.ind_sort := Sort.type0;
    RE.ind_type := direct_arrow (R.tSort Sort.type0) (R.tSort Sort.type0);
    RE.ind_kelim := IntoAny; RE.ind_relevance := Relevant;
    RE.ind_ctors :=
     [{| RE.cstr_name := "parameterized_box";
         RE.cstr_args := [RE.vass direct_name (R.tRel 0)]; RE.cstr_indices := [];
         RE.cstr_type := direct_arrow (R.tSort Sort.type0)
           (direct_arrow (R.tRel 0) (R.mkApps (R.tRel 2) [R.tRel 1])); RE.cstr_arity := 1 |}];
    RE.ind_projs := [direct_projection_body "parameterized_field" (R.tRel 1)] |}.
Definition direct_parameterized_env : RE.global_declarations :=
 (direct_parameterized_record.(inductive_mind), RE.InductiveDecl
   {| RE.ind_finite := BiFinite; RE.ind_npars := 1;
      RE.ind_params := [RE.vass direct_name (R.tSort Sort.type0)];
      RE.ind_bodies := [direct_parameterized_body]; RE.ind_universes := Monomorphic_ctx;
      RE.ind_variance := None |}) :: direct_env.
Definition direct_parameterized_projection := mkProjection direct_parameterized_record 1 0.
Definition direct_parameterized_box A x := R.mkApps (R.tConstruct direct_parameterized_record 0 []) [A;x].
Example direct_parameterized_record_eta :
 isconv_template_direct direct_parameterized_env template_exact_universes 96
 [RE.vass direct_name (direct_parameterized_type direct_B)]
 (direct_parameterized_type direct_B) Sort.type0
 (R.tRel 0) (direct_parameterized_box direct_B (R.tProj direct_parameterized_projection (R.tRel 0))) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_parameterized_record_field_refutation :
 isconv_template_direct direct_parameterized_env template_exact_universes 96 []
 (direct_parameterized_type direct_B) Sort.type0
 (direct_parameterized_box direct_B direct_true) (direct_parameterized_box direct_B direct_false) = Some false.
Proof. vm_compute. reflexivity. Qed.
Example direct_parameterized_constructor_inference :
 template_infer direct_parameterized_env template_exact_universes 64 []
   (direct_parameterized_box direct_B direct_true) = Some (direct_parameterized_type direct_B).
Proof. vm_compute. reflexivity. Qed.
Definition direct_field_case_info : case_info :=
 {| ci_ind := direct_wrapper; ci_npar := 0; ci_relevance := Relevant |}.
Definition direct_field_branch body : R.branch R.term := {| R.bcontext := [direct_name]; R.bbody := body |}.
Example direct_case_branch_binder_congruence :
 direct_compare 96 [RE.vass direct_name direct_W] direct_B Sort.type0
 (R.tCase direct_field_case_info direct_predicate (R.tRel 0) [direct_field_branch (R.tRel 0)])
 (R.tCase direct_field_case_info direct_predicate (R.tRel 0)
   [direct_field_branch (R.mkApps direct_id [R.tRel 0])]) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_case_branch_binder_refutation :
 direct_compare 96 [RE.vass direct_name direct_W] direct_B Sort.type0
 (R.tCase direct_field_case_info direct_predicate (R.tRel 0) [direct_field_branch (R.tRel 0)])
 (R.tCase direct_field_case_info direct_predicate (R.tRel 0) [direct_field_branch direct_true]) = Some false.
Proof. vm_compute. reflexivity. Qed.
Example direct_universe_constraints_are_decided :
 template_sort_compare (template_constraint_universes UnivConstraintSet.empty)
   Sort.type0 Sort.type1 = Some false.
Proof. vm_compute. reflexivity. Qed.
Example direct_universe_instance_constraints_are_decided :
 template_instance_compare (template_constraint_universes UnivConstraintSet.empty)
   [Universe.make LevelExpr.set] [Universe.make LevelExpr.type1] = Some false.
Proof. vm_compute. reflexivity. Qed.

Definition direct_parameterized_constructor_type :=
 direct_arrow (R.tSort Sort.type0) (direct_arrow (R.tRel 0) (direct_parameterized_type (R.tRel 1))).
Example direct_partial_constructor_eta :
 isconv_template_direct direct_parameterized_env template_exact_universes 128 []
 direct_parameterized_constructor_type Sort.type1 (R.tConstruct direct_parameterized_record 0 [])
 (R.tLambda direct_name (R.tSort Sort.type0)
   (R.tLambda direct_name (R.tRel 0) (direct_parameterized_box (R.tRel 1) (R.tRel 0)))) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_partial_inductive_eta :
 isconv_template_direct direct_parameterized_env template_exact_universes 96 []
 (direct_arrow (R.tSort Sort.type0) (R.tSort Sort.type0)) Sort.type1
 (R.tInd direct_parameterized_record [])
 (R.tLambda direct_name (R.tSort Sort.type0) (direct_parameterized_type (R.tRel 0))) = Some true.
Proof. vm_compute. reflexivity. Qed.
Definition direct_parameterized_variant := mkInd (MPfile [],"DirectParameterizedVariant") 0.
Definition direct_parameterized_variant_type A := R.mkApps (R.tInd direct_parameterized_variant []) [A].
Definition direct_parameterized_variant_box A x := R.mkApps (R.tConstruct direct_parameterized_variant 0 []) [A;x].
Definition direct_parameterized_case_env : RE.global_declarations :=
 (direct_parameterized_variant.(inductive_mind), RE.InductiveDecl
   {| RE.ind_finite := Finite; RE.ind_npars := 1;
      RE.ind_params := [RE.vass direct_name (R.tSort Sort.type0)];
      RE.ind_bodies :=
       [{| RE.ind_name := "Variant"; RE.ind_indices := []; RE.ind_sort := Sort.type0;
           RE.ind_type := direct_parameterized_body.(RE.ind_type); RE.ind_kelim := IntoAny;
           RE.ind_relevance := Relevant; RE.ind_ctors := direct_parameterized_body.(RE.ind_ctors);
           RE.ind_projs := [] |}];
      RE.ind_universes := Monomorphic_ctx; RE.ind_variance := None |}) :: direct_env.
Definition direct_parameterized_case_info : case_info :=
 {| ci_ind := direct_parameterized_variant; ci_npar := 1; ci_relevance := Relevant |}.
Definition direct_parameterized_predicate : R.predicate R.term :=
 {| R.puinst := []; R.pparams := [direct_B]; R.pcontext := [direct_name]; R.preturn := direct_B; R.pinvert := None |}.
Example direct_parameterized_iota :
 isconv_template_direct direct_parameterized_case_env template_exact_universes 96 [] direct_B Sort.type0
 (R.tCase direct_parameterized_case_info direct_parameterized_predicate
   (direct_parameterized_variant_box direct_B direct_true) [direct_field_branch (R.tRel 0)]) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_parameterized_case_branch_congruence :
 isconv_template_direct direct_parameterized_case_env template_exact_universes 128
 [RE.vass direct_name (direct_parameterized_variant_type direct_B)] direct_B Sort.type0
 (R.tCase direct_parameterized_case_info direct_parameterized_predicate (R.tRel 0)
   [direct_field_branch (R.tRel 0)])
 (R.tCase direct_parameterized_case_info direct_parameterized_predicate (R.tRel 0)
   [direct_field_branch (R.mkApps direct_id [R.tRel 0])]) = Some true.
Proof. vm_compute. reflexivity. Qed.
Definition direct_second_argument_fix : RB.mfixpoint R.term :=
 [{| RB.dname := direct_name;
     RB.dtype := direct_arrow direct_B (direct_arrow direct_B direct_B);
     RB.dbody := R.tLambda direct_name direct_B (R.tLambda direct_name direct_B (R.tRel 0)); RB.rarg := 1 |}].
Example direct_nested_partial_fix_unlocks_reduction :
 direct_compare 128 [] direct_B Sort.type0
 (R.tApp (R.tApp (R.tFix direct_second_argument_fix 0) [direct_false]) [direct_true]) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Definition direct_named_fix : RB.mfixpoint R.term :=
 [{| RB.dname := direct_other_name; RB.dtype := direct_arrow direct_B direct_B;
     RB.dbody := R.tLambda direct_other_name direct_B (R.tRel 0); RB.rarg := 0 |}].
Example direct_fix_body_alpha_congruence :
 direct_compare 128 direct_value_context direct_B Sort.type0
 (R.mkApps (R.tFix (direct_fix (R.tRel 0)) 0) [R.tRel 0])
 (R.mkApps (R.tFix direct_named_fix 0) [R.tRel 0]) = Some true.
Proof. vm_compute. reflexivity. Qed.
Definition direct_mutual_cofix last : RB.mfixpoint R.term :=
 (direct_cofix direct_true) ++ (direct_cofix last).
Example direct_later_cofix_body_refutation :
 direct_compare 128 [] direct_C Sort.type0
 (R.tCoFix (direct_mutual_cofix direct_false) 0)
 (R.tCoFix (direct_mutual_cofix direct_true) 0) = Some false.
Proof. vm_compute. reflexivity. Qed.
Definition direct_omega_lambda := R.tLambda direct_name direct_B (R.mkApps (R.tRel 0) [R.tRel 0]).
Example direct_nonterminating_raw_input_is_inconclusive :
 direct_compare 32 [] direct_B Sort.type0
 (R.mkApps direct_omega_lambda [direct_omega_lambda]) direct_true = None.
Proof. vm_compute. reflexivity. Qed.

(** Let-bindings in parameters and constructor telescopes are retained by
    Template declarations, although they are not explicit constructor arguments. *)
Definition direct_let_ind := mkInd (MPfile [],"DirectLetFields") 0.
Definition direct_let_parameters : RE.context :=
 [RE.vdef direct_name (R.tRel 0) (R.tSort Sort.type0);
  RE.vass direct_name (R.tSort Sort.type0)].
Definition direct_let_fields : RE.context :=
 [RE.vdef direct_name (R.tRel 0) (R.tRel 1); RE.vass direct_name (R.tRel 0)].
Definition direct_let_constructor : RE.constructor_body :=
 {| RE.cstr_name := "let_fields"; RE.cstr_args := direct_let_fields; RE.cstr_indices := [];
    RE.cstr_type := R.tProd direct_name (R.tSort Sort.type0)
      (R.tLetIn direct_name (R.tRel 0) (R.tSort Sort.type0)
        (R.tProd direct_name (R.tRel 0)
          (R.tLetIn direct_name (R.tRel 0) (R.tRel 1) (R.mkApps (R.tRel 4) [R.tRel 3]))));
    RE.cstr_arity := 1 |}.
Definition direct_let_env : RE.global_declarations :=
 (direct_let_ind.(inductive_mind),RE.InductiveDecl
  {| RE.ind_finite := Finite; RE.ind_npars := 1; RE.ind_params := direct_let_parameters;
     RE.ind_bodies :=
      [{| RE.ind_name := "LetFields"; RE.ind_indices := []; RE.ind_sort := Sort.type0;
          RE.ind_type := R.tProd direct_name (R.tSort Sort.type0)
            (R.tLetIn direct_name (R.tRel 0) (R.tSort Sort.type0) (R.tSort Sort.type0));
          RE.ind_kelim := IntoAny; RE.ind_relevance := Relevant;
          RE.ind_ctors := [direct_let_constructor]; RE.ind_projs := [] |}];
     RE.ind_universes := Monomorphic_ctx; RE.ind_variance := None |}) :: direct_env.
Definition direct_let_case x body :=
 R.tCase {| ci_ind := direct_let_ind; ci_npar := 1; ci_relevance := Relevant |}
   direct_parameterized_predicate x
   [{| R.bcontext := [direct_name;direct_name]; R.bbody := body |}].
Example direct_parameter_let_is_materialized :
 template_parameter_values
   {| RE.ind_finite := Finite; RE.ind_npars := 1; RE.ind_params := direct_let_parameters;
      RE.ind_bodies := []; RE.ind_universes := Monomorphic_ctx; RE.ind_variance := None |}
   [] [direct_B] = Some [direct_B;direct_B].
Proof. vm_compute. reflexivity. Qed.
Example direct_iota_materializes_constructor_lets :
 template_whnf direct_let_env template_exact_universes 64 []
   (direct_let_case (R.mkApps (R.tConstruct direct_let_ind 0 []) [direct_B;direct_true]) (R.tRel 0))
   = Some direct_true.
Proof. vm_compute. reflexivity. Qed.
Example direct_branch_comparison_under_constructor_lets :
 isconv_template_direct direct_let_env template_exact_universes 128
   [RE.vass direct_name (R.mkApps (R.tInd direct_let_ind []) [direct_B])]
   direct_B Sort.type0 (direct_let_case (R.tRel 0) (R.tRel 0))
   (direct_let_case (R.tRel 0) (R.tRel 1)) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_branch_refutation_under_constructor_lets :
 isconv_template_direct direct_let_env template_exact_universes 128
   [RE.vass direct_name (R.mkApps (R.tInd direct_let_ind []) [direct_B])]
   direct_B Sort.type0 (direct_let_case (R.tRel 0) (R.tRel 0))
   (direct_let_case (R.tRel 0) direct_true) = Some false.
Proof. vm_compute. reflexivity. Qed.

Definition direct_index_let_ind := mkInd (MPfile [],"DirectIndexLet") 0.
Definition direct_index_let_env : RE.global_declarations :=
 (direct_index_let_ind.(inductive_mind),RE.InductiveDecl (direct_block Finite
  {| RE.ind_name := "IndexLet"; RE.ind_indices := direct_let_parameters; RE.ind_sort := Sort.type1;
     RE.ind_type := R.tProd direct_name (R.tSort Sort.type0)
       (R.tLetIn direct_name (R.tRel 0) (R.tSort Sort.type0) (R.tSort Sort.type1));
     RE.ind_kelim := IntoAny; RE.ind_relevance := Relevant;
     RE.ind_ctors := [{| RE.cstr_name := "index_let"; RE.cstr_args := []; RE.cstr_indices := [direct_B];
       RE.cstr_type := R.mkApps (R.tRel 0) [direct_B]; RE.cstr_arity := 0 |}]; RE.ind_projs := [] |})) :: direct_env.
(** A match's type is the motive applied to its indices, unreduced; these
    tests read its head to check that the indices were the right ones. *)
Definition direct_inferred_head Σ Γ t :=
 match template_infer Σ template_exact_universes 64 Γ t with
 | Some T => template_whnf Σ template_exact_universes 64 Γ T
 | None => None
 end.
Definition direct_index_let_case c body :=
 R.tCase {| ci_ind := direct_index_let_ind; ci_npar := 0; ci_relevance := Relevant |}
   {| R.puinst := []; R.pparams := []; R.pcontext := [direct_name;direct_name;direct_name];
      R.preturn := R.tRel 1; R.pinvert := None |} c [direct_branch body].
Definition direct_index_let_context :=
 [RE.vass direct_name (R.mkApps (R.tInd direct_index_let_ind []) [direct_B])].
Example direct_case_inference_materializes_index_lets :
 direct_inferred_head direct_index_let_env direct_index_let_context
   (direct_index_let_case (R.tRel 0) direct_true) = Some direct_B.
Proof. vm_compute. reflexivity. Qed.
(** Without stored indices, a scrutinee whose head reduces to a constructor
    shows them: here its declared type is unbound, so it cannot be typed. *)
Example direct_case_inference_reads_constructor_indices :
 direct_inferred_head direct_index_let_env
   [RE.vdef direct_name (R.tConstruct direct_index_let_ind 0 []) (R.tVar "unbound")]
   (direct_index_let_case (R.tRel 0) direct_true) = Some direct_B.
Proof. vm_compute. reflexivity. Qed.
(** The indices are read through the parameter and the fields: [tag A a]
    has index [a]. *)
Definition direct_tag_ind := mkInd (MPfile [],"DirectTag") 0.
Definition direct_tag_env : RE.global_declarations :=
 (direct_tag_ind.(inductive_mind),RE.InductiveDecl
  {| RE.ind_finite := Finite; RE.ind_npars := 1;
     RE.ind_params := [RE.vass direct_name (R.tSort Sort.type0)];
     RE.ind_bodies := [{| RE.ind_name := "Tag"; RE.ind_indices := [RE.vass direct_name (R.tRel 0)];
       RE.ind_sort := Sort.type0;
       RE.ind_type := R.tProd direct_name (R.tSort Sort.type0)
         (R.tProd direct_name (R.tRel 0) (R.tSort Sort.type0));
       RE.ind_kelim := IntoAny; RE.ind_relevance := Relevant;
       RE.ind_ctors := [{| RE.cstr_name := "tag"; RE.cstr_args := [RE.vass direct_name (R.tRel 0)];
         RE.cstr_indices := [R.tRel 0];
         RE.cstr_type := R.tProd direct_name (R.tSort Sort.type0)
           (R.tProd direct_name (R.tRel 0) (R.mkApps (R.tRel 2) [R.tRel 1; R.tRel 0]));
         RE.cstr_arity := 1 |}]; RE.ind_projs := [] |}];
     RE.ind_universes := Monomorphic_ctx; RE.ind_variance := None |}) :: direct_env.
Example direct_case_inference_reads_field_indices :
 direct_inferred_head direct_tag_env
   [RE.vdef direct_name (R.mkApps (R.tConstruct direct_tag_ind 0 []) [direct_B; direct_true])
     (R.tVar "unbound")]
   (R.tCase {| ci_ind := direct_tag_ind; ci_npar := 1; ci_relevance := Relevant |}
     {| R.puinst := []; R.pparams := [direct_B]; R.pcontext := [direct_name;direct_name];
        R.preturn := R.tRel 1; R.pinvert := None |} (R.tRel 0)
     [{| R.bcontext := [direct_name]; R.bbody := R.tRel 0 |}]) = Some direct_true.
Proof. vm_compute. reflexivity. Qed.
Example direct_index_let_iota :
 isconv_template_direct direct_index_let_env template_exact_universes 64 [] direct_B Sort.type0
   (direct_index_let_case (R.tConstruct direct_index_let_ind 0 []) direct_true) direct_true = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_index_let_branch_refutation :
 isconv_template_direct direct_index_let_env template_exact_universes 128 direct_index_let_context direct_B Sort.type0
   (direct_index_let_case (R.tRel 0) direct_true) (direct_index_let_case (R.tRel 0) direct_false) = Some false.
Proof. vm_compute. reflexivity. Qed.

(** The second record field depends on the first through a local definition. *)
Definition direct_dependent_record := mkInd (MPfile [],"DirectDependentRecord") 0.
Definition direct_D := R.tInd direct_dependent_record [].
Definition direct_dependent_projection k := mkProjection direct_dependent_record 0 k.
Definition direct_dependent_record_env : RE.global_declarations :=
 (direct_dependent_record.(inductive_mind),RE.InductiveDecl (direct_block BiFinite
  (direct_ind_body "DependentRecord" Sort.type1 Relevant
   [{| RE.cstr_name := "dependent_record";
       RE.cstr_args := [RE.vass direct_name (R.tRel 0);
         RE.vdef direct_name (R.tRel 0) (R.tSort Sort.type0);
         RE.vass direct_name (R.tSort Sort.type0)];
       RE.cstr_indices := [];
       RE.cstr_type := R.tProd direct_name (R.tSort Sort.type0)
         (R.tLetIn direct_name (R.tRel 0) (R.tSort Sort.type0)
           (R.tProd direct_name (R.tRel 0) (R.tRel 3))); RE.cstr_arity := 2 |}]
   [direct_projection_body "type" (R.tSort Sort.type0);
    direct_projection_body "value" (R.tProj (direct_dependent_projection 0) (R.tRel 0))]))) :: direct_env.
Example direct_dependent_record_projection_inference :
 template_infer direct_dependent_record_env template_exact_universes 64 [RE.vass direct_name direct_D]
   (R.tProj (direct_dependent_projection 1) (R.tRel 0)) =
 Some (R.tProj (direct_dependent_projection 0) (R.tRel 0)).
Proof. vm_compute. reflexivity. Qed.
Example direct_dependent_record_eta_through_let :
 isconv_template_direct direct_dependent_record_env template_exact_universes 128
   [RE.vass direct_name direct_D] direct_D Sort.type1 (R.tRel 0)
   (R.mkApps (R.tConstruct direct_dependent_record 0 [])
     [R.tProj (direct_dependent_projection 0) (R.tRel 0);
      R.tProj (direct_dependent_projection 1) (R.tRel 0)]) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example direct_dependent_record_field_refutation :
 isconv_template_direct direct_dependent_record_env template_exact_universes 128 [] direct_D Sort.type1
   (R.mkApps (R.tConstruct direct_dependent_record 0 []) [direct_B;direct_true])
   (R.mkApps (R.tConstruct direct_dependent_record 0 []) [direct_B;direct_false]) = Some false.
Proof. vm_compute. reflexivity. Qed.

Definition direct_irrelevant_name : aname :=
 {| binder_name := nAnon; binder_relevance := Irrelevant |}.

(** Index-determined data permits large elimination, but the proof-field
    reconstruction rule must not synthesize irrelevant data projections. *)
Definition direct_indexed_data_ind := mkInd (MPfile [],"DirectIndexedData") 0.
Definition direct_indexed_data_env : RE.global_declarations :=
 (direct_indexed_data_ind.(inductive_mind), RE.InductiveDecl (direct_block Finite
   {| RE.ind_name := "IndexedData"; RE.ind_indices := [RE.vass direct_name direct_B];
      RE.ind_sort := Sort.sSProp; RE.ind_type := direct_arrow direct_B (R.tSort Sort.sSProp);
      RE.ind_kelim := IntoAny; RE.ind_relevance := Irrelevant;
      RE.ind_ctors := [{| RE.cstr_name := "indexed_data";
        RE.cstr_args := [RE.vass direct_name direct_B]; RE.cstr_indices := [R.tRel 0];
        RE.cstr_type := direct_arrow direct_B (R.mkApps (R.tRel 1) [R.tRel 0]);
        RE.cstr_arity := 1 |}]; RE.ind_projs := [] |})) :: direct_env.
Definition direct_indexed_data_case c :=
 R.tCase {| ci_ind := direct_indexed_data_ind; ci_npar := 0; ci_relevance := Relevant |}
   {| R.puinst := []; R.pparams := []; R.pcontext := [direct_irrelevant_name; direct_name];
      R.preturn := direct_B; R.pinvert := Some [direct_true] |}
   c [{| R.bcontext := [direct_name]; R.bbody := direct_true |}].

Example direct_indexed_data_does_not_use_proof_field_reconstruction :
 template_whnf direct_indexed_data_env template_exact_universes 64
   [RE.vass direct_irrelevant_name (R.mkApps (R.tInd direct_indexed_data_ind []) [direct_true])]
   (direct_indexed_data_case (R.tRel 0)) =
 Some (direct_indexed_data_case (R.tRel 0)).
Proof. vm_compute. reflexivity. Qed.

Definition direct_singleton_field_ind := mkInd (MPfile [],"DirectSingletonField") 0.
Definition direct_singleton_field_type := R.tInd direct_singleton_field_ind [].
Definition direct_singleton_field_info : case_info :=
 {| ci_ind := direct_singleton_field_ind; ci_npar := 0; ci_relevance := Relevant |}.
Definition direct_singleton_field_names := [direct_irrelevant_name;direct_irrelevant_name].
Definition direct_singleton_field_env : RE.global_declarations :=
 (direct_singleton_field_ind.(inductive_mind),RE.InductiveDecl (direct_block Finite
  (direct_ind_body "SingletonField" Sort.sSProp Irrelevant
   [{| RE.cstr_name := "singleton_field";
       RE.cstr_args := [RE.vdef direct_irrelevant_name (R.tRel 0) direct_P;
         RE.vass direct_irrelevant_name direct_P]; RE.cstr_indices := [];
       RE.cstr_type := R.tProd direct_irrelevant_name direct_P
         (R.tLetIn direct_irrelevant_name (R.tRel 0) direct_P (R.tRel 2)); RE.cstr_arity := 1 |}]
   []))) :: direct_env.
Definition direct_singleton_field_case relevance result body :=
 R.tCase {| ci_ind := direct_singleton_field_ind; ci_npar := 0; ci_relevance := relevance |}
   {| R.puinst := []; R.pparams := []; R.pcontext := [direct_irrelevant_name]; R.preturn := result;
      R.pinvert := Some [] |}
   (R.tRel 0) [{| R.bcontext := direct_singleton_field_names; R.bbody := body |}].
Example direct_singleton_field_projections_and_lets :
 template_whnf direct_singleton_field_env template_exact_universes 96
   [RE.vass direct_irrelevant_name direct_singleton_field_type]
   (direct_singleton_field_case Relevant direct_B
     (R.mkApps (R.tLambda direct_irrelevant_name direct_P direct_true) [R.tRel 0])) = Some direct_true.
Proof. vm_compute. reflexivity. Qed.
Example direct_singleton_field_projection_stays_neutral :
 template_whnf direct_singleton_field_env template_exact_universes 96
   [RE.vass direct_irrelevant_name direct_singleton_field_type]
   (direct_singleton_field_case Irrelevant direct_P (R.tRel 1)) =
 Some (direct_singleton_field_case Irrelevant direct_P (R.tRel 1)).
Proof. vm_compute. reflexivity. Qed.

Definition direct_renamed_singleton_projection :=
 R.tCase {| ci_ind := direct_singleton_field_ind; ci_npar := 0; ci_relevance := Irrelevant |}
   {| R.puinst := []; R.pparams := []; R.pcontext := [direct_irrelevant_name]; R.preturn := direct_P;
      R.pinvert := Some [] |}
   (R.tRel 0)
   [{| R.bcontext := [{| binder_name := nNamed "alias"; binder_relevance := Irrelevant |};
       {| binder_name := nNamed "field"; binder_relevance := Irrelevant |}]; R.bbody := R.tRel 1 |}].

Example direct_singleton_projection_uses_canonical_constructor_names :
 template_whnf direct_singleton_field_env template_exact_universes 96
   [RE.vass direct_irrelevant_name direct_singleton_field_type]
   direct_renamed_singleton_projection =
 Some (direct_singleton_field_case Irrelevant direct_P (R.tRel 1)).
Proof. vm_compute. reflexivity. Qed.

(** A blocked recursive application can itself be the comparison type.
    Exposing its fixpoint head must still permit comparison of inhabitants. *)
Definition direct_type_fix : RB.mfixpoint R.term :=
 [{| RB.dname := direct_name; RB.dtype := direct_arrow direct_B (R.tSort Sort.type0);
     RB.dbody := R.tLambda direct_name direct_B direct_B; RB.rarg := 0 |}].
Definition direct_blocked_type k := R.mkApps (R.tFix direct_type_fix 0) [R.tRel k].
Definition direct_blocked_type_context : RE.context :=
 [RE.vass direct_name (direct_blocked_type 1);
  RE.vass direct_name (direct_blocked_type 0); RE.vass direct_name direct_B].
Example direct_stuck_fix_type_refutation :
 direct_compare 32 direct_blocked_type_context (direct_blocked_type 2) Sort.type0
   (R.tRel 0) (R.tRel 1) = Some false.
Proof. vm_compute. reflexivity. Qed.
Definition direct_blocked_type_alias_context : RE.context :=
 [RE.vdef direct_name (R.tRel 0) (direct_blocked_type 1);
  RE.vass direct_name (direct_blocked_type 0); RE.vass direct_name direct_B].
Example direct_stuck_fix_type_acceptance :
 direct_compare 32 direct_blocked_type_alias_context (direct_blocked_type 2) Sort.type0
   (R.tRel 0) (R.tRel 1) = Some true.
Proof. vm_compute. reflexivity. Qed.

(** Sort reading must expose the trailing let retained by a saturated
    inductive arity before deciding a recursive argument's relevance. *)
Example direct_index_let_sort_reader :
 template_sort direct_index_let_env template_exact_universes 8 []
   (R.mkApps (R.tInd direct_index_let_ind []) [direct_B]) = Some (Sort.super Sort.type0).
Proof. vm_compute. reflexivity. Qed.

Definition direct_index_let_type_fix : RB.mfixpoint R.term :=
 let domain := R.mkApps (R.tInd direct_index_let_ind []) [direct_B] in
 [{| RB.dname := direct_name; RB.dtype := direct_arrow domain (R.tSort Sort.type0);
     RB.dbody := R.tLambda direct_name domain direct_B; RB.rarg := 0 |}].
Example direct_blocked_fix_reads_index_let_sort :
 let t := R.mkApps (R.tFix direct_index_let_type_fix 0) [R.tRel 0] in
 template_whnf direct_index_let_env template_exact_universes 8 direct_index_let_context t = Some t.
Proof. vm_compute. reflexivity. Qed.

Definition direct_let_constructor_fix : RB.mfixpoint R.term :=
 let domain := R.mkApps (R.tInd direct_let_ind []) [direct_B] in
 [{| RB.dname := direct_name; RB.dtype := direct_arrow domain direct_B;
     RB.dbody := R.tLambda direct_name domain direct_true; RB.rarg := 0 |}].
Example direct_fix_reads_constructor_type_with_trailing_let :
 template_whnf direct_let_env template_exact_universes 12 []
   (R.mkApps (R.tFix direct_let_constructor_fix 0)
     [R.mkApps (R.tConstruct direct_let_ind 0 []) [direct_B;direct_true]]) = Some direct_true.
Proof. vm_compute. reflexivity. Qed.
End TemplateConversionTests.

(** * [TemplateConversionTypedTests] *)
From MetaRocq.PCUIC Require PCUICWfUniverses PCUICAnnotatedCumulTyping PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalComparison.
From MetaRocq.SafeChecker Require TemplateConversionFoundations TemplateMetadataCompleteness TemplateBidirectional TemplateSyntaxEquality.
From Stdlib Require Lia.
Module TemplateConversionTypedTests.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Comparisons with constructed source typing derivations. Unlike the
    synthetic family fixtures, these tests assume no typing of the inputs. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICWfUniverses PCUICAnnotatedCumulTyping PCUICAnnotatedSpine.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICComputationalNormalComparison.
Import PCUICToTemplate.
Import PCUICSafeConversionComplete TemplateConversion TemplateConversionFoundations.TemplateConversionCorrectness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionReduction TemplateConversionFoundations.TemplateConversionHeadReduction TemplateConversionFoundations.TemplateConversionComparison TemplateMetadataCompleteness TemplateConversionSimulations.TemplateConversionSyntactic TemplateFixpointCompleteness TemplateBidirectional TemplateSyntaxEquality.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition typed_test_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition typed_test_decl := vass typed_test_name (Sort.super Sort.type0) (tSort Sort.type0).
Definition typed_test_context := [typed_test_decl;typed_test_decl].

Section Typings.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma typed_test_domain Γ (wfΓ : wf_local Σ Γ) :
  lift_typing typing Σ Γ (j_vass_s typed_test_name (tSort Sort.type0) (Sort.super Sort.type0)).
Proof.
  split; [exact tt|]. exists (Sort.super Sort.type0). split.
  - exact (type_Sort Σ Γ Sort.type0 wfΓ (wf_sort_type0 Σ)).
  - now split.
Qed.

Lemma typed_test_extend Γ : wf_local Σ Γ -> wf_local Σ (typed_test_decl :: Γ).
Proof. intro wfΓ. exact (localenv_cons_abs wfΓ (typed_test_domain Γ wfΓ)). Qed.

Lemma typed_test_context_wf : wf_local Σ typed_test_context.
Proof. apply typed_test_extend. apply typed_test_extend. constructor. Qed.

Definition typed_test_left : typing Σ typed_test_context (tRel 0) (tSort Sort.type0) :=
  type_Rel Σ typed_test_context 0 typed_test_decl typed_test_context_wf eq_refl.
Definition typed_test_right : typing Σ typed_test_context (tRel 1) (tSort Sort.type0) :=
  type_Rel Σ typed_test_context 1 typed_test_decl typed_test_context_wf eq_refl.
Definition typed_test_sorted : typing Σ typed_test_context (tSort Sort.type0) (tSort (Sort.super Sort.type0)) :=
  type_Sort Σ typed_test_context Sort.type0 typed_test_context_wf (wf_sort_type0 Σ).

Definition typed_test_beta :=
  tApp typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0) (tSort Sort.type0) (tSort Sort.type0)
    (tLambda typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0) (tSort Sort.type0) (tSort Sort.type0) (tRel 0))
    (tRel 0).

Definition typed_test_beta_codomain :
  typing Σ (typed_test_decl :: typed_test_context) (tSort Sort.type0) (tSort (Sort.super Sort.type0)) :=
  type_Sort Σ _ Sort.type0 (typed_test_extend _ typed_test_context_wf) (wf_sort_type0 Σ).
Definition typed_test_beta_body :
  typing Σ (typed_test_decl :: typed_test_context) (tRel 0) (tSort Sort.type0) :=
  type_Rel Σ _ 0 typed_test_decl (typed_test_extend _ typed_test_context_wf) eq_refl.

Definition typed_test_beta_conversion :
  cumulSpec0 typing Σ typed_test_context Conv typed_test_beta (tRel 0) (tSort Sort.type0) :=
  cumul_beta typing Σ typed_test_context Conv typed_test_name (tSort Sort.type0) (tRel 0) (tRel 0)
    (tSort Sort.type0) (Sort.super Sort.type0) (Sort.super Sort.type0)
    (typed_test_domain _ typed_test_context_wf) typed_test_beta_codomain typed_test_beta_body typed_test_left.

Context (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

Definition typed_test_beta_typed : typing Σ typed_test_context typed_test_beta (tSort Sort.type0) :=
  (cumul_typing wfΣ _ _ _ _ _ typed_test_beta_conversion).1.

Example established_type_variables_agree_with_certified :
  isconv_template_direct [] (template_constraint_universes Σ) 2
    (trans_local typed_test_context) (trans (tSort Sort.type0)) (Sort.super Sort.type0)
    (trans (tRel 0)) (trans (tRel 1)) =
  Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    (sq typed_test_left) (sq typed_test_right) (sq typed_test_sorted))).
Proof.
  apply (template_assumptions_agree (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    [] (template_constraint_universes Σ) 0 (di := typed_test_decl) (dj := typed_test_decl)); reflexivity.
Qed.

Example established_type_variables_are_rejected :
  isconv_template_direct [] (template_constraint_universes Σ) 2
    (trans_local typed_test_context) (trans (tSort Sort.type0)) (Sort.super Sort.type0)
    (trans (tRel 0)) (trans (tRel 1)) = Some false.
Proof. reflexivity. Qed.

Example established_beta_agrees_with_certified :
  isconv_template_direct [] (template_constraint_universes Σ) 1
    (trans_local typed_test_context) (trans (tSort Sort.type0)) (Sort.super Sort.type0)
    (trans typed_test_beta) (trans (tRel 0)) =
  Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    (sq typed_test_beta_typed) (sq typed_test_left) (sq typed_test_sorted))).
Proof.
  exact (template_beta_agrees (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    [] (template_constraint_universes Σ) 0
    (sq typed_test_beta_typed) (sq typed_test_left) (sq typed_test_sorted)).
Qed.

Example established_beta_is_accepted :
  isconv_template_direct [] (template_constraint_universes Σ) 1
    (trans_local typed_test_context) (trans (tSort Sort.type0)) (Sort.super Sort.type0)
    (trans typed_test_beta) (trans (tRel 0)) = Some true.
Proof. reflexivity. Qed.

(** A genuine cache change: the source lambda records a let-expression as
    its codomain; the bare reader infers the let's reduct from the body. *)
Definition typed_test_cached_codomain :=
  tLetIn typed_test_name (Sort.super (Sort.super Sort.type0))
    (tSort Sort.type0) (tSort (Sort.super Sort.type0)) (tRel 0) (tSort (Sort.super Sort.type0)).

Lemma typed_test_cached_codomain_conversion Γ (wfΓ : wf_local Σ Γ) :
  cumulSpec0 typing Σ Γ Conv typed_test_cached_codomain (tSort Sort.type0)
    (tSort (Sort.super Sort.type0)).
Proof.
  assert (definition : lift_typing typing Σ Γ
    (Judge (Some (tSort Sort.type0)) (tSort (Sort.super Sort.type0))
      (Some (Sort.super (Sort.super Sort.type0))) (Some Relevant))).
  { split.
    - exact (type_Sort Σ Γ Sort.type0 wfΓ (wf_sort_type0 Σ)).
    - exists (Sort.super (Sort.super Sort.type0)). split.
      + exact (type_Sort Σ Γ _ wfΓ (wf_sort_super (wf_sort_type0 Σ))).
      + now split. }
  pose proof (extended := localenv_cons_def (na := typed_test_name) wfΓ definition).
  apply cumul_zeta with (sB := Sort.super (Sort.super Sort.type0)); [exact definition| |].
  - exact (type_Rel Σ _ 0 _ extended eq_refl).
  - exact (type_Sort Σ _ _ extended (wf_sort_super (wf_sort_type0 Σ))).
Qed.

Definition typed_test_cached_lambda :=
  tLambda typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
    (tSort Sort.type0) typed_test_cached_codomain (tRel 0).

Lemma typed_test_cached_body :
  typing Σ (typed_test_decl :: typed_test_context) (tRel 0) typed_test_cached_codomain.
Proof.
  pose proof (conversion := typed_test_cached_codomain_conversion _
    (typed_test_extend _ typed_test_context_wf)).
  eapply type_Cumul.
  - exact typed_test_beta_body.
  - exact (cumul_typing wfΣ _ Conv _ _ _ conversion).1.
  - now apply cumul_Sym.
Qed.

Example established_lambda_reader_changes_the_cache :
  (template_infer [] (template_constraint_universes Σ) 2 (trans_local typed_test_context)
    (trans typed_test_cached_lambda) =
    Some (trans (tProd typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
      (tSort Sort.type0) (tSort Sort.type0)))) *
  typing Σ typed_test_context typed_test_cached_lambda
    (tProd typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
      (tSort Sort.type0) (tSort Sort.type0)).
Proof.
  exact (template_lambda_reader_sound_step wfΣ hInj hNorm [] (template_constraint_universes Σ) 1
    (na := typed_test_name)
    typed_test_sorted eq_refl
    (cumul_typing wfΣ _ Conv _ _ _
      (typed_test_cached_codomain_conversion _ (typed_test_extend _ typed_test_context_wf))).1
    typed_test_cached_body typed_test_beta_codomain typed_test_beta_body eq_refl).
Qed.

(** The application records the reduct as its codomain, while its lambda
    records the let-expression. Both typings below are constructed. *)
Definition typed_test_mixed_beta :=
  tApp typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
    (tSort Sort.type0) (tSort Sort.type0) typed_test_cached_lambda (tRel 0).

Definition typed_test_mixed_beta_typed :
  typing Σ typed_test_context typed_test_mixed_beta (tSort Sort.type0) :=
  type_App Σ typed_test_context typed_test_cached_lambda typed_test_name
    (tSort Sort.type0) (tSort Sort.type0) (Sort.super Sort.type0) (Sort.super Sort.type0) (tRel 0)
    (typed_test_domain _ typed_test_context_wf) typed_test_beta_codomain
    established_lambda_reader_changes_the_cache.2 typed_test_left.

Example established_beta_with_distinct_annotations_agrees :
  isconv_template_direct [] (template_constraint_universes Σ) 1
    (trans_local typed_test_context) (trans (tSort Sort.type0)) (Sort.super Sort.type0)
    (trans typed_test_mixed_beta) (trans (tRel 0)) =
  Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    (sq typed_test_mixed_beta_typed) (sq typed_test_left) (sq typed_test_sorted))).
Proof.
  exact (template_beta_agrees (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    [] (template_constraint_universes Σ) 0
    (sq typed_test_mixed_beta_typed) (sq typed_test_left) (sq typed_test_sorted)).
Qed.

Example established_cached_lambda_reader_eventually :
  eventually (template_reader_success Σ [] (template_constraint_universes Σ)
    typed_test_context typed_test_cached_lambda).
Proof.
  apply (template_lambda_reader_eventually wfΣ hInj hNorm [] (template_constraint_universes Σ)
    (na := typed_test_name) typed_test_sorted eq_refl
    (cumul_typing wfΣ _ Conv _ _ _
      (typed_test_cached_codomain_conversion _ (typed_test_extend _ typed_test_context_wf))).1
    typed_test_cached_body).
  exact (template_rel_reader_eventually wfΣ [] (template_constraint_universes Σ) typed_test_cached_body).
Qed.

Example established_application_reader_changes_the_cache :
  (template_infer [] (template_constraint_universes Σ) 3 (trans_local typed_test_context)
    (trans typed_test_mixed_beta) = Some (trans (tSort Sort.type0))) *
  typing Σ typed_test_context typed_test_mixed_beta (tSort Sort.type0).
Proof.
  exact (template_application_reader_sound_step wfΣ hInj [] (template_constraint_universes Σ) 2
    (C := tProd typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
      (tSort Sort.type0) (tSort Sort.type0))
    established_lambda_reader_changes_the_cache.2 typed_test_left
    established_lambda_reader_changes_the_cache.2 eq_refl eq_refl).
Qed.

Example established_cached_lambda_has_fixed_reader_type :
  template_reader_complete Σ [] (template_constraint_universes Σ)
    typed_test_context typed_test_cached_lambda.
Proof.
  apply (template_lambda_reader_complete wfΣ hInj hNorm [] (template_constraint_universes Σ)
    (na := typed_test_name) typed_test_sorted eq_refl
    (cumul_typing wfΣ _ Conv _ _ _
      (typed_test_cached_codomain_conversion _ (typed_test_extend _ typed_test_context_wf))).1
    typed_test_cached_body).
  exact (template_rel_reader_complete wfΣ [] (template_constraint_universes Σ) typed_test_cached_body).
Qed.

(** Two successive head contractions exercise the general surface trace
    theorem on a source whose typing is constructed from the kernel rules. *)
Definition typed_test_two_beta :=
  tApp typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
    (tSort Sort.type0) (tSort Sort.type0)
    (tLambda typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
      (tSort Sort.type0) (tSort Sort.type0) (tRel 0)) typed_test_beta.

Definition typed_test_two_beta_typed :
  typing Σ typed_test_context typed_test_two_beta (tSort Sort.type0) :=
  type_App Σ typed_test_context _ typed_test_name (tSort Sort.type0) (tSort Sort.type0)
    (Sort.super Sort.type0) (Sort.super Sort.type0) typed_test_beta
    (typed_test_domain _ typed_test_context_wf) typed_test_beta_codomain
    (annotated_app_head typed_test_beta_typed) typed_test_beta_typed.

Definition typed_test_two_beta_steps :
  template_surface_steps (trans typed_test_two_beta) (trans (tRel 0)) :=
  template_surface_cons (trans typed_test_two_beta) (trans typed_test_beta) (trans (tRel 0)) eq_refl
    (template_surface_cons (trans typed_test_beta) (trans (tRel 0)) (trans (tRel 0))
      eq_refl (template_surface_refl (trans (tRel 0)))).

Example established_two_beta_steps_preserve_typing_and_conversion :
  {u : term & (trans u = trans (tRel 0)) *
    cumulSpec0 typing Σ typed_test_context Conv typed_test_two_beta u (tSort Sort.type0)}.
Proof.
  exact (template_surface_steps_sound wfΣ hInj _ _ typed_test_two_beta_steps
    _ _ _ typed_test_two_beta_typed eq_refl).
Qed.

Example established_two_beta_steps_are_accepted :
  isconv_template_direct [] (template_constraint_universes Σ) 2
    (trans_local typed_test_context) (trans (tSort Sort.type0)) (Sort.super Sort.type0)
    (trans typed_test_two_beta) (trans (tRel 0)) = Some true.
Proof. reflexivity. Qed.

Definition typed_test_alias_decl :=
  vass typed_test_name (Sort.super Sort.type0) typed_test_cached_codomain.
Definition typed_test_alias_context := typed_test_alias_decl :: typed_test_context.

Lemma typed_test_alias_context_wf : wf_local Σ typed_test_alias_context.
Proof.
  constructor; [exact typed_test_context_wf|].
  split; [exact tt|]. exists (Sort.super Sort.type0). split.
  - exact (cumul_typing wfΣ _ Conv _ _ _
      (typed_test_cached_codomain_conversion _ typed_test_context_wf)).1.
  - now split.
Qed.

Definition typed_test_alias_variable :
  typing Σ typed_test_alias_context (tRel 0) typed_test_cached_codomain :=
  type_Rel Σ typed_test_alias_context 0 typed_test_alias_decl typed_test_alias_context_wf eq_refl.

Definition typed_test_alias_head_steps :
  template_head_contractions Σ typed_test_alias_context typed_test_cached_codomain (tSort Sort.type0).
Proof. econstructor; [apply template_head_zeta|constructor]. Defined.

(** The reader actually returns a let-expression as the variable's type.
    Its sort is obtained by reducing that type, with a bound for every
    larger budget and no assumed sort-reader completeness. *)
Example established_alias_sort_reader_complete declarations
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations) :
  template_sort_complete Σ declarations (template_constraint_universes Σ)
    typed_test_alias_context (tRel 0).
Proof.
  apply (template_sort_reader_from_head_contractions wfΣ hInj translated
    (template_constraint_universes Σ) typed_test_alias_variable typed_test_alias_head_steps).
  exists 1. intros [|fuel] enough; [lia|]. reflexivity.
Qed.

Definition typed_test_two_beta_head_steps :
  template_head_contractions Σ typed_test_context typed_test_two_beta (tRel 0).
Proof.
  econstructor; [apply template_head_beta|].
  econstructor; [apply template_head_beta|constructor].
Defined.

Example established_two_beta_head_steps_preserve_type :
  cumulSpec0 typing Σ typed_test_context Conv typed_test_two_beta (tRel 0) (tSort Sort.type0).
Proof.
  exact (template_head_contractions_sound wfΣ hInj typed_test_two_beta_head_steps
    _ typed_test_two_beta_typed).
Qed.

Definition typed_test_product_domain (index : nat) :=
  vass typed_test_name Sort.type0 (tRel index).
Definition typed_test_product (index : nat) :=
  tProd typed_test_name Sort.type0 (Sort.super Sort.type0) (tRel index) (tSort Sort.type0).
Definition typed_test_product_sort := Sort.sort_of_product Sort.type0 (Sort.super Sort.type0).

Lemma typed_test_product_typed index (domain : typing Σ typed_test_context (tRel index) (tSort Sort.type0)) :
  typing Σ typed_test_context (typed_test_product index) (tSort typed_test_product_sort).
Proof.
  assert (declaration : lift_typing typing Σ typed_test_context
    (j_vass_s typed_test_name (tRel index) Sort.type0)).
  { split; [exact tt|]. exists Sort.type0. exact (domain, conj eq_refl eq_refl). }
  exact (type_Prod Σ typed_test_context typed_test_name (tRel index) (tSort Sort.type0)
    Sort.type0 (Sort.super Sort.type0) declaration
    (type_Sort Σ _ Sort.type0 (localenv_cons_abs typed_test_context_wf declaration) (wf_sort_type0 Σ))).
Qed.

Lemma established_variables_not_convertible :
  ∥ cumulSpec0 typing Σ typed_test_context Conv (tRel 0) (tRel 1) (tSort Sort.type0) ∥ -> False.
Proof.
  intro converted.
  pose proof ((isconv_term_view_iff (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    (sq typed_test_left) (sq typed_test_right) (sq typed_test_sorted)).2 converted) as accepted.
  change (false = true) in accepted. discriminate.
Qed.

(** This uses the actual recursive evaluator and the proved product step.
    The domain rejection makes codomain typing transport unnecessary. *)
Example established_product_step_rejects_distinct_domains :
  template_verdict Σ typed_test_context (tSort typed_test_product_sort)
    (typed_test_product 0) (typed_test_product 1) false.
Proof.
  pose proof (left := typed_test_product_typed 0 typed_test_left).
  pose proof (right := typed_test_product_typed 1 typed_test_right).
  refine (template_compare_step_products_correct wfΣ hInj hNorm []
    (template_constraint_universes Σ)
    (template_whnf [] (template_constraint_universes Σ) 2)
    (template_compare_with 2 (template_compare_worker [] (template_constraint_universes Σ) 2))
    (template_compare_neutral [] (template_constraint_universes Σ) 2)
    (assigned := typed_test_product_sort) left right _ _ _ _ _
    (Sort.super typed_test_product_sort) _).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intros answer computed.
    change (Some false = Some answer) in computed.
    injection computed as <-. split; [discriminate|].
    intro converted. exfalso. exact (established_variables_not_convertible converted).
  - intros annots impossible. exact (False_rect _ (established_variables_not_convertible impossible)).
  - reflexivity.
Qed.

Example established_product_worker_rejects_distinct_domains :
  template_compare_worker [] (template_constraint_universes Σ) 3 (trans_local typed_test_context)
    (trans (tSort typed_test_product_sort)) (Sort.super typed_test_product_sort)
    (trans (typed_test_product 0)) (trans (typed_test_product 1)) = Some false.
Proof. reflexivity. Qed.

Definition typed_test_arrow :=
  tProd typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
    (tSort Sort.type0) (tSort Sort.type0).
Definition typed_test_arrow_sort := Sort.sort_of_product (Sort.super Sort.type0) (Sort.super Sort.type0).
Definition typed_test_function_decl := vass typed_test_name typed_test_arrow_sort typed_test_arrow.
Definition typed_test_function_context := [typed_test_function_decl; typed_test_function_decl].

Lemma typed_test_arrow_sorted Γ (wfΓ : wf_local Σ Γ) :
  typing Σ Γ typed_test_arrow (tSort typed_test_arrow_sort).
Proof.
  exact (type_Prod Σ Γ typed_test_name (tSort Sort.type0) (tSort Sort.type0)
    (Sort.super Sort.type0) (Sort.super Sort.type0) (typed_test_domain Γ wfΓ)
    (type_Sort Σ _ Sort.type0 (typed_test_extend Γ wfΓ) (wf_sort_type0 Σ))).
Qed.

Lemma typed_test_function_extend Γ : wf_local Σ Γ -> wf_local Σ (typed_test_function_decl :: Γ).
Proof.
  intro wfΓ. constructor; [exact wfΓ|].
  split; [exact tt|]. exists typed_test_arrow_sort.
  split; [exact (typed_test_arrow_sorted Γ wfΓ)|]. now split.
Qed.

Lemma typed_test_function_context_wf : wf_local Σ typed_test_function_context.
Proof. apply typed_test_function_extend. apply typed_test_function_extend. constructor. Qed.

Definition typed_test_function_left : typing Σ typed_test_function_context (tRel 0) typed_test_arrow :=
  type_Rel Σ _ 0 typed_test_function_decl typed_test_function_context_wf eq_refl.
Definition typed_test_function_right : typing Σ typed_test_function_context (tRel 1) typed_test_arrow :=
  type_Rel Σ _ 1 typed_test_function_decl typed_test_function_context_wf eq_refl.
Definition typed_test_function_sorted := typed_test_arrow_sorted _ typed_test_function_context_wf.
Definition typed_test_eta_body index :=
  tApp typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
    (tSort Sort.type0) (tSort Sort.type0) (tRel (S index)) (tRel 0).

Definition typed_test_eta_body_left :
  typing Σ (typed_test_decl :: typed_test_function_context) (typed_test_eta_body 0) (tSort Sort.type0) :=
  ComputationalComparison.comp_eta_expansion_typing wfΣ typed_test_function_sorted typed_test_function_left.
Definition typed_test_eta_body_right :
  typing Σ (typed_test_decl :: typed_test_function_context) (typed_test_eta_body 1) (tSort Sort.type0) :=
  ComputationalComparison.comp_eta_expansion_typing wfΣ typed_test_function_sorted typed_test_function_right.
Definition typed_test_eta_codomain :
  typing Σ (typed_test_decl :: typed_test_function_context) (tSort Sort.type0) (tSort (Sort.super Sort.type0)) :=
  type_Sort Σ _ Sort.type0 (typed_test_extend _ typed_test_function_context_wf) (wf_sort_type0 Σ).

Lemma established_eta_bodies_not_convertible :
  ∥ cumulSpec0 typing Σ (typed_test_decl :: typed_test_function_context) Conv
      (typed_test_eta_body 0) (typed_test_eta_body 1) (tSort Sort.type0) ∥ -> False.
Proof.
  intro converted.
  pose proof ((isconv_term_view_iff (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    (sq typed_test_eta_body_left) (sq typed_test_eta_body_right) (sq typed_test_eta_codomain)).2 converted) as accepted.
  change (false = true) in accepted. discriminate.
Qed.

Example established_eta_step_rejects_distinct_functions :
  template_verdict Σ typed_test_function_context typed_test_arrow (tRel 0) (tRel 1) false.
Proof.
  refine (template_compare_step_eta_correct wfΣ [] (template_constraint_universes Σ)
    (template_whnf [] (template_constraint_universes Σ) 3)
    (template_compare_with 3 (template_compare_worker [] (template_constraint_universes Σ) 3))
    (template_compare_neutral [] (template_constraint_universes Σ) 3)
    typed_test_function_left (sq typed_test_function_sorted)
    (sq typed_test_function_left) (sq typed_test_function_right) _ typed_test_arrow_sort _ _).
  - reflexivity.
  - intros answer computed.
    change (Some false = Some answer) in computed.
    injection computed as <-. split; [discriminate|].
    intro converted. exfalso. exact (established_eta_bodies_not_convertible converted).
  - reflexivity.
Qed.

Example established_eta_checker_rejects_distinct_functions :
  isconv_template_direct [] (template_constraint_universes Σ) 4 (trans_local typed_test_function_context)
    (trans typed_test_arrow) typed_test_arrow_sort (trans (tRel 0)) (trans (tRel 1)) = Some false.
Proof. reflexivity. Qed.

Example established_eta_checker_agrees_with_certified :
  isconv_template_direct [] (template_constraint_universes Σ) 4 (trans_local typed_test_function_context)
    (trans typed_test_arrow) typed_test_arrow_sort (trans (tRel 0)) (trans (tRel 1)) =
  Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    (sq typed_test_function_left) (sq typed_test_function_right) (sq typed_test_function_sorted))).
Proof.
  pose proof ((proj1 (template_verdict_certified (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    (sq typed_test_function_left) (sq typed_test_function_right) (sq typed_test_function_sorted)))
    established_eta_step_rejects_distinct_functions) as correct.
  rw -correct. reflexivity.
Qed.

Example established_product_checker_agrees_with_certified :
  let left := typed_test_product_typed 0 typed_test_left in
  let right := typed_test_product_typed 1 typed_test_right in
  let sorted := type_Sort Σ typed_test_context typed_test_product_sort typed_test_context_wf
    (typing_wf_sort wfΣ left) in
  isconv_template_direct [] (template_constraint_universes Σ) 3 (trans_local typed_test_context)
    (trans (tSort typed_test_product_sort)) (Sort.super typed_test_product_sort)
    (trans (typed_test_product 0)) (trans (typed_test_product 1)) =
  Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    (sq left) (sq right) (sq sorted))).
Proof.
  intros left right sorted.
  pose proof ((proj1 (template_verdict_certified (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    (sq left) (sq right) (sq sorted))) established_product_step_rejects_distinct_domains) as correct.
  rw -correct. reflexivity.
Qed.

(** A product whose domain reduces by beta exercises structural shortcut
    recursion: the roots neither have equal erasures nor reduce themselves. *)
Definition typed_test_shortcut_sort := Sort.sort_of_product Sort.type0 (Sort.super Sort.type0).
Definition typed_test_shortcut_product domain :=
  tProd typed_test_name Sort.type0 (Sort.super Sort.type0) domain (tSort Sort.type0).

Lemma typed_test_shortcut_product_typed domain
  (typed_domain : typing Σ typed_test_context domain (tSort Sort.type0)) :
  typing Σ typed_test_context (typed_test_shortcut_product domain) (tSort typed_test_shortcut_sort).
Proof.
  assert (declaration : lift_typing typing Σ typed_test_context
    (j_vass_s typed_test_name domain Sort.type0)).
  { split; [exact tt|]. exists Sort.type0. split; [exact typed_domain|now split]. }
  apply type_Prod; [exact declaration|].
  apply type_Sort; [exact (localenv_cons_abs typed_test_context_wf declaration)|exact (wf_sort_type0 Σ)].
Qed.

Example established_structural_shortcut_computes :
  eqb_template_term (trans (typed_test_shortcut_product typed_test_beta))
    (trans (typed_test_shortcut_product (tRel 0))) = false /\
  TemplateSyntacticComparison.template_syntax_equal 2
    (trans (typed_test_shortcut_product typed_test_beta))
    (trans (typed_test_shortcut_product (tRel 0))) = true.
Proof. split; reflexivity. Qed.

Context (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (compatible : @PCUICGuardCondition.GuardCheckerCorrect cf).

Example established_structural_shortcut_sound :
  ∥ cumulSpec0 typing Σ typed_test_context Conv
    (typed_test_shortcut_product typed_test_beta) (typed_test_shortcut_product (tRel 0))
    (tSort typed_test_shortcut_sort) ∥.
Proof.
  exact (template_syntactic_sound wfΣ hInj hNorm hComparison guards compatible
    2 typed_test_context (typed_test_shortcut_product typed_test_beta)
    (typed_test_shortcut_product (tRel 0)) eq_refl _ _
    (typed_test_shortcut_product_typed _ typed_test_beta_typed)
    (typed_test_shortcut_product_typed _ typed_test_left)).
Qed.

Example established_structural_shortcut_agrees_with_certified budget (enough : 2 <= budget) :
  let left := typed_test_shortcut_product_typed _ typed_test_beta_typed in
  let right := typed_test_shortcut_product_typed _ typed_test_left in
  let sorted := type_Sort Σ typed_test_context typed_test_shortcut_sort typed_test_context_wf
    (typing_wf_sort wfΣ left) in
  isconv_template_direct [] (template_constraint_universes Σ) budget (trans_local typed_test_context)
    (trans (tSort typed_test_shortcut_sort)) (Sort.super typed_test_shortcut_sort)
    (trans (typed_test_shortcut_product typed_test_beta))
    (trans (typed_test_shortcut_product (tRel 0))) =
  Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    (sq left) (sq right) (sq sorted))).
Proof.
  intros left right sorted.
  destruct (template_syntactic_certified_agreement wfΣ hInj hNorm hComparison guards compatible
    [] (template_constraint_universes Σ) budget (sq left) (sq right) (sq sorted)
    (template_syntax_equal_monotone 2 budget
      (trans (typed_test_shortcut_product typed_test_beta))
      (trans (typed_test_shortcut_product (tRel 0))) enough eq_refl))
    as [direct certified].
  now rw direct certified.
Qed.

End Typings.
End TemplateConversionTypedTests.

(** * [TemplateConversionIndexedProofTests] *)
From MetaRocq.Template Require Loader.
From MetaRocq.SafeChecker Require TemplateQuoteCheck TemplateIndCheck TemplateAnnotationSearch TemplateEnvWalk PCUICUncheckedGuard.
Module TemplateConversionIndexedProofTests.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Indexed proof arguments must have convertible types before irrelevance
    applies. The environment and both comparison inputs are checked below. *)
Import utils.
Import config.
Import PCUICAst PCUICTyping.
Import Loader.
Import PCUICToTemplate.
Import TemplateQuoteCheck TemplateIndCheck TemplateAnnotationSearch TemplateEnvWalk PCUICSafeConversionComplete PCUICUncheckedGuard TemplateConversion.
Set Default Goal Selector "!".
#[local] Existing Instance sprop_checker_flags.

Set Definitional UIP.
Inductive ComparisonStrictEq (A : Set) (x : A) : A -> SProp :=
| comparison_refl : ComparisonStrictEq A x x.

Definition comparison_transport (A : Set) (P : A -> Set) (x y : A)
  (e : ComparisonStrictEq A x y) (value : P x) : P y :=
  match e in ComparisonStrictEq _ _ z return P z with
  | comparison_refl => value
  end.

Definition comparison_family (A B : Set) (index : nat) : Set :=
  match index with O => A | S _ => B end.

Definition comparison_left (A B : Set) (value : A)
  (p q : ComparisonStrictEq nat 0 1) (r : ComparisonStrictEq nat 0 2) : B :=
  comparison_transport nat (comparison_family A B) 0 1 p value.
Definition comparison_same (A B : Set) (value : A)
  (p q : ComparisonStrictEq nat 0 1) (r : ComparisonStrictEq nat 0 2) : B :=
  comparison_transport nat (comparison_family A B) 0 1 q value.
Definition comparison_different (A B : Set) (value : A)
  (p q : ComparisonStrictEq nat 0 1) (r : ComparisonStrictEq nat 0 2) : B :=
  comparison_transport nat (comparison_family A B) 0 2 r value.

(** This root includes the three declarations in one checked environment. *)
Definition comparison_inputs (A B : Set) (value : A)
  (p q : ComparisonStrictEq nat 0 1) (r : ComparisonStrictEq nat 0 2)
  (choose : B -> B -> B -> B) : B :=
  choose (comparison_left A B value p q r) (comparison_same A B value p q r)
    (comparison_different A B value p q r).

MetaRocq Quote Definition comparison_left_raw := comparison_left.
MetaRocq Quote Definition comparison_same_raw := comparison_same.
MetaRocq Quote Definition comparison_different_raw := comparison_different.
MetaRocq Quote Recursively Definition comparison_program := comparison_inputs.

Definition comparison_checked_environment :=
  check_template_environment_bounded quoted_resources comparison_program.1.

Example comparison_environment_is_well_formed : accepted comparison_checked_environment = true.
Proof. vm_compute. reflexivity. Qed.

Record established_comparison := {
  established_environment : global_env_ext;
  established_wellformed : ∥ wf established_environment ∥;
  established_left : term;
  established_right : term;
  established_type : term;
  established_sort : sort;
  established_left_typed : ∥ typing established_environment [] established_left established_type ∥;
  established_right_typed : ∥ typing established_environment [] established_right established_type ∥;
  established_type_sorted : ∥ typing established_environment [] established_type (tSort established_sort) ∥
}.

(** Annotation recovery supplies witnesses only for these tests. The direct
    checker receives the raw constants and does not call recovery. *)
Definition establish_comparison (left_raw right_raw : Ast.term) : option established_comparison.
Proof.
  destruct comparison_checked_environment as [[env [[[wf_env same_universes] same_retro] readback]]|];
    [|exact None].
  pose (Σ := empty_ext env).
  pose (inj := assumed_injectivity Σ wf_env).
  pose (norm := assumed_normalization Σ wf_env).
  pose (comp := assumed_comparison_injectivity Σ wf_env).
  pose (normalize := principal_head_exposure (Σ := Σ) wf_env inj norm comp).
  pose (guards := unchecked_guard_checker assumed_guarded Σ).
  destruct (infer_template (Σ := Σ) wf_env inj norm comp normalize guards 256 [] (sq localenv_nil) left_raw)
    as [[left [A left_info]]|]; [|exact None].
  destruct (read_type_sort (Σ := Σ) wf_env normalize [] A
    (is_type_of_typing (Σ := Σ) wf_env (map_squash fst left_info))) as [[s sorted]|]; [|exact None].
  destruct (check_template (Σ := Σ) wf_env inj norm comp normalize guards 256
    (Γ := []) (sq localenv_nil) right_raw sorted) as [[right right_info]|]; [|exact None].
  exact (Some {| established_environment := Σ; established_wellformed := wf_env;
    established_left := left; established_right := right; established_type := A; established_sort := s;
    established_left_typed := map_squash fst left_info;
    established_right_typed := map_squash fst right_info; established_type_sorted := sorted |}).
Defined.

Definition comparison_certified_answer left right : option bool :=
  option_map (fun input =>
    let Σ := input.(established_environment) in
    let w := input.(established_wellformed) in
    conversion_answer (isconv_term_view w (assumed_injectivity Σ w) (assumed_normalization Σ w)
      (assumed_comparison_injectivity Σ w) input.(established_left_typed)
      input.(established_right_typed) input.(established_type_sorted)))
    (establish_comparison left right).

Definition comparison_direct_answer left right :=
  infer_template_conversion comparison_program.1.(Ast.Env.declarations)
    template_exact_universes 256 [] left right.

Example comparison_different_inputs_are_established_and_reerase :
  option_map (fun input => (trans input.(established_left), trans input.(established_right)))
    (establish_comparison comparison_left_raw comparison_different_raw) =
    Some (comparison_left_raw, comparison_different_raw).
Proof. vm_compute. reflexivity. Qed.

Example comparison_same_inputs_are_established_and_reerase :
  option_map (fun input => (trans input.(established_left), trans input.(established_right)))
    (establish_comparison comparison_left_raw comparison_same_raw) =
    Some (comparison_left_raw, comparison_same_raw).
Proof. vm_compute. reflexivity. Qed.

Example comparison_different_indices_are_rejected :
  comparison_direct_answer comparison_left_raw comparison_different_raw = Some false /\
  comparison_certified_answer comparison_left_raw comparison_different_raw = Some false.
Proof. split; vm_compute; reflexivity. Qed.

Example comparison_same_index_proofs_are_irrelevant :
  comparison_direct_answer comparison_left_raw comparison_same_raw = Some true /\
  comparison_certified_answer comparison_left_raw comparison_same_raw = Some true.
Proof. split; vm_compute; reflexivity. Qed.
End TemplateConversionIndexedProofTests.

(** * [TemplateConversionSoundnessTests] *)
From MetaRocq.SafeChecker Require TemplateConversionVerdicts.
Module TemplateConversionSoundnessTests.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** General verdict agreement on constructed typed inputs. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionTypedTests TemplateConversionVerdicts.TemplateConversionPositiveSoundness TemplateConversionVerdicts.TemplateConversionCompleteness TemplateFixpointCompleteness TemplateBidirectional PCUICSafeConversionComplete.
Import ssreflect ssrbool.
Set Default Goal Selector "!".

Definition typed_test_function_eta :=
 tLambda typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
   (tSort Sort.type0) (tSort Sort.type0) (typed_test_eta_body 0).

Section Eta.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
 (compatible : @PCUICGuardCondition.GuardCheckerCorrect cf)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Lemma typed_test_function_eta_typed : typing Σ typed_test_function_context typed_test_function_eta typed_test_arrow.
Proof.
 apply type_Lambda.
 - exact (typed_test_domain _ typed_test_function_context_wf).
 - exact typed_test_eta_codomain.
 - exact (typed_test_eta_body_left wfΣ).
Qed.

Example established_eta_general_acceptance_computes :
 isconv_template_direct declarations (template_constraint_universes Σ) 8 (trans_local typed_test_function_context)
   (trans typed_test_arrow) typed_test_arrow_sort (trans (tRel 0)) (trans typed_test_function_eta) = Some true.
Proof. reflexivity. Qed.

Example established_eta_general_acceptance_sound :
 ∥ cumulSpec0 typing Σ typed_test_function_context Conv (tRel 0) typed_test_function_eta typed_test_arrow ∥.
Proof.
 exact (template_direct_acceptance_sound wfΣ hInj hNorm hComparison guards compatible translated 8
   typed_test_function_sorted typed_test_function_left typed_test_function_eta_typed
   established_eta_general_acceptance_computes).
Qed.

Example established_eta_general_acceptance_certified :
 conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   (sq typed_test_function_left) (sq typed_test_function_eta_typed) (sq typed_test_function_sorted)) = true.
Proof.
 exact (template_direct_acceptance_certified wfΣ hInj hNorm hComparison guards compatible translated 8
   (sq typed_test_function_left) (sq typed_test_function_eta_typed) (sq typed_test_function_sorted)
   established_eta_general_acceptance_computes).
Qed.

Example established_eta_general_verdict_certified :
 true = conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   (sq typed_test_function_left) (sq typed_test_function_eta_typed) (sq typed_test_function_sorted)).
Proof.
 exact (template_direct_certified_agreement wfΣ hInj hNorm hComparison guards compatible translated 8
   (sq typed_test_function_left) (sq typed_test_function_eta_typed) (sq typed_test_function_sorted)
   established_eta_general_acceptance_computes).
Qed.

Example established_variables_general_rejection_computes :
 isconv_template_direct declarations (template_constraint_universes Σ) 2
   (trans_local typed_test_context) (trans (tSort Sort.type0)) (Sort.super Sort.type0)
   (trans (tRel 0)) (trans (tRel 1)) = Some false.
Proof. reflexivity. Qed.

Example established_variables_general_rejection_refutes :
 ∥ cumulSpec0 typing Σ typed_test_context Conv (tRel 0) (tRel 1) (tSort Sort.type0) ∥ -> False.
Proof.
 intro converted.
 pose proof (verdict := template_direct_verdict wfΣ hInj hNorm hComparison guards compatible translated 2
   typed_test_sorted typed_test_left typed_test_right established_variables_general_rejection_computes).
 discriminate ((proj2 verdict) converted).
Qed.

Example established_variables_general_verdict_certified :
 false = conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   (sq typed_test_left) (sq typed_test_right) (sq typed_test_sorted)).
Proof.
 exact (template_direct_certified_agreement wfΣ hInj hNorm hComparison guards compatible translated 2
   (sq typed_test_left) (sq typed_test_right) (sq typed_test_sorted)
   established_variables_general_rejection_computes).
Qed.

Example established_variables_inferred_comparison_computes :
 template_compare_typed 2 (template_infer declarations (template_constraint_universes Σ) 2)
   (template_sort declarations (template_constraint_universes Σ) 2)
   (template_compare_with 2 (template_compare_worker declarations (template_constraint_universes Σ) 2))
   (trans_local typed_test_context) (trans (tRel 0)) (trans (tRel 1)) = Some false.
Proof. reflexivity. Qed.

Example established_variables_inferred_comparison_certified :
 false = conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   (sq typed_test_left) (sq typed_test_right) (sq typed_test_sorted)).
Proof.
 exact (template_typed_certified_agreement wfΣ hInj hNorm hComparison guards compatible translated 2
   (sq typed_test_left) (sq typed_test_right) (sq typed_test_sorted)
   established_variables_inferred_comparison_computes).
Qed.

Example established_eta_inferred_comparison_computes :
 template_compare_typed 8 (template_infer declarations (template_constraint_universes Σ) 8)
   (template_sort declarations (template_constraint_universes Σ) 8)
   (template_compare_with 8 (template_compare_worker declarations (template_constraint_universes Σ) 8))
   (trans_local typed_test_function_context) (trans (tRel 0)) (trans typed_test_function_eta) = Some true.
Proof. reflexivity. Qed.

Example established_eta_inferred_comparison_certified :
 true = conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   (sq typed_test_function_left) (sq typed_test_function_eta_typed) (sq typed_test_function_sorted)).
Proof.
 exact (template_typed_certified_agreement wfΣ hInj hNorm hComparison guards compatible translated 8
   (sq typed_test_function_left) (sq typed_test_function_eta_typed) (sq typed_test_function_sorted)
   established_eta_inferred_comparison_computes).
Qed.

Example established_variables_public_inference_computes :
 infer_template_conversion declarations (template_constraint_universes Σ) 2
   (trans_local typed_test_context) (trans (tRel 0)) (trans (tRel 1)) = Some false.
Proof. reflexivity. Qed.

Example established_variables_public_inference_certified :
 false = conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   (sq typed_test_left) (sq typed_test_right) (sq typed_test_sorted)).
Proof.
 exact (template_inferred_certified_agreement wfΣ hInj hNorm hComparison guards compatible translated 2
   (sq typed_test_left) (sq typed_test_right) (sq typed_test_sorted)
   established_variables_public_inference_computes).
Qed.
End Eta.
End TemplateConversionSoundnessTests.

Export TemplateConversionParityTests TemplateConversionCoherenceTests TemplateConversionTests TemplateConversionTypedTests TemplateConversionIndexedProofTests TemplateConversionSoundnessTests.
