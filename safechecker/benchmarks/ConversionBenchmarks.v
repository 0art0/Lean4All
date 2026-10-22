(* Distributed under the terms of the MIT license. *)
(** Optional, timed end-to-end conversion benchmarks. Not part of the default build. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView PCUICComponentRefutationTests
  PCUICNormalizationTests PCUICCertifiedNormalizationFuel PCUICSafeConversionComplete.
Set Default Goal Selector "!".
#[local] Existing Instance sprop_checker_flags.
Section GuardParameters.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.
Local Open Scope string_scope.

Definition benchmark_other_name : aname := {| binder_name := nNamed "argument"; binder_relevance := Relevant |}.
Fixpoint benchmark_function_type n := match n with
| 0 => component_B
| S n => tProd component_name Sort.type0 Sort.type0 component_B (benchmark_function_type n)
end.
Fixpoint benchmark_applications n na f := match n with
| 0 => f
| S n => benchmark_applications n na
    (tApp na Sort.type0 Sort.type0 component_B (benchmark_function_type n) f component_false)
end.
Fixpoint benchmark_products n leaf := match n with
| 0 => leaf
| S n => tProd component_name Sort.type0 Sort.type0 component_B (benchmark_products n leaf)
end.

Section Structural.
Context (w : ∥ wf component_env ∥) (i : ∥ Property1 component_env ∥)
  (n : ∥ TypingCertificates.DeepNormalizationIn component_env ∥)
  (c : ∥ DeclarativeComparisonInjectivity component_env ∥)
  (normalize : normalization_function (Σ := component_env)).

Example applications_8
    (hl : ∥ typing component_env [vass component_name Sort.type0 (benchmark_function_type 8)]
      (benchmark_applications 8 component_name (tRel 0)) component_B ∥)
    (hr : ∥ typing component_env [vass component_name Sort.type0 (benchmark_function_type 8)]
      (benchmark_applications 8 benchmark_other_name (tRel 0)) component_B ∥)
    (hs : ∥ typing component_env [vass component_name Sort.type0 (benchmark_function_type 8)]
      component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view w i n c hl hr hs) = true.
Proof. idtac "applications 8". Time Timeout 20 vm_compute. reflexivity. Qed.

Example applications_16
    (hl : ∥ typing component_env [vass component_name Sort.type0 (benchmark_function_type 16)]
      (benchmark_applications 16 component_name (tRel 0)) component_B ∥)
    (hr : ∥ typing component_env [vass component_name Sort.type0 (benchmark_function_type 16)]
      (benchmark_applications 16 benchmark_other_name (tRel 0)) component_B ∥)
    (hs : ∥ typing component_env [vass component_name Sort.type0 (benchmark_function_type 16)]
      component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view w i n c hl hr hs) = true.
Proof. idtac "applications 16". Time Timeout 20 vm_compute. reflexivity. Qed.

Example applications_32
    (hl : ∥ typing component_env [vass component_name Sort.type0 (benchmark_function_type 32)]
      (benchmark_applications 32 component_name (tRel 0)) component_B ∥)
    (hr : ∥ typing component_env [vass component_name Sort.type0 (benchmark_function_type 32)]
      (benchmark_applications 32 benchmark_other_name (tRel 0)) component_B ∥)
    (hs : ∥ typing component_env [vass component_name Sort.type0 (benchmark_function_type 32)]
      component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view w i n c hl hr hs) = true.
Proof. idtac "applications 32". Time Timeout 20 vm_compute. reflexivity. Qed.

Example product_refutation_16
    (hl : ∥ typing component_env [] (benchmark_products 16 component_B) (tSort Sort.type0) ∥)
    (hr : ∥ typing component_env [] (benchmark_products 16 component_function_type) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view w i n c hl hr hs) = false.
Proof. idtac "product refutation 16". Time Timeout 20 vm_compute. reflexivity. Qed.

Example product_refutation_32
    (hl : ∥ typing component_env [] (benchmark_products 32 component_B) (tSort Sort.type0) ∥)
    (hr : ∥ typing component_env [] (benchmark_products 32 component_function_type) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view w i n c hl hr hs) = false.
Proof. idtac "product refutation 32". Time Timeout 20 vm_compute. reflexivity. Qed.

Example product_refutation_64
    (hl : ∥ typing component_env [] (benchmark_products 64 component_B) (tSort Sort.type0) ∥)
    (hr : ∥ typing component_env [] (benchmark_products 64 component_function_type) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_env [] (tSort Sort.type0) (tSort Sort.type1) ∥) :
  conversion_answer (isconv_term_view w i n c hl hr hs) = false.
Proof. idtac "product refutation 64". Time Timeout 20 vm_compute. reflexivity. Qed.

End Structural.

Fixpoint benchmark_guarded_fix n := match n with
| 0 => component_singleton_case component_B component_true
| S n => component_fix_apply (component_fix_block component_true) (benchmark_guarded_fix n)
end.
Section GuardedFix.
Context (w : ∥ wf component_singleton_env ∥) (i : ∥ Property1 component_singleton_env ∥)
  (n : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (c : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥)
  (normalize : normalization_function (Σ := component_singleton_env)).

Example guarded_fix_8
    (hl : ∥ typing component_singleton_env component_singleton_context (benchmark_guarded_fix 8) component_B ∥)
    (hr : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view w i n c hl hr hs) = true.
Proof. idtac "guarded fix 8". Time Timeout 20 vm_compute. reflexivity. Qed.

Example guarded_fix_16
    (hl : ∥ typing component_singleton_env component_singleton_context (benchmark_guarded_fix 16) component_B ∥)
    (hr : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view w i n c hl hr hs) = true.
Proof. idtac "guarded fix 16". Time Timeout 20 vm_compute. reflexivity. Qed.

Example guarded_fix_32
    (hl : ∥ typing component_singleton_env component_singleton_context (benchmark_guarded_fix 32) component_B ∥)
    (hr : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view w i n c hl hr hs) = true.
Proof. idtac "guarded fix 32". Time Timeout 20 vm_compute. reflexivity. Qed.

End GuardedFix.

Fixpoint benchmark_tail n t := match n with
| 0 => t
| S n => tProj (mkProjection component_observed 0 1) [] [] Sort.type0 (benchmark_tail n t)
end.
Section CoFix.
Context (w : ∥ wf component_observed_env ∥) (i : ∥ Property1 component_observed_env ∥)
  (n : ∥ TypingCertificates.DeepNormalizationIn component_observed_env ∥)
  (c : ∥ DeclarativeComparisonInjectivity component_observed_env ∥)
  (normalize : normalization_function (Σ := component_observed_env)).

Example cofix_observations_8
    (hl : ∥ typing component_observed_env []
      (component_observe (benchmark_tail 8 (tCoFix (component_observed_cofix component_true) 0))) component_B ∥)
    (hr : ∥ typing component_observed_env [] component_true component_B ∥)
    (hs : ∥ typing component_observed_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view w i n c hl hr hs) = true.
Proof. idtac "cofix observations 8". Time Timeout 20 vm_compute. reflexivity. Qed.

Example cofix_observations_16
    (hl : ∥ typing component_observed_env []
      (component_observe (benchmark_tail 16 (tCoFix (component_observed_cofix component_true) 0))) component_B ∥)
    (hr : ∥ typing component_observed_env [] component_true component_B ∥)
    (hs : ∥ typing component_observed_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view w i n c hl hr hs) = true.
Proof. idtac "cofix observations 16". Time Timeout 20 vm_compute. reflexivity. Qed.

Example cofix_observations_32
    (hl : ∥ typing component_observed_env []
      (component_observe (benchmark_tail 32 (tCoFix (component_observed_cofix component_true) 0))) component_B ∥)
    (hr : ∥ typing component_observed_env [] component_true component_B ∥)
    (hs : ∥ typing component_observed_env [] component_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view w i n c hl hr hs) = true.
Proof. idtac "cofix observations 32". Time Timeout 20 vm_compute. reflexivity. Qed.

End CoFix.

Fixpoint benchmark_beta n := match n with
| 0 => norm_true
| S n => tApp norm_name Sort.type0 Sort.type0 norm_B norm_B norm_identity (benchmark_beta n)
end.
Section ConcreteBackend.
Context (w : ∥ wf norm_environment ∥) (i : ∥ Property1 norm_environment ∥)
  (n : ∥ TypingCertificates.DeepNormalizationIn norm_environment ∥)
  (c : ∥ DeclarativeComparisonInjectivity norm_environment ∥)
  (guards : forall kind Γ ds, {guard kind norm_environment Γ ds} + {~ guard kind norm_environment Γ ds}).
Local Definition normalize := normalization_from_deep_normalization w n i c guards.

Example concrete_deep_beta_8
    (hl : ∥ typing norm_environment [] (benchmark_beta 8) norm_B ∥)
    (hr : ∥ typing norm_environment [] norm_true norm_B ∥)
    (hs : ∥ typing norm_environment [] norm_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term w i n c normalize hl hr hs) = true.
Proof. idtac "concrete deep beta 8". Time Timeout 20 vm_compute. reflexivity. Qed.

Example concrete_view_beta_8
    (hl : ∥ typing norm_environment [] (benchmark_beta 8) norm_B ∥)
    (hr : ∥ typing norm_environment [] norm_true norm_B ∥)
    (hs : ∥ typing norm_environment [] norm_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view w i n c hl hr hs) = true.
Proof. idtac "concrete view beta 8". Time Timeout 20 vm_compute. reflexivity. Qed.

Example concrete_deep_beta_16
    (hl : ∥ typing norm_environment [] (benchmark_beta 16) norm_B ∥)
    (hr : ∥ typing norm_environment [] norm_true norm_B ∥)
    (hs : ∥ typing norm_environment [] norm_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term w i n c normalize hl hr hs) = true.
Proof. idtac "concrete deep beta 16". Time Timeout 20 vm_compute. reflexivity. Qed.

Example concrete_view_beta_16
    (hl : ∥ typing norm_environment [] (benchmark_beta 16) norm_B ∥)
    (hr : ∥ typing norm_environment [] norm_true norm_B ∥)
    (hs : ∥ typing norm_environment [] norm_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view w i n c hl hr hs) = true.
Proof. idtac "concrete view beta 16". Time Timeout 20 vm_compute. reflexivity. Qed.

Example concrete_deep_beta_32
    (hl : ∥ typing norm_environment [] (benchmark_beta 32) norm_B ∥)
    (hr : ∥ typing norm_environment [] norm_true norm_B ∥)
    (hs : ∥ typing norm_environment [] norm_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term w i n c normalize hl hr hs) = true.
Proof. idtac "concrete deep beta 32". Time Timeout 20 vm_compute. reflexivity. Qed.

Example concrete_view_beta_32
    (hl : ∥ typing norm_environment [] (benchmark_beta 32) norm_B ∥)
    (hr : ∥ typing norm_environment [] norm_true norm_B ∥)
    (hs : ∥ typing norm_environment [] norm_B (tSort Sort.type0) ∥) :
  conversion_answer (isconv_term_view w i n c hl hr hs) = true.
Proof. idtac "concrete view beta 32". Time Timeout 20 vm_compute. reflexivity. Qed.

End ConcreteBackend.
End GuardParameters.
