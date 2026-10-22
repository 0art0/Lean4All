(* Distributed under the terms of the MIT license. *)
(** * Sort recovery without a shallow reduction budget

    The type of [A] is a transparent alias for [Set]. Reading its sort needs
    to unfold that alias. With a zero shallow budget, annotation recovery
    must use the total head evaluator. These examples use the experimental
    resources, including the unchecked guard, of [TemplateQuoteCheck]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SafeChecker Require Import TemplateQuoteCheck TemplateIndCheck
  TemplateEnvCheck TemplateAnnotationRecovery.
From MetaRocq.Template Require Import Loader.
Set Default Goal Selector "!".
#[local] Existing Instance sprop_checker_flags.
Section GuardParameters.
Context {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}.

Definition sort_alias := Set.
Definition sort_alias_identity (A : sort_alias) (x : A) : A := x.
MetaRocq Quote Recursively Definition quoted_sort_alias_identity := sort_alias_identity.

Definition zero_head_resources : elaboration_resources sprop_checker_flags :=
  {| res_inj := res_inj quoted_resources;
     res_norm := res_norm quoted_resources;
     res_comparison_injectivity := res_comparison_injectivity quoted_resources;
     res_guard := res_guard quoted_resources;
     res_fuel := res_fuel quoted_resources |}.

Definition checked_sort_alias_identity :=
  check_template_environment_bounded zero_head_resources quoted_sort_alias_identity.1.

Example sort_alias_is_accepted_without_shallow_fuel :
  accepted checked_sort_alias_identity = true.
Proof. Timeout 60 vm_compute. reflexivity. Qed.

End GuardParameters.
