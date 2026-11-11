(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion
 TemplateConversionDeltaFocusStrictNext TemplateConversionDeltaFocusTests
 TemplateConversionDeltaHeightsTests.
Import ListNotations.
Local Open Scope string_scope.
Example same_heads_unfold_after_argument_probe :
 TemplateDeltaStrictNext.next_after_probe dh_env template_exact_universes
  (dh_const "high",dh_const "high") = Some (dh_const "middle",dh_const "middle").
Proof. vm_compute. reflexivity. Qed.
Example one_focused_left_head_unfolds :
 TemplateDeltaStrictNext.next_after_probe dh_env template_exact_universes
  (dh_const "high",dh_value) = Some (dh_const "middle",dh_value).
Proof. vm_compute. reflexivity. Qed.
Example one_focused_right_head_unfolds :
 TemplateDeltaStrictNext.next_after_probe dh_env template_exact_universes
  (dh_value,dh_const "high") = Some (dh_value,dh_const "middle").
Proof. vm_compute. reflexivity. Qed.
Example unequal_heights_choose_larger_after_probe :
 TemplateDeltaStrictNext.next_after_probe dh_env template_exact_universes
  (dh_const "high",dh_const "alias") = Some (dh_const "middle",dh_const "alias").
Proof. vm_compute. reflexivity. Qed.
Example equal_heights_unfold_both_after_probe :
 TemplateDeltaStrictNext.next_after_probe dh_env template_exact_universes
  (dh_const "middle",dh_const "alias") = Some (dh_const "base",dh_const "base").
Proof. vm_compute. reflexivity. Qed.
Example opaque_larger_head_falls_back_after_probe :
 TemplateDeltaStrictNext.next_after_probe dh_opaque template_exact_universes
  (dh_const "opaque",dh_const "transparent") = Some (dh_const "opaque",dh_const "opaque").
Proof. vm_compute. reflexivity. Qed.
Example unfocused_pair_has_no_delta_step :
 TemplateDeltaStrictNext.next_after_probe dh_env template_exact_universes
  (dh_value,dh_value) = None.
Proof. vm_compute. reflexivity. Qed.
Example projection_delta_step_is_reexposed_by_caller :
 TemplateDeltaStrictNext.next_after_probe dh_env template_exact_universes
  (blocked_projection (dh_const "high"),dh_value) =
 Some (blocked_projection (dh_const "middle"),dh_value).
Proof. vm_compute. reflexivity. Qed.
