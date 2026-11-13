(* Distributed under the terms of the MIT license. *)
(** Parity checks use the unaccelerated completed backend. The two closed
    equations cover the entire independently proved image of remainder by two;
    the actual equality function is separately checked with complete inference.
    A failed check retains ordinary reduction. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Common Require NatLit.
From MetaRocq.Template Require Import Ast.
From MetaRocq.TemplatePCUIC Require Import TemplateNatLiteralInference TemplateNatBooleanType.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateDirectCheck TemplateDirectConversionModel.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

From MetaRocq.Common Require Import config NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatArithmetic PCUICNatBoolean PCUICNatRegistration PCUICPrimitiveFree
 PCUICNatLiteralShape PCUICNatLiteralTyping PCUICNatLiteralSyntax.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.Template Require Import AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateConversionSplitTotality.

From MetaRocq.SafeChecker Require Import TemplateNatArithmeticValidation TemplateConversionEnvironmentModel TemplateConversionSplitInferred TemplateNatBooleanFunction TemplateNatBooleanValidation TemplateNatBooleanFrameValidation TemplateNatArithmeticValidation.
Definition arithmetic_bit_boolean_function_check declarations universes valid_sort valid_instance ind boolean raw_function :=
 direct_check declarations universes []
  (arithmetic_frame_infer declarations universes valid_sort valid_instance raw_function [])
  (arithmetic_raw_boolean_binary_type ind boolean).
(** Only the two equality calls reachable after independently computing modulo
    two are needed.  No general constructor-recursion law is assumed. *)
Definition arithmetic_bit_boolean_equation declarations universes ind boolean function (bit : bool) :=
 isconv_template_split declarations universes [] (Ast.tInd boolean []) Sort.type1
  (arithmetic_raw_call function (Ast.tNat ind (NatLit.of_N (if bit then 1 else 0))) (Ast.tNat ind (NatLit.of_N 1)))
  (arithmetic_raw_boolean boolean bit).
Definition arithmetic_bit_validate_boolean declarations universes valid_sort valid_instance ind boolean function :=
 direct_bind (arithmetic_bit_boolean_function_check declarations universes valid_sort valid_instance ind boolean function)
  (fun _ => direct_bind (arithmetic_bit_boolean_equation declarations universes ind boolean function false)
   (fun zero => if zero then direct_bind (arithmetic_bit_boolean_equation declarations universes ind boolean function true)
    (fun one => if one then p_ret (Some tt) else p_ret None) else p_ret None)).
Definition arithmetic_bit_parity_equations {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} key boolean function :=
 forall bit : bool, convSpec0 typing Σ []
  (arithmetic_boolean_call key boolean function
   (tNat (mkInd key 0) (NatLit.of_N (if bit then 1 else 0))) (tNat (mkInd key 0) (NatLit.of_N 1)))
  (arithmetic_boolean boolean bit) (literal_nat_type boolean).

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 {boolean bmd} (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)).

Context {retro : RetroknowledgeWellformed Σ}
 (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Theorem arithmetic_bit_boolean_function_check_correct raw_function :
 exists result,
 arithmetic_bit_boolean_function_check declarations (template_universes Σ)
   valid_sort valid_instance (mkInd key 0) (mkInd boolean 0) raw_function ↦ result /\
 match result with None => True | Some _ =>
  ∥ ∑ f, typing Σ [] f (arithmetic_boolean_binary_type key boolean) * (trans f = raw_function) ∥ end.
Proof.
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 assert (inferred : direct_inference_correct (Σ := Σ) [] raw_function
    (arithmetic_frame_infer declarations (template_universes Σ)
      valid_sort valid_instance raw_function [])).
 { eapply arithmetic_frame_infer_correct; eauto. constructor. }
 assert (sorted : typing Σ [] (arithmetic_boolean_binary_type key boolean) (tSort Sort.type1)).
 { apply (arithmetic_boolean_binary_sorted view found bview bfound). constructor. }
 unfold arithmetic_bit_boolean_function_check.
 change (arithmetic_raw_boolean_binary_type (mkInd key 0) (mkInd boolean 0)) with (trans (arithmetic_boolean_binary_type key boolean)).
 eapply direct_check_correct with (Γ := []) (A := arithmetic_boolean_binary_type key boolean) (s := Sort.type1); eauto.
Qed.

Lemma arithmetic_bit_boolean_equation_correct function bit :
 typing Σ [] function (arithmetic_boolean_binary_type key boolean) ->
 exists result, arithmetic_bit_boolean_equation declarations (template_universes Σ)
  (mkInd key 0) (mkInd boolean 0) (trans function) bit ↦ result /\
 (result = Some true -> ∥ convSpec0 typing Σ []
  (arithmetic_boolean_call key boolean function
   (tNat (mkInd key 0) (NatLit.of_N (if bit then 1 else 0))) (tNat (mkInd key 0) (NatLit.of_N 1)))
  (arithmetic_boolean boolean bit) (literal_nat_type boolean) ∥).
Proof.
 intro typed.
 assert (left : typing Σ [] (arithmetic_boolean_call key boolean function
  (tNat (mkInd key 0) (NatLit.of_N (if bit then 1 else 0))) (tNat (mkInd key 0) (NatLit.of_N 1))) (literal_nat_type boolean)).
 { apply (arithmetic_boolean_call_typing view found bview bfound);[exact typed| |];
   exact (type_Nat Σ [] key _ md view localenv_nil found). }
 pose proof (arithmetic_boolean_typing bview bfound [] bit localenv_nil) as right.
 pose proof (arithmetic_boolean_type_typing bview bfound [] localenv_nil) as sorted.
 destruct (isconv_template_split_total wfΣ hInj hHeads hNorm hComparison translated
  (sq left) (sq right) (sq sorted)) as [answer [run correct]].
 exists (Some answer);split;[|intro accepted;apply (proj1 correct);now injection accepted].
 unfold arithmetic_bit_boolean_equation.
 rewrite arithmetic_boolean_call_erasure in run.
 destruct bit;exact run.
Qed.
Lemma arithmetic_bit_boolean_validation_sound raw_function :
 arithmetic_bit_validate_boolean declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) raw_function ↦ Some tt ->
 ∥ ∑ function, (typing Σ [] function (arithmetic_boolean_binary_type key boolean) *
  (trans function = raw_function)) * arithmetic_bit_parity_equations (Σ := Σ) key boolean function ∥.
Proof.
 intro accepted;unfold arithmetic_bit_validate_boolean,direct_bind in accepted.
 destruct (arithmetic_validation_bind_inv _ _ _ accepted) as [[checked|] [function_run equations]];
  [|apply arithmetic_validation_return_inv in equations;discriminate].
 destruct (arithmetic_bit_boolean_function_check_correct raw_function) as [result [run sound]].
 pose proof (direct_hasdef_unique _ _ _ run function_run) as same;subst result.
 destruct sound as [[function [typed erased]]].
 rewrite <- erased in equations.
 destruct (arithmetic_validation_bind_inv _ _ _ equations) as [[zero|] [zero_run rest]];
  [|apply arithmetic_validation_return_inv in rest;discriminate].
 destruct zero;[|apply arithmetic_validation_return_inv in rest;discriminate].
 destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[one|] [one_run done]];
  [|apply arithmetic_validation_return_inv in done;discriminate].
 destruct one;[|apply arithmetic_validation_return_inv in done;discriminate].
 destruct (arithmetic_bit_boolean_equation_correct function false typed) as [z [zr zs]].
 destruct (arithmetic_bit_boolean_equation_correct function true typed) as [o [orun os]].
 pose proof (direct_hasdef_unique _ _ _ zr zero_run) as ze;subst z.
 pose proof (direct_hasdef_unique _ _ _ orun one_run) as oe;subst o.
 destruct (zs eq_refl) as [zl];destruct (os eq_refl) as [ol].
 apply sq;exists function;split;[exact (typed,erased)|]. intro bit;destruct bit;assumption.
Qed.
Lemma arithmetic_bit_boolean_validation_total raw_function : exists result,
 arithmetic_bit_validate_boolean declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) raw_function ↦ result.
Proof.
 destruct (arithmetic_bit_boolean_function_check_correct raw_function) as [[checked|] [run sound]].
 - destruct checked;destruct sound as [[function [typed erased]]].
   destruct (arithmetic_bit_boolean_equation_correct function false typed) as [z [zr zs]].
   destruct (arithmetic_bit_boolean_equation_correct function true typed) as [o [orun os]].
   unfold arithmetic_bit_validate_boolean;rewrite <- erased in run |- *.
   destruct z as [[|]|].
   + destruct o as [[|]|].
     * eexists;eapply direct_bind_some;[exact run|];
        eapply direct_bind_some;[exact zr|];eapply direct_bind_some;[exact orun|apply hasdef_ret].
     * eexists;eapply direct_bind_some;[exact run|];
        eapply direct_bind_some;[exact zr|];eapply direct_bind_some;[exact orun|apply hasdef_ret].
     * eexists;eapply direct_bind_some;[exact run|];
        eapply direct_bind_some;[exact zr|];apply direct_bind_none;exact orun.
   + eexists;eapply direct_bind_some;[exact run|];eapply direct_bind_some;[exact zr|apply hasdef_ret].
   + eexists;eapply direct_bind_some;[exact run|];exact (direct_bind_none _ _ zr).
 - exists None;unfold arithmetic_bit_validate_boolean;now apply direct_bind_none.
Qed.
End Correctness.
