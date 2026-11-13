(* Distributed under the terms of the MIT license. *)
(** Certify an actual eager wrapper through its finite Nat/Bool frame. *)
From Stdlib Require Import NArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICNatArithmetic PCUICNatBoolean PCUICNatBooleanArgument PCUICNatLiteralShape PCUICNatLiteralSyntax
 PCUICNatLiteralTyping PCUICWeakeningTyp PCUICClosedTyp PCUICLiftSubst PCUICSubslet PCUICSubstCongr PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectCheck TemplateConversionFoundations
 TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateNatArithmeticValidation
 TemplateNatBooleanValidation TemplateNatBooleanFrameValidation TemplateNatWorkerEquation
 TemplateNatWorkerConversion TemplateNatWorkerPoint TemplateNatUnaryFunction TemplateNatGcdWorkerRegistration.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

Definition arithmetic_eager_unary_function_check declarations universes valid_sort valid_instance ind function :=
 direct_check declarations universes []
  (arithmetic_frame_infer declarations universes valid_sort valid_instance function [])
  (arithmetic_raw_unary_type ind).
Definition arithmetic_raw_nat_boolean_type ind boolean :=
 Ast.tProd arithmetic_raw_binder (Ast.tInd ind [])
  (Ast.tProd arithmetic_raw_binder (Ast.tInd boolean []) (Ast.tInd ind [])).
Definition arithmetic_nat_boolean_function_check declarations universes valid_sort valid_instance ind boolean function :=
 direct_check declarations universes []
  (arithmetic_frame_infer declarations universes valid_sort valid_instance function [])
  (arithmetic_raw_nat_boolean_type ind boolean).
Definition arithmetic_eager_context key := [vass arithmetic_binder Sort.type1 (literal_nat_type key)].
Definition arithmetic_raw_eager_context ind := [Ast.Env.vass arithmetic_binder (Ast.tInd ind [])].
Record arithmetic_eager_input := {
 eager_function : Ast.term;
 eager_equality : Ast.term;
 eager_frame : Ast.term
}.
Definition arithmetic_eager_left e := Ast.mkApps e.(eager_function) [Ast.tRel 0].
Definition arithmetic_eager_right e := arithmetic_raw_call e.(eager_frame) (Ast.tRel 0)
 (arithmetic_raw_call e.(eager_equality) (Ast.tRel 0) (Ast.tRel 0)).
Definition arithmetic_eager_boundary boolean e bit :=
 arithmetic_raw_call e.(eager_frame) (Ast.tRel 0) (arithmetic_raw_boolean boolean bit).
Definition arithmetic_eager_check declarations universes valid_sort valid_instance ind boolean e :=
 direct_bind (arithmetic_validate_boolean declarations universes valid_sort valid_instance ind boolean natural_equal e.(eager_equality)) (fun _ =>
 direct_bind (arithmetic_eager_unary_function_check declarations universes valid_sort valid_instance ind e.(eager_function)) (fun _ =>
 direct_bind (arithmetic_nat_boolean_function_check declarations universes valid_sort valid_instance ind boolean e.(eager_frame)) (fun _ =>
 direct_bind (arithmetic_worker_equation_check declarations universes valid_sort valid_instance ind
  (arithmetic_raw_eager_context ind) (arithmetic_eager_left e) (arithmetic_eager_right e)) (fun _ =>
 direct_bind (arithmetic_worker_equation_check declarations universes valid_sort valid_instance ind
  (arithmetic_raw_eager_context ind) (arithmetic_eager_boundary boolean e true) (Ast.tRel 0)) (fun _ =>
 arithmetic_worker_equation_check declarations universes valid_sort valid_instance ind
  (arithmetic_raw_eager_context ind) (arithmetic_eager_boundary boolean e false) (Ast.tRel 0)))))).

Lemma arithmetic_nat_boolean_call_erasure key boolean function n b :
 trans (arithmetic_nat_boolean_call key boolean function n b) =
 arithmetic_raw_call (trans function) (trans n) (trans b).
Proof.
 unfold arithmetic_nat_boolean_call,arithmetic_nat_boolean_context,arithmetic_raw_call.
 cbn [app_spine app_spine_tel List.rev List.app PCUICEnvironment.vass vass decl_body decl_type decl_name decl_sort
  mkApps PCUICAst.mkApp PCUICTerm.mk_app_annot trans aa_name aa_sdom aa_scod aa_dom aa_cod aa_arg].
 try rewrite !AstUtils.mkApps_app;reflexivity.
Qed.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations} (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 {key md boolean bmd} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd))
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Lemma arithmetic_eager_unary_function_check_correct function :
 exists result, arithmetic_eager_unary_function_check declarations (template_universes Σ)
  valid_sort valid_instance (mkInd key 0) function ↦ result /\
 match result with None => True | Some _ =>
 ∥ ∑ source, typing Σ [] source (arithmetic_unary_type key) * (trans source = function) ∥ end.
Proof.
 unfold arithmetic_eager_unary_function_check.
 change (arithmetic_raw_unary_type (mkInd key 0)) with (trans (arithmetic_unary_type key)).
 eapply direct_check_correct with (Γ := []) (A := arithmetic_unary_type key) (s := Sort.type1);
 [exact wfΣ|exact hInj|exact hNorm|exact hComparison| | | |].
 - exact (completed_direct_environment_contract wfΣ declarations translated).
 - exact (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated).
 - exact (arithmetic_unary_type_sorted view found [] localenv_nil).
 - exact (arithmetic_frame_infer_correct wfΣ hInj hHeads hNorm hComparison translated
    valid_sort valid_instance sorts instances [] function localenv_nil).
Qed.

Lemma arithmetic_nat_boolean_function_check_correct function :
 exists result, arithmetic_nat_boolean_function_check declarations (template_universes Σ)
  valid_sort valid_instance (mkInd key 0) (mkInd boolean 0) function ↦ result /\
 match result with None => True | Some _ =>
 ∥ ∑ source, typing Σ [] source (arithmetic_nat_boolean_type key boolean) * (trans source = function) ∥ end.
Proof.
 unfold arithmetic_nat_boolean_function_check.
 change (arithmetic_raw_nat_boolean_type (mkInd key 0) (mkInd boolean 0))
  with (trans (arithmetic_nat_boolean_type key boolean)).
 eapply direct_check_correct with (Γ := []) (A := arithmetic_nat_boolean_type key boolean) (s := Sort.type1);
 [exact wfΣ|exact hInj|exact hNorm|exact hComparison| | | |].
 - exact (completed_direct_environment_contract wfΣ declarations translated).
 - exact (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated).
 - exact (arithmetic_nat_boolean_type_sorted wfΣ view found bview bfound [] localenv_nil).
 - exact (arithmetic_frame_infer_correct wfΣ hInj hHeads hNorm hComparison translated
    valid_sort valid_instance sorts instances [] function localenv_nil).
Qed.

Record arithmetic_eager_certificate e := {
 eager_source_function : term;
 eager_function_typed : typing Σ [] eager_source_function (arithmetic_unary_type key);
 eager_function_erased : trans eager_source_function = e.(eager_function);
 eager_source_equality : term;
 eager_equality_typed : typing Σ [] eager_source_equality (arithmetic_boolean_binary_type key boolean);
 eager_equality_erased : trans eager_source_equality = e.(eager_equality);
 eager_equality_laws : arithmetic_open_boolean_equations (Σ := Σ) (key := key) (boolean := boolean) natural_equal eager_source_equality;
 eager_source_frame : term;
 eager_frame_typed : typing Σ [] eager_source_frame (arithmetic_nat_boolean_type key boolean);
 eager_frame_erased : trans eager_source_frame = e.(eager_frame);
 eager_equation : arithmetic_worker_conversion Σ (arithmetic_eager_context key) key (arithmetic_eager_left e) (arithmetic_eager_right e);
 eager_boundary_true : arithmetic_worker_conversion Σ (arithmetic_eager_context key) key (arithmetic_eager_boundary (mkInd boolean 0) e true) (Ast.tRel 0);
 eager_boundary_false : arithmetic_worker_conversion Σ (arithmetic_eager_context key) key (arithmetic_eager_boundary (mkInd boolean 0) e false) (Ast.tRel 0)
}.

Lemma arithmetic_eager_equation_accepted lhs rhs :
 arithmetic_worker_equation_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (arithmetic_raw_eager_context (mkInd key 0)) lhs rhs ↦ Some tt ->
 arithmetic_worker_conversion Σ (arithmetic_eager_context key) key lhs rhs.
Proof.
 intros checked. change (arithmetic_raw_eager_context (mkInd key 0)) with (trans_local (arithmetic_eager_context key)) in checked.
 destruct (arithmetic_worker_equation_check_sound_in_context wfΣ hInj hHeads hNorm hComparison translated
  valid_sort valid_instance sorts instances view found (arithmetic_eager_context key) lhs rhs
  (arithmetic_context view found [] localenv_nil) checked) as [[certificate pinned]].
 exact (arithmetic_worker_certificate_at_context _ _ _ certificate pinned).
Qed.

Theorem arithmetic_eager_check_correct e :
 arithmetic_unit_validation_spec
 (arithmetic_eager_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) e) (∥ arithmetic_eager_certificate e ∥).
Proof.
 unfold arithmetic_eager_check.
 eapply arithmetic_unit_validation_bind with (P := ∥ ∑ function,
  (typing Σ [] function (arithmetic_boolean_binary_type key boolean) * (trans function = e.(eager_equality))) *
  arithmetic_open_boolean_equations (Σ := Σ) (key := key) (boolean := boolean) natural_equal function ∥).
 - eapply arithmetic_unit_validation_observed.
   + exact (arithmetic_boolean_validation_total wfΣ hInj hHeads hNorm hComparison translated
      view found bview bfound valid_sort valid_instance sorts instances natural_equal e.(eager_equality)).
   + exact (arithmetic_boolean_validation_sound wfΣ hInj hHeads hNorm hComparison translated
      view found bview bfound valid_sort valid_instance sorts instances natural_equal e.(eager_equality)).
 - intros [[equal [[equal_typed equal_erased] equal_laws]]].
   eapply arithmetic_unit_validation_bind.
   + exact (arithmetic_eager_unary_function_check_correct e.(eager_function)).
   + intros [[function [function_typed function_erased]]].
     eapply arithmetic_unit_validation_bind.
     * exact (arithmetic_nat_boolean_function_check_correct e.(eager_frame)).
     * intros [[frame [frame_typed frame_erased]]].
       eapply arithmetic_unit_validation_bind.
       -- eapply arithmetic_unit_validation_observed.
          ++ exact (arithmetic_worker_equation_check_total wfΣ hInj hHeads hNorm hComparison translated
             valid_sort valid_instance sorts instances view found _ _ _).
          ++ exact (arithmetic_eager_equation_accepted _ _).
       -- intros equation.
          eapply arithmetic_unit_validation_bind.
          ++ eapply arithmetic_unit_validation_observed.
             ** exact (arithmetic_worker_equation_check_total wfΣ hInj hHeads hNorm hComparison translated
                valid_sort valid_instance sorts instances view found _ _ _).
             ** exact (arithmetic_eager_equation_accepted _ _).
          ++ intros yes. eapply arithmetic_unit_validation_weaken.
             2:{ eapply arithmetic_unit_validation_observed.
                 - exact (arithmetic_worker_equation_check_total wfΣ hInj hHeads hNorm hComparison translated
                    valid_sort valid_instance sorts instances view found _ _ _).
                 - exact (arithmetic_eager_equation_accepted _ _). }
             intros no. apply sq.
             exact {| eager_source_function := function;eager_function_typed := function_typed;
              eager_function_erased := function_erased;eager_source_equality := equal;
              eager_equality_typed := equal_typed;eager_equality_erased := equal_erased;
              eager_equality_laws := equal_laws;eager_source_frame := frame;
              eager_frame_typed := frame_typed;eager_frame_erased := frame_erased;
              eager_equation := equation;eager_boundary_true := yes;eager_boundary_false := no |}.
Qed.
Theorem arithmetic_eager_check_sound e :
 arithmetic_eager_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) e ↦ Some tt -> ∥ arithmetic_eager_certificate e ∥.
Proof.
 intros observed. destruct (arithmetic_eager_check_correct e) as [result [computed sound]].
 assert (same : result = Some tt) by (eapply direct_hasdef_unique;[exact computed|exact observed]).
 now subst result.
Qed.
Lemma arithmetic_eager_check_total e : exists result,
 arithmetic_eager_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) e ↦ result.
Proof. destruct (arithmetic_eager_check_correct e) as [result [computed _]]. now exists result. Qed.
End Correctness.
