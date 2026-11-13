(* Distributed under the terms of the MIT license. *)
(** Recover the actual typed Nat-measure worker using complete inference.
    This checks its dependent signature; equations remain separate checks. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICNatPredicates
 PCUICNatArithmetic PCUICNatChoice
 PCUICNatMeasureWorker PCUICSubstCongr.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectCheck
 TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateConversionFoundations
 TemplateConversionSplitInferred TemplateNatArithmeticValidation TemplateNatBooleanFrameValidation TemplateNatWorkerEquation TemplateNatWorkerConversion.
From Partial Require Import Util Partial.
Local Open Scope type_scope.


Definition arithmetic_raw_measure_bound bound :=
 arithmetic_raw_call bound (Ast.tRel 1) (Ast.tRel 2).
Definition arithmetic_raw_measure_type ind bound :=
 Ast.tProd arithmetic_raw_binder (arithmetic_raw_nat ind)
  (Ast.tProd arithmetic_raw_binder (arithmetic_raw_nat ind)
   (Ast.tProd arithmetic_raw_binder (arithmetic_raw_nat ind)
    (Ast.tProd arithmetic_proof_binder (arithmetic_raw_measure_bound bound) (arithmetic_raw_nat ind)))).
Definition arithmetic_measure_function_check declarations universes valid_sort valid_instance
 ind bound raw_function :=
 direct_check declarations universes []
  (arithmetic_frame_infer declarations universes valid_sort valid_instance raw_function [])
  (arithmetic_raw_measure_type ind bound).

Lemma arithmetic_measure_signature_erasure key bound :
 trans (arithmetic_measure_worker_signature key bound) =
 arithmetic_raw_measure_type (mkInd key 0) (trans bound).
Proof.
 unfold arithmetic_measure_worker_signature,arithmetic_measure_worker_context,arithmetic_measure_context,
  arithmetic_measure_bound,arithmetic_raw_measure_type,arithmetic_raw_measure_bound,
  arithmetic_raw_call,arithmetic_raw_nat,arithmetic_predicate_call,arithmetic_apply.
 cbn [PCUICEnvironment.it_mkProd_or_LetIn PCUICEnvironment.mkProd_or_LetIn List.fold_left
  trans literal_nat_type PCUICEnvironment.vass vass decl_body decl_type decl_name decl_sort fst snd].
 try rewrite !AstUtils.mkApps_app;reflexivity.
Qed.

Lemma arithmetic_measure_application_erasure key bound function fuel m n proof :
 trans (arithmetic_measure_worker_application key bound function [fuel;m;n;proof]) =
 Ast.mkApps (trans function) [trans fuel;trans m;trans n;trans proof].
Proof.
 unfold arithmetic_measure_worker_application,arithmetic_measure_worker_context,arithmetic_measure_context,
  PCUICEnvironment.app_spine.
 cbn [PCUICEnvironment.app_spine_tel List.rev List.app PCUICEnvironment.vass vass
  decl_body decl_type decl_name decl_sort mkApps PCUICAst.mkApp PCUICTerm.mk_app_annot
  trans aa_name aa_sdom aa_scod aa_dom aa_cod aa_arg].
 try rewrite !AstUtils.mkApps_app;reflexivity.
Qed.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations} (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 (sprop_valid : wf_sort Σ sSProp) bound
 (bound_typed : typing Σ [] bound (arithmetic_predicate_binary_type key)).

Theorem arithmetic_measure_function_check_correct raw_function :
 exists result,
 arithmetic_measure_function_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (trans bound) raw_function ↦ result /\
 match result with None => True | Some _ =>
  ∥ ∑ f, typing Σ [] f (arithmetic_measure_worker_signature key bound) * (trans f = raw_function) ∥ end.
Proof.
 unfold arithmetic_measure_function_check. rewrite <- arithmetic_measure_signature_erasure.
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 eapply direct_check_correct with (Γ := []) (A := arithmetic_measure_worker_signature key bound)
  (s := Sort.type1);[exact wfΣ|exact hInj|exact hNorm|exact hComparison|exact environment|exact comparison| |].
 - exact (arithmetic_measure_worker_signature_sorted wfΣ view found sprop_valid bound bound_typed).
 - exact (arithmetic_frame_infer_correct wfΣ hInj hHeads hNorm hComparison translated
    valid_sort valid_instance sorts instances [] raw_function localenv_nil).
Qed.

Lemma arithmetic_measure_call_arguments_conversion Γ function arguments arguments' :
 wf_local Σ Γ -> typing Σ [] function (arithmetic_measure_worker_signature key bound) ->
 conv_subslet (Σ := Σ) Γ arguments arguments' (arithmetic_measure_worker_context key bound) ->
 arithmetic_worker_conversion Σ Γ key
  (Ast.subst (List.map trans arguments) 0
   (Ast.mkApps (trans function) [Ast.tRel 3;Ast.tRel 2;Ast.tRel 1;Ast.tRel 0]))
  (Ast.subst (List.map trans arguments') 0
   (Ast.mkApps (trans function) [Ast.tRel 3;Ast.tRel 2;Ast.tRel 1;Ast.tRel 0])).
Proof.
 intros local typed related.
 eapply (arithmetic_worker_argument_conversion wfΣ);[exact local| | |exact related].
 - exact (arithmetic_measure_open_application wfΣ view found sprop_valid bound bound_typed function typed).
 - exact (arithmetic_measure_application_erasure key bound function _ _ _ _).
Qed.
End Correctness.

From MetaRocq.SafeChecker Require Import TemplateNatPredicateFunction.
From MetaRocq.TemplatePCUIC Require Import TemplateNatLiteralInference.
From MetaRocq.Common Require NatLit.

(** A typed descriptor, not an arithmetic certificate: the step/entry equations
    must still be checked separately before a GMP proposal is permitted. *)
Definition arithmetic_measure_signature_check declarations universes (valid_sort : sort -> bool) valid_instance
 ind raw_bound raw_worker :=
 if valid_sort sSProp then
 match template_nat_literal_type declarations ind with
 | None => p_ret None
 | Some _ => direct_bind
   (arithmetic_predicate_function_check declarations universes valid_sort valid_instance ind raw_bound)
   (fun _ => arithmetic_measure_function_check declarations universes valid_sort valid_instance
     ind raw_bound raw_worker)
 end else p_ret None.

Record arithmetic_measure_signature_witness {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) key raw_bound raw_worker := {
 checked_measure_sprop_valid : wf_sort Σ sSProp;
 checked_measure_bound_function : term;
 checked_measure_function : term;
 checked_measure_bound_typing : typing Σ [] checked_measure_bound_function (arithmetic_predicate_binary_type key);
 checked_measure_bound_erasure : trans checked_measure_bound_function = raw_bound;
 checked_measure_function_typing : typing Σ [] checked_measure_function
   (arithmetic_measure_worker_signature key checked_measure_bound_function);
 checked_measure_function_erasure : trans checked_measure_function = raw_worker
}.

Section Descriptor.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations} (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md)).

Theorem arithmetic_measure_signature_check_correct raw_bound raw_worker :
 exists result,
 arithmetic_measure_signature_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) raw_bound raw_worker ↦ result /\
 match result with None => True | Some _ =>
  ∥ arithmetic_measure_signature_witness Σ key raw_bound raw_worker ∥ end.
Proof.
 unfold arithmetic_measure_signature_check.
 destruct (valid_sort sSProp) eqn:sprop;
 [|exists None;split;[apply hasdef_ret|exact I]].
 destruct (template_nat_literal_type declarations (mkInd key 0));
 [|exists None;split;[apply hasdef_ret|exact I]].
 assert (sprop_valid : wf_sort Σ sSProp) by (apply (proj1 (sorts _));exact sprop).
 destruct (arithmetic_predicate_function_check_correct wfΣ hInj hHeads hNorm hComparison
  translated view found valid_sort valid_instance sorts instances raw_bound)
  as [predicate_result [predicate_run predicate_sound]].
 destruct predicate_result as [checked|].
 2:{ exists None;split;[now apply direct_bind_none|exact I]. }
 destruct predicate_sound as [[bound [bound_typed bound_erased]]].
 destruct (arithmetic_measure_function_check_correct wfΣ hInj hHeads hNorm hComparison
  translated valid_sort valid_instance sorts instances view found sprop_valid
  bound bound_typed raw_worker)
  as [result [executed sound]].
 cbn [trans] in executed. rewrite bound_erased in executed.
 exists result;split;[eapply direct_bind_some;[exact predicate_run|exact executed]|].
 destruct result as [answer|];[|exact I].
 destruct sound as [[worker [typed erased]]]. apply sq.
 exact {| checked_measure_sprop_valid := sprop_valid;checked_measure_bound_function := bound;checked_measure_function := worker;
  checked_measure_bound_typing := bound_typed;checked_measure_bound_erasure := bound_erased;
  checked_measure_function_typing := typed;checked_measure_function_erasure := erased |}.
Qed.
Lemma arithmetic_measure_signature_accepted raw_bound raw_worker answer :
 arithmetic_measure_signature_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) raw_bound raw_worker ↦ Some answer ->
 ∥ arithmetic_measure_signature_witness Σ key raw_bound raw_worker ∥.
Proof.
 intros observed.
 destruct (arithmetic_measure_signature_check_correct raw_bound raw_worker) as [result [executed sound]].
 pose proof (direct_hasdef_unique _ _ _ executed observed) as same.
 destruct result;[exact sound|discriminate].
Qed.

End Descriptor.
