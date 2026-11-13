(* Distributed under the terms of the MIT license. *)
(** Register the actual measure worker, recursive proof mapper, and remainder
    dependencies before interpreting bitwise steps. Names choose candidates only. *)
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICNatPredicates
 PCUICNatArithmetic PCUICNatChoice PCUICNatMeasureWorker PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNatMeasureWorkerSignature
 TemplateNatMeasureWorkerStep TemplateNatWorkerEquation TemplateNatWorkerConversion
 TemplateNatModWrapperRegistration TemplateNatWorkerEntryRegistration TemplateNatWorkerRegistration
 TemplateNatArithmeticValidation TemplateNatBooleanFrameValidation TemplateConversionFoundations
 TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateDirectCheck TemplateConversion.
From MetaRocq.SafeChecker Require Import TemplateNatGcdWorkerRegistration TemplateNatBitWorkerRegistration TemplateNatEagerValidation
 TemplateNatWorkerBinaryFunction TemplateNatEagerNumerical.
From MetaRocq.PCUIC Require Import PCUICNatLiteralTyping PCUICWeakeningTyp PCUICAnnotatedCumulTyping.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

Record arithmetic_bit_entry_input := {
 bit_entry_worker : arithmetic_bit_worker_input;
 bit_entry_eager : arithmetic_eager_input;
 bit_entry_function : Ast.term;
 bit_entry_initial_proof : Ast.term
}.
Definition arithmetic_bit_entry_counter key eager :=
 arithmetic_apply key (literal_nat_type key) eager (literal_nat_next key (tRel 1)).
Definition arithmetic_raw_bit_entry_counter ind eager :=
 Ast.mkApps eager [arithmetic_raw_next ind (Ast.tRel 1)].
Definition arithmetic_bit_entry_proof_type key bound eager :=
 arithmetic_predicate_call key bound (tRel 1) (arithmetic_bit_entry_counter key eager).
Definition arithmetic_raw_bit_entry_proof_type ind bound eager :=
 arithmetic_raw_call bound (Ast.tRel 1) (arithmetic_raw_bit_entry_counter ind eager).
Definition arithmetic_bit_entry_proof_check declarations universes valid_sort valid_instance ind bound eager proof :=
 direct_check declarations universes (arithmetic_raw_context ind)
  (arithmetic_frame_infer declarations universes valid_sort valid_instance proof (arithmetic_raw_context ind))
  (arithmetic_raw_bit_entry_proof_type ind bound eager).
Definition arithmetic_bit_entry_left r := arithmetic_raw_call r.(bit_entry_function) (Ast.tRel 1) (Ast.tRel 0).
Definition arithmetic_bit_entry_right ind r :=
 Ast.mkApps r.(bit_entry_worker).(bit_function_term)
  [arithmetic_raw_bit_entry_counter ind r.(bit_entry_eager).(eager_function);
   Ast.tRel 1;Ast.tRel 0;r.(bit_entry_initial_proof)].
Definition arithmetic_bit_entry_check declarations universes valid_sort valid_instance ind boolean r :=
 direct_bind (arithmetic_bit_worker_check declarations universes valid_sort valid_instance ind boolean r.(bit_entry_worker)) (fun _ =>
 direct_bind (arithmetic_eager_check declarations universes valid_sort valid_instance ind boolean r.(bit_entry_eager)) (fun _ =>
 direct_bind (arithmetic_worker_binary_function_check declarations universes valid_sort valid_instance ind r.(bit_entry_function)) (fun _ =>
 direct_bind (arithmetic_bit_entry_proof_check declarations universes valid_sort valid_instance ind
  r.(bit_entry_worker).(bit_bound) r.(bit_entry_eager).(eager_function) r.(bit_entry_initial_proof)) (fun _ =>
 arithmetic_worker_equation_check declarations universes valid_sort valid_instance ind (arithmetic_raw_context ind)
  (arithmetic_bit_entry_left r) (arithmetic_bit_entry_right ind r))))).
Lemma arithmetic_bit_entry_proof_type_erasure key bound eager :
 trans (arithmetic_bit_entry_proof_type key bound eager) =
 arithmetic_raw_bit_entry_proof_type (mkInd key 0) (trans bound) (trans eager).
Proof.
 unfold arithmetic_bit_entry_proof_type,arithmetic_raw_bit_entry_proof_type,
  arithmetic_bit_entry_counter,arithmetic_raw_bit_entry_counter,arithmetic_predicate_call,
  arithmetic_apply,arithmetic_raw_call,arithmetic_raw_next.
 cbn [trans literal_nat_next]. try rewrite !AstUtils.mkApps_app;reflexivity.
Qed.
Record arithmetic_bit_entry_certificate {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) key boolean r := {
 bit_entry_worker_certificate : arithmetic_bit_worker_certificate Σ key boolean r.(bit_entry_worker);
 bit_entry_eager_certificate : arithmetic_eager_certificate (Σ := Σ) (key := key) (boolean := boolean) r.(bit_entry_eager);
 bit_entry_source_function : term;
 bit_entry_function_typed : typing Σ [] bit_entry_source_function (arithmetic_binary_type key);
 bit_entry_function_erased : trans bit_entry_source_function = r.(bit_entry_function);
 bit_entry_source_proof : term;
 bit_entry_proof_typed : typing Σ (arithmetic_two_context key) bit_entry_source_proof
  (arithmetic_bit_entry_proof_type key
   (checked_measure_bound_function _ _ _ _ (bit_descriptor _ _ _ _ bit_entry_worker_certificate))
   (eager_source_function _ bit_entry_eager_certificate));
 bit_entry_proof_erased : trans bit_entry_source_proof = r.(bit_entry_initial_proof);
 bit_entry_equation : arithmetic_worker_conversion Σ (arithmetic_two_context key) key
  (arithmetic_bit_entry_left r) (arithmetic_bit_entry_right (mkInd key 0) r)
}.
Section Registration.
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
 {boolean bmd} (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)).

Lemma arithmetic_bit_entry_counter_typed eager :
 typing Σ [] eager (arithmetic_unary_type key) ->
 typing Σ (arithmetic_two_context key) (arithmetic_bit_entry_counter key eager) (literal_nat_type key).
Proof.
 intro typed. change (typing Σ (arithmetic_two_context key)
  (arithmetic_bit_entry_counter key eager) ((literal_nat_type key){0:=literal_nat_next key (tRel 1)})).
 apply type_App.
 - exact (arithmetic_domain view found _ (arithmetic_two_context_wf view found)).
 - exact (literal_rule_type_typing _ key md view
    (arithmetic_context view found _ (arithmetic_two_context_wf view found)) found).
 - exact (weaken_ctx (wfΣ := wfΣ) _ (arithmetic_two_context_wf view found) typed).
 - exact (literal_rule_next_typing wfΣ _ key md view _ (arithmetic_two_context_wf view found) found (arithmetic_two_first view found)).
Qed.
Lemma arithmetic_bit_entry_proof_check_correct (sprop_valid : wf_sort Σ sSProp) bound eager proof :
 typing Σ [] bound (arithmetic_predicate_binary_type key) ->
 typing Σ [] eager (arithmetic_unary_type key) ->
 arithmetic_unit_validation_spec
 (arithmetic_bit_entry_proof_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (trans bound) (trans eager) proof)
 (∥ ∑ source, typing Σ (arithmetic_two_context key) source
   (arithmetic_bit_entry_proof_type key bound eager) * (trans source = proof) ∥).
Proof.
 intros bound_typed eager_typed. unfold arithmetic_bit_entry_proof_check.
 rewrite <- arithmetic_bit_entry_proof_type_erasure.
 change (arithmetic_raw_context (mkInd key 0)) with (trans_local (arithmetic_two_context key)).
 eapply direct_check_correct with (Γ := arithmetic_two_context key)
  (A := arithmetic_bit_entry_proof_type key bound eager) (s := sSProp);
 [exact wfΣ|exact hInj|exact hNorm|exact hComparison| | | |].
 - exact (completed_direct_environment_contract wfΣ declarations translated).
 - exact (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated).
 - exact (arithmetic_predicate_call_typing view found sprop_valid _ bound _ _
    (arithmetic_two_context_wf view found)
    (arithmetic_predicate_closed_function wfΣ _ _ bound_typed (arithmetic_two_context_wf view found))
    (arithmetic_two_first view found)
    (arithmetic_bit_entry_counter_typed eager eager_typed)).
 - exact (arithmetic_frame_infer_correct wfΣ hInj hHeads hNorm hComparison translated
    valid_sort valid_instance sorts instances _ proof (arithmetic_two_context_wf view found)).
Qed.
Lemma arithmetic_bit_entry_equation_accepted r :
 arithmetic_worker_equation_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (arithmetic_raw_context (mkInd key 0))
  (arithmetic_bit_entry_left r) (arithmetic_bit_entry_right (mkInd key 0) r) ↦ Some tt ->
 arithmetic_worker_conversion Σ (arithmetic_two_context key) key
  (arithmetic_bit_entry_left r) (arithmetic_bit_entry_right (mkInd key 0) r).
Proof.
 intros executed. change (arithmetic_raw_context (mkInd key 0)) with (trans_local (arithmetic_two_context key)) in executed.
 destruct (arithmetic_worker_equation_check_sound_in_context wfΣ hInj hHeads hNorm hComparison translated
  valid_sort valid_instance sorts instances view found _ _ _ (arithmetic_two_context_wf view found) executed)
  as [[equation same]]. exact (arithmetic_worker_certificate_at_context _ _ _ equation same).
Qed.
Theorem arithmetic_bit_entry_check_correct r :
 arithmetic_unit_validation_spec
 (arithmetic_bit_entry_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) r) (∥ arithmetic_bit_entry_certificate Σ key boolean r ∥).
Proof.
 unfold arithmetic_bit_entry_check.
 eapply arithmetic_unit_validation_bind with (P := ∥ arithmetic_bit_worker_certificate Σ key boolean r.(bit_entry_worker) ∥).
 - exact (arithmetic_bit_worker_check_correct wfΣ hInj hHeads hNorm hComparison translated
    valid_sort valid_instance sorts instances view found bview bfound _).
 - intros [worker].
   eapply arithmetic_unit_validation_bind with
    (P := ∥ arithmetic_eager_certificate (Σ := Σ) (key := key) (boolean := boolean) r.(bit_entry_eager) ∥).
   + exact (arithmetic_eager_check_correct wfΣ hInj hHeads hNorm hComparison translated view found bview bfound
      valid_sort valid_instance sorts instances _).
   + intros [eager].
     eapply arithmetic_unit_validation_bind with
      (P := ∥ ∑ source, typing Σ [] source (arithmetic_binary_type key) * (trans source = r.(bit_entry_function)) ∥).
     * exact (arithmetic_worker_binary_function_check_correct wfΣ hInj hHeads hNorm hComparison translated
        view found valid_sort valid_instance sorts instances _).
     * intros [[function [typed erased]]].
       pose proof (arithmetic_bit_entry_proof_check_correct
        (checked_measure_sprop_valid _ _ _ _ (bit_descriptor _ _ _ _ worker))
        (checked_measure_bound_function _ _ _ _ (bit_descriptor _ _ _ _ worker)) (eager_source_function _ eager)
        r.(bit_entry_initial_proof) (checked_measure_bound_typing _ _ _ _ (bit_descriptor _ _ _ _ worker))
        (eager_function_typed _ eager)) as initial.
       rewrite (checked_measure_bound_erasure _ _ _ _ (bit_descriptor _ _ _ _ worker)), (eager_function_erased _ eager) in initial.
       eapply arithmetic_unit_validation_bind;[exact initial|].
       intros [[proof [proof_typed proof_erased]]].
       eapply arithmetic_unit_validation_weaken.
       2:{ eapply arithmetic_unit_validation_observed.
         - exact (arithmetic_worker_equation_check_total wfΣ hInj hHeads hNorm hComparison translated
            valid_sort valid_instance sorts instances view found _ _ _).
         - exact (arithmetic_bit_entry_equation_accepted r). }
       intros equation. apply sq.
       exact {| bit_entry_worker_certificate := worker; bit_entry_eager_certificate := eager;
        bit_entry_source_function := function; bit_entry_function_typed := typed; bit_entry_function_erased := erased;
        bit_entry_source_proof := proof; bit_entry_proof_typed := proof_typed; bit_entry_proof_erased := proof_erased;
        bit_entry_equation := equation |}.
Qed.
Theorem arithmetic_bit_entry_check_sound r :
 arithmetic_bit_entry_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) r ↦ Some tt -> ∥ arithmetic_bit_entry_certificate Σ key boolean r ∥.
Proof.
 intros executed. destruct (arithmetic_bit_entry_check_correct r) as [result [computed sound]].
 assert (same : result = Some tt) by (eapply direct_hasdef_unique;[exact computed|exact executed]). now subst result.
Qed.
Lemma arithmetic_bit_entry_check_total r :
 exists result, arithmetic_bit_entry_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) r ↦ result.
Proof. destruct (arithmetic_bit_entry_check_correct r) as [result [computed _]]. now exists result. Qed.
End Registration.
