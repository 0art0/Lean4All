(* Distributed under the terms of the MIT license. *)
(** Constant checking with equation-validated arithmetic. Registration and
    equation checks always use the reference runner, including when constant
    checking itself uses the accelerated runner. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionBackend
 TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectDeclarationCheck
 TemplateDirectConversionModel TemplateConversionCumul TemplateConversionEnvironmentModel
 TemplateConversionSplitInferred TemplateConversionSplitTotality TemplateConversionPartialProofs
 TemplateConversionFoundations TemplateConversionSplitTypes PCUICSafeConversionView TemplateNatArithmeticBackend
 TemplateNatArithmeticBackendProofs TemplateNatBooleanBackend TemplateNatBooleanBackendProofs TemplateNatWorkerBackend TemplateNatWorkerBackendProofs TemplateNatArithmeticSource TemplateDirectCheckCompleteness TemplateDirectDeclarationCheckCompleteness.
From MetaRocq.UntypedSafeChecker Require Import UntypedOpaqueConversion UntypedOpaqueCorrectness.
From Partial Require Import Partial Util.
Import TemplateConversionTwoContextsInferredTotal TemplateConversionTwoContextsLocalModel.
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateNatContextValidation TemplateNatContextStage.

Definition arithmetic_base_validate declarations universes valid_sort valid_instance context :=
 arithmetic_context_with_backend declarations universes
  (TemplateNatWorkerBackend.arithmetic_worker_driver declarations universes valid_sort valid_instance)
  valid_sort valid_instance context.

(** A context can contain a proof by decision over machine arithmetic.
    Use the same certified arithmetic proposals when checking such a proof.
    Validation of a nested proposal terminates at the base worker above.
    The inner guard declines recursive definitions. *)
Definition arithmetic_base_context : arithmetic_context_validation := {|
 arithmetic_stage_validate := arithmetic_base_validate |}.

Definition stage_guard (_ : bool) (_ : Ast.Env.context)
  (_ : TemplateBasicAst.mfixpoint Ast.term) := false.

(** Reflected integer proofs for character bounds can introduce a chain of
    local certificates. Keep arithmetic available when rechecking nested
    certificates, so that multiplying a large numeral by one does not
    turn into unary recursion. Each stage validates with a strictly
    smaller depth, ending at the ordinary arithmetic worker. *)
Fixpoint nested_context (depth : nat) : arithmetic_context_validation :=
 match depth with
 | O => arithmetic_base_context
 | S n => let smaller := nested_context n in
   {| arithmetic_stage_validate := fun declarations universes valid_sort valid_instance context =>
     arithmetic_context_with_backend declarations universes
       (@TemplateNatContextStage.arithmetic_worker_driver smaller
         declarations universes valid_sort valid_instance stage_guard)
       valid_sort valid_instance context |}
 end.

(** Build the finite chain once. A freshly allocated validation function
    for each call would prevent reuse of the checked local prefixes. *)
(** Word-sized linear certificates also need arithmetic on nested
    constructor fields. They share the same finite chain with character
    bounds, including the conservative base worker. *)
Definition character_context := nested_context 24.

Definition has_character (context : Ast.Env.context) :=
 existsb (fun declaration =>
   match declaration.(TemplateBasicAst.decl_type) with
   | Ast.tInd i [] => String.eqb i.(inductive_mind).2 "[""Char""]@0"%bs
   | _ => false end) context.

(** A chain of equalities on integer sums can contain further
    arithmetic certificates in its local definitions. Validate these
    with the same staged driver as word-indexed contexts. *)
Definition has_integer_sum (context : Ast.Env.context) :=
 existsb (fun declaration =>
   match declaration.(TemplateBasicAst.decl_type) with
   | Ast.tApp (Ast.tInd equality _) (Ast.tInd carrier _ :: Ast.tApp (Ast.tConst op _) _ :: _) =>
       String.eqb equality.(inductive_mind).2 "[""Eq""]@0"%bs &&
       String.eqb carrier.(inductive_mind).2 "[""Int""]@0"%bs &&
       String.eqb op.2 "[""HAdd"",""hAdd""]@0"%bs
   | _ => false end) context.

Definition needs_nested_context context :=
 has_character context || TemplateNatArithmeticIslands.islands_machine_context context ||
 has_integer_sum context.

Definition context_validator context :=
 if needs_nested_context context then character_context else arithmetic_base_context.

Definition arithmetic_stage_context_reference declarations universes valid_sort valid_instance context :=
 arithmetic_context_with_backend declarations universes
   (@TemplateNatContextStage.arithmetic_worker_driver (context_validator context)
     declarations universes valid_sort valid_instance stage_guard)
   valid_sort valid_instance context.

(** A separate evidence namespace for this fixed, acyclic validation stage.
    Its proof-bearing input excludes evidence from a different backend. *)
Definition arithmetic_share_stage_context declarations universes valid_sort valid_instance context
 (checked : {result : partial (option unit) |
   result = arithmetic_stage_context_reference declarations universes valid_sort valid_instance context}) :
 partial (option unit) := proj1_sig checked.
Lemma arithmetic_share_stage_context_exact declarations universes valid_sort valid_instance context checked :
 arithmetic_share_stage_context declarations universes valid_sort valid_instance context checked =
 arithmetic_stage_context_reference declarations universes valid_sort valid_instance context.
Proof. exact (proj2_sig checked). Qed.

Definition arithmetic_stage_context : arithmetic_context_validation := {|
 arithmetic_stage_validate := fun declarations universes valid_sort valid_instance context =>
  arithmetic_share_stage_context declarations universes valid_sort valid_instance context
   (@exist _ (fun result => result = arithmetic_stage_context_reference declarations universes valid_sort valid_instance context)
     (arithmetic_stage_context_reference declarations universes valid_sort valid_instance context) eq_refl) |}.

Definition direct_arithmetic_constant_check declarations universes valid_sort valid_instance guard retro kn raw :=
 @TemplateNatContextStage.direct_arithmetic_constant_check arithmetic_stage_context declarations universes
 valid_sort valid_instance guard retro kn raw.

Definition arithmetic_staged_context_driver declarations universes valid_sort valid_instance guard :=
 @TemplateNatContextStage.arithmetic_worker_driver arithmetic_stage_context declarations universes valid_sort valid_instance guard.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Local Instance base_context_correct : @arithmetic_context_validation_correct arithmetic_base_context
 cf gc pc pst gcc Σ wfΣ retro hInj hHeads hNorm hComparison declarations translated
 valid_sort valid_instance sorts instances.
Proof.
 constructor; intro raw.
 exact (arithmetic_context_with_backend_correct wfΣ hInj hNorm hComparison
  declarations translated valid_sort valid_instance sorts instances
  (TemplateNatArithmeticDeclaration.arithmetic_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison
   declarations translated valid_sort valid_instance sorts instances) raw).
Qed.
Local Lemma stage_guard_valid : direct_recursive_guard_spec (Σ := Σ) stage_guard.
Proof. unfold direct_recursive_guard_spec, stage_guard. intros. discriminate. Qed.

Local Lemma nested_context_correct n : @arithmetic_context_validation_correct (nested_context n)
 cf gc pc pst gcc Σ wfΣ retro hInj hHeads hNorm hComparison declarations translated
 valid_sort valid_instance sorts instances.
Proof.
 induction n as [|n IH]; [exact base_context_correct|].
 constructor; intro raw.
 exact (arithmetic_context_with_backend_correct wfΣ hInj hNorm hComparison
  declarations translated valid_sort valid_instance sorts instances
  (TemplateNatContextStage.ProofStage8.arithmetic_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison
   declarations translated valid_sort valid_instance sorts instances stage_guard stage_guard_valid
   (context_validation := nested_context n) (validation_correct := IH)) raw).
Qed.

Local Lemma context_validator_correct context : @arithmetic_context_validation_correct (context_validator context)
 cf gc pc pst gcc Σ wfΣ retro hInj hHeads hNorm hComparison declarations translated
 valid_sort valid_instance sorts instances.
Proof.
 unfold context_validator. destruct (needs_nested_context context).
 - exact (nested_context_correct 24).
 - exact base_context_correct.
Qed.

#[export] Instance staged_context_correct : @arithmetic_context_validation_correct arithmetic_stage_context
 cf gc pc pst gcc Σ wfΣ retro hInj hHeads hNorm hComparison declarations translated
 valid_sort valid_instance sorts instances.
Proof.
 constructor; intro raw.
 exact (arithmetic_context_with_backend_correct wfΣ hInj hNorm hComparison
  declarations translated valid_sort valid_instance sorts instances
  (TemplateNatContextStage.ProofStage8.arithmetic_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison
   declarations translated valid_sort valid_instance sorts instances stage_guard stage_guard_valid
   (context_validation := context_validator raw)
   (validation_correct := context_validator_correct raw)) raw).
Qed.
Definition arithmetic_direct_check_model guard
 (guard_valid : direct_recursive_guard_spec (Σ := Σ) guard) : direct_check_model Σ :=
 TemplateNatContextStage.ProofStage8.arithmetic_direct_check_model wfΣ hInj hHeads hNorm hComparison
 declarations translated valid_sort valid_instance sorts instances guard guard_valid (context_validation := arithmetic_stage_context).
Definition direct_arithmetic_constant_check_correct guard guard_valid :=
 TemplateNatContextStage.ProofStage8.direct_arithmetic_constant_check_correct wfΣ hInj hHeads hNorm hComparison
 declarations translated valid_sort valid_instance sorts instances guard guard_valid (context_validation := arithmetic_stage_context).
End Correctness.

Definition arithmetic_complete_settings {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (settings : direct_complete_settings Σ)
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some settings.(direct_complete_declarations)) :
 direct_complete_settings Σ := {|
 direct_complete_model := arithmetic_direct_check_model
  (retro := settings.(direct_complete_model).(direct_model_retro))
  settings.(direct_complete_model).(direct_model_environment)
  settings.(direct_complete_model).(direct_model_injectivity)
  (direct_model_heads settings.(direct_complete_model))
  settings.(direct_complete_model).(direct_model_normalization)
  settings.(direct_complete_model).(direct_model_comparison)
  settings.(direct_complete_declarations) translated
  settings.(direct_complete_sort) settings.(direct_complete_instance)
  settings.(direct_complete_sorts) settings.(direct_complete_instances)
  settings.(direct_complete_guard) settings.(direct_complete_guard_sound);
 direct_complete_sort := settings.(direct_complete_sort);
 direct_complete_instance := settings.(direct_complete_instance);
 direct_complete_sorts := settings.(direct_complete_sorts);
 direct_complete_instances := settings.(direct_complete_instances);
 direct_complete_guard := settings.(direct_complete_guard);
 direct_complete_guard_sound := settings.(direct_complete_guard_sound);
 direct_complete_guard_total := settings.(direct_complete_guard_total)
|}.

Lemma direct_arithmetic_constant_check_complete
 {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
 (settings : direct_complete_settings Σ)
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some settings.(direct_complete_declarations))
 (forward : direct_forward_translation settings) kn d
 (typed : on_constant_decl (lift_typing typing) Σ kn d) :
 direct_constant_view settings.(direct_complete_declarations) settings.(direct_complete_instance)
   (trans_constant_body d) = trans_constant_body d /\
 direct_arithmetic_constant_check settings.(direct_complete_declarations) (template_universes Σ)
   settings.(direct_complete_sort) settings.(direct_complete_instance) settings.(direct_complete_guard)
   Σ.1.(retroknowledge) kn (trans_constant_body d) ↦ Some (trans_constant_body d).
Proof.
 pose (accelerated := arithmetic_complete_settings settings translated).
 destruct (direct_constant_declaration_complete accelerated forward kn d typed) as [view [s computed]].
 change (direct_constant_view settings.(direct_complete_declarations) settings.(direct_complete_instance)
   (trans_constant_body d) = trans_constant_body d) in view.
 split; [exact view|].
 unfold direct_arithmetic_constant_check. eapply hasdef_bind; [exact computed|]. cbn beta iota.
 rewrite view. apply hasdef_ret.
Qed.
