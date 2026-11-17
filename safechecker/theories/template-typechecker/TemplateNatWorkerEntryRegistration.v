From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)
(** Finite registration data is untrusted syntax. The reference runner checks
    the dependencies, comparison, both frame cases, dependent arguments and
    generic worker equation. Acceptance is not yet a numerical worker law. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree PCUICSubstitution PCUICWeakeningTyp PCUICLiftSubst PCUICClosed PCUICClosedTyp
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICNatWorkerSignature
 PCUICNatWorkerBound PCUICNatWorkerEntry PCUICNatPredicates PCUICNatArithmetic PCUICNatChoice PCUICNatBoolean PCUICNatBooleanFrame PCUICSubslet.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateNatBooleanType.
From MetaRocq.SafeChecker Require Import TemplateNatWorkerBinaryFunction TemplateConversion TemplateDirectCheck
 TemplateNatArithmeticValidation TemplateNatWorkerDependencies TemplateNatWorkerFunction
 TemplateNatWorkerEquation TemplateNatBooleanValidation TemplateNatBooleanFrameValidation
 TemplateNatFrameArguments TemplateNatWorkerConversion TemplateNatWorkerBranch TemplateNatWorkerPositive TemplateNatWorkerRegistration TemplateNatWorkerEntry TemplateNatBinaryFunction.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

(** Entry functions are checked independently from their recursive worker.
    This certificate alone is not a production arithmetic shortcut. *)
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Record arithmetic_worker_entry_input := {
 entry_registration : arithmetic_worker_registration_input;
 entry_initial_map : Ast.term;
 entry_function : Ast.term
}.
Definition arithmetic_entry_condition ind (r : arithmetic_worker_registration_input) :=
 arithmetic_raw_call r.(registration_bound) (Ast.tNat ind (NatLit.of_N 0)) (Ast.tRel 0).
Definition arithmetic_entry_positive ind (e : arithmetic_worker_entry_input) :=
 let r := e.(entry_registration) in
 Ast.tLambda arithmetic_proof_binder (arithmetic_entry_condition ind r)
  (Ast.mkApps (TemplateSyntaxSharing.shared_lift0 1 r.(registration_worker))
    [Ast.tRel 1;Ast.tRel 0;arithmetic_raw_next ind (Ast.tRel 2);Ast.tRel 2;
     Ast.mkApps (TemplateSyntaxSharing.shared_lift0 1 e.(entry_initial_map)) [Ast.tRel 2]]).
Definition arithmetic_entry_negative ind (e : arithmetic_worker_entry_input) :=
 let r := e.(entry_registration) in
 Ast.tLambda arithmetic_proof_binder
  (Ast.mkApps r.(registration_negate) [arithmetic_entry_condition ind r])
  (if r.(registration_quotient) then Ast.tNat ind (NatLit.of_N 0) else Ast.tRel 2).
Definition arithmetic_entry_arguments ind (e : arithmetic_worker_entry_input) :=
 let r := e.(entry_registration) in
 [arithmetic_entry_condition ind r;
  arithmetic_raw_call r.(registration_comparison) (Ast.tNat ind (NatLit.of_N 1)) (Ast.tRel 0);
  arithmetic_raw_call r.(registration_map_yes) (Ast.tNat ind (NatLit.of_N 1)) (Ast.tRel 0);
  arithmetic_raw_call r.(registration_map_no) (Ast.tNat ind (NatLit.of_N 1)) (Ast.tRel 0);
  arithmetic_entry_positive ind e;arithmetic_entry_negative ind e].
Definition arithmetic_entry_rhs ind e :=
 TemplateSyntaxSharing.shared_subst (List.rev (arithmetic_entry_arguments ind e)) 0
  e.(entry_registration).(registration_frame).
Definition arithmetic_worker_entry_check declarations universes valid_sort valid_instance ind boolean e :=
 let r := e.(entry_registration) in
 direct_bind (arithmetic_worker_registration_check declarations universes valid_sort valid_instance ind boolean r) (fun _ =>
 direct_bind (arithmetic_initial_bound_check declarations universes valid_sort valid_instance ind
   r.(registration_bound) e.(entry_initial_map)) (fun _ =>
 direct_bind (arithmetic_worker_binary_function_check declarations universes valid_sort valid_instance ind
   e.(entry_function)) (fun _ =>
 direct_bind (arithmetic_frame_arguments_check declarations universes valid_sort valid_instance ind boolean
   r.(registration_negate) r.(registration_positive) r.(registration_negative)
   (arithmetic_raw_context ind) (arithmetic_entry_arguments ind e)) (fun _ =>
 arithmetic_worker_equation_check declarations universes valid_sort valid_instance ind (arithmetic_raw_context ind)
  (arithmetic_raw_call e.(entry_function) (Ast.tRel 1) (Ast.tRel 0)) (arithmetic_entry_rhs ind e))))).
Definition arithmetic_entry_source_bound {cf : checker_flags} {gc : GuardChecker}
 {Σ key boolean r} (certificate : arithmetic_worker_registration_certificate Σ key boolean r) :=
 checked_worker_bound_function Σ key _ _ (recursive_signature Σ key _ _ _ _ _ _
   (registered_dependencies _ _ _ _ certificate)).
Record arithmetic_worker_entry_certificate {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) key boolean (e : arithmetic_worker_entry_input) := {
 entry_registered_worker : arithmetic_worker_registration_certificate Σ key boolean e.(entry_registration);
 entry_source_initial : term;
 entry_initial_typed : typing Σ [] entry_source_initial
   (arithmetic_worker_initial_type key (arithmetic_entry_source_bound entry_registered_worker));
 entry_initial_erased : trans entry_source_initial = e.(entry_initial_map);
 entry_source_function : term;
 entry_function_typed : typing Σ [] entry_source_function (arithmetic_binary_type key);
 entry_function_erased : trans entry_source_function = e.(entry_function);
 entry_source_arguments : list term;
 entry_arguments_typed : subslet Σ (arithmetic_two_context key) (List.rev entry_source_arguments)
   (arithmetic_boolean_frame_context key boolean
    (checked_frame_negate _ _ _ _ (registered_frame_body _ _ _ _ entry_registered_worker))
    (checked_frame_positive _ _ _ _ (registered_frame_body _ _ _ _ entry_registered_worker))
    (checked_frame_negative _ _ _ _ (registered_frame_body _ _ _ _ entry_registered_worker)));
 entry_arguments_erased : map trans entry_source_arguments = arithmetic_entry_arguments (mkInd key 0) e;
 entry_equation : arithmetic_worker_equation_certificate (Σ := Σ) (key := key)
   (arithmetic_raw_context (mkInd key 0))
   (arithmetic_raw_call e.(entry_function) (Ast.tRel 1) (Ast.tRel 0))
   (arithmetic_entry_rhs (mkInd key 0) e);
 entry_equation_context : checked_worker_context _ _ _ entry_equation = arithmetic_two_context key
}.
Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 {boolean bmd} (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd))
 (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Theorem arithmetic_worker_entry_check_sound e :
 arithmetic_worker_entry_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) e ↦ Some tt ->
 ∥ arithmetic_worker_entry_certificate Σ key boolean e ∥.
Proof.
 unfold arithmetic_worker_entry_check,direct_bind;cbn zeta;intros executed.
 destruct (arithmetic_validation_bind_inv _ _ _ executed) as [[ok|] [registered rest]];
  [destruct ok|apply arithmetic_validation_return_inv in rest;discriminate].
 destruct (arithmetic_worker_registration_sound wfΣ hInj hHeads hNorm hComparison
   translated view found bview bfound valid_sort valid_instance sorts instances _ registered)
   as [certificate].
 destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[ok|] [initial_run rest2]];
  [destruct ok|apply arithmetic_validation_return_inv in rest2;discriminate].
 set (descriptor := recursive_signature Σ key _ _ _ _ _ _ (registered_dependencies _ _ _ _ certificate)).
 set (bound := arithmetic_entry_source_bound certificate).
 assert (bound_typed : typing Σ [] bound (arithmetic_predicate_binary_type key))
   by exact (checked_worker_bound_typing Σ key _ _ descriptor).
 assert (bound_erased : trans bound = e.(entry_registration).(registration_bound))
   by exact (checked_worker_bound_erasure Σ key _ _ descriptor).
 assert (initial_correct : exists result,
   arithmetic_initial_bound_check declarations (template_universes Σ) valid_sort valid_instance
    (mkInd key 0) (trans bound) e.(entry_initial_map) ↦ result /\
   match result with None => True | Some _ =>
    ∥ ∑ mapper, typing Σ [] mapper (arithmetic_worker_initial_type key bound) *
      (trans mapper = e.(entry_initial_map)) ∥ end).
 { eapply arithmetic_initial_bound_check_correct; eassumption ||
   exact (checked_worker_sprop_valid Σ key _ _ descriptor). }
 destruct initial_correct as [initial_result [initial_execution initial_sound]].
 rewrite <- bound_erased in initial_run.
 pose proof (direct_hasdef_unique _ _ _ initial_execution initial_run) as same;subst initial_result.
 destruct initial_sound as [[initial [initial_typed initial_erased]]].
 destruct (arithmetic_validation_bind_inv _ _ _ rest2) as [[ok|] [function_run rest3]];
  [destruct ok|apply arithmetic_validation_return_inv in rest3;discriminate].
 destruct (arithmetic_worker_binary_function_check_correct wfΣ hInj hHeads hNorm hComparison
   translated view found valid_sort valid_instance sorts instances e.(entry_function))
   as [function_result [function_execution function_sound]].
 pose proof (direct_hasdef_unique _ _ _ function_execution function_run) as same;subst function_result.
 destruct function_sound as [[function [function_typed function_erased]]].
 destruct (arithmetic_validation_bind_inv _ _ _ rest3) as [[ok|] [arguments_run equation_run]];
  [destruct ok|apply arithmetic_validation_return_inv in equation_run;discriminate].
 pose proof (arithmetic_two_context_wf view found) as local.
 destruct (arithmetic_frame_arguments_check_correct wfΣ hInj hHeads hNorm hComparison
   translated valid_sort valid_instance sorts instances _ _ _ _
   (registered_frame_body _ _ _ _ certificate) (arithmetic_two_context key)
   (arithmetic_entry_arguments (mkInd key 0) e) local) as [arguments_result [arguments_execution arguments_sound]].
 rewrite arithmetic_context_erasure in arguments_execution.
 pose proof (direct_hasdef_unique _ _ _ arguments_execution arguments_run) as same;subst arguments_result.
 destruct arguments_sound as [[arguments [arguments_typed arguments_erased]]].
 rewrite <- arithmetic_context_erasure in equation_run.
 destruct (arithmetic_worker_equation_check_sound_in_context wfΣ hInj hHeads hNorm hComparison
   translated valid_sort valid_instance sorts instances view found (arithmetic_two_context key)
   _ _ local equation_run) as [[equation same_context]].
 destruct equation as [actual_context left right context_wf context_erased typed_left typed_right
   left_erased right_erased converted].
 cbn in same_context;subst actual_context.
 pose (pinned := {| checked_worker_context := arithmetic_two_context key;
   checked_worker_left := left;checked_worker_right := right;
   checked_worker_context_wf := local;checked_worker_context_erasure := arithmetic_context_erasure key;
   checked_worker_left_typed := typed_left;checked_worker_right_typed := typed_right;
   checked_worker_left_erasure := left_erased;checked_worker_right_erasure := right_erased;
   checked_worker_equation := converted |}).
 apply sq;refine {| entry_registered_worker := certificate;entry_source_initial := initial;
   entry_initial_typed := initial_typed;entry_initial_erased := initial_erased;
   entry_source_function := function;entry_function_typed := function_typed;entry_function_erased := function_erased;
   entry_source_arguments := arguments;entry_arguments_typed := arguments_typed;
   entry_arguments_erased := arguments_erased;entry_equation := pinned;entry_equation_context := eq_refl |}.
Qed.
Theorem arithmetic_worker_entry_check_total e :
 exists result, arithmetic_worker_entry_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) e ↦ result.
Proof.
 unfold arithmetic_worker_entry_check;cbn zeta.
 destruct (arithmetic_worker_registration_total wfΣ hInj hHeads hNorm hComparison
   translated view found bview bfound valid_sort valid_instance sorts instances e.(entry_registration))
   as [[ok|] registered];[destruct ok|exists None;now apply direct_bind_none].
 destruct (arithmetic_worker_registration_sound wfΣ hInj hHeads hNorm hComparison
   translated view found bview bfound valid_sort valid_instance sorts instances _ registered)
   as [certificate].
 set (descriptor := recursive_signature Σ key _ _ _ _ _ _ (registered_dependencies _ _ _ _ certificate)).
 set (bound := arithmetic_entry_source_bound certificate).
 assert (bound_typed : typing Σ [] bound (arithmetic_predicate_binary_type key))
   by exact (checked_worker_bound_typing Σ key _ _ descriptor).
 assert (bound_erased : trans bound = e.(entry_registration).(registration_bound))
   by exact (checked_worker_bound_erasure Σ key _ _ descriptor).
 assert (initial_correct : exists result,
   arithmetic_initial_bound_check declarations (template_universes Σ) valid_sort valid_instance
    (mkInd key 0) (trans bound) e.(entry_initial_map) ↦ result /\
   match result with None => True | Some _ =>
    ∥ ∑ mapper, typing Σ [] mapper (arithmetic_worker_initial_type key bound) *
      (trans mapper = e.(entry_initial_map)) ∥ end).
 { eapply arithmetic_initial_bound_check_correct; eassumption ||
   exact (checked_worker_sprop_valid Σ key _ _ descriptor). }
 destruct initial_correct as [[ok|] [initial_run initial_sound]];
 rewrite bound_erased in initial_run;
 [destruct ok|exists None;eapply direct_bind_some;[exact registered|now apply direct_bind_none]].
 destruct (arithmetic_worker_binary_function_check_correct wfΣ hInj hHeads hNorm hComparison
   translated view found valid_sort valid_instance sorts instances e.(entry_function))
   as [[ok|] [function_run function_sound]];
 [destruct ok|exists None;eapply direct_bind_some;[exact registered|];
  eapply direct_bind_some;[exact initial_run|now apply direct_bind_none]].
 pose proof (arithmetic_two_context_wf view found) as local.
 destruct (arithmetic_frame_arguments_check_correct wfΣ hInj hHeads hNorm hComparison
   translated valid_sort valid_instance sorts instances _ _ _ _
   (registered_frame_body _ _ _ _ certificate) (arithmetic_two_context key)
   (arithmetic_entry_arguments (mkInd key 0) e) local)
   as [[ok|] [arguments_run arguments_sound]];
 rewrite arithmetic_context_erasure in arguments_run;
 [destruct ok|exists None;eapply direct_bind_some;[exact registered|];
  eapply direct_bind_some;[exact initial_run|];eapply direct_bind_some;[exact function_run|now apply direct_bind_none]].
 destruct (arithmetic_worker_equation_check_total wfΣ hInj hHeads hNorm hComparison
   translated valid_sort valid_instance sorts instances view found (arithmetic_raw_context (mkInd key 0))
   (arithmetic_raw_call e.(entry_function) (Ast.tRel 1) (Ast.tRel 0))
   (arithmetic_entry_rhs (mkInd key 0) e)) as [result equation_run].
 exists result;eapply direct_bind_some;[exact registered|];
 eapply direct_bind_some;[exact initial_run|];eapply direct_bind_some;[exact function_run|];
 eapply direct_bind_some;[exact arguments_run|exact equation_run].
Qed.
End Correctness.
