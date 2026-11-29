From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)
(** Register the actual public remainder wrapper through checked zero and
    successor equations, dependent frame arguments and its core entry. *)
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
 TemplateNatFrameArguments TemplateNatWorkerConversion TemplateNatWorkerBranch TemplateNatWorkerPositive TemplateNatWorkerRegistration TemplateNatWorkerEntry TemplateNatBinaryFunction TemplateNatWorkerEntryRegistration.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

(** The public remainder wrapper has a zero shortcut and a comparison
    shortcut before entering the independently validated remainder worker. *)
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Definition arithmetic_mod_condition ind e :=
 arithmetic_raw_call e.(entry_registration).(registration_order)
  (Ast.tRel 0) (arithmetic_raw_next ind (Ast.tRel 1)).
Definition arithmetic_mod_arguments ind e :=
 let r := e.(entry_registration) in
 let n := arithmetic_raw_next ind (Ast.tRel 1) in
 [arithmetic_mod_condition ind e;
  arithmetic_raw_call r.(registration_comparison) (Ast.tRel 0) n;
  arithmetic_raw_call r.(registration_map_yes) (Ast.tRel 0) n;
  arithmetic_raw_call r.(registration_map_no) (Ast.tRel 0) n;
  Ast.tLambda arithmetic_proof_binder (arithmetic_mod_condition ind e)
   (arithmetic_raw_call (TemplateSyntaxSharing.shared_lift0 1 e.(entry_function))
     (arithmetic_raw_next ind (Ast.tRel 2)) (Ast.tRel 1));
  Ast.tLambda arithmetic_proof_binder
   (Ast.mkApps r.(registration_negate) [arithmetic_mod_condition ind e])
   (arithmetic_raw_next ind (Ast.tRel 2))].
Definition arithmetic_mod_rhs ind e :=
 TemplateSyntaxSharing.shared_subst (List.rev (arithmetic_mod_arguments ind e)) 0
  e.(entry_registration).(registration_frame).
Definition arithmetic_mod_left ind function (successor : bool) :=
 arithmetic_raw_call function
  (if successor then arithmetic_raw_next ind (Ast.tRel 1) else Ast.tNat ind (NatLit.of_N 0))
  (Ast.tRel 0).
Definition arithmetic_mod_check declarations universes valid_sort valid_instance ind boolean e function :=
 let r := e.(entry_registration) in
 direct_bind (arithmetic_worker_entry_check declarations universes valid_sort valid_instance ind boolean e) (fun _ =>
 direct_bind (arithmetic_worker_binary_function_check declarations universes valid_sort valid_instance ind function) (fun _ =>
 direct_bind (arithmetic_frame_arguments_check declarations universes valid_sort valid_instance ind boolean
  r.(registration_negate) r.(registration_positive) r.(registration_negative)
  (arithmetic_raw_context ind) (arithmetic_mod_arguments ind e)) (fun _ =>
 direct_bind (arithmetic_worker_equation_check declarations universes valid_sort valid_instance ind
  (arithmetic_raw_context ind) (arithmetic_mod_left ind function false) (Ast.tNat ind (NatLit.of_N 0))) (fun _ =>
 arithmetic_worker_equation_check declarations universes valid_sort valid_instance ind
  (arithmetic_raw_context ind) (arithmetic_mod_left ind function true) (arithmetic_mod_rhs ind e))))).
Record arithmetic_mod_certificate {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) key boolean e function := {
 mod_core_certificate : arithmetic_worker_entry_certificate Σ key boolean e;
 mod_source_function : term;
 mod_function_typed : typing Σ [] mod_source_function (arithmetic_binary_type key);
 mod_function_erased : trans mod_source_function = function;
 mod_source_arguments : list term;
 mod_arguments_typed : subslet Σ (arithmetic_two_context key) (List.rev mod_source_arguments)
  (arithmetic_boolean_frame_context key boolean
   (checked_frame_negate _ _ _ _ (registered_frame_body _ _ _ _ (entry_registered_worker _ _ _ _ mod_core_certificate)))
   (checked_frame_positive _ _ _ _ (registered_frame_body _ _ _ _ (entry_registered_worker _ _ _ _ mod_core_certificate)))
   (checked_frame_negative _ _ _ _ (registered_frame_body _ _ _ _ (entry_registered_worker _ _ _ _ mod_core_certificate))));
 mod_arguments_erased : map trans mod_source_arguments = arithmetic_mod_arguments (mkInd key 0) e;
 mod_zero_equation : arithmetic_worker_conversion Σ (arithmetic_two_context key) key
  (arithmetic_mod_left (mkInd key 0) function false) (Ast.tNat (mkInd key 0) (NatLit.of_N 0));
 mod_successor_equation : arithmetic_worker_conversion Σ (arithmetic_two_context key) key
  (arithmetic_mod_left (mkInd key 0) function true) (arithmetic_mod_rhs (mkInd key 0) e)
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

Lemma arithmetic_mod_equation_accepted lhs rhs :
 arithmetic_worker_equation_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (arithmetic_raw_context (mkInd key 0)) lhs rhs ↦ Some tt ->
 arithmetic_worker_conversion Σ (arithmetic_two_context key) key lhs rhs.
Proof.
 rewrite <- arithmetic_context_erasure;intros run.
 destruct (arithmetic_worker_equation_check_sound_in_context wfΣ hInj hHeads hNorm hComparison
  translated valid_sort valid_instance sorts instances view found (arithmetic_two_context key)
  _ _ (arithmetic_two_context_wf view found) run) as [[certificate pinned]].
 exact (arithmetic_worker_certificate_at_context _ _ _ certificate pinned).
Qed.
Theorem arithmetic_mod_check_sound e function :
 arithmetic_mod_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) e function ↦ Some tt ->
 ∥ arithmetic_mod_certificate Σ key boolean e function ∥.
Proof.
 unfold arithmetic_mod_check,direct_bind;cbn zeta;intros run.
 destruct (arithmetic_validation_bind_inv _ _ _ run) as [[ok|] [core_run rest]];
  [destruct ok|apply arithmetic_validation_return_inv in rest;discriminate].
 destruct (arithmetic_worker_entry_check_sound wfΣ hInj hHeads hNorm hComparison translated
  view found bview bfound valid_sort valid_instance sorts instances _ core_run) as [core].
 destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[ok|] [function_run rest2]];
  [destruct ok|apply arithmetic_validation_return_inv in rest2;discriminate].
 destruct (arithmetic_worker_binary_function_check_correct wfΣ hInj hHeads hNorm hComparison translated
  view found valid_sort valid_instance sorts instances function) as [answer [execution accepted]].
 pose proof (direct_hasdef_unique _ _ _ execution function_run) as same;subst answer.
 destruct accepted as [[source [typed erased]]].
 destruct (arithmetic_validation_bind_inv _ _ _ rest2) as [[ok|] [arguments_run rest3]];
  [destruct ok|apply arithmetic_validation_return_inv in rest3;discriminate].
 destruct (arithmetic_frame_arguments_check_correct wfΣ hInj hHeads hNorm hComparison translated
  valid_sort valid_instance sorts instances _ _ _ _
  (registered_frame_body _ _ _ _ (entry_registered_worker _ _ _ _ core))
  (arithmetic_two_context key) (arithmetic_mod_arguments (mkInd key 0) e)
  (arithmetic_two_context_wf view found)) as [answer [args_execution args_accepted]].
 rewrite arithmetic_context_erasure in args_execution.
 pose proof (direct_hasdef_unique _ _ _ args_execution arguments_run) as same;subst answer.
 destruct args_accepted as [[arguments [arguments_typed arguments_erased]]].
 destruct (arithmetic_validation_bind_inv _ _ _ rest3) as [[ok|] [zero_run step_run]];
  [destruct ok|apply arithmetic_validation_return_inv in step_run;discriminate].
 apply sq;refine {| mod_core_certificate := core; mod_source_function := source;
  mod_function_typed := typed;mod_function_erased := erased;
  mod_source_arguments := arguments;mod_arguments_typed := arguments_typed;
  mod_arguments_erased := arguments_erased |}.
 - exact (arithmetic_mod_equation_accepted _ _ zero_run).
 - exact (arithmetic_mod_equation_accepted _ _ step_run).
Qed.
Theorem arithmetic_mod_check_total e function :
 exists result,arithmetic_mod_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) e function ↦ result.
Proof.
 destruct (arithmetic_worker_entry_check_total wfΣ hInj hHeads hNorm hComparison translated
  view found bview bfound valid_sort valid_instance sorts instances e) as [[ok|] core_run].
 2:{ exists None;unfold arithmetic_mod_check;now apply direct_bind_none. }
 destruct ok.
 destruct (arithmetic_worker_entry_check_sound wfΣ hInj hHeads hNorm hComparison translated
  view found bview bfound valid_sort valid_instance sorts instances _ core_run) as [core].
 destruct (arithmetic_worker_binary_function_check_correct wfΣ hInj hHeads hNorm hComparison translated
  view found valid_sort valid_instance sorts instances function) as [[ok'|] [function_run accepted]].
 2:{ exists None;unfold arithmetic_mod_check;eapply direct_bind_some;[exact core_run|now apply direct_bind_none]. }
 destruct (arithmetic_frame_arguments_check_correct wfΣ hInj hHeads hNorm hComparison translated
  valid_sort valid_instance sorts instances _ _ _ _
  (registered_frame_body _ _ _ _ (entry_registered_worker _ _ _ _ core))
  (arithmetic_two_context key) (arithmetic_mod_arguments (mkInd key 0) e)
  (arithmetic_two_context_wf view found)) as [[args|] [arguments_run accepted']];
 rewrite arithmetic_context_erasure in arguments_run.
 2:{ exists None;unfold arithmetic_mod_check;eapply direct_bind_some;[exact core_run|];
  eapply direct_bind_some;[exact function_run|now apply direct_bind_none]. }
 destruct (arithmetic_worker_equation_check_total wfΣ hInj hHeads hNorm hComparison translated
  valid_sort valid_instance sorts instances view found (arithmetic_raw_context (mkInd key 0))
  (arithmetic_mod_left (mkInd key 0) function false) (Ast.tNat (mkInd key 0) (NatLit.of_N 0)))
  as [[zero|] zero_run].
 2:{ exists None;unfold arithmetic_mod_check;eapply direct_bind_some;[exact core_run|];
  eapply direct_bind_some;[exact function_run|];eapply direct_bind_some;[exact arguments_run|now apply direct_bind_none]. }
 destruct (arithmetic_worker_equation_check_total wfΣ hInj hHeads hNorm hComparison translated
  valid_sort valid_instance sorts instances view found (arithmetic_raw_context (mkInd key 0))
  (arithmetic_mod_left (mkInd key 0) function true) (arithmetic_mod_rhs (mkInd key 0) e)) as [result step_run].
 exists result;unfold arithmetic_mod_check;eapply direct_bind_some;[exact core_run|];
 eapply direct_bind_some;[exact function_run|];eapply direct_bind_some;[exact arguments_run|];
 eapply direct_bind_some;[exact zero_run|exact step_run].
Qed.
End Correctness.
