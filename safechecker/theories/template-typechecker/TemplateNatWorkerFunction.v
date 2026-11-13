(* Distributed under the terms of the MIT license. *)
(** Independently typecheck the dependent worker against the canonical Source
    signature used by the equation proof. Typechecking alone authorizes no
    arithmetic shortcut. The complete reference inferrer preserves erasure. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICNatPredicates
 PCUICNatArithmetic PCUICNatChoice
 PCUICNatWorkerSignature PCUICSubstCongr.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectCheck
 TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateConversionFoundations
 TemplateConversionSplitInferred TemplateNatArithmeticValidation TemplateNatBooleanFrameValidation TemplateNatWorkerEquation TemplateNatWorkerConversion.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

Definition arithmetic_raw_worker_positive (ind : inductive) bound zero :=
 arithmetic_raw_call bound zero (Ast.tRel 0).
Definition arithmetic_raw_worker_bound bound :=
 arithmetic_raw_call bound (Ast.tRel 0) (Ast.tRel 1).
Definition arithmetic_raw_worker_type ind bound zero :=
 Ast.tProd arithmetic_raw_binder (arithmetic_raw_nat ind)
  (Ast.tProd arithmetic_proof_binder (arithmetic_raw_worker_positive ind bound zero)
   (Ast.tProd arithmetic_raw_binder (arithmetic_raw_nat ind)
    (Ast.tProd arithmetic_raw_binder (arithmetic_raw_nat ind)
     (Ast.tProd arithmetic_proof_binder (arithmetic_raw_worker_bound bound) (arithmetic_raw_nat ind))))).
Definition arithmetic_worker_function_check declarations universes valid_sort valid_instance
 ind bound zero raw_function :=
 direct_check declarations universes []
  (arithmetic_frame_infer declarations universes valid_sort valid_instance raw_function [])
  (arithmetic_raw_worker_type ind bound zero).

Lemma arithmetic_worker_signature_erasure key bound zero :
 trans (arithmetic_worker_signature key bound zero) =
 arithmetic_raw_worker_type (mkInd key 0) (trans bound) (trans zero).
Proof.
 unfold arithmetic_worker_signature, arithmetic_worker_signature_context,
  arithmetic_worker_positive, arithmetic_worker_bound, arithmetic_raw_worker_type,
  arithmetic_raw_worker_positive, arithmetic_raw_worker_bound, arithmetic_raw_call,
  arithmetic_raw_nat, arithmetic_predicate_call, arithmetic_apply.
 cbn [PCUICEnvironment.it_mkProd_or_LetIn PCUICEnvironment.mkProd_or_LetIn List.fold_left
  trans literal_nat_type PCUICEnvironment.vass vass decl_body decl_type decl_name decl_sort fst snd].
 try rewrite !AstUtils.mkApps_app;reflexivity.
Qed.

Definition arithmetic_raw_worker_step_context ind bound zero : Ast.Env.context :=
 [Ast.Env.vass arithmetic_proof_binder
    (arithmetic_raw_call bound (Ast.tRel 0)
      (Ast.mkApps (Ast.tConstruct ind 1 []) [Ast.tRel 1]));
  Ast.Env.vass arithmetic_binder (arithmetic_raw_nat ind);
  Ast.Env.vass arithmetic_binder (arithmetic_raw_nat ind);
  Ast.Env.vass arithmetic_proof_binder (arithmetic_raw_worker_positive ind bound zero);
  Ast.Env.vass arithmetic_binder (arithmetic_raw_nat ind)].

Lemma arithmetic_worker_step_context_erasure key bound zero :
 trans_local (arithmetic_worker_step_context key bound zero) =
 arithmetic_raw_worker_step_context (mkInd key 0) (trans bound) (trans zero).
Proof.
 unfold arithmetic_worker_step_context, arithmetic_worker_signature_context,
  arithmetic_worker_positive, arithmetic_worker_bound, arithmetic_raw_worker_step_context,
  arithmetic_raw_worker_positive, arithmetic_raw_call, arithmetic_raw_nat,
  arithmetic_predicate_call, arithmetic_apply, PCUICToTemplate.trans_local, PCUICToTemplate.trans_decl.
 cbn [List.map List.tl literal_nat_next trans literal_nat_type PCUICEnvironment.vass vass
  decl_body decl_type decl_name decl_sort fst snd].
 try rewrite !AstUtils.mkApps_app;reflexivity.
Qed.

Lemma arithmetic_worker_application_erasure key bound zero f y hy fuel x hf :
 trans (arithmetic_worker_application (key := key) bound zero f [y;hy;fuel;x;hf]) =
 Ast.mkApps (trans f) [trans y;trans hy;trans fuel;trans x;trans hf].
Proof.
 unfold arithmetic_worker_application, arithmetic_worker_signature_context,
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
 (sprop_valid : wf_sort Σ sSProp) bound zero
 (bound_typed : typing Σ [] bound (arithmetic_predicate_binary_type key))
 (zero_typed : typing Σ [] zero (literal_nat_type key)).

Theorem arithmetic_worker_function_check_correct raw_function :
 exists result,
 arithmetic_worker_function_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (trans bound) (trans zero) raw_function ↦ result /\
 match result with None => True | Some _ =>
  ∥ ∑ f, typing Σ [] f (arithmetic_worker_signature key bound zero) * (trans f = raw_function) ∥ end.
Proof.
 unfold arithmetic_worker_function_check. rewrite <- arithmetic_worker_signature_erasure.
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 eapply direct_check_correct with (Γ := []) (A := arithmetic_worker_signature key bound zero)
  (s := Sort.type1);[exact wfΣ|exact hInj|exact hNorm|exact hComparison|exact environment|exact comparison| |].
 - exact (arithmetic_worker_signature_sorted wfΣ view found sprop_valid bound zero bound_typed zero_typed).
 - exact (arithmetic_frame_infer_correct wfΣ hInj hHeads hNorm hComparison translated
    valid_sort valid_instance sorts instances [] raw_function localenv_nil).
Qed.
Lemma arithmetic_worker_call_arguments_conversion Γ f arguments arguments' :
 wf_local Σ Γ -> typing Σ [] f (arithmetic_worker_signature key bound zero) ->
 conv_subslet (Σ := Σ) Γ arguments arguments' (arithmetic_worker_signature_context key bound zero) ->
 arithmetic_worker_conversion Σ Γ key
  (Ast.subst (List.map trans arguments) 0
    (Ast.mkApps (trans f) [Ast.tRel 4;Ast.tRel 3;Ast.tRel 2;Ast.tRel 1;Ast.tRel 0]))
  (Ast.subst (List.map trans arguments') 0
    (Ast.mkApps (trans f) [Ast.tRel 4;Ast.tRel 3;Ast.tRel 2;Ast.tRel 1;Ast.tRel 0])).
Proof.
 intros local typed related.
 eapply (arithmetic_worker_argument_conversion wfΣ);[exact local| | |exact related].
 - exact (arithmetic_worker_open_application wfΣ view found sprop_valid bound zero
      bound_typed zero_typed f typed).
 - change (trans (arithmetic_worker_application (key := key) bound zero f
      [tRel 4;tRel 3;tRel 2;tRel 1;tRel 0]) =
      Ast.mkApps (trans f) [Ast.tRel 4;Ast.tRel 3;Ast.tRel 2;Ast.tRel 1;Ast.tRel 0]).
   exact (arithmetic_worker_application_erasure key bound zero f _ _ _ _ _).
Qed.

End Correctness.

From MetaRocq.SafeChecker Require Import TemplateNatPredicateFunction.
From MetaRocq.TemplatePCUIC Require Import TemplateNatLiteralInference.
From MetaRocq.Common Require NatLit.

(** A typed descriptor, not an arithmetic certificate: the step/entry equations
    must still be checked separately before a GMP proposal is permitted. *)
Definition arithmetic_worker_signature_check declarations universes (valid_sort : sort -> bool) valid_instance
 ind raw_bound raw_worker :=
 if valid_sort sSProp then
 match template_nat_literal_type declarations ind with
 | None => p_ret None
 | Some _ => direct_bind
   (arithmetic_predicate_function_check declarations universes valid_sort valid_instance ind raw_bound)
   (fun _ => arithmetic_worker_function_check declarations universes valid_sort valid_instance
     ind raw_bound (Ast.tNat ind (NatLit.of_N 0)) raw_worker)
 end else p_ret None.

Definition arithmetic_raw_worker_step_lhs ind raw_worker :=
 Ast.mkApps raw_worker [Ast.tRel 4;Ast.tRel 3;
  Ast.mkApps (Ast.tConstruct ind 1 []) [Ast.tRel 2];Ast.tRel 1;Ast.tRel 0].

(** A candidate RHS must still be tied to the certified decision frame and
    recursive-call schema before deriving a numerical worker contract. *)
Definition arithmetic_worker_step_registration_check declarations universes
 valid_sort valid_instance ind raw_bound raw_worker raw_rhs :=
 direct_bind (arithmetic_worker_signature_check declarations universes valid_sort valid_instance
  ind raw_bound raw_worker) (fun _ =>
 arithmetic_worker_equation_check declarations universes valid_sort valid_instance ind
  (arithmetic_raw_worker_step_context ind raw_bound (Ast.tNat ind (NatLit.of_N 0)))
  (arithmetic_raw_worker_step_lhs ind raw_worker) raw_rhs).

Record arithmetic_worker_signature_witness {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) key raw_bound raw_worker := {
 checked_worker_sprop_valid : wf_sort Σ sSProp;
 checked_worker_bound_function : term;
 checked_worker_function : term;
 checked_worker_bound_typing : typing Σ [] checked_worker_bound_function (arithmetic_predicate_binary_type key);
 checked_worker_bound_erasure : trans checked_worker_bound_function = raw_bound;
 checked_worker_function_typing : typing Σ [] checked_worker_function
   (arithmetic_worker_signature key checked_worker_bound_function (tNat (mkInd key 0) (NatLit.of_N 0)));
 checked_worker_function_erasure : trans checked_worker_function = raw_worker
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

Theorem arithmetic_worker_signature_check_correct raw_bound raw_worker :
 exists result,
 arithmetic_worker_signature_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) raw_bound raw_worker ↦ result /\
 match result with None => True | Some _ =>
  ∥ arithmetic_worker_signature_witness Σ key raw_bound raw_worker ∥ end.
Proof.
 unfold arithmetic_worker_signature_check.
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
 assert (zero_typed : typing Σ [] (tNat (mkInd key 0) (NatLit.of_N 0)) (literal_nat_type key)).
 { exact (type_Nat Σ [] key _ md view localenv_nil found). }
 destruct (arithmetic_worker_function_check_correct wfΣ hInj hHeads hNorm hComparison
  translated valid_sort valid_instance sorts instances view found sprop_valid
  bound (tNat (mkInd key 0) (NatLit.of_N 0)) bound_typed zero_typed raw_worker)
  as [result [executed sound]].
 cbn [trans] in executed. rewrite bound_erased in executed.
 exists result;split;[eapply direct_bind_some;[exact predicate_run|exact executed]|].
 destruct result as [answer|];[|exact I].
 destruct sound as [[worker [typed erased]]]. apply sq.
 exact {| checked_worker_sprop_valid := sprop_valid;checked_worker_bound_function := bound;checked_worker_function := worker;
  checked_worker_bound_typing := bound_typed;checked_worker_bound_erasure := bound_erased;
  checked_worker_function_typing := typed;checked_worker_function_erasure := erased |}.
Qed.
Lemma arithmetic_worker_signature_accepted raw_bound raw_worker answer :
 arithmetic_worker_signature_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) raw_bound raw_worker ↦ Some answer ->
 ∥ arithmetic_worker_signature_witness Σ key raw_bound raw_worker ∥.
Proof.
 intros observed.
 destruct (arithmetic_worker_signature_check_correct raw_bound raw_worker) as [result [executed sound]].
 pose proof (direct_hasdef_unique _ _ _ executed observed) as same.
 destruct result;[exact sound|discriminate].
Qed.

Theorem arithmetic_worker_step_registration_sound raw_bound raw_worker raw_rhs answer :
 arithmetic_worker_step_registration_check declarations (template_universes Σ)
  valid_sort valid_instance (mkInd key 0) raw_bound raw_worker raw_rhs ↦ Some answer ->
 ∥ ∑ descriptor : arithmetic_worker_signature_witness Σ key raw_bound raw_worker,
   ∑ equation : arithmetic_worker_equation_certificate (Σ := Σ) (key := key)
     (arithmetic_raw_worker_step_context (mkInd key 0) raw_bound
       (Ast.tNat (mkInd key 0) (NatLit.of_N 0)))
     (arithmetic_raw_worker_step_lhs (mkInd key 0) raw_worker) raw_rhs,
   checked_worker_context _ _ _ equation = arithmetic_worker_step_context key
     (checked_worker_bound_function Σ key raw_bound raw_worker descriptor) (tNat (mkInd key 0) (NatLit.of_N 0)) ∥.
Proof.
 unfold arithmetic_worker_step_registration_check, direct_bind.
 intros executed;destruct answer.
 destruct (arithmetic_validation_bind_inv _ _ _ executed) as [first [checked rest]].
 destruct first as [accepted|];[|now apply arithmetic_validation_return_inv in rest].
 destruct (arithmetic_worker_signature_accepted _ _ _ checked) as [descriptor].
 assert (zero_typed : typing Σ [] (tNat (mkInd key 0) (NatLit.of_N 0)) (literal_nat_type key))
  by exact (type_Nat Σ [] key _ md view localenv_nil found).
 pose proof (arithmetic_worker_step_context_wf wfΣ view found
   (checked_worker_sprop_valid Σ key raw_bound raw_worker descriptor)
   (checked_worker_bound_function Σ key raw_bound raw_worker descriptor) (tNat (mkInd key 0) (NatLit.of_N 0))
   (checked_worker_bound_typing Σ key raw_bound raw_worker descriptor) zero_typed) as local.
 pose proof (arithmetic_worker_equation_check_sound_in_context wfΣ hInj hHeads hNorm hComparison
   translated valid_sort valid_instance sorts instances view found
   (arithmetic_worker_step_context key (checked_worker_bound_function Σ key raw_bound raw_worker descriptor)
      (tNat (mkInd key 0) (NatLit.of_N 0)))
   (arithmetic_raw_worker_step_lhs (mkInd key 0) raw_worker) raw_rhs local) as sound.
 assert (erased : trans_local (arithmetic_worker_step_context key
    (checked_worker_bound_function Σ key raw_bound raw_worker descriptor) (tNat (mkInd key 0) (NatLit.of_N 0))) =
   arithmetic_raw_worker_step_context (mkInd key 0) raw_bound
    (Ast.tNat (mkInd key 0) (NatLit.of_N 0))).
 { rewrite arithmetic_worker_step_context_erasure.
   now rewrite (checked_worker_bound_erasure Σ key raw_bound raw_worker descriptor). }
 rewrite erased in sound.
 destruct (sound rest) as [[equation same]].
 apply sq;exists descriptor;exists equation;exact same.
Qed.

Lemma arithmetic_worker_step_registration_total raw_bound raw_worker raw_rhs :
 exists result,
 arithmetic_worker_step_registration_check declarations (template_universes Σ)
  valid_sort valid_instance (mkInd key 0) raw_bound raw_worker raw_rhs ↦ result.
Proof.
 unfold arithmetic_worker_step_registration_check.
 destruct (arithmetic_worker_signature_check_correct raw_bound raw_worker)
  as [[accepted|] [executed sound]].
 2:{ exists None;now apply direct_bind_none. }
 destruct (arithmetic_worker_equation_check_total wfΣ hInj hHeads hNorm hComparison
  translated valid_sort valid_instance sorts instances view found
  (arithmetic_raw_worker_step_context (mkInd key 0) raw_bound
    (Ast.tNat (mkInd key 0) (NatLit.of_N 0)))
  (arithmetic_raw_worker_step_lhs (mkInd key 0) raw_worker) raw_rhs) as [result computed].
 exists result;eapply direct_bind_some;[exact executed|exact computed].
Qed.

Theorem arithmetic_worker_registered_step_instances raw_bound raw_worker raw_rhs answer :
 arithmetic_worker_step_registration_check declarations (template_universes Σ)
  valid_sort valid_instance (mkInd key 0) raw_bound raw_worker raw_rhs ↦ Some answer ->
 ∥ ∑ descriptor : arithmetic_worker_signature_witness Σ key raw_bound raw_worker,
  let bound := checked_worker_bound_function Σ key raw_bound raw_worker descriptor in
  forall Γ y hy fuel x hf,
  wf_local Σ Γ -> typing Σ Γ y (literal_nat_type key) ->
  typing Σ Γ hy (arithmetic_predicate_call key bound
    (tNat (mkInd key 0) (NatLit.of_N 0)) y) ->
  typing Σ Γ fuel (literal_nat_type key) -> typing Σ Γ x (literal_nat_type key) ->
  typing Σ Γ hf (arithmetic_predicate_call key bound x (literal_nat_next key fuel)) ->
  arithmetic_worker_conversion Σ Γ key
   (Ast.subst (map trans [hf;x;fuel;hy;y]) 0 (arithmetic_raw_worker_step_lhs (mkInd key 0) raw_worker))
   (Ast.subst (map trans [hf;x;fuel;hy;y]) 0 raw_rhs) ∥.
Proof.
 intros executed.
 destruct (arithmetic_worker_step_registration_sound _ _ _ _ executed)
  as [[descriptor [equation same]]].
 pose proof (arithmetic_worker_certificate_at_context _ _ _ equation same) as open_equation.
 apply sq;exists descriptor;cbn zeta.
 intros Γ y hy fuel x hf local ty thy tf tx thf.
 pose proof (checked_worker_bound_typing Σ key raw_bound raw_worker descriptor) as bound_typed.
 assert (zero_typed : typing Σ [] (tNat (mkInd key 0) (NatLit.of_N 0)) (literal_nat_type key))
  by exact (type_Nat Σ [] key _ md view localenv_nil found).
 eapply (arithmetic_worker_conversion_substitution wfΣ);[exact local| |exact open_equation].
 eapply arithmetic_worker_step_arguments;eassumption.
Qed.

End Descriptor.
