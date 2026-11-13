(* Distributed under the terms of the MIT license. *)
(** Compare proposition codes, not proofs inhabiting them. A successful frozen
    reference check can reconcile a worker's actual branch domain with the
    independently typed canonical predicate. Both endpoints are checked at
    [SProp], whose own sort is [Type1]; proof irrelevance is not used to accept
    this code equation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICNormalInjectivity PCUICAnnotatedCumulTyping PCUICConversionChain
 PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalComparisonInduction.
Import TypingCertificates.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectCheck
 TemplateConversionTwoContexts TemplateConversionSplitTotality TemplateConversionVerdicts
 TemplateDirectConversionModel TemplateNatArithmeticValidation
 TemplateNatBooleanFrameValidation.
From Partial Require Import Partial.
Local Open Scope type_scope.

Definition arithmetic_worker_codes_check declarations universes
 (valid_sort : sort -> bool) valid_instance context lhs rhs :=
 if valid_sort sSProp then
 direct_bind (direct_check declarations universes context
   (arithmetic_frame_infer declarations universes valid_sort valid_instance lhs context)
   (Ast.tSort sSProp)) (fun _ =>
 direct_bind (direct_check declarations universes context
   (arithmetic_frame_infer declarations universes valid_sort valid_instance rhs context)
   (Ast.tSort sSProp)) (fun _ =>
 direct_bind (isconv_template_split declarations universes context (Ast.tSort sSProp)
   Sort.type1 lhs rhs) (fun answer => p_ret (if answer then Some tt else None))))
 else p_ret None.

Section Codes.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations} (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (valid_sort : sort -> bool) valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Lemma arithmetic_worker_code_check Γ raw : wf_local Σ Γ -> wf_sort Σ sSProp ->
 exists answer, direct_check declarations (template_universes Σ) (trans_local Γ)
  (arithmetic_frame_infer declarations (template_universes Σ) valid_sort valid_instance raw (trans_local Γ))
  (Ast.tSort sSProp) ↦ answer /\
 (answer = Some tt -> ∥∑ code, typing Σ Γ code (tSort sSProp) * (trans code = raw)∥).
Proof.
 intros local sprop.
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 assert (sorted : typing Σ Γ (tSort sSProp) (tSort Sort.type1)).
 { exact (type_Sort Σ Γ sSProp local sprop). }
 assert (checked : exists answer, direct_check declarations (template_universes Σ) (trans_local Γ)
   (arithmetic_frame_infer declarations (template_universes Σ) valid_sort valid_instance raw (trans_local Γ))
   (Ast.tSort sSProp) ↦ answer /\
   match answer with
   | Some _ => ∥∑ code, typing Σ Γ code (tSort sSProp) * (trans code = raw)∥
   | None => True end).
 { eapply direct_check_correct with (Γ := Γ) (A := tSort sSProp) (s := Sort.type1);try eassumption.
   exact (arithmetic_frame_infer_correct wfΣ hInj hHeads hNorm hComparison
    translated valid_sort valid_instance sorts instances Γ raw local). }
 destruct checked as [answer [run sound]]. exists answer;split;[exact run|].
 intros ->;exact sound.
Qed.

Lemma arithmetic_worker_code_accepted Γ raw answer :
 wf_local Σ Γ -> wf_sort Σ sSProp ->
 direct_check declarations (template_universes Σ) (trans_local Γ)
  (arithmetic_frame_infer declarations (template_universes Σ) valid_sort valid_instance raw (trans_local Γ))
  (Ast.tSort sSProp) ↦ Some answer ->
 ∥∑ code, typing Σ Γ code (tSort sSProp) * (trans code = raw)∥.
Proof.
 intros local sorted observed;destruct answer.
 destruct (arithmetic_worker_code_check Γ raw local sorted) as [result [run sound]].
 assert (same : result = Some tt) by exact (direct_hasdef_unique _ _ _ run observed).
 now apply sound.
Qed.

Record arithmetic_worker_codes_certificate Γ lhs rhs := {
 checked_worker_code_left : term;
 checked_worker_code_right : term;
 checked_worker_code_left_typed : typing Σ Γ checked_worker_code_left (tSort sSProp);
 checked_worker_code_right_typed : typing Σ Γ checked_worker_code_right (tSort sSProp);
 checked_worker_code_erasures : trans checked_worker_code_left = lhs /\ trans checked_worker_code_right = rhs;
 checked_worker_code_equation : convSpec0 typing Σ Γ checked_worker_code_left checked_worker_code_right (tSort sSProp)
}.

Theorem arithmetic_worker_codes_check_sound Γ lhs rhs : wf_local Σ Γ ->
 arithmetic_worker_codes_check declarations (template_universes Σ) valid_sort valid_instance
  (trans_local Γ) lhs rhs ↦ Some tt ->
 ∥arithmetic_worker_codes_certificate Γ lhs rhs∥.
Proof.
 intros local observed;unfold arithmetic_worker_codes_check in observed.
 destruct (valid_sort sSProp) eqn:enabled;[|apply arithmetic_validation_return_inv in observed;discriminate].
 pose proof ((proj1 (sorts _)) enabled) as sprop.
 unfold direct_bind in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[result|] [lrun rest]];
  [|apply arithmetic_validation_return_inv in rest;discriminate].
 destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[result'|] [rrun rest']];
  [|apply arithmetic_validation_return_inv in rest';discriminate].
 destruct (arithmetic_validation_bind_inv _ _ _ rest') as [[answer|] [computed returned]];
  [|apply arithmetic_validation_return_inv in returned;discriminate].
 apply arithmetic_validation_return_inv in returned;destruct answer;[|discriminate].
 destruct (arithmetic_worker_code_accepted Γ lhs result local sprop lrun) as [recovered_left].
 destruct recovered_left as [left [left_typed left_erased]].
 destruct (arithmetic_worker_code_accepted Γ rhs result' local sprop rrun) as [recovered_right].
 destruct recovered_right as [right [right_typed right_erased]].
 assert (sorted : typing Σ Γ (tSort sSProp) (tSort Sort.type1)) by exact (type_Sort Σ Γ sSProp local sprop).
 destruct (isconv_template_split_total wfΣ hInj hHeads hNorm hComparison translated
  (sq left_typed) (sq right_typed) (sq sorted)) as [bit [run agreement]].
 rewrite left_erased,right_erased in run.
 assert (same : bit = true).
 { pose proof (direct_hasdef_unique _ _ _ run computed) as equal;now injection equal. }
 destruct (proj1 agreement same) as [equation].
 apply sq;exact {| checked_worker_code_left_typed := left_typed;
  checked_worker_code_right_typed := right_typed;
  checked_worker_code_erasures := conj left_erased right_erased;
  checked_worker_code_equation := equation |}.
Qed.

Theorem arithmetic_worker_codes_check_total Γ lhs rhs : wf_local Σ Γ ->
 exists result, arithmetic_worker_codes_check declarations (template_universes Σ)
 valid_sort valid_instance (trans_local Γ) lhs rhs ↦ result.
Proof.
 intros local;unfold arithmetic_worker_codes_check.
 destruct (valid_sort sSProp) eqn:enabled;[|exists None;apply hasdef_ret].
 pose proof ((proj1 (sorts _)) enabled) as sprop.
 destruct (arithmetic_worker_code_check Γ lhs local sprop) as [[l|] [lrun lsound]];
  [|exists None;apply direct_bind_none;exact lrun].
 destruct (arithmetic_worker_code_check Γ rhs local sprop) as [[r|] [rrun rsound]].
 - destruct l,r.
   destruct (lsound eq_refl) as [recovered_left].
   destruct recovered_left as [left [left_typed left_erased]].
   destruct (rsound eq_refl) as [recovered_right].
   destruct recovered_right as [right [right_typed right_erased]].
   assert (sorted : typing Σ Γ (tSort sSProp) (tSort Sort.type1)) by exact (type_Sort Σ Γ sSProp local sprop).
   destruct (isconv_template_split_total wfΣ hInj hHeads hNorm hComparison translated
    (sq left_typed) (sq right_typed) (sq sorted)) as [bit [run agreement]].
   rewrite left_erased,right_erased in run.
   exists (if bit then Some tt else None).
   eapply direct_bind_some;[exact lrun|]. eapply direct_bind_some;[exact rrun|].
   eapply direct_bind_some;[exact run|]. destruct bit;apply hasdef_ret.
 - exists None;eapply direct_bind_some;[exact lrun|]. apply direct_bind_none;exact rrun.
Qed.

Theorem arithmetic_worker_codes_realize Γ lhs rhs
 (certificate : arithmetic_worker_codes_certificate Γ lhs rhs) P Q :
 typing Σ Γ P (tSort sSProp) -> typing Σ Γ Q (tSort sSProp) ->
 trans P = lhs -> trans Q = rhs -> ∥convSpec0 typing Σ Γ P Q (tSort sSProp)∥.
Proof.
 intros typedP typedQ erasedP erasedQ.
 destruct certificate as [left right typedL typedR [erasedL erasedR] equation].
 assert (left_same : trans P = trans left) by congruence.
 assert (right_same : trans right = trans Q) by congruence.
 destruct (TemplateConversionErasureCoherence.template_erasure_structural_coherence
  wfΣ hInj hHeads hNorm hComparison left_same typedP typedL (chain_nil _ _ _)) as [first].
 destruct (TemplateConversionErasureCoherence.template_erasure_structural_coherence
  wfΣ hInj hHeads hNorm hComparison right_same typedR typedQ (chain_nil _ _ _)) as [last].
 apply sq;eapply conv_Trans;[exact (typing_closed_context typedP)|exact first|].
 eapply conv_Trans;[exact (typing_closed_context typedL)|exact equation|exact last].
Qed.
End Codes.
