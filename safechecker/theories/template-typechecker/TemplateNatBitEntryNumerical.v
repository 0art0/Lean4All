(* Distributed under the terms of the MIT license. *)
(** Numerical refinement of the fully registered bit measure worker. Bound
    proofs stay opaque; all decreases are proved independently in binary N. *)
From Stdlib Require Import NArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import NatArithmeticBits  config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICNatPredicates
 PCUICNatArithmetic PCUICNatChoice PCUICNatMeasureWorker PCUICLiftSubst
 PCUICSubstitution PCUICSubstCongr PCUICWeakeningTyp PCUICClosedTyp PCUICSubslet PCUICAnnotatedCumulTyping PCUICInstConv PCUICSigmaCalculus.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNatBitFrameValidation TemplateNatBitEntryRegistration TemplateNatBitWorkerNumerical TemplateNatEagerNumerical TemplateNatEagerValidation
 TemplateNatMeasureWorkerSignature TemplateNatMeasureWorkerStep
 TemplateNatMeasureWorkerConversion TemplateNatBitWorkerRegistration
 TemplateNatModWrapperRegistration TemplateNatModWrapperResult TemplateNatWorkerRegistration
 TemplateNatWorkerEntryRegistration TemplateNatArithmeticValidation TemplateNatWorkerConversion TemplateNatWorkerPoint TemplateConversionFoundations.
Local Open Scope type_scope.
Local Open Scope N_scope.

Section Numerical.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 {boolean bmd} (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd))
 r (certificate : arithmetic_bit_entry_certificate Σ key boolean r)
 Γ (local : wf_local Σ Γ).
Let worker := bit_entry_worker_certificate _ _ _ _ certificate.
Let descriptor := bit_descriptor _ _ _ _ worker.
Let bound := checked_measure_bound_function _ _ _ _ descriptor.
Let function := checked_measure_function _ _ _ _ descriptor.
Let bound_typed := checked_measure_bound_typing _ _ _ _ descriptor.
Let function_typed := checked_measure_function_typing _ _ _ _ descriptor.
Let sprop_valid := checked_measure_sprop_valid _ _ _ _ descriptor.
Let eager := bit_entry_eager_certificate _ _ _ _ certificate.
Let eager_value := eager_source_function _ eager.
Let eager_typed := eager_function_typed _ eager.
Let public := bit_entry_source_function _ _ _ _ certificate.
Let public_typed := bit_entry_function_typed _ _ _ _ certificate.
Local Abbreviation number n := (tNat (mkInd key 0) (NatLit.of_N n)).
Local Notation "l ≈ q" := (arithmetic_worker_conversion Σ Γ key l q) (at level 70).
Local Abbreviation counter m :=
 (arithmetic_apply key (literal_nat_type key) eager_value (literal_nat_next key (number m))).

Lemma arithmetic_bit_entry_number_typed n : typing Σ Γ (number n) (literal_nat_type key).
Proof. exact (type_Nat Σ Γ key _ md view local found). Qed.
Lemma arithmetic_bit_entry_points m n : subslet Σ Γ [number n;number m] (arithmetic_two_context key).
Proof. constructor;[constructor;[constructor|apply arithmetic_bit_entry_number_typed]|apply arithmetic_bit_entry_number_typed]. Qed.
Lemma arithmetic_bit_entry_initial_at_point m n :
 ∥ ∑ proof, typing Σ Γ proof (arithmetic_predicate_call key bound (number m) (counter m)) *
  (trans proof = Ast.subst (map trans [number n;number m]) 0 r.(bit_entry_initial_proof)) ∥.
Proof.
 set (points := [number n;number m]).
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local (bit_entry_proof_typed _ _ _ _ certificate)) as here.
 pose proof (substitution_prop (wfΣ := wfΣ) (Γ := Γ) (Γ' := arithmetic_two_context key)
  (Δ := []) (s := points) (arithmetic_bit_entry_points m n) local here) as instance.
 cbn [app_context subst_context List.map] in instance.
 change (typing Σ Γ (subst0 points (bit_entry_source_proof _ _ _ _ certificate))
  (subst0 points (arithmetic_bit_entry_proof_type key bound eager_value))) in instance.
 unfold arithmetic_bit_entry_proof_type in instance.
 rewrite (arithmetic_measure_predicate_substitution wfΣ bound bound_typed) in instance.
 assert (unchanged : subst0 points eager_value = eager_value).
 { rewrite subst0_inst. exact (inst_closed0 _ _ (subject_closed (wfΣ := wfΣ) eager_typed)). }
 unfold arithmetic_bit_entry_counter,arithmetic_apply in instance.
 cbn [points subst0 subst List.map literal_nat_next literal_nat_type] in instance.
 cbn [subst0] in unchanged. rewrite unchanged in instance.
 rewrite !Nat.sub_0_r in instance;cbn [nth_error] in instance;try rewrite !lift0_p in instance.
 apply sq;exists (subst0 points (bit_entry_source_proof _ _ _ _ certificate));split.
 - exact instance.
 - unfold subst0;rewrite TemplateConversionTranslation.trans_subst.
   now rewrite (bit_entry_proof_erased _ _ _ _ certificate).
Qed.

Lemma arithmetic_bit_entry_counter_conversion m :
 ∥ convSpec0 typing Σ Γ (counter m) (number (N.succ m)) (literal_nat_type key) ∥.
Proof.
 pose proof (arithmetic_bit_successor_number wfΣ view found Γ local m) as successor.
 assert (here : typing Σ Γ eager_value (arithmetic_unary_type key)) by exact (weaken_ctx (wfΣ := wfΣ) Γ local eager_typed).
 pose proof (arithmetic_apply_congruence wfΣ view found Γ (literal_nat_type key)
  eager_value eager_value _ _
  (literal_rule_type_typing _ key md view (arithmetic_context view found Γ local) found)
  (conv_Refl _ _ _ _ _ here) successor) as exposed.
 destruct (arithmetic_eager_call_correct wfΣ hInj hHeads hNorm hComparison view found bview bfound
  r.(bit_entry_eager) eager Γ local (NatLit.of_N (N.succ m))) as [computed].
 apply sq;eapply conv_Trans;[exact (wf_local_closed_context (wfΣ := wfΣ) local)|exact exposed|exact computed].
Qed.

Lemma arithmetic_bit_entry_equation_at_point m n :
 arithmetic_raw_call r.(bit_entry_function) (trans (number m)) (trans (number n)) ≈
 Ast.mkApps r.(bit_entry_worker).(bit_function_term)
  [trans (counter m);trans (number m);trans (number n);
   Ast.subst (map trans [number n;number m]) 0 r.(bit_entry_initial_proof)].
Proof.
 pose proof (arithmetic_worker_conversion_substitution wfΣ Γ [number n;number m] _ _ local
  (arithmetic_bit_entry_points m n) (bit_entry_equation _ _ _ _ certificate)) as computed.
 assert (ef : trans function = r.(bit_entry_worker).(bit_function_term)) by exact (checked_measure_function_erasure _ _ _ _ descriptor).
 assert (ee : trans eager_value = r.(bit_entry_eager).(eager_function)) by exact (eager_function_erased _ eager).
 assert (ep : trans public = r.(bit_entry_function)) by exact (bit_entry_function_erased _ _ _ _ certificate).
 pose proof (arithmetic_worker_point_closed_substitution wfΣ [number n;number m] 0 function _ function_typed) as closed_function.
 pose proof (arithmetic_worker_point_closed_substitution wfΣ [number n;number m] 0 eager_value _ eager_typed) as closed_eager.
 pose proof (arithmetic_worker_point_closed_substitution wfΣ [number n;number m] 0 public _ public_typed) as closed_public.
 cbn [map List.map] in closed_function,closed_eager,closed_public.
 unfold arithmetic_bit_entry_left,arithmetic_bit_entry_right,arithmetic_raw_bit_entry_counter,arithmetic_raw_call in computed.
 rewrite <- ef,<- ee,<- ep in computed.
 repeat (rewrite TemplateConversionTranslation.template_subst_mkApps in computed;cbn [map List.map] in computed).
 rewrite closed_function,closed_eager,closed_public in computed.
 cbn [arithmetic_raw_next Ast.subst map List.map] in computed.
 rewrite !Nat.sub_0_r in computed;cbn [nth_error Nat.leb] in computed.
 change (Ast.tNat (mkInd key 0) (NatLit.of_N m)) with (trans (number m)) in computed.
 change (Ast.tNat (mkInd key 0) (NatLit.of_N n)) with (trans (number n)) in computed.
 rewrite <- !TemplateConversionTranslation.trans_lift in computed;rewrite !lift0_p in computed.
 rewrite ef,ee,ep in computed.
 unfold arithmetic_raw_call;change (counter m) with (arithmetic_apply key (literal_nat_type key) eager_value (literal_nat_next key (number m))).
 cbn [arithmetic_apply trans literal_nat_next]. rewrite ee. exact computed.
Qed.

Theorem arithmetic_bit_entry_numerical m n :
 arithmetic_raw_call r.(bit_entry_function) (trans (number m)) (trans (number n)) ≈ trans (number (bit_result r.(bit_entry_worker).(bit_worker_frame).(bit_frame_operation) m n)).
Proof.
 destruct (arithmetic_bit_entry_initial_at_point m n) as [[proof [typed erased]]].
 destruct (arithmetic_bit_entry_counter_conversion m) as [computed].
 pose proof (arithmetic_measure_bound_transport wfΣ view found sprop_valid bound bound_typed
  Γ _ _ _ _ proof (conv_Refl _ _ _ _ _ (arithmetic_bit_entry_number_typed m)) computed typed) as bound_at_number.
 pose proof (arithmetic_bit_data_conversion wfΣ view found r.(bit_entry_worker) worker Γ local
  _ _ _ _ _ _ proof computed
  (conv_Refl _ _ _ _ _ (arithmetic_bit_entry_number_typed m))
  (conv_Refl _ _ _ _ _ (arithmetic_bit_entry_number_typed n)) typed) as moved.
 pose proof (arithmetic_bit_entry_equation_at_point m n) as entry.
 rewrite <- erased in entry.
 eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[exact entry|].
 eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[exact moved|].
 apply (arithmetic_registered_bit_initial_correct wfΣ hInj hHeads hNorm hComparison
  view found bview bfound r.(bit_entry_worker) worker Γ local m n (trans proof)).
 apply sq;exists proof;split;[exact bound_at_number|reflexivity].
Qed.

Theorem arithmetic_bit_entry_call_correct m n :
 ∥ convSpec0 typing Σ Γ (arithmetic_call key public (number m) (number n))
  (number (bit_result r.(bit_entry_worker).(bit_worker_frame).(bit_frame_operation) m n)) (literal_nat_type key) ∥.
Proof.
 pose proof (arithmetic_call_typing view found Γ public _ _
  (arithmetic_closed_function wfΣ Γ public public_typed local)
  (arithmetic_bit_entry_number_typed m) (arithmetic_bit_entry_number_typed n)) as typed.
 eapply (arithmetic_worker_conversion_realize wfΣ hInj hHeads hNorm hComparison);
 [exact (arithmetic_bit_entry_numerical m n)|exact typed|apply arithmetic_bit_entry_number_typed| |reflexivity].
 rewrite arithmetic_call_erasure.
 assert (erased : trans public = r.(bit_entry_function)) by exact (bit_entry_function_erased _ _ _ _ certificate).
 now rewrite erased.
Qed.
End Numerical.
