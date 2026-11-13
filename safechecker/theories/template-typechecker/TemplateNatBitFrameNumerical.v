(* Distributed under the terms of the MIT license. *)
(** The actual checked bitwise frame recomposes a compact recursive result
    according to its certified Boolean truth table and addition laws. *)
From Stdlib Require Import NArith Lia.
From MetaRocq.Common Require Import NatArithmeticBits.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICNatArithmetic
 PCUICNatBoolean PCUICNatBooleanArgument PCUICNatTwoBooleanArguments PCUICLiftSubst PCUICSubstCongr PCUICAnnotatedCumulTyping PCUICSubslet PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNatBitFrameValidation TemplateNatEagerNumerical TemplateNatEagerValidation TemplateNatBooleanValidation TemplateNatArithmeticValidation
 TemplateNatWorkerConversion TemplateNatWorkerPoint TemplateConversionFoundations.
Local Open Scope type_scope.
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
 e (certificate : arithmetic_bit_frame_certificate (Σ := Σ) (key := key) (boolean := boolean) e)
 Γ (local : wf_local Σ Γ).
Let addition := bit_frame_source_addition _ certificate.
Let addition_typed := bit_frame_addition_typed _ certificate.
Let frame := bit_frame_source_function _ certificate.
Let frame_typed := bit_frame_function_typed _ certificate.
Local Abbreviation number n := (tNat (mkInd key 0) (NatLit.of_N n)).
Local Notation "l ≈ r" := (arithmetic_worker_conversion Σ Γ key l r) (at level 70).

Lemma arithmetic_nat_two_boolean_call_erasure f n b c :
 trans (arithmetic_nat_two_boolean_call key boolean f n b c) = Ast.mkApps (trans f) [trans n;trans b;trans c].
Proof.
 unfold arithmetic_nat_two_boolean_call,arithmetic_nat_two_boolean_context.
 cbn [app_spine app_spine_tel List.rev List.app PCUICEnvironment.vass vass decl_body decl_type decl_name decl_sort
  mkApps PCUICAst.mkApp PCUICTerm.mk_app_annot trans aa_name aa_sdom aa_scod aa_dom aa_cod aa_arg].
 try rewrite !AstUtils.mkApps_app;reflexivity.
Qed.
Lemma arithmetic_bit_frame_arguments n n' b b' c c' :
 convSpec0 typing Σ Γ n n' (literal_nat_type key) ->
 convSpec0 typing Σ Γ b b' (literal_nat_type boolean) ->
 convSpec0 typing Σ Γ c c' (literal_nat_type boolean) ->
 Ast.mkApps e.(bit_frame_function) [trans n;trans b;trans c] ≈
 Ast.mkApps e.(bit_frame_function) [trans n';trans b';trans c'].
Proof.
 intros numeric first second.
 pose proof (arithmetic_nat_two_boolean_arguments_conversion wfΣ Γ n n' b b' c c' local numeric first second) as related.
 pose proof (arithmetic_worker_argument_conversion wfΣ Γ (arithmetic_nat_two_boolean_context key boolean) key
  (arithmetic_nat_two_boolean_call key boolean frame (tRel 2) (tRel 1) (tRel 0))
  (Ast.mkApps (trans frame) [Ast.tRel 2;Ast.tRel 1;Ast.tRel 0]) [c;b;n] [c';b';n'] local
  (arithmetic_nat_two_boolean_open_call wfΣ view found bview bfound frame frame_typed)
  (arithmetic_nat_two_boolean_call_erasure frame _ _ _) related) as computed.
 rewrite !(arithmetic_eager_closed_call_substitution wfΣ _ frame _ _ frame_typed) in computed.
 cbn [map List.map Ast.subst] in computed.
 rewrite !Nat.sub_0_r in computed;cbn [nth_error Nat.leb] in computed.
 rewrite <- !TemplateConversionTranslation.trans_lift in computed;rewrite !lift0_p in computed.
 assert (erased : trans frame = e.(bit_frame_function)) by exact (bit_frame_function_erased _ certificate).
 now rewrite erased in computed.
Qed.

Lemma arithmetic_bit_frame_boundary n first second :
 Ast.mkApps e.(bit_frame_function) [trans (number n);arithmetic_raw_boolean (mkInd boolean 0) first;arithmetic_raw_boolean (mkInd boolean 0) second] ≈
 (if bit_function e.(bit_frame_operation) first second then
  arithmetic_raw_next (mkInd key 0) (arithmetic_raw_call e.(bit_frame_addition) (trans (number n)) (trans (number n)))
  else arithmetic_raw_call e.(bit_frame_addition) (trans (number n)) (trans (number n))).
Proof.
 pose proof (type_Nat Σ Γ key (NatLit.of_N n) md view local found) as typed.
 assert (arguments : subslet Σ Γ [number n] (arithmetic_eager_context key)).
 { constructor;[constructor|exact typed]. }
 pose proof (arithmetic_worker_conversion_substitution wfΣ Γ [number n] _ _ local arguments
  (bit_frame_boundaries _ certificate first second)) as computed.
 assert (ef : trans frame = e.(bit_frame_function)) by exact (bit_frame_function_erased _ certificate).
 assert (ea : trans addition = e.(bit_frame_addition)) by exact (bit_frame_addition_erased _ certificate).
 pose proof (arithmetic_worker_point_closed_substitution wfΣ [number n] 0 addition _ addition_typed) as closed_addition.
 cbn [map List.map] in closed_addition.
 unfold arithmetic_bit_frame_left,arithmetic_bit_frame_right,arithmetic_raw_call in computed.
 rewrite <- ef,<- ea in computed.
 destruct (bit_function e.(bit_frame_operation) first second);
  try unfold arithmetic_raw_next in computed;
  cbn [Ast.subst] in computed;
  rewrite !(arithmetic_eager_closed_call_substitution wfΣ _ frame _ _ frame_typed) in computed;
  repeat (rewrite TemplateConversionTranslation.template_subst_mkApps in computed;cbn [map List.map] in computed);
  fold addition in computed;
  rewrite closed_addition in computed;
  destruct first,second;cbn [arithmetic_raw_boolean Ast.subst map List.map] in computed;
  rewrite !Nat.sub_0_r in computed;cbn [nth_error Nat.leb] in computed;
  change (Ast.tNat (mkInd key 0) (NatLit.of_N n)) with (trans (number n)) in computed;
  rewrite <- !TemplateConversionTranslation.trans_lift in computed;rewrite !lift0_p in computed;
  now rewrite ef,ea in computed.
Qed.

Theorem arithmetic_bit_frame_numerical n first second :
 Ast.mkApps e.(bit_frame_function) [trans (number n);arithmetic_raw_boolean (mkInd boolean 0) first;arithmetic_raw_boolean (mkInd boolean 0) second] ≈
 trans (number (bit_recompose (bit_function e.(bit_frame_operation) first second) n)).
Proof.
 pose proof (arithmetic_bit_frame_boundary n first second) as boundary.
 pose proof (arithmetic_addition_conversion wfΣ view found Γ addition local
  (arithmetic_open_addition_instances wfΣ view found addition addition_typed
   (bit_frame_addition_laws _ certificate) Γ local) (NatLit.of_N n) (NatLit.of_N n)) as added.
 assert (converted : arithmetic_raw_call e.(bit_frame_addition) (trans (number n)) (trans (number n)) ≈ trans (number (n+n))).
 { apply sq;refine {| worker_conversion_left := arithmetic_call key addition (number n) (number n);
     worker_conversion_right := number (n+n);worker_conversion_equation := added |};[|reflexivity].
   rewrite arithmetic_call_erasure.
   assert (erased : trans addition = e.(bit_frame_addition)) by exact (bit_frame_addition_erased _ certificate).
   now rewrite erased. }
 eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[exact boundary|].
 destruct (bit_function e.(bit_frame_operation) first second) eqn:bit.
 - pose proof (arithmetic_worker_conversion_successor wfΣ view found _ _ converted) as next.
   pose proof (arithmetic_worker_number_successor wfΣ view found local (n+n)) as compact.
   assert (result : N.succ (n+n) = bit_recompose true n) by (unfold bit_recompose;change (N.succ (n+n) = 2*n+1)%N;lia).
   rewrite <- result. eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[exact next|exact compact].
 - assert (result : (n+n = bit_recompose false n)%N) by (unfold bit_recompose;change (n+n = 2*n+0)%N;lia).
   now rewrite <- result.
Qed.
End Numerical.
