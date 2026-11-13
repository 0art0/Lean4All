(* Distributed under the terms of the MIT license. *)
(** The actual checked eager frame preserves every compact natural. Its
    Boolean condition is evaluated through the independently checked laws. *)
From Stdlib Require Import NArith.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICNatArithmetic
 PCUICNatBoolean PCUICNatBooleanArgument PCUICLiftSubst PCUICSubstCongr PCUICAnnotatedCumulTyping PCUICSubslet PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNatEagerValidation TemplateNatBooleanValidation TemplateNatArithmeticValidation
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
 e (certificate : arithmetic_eager_certificate (Σ := Σ) (key := key) (boolean := boolean) e)
 Γ (local : wf_local Σ Γ).
Let function := eager_source_function _ certificate.
Let equal := eager_source_equality _ certificate.
Let frame := eager_source_frame _ certificate.
Let function_typed := eager_function_typed _ certificate.
Let equal_typed := eager_equality_typed _ certificate.
Let frame_typed := eager_frame_typed _ certificate.
Local Abbreviation number n := (tNat (mkInd key 0) n).
Local Notation "l ≈ r" := (arithmetic_worker_conversion Σ Γ key l r) (at level 70).

Lemma arithmetic_eager_closed_call_substitution points f T arguments : typing Σ [] f T ->
 Ast.subst (map trans points) 0 (Ast.mkApps (trans f) arguments) =
 Ast.mkApps (trans f) (map (Ast.subst (map trans points) 0) arguments).
Proof.
 intros typed. rewrite TemplateConversionTranslation.template_subst_mkApps.
 now rewrite (arithmetic_worker_point_closed_substitution wfΣ points 0 f T typed).
Qed.
Lemma arithmetic_eager_frame_arguments n b b' :
 typing Σ Γ n (literal_nat_type key) ->
 convSpec0 typing Σ Γ b b' (literal_nat_type boolean) ->
 arithmetic_raw_call e.(eager_frame) (trans n) (trans b) ≈
 arithmetic_raw_call e.(eager_frame) (trans n) (trans b').
Proof.
 intros tn converted.
 pose proof (arithmetic_nat_boolean_arguments_conversion wfΣ Γ n b b' local tn converted) as related.
 pose proof (arithmetic_worker_argument_conversion wfΣ Γ (arithmetic_nat_boolean_context key boolean) key
  (arithmetic_nat_boolean_call key boolean frame (tRel 1) (tRel 0))
  (arithmetic_raw_call (trans frame) (Ast.tRel 1) (Ast.tRel 0)) [b;n] [b';n] local
  (arithmetic_nat_boolean_open_call wfΣ view found bview bfound frame frame_typed)
  (arithmetic_nat_boolean_call_erasure key boolean frame _ _) related) as computed.
 unfold arithmetic_raw_call in computed.
 rewrite !(arithmetic_eager_closed_call_substitution _ frame _ _ frame_typed) in computed.
 cbn [map List.map Ast.subst] in computed.
 rewrite !Nat.sub_0_r in computed. cbn [nth_error Nat.leb] in computed.
 rewrite <- !TemplateConversionTranslation.trans_lift in computed.
 rewrite !lift0_p in computed.
 fold frame in computed.
 assert (erased : trans frame = e.(eager_frame)) by exact (eager_frame_erased _ certificate).
 now rewrite erased in computed.
Qed.

Lemma arithmetic_eager_point_equation n :
 ∥ typing Σ Γ (number n) (literal_nat_type key) ∥ ->
 arithmetic_worker_conversion Σ Γ key
  (Ast.mkApps e.(eager_function) [trans (number n)])
  (arithmetic_raw_call e.(eager_frame) (trans (number n))
   (arithmetic_raw_call e.(eager_equality) (trans (number n)) (trans (number n)))).
Proof.
 intros [tn].
 assert (arguments : subslet Σ Γ [number n] (arithmetic_eager_context key)) by (constructor;[constructor|exact tn]).
 pose proof (arithmetic_worker_conversion_substitution wfΣ Γ [number n] _ _ local arguments
  (eager_equation _ certificate)) as computed.
 unfold arithmetic_eager_left,arithmetic_eager_right,arithmetic_raw_call in computed.
 rewrite <- (eager_function_erased _ certificate), <- (eager_equality_erased _ certificate),
  <- (eager_frame_erased _ certificate) in computed.
 rewrite (arithmetic_eager_closed_call_substitution _ _ _ _ function_typed) in computed.
 rewrite (arithmetic_eager_closed_call_substitution _ _ _ _ frame_typed) in computed.
 cbn [map List.map] in computed.
 fold equal in computed.
 rewrite (arithmetic_eager_closed_call_substitution [number n] equal _ _ equal_typed) in computed.
 cbn [map List.map Ast.subst] in computed.
 rewrite !Nat.sub_0_r in computed. cbn [nth_error Nat.leb] in computed.
 change (Ast.tNat (mkInd key 0) n) with (trans (number n)) in computed.
 rewrite <- !TemplateConversionTranslation.trans_lift in computed. rewrite !lift0_p in computed.
 fold function equal frame in computed.
 assert (ef : trans function = e.(eager_function)) by exact (eager_function_erased _ certificate).
 assert (ee : trans equal = e.(eager_equality)) by exact (eager_equality_erased _ certificate).
 assert (ff : trans frame = e.(eager_frame)) by exact (eager_frame_erased _ certificate).
 now rewrite ef,ee,ff in computed.
Qed.

Lemma arithmetic_eager_point_boundary n bit :
 arithmetic_raw_call e.(eager_frame) (trans (number n)) (arithmetic_raw_boolean (mkInd boolean 0) bit) ≈
 trans (number n).
Proof.
 assert (tn : typing Σ Γ (number n) (literal_nat_type key)) by exact (type_Nat Σ Γ key n md view local found).
 assert (arguments : subslet Σ Γ [number n] (arithmetic_eager_context key)) by (constructor;[constructor|exact tn]).
 assert (boundary : arithmetic_worker_conversion Σ (arithmetic_eager_context key) key
  (arithmetic_eager_boundary (mkInd boolean 0) e bit) (Ast.tRel 0)).
 { destruct bit;[exact (eager_boundary_true _ certificate)|exact (eager_boundary_false _ certificate)]. }
 pose proof (arithmetic_worker_conversion_substitution wfΣ Γ [number n] _ _ local arguments boundary) as computed.
 unfold arithmetic_eager_boundary,arithmetic_raw_call,arithmetic_raw_boolean in computed.
 rewrite <- (eager_frame_erased _ certificate) in computed.
 rewrite (arithmetic_eager_closed_call_substitution _ _ _ _ frame_typed) in computed.
 cbn [map List.map Ast.subst] in computed.
 rewrite !Nat.sub_0_r in computed. cbn [nth_error Nat.leb] in computed.
 change (Ast.tNat (mkInd key 0) n) with (trans (number n)) in computed.
 rewrite <- !TemplateConversionTranslation.trans_lift in computed. rewrite !lift0_p in computed.
 fold frame in computed.
 assert (erased : trans frame = e.(eager_frame)) by exact (eager_frame_erased _ certificate).
 now rewrite erased in computed.
Qed.

Theorem arithmetic_eager_conversion n :
 Ast.mkApps e.(eager_function) [trans (number n)] ≈ trans (number n).
Proof.
 assert (tn : typing Σ Γ (number n) (literal_nat_type key)) by exact (type_Nat Σ Γ key n md view local found).
 pose proof (arithmetic_open_boolean_instances wfΣ view found bview bfound natural_equal equal equal_typed
  (eager_equality_laws _ certificate) Γ local) as laws.
 pose proof (arithmetic_boolean_conversion wfΣ Γ natural_equal equal local laws n n) as computed.
 assert (value : natural_boolean_value natural_equal n n = true).
 { change (NatLit.eqb n n = true). apply NatLit.eqb_eq;reflexivity. }
 rewrite value in computed.
 pose proof (arithmetic_eager_frame_arguments (number n) _ _ tn computed) as selected.
 assert (erased_equal : trans equal = e.(eager_equality)) by exact (eager_equality_erased _ certificate).
 rewrite arithmetic_boolean_call_erasure, erased_equal in selected.
 change (arithmetic_raw_call e.(eager_frame) (trans (number n))
   (arithmetic_raw_call e.(eager_equality) (trans (number n)) (trans (number n))) ≈
  arithmetic_raw_call e.(eager_frame) (trans (number n)) (arithmetic_raw_boolean (mkInd boolean 0) true)) in selected.
 eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison).
 - exact (arithmetic_eager_point_equation n (sq tn)).
 - eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);
   [exact selected|exact (arithmetic_eager_point_boundary n true)].
Qed.
Theorem arithmetic_eager_call_correct n :
 ∥ convSpec0 typing Σ Γ
  (arithmetic_apply key (literal_nat_type key) function (number n))
  (number n) (literal_nat_type key) ∥.
Proof.
 assert (tn : typing Σ Γ (number n) (literal_nat_type key)) by exact (type_Nat Σ Γ key n md view local found).
 assert (applied : typing Σ Γ (arithmetic_apply key (literal_nat_type key) function (number n))
  (literal_nat_type key)).
 { change (typing Σ Γ (arithmetic_apply key (literal_nat_type key) function (number n))
    ((literal_nat_type key){0:=number n})).
   apply type_App.
   - exact (arithmetic_domain view found Γ local).
   - exact (literal_rule_type_typing _ key md view (arithmetic_context view found Γ local) found).
   - exact (weaken_ctx (wfΣ := wfΣ) Γ local function_typed).
   - exact tn. }
 eapply (arithmetic_worker_conversion_realize wfΣ hInj hHeads hNorm hComparison);
 [exact (arithmetic_eager_conversion n)|exact applied|exact tn| |reflexivity].
 cbn [arithmetic_apply trans].
 assert (erased : trans function = e.(eager_function)) by exact (eager_function_erased _ certificate).
 now rewrite erased.
Qed.
End Numerical.
