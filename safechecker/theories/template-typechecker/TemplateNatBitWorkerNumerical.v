(* Distributed under the terms of the MIT license. *)
(** Numerical refinement of the fully registered bitwise measure worker. Bound
    proofs stay opaque; all decreases are proved independently in binary N. *)
From Stdlib Require Import NArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICNatPredicates
 PCUICNatArithmetic PCUICNatChoice PCUICNatMeasureWorker PCUICLiftSubst
 PCUICSubstitution PCUICSubstCongr PCUICWeakeningTyp PCUICClosedTyp PCUICSubslet PCUICAnnotatedCumulTyping PCUICInstConv PCUICSigmaCalculus.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNatMeasureWorkerSignature TemplateNatMeasureWorkerStep
 TemplateNatMeasureWorkerConversion TemplateNatBitWorkerRegistration
 TemplateNatModWrapperRegistration TemplateNatModWrapperResult TemplateNatWorkerRegistration
 TemplateNatWorkerEntryRegistration TemplateNatArithmeticValidation TemplateNatWorkerConversion TemplateNatWorkerPoint TemplateConversionFoundations TemplateNatWorkerEntryResult TemplateNatBitFrameValidation TemplateNatBitFrameNumerical TemplateNatEagerNumerical TemplateNatBooleanValidation.
From MetaRocq.Common Require Import NatArithmeticBits.
From MetaRocq.PCUIC Require Import PCUICNatBoolean.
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
 r (certificate : arithmetic_bit_worker_certificate Σ key boolean r)
 Γ (local : wf_local Σ Γ).
Let descriptor := bit_descriptor _ _ _ _ certificate.
Let bound := checked_measure_bound_function _ _ _ _ descriptor.
Let function := checked_measure_function _ _ _ _ descriptor.
Let bound_typed := checked_measure_bound_typing _ _ _ _ descriptor.
Let function_typed := checked_measure_function_typing _ _ _ _ descriptor.
Let sprop_valid := checked_measure_sprop_valid _ _ _ _ descriptor.
Let modulus := bit_remainder_certificate _ _ _ _ certificate.
Let remainder := mod_source_function _ _ _ _ _ modulus.
Let remainder_typed := mod_function_typed _ _ _ _ _ modulus.
Local Abbreviation number n := (tNat (mkInd key 0) (NatLit.of_N n)).
Local Notation "l ≈ q" := (arithmetic_worker_conversion Σ Γ key l q) (at level 70).

Let division_certificate := bit_division_certificate _ _ _ _ certificate.
Let division := entry_source_function _ _ _ _ division_certificate.
Let division_typed := entry_function_typed _ _ _ _ division_certificate.
Let equal := bit_source_equality _ _ _ _ certificate.
Let equal_typed := bit_equality_typed _ _ _ _ certificate.
Let frame_certificate := bit_worker_frame_certificate _ _ _ _ certificate.
Let frame := bit_frame_source_function _ frame_certificate.
Let frame_typed := bit_frame_function_typed _ frame_certificate.
Let operation := r.(bit_worker_frame).(bit_frame_operation).
Definition arithmetic_bit_bound_proof m fuel raw : Prop :=
 ∥ ∑ proof, typing Σ Γ proof (arithmetic_predicate_call key bound (number m) (number fuel)) *
  (trans proof = raw) ∥.
Definition arithmetic_bit_worker_value fuel m n proof :=
 Ast.mkApps r.(bit_function_term) [trans (number fuel);trans (number m);trans (number n);proof].

Lemma arithmetic_bit_number_typed n : typing Σ Γ (number n) (literal_nat_type key).
Proof. exact (type_Nat Σ Γ key _ md view local found). Qed.

Lemma arithmetic_bit_remainder_conversion n m :
 ∥ convSpec0 typing Σ Γ (arithmetic_call key remainder (number n) (number m))
  (number (n mod m)) (literal_nat_type key) ∥.
Proof.
 destruct (arithmetic_mod_call_correct wfΣ hInj hHeads hNorm hComparison view found bview bfound
  r.(bit_remainder_core) r.(bit_remainder) modulus n m
  (bit_remainder_role _ _ _ _ certificate)) as [converted].
 pose proof (conv_typing wfΣ _ _ _ _ converted) as [left right].
 apply sq. exact (convSpec0_weaken_ctx (wfΣ := wfΣ) local localenv_nil
  (subject_closed (wfΣ := wfΣ) left) (subject_closed (wfΣ := wfΣ) right)
  (type_closed (wfΣ := wfΣ) left) converted).
Qed.

Lemma arithmetic_bit_substitution fuel m n proof :
 Ast.subst (map trans [proof;n;m;fuel]) 0
  (Ast.mkApps (trans function) [Ast.tRel 3;Ast.tRel 2;Ast.tRel 1;Ast.tRel 0]) =
 Ast.mkApps r.(bit_function_term) [trans fuel;trans m;trans n;trans proof].
Proof.
 rewrite TemplateConversionTranslation.template_subst_mkApps.
 fold function.
 rewrite (arithmetic_worker_point_closed_substitution wfΣ [proof;n;m;fuel] 0 function _ function_typed).
 cbn [List.map Ast.subst List.nth_error].
 assert (erased : trans function = r.(bit_function_term)) by exact (checked_measure_function_erasure _ _ _ _ descriptor).
 rewrite erased.
 rewrite !Nat.sub_0_r. cbn [nth_error].
 try rewrite <- !TemplateConversionTranslation.trans_lift.
 try rewrite !lift0_p. reflexivity.
Qed.

Lemma arithmetic_bit_data_conversion fuel fuel' m m' n n' proof :
 convSpec0 typing Σ Γ fuel fuel' (literal_nat_type key) ->
 convSpec0 typing Σ Γ m m' (literal_nat_type key) ->
 convSpec0 typing Σ Γ n n' (literal_nat_type key) ->
 typing Σ Γ proof (arithmetic_predicate_call key bound m fuel) ->
 Ast.mkApps r.(bit_function_term) [trans fuel;trans m;trans n;trans proof] ≈
 Ast.mkApps r.(bit_function_term) [trans fuel';trans m';trans n';trans proof].
Proof.
 intros cfuel cm cn typed.
 pose proof (arithmetic_measure_data_arguments wfΣ view found sprop_valid bound bound_typed
  Γ fuel fuel' m m' n n' proof local cfuel cm cn typed) as related.
 pose proof (arithmetic_measure_call_arguments_conversion wfΣ view found sprop_valid bound bound_typed
  Γ function [proof;n;m;fuel] [proof;n';m';fuel'] local function_typed related) as converted.
 now rewrite !arithmetic_bit_substitution in converted.
Qed.

Lemma arithmetic_bit_division_conversion a b :
 ∥ convSpec0 typing Σ Γ (arithmetic_call key division (number a) (number b))
   (number (a/b)) (literal_nat_type key) ∥.
Proof.
 pose proof (arithmetic_worker_entry_call_correct wfΣ hInj hHeads hNorm hComparison view found bview bfound
  r.(bit_division) division_certificate Γ a b local) as converted.
 rewrite (bit_division_role _ _ _ _ certificate) in converted;exact converted.
Qed.
Lemma arithmetic_bit_successor_number n :
 convSpec0 typing Σ Γ (literal_nat_next key (number n)) (number (N.succ n)) (literal_nat_type key).
Proof.
 pose proof (literal_rule_conversion wfΣ Γ key md view (NatLit.succ (NatLit.of_N n)) local found) as converted.
 unfold nat_literal_view in converted;rewrite NatLit.pred_view_succ in converted.
 exact (conv_Sym _ _ _ _ _ _ converted).
Qed.
Definition arithmetic_bit_x c x := match c with bit_worker_left => 0 | _ => N.succ x end.
Definition arithmetic_bit_y c n := match c with bit_worker_left => n | bit_worker_right => 0 | bit_worker_step => N.succ n end.
Definition arithmetic_bit_point_y c n := match c with bit_worker_right => 0 | _ => n end.
Lemma arithmetic_bit_point_arguments c fuel x n proof :
 typing Σ Γ proof (arithmetic_predicate_call key bound
  (if arithmetic_bit_worker_positive c then literal_nat_next key (number x) else number 0)
  (literal_nat_next key (number fuel))) ->
 subslet Σ Γ [proof;number (arithmetic_bit_point_y c n);number x;number fuel]
  (arithmetic_measure_step_context key bound (arithmetic_bit_worker_positive c)).
Proof.
 intros typed. eapply (arithmetic_measure_bounded_arguments wfΣ bound bound_typed);
 [exact local|apply arithmetic_bit_number_typed|apply arithmetic_bit_number_typed|
  apply arithmetic_bit_number_typed|].
 destruct c;cbn [arithmetic_bit_worker_positive arithmetic_measure_step_input literal_nat_next subst0 subst List.map];
  rewrite !Nat.sub_0_r;cbn [nth_error];try rewrite !lift0_p;exact typed.
Qed.
Lemma arithmetic_bit_step_at_point c fuel x n proof :
 typing Σ Γ proof (arithmetic_predicate_call key bound
  (if arithmetic_bit_worker_positive c then literal_nat_next key (number x) else number 0)
  (literal_nat_next key (number fuel))) ->
 Ast.subst (map trans [proof;number (arithmetic_bit_point_y c n);number x;number fuel]) 0
  (arithmetic_raw_bit_worker_lhs (mkInd key 0) r.(bit_function_term) c) ≈
 Ast.subst (map trans [proof;number (arithmetic_bit_point_y c n);number x;number fuel]) 0
  (arithmetic_bit_worker_rhs (mkInd key 0) r c).
Proof.
 intros typed. eapply (arithmetic_worker_conversion_substitution wfΣ);
 [exact local|exact (arithmetic_bit_point_arguments c fuel x n proof typed)|
  exact (TemplateNatBitWorkerRegistration.bit_worker_equations _ _ _ _ certificate c)].
Qed.
Lemma arithmetic_bit_mapper_at_point fuel x n proof :
 typing Σ Γ proof (arithmetic_predicate_call key bound
  (literal_nat_next key (number x)) (literal_nat_next key (number fuel))) ->
 ∥ ∑ recursive, typing Σ Γ recursive (arithmetic_predicate_call key bound
  (arithmetic_call key division (literal_nat_next key (number x)) (number 2)) (number fuel)) *
  (trans recursive = Ast.subst (map trans [proof;number n;number x;number fuel]) 0 r.(bit_recursive_proof)) ∥.
Proof.
 intros typed.
 set (points := [proof;number n;number x;number fuel]).
 pose proof (arithmetic_bit_point_arguments bit_worker_step fuel x n proof typed) as arguments.
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local (bit_mapper_typed _ _ _ _ certificate)) as here.
 pose proof (substitution_prop (wfΣ := wfΣ) (Γ := Γ)
  (Γ' := arithmetic_measure_step_context key bound true) (Δ := []) (s := points)
  arguments local here) as instance.
 cbn [app_context subst_context List.map] in instance.
 change (typing Σ Γ (subst0 points (bit_mapper _ _ _ _ certificate))
  (subst0 points (arithmetic_bit_recursive_type key bound division))) in instance.
 unfold arithmetic_bit_recursive_type in instance.
 rewrite (arithmetic_measure_predicate_substitution wfΣ bound bound_typed) in instance.
 assert (unchanged : subst0 points division = division).
 { rewrite subst0_inst. exact (inst_closed0 _ _ (subject_closed (wfΣ := wfΣ) division_typed)). }
 unfold arithmetic_call,arithmetic_apply in instance.
 cbn [points subst0 subst List.map literal_nat_next literal_nat_type] in instance.
 cbn [subst0] in unchanged. rewrite unchanged in instance.
 rewrite !Nat.sub_0_r in instance;cbn [nth_error] in instance;try rewrite !lift0_p in instance.
 apply sq;exists (subst0 points (bit_mapper _ _ _ _ certificate));split.
 - exact instance.
 - unfold subst0;rewrite TemplateConversionTranslation.trans_subst.
   now rewrite (bit_mapper_erased _ _ _ _ certificate).
Qed.


Lemma arithmetic_bit_parity_conversion n :
 ∥ convSpec0 typing Σ Γ
  (arithmetic_boolean_call key boolean equal
   (arithmetic_call key remainder (number n) (number 2)) (number 1))
  (arithmetic_boolean boolean (N.odd n)) (literal_nat_type boolean) ∥.
Proof.
 destruct (arithmetic_bit_remainder_conversion n 2) as [modded].
 pose proof (arithmetic_boolean_closed_function wfΣ Γ equal equal_typed local) as equal_here.
 pose proof (arithmetic_boolean_call_congruence wfΣ view found bview bfound Γ equal _ _ _ _
  equal_here modded (conv_Refl _ _ _ _ _ (arithmetic_bit_number_typed 1))) as initial.
 pose proof (bit_equality_laws _ _ _ _ certificate (N.odd n)) as computed.
 pose proof (conv_typing wfΣ _ _ _ _ computed) as [left right].
 pose proof (convSpec0_weaken_ctx (wfΣ := wfΣ) local localenv_nil
  (subject_closed (wfΣ := wfΣ) left) (subject_closed (wfΣ := wfΣ) right)
  (type_closed (wfΣ := wfΣ) left) computed) as here.
 assert (parity : n mod 2 = if N.odd n then 1 else 0).
 { rewrite <- N.bit0_mod,N.bit0_odd;destruct (N.odd n);reflexivity. }
 rewrite parity in initial.
 apply sq;eapply conv_Trans;[exact (wf_local_closed_context (wfΣ := wfΣ) local)|exact initial|exact here].
Qed.

Definition arithmetic_bit_source_x c x :=
 if arithmetic_bit_worker_positive c then literal_nat_next key (number x) else number 0.
Definition arithmetic_bit_source_y c n :=
 match c with bit_worker_left => number n | bit_worker_right => number 0
 | bit_worker_step => literal_nat_next key (number n) end.
Lemma arithmetic_bit_lhs_at_point c fuel x n proof :
 Ast.subst (map trans [proof;number n;number x;number fuel]) 0
  (arithmetic_raw_bit_worker_lhs (mkInd key 0) r.(bit_function_term) c) =
 Ast.mkApps r.(bit_function_term) [trans (literal_nat_next key (number fuel));
  trans (arithmetic_bit_source_x c x);trans (arithmetic_bit_source_y c n);trans proof].
Proof.
 assert (erased : trans function = r.(bit_function_term)) by exact (checked_measure_function_erasure _ _ _ _ descriptor).
 unfold arithmetic_raw_bit_worker_lhs.
 rewrite <- erased,TemplateConversionTranslation.template_subst_mkApps.
 rewrite (arithmetic_worker_point_closed_substitution wfΣ [proof;number n;number x;number fuel] 0 function _ function_typed).
 rewrite erased.
 destruct c;cbn [arithmetic_bit_worker_positive arithmetic_bit_source_x arithmetic_bit_source_y
  arithmetic_raw_measure_step_input arithmetic_raw_next arithmetic_raw_call Ast.mkApps
  arithmetic_raw_nat Ast.subst List.map literal_nat_next trans];
  rewrite !Nat.sub_0_r;cbn [nth_error Nat.leb];
  change (Ast.tNat (mkInd key 0) (NatLit.of_N fuel)) with (trans (number fuel));
  change (Ast.tNat (mkInd key 0) (NatLit.of_N x)) with (trans (number x));
  change (Ast.tNat (mkInd key 0) (NatLit.of_N n)) with (trans (number n));
  rewrite <- !TemplateConversionTranslation.trans_lift;rewrite !lift0_p;reflexivity.
Qed.
Lemma arithmetic_bit_zero_left fuel n proof :
 typing Σ Γ proof (arithmetic_predicate_call key bound (number 0) (number (N.succ fuel))) ->
 arithmetic_bit_worker_value (N.succ fuel) 0 n (trans proof) ≈
 trans (number (if bit_function operation false true then n else 0)).
Proof.
 intros typed.
 pose proof (conv_Sym _ _ _ _ _ _ (arithmetic_bit_successor_number fuel)) as expose.
 pose proof (conv_Refl _ _ _ _ _ (arithmetic_bit_number_typed 0)) as zero.
 pose proof (conv_Refl _ _ _ _ _ (arithmetic_bit_number_typed n)) as same.
 pose proof (arithmetic_measure_bound_transport wfΣ view found sprop_valid bound bound_typed Γ
  _ _ _ _ proof zero expose typed) as at_point.
 pose proof (arithmetic_bit_step_at_point bit_worker_left fuel 0 n proof at_point) as equation.
 rewrite arithmetic_bit_lhs_at_point in equation.
 unfold arithmetic_bit_worker_rhs in equation;fold operation in equation.
 destruct (bit_function operation false true) eqn:choice;
  cbn [Ast.subst List.map] in equation;try try rewrite !Nat.sub_0_r in equation;cbn [nth_error Nat.leb] in equation;
  try (change (Ast.tNat (mkInd key 0) (NatLit.of_N n)) with (trans (number n)) in equation;
       rewrite <- !TemplateConversionTranslation.trans_lift in equation;rewrite !lift0_p in equation).
 all: eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);
   [exact (arithmetic_bit_data_conversion _ _ _ _ _ _ proof expose zero same typed)|exact equation].
Qed.
Lemma arithmetic_bit_zero_right fuel x proof :
 typing Σ Γ proof (arithmetic_predicate_call key bound (number (N.succ x)) (number (N.succ fuel))) ->
 arithmetic_bit_worker_value (N.succ fuel) (N.succ x) 0 (trans proof) ≈
 trans (number (if bit_function operation true false then N.succ x else 0)).
Proof.
 intros typed.
 pose proof (conv_Sym _ _ _ _ _ _ (arithmetic_bit_successor_number fuel)) as expose_fuel.
 pose proof (conv_Sym _ _ _ _ _ _ (arithmetic_bit_successor_number x)) as expose_x.
 pose proof (conv_Refl _ _ _ _ _ (arithmetic_bit_number_typed 0)) as same.
 pose proof (arithmetic_measure_bound_transport wfΣ view found sprop_valid bound bound_typed Γ
  _ _ _ _ proof expose_x expose_fuel typed) as at_point.
 pose proof (arithmetic_bit_step_at_point bit_worker_right fuel x 0 proof at_point) as equation.
 rewrite arithmetic_bit_lhs_at_point in equation.
 unfold arithmetic_bit_worker_rhs in equation;fold operation in equation.
 destruct (bit_function operation true false) eqn:choice;
  cbn [arithmetic_raw_next arithmetic_raw_call Ast.mkApps Ast.subst List.map] in equation;
  try rewrite !Nat.sub_0_r in equation;cbn [nth_error Nat.leb] in equation;
  change (Ast.tNat (mkInd key 0) (NatLit.of_N x)) with (trans (number x)) in equation;
  try rewrite <- !TemplateConversionTranslation.trans_lift in equation;try rewrite !lift0_p in equation.
 - eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);
   [exact (arithmetic_bit_data_conversion _ _ _ _ _ _ proof expose_fuel expose_x same typed)|].
   eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);
   [exact equation|exact (arithmetic_worker_number_successor wfΣ view found local x)].
 - eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);
   [exact (arithmetic_bit_data_conversion _ _ _ _ _ _ proof expose_fuel expose_x same typed)|exact equation].
Qed.

Definition arithmetic_bit_half x := arithmetic_call key division (literal_nat_next key (number x)) (number 2).
Definition arithmetic_bit_parity x := arithmetic_boolean_call key boolean equal
 (arithmetic_call key remainder (literal_nat_next key (number x)) (number 2)) (number 1).
Lemma arithmetic_bit_half_typed x : typing Σ Γ (arithmetic_bit_half x) (literal_nat_type key).
Proof.
 apply (arithmetic_call_typing view found).
 - exact (arithmetic_closed_function wfΣ Γ division division_typed local).
 - exact (literal_rule_next_typing wfΣ Γ key md view (number x) local found (arithmetic_bit_number_typed x)).
 - exact (arithmetic_bit_number_typed 2).
Qed.
Lemma arithmetic_bit_rhs_at_point fuel x n proof :
 Ast.subst (map trans [proof;number n;number x;number fuel]) 0
  (arithmetic_bit_recursive_rhs (mkInd key 0) r) =
 Ast.mkApps r.(bit_worker_frame).(bit_frame_function)
  [Ast.mkApps r.(bit_function_term) [trans (number fuel);trans (arithmetic_bit_half x);
    trans (arithmetic_bit_half n);Ast.subst (map trans [proof;number n;number x;number fuel]) 0 r.(bit_recursive_proof)];
   trans (arithmetic_bit_parity x);trans (arithmetic_bit_parity n)].
Proof.
 assert (ew : trans function = r.(bit_function_term)) by exact (checked_measure_function_erasure _ _ _ _ descriptor).
 assert (ed : trans division = r.(bit_division).(entry_function)) by exact (entry_function_erased _ _ _ _ division_certificate).
 assert (er : trans remainder = r.(bit_remainder)) by exact (mod_function_erased _ _ _ _ _ modulus).
 assert (ee : trans equal = r.(bit_equality)) by exact (bit_equality_erased _ _ _ _ certificate).
 assert (ef : trans frame = r.(bit_worker_frame).(bit_frame_function)) by exact (bit_frame_function_erased _ frame_certificate).
 pose proof (arithmetic_worker_point_closed_substitution wfΣ [proof;number n;number x;number fuel] 0 function _ function_typed) as cw.
 pose proof (arithmetic_worker_point_closed_substitution wfΣ [proof;number n;number x;number fuel] 0 division _ division_typed) as cd.
 pose proof (arithmetic_worker_point_closed_substitution wfΣ [proof;number n;number x;number fuel] 0 remainder _ remainder_typed) as cr.
 pose proof (arithmetic_worker_point_closed_substitution wfΣ [proof;number n;number x;number fuel] 0 equal _ equal_typed) as ce.
 pose proof (arithmetic_worker_point_closed_substitution wfΣ [proof;number n;number x;number fuel] 0 frame _ frame_typed) as closed_frame.
 cbn [map List.map] in cw,cd,cr,ce,closed_frame.
 unfold arithmetic_bit_recursive_rhs,arithmetic_raw_call.
 rewrite <- ew,<- ed,<- er,<- ee,<- ef.
 repeat (rewrite TemplateConversionTranslation.template_subst_mkApps;cbn [map List.map]).
 fold function division remainder equal frame.
 rewrite cw,cd,cr,ce,closed_frame.
 unfold arithmetic_bit_half,arithmetic_bit_parity.
 rewrite !arithmetic_call_erasure,!arithmetic_boolean_call_erasure,!arithmetic_call_erasure.
 rewrite ew,ed,er,ee,ef.
 cbn [Ast.subst arithmetic_raw_next arithmetic_raw_call Ast.mkApps List.map literal_nat_next trans].
 rewrite !Nat.sub_0_r;cbn [nth_error Nat.leb].
 change (Ast.tNat (mkInd key 0) (NatLit.of_N fuel)) with (trans (number fuel)).
 change (Ast.tNat (mkInd key 0) (NatLit.of_N x)) with (trans (number x)).
 change (Ast.tNat (mkInd key 0) (NatLit.of_N n)) with (trans (number n)).
 rewrite <- !TemplateConversionTranslation.trans_lift;rewrite !lift0_p;reflexivity.
Qed.


Lemma arithmetic_bit_half_conversion x :
 ∥ convSpec0 typing Σ Γ (arithmetic_bit_half x) (number (N.succ x/2)) (literal_nat_type key) ∥.
Proof.
 destruct (arithmetic_bit_division_conversion (N.succ x) 2) as [computed].
 apply sq;eapply conv_Trans;[exact (wf_local_closed_context (wfΣ := wfΣ) local)| |exact computed].
 apply (arithmetic_call_congruence wfΣ view found);
 [exact (arithmetic_closed_function wfΣ _ _ division_typed local)|
  apply arithmetic_bit_successor_number|apply conv_Refl;apply arithmetic_bit_number_typed].
Qed.
Lemma arithmetic_bit_successor_parity x :
 ∥ convSpec0 typing Σ Γ (arithmetic_bit_parity x) (arithmetic_boolean boolean (N.odd (N.succ x)))
  (literal_nat_type boolean) ∥.
Proof.
 destruct (arithmetic_bit_parity_conversion (N.succ x)) as [computed].
 apply sq;eapply conv_Trans;[exact (wf_local_closed_context (wfΣ := wfΣ) local)| |exact computed].
 apply (arithmetic_boolean_call_congruence wfΣ view found bview bfound);
 [exact (arithmetic_boolean_closed_function wfΣ Γ equal equal_typed local)| |apply conv_Refl;apply arithmetic_bit_number_typed].
 apply (arithmetic_call_congruence wfΣ view found);
 [exact (arithmetic_closed_function wfΣ _ _ remainder_typed local)|
  apply arithmetic_bit_successor_number|apply conv_Refl;apply arithmetic_bit_number_typed].
Qed.
Lemma arithmetic_bit_positive_point fuel x n proof :
 typing Σ Γ proof (arithmetic_predicate_call key bound (number (N.succ x)) (number (N.succ fuel))) ->
 exists recursive, arithmetic_bit_bound_proof (N.succ x/2) fuel recursive /\
 (forall answer, arithmetic_bit_worker_value fuel (N.succ x/2) (N.succ n/2) recursive ≈ trans (number answer) ->
  arithmetic_bit_worker_value (N.succ fuel) (N.succ x) (N.succ n) (trans proof) ≈
   trans (number (bit_recompose (bit_function operation (N.odd (N.succ x)) (N.odd (N.succ n))) answer))).
Proof.
 intros typed.
 pose proof (conv_Sym _ _ _ _ _ _ (arithmetic_bit_successor_number fuel)) as expose_fuel.
 pose proof (conv_Sym _ _ _ _ _ _ (arithmetic_bit_successor_number x)) as expose_x.
 pose proof (conv_Sym _ _ _ _ _ _ (arithmetic_bit_successor_number n)) as expose_n.
 pose proof (arithmetic_measure_bound_transport wfΣ view found sprop_valid bound bound_typed Γ
  _ _ _ _ proof expose_x expose_fuel typed) as at_point.
 pose proof (arithmetic_bit_data_conversion _ _ _ _ _ _ proof expose_fuel expose_x expose_n typed) as expose.
 pose proof (arithmetic_bit_step_at_point bit_worker_step fuel x n proof at_point) as step.
 rewrite arithmetic_bit_lhs_at_point in step.
 cbn [arithmetic_bit_source_x arithmetic_bit_source_y arithmetic_bit_point_y] in step.
 unfold arithmetic_bit_worker_rhs in step;rewrite arithmetic_bit_rhs_at_point in step.
 destruct (arithmetic_bit_mapper_at_point fuel x n proof at_point) as [[recursive [recursive_typed recursive_erased]]].
 destruct (arithmetic_bit_half_conversion x) as [half_x].
 destruct (arithmetic_bit_half_conversion n) as [half_n].
 pose proof (conv_Refl _ _ _ _ _ (arithmetic_bit_number_typed fuel)) as same_fuel.
 pose proof (arithmetic_measure_bound_transport wfΣ view found sprop_valid bound bound_typed Γ
  _ _ _ _ recursive half_x same_fuel recursive_typed) as compact_bound.
 exists (trans recursive);split.
 - apply sq;exists recursive;split;[exact compact_bound|reflexivity].
 - intros answer recursive_result.
   set (call := arithmetic_measure_worker_application key bound function
    [number fuel;arithmetic_bit_half x;arithmetic_bit_half n;recursive]).
   assert (arguments : subslet Σ Γ [recursive;arithmetic_bit_half n;arithmetic_bit_half x;number fuel]
    (arithmetic_measure_worker_context key bound)).
   { apply (arithmetic_measure_arguments wfΣ bound bound_typed);
     [exact local|apply arithmetic_bit_number_typed|apply arithmetic_bit_half_typed|apply arithmetic_bit_half_typed|exact recursive_typed]. }
   pose proof (arithmetic_measure_application_typing wfΣ view found sprop_valid bound bound_typed
    Γ function [number fuel;arithmetic_bit_half x;arithmetic_bit_half n;recursive]
    local function_typed arguments) as call_typed.
   assert (erased_call : trans call = Ast.mkApps r.(bit_function_term)
    [trans (number fuel);trans (arithmetic_bit_half x);trans (arithmetic_bit_half n);trans recursive]).
   { unfold call;rewrite arithmetic_measure_application_erasure.
     assert (erased : trans function = r.(bit_function_term)) by
      exact (checked_measure_function_erasure _ _ _ _ descriptor).
     now rewrite erased. }
   assert (call_result : ∥ convSpec0 typing Σ Γ call (number answer) (literal_nat_type key) ∥).
   { eapply (arithmetic_worker_conversion_realize wfΣ hInj hHeads hNorm hComparison);[|exact call_typed|apply arithmetic_bit_number_typed|exact erased_call|reflexivity].
     eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);
      [exact (arithmetic_bit_data_conversion _ _ _ _ _ _ recursive same_fuel half_x half_n recursive_typed)|exact recursive_result]. }
   destruct call_result as [call_result].
   destruct (arithmetic_bit_successor_parity x) as [parity_x].
   destruct (arithmetic_bit_successor_parity n) as [parity_n].
   pose proof (arithmetic_bit_frame_arguments wfΣ view found bview bfound
    r.(bit_worker_frame) frame_certificate Γ local _ _ _ _ _ _ call_result parity_x parity_n) as frame_step.
   rewrite erased_call in frame_step;rewrite recursive_erased in frame_step.
   eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[exact expose|].
   eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[exact step|].
   eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[exact frame_step|].
   exact (arithmetic_bit_frame_numerical wfΣ hInj hHeads hNorm hComparison view found
    r.(bit_worker_frame) frame_certificate Γ local answer (N.odd (N.succ x)) (N.odd (N.succ n))).
Qed.


Theorem arithmetic_registered_bit_steps :
 arithmetic_erased_bit_steps (Σ := Σ) (Γ := Γ) (key := key) arithmetic_bit_bound_proof arithmetic_bit_worker_value operation.
Proof.
 intros fuel m n raw bounded [[proof [typed erased]]];subst raw.
 destruct (N.eqb_spec m 0) as [->|nonzero_m].
 - exact (arithmetic_bit_zero_left fuel n proof typed).
 - destruct (N.eqb_spec n 0) as [->|nonzero_n].
   + replace m with (N.succ (N.pred m)) in typed |- * by lia.
     exact (arithmetic_bit_zero_right fuel (N.pred m) proof typed).
   + replace m with (N.succ (N.pred m)) in typed |- * by lia.
     replace n with (N.succ (N.pred n)) by lia.
     exact (arithmetic_bit_positive_point fuel (N.pred m) (N.pred n) proof typed).
Qed.
Theorem arithmetic_registered_bit_worker_correct fuel m n raw :
 m < fuel -> arithmetic_bit_bound_proof m fuel raw ->
 arithmetic_bit_worker_value fuel m n raw ≈ trans (number (bit_result operation m n)).
Proof.
 exact (arithmetic_erased_bit_correct
  arithmetic_bit_bound_proof arithmetic_bit_worker_value operation arithmetic_registered_bit_steps fuel m n raw).
Qed.
Corollary arithmetic_registered_bit_initial_correct m n raw :
 arithmetic_bit_bound_proof m (N.succ m) raw ->
 arithmetic_bit_worker_value (N.succ m) m n raw ≈ trans (number (bit_result operation m n)).
Proof. apply arithmetic_registered_bit_worker_correct;exact (N.lt_succ_diag_r m). Qed.
Theorem arithmetic_registered_bit_call_correct fuel m n proof :
 m < fuel ->
 typing Σ Γ proof (arithmetic_predicate_call key bound (number m) (number fuel)) ->
 ∥ convSpec0 typing Σ Γ
  (arithmetic_measure_worker_application key bound function [number fuel;number m;number n;proof])
  (number (bit_result operation m n)) (literal_nat_type key) ∥.
Proof.
 intros bounded typed.
 assert (arguments : subslet Σ Γ [proof;number n;number m;number fuel]
  (arithmetic_measure_worker_context key bound)).
 { apply (arithmetic_measure_arguments wfΣ bound bound_typed);
   [exact local|apply arithmetic_bit_number_typed|apply arithmetic_bit_number_typed|
    apply arithmetic_bit_number_typed|exact typed]. }
 pose proof (arithmetic_measure_application_typing wfΣ view found sprop_valid bound bound_typed
  Γ function [number fuel;number m;number n;proof] local function_typed arguments) as call_typed.
 eapply (arithmetic_worker_conversion_typed_result wfΣ hInj hHeads hNorm hComparison
  view found local);[exact call_typed| |].
 - rewrite arithmetic_measure_application_erasure.
   unfold arithmetic_bit_worker_value.
   assert (erased : trans function = r.(bit_function_term)) by exact (checked_measure_function_erasure _ _ _ _ descriptor).
   now rewrite erased.
 - apply arithmetic_registered_bit_worker_correct;[exact bounded|].
   apply sq;exists proof;split;[exact typed|reflexivity].
Qed.
End Numerical.
