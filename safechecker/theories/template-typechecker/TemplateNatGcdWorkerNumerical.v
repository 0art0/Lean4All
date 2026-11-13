(* Distributed under the terms of the MIT license. *)
(** Numerical refinement of the fully registered gcd measure worker. Bound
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
 TemplateNatMeasureWorkerConversion TemplateNatGcdWorkerRegistration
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
 r (certificate : arithmetic_gcd_worker_certificate Σ key boolean r)
 Γ (local : wf_local Σ Γ).
Let descriptor := gcd_descriptor _ _ _ _ certificate.
Let bound := checked_measure_bound_function _ _ _ _ descriptor.
Let function := checked_measure_function _ _ _ _ descriptor.
Let bound_typed := checked_measure_bound_typing _ _ _ _ descriptor.
Let function_typed := checked_measure_function_typing _ _ _ _ descriptor.
Let sprop_valid := checked_measure_sprop_valid _ _ _ _ descriptor.
Let modulus := gcd_remainder_certificate _ _ _ _ certificate.
Let remainder := mod_source_function _ _ _ _ _ modulus.
Let remainder_typed := mod_function_typed _ _ _ _ _ modulus.
Local Abbreviation number n := (tNat (mkInd key 0) (NatLit.of_N n)).
Local Notation "l ≈ q" := (arithmetic_worker_conversion Σ Γ key l q) (at level 70).

Definition arithmetic_gcd_bound_proof m fuel raw : Prop :=
 ∥ ∑ proof, typing Σ Γ proof (arithmetic_predicate_call key bound (number m) (number fuel)) *
  (trans proof = raw) ∥.
Definition arithmetic_gcd_worker_value fuel m n proof :=
 Ast.mkApps r.(gcd_function) [trans (number fuel);trans (number m);trans (number n);proof].

Lemma arithmetic_gcd_number_typed n : typing Σ Γ (number n) (literal_nat_type key).
Proof. exact (type_Nat Σ Γ key _ md view local found). Qed.

Lemma arithmetic_gcd_remainder_conversion n m :
 ∥ convSpec0 typing Σ Γ (arithmetic_call key remainder (number n) (number m))
  (number (n mod m)) (literal_nat_type key) ∥.
Proof.
 destruct (arithmetic_mod_call_correct wfΣ hInj hHeads hNorm hComparison view found bview bfound
  r.(gcd_remainder_core) r.(gcd_remainder) modulus n m
  (gcd_remainder_role _ _ _ _ certificate)) as [converted].
 pose proof (conv_typing wfΣ _ _ _ _ converted) as [left right].
 apply sq. exact (convSpec0_weaken_ctx (wfΣ := wfΣ) local localenv_nil
  (subject_closed (wfΣ := wfΣ) left) (subject_closed (wfΣ := wfΣ) right)
  (type_closed (wfΣ := wfΣ) left) converted).
Qed.

Lemma arithmetic_gcd_substitution fuel m n proof :
 Ast.subst (map trans [proof;n;m;fuel]) 0
  (Ast.mkApps (trans function) [Ast.tRel 3;Ast.tRel 2;Ast.tRel 1;Ast.tRel 0]) =
 Ast.mkApps r.(gcd_function) [trans fuel;trans m;trans n;trans proof].
Proof.
 rewrite TemplateConversionTranslation.template_subst_mkApps.
 fold function.
 rewrite (arithmetic_worker_point_closed_substitution wfΣ [proof;n;m;fuel] 0 function _ function_typed).
 cbn [List.map Ast.subst List.nth_error].
 assert (erased : trans function = r.(gcd_function)) by exact (checked_measure_function_erasure _ _ _ _ descriptor).
 rewrite erased.
 rewrite !Nat.sub_0_r. cbn [nth_error].
 try rewrite <- !TemplateConversionTranslation.trans_lift.
 try rewrite !lift0_p. reflexivity.
Qed.

Lemma arithmetic_gcd_data_conversion fuel fuel' m m' n n' proof :
 convSpec0 typing Σ Γ fuel fuel' (literal_nat_type key) ->
 convSpec0 typing Σ Γ m m' (literal_nat_type key) ->
 convSpec0 typing Σ Γ n n' (literal_nat_type key) ->
 typing Σ Γ proof (arithmetic_predicate_call key bound m fuel) ->
 Ast.mkApps r.(gcd_function) [trans fuel;trans m;trans n;trans proof] ≈
 Ast.mkApps r.(gcd_function) [trans fuel';trans m';trans n';trans proof].
Proof.
 intros cfuel cm cn typed.
 pose proof (arithmetic_measure_data_arguments wfΣ view found sprop_valid bound bound_typed
  Γ fuel fuel' m m' n n' proof local cfuel cm cn typed) as related.
 pose proof (arithmetic_measure_call_arguments_conversion wfΣ view found sprop_valid bound bound_typed
  Γ function [proof;n;m;fuel] [proof;n';m';fuel'] local function_typed related) as converted.
 now rewrite !arithmetic_gcd_substitution in converted.
Qed.
Lemma arithmetic_gcd_point_arguments (positive : bool) fuel x n proof :
 typing Σ Γ proof (arithmetic_predicate_call key bound
  (if positive then literal_nat_next key (number x) else number 0)
  (literal_nat_next key (number fuel))) ->
 subslet Σ Γ [proof;number n;number x;number fuel]
  (arithmetic_measure_step_context key bound positive).
Proof.
 intros typed. eapply (arithmetic_measure_bounded_arguments wfΣ bound bound_typed);
 [exact local|apply arithmetic_gcd_number_typed|apply arithmetic_gcd_number_typed|
  apply arithmetic_gcd_number_typed|].
 destruct positive;cbn [arithmetic_measure_step_input literal_nat_next subst0 subst List.map];
  rewrite !Nat.sub_0_r;cbn [nth_error];try rewrite !lift0_p;exact typed.
Qed.

Lemma arithmetic_gcd_step_at_point (positive : bool) fuel x n proof :
 typing Σ Γ proof (arithmetic_predicate_call key bound
  (if positive then literal_nat_next key (number x) else number 0)
  (literal_nat_next key (number fuel))) ->
 Ast.subst (map trans [proof;number n;number x;number fuel]) 0
  (arithmetic_raw_measure_step_lhs (mkInd key 0) r.(gcd_function) positive) ≈
 Ast.subst (map trans [proof;number n;number x;number fuel]) 0
  (if positive then arithmetic_gcd_recursive_rhs (mkInd key 0) r else Ast.tRel 1).
Proof.
 intros typed.
 eapply (arithmetic_worker_conversion_substitution wfΣ);
 [exact local|exact (arithmetic_gcd_point_arguments positive fuel x n proof typed)|].
 destruct positive;[exact (gcd_successor_equation _ _ _ _ certificate)|
  exact (gcd_zero_equation _ _ _ _ certificate)].
Qed.

Lemma arithmetic_gcd_mapper_at_point fuel x n proof :
 typing Σ Γ proof (arithmetic_predicate_call key bound
  (literal_nat_next key (number x)) (literal_nat_next key (number fuel))) ->
 ∥ ∑ recursive, typing Σ Γ recursive (arithmetic_predicate_call key bound
  (arithmetic_call key remainder (number n) (literal_nat_next key (number x))) (number fuel)) *
  (trans recursive = Ast.subst (map trans [proof;number n;number x;number fuel]) 0 r.(gcd_recursive_proof)) ∥.
Proof.
 intros typed.
 set (points := [proof;number n;number x;number fuel]).
 pose proof (arithmetic_gcd_point_arguments true fuel x n proof typed) as arguments.
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local (gcd_mapper_typed _ _ _ _ certificate)) as here.
 pose proof (substitution_prop (wfΣ := wfΣ) (Γ := Γ)
  (Γ' := arithmetic_measure_step_context key bound true) (Δ := []) (s := points)
  arguments local here) as instance.
 cbn [app_context subst_context List.map] in instance.
 change (typing Σ Γ (subst0 points (gcd_mapper _ _ _ _ certificate))
  (subst0 points (arithmetic_gcd_recursive_type key bound remainder))) in instance.
 unfold arithmetic_gcd_recursive_type in instance.
 rewrite (arithmetic_measure_predicate_substitution wfΣ bound bound_typed) in instance.
 assert (unchanged : subst0 points remainder = remainder).
 { rewrite subst0_inst. exact (inst_closed0 _ _ (subject_closed (wfΣ := wfΣ) remainder_typed)). }
 unfold arithmetic_call,arithmetic_apply in instance.
 cbn [points subst0 subst List.map literal_nat_next literal_nat_type] in instance.
 cbn [subst0] in unchanged. rewrite unchanged in instance.
 rewrite !Nat.sub_0_r in instance;cbn [nth_error] in instance;try rewrite !lift0_p in instance.
 apply sq;exists (subst0 points (gcd_mapper _ _ _ _ certificate));split.
 - exact instance.
 - unfold subst0;rewrite TemplateConversionTranslation.trans_subst.
   now rewrite (gcd_mapper_erased _ _ _ _ certificate).
Qed.
Lemma arithmetic_gcd_successor_number n :
 convSpec0 typing Σ Γ (literal_nat_next key (number n)) (number (N.succ n)) (literal_nat_type key).
Proof.
 pose proof (literal_rule_conversion wfΣ Γ key md view (NatLit.succ (NatLit.of_N n)) local found) as converted.
 unfold nat_literal_view in converted;rewrite NatLit.pred_view_succ in converted.
 exact (conv_Sym _ _ _ _ _ _ converted).
Qed.

Lemma arithmetic_gcd_lhs_at_point positive fuel x n proof :
 Ast.subst (map trans [proof;number n;number x;number fuel]) 0
  (arithmetic_raw_measure_step_lhs (mkInd key 0) r.(gcd_function) positive) =
 Ast.mkApps r.(gcd_function) [trans (literal_nat_next key (number fuel));
  trans (if positive then literal_nat_next key (number x) else number 0);trans (number n);trans proof].
Proof.
 assert (erased : trans function = r.(gcd_function)) by exact (checked_measure_function_erasure _ _ _ _ descriptor).
 unfold arithmetic_raw_measure_step_lhs.
 rewrite <- erased,TemplateConversionTranslation.template_subst_mkApps.
 rewrite (arithmetic_worker_point_closed_substitution wfΣ [proof;number n;number x;number fuel] 0 function _ function_typed).
 rewrite erased.
 destruct positive;cbn [arithmetic_raw_measure_step_input arithmetic_raw_next arithmetic_raw_call Ast.mkApps
  arithmetic_raw_nat Ast.subst List.map literal_nat_next trans];
  rewrite !Nat.sub_0_r;cbn [nth_error Nat.leb];
  change (Ast.tNat (mkInd key 0) (NatLit.of_N fuel)) with (trans (number fuel));
  change (Ast.tNat (mkInd key 0) (NatLit.of_N x)) with (trans (number x));
  change (Ast.tNat (mkInd key 0) (NatLit.of_N n)) with (trans (number n));
  rewrite <- !TemplateConversionTranslation.trans_lift;rewrite !lift0_p;reflexivity.
Qed.

Lemma arithmetic_gcd_rhs_at_point fuel x n proof :
 Ast.subst (map trans [proof;number n;number x;number fuel]) 0
  (arithmetic_gcd_recursive_rhs (mkInd key 0) r) =
 Ast.mkApps r.(gcd_function) [trans (number fuel);
  trans (arithmetic_call key remainder (number n) (literal_nat_next key (number x)));
  trans (literal_nat_next key (number x));
  Ast.subst (map trans [proof;number n;number x;number fuel]) 0 r.(gcd_recursive_proof)].
Proof.
 assert (ef : trans function = r.(gcd_function)) by exact (checked_measure_function_erasure _ _ _ _ descriptor).
 assert (er : trans remainder = r.(gcd_remainder)) by exact (mod_function_erased _ _ _ _ _ modulus).
 pose proof (arithmetic_worker_point_closed_substitution wfΣ [proof;number n;number x;number fuel] 0 function _ function_typed) as closed_function.
 pose proof (arithmetic_worker_point_closed_substitution wfΣ [proof;number n;number x;number fuel] 0 remainder _ remainder_typed) as closed_remainder.
 cbn [map List.map] in closed_function,closed_remainder.
 unfold arithmetic_gcd_recursive_rhs,arithmetic_raw_call.
 rewrite <- ef,<- er.
 repeat (rewrite TemplateConversionTranslation.template_subst_mkApps;cbn [map List.map]).
 fold function remainder.
 rewrite closed_function,closed_remainder.
 rewrite ef,arithmetic_call_erasure.
 cbn [arithmetic_raw_next arithmetic_raw_call Ast.mkApps Ast.subst List.map literal_nat_next trans].
 rewrite !Nat.sub_0_r;cbn [nth_error Nat.leb];
  change (Ast.tNat (mkInd key 0) (NatLit.of_N fuel)) with (trans (number fuel));
  change (Ast.tNat (mkInd key 0) (NatLit.of_N x)) with (trans (number x));
  change (Ast.tNat (mkInd key 0) (NatLit.of_N n)) with (trans (number n));
  rewrite <- !TemplateConversionTranslation.trans_lift;rewrite !lift0_p;reflexivity.
Qed.
Lemma arithmetic_gcd_positive_point fuel x n proof :
 typing Σ Γ proof (arithmetic_predicate_call key bound (number (N.succ x)) (number (N.succ fuel))) ->
 exists recursive_proof, arithmetic_gcd_bound_proof (n mod N.succ x) fuel recursive_proof /\
  arithmetic_gcd_worker_value (N.succ fuel) (N.succ x) n (trans proof) ≈
  arithmetic_gcd_worker_value fuel (n mod N.succ x) (N.succ x) recursive_proof.
Proof.
 intros typed.
 pose proof (arithmetic_gcd_successor_number fuel) as counter.
 pose proof (arithmetic_gcd_successor_number x) as input.
 pose proof (conv_Sym _ _ _ _ _ _ counter) as counter_back.
 pose proof (conv_Sym _ _ _ _ _ _ input) as input_back.
 pose proof (arithmetic_measure_bound_transport wfΣ view found sprop_valid bound bound_typed
  Γ _ _ _ _ proof input_back counter_back typed) as exposed.
 pose proof (arithmetic_gcd_data_conversion _ _ _ _ _ _ proof counter_back input_back
  (conv_Refl _ _ _ _ _ (arithmetic_gcd_number_typed n)) typed) as initial.
 pose proof (arithmetic_gcd_step_at_point true fuel x n proof exposed) as step.
 rewrite arithmetic_gcd_lhs_at_point,arithmetic_gcd_rhs_at_point in step.
 destruct (arithmetic_gcd_mapper_at_point fuel x n proof exposed) as [[recursive [mapped erased]]].
 rewrite <- erased in step.
 assert (computed : ∥ convSpec0 typing Σ Γ
  (arithmetic_call key remainder (number n) (literal_nat_next key (number x)))
  (number (n mod N.succ x)) (literal_nat_type key) ∥).
 { destruct (arithmetic_gcd_remainder_conversion n (N.succ x)) as [answer]. apply sq;
   eapply conv_Trans;[exact (wf_local_closed_context (wfΣ := wfΣ) local)| |exact answer].
   exact (arithmetic_call_congruence wfΣ view found Γ remainder _ _ _ _
    (arithmetic_closed_function wfΣ Γ remainder remainder_typed local)
    (conv_Refl _ _ _ _ _ (arithmetic_gcd_number_typed n)) input). }
 destruct computed as [computed].
 pose proof (arithmetic_measure_bound_transport wfΣ view found sprop_valid bound bound_typed
  Γ _ _ _ _ recursive computed (conv_Refl _ _ _ _ _ (arithmetic_gcd_number_typed fuel)) mapped) as bounded.
 exists (trans recursive);split.
 - apply sq;exists recursive;split;[exact bounded|reflexivity].
 - unfold arithmetic_gcd_worker_value.
   eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[exact initial|].
   eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[exact step|].
   exact (arithmetic_gcd_data_conversion _ _ _ _ _ _ recursive
    (conv_Refl _ _ _ _ _ (arithmetic_gcd_number_typed fuel)) computed input mapped).
Qed.
Lemma arithmetic_gcd_zero_point fuel n proof :
 typing Σ Γ proof (arithmetic_predicate_call key bound (number 0) (number (N.succ fuel))) ->
 arithmetic_gcd_worker_value (N.succ fuel) 0 n (trans proof) ≈ trans (number n).
Proof.
 intros typed.
 pose proof (conv_Sym _ _ _ _ _ _ (arithmetic_gcd_successor_number fuel)) as counter.
 pose proof (conv_Refl _ _ _ _ _ (arithmetic_gcd_number_typed 0)) as zero.
 pose proof (arithmetic_measure_bound_transport wfΣ view found sprop_valid bound bound_typed
  Γ _ _ _ _ proof zero counter typed) as exposed.
 pose proof (arithmetic_gcd_data_conversion _ _ _ _ _ _ proof counter zero
  (conv_Refl _ _ _ _ _ (arithmetic_gcd_number_typed n)) typed) as initial.
 pose proof (arithmetic_gcd_step_at_point false fuel 0 n proof exposed) as step.
 rewrite arithmetic_gcd_lhs_at_point in step.
 assert (stop : Ast.subst (map trans [proof;number n;number 0;number fuel]) 0 (Ast.tRel 1) = trans (number n)).
 { cbn [map List.map Ast.subst]. rewrite Nat.sub_0_r. cbn [nth_error Nat.leb]. reflexivity. }
 rewrite stop in step.
 eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[exact initial|exact step].
Qed.

Theorem arithmetic_registered_gcd_steps :
 arithmetic_erased_gcd_steps (Σ := Σ) (Γ := Γ) (key := key) arithmetic_gcd_bound_proof arithmetic_gcd_worker_value.
Proof.
 intros fuel m n raw bounded [[proof [typed erased]]]. subst raw.
 destruct (N.eqb_spec m 0) as [->|nonzero].
 - exact (arithmetic_gcd_zero_point fuel n proof typed).
 - replace m with (N.succ (N.pred m)) in typed |- * by lia.
   exact (arithmetic_gcd_positive_point fuel (N.pred m) n proof typed).
Qed.

Theorem arithmetic_registered_gcd_worker_correct fuel m n raw :
 m < fuel -> arithmetic_gcd_bound_proof m fuel raw ->
 arithmetic_gcd_worker_value fuel m n raw ≈ trans (number (N.gcd m n)).
Proof.
 exact (arithmetic_erased_gcd_correct wfΣ hInj hHeads hNorm hComparison
  arithmetic_gcd_bound_proof arithmetic_gcd_worker_value arithmetic_registered_gcd_steps fuel m n raw).
Qed.

Corollary arithmetic_registered_gcd_initial_correct m n raw :
 arithmetic_gcd_bound_proof m (N.succ m) raw ->
 arithmetic_gcd_worker_value (N.succ m) m n raw ≈ trans (number (N.gcd m n)).
Proof. apply arithmetic_registered_gcd_worker_correct;exact (N.lt_succ_diag_r m). Qed.
Theorem arithmetic_registered_gcd_call_correct fuel m n proof :
 m < fuel ->
 typing Σ Γ proof (arithmetic_predicate_call key bound (number m) (number fuel)) ->
 ∥ convSpec0 typing Σ Γ
  (arithmetic_measure_worker_application key bound function [number fuel;number m;number n;proof])
  (number (N.gcd m n)) (literal_nat_type key) ∥.
Proof.
 intros bounded typed.
 assert (arguments : subslet Σ Γ [proof;number n;number m;number fuel]
  (arithmetic_measure_worker_context key bound)).
 { apply (arithmetic_measure_arguments wfΣ bound bound_typed);
   [exact local|apply arithmetic_gcd_number_typed|apply arithmetic_gcd_number_typed|
    apply arithmetic_gcd_number_typed|exact typed]. }
 pose proof (arithmetic_measure_application_typing wfΣ view found sprop_valid bound bound_typed
  Γ function [number fuel;number m;number n;proof] local function_typed arguments) as call_typed.
 eapply (arithmetic_worker_conversion_typed_result wfΣ hInj hHeads hNorm hComparison
  view found local);[exact call_typed| |].
 - rewrite arithmetic_measure_application_erasure.
   unfold arithmetic_gcd_worker_value.
   assert (erased : trans function = r.(gcd_function)) by exact (checked_measure_function_erasure _ _ _ _ descriptor).
   now rewrite erased.
 - apply arithmetic_registered_gcd_worker_correct;[exact bounded|].
   apply sq;exists proof;split;[exact typed|reflexivity].
Qed.
End Numerical.
