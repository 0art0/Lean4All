(* Distributed under the terms of the MIT license. *)
(** Instantiating a registered decision frame preserves its actual dependent
    argument typings. Its comparison is connected to binary less-equal by
    the independently checked open equations, not by the function name. *)
From Stdlib Require Import NArith Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatLiteralShape
 PCUICNatLiteralTyping PCUICNatLiteralSyntax PCUICNatArithmetic PCUICNatBoolean
 PCUICNatPredicates PCUICNatContinuations PCUICNatChoice PCUICNatWorkerBound PCUICNatWorkerEntry PCUICNatWorkerSignature PCUICNatBooleanFrame PCUICSubslet
 PCUICAnnotatedCumulTyping PCUICClosedTyp PCUICClosed PCUICLiftSubst
 PCUICSubstitution PCUICSubstCongr PCUICWeakeningTyp PCUICSigmaCalculus PCUICInstConv PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNatWorkerRegistration TemplateNatWorkerEntryRegistration TemplateNatWorkerDependencies
 TemplateNatWorkerFunction TemplateNatWorkerConversion TemplateNatBooleanFrameValidation
 TemplateNatArithmeticValidation TemplateNatBooleanValidation TemplateConversionFoundations
 TemplateConversionVerdicts TemplateNatWorkerBranch TemplateNatWorkerCodes TemplateNatWorkerPositive TemplateNatWorkerBound TemplateNatWorkerPoint TemplateNatModWrapperRegistration TemplateNatWorkerDataBranch TemplateNatWorkerEntryResult.
Local Open Scope type_scope.

Lemma arithmetic_mod_arguments_shape {cf : checker_flags} {gc : GuardChecker}
 Σ key boolean e function (certificate : arithmetic_mod_certificate Σ key boolean e function) :
 ∑ P b map_yes map_no yes no,
 mod_source_arguments _ _ _ _ _ certificate = [P;b;map_yes;map_no;yes;no].
Proof.
 pose proof (mod_arguments_erased _ _ _ _ _ certificate) as erased.
 unfold arithmetic_mod_arguments in erased.
 destruct (mod_source_arguments _ _ _ _ _ certificate) as [|P [|b [|map_yes [|map_no [|yes [|no rest]]]]]];
 cbn [map] in erased;try discriminate.
 destruct rest;cbn [map] in erased;[|discriminate].
 exists P,b,map_yes,map_no,yes,no;reflexivity.
Qed.

Section ModResult.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 {boolean bmd} (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)).

Lemma arithmetic_mod_frame_arguments e function
 (certificate : arithmetic_mod_certificate Σ key boolean e function)
 Γ x divisor : wf_local Σ Γ ->
 subslet Σ Γ (map (subst0 [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x])
   (List.rev (mod_source_arguments _ _ _ _ _ certificate)))
  (arithmetic_boolean_frame_context key boolean
    (checked_frame_negate _ _ _ _ (registered_frame_body _ _ _ _ (entry_registered_worker _ _ _ _ (mod_core_certificate _ _ _ _ _ certificate))))
    (checked_frame_positive _ _ _ _ (registered_frame_body _ _ _ _ (entry_registered_worker _ _ _ _ (mod_core_certificate _ _ _ _ _ certificate))))
    (checked_frame_negative _ _ _ _ (registered_frame_body _ _ _ _ (entry_registered_worker _ _ _ _ (mod_core_certificate _ _ _ _ _ certificate))))).
Proof.
 intros local.
 set (frame := registered_frame_body _ _ _ _ (entry_registered_worker _ _ _ _ (mod_core_certificate _ _ _ _ _ certificate))).
 assert (points : subslet Σ Γ [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x] (arithmetic_two_context key)).
 { eapply cons_let_ass;[|exact (type_Nat Σ Γ key divisor md view local found)].
   eapply cons_let_ass;[constructor|exact (type_Nat Σ Γ key x md view local found)]. }
 eapply (arithmetic_worker_arguments_substitute wfΣ);[exact local| |reflexivity|exact points|exact (mod_arguments_typed _ _ _ _ _ certificate)].
 exact (typing_wf_local (checked_frame_body_typed _ _ _ _ frame)).
Qed.
Lemma arithmetic_mod_comparison e function
 (certificate : arithmetic_mod_certificate Σ key boolean e function)
 x divisor P b map_yes map_no yes no :
 mod_source_arguments _ _ _ _ _ certificate = [P;b;map_yes;map_no;yes;no] ->
 ∥ convSpec0 typing Σ [] (subst0 [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x] b)
  (arithmetic_boolean boolean (NatLit.leb divisor (NatLit.succ x))) (literal_nat_type boolean) ∥.
Proof.
 intros shape.
 set (base := entry_registered_worker _ _ _ _ (mod_core_certificate _ _ _ _ _ certificate)).
 set (comparison := registered_comparison _ _ _ _ base).
 pose proof (registered_comparison_typed _ _ _ _ base) as comparison_typed.
 pose proof (arithmetic_mod_frame_arguments e function certificate [] x divisor localenv_nil) as arguments.
 rewrite shape in arguments;cbn [List.rev List.app map] in arguments.
 pose proof (arithmetic_worker_point_comparison_typed _ _ _ _ _ _ _ _ _ _ arguments) as typed_b.
 set (xt := tNat (mkInd key 0) x). set (dt := tNat (mkInd key 0) divisor).
 assert (tx : typing Σ [] xt (literal_nat_type key)) by exact (type_Nat Σ [] key x md view localenv_nil found).
 assert (td : typing Σ [] dt (literal_nat_type key)) by exact (type_Nat Σ [] key divisor md view localenv_nil found).
 pose proof (literal_rule_next_typing wfΣ [] key md view xt localenv_nil found tx) as tnext.
 pose proof (arithmetic_boolean_call_typing view found bview bfound [] comparison dt
  (literal_nat_next key xt) comparison_typed td tnext) as typed_call.
 assert (same : trans (subst0 [dt;xt] b) = trans
  (arithmetic_boolean_call key boolean comparison dt (literal_nat_next key xt))).
 { pose proof (mod_arguments_erased _ _ _ _ _ certificate) as erased.
   rewrite shape in erased;cbn [arithmetic_mod_arguments map] in erased.
   injection erased as _ compared _ _ _ _.
   rewrite arithmetic_worker_point_erasure,compared.
   rewrite <- (registered_comparison_erased _ _ _ _ base).
   unfold arithmetic_raw_call;rewrite TemplateConversionTranslation.template_subst_mkApps.
   fold comparison.
   rewrite (arithmetic_worker_point_closed_substitution wfΣ [dt;xt] 0 comparison _ comparison_typed).
   rewrite arithmetic_boolean_call_erasure;reflexivity. }
 destruct (TemplateConversionErasureCoherence.template_erasure_structural_coherence
  wfΣ hInj hHeads hNorm hComparison same typed_b typed_call (chain_nil _ _ _)) as [coherent].
 pose proof (literal_rule_conversion wfΣ [] key md view (NatLit.succ x) localenv_nil found) as next.
 unfold nat_literal_view in next;rewrite NatLit.pred_view_succ in next.
 pose proof (arithmetic_boolean_call_congruence wfΣ view found bview bfound [] comparison
  dt dt (literal_nat_next key xt) (tNat (mkInd key 0) (NatLit.succ x))
  comparison_typed (conv_Refl _ _ _ _ _ td) (conv_Sym _ _ _ _ _ _ next)) as compact.
 pose proof (arithmetic_open_boolean_instances wfΣ view found bview bfound natural_less_equal
  comparison comparison_typed (registered_comparison_laws _ _ _ _ base) [] localenv_nil) as laws.
 pose proof (arithmetic_boolean_conversion wfΣ [] natural_less_equal comparison localenv_nil laws divisor (NatLit.succ x)) as calculated.
 apply sq;eapply conv_Trans;[constructor|exact coherent|].
 eapply conv_Trans;[constructor|exact compact|exact calculated].
Qed.
Lemma arithmetic_mod_frame_composition e function
 (certificate : arithmetic_mod_certificate Σ key boolean e function) points :
 Ast.subst (map trans points) 0 (arithmetic_mod_rhs (mkInd key 0) e) =
 Ast.subst (map trans (map (subst0 points) (List.rev (mod_source_arguments _ _ _ _ _ certificate))))
   0 e.(entry_registration).(registration_frame).
Proof.
 set (frame := registered_frame_body _ _ _ _ (entry_registered_worker _ _ _ _ (mod_core_certificate _ _ _ _ _ certificate))).
 pose proof (arithmetic_worker_point_substitutions points
   (List.rev (mod_source_arguments _ _ _ _ _ certificate)) (checked_frame_body _ _ _ _ frame)) as compose.
 assert (closed : closedn (List.length (List.rev (mod_source_arguments _ _ _ _ _ certificate)))
   (checked_frame_body _ _ _ _ frame)).
 { pose proof (subject_closed (wfΣ := wfΣ) (checked_frame_body_typed _ _ _ _ frame)) as body_closed.
   destruct (arithmetic_mod_arguments_shape Σ key boolean e function certificate)
     as [P [b [my [mn [yes [no shape]]]]]].
   rewrite shape;cbn [List.length List.rev List.app];exact body_closed. }
 specialize (compose closed).
 destruct (checked_frame_erasures _ _ _ _ frame) as [_ [_ [_ body_erased]]].
 rewrite body_erased,List.map_rev,(mod_arguments_erased _ _ _ _ _ certificate) in compose.
 exact compose.
Qed.
Definition arithmetic_mod_branch_value e function
 (certificate : arithmetic_mod_certificate Σ key boolean e function) x divisor (bit : bool) :=
 let next := literal_nat_next key (tNat (mkInd key 0) x) in
 if bit then arithmetic_call key (entry_source_function _ _ _ _ (mod_core_certificate _ _ _ _ _ certificate))
   next (tNat (mkInd key 0) divisor)
 else next.
Lemma arithmetic_mod_branch_typed e function
 (certificate : arithmetic_mod_certificate Σ key boolean e function) x divisor bit :
 typing Σ [] (arithmetic_mod_branch_value e function certificate x divisor bit) (literal_nat_type key).
Proof.
 assert (tx : typing Σ [] (tNat (mkInd key 0) x) (literal_nat_type key))
  by exact (type_Nat Σ [] key x md view localenv_nil found).
 pose proof (literal_rule_next_typing wfΣ [] key md view _ localenv_nil found tx) as next.
 destruct bit;cbn [arithmetic_mod_branch_value];[|exact next].
 eapply (arithmetic_call_typing view found);[exact (entry_function_typed _ _ _ _ (mod_core_certificate _ _ _ _ _ certificate))|exact next|].
 exact (type_Nat Σ [] key divisor md view localenv_nil found).
Qed.
Lemma arithmetic_mod_branch_erased e function
 (certificate : arithmetic_mod_certificate Σ key boolean e function)
 x divisor P b map_yes map_no yes no (bit : bool) :
 mod_source_arguments _ _ _ _ _ certificate = [P;b;map_yes;map_no;yes;no] ->
 let points := [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x] in
 let frame := registered_frame_body _ _ _ _ (entry_registered_worker _ _ _ _ (mod_core_certificate _ _ _ _ _ certificate)) in
 trans (subst0 points (if bit then yes else no)) = Ast.tLambda arithmetic_proof_binder
  (trans (if bit then subst0 points P else arithmetic_code_apply (tSort sSProp)
    (checked_frame_negate _ _ _ _ frame) (subst0 points P)))
  (trans (arithmetic_mod_branch_value e function certificate x divisor bit)).
Proof.
 cbn zeta;intros shape.
 set (core := mod_core_certificate _ _ _ _ _ certificate).
 set (frame := registered_frame_body _ _ _ _ (entry_registered_worker _ _ _ _ core)).
 set (points := [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x]).
 pose proof (mod_arguments_erased _ _ _ _ _ certificate) as erased.
 rewrite shape in erased;cbn [map arithmetic_mod_arguments] in erased.
 injection erased as prop_erased _ _ _ yes_erased no_erased.
 assert (core_lifted : Ast.lift0 1 e.(entry_function) = e.(entry_function)).
 { rewrite <- (entry_function_erased _ _ _ _ core), <- TemplateConversionTranslation.trans_lift.
   rewrite (lift_closed 1 0 _ (subject_closed (entry_function_typed _ _ _ _ core)));reflexivity. }
 pose proof (arithmetic_worker_point_closed_substitution wfΣ points 1
  _ _ (entry_function_typed _ _ _ _ core)) as core_closed.
 rewrite (entry_function_erased _ _ _ _ core) in core_closed.
 pose proof (arithmetic_worker_point_closed_substitution wfΣ points 0
  _ _ (checked_frame_negate_typed _ _ _ _ frame)) as negate_closed.
 destruct (checked_frame_erasures _ _ _ _ frame) as [negate_erased rest].
 rewrite negate_erased in negate_closed.
 destruct bit;rewrite arithmetic_worker_point_erasure;[rewrite yes_erased|rewrite no_erased];
 cbn [Ast.subst];try rewrite arithmetic_worker_point_erasure,prop_erased.
 - unfold TemplateSyntaxSharing.shared_lift, TemplateSyntaxSharing.syntax_equal.
   rewrite core_lifted.
   unfold arithmetic_mod_branch_value;fold core;rewrite arithmetic_call_erasure,(entry_function_erased _ _ _ _ core).
   unfold arithmetic_raw_call;rewrite TemplateConversionTranslation.template_subst_mkApps,core_closed.
   reflexivity.
 - unfold arithmetic_code_apply;cbn [trans]. rewrite negate_erased.
   f_equal.
   change (Ast.subst (map trans points) 0
    (Ast.mkApps e.(entry_registration).(registration_negate) [arithmetic_mod_condition (mkInd key 0) e]) =
    Ast.mkApps e.(entry_registration).(registration_negate) [trans (subst0 points P)]).
   rewrite TemplateConversionTranslation.template_subst_mkApps,negate_closed.
   rewrite arithmetic_worker_point_erasure,prop_erased;reflexivity.
Qed.
Theorem arithmetic_mod_numerical_frame e function
 (certificate : arithmetic_mod_certificate Σ key boolean e function) x divisor :
 e.(entry_registration).(registration_quotient) = false ->
 let points := [tNat (mkInd key 0) (NatLit.of_N divisor);tNat (mkInd key 0) (NatLit.of_N x)] in
 arithmetic_worker_conversion Σ [] key
  (Ast.subst (map trans (map (subst0 points) (List.rev (mod_source_arguments _ _ _ _ _ certificate))))
    0 e.(entry_registration).(registration_frame))
  (Ast.tNat (mkInd key 0) (NatLit.of_N (N.succ x mod divisor))).
Proof.
 cbn zeta;intros role.
 set (core := mod_core_certificate _ _ _ _ _ certificate).
 set (base := entry_registered_worker _ _ _ _ core).
 set (frame := registered_frame_body _ _ _ _ base).
 set (points := [tNat (mkInd key 0) (NatLit.of_N divisor);tNat (mkInd key 0) (NatLit.of_N x)]).
 destruct (arithmetic_mod_arguments_shape Σ key boolean e function certificate)
  as [P [b [my [mn [yes [no shape]]]]]].
 pose proof (arithmetic_mod_frame_arguments e function certificate []
  (NatLit.of_N x) (NatLit.of_N divisor) localenv_nil) as arguments.
 rewrite shape in arguments |- *;cbn [List.rev List.app map] in arguments |- *.
 destruct (arithmetic_mod_comparison e function certificate (NatLit.of_N x) (NatLit.of_N divisor) P b my mn yes no shape) as [comparison].
 set (bit := NatLit.leb (NatLit.of_N divisor) (NatLit.succ (NatLit.of_N x))) in *.
 assert (boundary : arithmetic_frame_boundary_certificate
  e.(entry_registration).(registration_negate) e.(entry_registration).(registration_positive)
  e.(entry_registration).(registration_negative) e.(entry_registration).(registration_frame)
  frame bit (if bit then registered_yes_argument _ _ _ _ base else registered_no_argument _ _ _ _ base)).
 { destruct bit;[exact (registered_yes_equation _ _ _ _ base)|exact (registered_no_equation _ _ _ _ base)]. }
 pose proof (arithmetic_mod_branch_erased e function certificate (NatLit.of_N x)
  (NatLit.of_N divisor) P b my mn yes no bit shape) as handler.
 assert (selected : arithmetic_worker_conversion Σ [] key
  (Ast.subst (map trans (map (subst0 points) [no;yes;mn;my;b;P])) 0 e.(entry_registration).(registration_frame))
  (trans (arithmetic_mod_branch_value e function certificate (NatLit.of_N x) (NatLit.of_N divisor) bit))).
 { eapply (arithmetic_worker_frame_data_branch wfΣ hInj hHeads hNorm hComparison view found
    [] boolean _ _ _ _ frame _ _ bit _ _ _ _ _
    (arithmetic_mod_branch_value e function certificate (NatLit.of_N x) (NatLit.of_N divisor) bit)).
   - exact boundary.
   - constructor.
   - exact arguments.
   - exact comparison.
   - exact (arithmetic_mod_branch_typed e function certificate _ _ bit).
   - destruct bit;exact handler. }
 eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[exact selected|].
 pose proof (literal_rule_conversion wfΣ [] key md view (NatLit.succ (NatLit.of_N x)) localenv_nil found) as next.
 unfold nat_literal_view in next;rewrite NatLit.pred_view_succ in next.
 destruct bit eqn:chosen;cbn [arithmetic_mod_branch_value].
 - destruct (arithmetic_worker_entry_call_correct wfΣ hInj hHeads hNorm hComparison view found bview bfound
    e core [] (N.succ x) divisor localenv_nil) as [computed].
   rewrite role in computed.
   assert (typed_core : typing Σ [] (entry_source_function _ _ _ _ core) (arithmetic_binary_type key))
    by exact (entry_function_typed _ _ _ _ core).
   assert (td : typing Σ [] (tNat (mkInd key 0) (NatLit.of_N divisor)) (literal_nat_type key))
    by exact (type_Nat Σ [] key _ md view localenv_nil found).
   apply sq;refine {| worker_conversion_left := _; worker_conversion_right := tNat (mkInd key 0) (NatLit.of_N (N.succ x mod divisor));
     worker_conversion_left_erasure := eq_refl;worker_conversion_right_erasure := eq_refl |}.
   eapply conv_Trans;[constructor| |exact computed].
   eapply (arithmetic_call_congruence wfΣ view found);[exact typed_core|now apply conv_Sym|now apply conv_Refl].
 - assert (small : (N.succ x < divisor)%N).
   { unfold bit in chosen;change (N.leb divisor (N.succ x) = false) in chosen;now apply N.leb_gt in chosen. }
   rewrite N.mod_small by exact small.
   apply sq;refine {| worker_conversion_equation := conv_Sym _ _ _ _ _ _ next;
    worker_conversion_left_erasure := eq_refl;worker_conversion_right_erasure := eq_refl |}.
Qed.
Lemma arithmetic_mod_equation_at_point e function
 (certificate : arithmetic_mod_certificate Σ key boolean e function) x divisor (successor : bool) :
 let points := [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x] in
 arithmetic_worker_conversion Σ [] key
  (arithmetic_raw_call (trans (mod_source_function _ _ _ _ _ certificate))
   (if successor then arithmetic_raw_next (mkInd key 0) (Ast.tNat (mkInd key 0) x)
    else Ast.tNat (mkInd key 0) (NatLit.of_N 0)) (Ast.tNat (mkInd key 0) divisor))
  (if successor then Ast.subst (map trans points) 0 (arithmetic_mod_rhs (mkInd key 0) e)
    else Ast.tNat (mkInd key 0) (NatLit.of_N 0)).
Proof.
 cbn zeta.
 assert (points : subslet Σ [] [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x] (arithmetic_two_context key)).
 { eapply cons_let_ass;[|exact (type_Nat Σ [] key divisor md view localenv_nil found)].
   eapply cons_let_ass;[constructor|exact (type_Nat Σ [] key x md view localenv_nil found)]. }
 assert (equation : arithmetic_worker_conversion Σ (arithmetic_two_context key) key
  (arithmetic_mod_left (mkInd key 0) function successor)
  (if successor then arithmetic_mod_rhs (mkInd key 0) e else Ast.tNat (mkInd key 0) (NatLit.of_N 0))).
 { destruct successor;[exact (mod_successor_equation _ _ _ _ _ certificate)|exact (mod_zero_equation _ _ _ _ _ certificate)]. }
 pose proof (arithmetic_worker_conversion_substitution wfΣ _ _ _ _ localenv_nil points equation) as converted.
 unfold arithmetic_mod_left in converted.
 rewrite <- (mod_function_erased _ _ _ _ _ certificate) in converted.
 unfold arithmetic_raw_call in converted |- *.
 destruct successor;rewrite TemplateConversionTranslation.template_subst_mkApps in converted;
 rewrite (arithmetic_worker_point_closed_substitution wfΣ
  [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x] 0 _ _
  (mod_function_typed _ _ _ _ _ certificate)) in converted;
 cbn [List.map Ast.subst List.nth_error] in converted;exact converted.
Qed.
Theorem arithmetic_mod_call_correct e function
 (certificate : arithmetic_mod_certificate Σ key boolean e function) x divisor :
 e.(entry_registration).(registration_quotient) = false ->
 ∥ convSpec0 typing Σ []
  (arithmetic_call key (mod_source_function _ _ _ _ _ certificate)
    (tNat (mkInd key 0) (NatLit.of_N x)) (tNat (mkInd key 0) (NatLit.of_N divisor)))
  (tNat (mkInd key 0) (NatLit.of_N (x mod divisor))) (literal_nat_type key) ∥.
Proof.
 intros role.
 set (f := mod_source_function _ _ _ _ _ certificate).
 pose proof (mod_function_typed _ _ _ _ _ certificate) as tf;fold f in tf.
 assert (td : typing Σ [] (tNat (mkInd key 0) (NatLit.of_N divisor)) (literal_nat_type key))
  by exact (type_Nat Σ [] key _ md view localenv_nil found).
 assert (tx : forall n, typing Σ [] (tNat (mkInd key 0) (NatLit.of_N n)) (literal_nat_type key))
  by (intros;exact (type_Nat Σ [] key _ md view localenv_nil found)).
 assert (erased : arithmetic_worker_conversion Σ [] key
  (trans (arithmetic_call key f (tNat (mkInd key 0) (NatLit.of_N x)) (tNat (mkInd key 0) (NatLit.of_N divisor))))
  (Ast.tNat (mkInd key 0) (NatLit.of_N (x mod divisor)))).
 { induction x using N.peano_ind.
   - assert (zero : (0 mod divisor = 0)%N) by (destruct divisor;reflexivity).
     rewrite zero.
     rewrite arithmetic_call_erasure.
     exact (arithmetic_mod_equation_at_point e function certificate (NatLit.of_N 0) (NatLit.of_N divisor) false).
   - clear IHx.
     pose proof (literal_rule_conversion wfΣ [] key md view (NatLit.succ (NatLit.of_N x)) localenv_nil found) as next.
     unfold nat_literal_view in next;rewrite NatLit.pred_view_succ in next.
     assert (first : arithmetic_worker_conversion Σ [] key
      (trans (arithmetic_call key f (tNat (mkInd key 0) (NatLit.of_N (N.succ x))) (tNat (mkInd key 0) (NatLit.of_N divisor))))
      (trans (arithmetic_call key f (literal_nat_next key (tNat (mkInd key 0) (NatLit.of_N x)))
        (tNat (mkInd key 0) (NatLit.of_N divisor))))).
     { apply sq;refine {|worker_conversion_left_erasure := eq_refl;worker_conversion_right_erasure := eq_refl|}.
       exact (arithmetic_call_congruence wfΣ view found [] f _ _ _ _ tf next (conv_Refl _ _ _ _ _ td)). }
     eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[exact first|].
     rewrite arithmetic_call_erasure.
     eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);
      [exact (arithmetic_mod_equation_at_point e function certificate (NatLit.of_N x) (NatLit.of_N divisor) true)|].
     rewrite (arithmetic_mod_frame_composition e function certificate
       [tNat (mkInd key 0) (NatLit.of_N divisor);tNat (mkInd key 0) (NatLit.of_N x)]).
     exact (arithmetic_mod_numerical_frame e function certificate x divisor role). }
 eapply (arithmetic_worker_conversion_realize wfΣ hInj hHeads hNorm hComparison);
 [exact erased| |exact (tx ((x mod divisor)%N))|reflexivity|reflexivity].
 exact (arithmetic_call_typing view found [] f _ _ tf (tx x) td).
Qed.
End ModResult.
