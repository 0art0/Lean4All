(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import NArith Lia.
(** Instantiating a registered decision frame preserves its actual dependent
    argument typings. Its comparison is connected to binary less-equal by
    the independently checked open equations, not by the function name. *)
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
From MetaRocq.SafeChecker Require Import TemplateNatWorkerEntryPoint TemplateNatWorkerNumerical TemplateNatWorkerRegistration TemplateNatWorkerEntryRegistration TemplateNatWorkerDependencies
 TemplateNatWorkerFunction TemplateNatWorkerConversion TemplateNatBooleanFrameValidation
 TemplateNatArithmeticValidation TemplateNatBooleanValidation TemplateConversionFoundations
 TemplateConversionVerdicts TemplateNatWorkerBranch TemplateNatWorkerCodes TemplateNatWorkerPositive TemplateNatWorkerBound TemplateNatWorkerPoint.
Local Open Scope type_scope.

Section EntryResult.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 {boolean bmd} (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)).

Lemma arithmetic_worker_entry_frame_composition e
 (certificate : arithmetic_worker_entry_certificate Σ key boolean e) points :
 Ast.subst (map trans points) 0 (arithmetic_entry_rhs (mkInd key 0) e) =
 Ast.subst (map trans (map (subst0 points) (List.rev (entry_source_arguments _ _ _ _ certificate))))
   0 e.(entry_registration).(registration_frame).
Proof.
 set (frame := registered_frame_body _ _ _ _ (entry_registered_worker _ _ _ _ certificate)).
 pose proof (arithmetic_worker_point_substitutions points
   (List.rev (entry_source_arguments _ _ _ _ certificate)) (checked_frame_body _ _ _ _ frame)) as compose.
 assert (closed : closedn (List.length (List.rev (entry_source_arguments _ _ _ _ certificate)))
   (checked_frame_body _ _ _ _ frame)).
 { pose proof (subject_closed (wfΣ := wfΣ) (checked_frame_body_typed _ _ _ _ frame)) as body_closed.
   destruct (arithmetic_worker_entry_arguments_shape Σ key boolean e certificate)
     as [P [b [my [mn [yes [no shape]]]]]].
   rewrite shape;cbn [List.length List.rev List.app];exact body_closed. }
 specialize (compose closed).
 destruct (checked_frame_erasures _ _ _ _ frame) as [_ [_ [_ body_erased]]].
 rewrite body_erased,List.map_rev,(entry_arguments_erased _ _ _ _ certificate) in compose.
 exact compose.
Qed.
Lemma arithmetic_worker_entry_equation_at_point e
 (certificate : arithmetic_worker_entry_certificate Σ key boolean e) Γ x divisor : wf_local Σ Γ ->
 arithmetic_worker_conversion Σ Γ key
  (arithmetic_raw_call (trans (entry_source_function _ _ _ _ certificate))
    (Ast.tNat (mkInd key 0) x) (Ast.tNat (mkInd key 0) divisor))
  (Ast.subst (map trans [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x]) 0
    (arithmetic_entry_rhs (mkInd key 0) e)).
Proof.
 intros local.
 assert (points : subslet Σ Γ [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x] (arithmetic_two_context key)).
 { eapply cons_let_ass;[|exact (type_Nat Σ Γ key divisor md view local found)].
   eapply cons_let_ass;[constructor|exact (type_Nat Σ Γ key x md view local found)]. }
 pose proof (arithmetic_worker_certificate_at_context _ _ _ (entry_equation _ _ _ _ certificate)
   (entry_equation_context _ _ _ _ certificate)) as registered.
 pose proof (arithmetic_worker_conversion_substitution wfΣ _ _ _ _ local points registered) as converted.
 unfold arithmetic_raw_call in converted |- *.
 rewrite TemplateConversionTranslation.template_subst_mkApps in converted.
 rewrite <- (entry_function_erased _ _ _ _ certificate) in converted.
 rewrite (arithmetic_worker_point_closed_substitution wfΣ
    [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x] 0 _ _
    (entry_function_typed _ _ _ _ certificate)) in converted.
 cbn [List.map Ast.subst List.nth_error] in converted.
 exact converted.
Qed.

Theorem arithmetic_worker_entry_selected_start e
 (certificate : arithmetic_worker_entry_certificate Σ key boolean e)
 Γ x divisor :
 wf_local Σ Γ -> NatLit.leb (NatLit.of_N 1) divisor = true ->
 let base := entry_registered_worker _ _ _ _ certificate in
 let descriptor := recursive_signature Σ key _ _ _ _ _ _ (registered_dependencies _ _ _ _ base) in
 let bound := arithmetic_entry_source_bound base in
 let points := [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x] in
 ∥ ∑ argument,
  typing Σ Γ argument (arithmetic_predicate_call key bound (tNat (mkInd key 0) (NatLit.of_N 0)) (tNat (mkInd key 0) divisor)) *
  arithmetic_worker_conversion Σ Γ key
   (Ast.subst (map trans (map (subst0 points) (List.rev (entry_source_arguments _ _ _ _ certificate))))
    0 e.(entry_registration).(registration_frame))
   (trans (arithmetic_worker_application (key := key) bound (tNat (mkInd key 0) (NatLit.of_N 0))
     (checked_worker_function Σ key _ _ descriptor)
     [tNat (mkInd key 0) divisor;argument;literal_nat_next key (tNat (mkInd key 0) x);tNat (mkInd key 0) x;
      arithmetic_worker_initial_apply key bound (entry_source_initial _ _ _ _ certificate) (tNat (mkInd key 0) x)])) ∥.
Proof.
 cbn zeta;intros local chosen.
 set (base := entry_registered_worker _ _ _ _ certificate).
 set (descriptor := recursive_signature Σ key _ _ _ _ _ _ (registered_dependencies _ _ _ _ base)).
 set (bound := arithmetic_entry_source_bound base).
 set (worker := checked_worker_function Σ key _ _ descriptor).
 set (initial := entry_source_initial _ _ _ _ certificate).
 set (points := [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x]).
 destruct (arithmetic_worker_entry_arguments_shape Σ key boolean e certificate)
  as [P [b [map_yes [map_no [yes [no shape]]]]]].
 pose proof (arithmetic_worker_entry_frame_arguments wfΣ view found e certificate Γ x divisor local) as arguments.
 rewrite shape in arguments |- *;cbn [List.rev List.app map] in arguments |- *.
 destruct (arithmetic_worker_entry_comparison wfΣ hInj hHeads hNorm hComparison view found bview bfound
   e certificate Γ x divisor P b map_yes map_no yes no shape local) as [comparison].
 rewrite chosen in comparison.
 destruct (arithmetic_worker_entry_bound_codes wfΣ hInj hHeads hNorm hComparison view found
   e certificate Γ x divisor P b map_yes map_no yes no shape local arguments) as [codes].
 assert (tz : typing Σ [] (tNat (mkInd key 0) (NatLit.of_N 0)) (literal_nat_type key))
   by exact (type_Nat Σ [] key _ md view localenv_nil found).
 assert (td : typing Σ [] (tNat (mkInd key 0) divisor) (literal_nat_type key))
   by exact (type_Nat Σ [] key _ md view localenv_nil found).
 pose proof (arithmetic_predicate_call_typing view found (checked_worker_sprop_valid Σ key _ _ descriptor)
  [] bound _ _ localenv_nil (checked_worker_bound_typing Σ key _ _ descriptor) tz td) as sorted0.
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local sorted0) as sorted.
 pose proof (arithmetic_worker_entry_body_typed wfΣ view found e certificate Γ x divisor local) as body_typed.
 pose proof (arithmetic_worker_entry_positive_erasure wfΣ e certificate x divisor
   P b map_yes map_no yes no shape) as handler.
 destruct (arithmetic_worker_frame_checked_handler wfΣ hInj hHeads hNorm hComparison view found
   Γ boolean _ _ _ _ (registered_frame_body _ _ _ _ base) (subst0 points P)
   _ true _ _ _ _ (registered_yes_argument _ _ _ _ base)
   (arithmetic_predicate_call key bound (tNat (mkInd key 0) (NatLit.of_N 0)) (tNat (mkInd key 0) divisor))
   (arithmetic_worker_entry_body bound worker initial x divisor)
   (registered_yes_equation _ _ _ _ base) local arguments comparison sorted codes body_typed handler)
   as [[argument [[typed erased] equation]]].
 apply sq;exists argument;split;[exact typed|].
 rewrite (arithmetic_worker_entry_body_substitution wfΣ bound worker initial x divisor argument
   _ _ (checked_worker_function_typing Σ key _ _ descriptor) (entry_initial_typed _ _ _ _ certificate)) in equation.
 exact equation.
Qed.
Lemma arithmetic_worker_entry_negative_erasure e
 (certificate : arithmetic_worker_entry_certificate Σ key boolean e)
 x divisor P b map_yes map_no yes no :
 entry_source_arguments _ _ _ _ certificate = [P;b;map_yes;map_no;yes;no] ->
 let points := [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x] in
 let frame := registered_frame_body _ _ _ _ (entry_registered_worker _ _ _ _ certificate) in
 trans (subst0 points no) = Ast.tLambda arithmetic_proof_binder
  (trans (arithmetic_code_apply (tSort sSProp) (checked_frame_negate _ _ _ _ frame) (subst0 points P)))
  (Ast.tNat (mkInd key 0) (if e.(entry_registration).(registration_quotient) then NatLit.of_N 0 else x)).
Proof.
 cbn zeta;intros shape.
 pose proof (entry_arguments_erased _ _ _ _ certificate) as erased.
 rewrite shape in erased;cbn [map arithmetic_entry_arguments] in erased.
 injection erased as _ _ _ _ _ same.
 pose proof (arithmetic_worker_entry_condition_erasure e certificate
   P b map_yes map_no yes no
   [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x] shape) as condition.
 destruct (checked_frame_erasures _ _ _ _ (registered_frame_body _ _ _ _ (entry_registered_worker _ _ _ _ certificate)))
   as [negate_erased rest].
 pose proof (arithmetic_worker_point_closed_substitution wfΣ
   [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x]
   0 _ _ (checked_frame_negate_typed _ _ _ _ (registered_frame_body _ _ _ _ (entry_registered_worker _ _ _ _ certificate)))) as closed.
 rewrite negate_erased in closed.
 rewrite arithmetic_worker_point_erasure,same.
 match goal with |- _ = ?expected => change (Ast.tLambda arithmetic_proof_binder
   (Ast.subst (map trans [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x])
    0 (Ast.mkApps e.(entry_registration).(registration_negate) [arithmetic_entry_condition (mkInd key 0) e.(entry_registration)]))
   (Ast.subst (map trans [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x])
    1 (if e.(entry_registration).(registration_quotient) then Ast.tNat (mkInd key 0) (NatLit.of_N 0) else Ast.tRel 2)) = expected) end.
 rewrite TemplateConversionTranslation.template_subst_mkApps;cbn [List.map].
 cbn [map List.map] in closed,condition.
 rewrite closed.
 unfold arithmetic_code_apply;cbn [trans].
 rewrite negate_erased,condition.
 destruct e.(entry_registration).(registration_quotient);reflexivity.
Qed.

Theorem arithmetic_worker_entry_stopping_frame e
 (certificate : arithmetic_worker_entry_certificate Σ key boolean e)
 Γ x divisor P b map_yes map_no yes no :
 entry_source_arguments _ _ _ _ certificate = [P;b;map_yes;map_no;yes;no] ->
 wf_local Σ Γ -> NatLit.leb (NatLit.of_N 1) divisor = false ->
 let points := [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x] in
 let frame := registered_frame_body _ _ _ _ (entry_registered_worker _ _ _ _ certificate) in
 subslet Σ Γ (map (subst0 points) [no;yes;map_no;map_yes;b;P])
  (arithmetic_boolean_frame_context key boolean
   (checked_frame_negate _ _ _ _ frame) (checked_frame_positive _ _ _ _ frame)
   (checked_frame_negative _ _ _ _ frame)) ->
 arithmetic_worker_conversion Σ Γ key
  (Ast.subst (map trans (map (subst0 points) [no;yes;map_no;map_yes;b;P])) 0 e.(entry_registration).(registration_frame))
  (Ast.tNat (mkInd key 0) (if e.(entry_registration).(registration_quotient) then NatLit.of_N 0 else x)).
Proof.
 cbn zeta;intros shape local stopped arguments.
 destruct (arithmetic_worker_entry_comparison wfΣ hInj hHeads hNorm hComparison view found bview bfound
   e certificate Γ x divisor P b map_yes map_no yes no shape local) as [compared].
 rewrite stopped in compared.
 eapply (arithmetic_worker_frame_constant_branch wfΣ hInj hHeads hNorm hComparison
  view found Γ boolean _ _ _ _ (registered_frame_body _ _ _ _ (entry_registered_worker _ _ _ _ certificate))).
 - exact (registered_no_equation _ _ _ _ (entry_registered_worker _ _ _ _ certificate)).
 - exact local.
 - exact arguments.
 - exact compared.
 - exact (arithmetic_worker_entry_negative_erasure e certificate x divisor
     P b map_yes map_no yes no shape).
Qed.

Theorem arithmetic_worker_entry_numerical_frame e
 (certificate : arithmetic_worker_entry_certificate Σ key boolean e) Γ x divisor :
 wf_local Σ Γ ->
 let points := [tNat (mkInd key 0) (NatLit.of_N divisor);tNat (mkInd key 0) (NatLit.of_N x)] in
 arithmetic_worker_conversion Σ Γ key
  (Ast.subst (map trans (map (subst0 points) (List.rev (entry_source_arguments _ _ _ _ certificate))))
    0 e.(entry_registration).(registration_frame))
  (Ast.tNat (mkInd key 0) (NatLit.of_N
    (if e.(entry_registration).(registration_quotient) then (x / divisor)%N else (x mod divisor)%N))).
Proof.
 cbn zeta;intros local.
 set (points := [tNat (mkInd key 0) (NatLit.of_N divisor);tNat (mkInd key 0) (NatLit.of_N x)]).
 destruct (NatLit.leb (NatLit.of_N 1) (NatLit.of_N divisor)) eqn:positive.
 - assert (positiveN : (0 < divisor)%N).
   { change (N.leb 1 divisor = true) in positive;apply N.leb_le in positive;lia. }
   destruct (arithmetic_worker_entry_selected_start e certificate Γ (NatLit.of_N x)
    (NatLit.of_N divisor) local positive) as [[argument [typed selected]]].
   eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[exact selected|].
   set (base := entry_registered_worker _ _ _ _ certificate).
   destruct e.(entry_registration).(registration_quotient) eqn:role.
   + destruct (arithmetic_registered_division_initial_worker wfΣ hInj hHeads hNorm hComparison
      view found bview bfound e.(entry_registration) base role Γ local divisor argument typed
      (entry_source_initial _ _ _ _ certificate) x (entry_initial_typed _ _ _ _ certificate) positiveN) as [numeric].
     apply sq;refine {| worker_conversion_equation := numeric;
       worker_conversion_left_erasure := eq_refl;worker_conversion_right_erasure := eq_refl |}.
   + destruct (arithmetic_registered_remainder_initial_worker wfΣ hInj hHeads hNorm hComparison
      view found bview bfound e.(entry_registration) base role Γ local divisor argument typed
      (entry_source_initial _ _ _ _ certificate) x (entry_initial_typed _ _ _ _ certificate) positiveN) as [numeric].
     apply sq;refine {| worker_conversion_equation := numeric;
       worker_conversion_left_erasure := eq_refl;worker_conversion_right_erasure := eq_refl |}.
 - assert (zero : divisor = 0%N).
   { change (N.leb 1 divisor = false) in positive;apply N.leb_gt in positive;lia. }
   destruct (arithmetic_worker_entry_arguments_shape Σ key boolean e certificate)
    as [P [b [my [mn [yes [no shape]]]]]].
   pose proof (arithmetic_worker_entry_frame_arguments wfΣ view found e certificate Γ
     (NatLit.of_N x) (NatLit.of_N divisor) local) as arguments.
   pose proof (arithmetic_worker_entry_stopping_frame e certificate Γ (NatLit.of_N x)
     (NatLit.of_N divisor) P b my mn yes no shape local positive) as stopped.
   rewrite shape in arguments |- *;cbn [List.rev List.app List.map] in arguments |- *.
   specialize (stopped arguments).
   rewrite zero;destruct e.(entry_registration).(registration_quotient);
     [rewrite N.div_0_r|rewrite N.mod_0_r];exact stopped.
Qed.
Theorem arithmetic_worker_entry_numerical e
 (certificate : arithmetic_worker_entry_certificate Σ key boolean e) Γ x divisor :
 wf_local Σ Γ ->
 arithmetic_worker_conversion Σ Γ key
  (arithmetic_raw_call (trans (entry_source_function _ _ _ _ certificate))
    (Ast.tNat (mkInd key 0) (NatLit.of_N x)) (Ast.tNat (mkInd key 0) (NatLit.of_N divisor)))
  (Ast.tNat (mkInd key 0) (NatLit.of_N
    (if e.(entry_registration).(registration_quotient) then (x / divisor)%N else (x mod divisor)%N))).
Proof.
 intros local.
 pose proof (arithmetic_worker_entry_equation_at_point e certificate Γ (NatLit.of_N x)
   (NatLit.of_N divisor) local) as entry.
 rewrite (arithmetic_worker_entry_frame_composition e certificate) in entry.
 eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[exact entry|].
 exact (arithmetic_worker_entry_numerical_frame e certificate Γ x divisor local).
Qed.

Theorem arithmetic_worker_entry_call_correct e
 (certificate : arithmetic_worker_entry_certificate Σ key boolean e) Γ x divisor :
 wf_local Σ Γ ->
 ∥ convSpec0 typing Σ Γ
   (arithmetic_call key (entry_source_function _ _ _ _ certificate)
     (tNat (mkInd key 0) (NatLit.of_N x)) (tNat (mkInd key 0) (NatLit.of_N divisor)))
   (tNat (mkInd key 0) (NatLit.of_N
     (if e.(entry_registration).(registration_quotient) then (x / divisor)%N else (x mod divisor)%N)))
   (literal_nat_type key) ∥.
Proof.
 intros local.
 pose proof (arithmetic_worker_entry_numerical e certificate Γ x divisor local) as numeric.
 eapply (arithmetic_worker_conversion_typed_result wfΣ hInj hHeads hNorm hComparison view found local).
 - eapply (arithmetic_call_typing view found).
   + exact (arithmetic_closed_function wfΣ Γ _ (entry_function_typed _ _ _ _ certificate) local).
   + exact (type_Nat Σ Γ key _ md view local found).
   + exact (type_Nat Σ Γ key _ md view local found).
 - apply arithmetic_call_erasure.
 - exact numeric.
Qed.
End EntryResult.
