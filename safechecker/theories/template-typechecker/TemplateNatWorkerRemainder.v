From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)
(** The remainder handler returns the actual recursive result directly.
    Beta substitutes opaque proofs without evaluating them. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSubslet PCUICClosedTyp PCUICClosed
 PCUICLiftSubst PCUICSigmaCalculus PCUICWeakeningTyp PCUICNormalInjectivity PCUICNatLiteralSyntax PCUICNatArithmetic
 PCUICNatPredicates PCUICNatChoice PCUICNatBooleanFrame PCUICNatBoolean PCUICNatContinuations PCUICNatWorkerBound
 PCUICNatWorkerSignature PCUICNatLiteralShape.
From MetaRocq.PCUIC.Conversion Require Import PCUICInstConv PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.Template Require Import AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNatBooleanFrameValidation TemplateNatWorkerBound TemplateNatWorkerFunction
 TemplateNatArithmeticValidation TemplateConversionFoundations TemplateNatWorkerBranch
 TemplateNatWorkerCodes TemplateNatWorkerConversion TemplateNatWorkerDependencies
 TemplateNatWorkerPositive TemplateNatWorkerPoint TemplateNatWorkerRegistration.
Local Open Scope type_scope.

#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Definition arithmetic_worker_remainder_body key bound order subtract zero worker mapper a b fuel hy hf :=
 arithmetic_worker_recursive_call (key := key) bound order subtract zero worker mapper
  (tNat (mkInd key 0) a) (tNat (mkInd key 0) b) (tNat (mkInd key 0) fuel)
  (lift0 1 hy) (tRel 0) (lift0 1 hf).
Definition arithmetic_worker_remainder_handler key bound order subtract zero worker mapper a b fuel hy hf :=
 tLambda arithmetic_proof_binder sSProp Sort.type1
  (arithmetic_predicate_call key order (tNat (mkInd key 0) b) (tNat (mkInd key 0) a))
  (literal_nat_type key)
  (arithmetic_worker_remainder_body key bound order subtract zero worker mapper a b fuel hy hf).
Definition arithmetic_raw_remainder_body key worker mapper subtract a b fuel hy hf :=
 Ast.mkApps worker
  [Ast.tNat (mkInd key 0) b;TemplateSyntaxSharing.shared_lift 1 0 hy;Ast.tNat (mkInd key 0) fuel;
   arithmetic_raw_call subtract (Ast.tNat (mkInd key 0) a) (Ast.tNat (mkInd key 0) b);
   Ast.mkApps mapper [Ast.tNat (mkInd key 0) a;Ast.tNat (mkInd key 0) b;
    Ast.tNat (mkInd key 0) fuel;TemplateSyntaxSharing.shared_lift 1 0 hy;Ast.tRel 0;TemplateSyntaxSharing.shared_lift 1 0 hf]].
Lemma arithmetic_worker_remainder_body_erasure key bound order subtract zero worker mapper a b fuel hy hf :
 trans (arithmetic_worker_remainder_body key bound order subtract zero worker mapper a b fuel hy hf) =
 arithmetic_raw_remainder_body key (trans worker) (trans mapper) (trans subtract) a b fuel (trans hy) (trans hf).
Proof.
 unfold arithmetic_worker_remainder_body,arithmetic_raw_remainder_body,arithmetic_worker_recursive_call.
 rewrite arithmetic_worker_application_erasure,arithmetic_recursive_bound_application_erasure,
  arithmetic_call_erasure,!TemplateConversionTranslation.trans_lift;reflexivity.
Qed.
Section Substitution.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ).
Lemma arithmetic_worker_remainder_substitution key worker mapper subtract a b fuel hy hf proof Tw Tm Ts :
 typing Σ [] worker Tw -> typing Σ [] mapper Tm -> typing Σ [] subtract Ts ->
 Ast.subst [trans proof] 0
  (arithmetic_raw_remainder_body key (trans worker) (trans mapper) (trans subtract) a b fuel (trans hy) (trans hf)) =
 Ast.mkApps (trans worker)
  [Ast.tNat (mkInd key 0) b;trans hy;Ast.tNat (mkInd key 0) fuel;
   arithmetic_raw_call (trans subtract) (Ast.tNat (mkInd key 0) a) (Ast.tNat (mkInd key 0) b);
   Ast.mkApps (trans mapper) [Ast.tNat (mkInd key 0) a;Ast.tNat (mkInd key 0) b;
    Ast.tNat (mkInd key 0) fuel;trans hy;trans proof;trans hf]].
Proof.
 intros tw tm ts.
 pose proof (arithmetic_worker_positive_substitution wfΣ key worker mapper subtract a b fuel hy hf proof Tw Tm Ts tw tm ts) as same.
 unfold arithmetic_raw_positive_body in same.
 rewrite TemplateConversionTranslation.template_subst_mkApps in same;cbn [List.map] in same.
 injection same as same;exact same.
Qed.
End Substitution.
Lemma arithmetic_remainder_handler_erasure key bound order subtract zero worker mapper a b fuel hy hf :
 trans (arithmetic_worker_remainder_handler key bound order subtract zero worker mapper a b fuel hy hf) =
 Ast.tLambda arithmetic_proof_binder
  (arithmetic_raw_call (trans order) (Ast.tNat (mkInd key 0) b) (Ast.tNat (mkInd key 0) a))
  (arithmetic_raw_remainder_body key (trans worker) (trans mapper) (trans subtract) a b fuel (trans hy) (trans hf)).
Proof.
 unfold arithmetic_worker_remainder_handler;cbn [trans].
 rewrite arithmetic_worker_remainder_body_erasure.
 unfold arithmetic_predicate_call,arithmetic_apply;cbn [trans];rewrite !AstUtils.mkApps_app;reflexivity.
Qed.
Section SelectedRecursive.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 {raw_bound raw_worker raw_order raw_predecessor raw_subtract raw_mapper}
 (dependencies : arithmetic_worker_dependencies Σ key raw_bound raw_worker raw_order
   raw_predecessor raw_subtract raw_mapper).
Let descriptor := @recursive_signature cf gc Σ key _ _ _ _ _ _ dependencies.
Let bound := checked_worker_bound_function Σ key raw_bound raw_worker descriptor.
Let worker := checked_worker_function Σ key raw_bound raw_worker descriptor.
Let order := @recursive_order cf gc Σ key _ _ _ _ _ _ dependencies.
Let subtract := @recursive_subtract cf gc Σ key _ _ _ _ _ _ dependencies.
Let mapper := @recursive_mapper cf gc Σ key _ _ _ _ _ _ dependencies.
Let zero := tNat (mkInd key 0) (NatLit.of_N 0).
Let bound_typed := checked_worker_bound_typing Σ key raw_bound raw_worker descriptor.
Let worker_typed := checked_worker_function_typing Σ key raw_bound raw_worker descriptor.
Let order_typed := @recursive_order_typed cf gc Σ key _ _ _ _ _ _ dependencies.
Let subtract_typed := @recursive_subtract_typed cf gc Σ key _ _ _ _ _ _ dependencies.
Let mapper_typed := @recursive_mapper_typed cf gc Σ key _ _ _ _ _ _ dependencies.
Let sprop_valid := checked_worker_sprop_valid Σ key raw_bound raw_worker descriptor.

(** The actual positive branch, including its checked bound mapper, converts
    to successor of a recursive call on the binary difference. The proof term
    is kept unchanged when its assigned bound proposition is converted. *)
Theorem arithmetic_worker_selected_remainder Γ boolean
 raw_negate raw_positive raw_negative raw_body
 (certificate : arithmetic_frame_body_certificate (Σ := Σ) (key := key) (boolean := boolean)
  raw_negate raw_positive raw_negative raw_body)
 P b map_yes map_no yes no raw_proof a divisor fuel hy hf :
 arithmetic_frame_boundary_certificate raw_negate raw_positive raw_negative raw_body certificate true raw_proof ->
 wf_local Σ Γ ->
 subslet Σ Γ [no;yes;map_no;map_yes;b;P]
  (arithmetic_boolean_frame_context key boolean
    (checked_frame_negate _ _ _ _ certificate) (checked_frame_positive _ _ _ _ certificate)
    (checked_frame_negative _ _ _ _ certificate)) ->
 convSpec0 typing Σ Γ b (arithmetic_boolean boolean true) (literal_nat_type boolean) ->
 arithmetic_worker_codes_certificate (Σ := Σ) Γ (trans P)
  (trans (arithmetic_predicate_call key order (tNat (mkInd key 0) divisor) (tNat (mkInd key 0) a))) ->
 typing Σ Γ hy (arithmetic_predicate_call key bound zero (tNat (mkInd key 0) divisor)) ->
 typing Σ Γ hf (arithmetic_predicate_call key bound (tNat (mkInd key 0) a)
    (literal_nat_next key (tNat (mkInd key 0) fuel))) ->
 trans yes = trans (arithmetic_worker_remainder_handler key bound order subtract zero
   worker mapper a divisor fuel hy hf) ->
 ∥ ∑ argument,
  typing Σ Γ argument (arithmetic_predicate_call key order
    (tNat (mkInd key 0) divisor) (tNat (mkInd key 0) a)) *
  typing Σ Γ
   (arithmetic_worker_bound_apply (key := key) bound order subtract zero mapper
    [tNat (mkInd key 0) a;tNat (mkInd key 0) divisor;tNat (mkInd key 0) fuel;
     hy;argument;hf])
   (arithmetic_predicate_call key bound (tNat (mkInd key 0) (NatLit.sub a divisor))
    (tNat (mkInd key 0) fuel)) *
  arithmetic_worker_conversion Σ Γ key
   (Ast.subst (List.map trans [no;yes;map_no;map_yes;b;P]) 0 raw_body)
   (Ast.mkApps (trans worker)
     [Ast.tNat (mkInd key 0) divisor;trans hy;Ast.tNat (mkInd key 0) fuel;
      Ast.tNat (mkInd key 0) (NatLit.sub a divisor);
      trans (arithmetic_worker_bound_apply (key := key) bound order subtract zero mapper
        [tNat (mkInd key 0) a;tNat (mkInd key 0) divisor;tNat (mkInd key 0) fuel;
         hy;argument;hf])]) ∥.
Proof.
 intros boundary local arguments compared code_certificate thy thf handler_erased.
 assert (zero_typed : typing Σ [] zero (literal_nat_type key))
   by exact (type_Nat Σ [] key _ md view localenv_nil found).
 assert (ta : typing Σ [] (tNat (mkInd key 0) a) (literal_nat_type key))
   by exact (type_Nat Σ [] key _ md view localenv_nil found).
 assert (td : typing Σ [] (tNat (mkInd key 0) divisor) (literal_nat_type key))
   by exact (type_Nat Σ [] key _ md view localenv_nil found).
 pose proof (arithmetic_predicate_call_typing view found sprop_valid [] order _ _
   localenv_nil order_typed td ta) as sorted0.
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local sorted0) as sorted.
 pose proof (arithmetic_worker_recursive_body_typing wfΣ view found sprop_valid
   bound order subtract zero bound_typed order_typed subtract_typed zero_typed
   Γ worker mapper a divisor fuel hy hf local worker_typed mapper_typed thy thf) as typed_body.
 change (typing Σ (Γ ,, vass arithmetic_proof_binder sSProp
  (arithmetic_predicate_call key order (tNat (mkInd key 0) divisor) (tNat (mkInd key 0) a)))
  (arithmetic_worker_remainder_body key bound order subtract zero worker mapper a divisor fuel hy hf)
  (literal_nat_type key)) in typed_body.
 assert (handler_shape : trans yes = Ast.tLambda arithmetic_proof_binder
  (trans (arithmetic_predicate_call key order (tNat (mkInd key 0) divisor) (tNat (mkInd key 0) a)))
  (trans (arithmetic_worker_remainder_body key bound order subtract zero worker mapper a divisor fuel hy hf))).
 { rewrite handler_erased;reflexivity. }
 destruct (arithmetic_worker_frame_checked_handler wfΣ hInj hHeads hNorm hComparison view found
   Γ boolean raw_negate raw_positive raw_negative raw_body certificate P b true
   map_yes map_no yes no raw_proof _ _ boundary local arguments compared sorted code_certificate
   typed_body handler_shape) as [[argument [[argument_typed erased] equation]]].
 rewrite arithmetic_worker_remainder_body_erasure in equation.
 rewrite (arithmetic_worker_remainder_substitution wfΣ _ _ _ _ _ _ _ _ _ _ _ _ _
   worker_typed mapper_typed subtract_typed) in equation.
 assert (tf : typing Σ Γ (tNat (mkInd key 0) fuel) (literal_nat_type key))
   by exact (type_Nat Σ Γ key _ md view local found).
 destruct (arithmetic_worker_dependencies_recursive wfΣ view found dependencies
   Γ a divisor _ hy argument hf local tf thy argument_typed thf) as [proof_typed recursive].
 rewrite arithmetic_call_erasure in recursive.
 apply sq;exists argument;split;[now split|].
 eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[exact equation|].
 rewrite arithmetic_recursive_bound_application_erasure in recursive |- *.
 exact recursive.
Qed.
End SelectedRecursive.

Section Point.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 {boolean bmd} (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)).

Theorem arithmetic_worker_registered_remainder_erasure r
 (certificate : arithmetic_worker_registration_certificate Σ key boolean r)
 a divisor fuel hy hf P b map_yes map_no yes no :
 registered_arguments _ _ _ _ certificate = [P;b;map_yes;map_no;yes;no] ->
 r.(registration_quotient) = false ->
 let dependencies := registered_dependencies _ _ _ _ certificate in
 let descriptor := recursive_signature Σ key _ _ _ _ _ _ dependencies in
 let bound := checked_worker_bound_function Σ key _ _ descriptor in
 let worker := checked_worker_function Σ key _ _ descriptor in
 let order := recursive_order _ _ _ _ _ _ _ _ dependencies in
 let subtract := recursive_subtract _ _ _ _ _ _ _ _ dependencies in
 let mapper := recursive_mapper _ _ _ _ _ _ _ _ dependencies in
 trans (subst0 [hf;tNat (mkInd key 0) a;tNat (mkInd key 0) fuel;hy;tNat (mkInd key 0) divisor] yes) =
 trans (arithmetic_worker_remainder_handler key bound order subtract
  (tNat (mkInd key 0) (NatLit.of_N 0)) worker mapper a divisor fuel hy hf).
Proof.
 cbn zeta;intros shape quotient.
 set (dependencies := registered_dependencies _ _ _ _ certificate).
 set (descriptor := recursive_signature Σ key _ _ _ _ _ _ dependencies).
 set (order := recursive_order _ _ _ _ _ _ _ _ dependencies).
 set (worker := checked_worker_function Σ key _ _ descriptor).
 set (subtract := recursive_subtract _ _ _ _ _ _ _ _ dependencies).
 set (mapper := recursive_mapper _ _ _ _ _ _ _ _ dependencies).
 pose proof (registered_arguments_erased _ _ _ _ certificate) as erased.
 rewrite shape in erased;cbn [map arithmetic_registration_arguments] in erased.
 injection erased as _ _ _ _ same _.
 rewrite arithmetic_worker_point_erasure,same.
 rewrite arithmetic_remainder_handler_erasure.
 unfold arithmetic_registration_positive,arithmetic_registration_condition;rewrite quotient.
 set (open_body := Ast.mkApps (Ast.lift0 1 (trans worker))
    [Ast.tRel 5;Ast.tRel 4;Ast.tRel 3;
     arithmetic_raw_call (Ast.lift0 1 (trans subtract)) (Ast.tRel 2) (Ast.tRel 5);
     Ast.mkApps (Ast.lift0 1 (trans mapper))
      [Ast.tRel 2;Ast.tRel 5;Ast.tRel 3;Ast.tRel 4;Ast.tRel 0;Ast.tRel 1]]).
 assert (as_source : Ast.tLambda arithmetic_proof_binder
    (arithmetic_raw_call r.(registration_order) (Ast.tRel 4) (Ast.tRel 1))
    (Ast.mkApps (Ast.lift0 1 r.(registration_worker))
      [Ast.tRel 5;Ast.tRel 4;Ast.tRel 3;
       arithmetic_raw_call (Ast.lift0 1 r.(registration_subtract)) (Ast.tRel 2) (Ast.tRel 5);
       Ast.mkApps (Ast.lift0 1 r.(registration_mapper))
        [Ast.tRel 2;Ast.tRel 5;Ast.tRel 3;Ast.tRel 4;Ast.tRel 0;Ast.tRel 1]]) =
    Ast.tLambda arithmetic_proof_binder (arithmetic_raw_call (trans order) (Ast.tRel 4) (Ast.tRel 1)) open_body).
 { pose proof (recursive_order_erasure _ _ _ _ _ _ _ _ dependencies) as eo.
   pose proof (recursive_subtract_erasure _ _ _ _ _ _ _ _ dependencies) as es.
   pose proof (recursive_mapper_erasure _ _ _ _ _ _ _ _ dependencies) as em.
   pose proof (checked_worker_function_erasure Σ key _ _ descriptor) as ew.
   change (trans order = registration_order r) in eo.
   change (trans subtract = registration_subtract r) in es.
   change (trans mapper = registration_mapper r) in em.
   change (trans worker = registration_worker r) in ew.
   unfold open_body;congruence. }
 unfold TemplateSyntaxSharing.shared_lift, TemplateSyntaxSharing.shared_subst, TemplateSyntaxSharing.syntax_equal.
 rewrite as_source;unfold open_body.
 set (points := [hf;tNat (mkInd key 0) a;tNat (mkInd key 0) fuel;hy;tNat (mkInd key 0) divisor]).
 cbn [Ast.subst].
 unfold arithmetic_raw_call.
 repeat (rewrite TemplateConversionTranslation.template_subst_mkApps;cbn [List.map]).
 rewrite (arithmetic_worker_point_closed_lift wfΣ points worker _ (checked_worker_function_typing Σ key _ _ descriptor)),
  (arithmetic_worker_point_closed_lift wfΣ points subtract _ (recursive_subtract_typed _ _ _ _ _ _ _ _ dependencies)),
  (arithmetic_worker_point_closed_lift wfΣ points mapper _ (recursive_mapper_typed _ _ _ _ _ _ _ _ dependencies)).

 rewrite (arithmetic_worker_point_closed_substitution wfΣ points 0 order _
   (recursive_order_typed _ _ _ _ _ _ _ _ dependencies)).
 cbn [Ast.subst List.nth_error List.map].
 reflexivity.
Qed.

Theorem arithmetic_worker_registered_remainder_positive r
 (certificate : arithmetic_worker_registration_certificate Σ key boolean r)
 Γ a divisor fuel hy hf :
 let dependencies := registered_dependencies _ _ _ _ certificate in
 let descriptor := recursive_signature Σ key _ _ _ _ _ _ dependencies in
 let bound := checked_worker_bound_function Σ key _ _ descriptor in
 let worker := checked_worker_function Σ key _ _ descriptor in
 let order := recursive_order _ _ _ _ _ _ _ _ dependencies in
 let mapper := recursive_mapper _ _ _ _ _ _ _ _ dependencies in
 let subtract := recursive_subtract _ _ _ _ _ _ _ _ dependencies in
 let frame := registered_frame_body _ _ _ _ certificate in
 let points := [hf;tNat (mkInd key 0) a;tNat (mkInd key 0) fuel;hy;tNat (mkInd key 0) divisor] in
 r.(registration_quotient) = false -> NatLit.leb divisor a = true ->
 wf_local Σ Γ ->
 typing Σ Γ hy (arithmetic_predicate_call key bound
   (tNat (mkInd key 0) (NatLit.of_N 0)) (tNat (mkInd key 0) divisor)) ->
 typing Σ Γ hf (arithmetic_predicate_call key bound (tNat (mkInd key 0) a)
   (literal_nat_next key (tNat (mkInd key 0) fuel))) ->
 ∥ ∑ argument,
  typing Σ Γ argument (arithmetic_predicate_call key order
    (tNat (mkInd key 0) divisor) (tNat (mkInd key 0) a)) *
  typing Σ Γ (arithmetic_worker_bound_apply (key := key) bound order subtract
    (tNat (mkInd key 0) (NatLit.of_N 0)) mapper
    [tNat (mkInd key 0) a;tNat (mkInd key 0) divisor;tNat (mkInd key 0) fuel;hy;argument;hf])
   (arithmetic_predicate_call key bound (tNat (mkInd key 0) (NatLit.sub a divisor))
    (tNat (mkInd key 0) fuel)) *
  arithmetic_worker_conversion Σ Γ key
   (Ast.subst (map trans (map (subst0 points) (List.rev (registered_arguments _ _ _ _ certificate))))
    0 r.(registration_frame))
   (Ast.mkApps (trans worker)
     [Ast.tNat (mkInd key 0) divisor;trans hy;Ast.tNat (mkInd key 0) fuel;
      Ast.tNat (mkInd key 0) (NatLit.sub a divisor);
      trans (arithmetic_worker_bound_apply (key := key) bound order subtract
       (tNat (mkInd key 0) (NatLit.of_N 0)) mapper
       [tNat (mkInd key 0) a;tNat (mkInd key 0) divisor;tNat (mkInd key 0) fuel;hy;argument;hf])]) ∥.
Proof.
 cbn zeta;intros quotient selected local thy thf.
 destruct (arithmetic_worker_registration_arguments_shape Σ key boolean r certificate)
  as [P [b [map_yes [map_no [yes [no shape]]]]]].
 assert (ta : typing Σ Γ (tNat (mkInd key 0) a) (literal_nat_type key))
   by exact (type_Nat Σ Γ key a md view local found).
 assert (td : typing Σ Γ (tNat (mkInd key 0) divisor) (literal_nat_type key))
   by exact (type_Nat Σ Γ key divisor md view local found).
 assert (tf : typing Σ Γ (tNat (mkInd key 0) fuel) (literal_nat_type key))
   by exact (type_Nat Σ Γ key fuel md view local found).
 pose proof (arithmetic_worker_registered_frame_arguments wfΣ view found r certificate
   Γ _ hy _ _ hf local td thy tf ta thf) as arguments.
 rewrite shape in arguments |- *;cbn [List.rev List.map List.app] in arguments |- *.
 destruct (arithmetic_worker_registered_comparison wfΣ hInj hHeads hNorm hComparison view found bview bfound r certificate Γ a divisor
   (tNat (mkInd key 0) fuel) hy hf P b map_yes map_no yes no shape local arguments) as [compared].
 rewrite selected in compared.
 destruct (arithmetic_worker_registered_order_codes wfΣ hInj hHeads hNorm hComparison view found r certificate Γ a divisor
   (tNat (mkInd key 0) fuel) hy hf P b map_yes map_no yes no shape local arguments) as [codes].
 pose proof (arithmetic_worker_registered_remainder_erasure r certificate a divisor fuel hy hf
   P b map_yes map_no yes no shape quotient) as handler.
 exact (arithmetic_worker_selected_remainder wfΣ hInj hHeads hNorm hComparison view found
  (registered_dependencies _ _ _ _ certificate) Γ boolean _ _ _ _
  (registered_frame_body _ _ _ _ certificate)
  (subst0 [hf;tNat (mkInd key 0) a;tNat (mkInd key 0) fuel;hy;tNat (mkInd key 0) divisor] P)
  _ _ _ _ _ (registered_yes_argument _ _ _ _ certificate) a divisor fuel hy hf
  (registered_yes_equation _ _ _ _ certificate) local arguments compared codes thy thf handler).
Qed.

Theorem arithmetic_worker_registered_remainder_positive_step r
 (certificate : arithmetic_worker_registration_certificate Σ key boolean r)
 Γ a divisor fuel hy hf :
 let dependencies := registered_dependencies _ _ _ _ certificate in
 let descriptor := recursive_signature Σ key _ _ _ _ _ _ dependencies in
 let bound := checked_worker_bound_function Σ key _ _ descriptor in
 let worker := checked_worker_function Σ key _ _ descriptor in
 let order := recursive_order _ _ _ _ _ _ _ _ dependencies in
 let mapper := recursive_mapper _ _ _ _ _ _ _ _ dependencies in
 let subtract := recursive_subtract _ _ _ _ _ _ _ _ dependencies in
 let frame := registered_frame_body _ _ _ _ certificate in
 let points := [hf;tNat (mkInd key 0) a;tNat (mkInd key 0) fuel;hy;tNat (mkInd key 0) divisor] in
 r.(registration_quotient) = false -> NatLit.leb divisor a = true ->
 wf_local Σ Γ ->
 typing Σ Γ hy (arithmetic_predicate_call key bound
   (tNat (mkInd key 0) (NatLit.of_N 0)) (tNat (mkInd key 0) divisor)) ->
 typing Σ Γ hf (arithmetic_predicate_call key bound (tNat (mkInd key 0) a)
   (literal_nat_next key (tNat (mkInd key 0) fuel))) ->
 ∥ ∑ argument,
  typing Σ Γ argument (arithmetic_predicate_call key order
    (tNat (mkInd key 0) divisor) (tNat (mkInd key 0) a)) *
  typing Σ Γ (arithmetic_worker_bound_apply (key := key) bound order subtract
    (tNat (mkInd key 0) (NatLit.of_N 0)) mapper
    [tNat (mkInd key 0) a;tNat (mkInd key 0) divisor;tNat (mkInd key 0) fuel;hy;argument;hf])
   (arithmetic_predicate_call key bound (tNat (mkInd key 0) (NatLit.sub a divisor))
    (tNat (mkInd key 0) fuel)) *
  arithmetic_worker_conversion Σ Γ key
   (Ast.subst (map trans points) 0
    (arithmetic_raw_worker_step_lhs (mkInd key 0) r.(registration_worker)))
   (Ast.mkApps (trans worker)
     [Ast.tNat (mkInd key 0) divisor;trans hy;Ast.tNat (mkInd key 0) fuel;
      Ast.tNat (mkInd key 0) (NatLit.sub a divisor);
      trans (arithmetic_worker_bound_apply (key := key) bound order subtract
       (tNat (mkInd key 0) (NatLit.of_N 0)) mapper
       [tNat (mkInd key 0) a;tNat (mkInd key 0) divisor;tNat (mkInd key 0) fuel;hy;argument;hf])]) ∥.
Proof.
 cbn zeta;intros quotient selected local thy thf.
 destruct (arithmetic_worker_registered_remainder_positive r certificate Γ a divisor fuel hy hf
   quotient selected local thy thf) as [[argument [[typed mapped] equation]]].
 apply sq;exists argument;split;[exact (typed,mapped)|].
 eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[|exact equation].
 pose proof (arithmetic_worker_registration_instance wfΣ view found r certificate Γ
   (tNat (mkInd key 0) divisor) hy (tNat (mkInd key 0) fuel) (tNat (mkInd key 0) a) hf
   local (type_Nat Σ Γ key divisor md view local found) thy
   (type_Nat Σ Γ key fuel md view local found) (type_Nat Σ Γ key a md view local found) thf) as step.
 rewrite (arithmetic_worker_registered_frame_composition wfΣ r certificate) in step;exact step.
Qed.

End Point.
