(* Distributed under the terms of the MIT license. *)
(** Instantiating a registered decision frame preserves its actual dependent
    argument typings. Its comparison is connected to binary less-equal by
    the independently checked open equations, not by the function name. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatLiteralShape
 PCUICNatLiteralTyping PCUICNatLiteralSyntax PCUICNatArithmetic PCUICNatBoolean
 PCUICNatPredicates PCUICNatChoice PCUICNatWorkerBound PCUICNatWorkerSignature PCUICNatBooleanFrame PCUICSubslet
 PCUICAnnotatedCumulTyping PCUICClosedTyp PCUICClosed PCUICLiftSubst
 PCUICSubstitution PCUICSubstCongr PCUICWeakeningTyp PCUICSigmaCalculus PCUICInstConv PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNatWorkerRegistration TemplateNatWorkerDependencies
 TemplateNatWorkerFunction TemplateNatWorkerConversion TemplateNatBooleanFrameValidation
 TemplateNatArithmeticValidation TemplateNatBooleanValidation TemplateConversionFoundations
 TemplateConversionVerdicts TemplateNatWorkerBranch TemplateNatWorkerCodes TemplateNatWorkerPositive TemplateNatWorkerBound.
Local Open Scope type_scope.

Lemma arithmetic_worker_registration_arguments_shape {cf : checker_flags} {gc : GuardChecker}
 Σ key boolean r (certificate : arithmetic_worker_registration_certificate Σ key boolean r) :
 ∑ P b map_yes map_no yes no,
 registered_arguments _ _ _ _ certificate = [P;b;map_yes;map_no;yes;no].
Proof.
 pose proof (registered_arguments_erased _ _ _ _ certificate) as erased.
 unfold arithmetic_registration_arguments in erased.
 destruct (registered_arguments _ _ _ _ certificate) as [|P [|b [|map_yes [|map_no [|yes [|no rest]]]]]];
 cbn [map] in erased;try discriminate.
 destruct rest;cbn [map] in erased;[|discriminate].
 exists P,b,map_yes,map_no,yes,no;reflexivity.
Qed.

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

Lemma arithmetic_worker_point_erasure arguments source :
 trans (subst0 arguments source) = Ast.subst (map trans arguments) 0 (trans source).
Proof. unfold subst0;apply TemplateConversionTranslation.trans_subst. Qed.

Lemma arithmetic_worker_point_comparison_erasure r
 (certificate : arithmetic_worker_registration_certificate Σ key boolean r)
 P b map_yes map_no yes no points :
 registered_arguments _ _ _ _ certificate = [P;b;map_yes;map_no;yes;no] ->
 trans (subst0 points b) = Ast.subst (map trans points) 0
  (arithmetic_raw_call r.(registration_comparison) (Ast.tRel 4) (Ast.tRel 1)).
Proof.
 intros shape. pose proof (registered_arguments_erased _ _ _ _ certificate) as erased.
 rewrite shape in erased. cbn [map arithmetic_registration_arguments] in erased.
 injection erased as _ same _ _ _ _.
 rewrite arithmetic_worker_point_erasure,same;reflexivity.
Qed.

Lemma arithmetic_worker_point_comparison_typed Γ negate positive negative P b map_yes map_no yes no :
 subslet Σ Γ [no;yes;map_no;map_yes;b;P]
  (arithmetic_boolean_frame_context key boolean negate positive negative) ->
 typing Σ Γ b (literal_nat_type boolean).
Proof.
 intros arguments.
 destruct (subslet_ass_inv arguments) as [tail0 rest0].
 destruct (subslet_ass_inv tail0) as [tail1 rest1].
 destruct (subslet_ass_inv tail1) as [tail2 rest2].
 destruct (subslet_ass_inv tail2) as [tail3 rest3].
 destruct (subslet_ass_inv tail3) as [tail4 result].
 cbn [arithmetic_boolean_frame_context boolean_frame_yes boolean_frame_no_map boolean_frame_yes_map boolean_frame_b literal_nat_type subst0 subst map] in result.
 exact result.
Qed.
Lemma arithmetic_worker_point_call_erasure function T hy hf fuel a divisor :
 typing Σ [] function T ->
 Ast.subst (map trans [hf;tNat (mkInd key 0) a;fuel;hy;tNat (mkInd key 0) divisor]) 0
   (arithmetic_raw_call (trans function) (Ast.tRel 4) (Ast.tRel 1)) =
 trans (arithmetic_boolean_call key boolean function
   (tNat (mkInd key 0) divisor) (tNat (mkInd key 0) a)).
Proof.
 intros typed. set (points := [hf;tNat (mkInd key 0) a;fuel;hy;tNat (mkInd key 0) divisor]).
 assert (closed_function : Ast.subst (map trans points) 0 (trans function) = trans function).
 { rewrite <- TemplateConversionTranslation.trans_subst.
   change (trans (subst0 points function) = trans function).
   rewrite subst0_inst,(inst_closed0 _ _ (subject_closed (wfΣ := wfΣ) typed));reflexivity. }
 rewrite arithmetic_boolean_call_erasure.
 unfold arithmetic_raw_call;rewrite TemplateConversionTranslation.template_subst_mkApps.
 rewrite closed_function.
 change (Ast.mkApps (trans function)
   [Ast.lift 0 0 (trans (tNat (mkInd key 0) divisor));Ast.lift 0 0 (trans (tNat (mkInd key 0) a))] =
   Ast.mkApps (trans function) [trans (tNat (mkInd key 0) divisor);trans (tNat (mkInd key 0) a)]).
 reflexivity.
Qed.

Theorem arithmetic_worker_registered_comparison r
 (certificate : arithmetic_worker_registration_certificate Σ key boolean r)
 Γ a divisor fuel hy hf P b map_yes map_no yes no :
 registered_arguments _ _ _ _ certificate = [P;b;map_yes;map_no;yes;no] ->
 wf_local Σ Γ ->
 let points := [hf;tNat (mkInd key 0) a;fuel;hy;tNat (mkInd key 0) divisor] in
 subslet Σ Γ (map (subst0 points) [no;yes;map_no;map_yes;b;P])
  (arithmetic_boolean_frame_context key boolean
   (checked_frame_negate _ _ _ _ (registered_frame_body _ _ _ _ certificate))
   (checked_frame_positive _ _ _ _ (registered_frame_body _ _ _ _ certificate))
   (checked_frame_negative _ _ _ _ (registered_frame_body _ _ _ _ certificate))) ->
 ∥ convSpec0 typing Σ Γ (subst0 points b)
   (arithmetic_boolean boolean (NatLit.leb divisor a)) (literal_nat_type boolean) ∥.
Proof.
 cbn zeta;intros shape local arguments.
 pose (function := registered_comparison _ _ _ _ certificate).
 pose proof (registered_comparison_typed _ _ _ _ certificate) as function_typed.
 assert (typed_b : typing Σ Γ
   (subst0 [hf;tNat (mkInd key 0) a;fuel;hy;tNat (mkInd key 0) divisor] b)
   (literal_nat_type boolean)).
 { eapply arithmetic_worker_point_comparison_typed;exact arguments. }
 pose proof (arithmetic_boolean_closed_function wfΣ Γ function function_typed local) as function_here.
 assert (td : typing Σ Γ (tNat (mkInd key 0) divisor) (literal_nat_type key))
   by exact (type_Nat Σ Γ key divisor md view local found).
 assert (ta : typing Σ Γ (tNat (mkInd key 0) a) (literal_nat_type key))
   by exact (type_Nat Σ Γ key a md view local found).
 pose proof (arithmetic_boolean_call_typing view found bview bfound Γ function _ _ function_here td ta) as typed_call.
 assert (same : trans (subst0 [hf;tNat (mkInd key 0) a;fuel;hy;tNat (mkInd key 0) divisor] b) =
   trans (arithmetic_boolean_call key boolean function (tNat (mkInd key 0) divisor) (tNat (mkInd key 0) a))).
 { rewrite (arithmetic_worker_point_comparison_erasure r certificate _ _ _ _ _ _ _ shape).
   rewrite <- (registered_comparison_erased _ _ _ _ certificate).
   eapply arithmetic_worker_point_call_erasure;exact function_typed. }
 destruct (TemplateConversionErasureCoherence.template_erasure_structural_coherence
   wfΣ hInj hHeads hNorm hComparison same typed_b typed_call (chain_nil _ _ _)) as [coherent].
 pose proof (arithmetic_open_boolean_instances wfΣ view found bview bfound natural_less_equal
   function function_typed (registered_comparison_laws _ _ _ _ certificate) Γ local) as laws.
 pose proof (arithmetic_boolean_conversion wfΣ Γ natural_less_equal function local laws divisor a) as calculated.
 apply sq. eapply conv_Trans;[exact (typing_closed_context typed_b)|exact coherent|exact calculated].
Qed.

Lemma arithmetic_worker_point_proposition_typed Γ negate positive negative P b map_yes map_no yes no :
 subslet Σ Γ [no;yes;map_no;map_yes;b;P]
  (arithmetic_boolean_frame_context key boolean negate positive negative) ->
 typing Σ Γ P (tSort sSProp).
Proof.
 intros arguments.
 destruct (subslet_ass_inv arguments) as [tail0 rest0].
 destruct (subslet_ass_inv tail0) as [tail1 rest1].
 destruct (subslet_ass_inv tail1) as [tail2 rest2].
 destruct (subslet_ass_inv tail2) as [tail3 rest3].
 destruct (subslet_ass_inv tail3) as [tail4 rest4].
 destruct (subslet_ass_inv tail4) as [tail5 result].
 cbn [subst0 subst] in result;exact result.
Qed.

Theorem arithmetic_worker_registered_frame_select r
 (certificate : arithmetic_worker_registration_certificate Σ key boolean r)
 Γ a divisor fuel hy hf P b map_yes map_no yes no :
 registered_arguments _ _ _ _ certificate = [P;b;map_yes;map_no;yes;no] ->
 wf_local Σ Γ ->
 let points := [hf;tNat (mkInd key 0) a;fuel;hy;tNat (mkInd key 0) divisor] in
 let point_term := subst0 points in
 let frame := registered_frame_body _ _ _ _ certificate in
 let bit := NatLit.leb divisor a in
 let domain := if bit then point_term P else arithmetic_code_apply (tSort sSProp)
   (checked_frame_negate _ _ _ _ frame) (point_term P) in
 subslet Σ Γ (map point_term [no;yes;map_no;map_yes;b;P])
  (arithmetic_boolean_frame_context key boolean
   (checked_frame_negate _ _ _ _ frame) (checked_frame_positive _ _ _ _ frame)
   (checked_frame_negative _ _ _ _ frame)) ->
 ∥ ∑ argument,
  typing Σ Γ argument domain * typing Σ Γ domain (tSort sSProp) *
  typing Σ Γ (if bit then point_term yes else point_term no) (arithmetic_continuation_type key domain) *
  arithmetic_worker_conversion Σ Γ key
   (Ast.subst (map trans (map point_term [no;yes;map_no;map_yes;b;P])) 0 r.(registration_frame))
   (Ast.mkApps (trans (if bit then point_term yes else point_term no)) [trans argument]) ∥.
Proof.
 cbn zeta;intros shape local arguments.
 destruct (arithmetic_worker_registered_comparison r certificate Γ a divisor fuel hy hf
   P b map_yes map_no yes no shape local arguments) as [compared].
 set (frame := registered_frame_body _ _ _ _ certificate).
 assert (boundary : arithmetic_frame_boundary_certificate
  r.(registration_negate) r.(registration_positive) r.(registration_negative) r.(registration_frame)
  frame (NatLit.leb divisor a)
  (if NatLit.leb divisor a then registered_yes_argument _ _ _ _ certificate
    else registered_no_argument _ _ _ _ certificate)).
 { unfold frame. destruct (NatLit.leb divisor a);
   [exact (registered_yes_equation _ _ _ _ certificate)|exact (registered_no_equation _ _ _ _ certificate)]. }
 destruct (arithmetic_worker_frame_selected_typed wfΣ frame Γ
   (subst0 [hf;tNat (mkInd key 0) a;fuel;hy;tNat (mkInd key 0) divisor] P)
   _ _ _ _ _ _ _ boundary local arguments compared)
   as [[argument [[[typed erased] [sorted handler]] equation]]].
 apply sq;exists argument;exact (((typed,sorted),handler),equation).
Qed.

Lemma arithmetic_worker_point_condition_erasure r
 (certificate : arithmetic_worker_registration_certificate Σ key boolean r)
 P b map_yes map_no yes no points :
 registered_arguments _ _ _ _ certificate = [P;b;map_yes;map_no;yes;no] ->
 trans (subst0 points P) = Ast.subst (map trans points) 0 (arithmetic_registration_condition r).
Proof.
 intros shape. pose proof (registered_arguments_erased _ _ _ _ certificate) as erased.
 rewrite shape in erased;cbn [map arithmetic_registration_arguments] in erased.
 injection erased as same _ _ _ _ _.
 now rewrite arithmetic_worker_point_erasure,same.
Qed.

Theorem arithmetic_worker_registered_order_codes r
 (certificate : arithmetic_worker_registration_certificate Σ key boolean r)
 Γ a divisor fuel hy hf P b map_yes map_no yes no :
 registered_arguments _ _ _ _ certificate = [P;b;map_yes;map_no;yes;no] ->
 wf_local Σ Γ ->
 let points := [hf;tNat (mkInd key 0) a;fuel;hy;tNat (mkInd key 0) divisor] in
 let frame := registered_frame_body _ _ _ _ certificate in
 let dependencies := registered_dependencies _ _ _ _ certificate in
 let order := recursive_order _ _ _ _ _ _ _ _ dependencies in
 subslet Σ Γ (map (subst0 points) [no;yes;map_no;map_yes;b;P])
  (arithmetic_boolean_frame_context key boolean
   (checked_frame_negate _ _ _ _ frame) (checked_frame_positive _ _ _ _ frame)
   (checked_frame_negative _ _ _ _ frame)) ->
 ∥ arithmetic_worker_codes_certificate (Σ := Σ) Γ
   (trans (subst0 points P))
   (trans (arithmetic_predicate_call key order
    (tNat (mkInd key 0) divisor) (tNat (mkInd key 0) a))) ∥.
Proof.
 cbn zeta;intros shape local arguments.
 set (dependencies := registered_dependencies _ _ _ _ certificate).
 set (descriptor := recursive_signature Σ key _ _ _ _ _ _ dependencies).
 set (order := recursive_order _ _ _ _ _ _ _ _ dependencies).
 pose proof (arithmetic_worker_point_proposition_typed Γ _ _ _ _ _ _ _ _ _ arguments) as typedP.
 assert (td : typing Σ [] (tNat (mkInd key 0) divisor) (literal_nat_type key))
   by exact (type_Nat Σ [] key _ md view localenv_nil found).
 assert (ta : typing Σ [] (tNat (mkInd key 0) a) (literal_nat_type key))
   by exact (type_Nat Σ [] key _ md view localenv_nil found).
 pose proof (arithmetic_predicate_call_typing view found
   (checked_worker_sprop_valid Σ key _ _ descriptor) [] order _ _ localenv_nil
   (recursive_order_typed _ _ _ _ _ _ _ _ dependencies) td ta) as sorted0.
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local sorted0) as sorted.
 assert (same : trans (subst0 [hf;tNat (mkInd key 0) a;fuel;hy;tNat (mkInd key 0) divisor] P) =
   trans (arithmetic_predicate_call key order (tNat (mkInd key 0) divisor) (tNat (mkInd key 0) a))).
 { rewrite (arithmetic_worker_point_condition_erasure r certificate _ _ _ _ _ _ _ shape).
   unfold arithmetic_registration_condition.
   rewrite <- (recursive_order_erasure _ _ _ _ _ _ _ _ dependencies).
   match goal with |- ?lhs = _ => change (lhs = trans (arithmetic_boolean_call key boolean order
    (tNat (mkInd key 0) divisor) (tNat (mkInd key 0) a))) end.
   eapply arithmetic_worker_point_call_erasure;
    exact (recursive_order_typed _ _ _ _ _ _ _ _ dependencies). }
 destruct (TemplateConversionErasureCoherence.template_erasure_structural_coherence
   wfΣ hInj hHeads hNorm hComparison same typedP sorted (chain_nil _ _ _)) as [codes].
 apply sq;refine {| checked_worker_code_left := _;checked_worker_code_right := _;
   checked_worker_code_left_typed := typedP;checked_worker_code_right_typed := sorted;
   checked_worker_code_erasures := conj eq_refl eq_refl;checked_worker_code_equation := codes |}.
Qed.

Lemma arithmetic_worker_point_closed_substitution points k function T :
 typing Σ [] function T ->
 Ast.subst (map trans points) k (trans function) = trans function.
Proof.
 intros typed;rewrite <- TemplateConversionTranslation.trans_subst.
 rewrite (subst_closedn points k function);
  [reflexivity|apply (closed_upwards (k := 0) k);[exact (subject_closed (wfΣ := wfΣ) typed)|lia]].
Qed.

Lemma arithmetic_worker_point_closed_lift points function T :
 typing Σ [] function T ->
 Ast.subst (map trans points) 1 (Ast.lift0 1 (trans function)) = trans function.
Proof.
 intros typed;rewrite <- TemplateConversionTranslation.trans_lift.
 rewrite (lift_closed 1 0 function (subject_closed (wfΣ := wfΣ) typed)).
 now apply arithmetic_worker_point_closed_substitution with (T := T).
Qed.

Theorem arithmetic_worker_registered_positive_erasure r
 (certificate : arithmetic_worker_registration_certificate Σ key boolean r)
 a divisor fuel hy hf P b map_yes map_no yes no :
 registered_arguments _ _ _ _ certificate = [P;b;map_yes;map_no;yes;no] ->
 r.(registration_quotient) = true ->
 let dependencies := registered_dependencies _ _ _ _ certificate in
 let descriptor := recursive_signature Σ key _ _ _ _ _ _ dependencies in
 let bound := checked_worker_bound_function Σ key _ _ descriptor in
 let worker := checked_worker_function Σ key _ _ descriptor in
 let order := recursive_order _ _ _ _ _ _ _ _ dependencies in
 let subtract := recursive_subtract _ _ _ _ _ _ _ _ dependencies in
 let mapper := recursive_mapper _ _ _ _ _ _ _ _ dependencies in
 trans (subst0 [hf;tNat (mkInd key 0) a;tNat (mkInd key 0) fuel;hy;tNat (mkInd key 0) divisor] yes) =
 trans (arithmetic_worker_positive_handler (key := key) bound order subtract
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
 rewrite arithmetic_recursive_handler_erasure.
 unfold arithmetic_registration_positive,arithmetic_registration_condition;rewrite quotient.
 set (open_body := Ast.mkApps (Ast.tConstruct (mkInd key 0) 1 [])
   [Ast.mkApps (Ast.lift0 1 (trans worker))
    [Ast.tRel 5;Ast.tRel 4;Ast.tRel 3;
     arithmetic_raw_call (Ast.lift0 1 (trans subtract)) (Ast.tRel 2) (Ast.tRel 5);
     Ast.mkApps (Ast.lift0 1 (trans mapper))
      [Ast.tRel 2;Ast.tRel 5;Ast.tRel 3;Ast.tRel 4;Ast.tRel 0;Ast.tRel 1]]]).
 assert (as_source : Ast.tLambda arithmetic_proof_binder
    (arithmetic_raw_call r.(registration_order) (Ast.tRel 4) (Ast.tRel 1))
    (Ast.mkApps (Ast.tConstruct (mkInd key 0) 1 [])
     [Ast.mkApps (Ast.lift0 1 r.(registration_worker))
      [Ast.tRel 5;Ast.tRel 4;Ast.tRel 3;
       arithmetic_raw_call (Ast.lift0 1 r.(registration_subtract)) (Ast.tRel 2) (Ast.tRel 5);
       Ast.mkApps (Ast.lift0 1 r.(registration_mapper))
        [Ast.tRel 2;Ast.tRel 5;Ast.tRel 3;Ast.tRel 4;Ast.tRel 0;Ast.tRel 1]]]) =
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
 rewrite (arithmetic_worker_point_closed_lift points worker _ (checked_worker_function_typing Σ key _ _ descriptor)),
  (arithmetic_worker_point_closed_lift points subtract _ (recursive_subtract_typed _ _ _ _ _ _ _ _ dependencies)),
  (arithmetic_worker_point_closed_lift points mapper _ (recursive_mapper_typed _ _ _ _ _ _ _ _ dependencies)).

 rewrite (arithmetic_worker_point_closed_substitution points 0 order _
   (recursive_order_typed _ _ _ _ _ _ _ _ dependencies)).
 cbn [Ast.subst List.nth_error List.map].
 reflexivity.
Qed.

Theorem arithmetic_worker_registered_positive r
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
 r.(registration_quotient) = true -> NatLit.leb divisor a = true ->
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
   (Ast.mkApps (Ast.tConstruct (mkInd key 0) 1 [])
    [Ast.mkApps (trans worker)
     [Ast.tNat (mkInd key 0) divisor;trans hy;Ast.tNat (mkInd key 0) fuel;
      Ast.tNat (mkInd key 0) (NatLit.sub a divisor);
      trans (arithmetic_worker_bound_apply (key := key) bound order subtract
       (tNat (mkInd key 0) (NatLit.of_N 0)) mapper
       [tNat (mkInd key 0) a;tNat (mkInd key 0) divisor;tNat (mkInd key 0) fuel;hy;argument;hf])]]) ∥.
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
 destruct (arithmetic_worker_registered_comparison r certificate Γ a divisor
   (tNat (mkInd key 0) fuel) hy hf P b map_yes map_no yes no shape local arguments) as [compared].
 rewrite selected in compared.
 destruct (arithmetic_worker_registered_order_codes r certificate Γ a divisor
   (tNat (mkInd key 0) fuel) hy hf P b map_yes map_no yes no shape local arguments) as [codes].
 pose proof (arithmetic_worker_registered_positive_erasure r certificate a divisor fuel hy hf
   P b map_yes map_no yes no shape quotient) as handler.
 exact (arithmetic_worker_selected_positive wfΣ hInj hHeads hNorm hComparison view found
  (registered_dependencies _ _ _ _ certificate) Γ boolean _ _ _ _
  (registered_frame_body _ _ _ _ certificate)
  (subst0 [hf;tNat (mkInd key 0) a;tNat (mkInd key 0) fuel;hy;tNat (mkInd key 0) divisor] P)
  _ _ _ _ _ (registered_yes_argument _ _ _ _ certificate) a divisor fuel hy hf
  (registered_yes_equation _ _ _ _ certificate) local arguments compared codes thy thf handler).
Qed.

Lemma arithmetic_worker_registered_negative_erasure r
 (certificate : arithmetic_worker_registration_certificate Σ key boolean r)
 a divisor fuel hy hf P b map_yes map_no yes no :
 registered_arguments _ _ _ _ certificate = [P;b;map_yes;map_no;yes;no] ->
 let points := [hf;tNat (mkInd key 0) a;tNat (mkInd key 0) fuel;hy;tNat (mkInd key 0) divisor] in
 let frame := registered_frame_body _ _ _ _ certificate in
 trans (subst0 points no) = Ast.tLambda arithmetic_proof_binder
  (trans (arithmetic_code_apply (tSort sSProp) (checked_frame_negate _ _ _ _ frame) (subst0 points P)))
  (Ast.tNat (mkInd key 0) (if r.(registration_quotient) then NatLit.of_N 0 else a)).
Proof.
 cbn zeta;intros shape.
 pose proof (registered_arguments_erased _ _ _ _ certificate) as erased.
 rewrite shape in erased;cbn [map arithmetic_registration_arguments] in erased.
 injection erased as _ _ _ _ _ same.
 pose proof (arithmetic_worker_point_condition_erasure r certificate
   P b map_yes map_no yes no
   [hf;tNat (mkInd key 0) a;tNat (mkInd key 0) fuel;hy;tNat (mkInd key 0) divisor] shape) as condition.
 destruct (checked_frame_erasures _ _ _ _ (registered_frame_body _ _ _ _ certificate))
   as [negate_erased rest].
 pose proof (arithmetic_worker_point_closed_substitution
   [hf;tNat (mkInd key 0) a;tNat (mkInd key 0) fuel;hy;tNat (mkInd key 0) divisor]
   0 _ _ (checked_frame_negate_typed _ _ _ _ (registered_frame_body _ _ _ _ certificate))) as closed.
 rewrite negate_erased in closed.
 rewrite arithmetic_worker_point_erasure,same.
 match goal with |- _ = ?expected => change (Ast.tLambda arithmetic_proof_binder
   (Ast.subst (map trans [hf;tNat (mkInd key 0) a;tNat (mkInd key 0) fuel;hy;tNat (mkInd key 0) divisor])
    0 (Ast.mkApps r.(registration_negate) [arithmetic_registration_condition r]))
   (Ast.subst (map trans [hf;tNat (mkInd key 0) a;tNat (mkInd key 0) fuel;hy;tNat (mkInd key 0) divisor])
    1 (if r.(registration_quotient) then Ast.tNat (mkInd key 0) (NatLit.of_N 0) else Ast.tRel 2)) = expected) end.
 rewrite TemplateConversionTranslation.template_subst_mkApps;cbn [List.map].
 cbn [map List.map] in closed,condition.
 rewrite closed.
 unfold arithmetic_code_apply;cbn [trans].
 rewrite negate_erased,condition.
 destruct r.(registration_quotient);reflexivity.
Qed.

Theorem arithmetic_worker_registered_stop r
 (certificate : arithmetic_worker_registration_certificate Σ key boolean r)
 Γ a divisor fuel hy hf P b map_yes map_no yes no :
 registered_arguments _ _ _ _ certificate = [P;b;map_yes;map_no;yes;no] ->
 wf_local Σ Γ -> NatLit.leb divisor a = false ->
 let points := [hf;tNat (mkInd key 0) a;tNat (mkInd key 0) fuel;hy;tNat (mkInd key 0) divisor] in
 let frame := registered_frame_body _ _ _ _ certificate in
 subslet Σ Γ (map (subst0 points) [no;yes;map_no;map_yes;b;P])
  (arithmetic_boolean_frame_context key boolean
   (checked_frame_negate _ _ _ _ frame) (checked_frame_positive _ _ _ _ frame)
   (checked_frame_negative _ _ _ _ frame)) ->
 arithmetic_worker_conversion Σ Γ key
  (Ast.subst (map trans (map (subst0 points) [no;yes;map_no;map_yes;b;P])) 0 r.(registration_frame))
  (Ast.tNat (mkInd key 0) (if r.(registration_quotient) then NatLit.of_N 0 else a)).
Proof.
 cbn zeta;intros shape local stopped arguments.
 destruct (arithmetic_worker_registered_comparison r certificate Γ a divisor
  (tNat (mkInd key 0) fuel) hy hf P b map_yes map_no yes no shape local arguments) as [compared].
 rewrite stopped in compared.
 eapply (arithmetic_worker_frame_constant_branch wfΣ hInj hHeads hNorm hComparison
  view found Γ boolean _ _ _ _ (registered_frame_body _ _ _ _ certificate)).
 - exact (registered_no_equation _ _ _ _ certificate).
 - exact local.
 - exact arguments.
 - exact compared.
 - exact (arithmetic_worker_registered_negative_erasure r certificate a divisor fuel hy hf
     P b map_yes map_no yes no shape).
Qed.

Lemma arithmetic_worker_point_substitutions points arguments body :
 closedn (List.length arguments) body ->
 Ast.subst (map trans points) 0 (Ast.subst (map trans arguments) 0 (trans body)) =
 Ast.subst (map trans (map (subst0 points) arguments)) 0 (trans body).
Proof.
 intros closed;rewrite <- !TemplateConversionTranslation.trans_subst.
 rewrite distr_subst,Nat.add_0_r.
 rewrite (subst_closedn points (List.length arguments) body closed).
 reflexivity.
Qed.

Lemma arithmetic_worker_registered_frame_composition r
 (certificate : arithmetic_worker_registration_certificate Σ key boolean r) points :
 Ast.subst (map trans points) 0 (arithmetic_registration_rhs (mkInd key 0) r) =
 Ast.subst (map trans (map (subst0 points) (List.rev (registered_arguments _ _ _ _ certificate))))
   0 r.(registration_frame).
Proof.
 pose proof (arithmetic_worker_point_substitutions points
   (List.rev (registered_arguments _ _ _ _ certificate))
   (checked_frame_body _ _ _ _ (registered_frame_body _ _ _ _ certificate))) as compose.
 assert (closed : closedn (List.length (List.rev (registered_arguments _ _ _ _ certificate)))
   (checked_frame_body _ _ _ _ (registered_frame_body _ _ _ _ certificate))).
 { pose proof (subject_closed (wfΣ := wfΣ)
    (checked_frame_body_typed _ _ _ _ (registered_frame_body _ _ _ _ certificate))) as body_closed.
   destruct (arithmetic_worker_registration_arguments_shape Σ key boolean r certificate)
    as [P [b [my [mn [yes [no shape]]]]]].
   rewrite shape;cbn [List.length List.rev List.app]. exact body_closed. }
 specialize (compose closed).
 destruct (checked_frame_erasures _ _ _ _ (registered_frame_body _ _ _ _ certificate))
  as [_ [_ [_ body_erased]]].
 rewrite body_erased,List.map_rev,(registered_arguments_erased _ _ _ _ certificate) in compose.
 exact compose.
Qed.

Theorem arithmetic_worker_registered_division_positive_step r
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
 r.(registration_quotient) = true -> NatLit.leb divisor a = true ->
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
   (Ast.mkApps (Ast.tConstruct (mkInd key 0) 1 [])
    [Ast.mkApps (trans worker)
     [Ast.tNat (mkInd key 0) divisor;trans hy;Ast.tNat (mkInd key 0) fuel;
      Ast.tNat (mkInd key 0) (NatLit.sub a divisor);
      trans (arithmetic_worker_bound_apply (key := key) bound order subtract
       (tNat (mkInd key 0) (NatLit.of_N 0)) mapper
       [tNat (mkInd key 0) a;tNat (mkInd key 0) divisor;tNat (mkInd key 0) fuel;hy;argument;hf])]]) ∥.
Proof.
 cbn zeta;intros quotient selected local thy thf.
 destruct (arithmetic_worker_registered_positive r certificate Γ a divisor fuel hy hf
   quotient selected local thy thf) as [[argument [[typed mapped] equation]]].
 apply sq;exists argument;split;[exact (typed,mapped)|].
 eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[|exact equation].
 pose proof (arithmetic_worker_registration_instance wfΣ view found r certificate Γ
   (tNat (mkInd key 0) divisor) hy (tNat (mkInd key 0) fuel) (tNat (mkInd key 0) a) hf
   local (type_Nat Σ Γ key divisor md view local found) thy
   (type_Nat Σ Γ key fuel md view local found) (type_Nat Σ Γ key a md view local found) thf) as step.
 rewrite (arithmetic_worker_registered_frame_composition r certificate) in step;exact step.
Qed.

Theorem arithmetic_worker_registered_stopping_step r
 (certificate : arithmetic_worker_registration_certificate Σ key boolean r)
 Γ a divisor fuel hy hf :
 let dependencies := registered_dependencies _ _ _ _ certificate in
 let descriptor := recursive_signature Σ key _ _ _ _ _ _ dependencies in
 let bound := checked_worker_bound_function Σ key _ _ descriptor in
 let points := [hf;tNat (mkInd key 0) a;tNat (mkInd key 0) fuel;hy;tNat (mkInd key 0) divisor] in
 NatLit.leb divisor a = false -> wf_local Σ Γ ->
 typing Σ Γ hy (arithmetic_predicate_call key bound
   (tNat (mkInd key 0) (NatLit.of_N 0)) (tNat (mkInd key 0) divisor)) ->
 typing Σ Γ hf (arithmetic_predicate_call key bound (tNat (mkInd key 0) a)
   (literal_nat_next key (tNat (mkInd key 0) fuel))) ->
 arithmetic_worker_conversion Σ Γ key
  (Ast.subst (map trans points) 0 (arithmetic_raw_worker_step_lhs (mkInd key 0) r.(registration_worker)))
  (Ast.tNat (mkInd key 0) (if r.(registration_quotient) then NatLit.of_N 0 else a)).
Proof.
 cbn zeta;intros stopped local thy thf.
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
 rewrite shape in arguments;cbn [List.rev List.map List.app] in arguments.
 pose proof (arithmetic_worker_registered_stop r certificate Γ a divisor fuel hy hf
   P b map_yes map_no yes no shape local stopped arguments) as ending.
 eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[|exact ending].
 pose proof (arithmetic_worker_registration_instance wfΣ view found r certificate Γ
   (tNat (mkInd key 0) divisor) hy (tNat (mkInd key 0) fuel) (tNat (mkInd key 0) a) hf
   local td thy tf ta thf) as step.
 rewrite (arithmetic_worker_registered_frame_composition r certificate),shape in step;
 cbn [List.rev List.map List.app] in step;exact step.
Qed.

Lemma arithmetic_worker_registered_lhs r
 (certificate : arithmetic_worker_registration_certificate Σ key boolean r)
 a divisor fuel hy hf :
 let descriptor := recursive_signature Σ key _ _ _ _ _ _ (registered_dependencies _ _ _ _ certificate) in
 Ast.subst (map trans [hf;tNat (mkInd key 0) a;tNat (mkInd key 0) fuel;hy;tNat (mkInd key 0) divisor]) 0
  (arithmetic_raw_worker_step_lhs (mkInd key 0) r.(registration_worker)) =
 Ast.mkApps (trans (checked_worker_function Σ key _ _ descriptor))
  [Ast.tNat (mkInd key 0) divisor;trans hy;
   Ast.mkApps (Ast.tConstruct (mkInd key 0) 1 []) [Ast.tNat (mkInd key 0) fuel];
   Ast.tNat (mkInd key 0) a;trans hf].
Proof.
 cbn zeta.
 set (descriptor := recursive_signature Σ key _ _ _ _ _ _ (registered_dependencies _ _ _ _ certificate)).
 pose proof (arithmetic_worker_point_closed_substitution
   [hf;tNat (mkInd key 0) a;tNat (mkInd key 0) fuel;hy;tNat (mkInd key 0) divisor]
   0 _ _ (checked_worker_function_typing Σ key _ _ descriptor)) as closed.
 rewrite (checked_worker_function_erasure Σ key _ _ descriptor) in closed |- *.
 unfold arithmetic_raw_worker_step_lhs.
 repeat (rewrite TemplateConversionTranslation.template_subst_mkApps;cbn [map List.map]).
 cbn [map List.map] in closed;rewrite closed.
 match goal with |- _ = ?expected => change
  (Ast.mkApps r.(registration_worker)
   [Ast.lift0 0 (trans (tNat (mkInd key 0) divisor));Ast.lift0 0 (trans hy);
    Ast.mkApps (Ast.tConstruct (mkInd key 0) 1 []) [Ast.lift0 0 (trans (tNat (mkInd key 0) fuel))];
    Ast.lift0 0 (trans (tNat (mkInd key 0) a));Ast.lift0 0 (trans hf)] = expected) end.
 rewrite <- !TemplateConversionTranslation.trans_lift.
 rewrite !lift0_p;reflexivity.
Qed.

End Point.
