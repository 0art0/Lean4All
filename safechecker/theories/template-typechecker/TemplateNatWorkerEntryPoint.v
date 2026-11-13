(* Distributed under the terms of the MIT license. *)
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
From MetaRocq.SafeChecker Require Import TemplateNatWorkerRegistration TemplateNatWorkerEntryRegistration TemplateNatWorkerDependencies
 TemplateNatWorkerFunction TemplateNatWorkerConversion TemplateNatBooleanFrameValidation
 TemplateNatArithmeticValidation TemplateNatBooleanValidation TemplateConversionFoundations
 TemplateConversionVerdicts TemplateNatWorkerBranch TemplateNatWorkerCodes TemplateNatWorkerPositive TemplateNatWorkerBound TemplateNatWorkerPoint.
Local Open Scope type_scope.

Lemma arithmetic_worker_entry_arguments_shape {cf : checker_flags} {gc : GuardChecker}
 Σ key boolean e (certificate : arithmetic_worker_entry_certificate Σ key boolean e) :
 ∑ P b map_yes map_no yes no,
 entry_source_arguments _ _ _ _ certificate = [P;b;map_yes;map_no;yes;no].
Proof.
 pose proof (entry_arguments_erased _ _ _ _ certificate) as erased.
 unfold arithmetic_entry_arguments in erased.
 destruct (entry_source_arguments _ _ _ _ certificate) as [|P [|b [|map_yes [|map_no [|yes [|no rest]]]]]];
 cbn [map] in erased;try discriminate.
 destruct rest;cbn [map] in erased;[|discriminate].
 exists P,b,map_yes,map_no,yes,no;reflexivity.
Qed.

Section EntryPoint.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 {boolean bmd} (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)).

Lemma arithmetic_worker_entry_frame_arguments e
 (certificate : arithmetic_worker_entry_certificate Σ key boolean e)
 Γ x divisor : wf_local Σ Γ ->
 subslet Σ Γ (map (subst0 [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x])
   (List.rev (entry_source_arguments _ _ _ _ certificate)))
  (arithmetic_boolean_frame_context key boolean
    (checked_frame_negate _ _ _ _ (registered_frame_body _ _ _ _ (entry_registered_worker _ _ _ _ certificate)))
    (checked_frame_positive _ _ _ _ (registered_frame_body _ _ _ _ (entry_registered_worker _ _ _ _ certificate)))
    (checked_frame_negative _ _ _ _ (registered_frame_body _ _ _ _ (entry_registered_worker _ _ _ _ certificate)))).
Proof.
 intros local.
 set (frame := registered_frame_body _ _ _ _ (entry_registered_worker _ _ _ _ certificate)).
 assert (points : subslet Σ Γ [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x] (arithmetic_two_context key)).
 { eapply cons_let_ass;[|exact (type_Nat Σ Γ key divisor md view local found)].
   eapply cons_let_ass;[constructor|exact (type_Nat Σ Γ key x md view local found)]. }
 eapply (arithmetic_worker_arguments_substitute wfΣ);[exact local| |reflexivity|exact points|exact (entry_arguments_typed _ _ _ _ certificate)].
 exact (typing_wf_local (checked_frame_body_typed _ _ _ _ frame)).
Qed.
Lemma arithmetic_worker_entry_call_erasure function T first x divisor : typing Σ [] function T ->
 Ast.subst (map trans [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x]) 0
  (arithmetic_raw_call (trans function) (Ast.tNat (mkInd key 0) first) (Ast.tRel 0)) =
 trans (arithmetic_boolean_call key boolean function (tNat (mkInd key 0) first) (tNat (mkInd key 0) divisor)).
Proof.
 intros typed.
 assert (closed_function : Ast.subst (map trans [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x]) 0
   (trans function) = trans function).
 { rewrite <- TemplateConversionTranslation.trans_subst.
   change (trans (subst0 [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x] function) = trans function).
   rewrite subst0_inst,(inst_closed0 _ _ (subject_closed (wfΣ := wfΣ) typed));reflexivity. }
 rewrite arithmetic_boolean_call_erasure.
 unfold arithmetic_raw_call;rewrite TemplateConversionTranslation.template_subst_mkApps,closed_function.
 reflexivity.
Qed.
Theorem arithmetic_worker_entry_comparison e
 (certificate : arithmetic_worker_entry_certificate Σ key boolean e)
 Γ x divisor P b map_yes map_no yes no :
 entry_source_arguments _ _ _ _ certificate = [P;b;map_yes;map_no;yes;no] ->
 wf_local Σ Γ ->
 ∥ convSpec0 typing Σ Γ (subst0 [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x] b)
  (arithmetic_boolean boolean (NatLit.leb (NatLit.of_N 1) divisor)) (literal_nat_type boolean) ∥.
Proof.
 intros shape local.
 set (base := entry_registered_worker _ _ _ _ certificate).
 set (function := registered_comparison _ _ _ _ base).
 pose proof (registered_comparison_typed _ _ _ _ base) as function_typed.
 pose proof (arithmetic_worker_entry_frame_arguments e certificate Γ x divisor local) as arguments.
 rewrite shape in arguments;cbn [List.rev List.app map] in arguments.
 pose proof (arithmetic_worker_point_comparison_typed _ _ _ _ _ _ _ _ _ _ arguments) as typed_b.
 pose proof (arithmetic_boolean_closed_function wfΣ Γ function function_typed local) as function_here.
 assert (one : typing Σ Γ (tNat (mkInd key 0) (NatLit.of_N 1)) (literal_nat_type key))
   by exact (type_Nat Σ Γ key _ md view local found).
 assert (td : typing Σ Γ (tNat (mkInd key 0) divisor) (literal_nat_type key))
   by exact (type_Nat Σ Γ key _ md view local found).
 pose proof (arithmetic_boolean_call_typing view found bview bfound Γ function _ _ function_here one td) as typed_call.
 assert (same : trans (subst0 [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x] b) =
   trans (arithmetic_boolean_call key boolean function (tNat (mkInd key 0) (NatLit.of_N 1)) (tNat (mkInd key 0) divisor))).
 { pose proof (entry_arguments_erased _ _ _ _ certificate) as erased.
   rewrite shape in erased;cbn [arithmetic_entry_arguments map] in erased.
   injection erased as _ comparison _ _ _ _.
   rewrite arithmetic_worker_point_erasure,comparison.
   rewrite <- (registered_comparison_erased _ _ _ _ base).
   eapply arithmetic_worker_entry_call_erasure;exact function_typed. }
 destruct (TemplateConversionErasureCoherence.template_erasure_structural_coherence
   wfΣ hInj hHeads hNorm hComparison same typed_b typed_call (chain_nil _ _ _)) as [coherent].
 pose proof (arithmetic_open_boolean_instances wfΣ view found bview bfound natural_less_equal function function_typed
   (registered_comparison_laws _ _ _ _ base) Γ local) as laws.
 pose proof (arithmetic_boolean_conversion wfΣ Γ natural_less_equal function local laws (NatLit.of_N 1) divisor) as calculated.
 apply sq;eapply conv_Trans;[exact (typing_closed_context typed_b)|exact coherent|exact calculated].
Qed.
Theorem arithmetic_worker_entry_frame_select e
 (certificate : arithmetic_worker_entry_certificate Σ key boolean e)
 Γ x divisor P b map_yes map_no yes no :
 entry_source_arguments _ _ _ _ certificate = [P;b;map_yes;map_no;yes;no] ->
 wf_local Σ Γ ->
 let points := [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x] in
 let point_term := subst0 points in
 let frame := registered_frame_body _ _ _ _ (entry_registered_worker _ _ _ _ certificate) in
 let bit := NatLit.leb (NatLit.of_N 1) divisor in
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
   (Ast.subst (map trans (map point_term [no;yes;map_no;map_yes;b;P])) 0 e.(entry_registration).(registration_frame))
   (Ast.mkApps (trans (if bit then point_term yes else point_term no)) [trans argument]) ∥.
Proof.
 cbn zeta;intros shape local arguments.
 destruct (arithmetic_worker_entry_comparison e certificate Γ x divisor
   P b map_yes map_no yes no shape local) as [compared].
 set (frame := registered_frame_body _ _ _ _ (entry_registered_worker _ _ _ _ certificate)).
 assert (boundary : arithmetic_frame_boundary_certificate
  e.(entry_registration).(registration_negate) e.(entry_registration).(registration_positive) e.(entry_registration).(registration_negative) e.(entry_registration).(registration_frame)
  frame (NatLit.leb (NatLit.of_N 1) divisor)
  (if NatLit.leb (NatLit.of_N 1) divisor then registered_yes_argument _ _ _ _ (entry_registered_worker _ _ _ _ certificate)
    else registered_no_argument _ _ _ _ (entry_registered_worker _ _ _ _ certificate))).
 { unfold frame. destruct (NatLit.leb (NatLit.of_N 1) divisor);
   [exact (registered_yes_equation _ _ _ _ (entry_registered_worker _ _ _ _ certificate))|exact (registered_no_equation _ _ _ _ (entry_registered_worker _ _ _ _ certificate))]. }
 destruct (arithmetic_worker_frame_selected_typed wfΣ frame Γ
   (subst0 [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x] P)
   _ _ _ _ _ _ _ boundary local arguments compared)
   as [[argument [[[typed erased] [sorted handler]] equation]]].
 apply sq;exists argument;exact (((typed,sorted),handler),equation).
Qed.

Lemma arithmetic_worker_entry_condition_erasure e
 (certificate : arithmetic_worker_entry_certificate Σ key boolean e)
 P b map_yes map_no yes no points :
 entry_source_arguments _ _ _ _ certificate = [P;b;map_yes;map_no;yes;no] ->
 trans (subst0 points P) = Ast.subst (map trans points) 0 (arithmetic_entry_condition (mkInd key 0) e.(entry_registration)).
Proof.
 intros shape;pose proof (entry_arguments_erased _ _ _ _ certificate) as erased.
 rewrite shape in erased;cbn [map arithmetic_entry_arguments] in erased.
 injection erased as same _ _ _ _ _.
 now rewrite arithmetic_worker_point_erasure,same.
Qed.
Theorem arithmetic_worker_entry_bound_codes e
 (certificate : arithmetic_worker_entry_certificate Σ key boolean e)
 Γ x divisor P b map_yes map_no yes no :
 entry_source_arguments _ _ _ _ certificate = [P;b;map_yes;map_no;yes;no] -> wf_local Σ Γ ->
 let points := [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x] in
 let base := entry_registered_worker _ _ _ _ certificate in
 let bound := arithmetic_entry_source_bound base in
 subslet Σ Γ (map (subst0 points) [no;yes;map_no;map_yes;b;P])
  (arithmetic_boolean_frame_context key boolean
   (checked_frame_negate _ _ _ _ (registered_frame_body _ _ _ _ base))
   (checked_frame_positive _ _ _ _ (registered_frame_body _ _ _ _ base))
   (checked_frame_negative _ _ _ _ (registered_frame_body _ _ _ _ base))) ->
 ∥ arithmetic_worker_codes_certificate (Σ := Σ) Γ (trans (subst0 points P))
   (trans (arithmetic_predicate_call key bound (tNat (mkInd key 0) (NatLit.of_N 0)) (tNat (mkInd key 0) divisor))) ∥.
Proof.
 cbn zeta;intros shape local arguments.
 set (base := entry_registered_worker _ _ _ _ certificate).
 set (descriptor := recursive_signature Σ key _ _ _ _ _ _ (registered_dependencies _ _ _ _ base)).
 set (bound := arithmetic_entry_source_bound base).
 pose proof (checked_worker_bound_typing Σ key _ _ descriptor) as bound_typed.
 pose proof (arithmetic_worker_point_proposition_typed Γ _ _ _ _ _ _ _ _ _ arguments) as typedP.
 assert (tz : typing Σ [] (tNat (mkInd key 0) (NatLit.of_N 0)) (literal_nat_type key))
   by exact (type_Nat Σ [] key _ md view localenv_nil found).
 assert (td : typing Σ [] (tNat (mkInd key 0) divisor) (literal_nat_type key))
   by exact (type_Nat Σ [] key _ md view localenv_nil found).
 pose proof (arithmetic_predicate_call_typing view found (checked_worker_sprop_valid Σ key _ _ descriptor)
   [] bound _ _ localenv_nil bound_typed tz td) as sorted0.
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local sorted0) as sorted.
 assert (same : trans (subst0 [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x] P) =
   trans (arithmetic_predicate_call key bound (tNat (mkInd key 0) (NatLit.of_N 0)) (tNat (mkInd key 0) divisor))).
 { rewrite (arithmetic_worker_entry_condition_erasure e certificate _ _ _ _ _ _ _ shape).
   unfold arithmetic_entry_condition.
   rewrite <- (checked_worker_bound_erasure Σ key _ _ descriptor).
   match goal with |- ?lhs = _ => change (lhs = trans (arithmetic_boolean_call key boolean bound
     (tNat (mkInd key 0) (NatLit.of_N 0)) (tNat (mkInd key 0) divisor))) end.
   eapply arithmetic_worker_entry_call_erasure;exact bound_typed. }
 destruct (TemplateConversionErasureCoherence.template_erasure_structural_coherence
   wfΣ hInj hHeads hNorm hComparison same typedP sorted (chain_nil _ _ _)) as [codes].
 apply sq;refine {| checked_worker_code_left := _;checked_worker_code_right := _;
  checked_worker_code_left_typed := typedP;checked_worker_code_right_typed := sorted;
  checked_worker_code_erasures := conj eq_refl eq_refl;checked_worker_code_equation := codes |}.
Qed.

Definition arithmetic_worker_entry_body bound worker initial x divisor :=
 arithmetic_worker_application (key := key) bound (tNat (mkInd key 0) (NatLit.of_N 0)) worker
  [tNat (mkInd key 0) divisor;tRel 0;literal_nat_next key (tNat (mkInd key 0) x);tNat (mkInd key 0) x;
   arithmetic_worker_initial_apply key bound initial (tNat (mkInd key 0) x)].
Lemma arithmetic_worker_entry_body_typed e
 (certificate : arithmetic_worker_entry_certificate Σ key boolean e) Γ x divisor :
 wf_local Σ Γ ->
 let base := entry_registered_worker _ _ _ _ certificate in
 let descriptor := recursive_signature Σ key _ _ _ _ _ _ (registered_dependencies _ _ _ _ base) in
 let bound := arithmetic_entry_source_bound base in
 typing Σ (Γ ,, vass arithmetic_proof_binder sSProp
  (arithmetic_predicate_call key bound (tNat (mkInd key 0) (NatLit.of_N 0)) (tNat (mkInd key 0) divisor)))
  (arithmetic_worker_entry_body bound (checked_worker_function Σ key _ _ descriptor)
    (entry_source_initial _ _ _ _ certificate) x divisor) (literal_nat_type key).
Proof.
 cbn zeta;intros local.
 set (base := entry_registered_worker _ _ _ _ certificate).
 set (descriptor := recursive_signature Σ key _ _ _ _ _ _ (registered_dependencies _ _ _ _ base)).
 set (bound := arithmetic_entry_source_bound base).
 set (zero := tNat (mkInd key 0) (NatLit.of_N 0)).
 set (nt := tNat (mkInd key 0) x);set (dt := tNat (mkInd key 0) divisor).
 pose proof (checked_worker_bound_typing Σ key _ _ descriptor) as bt.
 pose proof (checked_worker_sprop_valid Σ key _ _ descriptor) as sv.
 assert (tz : typing Σ [] zero (literal_nat_type key)) by exact (type_Nat Σ [] key _ md view localenv_nil found).
 assert (td0 : typing Σ [] dt (literal_nat_type key)) by exact (type_Nat Σ [] key _ md view localenv_nil found).
 pose proof (arithmetic_predicate_call_typing view found sv [] bound zero dt localenv_nil bt tz td0) as sorted0.
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local sorted0) as sorted.
 set (domain := arithmetic_predicate_call key bound zero dt).
 pose proof (arithmetic_proof_context Γ domain sorted) as extended.
 assert (proof : typing Σ (Γ ,, vass arithmetic_proof_binder sSProp domain) (tRel 0) domain).
 { pose proof (type_Rel Σ _ 0 (vass arithmetic_proof_binder sSProp domain) extended eq_refl) as variable.
   change (typing Σ (Γ ,, vass arithmetic_proof_binder sSProp domain) (tRel 0) (lift0 1 domain)) in variable.
   now rewrite (lift_closed 1 0 domain (subject_closed sorted0)) in variable. }
 assert (tn : typing Σ (Γ ,, vass arithmetic_proof_binder sSProp domain) nt (literal_nat_type key)) by exact (type_Nat Σ _ key _ md view extended found).
 assert (td : typing Σ (Γ ,, vass arithmetic_proof_binder sSProp domain) dt (literal_nat_type key)) by exact (type_Nat Σ _ key _ md view extended found).
 pose proof (literal_rule_next_typing wfΣ _ key md view nt extended found tn) as next_typed.
 pose proof (arithmetic_worker_initial_application wfΣ view found sv bound bt _
   (entry_source_initial _ _ _ _ certificate) nt extended (entry_initial_typed _ _ _ _ certificate) tn) as initial_typed.
 pose proof (arithmetic_worker_arguments wfΣ bound zero bt tz _ dt (tRel 0)
   (literal_nat_next key nt) nt _ extended td proof next_typed tn initial_typed) as arguments.
 exact (arithmetic_worker_substituted_application wfΣ view found sv bound zero bt tz _ _
   [dt;tRel 0;literal_nat_next key nt;nt;
    arithmetic_worker_initial_apply key bound (entry_source_initial _ _ _ _ certificate) nt] extended
   (checked_worker_function_typing Σ key _ _ descriptor) arguments).
Qed.
Lemma arithmetic_worker_entry_body_erased bound worker initial x divisor :
 trans (arithmetic_worker_entry_body bound worker initial x divisor) =
 Ast.mkApps (trans worker)
  [Ast.tNat (mkInd key 0) divisor;Ast.tRel 0;
   arithmetic_raw_next (mkInd key 0) (Ast.tNat (mkInd key 0) x);Ast.tNat (mkInd key 0) x;
   Ast.mkApps (trans initial) [Ast.tNat (mkInd key 0) x]].
Proof.
 unfold arithmetic_worker_entry_body;rewrite arithmetic_worker_application_erasure.
 unfold arithmetic_worker_initial_apply,literal_nat_next,arithmetic_raw_next;cbn [trans];reflexivity.
Qed.

Theorem arithmetic_worker_entry_positive_erasure e
 (certificate : arithmetic_worker_entry_certificate Σ key boolean e)
 x divisor P b map_yes map_no yes no :
 entry_source_arguments _ _ _ _ certificate = [P;b;map_yes;map_no;yes;no] ->
 let base := entry_registered_worker _ _ _ _ certificate in
 let descriptor := recursive_signature Σ key _ _ _ _ _ _ (registered_dependencies _ _ _ _ base) in
 let bound := arithmetic_entry_source_bound base in
 trans (subst0 [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x] yes) =
 trans (tLambda arithmetic_proof_binder sSProp Sort.type1
  (arithmetic_predicate_call key bound (tNat (mkInd key 0) (NatLit.of_N 0)) (tNat (mkInd key 0) divisor))
  (literal_nat_type key)
  (arithmetic_worker_entry_body bound (checked_worker_function Σ key _ _ descriptor)
    (entry_source_initial _ _ _ _ certificate) x divisor)).
Proof.
 cbn zeta;intros shape.
 set (base := entry_registered_worker _ _ _ _ certificate).
 set (descriptor := recursive_signature Σ key _ _ _ _ _ _ (registered_dependencies _ _ _ _ base)).
 set (bound := arithmetic_entry_source_bound base).
 set (worker := checked_worker_function Σ key _ _ descriptor).
 set (initial := entry_source_initial _ _ _ _ certificate).
 set (points := [tNat (mkInd key 0) divisor;tNat (mkInd key 0) x]).
 pose proof (entry_arguments_erased _ _ _ _ certificate) as erased.
 rewrite shape in erased;cbn [map arithmetic_entry_arguments] in erased.
 injection erased as _ _ _ _ same _.
 rewrite arithmetic_worker_point_erasure,same.
 change (Ast.subst (map trans points) 0 (arithmetic_entry_positive (mkInd key 0) e) =
   Ast.tLambda arithmetic_proof_binder
    (trans (arithmetic_predicate_call key bound (tNat (mkInd key 0) (NatLit.of_N 0)) (tNat (mkInd key 0) divisor)))
    (trans (arithmetic_worker_entry_body bound worker initial x divisor))).
 rewrite arithmetic_worker_entry_body_erased.
 assert (as_source : arithmetic_entry_positive (mkInd key 0) e =
   Ast.tLambda arithmetic_proof_binder
    (arithmetic_raw_call (trans bound) (Ast.tNat (mkInd key 0) (NatLit.of_N 0)) (Ast.tRel 0))
    (Ast.mkApps (Ast.lift0 1 (trans worker)) [Ast.tRel 1;Ast.tRel 0;
     arithmetic_raw_next (mkInd key 0) (Ast.tRel 2);Ast.tRel 2;
     Ast.mkApps (Ast.lift0 1 (trans initial)) [Ast.tRel 2]])).
 { pose proof (checked_worker_bound_erasure Σ key _ _ descriptor) as eb.
   pose proof (checked_worker_function_erasure Σ key _ _ descriptor) as ew.
   pose proof (entry_initial_erased _ _ _ _ certificate) as ei.
   change (trans bound = registration_bound (entry_registration e)) in eb.
   change (trans worker = registration_worker (entry_registration e)) in ew.
   change (trans initial = entry_initial_map e) in ei.
   unfold arithmetic_entry_positive,arithmetic_entry_condition;rewrite eb,ew,ei;reflexivity. }
 rewrite as_source.
 assert (domain : trans (arithmetic_predicate_call key bound
   (tNat (mkInd key 0) (NatLit.of_N 0)) (tNat (mkInd key 0) divisor)) =
    arithmetic_raw_call (trans bound) (Ast.tNat (mkInd key 0) (NatLit.of_N 0)) (Ast.tNat (mkInd key 0) divisor)).
 { unfold arithmetic_predicate_call,arithmetic_apply,arithmetic_raw_call;cbn [trans];rewrite !AstUtils.mkApps_app;reflexivity. }
 rewrite domain.
 pose proof (arithmetic_worker_point_closed_substitution wfΣ points 0 bound _
    (checked_worker_bound_typing Σ key _ _ descriptor)) as bc.
 pose proof (arithmetic_worker_point_closed_lift wfΣ points worker _
    (checked_worker_function_typing Σ key _ _ descriptor)) as wc.
 pose proof (arithmetic_worker_point_closed_lift wfΣ points initial _
    (entry_initial_typed _ _ _ _ certificate)) as ic.
 match goal with |- _ = ?expected => change (Ast.tLambda arithmetic_proof_binder
  (Ast.subst (map trans points) 0
    (arithmetic_raw_call (trans bound) (Ast.tNat (mkInd key 0) (NatLit.of_N 0)) (Ast.tRel 0)))
  (Ast.subst (map trans points) 1
    (Ast.mkApps (Ast.lift0 1 (trans worker)) [Ast.tRel 1;Ast.tRel 0;
      arithmetic_raw_next (mkInd key 0) (Ast.tRel 2);Ast.tRel 2;
      Ast.mkApps (Ast.lift0 1 (trans initial)) [Ast.tRel 2]])) = expected) end.
 f_equal.
 - unfold arithmetic_raw_call.
   rewrite TemplateConversionTranslation.template_subst_mkApps.
     rewrite bc.
   unfold points;reflexivity.
 - rewrite TemplateConversionTranslation.template_subst_mkApps,wc.
   cbn [List.map].
   rewrite TemplateConversionTranslation.template_subst_mkApps,ic.
   unfold points,arithmetic_raw_next;reflexivity.
Qed.

Lemma arithmetic_worker_entry_body_substitution bound worker initial x divisor proof Tw Ti :
 typing Σ [] worker Tw -> typing Σ [] initial Ti ->
 Ast.subst [trans proof] 0 (trans (arithmetic_worker_entry_body bound worker initial x divisor)) =
 trans (arithmetic_worker_application (key := key) bound (tNat (mkInd key 0) (NatLit.of_N 0)) worker
  [tNat (mkInd key 0) divisor;proof;literal_nat_next key (tNat (mkInd key 0) x);tNat (mkInd key 0) x;
   arithmetic_worker_initial_apply key bound initial (tNat (mkInd key 0) x)]).
Proof.
 intros tw ti;rewrite arithmetic_worker_entry_body_erased,arithmetic_worker_application_erasure.
 pose proof (arithmetic_worker_point_closed_substitution wfΣ [proof] 0 worker Tw tw) as wc.
 pose proof (arithmetic_worker_point_closed_substitution wfΣ [proof] 0 initial Ti ti) as ic.
 change (Ast.subst [trans proof] 0 (trans worker) = trans worker) in wc.
 change (Ast.subst [trans proof] 0 (trans initial) = trans initial) in ic.
 unfold arithmetic_raw_next,literal_nat_next,arithmetic_worker_initial_apply;cbn [trans].
 repeat (rewrite TemplateConversionTranslation.template_subst_mkApps;cbn [map List.map]).
 rewrite wc,ic.
 change (Ast.mkApps (trans worker)
  [Ast.tNat (mkInd key 0) divisor;Ast.lift0 0 (trans proof);
   Ast.mkApps (Ast.tConstruct (mkInd key 0) 1 []) [Ast.tNat (mkInd key 0) x];
   Ast.tNat (mkInd key 0) x;Ast.mkApps (trans initial) [Ast.tNat (mkInd key 0) x]] =
  Ast.mkApps (trans worker)
  [Ast.tNat (mkInd key 0) divisor;trans proof;
   Ast.mkApps (Ast.tConstruct (mkInd key 0) 1 []) [Ast.tNat (mkInd key 0) x];
   Ast.tNat (mkInd key 0) x;Ast.mkApps (trans initial) [Ast.tNat (mkInd key 0) x]]).
 rewrite <- TemplateConversionTranslation.trans_lift,lift0_p;reflexivity.
Qed.

End EntryPoint.
