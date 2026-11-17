From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)
(** Finite registration data is untrusted syntax. The reference runner checks
    the dependencies, comparison, both frame cases, dependent arguments and
    generic worker equation. Acceptance is not yet a numerical worker law. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree PCUICSubstitution PCUICWeakeningTyp PCUICLiftSubst PCUICClosed PCUICClosedTyp
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICNatWorkerSignature
 PCUICNatWorkerBound PCUICNatPredicates PCUICNatArithmetic PCUICNatChoice PCUICNatBoolean PCUICNatBooleanFrame PCUICSubslet.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateNatBooleanType.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectCheck
 TemplateNatArithmeticValidation TemplateNatWorkerDependencies TemplateNatWorkerFunction
 TemplateNatWorkerEquation TemplateNatBooleanValidation TemplateNatBooleanFrameValidation
 TemplateNatFrameArguments TemplateNatWorkerConversion TemplateNatWorkerBranch TemplateNatWorkerPositive.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Record arithmetic_worker_registration_input := {
 registration_quotient : bool;
 registration_bound : Ast.term;
 registration_worker : Ast.term;
 registration_order : Ast.term;
 registration_predecessor : Ast.term;
 registration_subtract : Ast.term;
 registration_mapper : Ast.term;
 registration_comparison : Ast.term;
 registration_negate : Ast.term;
 registration_positive : Ast.term;
 registration_negative : Ast.term;
 registration_frame : Ast.term;
 registration_map_yes : Ast.term;
 registration_map_no : Ast.term
}.
Definition arithmetic_registration_condition (r : arithmetic_worker_registration_input) :=
 arithmetic_raw_call r.(registration_order) (Ast.tRel 4) (Ast.tRel 1).
Definition arithmetic_registration_positive ind (r : arithmetic_worker_registration_input) :=
 Ast.tLambda arithmetic_proof_binder (arithmetic_registration_condition r)
  (let next := Ast.mkApps (TemplateSyntaxSharing.shared_lift0 1 r.(registration_worker))
    [Ast.tRel 5;Ast.tRel 4;Ast.tRel 3;
     arithmetic_raw_call (TemplateSyntaxSharing.shared_lift0 1 r.(registration_subtract)) (Ast.tRel 2) (Ast.tRel 5);
     Ast.mkApps (TemplateSyntaxSharing.shared_lift0 1 r.(registration_mapper))
      [Ast.tRel 2;Ast.tRel 5;Ast.tRel 3;Ast.tRel 4;Ast.tRel 0;Ast.tRel 1]] in
   if r.(registration_quotient) then Ast.mkApps (Ast.tConstruct ind 1 []) [next] else next).
Definition arithmetic_registration_negative ind (r : arithmetic_worker_registration_input) :=
 Ast.tLambda arithmetic_proof_binder
  (Ast.mkApps r.(registration_negate) [arithmetic_registration_condition r])
  (if r.(registration_quotient) then Ast.tNat ind (NatLit.of_N 0) else Ast.tRel 2).
Definition arithmetic_registration_arguments ind (r : arithmetic_worker_registration_input) :=
 [arithmetic_registration_condition r;
  arithmetic_raw_call r.(registration_comparison) (Ast.tRel 4) (Ast.tRel 1);
  Ast.mkApps r.(registration_map_yes) [Ast.tRel 4;Ast.tRel 1];
  Ast.mkApps r.(registration_map_no) [Ast.tRel 4;Ast.tRel 1];
  arithmetic_registration_positive ind r;arithmetic_registration_negative ind r].
Definition arithmetic_registration_rhs ind (r : arithmetic_worker_registration_input) :=
 TemplateSyntaxSharing.shared_subst (List.rev (arithmetic_registration_arguments ind r)) 0 r.(registration_frame).
Definition arithmetic_worker_registration_check declarations universes valid_sort valid_instance
 ind boolean (r : arithmetic_worker_registration_input) :=
 direct_bind (arithmetic_worker_dependencies_check declarations universes valid_sort valid_instance
  ind r.(registration_bound) r.(registration_worker) r.(registration_order)
  r.(registration_predecessor) r.(registration_subtract) r.(registration_mapper)) (fun _ =>
 direct_bind (arithmetic_validate_boolean declarations universes valid_sort valid_instance
  ind boolean natural_less_equal r.(registration_comparison)) (fun _ =>
 direct_bind (arithmetic_validate_frame declarations universes valid_sort valid_instance
  ind boolean r.(registration_negate) r.(registration_positive) r.(registration_negative) r.(registration_frame)) (fun _ =>
 let context := arithmetic_raw_worker_step_context ind r.(registration_bound)
  (Ast.tNat ind (NatLit.of_N 0)) in
 direct_bind (arithmetic_frame_arguments_check declarations universes valid_sort valid_instance
  ind boolean r.(registration_negate) r.(registration_positive) r.(registration_negative)
  context (arithmetic_registration_arguments ind r)) (fun _ =>
 arithmetic_worker_equation_check declarations universes valid_sort valid_instance ind context
  (arithmetic_raw_worker_step_lhs ind r.(registration_worker)) (arithmetic_registration_rhs ind r))))).

Record arithmetic_worker_registration_certificate {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) key boolean (r : arithmetic_worker_registration_input) := {
 registered_dependencies : arithmetic_worker_dependencies Σ key r.(registration_bound)
  r.(registration_worker) r.(registration_order) r.(registration_predecessor)
  r.(registration_subtract) r.(registration_mapper);
 registered_comparison : term;
 registered_comparison_typed : typing Σ [] registered_comparison (arithmetic_boolean_binary_type key boolean);
 registered_comparison_erased : trans registered_comparison = r.(registration_comparison);
 registered_comparison_laws : arithmetic_open_boolean_equations (Σ := Σ) (key := key) (boolean := boolean)
  natural_less_equal registered_comparison;
 registered_frame_body : arithmetic_frame_body_certificate (Σ := Σ) (key := key) (boolean := boolean)
  r.(registration_negate) r.(registration_positive) r.(registration_negative) r.(registration_frame);
 registered_yes_argument : Ast.term;
 registered_yes_equation : arithmetic_frame_boundary_certificate
  r.(registration_negate) r.(registration_positive) r.(registration_negative) r.(registration_frame)
  registered_frame_body true registered_yes_argument;
 registered_no_argument : Ast.term;
 registered_no_equation : arithmetic_frame_boundary_certificate
  r.(registration_negate) r.(registration_positive) r.(registration_negative) r.(registration_frame)
  registered_frame_body false registered_no_argument;
 registered_arguments : list term;
 registered_arguments_typed : subslet Σ
  (arithmetic_worker_step_context key
    (checked_worker_bound_function Σ key r.(registration_bound) r.(registration_worker)
     (recursive_signature Σ key r.(registration_bound) r.(registration_worker) r.(registration_order)
      r.(registration_predecessor) r.(registration_subtract) r.(registration_mapper) registered_dependencies))
    (tNat (mkInd key 0) (NatLit.of_N 0)))
  (List.rev registered_arguments)
  (arithmetic_boolean_frame_context key boolean
    (checked_frame_negate _ _ _ _ registered_frame_body)
    (checked_frame_positive _ _ _ _ registered_frame_body)
    (checked_frame_negative _ _ _ _ registered_frame_body));
 registered_arguments_erased : map trans registered_arguments = arithmetic_registration_arguments (mkInd key 0) r;
 registered_step_equation : arithmetic_worker_equation_certificate (Σ := Σ) (key := key)
  (arithmetic_raw_worker_step_context (mkInd key 0) r.(registration_bound)
    (Ast.tNat (mkInd key 0) (NatLit.of_N 0)))
  (arithmetic_raw_worker_step_lhs (mkInd key 0) r.(registration_worker))
  (arithmetic_registration_rhs (mkInd key 0) r);
 registered_step_context : checked_worker_context _ _ _ registered_step_equation =
  arithmetic_worker_step_context key
   (checked_worker_bound_function Σ key r.(registration_bound) r.(registration_worker)
    (recursive_signature Σ key r.(registration_bound) r.(registration_worker) r.(registration_order)
     r.(registration_predecessor) r.(registration_subtract) r.(registration_mapper) registered_dependencies))
   (tNat (mkInd key 0) (NatLit.of_N 0))
}.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 {boolean bmd} (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd))
 (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Theorem arithmetic_worker_registration_sound r :
 arithmetic_worker_registration_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) r ↦ Some tt ->
 ∥ arithmetic_worker_registration_certificate Σ key boolean r ∥.
Proof.
 unfold arithmetic_worker_registration_check,direct_bind;intros observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[ok|] [dependencies_run rest]];
  [destruct ok|apply arithmetic_validation_return_inv in rest;discriminate].
 destruct (arithmetic_worker_dependencies_sound wfΣ hInj hHeads hNorm hComparison
   translated view found valid_sort valid_instance sorts instances _ _ _ _ _ _ dependencies_run)
   as [dependencies].
 destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[ok|] [comparison_run rest2]];
  [destruct ok|apply arithmetic_validation_return_inv in rest2;discriminate].
 destruct (arithmetic_boolean_validation_sound wfΣ hInj hHeads hNorm hComparison
   translated view found bview bfound valid_sort valid_instance sorts instances _ _ comparison_run)
   as [[comparison [[comparison_typed comparison_erased] comparison_laws]]].
 destruct (arithmetic_validation_bind_inv _ _ _ rest2) as [[ok|] [frame_run rest3]];
  [destruct ok|apply arithmetic_validation_return_inv in rest3;discriminate].
 destruct (arithmetic_validate_frame_sound wfΣ hInj hHeads hNorm hComparison
   translated valid_sort valid_instance sorts instances view found bview bfound _ _ _ _ frame_run)
   as [[body_certificate [[yes yes_equation] [no no_equation]]]].
 destruct (arithmetic_validation_bind_inv _ _ _ rest3) as [[ok|] [arguments_run step_run]];
  [destruct ok|apply arithmetic_validation_return_inv in step_run;discriminate].
 set (descriptor := recursive_signature Σ key _ _ _ _ _ _ dependencies).
 set (bound := checked_worker_bound_function Σ key _ _ descriptor).
 set (context := arithmetic_worker_step_context key bound (tNat (mkInd key 0) (NatLit.of_N 0))).
 assert (zero_typed : typing Σ [] (tNat (mkInd key 0) (NatLit.of_N 0)) (literal_nat_type key))
   by exact (type_Nat Σ [] key _ md view localenv_nil found).
 assert (local : wf_local Σ context).
 { exact (arithmetic_worker_step_context_wf wfΣ view found
   (checked_worker_sprop_valid Σ key _ _ descriptor) bound _
   (checked_worker_bound_typing Σ key _ _ descriptor) zero_typed). }
 assert (erased_context : trans_local context = arithmetic_raw_worker_step_context (mkInd key 0)
   r.(registration_bound) (Ast.tNat (mkInd key 0) (NatLit.of_N 0))).
 { unfold context,bound;rewrite arithmetic_worker_step_context_erasure.
   now rewrite (checked_worker_bound_erasure Σ key _ _ descriptor). }
 destruct (arithmetic_frame_arguments_check_correct wfΣ hInj hHeads hNorm hComparison
   translated valid_sort valid_instance sorts instances
   _ _ _ _ body_certificate context (arithmetic_registration_arguments (mkInd key 0) r) local)
   as [result [run sound]].
 rewrite erased_context in run.
 pose proof (direct_hasdef_unique _ _ _ run arguments_run) as same;subst result.
 destruct sound as [[source_arguments [typed_arguments erased_arguments]]].
 assert (accepted_step : arithmetic_worker_equation_check declarations (template_universes Σ)
   valid_sort valid_instance (mkInd key 0) (trans_local context)
   (arithmetic_raw_worker_step_lhs (mkInd key 0) r.(registration_worker))
   (arithmetic_registration_rhs (mkInd key 0) r) ↦ Some tt).
 { now rewrite erased_context. }
 destruct (arithmetic_worker_equation_check_sound_in_context wfΣ hInj hHeads hNorm hComparison
   translated valid_sort valid_instance sorts instances view found context _ _ local accepted_step)
   as [[equation same_context]].
 destruct equation as [actual_context left right context_wf context_erased typed_left typed_right
   left_erased right_erased converted].
 cbn in same_context;subst actual_context.
 pose (pinned := {| checked_worker_context := context;
   checked_worker_left := left;checked_worker_right := right;
   checked_worker_context_wf := local;checked_worker_context_erasure := erased_context;
   checked_worker_left_typed := typed_left;checked_worker_right_typed := typed_right;
   checked_worker_left_erasure := left_erased;checked_worker_right_erasure := right_erased;
   checked_worker_equation := converted |}).
 apply sq;refine {| registered_dependencies := dependencies;
   registered_comparison := comparison;registered_comparison_typed := comparison_typed;
   registered_comparison_erased := comparison_erased;registered_comparison_laws := comparison_laws;
   registered_frame_body := body_certificate;registered_yes_argument := yes;
   registered_yes_equation := yes_equation;registered_no_argument := no;
   registered_no_equation := no_equation;registered_arguments := source_arguments;
   registered_arguments_typed := typed_arguments;registered_arguments_erased := erased_arguments;
   registered_step_equation := pinned;registered_step_context := eq_refl |}.
Qed.
Theorem arithmetic_worker_registration_total r :
 exists result, arithmetic_worker_registration_check declarations (template_universes Σ)
  valid_sort valid_instance (mkInd key 0) (mkInd boolean 0) r ↦ result.
Proof.
 unfold arithmetic_worker_registration_check.
 destruct (arithmetic_worker_dependencies_total wfΣ hInj hHeads hNorm hComparison
   translated view found valid_sort valid_instance sorts instances r.(registration_bound) r.(registration_worker)
   r.(registration_order) r.(registration_predecessor) r.(registration_subtract) r.(registration_mapper))
   as [[ok|] dependencies_run];
  [destruct ok|exists None;now apply direct_bind_none].
 destruct (arithmetic_worker_dependencies_sound wfΣ hInj hHeads hNorm hComparison
   translated view found valid_sort valid_instance sorts instances _ _ _ _ _ _ dependencies_run)
   as [dependencies].
 destruct (arithmetic_boolean_validation_total wfΣ hInj hHeads hNorm hComparison
   translated view found bview bfound valid_sort valid_instance sorts instances
   natural_less_equal r.(registration_comparison)) as [[ok|] comparison_run];
  [destruct ok|exists None;eapply direct_bind_some;[exact dependencies_run|now apply direct_bind_none]].
 destruct (arithmetic_validate_frame_total wfΣ hInj hHeads hNorm hComparison
   translated valid_sort valid_instance sorts instances view found bview bfound
   r.(registration_negate) r.(registration_positive) r.(registration_negative) r.(registration_frame))
   as [[ok|] frame_run];
  [destruct ok|exists None;eapply direct_bind_some;[exact dependencies_run|];
   eapply direct_bind_some;[exact comparison_run|now apply direct_bind_none]].
 destruct (arithmetic_validate_frame_sound wfΣ hInj hHeads hNorm hComparison
   translated valid_sort valid_instance sorts instances view found bview bfound _ _ _ _ frame_run)
   as [[body_certificate branches]].
 set (descriptor := recursive_signature Σ key _ _ _ _ _ _ dependencies).
 set (bound := checked_worker_bound_function Σ key _ _ descriptor).
 set (context := arithmetic_worker_step_context key bound (tNat (mkInd key 0) (NatLit.of_N 0))).
 assert (zero_typed : typing Σ [] (tNat (mkInd key 0) (NatLit.of_N 0)) (literal_nat_type key))
   by exact (type_Nat Σ [] key _ md view localenv_nil found).
 assert (local : wf_local Σ context).
 { exact (arithmetic_worker_step_context_wf wfΣ view found
   (checked_worker_sprop_valid Σ key _ _ descriptor) bound _
   (checked_worker_bound_typing Σ key _ _ descriptor) zero_typed). }
 assert (erased_context : trans_local context = arithmetic_raw_worker_step_context (mkInd key 0)
   r.(registration_bound) (Ast.tNat (mkInd key 0) (NatLit.of_N 0))).
 { unfold context,bound;rewrite arithmetic_worker_step_context_erasure.
   now rewrite (checked_worker_bound_erasure Σ key _ _ descriptor). }
 destruct (arithmetic_frame_arguments_check_correct wfΣ hInj hHeads hNorm hComparison
   translated valid_sort valid_instance sorts instances _ _ _ _ body_certificate
   context (arithmetic_registration_arguments (mkInd key 0) r) local)
   as [[ok|] [arguments_run arguments_sound]];rewrite erased_context in arguments_run.
 - destruct ok.
   destruct (arithmetic_worker_equation_check_total wfΣ hInj hHeads hNorm hComparison
    translated valid_sort valid_instance sorts instances view found (trans_local context)
    (arithmetic_raw_worker_step_lhs (mkInd key 0) r.(registration_worker))
    (arithmetic_registration_rhs (mkInd key 0) r)) as [result step_run].
   rewrite erased_context in step_run.
   exists result;eapply direct_bind_some;[exact dependencies_run|].
   eapply direct_bind_some;[exact comparison_run|].
   eapply direct_bind_some;[exact frame_run|].
   eapply direct_bind_some;[exact arguments_run|exact step_run].
 - exists None;eapply direct_bind_some;[exact dependencies_run|].
   eapply direct_bind_some;[exact comparison_run|].
   eapply direct_bind_some;[exact frame_run|]. now apply direct_bind_none.
Qed.
(** A closed dependent telescope remains the same telescope when its actual
    arguments are instantiated. Only argument terms change; proof bodies do
    not need normalization. *)
Lemma arithmetic_worker_arguments_substitute source target telescope arguments points :
 wf_local Σ target -> wf_local Σ telescope -> is_assumption_context telescope ->
 subslet Σ target points source -> subslet Σ source arguments telescope ->
 subslet Σ target (map (subst0 points) arguments) telescope.
Proof.
 intros target_local telescope_local assumptions point_substitution argument_substitution.
 revert telescope_local assumptions.
 induction argument_substitution;intros telescope_local assumptions.
 - constructor.
 - cbn [map];constructor.
   + apply IHargument_substitution.
     * exact (All_local_env_tip telescope_local).1.
     * exact assumptions.
   + pose proof (weaken_ctx (wfΣ := wfΣ) target target_local t0) as weakened.
     pose proof (substitution (wfΣ := wfΣ) (Γ := target) (Γ' := source)
       (Δ := []) (s := points) point_substitution weakened) as instantiated.
     change (typing Σ target (subst points 0 t) (subst points 0 (subst0 s T))) in instantiated.
     rewrite distr_subst,Nat.add_0_r in instantiated.
     destruct (All_local_env_tip telescope_local).2 as [_ [level [sorted _]]].
     pose proof (subject_closed (wfΣ := wfΣ) sorted) as closed.
     change (closedn (length Δ) T = true) in closed.
     rewrite (subslet_length argument_substitution) in instantiated.
     rewrite (subst_closedn points _ _ closed) in instantiated.
     exact instantiated.
 - discriminate assumptions.
Qed.

Theorem arithmetic_worker_registration_instance r
 (certificate : arithmetic_worker_registration_certificate Σ key boolean r)
 Γ y hy fuel x hf :
 let descriptor := recursive_signature Σ key _ _ _ _ _ _
   (registered_dependencies _ _ _ _ certificate) in
 let bound := checked_worker_bound_function Σ key _ _ descriptor in
 wf_local Σ Γ -> typing Σ Γ y (literal_nat_type key) ->
 typing Σ Γ hy (arithmetic_predicate_call key bound
   (tNat (mkInd key 0) (NatLit.of_N 0)) y) ->
 typing Σ Γ fuel (literal_nat_type key) -> typing Σ Γ x (literal_nat_type key) ->
 typing Σ Γ hf (arithmetic_predicate_call key bound x (literal_nat_next key fuel)) ->
 arithmetic_worker_conversion Σ Γ key
  (Ast.subst (map trans [hf;x;fuel;hy;y]) 0
   (arithmetic_raw_worker_step_lhs (mkInd key 0) r.(registration_worker)))
  (Ast.subst (map trans [hf;x;fuel;hy;y]) 0 (arithmetic_registration_rhs (mkInd key 0) r)).
Proof.
 cbn zeta;intros local ty thy tf tx thf.
 set (dependencies := registered_dependencies _ _ _ _ certificate).
 set (descriptor := recursive_signature Σ key _ _ _ _ _ _ dependencies).
 set (bound := checked_worker_bound_function Σ key _ _ descriptor).
 pose proof (checked_worker_bound_typing Σ key _ _ descriptor) as bound_typed.
 assert (zero_typed : typing Σ [] (tNat (mkInd key 0) (NatLit.of_N 0)) (literal_nat_type key))
   by exact (type_Nat Σ [] key _ md view localenv_nil found).
 pose proof (arithmetic_worker_certificate_at_context _ _ _
   (registered_step_equation _ _ _ _ certificate) (registered_step_context _ _ _ _ certificate))
   as open_equation.
 eapply (arithmetic_worker_conversion_substitution wfΣ);[exact local| |exact open_equation].
 eapply arithmetic_worker_step_arguments;eassumption.
Qed.
Theorem arithmetic_worker_registered_frame_arguments r
 (certificate : arithmetic_worker_registration_certificate Σ key boolean r) Γ y hy fuel x hf :
 let descriptor := recursive_signature Σ key _ _ _ _ _ _
   (registered_dependencies _ _ _ _ certificate) in
 let bound := checked_worker_bound_function Σ key _ _ descriptor in
 let frame := registered_frame_body _ _ _ _ certificate in
 wf_local Σ Γ -> typing Σ Γ y (literal_nat_type key) ->
 typing Σ Γ hy (arithmetic_predicate_call key bound
   (tNat (mkInd key 0) (NatLit.of_N 0)) y) ->
 typing Σ Γ fuel (literal_nat_type key) -> typing Σ Γ x (literal_nat_type key) ->
 typing Σ Γ hf (arithmetic_predicate_call key bound x (literal_nat_next key fuel)) ->
 subslet Σ Γ (map (subst0 [hf;x;fuel;hy;y]) (List.rev (registered_arguments _ _ _ _ certificate)))
  (arithmetic_boolean_frame_context key boolean
   (checked_frame_negate _ _ _ _ frame) (checked_frame_positive _ _ _ _ frame)
   (checked_frame_negative _ _ _ _ frame)).
Proof.
 cbn zeta;intros local ty thy tf tx thf.
 set (dependencies := registered_dependencies _ _ _ _ certificate).
 set (descriptor := recursive_signature Σ key _ _ _ _ _ _ dependencies).
 set (bound := checked_worker_bound_function Σ key _ _ descriptor).
 pose proof (checked_worker_bound_typing Σ key _ _ descriptor) as bound_typed.
 assert (zero_typed : typing Σ [] (tNat (mkInd key 0) (NatLit.of_N 0)) (literal_nat_type key))
   by exact (type_Nat Σ [] key _ md view localenv_nil found).
 eapply arithmetic_worker_arguments_substitute.
 - exact local.
 - exact (typing_wf_local (checked_frame_body_typed _ _ _ _ (registered_frame_body _ _ _ _ certificate))).
 - reflexivity.
 - eapply arithmetic_worker_step_arguments;eassumption.
 - exact (registered_arguments_typed _ _ _ _ certificate).
Qed.

Theorem arithmetic_worker_registered_frame_body_instance r
 (certificate : arithmetic_worker_registration_certificate Σ key boolean r) Γ y hy fuel x hf :
 let descriptor := recursive_signature Σ key _ _ _ _ _ _
   (registered_dependencies _ _ _ _ certificate) in
 let bound := checked_worker_bound_function Σ key _ _ descriptor in
 let frame := registered_frame_body _ _ _ _ certificate in
 wf_local Σ Γ -> typing Σ Γ y (literal_nat_type key) ->
 typing Σ Γ hy (arithmetic_predicate_call key bound
   (tNat (mkInd key 0) (NatLit.of_N 0)) y) ->
 typing Σ Γ fuel (literal_nat_type key) -> typing Σ Γ x (literal_nat_type key) ->
 typing Σ Γ hf (arithmetic_predicate_call key bound x (literal_nat_next key fuel)) ->
 typing Σ Γ
  (subst0 (map (subst0 [hf;x;fuel;hy;y]) (List.rev (registered_arguments _ _ _ _ certificate)))
   (checked_frame_body _ _ _ _ frame)) (literal_nat_type key).
Proof.
 cbn zeta;intros local ty thy tf tx thf.
 pose proof (arithmetic_worker_registered_frame_arguments r certificate Γ y hy fuel x hf
   local ty thy tf tx thf) as arguments.
 pose proof (weaken_ctx (wfΣ := wfΣ) Γ local
   (checked_frame_body_typed _ _ _ _ (registered_frame_body _ _ _ _ certificate))) as body.
 pose proof (substitution (wfΣ := wfΣ) (Γ := Γ) (Δ := []) arguments body) as result.
 cbn [subst_context app_context subst0 subst literal_nat_type map] in result.
 exact result.
Qed.

End Correctness.
