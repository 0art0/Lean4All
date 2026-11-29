From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)
(** Frozen-reference checking of the data-valued Boolean decision frame.
    Its SProp arguments are checked as opaque terms, never evaluated. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICNatArithmetic PCUICNatChoice PCUICNatContinuations PCUICNatBoolean
 PCUICNatBooleanFrame PCUICNatBooleanFrameTransport PCUICSubstCongr PCUICSubslet PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.Template Require Import AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts
 TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectConversionModel TemplateNatArithmeticValidation
 TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateConversionSplitInferred TemplateConversionSplitTotality.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Definition arithmetic_raw_code_apply f x := Ast.mkApps f [x].
Definition arithmetic_raw_proof_map P Q :=
 Ast.tProd arithmetic_proof_binder P (TemplateSyntaxSharing.shared_lift0 1 Q).
Definition arithmetic_raw_frame_context nind bind negate positive negative : Ast.Env.context :=
 [Ast.Env.vass arithmetic_binder
   (Ast.tProd arithmetic_proof_binder (arithmetic_raw_code_apply negate (Ast.tRel 4)) (arithmetic_raw_nat nind));
  Ast.Env.vass arithmetic_binder (Ast.tProd arithmetic_proof_binder (Ast.tRel 3) (arithmetic_raw_nat nind));
  Ast.Env.vass arithmetic_proof_binder
   (arithmetic_raw_proof_map (arithmetic_raw_code_apply negative (Ast.tRel 1))
    (arithmetic_raw_code_apply negate (Ast.tRel 2)));
  Ast.Env.vass arithmetic_proof_binder
   (arithmetic_raw_proof_map (arithmetic_raw_code_apply positive (Ast.tRel 0)) (Ast.tRel 1));
  Ast.Env.vass arithmetic_binder (arithmetic_raw_nat bind);
  Ast.Env.vass arithmetic_binder (Ast.tSort sSProp)].
(** Use the complete term inference path, retaining exact input syntax.
    Adapted candidates are declined here; discovery never licenses a change
    to the data equation that registration is required to check. *)
Definition arithmetic_frame_infer declarations universes valid_sort valid_instance raw Γ :=
 if eqb_template_term (direct_cast_view declarations valid_instance raw) raw then
  template_direct_infer_casts declarations universes valid_sort valid_instance raw Γ
 else p_ret None.

(** The same frame inference with the recursion guard of the caller. The
    guard is consulted only at fixpoint and cofixpoint nodes; with the
    constant [false] guard this is [arithmetic_frame_infer]. *)
Definition arithmetic_guarded_frame_infer declarations universes valid_sort valid_instance
 (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool) raw Γ :=
 if eqb_template_term (direct_cast_view declarations valid_instance raw) raw then
  template_direct_infer_terms declarations universes valid_sort valid_instance guard raw Γ
 else p_ret None.

Definition arithmetic_code_function_check declarations universes
 (valid_sort : sort -> bool) valid_instance domain raw_function :=
 if valid_sort sSProp then
 direct_check declarations universes []
  (arithmetic_frame_infer declarations universes valid_sort valid_instance raw_function [])
  (Ast.tProd arithmetic_binder domain (Ast.tSort sSProp))
 else p_ret None.
Definition arithmetic_frame_body_check declarations universes valid_sort valid_instance
 nind bind negate positive negative raw_body :=
 let Γ := arithmetic_raw_frame_context nind bind negate positive negative in
 direct_check declarations universes Γ
  (arithmetic_frame_infer declarations universes valid_sort valid_instance raw_body Γ)
  (arithmetic_raw_nat nind).
Definition arithmetic_validate_frame_body declarations universes valid_sort valid_instance
 nind bind negate positive negative raw_body :=
 direct_bind (arithmetic_code_function_check declarations universes valid_sort valid_instance (Ast.tSort sSProp) negate)
 (fun _ => direct_bind (arithmetic_code_function_check declarations universes valid_sort valid_instance (arithmetic_raw_nat bind) positive)
 (fun _ => direct_bind (arithmetic_code_function_check declarations universes valid_sort valid_instance (arithmetic_raw_nat bind) negative)
 (fun _ => arithmetic_frame_body_check declarations universes valid_sort valid_instance nind bind negate positive negative raw_body))).

Definition arithmetic_raw_boolean (bind : inductive) (bit : bool) :=
 Ast.tConstruct bind (if bit then 1 else 0) [].
Definition arithmetic_raw_frame_boundary_context nind bind negate positive negative bit :=
 template_subst_context [arithmetic_raw_boolean bind bit] 0
  (firstn 4 (arithmetic_raw_frame_context nind bind negate positive negative)) ++
 [Ast.Env.vass arithmetic_binder (Ast.tSort sSProp)].
Definition arithmetic_raw_frame_boundary_body bind bit body :=
 TemplateSyntaxSharing.shared_subst [arithmetic_raw_boolean bind bit] 4 body.
Definition arithmetic_raw_handler_domain bind negate (bit : bool) :=
 if bit then Ast.tRel 4 else TemplateSyntaxSharing.shared_lift0 1
  (TemplateSyntaxSharing.shared_subst [arithmetic_raw_boolean bind bit] 3
   (arithmetic_raw_code_apply negate (Ast.tRel 4))).
Definition arithmetic_frame_boundary_check declarations universes valid_sort valid_instance
 nind bind negate positive negative raw_body (bit : bool) :=
 let Γ := arithmetic_raw_frame_boundary_context nind bind negate positive negative bit in
 let body := arithmetic_raw_frame_boundary_body bind bit raw_body in
 direct_bind (template_split_run declarations universes (split_local (request_whnf Γ body)))
 (fun exposed =>
  match AstUtils.decompose_app exposed with
  | (Ast.tRel h, [opaque]) =>
    if Nat.eqb h (if bit then 1 else 0) then
     direct_bind (direct_check declarations universes Γ
      (arithmetic_frame_infer declarations universes valid_sort valid_instance opaque Γ)
      (arithmetic_raw_handler_domain bind negate bit))
     (fun _ => direct_bind (isconv_template_split declarations universes Γ (arithmetic_raw_nat nind) Sort.type1
       body (Ast.mkApps (Ast.tRel h) [opaque]))
       (fun answer => p_ret (if answer then Some opaque else None)))
    else p_ret None
  | _ => p_ret None
  end).

Definition arithmetic_validate_frame declarations universes valid_sort valid_instance
 nind bind negate positive negative raw_body :=
 direct_bind (arithmetic_validate_frame_body declarations universes valid_sort valid_instance
  nind bind negate positive negative raw_body)
 (fun _ => direct_bind (arithmetic_frame_boundary_check declarations universes valid_sort valid_instance
  nind bind negate positive negative raw_body true)
 (fun _ => direct_bind (arithmetic_frame_boundary_check declarations universes valid_sort valid_instance
  nind bind negate positive negative raw_body false)
 (fun _ => p_ret (Some tt)))).

Lemma arithmetic_boolean_erasure boolean bit :
 trans (arithmetic_boolean boolean bit) = arithmetic_raw_boolean (mkInd boolean 0) bit.
Proof. destruct bit;reflexivity. Qed.
Lemma arithmetic_frame_handler_domain_erasure boolean negate bit :
 trans (arithmetic_frame_handler_domain boolean negate bit) =
 arithmetic_raw_handler_domain (mkInd boolean 0) (trans negate) bit.
Proof.
 destruct bit;[reflexivity|]. unfold arithmetic_frame_handler_domain, arithmetic_raw_handler_domain.
 rewrite TemplateConversionTranslation.trans_lift, TemplateConversionTranslation.trans_subst. rewrite ?arithmetic_boolean_erasure.
 reflexivity.
Qed.
Lemma arithmetic_frame_boundary_body_erasure boolean bit body :
 trans (arithmetic_boolean_boundary_body boolean bit body) =
 arithmetic_raw_frame_boundary_body (mkInd boolean 0) bit (trans body).
Proof. unfold arithmetic_boolean_boundary_body, arithmetic_raw_frame_boundary_body.
 rewrite TemplateConversionTranslation.trans_subst. rewrite ?arithmetic_boolean_erasure. reflexivity. Qed.

Lemma arithmetic_boolean_frame_context_erasure key boolean negate positive negative :
 trans_local (arithmetic_boolean_frame_context key boolean negate positive negative) =
 arithmetic_raw_frame_context (mkInd key 0) (mkInd boolean 0) (trans negate) (trans positive) (trans negative).
Proof.
 unfold arithmetic_boolean_frame_context, boolean_frame_yes, boolean_frame_no_map,
 boolean_frame_yes_map, boolean_frame_b, boolean_frame_p,
 arithmetic_raw_frame_context, arithmetic_raw_proof_map, arithmetic_raw_code_apply.
 unfold PCUICToTemplate.trans_local, PCUICToTemplate.trans_decl.
 cbn [map PCUICEnvironment.vass BasicAst.decl_name BasicAst.decl_body BasicAst.decl_type
  arithmetic_proof_map_type arithmetic_continuation_type arithmetic_code_apply literal_nat_type trans].
 rewrite !TemplateConversionTranslation.trans_lift. reflexivity.
Qed.

Lemma arithmetic_frame_boundary_context_erasure key boolean negate positive negative bit :
 trans_local (arithmetic_boolean_boundary_context key boolean negate positive negative bit) =
 arithmetic_raw_frame_boundary_context (mkInd key 0) (mkInd boolean 0)
  (trans negate) (trans positive) (trans negative) bit.
Proof.
 unfold arithmetic_boolean_boundary_context, arithmetic_raw_frame_boundary_context.
 unfold PCUICToTemplate.trans_local at 1. rewrite map_app.
 change (trans_local (subst_context [arithmetic_boolean boolean bit] 0
  (arithmetic_boolean_frame_tail key boolean negate positive negative)) ++ trans_local boolean_frame_p = arithmetic_raw_frame_boundary_context (mkInd key 0) (mkInd boolean 0)
  (trans negate) (trans positive) (trans negative) bit).
 rewrite TemplateConversionContexts.trans_subst_context. rewrite ?arithmetic_boolean_erasure.
 unfold arithmetic_boolean_frame_tail, PCUICToTemplate.trans_local.
 rewrite <- firstn_map.
 change (template_subst_context [arithmetic_raw_boolean (mkInd boolean 0) bit] 0
  (firstn 4 (trans_local (arithmetic_boolean_frame_context key boolean negate positive negative))) ++
  [Ast.Env.vass arithmetic_binder (Ast.tSort sSProp)] = arithmetic_raw_frame_boundary_context (mkInd key 0) (mkInd boolean 0)
  (trans negate) (trans positive) (trans negative) bit).
 rewrite arithmetic_boolean_frame_context_erasure. reflexivity.
Qed.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 {retro : RetroknowledgeWellformed Σ}
 (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Lemma arithmetic_frame_infer_correct Γ raw :
 wf_local Σ Γ ->
 direct_inference_correct (Σ := Σ) Γ raw
  (arithmetic_frame_infer declarations (template_universes Σ) valid_sort valid_instance raw (trans_local Γ)).
Proof.
 intros local. unfold arithmetic_frame_infer.
 destruct (eqb_template_term_spec (direct_cast_view declarations valid_instance raw) raw) as [same|different].
 - pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
   pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
   pose proof (template_direct_infer_casts_view_correct wfΣ hInj hNorm hComparison
    environment comparison valid_sort valid_instance sorts instances raw Γ local) as inferred.
   rewrite same in inferred. exact inferred.
 - exists None. split;[apply hasdef_ret|exact I].
Qed.

Lemma arithmetic_guarded_frame_infer_correct guard
 (guard_valid : direct_recursive_guard_spec (Σ := Σ) guard) Γ raw :
 wf_local Σ Γ ->
 direct_inference_correct (Σ := Σ) Γ raw
  (arithmetic_guarded_frame_infer declarations (template_universes Σ) valid_sort valid_instance guard raw (trans_local Γ)).
Proof.
 intros local. unfold arithmetic_guarded_frame_infer.
 destruct (eqb_template_term_spec (direct_cast_view declarations valid_instance raw) raw) as [same|different].
 - pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
   pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
   pose proof (template_direct_infer_terms_view_correct wfΣ hInj hNorm hComparison
    environment comparison valid_sort valid_instance sorts instances guard guard_valid raw Γ local) as inferred.
   rewrite same in inferred. exact inferred.
 - exists None. split;[apply hasdef_ret|exact I].
Qed.

Lemma arithmetic_code_function_check_correct domain raw_function :
 Σ ⨾ [] ⊢ domain : tSort Sort.type1 ->
 exists result,
 arithmetic_code_function_check declarations (template_universes Σ) valid_sort valid_instance
  (trans domain) raw_function ↦ result /\
 match result with None => True | Some _ =>
  ∥ ∑ f, (Σ ⨾ [] ⊢ f : arithmetic_code_function_type domain) * (trans f = raw_function) ∥ end.
Proof.
 intros domain_sorted. unfold arithmetic_code_function_check.
 destruct (valid_sort sSProp) eqn:valid;[|exists None;split;[apply hasdef_ret|exact I]].
 assert (sprop_valid : wf_sort Σ sSProp) by (apply (proj1 (sorts _));exact valid).
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 assert (inferred : direct_inference_correct (Σ := Σ) [] raw_function
  (arithmetic_frame_infer declarations (template_universes Σ) valid_sort valid_instance raw_function [])).
 { eapply arithmetic_frame_infer_correct; eauto. constructor. }
 change (Ast.tProd arithmetic_binder (trans domain) (Ast.tSort sSProp)) with (trans (arithmetic_code_function_type domain)).
 eapply direct_check_correct with (Γ := []) (A := arithmetic_code_function_type domain) (s := Sort.type1); eauto.
 apply arithmetic_code_function_sorted;assumption.
Qed.

Context {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 {boolean bmd} (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)).
Lemma arithmetic_frame_body_check_correct negate positive negative raw_body :
 wf_sort Σ sSProp ->
 Σ ⨾ [] ⊢ negate : arithmetic_code_function_type (tSort sSProp) ->
 Σ ⨾ [] ⊢ positive : arithmetic_code_function_type (literal_nat_type boolean) ->
 Σ ⨾ [] ⊢ negative : arithmetic_code_function_type (literal_nat_type boolean) ->
 exists result,
 arithmetic_frame_body_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) (trans negate) (trans positive) (trans negative) raw_body ↦ result /\
 match result with None => True | Some _ =>
  ∥ ∑ body, (Σ ⨾ arithmetic_boolean_frame_context key boolean negate positive negative ⊢ body : literal_nat_type key) *
   (trans body = raw_body) ∥ end.
Proof.
 intros sprop_valid nt pt qt.
 pose proof (arithmetic_boolean_frame_context_wf wfΣ sprop_valid view found bview bfound negate positive negative nt pt qt) as local.
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 assert (inferred : direct_inference_correct (Σ := Σ) (arithmetic_boolean_frame_context key boolean negate positive negative) raw_body
  (arithmetic_frame_infer declarations (template_universes Σ) valid_sort valid_instance raw_body
   (trans_local (arithmetic_boolean_frame_context key boolean negate positive negative)))).
 { eapply arithmetic_frame_infer_correct; eauto. }
 unfold arithmetic_frame_body_check. rewrite <- arithmetic_boolean_frame_context_erasure.
 change (arithmetic_raw_nat (mkInd key 0)) with (trans (literal_nat_type key)).
 eapply direct_check_correct with (Γ := arithmetic_boolean_frame_context key boolean negate positive negative)
  (A := literal_nat_type key) (s := Sort.type1);eauto.
 exact (literal_rule_type_typing _ _ _ view local found).
Qed.

Record arithmetic_frame_body_certificate raw_negate raw_positive raw_negative raw_body : Type := {
 checked_frame_negate : term;
 checked_frame_positive : term;
 checked_frame_negative : term;
 checked_frame_body : term;
 checked_frame_sprop : wf_sort Σ sSProp;
 checked_frame_negate_typed : typing Σ [] checked_frame_negate (arithmetic_code_function_type (tSort sSProp));
 checked_frame_positive_typed : typing Σ [] checked_frame_positive (arithmetic_code_function_type (literal_nat_type boolean));
 checked_frame_negative_typed : typing Σ [] checked_frame_negative (arithmetic_code_function_type (literal_nat_type boolean));
 checked_frame_body_typed : typing Σ
  (arithmetic_boolean_frame_context key boolean checked_frame_negate checked_frame_positive checked_frame_negative)
  checked_frame_body (literal_nat_type key);
 checked_frame_erasures : trans checked_frame_negate = raw_negate /\
  trans checked_frame_positive = raw_positive /\ trans checked_frame_negative = raw_negative /\
  trans checked_frame_body = raw_body
}.

Local Arguments checked_frame_negate {raw_negate raw_positive raw_negative raw_body} _.
Local Arguments checked_frame_positive {raw_negate raw_positive raw_negative raw_body} _.
Local Arguments checked_frame_negative {raw_negate raw_positive raw_negative raw_body} _.
Local Arguments checked_frame_body {raw_negate raw_positive raw_negative raw_body} _.

Lemma arithmetic_code_function_accepted domain raw_function answer :
 Σ ⨾ [] ⊢ domain : tSort Sort.type1 ->
 arithmetic_code_function_check declarations (template_universes Σ) valid_sort valid_instance
  (trans domain) raw_function ↦ Some answer ->
 ∥ ∑ f, (Σ ⨾ [] ⊢ f : arithmetic_code_function_type domain) * (trans f = raw_function) ∥.
Proof.
 intros sorted observed.
 destruct (arithmetic_code_function_check_correct domain raw_function sorted) as [result [run correct]].
 assert (same : result = Some answer) by exact (direct_hasdef_unique _ _ _ run observed).
 now rewrite same in correct.
Qed.

Theorem arithmetic_validate_frame_body_sound raw_negate raw_positive raw_negative raw_body answer :
 arithmetic_validate_frame_body declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) raw_negate raw_positive raw_negative raw_body ↦ Some answer ->
 ∥ arithmetic_frame_body_certificate raw_negate raw_positive raw_negative raw_body ∥.
Proof.
 intros executed. unfold arithmetic_validate_frame_body, direct_bind in executed.
 destruct (arithmetic_validation_bind_inv _ _ _ executed) as [nt_result [nt_exec next]].
 destruct nt_result as [nt_result|];[|apply arithmetic_validation_return_inv in next;discriminate].
 assert (valid : valid_sort sSProp = true).
 { unfold arithmetic_code_function_check in nt_exec.
   destruct (valid_sort sSProp) eqn:test;[reflexivity|].
   apply arithmetic_validation_return_inv in nt_exec;discriminate. }
 assert (sprop_valid : wf_sort Σ sSProp) by (apply (proj1 (sorts _));exact valid).
 assert (code_sorted : typing Σ [] (tSort sSProp) (tSort Sort.type1))
  by (apply type_Sort;[constructor|exact sprop_valid]).
 pose proof (arithmetic_code_function_accepted (tSort sSProp) _ _ code_sorted nt_exec) as nt_source.
 destruct nt_source as [[nt [nt_typed nt_erased]]].
 destruct (arithmetic_validation_bind_inv _ _ _ next) as [pt_result [pt_exec next2]].
 destruct pt_result as [pt_result|];[|apply arithmetic_validation_return_inv in next2;discriminate].
 assert (boolean_sorted : typing Σ [] (literal_nat_type boolean) (tSort Sort.type1))
  by exact (arithmetic_boolean_type_typing bview bfound [] localenv_nil).
 pose proof (arithmetic_code_function_accepted (literal_nat_type boolean) _ _ boolean_sorted pt_exec) as pt_source.
 destruct pt_source as [[pt [pt_typed pt_erased]]].
 destruct (arithmetic_validation_bind_inv _ _ _ next2) as [qt_result [qt_exec body_exec]].
 destruct qt_result as [qt_result|];[|apply arithmetic_validation_return_inv in body_exec;discriminate].
 pose proof (arithmetic_code_function_accepted (literal_nat_type boolean) _ _ boolean_sorted qt_exec) as qt_source.
 destruct qt_source as [[qt [qt_typed qt_erased]]].
 rewrite <- nt_erased, <- pt_erased, <- qt_erased in body_exec.
 destruct (arithmetic_frame_body_check_correct nt pt qt raw_body sprop_valid nt_typed pt_typed qt_typed)
  as [result [run correct]].
 assert (same : result = Some answer) by exact (direct_hasdef_unique _ _ _ run body_exec).
 rewrite same in correct. destruct correct as [[body [body_typed body_erased]]].
 apply sq. refine {| checked_frame_negate := nt; checked_frame_positive := pt;
  checked_frame_negative := qt; checked_frame_body := body;
  checked_frame_sprop := sprop_valid; checked_frame_negate_typed := nt_typed;
  checked_frame_positive_typed := pt_typed; checked_frame_negative_typed := qt_typed;
  checked_frame_body_typed := body_typed |}.
 repeat split;assumption.
Qed.
Lemma arithmetic_opaque_proof_check_correct Γ P raw :
 Σ ⨾ Γ ⊢ P : tSort sSProp ->
 exists result,
  direct_check declarations (template_universes Σ) (trans_local Γ)
   (arithmetic_frame_infer declarations (template_universes Σ) valid_sort valid_instance raw (trans_local Γ))
   (trans P) ↦ result /\
  match result with None => True | Some _ => ∥ ∑ proof, (Σ ⨾ Γ ⊢ proof : P) * (trans proof = raw) ∥ end.
Proof.
 intros sorted.
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 assert (inferred : direct_inference_correct (Σ := Σ) Γ raw
  (arithmetic_frame_infer declarations (template_universes Σ) valid_sort valid_instance raw (trans_local Γ))).
 { eapply arithmetic_frame_infer_correct; eauto using typing_wf_local. }
 eapply direct_check_correct with (Γ := Γ) (A := P) (s := sSProp);eauto.
Qed.

Lemma arithmetic_opaque_proof_accepted Γ P raw answer :
 Σ ⨾ Γ ⊢ P : tSort sSProp ->
 direct_check declarations (template_universes Σ) (trans_local Γ)
  (arithmetic_frame_infer declarations (template_universes Σ) valid_sort valid_instance raw (trans_local Γ))
  (trans P) ↦ Some answer ->
 ∥ ∑ proof, (Σ ⨾ Γ ⊢ proof : P) * (trans proof = raw) ∥.
Proof.
 intros sorted observed.
 destruct (arithmetic_opaque_proof_check_correct Γ P raw sorted) as [result [run correct]].
 assert (same : result = Some answer) by exact (direct_hasdef_unique _ _ _ run observed).
 rewrite same in correct. exact correct.
Qed.

Definition arithmetic_frame_boundary_certificate raw_negate raw_positive raw_negative raw_body
 (certificate : arithmetic_frame_body_certificate raw_negate raw_positive raw_negative raw_body)
 (bit : bool) raw_proof : Type :=
 let nt := checked_frame_negate certificate in
 let pt := checked_frame_positive certificate in
 let qt := checked_frame_negative certificate in
 let body := checked_frame_body certificate in
 ∑ proof,
   (Σ ⨾ arithmetic_boolean_boundary_context key boolean nt pt qt bit ⊢
    proof : arithmetic_frame_handler_domain boolean nt bit) *
   (trans proof = raw_proof) *
   (Σ ⨾ arithmetic_boolean_boundary_context key boolean nt pt qt bit ⊢
    arithmetic_boolean_boundary_body boolean bit body ≡
    arithmetic_proof_apply key (arithmetic_frame_handler_domain boolean nt bit)
      (arithmetic_frame_handler key boolean nt bit) proof : literal_nat_type key).

Lemma arithmetic_frame_boundary_check_sound raw_negate raw_positive raw_negative raw_body
 (certificate : arithmetic_frame_body_certificate raw_negate raw_positive raw_negative raw_body) bit raw_proof :
 arithmetic_frame_boundary_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) raw_negate raw_positive raw_negative raw_body bit ↦ Some raw_proof ->
 ∥ arithmetic_frame_boundary_certificate raw_negate raw_positive raw_negative raw_body certificate bit raw_proof ∥.
Proof.
 intros observed. destruct certificate as [nt pt qt body sprop_valid nt_typed pt_typed qt_typed body_typed
  [nt_erased [pt_erased [qt_erased body_erased]]]].
 cbn [arithmetic_frame_boundary_certificate].
 subst raw_negate raw_positive raw_negative raw_body.
 unfold arithmetic_frame_boundary_check, direct_bind in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [head [head_run remainder]].
 destruct head as [head|];[|apply arithmetic_validation_return_inv in remainder;discriminate].
 destruct (AstUtils.decompose_app head) as [head_form args] eqn:shape.
 destruct head_form; try solve [cbn in remainder; apply arithmetic_validation_return_inv in remainder;discriminate].
 destruct args as [|opaque [|extra rest]];try solve [cbn in remainder;apply arithmetic_validation_return_inv in remainder;discriminate].
 cbn in remainder. destruct (Nat.eqb n (if bit then 1 else 0)) eqn:handler;
 [|apply arithmetic_validation_return_inv in remainder;discriminate].
 apply Nat.eqb_eq in handler. subst n.
 destruct (arithmetic_validation_bind_inv _ _ _ remainder) as [checked [proof_run check_equation]].
 destruct checked as [checked|];[|apply arithmetic_validation_return_inv in check_equation;discriminate].
 destruct (arithmetic_validation_bind_inv _ _ _ check_equation) as [answer [equation_run finish]].
 destruct answer as [[|]|];try solve [apply arithmetic_validation_return_inv in finish;discriminate].
 apply arithmetic_validation_return_inv in finish. injection finish as same. subst opaque.
 pose proof (arithmetic_boolean_boundary_typing wfΣ sprop_valid bview bfound
  key nt pt qt body bit body_typed) as boundary_typed.
 pose proof (typing_wf_local boundary_typed) as local.
 pose proof (arithmetic_frame_handler_domain_sort wfΣ sprop_valid key boolean nt pt qt bit nt_typed local) as domain_sorted.
 change (direct_check declarations (template_universes Σ)
  (arithmetic_raw_frame_boundary_context (mkInd key 0) (mkInd boolean 0) (trans nt) (trans pt) (trans qt) bit)
  (arithmetic_frame_infer declarations (template_universes Σ) valid_sort valid_instance raw_proof
   (arithmetic_raw_frame_boundary_context (mkInd key 0) (mkInd boolean 0) (trans nt) (trans pt) (trans qt) bit))
  (arithmetic_raw_handler_domain (mkInd boolean 0) (trans nt) bit) ↦ Some checked) in proof_run.
 rewrite <- arithmetic_frame_boundary_context_erasure, <- arithmetic_frame_handler_domain_erasure in proof_run.
 pose proof (arithmetic_opaque_proof_accepted _ _ _ _ domain_sorted proof_run) as proof_source.
 destruct proof_source as [[proof [proof_typed proof_erased]]].
 pose proof (arithmetic_boolean_frame_handler key boolean nt pt qt bit local) as handler_typed.
 pose proof (arithmetic_proof_application_typing view found _ _ _ _ domain_sorted handler_typed proof_typed) as application_typed.
 pose proof (literal_rule_type_typing _ key md view local found) as result_sorted.
 destruct (isconv_template_split_total wfΣ hInj hHeads hNorm hComparison translated
  (sq boundary_typed) (sq application_typed) (sq result_sorted)) as [result [run agrees]].
 rewrite arithmetic_frame_boundary_context_erasure, arithmetic_frame_boundary_body_erasure in run.
 change (trans (arithmetic_proof_apply key (arithmetic_frame_handler_domain boolean nt bit)
  (arithmetic_frame_handler key boolean nt bit) proof))
  with (Ast.mkApps (Ast.tRel (if bit then 1 else 0)) [trans proof]) in run.
 rewrite proof_erased in run.
 assert (same : Some result = Some true) by exact (direct_hasdef_unique _ _ _ run equation_run).
 injection same as result_true. subst result.
 destruct (proj1 agrees eq_refl) as [conversion].
 apply sq. exists proof. exact ((proof_typed,proof_erased),conversion).
Qed.
Definition arithmetic_frame_finite_certificate raw_negate raw_positive raw_negative raw_body : Type :=
 ∑ certificate : arithmetic_frame_body_certificate raw_negate raw_positive raw_negative raw_body,
 (∑ yes, arithmetic_frame_boundary_certificate raw_negate raw_positive raw_negative raw_body certificate true yes) *
 (∑ no, arithmetic_frame_boundary_certificate raw_negate raw_positive raw_negative raw_body certificate false no).

Theorem arithmetic_validate_frame_sound raw_negate raw_positive raw_negative raw_body :
 arithmetic_validate_frame declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) raw_negate raw_positive raw_negative raw_body ↦ Some tt ->
 ∥ arithmetic_frame_finite_certificate raw_negate raw_positive raw_negative raw_body ∥.
Proof.
 intros observed. unfold arithmetic_validate_frame, direct_bind in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [body_result [body_run next]].
 destruct body_result as [body_result|];[|apply arithmetic_validation_return_inv in next;discriminate].
 destruct (arithmetic_validate_frame_body_sound _ _ _ _ _ body_run) as [certificate].
 destruct (arithmetic_validation_bind_inv _ _ _ next) as [yes_result [yes_run next2]].
 destruct yes_result as [yes|];[|apply arithmetic_validation_return_inv in next2;discriminate].
 destruct (arithmetic_frame_boundary_check_sound _ _ _ _ certificate true yes yes_run) as [yes_correct].
 destruct (arithmetic_validation_bind_inv _ _ _ next2) as [no_result [no_run finish]].
 destruct no_result as [no|];[|apply arithmetic_validation_return_inv in finish;discriminate].
 destruct (arithmetic_frame_boundary_check_sound _ _ _ _ certificate false no no_run) as [no_correct].
 apply sq. exists certificate. split;[now exists yes|now exists no].
Qed.
(** The runtime checks yield this equation for the actual source frame.
    Converting its Boolean data argument does not inspect any proof mapper. *)
Lemma arithmetic_checked_frame_case raw_negate raw_positive raw_negative raw_body
 (certificate : arithmetic_frame_body_certificate raw_negate raw_positive raw_negative raw_body)
 bit raw_proof Γ ss no yes map_no map_yes P :
 arithmetic_frame_boundary_certificate raw_negate raw_positive raw_negative raw_body certificate bit raw_proof ->
 wf_local Σ Γ ->
 conv_subslet (Σ := Σ) Γ ss [no;yes;map_no;map_yes;arithmetic_boolean boolean bit;P]
  (arithmetic_boolean_frame_context key boolean (checked_frame_negate certificate)
    (checked_frame_positive certificate) (checked_frame_negative certificate)) ->
 subslet Σ Γ [no;yes;map_no;map_yes;P]
  (arithmetic_boolean_boundary_context key boolean (checked_frame_negate certificate)
    (checked_frame_positive certificate) (checked_frame_negative certificate) bit) ->
 ∥ ∑ proof, (trans proof = raw_proof) *
  (Σ ⨾ Γ ⊢ subst0 ss (checked_frame_body certificate) ≡
   subst0 [no;yes;map_no;map_yes;P]
    (arithmetic_proof_apply key (arithmetic_frame_handler_domain boolean (checked_frame_negate certificate) bit)
     (arithmetic_frame_handler key boolean (checked_frame_negate certificate) bit) proof) :
   literal_nat_type key) ∥.
Proof.
 intros checked local related arguments.
 destruct checked as [proof [[proof_typed proof_erased] equation]].
 apply sq. exists proof. split;[exact proof_erased|].
 eapply arithmetic_frame_equation_instance;[exact wfΣ|exact local| |exact related|exact arguments|exact equation].
 exact (checked_frame_body_typed _ _ _ _ certificate).
Qed.

Lemma arithmetic_frame_boundary_check_total raw_negate raw_positive raw_negative raw_body
 (certificate : arithmetic_frame_body_certificate raw_negate raw_positive raw_negative raw_body) bit :
 exists result, arithmetic_frame_boundary_check declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) raw_negate raw_positive raw_negative raw_body bit ↦ result.
Proof.
 destruct certificate as [nt pt qt body sprop_valid nt_typed pt_typed qt_typed body_typed
  [nt_erased [pt_erased [qt_erased body_erased]]]].
 subst raw_negate raw_positive raw_negative raw_body.
 pose proof (arithmetic_boolean_boundary_typing wfΣ sprop_valid bview bfound
  key nt pt qt body bit body_typed) as boundary_typed.
 pose proof (typing_wf_local boundary_typed) as local.
 pose proof (arithmetic_frame_handler_domain_sort wfΣ sprop_valid key boolean nt pt qt bit nt_typed local) as domain_sorted.
 pose proof (literal_rule_type_typing _ key md view local found) as result_sorted.
 destruct (template_split_value_head_total wfΣ hInj hHeads hNorm hComparison translated
  _ _ _ _ boundary_typed result_sorted eq_refl) as [head [[conversion normal] head_graph]].
 pose proof (template_split_graph_value _ _ _ _ head_graph) as head_run.
 rewrite arithmetic_frame_boundary_context_erasure, arithmetic_frame_boundary_body_erasure in head_run.
 unfold arithmetic_frame_boundary_check.
 destruct (AstUtils.decompose_app (trans head)) as [head_form args] eqn:shape.
 destruct head_form;try solve [exists None;eapply direct_bind_some;[exact head_run|];rewrite shape;apply hasdef_ret].
 destruct args as [|opaque [|extra rest]];
 try solve [exists None;eapply direct_bind_some;[exact head_run|];rewrite shape;apply hasdef_ret].
 destruct (Nat.eqb n (if bit then 1 else 0)) eqn:handler;
 [|exists None;eapply direct_bind_some;[exact head_run|];rewrite shape,handler;apply hasdef_ret].
 apply Nat.eqb_eq in handler. subst n.
 destruct (arithmetic_opaque_proof_check_correct _ _ opaque domain_sorted) as [result [proof_run proof_correct]].
 destruct result as [checked|].
 - destruct proof_correct as [[proof [proof_typed proof_erased]]].
   pose proof (arithmetic_boolean_frame_handler key boolean nt pt qt bit local) as handler_typed.
   pose proof (arithmetic_proof_application_typing view found _ _ _ _ domain_sorted handler_typed proof_typed) as application_typed.
   destruct (isconv_template_split_total wfΣ hInj hHeads hNorm hComparison translated
    (sq boundary_typed) (sq application_typed) (sq result_sorted)) as [answer [equation_run agrees]].
   rewrite arithmetic_frame_boundary_context_erasure, arithmetic_frame_handler_domain_erasure in proof_run.
   rewrite arithmetic_frame_boundary_context_erasure, arithmetic_frame_boundary_body_erasure in equation_run.
   change (trans (arithmetic_proof_apply key (arithmetic_frame_handler_domain boolean nt bit)
     (arithmetic_frame_handler key boolean nt bit) proof))
    with (Ast.mkApps (Ast.tRel (if bit then 1 else 0)) [trans proof]) in equation_run.
   rewrite proof_erased in equation_run.
   exists (if answer then Some opaque else None).
   eapply direct_bind_some;[exact head_run|]. rewrite shape,Nat.eqb_refl.
   eapply direct_bind_some;[exact proof_run|].
   eapply direct_bind_some;[exact equation_run|]. apply hasdef_ret.
 - rewrite arithmetic_frame_boundary_context_erasure, arithmetic_frame_handler_domain_erasure in proof_run.
   exists None. eapply direct_bind_some;[exact head_run|]. rewrite shape,Nat.eqb_refl.
   eapply direct_bind_none;exact proof_run.
Qed.

Lemma arithmetic_validate_frame_body_total raw_negate raw_positive raw_negative raw_body :
 exists result, arithmetic_validate_frame_body declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) raw_negate raw_positive raw_negative raw_body ↦ result.
Proof.
 destruct (valid_sort sSProp) eqn:valid.
 2:{ exists None. unfold arithmetic_validate_frame_body. eapply direct_bind_none.
     unfold arithmetic_code_function_check. rewrite valid. apply hasdef_ret. }
 assert (sprop_valid : wf_sort Σ sSProp) by (apply (proj1 (sorts _));exact valid).
 assert (code_sorted : typing Σ [] (tSort sSProp) (tSort Sort.type1))
  by (apply type_Sort;[constructor|exact sprop_valid]).
 assert (boolean_sorted : typing Σ [] (literal_nat_type boolean) (tSort Sort.type1))
  by exact (arithmetic_boolean_type_typing bview bfound [] localenv_nil).
 destruct (arithmetic_code_function_check_correct _ raw_negate code_sorted) as [nr [nt_run nt_correct]].
 destruct nr as [nr|].
 2:{ exists None. unfold arithmetic_validate_frame_body. eapply direct_bind_none;exact nt_run. }
 destruct nt_correct as [[nt [nt_typed nt_erased]]].
 destruct (arithmetic_code_function_check_correct _ raw_positive boolean_sorted) as [pr [pt_run pt_correct]].
 destruct pr as [pr|].
 2:{ exists None. unfold arithmetic_validate_frame_body.
     eapply direct_bind_some;[exact nt_run|]. eapply direct_bind_none;exact pt_run. }
 destruct pt_correct as [[pt [pt_typed pt_erased]]].
 destruct (arithmetic_code_function_check_correct _ raw_negative boolean_sorted) as [qr [qt_run qt_correct]].
 destruct qr as [qr|].
 2:{ exists None. unfold arithmetic_validate_frame_body.
     eapply direct_bind_some;[exact nt_run|]. eapply direct_bind_some;[exact pt_run|].
     eapply direct_bind_none;exact qt_run. }
 destruct qt_correct as [[qt [qt_typed qt_erased]]].
 destruct (arithmetic_frame_body_check_correct nt pt qt raw_body sprop_valid nt_typed pt_typed qt_typed)
  as [result [body_run body_correct]].
 exists result. unfold arithmetic_validate_frame_body.
 eapply direct_bind_some;[exact nt_run|]. eapply direct_bind_some;[exact pt_run|].
 eapply direct_bind_some;[exact qt_run|]. rewrite <- nt_erased, <- pt_erased, <- qt_erased.
 exact body_run.
Qed.

Theorem arithmetic_validate_frame_total raw_negate raw_positive raw_negative raw_body :
 exists result, arithmetic_validate_frame declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) raw_negate raw_positive raw_negative raw_body ↦ result.
Proof.
 destruct (arithmetic_validate_frame_body_total raw_negate raw_positive raw_negative raw_body) as [result run].
 destruct result as [answer|].
 2:{ exists None. unfold arithmetic_validate_frame. eapply direct_bind_none;exact run. }
 destruct (arithmetic_validate_frame_body_sound _ _ _ _ _ run) as [certificate].
 destruct (arithmetic_frame_boundary_check_total _ _ _ _ certificate true) as [yes_result yes_run].
 destruct yes_result as [yes|].
 2:{ exists None. unfold arithmetic_validate_frame. eapply direct_bind_some;[exact run|].
     eapply direct_bind_none;exact yes_run. }
 destruct (arithmetic_frame_boundary_check_total _ _ _ _ certificate false) as [no_result no_run].
 exists (match no_result with Some _ => Some tt | None => None end).
 unfold arithmetic_validate_frame. eapply direct_bind_some;[exact run|].
 eapply direct_bind_some;[exact yes_run|].
 destruct no_result as [no|];[eapply direct_bind_some;[exact no_run|]|eapply direct_bind_none;exact no_run].
 apply hasdef_ret.
Qed.

(** Use only the original typed arguments and a certified data conversion.
    Typing of the same opaque proof maps at the chosen boundary is derived. *)
Lemma arithmetic_checked_frame_data_conversion raw_negate raw_positive raw_negative raw_body
 (certificate : arithmetic_frame_body_certificate raw_negate raw_positive raw_negative raw_body)
 bit raw_proof Γ P b map_yes map_no yes no :
 arithmetic_frame_boundary_certificate raw_negate raw_positive raw_negative raw_body certificate bit raw_proof ->
 wf_local Σ Γ ->
 subslet Σ Γ [no;yes;map_no;map_yes;b;P]
  (arithmetic_boolean_frame_context key boolean (checked_frame_negate certificate)
    (checked_frame_positive certificate) (checked_frame_negative certificate)) ->
 Σ ⨾ Γ ⊢ b ≡ arithmetic_boolean boolean bit : literal_nat_type boolean ->
 ∥ ∑ proof, (trans proof = raw_proof) *
  (Σ ⨾ Γ ⊢ subst0 [no;yes;map_no;map_yes;b;P] (checked_frame_body certificate) ≡
   subst0 [no;yes;map_no;map_yes;P]
    (arithmetic_proof_apply key (arithmetic_frame_handler_domain boolean (checked_frame_negate certificate) bit)
     (arithmetic_frame_handler key boolean (checked_frame_negate certificate) bit) proof) :
   literal_nat_type key) ∥.
Proof.
 intros checked local arguments comparison.
 destruct checked as [proof [[proof_typed proof_erased] equation]].
 apply sq. exists proof. split;[exact proof_erased|].
 eapply arithmetic_frame_converted_boundary;
 [exact wfΣ|exact local|exact (checked_frame_body_typed _ _ _ _ certificate)|
  exact arguments|exact comparison|exact equation].
Qed.

End Correctness.
