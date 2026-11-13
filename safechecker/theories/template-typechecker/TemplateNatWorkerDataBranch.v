(* Distributed under the terms of the MIT license. *)
(** A finite decision frame may select any closed Nat-valued expression.
    Only its enclosing data lambda is reduced; the proof stays opaque. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSubstitution
 PCUICWeakeningTyp PCUICClosed PCUICClosedTyp PCUICLiftSubst PCUICNatArithmetic
 PCUICNatLiteralSyntax PCUICNatLiteralShape PCUICNatBooleanFrame PCUICNatBoolean PCUICNatChoice PCUICNatContinuations PCUICSubslet.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
 PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNatWorkerBranch
 TemplateNatWorkerConversion TemplateNatBooleanFrameValidation TemplateConversionFoundations.
Local Open Scope type_scope.
Section DataBranch.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md)).
Theorem arithmetic_worker_frame_data_branch Γ boolean
 raw_negate raw_positive raw_negative raw_body
 (certificate : arithmetic_frame_body_certificate (Σ := Σ) (key := key) (boolean := boolean)
   raw_negate raw_positive raw_negative raw_body)
 P b bit map_yes map_no yes no raw_proof value :
 arithmetic_frame_boundary_certificate raw_negate raw_positive raw_negative raw_body
   certificate bit raw_proof ->
 wf_local Σ Γ ->
 subslet Σ Γ [no;yes;map_no;map_yes;b;P]
  (arithmetic_boolean_frame_context key boolean
   (checked_frame_negate _ _ _ _ certificate) (checked_frame_positive _ _ _ _ certificate)
   (checked_frame_negative _ _ _ _ certificate)) ->
 convSpec0 typing Σ Γ b (arithmetic_boolean boolean bit) (literal_nat_type boolean) ->
 typing Σ [] value (literal_nat_type key) ->
 trans (if bit then yes else no) = Ast.tLambda arithmetic_proof_binder
  (trans (if bit then P else arithmetic_code_apply (tSort sSProp)
    (checked_frame_negate _ _ _ _ certificate) P)) (trans value) ->
 arithmetic_worker_conversion Σ Γ key
  (Ast.subst (List.map trans [no;yes;map_no;map_yes;b;P]) 0 raw_body)
  (trans value).
Proof.
 intros checked local arguments comparison value_typed handler_erased.
 destruct (arithmetic_worker_frame_selected_typed wfΣ certificate Γ P b bit
  map_yes map_no yes no raw_proof checked local arguments comparison)
  as [[proof [[[argument erased_argument] [domain_sorted handler_typed]] selected]]].
 pose proof (arithmetic_proof_context _ _ domain_sorted) as extended.
 pose proof (weaken_ctx (wfΣ := wfΣ) _ extended value_typed) as typed.
 eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);
  [exact selected|].
 pose proof (arithmetic_worker_handler_erased_beta wfΣ hInj hHeads hNorm hComparison
   view found Γ _ _ value proof domain_sorted typed handler_typed argument handler_erased) as beta.
 pose proof (TemplateConversionTranslation.trans_subst value [proof] 0) as erased_subst.
 cbn [map] in erased_subst. rewrite <- erased_subst in beta.
 unfold subst0 in beta. rewrite (subst_closedn _ _ _ (subject_closed value_typed)) in beta.
 exact beta.
Qed.
End DataBranch.
