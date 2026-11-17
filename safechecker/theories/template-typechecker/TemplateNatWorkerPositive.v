From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)
(** The canonical division handler returns successor of the actual recursive
    call. Beta reduction substitutes opaque proofs; it never evaluates them. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSubslet PCUICClosedTyp PCUICClosed
 PCUICLiftSubst PCUICSigmaCalculus PCUICWeakeningTyp PCUICNormalInjectivity PCUICNatLiteralSyntax PCUICNatArithmetic
 PCUICNatPredicates PCUICNatChoice PCUICNatBooleanFrame PCUICNatBoolean PCUICNatContinuations PCUICNatWorkerBound
 PCUICNatWorkerSignature PCUICNatLiteralShape.
From MetaRocq.PCUIC.Conversion Require Import PCUICInstConv PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.Template Require Import AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNatBooleanFrameValidation TemplateNatWorkerBound TemplateNatWorkerFunction
 TemplateNatArithmeticValidation TemplateConversionFoundations TemplateNatWorkerBranch
 TemplateNatWorkerCodes TemplateNatWorkerConversion TemplateNatWorkerDependencies.
Local Open Scope type_scope.

#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Definition arithmetic_worker_positive_body key bound order subtract zero worker mapper a b fuel hy hf :=
 literal_nat_next key (arithmetic_worker_recursive_call (key := key) bound order subtract zero
  worker mapper (tNat (mkInd key 0) a) (tNat (mkInd key 0) b) (tNat (mkInd key 0) fuel)
  (lift0 1 hy) (tRel 0) (lift0 1 hf)).
Definition arithmetic_raw_positive_body key worker mapper subtract a b fuel hy hf :=
 Ast.mkApps (Ast.tConstruct (mkInd key 0) 1 [])
  [Ast.mkApps worker
   [Ast.tNat (mkInd key 0) b;TemplateSyntaxSharing.shared_lift 1 0 hy;Ast.tNat (mkInd key 0) fuel;
    arithmetic_raw_call subtract (Ast.tNat (mkInd key 0) a) (Ast.tNat (mkInd key 0) b);
    Ast.mkApps mapper [Ast.tNat (mkInd key 0) a;Ast.tNat (mkInd key 0) b;
      Ast.tNat (mkInd key 0) fuel;TemplateSyntaxSharing.shared_lift 1 0 hy;Ast.tRel 0;TemplateSyntaxSharing.shared_lift 1 0 hf]]].

Lemma arithmetic_worker_positive_body_erasure key bound order subtract zero worker mapper a b fuel hy hf :
 trans (arithmetic_worker_positive_body key bound order subtract zero worker mapper a b fuel hy hf) =
 arithmetic_raw_positive_body key (trans worker) (trans mapper) (trans subtract) a b fuel (trans hy) (trans hf).
Proof.
 unfold arithmetic_worker_positive_body,arithmetic_raw_positive_body,literal_nat_next.
 match goal with |- _ = ?expected =>
 change (Ast.mkApps (Ast.tConstruct (mkInd key 0) 1 [])
  [trans (arithmetic_worker_recursive_call (key := key) bound order subtract zero worker mapper
    (tNat (mkInd key 0) a) (tNat (mkInd key 0) b) (tNat (mkInd key 0) fuel)
    (lift0 1 hy) (tRel 0) (lift0 1 hf))] = expected) end.
 unfold arithmetic_worker_recursive_call.
 rewrite arithmetic_worker_application_erasure,arithmetic_recursive_bound_application_erasure,
   arithmetic_call_erasure.
 rewrite !TemplateConversionTranslation.trans_lift;reflexivity.
Qed.

Lemma arithmetic_worker_substitute_lift proof term :
 Ast.subst [trans proof] 0 (Ast.lift 1 0 (trans term)) = trans term.
Proof.
 rewrite <- TemplateConversionTranslation.trans_lift.
 change (Ast.subst (List.map trans [proof]) 0 (trans (lift0 1 term)) = trans term).
 rewrite <- TemplateConversionTranslation.trans_subst.
 change (trans (subst [proof] 0 (lift0 (List.length [proof]+0) term)) = trans term).
 rewrite (PCUICLiftSubst.simpl_subst [proof] term 0 0 ltac:(lia)),PCUICLiftSubst.lift0_p.
 reflexivity.
Qed.

Section Closed.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ).
Lemma arithmetic_worker_substitute_closed proof term T : typing Σ [] term T ->
 Ast.subst [trans proof] 0 (trans term) = trans term.
Proof.
 intros typed.
 change (Ast.subst (List.map trans [proof]) 0 (trans term) = trans term).
 rewrite <- TemplateConversionTranslation.trans_subst.
 change (trans (subst0 [proof] term) = trans term).
 rewrite subst0_inst,(inst_closed0 _ _ (subject_closed typed));reflexivity.
Qed.

Lemma arithmetic_worker_positive_substitution key worker mapper subtract a b fuel hy hf proof Tw Tm Ts :
 typing Σ [] worker Tw -> typing Σ [] mapper Tm -> typing Σ [] subtract Ts ->
 Ast.subst [trans proof] 0
  (arithmetic_raw_positive_body key (trans worker) (trans mapper) (trans subtract) a b fuel (trans hy) (trans hf)) =
 Ast.mkApps (Ast.tConstruct (mkInd key 0) 1 [])
  [Ast.mkApps (trans worker)
   [Ast.tNat (mkInd key 0) b;trans hy;Ast.tNat (mkInd key 0) fuel;
    arithmetic_raw_call (trans subtract) (Ast.tNat (mkInd key 0) a) (Ast.tNat (mkInd key 0) b);
    Ast.mkApps (trans mapper) [Ast.tNat (mkInd key 0) a;Ast.tNat (mkInd key 0) b;
      Ast.tNat (mkInd key 0) fuel;trans hy;trans proof;trans hf]]].
Proof.
 intros worker_typed mapper_typed subtract_typed.
 unfold arithmetic_raw_positive_body,arithmetic_raw_call.
 do 4 (rewrite ?TemplateConversionTranslation.template_subst_mkApps;cbn [List.map]).
 rewrite (arithmetic_worker_substitute_closed proof worker Tw worker_typed),
  (arithmetic_worker_substitute_closed proof mapper Tm mapper_typed),
  (arithmetic_worker_substitute_closed proof subtract Ts subtract_typed),
  !arithmetic_worker_substitute_lift.
 cbn [Ast.subst List.map Nat.leb Init.Nat.sub List.nth_error].
 rewrite Nat.sub_diag;cbn [List.nth_error].
 rewrite <- TemplateConversionTranslation.trans_lift.
 match goal with |- _ = ?expected => change (Ast.mkApps (Ast.tConstruct (mkInd key 0) 1 [])
  [Ast.mkApps (trans worker)
   [Ast.tNat (mkInd key 0) b;trans hy;Ast.tNat (mkInd key 0) fuel;
    arithmetic_raw_call (trans subtract) (Ast.tNat (mkInd key 0) a) (Ast.tNat (mkInd key 0) b);
    Ast.mkApps (trans mapper) [Ast.tNat (mkInd key 0) a;Ast.tNat (mkInd key 0) b;
      Ast.tNat (mkInd key 0) fuel;trans hy;trans (lift0 0 proof);trans hf]]] = expected) end.
 rewrite lift0_p.
 match goal with |- ?left = ?right =>
  change left with right
 end;reflexivity.
Qed.
End Closed.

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
Theorem arithmetic_worker_selected_positive Γ boolean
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
 trans yes = trans (arithmetic_worker_positive_handler (key := key) bound order subtract zero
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
   (Ast.mkApps (Ast.tConstruct (mkInd key 0) 1 [])
    [Ast.mkApps (trans worker)
     [Ast.tNat (mkInd key 0) divisor;trans hy;Ast.tNat (mkInd key 0) fuel;
      Ast.tNat (mkInd key 0) (NatLit.sub a divisor);
      trans (arithmetic_worker_bound_apply (key := key) bound order subtract zero mapper
        [tNat (mkInd key 0) a;tNat (mkInd key 0) divisor;tNat (mkInd key 0) fuel;
         hy;argument;hf])]]) ∥.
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
 pose proof (arithmetic_worker_positive_body_typing wfΣ view found sprop_valid
   bound order subtract zero bound_typed order_typed subtract_typed zero_typed
   Γ worker mapper a divisor fuel hy hf local worker_typed mapper_typed thy thf) as typed_body.
 change (typing Σ (Γ ,, vass arithmetic_proof_binder sSProp
  (arithmetic_predicate_call key order (tNat (mkInd key 0) divisor) (tNat (mkInd key 0) a)))
  (arithmetic_worker_positive_body key bound order subtract zero worker mapper a divisor fuel hy hf)
  (literal_nat_type key)) in typed_body.
 assert (handler_shape : trans yes = Ast.tLambda arithmetic_proof_binder
  (trans (arithmetic_predicate_call key order (tNat (mkInd key 0) divisor) (tNat (mkInd key 0) a)))
  (trans (arithmetic_worker_positive_body key bound order subtract zero worker mapper a divisor fuel hy hf))).
 { rewrite handler_erased;reflexivity. }
 destruct (arithmetic_worker_frame_checked_handler wfΣ hInj hHeads hNorm hComparison view found
   Γ boolean raw_negate raw_positive raw_negative raw_body certificate P b true
   map_yes map_no yes no raw_proof _ _ boundary local arguments compared sorted code_certificate
   typed_body handler_shape) as [[argument [[argument_typed erased] equation]]].
 rewrite arithmetic_worker_positive_body_erasure in equation.
 rewrite (arithmetic_worker_positive_substitution wfΣ _ _ _ _ _ _ _ _ _ _ _ _ _
   worker_typed mapper_typed subtract_typed) in equation.
 assert (tf : typing Σ Γ (tNat (mkInd key 0) fuel) (literal_nat_type key))
   by exact (type_Nat Σ Γ key _ md view local found).
 destruct (arithmetic_worker_dependencies_recursive wfΣ view found dependencies
   Γ a divisor _ hy argument hf local tf thy argument_typed thf) as [proof_typed recursive].
 rewrite arithmetic_call_erasure in recursive.
 apply sq;exists argument;split;[now split|].
 eapply (arithmetic_worker_conversion_trans wfΣ hInj hHeads hNorm hComparison);[exact equation|].
 pose proof (arithmetic_worker_conversion_successor wfΣ view found _ _ recursive) as continuation.
 rewrite arithmetic_recursive_bound_application_erasure in continuation |- *.
 exact continuation.
Qed.
End SelectedRecursive.
