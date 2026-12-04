(* Distributed under the terms of the MIT license. *)
(** Closed Boolean recipes reuse the verified Nat evaluator for their operands.
    Names select a validator; successful open equations authorize evaluation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICNatBoolean.
From MetaRocq.Template Require Ast.
From MetaRocq.Template Require Import AstUtils.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality TemplateNatBooleanType.
From MetaRocq.SafeChecker Require Import TemplateNatBooleanValidation TemplateNatArithmeticEvaluator
 TemplateNatArithmeticValidation TemplateDirectCheck TemplateConversion.
From Partial Require Import Partial Util.

Inductive arithmetic_boolean_expression :=
| arithmetic_boolean_literal (family : inductive) (value : bool)
| arithmetic_boolean_comparison (operation : natural_boolean_operation) (function : Ast.term)
    (lhs rhs : arithmetic_expression).
Definition arithmetic_boolean_scalar_candidates_ready declarations expression :=
 match expression with
 | arithmetic_boolean_literal _ _ => true
 | arithmetic_boolean_comparison _ _ a b =>
   arithmetic_scalar_candidates_ready declarations a && arithmetic_scalar_candidates_ready declarations b
 end.
Definition arithmetic_boolean_expression_raw expression :=
 match expression with
 | arithmetic_boolean_literal family value => arithmetic_raw_boolean family value
 | arithmetic_boolean_comparison _ function lhs rhs =>
   arithmetic_raw_call function (arithmetic_expression_raw lhs) (arithmetic_expression_raw rhs)
 end.
Definition arithmetic_boolean_hint function : option natural_boolean_operation :=
 match fst (AstUtils.decompose_app function) with
 | Ast.tConst key _ =>
   if String.prefix "Nat.beq@" key.2 || eqb key.2 "Nat.beq" ||
      String.prefix "[""Nat"",""beq""]@" key.2 ||
      String.prefix "BEq.beq@" key.2 || String.prefix "[""BEq"",""beq""]@" key.2
   then Some natural_equal else
   if String.prefix "Nat.ble@" key.2 || eqb key.2 "Nat.ble" ||
      String.prefix "[""Nat"",""ble""]@" key.2
   then Some natural_less_equal else None
 | _ => None
 end.
Definition arithmetic_boolean_parse_with (parse : Ast.term -> option arithmetic_expression) raw : option arithmetic_boolean_expression :=
 match raw with
 | Ast.tConstruct family 0 [] => Some (arithmetic_boolean_literal family false)
 | Ast.tConstruct family 1 [] => Some (arithmetic_boolean_literal family true)
 | Ast.tApp function arguments =>
   match arithmetic_boolean_hint function with
   | Some operation =>
     match rev arguments with
     | rhs :: lhs :: parameters =>
       match parse lhs,parse rhs with
       | Some lhs,Some rhs => Some (arithmetic_boolean_comparison operation
           (Ast.mkApps function (rev parameters)) lhs rhs)
       | _,_ => None end
     | _ => None end
   | None => None end
 | _ => None
 end.
Definition arithmetic_boolean_parse := arithmetic_boolean_parse_with arithmetic_parse.
Definition arithmetic_boolean_reify raw :=
 match arithmetic_boolean_parse raw with
 | Some expression => if eqb_template_term (arithmetic_boolean_expression_raw expression) raw
    then Some expression else None
 | None => None
 end.
Lemma arithmetic_boolean_reify_exact raw expression : arithmetic_boolean_reify raw = Some expression ->
 arithmetic_boolean_expression_raw expression = raw.
Proof.
 unfold arithmetic_boolean_reify;destruct arithmetic_boolean_parse as [parsed|];[|discriminate].
 destruct (eqb_template_term_spec (arithmetic_boolean_expression_raw parsed) raw);
  [intros [= <-];assumption|discriminate].
Qed.
Definition arithmetic_boolean_evaluate_with declarations universes valid_sort valid_instance family
 (evaluate : arithmetic_expression -> partial (option (inductive * NatLit.natlit))) expression : partial (option bool) :=
 match template_boolean_literal_type declarations family with
 | Some _ => match expression with
   | arithmetic_boolean_literal other value =>
     p_ret (if arithmetic_same_family other family then Some value else None)
   | arithmetic_boolean_comparison operation function lhs rhs =>
     direct_bind (evaluate lhs) (fun '(i,a) =>
     direct_bind (evaluate rhs) (fun '(j,b) =>
     if arithmetic_same_family i j then
      direct_bind (arithmetic_validate_boolean declarations universes valid_sort valid_instance i family operation function)
       (fun _ => p_ret (Some (natural_boolean_value operation a b)))
     else p_ret None))
   end
 | None => p_ret None
 end.

Definition arithmetic_boolean_evaluate declarations universes valid_sort valid_instance family expression :=
 arithmetic_boolean_evaluate_with declarations universes valid_sort valid_instance family
  (arithmetic_evaluate declarations universes valid_sort valid_instance) expression.

From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatBoolean PCUICPrimitiveFree
 PCUICNatLiteralInversion PCUICNatLiteralSyntax PCUICNatLiteralShape PCUICNatLiteralTyping
 PCUICNatArithmetic PCUICAnnotatedCumulTyping PCUICWeakeningTyp PCUICLiftSubst PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICWeakeningConv.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
Local Open Scope type_scope.
Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 {retro : RetroknowledgeWellformed Σ} (hInj : DeepTypeCtorInjStatement Σ)
 (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) (declarations : Ast.Env.global_declarations)
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u)
 {boolean bmd} (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)).
Variable evaluate : arithmetic_expression -> partial (option (inductive * NatLit.natlit)).
Hypothesis evaluate_sound : forall expression ind value, evaluate expression ↦ Some (ind,value) ->
 arithmetic_value_correct (Σ := Σ) expression ind value.
Hypothesis evaluate_total : forall expression, exists result, evaluate expression ↦ result.

Definition arithmetic_boolean_value_correct expression value :=
 ∥ ∑ t, ((typing Σ [] t (literal_nat_type boolean)) * (trans t = arithmetic_boolean_expression_raw expression)) *
     convSpec0 typing Σ [] t (arithmetic_boolean boolean value) (literal_nat_type boolean) ∥.

Lemma arithmetic_boolean_evaluate_with_sound expression value :
 arithmetic_boolean_evaluate_with declarations (template_universes Σ) valid_sort valid_instance
  (mkInd boolean 0) evaluate expression ↦ Some value -> arithmetic_boolean_value_correct expression value.
Proof.
 intros evaluated;unfold arithmetic_boolean_evaluate_with in evaluated.
 rewrite (template_boolean_literal_type_complete _ _ _ _ bview translated bfound) in evaluated.
 destruct expression as [family bit|operation function lhs rhs].
 - apply arithmetic_validation_return_inv in evaluated.
   destruct (arithmetic_same_family_spec family (mkInd boolean 0)) as [same|different];[subst family|discriminate].
   injection evaluated as <-.
   pose proof (arithmetic_boolean_typing bview bfound [] bit localenv_nil) as typed.
   apply sq;exists (arithmetic_boolean boolean bit);split;[split;[exact typed|reflexivity]|now apply conv_Refl].
 - unfold direct_bind in evaluated.
   destruct (arithmetic_validation_bind_inv _ _ _ evaluated) as [[[i a]|] [left_run middle]];
    [|apply arithmetic_validation_return_inv in middle;discriminate].
   destruct (arithmetic_validation_bind_inv _ _ _ middle) as [[[j b]|] [right_run rest]];
    [|apply arithmetic_validation_return_inv in rest;discriminate].
   destruct (arithmetic_same_family_spec i j) as [same|different];[subst j|].
   2: { apply arithmetic_validation_return_inv in rest;discriminate. }
   rewrite ?arithmetic_same_family_refl in rest.
   destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[checked|] [validated returned]];
    [|apply arithmetic_validation_return_inv in returned;discriminate].
   destruct checked;apply arithmetic_validation_return_inv in returned;injection returned as <-.
   destruct (evaluate_sound lhs i a left_run) as [[l [[typedl erasedl] convertedl]]].
   destruct (evaluate_sound rhs i b right_run) as [[r [[typedr erasedr] convertedr]]].
   destruct (literal_typed_metadata Σ [] (tNat i a) (tInd i [] [])
    (conv_typing wfΣ _ _ _ _ convertedl).2) as [md [[view found] member]].
   destruct i as [key member'];cbn in member;subst member'.
   destruct (arithmetic_boolean_validation_sound wfΣ hInj hHeads hNorm hComparison translated
    view found bview bfound valid_sort valid_instance sorts instances operation function validated)
     as [[f [[typedf erasedf] laws]]].
   apply sq;exists (arithmetic_boolean_call key boolean f l r);split.
   + split.
     * exact (arithmetic_boolean_call_typing view found bview bfound _ _ _ _ typedf typedl typedr).
     * rewrite arithmetic_boolean_call_erasure,erasedf,erasedl,erasedr;reflexivity.
   + eapply conv_Trans;[reflexivity| |].
     * exact (arithmetic_boolean_call_congruence wfΣ view found bview bfound _ _ _ _ _ _ typedf convertedl convertedr).
     * eapply arithmetic_boolean_conversion;[exact wfΣ|exact localenv_nil|].
       exact (arithmetic_open_boolean_instances wfΣ view found bview bfound operation f typedf laws [] localenv_nil).
Qed.

Lemma arithmetic_boolean_evaluate_with_total expression : exists result,
 arithmetic_boolean_evaluate_with declarations (template_universes Σ) valid_sort valid_instance
  (mkInd boolean 0) evaluate expression ↦ result.
Proof.
 unfold arithmetic_boolean_evaluate_with;rewrite (template_boolean_literal_type_complete _ _ _ _ bview translated bfound).
 destruct expression as [family bit|operation function lhs rhs].
 - eexists;apply hasdef_ret.
 - destruct (evaluate_total lhs) as [[[i a]|] left_run].
   2: { exists None;now apply direct_bind_none. }
   destruct (evaluate_total rhs) as [[[j b]|] right_run].
   2: { exists None;eapply direct_bind_some;[exact left_run|now apply direct_bind_none]. }
   destruct (arithmetic_same_family_spec i j) as [same|different].
   + subst j.
     destruct (evaluate_sound lhs i a left_run) as [[l [[typed erased] converted]]].
     destruct (literal_typed_metadata Σ [] (tNat i a) (tInd i [] [])
      (conv_typing wfΣ _ _ _ _ converted).2) as [md [[view found] member]].
     destruct i as [key member'];cbn in member;subst member'.
     destruct (arithmetic_boolean_validation_total wfΣ hInj hHeads hNorm hComparison translated
      view found bview bfound valid_sort valid_instance sorts instances operation function) as [result run].
     exists (match result with Some _ => Some (natural_boolean_value operation a b) | None => None end).
     eapply direct_bind_some;[exact left_run|];eapply direct_bind_some;[exact right_run|].
     cbv beta iota zeta;rewrite arithmetic_same_family_refl;destruct result as [checked|].
     * eapply direct_bind_some;[exact run|apply hasdef_ret].
     * now apply direct_bind_none.
   + exists None;eapply direct_bind_some;[exact left_run|];eapply direct_bind_some;[exact right_run|].
     cbv beta iota zeta;destruct (arithmetic_same_family_spec i j);[congruence|apply hasdef_ret].
Qed.
Lemma arithmetic_boolean_value_in_context expression value :
 arithmetic_boolean_value_correct expression value -> forall Γ,wf_local Σ Γ ->
 ∥ ∑ t, ((Σ ⨾ Γ ⊢ t : literal_nat_type boolean) * (trans t = arithmetic_boolean_expression_raw expression)) *
    (Σ ⨾ Γ ⊢ t ≡ arithmetic_boolean boolean value : literal_nat_type boolean) ∥.
Proof.
 intros [[t [[typed erased] converted]]] Γ local.
 pose proof (subject_closed (wfΣ := wfΣ) typed) as closed.
 assert (extended : wf_local Σ ([] ,,, Γ)) by (rewrite app_context_nil_l;exact local).
 pose proof (weakening (gcc := gcc) Σ [] Γ t (literal_nat_type boolean) wfΣ extended typed) as typed_here.
 rewrite app_context_nil_l,(lift_closed _ 0 t closed) in typed_here.
 cbn [literal_nat_type lift0 lift] in typed_here.
 pose proof (weakening_convSpec0 (wfΣ := wfΣ) (Γ := []) (Γ' := []) (Γ'' := Γ) extended eq_refl converted) as converted_here.
 rewrite !app_context_nil_l in converted_here;cbn [app_context] in converted_here.
 rewrite (lift_closed _ 0 t closed) in converted_here.
 cbn [literal_nat_type arithmetic_boolean lift0 lift map] in converted_here.
 apply sq;exists t;exact ((typed_here,erased),converted_here).
Qed.
End Correctness.

Section DefaultEvaluator.

Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 {retro : RetroknowledgeWellformed Σ} (hInj : DeepTypeCtorInjStatement Σ)
 (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) (declarations : Ast.Env.global_declarations)
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u)
 {boolean bmd} (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)).
Lemma arithmetic_boolean_evaluate_sound expression value :
 arithmetic_boolean_evaluate declarations (template_universes Σ) valid_sort valid_instance
  (mkInd boolean 0) expression ↦ Some value ->
 arithmetic_boolean_value_correct (Σ := Σ) (boolean := boolean) expression value.
Proof.
 eapply (arithmetic_boolean_evaluate_with_sound wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances bview bfound).
 intros; eapply arithmetic_evaluate_sound; eauto.
Qed.
Lemma arithmetic_boolean_evaluate_total expression : exists result,
 arithmetic_boolean_evaluate declarations (template_universes Σ) valid_sort valid_instance
  (mkInd boolean 0) expression ↦ result.
Proof.
 eapply (arithmetic_boolean_evaluate_with_total wfΣ hInj hHeads hNorm hComparison declarations translated valid_sort valid_instance sorts instances bview bfound).
 - intros; eapply arithmetic_evaluate_sound; eauto.
 - intros; eapply arithmetic_evaluate_total; eauto.
Qed.
End DefaultEvaluator.
