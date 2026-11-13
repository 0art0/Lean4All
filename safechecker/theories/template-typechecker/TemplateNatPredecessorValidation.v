(* Distributed under the terms of the MIT license. *)
(** Predecessor is authorized by its open equations and an independently
    validated addition dependency. All checks use the reference runner. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping
 PCUICNatArithmetic PCUICNatSubtraction.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
 PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.Template Require Import AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateNatLiteralInference.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateDirectCheck TemplateConversionSplitTotality TemplateNatArithmeticValidation
 TemplateNatUnaryFunction.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

Definition predecessor_left (successor : bool) ind predecessor :=
 Ast.mkApps predecessor [if successor then Ast.mkApps (Ast.tConstruct ind 1 []) [Ast.tRel 0]
                       else Ast.tNat ind (NatLit.of_N 0)].
Definition predecessor_right (successor : bool) ind :=
 if successor then Ast.tRel 0 else Ast.tNat ind (NatLit.of_N 0).
Definition predecessor_equation_check declarations universes ind predecessor successor :=
 isconv_template_split declarations universes (arithmetic_raw_context ind)
  (arithmetic_raw_nat ind) Sort.type1
  (predecessor_left successor ind predecessor) (predecessor_right successor ind).
Definition predecessor_equations_check declarations universes ind predecessor :=
 p_bind (predecessor_equation_check declarations universes ind predecessor false) (fun zero =>
  match zero with Some true =>
   p_bind (predecessor_equation_check declarations universes ind predecessor true) (fun step =>
    match step with Some true => p_ret (Some tt) | _ => p_ret None end)
  | _ => p_ret None end).
Definition arithmetic_validate_predecessor declarations universes valid_sort valid_instance ind predecessor :=
 direct_bind (arithmetic_unary_function_check declarations universes valid_sort valid_instance ind predecessor)
  (fun _ => predecessor_equations_check declarations universes ind predecessor).

Definition predecessor_source_left (successor : bool) key predecessor :=
 arithmetic_apply key (literal_nat_type key) predecessor
  (if successor then literal_nat_next key (tRel 0) else tNat (mkInd key 0) (NatLit.of_N 0)).
Definition predecessor_source_right (successor : bool) key :=
 if successor then tRel 0 else tNat (mkInd key 0) (NatLit.of_N 0).
Lemma predecessor_equation_erasure key predecessor successor :
 trans (predecessor_source_left successor key predecessor) = predecessor_left successor (mkInd key 0) (trans predecessor) /\
 trans (predecessor_source_right successor key) = predecessor_right successor (mkInd key 0).
Proof. destruct successor; split; reflexivity. Qed.
Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md)).

Lemma predecessor_equation_typing predecessor successor :
 typing Σ [] predecessor (arithmetic_unary_type key) ->
 typing Σ (arithmetic_two_context key) (predecessor_source_left successor key predecessor) (literal_nat_type key) *
 typing Σ (arithmetic_two_context key) (predecessor_source_right successor key) (literal_nat_type key).
Proof.
 intros typed. pose proof (arithmetic_two_context_wf view found) as local.
 pose proof (arithmetic_closed_unary wfΣ _ predecessor typed local) as function.
 pose proof (arithmetic_two_second view found) as variable.
 destruct successor; split; cbn [predecessor_source_left predecessor_source_right].
 - apply (arithmetic_unary_application view found); [exact function|].
   exact (literal_rule_next_typing wfΣ _ _ _ view (tRel 0) local found variable).
 - exact variable.
 - apply (arithmetic_unary_application view found); [exact function|].
   now apply type_Nat with (view := view).
 - now apply type_Nat with (view := view).
Qed.

Lemma predecessor_equation_sound predecessor successor :
 typing Σ [] predecessor (arithmetic_unary_type key) ->
 predecessor_equation_check declarations (template_universes Σ) (mkInd key 0) (trans predecessor) successor ↦ Some true ->
 ∥ convSpec0 typing Σ (arithmetic_two_context key)
  (predecessor_source_left successor key predecessor) (predecessor_source_right successor key) (literal_nat_type key) ∥.
Proof.
 intros typed observed.
 destruct (predecessor_equation_typing predecessor successor typed) as [left right].
 pose proof (literal_rule_type_typing _ _ _ view (typing_wf_local left) found) as sorted.
 destruct (isconv_template_split_total wfΣ hInj hHeads hNorm hComparison translated
  (sq left) (sq right) (sq sorted)) as [answer [execution agrees]].
 destruct (predecessor_equation_erasure key predecessor successor) as [le re].
 unfold predecessor_equation_check in observed.
 rewrite <- (arithmetic_context_erasure key), <- le, <- re in observed.
 change (isconv_template_split declarations (template_universes Σ)
  (trans_local (arithmetic_two_context key)) (trans (literal_nat_type key)) Sort.type1
  (trans (predecessor_source_left successor key predecessor))
  (trans (predecessor_source_right successor key)) ↦ Some true) in observed.
 assert (same : Some answer = Some true).
 { exact (direct_hasdef_unique _ _ _ execution observed). }
 injection same as same. apply agrees. exact same.
Qed.

Lemma predecessor_equations_sound predecessor :
 typing Σ [] predecessor (arithmetic_unary_type key) ->
 predecessor_equations_check declarations (template_universes Σ) (mkInd key 0) (trans predecessor) ↦ Some tt ->
 ∥ arithmetic_open_predecessor_equations (Σ := Σ) (key := key) predecessor ∥.
Proof.
 intros typed observed. unfold predecessor_equations_check in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[zero|] [zero_run rest]];
  [destruct zero|]; try (apply arithmetic_validation_return_inv in rest; discriminate).
 destruct (arithmetic_validation_bind_inv _ _ _ rest) as [[step|] [step_run done]];
  [destruct step|]; try (apply arithmetic_validation_return_inv in done; discriminate).
 destruct (predecessor_equation_sound predecessor false typed zero_run) as [zero_law].
 destruct (predecessor_equation_sound predecessor true typed step_run) as [step_law].
 apply sq. constructor; assumption.
Qed.

Lemma predecessor_equation_total predecessor successor :
 typing Σ [] predecessor (arithmetic_unary_type key) -> exists answer,
 predecessor_equation_check declarations (template_universes Σ) (mkInd key 0) (trans predecessor) successor ↦ Some answer.
Proof.
 intros typed. destruct (predecessor_equation_typing predecessor successor typed) as [left right].
 pose proof (literal_rule_type_typing _ _ _ view (typing_wf_local left) found) as sorted.
 destruct (isconv_template_split_total wfΣ hInj hHeads hNorm hComparison translated
  (sq left) (sq right) (sq sorted)) as [answer [execution _]].
 exists answer. destruct (predecessor_equation_erasure key predecessor successor) as [le re].
 rewrite (arithmetic_context_erasure key), le, re in execution. exact execution.
Qed.

Lemma predecessor_equations_total predecessor :
 typing Σ [] predecessor (arithmetic_unary_type key) -> exists result,
 predecessor_equations_check declarations (template_universes Σ) (mkInd key 0) (trans predecessor) ↦ result.
Proof.
 intros typed. unfold predecessor_equations_check.
 destruct (predecessor_equation_total predecessor false typed) as [zero zero_run].
 destruct zero.
 - destruct (predecessor_equation_total predecessor true typed) as [step step_run].
   exists (if step then Some tt else None).
   eapply hasdef_bind; [exact zero_run|]. cbn.
   eapply hasdef_bind; [exact step_run|]. destruct step; apply hasdef_ret.
 - exists None. eapply hasdef_bind; [exact zero_run|]. apply hasdef_ret.
Qed.

Context (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Theorem arithmetic_predecessor_validation_sound raw :
 arithmetic_validate_predecessor declarations (template_universes Σ) valid_sort valid_instance (mkInd key 0) raw ↦ Some tt ->
 ∥ ∑ predecessor, (typing Σ [] predecessor (arithmetic_unary_type key) * (trans predecessor = raw)) *
   arithmetic_open_predecessor_equations (Σ := Σ) (key := key) predecessor ∥.
Proof.
 intros observed. unfold arithmetic_validate_predecessor, direct_bind in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[unit|] [function_run rest]];
  [|apply arithmetic_validation_return_inv in rest; discriminate]. destruct unit.
 destruct (arithmetic_unary_function_check_correct wfΣ hInj hHeads hNorm hComparison translated view found
  valid_sort valid_instance sorts instances raw) as [result [[defined get] sound]].
 destruct function_run as [defined' get'].
 assert (same : result = Some tt).
 { rewrite <- (get defined), <- (get' defined). reflexivity. }
 subst result. destruct sound as [[predecessor [typed erased]]].
 rewrite <- erased in rest. destruct (predecessor_equations_sound predecessor typed rest) as [laws].
 apply sq. exists predecessor. exact ((typed,erased),laws).
Qed.

Theorem arithmetic_predecessor_validation_total raw : exists result,
 arithmetic_validate_predecessor declarations (template_universes Σ) valid_sort valid_instance (mkInd key 0) raw ↦ result.
Proof.
 destruct (arithmetic_unary_function_check_correct wfΣ hInj hHeads hNorm hComparison translated view found
  valid_sort valid_instance sorts instances raw) as [[unit|] [run sound]].
 - destruct sound as [[predecessor [typed erased]]].
   destruct (predecessor_equations_total predecessor typed) as [result equations]. exists result.
   unfold arithmetic_validate_predecessor, direct_bind.
   eapply hasdef_bind; [exact run|]. cbn. rewrite <- erased. exact equations.
 - exists None. unfold arithmetic_validate_predecessor, direct_bind.
   eapply hasdef_bind; [exact run|]. apply hasdef_ret.
Qed.
End Correctness.
