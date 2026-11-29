(* Distributed under the terms of the MIT license. *)
(** Arithmetic registration checks use the unaccelerated completed backend.
    The equations are open in their arguments, not a sample of numeral tests.
    A failed check leaves the function available for ordinary reduction. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Common Require NatLit.
From MetaRocq.Template Require Import Ast.
From MetaRocq.TemplatePCUIC Require Import TemplateNatLiteralInference.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateDirectCheck TemplateDirectConversionModel.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

Definition arithmetic_raw_binder : aname :=
 {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition arithmetic_raw_nat (ind : inductive) := Ast.tInd ind [].
Definition arithmetic_raw_binary_type ind :=
 Ast.tProd arithmetic_raw_binder (arithmetic_raw_nat ind)
  (Ast.tProd arithmetic_raw_binder (arithmetic_raw_nat ind) (arithmetic_raw_nat ind)).
Definition arithmetic_raw_context ind : Ast.Env.context :=
 [Ast.Env.vass arithmetic_raw_binder (arithmetic_raw_nat ind);
  Ast.Env.vass arithmetic_raw_binder (arithmetic_raw_nat ind)].
Definition arithmetic_raw_call f a b := Ast.mkApps f [a;b].
Definition arithmetic_raw_next ind a := Ast.mkApps (Ast.tConstruct ind 1 []) [a].
Definition arithmetic_addition_left ind f (successor : bool) :=
 arithmetic_raw_call f (Ast.tRel 1)
  (if successor then arithmetic_raw_next ind (Ast.tRel 0)
   else Ast.tNat ind (NatLit.of_N 0)).
Definition arithmetic_addition_right ind f (successor : bool) :=
 if successor then arithmetic_raw_next ind
  (arithmetic_raw_call f (Ast.tRel 1) (Ast.tRel 0)) else Ast.tRel 1.

Definition arithmetic_addition_equation_check declarations universes ind f (successor : bool) :=
 isconv_template_split declarations universes (arithmetic_raw_context ind)
  (arithmetic_raw_nat ind) Sort.type1
  (arithmetic_addition_left ind f successor) (arithmetic_addition_right ind f successor).

Definition arithmetic_validate_addition_equations declarations universes ind f :
 partial (option unit) :=
 p_bind (arithmetic_addition_equation_check declarations universes ind f false)
  (fun zero => match zero with
   | Some true => p_bind (arithmetic_addition_equation_check declarations universes ind f true)
     (fun successor => match successor with Some true => p_ret (Some tt) | _ => p_ret None end)
   | _ => p_ret None end).

Definition arithmetic_validate_addition_term declarations universes valid_sort valid_instance ind f :
 partial (option unit) :=
 match template_nat_literal_type declarations ind with
 | None => p_ret None
 | Some _ =>
   direct_bind (direct_check declarations universes []
    (template_direct_infer declarations universes valid_sort valid_instance f [])
    (arithmetic_raw_binary_type ind))
    (fun _ => arithmetic_validate_addition_equations declarations universes ind f)
 end.

Definition arithmetic_validate_addition declarations universes valid_sort valid_instance ind key :=
 arithmetic_validate_addition_term declarations universes valid_sort valid_instance ind (Ast.tConst key []).

Lemma arithmetic_validation_bind_inv {A B} (a : partial A) (f : A -> partial B) v :
 p_bind a f ↦ v -> exists w, a ↦ w /\ f w ↦ v.
Proof.
 intros [d result]. pose proof d as d'. destruct d' as [first second].
 exists (value a first). split.
 - split; [exact first|]. intros witness. f_equal. apply proof_irrelevance.
 - split; [exact second|]. intros witness.
   rewrite <- (result (proof_pair first witness)). reflexivity.
Qed.
Lemma arithmetic_validation_return_inv {A} (x y : A) : p_ret x ↦ y -> x = y.
Proof. intros [d result]. exact (result d). Qed.

Theorem arithmetic_validate_addition_equations_checked declarations universes ind f :
 arithmetic_validate_addition_equations declarations universes ind f ↦ Some tt ->
 arithmetic_addition_equation_check declarations universes ind f false ↦ Some true /\
 arithmetic_addition_equation_check declarations universes ind f true ↦ Some true.
Proof.
 intros checked. apply arithmetic_validation_bind_inv in checked.
 destruct checked as [[[]|] [zero rest]];
  try (apply arithmetic_validation_return_inv in rest; discriminate rest).
 apply arithmetic_validation_bind_inv in rest.
 destruct rest as [[[]|] [successor rest]];
  try (apply arithmetic_validation_return_inv in rest; discriminate rest).
 now split.
Qed.

From MetaRocq.Common Require Import config NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatArithmetic PCUICPrimitiveFree
 PCUICNatLiteralShape PCUICNatLiteralTyping PCUICNatLiteralSyntax.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.Template Require Import AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateConversionSplitTotality.

Definition arithmetic_source_left key f (successor : bool) :=
 arithmetic_call key f (PCUICAst.tRel 1)
  (if successor then literal_nat_next key (PCUICAst.tRel 0)
   else PCUICAst.tNat (mkInd key 0) (NatLit.of_N 0)).
Definition arithmetic_source_right key f (successor : bool) :=
 if successor then literal_nat_next key
  (arithmetic_call key f (PCUICAst.tRel 1) (PCUICAst.tRel 0)) else PCUICAst.tRel 1.

Lemma arithmetic_call_erasure key f a b :
 trans (arithmetic_call key f a b) = arithmetic_raw_call (trans f) (trans a) (trans b).
Proof.
 cbn [arithmetic_call arithmetic_apply trans].
 apply AstUtils.mkApps_app.
Qed.
Lemma arithmetic_equation_erasure key f successor :
 trans (arithmetic_source_left key f successor) =
  arithmetic_addition_left (mkInd key 0) (trans f) successor /\
 trans (arithmetic_source_right key f successor) =
  arithmetic_addition_right (mkInd key 0) (trans f) successor.
Proof.
 unfold arithmetic_source_left, arithmetic_source_right,
  arithmetic_addition_left, arithmetic_addition_right.
 destruct successor; split.
 all: rewrite ?arithmetic_call_erasure.
 all: cbn [trans literal_nat_next map]; rewrite ?arithmetic_call_erasure;
  try reflexivity.
 all: rewrite ?AstUtils.mkApps_app; reflexivity.
Qed.
Lemma arithmetic_context_erasure key :
 trans_local (arithmetic_two_context key) = arithmetic_raw_context (mkInd key 0).
Proof. reflexivity. Qed.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 {key md} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md)).

Lemma arithmetic_source_equation_typing f :
 Σ ⨾ [] ⊢ f : arithmetic_binary_type key ->
 forall successor,
 (Σ ⨾ arithmetic_two_context key ⊢ arithmetic_source_left key f successor : literal_nat_type key) *
 (Σ ⨾ arithmetic_two_context key ⊢ arithmetic_source_right key f successor : literal_nat_type key).
Proof.
 intros function successor.
 pose proof (arithmetic_two_context_wf view found) as local.
 pose proof (arithmetic_closed_function wfΣ (arithmetic_two_context key) f function local) as fn.
 pose proof (arithmetic_two_first view found) as first.
 pose proof (arithmetic_two_second view found) as second.
 destruct successor; split; cbn [arithmetic_source_left arithmetic_source_right].
 - eapply (arithmetic_call_typing (md := md) view found); [exact fn|exact first|].
   exact (literal_rule_next_typing wfΣ _ _ _ view _ local found second).
 - eapply (literal_rule_next_typing wfΣ _ _ _ view); [exact local|exact found|].
   eapply (arithmetic_call_typing (md := md) view found); eassumption.
 - eapply (arithmetic_call_typing (md := md) view found); [exact fn|exact first|].
   eapply type_Nat with (view := view);
     first [assumption|now apply wf_local_c_of_wf_local].
 - exact first.
Qed.

Theorem arithmetic_addition_equation_check_sound f successor :
 Σ ⨾ [] ⊢ f : arithmetic_binary_type key ->
 arithmetic_addition_equation_check declarations (template_universes Σ)
  (mkInd key 0) (trans f) successor ↦ Some true ->
 ∥ Σ ⨾ arithmetic_two_context key ⊢
   arithmetic_source_left key f successor ≡ arithmetic_source_right key f successor :
   literal_nat_type key ∥.
Proof.
 intros function checked.
 destruct (arithmetic_source_equation_typing f function successor) as [left right].
 pose proof (literal_rule_type_typing _ _ _ view (typing_wf_local left) found) as sorted.
 destruct (isconv_template_split_total wfΣ hInj hHeads hNorm hComparison translated
   (sq left) (sq right) (sq sorted)) as [answer [[defined get] agrees]].
 destruct (arithmetic_equation_erasure key f successor) as [el er].
 unfold arithmetic_addition_equation_check in checked.
 rewrite <- (arithmetic_context_erasure key), <- el, <- er in checked.
 change (isconv_template_split declarations (template_universes Σ)
  (trans_local (arithmetic_two_context key)) (trans (literal_nat_type key)) Sort.type1
  (trans (arithmetic_source_left key f successor))
  (trans (arithmetic_source_right key f successor)) ↦ Some true) in checked.
 destruct checked as [defined' get'].
 assert (equal : Some answer = Some true).
 { rewrite <- (get defined), <- (get' defined). reflexivity. }
 injection equal as accepted. exact (proj1 agrees accepted).
Qed.

Theorem arithmetic_addition_validation_sound f :
 Σ ⨾ [] ⊢ f : arithmetic_binary_type key ->
 arithmetic_validate_addition_equations declarations (template_universes Σ)
   (mkInd key 0) (trans f) ↦ Some tt ->
 ∥ arithmetic_open_addition_equations (Σ := Σ) (key := key) f ∥.
Proof.
 intros function checked.
 destruct (arithmetic_validate_addition_equations_checked _ _ _ _ checked) as [zero step].
 destruct (arithmetic_addition_equation_check_sound f false function zero) as [zero_sound].
 destruct (arithmetic_addition_equation_check_sound f true function step) as [step_sound].
 exact (sq {| arithmetic_open_addition_zero := zero_sound;
              arithmetic_open_addition_successor := step_sound |}).
Qed.
Context {retro : RetroknowledgeWellformed Σ}
 (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Lemma arithmetic_binary_type_erasure :
 trans (arithmetic_binary_type key) = arithmetic_raw_binary_type (mkInd key 0).
Proof. reflexivity. Qed.

Theorem arithmetic_full_addition_validation_sound raw_function :
 arithmetic_validate_addition_term declarations (template_universes Σ)
   valid_sort valid_instance (mkInd key 0) raw_function ↦ Some tt ->
 ∥ ∑ f, ((Σ ⨾ [] ⊢ f : arithmetic_binary_type key) * (trans f = raw_function)) *
        arithmetic_open_addition_equations (Σ := Σ) (key := key) f ∥.
Proof.
 intros executed. unfold arithmetic_validate_addition_term in executed.
 destruct template_nat_literal_type; [|apply arithmetic_validation_return_inv in executed; discriminate executed].
 unfold direct_bind in executed. apply arithmetic_validation_bind_inv in executed.
 destruct executed as [[checked|] [checked_execution equations]];
  [|apply arithmetic_validation_return_inv in equations; discriminate equations].
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 assert (inferred : direct_inference_correct (Σ := Σ) [] raw_function
    (template_direct_infer declarations (template_universes Σ)
      valid_sort valid_instance raw_function [])).
 { eapply template_direct_infer_correct; eauto. constructor. }
 assert (sorted : typing Σ [] (arithmetic_binary_type key) (tSort Sort.type1)).
 { apply (arithmetic_binary_type_sorted view found). constructor. }
 assert (specification : exists result,
   direct_check declarations (template_universes Σ) []
    (template_direct_infer declarations (template_universes Σ) valid_sort valid_instance raw_function [])
    (trans (arithmetic_binary_type key)) ↦ result /\
   match result with None => True | Some _ =>
    ∥ ∑ f, typing Σ [] f (arithmetic_binary_type key) * (trans f = raw_function) ∥ end).
 { eapply direct_check_correct with (Γ := []) (A := arithmetic_binary_type key) (s := Sort.type1); eauto. }
 destruct specification as [result [[defined get] sound]].
 rewrite arithmetic_binary_type_erasure in get.
 destruct checked_execution as [defined' observed].
 assert (same : result = Some checked).
 { rewrite <- (get defined), <- (observed defined). reflexivity. }
 subst result. destruct sound as [[f [typed erased]]].
 rewrite <- erased in equations.
 destruct (arithmetic_addition_validation_sound f typed equations) as [laws].
 apply sq. exists f. exact ((typed,erased),laws).
Qed.

Lemma arithmetic_addition_equation_check_total f successor :
 Σ ⨾ [] ⊢ f : arithmetic_binary_type key ->
 exists answer, arithmetic_addition_equation_check declarations (template_universes Σ)
   (mkInd key 0) (trans f) successor ↦ Some answer.
Proof.
 intros typed. destruct (arithmetic_source_equation_typing f typed successor) as [lhs rhs].
 pose proof (literal_rule_type_typing _ _ _ view (typing_wf_local lhs) found) as sorted.
 destruct (isconv_template_split_total wfΣ hInj hHeads hNorm hComparison translated
  (sq lhs) (sq rhs) (sq sorted)) as [answer [execution agrees]].
 exists answer. destruct (arithmetic_equation_erasure key f successor) as [el er].
 unfold arithmetic_addition_equation_check.
 rewrite <- arithmetic_context_erasure, <- el, <- er. exact execution.
Qed.

Lemma arithmetic_addition_equations_total f :
 Σ ⨾ [] ⊢ f : arithmetic_binary_type key ->
 exists result, arithmetic_validate_addition_equations declarations (template_universes Σ)
    (mkInd key 0) (trans f) ↦ result.
Proof.
 intros typed. destruct (arithmetic_addition_equation_check_total f false typed) as [zero runzero].
 unfold arithmetic_validate_addition_equations. destruct zero.
 - destruct (arithmetic_addition_equation_check_total f true typed) as [step runstep].
   exists (if step then Some tt else None).
   eapply hasdef_bind; [exact runzero|]. cbn.
   eapply hasdef_bind; [exact runstep|]. cbn. destruct step; apply hasdef_ret.
 - exists None. eapply hasdef_bind; [exact runzero|]. cbn. apply hasdef_ret.
Qed.

Lemma arithmetic_full_addition_validation_total raw_function :
 exists result, arithmetic_validate_addition_term declarations (template_universes Σ)
   valid_sort valid_instance (mkInd key 0) raw_function ↦ result.
Proof.
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 assert (native : typing Σ [] (tNat (mkInd key 0) (NatLit.of_N 0)) (literal_nat_type key)).
 { eapply type_Nat with (view := view); [constructor|exact found]. }
 unfold arithmetic_validate_addition_term.
 rewrite (template_nat_literal_type_complete Σ declarations [] (mkInd key 0)
   (NatLit.of_N 0) (literal_nat_type key) translated native).
 assert (inferred : direct_inference_correct (Σ := Σ) [] raw_function
   (template_direct_infer declarations (template_universes Σ) valid_sort valid_instance raw_function [])).
 { eapply template_direct_infer_correct; eauto. constructor. }
 assert (sorted : typing Σ [] (arithmetic_binary_type key) (tSort Sort.type1)).
 { apply (arithmetic_binary_type_sorted view found). constructor. }
 destruct (direct_check_correct wfΣ hInj hNorm hComparison environment comparison
    [] raw_function _ (arithmetic_binary_type key) Sort.type1 sorted inferred)
  as [[checked|] [executed sound]].
 - destruct sound as [[f [typed erased]]].
   destruct (arithmetic_addition_equations_total f typed) as [result run].
   exists result. eapply direct_bind_some.
   + rewrite <- arithmetic_binary_type_erasure. exact executed.
   + rewrite <- erased. exact run.
 - exists None. apply direct_bind_none. rewrite <- arithmetic_binary_type_erasure. exact executed.
Qed.

End Correctness.
