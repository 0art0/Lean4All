(* Distributed under the terms of the MIT license. *)
(** Four open constructor cases validate Boolean equality/order implementations.
    Every check uses the frozen reference runner. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree PCUICNatBoolean
 PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICNatArithmetic.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.Template Require Import AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateNatLiteralInference TemplateNatBooleanType.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
 TemplateDirectCheck TemplateConversionSplitTotality TemplateNatArithmeticValidation TemplateNatBooleanFunction.
From Partial Require Import Util Partial.
Local Open Scope type_scope.

Definition arithmetic_raw_boolean ind (value : bool) := Ast.tConstruct ind (if value then 1 else 0) [].
Definition arithmetic_raw_boolean_first ind boundary :=
 match boundary with boolean_zz | boolean_zs => Ast.tNat ind (NatLit.of_N 0)
 | _ => Ast.mkApps (Ast.tConstruct ind 1 []) [Ast.tRel 1] end.
Definition arithmetic_raw_boolean_second ind boundary :=
 match boundary with boolean_zz | boolean_sz => Ast.tNat ind (NatLit.of_N 0)
 | _ => Ast.mkApps (Ast.tConstruct ind 1 []) [Ast.tRel 0] end.
Definition arithmetic_boolean_raw_left ind function boundary :=
 arithmetic_raw_call function (arithmetic_raw_boolean_first ind boundary) (arithmetic_raw_boolean_second ind boundary).
Definition arithmetic_boolean_raw_right boolean operation function boundary :=
 match boundary with boolean_ss => arithmetic_raw_call function (Ast.tRel 1) (Ast.tRel 0)
 | _ => arithmetic_raw_boolean boolean (arithmetic_boolean_boundary_value operation boundary) end.
Definition arithmetic_boolean_equation_check declarations universes ind boolean operation function boundary :=
 isconv_template_split declarations universes (arithmetic_raw_context ind) (Ast.tInd boolean []) Sort.type1
  (arithmetic_boolean_raw_left ind function boundary) (arithmetic_boolean_raw_right boolean operation function boundary).
Fixpoint arithmetic_boolean_check_list declarations universes ind boolean operation function boundaries :=
 match boundaries with
 | [] => p_ret (Some tt)
 | boundary :: rest => p_bind
   (arithmetic_boolean_equation_check declarations universes ind boolean operation function boundary)
   (fun result => match result with Some true =>
     arithmetic_boolean_check_list declarations universes ind boolean operation function rest
    | _ => p_ret None end)
 end.
Definition arithmetic_boolean_boundaries := [boolean_zz;boolean_zs;boolean_sz;boolean_ss].
Definition arithmetic_validate_boolean declarations universes valid_sort valid_instance ind boolean operation function :=
 match template_nat_literal_type declarations ind,template_boolean_literal_type declarations boolean with
 | Some _,Some _ => direct_bind
   (arithmetic_boolean_function_check declarations universes valid_sort valid_instance ind boolean function)
   (fun _ => arithmetic_boolean_check_list declarations universes ind boolean operation function arithmetic_boolean_boundaries)
 | _,_ => p_ret None
 end.

Lemma arithmetic_boolean_call_erasure key boolean function a b :
 trans (arithmetic_boolean_call key boolean function a b) = arithmetic_raw_call (trans function) (trans a) (trans b).
Proof.
 unfold arithmetic_boolean_call,arithmetic_apply,arithmetic_raw_call.
 cbn [trans]. rewrite AstUtils.mkApps_app. reflexivity.
Qed.
Lemma arithmetic_boolean_equation_erasure key boolean operation function boundary :
 trans (arithmetic_boolean_open_left key boolean function boundary) =
  arithmetic_boolean_raw_left (mkInd key 0) (trans function) boundary /\
 trans (arithmetic_boolean_open_right key boolean operation function boundary) =
  arithmetic_boolean_raw_right (mkInd boolean 0) operation (trans function) boundary.
Proof.
 destruct boundary;split;
 unfold arithmetic_boolean_open_left,arithmetic_boolean_open_right,
  arithmetic_boolean_raw_left,arithmetic_boolean_raw_right;
 rewrite ?arithmetic_boolean_call_erasure;reflexivity.
Qed.
Lemma arithmetic_boolean_list_checked declarations universes ind boolean operation function boundaries :
 arithmetic_boolean_check_list declarations universes ind boolean operation function boundaries ↦ Some tt ->
 forall boundary, In boundary boundaries ->
 arithmetic_boolean_equation_check declarations universes ind boolean operation function boundary ↦ Some true.
Proof.
 induction boundaries as [|head tail ih];intros observed boundary present;[contradiction|].
 cbn [arithmetic_boolean_check_list] in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[flag|] [checked rest]];
  [destruct flag|];try (apply arithmetic_validation_return_inv in rest;discriminate).
 destruct present as [<-|present];[exact checked|now apply ih].
Qed.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 {key md boolean bmd} (view : literal_nat_rule_view key md)
 (found : lookup_env Σ.1 key = Some (InductiveDecl md))
 (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)).

Lemma arithmetic_boolean_endpoint_typing operation function boundary :
 typing Σ [] function (arithmetic_boolean_binary_type key boolean) ->
 typing Σ (arithmetic_two_context key) (arithmetic_boolean_open_left key boolean function boundary) (literal_nat_type boolean) *
 typing Σ (arithmetic_two_context key) (arithmetic_boolean_open_right key boolean operation function boundary) (literal_nat_type boolean).
Proof.
 intros typed. pose proof (arithmetic_two_context_wf view found) as local.
 pose proof (arithmetic_boolean_closed_function wfΣ _ _ typed local) as here.
 pose proof (arithmetic_two_first view found) as first.
 pose proof (arithmetic_two_second view found) as second.
 split.
 - unfold arithmetic_boolean_open_left. apply (arithmetic_boolean_call_typing view found bview bfound);[exact here| |].
   + destruct boundary;cbn [arithmetic_boolean_first];
     first [now apply type_Nat with (view := view)|
       exact (literal_rule_next_typing wfΣ _ _ _ view _ local found first)].
   + destruct boundary;cbn [arithmetic_boolean_second];
     first [now apply type_Nat with (view := view)|
       exact (literal_rule_next_typing wfΣ _ _ _ view _ local found second)].
 - destruct boundary;cbn [arithmetic_boolean_open_right];
   first [exact (arithmetic_boolean_typing bview bfound _ _ local)|
    exact (arithmetic_boolean_call_typing view found bview bfound _ _ _ _ here first second)].
Qed.
Lemma arithmetic_boolean_equation_sound operation function boundary :
 typing Σ [] function (arithmetic_boolean_binary_type key boolean) ->
 arithmetic_boolean_equation_check declarations (template_universes Σ) (mkInd key 0) (mkInd boolean 0)
  operation (trans function) boundary ↦ Some true ->
 ∥ convSpec0 typing Σ (arithmetic_two_context key)
   (arithmetic_boolean_open_left key boolean function boundary)
   (arithmetic_boolean_open_right key boolean operation function boundary) (literal_nat_type boolean) ∥.
Proof.
 intros typed observed. destruct (arithmetic_boolean_endpoint_typing operation function boundary typed) as [left right].
 pose proof (arithmetic_boolean_type_typing bview bfound _ (typing_wf_local left)) as sorted.
 destruct (isconv_template_split_total wfΣ hInj hHeads hNorm hComparison translated
  (sq left) (sq right) (sq sorted)) as [answer [execution agrees]].
 destruct (arithmetic_boolean_equation_erasure key boolean operation function boundary) as [le re].
 unfold arithmetic_boolean_equation_check in observed.
 rewrite <- (arithmetic_context_erasure key), <- le, <- re in observed.
 change (isconv_template_split declarations (template_universes Σ)
  (trans_local (arithmetic_two_context key)) (trans (literal_nat_type boolean)) Sort.type1
  (trans (arithmetic_boolean_open_left key boolean function boundary))
  (trans (arithmetic_boolean_open_right key boolean operation function boundary)) ↦ Some true) in observed.
 pose proof (direct_hasdef_unique _ _ _ execution observed) as same.
 injection same as accepted;exact (proj1 agrees accepted).
Qed.
Lemma arithmetic_boolean_equation_total operation function boundary :
 typing Σ [] function (arithmetic_boolean_binary_type key boolean) -> exists answer,
 arithmetic_boolean_equation_check declarations (template_universes Σ) (mkInd key 0) (mkInd boolean 0)
  operation (trans function) boundary ↦ Some answer.
Proof.
 intros typed. destruct (arithmetic_boolean_endpoint_typing operation function boundary typed) as [left right].
 pose proof (arithmetic_boolean_type_typing bview bfound _ (typing_wf_local left)) as sorted.
 destruct (isconv_template_split_total wfΣ hInj hHeads hNorm hComparison translated
  (sq left) (sq right) (sq sorted)) as [answer [execution agrees]].
 exists answer. unfold arithmetic_boolean_equation_check.
 destruct (arithmetic_boolean_equation_erasure key boolean operation function boundary) as [le re].
 rewrite <- (arithmetic_context_erasure key), <- le, <- re;exact execution.
Qed.
Lemma arithmetic_boolean_list_total operation function boundaries :
 typing Σ [] function (arithmetic_boolean_binary_type key boolean) -> exists result,
 arithmetic_boolean_check_list declarations (template_universes Σ) (mkInd key 0) (mkInd boolean 0)
  operation (trans function) boundaries ↦ result.
Proof.
 intros typed;induction boundaries as [|head tail [result ih]].
 - exists (Some tt);apply hasdef_ret.
 - destruct (arithmetic_boolean_equation_total operation function head typed) as [[|] checked].
   + exists result;cbn [arithmetic_boolean_check_list];eapply hasdef_bind;[exact checked|exact ih].
   + exists None;cbn [arithmetic_boolean_check_list];eapply hasdef_bind;[exact checked|apply hasdef_ret].
Qed.
Lemma arithmetic_boolean_equations_sound operation function :
 typing Σ [] function (arithmetic_boolean_binary_type key boolean) ->
 arithmetic_boolean_check_list declarations (template_universes Σ) (mkInd key 0) (mkInd boolean 0)
  operation (trans function) arithmetic_boolean_boundaries ↦ Some tt ->
 ∥ arithmetic_open_boolean_equations (Σ := Σ) (key := key) (boolean := boolean) operation function ∥.
Proof.
 intros typed observed.
 assert (cases : forall boundary, ∥ convSpec0 typing Σ (arithmetic_two_context key)
   (arithmetic_boolean_open_left key boolean function boundary)
   (arithmetic_boolean_open_right key boolean operation function boundary) (literal_nat_type boolean) ∥).
 { intro boundary;apply arithmetic_boolean_equation_sound;[exact typed|].
   eapply arithmetic_boolean_list_checked;[exact observed|destruct boundary;cbn;auto]. }
 destruct (cases boolean_zz) as [zz],(cases boolean_zs) as [zs],
  (cases boolean_sz) as [sz],(cases boolean_ss) as [ss].
 apply sq;constructor;intros boundary;destruct boundary;assumption.
Qed.

Context (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).
Theorem arithmetic_boolean_validation_sound operation raw_function :
 arithmetic_validate_boolean declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) operation raw_function ↦ Some tt ->
 ∥ ∑ function, (typing Σ [] function (arithmetic_boolean_binary_type key boolean) * (trans function = raw_function)) *
  arithmetic_open_boolean_equations (Σ := Σ) (key := key) (boolean := boolean) operation function ∥.
Proof.
 intros observed;unfold arithmetic_validate_boolean in observed.
 destruct template_nat_literal_type;[|apply arithmetic_validation_return_inv in observed;discriminate].
 destruct template_boolean_literal_type;[|apply arithmetic_validation_return_inv in observed;discriminate].
 unfold direct_bind in observed.
 destruct (arithmetic_validation_bind_inv _ _ _ observed) as [[checked|] [function_run equations]];
  [|apply arithmetic_validation_return_inv in equations;discriminate].
 destruct checked.
 destruct (arithmetic_boolean_function_check_correct wfΣ hInj hHeads hNorm hComparison
  translated view found bview bfound valid_sort valid_instance sorts instances raw_function)
  as [result [execution sound]].
 pose proof (direct_hasdef_unique _ _ _ execution function_run) as same;subst result.
 destruct sound as [[function [typed erased]]].
 rewrite <- erased in equations.
 destruct (arithmetic_boolean_equations_sound operation function typed equations) as [laws].
 apply sq;exists function;exact ((typed,erased),laws).
Qed.
Lemma arithmetic_boolean_validation_total operation raw_function : exists result,
 arithmetic_validate_boolean declarations (template_universes Σ) valid_sort valid_instance
  (mkInd key 0) (mkInd boolean 0) operation raw_function ↦ result.
Proof.
 destruct (arithmetic_boolean_function_check_correct wfΣ hInj hHeads hNorm hComparison
  translated view found bview bfound valid_sort valid_instance sorts instances raw_function)
  as [[checked|] [execution sound]].
 - destruct checked;destruct sound as [[function [typed erased]]].
   destruct (arithmetic_boolean_list_total operation function arithmetic_boolean_boundaries typed) as [result run].
   exists result;unfold arithmetic_validate_boolean.
   rewrite (template_nat_literal_type_complete Σ declarations [] (mkInd key 0) (NatLit.of_N 0)
    (literal_nat_type key) translated (type_Nat Σ [] key (NatLit.of_N 0) md view localenv_nil found)).
   rewrite (template_boolean_literal_type_complete _ _ _ _ bview translated bfound).
   eapply direct_bind_some;[exact execution|];rewrite <- erased;exact run.
 - exists None;unfold arithmetic_validate_boolean.
   rewrite (template_nat_literal_type_complete Σ declarations [] (mkInd key 0) (NatLit.of_N 0)
    (literal_nat_type key) translated (type_Nat Σ [] key (NatLit.of_N 0) md view localenv_nil found)).
   rewrite (template_boolean_literal_type_complete _ _ _ _ bview translated bfound).
   now apply direct_bind_none.
Qed.
End Correctness.
