(* Distributed under the terms of the MIT license. *)
(** The comparison proposal of the native weak head evaluator.  On a
    comparison at the registered natural number type, it validates the
    context and both sides, runs the fuelled evaluator with the native rule
    on both sides, and answers the equality of the two literals it reads.
    At the registered Boolean type it answers the equality of the two
    constructors it reads.  It declines in every other case.  The proposal is parametric in the
    context validator so that the staged checker can supply its own. *)
From MetaRocq.Utils Require Import utils PartialFixpoint CertifiedShortcut.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.Common Require NatLit.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICPrimitiveFree PCUICNatLiteralShape PCUICNatLiteralSyntax PCUICNatLiteralTyping
 PCUICNatLiteralInversion PCUICNatLiteralInjectivity PCUICAnnotatedCumulTyping PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality
 TemplateNatBooleanType TemplateNatLiteralInference.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionOrigins TemplateConversionSplitNeutrals TemplateConversionSplitTotality
 TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectConversionModel TemplateNatBooleanFrameValidation TemplateNatArithmeticValidation TemplateNatArithmeticBackend
 TemplateNatCheckedNumeral TemplateNatArithmeticEvaluator TemplateCertifiedStrategy TemplateNatOracleRegistry
 TemplateNatLocalBooleanHeadProposal.
From MetaRocq.PCUIC Require Import PCUICNatBoolean PCUICNatBooleanInjectivity.
From MetaRocq.UntypedSafeChecker Require Import OracleWhnfStatement OracleWhnfEvaluator OracleNatSpine OracleNatRule.
From Partial Require Import Partial Util PFix.
Local Open Scope type_scope.

Definition oracle_boolean (ind : inductive) : inductive :=
 mkInd (ind.(inductive_mind).1, "[""Bool""]@0") 0.

(** The trigger: one side is a literal shape or a call of an arithmetic
    operation, the other one is a computation. *)
Definition oracle_operation_name (name : string) : bool :=
 existsb (String.eqb name)
  ["[""Nat"",""add""]@0"; "[""Nat"",""mul""]@0"; "[""Nat"",""pow""]@0";
   "[""Nat"",""shiftLeft""]@0"; "[""Nat"",""sub""]@0";
   "[""Nat"",""div""]@0"; "[""Nat"",""mod""]@0"; "[""Nat"",""shiftRight""]@0"].
Definition oracle_literal_shape (t : Ast.term) : bool :=
 match t with
 | Ast.tNat _ _ => true
 | Ast.tConstruct ind _ args => String.eqb ind.(inductive_mind).2 "[""Nat""]@0" ||
     (String.eqb ind.(inductive_mind).2 "[""Bool""]@0" && match args with [] => true | _ => false end)
 | Ast.tApp (Ast.tConstruct ind _ _) _ => String.eqb ind.(inductive_mind).2 "[""Nat""]@0"
 | Ast.tApp (Ast.tConst kn _ as function) [carrier; Ast.tNat ind _; _] =>
   String.eqb kn.2 "[""OfNat"",""ofNat""]@0" ||
   (match carrier with Ast.tInd other [] => eq_inductive ind other | _ => false end &&
    arithmetic_numeral_hint function)
 | Ast.tApp (Ast.tConst kn _) [_; _] => oracle_operation_name kn.2
 | _ => false end.
Definition oracle_work_shape (t : Ast.term) : bool :=
 match t with
 | Ast.tApp _ _ | Ast.tConst _ _ | Ast.tCase _ _ _ _ | Ast.tProj _ _ | Ast.tLetIn _ _ _ _ => true
 | _ => false end.
(** A pair of word operations can expose remainders inside explicit Fin
    constructors. Probe the projected values together before lazy delta
    expands the modulus. Merely recognizing a projection is too broad:
    validating an unrelated constructor proof can be expensive. *)
Definition oracle_fin_remainder (t : Ast.term) : option inductive :=
 match t with
 | Ast.tProj _ (Ast.tApp (Ast.tConstruct i _ _)
      (_ :: Ast.tApp (Ast.tConst k _) _ :: _)) =>
    if String.eqb i.(inductive_mind).2 "[""Fin""]@0" &&
       String.eqb k.2 "[""HMod"",""hMod""]@0" then Some i else None
 | _ => None end.

Definition oracle_fin_pair (lhs rhs : Ast.term) : option inductive :=
 match oracle_fin_remainder lhs, oracle_fin_remainder rhs with
 | Some i, Some j => if eq_inductive i j then Some i else None
 | _, _ => None end.

Definition oracle_trigger (lhs rhs : Ast.term) : bool :=
 (oracle_literal_shape lhs && oracle_work_shape rhs) ||
 (oracle_literal_shape rhs && oracle_work_shape lhs).

(** A known carrier permits checking two projections directly. Do not
    use this test for literal-based nomination, which needs a literal
    from which to read the family. *)
Definition oracle_proposal_trigger (lhs rhs : Ast.term) : bool :=
 oracle_trigger lhs rhs ||
 match oracle_fin_pair lhs rhs with Some _ => true | None => false end.

Definition oracle_keep ind flags (kn : kername) : bool :=
 match oracle_ops ind flags kn with Some _ => true | None => false end.

Definition oracle_eval declarations universes ind flags fuel :=
 evaluator declarations universes (oracle_keep ind flags)
   (nat_rule (oracle_ops ind flags) ind (oracle_boolean ind) fuel) fuel.

(** Hooks for extraction, identities here: the registration is replayed for
    the same environment, and the evaluator calls of one comparison are
    made under the announcement of the rule in force
    (pipeline/oracle_memo.ml). *)
Definition oracle_registration_share (_ : Sort.t -> bool) (_ : universes_decl -> Instance.t -> bool)
  (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison) (ind boolean : inductive)
  (registration : partial oracle_flags) : partial oracle_flags := registration.
Definition oracle_rule_scope {X} (ind : inductive) (flags : oracle_flags) (run : unit -> X) : X := run tt.

Definition oracle_compare declarations universes ind flags fuel context lhs rhs
  : option (option bool) :=
 oracle_rule_scope ind flags (fun _ =>
 let eval := oracle_eval declarations universes ind flags fuel in
 match eval_literal ind fuel eval context lhs with
 | Some a =>
   match eval_literal ind fuel eval context rhs with
   | Some b => Some (Some (NatLit.eqb a b))
   | None => None end
 | None => None end).

Definition oracle_natural (ind : inductive) : inductive :=
 mkInd (ind.(inductive_mind).1, "[""Nat""]@0") 0.

Definition read_boolean (boolean : inductive) (w : Ast.term) : option bool :=
 match w with
 | Ast.tConstruct i k [] =>
   if eqb i boolean then
    match k with 0 => Some false | 1 => Some true | _ => None end
   else None
 | _ => None end.
Definition eval_boolean boolean (eval : Ast.Env.context -> Ast.term -> option Ast.term) Γ a : option bool :=
 match eval Γ a with Some w => read_boolean boolean w | None => None end.

Definition oracle_compare_boolean declarations universes ind flags fuel context lhs rhs
  : option (option bool) :=
 oracle_rule_scope ind flags (fun _ =>
 let eval := oracle_eval declarations universes ind flags fuel in
 match eval_boolean (oracle_boolean ind) eval context lhs with
 | Some a =>
   match eval_boolean (oracle_boolean ind) eval context rhs with
   | Some b => Some (Some (Bool.eqb a b))
   | None => None end
 | None => None end).

(** One run at the natural number type [ind] ([boolean = false]) or at its
    Boolean companion ([boolean = true]). *)
Definition oracle_run (validate : Ast.Env.context -> partial (option unit))
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  declarations universes valid_sort valid_instance (fuel : nat) (boolean : bool)
  (ind : inductive) context lhs rhs : partial (option (option bool)) :=
 let family := if boolean then oracle_boolean ind else ind in
 match template_nat_literal_type declarations ind,
       template_boolean_literal_type declarations (oracle_boolean ind) with
 | Some _, Some _ =>
   direct_bind (validate context) (fun _ =>
   direct_bind (arithmetic_guarded_term_check declarations universes valid_sort valid_instance
      guard family context lhs) (fun _ =>
   direct_bind (arithmetic_guarded_term_check declarations universes valid_sort valid_instance
      guard family context rhs) (fun _ =>
   p_bind (oracle_registration_share valid_sort valid_instance declarations universes ind (oracle_boolean ind)
     (oracle_registration declarations universes valid_sort valid_instance
      ind (oracle_boolean ind))) (fun flags =>
    p_ret (if boolean then oracle_compare_boolean declarations universes ind flags fuel context lhs rhs
           else oracle_compare declarations universes ind flags fuel context lhs rhs)))))
 | _, _ => p_ret None
 end.

Definition oracle_proposal (validate : Ast.Env.context -> partial (option unit))
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  declarations universes valid_sort valid_instance (fuel : nat)
  (q : template_split_request) : partial (option (template_split_response q)) :=
 match q as q return partial (option (template_split_response q)) with
 | split_compare context A s context' B r lhs rhs =>
   if arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) &&
      eqb_template_term A B then
    match A with
    | Ast.tInd ind [] =>
      if oracle_proposal_trigger lhs rhs then
       if eqb ind (oracle_boolean (oracle_natural ind)) then
        oracle_run validate guard declarations universes valid_sort valid_instance fuel true
          (oracle_natural ind) context lhs rhs
       else
        oracle_run validate guard declarations universes valid_sort valid_instance fuel false
          ind context lhs rhs
      else p_ret None
    | _ => p_ret None
    end
   else p_ret None
 | _ => p_ret None
 end.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (declarations : Ast.Env.global_declarations)
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (valid_sort : Sort.t -> bool) (valid_instance : _ -> _ -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (instances : forall uctx u, valid_instance uctx u = true <->
    consistent_instance_ext Σ uctx u)
  (validate : Ast.Env.context -> partial (option unit))
  (validated : forall raw, validate raw ↦ Some tt ->
    ∥ ∑ Γ, wf_local Σ Γ * (trans_local Γ = raw) ∥)
  (validate_total : forall raw, exists result, validate raw ↦ result)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (guard_valid : direct_recursive_guard_spec (Σ := Σ) guard).

(** The typed source check at the Boolean companion. *)
Lemma oracle_guarded_boolean_check_correct boolean bmd
 (view : literal_block_view LiteralBool boolean bmd)
 (found : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)) Γ raw :
 wf_local Σ Γ ->
 exists answer, arithmetic_guarded_term_check declarations (template_universes Σ)
  valid_sort valid_instance guard (mkInd boolean 0) (trans_local Γ) raw ↦ answer /\
 match answer with None => True | Some _ =>
  ∥ ∑ source, (Σ ⨾ Γ ⊢ source : literal_nat_type boolean) * (trans source = raw) ∥ end.
Proof.
 intro local. unfold arithmetic_guarded_term_check.
 change (Ast.tInd (mkInd boolean 0) []) with (trans (literal_nat_type boolean)).
 pose proof (completed_direct_environment_contract wfΣ declarations translated) as environment.
 pose proof (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated) as comparison.
 eapply direct_check_correct with (Γ := Γ) (A := literal_nat_type boolean) (s := Sort.type1); eauto.
 - exact (arithmetic_boolean_type_typing view found Γ local).
 - eapply arithmetic_guarded_frame_infer_correct; eauto.
Qed.

(** Two typed terms convertible to literals compare as the literals do. *)
Lemma oracle_literal_comparison Γ ind left right a b :
 wf_local Σ Γ ->
 Σ ⨾ Γ ⊢ left : tInd ind [] [] -> Σ ⨾ Γ ⊢ right : tInd ind [] [] ->
 convSpec0 typing Σ Γ left (tNat ind a) (tInd ind [] []) ->
 convSpec0 typing Σ Γ right (tNat ind b) (tInd ind [] []) ->
 graph (TemplateSplit.step declarations (template_universes Σ))
   (split_compare (trans_local Γ) (Ast.tInd ind []) Sort.type1 (trans_local Γ) (Ast.tInd ind []) Sort.type1
      (trans left) (trans right)) (Some (NatLit.eqb a b)).
Proof.
 intros local typed_left typed_right converted_left converted_right.
 pose proof (conv_typing wfΣ _ _ _ _ converted_left).2 as typed_native.
 destruct (literal_typed_metadata Σ Γ (tNat ind a) (tInd ind [] []) typed_native)
   as [md [[view found] member]].
 destruct ind as [key index]; cbn in member; subst index.
 pose proof (literal_rule_type_typing Γ key md view local found) as sorted.
 pose (problem := {| PCUICSafeConversionView.problem_context := Γ; PCUICSafeConversionView.problem_left := left; PCUICSafeConversionView.problem_right := right;
   PCUICSafeConversionView.problem_type := tInd (mkInd key 0) [] []; PCUICSafeConversionView.problem_sort := Sort.type1;
   PCUICSafeConversionView.problem_kind := CompareValue; PCUICSafeConversionView.problem_left_typed := sq typed_left;
   PCUICSafeConversionView.problem_right_typed := sq typed_right; PCUICSafeConversionView.problem_type_sorted := sq sorted |}).
 destruct (template_split_value_total wfΣ hInj hHeads hNorm hComparison translated
    (origin_own_request problem) eq_refl) as [answer [execution agreement]].
 change (answer = true <-> ∥ convSpec0 typing Σ Γ left right (literal_nat_type key) ∥) in agreement.
 assert (numeric : (∥ convSpec0 typing Σ Γ left right (literal_nat_type key) ∥) <-> a = b).
 { split.
   - intros [converted]. eapply (literal_conversion_injective wfΣ hNorm hInj hHeads).
     eapply conv_Trans; [exact (typing_closed_context typed_left)| |].
     + now apply conv_Sym.
     + eapply conv_Trans; [exact (typing_closed_context typed_left)|exact converted|exact converted_right].
   - intros same; subst b. apply sq.
     eapply conv_Trans; [exact (typing_closed_context typed_left)|exact converted_left|].
     now apply conv_Sym. }
 assert (answer_equal : answer = NatLit.eqb a b).
 { apply Bool.eq_true_iff_eq. rewrite agreement, numeric. symmetry. apply NatLit.eqb_eq. }
 change (graph (TemplateSplit.step declarations (template_universes Σ))
  (split_compare (trans_local Γ) (trans (tInd (mkInd key 0) [] [])) Sort.type1
   (trans_local Γ) (trans (tInd (mkInd key 0) [] [])) Sort.type1 (trans left) (trans right)) (Some answer)) in execution.
 rewrite answer_equal in execution. exact execution.
Qed.

Lemma read_boolean_inv boolean w v : read_boolean (mkInd boolean 0) w = Some v ->
 w = trans (arithmetic_boolean boolean v).
Proof.
 unfold read_boolean. intro h.
 repeat match type of h with
 | context [match ?x with _ => _ end] => destruct x eqn:?; try discriminate h
 end;
 match goal with e : eqb ?i _ = true |- _ => apply (@eqb_eq inductive _ i) in e; subst i end;
 injection h as <-; reflexivity.
Qed.

Lemma eval_boolean_sound {boolean bmd} (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)) eval :
 eval_sound (Σ := Σ) eval -> forall Γ a0 v,
 Σ ⨾ Γ ⊢ a0 : literal_nat_type boolean ->
 eval_boolean (mkInd boolean 0) eval (trans_local Γ) (trans a0) = Some v ->
 ∥ Σ ⨾ Γ ⊢ a0 ≡ arithmetic_boolean boolean v : literal_nat_type boolean ∥.
Proof.
 intros sound Γ a0 v typed evaluated. unfold eval_boolean in evaluated.
 destruct (eval (trans_local Γ) (trans a0)) as [w|] eqn:answer; [|discriminate].
 pose proof (local := typing_wf_local typed).
 pose proof (sorted := arithmetic_boolean_type_typing bview bfound Γ local).
 destruct (proj1 (sound (trans_local Γ) (trans a0)) Γ a0 _ _ eq_refl eq_refl typed sorted eq_refl w answer)
   as [[t0 [e conversion]]].
 pose proof (typed0 := (conv_typing wfΣ _ _ _ _ conversion).2).
 pose proof (closed := typing_closed_context (wfΣ := wfΣ) typed).
 pose proof (canonical := arithmetic_boolean_typing bview bfound Γ v local).
 apply read_boolean_inv in evaluated.
 destruct (coherent wfΣ hInj hHeads hNorm hComparison Γ t0 (arithmetic_boolean boolean v) _
   ltac:(rewrite e; exact evaluated) typed0 canonical) as [same].
 constructor. exact (conv_Trans _ _ _ _ _ _ _ closed conversion same).
Qed.

(** Two typed terms convertible to Boolean constructors compare as the
    constructors do. *)
Lemma oracle_boolean_comparison {boolean bmd} (bview : literal_block_view LiteralBool boolean bmd)
 (bfound : lookup_env Σ.1 boolean = Some (InductiveDecl bmd)) Γ left right a b :
 wf_local Σ Γ ->
 Σ ⨾ Γ ⊢ left : literal_nat_type boolean -> Σ ⨾ Γ ⊢ right : literal_nat_type boolean ->
 convSpec0 typing Σ Γ left (arithmetic_boolean boolean a) (literal_nat_type boolean) ->
 convSpec0 typing Σ Γ right (arithmetic_boolean boolean b) (literal_nat_type boolean) ->
 graph (TemplateSplit.step declarations (template_universes Σ))
   (split_compare (trans_local Γ) (trans (literal_nat_type boolean)) Sort.type1
      (trans_local Γ) (trans (literal_nat_type boolean)) Sort.type1
      (trans left) (trans right)) (Some (Bool.eqb a b)).
Proof.
 intros local typed_left typed_right converted_left converted_right.
 pose proof (arithmetic_boolean_type_typing bview bfound Γ local) as sorted.
 pose (problem := {| PCUICSafeConversionView.problem_context := Γ; PCUICSafeConversionView.problem_left := left; PCUICSafeConversionView.problem_right := right;
   PCUICSafeConversionView.problem_type := literal_nat_type boolean; PCUICSafeConversionView.problem_sort := Sort.type1;
   PCUICSafeConversionView.problem_kind := CompareValue; PCUICSafeConversionView.problem_left_typed := sq typed_left;
   PCUICSafeConversionView.problem_right_typed := sq typed_right; PCUICSafeConversionView.problem_type_sorted := sq sorted |}).
 destruct (template_split_value_total wfΣ hInj hHeads hNorm hComparison translated
    (origin_own_request problem) eq_refl) as [answer [execution agreement]].
 change (answer = true <-> ∥ convSpec0 typing Σ Γ left right (literal_nat_type boolean) ∥) in agreement.
 assert (numeric : (∥ convSpec0 typing Σ Γ left right (literal_nat_type boolean) ∥) <-> a = b).
 { split.
   - intros [converted]. eapply (arithmetic_boolean_injective wfΣ hNorm hInj bview bfound).
     eapply conv_Trans; [exact (typing_closed_context typed_left)| |].
     + now apply conv_Sym.
     + eapply conv_Trans; [exact (typing_closed_context typed_left)|exact converted|exact converted_right].
   - intros same; subst b. apply sq.
     eapply conv_Trans; [exact (typing_closed_context typed_left)|exact converted_left|].
     now apply conv_Sym. }
 assert (answer_equal : answer = Bool.eqb a b).
 { apply Bool.eq_true_iff_eq. rewrite agreement, numeric. symmetry. apply Bool.eqb_true_iff. }
 rewrite <- answer_equal. exact execution.
Qed.

Local Abbreviation run := (oracle_run validate guard declarations (template_universes Σ)
  valid_sort valid_instance).
Local Abbreviation proposal := (oracle_proposal validate guard declarations (template_universes Σ)
  valid_sort valid_instance).

(** What an answer carries: typed sources of both sides at one type, and
    the reference graph of their comparison. *)
Definition oracle_answer_evidence context (family : Ast.term) lhs rhs (result : option bool) : Prop :=
 exists Γ T left right answer,
  ∥ wf_local Σ Γ × (Σ ⨾ Γ ⊢ left : T) × (Σ ⨾ Γ ⊢ right : T) × (Σ ⨾ Γ ⊢ T : tSort Sort.type1) ∥ /\
  graph (TemplateSplit.step declarations (template_universes Σ))
   (split_compare (trans_local Γ) (trans T) Sort.type1 (trans_local Γ) (trans T) Sort.type1
      (trans left) (trans right)) (Some answer) /\
  (context = trans_local Γ) /\ (family = trans T) /\
  (lhs = trans left) /\ (rhs = trans right) /\ result = Some answer.

Lemma oracle_run_inv fuel boolean ind context lhs rhs result :
 run fuel boolean ind context lhs rhs ↦ Some result ->
 oracle_answer_evidence context (Ast.tInd (if boolean then oracle_boolean ind else ind) []) lhs rhs result.
Proof.
 intros observed. unfold oracle_run in observed.
 destruct (template_nat_literal_type declarations ind) as [nat_type|] eqn:nat_checked;
  [|apply arithmetic_validation_return_inv in observed; discriminate observed].
 destruct (template_boolean_literal_type declarations (oracle_boolean ind)) as [bool_type|] eqn:bool_checked;
  [|apply arithmetic_validation_return_inv in observed; discriminate observed].
 apply arithmetic_validation_bind_inv in observed.
 destruct observed as [[checked|] [context_checked observed]];
  [destruct checked|apply arithmetic_validation_return_inv in observed; discriminate observed].
 apply arithmetic_validation_bind_inv in observed.
 destruct observed as [[left_result|] [left_checked observed]];
  [|apply arithmetic_validation_return_inv in observed; discriminate observed].
 apply arithmetic_validation_bind_inv in observed.
 destruct observed as [[right_result|] [right_checked observed]];
  [|apply arithmetic_validation_return_inv in observed; discriminate observed].
 apply arithmetic_validation_bind_inv in observed.
 destruct observed as [flags [registered observed]].
 apply arithmetic_validation_return_inv in observed.
 unfold oracle_registration_share in registered.
 destruct (validated context context_checked) as [[Γ [local erased_context]]]. subst context.
 destruct (template_nat_literal_type_sound Σ wfΣ hNorm hInj declarations Γ ind (NatLit.of_N 0) nat_type
   translated local nat_checked) as [[typed_native _]].
 destruct (literal_typed_metadata Σ Γ (tNat ind (NatLit.of_N 0)) (tInd ind [] []) typed_native)
   as [md [[view found] member]].
 destruct ind as [key index]; cbn in member; subst index.
 destruct (template_boolean_literal_type_metadata _ _ _ translated bool_checked) as [[bmd [bfound bview]]].
 pose proof (oracle_registration_sound wfΣ hInj hHeads hNorm hComparison translated view found
   bview bfound valid_sort valid_instance sorts instances flags registered) as ops_sound.
 pose proof (evaluator_sound wfΣ hInj hHeads hNorm translated (oracle_keep (mkInd key 0) flags) _
   (nat_rule_sound wfΣ hInj hHeads hNorm hComparison view found bview bfound _ fuel ops_sound) fuel)
   as eval_sound.
 destruct boolean.
 - unfold oracle_compare_boolean, oracle_rule_scope in observed.
   destruct (eval_boolean _ _ (trans_local Γ) lhs) as [a|] eqn:left_literal; [|discriminate observed].
   destruct (eval_boolean _ _ (trans_local Γ) rhs) as [b|] eqn:right_literal; [|discriminate observed].
   injection observed as <-.
   destruct (oracle_guarded_boolean_check_correct _ bmd bview bfound Γ lhs local) as [left_answer [left_run left_source]].
   pose proof (direct_hasdef_unique _ _ _ left_run left_checked) as ->.
   destruct left_source as [[left [typed_left erased_left]]].
   destruct (oracle_guarded_boolean_check_correct _ bmd bview bfound Γ rhs local) as [right_answer [right_run right_source]].
   pose proof (direct_hasdef_unique _ _ _ right_run right_checked) as ->.
   destruct right_source as [[right [typed_right erased_right]]].
   subst lhs rhs.
   destruct (eval_boolean_sound bview bfound _ eval_sound Γ left a typed_left left_literal) as [converted_left].
   destruct (eval_boolean_sound bview bfound _ eval_sound Γ right b typed_right right_literal) as [converted_right].
   exists Γ, (literal_nat_type (key.1, "[""Bool""]@0"%bs)), left, right, (Bool.eqb a b).
   split; [constructor; repeat split; try assumption;
     exact (arithmetic_boolean_type_typing bview bfound Γ local)|].
   split; [exact (oracle_boolean_comparison bview bfound Γ left right a b local typed_left typed_right
     converted_left converted_right)|].
   repeat split; reflexivity.
 - unfold oracle_compare, oracle_rule_scope in observed.
   destruct (eval_literal _ _ _ (trans_local Γ) lhs) as [a|] eqn:left_literal; [|discriminate observed].
   destruct (eval_literal _ _ _ (trans_local Γ) rhs) as [b|] eqn:right_literal; [|discriminate observed].
   injection observed as <-.
   destruct (arithmetic_guarded_term_accepted wfΣ hInj hHeads hNorm hComparison translated
     valid_sort valid_instance sorts instances view found guard guard_valid Γ lhs left_result local left_checked)
     as [[left [typed_left erased_left]]].
   destruct (arithmetic_guarded_term_accepted wfΣ hInj hHeads hNorm hComparison translated
     valid_sort valid_instance sorts instances view found guard guard_valid Γ rhs right_result local right_checked)
     as [[right [typed_right erased_right]]].
   subst lhs rhs.
   destruct (eval_literal_sound wfΣ hInj hHeads hNorm hComparison view found _ eval_sound fuel Γ left a
     typed_left left_literal) as [converted_left].
   destruct (eval_literal_sound wfΣ hInj hHeads hNorm hComparison view found _ eval_sound fuel Γ right b
     typed_right right_literal) as [converted_right].
   exists Γ, (literal_nat_type key), left, right, (NatLit.eqb a b).
   split; [constructor; repeat split; try assumption;
     exact (literal_rule_type_typing Γ key md view local found)|].
   split; [exact (oracle_literal_comparison Γ (mkInd key 0) left right a b local typed_left typed_right
     converted_left converted_right)|].
   repeat split; reflexivity.
Qed.

Lemma oracle_proposal_inv fuel context A s context' B r lhs rhs result :
 proposal fuel (split_compare context A s context' B r lhs rhs) ↦ Some result ->
 oracle_answer_evidence context A lhs rhs result /\ context' = context /\ B = A /\
 Sort.is_sprop s = false /\ Sort.is_sprop r = false.
Proof.
 intros observed. cbn [oracle_proposal] in observed.
 destruct (arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) &&
     eqb_template_term A B) eqn:eligible;
   [|apply arithmetic_validation_return_inv in observed; discriminate observed].
 apply andb_true_iff in eligible as [eligible same_type].
 apply andb_true_iff in eligible as [eligible right_sort].
 apply andb_true_iff in eligible as [same_context left_sort].
 apply arithmetic_context_same_sound in same_context. subst context'.
 apply negb_true_iff in left_sort; apply negb_true_iff in right_sort.
 destruct (eqb_template_term_spec A B) as [types|different]; [subst B|discriminate same_type].
 destruct A; try (apply arithmetic_validation_return_inv in observed; discriminate observed).
 destruct u as [|level rest]; [|apply arithmetic_validation_return_inv in observed; discriminate observed].
 destruct (oracle_proposal_trigger lhs rhs);
  [|apply arithmetic_validation_return_inv in observed; discriminate observed].
 repeat split; try assumption.
 destruct (eqb_spec ind (oracle_boolean (oracle_natural ind))) as [family|].
 - apply oracle_run_inv in observed. rewrite <- family in observed. exact observed.
 - exact (oracle_run_inv _ _ _ _ _ _ _ observed).
Qed.

Theorem oracle_proposal_sound fuel :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ)) (proposal fuel).
Proof.
 intros q result observed. destruct q as [request|context A s context' B r lhs rhs|context context' lhs rhs];
  try (cbn [oracle_proposal] in observed; apply arithmetic_validation_return_inv in observed; discriminate observed).
 destruct (oracle_proposal_inv _ _ _ _ _ _ _ _ _ _ observed)
   as [[Γ [T [left [right [answer [[[local [typed_left [typed_right sorted]]]]
      [execution [-> [-> [-> [-> ->]]]]]]]]]]] [-> [-> [left_sort right_sort]]]].
 eapply (TemplateConversionTwoContextsRelevance.template_split_compare_relevance
   declarations (template_universes Σ) (backend := template_completed_backend declarations (template_universes Σ)))
     with (s := Sort.type1) (r := Sort.type1).
 + cbn. now rewrite left_sort.
 + cbn. now rewrite right_sort.
 + exact execution.
Qed.

Lemma oracle_run_total fuel boolean ind context lhs rhs :
 exists result, run fuel boolean ind context lhs rhs ↦ result.
Proof.
 unfold oracle_run.
 destruct (template_nat_literal_type declarations ind) as [nat_type|] eqn:nat_checked;
  [|eexists; apply hasdef_ret].
 destruct (template_boolean_literal_type declarations (oracle_boolean ind)) as [bool_type|] eqn:bool_checked;
  [|eexists; apply hasdef_ret].
 destruct (validate_total context) as [[[]|] run_context].
 2: { exists None. now apply direct_bind_none. }
 destruct (validated context run_context) as [[Γ [local erased_context]]]. subst context.
 destruct (template_nat_literal_type_sound Σ wfΣ hNorm hInj declarations Γ ind (NatLit.of_N 0) nat_type
   translated local nat_checked) as [[typed_native _]].
 destruct (literal_typed_metadata Σ Γ (tNat ind (NatLit.of_N 0)) (tInd ind [] []) typed_native)
   as [md [[view found] member]].
 destruct ind as [key index]; cbn in member; subst index.
 destruct (template_boolean_literal_type_metadata _ _ _ translated bool_checked) as [[bmd [bfound bview]]].
 destruct (oracle_registration_total wfΣ hInj hHeads hNorm hComparison translated view found
   bview bfound valid_sort valid_instance sorts instances) as [flags run_flags].
 assert (checks : forall raw, exists answer,
   arithmetic_guarded_term_check declarations (template_universes Σ) valid_sort valid_instance
     guard (if boolean then oracle_boolean (mkInd key 0) else mkInd key 0) (trans_local Γ) raw ↦ answer).
 { intro raw. destruct boolean.
   - destruct (oracle_guarded_boolean_check_correct _ bmd bview bfound Γ raw local) as [answer [ran _]].
     exists answer. exact ran.
   - destruct (arithmetic_guarded_term_check_correct wfΣ hInj hHeads hNorm hComparison translated
       valid_sort valid_instance sorts instances view found guard guard_valid Γ raw local) as [answer [ran _]].
     exists answer. exact ran. }
 destruct (checks lhs) as [[left_result|] run_left].
 2: { exists None. eapply direct_bind_some; [exact run_context|]. now apply direct_bind_none. }
 destruct (checks rhs) as [[right_result|] run_right].
 2: { exists None. eapply direct_bind_some; [exact run_context|].
      eapply direct_bind_some; [exact run_left|]. now apply direct_bind_none. }
 eexists. eapply direct_bind_some; [exact run_context|].
 eapply direct_bind_some; [exact run_left|]. eapply direct_bind_some; [exact run_right|].
 unfold oracle_registration_share. eapply hasdef_bind; [exact run_flags|]. apply hasdef_ret.
Qed.

Theorem oracle_proposal_total fuel : proposal_total (proposal fuel).
Proof.
 intros q. assert (runs : exists result, proposal fuel q ↦ result).
 { destruct q as [request|context A s context' B r lhs rhs|context context' lhs rhs];
   cbn [oracle_proposal]; try (eexists; apply hasdef_ret).
   destruct (arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) && eqb_template_term A B);
    [|eexists; apply hasdef_ret].
   destruct A; try (eexists; apply hasdef_ret).
   destruct u as [|level rest]; [|eexists; apply hasdef_ret].
   destruct (oracle_proposal_trigger lhs rhs); [|eexists; apply hasdef_ret].
   destruct (eqb ind (oracle_boolean (oracle_natural ind))); apply oracle_run_total. }
 destruct runs as [result [defined result_value]]. exact defined.
Qed.

End Correctness.
