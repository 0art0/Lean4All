(* Distributed under the terms of the MIT license. *)
(** The comparison proposal of the native weak head evaluator.  On a
    comparison at the registered natural number type, it validates the
    context and both sides, runs the fuelled evaluator with the native rule
    on both sides, and answers the equality of the two literals it reads.
    It declines in every other case.  The proposal is parametric in the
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
 TemplateDirectCheck TemplateNatArithmeticValidation TemplateNatArithmeticBackend
 TemplateNatCheckedNumeral TemplateCertifiedStrategy TemplateNatOracleRegistry.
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
   "[""Nat"",""shiftLeft""]@0"; "[""Nat"",""sub""]@0"].
Definition oracle_literal_shape (t : Ast.term) : bool :=
 match t with
 | Ast.tNat _ _ => true
 | Ast.tConstruct _ _ _ => true
 | Ast.tApp (Ast.tConstruct _ _ _) _ => true
 | Ast.tApp (Ast.tConst kn _) [_; Ast.tNat _ _; _] => String.eqb kn.2 "[""OfNat"",""ofNat""]@0"
 | Ast.tApp (Ast.tConst kn _) [_; _] => oracle_operation_name kn.2
 | _ => false end.
Definition oracle_work_shape (t : Ast.term) : bool :=
 match t with
 | Ast.tApp _ _ | Ast.tConst _ _ | Ast.tCase _ _ _ _ | Ast.tProj _ _ | Ast.tLetIn _ _ _ _ => true
 | _ => false end.
Definition oracle_trigger (lhs rhs : Ast.term) : bool :=
 (oracle_literal_shape lhs && oracle_work_shape rhs) ||
 (oracle_literal_shape rhs && oracle_work_shape lhs).

Definition oracle_keep ind flags (kn : kername) : bool :=
 match oracle_ops ind flags kn with Some _ => true | None => false end.

Definition oracle_eval declarations universes ind flags fuel :=
 evaluator declarations universes (oracle_keep ind flags)
   (nat_rule (oracle_ops ind flags) ind (oracle_boolean ind)) fuel.

(** Hooks for extraction, identities here: the registration is replayed for
    the same environment, and the evaluator calls of one comparison are
    made under the announcement of the rule in force
    (pipeline/oracle_memo.ml). *)
Definition oracle_registration_share (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison) (ind boolean : inductive)
  (registration : partial oracle_flags) : partial oracle_flags := registration.
Definition oracle_rule_scope {X} (ind : inductive) (flags : oracle_flags) (run : unit -> X) : X := run tt.

Definition oracle_compare declarations universes ind flags fuel context lhs rhs
  : option (option bool) :=
 oracle_rule_scope ind flags (fun _ =>
 let eval := oracle_eval declarations universes ind flags fuel in
 match eval_literal ind eval context lhs with
 | Some a =>
   match eval_literal ind eval context rhs with
   | Some b => Some (Some (NatLit.eqb a b))
   | None => None end
 | None => None end).

Definition oracle_proposal (validate : Ast.Env.context -> partial (option unit))
  declarations universes valid_sort valid_instance (fuel : nat)
  (q : template_split_request) : partial (option (template_split_response q)) :=
 match q as q return partial (option (template_split_response q)) with
 | split_compare context A s context' B r lhs rhs =>
   if arithmetic_context_same context context' && negb (Sort.is_sprop s) && negb (Sort.is_sprop r) &&
      eqb_template_term A B then
    match A with
    | Ast.tInd ind [] =>
      if oracle_trigger lhs rhs then
       match template_nat_literal_type declarations ind,
             template_boolean_literal_type declarations (oracle_boolean ind) with
       | Some _, Some _ =>
         direct_bind (validate context) (fun _ =>
         direct_bind (arithmetic_numeral_term_check declarations universes valid_sort valid_instance
            ind context lhs) (fun _ =>
         direct_bind (arithmetic_numeral_term_check declarations universes valid_sort valid_instance
            ind context rhs) (fun _ =>
         p_bind (oracle_registration_share declarations universes ind (oracle_boolean ind)
           (oracle_registration declarations universes valid_sort valid_instance
            ind (oracle_boolean ind))) (fun flags =>
          p_ret (oracle_compare declarations universes ind flags fuel context lhs rhs)))))
       | _, _ => p_ret None
       end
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
  (validate_total : forall raw, exists result, validate raw ↦ result).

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

Local Notation proposal := (oracle_proposal validate declarations (template_universes Σ)
  valid_sort valid_instance).

(** What an answer of the proposal carries: typed sources of both sides at
    the natural number type, each convertible to a literal. *)
Lemma oracle_proposal_inv fuel context A s context' B r lhs rhs result :
 proposal fuel (split_compare context A s context' B r lhs rhs) ↦ Some result ->
 exists Γ ind left right a b,
  ∥ wf_local Σ Γ × (Σ ⨾ Γ ⊢ left : tInd ind [] []) × (Σ ⨾ Γ ⊢ right : tInd ind [] []) ×
    convSpec0 typing Σ Γ left (tNat ind a) (tInd ind [] []) ×
    convSpec0 typing Σ Γ right (tNat ind b) (tInd ind [] []) ∥ /\
  (context = trans_local Γ) /\ (context' = trans_local Γ) /\ (A = Ast.tInd ind []) /\ (B = Ast.tInd ind []) /\
  (lhs = trans left) /\ (rhs = trans right) /\ (Sort.is_sprop s = false) /\ (Sort.is_sprop r = false) /\
  result = Some (NatLit.eqb a b).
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
 destruct (oracle_trigger lhs rhs);
  [|apply arithmetic_validation_return_inv in observed; discriminate observed].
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
 unfold oracle_registration_share in registered. unfold oracle_compare, oracle_rule_scope in observed.
 destruct (eval_literal ind _ context lhs) as [a|] eqn:left_literal; [|discriminate observed].
 destruct (eval_literal ind _ context rhs) as [b|] eqn:right_literal; [|discriminate observed].
 injection observed as <-.
 destruct (validated context context_checked) as [[Γ [local erased_context]]]. subst context.
 destruct (template_nat_literal_type_sound Σ wfΣ hNorm hInj declarations Γ ind (NatLit.of_N 0) nat_type
   translated local nat_checked) as [[typed_native _]].
 destruct (literal_typed_metadata Σ Γ (tNat ind (NatLit.of_N 0)) (tInd ind [] []) typed_native)
   as [md [[view found] member]].
 destruct ind as [key index]; cbn in member; subst index.
 destruct (template_boolean_literal_type_metadata _ _ _ translated bool_checked) as [[bmd [bfound bview]]].
 destruct (arithmetic_numeral_term_accepted wfΣ hInj hHeads hNorm hComparison translated
   valid_sort valid_instance sorts instances view found Γ lhs left_result local left_checked)
   as [[left [typed_left erased_left]]].
 destruct (arithmetic_numeral_term_accepted wfΣ hInj hHeads hNorm hComparison translated
   valid_sort valid_instance sorts instances view found Γ rhs right_result local right_checked)
   as [[right [typed_right erased_right]]].
 subst lhs rhs.
 pose proof (oracle_registration_sound wfΣ hInj hHeads hNorm hComparison translated view found
   bview bfound valid_sort valid_instance sorts instances flags registered) as ops_sound.
 pose proof (evaluator_sound wfΣ hInj hHeads hNorm translated (oracle_keep (mkInd key 0) flags) _
   (nat_rule_sound wfΣ hInj hHeads hNorm hComparison view found bview bfound _ ops_sound) fuel)
   as eval_sound.
 destruct (eval_literal_sound wfΣ hInj hHeads hNorm hComparison view found _ eval_sound Γ left a
   typed_left left_literal) as [converted_left].
 destruct (eval_literal_sound wfΣ hInj hHeads hNorm hComparison view found _ eval_sound Γ right b
   typed_right right_literal) as [converted_right].
 exists Γ, (mkInd key 0), left, right, a, b.
 split; [constructor; repeat split; assumption|]. repeat split; assumption || reflexivity.
Qed.

Theorem oracle_proposal_sound fuel :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ)) (proposal fuel).
Proof.
 intros q result observed. destruct q as [request|context A s context' B r lhs rhs|context context' lhs rhs];
  try (cbn [oracle_proposal] in observed; apply arithmetic_validation_return_inv in observed; discriminate observed).
 destruct (oracle_proposal_inv _ _ _ _ _ _ _ _ _ _ observed)
   as [Γ [ind [left [right [a [b [[[local [typed_left [typed_right [converted_left converted_right]]]]]
      [-> [-> [-> [-> [-> [-> [left_sort [right_sort ->]]]]]]]]]]]]]]].
 eapply (TemplateConversionTwoContextsRelevance.template_split_compare_relevance
   declarations (template_universes Σ) (backend := template_completed_backend declarations (template_universes Σ)))
     with (s := Sort.type1) (r := Sort.type1).
 + cbn. now rewrite left_sort.
 + cbn. now rewrite right_sort.
 + exact (oracle_literal_comparison Γ ind left right a b local typed_left typed_right
     converted_left converted_right).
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
   destruct (oracle_trigger lhs rhs); [|eexists; apply hasdef_ret].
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
   destruct (arithmetic_numeral_term_check_correct wfΣ hInj hHeads hNorm hComparison translated
     valid_sort valid_instance sorts instances view found Γ lhs local) as [[left_result|] [run_left _]].
   2: { exists None. eapply direct_bind_some; [exact run_context|]. now apply direct_bind_none. }
   destruct (arithmetic_numeral_term_check_correct wfΣ hInj hHeads hNorm hComparison translated
     valid_sort valid_instance sorts instances view found Γ rhs local) as [[right_result|] [run_right _]].
   2: { exists None. eapply direct_bind_some; [exact run_context|].
        eapply direct_bind_some; [exact run_left|]. now apply direct_bind_none. }
   destruct (oracle_registration_total wfΣ hInj hHeads hNorm hComparison translated view found
     bview bfound valid_sort valid_instance sorts instances) as [flags run_flags].
   eexists. eapply direct_bind_some; [exact run_context|].
   eapply direct_bind_some; [exact run_left|]. eapply direct_bind_some; [exact run_right|].
   unfold oracle_registration_share. eapply hasdef_bind; [exact run_flags|]. apply hasdef_ret. }
 destruct runs as [result [defined result_value]]. exact defined.
Qed.

End Correctness.
