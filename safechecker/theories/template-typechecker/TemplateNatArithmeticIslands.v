(* Distributed under the terms of the MIT license. *)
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
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations PCUICSafeConversionView TemplateConversion TemplateConversionPartial
 TemplateConversionTwoContexts TemplateConversionOrigins TemplateConversionSplitNeutrals TemplateConversionSplitTotality
 TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectConversionModel TemplateNatBooleanFrameValidation TemplateNatArithmeticValidation TemplateNatArithmeticBackend
 TemplateNatCheckedNumeral TemplateNatArithmeticEvaluator TemplateCertifiedStrategy TemplateNatOracleRegistry
 TemplateNatLocalBooleanHeadProposal.
From MetaRocq.PCUIC Require Import PCUICNatBoolean PCUICNatBooleanInjectivity.
From MetaRocq.UntypedSafeChecker Require Import OracleWhnfStatement OracleWhnfEvaluator OracleNatSpine OracleNatRule.
From Partial Require Import Partial Util PFix.
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateNatOracleProposal TemplateNatBooleanHead TemplateNatZeroHead TemplateConversionHeadRanks.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComplete.

From MetaRocq.PCUIC.Conversion Require Import PCUICConstructorObserver PCUICNormalComparisonSteps PCUICNormalSound.
From Equations.Prop Require Import DepElim.
From MetaRocq.SafeChecker Require Import TemplateNatCheckedHoles TemplateNatCheckedIslandAtom.
From MetaRocq.SafeChecker Require Import TemplateConversionVerdicts.

(** Candidate syntax is advisory.  The checked-hole library independently
    verifies atom correspondence, reconstruction and the surrounding body. *)
Definition islands_atom_check declarations universes valid_sort valid_instance raw :=
 match arithmetic_reify raw with
 | Some expression => arithmetic_evaluate declarations universes valid_sort valid_instance expression
 | None => p_ret None end.

Fixpoint islands_abstract atom k (raw : Ast.term) : Ast.term :=
 if eqb_template_term raw atom then Ast.tRel k else
 match raw with
 | Ast.tEvar id args => Ast.tEvar id (map (islands_abstract atom k) args)
 | Ast.tLambda na A body => Ast.tLambda na (islands_abstract atom k A) (islands_abstract atom (S k) body)
 | Ast.tProd na A body => Ast.tProd na (islands_abstract atom k A) (islands_abstract atom (S k) body)
 | Ast.tLetIn na value A body => Ast.tLetIn na (islands_abstract atom k value)
    (islands_abstract atom k A) (islands_abstract atom (S k) body)
 | Ast.tApp f args => Ast.tApp (islands_abstract atom k f) (map (islands_abstract atom k) args)
 | Ast.tCast value kind A => Ast.tCast (islands_abstract atom k value) kind (islands_abstract atom k A)
 | Ast.tCase ci p value branches =>
    Ast.tCase ci (Ast.map_predicate id (islands_abstract atom k)
      (islands_abstract atom ((#|p.(Ast.pcontext)| + k)%nat)) p)
      (islands_abstract atom k value)
      (Ast.map_branches_k (islands_abstract atom) k branches)
 | Ast.tProj p value => Ast.tProj p (islands_abstract atom k value)
 | Ast.tFix defs index => Ast.tFix
    (map (TemplateBasicAst.map_def (islands_abstract atom k) (islands_abstract atom ((#|defs| + k)%nat))) defs) index
 | Ast.tCoFix defs index => Ast.tCoFix
    (map (TemplateBasicAst.map_def (islands_abstract atom k) (islands_abstract atom ((#|defs| + k)%nat))) defs) index
 | Ast.tArray u values default A => Ast.tArray u (map (islands_abstract atom k) values)
    (islands_abstract atom k default) (islands_abstract atom k A)
 | other => other end.
Definition islands_make_body raw atom := islands_abstract atom 0 (Ast.lift 1 0 raw).
Definition islands_children (raw : Ast.term) : list Ast.term :=
 match raw with
 | Ast.tApp f args => f :: args
 | Ast.tLambda _ A body | Ast.tProd _ A body => [A;body]
 | Ast.tLetIn _ value A body => [value;A;body]
 | Ast.tCast value _ A => [value;A]
 | Ast.tCase _ p value branches => value :: p.(Ast.preturn) ::
     p.(Ast.pparams) ++ option_default id p.(Ast.pinvert) [] ++ map Ast.bbody branches
 | Ast.tProj _ value => [value]
 | Ast.tFix defs _ | Ast.tCoFix defs _ => concat (map (fun d => [d.(TemplateBasicAst.dtype);d.(TemplateBasicAst.dbody)]) defs)
 | Ast.tArray _ values default A => default :: A :: values
 | Ast.tEvar _ args => args
 | _ => [] end.
Definition islands_atom_hint raw :=
 (match raw with Ast.tApp (Ast.tProj _ _) _ => true | _ => false end) || arithmetic_addition_hint raw || arithmetic_multiplication_hint raw ||
 arithmetic_power_hint raw || arithmetic_subtraction_hint raw ||
 match arithmetic_scalar_numeral raw with Some _ => true | None => false end.
Fixpoint islands_candidates (budget : nat) (pending seen atoms : list Ast.term) :=
 match budget,pending with
 | S budget, raw :: rest =>
   if existsb (eqb_template_term raw) seen then islands_candidates budget rest seen atoms else
   let atoms := if Ast.closedn 0 raw && islands_atom_hint raw then raw :: atoms else atoms in
   islands_candidates budget (islands_children raw ++ rest) (raw :: seen) atoms
 | _,_ => atoms end.

Definition islands_insert_number value values :=
 if existsb (NatLit.eqb value) values || Nat.leb 64 (length values) then values else values ++ [value].
Local Abbreviation islands_candidate_budget := (Init.Nat.of_num_uint 16384%uint).
Local Abbreviation islands_fold_budget := (Init.Nat.of_num_uint 512%uint).

Definition islands_number_guesses lhs rhs : list NatLit.natlit :=
 fold_left (fun values raw => match arithmetic_scalar_numeral raw with
 | None => values
 | Some (_,value) =>
   let values := islands_insert_number value values in
   let values := match NatLit.pred_view value with Some previous => islands_insert_number previous values | None => values end in
   islands_insert_number (NatLit.succ value) values end)
 (rev (islands_candidates islands_candidate_budget [rhs] [] []) ++ rev (islands_candidates islands_candidate_budget [lhs] [] []))
 [NatLit.of_N 0; NatLit.of_N 1].
(** Filter out non-Nat nominations before spending the fold budget. A hole
    only needs certified closed arithmetic; exact-source/head recovery belongs
    to the separately proved comparison proposal, never this traversal. *)
Definition islands_fold_candidates nat raw :=
 firstn islands_fold_budget (filter (fun atom => match atom with Ast.tNat _ _ => false
   | _ => island_atom_worth_trying nat atom end)
   (rev (islands_candidates islands_candidate_budget [raw] [] []))).
Definition islands_normalize declarations universes valid_sort valid_instance guard nat target context
 (guesses : list NatLit.natlit) raw :=
 generic_hole_fold (islands_atom_check declarations universes valid_sort valid_instance)
   declarations universes valid_sort valid_instance guard nat target context islands_make_body
   (islands_fold_candidates nat raw) raw.

Definition islands_evaluate (evaluate : Ast.Env.context -> Ast.term -> option Ast.term) context raw :=
 match evaluate context raw with Some result => result | None => raw end.

From MetaRocq.SafeChecker Require Import TemplateNatResidualEvaluator.
(** Reuse the established evaluator and completed-answer sharing. The caller
    supplies its existing work budget; proof elaboration keeps it symbolic. *)
Definition islands_residual_eval declarations universes nat flags (fuel : Datatypes.nat) :=
 oracle_eval declarations universes nat flags fuel.
(** Both normalized operands have already been independently checked and
    related to the originals. Exact erased syntax can be compared before
    asking the reference machine to expose either positive data head. *)
Definition islands_compare_normalized {declarations universes} (reference : template_split_driver declarations universes) context carrier sort left right :=
 if eqb_template_term left right then p_ret (Some true) else
 reference.(template_split_execute)
   (split_compare context carrier sort context carrier sort left right).

From MetaRocq.SafeChecker Require Import TemplateLNSameHeadShortcut.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversionSoundness.

(** A reflected linear combination may multiply a word-sized coefficient
    inside a constructor field. Compare the fields with the registered
    arithmetic evaluator before exposing unary natural-number recursion. *)
Definition islands_linear_poly raw :=
 match raw with
 | Ast.tApp (Ast.tConstruct ind _ _) _ =>
   if String.eqb ind.(inductive_mind).2 "[""Int"",""Internal"",""Linear"",""Poly""]@0"%bs
   then Some ind else None
 | _ => None end.

Definition islands_word_fields (target : inductive) :=
 String.eqb target.(inductive_mind).2 "[""Int"",""Internal"",""Linear"",""Poly""]@0"%bs ||
 String.eqb target.(inductive_mind).2 "[""Int""]@0"%bs.

Definition islands_checked_compare declarations universes
 (reference : template_split_driver declarations universes)
 valid_sort valid_instance guard (validate : Ast.Env.context -> partial (option unit))
 (fuel : nat) nat target context lhs rhs : partial (option bool) :=
 match template_nat_literal_type declarations nat,
   template_boolean_literal_type declarations (oracle_boolean nat) with
 | Some _, Some _ => direct_bind (validate context) (fun _ =>
   let infer := arithmetic_guarded_frame_infer declarations universes valid_sort valid_instance guard in
   direct_bind (@direct_sort declarations universes (template_completed_backend declarations universes)
     context (infer (Ast.tInd target []) context)) (fun sort =>
   if Sort.is_sprop sort then p_ret None else
   direct_bind (arithmetic_guarded_term_check declarations universes valid_sort valid_instance guard target context lhs) (fun _ =>
   direct_bind (arithmetic_guarded_term_check declarations universes valid_sort valid_instance guard target context rhs) (fun _ =>
   p_bind (oracle_registration_share valid_sort valid_instance declarations universes nat (oracle_boolean nat)
     (oracle_registration declarations universes valid_sort valid_instance nat (oracle_boolean nat))) (fun flags =>
   let evaluate := fun context term => oracle_rule_scope nat flags
      (fun _ => islands_residual_eval declarations universes nat flags fuel context term) in
   if islands_word_fields target then
     let eval := oracle_eval declarations universes nat flags fuel in
     p_ret (if oracle_rule_scope nat flags (fun _ =>
       TemplateLNSameHeadShortcut.same_head_compare declarations universes
         eval eval 64 context lhs rhs) then Some true else None)
   else
   let guesses := islands_number_guesses (islands_evaluate evaluate context lhs) (islands_evaluate evaluate context rhs) in
   p_bind (islands_normalize declarations universes valid_sort valid_instance guard nat target context guesses
     (islands_evaluate evaluate context lhs)) (fun left =>
   p_bind (islands_normalize declarations universes valid_sort valid_instance guard nat target context guesses
     (islands_evaluate evaluate context rhs)) (fun right =>
   p_bind (islands_compare_normalized reference context (Ast.tInd target []) sort left right)
   (fun answer => p_ret (match answer with Some true => Some true | _ => None end)))))))))
 | _,_ => p_ret None end.



(** Names below nominate an independently checked carrier; they are not laws.
    Limit this extra work to the machine-word certificates that need it. *)
Definition islands_int_ind raw : option inductive :=
 match raw with
 | Ast.tInd ind [] => if String.eqb (snd ind.(inductive_mind)) "[""Int""]@0"%bs then Some ind else None
 | _ => None end.
Fixpoint islands_find_int (arguments : list Ast.term) : option inductive :=
 match arguments with [] => None | head :: rest =>
 match islands_int_ind head with Some ind => Some ind | None => islands_find_int rest end end.
Definition islands_int_family raw : option inductive :=
 let '(head,args) := AstUtils.decompose_app raw in
 match head with
 | Ast.tConstruct ind _ [] => islands_int_ind (Ast.tInd ind [])
 | Ast.tConst key [] =>
   if String.eqb (snd key) "[""Lean"",""Omega"",""LinearCombo"",""eval""]@0"%bs ||
      String.prefix "[""Int"","%bs (snd key) then
     Some (mkInd (fst key,"[""Int""]@0"%bs) 0)
   else if String.prefix "[""OfNat"",""ofNat""]@"%bs (snd key) ||
           String.prefix "[""HAdd"",""hAdd""]@"%bs (snd key) ||
           String.prefix "[""HSub"",""hSub""]@"%bs (snd key) ||
           String.prefix "[""HMul"",""hMul""]@"%bs (snd key) then
     islands_find_int (firstn 3 args)
   else None
 | _ => None end.
Definition islands_machine_context (context : Ast.Env.context) : bool :=
 existsb (fun declaration => match fst (AstUtils.decompose_app declaration.(TemplateBasicAst.decl_type)) with
   | Ast.tInd ind [] => String.eqb (snd ind.(inductive_mind)) "[""USize""]@0"%bs
   | _ => false end) context.
Definition islands_probe_family context lhs rhs : option inductive :=
 let eligible ind := if islands_machine_context context then
   if eqb_template_term lhs rhs then None else Some ind else None in
 match islands_linear_poly lhs, islands_linear_poly rhs with
 | Some ind, _ | _, Some ind => eligible ind
 | _, _ => match islands_int_family lhs with
 | Some ind => eligible ind
 | None => match islands_int_family rhs with
    | Some ind => eligible ind
    | None => None end end end.
Definition islands_frontend declarations universes reference valid_sort valid_instance guard validate fuel
 (fallback : Ast.Env.context -> Ast.term -> Ast.term -> partial (option bool)) context lhs rhs :=
 match islands_probe_family context lhs rhs with
 | None => fallback context lhs rhs
 | Some target => p_bind
   (islands_checked_compare declarations universes reference valid_sort valid_instance guard validate fuel
      (mkInd (fst target.(inductive_mind),"[""Nat""]@0"%bs) 0) target context lhs rhs)
   (fun result => match result with Some true => p_ret (Some true) | _ => fallback context lhs rhs end)
 end.

Lemma islands_bind_correct {X Y} (p : partial X) (k : X -> partial Y) (R : Y -> Prop) x :
 p ↦ x -> (exists y, k x ↦ y /\ R y) -> exists y, p_bind p k ↦ y /\ R y.
Proof. intros computed [y [run property]]. exists y. split; [eapply hasdef_bind; eassumption|assumption]. Qed.
Lemma islands_direct_bind_correct {X Y} (p : partial (option X))
 (k : X -> partial (option Y)) (R : option Y -> Prop) x :
 p ↦ Some x -> (exists y, k x ↦ y /\ R y) -> exists y, direct_bind p k ↦ y /\ R y.
Proof. intros computed [y [run property]]. exists y. split; [eapply direct_bind_some; eassumption|assumption]. Qed.
Section Agreement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (Σ : global_env_ext).
Definition islands_agreement context lhs rhs (answer : option bool) : Prop :=
 answer = Some true -> ∥ ∑ Γ left right T sort,
   wf_local Σ Γ * (trans_local Γ = context) * (Σ ⨾ Γ ⊢ T : tSort sort) *
   (Sort.is_sprop sort = false) * (Σ ⨾ Γ ⊢ left : T) * (Σ ⨾ Γ ⊢ right : T) *
   (trans left = lhs) * (trans right = rhs) * (Σ ⨾ Γ ⊢ left ≡ right : T) ∥.
End Agreement.

Section AtomCorrectness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).
Lemma islands_atom_check_sound raw ind value :
 islands_atom_check declarations (template_universes Σ) valid_sort valid_instance raw ↦ Some (ind,value) ->
 arithmetic_value_correct (Σ := Σ) (arithmetic_size_literal raw) ind value.
Proof.
 unfold islands_atom_check. destruct (arithmetic_reify raw) as [expression|] eqn:reified.
 - intro evaluated. destruct (arithmetic_evaluate_sound wfΣ hInj hHeads hNorm hComparison
    declarations translated valid_sort valid_instance sorts instances expression ind value evaluated)
    as [[source [[typed erased] converted]]].
   apply sq. exists source. split; [split; [exact typed|]|exact converted].
   cbn [arithmetic_expression_raw]. now rewrite <- (arithmetic_reify_exact _ _ reified).
 - intro impossible. apply arithmetic_validation_return_inv in impossible. discriminate.
Qed.
Lemma islands_atom_check_total raw :
 exists result, islands_atom_check declarations (template_universes Σ) valid_sort valid_instance raw ↦ result.
Proof.
 unfold islands_atom_check. destruct arithmetic_reify as [expression|].
 - apply arithmetic_evaluate_total; assumption.
 - exists None. apply hasdef_ret.
Qed.

Context (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
 (guard_valid : direct_recursive_guard_spec (Σ := Σ) guard).
Lemma islands_normalize_correct (nat_key : kername) Γ T s target guesses raw source :
 wf_local Σ Γ -> Σ ⨾ Γ ⊢ T : tSort s -> trans T = Ast.tInd target [] ->
 Σ ⨾ Γ ⊢ source : T -> trans source = raw ->
 exists result, islands_normalize declarations (template_universes Σ) valid_sort valid_instance guard
   (mkInd nat_key 0) target (trans_local Γ) guesses raw ↦ result /\
 ∥ ∑ destination, (Σ ⨾ Γ ⊢ destination : T) *
   (Σ ⨾ Γ ⊢ source ≡ destination : T) * (trans destination = result) ∥.
Proof.
 intros local sorted erased_type typed erased.
 unfold islands_normalize.
 assert (ready : exists result, generic_hole_fold
   (islands_atom_check declarations (template_universes Σ) valid_sort valid_instance)
   declarations (template_universes Σ) valid_sort valid_instance guard (mkInd nat_key 0) target
   (trans_local Γ) islands_make_body (islands_fold_candidates (mkInd nat_key 0) raw) raw ↦ result).
 { eapply generic_hole_fold_total; eauto using islands_atom_check_sound, islands_atom_check_total. }
 destruct ready as [result computed]. exists result. split; [exact computed|].
 eapply generic_hole_fold_sound; eauto using islands_atom_check_sound, islands_atom_check_total.
Qed.


Lemma islands_guarded_check_correct Γ T s target raw :
 wf_local Σ Γ -> Σ ⨾ Γ ⊢ T : tSort s -> trans T = Ast.tInd target [] ->
 exists result, arithmetic_guarded_term_check declarations (template_universes Σ)
   valid_sort valid_instance guard target (trans_local Γ) raw ↦ result /\
 match result with None => True | Some _ =>
   ∥ ∑ source, (Σ ⨾ Γ ⊢ source : T) * (trans source = raw) ∥ end.
Proof.
 intros local sorted erased.
 unfold arithmetic_guarded_term_check.
 pose proof (environment := completed_direct_environment_contract wfΣ declarations translated).
 pose proof (comparison := completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated).
 pose proof (inferred := arithmetic_guarded_frame_infer_correct wfΣ hInj hHeads hNorm hComparison
   translated valid_sort valid_instance sorts instances guard guard_valid Γ raw local).
 pose proof (checked := direct_check_correct wfΣ hInj hNorm hComparison environment comparison
   Γ raw _ T s sorted inferred).
 rewrite erased in checked. exact checked.
Qed.
Lemma islands_evaluate_correct evaluate Γ source T s raw :
 eval_sound (Σ := Σ) evaluate -> Σ ⨾ Γ ⊢ source : T -> Σ ⨾ Γ ⊢ T : tSort s ->
 Sort.is_sprop s = false -> trans source = raw ->
 ∥ ∑ result, (Σ ⨾ Γ ⊢ result : T) * (Σ ⨾ Γ ⊢ source ≡ result : T) *
   (trans result = islands_evaluate evaluate (trans_local Γ) raw) ∥.
Proof.
 intros sound typed sorted relevant erased. subst raw.
 unfold islands_evaluate. destruct (evaluate (trans_local Γ) (trans source)) as [head|] eqn:observed.
 - pose proof (sound (trans_local Γ) (trans source)) as [agrees _].
   rewrite observed in agrees.
   pose proof (whnf_sound_reaches wfΣ _ _ _ _ _ _ agrees typed sorted relevant eq_refl) as reached.
   destruct (reached T typed) as [[destination [erased conversion]]].
   apply sq. exists destination. repeat split; try assumption.
   exact (conv_typing wfΣ _ _ _ _ conversion).2.
 - apply sq. exists source. repeat split; try reflexivity; try assumption.
   now apply conv_Refl.
Qed.


Context (reference : template_split_backend declarations (template_universes Σ))
 (body_agrees : reference.(template_split_body) = TemplateSplit.step declarations (template_universes Σ)).
Lemma islands_reference_values Γ left right T sort :
 Σ ⨾ Γ ⊢ left : T -> Σ ⨾ Γ ⊢ right : T -> Σ ⨾ Γ ⊢ T : tSort sort ->
 exists answer, reference.(template_split_execute)
  (split_compare (trans_local Γ) (trans T) sort (trans_local Γ) (trans T) sort (trans left) (trans right))
  ↦ Some answer /\ (answer = true <-> ∥ Σ ⨾ Γ ⊢ left ≡ right : T ∥).
Proof.
 intros tl tr sorted.
 pose (problem := {| problem_context := Γ; problem_left := left; problem_right := right;
  problem_type := T; problem_sort := sort; problem_kind := CompareValue;
  problem_left_typed := sq tl; problem_right_typed := sq tr; problem_type_sorted := sq sorted |}).
 destruct (template_split_value_total wfΣ hInj hHeads hNorm hComparison translated
   (origin_own_request problem) eq_refl) as [answer [computed agreement]].
 exists answer. split; [|exact agreement].
 apply template_split_graph_execute. rewrite body_agrees. exact computed.
Qed.
Lemma islands_normalized_values Γ left right T sort :
 Σ ⨾ Γ ⊢ left : T -> Σ ⨾ Γ ⊢ right : T -> Σ ⨾ Γ ⊢ T : tSort sort ->
 exists answer, islands_compare_normalized reference (trans_local Γ) (trans T) sort
   (trans left) (trans right) ↦ Some answer /\
   (answer = true <-> ∥ Σ ⨾ Γ ⊢ left ≡ right : T ∥).
Proof.
 intros tl tr sorted. unfold islands_compare_normalized.
 destruct (eqb_template_term_spec (trans left) (trans right)) as [same|different].
 - exists true. split; [apply hasdef_ret|]. split; [intros _|intros _; reflexivity].
   exact (TemplateConversionErasureCoherence.template_erasure_structural_coherence wfΣ
     hInj hHeads hNorm hComparison same tl tr (PCUICConversionChain.chain_nil _ _ _)).
 - now apply islands_reference_values.
Qed.
Context (validate : Ast.Env.context -> partial (option unit))
 (validated : forall raw, validate raw ↦ Some tt ->
   ∥ ∑ Γ, wf_local Σ Γ * (trans_local Γ = raw) ∥)
 (validate_total : forall raw, exists result, validate raw ↦ result).
Lemma islands_checked_compare_correct fuel nat target context lhs rhs :
 exists result, islands_checked_compare declarations (template_universes Σ) reference
   valid_sort valid_instance guard validate fuel nat target context lhs rhs ↦ result /\
   islands_agreement Σ context lhs rhs result.
Proof.
 unfold islands_checked_compare.
 destruct (template_nat_literal_type declarations nat) as [nat_type|] eqn:nat_checked;
  [|exists None; split; [apply hasdef_ret|discriminate]].
 destruct (template_boolean_literal_type declarations (oracle_boolean nat)) as [bool_type|] eqn:bool_checked;
  [|exists None; split; [apply hasdef_ret|discriminate]].
 destruct (validate_total context) as [[[]|] computed].
 2: { exists None. split; [now apply direct_bind_none|discriminate]. }
 eapply islands_direct_bind_correct; [exact computed|].
 destruct (validated context computed) as [[Γ [local erased_context]]]. subst context.
 cbn zeta.
 pose proof (environment := completed_direct_environment_contract wfΣ declarations translated).
 pose proof (comparison := completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison declarations translated).
 pose proof (inferred := arithmetic_guarded_frame_infer_correct wfΣ hInj hHeads hNorm hComparison
   translated valid_sort valid_instance sorts instances guard guard_valid Γ (Ast.tInd target []) local).
 destruct (direct_sort_correct wfΣ hInj hNorm hComparison environment comparison Γ _ _ inferred)
   as [[sort|] [sorted_run sorted_correct]].
 2: { exists None. split; [now apply direct_bind_none|discriminate]. }
 eapply islands_direct_bind_correct; [exact sorted_run|].
 destruct (Sort.is_sprop sort) eqn:relevant.
 { exists None. split; [apply hasdef_ret|discriminate]. }
 destruct sorted_correct as [[T [sorted erased_T]]].
 destruct (islands_guarded_check_correct Γ T sort target lhs local sorted erased_T)
   as [[[]|] [left_checked left_correct]].
 2: { exists None. split; [now apply direct_bind_none|discriminate]. }
 eapply islands_direct_bind_correct; [exact left_checked|].
 destruct (islands_guarded_check_correct Γ T sort target rhs local sorted erased_T)
   as [[[]|] [right_checked right_correct]].
 2: { exists None. split; [now apply direct_bind_none|discriminate]. }
 eapply islands_direct_bind_correct; [exact right_checked|].
 destruct left_correct as [[left [typed_left erased_left]]].
 destruct right_correct as [[right [typed_right erased_right]]].
 destruct (template_nat_literal_type_sound Σ wfΣ hNorm hInj declarations Γ nat (NatLit.of_N 0) nat_type
   translated local nat_checked) as [[typed_native _]].
 destruct (literal_typed_metadata Σ Γ (tNat nat (NatLit.of_N 0)) (tInd nat [] []) typed_native)
   as [md [[view found] member]].
 destruct nat as [key index]; cbn in member; subst index.
 destruct (template_boolean_literal_type_metadata _ _ _ translated bool_checked) as [[bmd [bfound bview]]].
 destruct (oracle_registration_total wfΣ hInj hHeads hNorm hComparison translated view found
   bview bfound valid_sort valid_instance sorts instances) as [flags registered].
 unfold oracle_registration_share. eapply islands_bind_correct; [exact registered|].
 pose proof (ops_sound := oracle_registration_sound wfΣ hInj hHeads hNorm hComparison translated view found
   bview bfound valid_sort valid_instance sorts instances flags registered).
 pose proof (sound := evaluator_sound wfΣ hInj hHeads hNorm translated (oracle_keep (mkInd key 0) flags) _
   (nat_rule_sound wfΣ hInj hHeads hNorm hComparison view found bview bfound _ fuel ops_sound) fuel).
 cbn zeta. unfold oracle_rule_scope.
 destruct (islands_word_fields target).
 { destruct (TemplateLNSameHeadShortcut.same_head_compare _ _ _ _ _ _ _ _) eqn:compared.
   2: { exists None. split; [apply hasdef_ret|discriminate]. }
   exists (Some true). split; [apply hasdef_ret|].
   intro accepted.
   pose proof (converted := TemplateLNSameHeadShortcut.same_head_compare_sound
     wfΣ hInj hHeads hNorm hComparison translated _ sound _ sound 64 _ _ _
     compared eq_refl Γ left right eq_refl (eq_sym erased_left) (eq_sym erased_right)).
   destruct (untyped_convertible_conversion wfΣ hInj hHeads hNorm hComparison
     converted typed_left typed_right (PCUICConversionChain.chain_nil _ _ _)) as [joined].
   apply sq. exists Γ, left, right, T, sort. repeat split; try assumption; try reflexivity. }
 destruct (islands_evaluate_correct _ Γ left T sort lhs sound typed_left sorted relevant erased_left)
   as [[left0 [[typed_left0 converted_left0] erased_left0]]].
 destruct (islands_evaluate_correct _ Γ right T sort rhs sound typed_right sorted relevant erased_right)
   as [[right0 [[typed_right0 converted_right0] erased_right0]]].
 pose (guesses := islands_number_guesses (trans left0) (trans right0)).
 destruct (islands_normalize_correct key Γ T sort target guesses _ left0 local sorted erased_T typed_left0 erased_left0)
   as [normalized_left [left_run [[left1 [[typed_left1 converted_left1] erased_left1]]]]].
 unfold guesses in left_run. rewrite erased_left0, erased_right0 in left_run.
 eapply islands_bind_correct; [exact left_run|].
 destruct (islands_normalize_correct key Γ T sort target guesses _ right0 local sorted erased_T typed_right0 erased_right0)
   as [normalized_right [right_run [[right1 [[typed_right1 converted_right1] erased_right1]]]]].
 unfold guesses in right_run. rewrite erased_left0, erased_right0 in right_run.
 eapply islands_bind_correct; [exact right_run|].
 destruct (islands_normalized_values Γ left1 right1 T sort typed_left1 typed_right1 sorted)
   as [answer [compared agreement]].
 rewrite erased_T, erased_left1, erased_right1 in compared.
 eapply islands_bind_correct; [exact compared|].
 exists (if answer then Some true else None). split; [destruct answer; apply hasdef_ret|].
 intro accepted. destruct answer; [|discriminate].
 destruct (proj1 agreement eq_refl) as [joined]. apply sq.
 exists Γ, left, right, T, sort. repeat split; try assumption; try reflexivity.
 eapply conv_Trans; [exact (typing_closed_context typed_left)|exact converted_left0|].
 eapply conv_Trans; [exact (typing_closed_context typed_left0)|exact converted_left1|].
 eapply conv_Trans; [exact (typing_closed_context typed_left1)|exact joined|].
 apply conv_Sym. eapply conv_Trans; [exact (typing_closed_context typed_right)|exact converted_right0|exact converted_right1].
Qed.

End AtomCorrectness.
