(* Distributed under the terms of the MIT license. *)
(** A zero-valued arithmetic expression has a nullary, exact weak head.
    Positive results deliberately remain with the ordinary reducer: replacing
    their lazy constructor fields by evaluated literals would change its graph. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes NatRegistration.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNatBoolean
  PCUICUnivSubst PCUICNatLiteralSyntax PCUICNatLiteralTyping PCUICNatLiteralShape PCUICNatLiteralInversion PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalForms PCUICNormalFormEquality PCUICNormalSound
  PCUICNormalComparisonEquivalence PCUICNormalComparisonSteps PCUICNormalInjectivity
  PCUICNormalComparisonInduction PCUICNormalComplete.

Import TypingCertificates.
Local Open Scope type_scope.
Section NaturalZeroNormal.
Context {cf : checker_flags} {gc : GuardChecker}
 {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {natural md}
 (view : literal_nat_rule_view natural md)
 (found : lookup_env Σ.1 natural = Some (InductiveDecl md)).
Let body := literal_rule_body _ _ view.
Let natural_type := literal_nat_type natural.
Let natural_form := nfInd (mkInd natural 0) (normal_instance []) nfNil.

Lemma natural_zero_type_normal Γ (local : wf_local Σ Γ) :
 deep_type_whnf Σ Γ natural_type natural_form Sort.type1.
Proof.
 pose proof (literal_rule_header _ _ view) as header.
 destruct header as (_ & _ & params & _ & variance & indices & sorted & _).
 eapply (dn_type_ind Σ Γ (mkInd natural 0) [] [] md body).
 - exact (literal_rule_declared_body _ _ view found).
 - unfold ind_var. rewrite variance. destruct ind_movable; reflexivity.
 - exact (literal_rule_type_typing Γ natural md view local found).
 - unfold body. rewrite sorted. change (normal_sort_eqb Σ Sort.type1 (subst_instance [] Sort.type1) = true).
   replace (subst_instance [] Sort.type1) with Sort.type1 by
     (symmetry; apply closedu_subst_instance_univ; reflexivity).
   apply normal_sort_eqb_refl.
 - unfold ind_telescope. unfold body. rewrite params indices. constructor.
Qed.

Lemma natural_zero_constructor_normal Γ (local : wf_local Σ Γ) :
 deep_normal_whnf Σ Γ (literal_nat_zero natural)
   (nfConstruct (mkInd natural 0) 0 (normal_instance []) nfNil)
   natural_type natural_form Sort.type1.
Proof.
 pose proof (literal_rule_header _ _ view) as header.
 destruct header as (_ & _ & params & _ & variance & _ & _ & _ & _ & projs).
 assert (plain : ind_var (mkInd natural 0) md body = None).
 { unfold ind_var. rewrite variance. destruct ind_movable; reflexivity. }
 assert (nonrecord : eta_record body = false).
 { unfold eta_record, body. rewrite projs (literal_rule_constructors _ _ view). reflexivity. }
 assert (normal_type : deep_type Σ Γ natural_type natural_form Sort.type1).
 { eapply dn_type_red; [|exact (natural_zero_type_normal Γ local)].
   eapply dn_red_type.
   - exact (literal_rule_type_typing Γ natural md view local found).
   - apply dn_red_refl.
   - apply dn_whnf_ind.
   - apply conv_Refl. exact (literal_rule_type_typing Γ natural md view local found). }

- pose proof (literal_rule_declared_zero _ _ view found) as declared.
   destruct (literal_rule_zero_empty _ _ view) as [args indices].
   eapply (dn_normal_construct Σ Γ (mkInd natural 0) 0 [] [] md body
     (literal_rule_zero _ _ view) [] [] natural_form Sort.type1 nfNil natural_form Sort.type1).
   + exact declared.
   + exact nonrecord.
   + exact plain.
   + exact (literal_rule_zero_typing Γ natural md view local found).
   + exact (natural_zero_type_normal Γ local).
   + unfold cstr_telescope. rewrite params args. constructor.
   + unfold cstr_node_type,cstr_node_indices. rewrite params indices. exact normal_type.
   + apply normal_form_eqb_refl.
   + apply normal_sort_eqb_refl.
Qed.

Lemma natural_zero_conversion_reduction
 (normalizes : DeepNormalizationIn Σ)
 (injective : DeepTypeCtorInjStatement Σ)
 (heads : DeclarativeComparisonInjectivity Σ)
 Γ t (local : wf_local Σ Γ)
 (typed : Σ ⨾ Γ ⊢ t : natural_type)
 (converted : Σ ⨾ Γ ⊢ t ≡ literal_nat_zero natural : natural_type) :
 ∑ T, deep_red_term Σ Γ t (literal_nat_zero natural) T Sort.type1.
Proof.
 pose proof (literal_rule_type_typing Γ natural md view local found) as sorted.
 pose proof (literal_rule_zero_typing Γ natural md view local found) as ctor_typed.
 destruct (@deep_type_normalization_in cf gc Σ normalizes Γ t natural_type Sort.type1 typed sorted)
   as [nA [n normal]].
 assert (type_red : deep_red_type Σ Γ natural_type natural_type Sort.type1).
 { eapply dn_red_type; [exact sorted|apply dn_red_refl|apply dn_whnf_ind|].
   now apply conv_Refl. }
 assert (ctor_normal : deep_normal Σ Γ (literal_nat_zero natural)
    (nfConstruct (mkInd natural 0) 0 (normal_instance []) nfNil)
    natural_type natural_form Sort.type1).
 { eapply dn_normal_red; [exact type_red| |exact (natural_zero_constructor_normal Γ local)|reflexivity].
   eapply dn_red_term; [exact sorted|exact ctor_typed|apply dn_red_refl|apply dn_whnf_construct|].
   now apply conv_Refl. }
 pose proof ((certified_normal_comparison_iff_from_injectivity wfΣ normalizes injective heads normal ctor_normal).2 converted) as same.
 destruct n; cbn [normal_form_eqb] in same; try discriminate.
 apply Bool.andb_true_iff in same as [same arguments].
 apply Bool.andb_true_iff in same as [same instance].
 apply Bool.andb_true_iff in same as [owner number].
 apply eqb_eq in owner. apply eqb_eq in number. subst.
 destruct n1; cbn [normal_form_eqb normal_instance] in instance; try discriminate.
 destruct n2; cbn [normal_form_eqb] in arguments; try discriminate.
 pose proof (literal_rule_header _ _ view) as header.
 destruct header as (_ & _ & _ & _ & _ & _ & _ & _ & _ & projs).
 assert (nonrecord : eta_record body = false).
 { unfold eta_record, body. rewrite projs (literal_rule_constructors _ _ view). reflexivity. }
 - destruct (deep_normal_construct_nonrecord_certificate wfΣ Γ t natural_type nA Sort.type1
      (mkInd natural 0) 0 [] nfNil md body (literal_rule_zero _ _ view)
      (literal_rule_declared_zero _ _ view found) nonrecord normal)
     as [args [actual_md [id [cd [T [reduction [declared [forms typing]]]]]]]].
   destruct args as [|a rest].
   + exists T. exact reduction.
   + destruct (deep_args_cons_inv Σ Γ a rest _ _ forms) as [na [nr [A [nA' [s [ctx [impossible _]]]]]]]. discriminate.
Qed.
End NaturalZeroNormal.

From MetaRocq.Utils Require Import CertifiedShortcut.
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree PCUICClosedTyp PCUICAnnotatedCumulTyping.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts
 PCUICSafeConversionView TemplateConversionHeadRanks TemplateConversionSplitNeutrals TemplateConversionSplitTotality TemplateDirectCheck
 TemplateNatArithmeticValidation TemplateNatArithmeticBackend
 TemplateNatArithmeticBackendProofs TemplateNatArithmeticEvaluator TemplateNatZeroNumeral.
From Partial Require Import Partial Util PFix.

(** A projected function may nominate its one scalar argument. This is only
    an observation: numeral checking must establish its actual meaning, using
    a checked source and exact reference head when an inline reduct cannot be
    inferred again. No projection or function name supplies that certificate. *)
Fixpoint arithmetic_zero_operand_candidate raw :=
 match arithmetic_scalar_numeral raw with
 | Some value => Some value
 | None => match arithmetic_zero_multiplication_observation raw with
   | Some (ind,n,_,_) => Some (ind,n)
   | None => match raw with
     | Ast.tApp function args =>
       if arithmetic_addition_hint function || arithmetic_multiplication_hint function then
         match rev (map arithmetic_zero_operand_candidate args) with
         | Some (j,b) :: Some (i,a) :: _ =>
           if eqb i j then Some (i, if arithmetic_addition_hint function
             then NatLit.add a b else NatLit.mul a b) else None
         | _ => None end
       else match function,args with
         | Ast.tConstruct ind 1 [], [value] =>
           match arithmetic_zero_operand_candidate value with
           | Some (other,n) => if eqb ind other then Some (ind,NatLit.succ n) else None
           | None => None end
         | Ast.tProj _ _, [value] => arithmetic_zero_operand_candidate value
         | _, _ => None end
     | _ => None end end end.

(** Preserve named arithmetic as operations for the independent evaluator;
    do not retype a whole arithmetic expression as an atomic numeral. *)
Definition arithmetic_zero_expression_candidate raw :=
 if arithmetic_addition_hint raw || arithmetic_multiplication_hint raw || arithmetic_subtraction_hint raw
 then None else arithmetic_zero_operand_candidate raw.

Definition arithmetic_zero_head_reify raw :=
 match arithmetic_parse_with arithmetic_zero_expression_candidate raw with
 | Some expression => if eqb_template_term (arithmetic_expression_raw expression) raw
   then Some expression else None
 | None => None end.
Lemma arithmetic_zero_head_reify_exact raw expression :
 arithmetic_zero_head_reify raw = Some expression -> arithmetic_expression_raw expression = raw.
Proof.
 unfold arithmetic_zero_head_reify. destruct arithmetic_parse_with; [|discriminate].
 destruct eqb_template_term eqn:same; [|discriminate].
 intros [= <-]. destruct (eqb_template_term_spec (arithmetic_expression_raw a) raw)
  as [equal|different]; [exact equal|discriminate same].
Qed.

(** Restrict scheduling to nominated scalars and keep small arithmetic on the
    reference path. Independent evaluation, not these hints, establishes zero. *)
Definition arithmetic_zero_head_candidate raw :=
 if arithmetic_subtraction_hint raw then
 match arithmetic_zero_head_reify raw with
 | Some (arithmetic_subtraction f lhs rhs as expression) =>
   match arithmetic_zero_operand_candidate (arithmetic_expression_raw lhs),
         arithmetic_zero_operand_candidate (arithmetic_expression_raw rhs) with
   | Some (i,a), Some (j,b) =>
     if eqb i j && NatLit.leb a b && NatLit.leb (NatLit.of_N 17) b
     then Some expression else None
   | _, _ => None end
 | _ => None end else None.

Lemma arithmetic_zero_head_candidate_exact raw expression :
 arithmetic_zero_head_candidate raw = Some expression ->
 arithmetic_expression_raw expression = raw.
Proof.
 unfold arithmetic_zero_head_candidate.
 destruct (arithmetic_subtraction_hint raw); [|discriminate].
 destruct (arithmetic_zero_head_reify raw) as [parsed|] eqn:reified; [|discriminate].
 destruct parsed; try discriminate.
 destruct arithmetic_zero_operand_candidate as [[i a]|]; [|discriminate].
 destruct arithmetic_zero_operand_candidate as [[j b]|]; [|discriminate].
 destruct (_ && _); [|discriminate]. intros [= <-].
 now apply arithmetic_zero_head_reify_exact.
Qed.

Definition arithmetic_zero_head_selected q :=
 match q with
 | split_local (request_whnf _ raw) =>
   match arithmetic_zero_head_candidate raw with Some _ => true | None => false end
 | _ => false end.

Definition arithmetic_zero_head_proposal declarations universes valid_sort valid_instance
 (q : template_split_request) : partial (option (template_split_response q)) :=
 match q as q return partial (option (template_split_response q)) with
 | split_local (request_whnf context raw) =>
   match arithmetic_zero_head_candidate raw with
   | Some expression =>
     direct_bind (arithmetic_context_validate declarations universes valid_sort valid_instance context)
      (fun _ => direct_bind
       (arithmetic_zero_evaluate declarations universes valid_sort valid_instance expression)
       (fun '(ind,n) => if NatLit.eqb n (NatLit.of_N 0) then
          p_ret (Some (Some (Ast.tConstruct ind 0 []))) else p_ret None))
   | None => p_ret None end
 | _ => p_ret None end.

Section ZeroRefinement.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 valid_sort valid_instance
 (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
 (instances : forall uctx u, valid_instance uctx u = true <-> consistent_instance_ext Σ uctx u).

Lemma arithmetic_zero_head_proposal_sound :
 proposal_sound (TemplateSplit.step declarations (template_universes Σ))
  (arithmetic_zero_head_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intros q result observed. destruct q as [request| | ];
 cbn [arithmetic_zero_head_proposal] in observed;
 try (apply arithmetic_validation_return_inv in observed; discriminate observed).
 destruct request; cbn [arithmetic_zero_head_proposal] in observed;
 try (apply arithmetic_validation_return_inv in observed; discriminate observed).
 destruct (arithmetic_zero_head_candidate t) as [expression|] eqn:parsed;
 [|apply arithmetic_validation_return_inv in observed; discriminate observed].
 apply arithmetic_validation_bind_inv in observed as [[checked|] [validated observed]];
 [destruct checked|apply arithmetic_validation_return_inv in observed; discriminate observed].
 apply arithmetic_validation_bind_inv in observed as [[[ind n]|] [evaluated observed]];
 [|apply arithmetic_validation_return_inv in observed; discriminate observed].
 cbn in observed. destruct (NatLit.eqb n (NatLit.of_N 0)) eqn:zero;
 [|apply arithmetic_validation_return_inv in observed; discriminate observed].
 apply NatLit.eqb_eq in zero. subst n.
 apply arithmetic_validation_return_inv in observed. injection observed as <-.
 destruct (arithmetic_context_validated wfΣ hInj hHeads hNorm hComparison declarations translated
   valid_sort valid_instance sorts instances Γ validated) as [[context [local erased_context]]].
 pose proof (arithmetic_zero_evaluate_sound wfΣ hInj hHeads hNorm hComparison declarations translated
   valid_sort valid_instance sorts instances expression ind (NatLit.of_N 0) evaluated) as correct.
 destruct (arithmetic_value_in_context wfΣ _ _ _ _ correct local)
   as [[source [[typed erased] converted]]].
 pose proof (conv_typing wfΣ _ _ _ _ converted).2 as literal_typed.
 destruct (literal_typed_metadata Σ context (tNat ind (NatLit.of_N 0)) (tInd ind [] []) literal_typed)
   as [md [[view found] member]].
 destruct ind as [key index]; cbn in member; subst index.
 pose proof (literal_rule_conversion wfΣ context key md view (NatLit.of_N 0) local found) as exposed.
 assert (ctor_converted : Σ ⨾ context ⊢ source ≡ literal_nat_zero key : literal_nat_type key).
 { eapply conv_Trans; [exact (typing_closed_context typed)|exact converted|exact exposed]. }
 destruct (natural_zero_conversion_reduction wfΣ view found hNorm hInj hComparison
   context source local typed ctor_converted) as [T reduced].
 destruct (deep_red_term_parts reduced) as [red stop].
 pose (task := {| head_task_end := literal_nat_zero key;
                  head_task_red := red; head_task_stop := stop |}).
 pose proof (template_split_head_task_total wfΣ hInj hHeads hNorm hComparison translated
   context source task (literal_nat_type key) typed) as run.
 assert (relevant : is_relevant typing Σ context (literal_nat_type key)).
 { eexists; split; [exact (literal_rule_type_typing context key md view local found)|].
   constructor; reflexivity. }
 specialize (run relevant).
 rewrite (arithmetic_zero_head_candidate_exact t expression parsed) in erased.
 change (graph (TemplateSplit.step declarations (template_universes Σ))
   (split_local (request_whnf (trans_local context) (trans source)))
   (Some (trans (literal_nat_zero key)))) in run.
 rewrite erased_context erased in run. exact run.
Qed.

Lemma arithmetic_zero_head_proposal_total :
 proposal_total (arithmetic_zero_head_proposal declarations (template_universes Σ) valid_sort valid_instance).
Proof.
 intro q. assert (runs : exists result,
   arithmetic_zero_head_proposal declarations (template_universes Σ) valid_sort valid_instance q ↦ result).
 { destruct q as [request| | ]; cbn [arithmetic_zero_head_proposal]; try (eexists; apply hasdef_ret).
   destruct request; cbn [arithmetic_zero_head_proposal]; try (eexists; apply hasdef_ret).
   destruct (arithmetic_zero_head_candidate t) as [expression|]; [|eexists; apply hasdef_ret].
   destruct (arithmetic_context_validate_correct wfΣ hInj hHeads hNorm hComparison declarations translated
     valid_sort valid_instance sorts instances Γ) as [[[]|] [validated sound_context]].
   - destruct (arithmetic_zero_evaluate_total wfΣ hInj hHeads hNorm hComparison declarations translated
       valid_sort valid_instance sorts instances expression) as [[[ind n]|] evaluated].
     + exists (if NatLit.eqb n (NatLit.of_N 0) then Some (Some (Ast.tConstruct ind 0 [])) else None).
       eapply direct_bind_some; [exact validated|].
       eapply direct_bind_some; [exact evaluated|]. cbn. destruct NatLit.eqb; apply hasdef_ret.
     + exists None. eapply direct_bind_some; [exact validated|now apply direct_bind_none].
   - exists None. now apply direct_bind_none. }
 destruct runs as [result [ready returned]]. exact ready.
Qed.
End ZeroRefinement.
