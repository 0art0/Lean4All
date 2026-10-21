(* Distributed under the terms of the MIT license. *)
(** Tests of the partial checker.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

(** * [TemplateConversionPartialTests] *)
From MetaRocq.SafeChecker Require TemplateConversionPartial TemplateConversionDirectTests.
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require BasicAst Universes.
From MetaRocq.Template Require Ast.
From Partial Require Partial PFix.
Module TemplateConversionPartialTests.
Arguments existT {A P}.
Import TemplateConversionPartial TemplateConversionDirectTests.TemplateConversionParityTests TemplateConversionDirectTests.TemplateConversionTests.
Import utils.
Import BasicAst Universes.
Import Ast.
Import Partial PFix.
Set Default Goal Selector "!".

(** A bounded observer is used only to reflect finite test executions into
    call-graph proofs. It is not the implementation of the partial checker. *)
Section Observation.
Context {Q : Type} {R : Q -> Type} (step : forall q, orec Q R (R q)).
Fixpoint observe_tree {X} (call : forall q, option (R q)) (tree : orec Q R X) : option X :=
 match tree with
 | o_ret result => Some result
 | o_grd _ _ => None
 | o_rec q k => match call q with
   | Some result => observe_tree call (k result)
   | None => None
   end
 end.
Fixpoint observe (depth : nat) (q : Q) : option (R q) :=
 match depth with
 | 0 => None
 | S depth => observe_tree (observe depth) (step q)
 end.
Lemma observe_tree_graph call
 (calls : forall q result, call q = Some result -> graph step q result)
 a (tree : orec Q R (R a)) result :
 observe_tree call tree = Some result -> orec_graph step tree result.
Proof.
 induction tree as [r | P k ih | q k ih] in result |- *; cbn.
 - intro same. inversion same; subst result. exact (@ret_graph Q R step a r).
 - discriminate.
 - destruct (call q) as [r|] eqn:called; [|discriminate].
   intro rest. eapply (@rec_graph Q R step a q k r).
   + apply calls. exact called.
   + apply ih. exact rest.
Qed.
Lemma observe_graph depth q result :
 observe depth q = Some result -> graph step q result.
Proof.
 induction depth as [|depth ih] in q, result |- *; [discriminate|].
 cbn. apply observe_tree_graph. exact ih.
Qed.
End Observation.

Ltac template_graph :=
 match goal with
 | |- @orec_graph ?Q ?R ?step ?q (?step ?q) ?result =>
   apply (@observe_graph Q R step 256 q result); vm_compute; reflexivity
 end.

Definition partial_beta_request :=
 request_compare [] (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (Ast.mkApps (Ast.tLambda {| binder_name := nAnon; binder_relevance := Relevant |}
     (Ast.tSort Sort.type0) (Ast.tRel 0)) [Ast.tSort Sort.type0])
   (Ast.tSort Sort.type0).

Lemma partial_beta_graph :
 graph (TemplatePartial.step [] TemplateConversion.template_exact_universes)
   partial_beta_request (Some true).
Proof. unfold graph. template_graph. Qed.

Example partial_beta_computes :
 value (template_partial_run [] TemplateConversion.template_exact_universes partial_beta_request)
   (ex_intro _ _ partial_beta_graph) = Some true.
Proof. vm_compute. reflexivity. Qed.

(** The shortcut must not beta-reduce an ignored proof argument. The raw
    omega term is intentional: this exercises the implementation's irrelevance
    branch, without claiming that omega is well typed. *)
Definition partial_omega :=
 let self := Ast.tLambda {| binder_name := nAnon; binder_relevance := Relevant |}
   (Ast.tSort Sort.type0) (Ast.mkApps (Ast.tRel 0) [Ast.tRel 0]) in
 Ast.mkApps self [self].
Definition partial_irrelevant_request :=
 request_compare [] (Ast.tRel 0) sSProp partial_omega (Ast.tRel 0).
Lemma partial_irrelevant_graph :
 graph (TemplatePartial.step [] TemplateConversion.template_exact_universes)
   partial_irrelevant_request (Some true).
Proof. unfold graph. template_graph. Qed.
Example partial_irrelevant_computes :
 value (template_partial_run [] TemplateConversion.template_exact_universes partial_irrelevant_request)
   (ex_intro _ _ partial_irrelevant_graph) = Some true.
Proof. vm_compute. reflexivity. Qed.

(** Oracle failure is a defined result, rather than nontermination. *)
Definition partial_oracle_request :=
 request_compare [] (Ast.tSort (Sort.super Sort.type0))
   (Sort.super (Sort.super Sort.type0))
   (Ast.tSort Sort.type0) (Ast.tSort (Sort.super Sort.type0)).
Lemma partial_oracle_graph :
 graph (TemplatePartial.step [] TemplateConversion.template_exact_universes)
   partial_oracle_request None.
Proof. unfold graph. template_graph. Qed.
Example partial_oracle_failure_computes :
 value (template_partial_run [] TemplateConversion.template_exact_universes partial_oracle_request)
   (ex_intro _ _ partial_oracle_graph) = None.
Proof. vm_compute. reflexivity. Qed.

(** Exercise actual recursive fixed-point calls, through an opaque graph
    witness, rather than accepting through the positive shortcut. *)
Definition partial_beta_head_request :=
 request_whnf []
   (Ast.mkApps (Ast.tLambda {| binder_name := nAnon; binder_relevance := Relevant |}
     (Ast.tSort Sort.type0) (Ast.tRel 0)) [Ast.tSort Sort.type0]).
Lemma partial_beta_head_graph :
 graph (TemplatePartial.step [] TemplateConversion.template_exact_universes)
   partial_beta_head_request (Some (Ast.tSort Sort.type0)).
Proof. unfold graph. template_graph. Qed.
Example partial_beta_head_computes :
 value (template_partial_run [] TemplateConversion.template_exact_universes partial_beta_head_request)
   (ex_intro _ _ partial_beta_head_graph) = Some (Ast.tSort Sort.type0).
Proof. vm_compute. reflexivity. Qed.

Definition partial_indexed_data_request :=
 request_whnf
   [Ast.Env.vass direct_irrelevant_name
     (Ast.mkApps (Ast.tInd direct_indexed_data_ind []) [direct_true])]
   (direct_indexed_data_case (Ast.tRel 0)).
Lemma partial_indexed_data_graph :
 graph (TemplatePartial.step direct_indexed_data_env TemplateConversion.template_exact_universes)
   partial_indexed_data_request (Some (direct_indexed_data_case (Ast.tRel 0))).
Proof. unfold graph. template_graph. Qed.
Example partial_indexed_data_computes :
 value (template_partial_run direct_indexed_data_env TemplateConversion.template_exact_universes
   partial_indexed_data_request) (ex_intro _ _ partial_indexed_data_graph) =
 Some (direct_indexed_data_case (Ast.tRel 0)).
Proof. vm_compute. reflexivity. Qed.
End TemplateConversionPartialTests.

(** * [TemplateConversionPartialParityTests] *)
From MetaRocq.Common Require config UnivConstraintType uGraph.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICReflect.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require PCUICSafeConversionComplete PCUICComponentRefutationTests PCUICSafeConversionViewTests TemplateConversion PCUICSafeConversionAttemptTests.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
Module TemplateConversionPartialParityTests.
Arguments existT {A P}.
(** Generated by tests/generate_template_conversion_parity.py.
    The partial checker on the same certified fixtures. Each proof constructs
    its finite recursive call graph using the test observer.
    Supplied typing witnesses are retained to share fixtures; the raw checker
    does not inspect them. One annotation-erasure collision is asserted as an
    explicit difference, rather than excluded from the suite. *)
Import utils.
Import config BasicAst Universes UnivConstraintType uGraph.
Import PCUICAst PCUICTyping PCUICReflect.
Import PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
Import PCUICSafeConversionComplete PCUICComponentRefutationTests PCUICSafeConversionViewTests.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionPartial TemplateConversionPartialTests PCUICSafeConversionAttemptTests.
Import Partial PFix.
Set Default Goal Selector "!".
#[local] Existing Instance sprop_checker_flags.

Definition partial_family_answer {Σ : global_env_ext} {Γ t u A s}
    (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
    (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
    (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
    (ht : ∥ typing Σ Γ t A ∥) (hu : ∥ typing Σ Γ u A ∥)
    (hs : ∥ typing Σ Γ A (tSort s) ∥) :=
  match trans_global Σ with
  | Some (env,_) => isconv_template_partial env.(Ast.Env.declarations)
      (template_constraint_universes Σ)
      (trans_local Γ) (trans A) s (trans t) (trans u)
  | None => p_ret None end.

Example partial_projection_parameter_annotations_have_identical_erasure :
  trans (view_par_proj [tInd view_record_ind [] []] (tRel 0)) =
  trans (view_par_proj [view_boxed_record] (tRel 0)).
Proof. reflexivity. Qed.

Section FamilyTests0.

Context (wfΣ : ∥ wf component_env ∥) (hInj : ∥ Property1 component_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_env ∥).


Example partial_attempt_case_return_refutation
    (ht : ∥ typing component_env component_return_context component_return_left (component_I (tRel 0)) ∥)
    (hu : ∥ typing component_env component_return_context component_return_right (component_I (tRel 0)) ∥)
    (hs : ∥ typing component_env component_return_context (component_I (tRel 0)) (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_total_case_return_refutation
    (ht : ∥ typing component_env component_return_context component_return_left (component_I (tRel 0)) ∥)
    (hu : ∥ typing component_env component_return_context component_return_right (component_I (tRel 0)) ∥)
    (hs : ∥ typing component_env component_return_context (component_I (tRel 0)) (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_complete_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_later_case_branch_refutation
    (ht : ∥ typing component_env component_value_context (component_value_case (tRel 0) component_true) component_B ∥)
    (hu : ∥ typing component_env component_value_context (component_value_case (tRel 0) component_false) component_B ∥)
    (hs : ∥ typing component_env component_value_context component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_parameterized_later_branch_refutation
    (ht : ∥ typing component_env component_param_context
      (component_param_case component_B component_true) component_B ∥)
    (hu : ∥ typing component_env component_param_context
      (component_param_case component_zeta_B component_false) component_B ∥)
    (hs : ∥ typing component_env component_param_context component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_relevant_iota_left_skips_normalization
    (ht : ∥ typing component_env []
      (component_value_case component_true component_true) component_B ∥)
    (hu : ∥ typing component_env [] component_true component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_relevant_iota_right_skips_normalization
    (ht : ∥ typing component_env [] component_false component_B ∥)
    (hu : ∥ typing component_env []
      (component_value_case component_false component_true) component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_parameterized_iota_substitutes_field
    (ht : ∥ typing component_env [] component_param_iota component_B ∥)
    (hu : ∥ typing component_env [] component_true component_B ∥)
    (hs : ∥ typing component_env [] component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_constructor_against_neutral
    (ht : ∥ typing component_env component_value_context component_true component_B ∥)
    (hu : ∥ typing component_env component_value_context (tRel 0) component_B ∥)
    (hs : ∥ typing component_env component_value_context component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_total_constructor_against_neutral
    (ht : ∥ typing component_env component_value_context component_true component_B ∥)
    (hu : ∥ typing component_env component_value_context (tRel 0) component_B ∥)
    (hs : ∥ typing component_env component_value_context component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_complete_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_neutral_against_constructor
    (ht : ∥ typing component_env component_value_context (tRel 0) component_B ∥)
    (hu : ∥ typing component_env component_value_context component_true component_B ∥)
    (hs : ∥ typing component_env component_value_context component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End FamilyTests0.

Section FamilyTests1.

Context (wfΣ : ∥ wf component_recursive_env ∥) (hInj : ∥ Property1 component_recursive_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_recursive_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_recursive_env ∥).


Example partial_attempt_retained_cofix_first_body_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix [component_cofix_def component_false] 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix [component_cofix_def component_true] 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_retained_cofix_later_body_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_false) 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_true) 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_total_retained_cofix_later_body_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_false) 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_true) 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_complete_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_retained_cofix_later_type_refutation
    (ht : ∥ typing component_recursive_env [] (tCoFix (component_mutual_cofix_block component_false) 0) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (tCoFix component_cofix_changed_type 0) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_retained_fix_first_body_refutation
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_fix_block component_true) (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_retained_fix_later_body_refutation
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_true) (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_retained_fix_later_type_refutation
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_apply (component_mutual_fix_block component_false) (tRel 0)) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context
      (component_fix_apply component_fix_changed_type (tRel 0)) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_retained_cofix_spine_body_refutation
    (ht : ∥ typing component_recursive_env [] (component_cofix_apply component_false) component_C ∥)
    (hu : ∥ typing component_recursive_env [] (component_cofix_apply component_true) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_retained_fix_two_prefix_body_refutation
    (ht : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_false component_false) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_true component_false) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_retained_fix_spine_argument_refutation
    (ht : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_false component_false) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context (component_fix_two_apply component_false component_true) component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_retained_function_fix_body_refutation
    (ht : ∥ typing component_recursive_env [] (tFix (component_fix_block component_false) 0)
      component_function_type ∥)
    (hu : ∥ typing component_recursive_env [] (tFix (component_fix_block component_true) 0)
      component_function_type ∥)
    (hs : ∥ typing component_recursive_env [] component_function_type (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_fast_fix_constructor_argument
    (ht : ∥ typing component_recursive_env []
      (component_fix_apply (component_fix_block component_false) component_true) component_B ∥)
    (hu : ∥ typing component_recursive_env [] component_false component_B ∥)
    (hs : ∥ typing component_recursive_env [] component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_fast_fix_beta_recursive_argument
    (ht : ∥ typing component_recursive_env []
      (component_fix_apply (component_fix_block component_false) component_fix_argument_beta) component_B ∥)
    (hu : ∥ typing component_recursive_env [] component_false component_B ∥)
    (hs : ∥ typing component_recursive_env [] component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_fast_fix_nested_recursive_argument
    (ht : ∥ typing component_recursive_env []
      (component_fix_apply (component_fix_block component_true)
        (component_fix_apply (component_fix_block component_false) component_fix_argument_beta)) component_B ∥)
    (hu : ∥ typing component_recursive_env [] component_true component_B ∥)
    (hs : ∥ typing component_recursive_env [] component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_fast_fix_later_recursive_argument
    (ht : ∥ typing component_recursive_env component_value_context
      (component_fix_binary_apply component_fix_later_block (tRel 0) component_fix_argument_beta) component_B ∥)
    (hu : ∥ typing component_recursive_env component_value_context component_true component_B ∥)
    (hs : ∥ typing component_recursive_env component_value_context component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End FamilyTests1.

Section FamilyTests2.

Context (wfΣ : ∥ wf component_observed_env ∥) (hInj : ∥ Property1 component_observed_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_observed_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_observed_env ∥).


Example partial_attempt_fast_cofix_projection_left
    (ht : ∥ typing component_observed_env []
      (component_observe (tCoFix (component_observed_cofix component_true) 0)) component_B ∥)
    (hu : ∥ typing component_observed_env [] component_true component_B ∥)
    (hs : ∥ typing component_observed_env [] component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_fast_cofix_projection_right
    (ht : ∥ typing component_observed_env [] component_true component_B ∥)
    (hu : ∥ typing component_observed_env []
      (component_observe (tCoFix (component_observed_cofix component_true) 0)) component_B ∥)
    (hs : ∥ typing component_observed_env [] component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End FamilyTests2.

Section FamilyTests3.

Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).


Example partial_attempt_singleton_reflexive_guard_skips_normalization
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_singleton_case component_B component_false) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_false component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_singleton_right_guard_skips_normalization
    (ht : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context
      (component_singleton_case component_B component_true) component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_singleton_dependent_guard_uses_proof_irrelevance
    (ht : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_singleton_case (component_ByProof (tRel 0)) (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (hu : ∥ typing component_singleton_env component_singleton_dependent_context
      (tRel 1) (component_ByProof (tRel 0)) ∥)
    (hs : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_ByProof (tRel 0)) (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_singleton_dependent_guard_on_right
    (hu : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_singleton_case (component_ByProof (tRel 0)) (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (ht : ∥ typing component_singleton_env component_singleton_dependent_context
      (tRel 1) (component_ByProof (tRel 0)) ∥)
    (hs : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_ByProof (tRel 0)) (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_singleton_guard_in_application_head
    (ht : ∥ typing component_singleton_env component_singleton_context
      component_singleton_function_application component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_singleton_guard_in_relevant_case_scrutinee
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_value_case (component_singleton_case component_B component_true) component_true) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_singleton_assigned_type_exposes_eta
    (ht : ∥ typing component_singleton_env component_singleton_context
      component_identity component_singleton_type_case ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context
      component_zeta_identity component_singleton_type_case ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context
      component_singleton_type_case (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_guarded_fix_recursive_argument
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_fix_apply (component_fix_block component_false)
        (component_singleton_case component_B component_true)) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_false component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_guarded_fix_later_recursive_argument
    (ht : ∥ typing component_singleton_env
      [vass component_irrelevant_name sSProp component_U; vass component_name Sort.type0 component_B]
      (component_fix_binary_apply component_fix_later_block (tRel 1)
        (component_singleton_case component_B component_true)) component_B ∥)
    (hu : ∥ typing component_singleton_env
      [vass component_irrelevant_name sSProp component_U; vass component_name Sort.type0 component_B]
      component_true component_B ∥)
    (hs : ∥ typing component_singleton_env
      [vass component_irrelevant_name sSProp component_U; vass component_name Sort.type0 component_B]
      component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_nested_guarded_fix_recursive_argument
    (ht : ∥ typing component_singleton_env component_singleton_context
      (component_fix_apply (component_fix_block component_true)
        (component_fix_apply (component_fix_block component_false)
          (component_singleton_case component_B component_true))) component_B ∥)
    (hu : ∥ typing component_singleton_env component_singleton_context component_true component_B ∥)
    (hs : ∥ typing component_singleton_env component_singleton_context component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End FamilyTests3.

Section FamilyTests4.

Context (wfΣ : ∥ wf view_record_env ∥) (hInj : ∥ Property1 view_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_record_env ∥).


Example partial_attempt_record_eta_skips_normalization
    (ht : ∥ typing view_record_env view_record_context (tRel 0) view_record_type ∥)
    (hu : ∥ typing view_record_env view_record_context
      view_record_value view_record_type ∥)
    (hAs : ∥ typing view_record_env view_record_context
      view_record_type (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_inductive_congruence_skips_normalization {Γ}
    (ht : ∥ typing view_record_env Γ
      (tInd view_box_ind [] [view_beta]) (tSort Sort.type1) ∥)
    (hu : ∥ typing view_record_env Γ
      (tInd view_box_ind [] [tRel 0]) (tSort Sort.type1) ∥)
    (hAs : ∥ typing view_record_env Γ
      (tSort Sort.type1) (tSort (Sort.super Sort.type1)) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_retained_inductive_argument_handles_growth
    (ht : ∥ typing view_record_env
      [vass view_name Sort.type1 (tSort Sort.type0)]
      (tInd view_box_ind [] [view_duplicating_type view_name]) (tSort Sort.type1) ∥)
    (hu : ∥ typing view_record_env
      [vass view_name Sort.type1 (tSort Sort.type0)]
      (tInd view_box_ind [] [view_duplicating_type view_other_name]) (tSort Sort.type1) ∥)
    (hAs : ∥ typing view_record_env
      [vass view_name Sort.type1 (tSort Sort.type0)]
      (tSort Sort.type1) (tSort (Sort.super Sort.type1)) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_inductive_arguments_rejected_without_normalization {Γ}
    (ht : ∥ typing view_record_env Γ
      (tInd view_box_ind [] [tInd view_record_ind [] []]) (tSort Sort.type1) ∥)
    (hu : ∥ typing view_record_env Γ
      (tInd view_box_ind [] [tInd view_box_ind [] [tInd view_record_ind [] []]])
      (tSort Sort.type1) ∥)
    (hAs : ∥ typing view_record_env Γ (tSort Sort.type1)
      (tSort (Sort.super Sort.type1)) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_constructor_congruence_skips_normalization {Γ}
    (ht : ∥ typing view_record_env Γ
      (tConstruct view_record_ind 0 [] [view_beta]) view_record_type ∥)
    (hu : ∥ typing view_record_env Γ
      (tConstruct view_record_ind 0 [] [tRel 0]) view_record_type ∥)
    (hAs : ∥ typing view_record_env Γ
      view_record_type (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_case_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_case_info view_case_predicate
        (view_case_scrutinee view_beta) []) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_case_info view_case_predicate
        (view_case_scrutinee (tRel 0)) []) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_retained_projection_handles_growing_argument
    (ht : ∥ typing view_record_env view_app_context
      (view_proj_node (view_record_scrutinee
        (view_duplicating_type_at view_name 1))) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (view_proj_node (view_record_scrutinee
        (view_duplicating_type_at view_other_name 1))) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_projection_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (view_proj_node (view_record_scrutinee view_beta)) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (view_proj_node (view_record_scrutinee (tRel 0))) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_dependent_arguments_skip_normalization {Γ}
    (ht : ∥ typing view_record_env Γ
      (tInd view_dep_ind [] [view_beta; tRel 1]) (tSort Sort.type1) ∥)
    (hu : ∥ typing view_record_env Γ
      (tInd view_dep_ind [] [tRel 0; tRel 1]) (tSort Sort.type1) ∥)
    (hAs : ∥ typing view_record_env Γ
      (tSort Sort.type1) (tSort (Sort.super Sort.type1)) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_branch_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_case_record_info view_case_record_predicate (tRel 0)
        [view_branch view_beta]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_case_record_info view_case_record_predicate (tRel 0)
        [view_branch (tRel 0)]) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_indices_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_idx_info (view_idx_pred view_beta) (tRel 0) [])
      (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_idx_info (view_idx_pred (tRel 0)) (tRel 0) [])
      (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_frame_body_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_cell_info (view_cell_pred view_beta) (tRel 0)
        [view_branch view_beta]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_cell_info (view_cell_pred (tRel 0)) (tRel 0)
        [view_branch (tRel 0)]) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

(** The two raw inputs are identical: rejecting their erased annotation
    difference would contradict reflexivity. This synthetic certified fixture
    supplies typing assumptions rather than constructing their witnesses. *)
Example partial_attempt_projection_parameters_rejected_without_normalization
    (ht : ∥ typing view_record_env view_app_context
      (view_par_proj [tInd view_record_ind [] []] (tRel 0))
      view_boxed_record ∥)
    (hu : ∥ typing view_record_env view_app_context
      (view_par_proj [view_boxed_record] (tRel 0)) view_boxed_record ∥)
    (hAs : ∥ typing view_record_env view_app_context view_boxed_record
      (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_case_parameters_rejected_without_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_cell_info (view_cell_pred (tInd view_record_ind [] []))
        (tRel 0) [view_branch (tRel 0)]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_cell_info
        (view_cell_pred (tInd view_box_ind [] [tInd view_record_ind [] []]))
        (tRel 0) [view_branch (tRel 0)]) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context (tSort Sort.type0)
      (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_dependent_frame_body_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_cell_info (view_cell_dep_pred view_beta) (tRel 0)
        [view_branch view_beta]) (tInd view_cell_ind [] [tRel 0]) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_cell_info (view_cell_dep_pred (tRel 0)) (tRel 0)
        [view_branch (tRel 0)]) (tInd view_cell_ind [] [tRel 0]) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tInd view_cell_ind [] [tRel 0]) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_frame_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_box_info (view_box_pred view_beta) (tRel 0) [])
      (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_box_info (view_box_pred (tRel 0)) (tRel 0) [])
      (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_app_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_return_congruence_skips_normalization
    (ht : ∥ typing view_record_env view_app_context
      (tCase view_case_record_info (view_case_return_predicate view_beta)
        (tRel 0) [view_branch (tRel 0)]) view_beta ∥)
    (hu : ∥ typing view_record_env view_app_context
      (tCase view_case_record_info (view_case_return_predicate (tRel 0))
        (tRel 0) [view_branch (tRel 0)]) view_beta ∥)
    (hAs : ∥ typing view_record_env view_app_context
      view_beta (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_retained_case_scrutinee_handles_growth
    (ht : ∥ typing view_record_env view_case_function_context
      (tCase view_case_info view_case_predicate
        (view_case_scrutinee (view_duplicating_type_at view_name 1)) []) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_case_function_context
      (tCase view_case_info view_case_predicate
        (view_case_scrutinee (view_duplicating_type_at view_other_name 1)) []) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_case_function_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_retained_case_parameter_handles_growth
    (ht : ∥ typing view_record_env view_case_parameter_context
      (tCase view_box_info (view_box_pred (view_duplicating_type_at view_name 1))
        (tRel 0) []) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_case_parameter_context
      (tCase view_box_info (view_box_pred (view_duplicating_type_at view_other_name 1))
        (tRel 0) []) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_case_parameter_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_retained_case_branch_handles_growth
    (ht : ∥ typing view_record_env view_case_body_context
      (tCase view_cell_info (view_cell_pred (tSort Sort.type0)) (tRel 0)
        [view_case_field_branch (view_duplicating_type view_name)]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_case_body_context
      (tCase view_cell_info (view_cell_pred (tSort Sort.type0)) (tRel 0)
        [view_case_field_branch (view_duplicating_type view_other_name)]) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_case_body_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_retained_case_return_handles_growth
    (ht : ∥ typing view_record_env view_case_return_context
      (tCase view_cell_info (view_case_growing_predicate view_name) (tRel 0)
        [view_case_field_branch (tRel 2)]) view_case_function_type ∥)
    (hu : ∥ typing view_record_env view_case_return_context
      (tCase view_cell_info (view_case_growing_predicate view_other_name) (tRel 0)
        [view_case_field_branch (tRel 2)]) view_case_function_type ∥)
    (hAs : ∥ typing view_record_env view_case_return_context
      view_case_function_type (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_retained_fix_body_handles_growth
    (ht : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (tFix (view_fix_growth_block view_name) 0) view_fix_growth_type ∥)
    (hu : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (tFix (view_fix_growth_block view_other_name) 0) view_fix_growth_type ∥)
    (hAs : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      view_fix_growth_type (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_retained_fix_spine_argument_handles_growth
    (ht : ∥ typing view_record_env view_fix_argument_context
      (view_fix_applied view_name) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_fix_argument_context
      (view_fix_applied view_other_name) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_fix_argument_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_retained_mutual_fix_second_body_skips_normalization
    (ht : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (tFix (view_mutual_fix_block view_name) 1) view_fix_growth_type ∥)
    (hu : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      (tFix (view_mutual_fix_block view_other_name) 1) view_fix_growth_type ∥)
    (hAs : ∥ typing view_record_env [vass view_name Sort.type1 (tSort Sort.type0)]
      view_fix_growth_type (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_retained_case_parameter_and_branch_reduce_together
    (ht : ∥ typing view_record_env view_case_body_context
      (tCase view_cell_info (view_cell_pred view_beta) (tRel 0)
        [view_case_field_branch (view_duplicating_type view_name)]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_record_env view_case_body_context
      (tCase view_cell_info (view_cell_pred (tRel 0)) (tRel 0)
        [view_case_field_branch (view_duplicating_type view_other_name)]) (tSort Sort.type0) ∥)
    (hAs : ∥ typing view_record_env view_case_body_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End FamilyTests4.

Section FamilyTests5.

Context (wfΣ : ∥ wf view_dependent_record_env ∥) (hInj : ∥ Property1 view_dependent_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_dependent_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_dependent_record_env ∥).


Example partial_attempt_dependent_record_eta_skips_normalization
    (ht : ∥ typing view_dependent_record_env
      [vass view_name Sort.type1 view_dependent_record_type]
      (tRel 0) view_dependent_record_type ∥)
    (hu : ∥ typing view_dependent_record_env
      [vass view_name Sort.type1 view_dependent_record_type]
      view_dependent_record_value view_dependent_record_type ∥)
    (hAs : ∥ typing view_dependent_record_env
      [vass view_name Sort.type1 view_dependent_record_type]
      view_dependent_record_type (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End FamilyTests5.

Section FamilyTests6.

Context (wfΣ : ∥ wf view_empty_record_env ∥) (hInj : ∥ Property1 view_empty_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_empty_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_empty_record_env ∥).


Example partial_attempt_empty_record_stuck_values_skip_normalization
    (ht : ∥ typing view_empty_record_env
      [vass view_name Sort.type1 view_empty_record_type;
       vass view_name Sort.type1 view_empty_record_type]
      (tRel 0) view_empty_record_type ∥)
    (hu : ∥ typing view_empty_record_env
      [vass view_name Sort.type1 view_empty_record_type;
       vass view_name Sort.type1 view_empty_record_type]
      (tRel 1) view_empty_record_type ∥)
    (hAs : ∥ typing view_empty_record_env
      [vass view_name Sort.type1 view_empty_record_type;
       vass view_name Sort.type1 view_empty_record_type]
      view_empty_record_type (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hAs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hAs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End FamilyTests6.

Section FamilyTests7.

Context (wfΣ : ∥ wf component_singleton_extra_env ∥) (hInj : ∥ Property1 component_singleton_extra_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_extra_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_extra_env ∥).


Example partial_attempt_stuck_singleton_branch_congruence
    (ht : ∥ typing component_singleton_extra_env component_failed_guard_context
      component_failed_guard_case (component_I component_true) ∥)
    (hu : ∥ typing component_singleton_extra_env component_failed_guard_context
      component_stuck_case_zeta (component_I component_true) ∥)
    (hs : ∥ typing component_singleton_extra_env component_failed_guard_context
      (component_I component_true) (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_stuck_singleton_branch_refutation
    (ht : ∥ typing component_singleton_extra_env component_failed_guard_two_values
      (component_stuck_case (tRel 1)) (component_I component_true) ∥)
    (hu : ∥ typing component_singleton_extra_env component_failed_guard_two_values
      (component_stuck_case (tRel 2)) (component_I component_true) ∥)
    (hs : ∥ typing component_singleton_extra_env component_failed_guard_two_values
      (component_I component_true) (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End FamilyTests7.

Section ConstantInstances.

Context (wfΣ : ∥ wf view_const_env ∥) (hInj : ∥ Property1 view_const_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_const_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_const_env ∥).


Example partial_attempt_constant_instances_under_constraints {Γ}
    (ht : ∥ typing view_const_env Γ (tConst view_const_kn [view_univ_a]) (tSort Sort.type0) ∥)
    (hu : ∥ typing view_const_env Γ (tConst view_const_kn [view_univ_b]) (tSort Sort.type0) ∥)
    (hs : ∥ typing view_const_env Γ (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End ConstantInstances.

Section DistinctInstances.

Context (wfΣ : ∥ wf attempt_distinct_instance_env ∥)
  (hInj : ∥ Property1 attempt_distinct_instance_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_distinct_instance_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_distinct_instance_env ∥).


Example partial_attempt_constant_distinct_instances {Γ}
    (ht : ∥ typing attempt_distinct_instance_env Γ
      (tConst view_const_kn [view_univ_a]) (tSort Sort.type0) ∥)
    (hu : ∥ typing attempt_distinct_instance_env Γ
      (tConst view_const_kn [view_univ_b]) (tSort Sort.type0) ∥)
    (hs : ∥ typing attempt_distinct_instance_env Γ (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End DistinctInstances.

Section RecursiveFrames.

Context (wfΣ : ∥ wf component_recursive_env ∥) (hInj : ∥ Property1 component_recursive_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_recursive_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_recursive_env ∥).


Example partial_attempt_fix_different_recursive_arguments
    (ht : ∥ typing component_recursive_env []
      (tFix (component_fix_two_block component_false) 0) component_fix_two_type ∥)
    (hu : ∥ typing component_recursive_env [] (tFix attempt_fix_other_rarg 0) component_fix_two_type ∥)
    (hs : ∥ typing component_recursive_env [] component_fix_two_type (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End RecursiveFrames.

Section RecursiveMetadata.

Context (wfΣ : ∥ wf attempt_metadata_env ∥) (hInj : ∥ Property1 attempt_metadata_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_metadata_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_metadata_env ∥).


Example partial_attempt_fix_convertible_stored_sorts
    (ht : ∥ typing attempt_metadata_env component_value_context
      (component_fix_apply [component_fix_def component_false] (tRel 0)) component_B ∥)
    (hu : ∥ typing attempt_metadata_env component_value_context
      (component_fix_apply [attempt_change_sort attempt_metadata_sort
        (component_fix_def component_zeta_false)] (tRel 0)) component_B ∥)
    (hs : ∥ typing attempt_metadata_env component_value_context component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_cofix_convertible_stored_sorts
    (ht : ∥ typing attempt_metadata_env []
      (tCoFix [component_cofix_def component_false] 0) component_C ∥)
    (hu : ∥ typing attempt_metadata_env []
      (tCoFix [attempt_change_sort attempt_metadata_sort
        (component_cofix_def component_zeta_false)] 0) component_C ∥)
    (hs : ∥ typing attempt_metadata_env [] component_C (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_cofix_convertible_sorts_still_refutes_bodies
    (ht : ∥ typing attempt_metadata_env []
      (tCoFix [component_cofix_def component_false] 0) component_C ∥)
    (hu : ∥ typing attempt_metadata_env []
      (tCoFix [attempt_change_sort attempt_metadata_sort
        (component_cofix_def component_true)] 0) component_C ∥)
    (hs : ∥ typing attempt_metadata_env [] component_C (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End RecursiveMetadata.

Section InstantiatedTelescopes.

Context (wfΣ : ∥ wf attempt_poly_env ∥) (hInj : ∥ Property1 attempt_poly_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_poly_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_poly_env ∥).


Example partial_attempt_ind_convertible_telescope_annotations
    (ht : ∥ typing attempt_poly_env attempt_poly_context
      (tInd attempt_poly_ind [view_univ_a] [tRel 0]) (tSort (sType view_univ_a)) ∥)
    (hu : ∥ typing attempt_poly_env attempt_poly_context
      (tInd attempt_poly_ind [view_univ_b] [tRel 0]) (tSort (sType view_univ_a)) ∥)
    (hs : ∥ typing attempt_poly_env attempt_poly_context
      (tSort (sType view_univ_a)) (tSort (Sort.super (sType view_univ_a))) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_constructor_convertible_telescope_annotations
    (ht : ∥ typing attempt_poly_env attempt_poly_value_context
      (tConstruct attempt_poly_ind 0 [view_univ_a] [tRel 1; tRel 0])
      (tInd attempt_poly_ind [view_univ_a] [tRel 1]) ∥)
    (hu : ∥ typing attempt_poly_env attempt_poly_value_context
      (tConstruct attempt_poly_ind 0 [view_univ_b] [tRel 1; tRel 0])
      (tInd attempt_poly_ind [view_univ_a] [tRel 1]) ∥)
    (hs : ∥ typing attempt_poly_env attempt_poly_value_context
      (tInd attempt_poly_ind [view_univ_a] [tRel 1]) (tSort (sType view_univ_a)) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End InstantiatedTelescopes.

Section ProjectionInstances.

Context (wfΣ : ∥ wf view_instance_env ∥) (hInj : ∥ Property1 view_instance_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn view_instance_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity view_instance_env ∥).


Example partial_attempt_projection_convertible_instances
    (ht : ∥ typing view_instance_env
      [vass view_name Sort.type1 (tInd view_record_ind [view_univ_a] [])]
      (tProj (mkProjection view_record_ind 0 0) [view_univ_a] [] Sort.type1 (tRel 0))
      (tSort Sort.type0) ∥)
    (hu : ∥ typing view_instance_env
      [vass view_name Sort.type1 (tInd view_record_ind [view_univ_a] [])]
      (tProj (mkProjection view_record_ind 0 0) [view_univ_b] [] Sort.type1 (tRel 0))
      (tSort Sort.type0) ∥)
    (hs : ∥ typing view_instance_env
      [vass view_name Sort.type1 (tInd view_record_ind [view_univ_a] [])]
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End ProjectionInstances.

Section BranchNames.

Context (wfΣ : ∥ wf component_env ∥) (hInj : ∥ Property1 component_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_env ∥).


Example partial_attempt_branch_names_do_not_block_acceptance
    (ht : ∥ typing component_env component_param_context
      (component_param_case component_B component_false) component_B ∥)
    (hu : ∥ typing component_env component_param_context
      (attempt_alpha_param_case component_B component_zeta_false) component_B ∥)
    (hs : ∥ typing component_env component_param_context component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_branch_names_do_not_block_refutation
    (ht : ∥ typing component_env component_param_context
      (component_param_case component_B component_false) component_B ∥)
    (hu : ∥ typing component_env component_param_context
      (attempt_alpha_param_case component_zeta_B component_true) component_B ∥)
    (hs : ∥ typing component_env component_param_context component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End BranchNames.

Section RecursiveIndices.

Context (wfΣ : ∥ wf component_recursive_env ∥) (hInj : ∥ Property1 component_recursive_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_recursive_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_recursive_env ∥).


Example partial_attempt_distinct_opaque_cofix_indices
    (ht : ∥ typing component_recursive_env []
      (tCoFix (component_mutual_cofix_block component_true) 0) component_C ∥)
    (hu : ∥ typing component_recursive_env []
      (tCoFix (component_mutual_cofix_block component_true) 1) component_C ∥)
    (hs : ∥ typing component_recursive_env [] component_C (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End RecursiveIndices.

Section PairedGuards.

Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).


Example partial_attempt_distinct_dependent_guards
    (ht : ∥ typing component_singleton_env component_singleton_dependent_context
      (attempt_guard_chain false 1 (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (hu : ∥ typing component_singleton_env component_singleton_dependent_context
      (attempt_guard_chain true 1 (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (hs : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_ByProof (tRel 0)) (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_distinct_nested_guards
    (ht : ∥ typing component_singleton_env component_singleton_dependent_context
      (attempt_guard_chain false 3 (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (hu : ∥ typing component_singleton_env component_singleton_dependent_context
      (attempt_guard_chain true 2 (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (hs : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_ByProof (tRel 0)) (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_distinct_guards_preserve_refutations
    (ht : ∥ typing component_singleton_env
      (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_chain false 2 (tRel 1)) (component_ByProof (tRel 0)) ∥)
    (hu : ∥ typing component_singleton_env
      (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_chain true 3 (tRel 2)) (component_ByProof (tRel 0)) ∥)
    (hs : ∥ typing component_singleton_env
      (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (component_ByProof (tRel 0)) (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End PairedGuards.

Section PairedGuardComponents.

Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).


Example partial_attempt_distinct_guards_in_application_arguments
    (ht : ∥ typing component_singleton_env attempt_guard_family_context
      (attempt_guard_family_application false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_family_context
      (attempt_guard_family_application true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_family_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_distinct_guards_under_product_binders
    (ht : ∥ typing component_singleton_env attempt_guard_family_context
      (attempt_guard_product false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_family_context
      (attempt_guard_product true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_family_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_distinct_guards_under_function_eta
    (ht : ∥ typing component_singleton_env attempt_guard_family_context
      (attempt_guard_function false) attempt_guard_function_type ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_family_context
      (attempt_guard_function true) attempt_guard_function_type ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_family_context
      attempt_guard_function_type (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_distinct_guards_in_constructor_arguments
    (ht : ∥ typing component_singleton_env component_singleton_dependent_context
      (attempt_guard_constructor false 2 (tRel 1)) (component_P (component_ByProof (tRel 0))) ∥)
    (hu : ∥ typing component_singleton_env component_singleton_dependent_context
      (attempt_guard_constructor true 3 (tRel 1)) (component_P (component_ByProof (tRel 0))) ∥)
    (hs : ∥ typing component_singleton_env component_singleton_dependent_context
      (component_P (component_ByProof (tRel 0))) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_distinct_constructor_guards_preserve_refutations
    (ht : ∥ typing component_singleton_env
      (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_constructor false 2 (tRel 1)) (component_P (component_ByProof (tRel 0))) ∥)
    (hu : ∥ typing component_singleton_env
      (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_constructor true 3 (tRel 2)) (component_P (component_ByProof (tRel 0))) ∥)
    (hs : ∥ typing component_singleton_env
      (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (component_P (component_ByProof (tRel 0))) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_distinct_guards_in_inductive_arguments
    (ht : ∥ typing component_singleton_env attempt_guard_family_context
      (component_P (attempt_guard_family_application false)) (tSort Sort.type1) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_family_context
      (component_P (attempt_guard_family_application true)) (tSort Sort.type1) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_family_context
      (tSort Sort.type1) (tSort (Sort.super Sort.type1)) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End PairedGuardComponents.

Section CaseSortMetadata.

Context (wfΣ : ∥ wf attempt_metadata_env ∥) (hInj : ∥ Property1 attempt_metadata_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_metadata_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_metadata_env ∥).


Example partial_attempt_case_convertible_predicate_sorts
    (ht : ∥ typing attempt_metadata_env component_value_context
      (component_value_case (tRel 0) component_true) component_B ∥)
    (hu : ∥ typing attempt_metadata_env component_value_context
      (attempt_case_metadata [] attempt_metadata_sort
        (component_value_case (tRel 0) component_true)) component_B ∥)
    (hs : ∥ typing attempt_metadata_env component_value_context component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_case_convertible_sorts_with_changed_branch
    (ht : ∥ typing attempt_metadata_env component_value_context
      (component_value_case (tRel 0) component_false) component_B ∥)
    (hu : ∥ typing attempt_metadata_env component_value_context
      (attempt_case_metadata [] attempt_metadata_sort
        (component_value_case (tRel 0) component_zeta_false)) component_B ∥)
    (hs : ∥ typing attempt_metadata_env component_value_context component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_case_convertible_sorts_refute_changed_branch
    (ht : ∥ typing attempt_metadata_env component_value_context
      (component_value_case (tRel 0) component_true) component_B ∥)
    (hu : ∥ typing attempt_metadata_env component_value_context
      (attempt_case_metadata [] attempt_metadata_sort
        (component_value_case (tRel 0) component_zeta_false)) component_B ∥)
    (hs : ∥ typing attempt_metadata_env component_value_context component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End CaseSortMetadata.

Section CaseInstanceMetadata.

Context (wfΣ : ∥ wf attempt_poly_env ∥) (hInj : ∥ Property1 attempt_poly_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_poly_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_poly_env ∥).


Example partial_attempt_case_convertible_instances_and_sorts
    (ht : ∥ typing attempt_poly_env attempt_poly_case_context
      (attempt_poly_case [view_univ_a] (sType view_univ_a)) (tRel 1) ∥)
    (hu : ∥ typing attempt_poly_env attempt_poly_case_context
      (attempt_poly_case [view_univ_b] (sType view_univ_b)) (tRel 1) ∥)
    (hs : ∥ typing attempt_poly_env attempt_poly_case_context (tRel 1) (tSort (sType view_univ_a)) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_case_convertible_instances_with_changed_branch
    (ht : ∥ typing attempt_poly_env attempt_poly_case_context
      (attempt_poly_case [view_univ_a] (sType view_univ_a)) (tRel 1) ∥)
    (hu : ∥ typing attempt_poly_env attempt_poly_case_context
      (attempt_poly_case_zeta_branch [view_univ_b] (sType view_univ_b)) (tRel 1) ∥)
    (hs : ∥ typing attempt_poly_env attempt_poly_case_context (tRel 1) (tSort (sType view_univ_a)) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End CaseInstanceMetadata.

Section PairedGuardRecord.

Context (wfΣ : ∥ wf attempt_guard_record_env ∥) (hInj : ∥ Property1 attempt_guard_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_guard_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_guard_record_env ∥).


Example partial_attempt_distinct_guards_under_record_eta
    (ht : ∥ typing attempt_guard_record_env attempt_guard_family_context
      (attempt_guard_record false) view_record_type ∥)
    (hu : ∥ typing attempt_guard_record_env attempt_guard_family_context
      (attempt_guard_record true) view_record_type ∥)
    (hs : ∥ typing attempt_guard_record_env attempt_guard_family_context
      view_record_type (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End PairedGuardRecord.

Section PairedGuardCases.

Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).


Example partial_attempt_distinct_guards_in_case_branches
    (ht : ∥ typing component_singleton_env attempt_guard_case_context
      (attempt_guard_case (attempt_guard_family_application false) (tSort sSProp)) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_case_context
      (attempt_guard_case (attempt_guard_family_application true) (tSort sSProp)) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_case_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_distinct_guards_in_later_case_branch_refute
    (ht : ∥ typing component_singleton_env
      (attempt_guard_case_context ++ [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_case (tSort sSProp) (attempt_guard_family_application false)) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env
      (attempt_guard_case_context ++ [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_case (tSort sSProp) attempt_guard_other_argument) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env
      (attempt_guard_case_context ++ [vass component_name Sort.type0 (component_ByProof component_unit)])
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_distinct_guards_in_converted_branch_contexts
    (ht : ∥ typing component_singleton_env attempt_guard_param_case_context
      (attempt_guard_param_case component_B false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_param_case_context
      (attempt_guard_param_case component_zeta_B true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_param_case_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End PairedGuardCases.

Section PairedGuardCaseMetadata.

Context (wfΣ : ∥ wf attempt_guard_case_metadata_env ∥) (hInj : ∥ Property1 attempt_guard_case_metadata_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_guard_case_metadata_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_guard_case_metadata_env ∥).


Example partial_attempt_distinct_guards_in_cases_with_convertible_sorts
    (ht : ∥ typing attempt_guard_case_metadata_env attempt_guard_case_context
      (attempt_guard_case (attempt_guard_family_application false) (tSort sSProp)) (tSort Sort.type0) ∥)
    (hu : ∥ typing attempt_guard_case_metadata_env attempt_guard_case_context
      (attempt_case_metadata [] (Sort.super attempt_metadata_sort)
        (attempt_guard_case (attempt_guard_family_application true) (tSort sSProp))) (tSort Sort.type0) ∥)
    (hs : ∥ typing attempt_guard_case_metadata_env attempt_guard_case_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End PairedGuardCaseMetadata.

Section PairedGuardProjections.

Context (wfΣ : ∥ wf attempt_guard_record_env ∥) (hInj : ∥ Property1 attempt_guard_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_guard_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_guard_record_env ∥).


Example partial_attempt_distinct_guards_in_projection_parameters
    (ht : ∥ typing attempt_guard_record_env attempt_guard_projection_context
      (attempt_guard_parameter_projection false) (lift0 1 (attempt_guard_family_application false)) ∥)
    (hu : ∥ typing attempt_guard_record_env attempt_guard_projection_context
      (attempt_guard_parameter_projection true) (lift0 1 (attempt_guard_family_application false)) ∥)
    (hs : ∥ typing attempt_guard_record_env attempt_guard_projection_context
      (lift0 1 (attempt_guard_family_application false)) (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_distinct_guards_in_projection_scrutinees
    (ht : ∥ typing attempt_guard_record_env attempt_guard_observer_context
      (attempt_guard_observed_projection false (tRel 1)) component_B ∥)
    (hu : ∥ typing attempt_guard_record_env attempt_guard_observer_context
      (attempt_guard_observed_projection true (tRel 1)) component_B ∥)
    (hs : ∥ typing attempt_guard_record_env attempt_guard_observer_context component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_distinct_guards_in_projection_scrutinees_refute
    (ht : ∥ typing attempt_guard_record_env attempt_guard_observer_context
      (attempt_guard_observed_projection false (tRel 1)) component_B ∥)
    (hu : ∥ typing attempt_guard_record_env attempt_guard_observer_context
      (attempt_guard_observed_projection true (tRel 3)) component_B ∥)
    (hs : ∥ typing attempt_guard_record_env attempt_guard_observer_context component_B (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End PairedGuardProjections.

Section PairedGuardNestedCase.

Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).


Example partial_attempt_distinct_guards_in_nested_case_scrutinees
    (ht : ∥ typing component_singleton_env attempt_guard_nested_case_context
      (attempt_guard_nested_case false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_nested_case_context
      (attempt_guard_nested_case true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_nested_case_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End PairedGuardNestedCase.

Section PairedGuardFixpoints.

Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).


Example partial_attempt_distinct_guards_in_nonrecursive_fix_argument
    (ht : ∥ typing component_singleton_env attempt_guard_fix_context
      (attempt_guard_fix_application false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_fix_context
      (attempt_guard_fix_application true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_fix_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_distinct_guards_in_fix_bodies
    (ht : ∥ typing component_singleton_env attempt_guard_case_context
      (attempt_guard_fix_body false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_case_context
      (attempt_guard_fix_body true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_case_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_distinct_guards_in_fix_arguments_refute
    (ht : ∥ typing component_singleton_env (attempt_guard_fix_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_fix_application false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env (attempt_guard_fix_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (tApp component_name Sort.type0 Sort.type1 (component_ByProof (tRel 0)) (tSort Sort.type0)
        (tApp component_name Sort.type0 Sort.type1 component_B attempt_guard_fix_inner
          (tFix attempt_guard_fix_block 0) (tRel 2))
        (attempt_guard_chain true 2 (tRel 3))) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env (attempt_guard_fix_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End PairedGuardFixpoints.

Section PairedGuardCofixpoints.

Context (wfΣ : ∥ wf attempt_guard_cofix_env ∥) (hInj : ∥ Property1 attempt_guard_cofix_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_guard_cofix_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_guard_cofix_env ∥).


Example partial_attempt_distinct_guards_in_cofix_arguments
    (ht : ∥ typing attempt_guard_cofix_env component_singleton_dependent_context
      (attempt_guard_cofix_application false (tRel 1)) component_C ∥)
    (hu : ∥ typing attempt_guard_cofix_env component_singleton_dependent_context
      (attempt_guard_cofix_application true (tRel 1)) component_C ∥)
    (hs : ∥ typing attempt_guard_cofix_env component_singleton_dependent_context component_C (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_total_distinct_guards_in_cofix_arguments
    (ht : ∥ typing attempt_guard_cofix_env component_singleton_dependent_context
      (attempt_guard_cofix_application false (tRel 1)) component_C ∥)
    (hu : ∥ typing attempt_guard_cofix_env component_singleton_dependent_context
      (attempt_guard_cofix_application true (tRel 1)) component_C ∥)
    (hs : ∥ typing attempt_guard_cofix_env component_singleton_dependent_context component_C (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_complete_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_distinct_guards_in_cofix_bodies
    (ht : ∥ typing attempt_guard_cofix_env attempt_guard_nested_case_context
      (tCoFix (attempt_guard_cofix_body_block false) 0) component_C ∥)
    (hu : ∥ typing attempt_guard_cofix_env attempt_guard_nested_case_context
      (tCoFix (attempt_guard_cofix_body_block true) 0) component_C ∥)
    (hs : ∥ typing attempt_guard_cofix_env attempt_guard_nested_case_context component_C (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_distinct_guards_in_cofix_arguments_refute
    (ht : ∥ typing attempt_guard_cofix_env (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_cofix_application false (tRel 1)) component_C ∥)
    (hu : ∥ typing attempt_guard_cofix_env (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_cofix_application true (tRel 2)) component_C ∥)
    (hs : ∥ typing attempt_guard_cofix_env (component_singleton_dependent_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)]) component_C (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End PairedGuardCofixpoints.

Section PairedGuardFunctionAnnotations.

Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).


Example partial_attempt_function_eta_with_convertible_assigned_products
    (ht : ∥ typing component_singleton_env attempt_guard_function_observer_context
      (attempt_guard_observe_function (component_ByProof component_unit) false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_function_observer_context
      (attempt_guard_observe_function (component_ByProof (tRel 0)) true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_function_observer_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_total_function_eta_with_convertible_assigned_products
    (ht : ∥ typing component_singleton_env attempt_guard_function_observer_context
      (attempt_guard_observe_function (component_ByProof component_unit) false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_function_observer_context
      (attempt_guard_observe_function (component_ByProof (tRel 0)) true) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_function_observer_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_complete_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_function_eta_with_convertible_products_refutes_bodies
    (ht : ∥ typing component_singleton_env (attempt_guard_function_observer_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_observe_function (component_ByProof component_unit) false) (tSort Sort.type0) ∥)
    (hu : ∥ typing component_singleton_env (attempt_guard_function_observer_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (tApp component_name Sort.type1 Sort.type1
        (attempt_guard_function_domain (component_ByProof (tRel 0))) (tSort Sort.type0) (tRel 3)
        (tLambda component_name Sort.type0 Sort.type1 (component_ByProof (tRel 0)) (tSort Sort.type0)
          (lift0 1 attempt_guard_other_argument))) (tSort Sort.type0) ∥)
    (hs : ∥ typing component_singleton_env (attempt_guard_function_observer_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End PairedGuardFunctionAnnotations.

Section PairedGuardRecordAnnotations.

Context (wfΣ : ∥ wf attempt_guard_record_env ∥) (hInj : ∥ Property1 attempt_guard_record_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn attempt_guard_record_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity attempt_guard_record_env ∥).


Example partial_attempt_record_eta_with_convertible_assigned_parameters
    (ht : ∥ typing attempt_guard_record_env attempt_guard_record_observer_context
      (attempt_guard_observe_record false false) (tSort Sort.type0) ∥)
    (hu : ∥ typing attempt_guard_record_env attempt_guard_record_observer_context
      (attempt_guard_observe_record true true) (tSort Sort.type0) ∥)
    (hs : ∥ typing attempt_guard_record_env attempt_guard_record_observer_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_total_record_eta_with_convertible_assigned_parameters
    (ht : ∥ typing attempt_guard_record_env attempt_guard_record_observer_context
      (attempt_guard_observe_record false false) (tSort Sort.type0) ∥)
    (hu : ∥ typing attempt_guard_record_env attempt_guard_record_observer_context
      (attempt_guard_observe_record true true) (tSort Sort.type0) ∥)
    (hs : ∥ typing attempt_guard_record_env attempt_guard_record_observer_context
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some true /\
  family_complete_answer wfΣ hInj hNorm hComparison ht hu hs = Some true.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

Example partial_attempt_record_eta_with_convertible_parameters_refutes_fields
    (ht : ∥ typing attempt_guard_record_env (attempt_guard_record_observer_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (attempt_guard_observe_record false false) (tSort Sort.type0) ∥)
    (hu : ∥ typing attempt_guard_record_env (attempt_guard_record_observer_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (tApp component_name Sort.type1 Sort.type1
        (attempt_guard_parameterized_record (component_ByProof (tRel 0))) (tSort Sort.type0) (tRel 3)
        (tApp component_name Sort.type0 Sort.type1 (component_ByProof (tRel 0))
          (attempt_guard_parameterized_record (component_ByProof (tRel 1))) (tRel 2)
          (attempt_guard_chain true 2 (tRel 4)))) (tSort Sort.type0) ∥)
    (hs : ∥ typing attempt_guard_record_env (attempt_guard_record_observer_context ++
        [vass component_name Sort.type0 (component_ByProof component_unit)])
      (tSort Sort.type0) (tSort Sort.type1) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End PairedGuardRecordAnnotations.

Section PairedGuardRecursiveMetadata.

Context (wfΣ : ∥ wf component_singleton_env ∥) (hInj : ∥ Property1 component_singleton_env ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn component_singleton_env ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity component_singleton_env ∥).


Example partial_attempt_recursive_metadata_refutation_after_paired_codomain_guards
    (ht : ∥ typing component_singleton_env attempt_guard_recursive_result_context
      (attempt_guard_recursive_result_application false 0) (attempt_guard_recursive_result false) ∥)
    (hu : ∥ typing component_singleton_env attempt_guard_recursive_result_context
      (attempt_guard_recursive_result_application true 1) (attempt_guard_recursive_result false) ∥)
    (hs : ∥ typing component_singleton_env attempt_guard_recursive_result_context
      (attempt_guard_recursive_result false) (tSort Sort.type0) ∥) :
  partial_family_answer wfΣ hInj hNorm hComparison ht hu hs ↦ Some false /\
  family_attempt_answer wfΣ hInj hNorm hComparison ht hu hs = Some false.
Proof. split; [apply template_partial_graph_value; unfold graph; template_graph | reflexivity]. Qed.

End PairedGuardRecursiveMetadata.
End TemplateConversionPartialParityTests.

(** * [TemplateConversionPartialTransportTests] *)
From MetaRocq.PCUIC Require PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICWfUniverses PCUICRenameDef PCUICSigmaCalculus PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require PCUICNormalRenaming.
From MetaRocq.SafeChecker Require TemplateConversionFoundations TemplateConversionPrincipalReaders TemplateConversionHeadRanks TemplateConversionPartialProofs PartialFixpointGraph TemplateConversionVerdicts.
From Stdlib Require ssreflect.
Module TemplateConversionPartialTransportTests.
Arguments existT {A P}.
(** A dependent declaration type: let T := A in (T -> T). Reading [f x]
    crosses the declarations of both f and x before exposing the product. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICWfUniverses PCUICRenameDef PCUICSigmaCalculus PCUICLiftSubst.
Import PCUICNormalCertificate PCUICNormalRenaming.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionDirectTests.TemplateConversionTypedTests TemplateConversionFoundations.TemplateConversionHeadReduction TemplateConversionPartial TemplateConversionPrincipalReaders.TemplateConversionPartialTransport TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionPartialTests TemplateConversionPartialProofs.TemplateConversionPartialGraph TemplateConversionPartialProofs.TemplateConversionPartialReduction TemplateConversionPartialProofs.TemplateConversionPartialEndpoint PartialFixpointGraph.
Import TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Definition transport_dependent_product :=
 tProd typed_test_name Sort.type0 Sort.type0 (tRel 0) (tRel 1).
Definition transport_dependent_product_sort := Sort.sort_of_product Sort.type0 Sort.type0.
Definition transport_dependent_type :=
 tLetIn typed_test_name (Sort.super Sort.type0) (tRel 0) (tSort Sort.type0)
   transport_dependent_product (tSort transport_dependent_product_sort).
Definition transport_dependent_function_decl :=
 vass typed_test_name transport_dependent_product_sort transport_dependent_type.
Definition transport_dependent_argument_decl := vass typed_test_name Sort.type0 (tRel 1).
Definition transport_dependent_context :=
 transport_dependent_argument_decl :: transport_dependent_function_decl :: typed_test_context.
Definition transport_dependent_application :=
 tApp typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3) (tRel 1) (tRel 0).

Section Typed.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma transport_dependent_assumption Γ A (typed : typing Σ Γ A (tSort Sort.type0)) :
 lift_typing typing Σ Γ (j_vass_s typed_test_name A Sort.type0).
Proof. split; [exact tt|]. exists Sort.type0. split; [exact typed|]. now split. Qed.

Definition transport_dependent_let_decl :=
 vdef typed_test_name (Sort.super Sort.type0) (tRel 0) (tSort Sort.type0).

Lemma transport_dependent_let_wf :
 wf_local Σ (transport_dependent_let_decl :: typed_test_context).
Proof.
 constructor; [exact typed_test_context_wf|].
 split; [exact typed_test_left|]. exists (Sort.super Sort.type0).
 split; [exact typed_test_sorted|]. now split.
Qed.

Lemma transport_dependent_body_sorted :
 typing Σ (transport_dependent_let_decl :: typed_test_context)
   transport_dependent_product (tSort transport_dependent_product_sort).
Proof.
 assert (domain : typing Σ (transport_dependent_let_decl :: typed_test_context) (tRel 0) (tSort Sort.type0)).
 { exact (type_Rel Σ _ 0 _ transport_dependent_let_wf eq_refl). }
 pose proof (declaration := transport_dependent_assumption _ _ domain).
 apply type_Prod; [exact declaration|].
 exact (type_Rel Σ _ 1 transport_dependent_let_decl
   (localenv_cons_abs transport_dependent_let_wf declaration) eq_refl).
Qed.

Lemma transport_dependent_conversion :
 cumulSpec0 typing Σ typed_test_context Conv transport_dependent_type
   transport_dependent_product (tSort transport_dependent_product_sort).
Proof.
 assert (declaration : lift_typing typing Σ typed_test_context
   (Judge (Some (tRel 0)) (tSort Sort.type0) (Some (Sort.super Sort.type0)) (Some Relevant))).
 { split; [exact typed_test_left|]. exists (Sort.super Sort.type0).
   split; [exact typed_test_sorted|]. now split. }
 exact (cumul_zeta typing Σ typed_test_context Conv typed_test_name (tSort Sort.type0)
   transport_dependent_product (tRel 0) (tSort transport_dependent_product_sort)
   (Sort.super Sort.type0) (Sort.super transport_dependent_product_sort) declaration transport_dependent_body_sorted
   (type_Sort Σ _ transport_dependent_product_sort transport_dependent_let_wf
     (wf_sort_product (wf_sort_type0 Σ) (wf_sort_type0 Σ)))).
Qed.

Lemma transport_dependent_context_wf : wf_local Σ transport_dependent_context.
Proof.
 assert (function_context : wf_local Σ (transport_dependent_function_decl :: typed_test_context)).
 { constructor; [exact typed_test_context_wf|]. split; [exact tt|].
   exists transport_dependent_product_sort. split.
   - exact (cumul_typing wfΣ _ Conv _ _ _ transport_dependent_conversion).1.
   - split; reflexivity. }
 constructor; [exact function_context|]. apply transport_dependent_assumption.
 exact (type_Rel Σ _ 1 typed_test_decl function_context eq_refl).
Qed.

Lemma transport_dependent_application_with_argument_typed a
 (argument : typing Σ transport_dependent_context a (tRel 2)) :
 typing Σ transport_dependent_context
   (tApp typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3) (tRel 1) a) (tRel 2).
Proof.
 pose proof (renaming := template_declaration_prefix_renaming transport_dependent_context
   transport_dependent_context_wf 1 transport_dependent_function_decl eq_refl).
 pose proof (converted := nren_cumul renaming
   (cumul_typing wfΣ _ Conv _ _ _ transport_dependent_conversion).1 transport_dependent_conversion).
 change (cumulSpec0 typing Σ transport_dependent_context Conv
   (rename (lift_renaming 2 0) transport_dependent_type)
   (rename (lift_renaming 2 0) transport_dependent_product) (tSort transport_dependent_product_sort)) in converted.
 rw -!lift_rename in converted.
 assert (function : typing Σ transport_dependent_context (tRel 1)
   (tProd typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3))).
 { eapply type_Cumul.
   - exact (type_Rel Σ _ 1 transport_dependent_function_decl transport_dependent_context_wf eq_refl).
   - exact (cumul_typing wfΣ _ Conv _ _ _ converted).2.
   - exact converted. }
 assert (domain : typing Σ transport_dependent_context (tRel 2) (tSort Sort.type0)).
 { exact (type_Rel Σ _ 2 typed_test_decl transport_dependent_context_wf eq_refl). }
 pose proof (declaration := transport_dependent_assumption _ _ domain).
 change (typing Σ transport_dependent_context
   (tApp typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3) (tRel 1) a) ((tRel 3){0 := a})).
 apply type_App; [exact declaration| |exact function|].
 - exact (type_Rel Σ _ 3 typed_test_decl
     (localenv_cons_abs transport_dependent_context_wf declaration) eq_refl).
 - exact argument.
Qed.

Lemma transport_dependent_application_typed :
 typing Σ transport_dependent_context transport_dependent_application (tRel 2).
Proof.
 apply transport_dependent_application_with_argument_typed.
 exact (type_Rel Σ _ 0 transport_dependent_argument_decl transport_dependent_context_wf eq_refl).
Qed.

Definition transport_dependent_identity_let a :=
 tLetIn typed_test_name Sort.type0 a (tRel 2) (tRel 0) (tRel 3).
Definition transport_dependent_delayed_argument :=
 transport_dependent_identity_let (transport_dependent_identity_let (tRel 0)).

Lemma transport_dependent_identity_let_typed a
 (typed : typing Σ transport_dependent_context a (tRel 2)) :
 typing Σ transport_dependent_context (transport_dependent_identity_let a) (tRel 2).
Proof.
 assert (declaration : lift_typing typing Σ transport_dependent_context
   (Judge (Some a) (tRel 2) (Some Sort.type0) (Some Relevant))).
 { split; [exact typed|]. exists Sort.type0. split.
   - exact (type_Rel Σ _ 2 typed_test_decl transport_dependent_context_wf eq_refl).
   - split; reflexivity. }
 pose proof (extended := localenv_cons_def (na := typed_test_name) transport_dependent_context_wf declaration).
 change (typing Σ transport_dependent_context (transport_dependent_identity_let a) ((tRel 3){0 := a})).
 eapply type_LetIn; [exact declaration| |].
 - exact (type_Rel Σ _ 3 typed_test_decl extended eq_refl).
 - exact (type_Rel Σ _ 0 _ extended eq_refl).
Qed.

Lemma transport_dependent_delayed_application_typed :
 typing Σ transport_dependent_context
   (tApp typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3) (tRel 1)
     transport_dependent_delayed_argument) (tRel 2).
Proof.
 apply transport_dependent_application_with_argument_typed.
 apply transport_dependent_identity_let_typed, transport_dependent_identity_let_typed.
 exact (type_Rel Σ _ 0 transport_dependent_argument_decl transport_dependent_context_wf eq_refl).
Qed.

Definition transport_dependent_trace :
 template_head_contractions Σ typed_test_context transport_dependent_type transport_dependent_product.
Proof.
 eapply template_head_next; [apply template_head_zeta|].
 change (template_head_contractions Σ typed_test_context transport_dependent_product transport_dependent_product).
 constructor.
Defined.

Definition transport_dependent_head : template_head_task (Σ := Σ) typed_test_context transport_dependent_type.
Proof.
 refine {| head_task_end := transport_dependent_product;
   head_task_stop := C.dn_whnf_prod Σ typed_test_context typed_test_name Sort.type0 Sort.type0 (tRel 0) (tRel 1) |}.
 eapply C.dn_red_step; [apply C.dn_zeta|].
 change (C.whred Σ typed_test_context transport_dependent_product transport_dependent_product).
 constructor.
Defined.

Example transport_dependent_retained_trace_supported :
 (match template_primitive_red_extract _ transport_dependent_head.(head_task_red) with
  | Some _ => true | None => false end) = true.
Proof. reflexivity. Qed.

Context {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).

Lemma transport_dependent_runtime_exposure :
 graph (TemplatePartial.step declarations universes)
   (request_whnf (trans_local transport_dependent_context) (trans (lift 2 0 transport_dependent_type)))
   (Some (Ast.tProd typed_test_name (Ast.tRel 2) (Ast.tRel 3))).
Proof.
 exact (template_partial_certified_declaration_exposure wfΣ translated universes
   transport_dependent_context transport_dependent_context_wf 1 transport_dependent_function_decl eq_refl
   transport_dependent_head typed_test_name Sort.type0 Sort.type0 (tRel 0) (tRel 1)
   eq_refl transport_dependent_retained_trace_supported).
Qed.

Lemma transport_dependent_application_graph :
 graph (TemplatePartial.step declarations universes)
   (request_infer (trans_local transport_dependent_context) (trans transport_dependent_application))
   (Some (Ast.tRel 2)).
Proof.
 exact (template_partial_declared_application_reader wfΣ translated universes
   transport_dependent_context transport_dependent_context_wf 1 transport_dependent_function_decl eq_refl
   typed_test_name Sort.type0 Sort.type0 (tRel 0) (tRel 1) transport_dependent_trace
   typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3) (tRel 0)).
Qed.

Example transport_dependent_application_computes :
 value (template_partial_run declarations universes
   (request_infer (trans_local transport_dependent_context) (trans transport_dependent_application)))
   (ex_intro _ _ transport_dependent_application_graph) = Some (Ast.tRel 2).
Proof. vm_compute. reflexivity. Qed.

(** Two surface-distinct, established applications force neutral comparison
    to infer f's type and expose it in the runtime context. The total syntax
    shortcut cannot settle the nested lets in the right argument. *)
Example transport_dependent_neutral_shortcut_misses :
 template_partial_shortcut (trans transport_dependent_application)
   (trans (tApp typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3) (tRel 1)
     transport_dependent_delayed_argument)) = false.
Proof. reflexivity. Qed.

Lemma transport_dependent_argument_graph :
 graph (TemplatePartial.step declarations universes)
   (request_compare (trans_local transport_dependent_context) (Ast.tRel 2)
     (template_relevance_sort Relevant) (Ast.tRel 0) (trans transport_dependent_delayed_argument))
   (Some true).
Proof. unfold graph. template_graph. Qed.

Lemma transport_dependent_neutral_graph :
 graph (TemplatePartial.step declarations universes)
   (request_neutral (trans_local transport_dependent_context) (trans transport_dependent_application)
     (trans (tApp typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3) (tRel 1)
       transport_dependent_delayed_argument))) (Some true).
Proof.
 exact (template_partial_declared_neutral_application wfΣ translated universes
   transport_dependent_context transport_dependent_context_wf 1 transport_dependent_function_decl eq_refl
   typed_test_name Sort.type0 Sort.type0 (tRel 0) (tRel 1) transport_dependent_trace
   (tRel 0) transport_dependent_delayed_argument true transport_dependent_neutral_shortcut_misses
   transport_dependent_argument_graph).
Qed.

Example transport_dependent_neutral_computes :
 value (template_partial_run declarations universes
   (request_neutral (trans_local transport_dependent_context) (trans transport_dependent_application)
     (trans (tApp typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3) (tRel 1)
       transport_dependent_delayed_argument))))
   (ex_intro _ _ transport_dependent_neutral_graph) = Some true.
Proof. vm_compute. reflexivity. Qed.

Lemma transport_dependent_comparison_graph :
 graph (TemplatePartial.step declarations universes)
   (request_compare (trans_local transport_dependent_context) (Ast.tRel 2) Sort.type0
     (trans transport_dependent_application)
     (trans (tApp typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3) (tRel 1)
       transport_dependent_delayed_argument))) (Some true).
Proof.
 let body := constr:(TemplatePartial.step declarations universes) in
 assert (subjects : forall arg, graph body
   (request_whnf (trans_local transport_dependent_context) (Ast.tApp (Ast.tRel 1) [arg]))
   (Some (Ast.tApp (Ast.tRel 1) [arg]))).
 { intro arg. apply (template_partial_ordinary_spine declarations universes (model := template_partial_local_model declarations universes)
     (trans_local transport_dependent_context) (Ast.tRel 1) [arg]); [exact I|].
   apply template_partial_whnf_assumption with (d := trans_decl transport_dependent_function_decl);
     reflexivity. }
 apply orec_returns_graph.
 change (orec_returns (TemplatePartial.step declarations universes)
   (if template_partial_shortcut (trans transport_dependent_application)
      (trans (tApp typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3) (tRel 1)
        transport_dependent_delayed_argument)) then o_ret (Some true) else
    TemplatePartial.p_compare_step declarations universes TemplatePartial.call_whnf TemplatePartial.compare
      TemplatePartial.neutral (trans_local transport_dependent_context) (Ast.tRel 2) Sort.type0
      (trans transport_dependent_application)
      (trans (tApp typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3) (tRel 1)
        transport_dependent_delayed_argument))) (Some true)).
 rw transport_dependent_neutral_shortcut_misses. unfold TemplatePartial.p_compare_step.
 eapply template_partial_bind.
 - apply template_partial_head.
   apply template_partial_whnf_assumption with (d := trans_decl typed_test_decl); reflexivity.
 - eapply template_partial_bind; [apply template_partial_head, subjects|].
   eapply template_partial_bind; [apply template_partial_head, subjects|].
   apply template_partial_neutral. exact transport_dependent_neutral_graph.
Qed.

Example transport_dependent_comparison_computes :
 value (isconv_template_partial declarations universes (trans_local transport_dependent_context)
   (Ast.tRel 2) Sort.type0 (trans transport_dependent_application)
   (trans (tApp typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3) (tRel 1)
     transport_dependent_delayed_argument)))
   (ex_intro _ _ transport_dependent_comparison_graph) = Some true.
Proof. vm_compute. reflexivity. Qed.
End Typed.
End TemplateConversionPartialTransportTests.

Export TemplateConversionPartialTests TemplateConversionPartialParityTests TemplateConversionPartialTransportTests.
