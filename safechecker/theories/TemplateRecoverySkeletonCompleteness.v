(* Distributed under the terms of the MIT license. *)
(** Recovery of an erased well-typed term eventually preserves its computational structure. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping
  PCUICAlphaAdmissible PCUICAnnotatedSpine PCUICAnnotatedTypingBoundary PCUICCases
  PCUICCtxInst PCUICLiftSubst PCUICCumulativitySpec.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require Import TemplateBidirectional TemplateAnnotationSearch
  TemplateMetadataCompleteness TemplateAnnotationCompleteness TemplateElaborationCompleteness
  TemplateTypingCompleteness TemplateFixpointCompleteness TemplateCaseCompleteness
  TemplateRecoveryOccurrence TemplateRecoverySkeleton TemplateRecoveryRecursiveSkeleton
  TemplateRecoveryCaseSkeleton PCUICPositivityAnnotations.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Recovery.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (settings : validation_settings Σ)
  (recursive_compatibility : annotation_recursive_compatibility (Σ := Σ)).
Local Abbreviation wfΣ := settings.(validation_environment).
Local Abbreviation search := (infer_template (sq wfΣ)
  (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
  (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
  settings.(validation_guard)).

Lemma recursive_children_skeleton Γ ds
    (children : tFixProp (fun t => forall Γ T, typing Σ Γ t T ->
      uniform_recovery_skeleton settings Γ t)
      (fun t => forall Γ T, typing Σ Γ t T -> uniform_recovery_skeleton settings Γ t) ds)
    (types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
    (bodies : All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds) :
  All (fun d => uniform_recovery_skeleton settings Γ d.(dtype)) ds *
  All (fun d => uniform_recovery_skeleton settings (Γ ,,, fix_context ds) d.(dbody)) ds.
Proof.
  split.
  - eapply All_impl; [exact (All_mix types children)|].
    intros d [[unused [u [typed [equal relevance]]]] [type_child body_child]].
    eapply type_child. exact typed.
  - eapply All_impl; [exact (All_mix bodies children)|].
    intros d [typed [type_child body_child]].
    eapply body_child. exact (unlift_TermTyp typed).
Qed.

Lemma typed_case_branches_skeleton Γ ci p c brs
    (source : recovery_case_source (Σ := Σ) Γ ci p c brs)
    (children : All (fun br => forall Γ T, typing Σ Γ br.(bbody) T ->
      uniform_recovery_skeleton settings Γ br.(bbody)) brs) :
  All2i (fun i cd br => eventually
    (case_branch_skeleton_ready settings Γ ci source.(case_source_block)
      source.(case_source_body) p i cd br))
    0 source.(case_source_body).(ind_ctors) brs.
Proof.
  destruct source as [md id ps indices declared hc hret side [wfbrs branches]]. cbn.
  assert (constructors : Alli (fun i cd => declared_constructor Σ (ci.(ci_ind), i) md id cd)
      0 id.(ind_ctors)).
  { apply forall_nth_error_Alli. intros i cd lookup. split; assumption. }
  pose proof (inputs := All2i_Alli_mix_left constructors (All2i_All_mix_right children branches)).
  eapply All2i_impl; [exact inputs|].
  intros i cd br [decl [[cache [local [body_typed type_typed]]] child]].
  rw case_branch_type_fst in local, body_typed.
  destruct (child _ _ body_typed) as [bound ready].
  exists bound. intros fuel enough.
  split; [exact decl|]. split; [exact cache|]. split; [exact local|].
  exact (ready fuel enough).
Qed.

Theorem typed_recovery_skeleton t :
  forall Γ T, typing Σ Γ t T -> uniform_recovery_skeleton settings Γ t.
Proof.
  induction t using term_forall_list_ind; intros Γ T typed.
  - exists 0. intros fuel enough Γ' contexts hw result found.
    exact (recovered_reference_skeleton settings fuel Γ' hw n result found).
  - exists 0. intros fuel enough Γ' contexts hw result found.
    destruct fuel; discriminate found.
  - exists 0. intros fuel enough Γ' contexts hw result found.
    destruct fuel; discriminate found.
  - exists 0. intros fuel enough Γ' contexts hw result found.
    exact (recovered_sort_skeleton settings fuel Γ' hw s result found).
  - eapply (uniform_product_skeleton settings recursive_compatibility); [exact typed| |].
    + eapply IHt1. exact (skeleton_product_domain typed).
    + eapply IHt2. exact (skeleton_product_body settings recursive_compatibility typed).
  - pose proof (body_typed := skeleton_lambda_body settings recursive_compatibility typed).
    eapply (uniform_lambda_skeleton settings recursive_compatibility); [exact typed| |].
    + eapply IHt1. exact (skeleton_assumption_sorting (typing_wf_local body_typed)).
    + eapply IHt3. exact body_typed.
  - destruct (annotated_let_body typed) as [decl body_typed].
    destruct decl as [value_typed [u [A_typed [equal rel]]]]. cbn in equal. subst u.
    eapply (uniform_let_skeleton settings recursive_compatibility); [exact typed| | |].
    + eapply IHt2. exact A_typed.
    + eapply IHt1. exact value_typed.
    + eapply IHt3. exact body_typed.
  - eapply (uniform_application_skeleton settings recursive_compatibility); [exact typed| |].
    + eapply IHt3. exact (annotated_app_head typed).
    + eapply IHt4. exact (annotated_app_argument typed).
  - exists 0. intros fuel enough Γ' contexts hw result found.
    eapply recovered_constant_skeleton. exact found.
  - eapply (uniform_inductive_skeleton settings recursive_compatibility); eassumption.
  - eapply (uniform_constructor_skeleton settings recursive_compatibility); eassumption.
  - pose proof (source := typed_case_source typed).
    destruct X as [params_child [indices_child [cache_child return_child]]].
    eapply (uniform_case_skeleton settings recursive_compatibility Γ ind p _ _ source).
    + eapply arguments_uniform_skeleton; [|exact params_child].
      pose proof (side := source.(case_source_conditions)).
      destruct side as [npars predicate instance local cache elimination relevance
        typedArgs finite eta indices sort].
      exact (erased_case_parameters wfΣ source.(case_source_declared) predicate typedArgs).
    + eapply return_child. exact source.(case_source_return).
    + eapply IHt. exact source.(case_source_scrutinee).
    + apply typed_case_branches_skeleton. eapply All_impl; [exact X0|].
      intros br [context_child body_child]. exact body_child.
  - eapply (uniform_projection_skeleton settings). eapply IHt.
    destruct (inversion_tProj (wfΣ := wfΣ) typed) as [md [id [cd [pd [decl [instance [hc rest]]]]]]]. exact hc.
  - destruct (inversion_tFix (wfΣ := wfΣ) typed) as [decl [hw [guard [nth [types [bodies wellformed]]]]]].
    destruct (recursive_children_skeleton Γ m X types bodies) as [type_shapes body_shapes].
    exact (uniform_recursive_skeleton settings recursive_compatibility Γ hw Fix m n
      types bodies type_shapes body_shapes).
  - destruct (inversion_tCoFix (wfΣ := wfΣ) typed) as [decl [hw [guard [nth [types [bodies wellformed]]]]]].
    destruct (recursive_children_skeleton Γ m X types bodies) as [type_shapes body_shapes].
    exact (uniform_recursive_skeleton settings recursive_compatibility Γ hw CoFix m n
      types bodies type_shapes body_shapes).
  - exists 0. intros fuel enough Γ' contexts hw result found.
    destruct p as [tag value]. destruct value; destruct fuel; discriminate found.
Qed.
End Recovery.
