(* Distributed under the terms of the MIT license. *)
(** Executable prefixes survive function eta, including the weakening of
    singleton-guard contexts. The progress proof uses actual call graphs. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICRenameDef
 PCUICSigmaCalculus PCUICLiftSubst PCUICCases.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalRenaming
 PCUICNormalCertificateRename PCUICRenameConv PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
 TemplateConversionContexts TemplateConversionPositive TemplateConversionOriginPrefixes TemplateConversionPrefixExecution
 TemplateConversionPartial TemplateConversionPartialPrefixes TemplateConversionPartialProgress
 TemplateConversionPartialReduction TemplateConversionPartialRelevance
 TemplateMetadataCompleteness PCUICSafeConversionComplete PCUICConversionCongruence.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Evidence.
Context {cf : checker_flags} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations).
Let body := TemplatePartial.step declarations (template_constraint_universes Σ).

Definition template_partial_open_guard Γ A B answer : Prop :=
 forall Δ f, ∥ nren (Σ := Σ) Γ Δ f ∥ ->
 graph body (request_compare (trans_local Δ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans (rename f A)) (trans (rename f B))) (Some answer).

Definition template_partial_open_prefix Γ t u : Prop :=
 forall Δ f, ∥ nren (Σ := Σ) Γ Δ f ∥ -> forall args result,
 graph body (request_whnf (trans_local Δ) (Ast.mkApps (trans (rename f u)) args)) result ->
 graph body (request_whnf (trans_local Δ) (Ast.mkApps (trans (rename f t)) args)) result.

Lemma template_partial_open_prefix_refl Γ t : template_partial_open_prefix Γ t t.
Proof. intros Δ f renaming args result execution. exact execution. Qed.

Lemma template_partial_open_prefix_trans Γ t u v :
 template_partial_open_prefix Γ t u -> template_partial_open_prefix Γ u v ->
 template_partial_open_prefix Γ t v.
Proof. intros first second Δ f renaming args result execution. apply first, second; assumption. Qed.

Lemma template_partial_open_prefix_rename Γ Δ f t u
 (renaming : ∥ nren (Σ := Σ) Γ Δ f ∥) (prefix : template_partial_open_prefix Γ t u) :
 template_partial_open_prefix Δ (rename f t) (rename f u).
Proof.
 intros Ξ g next args result execution. rw !rename_compose in execution |- *.
 exact (prefix Ξ (g ∘ f) (template_nren_compose_squash _ _ _ _ _ renaming next) args result execution).
Qed.

Lemma template_partial_open_guard_rename Γ Δ f A B answer
 (renaming : ∥ nren (Σ := Σ) Γ Δ f ∥) (ready : template_partial_open_guard Γ A B answer) :
 template_partial_open_guard Δ (rename f A) (rename f B) answer.
Proof.
 intros Ξ g next. rw !rename_compose.
 exact (ready Ξ (g ∘ f) (template_nren_compose_squash _ _ _ _ _ renaming next)).
Qed.

Record template_partial_executable_prefix (p : origin_view_problem (Σ := Σ)) := {
 partial_prefix_source : template_value_prefix p;
 partial_prefix_left : template_partial_open_prefix p.(origin_request).(problem_context)
   partial_prefix_source.(prefix_left) p.(origin_request).(problem_left);
 partial_prefix_right : template_partial_open_prefix p.(request_origin).(origin_context)
   partial_prefix_source.(prefix_right) p.(origin_request).(problem_right)
}.

Definition template_partial_prefix_progress (p : origin_view_problem (Σ := Σ)) (prefix : template_value_prefix p) : Prop :=
 exists answer, graph body (request_compare (trans_local p.(origin_request).(problem_context))
   (trans p.(origin_request).(problem_type)) p.(origin_request).(problem_sort)
   (trans prefix.(prefix_left)) (trans prefix.(prefix_right))) (Some answer).
End Evidence.
Arguments partial_prefix_source {cf Σ declarations p} _.
Arguments partial_prefix_left {cf Σ declarations p} _.
Arguments partial_prefix_right {cf Σ declarations p} _.

Section Transport.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (declarations : Ast.Env.global_declarations).

Lemma template_partial_guard_case_rename Γ Δ f (renaming : nren (Σ := Σ) Γ Δ f)
 ci p c brs (d : C.irrelevant_case_data Σ Γ ci p c brs) answer
 (ready : template_partial_open_guard (Σ := Σ) declarations (C.ic_context d) (C.ic_left d) (C.ic_right d) answer) :
 template_partial_open_guard (Σ := Σ) declarations (C.ic_context (rename_case_data renaming d))
   (C.ic_left (rename_case_data renaming d)) (C.ic_right (rename_case_data renaming d)) answer.
Proof.
 rw rename_case_data_left rename_case_data_right.
 eapply template_partial_open_guard_rename; [exact (sq (rename_case_data_nren renaming d))|exact ready].
Qed.
Lemma template_partial_open_prefix_eta Γ na sa sb A B t u
  (context : ∥ wf_local Σ (Γ ,, vass na sa A) ∥)
  (ready : template_partial_open_prefix (Σ := Σ) declarations Γ t u) :
  template_partial_open_prefix (Σ := Σ) declarations (Γ ,, vass na sa A)
    (template_eta_source na sa sb A B t) (template_eta_source na sa sb A B u).
Proof.
  intros Δ f renaming args result complete.
  assert (base : ∥ nren (Σ := Σ) Γ (Γ ,, vass na sa A) (lift_renaming 1 0) ∥).
  { destruct context as [context]. exact (sq (nren_weaken (Σ := Σ) (Ξ := [vass na sa A]) context)). }
  pose (combined := template_nren_compose_squash _ _ _ _ _ base renaming).
  unfold template_eta_source in complete |- *. cbn [rename trans] in complete |- *.
  rw !AstUtils.mkApps_app !lift_rename !rename_compose in complete |- *.
  exact (ready Δ (f ∘ lift_renaming 1 0) combined (Ast.tRel (f 0) :: args) result complete).
Qed.
End Transport.

Section Eta.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Let body := TemplatePartial.step declarations universes.

Definition template_partial_reflexive_executable_prefix (p : origin_view_problem (Σ := Σ)) : template_partial_executable_prefix declarations p :=
  {| partial_prefix_source := template_reflexive_prefix p;
     partial_prefix_left := template_partial_open_prefix_refl declarations _ _;
     partial_prefix_right := template_partial_open_prefix_refl declarations _ _ |}.

Definition template_partial_function_executable_prefix (parent : origin_view_problem (Σ := Σ))
  (prefix : template_partial_executable_prefix declarations parent)
  na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB' :
  template_partial_executable_prefix declarations (origin_function_body (sq wfΣ) (sq hInj) parent
    na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB').
Proof.
  refine {| partial_prefix_source := template_function_prefix wfΣ hInj parent prefix.(partial_prefix_source)
    na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB' |}.
  - change (template_partial_open_prefix (Σ := Σ) declarations
      (parent.(origin_request).(problem_context) ,, vass na sa A)
      (template_eta_source na sa sb A B prefix.(partial_prefix_source).(prefix_left))
      (template_eta_source na sa sb A B parent.(origin_request).(problem_left))).
    apply (template_partial_open_prefix_eta declarations); [|exact prefix.(partial_prefix_left)].
    pose proof parent.(origin_request).(problem_type_sorted) as [sorted]. rw shape in sorted.
    destruct (eta_codomain (sq wfΣ) (sq sorted)) as [codomain]. exact (sq (typing_wf_local codomain)).
  - change (template_partial_open_prefix (Σ := Σ) declarations
      (parent.(request_origin).(origin_context) ,, vass nb sa' A')
      (template_eta_source nb sa' sb' A' B' prefix.(partial_prefix_source).(prefix_right))
      (template_eta_source nb sa' sb' A' B' parent.(origin_request).(problem_right))).
    apply (template_partial_open_prefix_eta declarations); [|exact prefix.(partial_prefix_right)].
    pose proof parent.(request_origin).(origin_type_sorted) as [sorted]. rw own_shape in sorted.
    destruct (eta_codomain (sq wfΣ) (sq sorted)) as [codomain]. exact (sq (typing_wf_local codomain)).
Defined.

Theorem template_partial_function_prefix_progress (parent : origin_view_problem (Σ := Σ))
 (prefix : template_partial_executable_prefix declarations parent) na sa sb A B nb sa' sb' A' B'
 (shape : parent.(origin_request).(problem_type) = tProd na sa sb A B)
 (own_shape : parent.(request_origin).(origin_type) = tProd nb sa' sb' A' B')
 (annots : eq_binder_annot na nb) (sortsA : compare_sort Σ Conv sa sa')
 (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
 (sortsB : compare_sort Σ Conv sb sb') (wsB' : wf_sort Σ sb')
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (left_head : ∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
 (right_head : ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
 (supported : origin_forest_supported parent)
 (earlier : forall child, origin_forest_lt child parent ->
   forall pending : template_partial_executable_prefix declarations child,
     template_partial_prefix_progress declarations child pending.(partial_prefix_source)) :
 template_partial_prefix_progress declarations parent prefix.(partial_prefix_source).
Proof.
 pose (child := origin_function_body (sq wfΣ) (sq hInj) parent
   na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB').
 pose (pending := template_partial_function_executable_prefix parent prefix
   na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB').
 pose (lower := origin_function_body_lower (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) parent
   na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB'
   value nonproof left_head right_head supported).
 destruct (earlier child lower pending) as [answer execution].
 assert (relevance : Sort.is_sprop parent.(origin_request).(problem_sort) = Sort.is_sprop sb).
 { pose proof parent.(origin_request).(problem_type_sorted) as [sorted]. rw shape in sorted.
   exact (template_product_relevance wfΣ hInj sorted). }
 unfold template_partial_prefix_progress. rw shape /=.
 destruct (template_partial_shortcut (trans prefix.(partial_prefix_source).(prefix_left))
   (trans prefix.(partial_prefix_source).(prefix_right))) eqn:shortcut.
 - exists true. apply template_partial_compare_shortcut. exact shortcut.
 - exists answer. eapply template_partial_compare_function.
   + exact shortcut.
   + exact nonproof.
   + apply template_partial_whnf_leaf. exact I.
   + change (graph body (request_compare
       (trans_local (parent.(origin_request).(problem_context) ,, vass na sa A))
       (trans B) sb (trans (template_eta_source na sa sb A B prefix.(partial_prefix_source).(prefix_left)))
       (trans (template_eta_source nb sa' sb' A' B' prefix.(partial_prefix_source).(prefix_right))))
       (Some answer)) in execution.
     unfold template_eta_source in execution. cbn [trans] in execution.
     rw !trans_lift trans_local_assumption in execution.
     eapply template_partial_compare_relevance; [symmetry; exact relevance|exact execution].
Qed.
End Eta.
