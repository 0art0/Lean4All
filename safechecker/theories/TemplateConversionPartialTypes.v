(* Distributed under the terms of the MIT license. *)
(** Dependent product progress for the partial checker, using the annotated
    checker's retained-certificate order and independently sorted operands. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICWfUniverses PCUICEquality.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICNormalComplete.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionContexts
 TemplateConversionTypeOrigins TemplateConversionOriginProgress TemplateConversionRank TemplateConversionPartialOrder
 TemplateConversionSingletonProgress TemplateConversionPartial
 PartialFixpointGraph TemplateConversionPartialGraph TemplateConversionPartialProgress
 PCUICSafeConversionComplete PCUICConversionCongruence PCUICCertifiedComparisonOrder.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Products.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Let body := TemplatePartial.step declarations universes.

Definition template_partial_type_request (p : template_type_origin (Σ := Σ)) :=
 request_compare (trans_local p.(types_left).(problem_context))
   (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans p.(types_left).(problem_left)) (trans p.(types_right).(problem_left)).

Definition template_partial_type_agreement (p : template_type_origin (Σ := Σ)) : Prop :=
 graph body (template_partial_type_request p)
   (Some (conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison p))).

(** The proof-side decision and the retained normal forms give exactly the
    same guard answer. This connects comparison agreement to head evaluation,
    where the singleton certificate records that answer. *)
Lemma template_partial_guard_answer Γ A B n m s r
 (left : C.deep_type Σ Γ A n s) (right : C.deep_type Σ Γ B m r) :
 conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison
   (template_partial_guard_origin wfΣ Γ A B s r
     (sq (C.deep_type_has_type Σ _ _ _ _ left))
     (sq (C.deep_type_has_type Σ _ _ _ _ right)))) = normal_form_eqb Σ n m.
Proof.
 pose proof (template_type_forms_verdict wfΣ hInj hNorm hComparison
   Γ A B n m s r left right) as verdict.
 destruct (template_type_origin_decide wfΣ hInj hNorm hComparison
   (template_partial_guard_origin wfΣ Γ A B s r
     (sq (C.deep_type_has_type Σ _ _ _ _ left))
     (sq (C.deep_type_has_type Σ _ _ _ _ right)))) as [yes|error no]; cbn.
 - symmetry. apply verdict. exact yes.
 - destruct (normal_form_eqb Σ n m) eqn:forms; [|reflexivity].
   exfalso. apply no, verdict. reflexivity.
Qed.

Theorem template_partial_retained_guard_progress Γ A B n m s r
 (left : C.deep_type Σ Γ A n s) (right : C.deep_type Σ Γ B m r)
 (parent : template_task (Σ := Σ))
 (lower : certified_derivation_size _ left + certified_derivation_size _ right <
   template_task_certificate parent)
 (earlier : forall p, template_partial_obligation_lt
   (partial_comparison (simulation_types p)) (partial_evaluation parent) ->
   template_partial_type_agreement p) :
 graph body (request_compare (trans_local Γ) (Ast.tSort Sort.type0) (Sort.super Sort.type0)
   (trans A) (trans B)) (Some (normal_form_eqb Σ n m)).
Proof.
 pose (p := template_partial_guard_origin wfΣ Γ A B s r
   (sq (C.deep_type_has_type Σ _ _ _ _ left))
   (sq (C.deep_type_has_type Σ _ _ _ _ right))).
 pose proof (ready := earlier p (template_partial_guard_lower wfΣ Γ A B n m s r left right parent lower)).
 unfold template_partial_type_agreement in ready.
 rw (template_partial_guard_answer Γ A B n m s r left right) in ready.
 exact ready.
Qed.

(** Domain agreement justifies extending the two source contexts. Their
    domains and their sorting judgments need not be syntactically equal.
    A rejected domain comparison never asks for codomain progress. *)
Theorem template_partial_type_products_progress (parent : template_type_origin (Σ := Σ))
 na sa sb dom cod nb sa' sb' dom' cod'
 (left_shape : parent.(types_left).(problem_left) = tProd na sa sb dom cod)
 (right_shape : parent.(types_right).(problem_left) = tProd nb sa' sb' dom' cod')
 (supported : template_simulation_supported (simulation_types parent))
 (earlier : forall child,
   template_simulation_lt (simulation_types child) (simulation_types parent) ->
   template_partial_type_agreement child) :
 exists answer, graph body (template_partial_type_request parent) (Some answer).
Proof.
 unfold template_partial_type_request. rw left_shape right_shape /=.
 destruct (template_partial_shortcut (Ast.tProd na (trans dom) (trans cod))
   (Ast.tProd nb (trans dom') (trans cod'))) eqn:shortcut.
 - exists true. apply template_partial_compare_shortcut. exact shortcut.
 - destruct (eqb na.(binder_relevance) nb.(binder_relevance)) eqn:binders.
   2: { exists false. apply template_partial_compare_products; [exact shortcut|].
        rw binders. constructor. }
   pose proof (ReflectEq.eqb_eq _ _ binders) as annots.
   pose proof parent.(types_left).(problem_left_typed) as ht. rw left_shape in ht.
   pose proof parent.(types_right).(problem_left_typed) as hu. rw right_shape in hu.
   pose (qDL := template_type_self wfΣ _ dom sa (prod_domain (sq wfΣ) ht)).
   pose (qDR := template_type_self wfΣ _ dom' sa' (prod_domain (sq wfΣ) hu)).
   pose (domain_request := {| types_left := qDL; types_right := qDR;
     types_left_sort := sa; types_right_sort := sa'; types_left_kind := eq_refl;
     types_right_kind := eq_refl; types_left_shape := eq_refl; types_right_shape := eq_refl;
     types_contexts := parent.(types_contexts) |}).
   pose (lower := template_type_product_select wfΣ hInj hNorm hComparison
     parent domain_request na sa sb dom cod nb sa' sb' dom' cod'
     left_shape right_shape supported (or_introl eq_refl) (or_introl eq_refl)).
   pose proof (domain_graph := earlier domain_request lower).
   unfold template_partial_type_agreement in domain_graph.
   destruct (template_type_origin_decide wfΣ hInj hNorm hComparison domain_request)
     as [domains|error rejected] eqn:decision.
   2: { exists false. apply template_partial_compare_products; [exact shortcut|].
        rw binders. apply template_partial_and_false, template_partial_compare.
        exact domain_graph. }
   assert (right_common : ∥ typing Σ parent.(types_left).(problem_context) dom' (tSort sa) ∥).
   { destruct domains as [converted]. exact (sq (cumul_typing wfΣ _ Conv _ _ _ converted).2). }
   assert (sortsA : compare_sort Σ Conv sa sa').
   { destruct right_common as [at_left].
     pose proof (template_type_origin_right_common wfΣ domain_request) as [at_right].
     exact (sort_of_type_unique wfΣ hNorm hInj at_left at_right). }
   pose (qCL := template_type_self wfΣ _ cod sb (prod_codomain (sq wfΣ) ht)).
   pose (qCR := template_type_self wfΣ _ cod' sb' (prod_codomain (sq wfΣ) hu)).
   pose (body_contexts := origin_contexts_vass parent.(types_left).(problem_context)
     parent.(types_right).(problem_context) na nb sa sa' dom dom' parent.(types_contexts)
     annots sortsA domains right_common).
   pose (body_request := {| types_left := qCL; types_right := qCR;
     types_left_sort := sb; types_right_sort := sb'; types_left_kind := eq_refl;
     types_right_kind := eq_refl; types_left_shape := eq_refl; types_right_shape := eq_refl;
     types_contexts := body_contexts |}).
   pose (body_lower := template_type_product_select wfΣ hInj hNorm hComparison
     parent body_request na sa sb dom cod nb sa' sb' dom' cod'
     left_shape right_shape supported (or_intror eq_refl) (or_intror eq_refl)).
   pose proof (body_graph := earlier body_request body_lower).
   unfold template_partial_type_agreement in body_graph.
   exists (conversion_answer (template_type_origin_decide wfΣ hInj hNorm hComparison body_request)).
   apply template_partial_compare_products; [exact shortcut|]. rw binders.
   apply template_partial_and_true.
   + apply template_partial_compare. exact domain_graph.
   + apply template_partial_compare.
     rw -(trans_local_assumption na sa dom parent.(types_left).(problem_context)).
     exact body_graph.
Qed.
End Products.
