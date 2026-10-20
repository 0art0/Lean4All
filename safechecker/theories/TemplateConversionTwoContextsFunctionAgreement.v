(* Distributed under the terms of the MIT license. *)
(** Function eta preserves the decision when entering each operand's own
    binder context. The body comparison uses strictly smaller certificates. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICClosed.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTranslation TemplateConversionComparison TemplateConversionOriginPrefixes TemplateConversionRank TemplateConversionTypeOrigins TemplateConversionPartialOrder
 PCUICCertifiedComparisonOrder PCUICSafeConversionView PCUICSafeConversionComplete PCUICConversionCongruence
 TemplateConversionTwoContexts TemplateConversionTwoContextsFunctions
 TemplateConversionTwoContextsArgumentAgreement TemplateConversionTwoContextsProgress
 TemplateConversionTwoContextsGraph TemplateSyntaxEquality.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Functions.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Let body := TemplateSplit.step declarations (template_constraint_universes Σ).

Lemma template_split_function_conversion_iff (parent : origin_view_problem (Σ := Σ))
 na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB' :
 let child := origin_function_body (sq wfΣ) (sq hInj) parent
   na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB' in
 ∥ cumulSpec0 typing Σ child.(origin_request).(problem_context) Conv
     child.(origin_request).(problem_left) child.(origin_request).(problem_right)
     child.(origin_request).(problem_type) ∥ <->
 ∥ cumulSpec0 typing Σ parent.(origin_request).(problem_context) Conv
     parent.(origin_request).(problem_left) parent.(origin_request).(problem_right)
     parent.(origin_request).(problem_type) ∥.
Proof.
 intro child.
 pose proof parent.(origin_request).(problem_left_typed) as ht.
 pose proof parent.(origin_request).(problem_right_typed) as hu.
 pose proof parent.(origin_request).(problem_type_sorted) as hs. rw shape in ht, hu, hs.
 pose proof (annotation := origin_function_annotation (sq wfΣ) (sq hInj) parent
   na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA' sortsB wsB').
 split.
 - intro bodies. rw shape. apply (eta_fun_conversion (sq wfΣ) hs ht hu).
   destruct bodies as [bodies], annotation as [annotation].
   pose proof (eta_expansion_typing (Σ := Σ) (sq wfΣ) hs ht) as [bodyTyped]. apply sq.
   eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) bodyTyped)|exact bodies|].
   now apply cumul_Sym.
 - intro converted. rw shape in converted.
   pose proof (eta_fun_conversion_inverse (sq wfΣ) hs ht hu converted) as [bodyConv].
   destruct annotation as [annotation].
   pose proof (eta_expansion_typing (Σ := Σ) (sq wfΣ) hs ht) as [bodyTyped]. apply sq.
   eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) bodyTyped)|exact bodyConv|exact annotation].
Qed.

Theorem template_split_function_agreement (parent : origin_view_problem (Σ := Σ)) forest
 na sa sb A B nb sa' sb' A' B'
 (shape : parent.(origin_request).(problem_type) = tProd na sa sb A B)
 (own_shape : parent.(request_origin).(origin_type) = tProd nb sa' sb' A' B')
 (annots : eq_binder_annot na nb) (sortsA : compare_sort Σ Conv sa sa')
 (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
 (sortsB : compare_sort Σ Conv sb sb') (wsB' : wf_sort Σ sb')
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (left_head : ∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
 (right_head : ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
 (represented : template_simulation_represents (simulation_value parent) forest)
 (shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false \/
   trans parent.(origin_request).(problem_left) = trans parent.(origin_request).(problem_right))
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) (forest, 0) ->
   forall T, typing Σ Γ t T ->
   graph body (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier_values : forall child, child.(origin_request).(problem_kind) = CompareValue ->
   origin_forest_lt child parent ->
   template_split_value_agreement declarations child) :
 template_split_value_agreement declarations parent.
Proof.
 assert (supported : origin_forest_supported parent).
 { apply sq. exists forest. exact represented. }
 pose (child := origin_function_body (sq wfΣ) (sq hInj) parent
   na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB').
 pose (lower := origin_function_body_lower (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) parent
   na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB'
   value nonproof left_head right_head supported).
 destruct (earlier_values child eq_refl lower) as [answer [execution correct]].
 exists answer. split.
 - destruct shortcut as [shortcut|same].
   + exact (template_split_function_body_graph wfΣ hInj hNorm declarations parent forest
       na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB'
       value nonproof left_head right_head represented earlier_heads answer shortcut execution).
   + assert (child_same : trans child.(origin_request).(problem_left) =
         trans child.(origin_request).(problem_right)).
     { change (trans (template_eta_source na sa sb A B parent.(origin_request).(problem_left)) =
         trans (template_eta_source nb sa' sb' A' B' parent.(origin_request).(problem_right))).
       unfold template_eta_source. now rw !template_trans_eta same. }
     assert (accepted : template_partial_shortcut (trans child.(origin_request).(problem_left))
         (trans child.(origin_request).(problem_right)) = true).
     { rw child_same. apply template_partial_shortcut_reflexive. }
     pose proof (yes := template_split_shortcut_answer _ _ _ _ _ _ _ _ _ _ _ execution accepted).
     subst answer. apply template_split_compare_shortcut. rw same.
     apply template_partial_shortcut_reflexive.
 - rw correct. exact (template_split_function_conversion_iff parent
     na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB').
Qed.
End Functions.

(** A logical classifier for function requests whose operands are already
    weak-head normal. It is used only to select a proof branch. *)
Record template_split_function_frame {cf : checker_flags} {Σ : global_env_ext}
 (parent : origin_view_problem (Σ := Σ)) : Type := {
 function_left_name : aname;
 function_left_domain_sort : sort;
 function_left_codomain_sort : sort;
 function_left_domain : term;
 function_left_codomain : term;
 function_right_name : aname;
 function_right_domain_sort : sort;
 function_right_codomain_sort : sort;
 function_right_domain : term;
 function_right_codomain : term;
 function_left_shape : parent.(origin_request).(problem_type) =
   tProd function_left_name function_left_domain_sort function_left_codomain_sort
     function_left_domain function_left_codomain;
 function_right_shape : parent.(request_origin).(origin_type) =
   tProd function_right_name function_right_domain_sort function_right_codomain_sort
     function_right_domain function_right_codomain;
 function_names : eq_binder_annot function_left_name function_right_name;
 function_domains : compare_sort Σ Conv function_left_domain_sort function_right_domain_sort;
 function_left_domain_wf : wf_sort Σ function_left_domain_sort;
 function_right_domain_wf : wf_sort Σ function_right_domain_sort;
 function_codomains : compare_sort Σ Conv function_left_codomain_sort function_right_codomain_sort;
 function_right_codomain_wf : wf_sort Σ function_right_codomain_sort;
 function_left_head : ∥ C.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥;
 function_right_head : ∥ C.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥;
 function_shortcut : template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false \/
   trans parent.(origin_request).(problem_left) = trans parent.(origin_request).(problem_right)
}.

Definition template_split_function_view {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (parent : origin_view_problem (Σ := Σ)) : option (template_split_function_frame parent).
Proof.
 refine (match parent.(origin_request).(problem_type) as A return
   parent.(origin_request).(problem_type) = A -> _ with
 | tProd na sa sb A B => fun shape => _ | _ => fun _ => None end eq_refl).
 refine (match parent.(request_origin).(origin_type) as A return
   parent.(request_origin).(origin_type) = A -> _ with
 | tProd nb sa' sb' A' B' => fun own_shape => _ | _ => fun _ => None end eq_refl).
 destruct (binder_sorts_agree (Σ := Σ) na sa sb nb sa' sb')
   as [[annots [sortsA [wsA [wsA' [sortsB [wsB wsB']]]]]]|]; [|exact None].
 pose (guards := complete_view_attempt
   (isconv_view_well_founded (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison))).
 destruct (guarded_whnf_head_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards
   parent.(origin_request).(problem_context) parent.(origin_request).(problem_left)
   parent.(origin_request).(problem_left_typed)) as [left_head|]; [|exact None].
 destruct (guarded_whnf_head_using (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards
   parent.(request_origin).(origin_context) parent.(origin_request).(problem_right)
   parent.(request_origin).(origin_right_typed)) as [right_head|]; [|exact None].
 assert (build : (template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right)) = false \/
   trans parent.(origin_request).(problem_left) = trans parent.(origin_request).(problem_right)) ->
   option (template_split_function_frame parent)).
 { intro shortcut. exact (Some {| function_left_shape := shape; function_right_shape := own_shape;
     function_names := annots; function_domains := sortsA;
     function_left_domain_wf := wsA; function_right_domain_wf := wsA';
     function_codomains := sortsB; function_right_codomain_wf := wsB';
     function_left_head := left_head; function_right_head := right_head; function_shortcut := shortcut |}). }
 destruct (template_partial_shortcut (trans parent.(origin_request).(problem_left))
   (trans parent.(origin_request).(problem_right))) eqn:shortcut.
 - destruct (eqb_template_term (trans parent.(origin_request).(problem_left))
     (trans parent.(origin_request).(problem_right))) eqn:exact_syntax; [|exact None].
   apply build. right. exact (@ReflectEq.eqb_eq Ast.term template_term_reflect _ _ exact_syntax).
 - apply build. now left.
Defined.

Theorem template_split_function_frame_agreement {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 declarations (parent : origin_view_problem (Σ := Σ)) evidence
 (represented : template_partial_represents (partial_comparison (simulation_value parent)) evidence)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (frame : template_split_function_frame parent)
 (earlier_heads : forall Γ t (query : template_head_task (Σ := Σ) Γ t),
   template_partial_evidence_lt
     (template_task_forest (task_head Γ t query), template_task_syntax (task_head Γ t query)) evidence ->
   forall T, typing Σ Γ t T ->
   graph (TemplateSplit.step declarations (template_constraint_universes Σ))
     (split_local (request_whnf (trans_local Γ) (trans t))) (Some (trans query.(head_task_end))))
 (earlier_values : forall child residual,
   child.(origin_request).(problem_kind) = CompareValue ->
   template_partial_represents (partial_comparison (simulation_value child)) residual ->
   template_partial_evidence_lt residual evidence -> template_split_value_agreement declarations child) :
 template_split_value_agreement declarations parent.
Proof.
 destruct evidence as [forest syntax]. cbn [template_partial_represents fst snd] in represented.
 destruct represented as [represented ->].
 destruct frame as [na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB'
   left_head right_head shortcut].
 apply (template_split_function_agreement wfΣ hInj hNorm hComparison declarations parent forest
   na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB'
   value nonproof left_head right_head represented shortcut earlier_heads).
 intros child kind [_ selected]. destruct (selected forest represented) as [residual [child_rep lower]].
 apply (earlier_values child (residual, 0) kind); [exact (conj child_rep eq_refl)|now left].
Qed.
