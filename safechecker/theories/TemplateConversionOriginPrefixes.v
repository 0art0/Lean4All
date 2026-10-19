(* Distributed under the terms of the MIT license. *)
(** A direct call may still carry reductions already performed by the
    annotated checker. Prefixes are proof evidence, not runtime annotations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICAnnotatedCumulTyping PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalCertificateRename PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionPositive TemplateConversionComparisonProgress
  TemplateConversionOriginProgress TemplateConversionHeadOrder TemplateMetadataCompleteness
  PCUICSafeConversionComplete PCUICConversionCongruence.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Prefixes.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** Logical prefixes may contain singleton guards. Their execution bounds
    must be supplied when connecting this relation to head evaluation. *)
Record template_value_prefix (p : origin_view_problem (Σ := Σ)) := {
  prefix_left : term;
  prefix_right : term;
  prefix_left_typed : ∥ typing Σ p.(origin_request).(problem_context) prefix_left p.(origin_request).(problem_type) ∥;
  prefix_right_typed : ∥ typing Σ p.(request_origin).(origin_context) prefix_right p.(request_origin).(origin_type) ∥;
  prefix_left_steps : ∥ C.whred Σ p.(origin_request).(problem_context) prefix_left p.(origin_request).(problem_left) ∥;
  prefix_right_steps : ∥ C.whred Σ p.(request_origin).(origin_context) prefix_right p.(origin_request).(problem_right) ∥
}.
Arguments prefix_left {p} _.
Arguments prefix_right {p} _.
Arguments prefix_left_typed {p} _.
Arguments prefix_right_typed {p} _.
Arguments prefix_left_steps {p} _.
Arguments prefix_right_steps {p} _.

Definition template_prefix_run declarations p (prefix : template_value_prefix p) fuel :=
  isconv_template_direct declarations (template_constraint_universes Σ) fuel
    (trans_local p.(origin_request).(problem_context)) (trans p.(origin_request).(problem_type))
    p.(origin_request).(problem_sort) (trans prefix.(prefix_left)) (trans prefix.(prefix_right)).
Definition template_prefix_progress declarations p (prefix : template_value_prefix p) :=
  eventually (fun fuel => ∑ answer, template_prefix_run declarations p prefix fuel = Some answer).

Definition template_reflexive_prefix p : template_value_prefix p :=
  {| prefix_left := p.(origin_request).(problem_left); prefix_right := p.(origin_request).(problem_right);
     prefix_left_typed := p.(origin_request).(problem_left_typed);
     prefix_right_typed := p.(request_origin).(origin_right_typed);
     prefix_left_steps := sq (C.dn_red_refl Σ _ _); prefix_right_steps := sq (C.dn_red_refl Σ _ _) |}.
End Prefixes.
Arguments prefix_left {cf Σ p} _.
Arguments prefix_right {cf Σ p} _.
Arguments prefix_left_typed {cf Σ p} _.
Arguments prefix_right_typed {cf Σ p} _.
Arguments prefix_left_steps {cf Σ p} _.
Arguments prefix_right_steps {cf Σ p} _.

Definition template_eta_source na sa sb A B f :=
  tApp na sa sb (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0).

Section Eta.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma template_eta_prefix_steps Γ na sa sb A B f g
  (context : ∥ wf_local Σ (Γ ,, vass na sa A) ∥) (steps : ∥ C.whred Σ Γ f g ∥) :
  ∥ C.whred Σ (Γ ,, vass na sa A) (template_eta_source na sa sb A B f)
      (template_eta_source na sa sb A B g) ∥.
Proof.
  destruct context as [context], steps as [steps]. apply sq.
  pose (lifted := whred_lift1 (wfΣ := wfΣ) context steps).
  destruct (template_map_head_reduction _ lifted
    (fun h => tApp na sa sb (lift0 1 A) (lift 1 1 B) h (tRel 0))
    (fun x y step => C.dn_step_app Σ _ na sa sb _ _ x y (tRel 0) step)) as [mapped length].
  exact mapped.
Qed.

Definition template_function_prefix (parent : origin_view_problem (Σ := Σ))
  (prefix : template_value_prefix parent) na sa sb A B nb sa' sb' A' B' shape own_shape
  annots sortsA wsA wsA' sortsB wsB' :
  template_value_prefix (origin_function_body (sq wfΣ) (sq hInj) parent
    na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB').
Proof.
  refine {| prefix_left := template_eta_source na sa sb A B prefix.(prefix_left);
    prefix_right := template_eta_source nb sa' sb' A' B' prefix.(prefix_right) |}.
  - pose proof prefix.(prefix_left_typed) as typed.
    pose proof parent.(origin_request).(problem_type_sorted) as sorted. rw shape in typed, sorted.
    exact (eta_expansion_typing (sq wfΣ) sorted typed).
  - pose proof prefix.(prefix_right_typed) as typed.
    pose proof parent.(request_origin).(origin_type_sorted) as sorted. rw own_shape in typed, sorted.
    exact (eta_expansion_typing (sq wfΣ) sorted typed).
  - change (∥ C.whred Σ (parent.(origin_request).(problem_context) ,, vass na sa A)
      (template_eta_source na sa sb A B prefix.(prefix_left))
      (template_eta_source na sa sb A B parent.(origin_request).(problem_left)) ∥).
    apply template_eta_prefix_steps; [|exact prefix.(prefix_left_steps)].
    pose proof parent.(origin_request).(problem_type_sorted) as sorted. rw shape in sorted.
    exact (typing_context (eta_codomain (sq wfΣ) sorted)).
  - change (∥ C.whred Σ (parent.(request_origin).(origin_context) ,, vass nb sa' A')
      (template_eta_source nb sa' sb' A' B' prefix.(prefix_right))
      (template_eta_source nb sa' sb' A' B' parent.(origin_request).(problem_right)) ∥).
    apply template_eta_prefix_steps; [|exact prefix.(prefix_right_steps)].
    pose proof parent.(request_origin).(origin_type_sorted) as sorted. rw own_shape in sorted.
    exact (typing_context (eta_codomain (sq wfΣ) sorted)).
Defined.

Context (declarations : Ast.Env.global_declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

Lemma template_function_prefix_body_progress (parent : origin_view_problem (Σ := Σ))
  (prefix : template_value_prefix parent) na sa sb A B nb sa' sb' A' B'
  (shape : parent.(origin_request).(problem_type) = tProd na sa sb A B)
  (own_shape : parent.(request_origin).(origin_type) = tProd nb sa' sb' A' B')
  (annots : eq_binder_annot na nb) (sortsA : compare_sort Σ Conv sa sa')
  (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
  (sortsB : compare_sort Σ Conv sb sb') (wsB' : wf_sort Σ sb')
  (body : template_prefix_progress declarations
    (origin_function_body (sq wfΣ) (sq hInj) parent na sa sb A B nb sa' sb' A' B'
      shape own_shape annots sortsA wsA wsA' sortsB wsB')
    (template_function_prefix parent prefix na sa sb A B nb sa' sb' A' B'
      shape own_shape annots sortsA wsA wsA' sortsB wsB')) :
  template_prefix_progress declarations parent prefix.
Proof.
  assert (relevance : Sort.is_sprop parent.(origin_request).(problem_sort) = Sort.is_sprop sb).
  { pose proof parent.(origin_request).(problem_type_sorted) as [sorted]. rw shape in sorted.
    exact (template_product_relevance wfΣ hInj sorted). }
  unfold template_prefix_progress, template_prefix_run. rw shape.
  eapply (template_function_comparison_progress declarations Σ _ _ _ _ _ na (trans A) (trans B)).
  - exists 1. intros [|fuel] enough; [lia|reflexivity].
  - destruct body as [bound complete]. exists bound. intros fuel enough.
    destruct (complete fuel enough) as [answer computed]. exists answer.
    change (isconv_template_direct declarations universes fuel
      (trans_local (parent.(origin_request).(problem_context) ,, vass na sa A)) (trans B) sb
      (trans (template_eta_source na sa sb A B prefix.(prefix_left)))
      (trans (template_eta_source nb sa' sb' A' B' prefix.(prefix_right))) = Some answer) in computed.
    unfold template_eta_source in computed. cbn [trans] in computed.
    rw !trans_lift trans_local_assumption in computed.
    unfold isconv_template_direct, template_compare in computed |- *.
    rw (template_compare_relevance_only declarations universes fuel _ _
      parent.(origin_request).(problem_sort) sb _ _ relevance). exact computed.
Qed.

(** The recursive bound belongs to eta of the annotated endpoints. Lifting
    and application move the direct subjects' pending reductions into that
    child, without ranking a newly constructed normalization certificate. *)
Theorem template_function_prefix_progress (parent : origin_view_problem (Σ := Σ))
  (prefix : template_value_prefix parent) na sa sb A B nb sa' sb' A' B'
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
    forall pending : template_value_prefix child, template_prefix_progress declarations child pending) :
  template_prefix_progress declarations parent prefix.
Proof.
  pose (child := origin_function_body (sq wfΣ) (sq hInj) parent
    na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB').
  pose (pending := template_function_prefix parent prefix
    na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB').
  pose (lower := origin_function_body_lower (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) parent
    na sa sb A B nb sa' sb' A' B' shape own_shape annots sortsA wsA wsA' sortsB wsB'
    value nonproof left_head right_head supported).
  pose proof (body := earlier child lower pending).
  exact (template_function_prefix_body_progress parent prefix na sa sb A B nb sa' sb' A' B'
    shape own_shape annots sortsA wsA wsA' sortsB wsB' body).
Qed.
End Eta.

