(* Distributed under the terms of the MIT license. *)
(** The direct, unannotated comparison terminates on well-typed inputs and
    agrees with declarative conversion and the certified checker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTypeOrigins TemplateConversionPartialOrder TemplateConversionPrincipalOrder
 TemplateConversionTwoContexts TemplateConversionTwoContextsArgumentAgreement
 TemplateConversionTwoContextsJoint PCUICSafeConversionView PCUICSafeConversionComplete.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Totality.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

(** Independent binder contexts and assigned types are retained throughout
    the proof. The runtime request contains only their Template erasures. *)
Theorem template_split_value_total (parent : origin_view_problem (Σ := Σ))
 (value : parent.(origin_request).(problem_kind) = CompareValue) :
 template_split_value_agreement declarations parent.
Proof.
 destruct (origin_forest_supported_value (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) parent value)
   as [[forest represented]].
 apply (template_split_joint_value wfΣ hInj hNorm hComparison parent value).
 apply (template_split_joint_induction wfΣ hInj hNorm hComparison translated
   (principal_core (partial_comparison (simulation_value parent)))).
 apply sq. exists (forest,0). split; [exact represented|reflexivity].
Qed.

Theorem isconv_template_split_total {Γ t u A s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 exists answer,
 isconv_template_split declarations universes (trans_local Γ) (trans A) s (trans t) (trans u) ↦ Some answer /\
 (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
 pose (problem := {| problem_context := Γ; problem_left := t; problem_right := u;
   problem_type := A; problem_sort := s; problem_kind := CompareValue;
   problem_left_typed := left; problem_right_typed := right; problem_type_sorted := sorted |}).
 destruct (template_split_value_total (origin_own_request problem) eq_refl) as [answer [computed agrees]].
 exists answer. split; [|exact agrees].
 apply template_split_graph_value. exact computed.
Qed.

Corollary isconv_template_split_defined {Γ t u A s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 defined (isconv_template_split declarations universes (trans_local Γ) (trans A) s (trans t) (trans u)).
Proof.
 destruct (isconv_template_split_total left right sorted) as [answer [[terminates result] agrees]].
 exact terminates.
Qed.

(** No certificate is constructed by this checker at runtime. Logical deep
    normalization supplies accessibility; the returned boolean is precisely
    the certified checker's verdict. *)
Theorem isconv_template_split_certified_agreement {Γ t u A s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 isconv_template_split declarations universes (trans_local Γ) (trans A) s (trans t) (trans u) ↦
 Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) left right sorted)).
Proof.
 destruct (isconv_template_split_total left right sorted) as [answer [computed agrees]].
 destruct (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) left right sorted)
   as [accepted|error rejected]; cbn.
 - assert (same : answer = true) by (apply agrees; exact accepted). now rw -same.
 - destruct answer; [|exact computed]. exfalso. apply rejected, agrees. reflexivity.
Qed.

Corollary isconv_template_split_iff {Γ t u A s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 (isconv_template_split declarations universes (trans_local Γ) (trans A) s (trans t) (trans u) ↦ Some true) <->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
 destruct (isconv_template_split_total left right sorted) as [answer [computed agrees]].
 split.
 - intro accepted. destruct computed as [terminates result], accepted as [_ accepts].
   apply agrees. specialize (result terminates). specialize (accepts terminates). congruence.
 - intro converted. pose proof (proj2 agrees converted) as same. now rw same in computed.
Qed.
End Totality.
