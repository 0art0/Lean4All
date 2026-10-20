(* Distributed under the terms of the MIT license. *)
(** Successful structural shortcuts agree with declarative conversion in
    every comparison mode, before any recursive certificate is selected. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionPartialSoundness TemplateConversionTypeOrigins PCUICSafeConversionView
 PCUICSafeConversionComplete TemplateConversionTwoContexts TemplateConversionTwoContextsGraph
 TemplateConversionTwoContextsProgress TemplateConversionTwoContextsArgumentAgreement
 TemplateConversionTwoContextsNeutralAgreement PartialFixpointGraph.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Agreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (declarations : Ast.Env.global_declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

Lemma template_split_shortcut_value_agreement (p : origin_view_problem (Σ := Σ))
 (accepted : template_partial_shortcut (trans p.(origin_request).(problem_left))
   (trans p.(origin_request).(problem_right)) = true) :
 template_split_value_agreement declarations p.
Proof.
 exists true. split.
 - apply template_split_compare_shortcut. exact accepted.
 - split; [intro yes|reflexivity].
   destruct p.(origin_request).(problem_left_typed) as [left].
   destruct p.(origin_request).(problem_right_typed) as [right].
   exact (template_partial_shortcut_sound wfΣ hInj hNorm _ _ _ accepted _ _ left right).
Qed.

Lemma template_split_shortcut_neutral_agreement Γ Δ t u
 (accepted : template_partial_shortcut (trans t) (trans u) = true) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u.
Proof.
 intro contexts. exists true. split.
 - apply (orec_returns_graph _ (split_neutral _ _ _ _)).
   change (orec_returns (TemplateSplit.step declarations universes)
     (TemplateSplit.neutral_step declarations universes (trans_local Γ) (trans_local Δ)
       (trans t) (trans u)) (Some true)).
   unfold TemplateSplit.neutral_step. rw accepted.
   constructor.
 - split; [intro yes|discriminate]. exact (template_partial_shortcut_sound wfΣ hInj hNorm _ _ _ accepted).
Qed.

Lemma template_split_shortcut_type_agreement
 (hComparison : DeclarativeComparisonInjectivity Σ) (p : template_type_origin (Σ := Σ))
 (accepted : template_partial_shortcut (trans p.(types_left).(problem_left))
   (trans p.(types_right).(problem_left)) = true) :
 template_split_type_agreement wfΣ hInj hNorm hComparison declarations p.
Proof.
 assert (converted : template_type_origin_conversion p).
 { destruct (template_type_origin_left p) as [left].
   destruct (template_type_origin_right_common wfΣ p) as [right].
   exact (template_partial_shortcut_sound wfΣ hInj hNorm _ _ _ accepted _ _ left right). }
 unfold template_split_type_agreement.
 destruct (template_type_origin_decide wfΣ hInj hNorm hComparison p) as [yes|error no];
   [|contradiction].
 apply template_split_compare_shortcut. exact accepted.
Qed.
End Agreement.
