(* Distributed under the terms of the MIT license. *)
(** End-to-end correctness of direct comparison with inferred types and sorts. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICAlphaAdmissible PCUICClosedTyp.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICNormalSound PCUICComputationalNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionTypeOrigins TemplateConversionPartialOrder TemplateConversionPrincipalOrder
 TemplateConversionTwoContexts TemplateConversionTwoContextsGraph
 TemplateConversionTwoContextsArgumentAgreement TemplateConversionTwoContextsProgress
 TemplateConversionTwoContextsJoint TemplateConversionTwoContextsTotal
 TemplateConversionTwoContextsReaderTotal PCUICSafeConversionView PCUICSafeConversionComplete.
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
Let body := TemplateSplit.step declarations universes.

Lemma template_split_types_total (parent : template_type_origin (Σ := Σ)) :
 template_split_type_agreement wfΣ hInj hNorm hComparison declarations parent.
Proof.
 destruct (view_problem_value_supported (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   parent.(types_left) parent.(types_left_kind)) as [[left representedL]].
 destruct (view_problem_value_supported (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   parent.(types_right) parent.(types_right_kind)) as [[right representedR]].
 apply (template_split_joint_induction wfΣ hInj hNorm hComparison translated
   (principal_core (partial_comparison (simulation_types parent)))).
 apply sq. exists ([left;right],0). split; [|reflexivity].
 exists left, right. split; [reflexivity|]. exact (conj representedL representedR).
Qed.

(** The inferred type may retain lets or use different annotations. Its
    conversion to its original assigned type follows from typing uniqueness. *)
Theorem infer_template_conversion_split_independent_total {Γ t u A B s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u B ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 exists answer,
 infer_template_conversion_split declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
 (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof.
 destruct left as [left], right as [right], sorted as [sorted].
 destruct (template_split_reader_total wfΣ hInj hNorm hComparison translated t Γ A left)
   as [X [typedL readL]].
 destruct (template_split_reader_total wfΣ hInj hNorm hComparison translated u Γ B right)
   as [Y [typedR readR]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typedL) as [sx sortedX].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typedR) as [sy sortedY].
 destruct (template_split_sort_total wfΣ hInj hNorm hComparison translated sortedX) as [rX [ownX sortL]].
 destruct (template_split_sort_total wfΣ hInj hNorm hComparison translated sortedY) as [rY [ownY sortR]].
 pose proof (typesL := ComputationalSoundness.typing_types_comparison wfΣ left typedL sorted).
 assert (contexts : ∥ conv_ctx Σ Γ Γ ∥).
 { exact (sq (cumul_ctx_pb_refl (typing_wf_local left))). }
 pose (typeRequest := {| types_left := template_type_self wfΣ Γ X rX (sq ownX);
   types_right := template_type_self wfΣ Γ Y rY (sq ownY);
   types_left_sort := rX; types_right_sort := rY; types_left_kind := eq_refl;
   types_right_kind := eq_refl; types_left_shape := eq_refl; types_right_shape := eq_refl;
   types_contexts := contexts |}).
 pose proof (typeGraph := template_split_types_total typeRequest).
 unfold template_split_type_agreement in typeGraph.
 destruct (template_type_origin_decide wfΣ hInj hNorm hComparison typeRequest) as [yes|error no].
 - cbn [conversion_answer] in typeGraph. destruct yes as [typeConversion].
   change (cumulSpec0 typing Σ Γ Conv X Y (tSort rX)) in typeConversion.
   assert (typedCommon : typing Σ Γ u X).
   { eapply type_Cumul; [exact typedR|exact ownX|now apply cumul_Sym]. }
   pose (problem := {| problem_context := Γ; problem_left := t; problem_right := u;
     problem_type := X; problem_sort := rX; problem_kind := CompareValue;
     problem_left_typed := sq typedL; problem_right_typed := sq typedCommon; problem_type_sorted := sq ownX |}).
   pose (ownOrigin := @Build_view_problem_origin cf Σ problem Γ Y rY (sq typedR) (sq ownY) contexts).
   pose (origin := {| origin_request := problem; request_origin := ownOrigin |}).
   destruct (template_split_value_total wfΣ hInj hNorm hComparison translated origin eq_refl)
     as [answer [valueGraph agrees]].
   exists answer. split.
   + eapply template_split_infer_entry with (agreement := true).
     * exact readL.
     * exact sortL.
     * exact readR.
     * exact sortR.
     * exact typeGraph.
     * apply template_split_graph_value. exact valueGraph.
   + split.
     * intro accepted. destruct (proj1 agrees accepted) as [converted]. apply sq.
       exact (conv_retarget (wfΣ := wfΣ) converted left).
     * intros [converted]. apply agrees, sq.
       exact (conv_retarget (wfΣ := wfΣ) converted typedL).
 - cbn [conversion_answer] in typeGraph. exists false. split.
   + eapply template_split_infer_entry with (agreement := false).
     * exact readL.
     * exact sortL.
     * exact readR.
     * exact sortR.
     * exact typeGraph.
     * apply hasdef_ret.
   + split; [discriminate|]. intros [converted]. exfalso. apply no, sq.
     pose proof (typedAtA := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
     pose proof (typesR := ComputationalSoundness.typing_types_comparison wfΣ typedAtA typedR sorted).
     apply (conv_retarget (wfΣ := wfΣ) (A := tSort s) (B := tSort rX)); [|exact ownX].
     eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) left)| |exact typesR].
     exact (cumul_Sym typing Σ Γ Conv _ _ _ typesL).
Qed.

Theorem infer_template_conversion_split_total {Γ t u A s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 exists answer,
 infer_template_conversion_split declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some answer /\
 (answer = true <-> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
Proof. exact (infer_template_conversion_split_independent_total left right sorted). Qed.

Corollary infer_template_conversion_split_defined {Γ t u A B s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u B ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 defined (infer_template_conversion_split declarations universes (trans_local Γ) (trans t) (trans u)).
Proof.
 destruct (infer_template_conversion_split_independent_total left right sorted) as [answer [[terminates result] agrees]].
 exact terminates.
Qed.

Theorem infer_template_conversion_split_certified_agreement {Γ t u A s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 infer_template_conversion_split declarations universes (trans_local Γ) (trans t) (trans u) ↦
 Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) left right sorted)).
Proof.
 destruct (infer_template_conversion_split_total left right sorted) as [answer [computed agrees]].
 destruct (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) left right sorted)
   as [accepted|error rejected]; cbn.
 - assert (same : answer = true) by (apply agrees; exact accepted). now rw -same.
 - destruct answer; [|exact computed]. exfalso. apply rejected, agrees. reflexivity.
Qed.

Corollary infer_template_conversion_split_iff {Γ t u A B s}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u B ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
 (infer_template_conversion_split declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some true) <->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
 destruct (infer_template_conversion_split_independent_total left right sorted) as [answer [computed agrees]].
 split.
 - intro accepted. destruct computed as [terminates result], accepted as [_ accepts].
   apply agrees. specialize (result terminates). specialize (accepts terminates). congruence.
 - intro converted. pose proof (proj2 agrees converted) as same. now rw same in computed.
Qed.
End Totality.
