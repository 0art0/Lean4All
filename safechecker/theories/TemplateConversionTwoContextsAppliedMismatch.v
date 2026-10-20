(* Distributed under the terms of the MIT license. *)
(** Different opaque heads reject an entire flattened application before
    either head's type or its arguments need to be read. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
 TemplateConversionSpine TemplateConversionTwoContexts TemplateConversionTwoContextsGraph
 TemplateConversionTwoContextsNeutralAgreement TemplateConversionTwoContextsNeutralMismatch
 TemplateConversionTwoContextsSpineAgreement PartialFixpointGraph.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition template_split_opaque_spine_head (t : term) : bool :=
 match t with
 | tRel _ | tConst _ _ | tCase _ _ _ _ | tProj _ _ _ _ _ | tFix _ _ | tCoFix _ _ => true
 | _ => false end.

Lemma template_split_opaque_spine_head_shape h (head : template_split_opaque_spine_head h = true) :
 isApp h = false /\ template_origin_prefix h = [].
Proof. destruct h; try discriminate head; split; reflexivity. Qed.

Definition template_split_applied_head_mismatch (t u : term) : bool :=
 match decompose_app t, decompose_app u with
 | (h,_ :: _),(k,_ :: _) =>
   template_split_opaque_spine_head h && template_split_opaque_spine_head k &&
   negb (template_partial_shortcut (trans h) (trans k)) &&
   template_split_neutral_metadata_mismatch h k
 | _,_ => false end.

Theorem template_split_applied_head_rejection {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) declarations Γ Δ t u
 (shortcut : template_partial_shortcut (trans t) (trans u) = false)
 (mismatch : template_split_applied_head_mismatch t u = true) :
 template_split_neutral_agreement (Σ := Σ) declarations Γ Δ t u.
Proof.
 unfold template_split_applied_head_mismatch in mismatch.
 destruct (decompose_app t) as [h args] eqn:left_shape.
 destruct (decompose_app u) as [k bs] eqn:right_shape.
 destruct args as [|a args]; try discriminate mismatch; destruct bs as [|b bs]; try discriminate mismatch.
 apply Bool.andb_true_iff in mismatch as [prefix different].
 apply Bool.andb_true_iff in prefix as [heads head_shortcut].
 apply Bool.andb_true_iff in heads as [headL headR].
 apply Bool.negb_true_iff in head_shortcut.
 destruct (template_split_opaque_spine_head_shape h headL) as [flatL prefixL].
 destruct (template_split_opaque_spine_head_shape k headR) as [flatR prefixR].
 pose proof (decompose_app_inv left_shape) as left_source.
 pose proof (decompose_app_inv right_shape) as right_source.
 rw left_source right_source in shortcut |- *.
 intro contexts.
 assert (computed : graph (TemplateSplit.step declarations (template_constraint_universes Σ))
   (split_neutral (trans_local Γ) (trans_local Δ) (trans h) (trans k)) (Some false)).
 { apply (orec_returns_graph _ (split_neutral _ _ _ _)).
   change (orec_returns (TemplateSplit.step declarations (template_constraint_universes Σ))
     (TemplateSplit.neutral_step declarations (template_constraint_universes Σ)
       (trans_local Γ) (trans_local Δ) (trans h) (trans k)) (Some false)).
   unfold TemplateSplit.neutral_step. rw head_shortcut.
   destruct h; try discriminate headL; destruct k; try discriminate headR;
     try discriminate different; cbn [trans];
     try (apply Bool.negb_true_iff in different; rw different); constructor. }
 exists false. split.
 - rw (template_trans_application_spine h (a :: args) flatL prefixL ltac:(discriminate))
     (template_trans_application_spine k (b :: bs) flatR prefixR ltac:(discriminate)) in shortcut |- *.
   exact (template_split_application_heads_false _ _ _ _ _ _ _ _ shortcut computed).
 - split; [discriminate|]. intros no agreement.
   destruct (proj1 (template_split_spine_declarative_components wfΣ Γ h k _ _ flatL flatR agreement))
     as [heads_agree].
   pose proof (same := template_split_neutral_metadata_agreement _ _ _ heads_agree).
   rw different in same. discriminate.
Qed.
