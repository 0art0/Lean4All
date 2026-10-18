(* Distributed under the terms of the MIT license. *)
(** Every certified weak-head type has a head supported by comparison. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionSpine PCUICSafeConversionHeadComparison.
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Module C := TypingCertificates.

Definition template_supported_type_head (t : Ast.term) : Prop :=
 match (AstUtils.decompose_app t).1 with
 | Ast.tSort _ | Ast.tInd _ _
 | Ast.tRel _ | Ast.tConst _ _ | Ast.tCase _ _ _ _ | Ast.tProj _ _ | Ast.tFix _ _ => True
 | _ => False
 end.
Definition template_supported_type_view (t : Ast.term) : Prop :=
 match t with
 | Ast.tProd _ _ _ => True
 | _ => template_supported_type_head t
 end.

Lemma template_supported_type_head_view t :
 template_supported_type_head t -> template_supported_type_view t.
Proof. destruct t; cbn [template_supported_type_view]; tauto. Qed.

Definition template_supported_source_type_head (t : term) : Prop :=
 match head t with
 | tSort _ | tInd _ _ _
 | tRel _ | tConst _ _ | tCase _ _ _ _ | tProj _ _ _ _ _ | tFix _ _ => True
 | _ => False
 end.

Lemma template_supported_type_head_trans t :
 template_supported_source_type_head t -> template_supported_type_head (trans t).
Proof.
 unfold template_supported_source_type_head, template_supported_type_head, head.
 destruct (decompose_app t) as [h args] eqn:spine.
 rw (template_decompose_trans spine). cbn [fst].
 destruct h; cbn [template_origin_head trans AstUtils.decompose_app]; tauto.
Qed.

Lemma template_certified_neutral_type_head {cf : checker_flags} {Σ : global_env_ext} Γ t :
 C.whne Σ Γ t -> template_supported_type_head (trans t).
Proof.
 intro neutral. apply template_supported_type_head_trans.
 change (match C.nj_whne Γ t with
   | C.nj_whne _ t => template_supported_source_type_head t | _ => True end).
 induction neutral; cbn; try exact I.
 - change (template_supported_source_type_head (mkApps f [mk_app_annot na sA sB A B a])).
   unfold template_supported_source_type_head in *. now rw head_mkApps.
 - unfold template_supported_source_type_head. now rw head_mkApps.
 - unfold template_supported_source_type_head. now rw head_mkApps.
 - unfold template_supported_source_type_head. now rw head_mkApps.
Qed.

Theorem template_certified_type_head_supported {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) {Γ A s}
 (typed : typing Σ Γ A (tSort s)) (normal : C.whnf Σ Γ A) :
 template_supported_type_view (trans A).
Proof.
 destruct (typed_type_head_certificate (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   Γ A s (sq typed) (sq normal)) as [[n certificate]].
 unfold C.deep_type_whnf in certificate. depelim certificate.
 - exact I.
 - exact I.
 - apply template_supported_type_head_view. unfold template_supported_type_head. cbn [trans].
   now rw (AstUtils.decompose_app_mkApps (Ast.tInd _ _) _ eq_refl).
 - apply template_supported_type_head_view. exact (template_certified_neutral_type_head _ _ certificate1).
Qed.

From MetaRocq.PCUIC Require Import PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICComputationalNormalCertification.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionContexts
 TemplateConversionCompleteness TemplateConversionWhnfSimulation TemplateFixpointCompleteness.

(** This applies to the actual raw output, rather than a caller-supplied
    source head. Unsupported type heads therefore cannot account for [None]
    after successful evaluation of a well-typed comparison type. *)
Theorem template_evaluated_type_head_supported {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
 (compatible : annotation_recursive_compatibility (Σ := Σ))
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 fuel {Γ A s raw} (typed : typing Σ Γ A (tSort s))
 (computed : template_whnf declarations (template_constraint_universes Σ) fuel
   (trans_local Γ) (trans A) = Some raw) : template_supported_type_view raw.
Proof.
 pose proof (sorted := type_Sort Σ Γ s (typing_wf_local typed) (typing_wf_sort wfΣ typed)).
 assert (nonproof : Sort.is_sprop (Sort.super s) = false) by (destruct s; reflexivity).
 destruct (template_whnf_certified wfΣ hInj hNorm hComparison guards compatible translated fuel
   typed sorted nonproof computed) as [[H [erased [converted normal]]]].
 pose proof (typedH := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
 pose proof (certified := ComputationalCertification.computational_derivation_certification wfΣ hInj normal _ typedH).
 rewrite <- erased.
 exact (template_certified_type_head_supported wfΣ hInj hNorm hComparison typedH certified).
Qed.
