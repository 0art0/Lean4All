(* Distributed under the terms of the MIT license. *)
(** Completeness on returned results for weak-head comparison steps. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution
  PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionInference TemplateConversionInferenceSoundness
  TemplateConversionTelescope TemplateConversionGlobalSoundness TemplateConversionEnvironment
  TemplateConversionCase TemplateConversionProjection
  TemplateConversionSpine TemplateConversionSyntactic TemplateMetadataCompleteness
  TemplateConversionVariables TemplateConversionBlock TemplateConversionHeadReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionComparison TemplateConversionCorrectness TemplateElaborationCompleteness.

From MetaRocq.SafeChecker Require Import PCUICConversionCongruence TemplateConversionBinders
 TemplateConversionReadiness TemplateConversionPositive.


From MetaRocq.SafeChecker Require Import TemplateConversionWorkerPositive TemplateConversionGlobalAgreement.
Section ReadyHeadAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).
Variables (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool).
Hypothesis complete_types : forall Γ A B s answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s) -> cumulSpec0 typing Σ Γ Conv A B (tSort s) ->
 template_compare_types compare (trans_local Γ) (trans A) (trans B) = Some answer -> answer = true.

Lemma template_compare_ready_products_agree {Γ na nb sa sb sc sd A B C D T U answer}
 (left : typing Σ Γ (tProd na sa sb A B) T)
 (right : typing Σ Γ (tProd nb sc sd C D) U)
 (converted : cumulSpec0 typing Σ Γ Conv (tProd na sa sb A B) (tProd nb sc sd C D) T)
 (computed : template_compare_ready_heads (template_constraint_universes Σ) compare neutral
   (trans_local Γ) (trans (tProd na sa sb A B)) (trans (tProd nb sc sd C D)) = Some answer) : answer = true.
Proof.
 destruct ((proj1 (template_products_conversion_iff wfΣ hInj hNorm left right)) (sq converted))
   as [names [[domains] [codomains]]].
 change ((if eqb na.(binder_relevance) nb.(binder_relevance) then
   template_and (template_compare_types compare (trans_local Γ) (trans A) (trans C))
     (fun _ => template_compare_types compare (trans_local (Γ ,, vass na sa A)) (trans B) (trans D))
   else Some false) = Some answer) in computed.
 unfold eq_binder_annot in names. rw names ReflectEq.eqb_refl in computed.
 destruct (template_compare_types compare (trans_local Γ) (trans A) (trans C))
   as [accepted|] eqn:checked_domain; [|discriminate].
 pose proof (yes := complete_types _ _ _ _ _ (cumul_typing wfΣ _ Conv _ _ _ domains).1
   (cumul_typing wfΣ _ Conv _ _ _ domains).2 domains checked_domain). subst accepted.
 change (template_compare_types compare (trans_local (Γ ,, vass na sa A)) (trans B) (trans D) = Some answer)
   in computed.
 exact (complete_types _ _ _ _ _ (cumul_typing wfΣ _ Conv _ _ _ codomains).1
   (cumul_typing wfΣ _ Conv _ _ _ codomains).2 codomains computed).
Qed.

Lemma template_compare_ready_sorts_agree {Γ sa sb T U answer}
 (left : typing Σ Γ (tSort sa) T) (right : typing Σ Γ (tSort sb) U)
 (converted : cumulSpec0 typing Σ Γ Conv (tSort sa) (tSort sb) T)
 (computed : (template_constraint_universes Σ).(template_sort_compare) sa sb = Some answer) : answer = true.
Proof.
 pose proof (canonical := type_Sort Σ Γ sa (typing_wf_local left) (conv_boundary_Sort_wf left)).
 pose proof (other := type_Sort Σ Γ sb (typing_wf_local right) (conv_boundary_Sort_wf right)).
 pose proof (at_sort := conv_retarget (wfΣ := wfΣ) converted canonical).
 pose proof (equal := property1_sort hInj Γ Conv sa sb (Sort.super sa) (Sort.super sb) (Sort.super sa)
   (TypingCertificates.dn_whnf_sort Σ Γ sa) (TypingCertificates.dn_whnf_sort Σ Γ sb) canonical other at_sort).
 change (Some (normal_sort_eqb Σ sa sb) = Some answer) in computed.
 assert (accepted : normal_sort_eqb Σ sa sb = true) by (now apply normal_sort_eqb_spec).
 rw accepted in computed. now injection computed.
Qed.
End ReadyHeadAgreement.

From MetaRocq.SafeChecker Require Import TemplateConversionHeadAgreement
 PCUICCertifiedNormalComputation PCUICCertifiedHeadComputation.
From MetaRocq.PCUIC.Conversion Require Import PCUICComputationalNormalCertification PCUICNormalComparisonInduction.

Lemma template_compare_ready_inductives universes compare neutral Γ ind ind' inst inst' args other :
 template_compare_ready_heads universes compare neutral Γ
   (trans (tInd ind inst args)) (trans (tInd ind' inst' other)) =
 neutral Γ (trans (tInd ind inst args)) (trans (tInd ind' inst' other)).
Proof. destruct args, other; reflexivity. Qed.

Lemma template_compare_ready_opaque universes compare neutral {cf : checker_flags}
 {Σ : global_env_ext} Γ t u
 (opaque : TypingCertificates.whne Σ Γ t) :
 template_compare_ready_heads universes compare neutral (trans_local Γ) (trans t) (trans u) =
 neutral (trans_local Γ) (trans t) (trans u).
Proof.
 destruct (trans t) eqn:erasedt; destruct (trans u); try reflexivity.
 - apply template_trans_sort_inv in erasedt. subst t. depelim opaque.
   all: try head_absurd.
 - destruct (template_trans_product_inv _ _ _ _ erasedt) as [sa [sb [A [B [[shape erasedA] erasedB]]]]].
   subst t. depelim opaque. all: try head_absurd.
Qed.

Section TypeHeadAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).
Variables (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool).
Hypothesis complete_types : forall Γ A B s answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s) -> cumulSpec0 typing Σ Γ Conv A B (tSort s) ->
 template_compare_types compare (trans_local Γ) (trans A) (trans B) = Some answer -> answer = true.
Hypothesis neutral_complete : forall Γ t u A B answer,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 template_declarative_head_agree Σ Γ t u ->
 neutral (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true.

Theorem template_compare_ready_types_agree {Γ t u sa sb answer}
 (left : typing Σ Γ t (tSort sa)) (right : typing Σ Γ u (tSort sb))
 (normal_left : PCUICDeepNormal.whnf Σ Γ t) (normal_right : PCUICDeepNormal.whnf Σ Γ u)
 (ready_left : template_head_ready (trans t)) (ready_right : template_head_ready (trans u))
 (converted : cumulSpec0 typing Σ Γ Conv t u (tSort sa))
 (computed : template_compare_ready_heads (template_constraint_universes Σ) compare neutral
   (trans_local Γ) (trans t) (trans u) = Some answer) : answer = true.
Proof.
 pose proof (certified_left := ComputationalCertification.computational_derivation_certification wfΣ hInj normal_left _ left).
 pose proof (certified_right := ComputationalCertification.computational_derivation_certification wfΣ hInj normal_right _ right).
 pose proof (agreement := hInj Γ Conv t u sa sb sa certified_left certified_right left right converted).
 depelim agreement.
 - eapply template_compare_ready_sorts_agree; [exact wfΣ|exact hInj|exact left|exact right|exact converted|exact computed].
 - eapply template_compare_ready_products_agree;
     [exact wfΣ|exact hInj|exact hNorm|exact complete_types|exact left|exact right|exact converted|exact computed].
 - rw template_compare_ready_inductives in computed.
   eapply neutral_complete; [exact left|exact right|exact ready_left|exact ready_right| |exact computed].
   apply tdha_ind; [exact c1|exact (cumul_ctx_inst_All2 c2)].
 - rw (template_compare_ready_opaque _ _ _ _ _ _ w) in computed.
   eapply neutral_complete; [exact left|exact right|exact ready_left|exact ready_right| |exact computed].
   apply tdha_neutral. exact (declarative_neutral_injectivity (comparison_neutral_injectivity hComparison)
     Γ A B (tSort sa) (dpt_sort Σ Γ sa) w w0 converted).
Qed.
End TypeHeadAgreement.
