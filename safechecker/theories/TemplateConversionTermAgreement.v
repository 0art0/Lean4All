(* Distributed under the terms of the MIT license. *)
(** Completeness on returned results for term comparison. *)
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
  TemplateConversionCase TemplateConversionCaseTransport TemplateConversionProjection
  TemplateConversionSpine TemplateConversionSyntactic TemplateMetadataCompleteness
  TemplateConversionVariables TemplateConversionBlock TemplateConversionHeadReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionComparison TemplateConversionCorrectness TemplateElaborationCompleteness.

From MetaRocq.SafeChecker Require Import PCUICConversionCongruence TemplateConversionBinders
 TemplateConversionReadiness TemplateConversionPositive TemplateConversionRecord.

From MetaRocq.SafeChecker Require Import TemplateConversionWorkerPositive TemplateConversionRecordPositive.


From MetaRocq.SafeChecker Require Import TemplateConversionTermPositive TemplateConversionHeadAgreement
 TemplateConversionPositiveAgreement TemplateConversionPositiveHeadAgreement TemplateConversionRecordAgreement
 TemplateConversionWhnfSimulation PCUICCertifiedNormalComputation PCUICSafeConversionView.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction PCUICComputationalNormalCertification.
Module C := TypingCertificates.
Section TermAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Variables (infer : Ast.Env.context -> Ast.term -> option Ast.term)
 (sort_of : Ast.Env.context -> Ast.term -> option sort)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 (neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool).
Hypothesis readers : forall Γ t A raw, typing Σ Γ t A ->
 infer (trans_local Γ) (trans t) = Some raw -> ∥ template_reader_origin Σ Γ t raw ∥.
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 sort_of (trans_local Γ) (trans t) = Some s -> ∥ typing Σ Γ t (tSort s) ∥.
Hypothesis complete : forall Γ A s t u answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true.
Hypothesis neutral_complete : forall Γ t u A B answer,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 template_declarative_head_agree Σ Γ t u ->
 neutral (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true.

Theorem template_compare_observations_agree {Γ A s t u answer}
 (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false)
 (normalA : C.whnf Σ Γ A)
 (not_product : match trans A with Ast.tProd _ _ _ => False | _ => True end)
 (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (normal_left : PCUICDeepNormal.whnf Σ Γ t) (normal_right : PCUICDeepNormal.whnf Σ Γ u)
 (ready_left : template_head_ready (trans t)) (ready_right : template_head_ready (trans u))
 (converted : cumulSpec0 typing Σ Γ Conv t u A)
 (computed : template_compare_observations declarations (template_constraint_universes Σ)
   infer sort_of compare neutral (trans_local Γ) (trans A) (trans t) (trans u) = Some answer) : answer = true.
Proof.
 destruct (template_nonproduct_type_shape wfΣ hInj hNorm hComparison sorted nonproof normalA not_product)
   as [[positive]|[[ind [inst [params [md [id [cd [shape [declared record]]]]]]]]]].
 - unfold template_compare_observations in computed.
   destruct (AstUtils.decompose_app (trans A)) as [h args] eqn:decomposed.
   destruct h; try discriminate computed;
     try solve [exact (template_compare_ready_positive_agrees wfΣ hInj hNorm hComparison _ _ _
       sorts complete neutral_complete left right sorted nonproof positive normal_left normal_right
       ready_left ready_right converted computed)].
   destruct (template_trans_inductive_inv wfΣ hInj sorted decomposed) as [source_args [shape erased]]. subst A.
   destruct (inversion_tInd sorted) as [md [id [context [declared rest]]]] .
   destruct (template_declared_inductive wfΣ translated declared) as [rawmd [rawid [[block body] lookup]]].
   pose proof (positive_head := positive_type_head (sq wfΣ) (sq positive)).
   pose proof (nonrecord := (proj2 (proj2 positive_head)) _ _ _ _ _ eq_refl declared).
   rw lookup (template_translated_eta_record _ _ _ _ _ _ body) nonrecord in computed.
   exact (template_compare_ready_positive_agrees wfΣ hInj hNorm hComparison _ _ _ sorts complete neutral_complete
     left right sorted nonproof positive normal_left normal_right ready_left ready_right converted computed).
 - subst A.
   destruct (template_declared_inductive wfΣ translated (proj1 declared))
     as [rawmd [rawid [[block body] lookup]]].
   unfold template_compare_observations in computed.
   change (trans (tInd ind inst params)) with (Ast.mkApps (Ast.tInd ind inst) (map trans params)) in computed.
   rw (AstUtils.decompose_app_mkApps (Ast.tInd ind inst) _ eq_refl) lookup
     (template_translated_eta_record _ _ _ _ _ _ body) record
     (template_translated_projections _ _ _ _ _ _ body) template_compare_fields_map
     (template_translated_npars _ _ _ block) in computed.
   exact (template_record_loop_agrees wfΣ declared record left right infer sort_of compare
     readers sorts complete answer converted computed).
Qed.

Variable head : Ast.Env.context -> Ast.term -> option Ast.term.
Hypothesis strong_heads : forall Γ t A s raw, typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
 Sort.is_sprop s = false -> head (trans_local Γ) (trans t) = Some raw ->
 ∥ template_whnf_origin Σ Γ t A raw ∥.
Hypothesis head_ready : forall Γ t raw, head Γ t = Some raw -> template_head_ready raw.

Theorem template_compare_step_nonproduct_agrees {Γ A H s t u answer}
 (sortedA : typing Σ Γ A (tSort s)) (sortedH : typing Σ Γ H (tSort s))
 (nonproof : Sort.is_sprop s = false) (normalH : C.whnf Σ Γ H)
 (type_conversion : cumulSpec0 typing Σ Γ Conv A H (tSort s))
 (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (not_product : match trans H with Ast.tProd _ _ _ => False | _ => True end)
 (type_head : head (trans_local Γ) (trans A) = Some (trans H))
 (converted : cumulSpec0 typing Σ Γ Conv t u A)
 (computed : template_compare_step declarations (template_constraint_universes Σ) head sort_of infer compare neutral
   (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer) : answer = true.
Proof.
 destruct (head (trans_local Γ) (trans t)) as [rawt|] eqn:readt.
 2:{ unfold template_compare_step in computed. rw type_head in computed.
     destruct (trans H); try contradiction; rw readt in computed; discriminate. }
 destruct (head (trans_local Γ) (trans u)) as [rawu|] eqn:readu.
 2:{ unfold template_compare_step in computed. rw type_head in computed.
     destruct (trans H); try contradiction; rw readt readu in computed; discriminate. }
 rw (template_compare_step_observations _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   not_product type_head readt readu) in computed.
 destruct (strong_heads _ _ _ _ _ left sortedA nonproof readt) as [[t' [erasedt [convertedt normalt]]]].
 destruct (strong_heads _ _ _ _ _ right sortedA nonproof readu) as [[u' [erasedu [convertedu normalu]]]].
 pose proof (typedt := (cumul_typing wfΣ _ Conv _ _ _ convertedt).2).
 pose proof (typedu := (cumul_typing wfΣ _ Conv _ _ _ convertedu).2).
 assert (left_at_H : typing Σ Γ t' H) by (eapply type_Cumul; eassumption).
 assert (right_at_H : typing Σ Γ u' H) by (eapply type_Cumul; eassumption).
 assert (between : cumulSpec0 typing Σ Γ Conv t' u' A).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) left)|now apply cumul_Sym|].
   eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) left)|exact converted|exact convertedu]. }
 pose proof (readyt := head_ready _ _ _ readt). rw -erasedt in readyt.
 pose proof (readyu := head_ready _ _ _ readu). rw -erasedu in readyu.
 rw -erasedt -erasedu in computed.
 exact (template_compare_observations_agree sortedH nonproof normalH not_product left_at_H right_at_H
   normalt normalu readyt readyu (conv_retarget (wfΣ := wfΣ) between left_at_H) computed).
Qed.

Theorem template_compare_step_eta_agrees {Γ A t u na sa sb D E sp parent_sort answer}
 (left : typing Σ Γ t A)
 (product : typing Σ Γ (tProd na sa sb D E) (tSort sp))
 (left_at_product : typing Σ Γ t (tProd na sa sb D E))
 (right_at_product : typing Σ Γ u (tProd na sa sb D E))
 (type_head : head (trans_local Γ) (trans A) = Some (trans (tProd na sa sb D E)))
 (converted : cumulSpec0 typing Σ Γ Conv t u A)
 (computed : template_compare_step declarations (template_constraint_universes Σ) head sort_of infer compare neutral
   (trans_local Γ) (trans A) parent_sort (trans t) (trans u) = Some answer) : answer = true.
Proof.
 unfold template_compare_step in computed. rw type_head in computed.
 change (match sort_of (trans_local (Γ ,, vass na sa D)) (trans E) with
   | Some rs => compare (trans_local (Γ ,, vass na sa D)) (trans E) rs
       (Ast.mkApps (Ast.lift 1 0 (trans t)) [Ast.tRel 0])
       (Ast.mkApps (Ast.lift 1 0 (trans u)) [Ast.tRel 0])
   | None => None end = Some answer) in computed.
 destruct (sort_of (trans_local (Γ ,, vass na sa D)) (trans E)) as [read_sb|] eqn:read; [|discriminate].
 pose proof (codomain := inversion_Prod_codom product).
 destruct (sorts _ _ _ _ codomain read) as [read_E].
 destruct (eta_fun_conversion_inverse (sq wfΣ) (sq product) (sq left_at_product) (sq right_at_product)
   (sq (conv_retarget (wfΣ := wfΣ) converted left_at_product))) as [body_conversion].
 rw -(template_trans_eta na sa sb D E t) -(template_trans_eta na sa sb D E u) in computed.
 exact (complete _ _ _ _ _ _ read_E (cumul_typing wfΣ _ Conv _ _ _ body_conversion).1
   (cumul_typing wfΣ _ Conv _ _ _ body_conversion).2 body_conversion computed).
Qed.

Theorem template_compare_step_terms_agree {Γ A s t u answer}
 (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false)
 (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (converted : cumulSpec0 typing Σ Γ Conv t u A)
 (computed : template_compare_step declarations (template_constraint_universes Σ) head sort_of infer compare neutral
   (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer) : answer = true.
Proof.
 destruct (head (trans_local Γ) (trans A)) as [rawH|] eqn:readA.
 2:{ unfold template_compare_step in computed. rw readA in computed. discriminate. }
 assert (sort_sort : typing Σ Γ (tSort s) (tSort (Sort.super s)))
   by (eapply type_Sort; [exact (typing_wf_local sorted)|exact (typing_wf_sort wfΣ sorted)]).
 assert (super_relevant : Sort.is_sprop (Sort.super s) = false) by (destruct s; reflexivity).
 destruct (strong_heads _ _ _ _ _ sorted sort_sort super_relevant readA)
   as [[H [erasedH [convertedA normalH]]]].
 pose proof (typedH := (cumul_typing wfΣ _ Conv _ _ _ convertedA).2).
 pose proof (certifiedH := ComputationalCertification.computational_derivation_certification wfΣ hInj normalH _ typedH).
 rw -erasedH in readA.
 destruct (trans H) eqn:shape;
   try solve [eapply (template_compare_step_nonproduct_agrees sorted typedH nonproof certifiedH convertedA left right);
     [rw shape; exact I|now rw shape|exact converted|exact computed]].
 destruct (template_trans_product_inv _ _ _ _ shape) as [sa [sb [D [E [[source erasedD] erasedE]]]]]. subst H.
 assert (left_at_product : typing Σ Γ t (tProd na sa sb D E)) by (eapply type_Cumul; eassumption).
 assert (right_at_product : typing Σ Γ u (tProd na sa sb D E)) by (eapply type_Cumul; eassumption).
 eapply (template_compare_step_eta_agrees left typedH left_at_product right_at_product);
   [now rw shape|exact converted|exact computed].
Qed.
End TermAgreement.
