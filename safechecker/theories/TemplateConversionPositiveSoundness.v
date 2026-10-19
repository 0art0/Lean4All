(* Distributed under the terms of the MIT license. *)
(** Mutual soundness of direct Template evaluation and positive conversion verdicts. *)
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

From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import TemplateConversionTermPositive TemplateConversionWorkerPositive
 TemplateConversionNeutralPositive TemplateConversionEvaluation TemplateFixpointCompleteness TemplateBidirectional PCUICSafeConversionComplete.

Record template_positive_sound_at {cf : checker_flags} (Σ : global_env_ext)
 (declarations : Ast.Env.global_declarations) (fuel : nat) : Prop := {
 template_positive_heads : forall Γ t A raw, typing Σ Γ t A ->
   template_whnf declarations (template_constraint_universes Σ) fuel (trans_local Γ) (trans t) = Some raw ->
   ∥ template_head_origin Σ Γ t A raw ∥;
 template_positive_readers : forall Γ t A raw, typing Σ Γ t A ->
   template_infer declarations (template_constraint_universes Σ) fuel (trans_local Γ) (trans t) = Some raw ->
   ∥ template_reader_origin Σ Γ t raw ∥;
 template_positive_sorts : forall Γ t A s, typing Σ Γ t A ->
   template_sort declarations (template_constraint_universes Σ) fuel (trans_local Γ) (trans t) = Some s ->
   ∥ typing Σ Γ t (tSort s) ∥;
 template_positive_terms : forall Γ A s t u,
   typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
   template_compare_with fuel (template_compare_worker declarations (template_constraint_universes Σ) fuel)
     (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
   ∥ cumulSpec0 typing Σ Γ Conv t u A ∥;
 template_positive_types : forall Γ A B sa sb,
   typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
   template_compare_with fuel (template_compare_worker declarations (template_constraint_universes Σ) fuel)
     (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans A) (trans B) = Some true ->
   ∥ cumulSpec0 typing Σ Γ Conv A B (tSort sa) ∥;
 template_positive_neutrals : forall Γ t u A B,
   typing Σ Γ t A -> typing Σ Γ u B ->
   template_head_ready (trans t) -> template_head_ready (trans u) ->
   template_compare_neutral declarations (template_constraint_universes Σ) fuel (trans_local Γ)
     (trans t) (trans u) = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥;
 template_positive_typed : forall Γ t u A B,
   typing Σ Γ t A -> typing Σ Γ u B ->
   template_compare_typed fuel (template_infer declarations (template_constraint_universes Σ) fuel)
     (template_sort declarations (template_constraint_universes Σ) fuel)
     (template_compare_with fuel (template_compare_worker declarations (template_constraint_universes Σ) fuel))
     (trans_local Γ) (trans t) (trans u) = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥
}.

Section PositiveSoundness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
 (compatible : annotation_recursive_compatibility (Σ := Σ))
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

Let shortcuts fuel Γ t u A B (left : typing Σ Γ t A) (right : typing Σ Γ u B)
 (accepted : TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u) = true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥ :=
 template_syntactic_sound wfΣ hInj hNorm hComparison guards compatible fuel Γ t u accepted A B left right.

Lemma template_compare_with_types_positive fuel {Γ t u sa sb}
 (left : typing Σ Γ t (tSort sa)) (right : typing Σ Γ u (tSort sb))
 (worker : template_compare_worker declarations universes fuel (trans_local Γ)
   (Ast.tSort sa) (Sort.super sa) (trans t) (trans u) = Some true ->
   ∥ cumulSpec0 typing Σ Γ Conv t u (tSort sa) ∥)
 (computed : template_compare_with fuel (template_compare_worker declarations universes fuel)
   (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u (tSort sa) ∥.
Proof.
 unfold template_compare_with in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u)) eqn:shortcut.
 - exact (shortcuts _ _ _ _ _ _ left right shortcut).
 - assert (relevant : Sort.is_sprop (Sort.super sa) = false) by (destruct sa; reflexivity).
   rw relevant in computed. exact (worker computed).
Qed.

Theorem template_conversion_positive_sound fuel : template_positive_sound_at Σ declarations fuel.
Proof.
 induction fuel as [|n [heads readers sorts terms types neutrals typed]].
 - assert (heads : forall Γ t A raw, typing Σ Γ t A ->
     template_whnf declarations universes 0 (trans_local Γ) (trans t) = Some raw ->
     ∥ template_head_origin Σ Γ t A raw ∥) by (intros; discriminate).
   assert (readers : forall Γ t A raw, typing Σ Γ t A ->
     template_infer declarations universes 0 (trans_local Γ) (trans t) = Some raw ->
     ∥ template_reader_origin Σ Γ t raw ∥) by (intros; discriminate).
   assert (sorts : forall Γ t A s, typing Σ Γ t A ->
     template_sort declarations universes 0 (trans_local Γ) (trans t) = Some s ->
     ∥ typing Σ Γ t (tSort s) ∥) by (intros; discriminate).
   assert (terms : forall Γ A s t u, typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
     template_compare_with 0 (template_compare_worker declarations universes 0)
       (trans_local Γ) (trans A) s (trans t) (trans u) = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
   { intros Γ A s t u sorted left right computed.
     eapply template_compare_with_accepts; [exact (shortcuts 0)|exact left|exact right|exact sorted| |exact computed].
     discriminate. }
   assert (types : forall Γ A B sa sb, typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
     template_compare_with 0 (template_compare_worker declarations universes 0)
       (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans A) (trans B) = Some true ->
     ∥ cumulSpec0 typing Σ Γ Conv A B (tSort sa) ∥).
   { intros Γ A B sa sb left right computed.
     eapply template_compare_with_types_positive; [exact left|exact right| |exact computed]. discriminate. }
   constructor; try assumption.
   + intros Γ t u A B left right ready_t ready_u computed.
     change ((if TemplateSyntacticComparison.template_syntax_equal 0 (trans t) (trans u) then Some true else None) = Some true) in computed.
     destruct (TemplateSyntacticComparison.template_syntax_equal 0 (trans t) (trans u)) eqn:shortcut; [|discriminate].
     exact (shortcuts _ _ _ _ _ _ left right shortcut).
   + intros Γ t u A B left right computed.
     exact (template_compare_typed_accepts wfΣ 0 _ _ _ (shortcuts 0) readers sorts types terms left right computed).
 - assert (worker : forall Γ A s t u, typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
     template_compare_worker declarations universes (S n)
       (trans_local Γ) (trans A) s (trans t) (trans u) = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
   { intros Γ A s t u sorted left right computed. rw template_compare_worker_step in computed.
     exact (template_compare_step_terms_accepts wfΣ hInj hNorm translated _ _
       (fun Δ X Y sx sy l r c => types Δ X Y sx sy l r
         (eq_trans (eq_sym (template_compare_types_at_sort declarations universes n _ sx _ _)) c))
       (fun Δ X sx rx x y sorted same l r c => terms Δ X sx x y sorted l r
         (eq_trans (template_compare_relevance_only declarations universes n _ _ _ _ _ _ (eq_sym same)) c))
       neutrals _ heads (template_whnf_head_ready declarations universes n) sorted left right computed). }
   assert (new_terms : forall Γ A s t u, typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
     template_compare_with (S n) (template_compare_worker declarations universes (S n))
       (trans_local Γ) (trans A) s (trans t) (trans u) = Some true -> ∥ cumulSpec0 typing Σ Γ Conv t u A ∥).
   { intros Γ A s t u sorted left right computed.
     eapply template_compare_with_accepts; [exact (shortcuts (S n))|exact left|exact right|exact sorted| |exact computed].
     exact (worker _ _ _ _ _ sorted left right). }
   assert (new_types : forall Γ A B sa sb, typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
     template_compare_with (S n) (template_compare_worker declarations universes (S n))
       (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans A) (trans B) = Some true ->
     ∥ cumulSpec0 typing Σ Γ Conv A B (tSort sa) ∥).
   { intros Γ A B sa sb left right computed.
     eapply template_compare_with_types_positive; [exact left|exact right| |exact computed].
     exact (template_compare_worker_types_accepts wfΣ hInj hNorm declarations n heads sorts types neutrals left right). }
   assert (new_heads : forall Γ t A raw, typing Σ Γ t A ->
     template_whnf declarations universes (S n) (trans_local Γ) (trans t) = Some raw ->
     ∥ template_head_origin Σ Γ t A raw ∥).
   { intros Γ t A raw left computed.
     exact (template_head_origin_step wfΣ hInj translated universes n heads terms left computed). }
   assert (new_readers : forall Γ t A raw, typing Σ Γ t A ->
     template_infer declarations universes (S n) (trans_local Γ) (trans t) = Some raw ->
     ∥ template_reader_origin Σ Γ t raw ∥).
   { intros Γ t A raw left computed.
     exact (template_reader_origin_step wfΣ hInj hNorm translated universes n heads readers sorts left computed). }
   assert (new_sorts : forall Γ t A s, typing Σ Γ t A ->
     template_sort declarations universes (S n) (trans_local Γ) (trans t) = Some s ->
     ∥ typing Σ Γ t (tSort s) ∥).
   { intros Γ t A s left computed.
     exact (template_sort_origin_step wfΣ universes n heads readers left computed). }
   constructor; try assumption.
   + intros Γ t u A B left right ready_t ready_u computed.
     exact (template_neutral_accepts_step wfΣ hInj hNorm translated n heads readers sorts terms types neutrals
       (shortcuts (S n)) left right ready_t ready_u computed).
   + intros Γ t u A B left right computed.
     exact (template_compare_typed_accepts wfΣ (S n) _ _ _ (shortcuts (S n)) new_readers new_sorts new_types new_terms left right computed).
Qed.


Corollary template_direct_acceptance_sound fuel {Γ A s t u}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : isconv_template_direct declarations universes fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
 destruct (template_conversion_positive_sound fuel) as [heads readers sorts terms types neutrals typed].
 exact (terms _ _ _ _ _ sorted left right computed).
Qed.

Corollary template_direct_acceptance_certified fuel {Γ A s t u}
 (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
 (sorted : ∥ typing Σ Γ A (tSort s) ∥)
 (computed : isconv_template_direct declarations universes fuel (trans_local Γ)
   (trans A) s (trans t) (trans u) = Some true) :
 conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) left right sorted) = true.
Proof.
 apply isconv_term_view_iff.
 destruct left as [left], right as [right], sorted as [sorted].
 exact (template_direct_acceptance_sound fuel sorted left right computed).
Qed.
End PositiveSoundness.
