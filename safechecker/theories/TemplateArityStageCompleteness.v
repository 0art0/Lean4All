(* Distributed under the terms of the MIT license. *)
(** Arity recovery with certificates for checking source constructor fields. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICWfUniverses PCUICWeakeningEnv PCUICConversionBoundary PCUICTelescopeWf.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateAnnotatedTypingCompleteness PCUICGuardAnnotationInterface
  TemplateBidirectional TemplateAnnotationSearch
  TemplateMetadataCompleteness TemplateElaborationCompleteness TemplateFixpointCompleteness
  TemplateEnvUniverses TemplateEnvWalk TemplateEnvCheck TemplateContextCompleteness
  TemplateIndCheck TemplateArityCompleteness TemplateArityTransport.
From MetaRocq.Template Require Ast.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.


Lemma translated_block_universes kn m raw
    (translated : trans_minductive_body kn m = Some raw) :
  raw.(Ast.Env.ind_universes) = m.(ind_universes).
Proof.
  unfold trans_minductive_body in translated.
  destruct map_option_out; cbn in translated; [|discriminate translated].
  injection translated as <-. reflexivity.
Qed.

Section Completeness.
Context {cf : checker_flags} {Σ : global_env_ext} (w : wf Σ)
  (inj : Property1 Σ) (norm : TypingCertificates.DeepNormalizationIn Σ)
  (comparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (guard_annotations : @GuardAnnotationInvariant cf).

(** Every successful first-stage certificate carries transport of source
    typing and conversion, conditional only on the recursive guard's
    compatibility with the rebuilt environment. *)
Theorem check_arities_typed_complete_with_transport kn m body kelim raw
    (typed : on_inductive (lift_typing typing) Σ kn m)
    (one_body : m.(ind_bodies) = [body])
    (completed : body.(ind_kelim) = Some kelim)
    (translated : trans_minductive_body kn m = Some raw)
    (same_universes : Σ.2 = m.(ind_universes))
    (fresh : fresh_global kn Σ.1.(declarations))
    (valid_universes : on_udecl Σ.1.(universes) m.(ind_universes)) :
  eventually (fun fuel =>
    {ar : checked_arities (Σ := Σ) kn raw &
      (check_arities (sq w) (sq inj) (sq norm) (sq comparison) guards
        fuel kn raw = Some ar) *
      (∥ conv_ctx Σ ar.(ar_params) m.(ind_params) ∥ *
       (∥ conv_ctx Σ (ar.(ar_params) ,,, ar.(ar_shape).(cb_indices))
          (m.(ind_params) ,,, body.(ind_indices)) ∥ *
        (arity_guard_compatibility m ar ->
         ∥ (forall Γ t T, typing (arities_env Σ kn m) Γ t T ->
              typing (recovered_arities_environment ar) Γ t T) *
            (forall Γ pb t u A, cumulSpec0 typing (arities_env Σ kn m) Γ pb t u A ->
              cumulSpec0 typing (recovered_arities_environment ar) Γ pb t u A) ∥)))}).
Proof.
  pose proof (bodies := typed.(onInductives)). rw one_body in bodies.
  depelim bodies. rename o into body_typed.
  pose proof (arity := body_typed.(onArity)).
  destruct arity as [unused [arity_sort [sorted conditions]]].
  rw body_typed.(ind_arity_eq) in sorted.
  destruct (it_mkProd_or_LetIn_body (wfΣ := w) _ _ _ _ _ sorted) as [T inner].
  rw app_context_nil_l in inner.
  pose proof (context_typed := it_mkProd_or_LetIn_wf_local (wfΣ := w) _ _ _ _ _ inner).
  destruct (check_arities_typed_complete_with_agreement w inj norm comparison
    guards guard_annotations kn m body kelim raw typed one_body completed translated same_universes
    fresh valid_universes) as [bound complete].
  exists bound. intros fuel enough.
  destruct (complete fuel enough) as [ar [found [parameters [sorts contexts]]]].
  exists ar. split; [exact found|]. split; [exact parameters|].
  split; [exact contexts|]. intro compatible.
  eapply (recovered_arity_typing_conversion ar m body); try eassumption.
  - symmetry; exact same_universes.
  - rw (translated_block_universes kn m raw translated). symmetry; exact same_universes.
  - unfold on_udecl_prop. rw same_universes. exact (proj1 (proj2 valid_universes)).
Qed.
End Completeness.
