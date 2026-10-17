(* Distributed under the terms of the MIT license. *)
(** Typed source witnesses and uniform budgets for head contractions. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICComputationalNormalSound PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionInference TemplateConversionInferenceSoundness TemplateConversionEnvironment
  TemplateMetadataCompleteness.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** No typing premise is built into a contraction. In particular the two
    annotation caches of a beta redex need not agree. *)
Inductive template_head_contraction {cf : checker_flags} (Σ : global_env_ext) (Γ : context) :
  term -> term -> Type :=
| template_head_local i d body :
    nth_error Γ i = Some d -> d.(decl_body) = Some body ->
    template_head_contraction Σ Γ (tRel i) (lift (S i) 0 body)
| template_head_delta kn inst cb body :
    declared_constant Σ kn cb -> cb.(cst_body) = Some body ->
    template_head_contraction Σ Γ (tConst kn inst) (subst_instance inst body)
| template_head_zeta na sA a A body B :
    template_head_contraction Σ Γ (tLetIn na sA a A body B) (subst0 [a] body)
| template_head_beta na sa sb A B na' sa' sb' A' B' body a :
    template_head_contraction Σ Γ
      (tApp na sa sb A B (tLambda na' sa' sb' A' B' body) a) (subst0 [a] body).

Inductive template_head_contractions {cf : checker_flags} (Σ : global_env_ext) (Γ : context) :
  term -> term -> Type :=
| template_head_done t : template_head_contractions Σ Γ t t
| template_head_next t u v : template_head_contraction Σ Γ t u ->
    template_head_contractions Σ Γ u v -> template_head_contractions Σ Γ t v.

Section HeadSimulation.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

Theorem template_head_contraction_sound {Γ t u A}
  (step : template_head_contraction Σ Γ t u) (typed : typing Σ Γ t A) :
  cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  destruct step.
  - eapply ComputationalSoundness.rel_step_comparison_sound; [exact wfΣ| |exact typed].
    now rw e /= e0.
  - exact (ComputationalSoundness.constant_step_comparison_sound wfΣ d e typed).
  - exact (ComputationalSoundness.let_step_comparison_sound wfΣ typed).
  - exact (ComputationalSoundness.beta_step_comparison_injective wfΣ hInj typed).
Qed.

Theorem template_head_contractions_sound {Γ t u}
  (steps : template_head_contractions Σ Γ t u) :
  forall A, typing Σ Γ t A -> cumulSpec0 typing Σ Γ Conv t u A.
Proof.
  induction steps as [t|t u v step steps ih]; intros A typed.
  - now apply cumul_Refl.
  - pose proof (converted := template_head_contraction_sound step typed).
    eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact converted|].
    exact (ih A (cumul_typing wfΣ _ Conv _ _ _ converted).2).
Qed.

Context {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (universes : template_universe_comparison).

(** Exposing the lambda in a beta redex needs one additional unit of fuel;
    every contraction then consumes exactly one unit. *)
Lemma template_head_contraction_compute {Γ t u}
  (step : template_head_contraction Σ Γ t u) n :
  template_whnf declarations universes (S (S n)) (trans_local Γ) (trans t) =
  template_whnf declarations universes (S n) (trans_local Γ) (trans u).
Proof.
  destruct step.
  - exact (template_whnf_trans_local_definition declarations universes (S n) Γ i d body e e0).
  - exact (template_whnf_trans_constant wfΣ translated universes (S n) Γ kn inst cb body d e).
  - exact (template_whnf_trans_let declarations universes (S n) Γ na sA a A body B).
  - rw trans_subst. reflexivity.
Qed.

Theorem template_head_contractions_eventually {Γ t u}
  (steps : template_head_contractions Σ Γ t u) raw :
  eventually (fun fuel => template_whnf declarations universes fuel
    (trans_local Γ) (trans u) = Some raw) ->
  eventually (fun fuel => template_whnf declarations universes fuel
    (trans_local Γ) (trans t) = Some raw).
Proof.
  induction steps as [t|t u v step steps ih]; intro complete; [exact complete|].
  destruct (ih complete) as [bound exposed].
  exists (S (Nat.max 1 bound)). intros [|[|n]] enough; try lia.
  rw (template_head_contraction_compute step n). apply exposed. lia.
Qed.

Corollary template_head_contractions_sort {Γ C s}
  (steps : template_head_contractions Σ Γ C (tSort s)) :
  eventually (fun fuel => template_whnf declarations universes fuel
    (trans_local Γ) (trans C) = Some (trans (tSort s))).
Proof.
  apply (template_head_contractions_eventually steps).
  exists 1. intros [|fuel] enough; [lia|reflexivity].
Qed.

Corollary template_head_contractions_product {Γ C na sa sb A B}
  (steps : template_head_contractions Σ Γ C (tProd na sa sb A B)) :
  eventually (fun fuel => template_whnf declarations universes fuel
    (trans_local Γ) (trans C) = Some (trans (tProd na sa sb A B))).
Proof.
  apply (template_head_contractions_eventually steps).
  exists 1. intros [|fuel] enough; [lia|reflexivity].
Qed.

Lemma template_whnf_inductive n Γ ind inst args :
  template_whnf declarations universes (S (S n)) (trans_local Γ) (trans (tInd ind inst args)) =
    Some (trans (tInd ind inst args)).
Proof. destruct args; reflexivity. Qed.

Lemma template_whnf_constructor n Γ ind k inst args :
  template_whnf declarations universes (S (S n)) (trans_local Γ) (trans (tConstruct ind k inst args)) =
    Some (trans (tConstruct ind k inst args)).
Proof. destruct args; reflexivity. Qed.

Corollary template_head_contractions_inductive {Γ C ind inst args}
  (steps : template_head_contractions Σ Γ C (tInd ind inst args)) :
  eventually (fun fuel => template_whnf declarations universes fuel
    (trans_local Γ) (trans C) = Some (trans (tInd ind inst args))).
Proof.
  apply (template_head_contractions_eventually steps).
  exists 2. intros [|[|fuel]] enough; try lia. apply template_whnf_inductive.
Qed.

(** These corollaries discharge the semantic and computational exposure
    premises together, at the fixed type returned by the reader. *)
Theorem template_sort_reader_from_head_contractions {Γ A C s}
  (typed : typing Σ Γ A C)
  (steps : template_head_contractions Σ Γ C (tSort s)) :
  eventually (fun fuel => template_infer declarations universes fuel
    (trans_local Γ) (trans A) = Some (trans C)) ->
  template_sort_complete Σ declarations universes Γ A.
Proof.
  intro complete.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [r sorted].
  exact (template_sort_complete_from_reader wfΣ declarations universes Γ A C s r typed
    (template_head_contractions_sound steps _ sorted) complete (template_head_contractions_sort steps)).
Qed.

Theorem template_application_reader_from_head_contractions
  {Γ na sa sb A B na' sa' sb' A' B' f a C}
  (old_head : typing Σ Γ f (tProd na sa sb A B))
  (argument : typing Σ Γ a A) (inferred : typing Σ Γ f C)
  (steps : template_head_contractions Σ Γ C (tProd na' sa' sb' A' B')) :
  eventually (fun fuel => template_infer declarations universes fuel
    (trans_local Γ) (trans f) = Some (trans C)) ->
  template_reader_complete Σ declarations universes Γ (tApp na sa sb A B f a).
Proof.
  intro complete.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [r sorted].
  pose proof (converted := template_head_contractions_sound steps _ sorted).
  assert (exposed : typing Σ Γ f (tProd na' sa' sb' A' B')).
  { eapply type_Cumul; [exact inferred|exact (cumul_typing wfΣ _ Conv _ _ _ converted).2|exact converted]. }
  exact (template_application_reader_complete wfΣ hInj declarations universes old_head argument exposed
    complete (template_head_contractions_product steps)).
Qed.
End HeadSimulation.
