(* Distributed under the terms of the MIT license. *)
(** * The direct checker's oracle for the unguarded kernel

    At the guard [accept_all_guard] the kernel's guard holds of every block
    and asks for no obligation, so of [direct_recursive_guard_spec] only the
    syntactic restrictions [wf_fixpoint] and [wf_cofixpoint] remain.  The
    oracle below is the decision of those restrictions on the Template block
    ([TemplateRecursiveWellformed]), whose soundness assumes [DeepTypeCtorInjStatement], which
    [direct_inductive_resources] supplies. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICTelescopeWf PCUICAnnotatedSmash PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate
  PCUICNormalSound PCUICComputationalNormalSound PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
  TemplateConversionAgreements TemplateStaged
  TemplateDirectInductive TemplateDirectCheckEliminations
  TemplateDirectInductiveCorrectness TemplateDirectKernelEnvironment TemplateGuardSpecification
  TemplateRecursiveWellformed.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
From Partial Require Import Util Partial.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICUncheckedGuard.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
#[local] Existing Instances accept_all_guard accept_all_guard_correct.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** The oracle: the kernel's syntactic restrictions on recursive blocks
    ([TemplateRecursiveWellformed]), and no guard. *)
Definition direct_unguarded_guard : direct_staged_guard :=
  fun _ _ _ ds is_cofix _ mfix =>
    if is_cofix then direct_wf_cofixpoint ds mfix else direct_wf_fixpoint ds mfix.

(** ** The oracle's specification at [accept_all_guard] *)

Lemma direct_unguarded_guard_spec {cf : checker_flags}
    {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ)
    (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) univs udecl retro raw :
  staged_declarations_translation Σ.1.(declarations) raw ->
  direct_recursive_guard_spec (Σ := Σ) (direct_unguarded_guard univs udecl retro raw).
Proof.
  intros translated is_cofix Γ mfix wfΓ types bodies accepted.
  destruct is_cofix; cbn [direct_unguarded_guard] in accepted.
  - split; [exact I|].
    exact (direct_wf_cofixpoint_sound wfΣ hInj hNorm translated types accepted).
  - split; [exact I|]. split.
    + exact (direct_wf_fixpoint_sound wfΣ hInj hNorm translated types bodies accepted).
    + apply sq. constructor.
Qed.

(** The direct checker's resources at [accept_all_guard] with this oracle, given the
    four metatheoretic properties every certificate of the direct checker
    assumes.  Without a guard condition normalization fails for non-terminating
    fixpoints, so this is a conditional statement and not a closed
    certificate. *)
Lemma direct_unguarded_resources {cf : checker_flags}
    (injectivity : forall Σ : global_env_ext, wf Σ -> ∥ DeepTypeCtorInjStatement Σ ∥)
    (normalization : forall Σ : global_env_ext, wf Σ -> ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
    (comparison : forall Σ : global_env_ext, wf Σ -> ∥ DeclarativeComparisonInjectivity Σ ∥) :
  direct_inductive_resources direct_unguarded_guard.
Proof.
  split; try assumption.
  intros Σ raw wfΣ translated. destruct (injectivity Σ wfΣ) as [hInj].
  destruct (normalization Σ wfΣ) as [hNorm].
  apply sq. exact (direct_unguarded_guard_spec wfΣ hInj hNorm _ _ _ _ translated).
Qed.

(** The direct checker with this oracle is sound at [accept_all_guard], given
    the three properties; stated for the checker's run.  The same follows
    from [direct_kernel_environment_certificate] with the coincidence
    [direct_unguarded_guard_coincide] below. *)
Lemma direct_unguarded_environment_correct {cf : checker_flags}
    (injectivity : forall Σ : global_env_ext, wf Σ -> ∥ DeepTypeCtorInjStatement Σ ∥)
    (normalization : forall Σ : global_env_ext, wf Σ -> ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
    (comparison : forall Σ : global_env_ext, wf Σ -> ∥ DeclarativeComparisonInjectivity Σ ∥) raw :
  exists result, direct_kernel_environment use_sprop direct_unguarded_guard raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ Σ, wf Σ * (trans_global_env Σ = Some checked) * retroknowledge_wellformed_env Σ ∥
    end.
Proof.
  exact (direct_kernel_environment_correct _
    (direct_unguarded_resources injectivity normalization comparison) raw).
Qed.

(** As the direct checker's Template guard: [accept_all_guard] accepts every
    block, so the Template guard does too, and [template_recursive_guard]
    then runs exactly the oracle. *)
Definition direct_unguarded_template_guard : TemplateGuardChecker :=
  {| template_guard := fun _ _ _ _ _ _ _ => true |}.

Lemma direct_unguarded_recursive_guard univs udecl retro ds is_cofix Γ mfix :
  template_recursive_guard (tgc := direct_unguarded_template_guard) univs udecl retro ds is_cofix Γ mfix =
  direct_unguarded_guard univs udecl retro ds is_cofix Γ mfix.
Proof. destruct is_cofix; reflexivity. Qed.

(** It coincides with [accept_all_guard], which holds of every block. *)
Definition direct_unguarded_guard_coincide {cf : checker_flags} :
  @TemplateGuardCoincide cf accept_all_guard _ _ direct_unguarded_template_guard.
Proof.
  constructor.
  all: constructor; intros Σ ds Γ mfix _; split; [intros _; exact I|intros _; reflexivity].
Defined.

(** It vouches for the obligations: there are none. *)
Definition direct_unguarded_guard_obligations {cf : checker_flags} :
  @TemplateGuardObligations cf accept_all_guard _ _ direct_unguarded_template_guard :=
  template_guard_obligations_none (fun _ _ => eq_refl).
