(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Running the checker on a quoted Rocq term

    [check_template_environment_bounded] takes an [Ast.Env.global_env], which is what
    the quoting plugin of [template-rocq] returns, so the two fit together
    with nothing in between: quote a Rocq definition recursively, hand the
    environment to the checker, and reduce.

    [elaboration_resources] supplies squashed normalization and injectivity
    hypotheses, used to justify definedness and correctness. The normalizer
    searches for fuel computationally; [PartialFixpoint] supplies transparent
    accessibility for reduction inside Rocq. Extraction erases these proofs.

    These examples use [unchecked_guard_checker], which accepts every
    recursive block under the explicit [assumed_guarded] trust assumption.
    It is a temporary execution backend, not a guard validation procedure.

    Other decisions used by the checker must also be transparent for
    [vm_compute] to evaluate them. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView
  TemplateAnnotationSearch TemplateEnvCheck TemplateIndCheck PCUICUncheckedGuard
  PCUICUncheckedGuardAnnotations PCUICGuardAnnotationInterface.
From MetaRocq.Template Require Import Loader.
From MetaRocq.Template Require Ast.
Set Default Goal Selector "!".

#[local] Existing Instance sprop_checker_flags.

(** Metatheoretic hypotheses and the explicit unchecked-guard assumption. *)
Axiom assumed_injectivity : forall Σ : global_env_ext, ∥ wf Σ ∥ -> ∥ Property1 Σ ∥.
Axiom assumed_normalization : forall Σ : global_env_ext, ∥ wf Σ ∥ ->
  ∥ TypingCertificates.DeepNormalizationIn Σ ∥.
Axiom assumed_comparison_injectivity : forall Σ : global_env_ext, ∥ wf Σ ∥ ->
  ∥ DeclarativeComparisonInjectivity Σ ∥.
Axiom assumed_guarded : forall (Σ : global_env_ext) kind Γ ds,
  guard kind Σ Γ ds.

(** The accept-all backend also satisfies annotation transport, using exactly
    the existing unchecked-guard assumption. *)
#[export] Instance quoted_guard_annotations : @GuardAnnotationInvariant sprop_checker_flags :=
  unchecked_guard_annotation_invariant assumed_guarded.

Definition quoted_resources : elaboration_resources sprop_checker_flags :=
  {| res_inj := assumed_injectivity;
     res_norm := assumed_normalization;
     res_comparison_injectivity := assumed_comparison_injectivity;
     res_guard := unchecked_guard_checker assumed_guarded;
     res_fuel := 1000 |}.

Definition accepted {A} (answer : option A) : bool :=
  match answer with Some _ => true | None => false end.

(** ** A definition with binders and a sort *)

Definition identity_on_sorts := fun (A : Type) (x : A) => x.
MetaRocq Quote Recursively Definition quoted_identity := identity_on_sorts.

Definition checked_identity :=
  check_template_environment_bounded quoted_resources quoted_identity.1.

Example identity_is_accepted : accepted checked_identity = true.
Proof. vm_compute. reflexivity. Qed.

(** ** An inductive, with its arity, constructors and eliminations *)

MetaRocq Quote Recursively Definition quoted_nat := nat.

Definition checked_nat := check_template_environment_bounded quoted_resources quoted_nat.1.

Example nat_is_accepted : accepted checked_nat = true.
Proof. vm_compute. reflexivity. Qed.

(** ** A definition that uses the inductive: a constant, a constructor and an
       application, checked in the environment the declarations before it
       built *)

Definition two : nat := S (S O).
MetaRocq Quote Recursively Definition quoted_two := two.

Definition checked_two := check_template_environment_bounded quoted_resources quoted_two.1.

Example two_is_accepted : accepted checked_two = true.
Proof. vm_compute. reflexivity. Qed.

(** Soundness is the separate theorem, and it is a proposition: nothing of it
    survives into the computations above.  That is what the squash sweep
    bought, and it is why they reduce. *)
Theorem checked_two_is_well_formed result :
  checked_two = Some result -> ∥ wf result.π1 ∥.
Proof. exact (check_template_environment_bounded_sound quoted_resources quoted_two.1 result). Qed.
