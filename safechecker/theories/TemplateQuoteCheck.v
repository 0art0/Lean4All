(* Distributed under the terms of the MIT license. *)
(** * Running the checker on a quoted Rocq term

    [check_template_environment] takes an [Ast.Env.global_env], which is what
    the quoting plugin returns, so the two fit together with nothing in
    between: quote a Rocq definition recursively, hand the environment to the
    checker, and reduce.

    What the checker still needs from outside is collected in
    [elaboration_resources].  After the squash sweep three of its four
    arguments are PROPOSITIONS, so assuming them here costs no reduction: a
    proof of a proposition is never scrutinized by the computation.  The
    fourth, the guard decision, is data, and the guard is an axiom of this
    tree, so an input containing a fixpoint or a cofixpoint stops the
    evaluation at the point where the checker asks about it.  Inputs without
    recursion run through.

    NOT COMPILED YET, and so not listed in `_RocqProject.in`: another session
    was editing the pcuic sources in this worktree when this was written, so
    nothing downstream of them could be compiled.  The quoting side IS
    checked, in `template-rocq/theories/QuoteTests.v`.  What is left is to
    compile this file and to see whether [vm_compute] carries
    [check_template_environment] to an answer on the one declaration below,
    and how fast. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView
  TemplateAnnotationSearch TemplateEnvCheck TemplateIndCheck.
From MetaRocq.Template Require Import Loader.
From MetaRocq.Template Require Ast.
Set Default Goal Selector "!".

#[local] Existing Instance sprop_checker_flags.

(** The three propositional assumptions, and the guard decision. *)
Axiom assumed_injectivity : forall Σ : global_env_ext, ∥ wf Σ ∥ -> ∥ Property1 Σ ∥.
Axiom assumed_normalization : forall Σ : global_env_ext, ∥ wf Σ ∥ ->
  ∥ TypingCertificates.DeepNormalizationIn Σ ∥.
Axiom assumed_comparison : forall Σ : global_env_ext, ∥ wf Σ ∥ ->
  ∥ CertifiedNeutralAppComparison Σ ∥.
Axiom assumed_guard : forall (Σ : global_env_ext) kind Γ ds,
  {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}.

Definition quoted_resources : elaboration_resources sprop_checker_flags :=
  {| res_inj := assumed_injectivity;
     res_norm := assumed_normalization;
     res_app := assumed_comparison;
     res_guard := assumed_guard;
     res_budget := 100;
     res_head := 10;
     res_fuel := 1000 |}.

(** A definition with no recursion in it, quoted with everything it depends
    on, and checked. *)
Definition identity_on_sorts := fun (A : Type) (x : A) => x.
MetaRocq Quote Recursively Definition quoted_identity := identity_on_sorts.

Definition checked_identity :=
  check_template_environment quoted_resources quoted_identity.1.

(** The answer is data: whether the walk accepted the environment. *)
Definition identity_accepted : bool :=
  match checked_identity with Some _ => true | None => false end.

(** What to try next, once the object files of the tree agree again:

      Example identity_accepted_computes : identity_accepted = true.
      Proof. vm_compute. reflexivity. Qed.

    Soundness is the separate theorem, and it is a proposition: nothing of it
    survives into the computation above. *)
Theorem checked_identity_is_well_formed result :
  checked_identity = Some result -> ∥ wf result.π1 ∥.
Proof. exact (check_template_environment_sound quoted_resources quoted_identity.1 result). Qed.
