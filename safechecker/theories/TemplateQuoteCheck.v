(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
(** * Running the checker on a quoted Rocq term

    [check_template_environment] takes an [Ast.Env.global_env], which is what
    the quoting plugin of [template-rocq] returns, so the two fit together
    with nothing in between: quote a Rocq definition recursively, hand the
    environment to the checker, and reduce.

    What the checker still needs from outside is collected in
    [elaboration_resources].  After the squash sweep three of its four fields
    are PROPOSITIONS, so assuming them here costs no reduction: a proof of a
    proposition is never scrutinized by the computation.  The fourth, the
    guard decision, is data, and the guard is an axiom of this tree, so an
    input containing a fixpoint or a cofixpoint stops the evaluation at the
    point where the checker asks about it.  The inputs below have no
    recursion in them and run through.

    The other condition for reducing at all is that the decisions the checker
    makes be TRANSPARENT.  The four [For_all] decisions of
    [TemplateEnvUniverses] were closed with [Qed], and an opaque [sumbool]
    stops evaluation dead: [vm_compute] ground on for five minutes and four
    gigabytes around a stuck [match] before those were made [Defined]. *)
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
Axiom assumed_comparison_injectivity : forall Σ : global_env_ext, ∥ wf Σ ∥ ->
  ∥ DeclarativeComparisonInjectivity Σ ∥.
Axiom assumed_guard : forall (Σ : global_env_ext) kind Γ ds,
  {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}.

Definition quoted_resources : elaboration_resources sprop_checker_flags :=
  {| res_inj := assumed_injectivity;
     res_norm := assumed_normalization;
     res_comparison_injectivity := assumed_comparison_injectivity;
     res_guard := assumed_guard;
     res_budget := 100;
     res_head := 10;
     res_fuel := 1000 |}.

Definition accepted {A} (answer : option A) : bool :=
  match answer with Some _ => true | None => false end.

(** ** A definition with binders and a sort *)

Definition identity_on_sorts := fun (A : Type) (x : A) => x.
MetaRocq Quote Recursively Definition quoted_identity := identity_on_sorts.

Definition checked_identity :=
  check_template_environment quoted_resources quoted_identity.1.

Example identity_is_accepted : accepted checked_identity = true.
Proof. vm_compute. reflexivity. Qed.

(** ** An inductive, with its arity, constructors and eliminations *)

MetaRocq Quote Recursively Definition quoted_nat := nat.

Definition checked_nat := check_template_environment quoted_resources quoted_nat.1.

Example nat_is_accepted : accepted checked_nat = true.
Proof. vm_compute. reflexivity. Qed.

(** ** A definition that uses the inductive: a constant, a constructor and an
       application, checked in the environment the declarations before it
       built *)

Definition two : nat := S (S O).
MetaRocq Quote Recursively Definition quoted_two := two.

Definition checked_two := check_template_environment quoted_resources quoted_two.1.

Example two_is_accepted : accepted checked_two = true.
Proof. vm_compute. reflexivity. Qed.

(** Soundness is the separate theorem, and it is a proposition: nothing of it
    survives into the computations above.  That is what the squash sweep
    bought, and it is why they reduce. *)
Theorem checked_two_is_well_formed result :
  checked_two = Some result -> ∥ wf result.π1 ∥.
Proof. exact (check_template_environment_sound quoted_resources quoted_two.1 result). Qed.
