(* Distributed under the terms of the MIT license. *)
(** Opaque speculative arguments, followed by unrestricted ordinary comparison.
    The guard aborts a whole probe before a marked constant's WHNF request.
    False is a declined positive proposal here: only true may authorize the
    production machine to accept, and the retained comparison decides all
    unsuccessful probes. No actual declaration body is removed. *)
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion.
From MetaRocq.SafeChecker Require Import TemplateConversionRequestGuard
  TemplateConversionStructuralArguments TemplateConversion
  TemplateConversionPartial TemplateConversionTwoContexts.
From MetaRocq.Utils Require Import PartialFixpoint.
From Partial Require Import Util Partial PFix.

Definition opaque_local_allowed declarations (q : template_request) : bool :=
  match q with
  | request_whnf _ (Ast.tConst kn _) =>
      match template_lookup declarations kn with
      | Some (Ast.Env.ConstantDecl cb) =>
          match cb.(Ast.Env.cst_body) with
          | Some _ => negb (Nat.eqb cb.(Ast.Env.cst_height) 0)
          | None => true
          end
      | _ => true
      end
  | _ => true
  end.
Definition opaque_request_allowed declarations (q : untyped_request) : bool :=
  match q with
  | untyped_local request => opaque_local_allowed declarations request
  | untyped_split (split_local request) => opaque_local_allowed declarations request
  | _ => true
  end.

Definition opaque_positive_probe declarations
    (body : forall q, orec untyped_request untyped_response (untyped_response q))
    Γ t u : partial (option bool) :=
  p_bind (RequestGuard.run body (opaque_request_allowed declarations) (untyped_conv Γ t u))
    (fun result => p_ret
      (match result with Some (Some true) => Some true | _ => Some false end)).

Definition opaque_reference_probe declarations universes
    `{backend : template_split_driver declarations universes} :=
  opaque_positive_probe declarations (Untyped.step declarations universes).

(** Extraction point for the sharing of positive argument comparisons. In
    Rocq it runs the reference comparison. The extracted checker may return
    [Some true] when an earlier completed run of the same comparer (same
    level) returned [Some true] for the same declarations, universe
    comparison, backend, context and two terms; it never replays another
    answer. The level is not an input of the reference: it names the
    comparer that calls the hook, so that the three comparers never read
    each other's answers. What this relies on is the soundness of a
    [Some true] whenever a run returns it (UntypedOpaqueCorrectness.v); see
    pipeline/argument_memo.ml. *)
Inductive argument_level := frontend_level | structural_level | nested_level.
Definition argument_share (level : argument_level) declarations universes
    `{backend : template_split_driver declarations universes}
    (Γ : Ast.Env.context) (t u : Ast.term)
    (reference : unit -> partial (option bool)) : partial (option bool) :=
  reference tt.

Definition opaque_frontend_probe declarations universes
    `{backend : template_split_driver declarations universes} Γ t u :=
  argument_share frontend_level declarations universes Γ t u (fun _ =>
    TemplateStructuralArguments.run declarations universes
      (opaque_reference_probe declarations universes) Γ t u).

Definition opaque_base_probe declarations universes
    `{backend : template_split_driver declarations universes} :=
  opaque_positive_probe declarations
    (UntypedRecursivePolicy.step_with declarations universes
      (opaque_frontend_probe declarations universes)).

Definition opaque_structural_probe declarations universes
    `{backend : template_split_driver declarations universes} Γ t u :=
  argument_share structural_level declarations universes Γ t u (fun _ =>
    TemplateStructuralArguments.run declarations universes
      (opaque_base_probe declarations universes) Γ t u).

(** Keep a recursive comparison available inside argument probes as well.
    Each oracle uses only the preceding independent oracle: this is a finite
    composition, not a recursive call back to the public comparator. Without
    this layer, nested polynomial/dictionary arguments can enter the eager
    reference reducer even when the outer comparison can handle them lazily. *)
Definition opaque_initial_probe declarations universes
    `{backend : template_split_driver declarations universes} :=
  opaque_positive_probe declarations
    (UntypedRecursivePolicy.step_with declarations universes
      (opaque_structural_probe declarations universes)).

(** A nested call can compare a loop result against a local definition
    which itself refers to earlier loop results. Each additional level
    exposes another pair of heads before the unrestricted comparator.
    Only the outer level uses the nested argument cache. *)
Fixpoint opaque_nested_at (depth : nat) declarations universes
    `{backend : template_split_driver declarations universes} :=
  match depth with
  | O => opaque_initial_probe declarations universes
  | S n =>
    opaque_positive_probe declarations
      (UntypedRecursivePolicy.step_with declarations universes
        (TemplateStructuralArguments.run declarations universes
          (opaque_nested_at n declarations universes)))
  end.

Definition opaque_nested_probe declarations universes
    `{backend : template_split_driver declarations universes} :=
  opaque_nested_at 6 declarations universes.

Definition opaque_argument_probe declarations universes
    `{backend : template_split_driver declarations universes} Γ t u :=
  argument_share nested_level declarations universes Γ t u (fun _ =>
    TemplateStructuralArguments.run declarations universes
      (opaque_nested_probe declarations universes) Γ t u).

Definition opaque_conversion declarations universes
    `{backend : template_split_driver declarations universes} :=
  untyped_recursive_conversion_with declarations universes
    (opaque_argument_probe declarations universes).
