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

Definition opaque_frontend_probe declarations universes
    `{backend : template_split_driver declarations universes} :=
  TemplateStructuralArguments.run declarations universes
    (opaque_reference_probe declarations universes).

Definition opaque_base_probe declarations universes
    `{backend : template_split_driver declarations universes} :=
  opaque_positive_probe declarations
    (UntypedRecursivePolicy.step_with declarations universes
      (opaque_frontend_probe declarations universes)).

Definition opaque_structural_probe declarations universes
    `{backend : template_split_driver declarations universes} :=
  TemplateStructuralArguments.run declarations universes
    (opaque_base_probe declarations universes).

(** Keep a recursive comparison available inside argument probes as well.
    Each oracle uses only the preceding independent oracle: this is a finite
    composition, not a recursive call back to the public comparator. Without
    this layer, nested polynomial/dictionary arguments can enter the eager
    reference reducer even when the outer comparison can handle them lazily. *)
Definition opaque_nested_probe declarations universes
    `{backend : template_split_driver declarations universes} :=
  opaque_positive_probe declarations
    (UntypedRecursivePolicy.step_with declarations universes
      (opaque_structural_probe declarations universes)).

Definition opaque_argument_probe declarations universes
    `{backend : template_split_driver declarations universes} :=
  TemplateStructuralArguments.run declarations universes
    (opaque_nested_probe declarations universes).

Definition opaque_conversion declarations universes
    `{backend : template_split_driver declarations universes} :=
  untyped_recursive_conversion_with declarations universes
    (opaque_argument_probe declarations universes).
