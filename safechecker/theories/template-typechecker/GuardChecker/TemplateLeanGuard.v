(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List Bool.
From MetaRocq.Template Require Import Ast TemplateSyntaxSharing.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateConversionDeltaHeights
  TemplateRecursiveWellformed.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateDirectListGuard.
Import ListNotations.

(** The ordinary Lean importer retains each recursor rule as an application
    for read-back. In particular, [Acc.rec] passes its recursive constructor
    field to the rule as a variable. Inspect the same branch after instantiating
    its rule binders. Never discard an argument or binder type that could
    itself refer to the recursive block. *)
Module LeanGuard.
Fixpoint instantiate k (f : term) (args : list term) : option term :=
  match args, f with
  | [], _ => Some f
  | (tRel n as a) :: rest, tLambda _ ty body =>
      if Nat.ltb n k && closedn k ty then
        instantiate k (shared_subst [a] 0 body) rest
      else None
  | _, _ => None
  end.

Lemma instantiate_beta k f args body :
  instantiate k f args = Some body ->
  TemplateDeltaHeights.beta_apply f args = body.
Proof.
  induction args as [|a args IH] in f |- *.
  - cbn. now intros [= ->].
  - destruct a, f; cbn [instantiate TemplateDeltaHeights.beta_apply]; try discriminate.
    destruct (_ && _); [apply IH|discriminate].
Qed.

Definition rule k (t : term) :=
  match t with
  | tApp (tLambda _ _ _ as f) args =>
      match instantiate k f args with Some b => b | None => t end
  | _ => t
  end.

Fixpoint view k (t : term) : term :=
  match t with
  | tLambda na ty body => tLambda na ty (view (S k) body)
  | tCase ci p scrut branches =>
      tCase ci p scrut (map_branches_k rule k branches)
  | _ => t
  end.

Definition block := map (TemplateBasicAst.map_def (@id term) (view 0)).
End LeanGuard.

Definition lean_template_guard : TemplateGuardChecker :=
  {| template_guard := fun u decl retro ds co gamma defs =>
       @template_guard list_template_guard u decl retro ds co gamma (LeanGuard.block defs) |}.

(** The guard observes the rule view. The independent fixpoint shape check
    on the original declaration has the same result on this view. *)
Lemma lean_view_fixpoint ds defs :
  direct_wf_fixpoint ds (LeanGuard.block defs) = direct_wf_fixpoint ds defs.
Proof.
  unfold direct_wf_fixpoint, LeanGuard.block. rewrite map_map.
  assert (same : forall t, isLambda (LeanGuard.view 0 t) = isLambda t).
  { destruct t; reflexivity. }
  f_equal.
  induction defs as [|d defs IH]; [reflexivity|].
  cbn [map forallb TemplateBasicAst.map_def TemplateBasicAst.dbody].
  now rewrite same, IH.
Qed.

Lemma lean_recursive_guard_view u decl retro ds co gamma defs :
  @template_recursive_guard lean_template_guard u decl retro ds co gamma defs =
  @template_recursive_guard list_template_guard u decl retro ds co gamma (LeanGuard.block defs).
Proof.
  destruct co; unfold template_recursive_guard; [reflexivity|].
  now rewrite lean_view_fixpoint.
Qed.
