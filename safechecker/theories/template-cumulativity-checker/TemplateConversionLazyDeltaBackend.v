(* Distributed under the terms of the MIT license. *)
(** Positive constant-head congruence with a supplied reference comparator.
    The reference compares arguments in their common typing context. Its own
    inference retains the argument types and dependent substitutions. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Reflect.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionLazyDelta.
From Partial Require Import Util Partial.
Local Open Scope type_scope.
Module TemplateLazyDeltaBackend.
Module T := Ast.
Module E := Ast.Env.
Definition same_constant universes (f g : T.term) : bool :=
  match f, g with
  | T.tConst c u, T.tConst d v =>
    if eqb c d then
      match template_instance_compare universes u v with Some true => true | _ => false end
    else false
  | _, _ => false
  end.

(** Only constant metadata is consulted; their bodies remain untouched. *)
Definition head_relevance declarations (f : T.term) : option relevance :=
  match f with
  | T.tConst kn _ =>
    match template_lookup declarations kn with
    | Some (E.ConstantDecl cb) => Some cb.(E.cst_relevance)
    | _ => None
    end
  | _ => None
  end.
Definition head_state declarations (Γ : E.context) (f g : T.term) : partial (option E.context) :=
  match head_relevance declarations f with
  | Some Irrelevant => p_ret None
  | _ => p_ret (Some Γ)
  end.
Definition argument_state (Γ : E.context) (x y : T.term) : partial (option (E.context * E.context)) :=
  p_ret (Some (Γ, Γ)).
Definition compare (reference : E.context -> T.term -> T.term -> partial (option bool))
    declarations universes Γ t u : partial (option bool) :=
  if template_partial_shortcut t u then reference Γ t u
  else TemplateLazyDelta.compare reference (same_constant universes)
    (head_state declarations) argument_state t Γ u.
End TemplateLazyDeltaBackend.
