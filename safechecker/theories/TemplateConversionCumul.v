(* Distributed under the terms of the MIT license. *)
(** * Comparing two types up to cumulativity (ruling 26, note 46 (2))

    A check of a term against an expected type compares the inferred type
    [B] with the expected type [A] at Cumul.  At Cumul only the heads of the
    two types differ from conversion: two sorts are compared by [leq_sort],
    two products by converting their domains and comparing their codomains
    at Cumul, and every other pair of heads is compared by the conversion of
    types already used by [infer_template_conversion_with].  So this layer
    runs over the Conv split requests of any backend: it heads both types
    with [request_whnf], and its only recursion is into codomains, as a
    partial fixpoint of its own.

    Besides the answer, an accepted comparison returns its plan: the domains
    crossed and whether the final sorts differ.  The plan is what the
    elaboration of the checked term follows (note 46 (1)). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionBackend PartialFixpoint PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Module T := Ast.
Module E := Ast.Env.

(** The shape of an accepted comparison.  [cumul_conv]: the two types are
    convertible.  [cumul_sort a b]: two sorts with [leq_sort a b] that are not
    equal, so the checked term needs a lift.  [cumul_prod na D plan]: two
    products with convertible domains (the expected one is [D]) whose
    codomains are related by [plan]. *)
Inductive template_cumul_plan :=
| cumul_conv
| cumul_sort (a b : sort)
| cumul_prod (na : aname) (D : T.term) (plan : template_cumul_plan).

(** Products whose codomains are convertible are convertible. *)
Definition cumul_prod_plan na D plan :=
  match plan with
  | cumul_conv => cumul_conv
  | _ => cumul_prod na D plan
  end.

Record template_cumul_request := cumul_types {
  cumul_left_context : E.context;
  cumul_right_context : E.context;
  cumul_left : T.term;
  cumul_right : T.term
}.

Definition template_cumul_response (_ : template_cumul_request) : Type :=
  option (option template_cumul_plan).

Section Cumul.
Context (universes : template_universe_comparison)
  (run : forall q, partial (template_split_response q)).

(** The conversion of two types, as in [infer_template_conversion_with]. *)
Definition template_cumul_conv Γ Δ B A : partial (option bool) :=
  run (split_compare Γ (T.tSort Sort.type0) (Sort.super Sort.type0)
    Δ (T.tSort Sort.type0) (Sort.super Sort.type0) B A).

Definition cumul_accept (answer : option bool) plan : option (option template_cumul_plan) :=
  match answer with
  | Some true => Some (Some plan)
  | Some false => Some None
  | None => None
  end.

(** [B] is the inferred type, in [Γ]; [A] is the expected type, in [Δ]. *)
Definition template_cumul_step (q : template_cumul_request) :
    orec template_cumul_request template_cumul_response (template_cumul_response q) :=
  let '(cumul_types Γ Δ B A) := q in
  orec_bind (o_lift (run (split_local (request_whnf Γ B)))) (fun hB =>
  match hB with
  | None => o_ret None
  | Some HB =>
  orec_bind (o_lift (run (split_local (request_whnf Δ A)))) (fun hA =>
  match hA with
  | None => o_ret None
  | Some HA =>
  match HB, HA with
  | T.tSort b, T.tSort a =>
      match universes.(template_sort_compare) b a with
      | Some true => o_ret (Some (Some cumul_conv))
      | Some false =>
          o_ret (match universes.(template_sort_leq) b a with
            | Some true => Some (Some (cumul_sort b a))
            | Some false => Some None
            | None => None
            end)
      | None => o_ret None
      end
  | T.tProd na D B', T.tProd na' D' A' =>
      if eqb na.(binder_relevance) na'.(binder_relevance) then
        orec_bind (o_lift (template_cumul_conv Γ Δ D D')) (fun domains =>
        match domains with
        | Some true =>
            o_rec (cumul_types (E.vass na D :: Γ) (E.vass na' D' :: Δ) B' A') (fun codomains =>
            o_ret (match codomains with
              | Some (Some plan) => Some (Some (cumul_prod_plan na' D' plan))
              | other => other
              end))
        | Some false => o_ret (Some None)
        | None => o_ret None
        end)
      else o_ret (Some None)
  | _, _ =>
      orec_bind (o_lift (template_cumul_conv Γ Δ B A)) (fun answer =>
      o_ret (cumul_accept answer cumul_conv))
  end
  end)
  end).

Definition template_cumul_with Γ B A : partial (option (option template_cumul_plan)) :=
  computational_pfix template_cumul_step (cumul_types Γ Γ B A).
End Cumul.

(** The comparison up to cumulativity over a split backend. *)
Definition template_backend_cumul declarations universes
    `{backend : template_split_backend declarations universes} Γ B A :=
  template_cumul_with universes (template_backend_run declarations universes) Γ B A.
