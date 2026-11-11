(* Distributed under the terms of the MIT license. *)
(** * Comparing two types up to cumulativity

    The reference worker checks an inferred type [B] against an expected
    type [A] by exposing both heads. Sorts use [leq_sort]; products use conversion for their
    domains and recurse on their codomains. Other heads use the type
    conversion provided by [infer_template_conversion_with].

    The production policy first probes conversion at every recursive request;
    a negative or unknown probe resumes the reference head analysis.

    This is a separate layer over a split conversion backend. It obtains
    heads with [request_whnf] and uses its own partial fixpoint to recurse
    into codomains. An accepted comparison returns a plan recording the
    crossed domains and any final sort raising; the checker uses that plan
    to elaborate the term. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils TemplateBasicAst.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionBackend.
From MetaRocq.Utils Require Import PartialFixpoint.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Module T := Ast.
Module E := Ast.Env.
Module TB := TemplateBasicAst.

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

(** Both types live in one context.  Under products the codomains are
    compared under the expected binder: the inferred codomain is well typed
    there too, since the domains are related by a chain. *)
Record template_cumul_request := cumul_types {
  cumul_context : E.context;
  cumul_left : T.term;
  cumul_right : T.term
}.

Definition template_cumul_response (_ : template_cumul_request) : Type :=
  option (option template_cumul_plan).

Section Cumul.
Context (universes : template_universe_comparison)
  (run : forall q, partial (template_split_response q)).

(** The conversion of two types, as in [infer_template_conversion_with]. *)
Definition template_cumul_conv Γ B A : partial (option bool) :=
  run (split_compare Γ (T.tSort Sort.type0) (Sort.super Sort.type0)
    Γ (T.tSort Sort.type0) (Sort.super Sort.type0) B A).

(** The heads of the two types as the comparison distinguishes them. *)
Variant template_cumul_heads_view :=
| cumul_heads_sorts (b a : sort)
| cumul_heads_prods (na : aname) (D B' : T.term) (na' : aname) (D' A' : T.term)
| cumul_heads_other.

Definition template_cumul_heads HB HA :=
  match HB, HA with
  | T.tSort b, T.tSort a => cumul_heads_sorts b a
  | T.tProd na D B', T.tProd na' D' A' => cumul_heads_prods na D B' na' D' A'
  | _, _ => cumul_heads_other
  end.

Definition cumul_accept (answer : option bool) plan : option (option template_cumul_plan) :=
  match answer with
  | Some true => Some (Some plan)
  | Some false => Some None
  | None => None
  end.

(** [B] is the inferred type and [A] the expected type. *)
Definition template_cumul_step (q : template_cumul_request) :
    orec template_cumul_request template_cumul_response (template_cumul_response q) :=
  let '(cumul_types Γ B A) := q in
  orec_bind (o_lift (run (split_local (request_whnf Γ B)))) (fun hB =>
  match hB with
  | None => o_ret None
  | Some HB =>
  orec_bind (o_lift (run (split_local (request_whnf Γ A)))) (fun hA =>
  match hA with
  | None => o_ret None
  | Some HA =>
  match template_cumul_heads HB HA with
  | cumul_heads_sorts b a =>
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
  | cumul_heads_prods na D B' na' D' A' =>
      if eqb na.(binder_relevance) na'.(binder_relevance) then
        orec_bind (o_lift (template_cumul_conv Γ D D')) (fun domains =>
        match domains with
        | Some true =>
            o_rec (cumul_types (E.vass na' D' :: Γ) B' A') (fun codomains =>
            o_ret (match codomains with
              | Some (Some plan) => Some (Some (cumul_prod_plan na' D' plan))
              | other => other
              end))
        | Some false => o_ret (Some None)
        | None => o_ret None
        end)
      else o_ret (Some None)
  | cumul_heads_other =>
      orec_bind (o_lift (template_cumul_conv Γ B A)) (fun answer =>
      o_ret (cumul_accept answer cumul_conv))
  end
  end)
  end).

(** Every recursive cumulative call first tries conversion when probing is
    enabled. A rejected conversion resumes the cumulative head analysis. *)
Definition template_cumul_policy_step (probe : bool) (q : template_cumul_request) :
    orec template_cumul_request template_cumul_response (template_cumul_response q) :=
  if probe then
    let '(cumul_types Γ B A) := q in
    orec_bind (o_lift (template_cumul_conv Γ B A)) (fun same =>
      match same with
      | Some true => o_ret (Some (Some cumul_conv))
      | Some false => template_cumul_step q
      | None => template_cumul_step q
      end)
  else template_cumul_step q.

Local Lemma cumul_lift_returns {A' : Type} {B' : A' -> Type} {X'}
 (f : forall a, orec A' B' (B' a)) (u : partial X') x :
 u ↦ x -> orec_returns f (o_lift u) x.
Proof.
 intros computed. pose proof computed as [d e]. unfold o_lift.
 apply returns_guard with (h := d). replace (value u d) with x; [constructor|].
 symmetry. apply e.
Qed.

Lemma template_cumul_policy_fallback f probe Γ B A answer result :
  template_cumul_conv Γ B A ↦ Some answer ->
  probe && answer = false ->
  orec_returns f (template_cumul_step (cumul_types Γ B A)) result ->
  orec_returns f (template_cumul_policy_step probe (cumul_types Γ B A)) result.
Proof.
 intros computed rejected rest. destruct probe; [|exact rest].
 destruct answer; [discriminate|]. cbn [template_cumul_policy_step].
 eapply orec_returns_bind; [exact (cumul_lift_returns _ _ _ computed)|exact rest].
Qed.

Lemma template_cumul_policy_unknown f probe Γ B A result :
  template_cumul_conv Γ B A ↦ None ->
  orec_returns f (template_cumul_step (cumul_types Γ B A)) result ->
  orec_returns f (template_cumul_policy_step probe (cumul_types Γ B A)) result.
Proof.
 intros computed rest. destruct probe; [|exact rest].
 cbn [template_cumul_policy_step].
 eapply orec_returns_bind; [exact (cumul_lift_returns _ _ _ computed)|exact rest].
Qed.

Lemma template_cumul_policy_accept f probe Γ B A answer :
  template_cumul_conv Γ B A ↦ Some answer -> probe && answer = true ->
  orec_returns f (template_cumul_policy_step probe (cumul_types Γ B A))
    (Some (Some cumul_conv)).
Proof.
 intros computed accepted. destruct probe; [|discriminate].
 destruct answer; [|discriminate]. cbn [template_cumul_policy_step].
 eapply orec_returns_bind; [exact (cumul_lift_returns _ _ _ computed)|constructor].
Qed.

Definition template_cumul_policy_with probe Γ B A : partial (option (option template_cumul_plan)) :=
  computational_pfix (template_cumul_policy_step probe) (cumul_types Γ B A).

Definition template_cumul_with Γ B A : partial (option (option template_cumul_plan)) :=
  computational_pfix template_cumul_step (cumul_types Γ B A).
End Cumul.

(** The comparison up to cumulativity over a split backend. *)
Definition template_backend_cumul declarations universes
    `{backend : template_split_backend declarations universes} Γ B A :=
  template_cumul_with universes (template_backend_run declarations universes) Γ B A.

(** * Elaborations and their readback (note 46 (1))

    A term checked against a type above its inferred type is elaborated by
    the plan of the comparison: a lift at a final sort, which Template does
    not show, and an eta expansion at each product crossed.  The checker
    continues with the elaborations, so a checked environment is read back
    up to [template_eta_expansion]: the congruence closure of these eta
    expansions.  This is the one relation by which the soundness root reads
    the checked environment back. *)
Fixpoint template_cumul_elaborate (plan : template_cumul_plan) (t : T.term) : T.term :=
  match plan with
  | cumul_conv | cumul_sort _ _ => t
  | cumul_prod na D plan' =>
      T.tLambda na D (template_cumul_elaborate plan' (T.mkApps (T.lift0 1 t) [T.tRel 0]))
  end.

Inductive template_eta_expansion : T.term -> T.term -> Type :=
| eta_refl t : template_eta_expansion t t
| eta_expand t na D b :
    template_eta_expansion (T.mkApps (T.lift0 1 t) [T.tRel 0]) b ->
    template_eta_expansion t (T.tLambda na D b)
| eta_evar n args args' :
    All2 template_eta_expansion args args' ->
    template_eta_expansion (T.tEvar n args) (T.tEvar n args')
| eta_cast t t' k A A' :
    template_eta_expansion t t' -> template_eta_expansion A A' ->
    template_eta_expansion (T.tCast t k A) (T.tCast t' k A')
| eta_prod na A A' B B' :
    template_eta_expansion A A' -> template_eta_expansion B B' ->
    template_eta_expansion (T.tProd na A B) (T.tProd na A' B')
| eta_lambda na A A' b b' :
    template_eta_expansion A A' -> template_eta_expansion b b' ->
    template_eta_expansion (T.tLambda na A b) (T.tLambda na A' b')
| eta_letin na b b' A A' t t' :
    template_eta_expansion b b' -> template_eta_expansion A A' ->
    template_eta_expansion t t' ->
    template_eta_expansion (T.tLetIn na b A t) (T.tLetIn na b' A' t')
| eta_app f f' args args' :
    template_eta_expansion f f' -> All2 template_eta_expansion args args' ->
    template_eta_expansion (T.tApp f args) (T.tApp f' args')
| eta_case ci p params' ret' c c' brs bodies' :
    All2 template_eta_expansion p.(T.pparams) params' ->
    template_eta_expansion p.(T.preturn) ret' ->
    template_eta_expansion c c' ->
    All2 template_eta_expansion (map T.bbody brs) bodies' ->
    template_eta_expansion (T.tCase ci p c brs)
      (T.tCase ci {| T.puinst := p.(T.puinst); T.pparams := params';
                     T.pcontext := p.(T.pcontext); T.preturn := ret';
                     T.pinvert := p.(T.pinvert) |} c'
         (map2 (fun br body => {| T.bcontext := br.(T.bcontext); T.bbody := body |})
            brs bodies'))
| eta_proj p c c' :
    template_eta_expansion c c' -> template_eta_expansion (T.tProj p c) (T.tProj p c')
| eta_fix mfix mfix' idx :
    All2 (fun d d' => template_eta_expansion d.(TB.dtype) d'.(TB.dtype) *
      template_eta_expansion d.(TB.dbody) d'.(TB.dbody) *
      (d.(TB.dname) = d'.(TB.dname)) * (d.(TB.rarg) = d'.(TB.rarg))) mfix mfix' ->
    template_eta_expansion (T.tFix mfix idx) (T.tFix mfix' idx)
| eta_cofix mfix mfix' idx :
    All2 (fun d d' => template_eta_expansion d.(TB.dtype) d'.(TB.dtype) *
      template_eta_expansion d.(TB.dbody) d'.(TB.dbody) *
      (d.(TB.dname) = d'.(TB.dname)) * (d.(TB.rarg) = d'.(TB.rarg))) mfix mfix' ->
    template_eta_expansion (T.tCoFix mfix idx) (T.tCoFix mfix' idx)
| eta_array u arr arr' def def' ty ty' :
    All2 template_eta_expansion arr arr' -> template_eta_expansion def def' ->
    template_eta_expansion ty ty' ->
    template_eta_expansion (T.tArray u arr def ty) (T.tArray u arr' def' ty').

(** An elaboration is an eta expansion of the checked term. *)
Lemma template_cumul_elaborate_expansion plan t :
  template_eta_expansion t (template_cumul_elaborate plan t).
Proof.
  revert t; induction plan as [|a b|na D plan IH]; intro t; cbn.
  1,2: apply eta_refl.
  apply eta_expand, IH.
Qed.
