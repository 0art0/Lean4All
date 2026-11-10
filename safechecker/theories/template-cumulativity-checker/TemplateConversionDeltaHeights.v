(* Distributed under the terms of the MIT license. *)
(** Height-guided delta prefixes. The supplied heights affect scheduling only.
    A nondecreasing hint ends the speculative prefix, leaving ordinary
    comparison responsible for the remaining reductions. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import BasicAst Kernames Universes Reflect.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionLazyDelta.
From Partial Require Import Partial.
From Stdlib Require Import Wf_nat.
Import ListNotations.
Module TemplateDeltaHeights.
Module T := Ast.
Module E := Ast.Env.

Fixpoint unfold_head declarations (t : T.term) : option T.term :=
  match t with
  | T.tConst kn inst =>
      match template_lookup declarations kn with
      | Some (E.ConstantDecl cb) => option_map (subst_instance inst) cb.(E.cst_body)
      | _ => None
      end
  | T.tApp f args => option_map (fun f' => T.mkApps f' args) (unfold_head declarations f)
  | _ => None
  end.

(** Contract only the leading lambdas supplied with these original arguments.
    Newly exposed inner redexes are left to the reference evaluator. *)
Fixpoint beta_apply (f : T.term) (args : list T.term) : T.term :=
  match args with
  | [] => f
  | a :: args => match f with
    | T.tLambda _ _ body => beta_apply (Ast.subst [a] 0 body) args
    | _ => T.mkApps f (a :: args)
    end
  end.
Definition expose_beta (t : T.term) : T.term :=
  match t with T.tApp f args => beta_apply f args | _ => t end.
Definition head_constant (t : T.term) : option kername :=
  match (AstUtils.decompose_app t).1 with T.tConst kn _ => Some kn | _ => None end.
Definition height declarations t : nat :=
  match head_constant t with
  | Some kn => match template_lookup declarations kn with
    | Some (E.ConstantDecl cb) => cb.(E.cst_height)
    | _ => 0 end
  | None => 0 end.
Definition rank declarations (p : T.term * T.term) := height declarations p.1 + height declarations p.2.

Definition next declarations (p : T.term * T.term) : option (T.term * T.term) :=
  let '(t,u) := p in
  match head_constant t, head_constant u with
  | Some f, Some g =>
    if eqb f g then None else
    match Nat.compare (height declarations t) (height declarations u) with
    | Gt => match unfold_head declarations t with
      | Some t' => Some (expose_beta t',u)
      | None => option_map (fun u' => (t,expose_beta u')) (unfold_head declarations u)
      end
    | Lt => match unfold_head declarations u with
      | Some u' => Some (t,expose_beta u')
      | None => option_map (fun t' => (expose_beta t',u)) (unfold_head declarations t)
      end
    | Eq => match unfold_head declarations t, unfold_head declarations u with
      | Some t', Some u' => Some (expose_beta t',expose_beta u')
      | Some t', None => Some (expose_beta t',u)
      | None, Some u' => Some (t,expose_beta u')
      | None, None => None
      end
    end
  | _, _ => None
  end.

Definition order declarations (x y : T.term * T.term) := rank declarations x < rank declarations y.
Definition order_wf declarations : well_founded (order declarations) :=
  well_founded_ltof _ (rank declarations).
Definition schedule_body declarations (p : T.term * T.term)
    (rec : forall q, order declarations q p -> option (T.term * T.term)) : option (T.term * T.term) :=
  match next declarations p with
  | None => None
  | Some q =>
    match lt_dec (rank declarations q) (rank declarations p) with
    | left decrease => match rec q decrease with None => Some q | Some last => Some last end
    | right _ => Some q
    end
  end.
Definition schedule declarations :=
  Fix (Acc_intro_generator 1000 (order_wf declarations)) (fun _ => option (T.term * T.term))
      (schedule_body declarations).
Lemma schedule_body_ext declarations p f g :
  (forall q h, f q h = g q h) -> schedule_body declarations p f = schedule_body declarations p g.
Proof.
  intro same. unfold schedule_body. destruct (next declarations p) as [q|]; [|reflexivity].
  destruct (lt_dec _ _) as [decrease|]; [now rewrite (same q decrease)|reflexivity].
Qed.
Lemma schedule_eq declarations p :
  schedule declarations p = schedule_body declarations p (fun q _ => schedule declarations q).
Proof.
  exact (@Init.Wf.Fix_eq (T.term * T.term) (order declarations)
    (Acc_intro_generator 1000 (order_wf declarations))
    (fun _ => option (T.term * T.term)) (schedule_body declarations)
    (schedule_body_ext declarations) p).
Qed.
Lemma next_preserves {P Q : T.term -> Type} declarations t u :
  P t -> Q u ->
  (forall body, unfold_head declarations t = Some body -> P (expose_beta body)) ->
  (forall body, unfold_head declarations u = Some body -> Q (expose_beta body)) ->
  forall q, next declarations (t,u) = Some q -> P q.1 × Q q.2.
Proof.
  intros originalL originalR stepL stepR q computed. unfold next in computed.
  destruct (head_constant t) as [f|]; [|discriminate].
  destruct (head_constant u) as [g|]; [|discriminate].
  destruct (eqb f g); [discriminate|].
  destruct (Nat.compare (height declarations t) (height declarations u));
    destruct (unfold_head declarations t) as [t'|] eqn:left_step;
    destruct (unfold_head declarations u) as [u'|] eqn:right_step; cbn in computed;
    try discriminate; injection computed as <-; split; eauto.
Qed.
Inductive steps declarations : T.term * T.term -> T.term * T.term -> Type :=
| steps_one p q : next declarations p = Some q -> steps declarations p q
| steps_cons p r q : next declarations p = Some r -> steps declarations r q -> steps declarations p q.
Lemma schedule_steps declarations p q : schedule declarations p = Some q -> steps declarations p q.
Proof.
  revert q. induction p as [p IH] using (well_founded_induction_type (order_wf declarations)).
  intros q computed. rewrite schedule_eq in computed. unfold schedule_body in computed.
  destruct (next declarations p) as [r|] eqn:step; [|discriminate].
  destruct (lt_dec _ _) as [decrease|].
  - destruct (schedule declarations r) as [last|] eqn:rest.
    + injection computed as <-. eapply steps_cons; [exact step|now apply (IH r decrease)].
    + injection computed as <-. now apply steps_one.
  - injection computed as <-. now apply steps_one.
Qed.
(** Successful probes avoid unfolding the other side; failed/unknown probes
    resume the original comparator on the original operands. *)
Definition compare (reference : E.context -> T.term -> T.term -> partial (option bool))
    declarations Γ t u : partial (option bool) :=
  match schedule declarations (t,u) with
  | None => reference Γ t u
  | Some q => TemplateLazyDelta.positive_or_else (reference Γ q.1 q.2) (fun _ => reference Γ t u)
  end.
End TemplateDeltaHeights.
