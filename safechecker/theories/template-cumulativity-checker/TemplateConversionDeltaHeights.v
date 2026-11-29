From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)
(** Height-guided delta prefixes. The supplied heights affect scheduling only.
    A nondecreasing hint ends the speculative prefix, leaving ordinary
    comparison responsible for the remaining reductions. Height zero also
    defers speculative unfolding, including Lean irreducible definitions;
    their bodies remain available to the reference comparator. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import BasicAst Kernames Universes Reflect.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionLazyDelta.
From Partial Require Import Partial.
From Stdlib Require Import Wf_nat.
Import ListNotations.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Module TemplateDeltaHeights.
Module T := Ast.
Module E := Ast.Env.

#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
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
    | T.tLambda _ _ body => beta_apply (TemplateSyntaxSharing.shared_subst [a] 0 body) args
    | _ => T.mkApps f (a :: args)
    end
  end.
Definition expose_beta (t : T.term) : T.term :=
  match t with T.tApp f args => beta_apply f args | _ => t end.
(** Select a field only when the scrutinee is already a constructor.
    No constant body is exposed while inspecting the scrutinee. *)
Definition projection_field p c : option T.term :=
 let '(head,args) := AstUtils.decompose_app c in
 match head with
 | T.tConstruct ind 0 _ =>
   if eqb ind p.(proj_ind) then nth_error args (p.(proj_npars) + p.(proj_arg)) else None
 | _ => None
 end.
Definition prepare_zeta (t : T.term) : T.term :=
 match t with
 | T.tLetIn _ value _ body => TemplateSyntaxSharing.shared_subst0 [value] body
 | T.tCast body _ _ => body
 | T.tProj p c => match projection_field p c with Some field => field | None => t end
 | _ => t
 end.
Lemma prepare_zeta_mkApps f a args :
 prepare_zeta (Ast.mkApps f (a :: args)) = Ast.mkApps f (a :: args).
Proof. destruct f; reflexivity. Qed.
Definition head_needs_preparation (t : T.term) : bool :=
 match t with
 | T.tApp (T.tLambda _ _ _) (_ :: _) | T.tLetIn _ _ _ _ | T.tCast _ _ _ => true
 | T.tProj p c => match projection_field p c with Some _ => true | None => false end
 | _ => false end.
Definition prepare_head t :=
 if head_needs_preparation t then expose_beta (prepare_zeta t) else t.
Definition head_constant (t : T.term) : option kername :=
  match (AstUtils.decompose_app t).1 with T.tConst kn _ => Some kn | _ => None end.
Definition height declarations t : nat :=
  match head_constant t with
  | Some kn => match template_lookup declarations kn with
    | Some (E.ConstantDecl cb) => cb.(E.cst_height)
    | _ => 0 end
  | None => 0 end.
Definition rank declarations (p : T.term * T.term) := height declarations p.1 + height declarations p.2.

Definition next_with
    (constant : T.term -> option kername)
    (height : T.term -> nat) (unfold : T.term -> option T.term)
    (p : T.term * T.term) : option (T.term * T.term) :=
  let unfold := fun t => if Nat.eqb (height t) 0 then None else unfold t in
  let '(t,u) := p in
  match constant t, constant u with
  | Some f, Some g =>
    if eqb f g then None else
    match Nat.compare (height t) (height u) with
    | Gt => match unfold t with
      | Some t' => Some (prepare_head t',u)
      | None => option_map (fun u' => (t,prepare_head u')) (unfold u)
      end
    | Lt => match unfold u with
      | Some u' => Some (t,prepare_head u')
      | None => option_map (fun t' => (prepare_head t',u)) (unfold t)
      end
    | Eq => match unfold t, unfold u with
      | Some t', Some u' => Some (prepare_head t',prepare_head u')
      | Some t', None => Some (prepare_head t',u)
      | None, Some u' => Some (t,prepare_head u')
      | None, None => None
      end
    end
  | _, _ => None
  end.

Definition next declarations :=
  next_with head_constant (height declarations) (unfold_head declarations).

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
Definition schedule_delta declarations :=
  Fix (Acc_intro_generator 1000 (order_wf declarations)) (fun _ => option (T.term * T.term))
      (schedule_body declarations).
Lemma schedule_body_ext declarations p f g :
  (forall q h, f q h = g q h) -> schedule_body declarations p f = schedule_body declarations p g.
Proof.
  intro same. unfold schedule_body. destruct (next declarations p) as [q|]; [|reflexivity].
  destruct (lt_dec _ _) as [decrease|]; [now rewrite (same q decrease)|reflexivity].
Qed.
Lemma schedule_eq declarations p :
  schedule_delta declarations p = schedule_body declarations p (fun q _ => schedule_delta declarations q).
Proof.
  exact (@Init.Wf.Fix_eq (T.term * T.term) (order declarations)
    (Acc_intro_generator 1000 (order_wf declarations))
    (fun _ => option (T.term * T.term)) (schedule_body declarations)
    (schedule_body_ext declarations) p).
Qed.
Definition schedule declarations (p : T.term * T.term) : option (T.term * T.term) :=
 let prepared := (prepare_head p.1, prepare_head p.2) in
 match schedule_delta declarations prepared with
 | Some q => Some q
 | None => if head_needs_preparation p.1 || head_needs_preparation p.2 then Some prepared else None
 end.
Lemma next_with_preserves {P Q : T.term -> Type}
  constant height unfold t u :
  P t -> Q u ->
  (forall body, unfold t = Some body -> P (prepare_head body)) ->
  (forall body, unfold u = Some body -> Q (prepare_head body)) ->
  forall q, next_with constant height unfold (t,u) = Some q -> P q.1 × Q q.2.
Proof.
  intros originalL originalR stepL stepR q computed. unfold next_with in computed.
  destruct (constant t) as [f|]; [|discriminate].
  destruct (constant u) as [g|]; [|discriminate].
  destruct (eqb f g); [discriminate|].
  destruct (Nat.eqb (height t) 0), (Nat.eqb (height u) 0);
    destruct (Nat.compare (height t) (height u));
    destruct (unfold t) as [t'|] eqn:left_step;
    destruct (unfold u) as [u'|] eqn:right_step; cbn in computed;
    try discriminate; injection computed as <-; split; eauto.
Qed.
Lemma next_preserves {P Q : T.term -> Type} declarations t u :
  P t -> Q u ->
  (forall body, unfold_head declarations t = Some body -> P (prepare_head body)) ->
  (forall body, unfold_head declarations u = Some body -> Q (prepare_head body)) ->
  forall q, next declarations (t,u) = Some q -> P q.1 × Q q.2.
Proof. apply next_with_preserves. Qed.

Inductive steps declarations : T.term * T.term -> T.term * T.term -> Type :=
| steps_refl p : steps declarations p p
| steps_one p q : next declarations p = Some q -> steps declarations p q
| steps_cons p r q : next declarations p = Some r -> steps declarations r q -> steps declarations p q.
Lemma schedule_delta_steps declarations p q : schedule_delta declarations p = Some q -> steps declarations p q.
Proof.
  revert q. induction p as [p IH] using (well_founded_induction_type (order_wf declarations)).
  intros q computed. rewrite schedule_eq in computed. unfold schedule_body in computed.
  destruct (next declarations p) as [r|] eqn:step; [|discriminate].
  destruct (lt_dec _ _) as [decrease|].
  - destruct (schedule_delta declarations r) as [last|] eqn:rest.
    + injection computed as <-. eapply steps_cons; [exact step|now apply (IH r decrease)].
    + injection computed as <-. now apply steps_one.
  - injection computed as <-. now apply steps_one.
Qed.
Lemma schedule_steps declarations p q : schedule declarations p = Some q ->
 steps declarations (prepare_head p.1, prepare_head p.2) q.
Proof.
 unfold schedule. destruct (schedule_delta declarations _) as [last|] eqn:computed.
 - intro same. injection same as <-. now apply schedule_delta_steps.
 - destruct (head_needs_preparation p.1 || head_needs_preparation p.2); [|discriminate].
   intro same. injection same as <-. apply steps_refl.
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
