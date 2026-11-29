(* Distributed under the terms of the MIT license. *)
(** M0 binder/application core for a separate locally nameless checker.

    Bound variables use de Bruijn indices; free variables use positive names.
    No metadata fields, interning, caches, evaluator or acceptance hook occur in
    this proof spike. Eliminations and annotated-PCUIC typing come later. *)
From Stdlib Require Import List Arith Lia BinPos.
From MetaRocq.Common Require Import BasicAst Kernames Universes NatLit.
From MetaRocq.Template Require Import Ast AstUtils.
Import ListNotations.

Module TemplateLN.

#[warning="-register-all"] Inductive term : Type :=
| bvar : nat -> term
| fvar : positive -> term
| sort : Sort.t -> term
| constant : kername -> Instance.t -> term
| inductive_head : inductive -> Instance.t -> term
| constructor : inductive -> nat -> Instance.t -> term
| numeral : inductive -> NatLit.natlit -> term
| prod : aname -> term -> term -> term
| lam : aname -> term -> term -> term
| letin : aname -> term -> term -> term -> term
| app : term -> list term -> term
| proj : projection -> term -> term.

(** Deep induction exposes the hypotheses for every spine argument. *)
Lemma term_induction (P : term -> Prop)
  (Hb : forall i, P (bvar i)) (Hf : forall x, P (fvar x))
  (Hs : forall s, P (sort s))
  (Hc : forall c u, P (constant c u))
  (Hi : forall i u, P (inductive_head i u))
  (Hk : forall i n u, P (constructor i n u))
  (Hn : forall i n, P (numeral i n))
  (Hp : forall na A B, P A -> P B -> P (prod na A B))
  (Hl : forall na A b, P A -> P b -> P (lam na A b))
  (Hd : forall na v A b, P v -> P A -> P b -> P (letin na v A b))
  (Ha : forall f args, P f -> Forall P args -> P (app f args))
  (Hproj : forall p t, P t -> P (proj p t)) :
  forall t, P t.
Proof.
  fix IH 1. intro t; destruct t.
  - apply Hb.
  - apply Hf.
  - apply Hs.
  - apply Hc.
  - apply Hi.
  - apply Hk.
  - apply Hn.
  - apply Hp; apply IH.
  - apply Hl; apply IH.
  - apply Hd; apply IH.
  - apply Ha; [apply IH|].
    induction l; constructor; auto.
  - apply Hproj, IH.
Qed.

(** [scoped k t] allows exactly the locally bound indices below [k]. Free
    names are checked separately against an immutable local declaration map. *)
Fixpoint scoped (k : nat) (t : term) {struct t} : Prop :=
  match t with
  | bvar i => i < k
  | prod _ A B | lam _ A B => scoped k A /\ scoped (S k) B
  | letin _ v A b => scoped k v /\ scoped k A /\ scoped (S k) b
  | app f args => scoped k f /\
      fold_right (fun a rest => scoped k a /\ rest) True args
  | proj _ c => scoped k c
  | _ => True
  end.

Definition locally_closed := scoped 0.

Fixpoint fresh (x : positive) (t : term) {struct t} : Prop :=
  match t with
  | fvar y => x <> y
  | prod _ A B | lam _ A B => fresh x A /\ fresh x B
  | letin _ v A b => fresh x v /\ fresh x A /\ fresh x b
  | app f args => fresh x f /\
      fold_right (fun a rest => fresh x a /\ rest) True args
  | proj _ c => fresh x c
  | _ => True
  end.

Lemma fold_fresh_Forall x args :
  fold_right (fun a rest => fresh x a /\ rest) True args <->
  Forall (fresh x) args.
Proof.
  induction args; cbn; split; intro H.
  - constructor.
  - exact I.
  - destruct H. constructor; [assumption|now apply IHargs].
  - inversion H; subst. split; [assumption|now apply IHargs].
Qed.

Lemma fold_scoped_Forall k args :
  fold_right (fun a rest => scoped k a /\ rest) True args <->
  Forall (scoped k) args.
Proof.
  induction args; cbn; split; intro H.
  - constructor.
  - exact I.
  - destruct H. constructor; [assumption|now apply IHargs].
  - inversion H; subst. split; [assumption|now apply IHargs].
Qed.

(** Substitutions are newest binder first, as in [Ast.subst]. Arguments that
    are locally closed need no lifting when moved under another binder. *)
Fixpoint instantiate_at (k : nat) (values : list term) (t : term) : term :=
  match t with
  | bvar i =>
    if Nat.leb k i then
      match nth_error values (i - k) with
      | Some v => v
      | None => bvar (i - length values)
      end
    else bvar i
  | prod na A B => prod na (instantiate_at k values A)
      (instantiate_at (S k) values B)
  | lam na A b => lam na (instantiate_at k values A)
      (instantiate_at (S k) values b)
  | letin na v A b => letin na (instantiate_at k values v)
      (instantiate_at k values A) (instantiate_at (S k) values b)
  | app f args => app (instantiate_at k values f)
      (map (instantiate_at k values) args)
  | proj p c => proj p (instantiate_at k values c)
  | _ => t
  end.

Definition instantiate := instantiate_at 0.

(** Applications supply outermost arguments first; de Bruijn substitution
    lists use the reverse order after peeling all corresponding lambdas. *)
Definition instantiate_spine (args : list term) (body : term) :=
  instantiate (rev args) body.

Fixpoint abstract_at (x : positive) (k : nat) (t : term) : term :=
  match t with
  | fvar y => if Pos.eqb x y then bvar k else t
  | prod na A B => prod na (abstract_at x k A) (abstract_at x (S k) B)
  | lam na A b => lam na (abstract_at x k A) (abstract_at x (S k) b)
  | letin na v A b => letin na (abstract_at x k v)
      (abstract_at x k A) (abstract_at x (S k) b)
  | app f args => app (abstract_at x k f) (map (abstract_at x k) args)
  | proj p c => proj p (abstract_at x k c)
  | _ => t
  end.

(** A closing assignment gives a free name's de Bruijn position in the outer
    context. [depth] counts the local binders surrounding the current term.
    The typing phase must prove that the assignment agrees with its context. *)
Definition closing := positive -> nat.

Fixpoint close_at (depth : nat) (rho : closing) (t : term) : Ast.term :=
  match t with
  | bvar i => Ast.tRel i
  | fvar x => Ast.tRel (depth + rho x)
  | sort s => Ast.tSort s
  | constant c u => Ast.tConst c u
  | inductive_head i u => Ast.tInd i u
  | constructor i n u => Ast.tConstruct i n u
  | numeral i n => Ast.tNat i n
  | prod na A B => Ast.tProd na (close_at depth rho A) (close_at (S depth) rho B)
  | lam na A b => Ast.tLambda na (close_at depth rho A) (close_at (S depth) rho b)
  | letin na v A b => Ast.tLetIn na (close_at depth rho v)
      (close_at depth rho A) (close_at (S depth) rho b)
  | proj p c => Ast.tProj p (close_at depth rho c)
  | app f args => Ast.mkApps (close_at depth rho f) (map (close_at depth rho) args)
  end.

Definition close := close_at 0.

Definition extend (x : positive) (rho : closing) : closing :=
  fun y => if Pos.eqb x y then 0 else S (rho y).

End TemplateLN.
