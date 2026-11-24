(* Distributed under the terms of the MIT license. *)
(** * The pin of the elaborator, and the eta step of its coercion (run 117)

    This file is the part of the untrusted elaborator [NestedMvpElab.v] that
    run 117 (decision D116-1) adds, with the erasure [mvp_pin_erase] that
    states its pin.  Nothing of the gate nor of any theorem depends on it.

    ** The eta step.  A function [t] that is not a lambda, of computed type
    [T0 = Π (x : A). B], used at the expected type [E = Π (x : A'). B'],
    where [A'] is [A] under lifts ([Π (x : tUp s s' A). B']): no typing rule
    of the checked gates reads [t] at [E] (the arity lift [tUpA] changes the
    conclusion of an arity only, never a domain).  [mvp_elab_eta] gives the
    expansion

      [tLambda x A' B' (c (tApp A B (lift0 1 t) (tRel 0)))]

    whose binder has the expected domain, whose application reads the
    variable at the domain of [t] ([type_Lower]), and whose body is coerced
    to [B'] in the same way (again an expansion when [B] and [B'] are
    products, the sort lift [tUp] at the end).  It is the term the
    elaborator already gives for a lambda [fun x => t x] at the same
    position (the predicate of [All] in [type_Fix], for instance).  The
    step is taken only when it changes something a gate would refuse
    ([mvp_eta_need]): the domains agree up to their outer lifts along the
    products, and one of them differs, or the two sorts at the end differ.
    Otherwise the term is kept as before.  Structural on [E], no fuel.

    ** The pin.  [mvp_pin_erase] overwrites the annotation slots, removes
    the lifts and, since run 117, contracts the eta-redexes
    [fun x => f x] with [x] not in [f]: the pass changes nothing but
    annotations, lifts and eta-expansions.  The annotation slots are
    overwritten with the closed term [mvp_pin_dummy], so that the erasure
    commutes with [lift] ([mvp_pin_erase_lift]). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping Reflect.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst.
From MetaRocq.SetModel Require Import NestedMvpIContainer NestedMvpReannot.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Import PCUICAst PCUICEnvironment.

(** ** The pin: erasure of the annotation slots, of the lifts and of the
    eta-redexes *)
Definition mvp_pin_dummy : term := tSort ae_sort.

(** [mvp_nocc j t]: the variable [j] does not occur in [t].  The contexts
    stored in a [match] are not read, as [lift] and [subst] do not read
    them ([noccur_between] does, so it is not stable under [lift]). *)
Fixpoint mvp_nocc (j : nat) (t : term) : bool :=
  match t with
  | tRel i => negb (Nat.eqb i j)
  | tEvar _ args => forallb (mvp_nocc j) args
  | tUp _ _ A => mvp_nocc j A
  | tUpA T _ f => mvp_nocc j T && mvp_nocc j f
  | tProd _ _ _ T M => mvp_nocc j T && mvp_nocc (S j) M
  | tLambda _ _ _ T C M => mvp_nocc j T && mvp_nocc (S j) C && mvp_nocc (S j) M
  | tApp _ _ _ A B u v => mvp_nocc j A && mvp_nocc (S j) B && mvp_nocc j u && mvp_nocc j v
  | tLetIn _ _ b t b' T => mvp_nocc j b && mvp_nocc j t && mvp_nocc (S j) b' && mvp_nocc (S j) T
  | tCase _ p c brs =>
    forallb (mvp_nocc j) p.(pparams) && mvp_nocc (#|p.(pcontext)| + j) p.(preturn) && mvp_nocc j c
    && forallb (fun br => mvp_nocc (#|br.(bcontext)| + j) br.(bbody)) brs
  | tInd _ _ args => forallb (mvp_nocc j) args
  | tConstruct _ _ _ args => forallb (mvp_nocc j) args
  | tProj _ _ pars _ c => forallb (mvp_nocc j) pars && mvp_nocc j c
  | tFix mfix _ => forallb (test_def (mvp_nocc j) (mvp_nocc (#|mfix| + j))) mfix
  | tCoFix mfix _ => forallb (test_def (mvp_nocc j) (mvp_nocc (#|mfix| + j))) mfix
  | tPrim p => test_prim (mvp_nocc j) p
  | _ => true
  end.

Definition mvp_pin_eta (na : aname) (A b : term) : term :=
  match b with
  | tApp _ _ _ _ _ f (tRel 0) =>
    if mvp_nocc 0 f then subst [mvp_pin_dummy] 0 f
    else tLambda na ae_sort ae_sort A mvp_pin_dummy b
  | _ => tLambda na ae_sort ae_sort A mvp_pin_dummy b
  end.
Arguments mvp_pin_eta : simpl never.

Fixpoint mvp_pin_erase (t : term) : term :=
  match t with
  | tProd na _ _ A B => tProd na ae_sort ae_sort (mvp_pin_erase A) (mvp_pin_erase B)
  | tLambda na _ _ A _ b => mvp_pin_eta na (mvp_pin_erase A) (mvp_pin_erase b)
  | tLetIn na _ b B t _ => tLetIn na ae_sort (mvp_pin_erase b) (mvp_pin_erase B) (mvp_pin_erase t) mvp_pin_dummy
  | tApp _ _ _ _ _ f a =>
    tApp ae_name ae_sort ae_sort mvp_pin_dummy mvp_pin_dummy (mvp_pin_erase f) (mvp_pin_erase a)
  | tInd i u args => tInd i u (map mvp_pin_erase args)
  | tConstruct i c u args => tConstruct i c u (map mvp_pin_erase args)
  | tUp _ _ A => mvp_pin_erase A
  (* run 23 (ruling 2): the arity lift is erased to its body, like FAS's [trans] *)
  | tUpA _ _ f => mvp_pin_erase f
  (* run 25: the branches and the scrutinee of a [match] *)
  | tCase ci p c brs =>
    tCase ci p (mvp_pin_erase c) (map (fun br => {| bcontext := br.(bcontext); bbody := mvp_pin_erase br.(bbody) |}) brs)
  (* run 120 (D119-1): the instance, the parameters and the sort of a
     projection are annotation slots *)
  | tProj p _ _ _ c => tProj p [] [] ae_sort (mvp_pin_erase c)
  | t => t
  end.

(** *** Lifting above a variable keeps its non-occurrence *)
Lemma mvp_nocc_lift_above1 t : forall n j k, j < k -> mvp_nocc j t -> mvp_nocc j (lift n k t).
Proof.
  induction t using term_forall_list_ind; intros n0 j k0 hj h; simpl in *;
    unfold test_def, map_predicate_k, map_branch_k in *; rtoProp;
    cbn; solve_all.
  all: try (match goal with H : _ |- _ => apply H; [lia|assumption] end).
  - destruct (Nat.leb_spec k0 n); [|assumption]. apply/negP => /Nat.eqb_eq e. lia.
  - unfold id. apply b1; [lia|assumption].
Qed.

Lemma mvp_nocc_lift_above2 t : forall n j k, j < k -> mvp_nocc j (lift n k t) -> mvp_nocc j t.
Proof.
  induction t using term_forall_list_ind; intros n0 j k0 hj h; simpl in *;
    unfold test_def, map_predicate_k, map_branch_k in *; rtoProp;
    cbn; solve_all.
  all: try (match goal with H : _ |- _ => eapply H; [|eassumption]; lia end).
  - destruct (Nat.leb_spec k0 n); [|assumption]. apply/negP => /Nat.eqb_eq e. lia.
  - rewrite length_map in H0. eapply b0; [|eassumption]. lia.
  - rewrite length_map in H0. eapply b0; [|eassumption]. lia.
Qed.

Lemma mvp_nocc_lift_above n j k t : j < k -> mvp_nocc j (lift n k t) = mvp_nocc j t.
Proof.
  intros hj. destruct (mvp_nocc j t) eqn:e.
  - exact (mvp_nocc_lift_above1 t n j k hj e).
  - destruct (mvp_nocc j (lift n k t)) eqn:e'; [|reflexivity].
    rewrite (mvp_nocc_lift_above2 t n j k hj e') in e. discriminate.
Qed.

Lemma mvp_nocc_lift t : forall k, mvp_nocc k (lift 1 k t).
Proof.
  induction t using term_forall_list_ind; intros k0; simpl in *;
    unfold test_def, map_predicate_k, map_branch_k in *; rtoProp;
    cbn; solve_all.
  destruct (Nat.leb_spec k0 n); apply/negP => /Nat.eqb_eq e; lia.
Qed.

(** *** The erasure commutes with [lift] *)
Lemma mvp_pin_eta_lift na A b n k :
  mvp_pin_eta na (lift n k A) (lift n (S k) b) = lift n k (mvp_pin_eta na A b).
Proof.
  destruct b; try reflexivity.
  destruct b4; try reflexivity.
  destruct n0 as [|i].
  - unfold mvp_pin_eta. cbn [lift Nat.leb].
    rewrite mvp_nocc_lift_above; [lia|].
    destruct (mvp_nocc 0 b3); [|reflexivity].
    now rewrite distr_lift_subst.
  - unfold mvp_pin_eta. cbn [lift]. destruct (Nat.leb_spec (S k) (S i)); [|reflexivity].
    rewrite -plus_n_Sm. reflexivity.
Qed.

Lemma mvp_pin_erase_lift t : forall n k, mvp_pin_erase (lift n k t) = lift n k (mvp_pin_erase t).
Proof.
  induction t using term_forall_list_ind; intros n0 k0; cbn; try reflexivity.
  all: rewrite ?IHt1 ?IHt2 ?IHt3 ?IHt4 ?IHt; try reflexivity.
  - apply mvp_pin_eta_lift.
  - f_equal. rewrite !map_map. apply All_map_eq. solve_all.
  - f_equal. rewrite !map_map. apply All_map_eq. solve_all.
  - f_equal. unfold tCaseBrsProp in X0. clear -X0.
    induction X0 as [|br brs [_ hb] _ IH]; [reflexivity|].
    cbn [map map_branches_k]. f_equal; [|exact IH].
    unfold map_branch_k; cbn. f_equal. apply hb.
Qed.

(** ** The eta step of the coercion *)

(** The end of the coercion, on a type that is not a product: the cases of
    [mvp_elab_coerce] that are not the arity lift.  [None]: the term is
    kept. *)
Definition mvp_elab_leafo (t T0 E : term) : option term :=
  if T0 == E then None
  else if mvp_strip_up T0 == mvp_strip_up E then None
  else match T0, E with
       | tSort b, tSort a => if b == a then None else Some (tUp b a t)
       | tSort b, tUp _ _ E0 =>
         match mvp_strip_up E0 with
         | tSort a => Some (tUp b a t)
         | _ => None
         end
       | _, _ => None
       end.

Definition mvp_elab_leaf (t T0 E : term) : term :=
  match mvp_elab_leafo t T0 E with Some t' => t' | None => t end.

(** [mvp_eta_need E T0]: along the products of [E] and [T0], the domains
    are equal until one is the other under lifts, or until the end where a
    sort lift is inserted. *)
Fixpoint mvp_eta_need (E T0 : term) {struct E} : bool :=
  match E, T0 with
  | tProd _ _ _ A' B', tProd _ _ _ A B =>
    if A' == A then mvp_eta_need B' B
    else mvp_strip_up A' == mvp_strip_up A
  | _, _ => isSome (mvp_elab_leafo T0 T0 E)
  end.

(** The domains agree up to their outer lifts. *)
Definition mvp_eta_domb (A' A : term) : bool :=
  if A' == A then true else mvp_strip_up A' == mvp_strip_up A.

(** The expansion, binder after binder while the domains agree up to their
    outer lifts. *)
Fixpoint mvp_eta_tm (E T0 t : term) {struct E} : term :=
  match E, T0 with
  | tProd na' sA' sB' A' B', tProd na sA sB A B =>
    if mvp_eta_domb A' A then
      tLambda na' sA' sB' A' B'
        (mvp_eta_tm B' B (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 t) (tRel 0)))
    else t
  | _, _ => mvp_elab_leaf t T0 E
  end.

Definition mvp_elab_eta (t T0 E : term) : term :=
  if mvp_eta_need E T0 then mvp_eta_tm E T0 t else t.

(** *** The pin of the eta step *)
Lemma mvp_elab_leaf_pin t T0 E : mvp_pin_erase (mvp_elab_leaf t T0 E) = mvp_pin_erase t.
Proof.
  unfold mvp_elab_leaf, mvp_elab_leafo.
  destruct (T0 == E); [reflexivity|].
  destruct (mvp_strip_up T0 == mvp_strip_up E); [reflexivity|].
  destruct T0; try reflexivity; destruct E; try reflexivity.
  - now destruct (_ == _).
  - now destruct (mvp_strip_up _).
Qed.

Lemma mvp_eta_tm_pin E : forall T0 t, mvp_pin_erase (mvp_eta_tm E T0 t) = mvp_pin_erase t.
Proof.
  induction E; intros T0 t0; try (destruct T0; exact (mvp_elab_leaf_pin _ _ _)).
  destruct T0; try exact (mvp_elab_leaf_pin _ _ _).
  cbn [mvp_eta_tm].
  destruct (mvp_eta_domb _ _); [|reflexivity].
  cbn [mvp_pin_erase]. rewrite IHE2. cbn [mvp_pin_erase]. rewrite mvp_pin_erase_lift.
  unfold mvp_pin_eta. rewrite mvp_nocc_lift. now apply simpl_subst_k.
Qed.

Lemma mvp_elab_eta_pin t T0 E : mvp_pin_erase (mvp_elab_eta t T0 E) = mvp_pin_erase t.
Proof. unfold mvp_elab_eta. destruct (mvp_eta_need _ _); [apply mvp_eta_tm_pin|reflexivity]. Qed.
