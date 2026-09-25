(* Distributed under the terms of the MIT license. *)
From Stdlib Require CMorphisms.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICOnOne PCUICAstUtils PCUICReflect.

From Stdlib Require Import ssreflect ssrbool.
From Stdlib Require Import Morphisms CRelationClasses.
From Equations Require Import Equations.
Set Equations Transparent.

(** An application node carries an annotation, so the argument a view is
    indexed by is a whole [app_annot] and an application is [mkApp]. *)
Fixpoint isFixLambda_app (t : term) : bool :=
  match t with
  | tApp _ _ _ _ _ (tFix _ _) _ => true
  | tApp _ _ _ _ _ (tLambda _ _ _ _ _ _) _ => true
  | tApp _ _ _ _ _ f _ => isFixLambda_app f
  | _ => false
  end.

Inductive fix_lambda_app_view : term -> app_annot -> Type :=
| fix_lambda_app_fix mfix i l a : fix_lambda_app_view (mkApps (tFix mfix i) l) a
| fix_lambda_app_lambda na sA sB ty cod b l a :
    fix_lambda_app_view (mkApps (tLambda na sA sB ty cod b) l) a
| fix_lambda_app_other t a : ~~ isFixLambda_app (mkApp a t) -> fix_lambda_app_view t a.
Derive Signature for fix_lambda_app_view.

Lemma view_lambda_fix_app (t : term) (u : app_annot) : fix_lambda_app_view t u.
Proof.
  induction t; try solve [apply fix_lambda_app_other; simpl; auto].
  apply (fix_lambda_app_lambda na sA sB t1 t2 t3 [] u).
  (* The recursion goes down the HEAD of an application, which is the sixth
     argument of [tApp], and the node's own annotation is what extends the
     spine. *)
  destruct IHt3.
  - pose proof (fix_lambda_app_fix mfix i (l ++ [mk_app_annot na sA sB t1 t2 t4]) a).
    change (tApp na sA sB t1 t2 (mkApps (tFix mfix i) l) t4)
      with (mkApps (mkApps (tFix mfix i) l) [mk_app_annot na sA sB t1 t2 t4]).
    now rw -mkApps_app.
  - pose proof (fix_lambda_app_lambda na0 sA0 sB0 ty cod b
                  (l ++ [mk_app_annot na sA sB t1 t2 t4]) a).
    change (tApp na sA sB t1 t2 (mkApps (tLambda na0 sA0 sB0 ty cod b) l) t4)
      with (mkApps (mkApps (tLambda na0 sA0 sB0 ty cod b) l)
                   [mk_app_annot na sA sB t1 t2 t4]).
    now rw -mkApps_app.
  - destruct t; try solve [apply fix_lambda_app_other; simpl; auto].
  - apply (fix_lambda_app_fix mfix idx [] u).
Defined.

Lemma eq_pair_transport {A B} (x y : A) (t : B y) (eq : y = x) :
  (x; eq_rect _ (fun x => B x) t _ eq) = (y; t) :> ∑ x, B x.
Proof.
  now destruct eq.
Qed.

Lemma view_lambda_fix_app_fix_app_sigma mfix idx l a :
  ((mkApps (tFix mfix idx) l); view_lambda_fix_app (mkApps (tFix mfix idx) l) a) =
  ((mkApps (tFix mfix idx) l); fix_lambda_app_fix mfix idx l a) :> ∑ t, fix_lambda_app_view t a.
Proof.
  induction l using rev_ind; simpl; auto.
  rw {1 2}mkApps_app.
  simpl. dependent rewrite IHl.
  change (mkApp x (mkApps (tFix mfix idx) l))
    with (mkApps (mkApps (tFix mfix idx) l) [x]).
  now rw eq_pair_transport.
Qed.

Lemma view_lambda_fix_app_lambda_app_sigma na sA sB ty cod b l a :
  ((mkApps (tLambda na sA sB ty cod b) l);
     view_lambda_fix_app (mkApps (tLambda na sA sB ty cod b) l) a) =
  ((mkApps (tLambda na sA sB ty cod b) l);
     fix_lambda_app_lambda na sA sB ty cod b l a) :> ∑ t, fix_lambda_app_view t a.
Proof.
  induction l using rev_ind; simpl; auto.
  rw {1 2}mkApps_app.
  simpl. dependent rewrite IHl.
  change (mkApp x (mkApps (tLambda na sA sB ty cod b) l))
    with (mkApps (mkApps (tLambda na sA sB ty cod b) l) [x]).
  now rw eq_pair_transport.
Qed.

Set Equations With UIP.

Lemma view_lambda_fix_app_fix_app mfix idx l a :
  view_lambda_fix_app (mkApps (tFix mfix idx) l) a =
  fix_lambda_app_fix mfix idx l a.
Proof.
  pose proof (view_lambda_fix_app_fix_app_sigma mfix idx l a).
  now noconf H.
Qed.

Lemma view_lambda_fix_app_lambda_app na sA sB ty cod b l a :
  view_lambda_fix_app (mkApps (tLambda na sA sB ty cod b) l) a =
  fix_lambda_app_lambda na sA sB ty cod b l a.
Proof.
  pose proof (view_lambda_fix_app_lambda_app_sigma na sA sB ty cod b l a).
  now noconf H.
Qed.

Create Rewrite HintDb rho.
#[global]
Hint Rewrite view_lambda_fix_app_fix_app view_lambda_fix_app_lambda_app : rho.

Equations construct_cofix_discr (t : term) : bool :=
construct_cofix_discr (tConstruct _ _ _ _) => true;
construct_cofix_discr (tCoFix _ _) => true;
construct_cofix_discr _ => false.
Transparent construct_cofix_discr.

Equations discr_construct_cofix (t : term) : Prop :=
  { | tConstruct _ _ _ _ => False;
    | tCoFix _ _ => False;
    | _ => True }.
Transparent discr_construct_cofix.

Inductive construct_cofix_view : term -> Type :=
| construct_cofix_construct ind u i args :
    construct_cofix_view (tConstruct ind u i args)
| construct_cofix_cofix mfix idx : construct_cofix_view (tCoFix mfix idx)
| construct_cofix_other t : discr_construct_cofix t -> construct_cofix_view t.

Equations view_construct_cofix (t : term) : construct_cofix_view t :=
{ | tConstruct ind u i args => construct_cofix_construct ind u i args;
  | tCoFix mfix idx => construct_cofix_cofix mfix idx;
  | t => construct_cofix_other t I }.

Lemma construct_cofix_discr_match {A} t cstr (cfix : mfixpoint -> nat -> A) default :
  construct_cofix_discr t = false ->
  match t with
  | tConstruct ind c _ _ => cstr ind c
  | tCoFix mfix idx => cfix mfix idx
  | _ => default
  end = default.
Proof.
  destruct t => //.
Qed.

Equations discr_construct0_cofix (t : term) : Prop :=
  { | tConstruct _ u _ _ => u <> 0;
    | tCoFix _ _ => False;
    | _ => True }.
Transparent discr_construct0_cofix.

Inductive construct0_cofix_view : term -> Type :=
| construct0_cofix_construct ind i args :
    construct0_cofix_view (tConstruct ind 0 i args)
| construct0_cofix_cofix mfix idx : construct0_cofix_view (tCoFix mfix idx)
| construct0_cofix_other t : discr_construct0_cofix t -> construct0_cofix_view t.

Equations view_construct0_cofix (t : term) : construct0_cofix_view t :=
{ | tConstruct ind 0 i args => construct0_cofix_construct ind i args;
  | tCoFix mfix idx => construct0_cofix_cofix mfix idx;
  | t => construct0_cofix_other t _ }.

Lemma isFixLambda_app_mkApps t l : isFixLambda_app t -> isFixLambda_app (mkApps t l).
Proof.
  induction l using rev_ind; simpl; auto.
  rw mkApps_app.
  intros isf. specialize (IHl isf).
  simpl. rw IHl. destruct (mkApps t l); auto.
Qed.

Definition isFixLambda (t : term) : bool :=
  match t with
  | tFix _ _ => true
  | tLambda _ _ _ _ _ _ => true
  | _ => false
  end.

Inductive fix_lambda_view : term -> Type :=
| fix_lambda_lambda na sA sB ty cod t : fix_lambda_view (tLambda na sA sB ty cod t)
| fix_lambda_fix mfix i : fix_lambda_view (tFix mfix i)
| fix_lambda_other t : ~~ isFixLambda t -> fix_lambda_view t.

Lemma view_fix_lambda (t : term) : fix_lambda_view t.
Proof.
  destruct t; repeat constructor.
Qed.

Lemma isFixLambda_app_mkApps' t l x : isFixLambda t -> isFixLambda_app (mkApp x (mkApps t l)).
Proof.
  induction l using rev_ind; simpl; auto.
  destruct t; auto. simpl => //.
  intros isl. specialize (IHl isl).
  simpl in IHl.
  now rw mkApps_app /=.
Qed.

Lemma bool_pirr (b b' : bool) (p q : b = b') : p = q.
Proof. noconf p. now noconf q. Qed.

Lemma view_lambda_fix_app_other t u (H : ~~ isFixLambda_app (mkApp u t)) :
  view_lambda_fix_app t u = fix_lambda_app_other t u H.
Proof.
  induction t; simpl; f_equal; try apply uip.
  - simpl in H => //.
  - specialize (IHt3 H).
    rw IHt3. destruct t3; auto.
  - simpl in H => //.
Qed.