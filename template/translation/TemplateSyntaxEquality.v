(* Distributed under the terms of the MIT license. *)
(** Equality of Template syntax, adapted from MetaRocq's ReflectAst. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Reflect Environment EnvironmentReflect.
From MetaRocq.PCUIC Require Import PCUICReflect.
From MetaRocq.Template Require Import Ast AstUtils.
From Stdlib Require Import ssreflect.
From Equations Require Import Equations.
Local Open Scope type_scope.

Definition tCaseBrsType {A} (P : A -> Type) (l : list (branch A)) :=
  All (fun x => P (bbody x)) l.
Definition tFixType {A} (P P' : A -> Type) (m : mfixpoint A) :=
  All (fun d => (P (dtype d) * P' (dbody d))) m.

Lemma term_forall_list_rect :
  forall P : term -> Type,
    (forall n : nat, P (tRel n)) ->
    (forall i : ident, P (tVar i)) ->
    (forall (n : nat) (l : list term), All P l -> P (tEvar n l)) ->
    (forall s, P (tSort s)) ->
    (forall t : term, P t -> forall (c : cast_kind) (t0 : term), P t0 -> P (tCast t c t0)) ->
    (forall (n : aname) (t : term), P t -> forall t0 : term, P t0 -> P (tProd n t t0)) ->
    (forall (n : aname) (t : term), P t -> forall t0 : term, P t0 -> P (tLambda n t t0)) ->
    (forall (n : aname) (t : term),
        P t -> forall t0 : term, P t0 -> forall t1 : term, P t1 -> P (tLetIn n t t0 t1)) ->
    (forall t : term, P t -> forall l : list term, All P l -> P (tApp t l)) ->
    (forall s (u : Instance.t), P (tConst s u)) ->
    (forall (i : inductive) (u : Instance.t), P (tInd i u)) ->
    (forall (i : inductive) (n : nat) (u : Instance.t), P (tConstruct i n u)) ->
    (forall (ci : case_info) (p0 : predicate term),
        tCasePredProp P P p0 -> forall t : term, P t -> forall l : list (branch term),
        tCaseBrsType P l -> P (tCase ci p0 t l)) ->
    (forall (s : projection) (t : term), P t -> P (tProj s t)) ->
    (forall (m : mfixpoint term) (n : nat), tFixType P P m -> P (tFix m n)) ->
    (forall (m : mfixpoint term) (n : nat), tFixType P P m -> P (tCoFix m n)) ->
    (forall i, P (tInt i)) ->
    (forall f, P (tFloat f)) ->
    (forall s, P (tString s)) ->
    (forall u arr def ty, All P arr -> P def -> P ty -> P (tArray u arr def ty)) ->
    (forall ind value, P (tNat ind value)) ->
    (forall n p x, P x -> P (tStr n p x)) ->
    forall t : term, P t.
Proof.
  intros until t. revert t.
  fix auxt 1.
  move auxt at top.
  destruct t;
    match goal with
      H : _ |- _ => apply H; auto
    end;
    try solve [match goal with
      |- _ P ?arg =>
      revert arg; fix aux_arg 1; intro arg;
        destruct arg; constructor; [|apply aux_arg];
          try split; apply auxt
    end].
  destruct type_info as [? pparams ? ? pinvert]; split; cbn; [|split; [now auto|]].
  - revert pparams; fix aux_pparams 1.
    intros []; constructor; [apply auxt|apply aux_pparams].
  - destruct pinvert as [indices|]; cbn; [|exact tt].
    revert indices; fix aux_indices 1.
    intros []; constructor; [apply auxt|apply aux_indices].
Defined.

From MetaRocq.Utils Require Import MRNoConfusion.

Derive NoConfusion NoConfusionHom for term.

(** The equality is evaluated by [vm_compute] in the conversion tests, which
    computes both arguments of [andb] before calling it. Branching instead stops
    at the first differing field, and [lazy_forallb2] at the first differing
    element. Both are definitionally the strict forms. *)
Local Notation "a &&& b" := (if a then b else false) (at level 40, left associativity).

Fixpoint lazy_forallb2 {A B} (f : A -> B -> bool) (l : list A) (l' : list B) : bool :=
  match l, l' with
  | hd :: tl, hd' :: tl' => if f hd hd' then lazy_forallb2 f tl tl' else false
  | [], [] => true
  | _, _ => false
  end.

Lemma lazy_forallb2_forallb2 {A B} (f : A -> B -> bool) l l' :
  lazy_forallb2 f l l' = forallb2 f l l'.
Proof.
  induction l in l' |- *; destruct l'; cbn; try reflexivity.
  now destruct (f a b).
Qed.

(** The reference answer of the term equality. Extraction replaces this
    constant by a test of physical equality of [x] and [y] placed before
    [reference]: two terms that are one heap value are equal, and
    [eqb_template_term_physical] below proves that the reference answer is
    then [true]. A differing cached hash is NOT used to answer [false]: the
    native hash is advisory and is not a function of the Rocq term. *)
Definition template_physical_shortcut (x y : term) (reference : unit -> bool) : bool :=
  reference tt.

Fixpoint eqb_template_term (x y : term) : bool :=
  template_physical_shortcut x y (fun _ =>
  match x, y with
  | tNat ind value, tNat ind' value' => eqb ind ind' &&& eqb value value'
  | tStr n p x, tStr n' p' x' => eqb n n' &&& eqb p p' &&& eqb_template_term x x'
  | tRel n, tRel m => eqb n m
  | tVar n, tVar m => eqb n m
  | tEvar n xs, tEvar m ys => eqb n m &&& lazy_forallb2 eqb_template_term xs ys
  | tSort s, tSort s' => eqb s s'
  | tCast t k A, tCast t' k' A' =>
      eqb k k' &&& eqb_template_term t t' &&& eqb_template_term A A'
  | tProd na A B, tProd na' A' B'
  | tLambda na A B, tLambda na' A' B' =>
      eqb na na' &&& eqb_template_term A A' &&& eqb_template_term B B'
  | tLetIn na b A t, tLetIn na' b' A' t' =>
      eqb na na' &&& eqb_template_term b b' &&& eqb_template_term A A' &&& eqb_template_term t t'
  | tApp f args, tApp f' args' =>
      eqb_template_term f f' &&& lazy_forallb2 eqb_template_term args args'
  | tConst c u, tConst c' u' => eqb c c' &&& eqb u u'
  | tInd i u, tInd i' u' => eqb i i' &&& eqb u u'
  | tConstruct i k u, tConstruct i' k' u' => eqb i i' &&& eqb k k' &&& eqb u u'
  | tCase ci p c brs, tCase ci' p' c' brs' =>
      eqb ci ci' &&& lazy_forallb2 eqb_template_term p.(pparams) p'.(pparams) &&
      eqb p.(puinst) p'.(puinst) &&& eqb p.(pcontext) p'.(pcontext) &&
      eqb_template_term p.(preturn) p'.(preturn) &&&
      match p.(pinvert), p'.(pinvert) with
      | Some l, Some l' => lazy_forallb2 eqb_template_term l l'
      | None, None => true
      | _, _ => false
      end &&& eqb_template_term c c' &&
      lazy_forallb2 (fun b b' => eqb b.(bcontext) b'.(bcontext) &&
        eqb_template_term b.(bbody) b'.(bbody)) brs brs'
  | tProj pr c, tProj pr' c' => eqb pr pr' &&& eqb_template_term c c'
  | tFix ds n, tFix ds' n'
  | tCoFix ds n, tCoFix ds' n' =>
      eqb n n' &&& lazy_forallb2 (fun d d' =>
        eqb_template_term d.(dtype) d'.(dtype) &&& eqb_template_term d.(dbody) d'.(dbody) &&
        eqb d.(rarg) d'.(rarg) &&& eqb d.(dname) d'.(dname)) ds ds'
  | tInt i, tInt i' => eqb i i'
  | tFloat f, tFloat f' => eqb f f'
  | tString s, tString s' => eqb s s'
  | tArray u xs d A, tArray u' xs' d' A' =>
      eqb u u' &&& lazy_forallb2 eqb_template_term xs xs' &&
      eqb_template_term d d' &&& eqb_template_term A A'
  | _, _ => false
  end).

Local Ltac finish_reflection :=
  cbn; rw ?andb_false_r ?andb_true_r; cbn;
  try constructor; try congruence.

Local Ltac compare_field :=
  match goal with
  | |- context [@eqb ?A ?r ?x ?y] =>
    destruct (@eqb_spec A r x y); finish_reflection
  end.
Local Ltac compare_terms :=
  match goal with
  | ih : forall y, reflectProp (?x = y) (eqb_template_term ?x y)
    |- context [eqb_template_term ?x ?y] =>
    destruct (ih y); finish_reflection
  end.
Local Ltac compare_lists :=
  match goal with
  | |- context [forallb2 ?compare ?xs ?ys] =>
    destruct (reflect_prop_list (p := compare) (l := xs) (l' := ys) ltac:(assumption)); finish_reflection
  end.

Lemma eqb_template_term_spec x y : reflectProp (x = y) (eqb_template_term x y).
Proof.
  induction x using term_forall_list_rect in y |- *; destruct y;
    cbn [eqb_template_term template_physical_shortcut]; rw ?lazy_forallb2_forallb2; try solve [constructor; discriminate].
  - compare_field.
  - compare_field.
  - compare_field.
    compare_lists.
  - compare_field.
  - compare_field.
    compare_terms. compare_terms.
  - compare_field.
    compare_terms. compare_terms.
  - compare_field.
    compare_terms. compare_terms.
  - compare_field.
    compare_terms. compare_terms.
    compare_terms.
  - compare_terms.
    compare_lists.
  - compare_field. compare_field.
  - compare_field. compare_field.
  - compare_field. compare_field.
    compare_field.
  - destruct X as [params [return_ih invert_ih]].
    assert (invert_reflection : forall o', reflectProp (pinvert p0 = o')
      (match pinvert p0, o' with
       | Some l, Some l' => lazy_forallb2 eqb_template_term l l'
       | None, None => true
       | _, _ => false
       end)).
    { revert invert_ih. destruct (pinvert p0) as [indices|];
        intros invert_ih [indices'|]; cbn in *; try (constructor; congruence).
      rw lazy_forallb2_forallb2.
      destruct (reflect_prop_list (p := eqb_template_term) (l' := indices') invert_ih);
        constructor; congruence. }
    assert (branch_reflections : All (fun b => forall b', reflectProp (b = b')
      (eqb b.(bcontext) b'.(bcontext) &&& eqb_template_term b.(bbody) b'.(bbody))) l).
    { eapply All_impl; [exact X0|]. intros [ctx body] body_ih [ctx' body']; cbn in *.
      compare_field.
      compare_terms. }
    compare_field.
    compare_lists.
    compare_field.
    compare_field.
    compare_terms.
    destruct (invert_reflection (pinvert type_info)); finish_reflection.
    compare_terms.
    compare_lists; destruct p0, type_info; cbn in *; congruence.
  - compare_field.
    compare_terms.
  - assert (defs : All (fun d => forall d', reflectProp (d = d')
      (eqb_template_term d.(dtype) d'.(dtype) &&& eqb_template_term d.(dbody) d'.(dbody) &&&
       eqb d.(rarg) d'.(rarg) &&& eqb d.(dname) d'.(dname))) m).
    { eapply All_impl; [exact X|]. intros [na A b r] [hA hb] [na' A' b' r']; cbn in *.
      compare_terms. compare_terms.
      compare_field. compare_field. }
    compare_field.
    compare_lists.
  - assert (defs : All (fun d => forall d', reflectProp (d = d')
      (eqb_template_term d.(dtype) d'.(dtype) &&& eqb_template_term d.(dbody) d'.(dbody) &&&
       eqb d.(rarg) d'.(rarg) &&& eqb d.(dname) d'.(dname))) m).
    { eapply All_impl; [exact X|]. intros [na A b r] [hA hb] [na' A' b' r']; cbn in *.
      compare_terms. compare_terms.
      compare_field. compare_field. }
    compare_field.
    compare_lists.
  - compare_field.
  - compare_field.
  - compare_field.
  - compare_field.
    compare_lists.
    compare_terms. compare_terms.
  - compare_field. compare_field.
  - compare_field. compare_field.
    compare_terms.
Qed.

(** The justification of the extraction of [template_physical_shortcut]:
    on equal terms the reference computation answers [true]. *)
Lemma eqb_template_term_physical x y : x = y -> eqb_template_term x y = true.
Proof. intros <-. destruct (eqb_template_term_spec x x); [reflexivity|contradiction]. Qed.

Lemma template_physical_shortcut_exact x y reference :
  template_physical_shortcut x y reference = reference tt.
Proof. reflexivity. Qed.

#[global] Instance template_term_reflect : ReflectEq term :=
  {| eqb := eqb_template_term; eqb_spec := eqb_template_term_spec |}.

Example template_equality_computes :
  eqb (Ast.tProd {| binder_name := nAnon; binder_relevance := Relevant |}
    (Ast.tSort Sort.type0) (Ast.tRel 0))
    (Ast.tProd {| binder_name := nAnon; binder_relevance := Relevant |}
    (Ast.tSort Sort.type0) (Ast.tRel 0)) = true.
Proof. vm_compute. reflexivity. Qed.
