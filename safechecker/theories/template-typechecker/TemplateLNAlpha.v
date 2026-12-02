(* Distributed under the terms of the MIT license. *)
(** Binder names are presentation data. Compare the supported syntax up to
    binder names, preserving relevance and every other field. The executable
    comparison performs no reduction. *)
From Stdlib Require Import List Bool BinPos.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames Universes Reflect.
From MetaRocq.Common Require NatLit.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateLNSyntax TemplateConversionPartial
  TemplateConversionSplitNeutrals.

Module TemplateLNAlpha.
Import TemplateConversionPartialSoundness.
Local Open Scope bool_scope.
Local Notation "a &&& b" := (if a then b else false) (at level 40, left associativity).

Module L := TemplateLN.

(** Exact comparison in a shared immutable context can avoid closing both
    types. Binder-name differences and canonicalization are left to [equal]. *)
Fixpoint equal_local (x y : L.term) : bool :=
  match x, y with
  | L.bvar i, L.bvar j => ReflectEq.eqb i j
  | L.fvar i, L.fvar j => Pos.eqb i j
  | L.sort s, L.sort r => ReflectEq.eqb s r
  | L.constant c u, L.constant d v => ReflectEq.eqb c d &&& ReflectEq.eqb u v
  | L.inductive_head i u, L.inductive_head j v => ReflectEq.eqb i j &&& ReflectEq.eqb u v
  | L.constructor i k u, L.constructor j l v => ReflectEq.eqb i j &&& ReflectEq.eqb k l &&& ReflectEq.eqb u v
  | L.numeral i n, L.numeral j m => ReflectEq.eqb i j &&& ReflectEq.eqb n m
  | L.prod na A B, L.prod nb D E
  | L.lam na A B, L.lam nb D E => ReflectEq.eqb na nb &&& equal_local A D &&& equal_local B E
  | L.letin na v A b, L.letin nb w D e =>
      ReflectEq.eqb na nb &&& equal_local v w &&& equal_local A D &&& equal_local b e
  | L.app f xs, L.app g ys => equal_local f g &&& lazy_forallb2 equal_local xs ys
  | L.proj p t, L.proj q u => ReflectEq.eqb p q &&& equal_local t u
  | _, _ => false
  end.

Lemma equal_local_sound x y : equal_local x y = true -> x = y.
Proof.
  revert x y. fix IH 1. intros x y equal.
  destruct x, y; cbn [equal_local] in equal; try discriminate.
  all: try solve [apply Pos.eqb_eq in equal; now subst].
  all: repeat match goal with
    | H : (if ?b then _ else false) = true |- _ =>
        destruct b eqn:?; [|discriminate]
    end.
  all: repeat match goal with
    | H : ReflectEq.eqb ?x ?y = true |- _ =>
        let equal := fresh in assert (equal : x = y) by (destruct (eqb_spec x y); congruence);
        clear H; subst y
    | H : equal_local ?x ?y = true |- _ =>
        let equal := fresh in pose proof (IH x y H) as equal; clear H; subst y
    end.
  all: try reflexivity.
  f_equal. rewrite lazy_forallb2_forallb2 in equal.
  revert l0 equal. induction l; intros [|arg rest] equal; cbn in *;
    try discriminate; [reflexivity|].
  apply andb_true_iff in equal as [head tail].
  now rewrite (IH _ _ head), (IHl _ tail).
Qed.

Fixpoint equal (x y : Ast.term) : bool :=
  template_physical_shortcut x y (fun _ =>
    match x, y with
    | Ast.tProd na A B, Ast.tProd nb D E
    | Ast.tLambda na A B, Ast.tLambda nb D E =>
        eqb na.(binder_relevance) nb.(binder_relevance) &&& equal A D &&& equal B E
    | Ast.tLetIn na v A b, Ast.tLetIn nb w D e =>
        eqb na.(binder_relevance) nb.(binder_relevance) &&& equal v w &&&
        equal A D &&& equal b e
    | Ast.tApp f xs, Ast.tApp g ys =>
        equal f g &&& lazy_forallb2 equal xs ys
    | Ast.tProj p t, Ast.tProj q u => eqb p q &&& equal t u
    | _, _ => eqb_template_term x y
    end).

(** The native physical equality test used by [equal] has this same
    answer on identical inputs. *)
Lemma equal_refl x : equal x x = true.
Proof.
  revert x. fix IH 1. intros x. destruct x;
    cbn [equal template_physical_shortcut];
    try solve [apply eqb_template_term_physical; reflexivity];
    repeat rewrite ?eqb_refl, ?IH; try reflexivity.
  induction args as [|arg rest IH_rest]; cbn [lazy_forallb2]; [reflexivity|].
  now rewrite (IH arg), IH_rest.
Qed.

Lemma exact_implies_shortcut x y :
  eqb_template_term x y = true -> template_partial_shortcut x y = true.
Proof.
  destruct (eqb_template_term_spec x y) as [->|different]; [|discriminate].
  intros _. apply template_partial_shortcut_reflexive.
Qed.

Lemma equal_shortcut x y :
  equal x y = true -> template_partial_shortcut x y = true.
Proof.
  revert x y. fix IH 1. intros x y.
  destruct x, y; cbn [equal template_physical_shortcut];
    try solve [apply exact_implies_shortcut];
    intro H; apply template_partial_structure_accepts;
    cbn [template_partial_structure] in *.
  all: repeat match goal with
    | Hc : (if ?b then _ else false) = true |- _ =>
      destruct b eqn:?; [|discriminate]
    end.
  all: try solve [repeat
    match goal with
    | |- context [template_partial_shortcut ?x ?y] =>
      rewrite (IH x y ltac:(assumption))
    end; congruence].
  rewrite (IH x y Heqb).
  rewrite lazy_forallb2_forallb2 in *.
  revert args0 H. induction args; intros [|arg rest] H; cbn in *; try discriminate; [reflexivity|].
  apply andb_true_iff in H as [head tail].
  now rewrite (IH _ _ head), (IHargs _ tail).
Qed.

End TemplateLNAlpha.
