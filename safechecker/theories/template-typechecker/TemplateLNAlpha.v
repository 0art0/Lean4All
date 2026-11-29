(* Distributed under the terms of the MIT license. *)
(** Binder names are presentation data. Compare the supported syntax up to
    binder names, preserving relevance and every other field. The executable
    comparison performs no reduction. *)
From Stdlib Require Import List Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Reflect.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require Import TemplateConversionPartial
  TemplateConversionSplitNeutrals.

Module TemplateLNAlpha.
Import TemplateConversionPartialSoundness.
Local Open Scope bool_scope.
Local Notation "a &&& b" := (if a then b else false) (at level 40, left associativity).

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
