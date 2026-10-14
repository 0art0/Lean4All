(* Distributed under the terms of the MIT license. *)
(** * The positional part of a comparison termination order

    A comparison may reduce either enclosing term, or move its focus to a
    child. The focus context and type can change on descent. They are kept as
    metadata and do not affect the order. Reduction of an enclosing term is
    supplied as a separate well-founded relation; this permits the caller to
    include contextual reduction and type-directed eta expansion. *)
From MetaRocq.PCUIC Require Import PCUICAst PCUICPosition.
From Stdlib Require Import Init.Wf.
Local Open Scope type_scope.

Section ComparisonOrder.
Context {root : Type} (root_term : root -> term)
  (root_step : root -> root -> Prop).

Definition located_root := { r : root & pos (root_term r) }.

Definition located_step (x y : located_root) : Prop :=
  root_step (projT1 x) (projT1 y) \/
  (projT1 x = projT1 y /\
   positionR (proj1_sig (projT2 x)) (proj1_sig (projT2 y))).

Lemma located_step_well_founded
    (root_wf : well_founded root_step) :
    well_founded located_step.
Proof.
  intros [r p].
  induction (root_wf r) as [r earlier ih] in p |- *.
  induction (posR_Acc (root_term r) p) as [p earlier_pos ih_pos].
  constructor. intros [r' q] step.
  destruct step as [reduction|[same descent]].
  - exact (ih r' reduction q).
  - cbn in same, descent. subst r'. exact (ih_pos q descent).
Qed.

(** Metadata holds the focus context, comparison type, sort, and typing
    certificates. It may change on a position descent. *)
Context {metadata : Type}.

Definition located_comparison := located_root * metadata.

Definition comparison_side_step
    (x y : located_comparison) : Prop :=
  located_step (fst x) (fst y).

Lemma comparison_side_root_step r r' (p : pos (root_term r))
    (q : pos (root_term r')) (before after : metadata) :
    root_step r' r ->
    comparison_side_step (existT _ r' q, after) (existT _ r p, before).
Proof. intro reduction. left. exact reduction. Qed.

Lemma comparison_side_child r (p q : pos (root_term r))
    (before after : metadata) :
    posR p q ->
    comparison_side_step (existT _ r p, after) (existT _ r q, before).
Proof. intro descent. right. split; [reflexivity|exact descent]. Qed.

Lemma comparison_side_well_founded
    (root_wf : well_founded root_step) :
    well_founded comparison_side_step.
Proof.
  intros [x m].
  induction (located_step_well_founded root_wf x) as [x earlier ih] in m |- *.
  constructor. intros [y n] step. exact (ih y step n).
Qed.

Definition comparison_pair := located_comparison * located_comparison.

Definition comparison_pair_step (x y : comparison_pair) : Prop :=
  comparison_side_step (fst x) (fst y) \/
  (fst x = fst y /\ comparison_side_step (snd x) (snd y)).

Lemma comparison_pair_left_step left left' right :
    comparison_side_step left' left ->
    comparison_pair_step (left', right) (left, right).
Proof. intro step. left. exact step. Qed.

Lemma comparison_pair_right_step left right right' :
    comparison_side_step right' right ->
    comparison_pair_step (left, right') (left, right).
Proof. intro step. right. split; [reflexivity|exact step]. Qed.

Lemma comparison_pair_well_founded
    (root_wf : well_founded root_step) :
    well_founded comparison_pair_step.
Proof.
  intros [left right].
  induction (comparison_side_well_founded root_wf left)
    as [left earlier_left ih_left] in right |- *.
  induction (comparison_side_well_founded root_wf right)
    as [right earlier_right ih_right].
  constructor. intros [left' right'] step.
  destruct step as [left_step|[same right_step]].
  - exact (ih_left left' left_step right').
  - cbn in same. subst left'. exact (ih_right right' right_step).
Qed.

End ComparisonOrder.
