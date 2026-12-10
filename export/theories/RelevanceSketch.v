From Stdlib Require Import List.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanQuotient LeanTranslate.

Fixpoint signature_sprop (arity : nat) (ty : term) : option bool :=
  match arity, ty with
  | O, tSort s => Some (Sort.is_sprop s)
  | S arity, tProd _ _ body => signature_sprop arity body
  | _, _ => None
  end.

Lemma product_sprop domain codomain :
  Sort.is_sprop (Sort.sort_of_product domain codomain) = Sort.is_sprop codomain.
Proof. destruct domain, codomain; reflexivity. Qed.

Lemma signature_sprop_lift arity ty s n k :
  signature_sprop arity ty = Some s ->
  signature_sprop arity (lift n k ty) = Some s.
Proof.
  revert ty k. induction arity; intros ty k H; destruct ty; cbn in *;
    try discriminate; eauto.
Qed.

Lemma signature_sprop_subst arity ty s args k :
  signature_sprop arity ty = Some s ->
  signature_sprop arity (subst args k ty) = Some s.
Proof.
  revert ty k. induction arity; intros ty k H; destruct ty; cbn in *;
    try discriminate; eauto.
Qed.

Lemma signature_sprop_inst arity ty s u :
  signature_sprop arity ty = Some s ->
  signature_sprop arity (inst u ty) = Some s.
Proof.
  revert ty. induction arity; intros ty H; destruct ty; cbn in *;
    try discriminate; eauto.
  destruct s0; exact H.
Qed.
