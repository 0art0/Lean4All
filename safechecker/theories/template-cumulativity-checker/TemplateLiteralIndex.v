(* Distributed under the terms of the MIT license. *)
(** Literal metadata uses the same newest-first declaration lookup as the
    conversion engine.  Its historical list implementation compares keys in
    the opposite order, so establish agreement before sharing the index. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Template Require Import Ast TemplateNatRegistration.
From MetaRocq.SafeChecker Require Import TemplateDeclarationIndex.
From Stdlib Require Import ssreflect ssrbool.

Lemma template_literal_lookup_reference declarations name :
  template_lookup_list declarations name = literal_lookup declarations name.
Proof.
  induction declarations as [|[key declaration] tail ih];
    cbn [template_lookup_list literal_lookup]; [reflexivity|].
  destruct (eqb_spec key name), (eqb_spec name key); subst; try congruence.
Qed.

Lemma template_literal_lookup_index declarations name :
  template_shared_lookup declarations name = literal_lookup declarations name.
Proof.
  rewrite template_shared_lookup_correct.
  apply template_literal_lookup_reference.
Qed.
