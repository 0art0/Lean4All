(* Distributed under the terms of the MIT license. *)
(** Ordinary read-back admissibility excludes primitive-string elaboration. *)
From Stdlib Require Import List Bool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Export Require Import LeanTranslate LeanQuotient LeanNorm LeanNormProps LeanStringTranslate.
Import ListNotations.

Ltac string_options H :=
 cbv beta in H; repeat match type of H with
 | context [match ?x with Some _ => _ | None => _ end] => destruct x eqn:?; cbn in H; try discriminate
 | context [option_map ?f ?x] => destruct x eqn:?; cbn [option_map] in H; try discriminate
 end.

Lemma canon_expr_without_strings ce e e' : canon_expr ce e = Some e' ->
 expression_has_string e = false.
Proof.
 induction e in e' |- *;cbn [canon_expr expression_has_string];intro checked;try reflexivity;try discriminate.
 all: string_options checked.
 all: repeat match goal with
 | IH : forall e', Some ?x = Some e' -> _ |- _ => specialize (IH x eq_refl)
 end.
 all: repeat match goal with H : expression_has_string ?e = false |- context [expression_has_string ?e] => rewrite H end.
 all: reflexivity.
Qed.
Lemma canon_term_without_strings heads ce e e' : canon_term heads ce e = Some e' ->
 expression_has_string e = false.
Proof. unfold canon_term. destruct canon_expr eqn:checked;cbn;[|discriminate]. intro accepted;eapply canon_expr_without_strings;eassumption. Qed.

Lemma omap_all_false {A B} (f : A -> option B) (has : A -> bool) xs ys :
 omap f xs = Some ys ->
 (forall x y, f x = Some y -> has x = false) -> existsb has xs = false.
Proof.
 induction xs as [|x xs IH] in ys |- *;cbn [omap];[reflexivity|].
 destruct (f x) as [y|] eqn:head;cbn;[|discriminate].
 destruct (omap f xs) as [tail|] eqn:rest;cbn;[|discriminate].
 intros accepted all. cbn. rewrite (all _ _ head), (IH _ eq_refl all). reflexivity.
Qed.
Lemma canon_ctor_without_strings heads ce params c c' : canon_ctor heads ce params c = Some c' ->
 expression_has_string (xk_type c) = false.
Proof. unfold canon_ctor. intro checked;string_options checked;eapply canon_term_without_strings;eassumption. Qed.
Lemma canon_rec_without_strings heads ctors mask r r' : canon_rec_at heads ctors mask r = Some r' ->
 (expression_has_string (xrec_type r) || existsb (fun rule => expression_has_string (xru_rhs rule)) (xrec_rules r)) = false.
Proof.
 unfold canon_rec_at. intro checked;string_options checked.
 assert (ty : expression_has_string (xrec_type r) = false) by (eapply canon_term_without_strings;eassumption).
 rewrite ty;cbn. eapply omap_all_false;[eassumption|].
 intros rule rule' done. string_options done. eapply canon_term_without_strings;eassumption.
Qed.
Lemma canon_decl_without_strings heads mask d d' : canon_decl_at heads mask d = Some d' ->
 declaration_has_string d = false.
Proof.
 destruct d as [c|i|q];[| |reflexivity].
 - destruct (xc_body c) as [body_value|] eqn:body;
   unfold canon_decl_at; rewrite body; intro checked;string_options checked;
   cbn [declaration_has_string];rewrite body;
   repeat match goal with H : context [match canon_term ?hs ?ce ?e with Some _ => _ | None => _ end] |- _ =>
     destruct (canon_term hs ce e) eqn:?;cbn in H;try discriminate end;
   repeat match goal with H : canon_term ?hs ?ce ?e = Some ?v |- context [expression_has_string ?e] =>
     rewrite (canon_term_without_strings _ _ _ _ H) end;reflexivity.
 - unfold canon_decl_at. intro checked;string_options checked.
   assert (ty : expression_has_string (xi_type i) = false) by (eapply canon_term_without_strings;eassumption).
   cbn [declaration_has_string];rewrite ty;cbn.
   assert (ctors : existsb (fun c => expression_has_string (xk_type c)) (xi_ctors i) = false).
   { eapply omap_all_false;[eassumption|]. intros;eapply canon_ctor_without_strings;eassumption. }
   rewrite ctors;cbn. eapply omap_all_false;[eassumption|]. intros;eapply canon_rec_without_strings;eassumption.
Qed.
Lemma canon_x_without_strings ds xs : canon_x ds = Some xs -> declarations_have_strings ds = false.
Proof.
 unfold canon_x,canon_x_at,canon_x_with.
 destruct (omap (canon_decl_at (heads_of ds) 0) ds) eqn:mapped;cbn;[|discriminate].
 intro checked. unfold declarations_have_strings.
 eapply omap_all_false;[exact mapped|]. intros;eapply canon_decl_without_strings;eassumption.
Qed.
