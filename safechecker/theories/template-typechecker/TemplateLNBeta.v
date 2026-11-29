(* Distributed under the terms of the MIT license. *)
(** Exact computational correspondence with the existing beta-spine helper.
    This is independent of checker acceptance and its metatheoretic premises. *)
From Stdlib Require Import List Arith Lia.
From MetaRocq.Common Require Import BasicAst.
From MetaRocq.Template Require Import Ast TemplateSyntaxSharing.
From MetaRocq.SafeChecker Require Import
  TemplateBetaSpine TemplateLNSyntax TemplateLNClosing.
Import ListNotations.

Module TemplateLNBeta.
Import TemplateLN TemplateLNClosing.

Fixpoint lambdas (binders : list (aname * term)) (body : term) : term :=
  match binders with
  | [] => body
  | (na, A) :: rest => lam na A (lambdas rest body)
  end.

(** An accumulator lemma includes every consumed argument, with the same
    newest-first order as the reference helper. No opaque native operation is
    used to establish equality. *)
Lemma beta_spine_close_acc binders : forall args newest older depth body rho,
  length binders = length args ->
  TemplateBetaSpine.beta_spine (close rho newest) (map (close rho) older)
    (close_at depth rho (lambdas binders body)) (map (close rho) args) =
  Ast.subst (map (close rho) (rev args ++ newest :: older)) 0
    (close_at (depth + length binders) rho body).
Proof.
  induction binders as [|[na A] binders IH];
    intros args newest older depth body rho lengths; destruct args as [|a args];
    cbn [length] in lengths; try discriminate.
  - cbn [lambdas map rev List.app TemplateBetaSpine.beta_spine].
    rewrite shared_subst_exact, Nat.add_0_r. reflexivity.
  - cbn [lambdas close_at map TemplateBetaSpine.beta_spine].
    rewrite shared_subst_exact, close_subst_empty.
    change (TemplateBetaSpine.beta_spine (close rho a)
      (map (close rho) (newest :: older))
      (close_at (S depth) rho (lambdas binders body))
      (map (close rho) args) =
      Ast.subst (map (close rho) (rev (a :: args) ++ newest :: older)) 0
        (close_at (depth + S (length binders)) rho body)).
    rewrite IH by lia.
    cbn [rev length]. rewrite <- app_assoc. cbn [List.app].
    replace (S depth + length binders) with (depth + S (length binders)) by lia.
    reflexivity.
Qed.

(** After exposing the first lambda, consuming the remaining spine agrees
    exactly with one locally nameless bulk instantiation. Values may contain
    free names, but must have no loose bound indices. *)
Theorem close_beta_spine binders body first rest rho :
  length binders = length rest ->
  Forall locally_closed (first :: rest) ->
  TemplateBetaSpine.beta_spine (close rho first) []
    (close_at 1 rho (lambdas binders body)) (map (close rho) rest) =
  close rho (instantiate_spine (first :: rest) body).
Proof.
  intros lengths closed.
  change ([] : list Ast.term) with (map (close rho) []).
  rewrite beta_spine_close_acc by assumption.
  rewrite close_instantiate_spine by assumption.
  cbn [rev length]. rewrite map_app, map_rev. cbn [map].
  f_equal. f_equal. lia.
Qed.

(** Zeta uses the same single-substitution boundary as a one-argument beta. *)
Corollary close_zeta body value rho : locally_closed value ->
  close rho (instantiate [value] body) =
  TemplateSyntaxSharing.shared_subst [close rho value] 0 (close_at 1 rho body).
Proof. intro closed. rewrite shared_subst_exact. now apply close_single_substitution. Qed.

End TemplateLNBeta.
