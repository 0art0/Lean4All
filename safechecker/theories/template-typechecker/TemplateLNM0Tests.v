(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List Arith Lia BinPos.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import
  TemplateLNSyntax TemplateLNScopes TemplateLNClosing TemplateLNBeta.
Import ListNotations.
Import TemplateLN TemplateLNScopes TemplateLNClosing TemplateLNBeta.

Definition ln_m0_name : aname := mkBindAnn nAnon Relevant.
Definition ln_m0_type := sort Sort.type1.
Definition ln_m0_rho : closing := fun x => Pos.to_nat x - 1.

Example free_names_are_locally_closed : locally_closed (fvar 1%positive).
Proof. exact I. Qed.

Example bound_indices_remain_scoped_under_lambda :
  loose_range (lam ln_m0_name ln_m0_type (app (bvar 0) [fvar 2%positive])) = 0.
Proof. reflexivity. Qed.

Example loose_outer_index_is_not_hidden :
  loose_range (lam ln_m0_name ln_m0_type (bvar 2)) = 2.
Proof. reflexivity. Qed.

Example substitution_does_not_capture_free_argument :
  instantiate [fvar 1%positive] (lam ln_m0_name ln_m0_type (bvar 1)) =
  lam ln_m0_name ln_m0_type (fvar 1%positive).
Proof. reflexivity. Qed.

Example closing_free_argument_accounts_for_new_binder :
  close ln_m0_rho
    (instantiate [fvar 1%positive] (lam ln_m0_name ln_m0_type (bvar 1))) =
  Ast.tLambda ln_m0_name (Ast.tSort Sort.type1) (Ast.tRel 1).
Proof. reflexivity. Qed.

Example outermost_spine_arguments_have_the_right_order :
  instantiate_spine [fvar 1%positive; fvar 2%positive]
    (app (bvar 1) [bvar 0]) = app (fvar 1%positive) [fvar 2%positive].
Proof. reflexivity. Qed.

Example parallel_substitution_removes_the_whole_binder_prefix :
  instantiate [fvar 1%positive; fvar 2%positive] (bvar 3) = bvar 1.
Proof. reflexivity. Qed.

Example substitution_preserves_inner_binders :
  instantiate_at 2 [fvar 1%positive; fvar 2%positive] (bvar 1) = bvar 1.
Proof. reflexivity. Qed.

Example abstraction_counts_binders_and_distinguishes_names :
  abstract_at 1%positive 0
    (lam ln_m0_name ln_m0_type (app (fvar 1%positive) [fvar 2%positive; bvar 0])) =
  lam ln_m0_name ln_m0_type (app (bvar 1) [fvar 2%positive; bvar 0]).
Proof. reflexivity. Qed.

Example closing_canonicalizes_nested_spines :
  close ln_m0_rho (app (app (fvar 1%positive) [fvar 2%positive]) [fvar 3%positive]) =
  Ast.tApp (Ast.tRel 0) [Ast.tRel 1; Ast.tRel 2].
Proof. reflexivity. Qed.

Example let_bound_value_does_not_see_its_own_binder :
  abstract_at 1%positive 0
    (letin ln_m0_name (fvar 1%positive) ln_m0_type (fvar 1%positive)) =
  letin ln_m0_name (bvar 0) ln_m0_type (bvar 1).
Proof. reflexivity. Qed.

Example no_substitution_inside_an_irrelevant_sort values k :
  instantiate_at k values (sort Sort.sSProp) = sort Sort.sSProp.
Proof. reflexivity. Qed.

(** Negative test: dropping local closure would permit capture. The theorem
    cannot be generalized to such values; this is not a supported call. *)
Example locally_closed_value_premise_is_necessary :
  close ln_m0_rho (instantiate [bvar 0] (lam ln_m0_name ln_m0_type (bvar 1))) <>
  Ast.subst [Ast.tRel 0] 0
    (close_at 1 ln_m0_rho (lam ln_m0_name ln_m0_type (bvar 1))).
Proof. discriminate. Qed.

Example opening_fresh_and_closing_recovers_the_body :
  close_at 0 (extend 2%positive ln_m0_rho)
    (instantiate_at 0 [fvar 2%positive] (app (bvar 0) [fvar 1%positive])) =
  close_at 1 ln_m0_rho (app (bvar 0) [fvar 1%positive]).
Proof. apply close_open_fresh; cbn; repeat split; try lia; discriminate. Qed.

Example fresh_name_premise_is_necessary :
  close_at 0 (extend 1%positive ln_m0_rho)
    (instantiate_at 0 [fvar 1%positive] (fvar 1%positive)) <>
  close_at 1 ln_m0_rho (fvar 1%positive).
Proof. discriminate. Qed.

Example actual_two_argument_beta_spine_corresponds :
  TemplateBetaSpine.beta_spine (close ln_m0_rho (fvar 1%positive)) []
    (close_at 1 ln_m0_rho
      (lambdas [(ln_m0_name, ln_m0_type)] (app (bvar 1) [bvar 0])))
    [close ln_m0_rho (fvar 2%positive)] =
  close ln_m0_rho
    (instantiate_spine [fvar 1%positive; fvar 2%positive] (app (bvar 1) [bvar 0])).
Proof.
  apply (close_beta_spine [(ln_m0_name, ln_m0_type)] (app (bvar 1) [bvar 0])
    (fvar 1%positive) [fvar 2%positive] ln_m0_rho); [reflexivity|].
  repeat constructor.
Qed.

Example beta_and_zeta_share_the_reference_substitution :
  close ln_m0_rho (instantiate [fvar 2%positive] (app (bvar 0) [fvar 1%positive])) =
  TemplateSyntaxSharing.shared_subst [close ln_m0_rho (fvar 2%positive)] 0
    (close_at 1 ln_m0_rho (app (bvar 0) [fvar 1%positive])).
Proof. apply close_zeta. exact I. Qed.
