(* Distributed under the terms of the MIT license. *)
(** Erasure commutes with the syntactic operations used by direct reduction. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICInduction PCUICAstUtils.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Lemma template_lift_mkApps n k f args :
  Ast.lift n k (Ast.mkApps f args) =
  Ast.mkApps (Ast.lift n k f) (map (Ast.lift n k) args).
Proof.
  destruct args; [reflexivity|]. destruct f; cbn; try reflexivity.
  now rw map_app.
Qed.

Lemma template_subst_mkApps σ k f args :
  Ast.subst σ k (Ast.mkApps f args) =
  Ast.mkApps (Ast.subst σ k f) (map (Ast.subst σ k) args).
Proof.
  destruct args; [reflexivity|]. destruct f; cbn; try reflexivity.
  now rw map_app -AstUtils.mkApps_app.
Qed.

Lemma trans_lift t n k : trans (lift n k t) = Ast.lift n k (trans t).
Proof.
  induction t in n, k |- * using term_forall_list_ind;
    cbn [lift trans Ast.lift];
    try rw template_lift_mkApps;
    autorewrite with map; unfold test_def in *; cbn in *;
    solve_all; try easy;
    try (repeat progress (f_equal; solve_all)).
  - now rw IHt3 IHt4.
  - unfold Ast.map_predicate. cbn. repeat progress (f_equal; solve_all).
  - unfold Ast.map_branch. cbn. repeat progress (f_equal; solve_all).
  - unfold TemplateBasicAst.map_def. cbn. repeat progress (f_equal; solve_all).
  - unfold TemplateBasicAst.map_def. cbn. repeat progress (f_equal; solve_all).
  - destruct p as [tag value]. destruct value; cbn in *;
      autorewrite with map; solve_all; try easy;
      repeat progress (f_equal; solve_all).
Qed.

Lemma trans_subst t σ k :
  trans (subst σ k t) = Ast.subst (map trans σ) k (trans t).
Proof.
  induction t in σ, k |- * using term_forall_list_ind;
    cbn [subst trans Ast.subst];
    try rw template_subst_mkApps;
    autorewrite with map; unfold test_def in *; cbn in *;
    solve_all; try easy;
    try (repeat progress (f_equal; solve_all)).
  - destruct (Nat.leb k n); cbn; [|reflexivity].
    rw nth_error_map. destruct (nth_error σ (n-k)); cbn.
    + apply trans_lift.
    + reflexivity.
  - now rw IHt3 IHt4.
  - unfold Ast.map_predicate. cbn. repeat progress (f_equal; solve_all).
  - unfold Ast.map_branch. cbn. repeat progress (f_equal; solve_all).
  - unfold TemplateBasicAst.map_def. cbn. repeat progress (f_equal; solve_all).
  - unfold TemplateBasicAst.map_def. cbn. repeat progress (f_equal; solve_all).
  - destruct p as [tag value]. destruct value; cbn in *;
      autorewrite with map; solve_all; try easy;
      repeat progress (f_equal; solve_all).
Qed.

Lemma trans_surface_beta na sA sB A B na' sA' sB' A' B' body a :
  template_surface_step
    (trans (tApp na sA sB A B (tLambda na' sA' sB' A' B' body) a)) =
  Some (trans (subst0 [a] body)).
Proof. cbn [trans template_surface_step Ast.mkApps]. now rw trans_subst. Qed.

Lemma trans_surface_zeta na sA a A body B :
  template_surface_step (trans (tLetIn na sA a A body B)) =
  Some (trans (subst0 [a] body)).
Proof. cbn [trans template_surface_step]. now rw trans_subst. Qed.

Lemma template_subst_instance_mkApps u f args :
  subst_instance u (Ast.mkApps f args) =
  Ast.mkApps (subst_instance u f) (map (subst_instance u) args).
Proof.
  destruct args; [reflexivity|]. destruct f;
    cbn [Ast.mkApps subst_instance Ast.subst_instance_constr]; try reflexivity.
  now rw map_app.
Qed.

Lemma trans_subst_instance t u : trans (subst_instance u t) = subst_instance u (trans t).
Proof.
  induction t in u |- * using term_forall_list_ind;
    cbn [subst_instance PCUICAst.subst_instance_constr trans Ast.subst_instance_constr];
    try rw template_subst_instance_mkApps;
    autorewrite with map; unfold test_def in *; cbn in *;
    solve_all; try easy;
    try (repeat progress (f_equal; solve_all)).
  - now rw IHt3 IHt4.
  - unfold Ast.map_predicate. cbn. repeat progress (f_equal; solve_all).
  - unfold Ast.map_branch. cbn. repeat progress (f_equal; solve_all).
  - unfold TemplateBasicAst.map_def. cbn. repeat progress (f_equal; solve_all).
  - unfold TemplateBasicAst.map_def. cbn. repeat progress (f_equal; solve_all).
  - destruct p as [tag value]. destruct value; cbn in *;
      autorewrite with map; solve_all; try easy;
      repeat progress (f_equal; solve_all).
Qed.
