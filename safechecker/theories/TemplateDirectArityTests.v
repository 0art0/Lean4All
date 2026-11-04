(* Distributed under the terms of the MIT license. *)
(** Direct arities: mutual bodies, dependent telescopes, and early rejection. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplateVariance.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateDirectCheck TemplateDirectCheckCasts
  TemplateDirectDeclarationCheck TemplateDirectEnvCheck TemplateDirectDeclarationTests
  TemplateConstructorReadback TemplateStagedEnvironment TemplateDirectArityCheck.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.

Definition arity_test_body (params : Ast.Env.context) indices s rel ty : Ast.Env.one_inductive_body :=
  {| Ast.Env.ind_name := "arity"; Ast.Env.ind_indices := indices;
     Ast.Env.ind_sort := s; Ast.Env.ind_type := ty;
     Ast.Env.ind_kelim := IntoAny; Ast.Env.ind_ctors := []; Ast.Env.ind_projs := [];
     Ast.Env.ind_relevance := rel |}.
Definition arity_test_canonical params indices := arity_test_body params indices Sort.type0 Relevant
  (template_products params (template_products indices declaration_test_type)).
Definition arity_test_block params npars bodies : Ast.Env.mutual_inductive_body :=
  {| Ast.Env.ind_finite := Finite; Ast.Env.ind_npars := npars; Ast.Env.ind_npars_rec := npars;
     Ast.Env.ind_params := params; Ast.Env.ind_bodies := bodies;
     Ast.Env.ind_universes := Monomorphic_ctx; Ast.Env.ind_variance := None |}.
Definition arity_test_run := direct_arities [] (template_constraint_universes UnivConstraintSet.empty)
  declaration_test_sort declaration_test_instance (fun _ _ _ => false)
  (declaration_test_kn "arity") declaration_test_univs.
Definition arity_test_param := [Ast.Env.vass declaration_test_name declaration_test_type].
Definition arity_test_index := [Ast.Env.vass declaration_test_name (Ast.tRel 0)].
Definition arity_test_let := [Ast.Env.vdef declaration_test_name (Ast.tRel 0) declaration_test_type].

Ltac arity_test_exec :=
  cbv beta iota zeta delta [arity_test_run direct_arities direct_arities_with_universe_check is_left direct_arity_bodies direct_arity_body
    arity_test_block arity_test_body arity_test_canonical arity_test_param arity_test_index arity_test_let
    direct_context_assumptions template_assumptions direct_freshb forallb
    Ast.Env.ind_params Ast.Env.ind_indices Ast.Env.ind_type Ast.Env.ind_sort
    Ast.Env.ind_relevance Ast.Env.ind_bodies Ast.Env.ind_universes Ast.Env.ind_npars
    template_products TemplateBasicAst.decl_body TemplateBasicAst.decl_type
    template_variance_universes_ok Ast.Env.ind_variance andb
    TemplateBasicAst.decl_name Ast.Env.vass Ast.Env.vdef List.fold_left List.rev List.app];
  declaration_test_exec.

Example arity_empty_block :
  arity_test_run (arity_test_block [] 0 []) ↦
    Some (completed_mutual_signature (arity_test_block [] 0 [])).
Proof. arity_test_exec. Qed.

Example arity_two_mutual_bodies :
  let raw := arity_test_block [] 0 [arity_test_canonical [] []; arity_test_canonical [] []] in
  arity_test_run raw ↦ Some (completed_mutual_signature raw).
Proof. cbn zeta. arity_test_exec. Qed.

Example arity_dependent_index :
  let raw := arity_test_block arity_test_param 1 [arity_test_canonical arity_test_param arity_test_index] in
  arity_test_run raw ↦ Some (completed_mutual_signature raw).
Proof. cbn zeta. arity_test_exec. Qed.

Example arity_parameter_let_counts_only_assumptions :
  let params := arity_test_let ++ arity_test_param in
  let raw := arity_test_block params 1 [arity_test_canonical params arity_test_index] in
  arity_test_run raw ↦ Some (completed_mutual_signature raw).
Proof. cbn zeta. arity_test_exec. Qed.

Example arity_index_let_is_preserved :
  let raw := arity_test_block arity_test_param 1 [arity_test_canonical arity_test_param arity_test_let] in
  arity_test_run raw ↦ Some (completed_mutual_signature raw).
Proof. cbn zeta. arity_test_exec. Qed.

Example arity_rejects_bad_parameter_count :
  arity_test_run (arity_test_block arity_test_param 0 [arity_test_canonical arity_test_param []]) ↦ None.
Proof. arity_test_exec. Qed.

Example arity_rejects_let_counted_as_parameter :
  let params := arity_test_let ++ arity_test_param in
  arity_test_run (arity_test_block params 2 [arity_test_canonical params []]) ↦ None.
Proof. cbn zeta. arity_test_exec. Qed.

Example arity_rejects_bad_stored_type :
  arity_test_run (arity_test_block [] 0
    [arity_test_body [] [] Sort.type0 Relevant (Ast.tRel 0)]) ↦ None.
Proof. arity_test_exec. Qed.

Example arity_rejects_bad_relevance :
  arity_test_run (arity_test_block [] 0
    [arity_test_body [] [] Sort.type0 Irrelevant declaration_test_type]) ↦ None.
Proof. arity_test_exec. Qed.

Example arity_rejects_unbound_index :
  arity_test_run (arity_test_block [] 0 [arity_test_canonical [] arity_test_index]) ↦ None.
Proof. arity_test_exec. Qed.

Example arity_checks_later_mutual_bodies :
  arity_test_run (arity_test_block [] 0
    [arity_test_canonical [] []; arity_test_canonical [] arity_test_index]) ↦ None.
Proof. arity_test_exec. Qed.

Example arity_rejects_unbound_parameter :
  arity_test_run (arity_test_block arity_test_index 1 [arity_test_canonical arity_test_index []]) ↦ None.
Proof. arity_test_exec. Qed.

Example arity_rejects_undeclared_sort :
  let s := Sort.sType (Universe.make (Level.level "missing", 0)) in
  arity_test_run (arity_test_block [] 0 [arity_test_body [] [] s Relevant (Ast.tSort s)]) ↦ None.
Proof. cbn zeta. arity_test_exec. Qed.

Example arity_rejects_duplicate_before_checking_raw raw :
  direct_arities [(declaration_test_kn "arity", Ast.Env.InductiveDecl raw)]
    (template_constraint_universes UnivConstraintSet.empty) declaration_test_sort declaration_test_instance
    (fun _ _ _ => false) (declaration_test_kn "arity") declaration_test_univs raw ↦ None.
Proof. unfold direct_arities, direct_arities_with_universe_check. cbn [direct_freshb forallb].
  replace (eqb (declaration_test_kn "arity") (declaration_test_kn "arity")) with true by reflexivity.
  apply hasdef_ret.
Qed.

Definition arity_test_cast_params :=
  [Ast.Env.vass declaration_test_name
    (Ast.tCast declaration_test_type Cast (Ast.tSort (Sort.super Sort.type0)))].
Example arity_checks_and_removes_parameter_cast :
  arity_test_run (arity_test_block arity_test_cast_params 1
    [arity_test_canonical arity_test_cast_params arity_test_index]) ↦
  Some (completed_mutual_signature (arity_test_block arity_test_param 1
    [arity_test_canonical arity_test_param arity_test_index])).
Proof. unfold arity_test_cast_params. arity_test_exec. Qed.

Example arity_checks_and_removes_index_cast :
  let indices := [Ast.Env.vass declaration_test_name
    (Ast.tCast (Ast.tRel 0) Cast declaration_test_type)] in
  arity_test_run (arity_test_block arity_test_param 1
    [arity_test_canonical arity_test_param indices]) ↦
  Some (completed_mutual_signature (arity_test_block arity_test_param 1
    [arity_test_canonical arity_test_param arity_test_index])).
Proof. cbn zeta. arity_test_exec. Qed.

Example arity_rejects_invalid_parameter_cast :
  let params := [Ast.Env.vass declaration_test_name
    (Ast.tCast declaration_test_type Cast (Ast.tSort Sort.sProp))] in
  arity_test_run (arity_test_block params 1 [arity_test_canonical params []]) ↦ None.
Proof. cbn zeta. arity_test_exec. Qed.
