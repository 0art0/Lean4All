(* Distributed under the terms of the MIT license. *)
(** End-to-end witness of the nonuniform-opening defect. These definitions
    build complete raw environments and use the public partial API; the native
    regression requires rejection of the unsafe extension and acceptance of
    a safe container whose nonuniform data parameter changes recursively.
    The associated constructor/case diagonal contradiction is proved in
    [TemplateNestedNonuniformCounterexample]. No recursive term blocks or
    proof-body computations occur in this fixture. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateNestedKernelTests TemplateDirectArityTests TemplateDirectDeclarationTests TemplateDirectInductiveTests TemplateNestedPositivityChecker TemplateNestedPositivityTypedChecker TemplateNestedPositivityTypedGeneric.
(** Upstream records the uniform prefix in [ind_npars_rec]; only the first
    parameter of each container below is uniform. *)
Definition nested_nonuniform_record_prefix (rec : nat) (b : Ast.Env.mutual_inductive_body) :=
 {| Ast.Env.ind_finite := b.(Ast.Env.ind_finite); Ast.Env.ind_npars := b.(Ast.Env.ind_npars);
    Ast.Env.ind_npars_rec := rec; Ast.Env.ind_params := b.(Ast.Env.ind_params);
    Ast.Env.ind_bodies := b.(Ast.Env.ind_bodies); Ast.Env.ind_universes := b.(Ast.Env.ind_universes);
    Ast.Env.ind_variance := b.(Ast.Env.ind_variance) |}.
Definition nested_nonuniform_bool_kn := declaration_test_kn "nested_nonuniform_bool".
Definition nested_nonuniform_shift_kn := declaration_test_kn "nested_nonuniform_shift".
Definition nested_nonuniform_bad_kn := declaration_test_kn "nested_nonuniform_bad".
Definition nested_nonuniform_bool := Ast.tInd (mkInd nested_nonuniform_bool_kn 0) [].
Definition nested_nonuniform_shift A F := Ast.mkApps (Ast.tInd (mkInd nested_nonuniform_shift_kn 0) []) [A;F].
Definition nested_nonuniform_neg := Ast.tLambda declaration_test_name (Ast.tSort Sort.type0)
 (Ast.tProd declaration_test_name (Ast.tRel 0) nested_nonuniform_bool).
Definition nested_nonuniform_id := Ast.tLambda declaration_test_name (Ast.tSort Sort.type0) (Ast.tRel 0).
Definition nested_nonuniform_params :=
 [Ast.Env.vass declaration_test_name (Ast.tProd declaration_test_name (Ast.tSort Sort.type0) (Ast.tSort Sort.type0));
  Ast.Env.vass declaration_test_name (Ast.tSort Sort.type0)].
Definition nested_nonuniform_bool_block := arity_test_block [] 0
 [nested_env_body [] [nested_env_ctor nested_nonuniform_bool_kn 1 0 [] []; nested_env_ctor nested_nonuniform_bool_kn 1 0 [] []]].
Definition nested_nonuniform_shift_block := nested_nonuniform_record_prefix 1 (arity_test_block nested_nonuniform_params 2
 [nested_env_body nested_nonuniform_params
  [nested_env_ctor nested_nonuniform_shift_kn 1 0 nested_nonuniform_params [];
   nested_env_ctor nested_nonuniform_shift_kn 1 0 nested_nonuniform_params
    [Ast.Env.vass declaration_test_name (nested_nonuniform_shift (Ast.tRel 2) nested_nonuniform_neg);
     Ast.Env.vass declaration_test_name (Ast.mkApps (Ast.tRel 0) [Ast.tRel 1])]]]).
Definition nested_nonuniform_prefix := [(nested_nonuniform_shift_kn,Ast.Env.InductiveDecl nested_nonuniform_shift_block);
 (nested_nonuniform_bool_kn,Ast.Env.InductiveDecl nested_nonuniform_bool_block)].
Definition nested_nonuniform_bad_block := arity_test_block [] 0 [nested_env_body []
 [nested_env_ctor nested_nonuniform_bad_kn 1 0 [] [Ast.Env.vass declaration_test_name
  (nested_nonuniform_shift (Ast.tInd (mkInd nested_nonuniform_bad_kn 0) []) nested_nonuniform_id)]]].
Definition nested_nonuniform_good := inductive_test_environment nested_nonuniform_prefix.
Definition nested_nonuniform_bad := inductive_test_environment ((nested_nonuniform_bad_kn,Ast.Env.InductiveDecl nested_nonuniform_bad_block)::nested_nonuniform_prefix).

(** The (typed) generic policy checks F before substituting its chosen actual value. *)
Definition nested_nonuniform_generic := template_nested_typed_generic
 nested_nonuniform_prefix
 {| nested_global_constraints := UnivConstraintSet.empty;
    nested_retroknowledge := MetaRocq.Common.Environment.Retroknowledge.empty |}
 nested_nonuniform_bad_kn [] [0]
 (nt_argument [] None [] 0
   (nested_nonuniform_shift (Ast.tInd (mkInd nested_nonuniform_bad_kn 0) []) nested_nonuniform_id)).

(** Safe changing parameters must remain usable, not just be banned. *)
Definition nested_nonuniform_safe_kn := declaration_test_kn "nested_nonuniform_safe".
Definition nested_nonuniform_tree_kn := declaration_test_kn "nested_nonuniform_tree".
Definition nested_nonuniform_safe_params :=
 [Ast.Env.vass declaration_test_name (Ast.tSort Sort.type0);
  Ast.Env.vass declaration_test_name (Ast.tSort Sort.type0)].
Definition nested_nonuniform_safe A B :=
 Ast.mkApps (Ast.tInd (mkInd nested_nonuniform_safe_kn 0) []) [A; B].
Definition nested_nonuniform_safe_block := nested_nonuniform_record_prefix 1 (arity_test_block nested_nonuniform_safe_params 2
 [nested_env_body nested_nonuniform_safe_params
  [nested_env_ctor nested_nonuniform_safe_kn 1 0 nested_nonuniform_safe_params [];
   nested_env_ctor nested_nonuniform_safe_kn 1 0 nested_nonuniform_safe_params
    [Ast.Env.vass declaration_test_name (nested_nonuniform_safe (Ast.tRel 2) nested_nonuniform_bool);
     Ast.Env.vass declaration_test_name (Ast.tRel 1)]]]).
Definition nested_nonuniform_tree_block := arity_test_block [] 0 [nested_env_body []
 [nested_env_ctor nested_nonuniform_tree_kn 1 0 [] [Ast.Env.vass declaration_test_name
  (nested_nonuniform_safe (Ast.tInd (mkInd nested_nonuniform_tree_kn 0) []) nested_nonuniform_bool)]]].
Definition nested_nonuniform_safe_environment := inductive_test_environment
 [(nested_nonuniform_tree_kn, Ast.Env.InductiveDecl nested_nonuniform_tree_block);
  (nested_nonuniform_safe_kn, Ast.Env.InductiveDecl nested_nonuniform_safe_block);
  (nested_nonuniform_bool_kn, Ast.Env.InductiveDecl nested_nonuniform_bool_block)].

(** Rebase note (2026-11-06): the upstream public kernel accepts
    [nested_nonuniform_bad] (the actual nonuniform argument is substituted
    when the container is opened; see [TemplateNestedNonuniformCounterexample]).
    The branch's former filtered public kernel rejected it with the generic
    environment policy below, which is kept as a separate check. *)
Definition nested_nonuniform_bad_generic_environment := nested_typed_generic_environment nested_nonuniform_bad.
Definition nested_nonuniform_good_generic_environment := nested_typed_generic_environment nested_nonuniform_good.
Definition nested_nonuniform_safe_generic_environment := nested_typed_generic_environment nested_nonuniform_safe_environment.
