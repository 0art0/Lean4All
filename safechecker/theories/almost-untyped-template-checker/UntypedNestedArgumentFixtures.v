(* Distributed under the terms of the MIT license. *)
(** The malformed environment isolates oracle routing. The separate valid
    environment uses ordinary constant functions with the same declared types. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast.
Import ListNotations.
Local Open Scope string_scope.
Module NestedArgumentFixture.
Definition na := mkBindAnn nAnon Relevant.
Definition kn name : kername := (MPfile [], name).
Definition constant name := tConst (kn name) [].
Definition value := tSort Sort.type0.
Definition universe := tSort (Sort.super Sort.type0).
Definition alias := constant "nested_alias".
Definition f := constant "nested_f".
Definition h := constant "nested_h".
Definition k := constant "nested_k".
Definition dependent_h := constant "nested_dependent_h".
Definition callback := tProd na value universe.
Definition dependent_callback := tProd na universe (tProd na (tRel 0) universe).
Definition inner argument := tApp f [argument].
Definition lambda argument := tLambda na value (inner argument).
Definition outer argument := tApp h [lambda argument].
Definition deeper argument := tApp h [tLambda na value (tApp k [lambda argument])].
Definition dependent argument := tApp dependent_h
 [tLambda na universe (tLambda na (tRel 0) (inner argument))].
Definition dependent_value := tRel 1.
Definition dependent_alias := tLetIn na (tRel 1) universe (tRel 0).
Definition different_value := tProd na value value.
Definition declaration height ty body universes : Env.global_decl := Env.ConstantDecl
 {| Env.cst_type := ty; Env.cst_body := Some body; Env.cst_universes := universes;
    Env.cst_relevance := Relevant; Env.cst_quot := None; Env.cst_height := height; Env.cst_abbrev := false; Env.cst_opaque := false  |}.
Definition environment universes fbody hbody kbody dependent_body : Env.global_declarations :=
 [(kn "nested_alias", declaration 1 universe value Monomorphic_ctx);
  (kn "nested_f", declaration 0 (tProd na universe universe) fbody universes);
  (kn "nested_h", declaration 0 (tProd na callback universe) hbody universes);
  (kn "nested_k", declaration 0 (tProd na callback universe) kbody universes);
  (kn "nested_dependent_h", declaration 0 (tProd na dependent_callback universe) dependent_body universes)].
(** These absent bodies make eager fallback observable. No source-typing claim
    is made for this environment. *)
Definition routing_environment := environment Monomorphic_ctx
 (constant "absent_f") (constant "absent_h") (constant "absent_k") (constant "absent_dependent_h").
Definition valid_environment := environment Monomorphic_ctx
 (tLambda na universe value) (tLambda na callback value)
 (tLambda na callback value) (tLambda na dependent_callback value).
Definition polymorphic_environment := environment
 (Polymorphic_ctx ([nAnon],UnivConstraintSet.empty))
 (constant "absent_f") (constant "absent_h") (constant "absent_k") (constant "absent_dependent_h").
Definition instance0 := [Universe.make LevelExpr.set].
Definition instance1 := [Universe.make LevelExpr.type1].
Definition universe_outer instance argument :=
 tApp (tConst (kn "nested_h") instance)
 [tLambda na value (tApp (tConst (kn "nested_f") instance0) [argument])].
Definition negative_environment : Env.global_declarations :=
 [(kn "nested_f",declaration 0 (tProd na universe universe) (tLambda na universe (tRel 0)) Monomorphic_ctx);
  (kn "nested_h",declaration 0 (tProd na callback callback) (tLambda na callback (tRel 0)) Monomorphic_ctx)].
End NestedArgumentFixture.
