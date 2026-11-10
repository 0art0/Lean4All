(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast DefinitionHeights Loader.
Import ListNotations.
Definition height_leaf := nat.
Definition height_alias := height_leaf.
Definition height_wrapper (_ : nat) := height_alias.
MetaRocq Quote Recursively Definition quoted_height_wrapper := height_wrapper.
Fixpoint find_height (decls : Ast.Env.global_declarations) (kn : kername) : option nat :=
  match decls with
  | [] => None
  | (name,Ast.Env.ConstantDecl cb) :: tail =>
    if eqb name kn then Some cb.(Ast.Env.cst_height) else find_height tail kn
  | _ :: tail => find_height tail kn
  end.
Definition root_height (p : Ast.Env.program) :=
  match p.2 with
  | tConst kn _ => find_height p.1.(Ast.Env.declarations) kn
  | _ => None
  end.
Example recursive_quotation_computes_dependency_heights :
  root_height quoted_height_wrapper = Some 3.
Proof. vm_compute. reflexivity. Qed.
Example opaque_height_zero lookup : constant_definition_height lookup None = 0.
Proof. reflexivity. Qed.
Example independent_definition_height_one lookup :
  constant_definition_height lookup (Some (tSort Sort.type0)) = 1.
Proof. reflexivity. Qed.
Example annotations_contribute_to_height kn :
  constant_definition_height (fun _ => 4)
    (Some (tLambda {| binder_name := nAnon; binder_relevance := Relevant |}
       (tConst kn []) (tRel 0))) = 5.
Proof. reflexivity. Qed.
