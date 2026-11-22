(* Distributed under the terms of the MIT license. *)
(** Representation observations only; the regression checker validates actual
    generated declarations and byte certificates independently. *)
From MetaRocq.Export Require Import LeanStringBridge LeanQuotient LeanTranslate.
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Common Require Import Universes BasicAst.
From MetaRocq.Template Require Import Ast.
From Stdlib Require Import List NArith.
Import ListNotations.
Local Open Scope bs_scope.
Definition block_list := mkInd (MPfile [],"List") 0.
Definition block_element := tConst (MPfile [],"Element") [].
Definition block_value := tConst (MPfile [],"value") [].
Definition block_key n := (MPfile ["Blocks";"payload"],string_of_N n).
Definition block_build values := primitive_string_list_blocks "Blocks" "payload"
 st_init block_list [] block_element 0 values.
Definition block_cons value tail := Ast.mkApps (tConstruct block_list 1 [])
 [block_element;value;tail].
Definition block_nil := Ast.mkApps (tConstruct block_list 0 []) [block_element].
Example empty_blocks : block_build [] = (block_nil,st_init).
Proof. reflexivity. Qed.
Example root_is_small : fst (block_build (repeat block_value 33)) = tConst (block_key 0) [].
Proof. vm_compute. reflexivity. Qed.
Example emitted_dependency_order :
 map fst (st_decls (snd (block_build (repeat block_value 33)))) =
 [block_key 0;block_key 16;block_key 32].
Proof. vm_compute. reflexivity. Qed.
Example before_block_boundary :
 map fst (st_decls (snd (block_build (repeat block_value 15)))) = [block_key 0].
Proof. vm_compute. reflexivity. Qed.
Example exact_block_boundary :
 map fst (st_decls (snd (block_build (repeat block_value 16)))) = [block_key 0].
Proof. vm_compute. reflexivity. Qed.
Example after_block_boundary :
 map fst (st_decls (snd (block_build (repeat block_value 17)))) = [block_key 0;block_key 16].
Proof. vm_compute. reflexivity. Qed.
Example actual_tail_is_retained :
 match KernameMap.find (block_key 32) (st_globals (snd (block_build (repeat block_value 33)))) with
 | Some (Env.ConstantDecl cb) => cb.(Env.cst_body)
 | _ => None
 end = Some (block_cons block_value block_nil).
Proof. vm_compute. reflexivity. Qed.
Example actual_root_is_retained :
 match KernameMap.find (block_key 0) (st_globals (snd (block_build (repeat block_value 33)))) with
 | Some (Env.ConstantDecl cb) => cb.(Env.cst_body)
 | _ => None
 end = Some (fold_right block_cons (tConst (block_key 16) []) (repeat block_value 16)).
Proof. vm_compute. reflexivity. Qed.
