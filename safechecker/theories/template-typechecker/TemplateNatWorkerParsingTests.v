(* Distributed under the terms of the MIT license. *)
(** Parsing controls only. Recognizing a name never establishes its equations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Common Require NatLit.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateNatWorkerEvaluator.
Definition parsing_nat := mkInd (MPfile ["LeanDirect"],"[""Nat""]@0") 0.
Definition parsing_value := Ast.tNat parsing_nat (NatLit.of_N 3).
Definition parsing_division := Ast.mkApps
 (Ast.tConst (MPfile ["LeanDirect"],"[""HDiv"",""hDiv""]@0") [Universe.make LevelExpr.type1])
 [Ast.tInd parsing_nat [];Ast.tInd parsing_nat [];Ast.tInd parsing_nat [];
  Ast.tConst (MPfile ["LeanDirect"],"untrusted-instance") [];parsing_value;parsing_value].
Example division_interface_is_a_candidate :
 match arithmetic_worker_reify parsing_division with
 | Some (worker_quotient true _ _ _) => true | _ => false end = true.
Proof. vm_compute;reflexivity. Qed.
Example unrelated_worker_head_ignores_arguments arguments :
 arithmetic_worker_parse (Ast.tApp (Ast.tConst (MPfile [],"unrelated") []) arguments) = None.
Proof.
  destruct arguments as [|first [|middle [|last [|extra rest]]]]; try reflexivity.
  all: destruct middle; reflexivity.
Qed.
