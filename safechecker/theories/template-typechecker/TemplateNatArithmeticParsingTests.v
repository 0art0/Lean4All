(* Distributed under the terms of the MIT license. *)
(** Operational controls: unrelated applications keep their arguments opaque.
    These facts make no environment typing claim. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Kernames.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateNatArithmeticEvaluator.

Definition unrelated_head := Ast.tConst (MPfile [], "UnrelatedFunction") [].
Example unrelated_arithmetic_parse_stops_at_head (arguments : list Ast.term) :
 arithmetic_parse (Ast.tApp unrelated_head arguments) = None.
Proof. reflexivity. Qed.
Example unrelated_arithmetic_reify_stops_at_head (arguments : list Ast.term) :
 arithmetic_reify (Ast.tApp unrelated_head arguments) = None.
Proof. reflexivity. Qed.
