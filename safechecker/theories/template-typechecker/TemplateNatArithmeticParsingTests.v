(* Distributed under the terms of the MIT license. *)
(** Operational controls: unrelated applications keep their arguments opaque.
    These facts make no environment typing claim. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import Kernames NatLit.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateNatArithmeticEvaluator.

Definition unrelated_head := Ast.tConst (MPfile [], "UnrelatedFunction") [].
Example unrelated_arithmetic_parse_stops_at_head (arguments : list Ast.term) :
 arithmetic_parse (Ast.tApp unrelated_head arguments) = None.
Proof. reflexivity. Qed.
Example unrelated_arithmetic_reify_stops_at_head (arguments : list Ast.term) :
 arithmetic_reify (Ast.tApp unrelated_head arguments) = None.
Proof. reflexivity. Qed.

Local Definition scalar_record : inductive :=
  {| inductive_mind := (MPfile [], "ScalarRecord"); inductive_ind := 0 |}.

Local Definition scalar_nat : inductive :=
  {| inductive_mind := (MPfile [], "ScalarNat"); inductive_ind := 0 |}.

Local Definition scalar_field : projection :=
  {| proj_ind := scalar_record; proj_npars := 1; proj_arg := 0 |}.

Example arithmetic_projected_scalar_skips_constructor_parameters :
  arithmetic_constructor_field scalar_field
    (Ast.tApp (Ast.tConstruct scalar_record 0 [])
      [Ast.tNat scalar_nat (NatLit.of_N 7%N); Ast.tNat scalar_nat (NatLit.of_N 5%N)])
  = Some (scalar_nat, NatLit.of_N 5%N).
Proof. reflexivity. Qed.

Example arithmetic_projected_scalar_declines_a_different_family :
  arithmetic_constructor_field scalar_field
    (Ast.tApp (Ast.tConstruct scalar_nat 0 [])
      [Ast.tNat scalar_nat (NatLit.of_N 7%N); Ast.tNat scalar_nat (NatLit.of_N 5%N)])
  = None.
Proof. reflexivity. Qed.
