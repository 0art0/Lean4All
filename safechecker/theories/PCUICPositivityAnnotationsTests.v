(* Distributed under the terms of the MIT license. *)
(** Positivity transport with recursive local definitions and rebuilt indices. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SafeChecker Require Import  PCUICPositivityCheckTests
  PCUICPositivityAnnotations  .
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Module RecursiveDefinition.
Definition source_value := tProd test_anon Sort.type0 Sort.type0
  (tSort Sort.type0) test_self.
Definition target_value := tProd test_anon Sort.type1 Sort.type1
  (tSort Sort.type0) test_self.
Definition source := tLetIn test_anon Sort.type1 source_value (tSort Sort.type0)
  (tProd test_anon Sort.type0 Sort.type0 (tRel 0) test_self) (tSort Sort.type0).
Definition target := tLetIn test_anon Sort.type0 target_value (tSort Sort.type0)
  (tProd test_anon Sort.type1 Sort.type1 (tRel 0) test_self) test_self.
End RecursiveDefinition.

Module RecoveredIndices.
Definition source_index := tApp test_anon Sort.type0 Sort.type0
  (tSort Sort.type0) (tSort Sort.type0) (tRel 0) (tRel 1).
Definition target_index := tApp test_anon Sort.type1 Sort.type1
  test_self test_self (tRel 0) (tRel 1).
Definition source := tProd test_anon Sort.type0 Sort.type0 (tSort Sort.type0)
  (tProd test_anon Sort.type0 Sort.type0 (tSort Sort.type0)
    (tInd (mkInd test_kn 0) (abstract_ind_instance test_mdecl) [source_index])).
Definition target := tProd test_anon Sort.type1 Sort.type1 (tSort Sort.type0)
  (tProd test_anon Sort.type1 Sort.type1 (tSort Sort.type0)
    (tInd (mkInd test_kn 0) (abstract_ind_instance test_mdecl) [target_index])).
End RecoveredIndices.
