(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import NestedPositivityExpansion NestedGenericActiveRefinementTests NestedGenericActiveRefinement
 NestedHeadTranslation NestedHeadCaptureSupport NestedExpansionNumbering NestedNumberedCompilation
 NestedActiveCompilation.
Set Default Goal Selector "!".
Definition active_emitted_name := active_test_name "Target".
Definition active_emitted_head := mkInd active_emitted_name 1.
Definition active_emission_bindings : nested_head_bindings :=
 [((active_test_marker,[]),{|nht_inductive:=active_emitted_head; nht_instance:=[]; nht_prefix:=[tRel 0]|})].
Definition active_emit f :=
 match nested_number_field f [((active_test_marker,[]),3)] 9 with
 | Some (numbered;_) => nested_compile_numbered_field active_emitted_name [] 1 [] active_emission_bindings numbered
 | None => None end.
Example refined_prefix_lifted : active_emit (refine_active_closed active_test_heads active_test_positive) =
 Some (tProd active_test_binder Sort.type0 Sort.type0 (tRel 0) (tInd active_emitted_head [] [tRel 1])).
Proof. reflexivity. Qed.
Example refined_emission_unchanged :
 active_emit (refine_active_closed active_test_heads active_test_positive) = active_emit (nef_closed active_test_positive).
Proof. reflexivity. Qed.
Example negative_emission_unchanged :
 active_emit (refine_active_closed active_test_heads active_test_negative) = active_emit (nef_closed active_test_negative).
Proof. reflexivity. Qed.
Example nested_active_emission :
 active_emit (refine_active_closed active_test_heads active_test_nested) =
 Some (tInd active_test_box [] [tInd active_emitted_head [] [tRel 0]]).
Proof. reflexivity. Qed.
Definition nested_active_bare_emit :=
 match nested_number_field (refine_active_closed active_test_heads active_test_nested)
   [((active_test_marker,[]),3)] 9 with
 | Some (numbered;_) => nested_compile_numbered_field active_emitted_name [] 1 []
   [((active_test_marker,[]),{|nht_inductive:=active_emitted_head; nht_instance:=[]; nht_prefix:=[]|})] numbered
 | None => None end.
Example nested_active_bare_emission : nested_active_bare_emit =
 Some (tInd active_test_box [] [tInd active_emitted_head [] []]).
Proof. reflexivity. Qed.
