(* Distributed under the terms of the MIT license. *)
(** Representation tests; the synthetic names below are not kernel-typing
    witnesses. Acceptance soundness is proved separately from observations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From MetaRocq.SafeChecker Require Import TemplateNativeData TemplateNativeBytes TemplateNativeByteProbe.
Import ListNotations.
Definition bytes_test_ind s := mkInd (MPfile [],s) 0.
Definition bytes_test_interface := native_bytes_header
 (bytes_test_ind "list") [] (bytes_test_ind "nat") [].
Definition bytes_test_data := native_bytes_data bytes_test_interface.
Example native_empty_bytes : native_bytes_equal (bytes_test_data []) (bytes_test_data []) = true.
Proof. vm_compute. reflexivity. Qed.
Example native_utf8_bytes : native_bytes_equal
 (bytes_test_data [0;206;187;240;159;142;137;255])
 (bytes_test_data [0;206;187;240;159;142;137;255]) = true.
Proof. vm_compute. reflexivity. Qed.
Example native_unequal_bytes : native_bytes_equal (bytes_test_data [206;187])
 (bytes_test_data [206;188]) = false.
Proof. vm_compute. reflexivity. Qed.
Example native_truncated_payload_declines : native_pack [256] = None.
Proof. vm_compute. reflexivity. Qed.
Example native_over_byte_declines : native_bytes_equal
 (bytes_test_data [256]) (bytes_test_data [256]) = false.
Proof. vm_compute. reflexivity. Qed.
Example native_other_carrier_declines : native_bytes_equal (bytes_test_data [7])
 (native_bytes_data (native_bytes_header (bytes_test_ind "different") []
  (bytes_test_ind "nat") []) [7]) = false.
Proof. vm_compute. reflexivity. Qed.
Example native_malformed_element_declines : native_bytes_equal
 (native_constructor (bytes_test_ind "list") 1 []
  [native_bytes_parameter bytes_test_interface; native_atom (tRel 0); bytes_test_data []])
 (bytes_test_data [0]) = false.
Proof. vm_compute. reflexivity. Qed.
Example native_unrelated_head_has_no_hint : native_byte_list_hint (tRel 0) = None.
Proof. reflexivity. Qed.

(** The scheduling observer examines actual retained syntax, not the spelling
    of a source-name payload. Multibyte data retains ordinary conversion. *)
Fixpoint bytes_test_raw xs :=
 let parameter := tInd (bytes_test_ind "nat") [] in
 match xs with
 | [] => mkApps (tConstruct (bytes_test_ind "list") 0 []) [parameter]
 | x::rest => mkApps (tConstruct (bytes_test_ind "list") 1 [])
   [parameter; tNat (bytes_test_ind "nat") (NatLit.of_N (N.of_nat x)); bytes_test_raw rest]
 end.
Example native_ascii_scheduling : native_ascii_data [] 10 (bytes_test_raw [0;65;127]) = true.
Proof. vm_compute. reflexivity. Qed.
Example native_multibyte_scheduling_declines : native_ascii_data [] 10 (bytes_test_raw [206;187]) = false.
Proof. vm_compute. reflexivity. Qed.
Example native_unknown_scheduling_declines : native_ascii_data [] 10 (tRel 0) = false.
Proof. reflexivity. Qed.
