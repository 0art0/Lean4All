(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import List NArith ZArith PrimString PrimStringAxioms Uint63.
From MetaRocq.Export Require Import LeanStringPrimitive.
Import ListNotations.
Local Open Scope N_scope.
Definition test_payload bytes := PrimStringAxioms.of_list (map (fun n => Uint63.of_Z (Z.of_N n)) bytes).
Example utf8_empty : decode (test_payload []) = Some [].
Proof. vm_compute. reflexivity. Qed.
Example utf8_ascii : decode (test_payload [76;101;97;110]) = Some [76;101;97;110].
Proof. vm_compute. reflexivity. Qed.
Example utf8_unicode : decode (test_payload [206;187;226;136;131;226;136;128;240;159;142;137]) = Some [955;8707;8704;127881].
Proof. vm_compute. reflexivity. Qed.
Example utf8_nul : decode (test_payload [0]) = Some [0].
Proof. vm_compute. reflexivity. Qed.
Example utf8_last_scalar : decode (test_payload [244;143;191;191]) = Some [1114111].
Proof. vm_compute. reflexivity. Qed.
Example utf8_last_before_surrogates : decode (test_payload [237;159;191]) = Some [55295].
Proof. vm_compute. reflexivity. Qed.
Example utf8_first_after_surrogates : decode (test_payload [238;128;128]) = Some [57344].
Proof. vm_compute. reflexivity. Qed.
Example utf8_overlong_zero : decode (test_payload [192;128]) = None.
Proof. vm_compute. reflexivity. Qed.
Example utf8_overlong_ascii : decode (test_payload [224;128;129]) = None.
Proof. vm_compute. reflexivity. Qed.
Example utf8_surrogate : decode (test_payload [237;160;128]) = None.
Proof. vm_compute. reflexivity. Qed.
Example utf8_out_of_range : decode (test_payload [244;144;128;128]) = None.
Proof. vm_compute. reflexivity. Qed.
Example utf8_bad_continuation : decode (test_payload [226;65;130]) = None.
Proof. vm_compute. reflexivity. Qed.
Example utf8_truncated : decode (test_payload [240;159;142]) = None.
Proof. vm_compute. reflexivity. Qed.
Example utf8_isolated_continuation : decode (test_payload [128]) = None.
Proof. vm_compute. reflexivity. Qed.
Example utf8_invalid_lead : decode (test_payload [255;191;191;191]) = None.
Proof. vm_compute. reflexivity. Qed.
