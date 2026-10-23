(* Distributed under the terms of the MIT license. *)
(** * One entry point for both dialects: tests

    [detect_dialect] on the two lean4export fixtures ([LeanTests]) and on
    a printed [rocq4all] environment ([ExportTests]); [reprint] of each. *)
From Stdlib Require Import List.
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Export Require Import ImportUnified.
From MetaRocq.Export Require ExportJsonEnv ExportTests LeanTests.
Import ListNotations.
Local Open Scope bs_scope.

Example detect_direct_import :
  detect_dialect (LeanTests.unlines LeanTests.direct_import) = Some DLean.
Proof. vm_compute. reflexivity. Qed.

Example detect_quot_import :
  detect_dialect (LeanTests.unlines LeanTests.quot_import) = Some DLean.
Proof. vm_compute. reflexivity. Qed.

Example detect_features :
  detect_dialect (LeanTests.unlines LeanTests.features) = Some DLean.
Proof. vm_compute. reflexivity. Qed.

Example detect_quoted_nat :
  detect_dialect (ExportJsonEnv.print_env (fst ExportTests.quoted_nat)) = Some DRocq.
Proof. vm_compute. reflexivity. Qed.

Example detect_not_meta : detect_dialect "{""ie"":0,""sort"":0}" = None.
Proof. vm_compute. reflexivity. Qed.

Example detect_empty : detect_dialect "" = None.
Proof. vm_compute. reflexivity. Qed.

(** [reprint] picks the printer of the dialect. *)
Example reprint_direct_import :
  reprint (LeanTests.unlines LeanTests.direct_import) = Some (LeanTests.unlines LeanTests.direct_import).
Proof. vm_compute. reflexivity. Qed.

Example reprint_quoted_nat :
  let s := ExportJsonEnv.print_env (fst ExportTests.quoted_nat) in reprint s = Some s.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions dialects_disjoint.
Print Assumptions import_env_print.
Print Assumptions import_env_parse_error.
Print Assumptions import_env_lean.
Print Assumptions import_env_parse_error_inv.
Print Assumptions reprint_print_env.
Print Assumptions ExportJsonEnv.canon_env_idem.
