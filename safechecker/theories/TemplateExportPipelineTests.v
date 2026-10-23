(* Distributed under the terms of the MIT license. *)
(** * Import, check, print: a test

    The pipeline's steps around the checker on the printed environment of
    [nat]: the import is a [p_ret] (the [rocq4all] dialect), whose
    definedness [import_env_print] gives, and returns the canonical form of
    [nat]'s environment; if the checker returns that environment, the
    round-trip check passes and the run is accepted.  The checker itself
    ([check_template_kernel_environment]) is a partial function evaluated
    under a certificate, so it is run by the extracted executable
    ([pipeline/run_tests.sh]), not here. *)
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.SafeChecker Require Import TemplateExportPipeline.
From MetaRocq.Export Require ExportJsonEnv ExportTests ImportUnified LeanTranslate.
Set Default Goal Selector "!".

Definition nat_env := fst ExportTests.quoted_nat.

Definition nat_file : string := ExportJsonEnv.print_env nat_env.

Lemma nat_file_exportable : ExportJsonEnv.exportable_env nat_env = true.
Proof. vm_compute. reflexivity. Qed.

Definition nat_file_defined : defined (ImportUnified.import_env nat_file) :=
  proj1 (ImportUnified.import_env_print _ nat_file_exportable).

Example nat_file_imports :
  value (ImportUnified.import_env nat_file) nat_file_defined =
  LeanTranslate.ImportOk (ExportJsonEnv.canon_env nat_env).
Proof. vm_compute. reflexivity. Qed.

Example nat_file_validated :
  export_checked nat_file nat_env = CheckAccepted nat_file.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions unified_main_sound.
Print Assumptions unified_main_parse_error.
Print Assumptions unified_main_rocq.
Print Assumptions unified_roundtrip.
Print Assumptions unified_roundtrip_rocq.
Print Assumptions unified_roundtrip_lean.
Print Assumptions unified_main_unvalidated_rocq.
