(* Distributed under the terms of the MIT license. *)
(** * Import, check, print: a test

    The pipeline's steps around the checker on the printed environment of
    [nat]: the import is a [p_ret] (the [rocq4all] dialect), whose
    definedness [import_env_print] gives, and returns the canonical form of
    [nat]'s environment; if the checker returns that environment, the
    run is accepted (acceptance depends on the checker alone,
    [unified_main_accepted]).  The checker itself
    ([check_template_kernel_environment]) is a partial function evaluated
    under a certificate, so it is run by the extracted executable
    ([pipeline/run_tests.sh]), not here. *)
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.SafeChecker Require Import TemplateExportPipeline.
From MetaRocq.Export Require ExportJsonEnv ExportTests ImportUnified LeanTranslate.
From MetaRocq.Export Require LeanAst LeanQuotient.
From MetaRocq.SafeChecker Require TemplateSyntaxEquality.
From MetaRocq.PCUIC Require PCUICAst.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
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

(** The checked environment is printed. *)
Example nat_file_accepted :
  export_checked nat_file nat_env = CheckAccepted nat_file.
Proof. vm_compute. reflexivity. Qed.

(** The Lean importer's rendering of the quotient schema
    ([LeanQuotient.quot_prim_type]) is the translation of the kernel's
    schema [quot_type] at the importer's kernel names, for the four
    kinds: the direct checker compares the two syntactically. *)
Example quot_prim_type_is_schema :
  forallb (fun k => @eqb Ast.term TemplateSyntaxEquality.template_term_reflect (LeanQuotient.quot_prim_type k)
    (PCUICToTemplate.trans (PCUICAst.PCUICEnvironment.quot_type
      (LeanQuotient.kn LeanQuotient.quot_name 0) (LeanQuotient.kn LeanQuotient.quot_mk_name 0)
      (LeanQuotient.kn LeanQuotient.eq_name 0) (LeanQuotient.env_quot_kind k))))
    [LeanAst.QType; LeanAst.QCtor; LeanAst.QLift; LeanAst.QInd] = true.
Proof. vm_compute. reflexivity. Qed.
