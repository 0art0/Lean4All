(* Distributed under the terms of the MIT license. *)
(** * Import, check, print: shared definitions

    The end-to-end pipeline imports an environment file, of the [rocq4all]
    dialect ([ExportJsonEnv], specified in [export/FORMAT.md]) or a Lean
    export of lean4export 3.1 ([LeanFormat], translated by the unverified
    [LeanTranslate]), with [ImportUnified.import_env], which detects the
    dialect; checks the Template environment it denotes with the nested
    kernel checker; and prints the checked translation in the [rocq4all]
    dialect.  This file holds what does not depend on the checker: the
    outcome of a run ([checker_outcome], [export_checked]), what an
    accepted environment means ([kernel_checked], [printed_check],
    [exported_check]) and the per-dialect round-trip clauses ([admitted],
    [decls_in_d], [decls_cover_d]).  The pipeline itself
    ([run_unified_main]), its soundness and its round trip
    ([run_unified_roundtrip], [run_unified_roundtrip_rocq],
    [run_unified_roundtrip_lean]) are in [TemplateNestedExportPipeline]. *)

From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuard.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectKernelEnvironment
  TemplateExportSupport TemplateKernelView TemplateKernelViewErase TemplateRocqRoundtrip TemplateLeanRoundtrip.
From MetaRocq.Template Require Ast.
From MetaRocq.Export Require ExportJsonEnv LeanFormat LeanQuotient LeanTranslate LeanNorm LeanBack ImportUnified
  TemplateContract TemplateErase DialectSpec LeanEquiv LeanBackSpec LeanAdmissible.
Import ExportJsonEnv(exportable_env, print_env, parse_env,
  canon_env, env_equiv, parse_print_env_canon, env_equiv_canon, parse_env_exportable).
Import TemplateContract(norm_template, norm_template_exportable, norm_template_idem).
Import TemplateErase(env_erased, norm_template_erased).
Import DialectSpec(F, parse_d, print_d, norm_d, back_d, equiv_d, back_equiv_d, parse_wf_d, rocq_spec, lean_spec, spec_of,
  back_rocq, back_rocq_inv, lean_back_equiv).
Import LeanFormat(parse_lean, print_lean).
Import LeanNorm(norm_lean, canon_x, lfile_of).
Import LeanBack(back_lean).
Import LeanEquiv(lean_equiv).
Import LeanAdmissible(lean_admissible).
Import LeanBackSpec(lean_norm_decls, lean_decl_in, lean_entry, lean_decls_in, lean_decls_cover,
  lean_back_equiv_input).
Import LeanQuotient(ires(..)).
Import LeanTranslate(import_result(..), import_lean, resolve).
Import ImportUnified(dialect(..), detect_dialect, import_env, detect_rocq, detect_lean,
  import_env_rocq, import_env_lean_eq, import_env_ok_inv, reprint, reprint_print_env, hasdef_bind_inv,
  hasdef_ret_inv, hasdef_fun).
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** The pipeline *)

(** What a run reports.  [CheckParseError]: the file parses in neither
    dialect; [CheckDeclined]: the translation of a Lean export refuses the
    input (unsupported); [CheckImportRejected]: the translation finds the
    Lean export ill-formed; [CheckRejected]: the checker rejects. *)
Inductive checker_outcome :=
| CheckParseError
| CheckDeclined (msg : string)
| CheckImportRejected (msg : string)
| CheckRejected
| CheckAccepted (out : string).

(** Print the environment [Σt] the checker returned, in either dialect.
    An imported file has a dialect; the [CheckRejected] branch is
    unreachable. *)
Definition export_checked (s : string) (Σt : Ast.Env.global_env) : checker_outcome :=
  match detect_dialect s with
  | Some _ => CheckAccepted (print_env Σt)
  | None => CheckRejected
  end.

(** ** What acceptance means

    [kernel_checked Σt]: [Σt] is the Template translation of a well-formed
    PCUIC environment, under some checker flags and the PCUIC guard [gc]:
    the conclusion of [run_template_nested_kernel_environment_sound].

    [printed_check Σt out]: [Σt] is [kernel_checked], every term of it is
    supported by the export format, [out] prints [Σt], [out] parses back
    to the canonical form of [Σt], which is equivalent to [Σt], [out] is
    detected as the [rocq4all] dialect and imported back to that canonical
    form, and [out] reprints to itself. *)
Definition kernel_checked {gc : GuardChecker} (Σt : Ast.Env.global_env) : Prop :=
  ∥ ∑ (cf : checker_flags) (Σ : global_env), @wf (@pcuic_positivity_criterion cf gc) cf gc Σ * (trans_global_env Σ = Some Σt) ∥.

Definition printed_check {gc : GuardChecker} (Σt : Ast.Env.global_env) (out : string) : Prop :=
  kernel_checked Σt /\
  exportable_env Σt /\
  out = print_env Σt /\
  parse_env out = Some (canon_env Σt) /\
  env_equiv Σt (canon_env Σt) /\
  detect_dialect out = Some DRocq /\
  import_env out ↦ ImportOk (canon_env Σt) /\
  reprint out = Some out.

(** [exported_check s Σt out]: [printed_check], and the input [s] is of
    a dialect. *)
Definition exported_check {gc : GuardChecker} (s : string) (Σt : Ast.Env.global_env)
    (out : string) : Prop :=
  printed_check Σt out /\ exists d, detect_dialect s = Some d.

Lemma kernel_checked_printed {gc : GuardChecker} Σt (hex : exportable_env Σt) :
  kernel_checked Σt -> printed_check Σt (print_env Σt).
Proof.
  intros hk.
  pose proof (parse_print_env_canon Σt hex) as hparse.
  refine (conj hk (conj hex (conj eq_refl (conj hparse (conj _ (conj _ (conj _ _))))))).
  - exact (env_equiv_canon Σt).
  - exact (detect_rocq _ _ hparse).
  - exact (import_env_rocq _ _ hparse).
  - exact (reprint_print_env Σt hex).
Qed.

Lemma export_checked_accepted_inv {gc : GuardChecker} s Σt out :
  exportable_env Σt -> kernel_checked Σt ->
  export_checked s Σt = CheckAccepted out -> exported_check s Σt out.
Proof.
  intros hex hk. unfold export_checked.
  destruct (detect_dialect s) as [d|] eqn:hd; [|discriminate].
  intros [= <-]. split; [exact (kernel_checked_printed Σt hex hk)|now exists d].
Qed.

Lemma export_checked_not_parse_error s Σt : export_checked s Σt <> CheckParseError.
Proof. unfold export_checked. now destruct detect_dialect. Qed.

Lemma import_env_ok_dialect s raw :
  import_env s ↦ ImportOk raw -> exists d, detect_dialect s = Some d.
Proof.
  intros h. destruct (import_env_ok_inv s raw h) as [hp|[f [hp _]]].
  - exists DRocq. exact (detect_rocq s raw hp).
  - exists DLean. exact (detect_lean s f hp).
Qed.

(** ** The round trip

    The proved round trip applies to an input that is [admitted], a
    property of the input alone: a [rocq4all] file that is
    [rocq_admissible], a Lean export that is [lean_admissible]. *)
Definition admitted (d : dialect) : F (spec_of d) -> bool :=
  match d as d return F (spec_of d) -> bool with
  | DRocq => rocq_admissible
  | DLean => lean_admissible
  end.

(** (R3) per dialect.  [decls_in_d d f Σt]: every declaration of the
    input [f] (for Lean, of its normal form) is in [Σt]
    ([rocq_decl_in]: up to the erasure; [lean_decl_in]: read back
    exactly, constructor types in normal form once the block is named).
    [decls_cover_d d f Σt]: every declaration of [Σt] (for
    Lean, of [norm_template Σt]) is an entry of [f] ([rocq_entry]: [f]
    has a declaration of its name; [lean_entry]: a declaration of the
    normal form of [f], a specialisation of one at another sort mask, a
    fixed quotient primitive or a certificate). *)
Definition decls_in_d (d : dialect) : F (spec_of d) -> Ast.Env.global_env -> Prop :=
  match d as d return F (spec_of d) -> Ast.Env.global_env -> Prop with
  | DRocq => fun f Σt => forall kd, In kd f.(Ast.Env.declarations) -> rocq_decl_in Σt kd
  | DLean => fun f Σt => forall x, In x (lean_norm_decls f) -> lean_decl_in Σt x
  end.

Definition decls_cover_d (d : dialect) : F (spec_of d) -> Ast.Env.global_env -> Prop :=
  match d as d return F (spec_of d) -> Ast.Env.global_env -> Prop with
  | DRocq => fun f Σt => forall k d, In (k, d) Σt.(Ast.Env.declarations) -> rocq_entry f k d
  | DLean => fun f Σt => forall k d, In (k, d) (norm_template Σt).(Ast.Env.declarations) -> lean_entry Σt f k d
  end.
