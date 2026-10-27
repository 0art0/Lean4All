(* Distributed under the terms of the MIT license. *)
(** * Import, check, print

    The end-to-end pipeline: import an environment file, of the [rocq4all]
    dialect ([ExportJsonEnv], specified in [export/FORMAT.md]) or a Lean
    export of lean4export 3.1 ([LeanFormat], translated by the unverified
    [LeanTranslate]), with [ImportUnified.import_env], which detects the
    dialect; check the Template environment it denotes with the direct
    kernel checker ([TemplateDirectKernelEnvironment.check_template_kernel_environment]),
    which returns the Template translation of a well-formed PCUIC
    environment; and print that translation in the [rocq4all] dialect.

    - [unified_main] is what the extracted executable runs.  Like the
      checker, it takes the guard checkers ([gc], the PCUIC guard, and
      [tgc], the Template guard the checker runs), the [sprop] flag and the
      checker's certificate (a proposition: the checker flags, the
      correctness of the guard, the coincidence of the two guards,
      [TemplateGuardObligations] and [direct_kernel_assumptions]), and the definedness of the import
      ([import_env] is partial because the translation of a Lean export
      may not terminate);
    - [unified_main_sound] states what an accepted file means: the input
      imports, the checker returns [Σt], the translation of a well-formed
      PCUIC environment ([check_template_kernel_environment_sound]), [Σt]
      is printed, the printed file is of the [rocq4all] dialect, imports
      back to the canonical form of [Σt] and reprints to itself, and [Σt],
      read back in the dialect of the input, is the input up to the normal
      form of that dialect ([DialectSpec.spec_of]: [norm_template] of
      [TemplateContract] for [rocq4all], [norm_lean] of [LeanNorm] for a
      Lean export, read back by [LeanBack.back_lean]): the round trip is
      checked at run time ([validated]), and a translation that fails the
      check is [CheckUnvalidated], not accepted.  The round trip is what
      relates the checked environment to the input; nothing is proved
      about the translation of a Lean export itself: the theorems speak
      about the environment it produced and about the run-time comparison;
    - [unified_roundtrip] states the round trip of an accepted input, in
      any dialect; [unified_roundtrip_rocq] and [unified_roundtrip_lean]
      are its instances. *)

From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuard.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectKernelEnvironment
  TemplateExportSupport.
From MetaRocq.Template Require Ast.
From MetaRocq.Export Require ExportJsonEnv LeanFormat LeanTranslate LeanNorm LeanBack ImportUnified
  TemplateContract DialectSpec.
Import ExportJsonEnv(exportable_env, print_env, parse_env,
  canon_env, env_equiv, parse_print_env_canon, env_equiv_canon, parse_env_exportable).
Import TemplateContract(norm_template).
Import DialectSpec(F, parse_d, print_d, norm_d, back_d, parse_wf_d, rocq_spec, lean_spec, spec_of,
  validate_d, validate_d_spec).
Import LeanFormat(parse_lean, print_lean).
Import LeanNorm(norm_lean).
Import LeanBack(back_lean).
Import LeanTranslate(import_result(..), import_lean).
Import ImportUnified(dialect(..), detect_dialect, import_env, detect_rocq, detect_lean,
  import_env_rocq, import_env_lean_eq, import_env_ok_inv, reprint, reprint_print_env, hasdef_bind_inv,
  hasdef_ret_inv, hasdef_fun).
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** The pipeline *)

(** What a run reports.  [CheckParseError]: the file parses in neither
    dialect; [CheckDeclined]: the translation of a Lean export refuses the
    input (unsupported); [CheckImportRejected]: the translation finds the
    Lean export ill-formed; [CheckRejected]: the checker rejects.
    [CheckUnvalidated d]: the checker accepts, but its output is not the
    input up to the normal form of the dialect [d] ([validated]). *)
Inductive checker_outcome :=
| CheckParseError
| CheckDeclined (msg : string)
| CheckImportRejected (msg : string)
| CheckRejected
| CheckUnvalidated (d : dialect)
| CheckAccepted (out : string).

(** The round-trip check of the input [s] against the environment [Σt]
    the checker returned: [s] is parsed again in its dialect [d], and the
    read-back of [Σt] is compared with the normal form of the input
    ([DialectSpec.validate_d] with [spec_of d]). *)
Definition validated (d : dialect) (s : string) (Σt : Ast.Env.global_env) : bool :=
  match parse_d (spec_of d) s with
  | Some f => validate_d (spec_of d) f Σt
  | None => false
  end.

(** Print the environment [Σt] the checker returned, if it passes the
    round-trip check.  An imported file has a dialect; the
    [CheckRejected] branch is unreachable. *)
(** The export format has no primitive values, so an environment that
    registers a primitive type is not exported: its terms may contain
    [tPrim] nodes the format cannot carry. *)
Definition export_checked (s : string) (Σt : Ast.Env.global_env) : checker_outcome :=
  match detect_dialect s with
  | Some d =>
    if exportable_env Σt && validated d s Σt
    then CheckAccepted (print_env Σt) else CheckUnvalidated d
  | None => CheckRejected
  end.

Definition outcome_of_import {gc : GuardChecker} {tgc : TemplateGuardChecker} (sprop : bool)
    (certificate : direct_kernel_environment_certificate sprop)
    (s : string) (r : import_result) : checker_outcome :=
  match r with
  | ImportOk raw =>
    match check_template_kernel_environment sprop raw certificate with
    | Some Σt => export_checked s Σt
    | None => CheckRejected
    end
  | ImportParseError => CheckParseError
  | ImportDeclined m => CheckDeclined m
  | ImportRejected m => CheckImportRejected m
  end.

(** The extracted entry.  [certificate] and [h] are propositions, erased
    by extraction; the shell passes the guard checkers and [sprop]. *)
Definition unified_main {gc : GuardChecker} {tgc : TemplateGuardChecker} (sprop : bool)
    (certificate : direct_kernel_environment_certificate sprop) (s : string)
    (h : defined (import_env s)) : checker_outcome :=
  outcome_of_import sprop certificate s (value (import_env s) h).

(** ** What acceptance means

    [kernel_checked Σt]: [Σt] is the Template translation of a well-formed
    PCUIC environment, under some checker flags and the PCUIC guard [gc]:
    the conclusion of [check_template_kernel_environment_sound].

    [printed_check Σt out]: [Σt] is [kernel_checked], every term of it is
    supported by the export format, [out] prints [Σt], [out] parses back
    to the canonical form of [Σt], which is equivalent to [Σt], [out] is
    detected as the [rocq4all] dialect and imported back to that canonical
    form, and [out] reprints to itself. *)
Definition kernel_checked {gc : GuardChecker} (Σt : Ast.Env.global_env) : Prop :=
  ∥ ∑ (cf : checker_flags) (Σ : global_env), @wf cf gc Σ * (trans_global_env Σ = Some Σt) ∥.

Definition printed_check {gc : GuardChecker} (Σt : Ast.Env.global_env) (out : string) : Prop :=
  kernel_checked Σt /\
  exportable_env Σt /\
  out = print_env Σt /\
  parse_env out = Some (canon_env Σt) /\
  env_equiv Σt (canon_env Σt) /\
  detect_dialect out = Some DRocq /\
  import_env out ↦ ImportOk (canon_env Σt) /\
  reprint out = Some out.

(** The round trip of an input [s] of the dialect [d]: [s] parses to [f],
    the read-back of [Σt] prints as the normal form of [f], and that
    printed file parses to the normal form of [f]. *)
Definition roundtrip_check (d : dialect) (s : string) (Σt : Ast.Env.global_env) : Prop :=
  let D := spec_of d in
  exists (f g : F D), parse_d D s = Some f /\ back_d D f Σt = Some g /\
    print_d D g = print_d D (norm_d D f) /\ parse_d D (print_d D g) = Some (norm_d D f).

(** What the run-time check gives: the round trip in the dialect of the
    input. *)
Definition validated_input (s : string) (Σt : Ast.Env.global_env) : Prop :=
  exists d, detect_dialect s = Some d /\ roundtrip_check d s Σt.

(** [exported_check s Σt out]: [printed_check], and the input [s] passes
    the round-trip check against [Σt]. *)
Definition exported_check {gc : GuardChecker} (s : string) (Σt : Ast.Env.global_env)
    (out : string) : Prop :=
  printed_check Σt out /\ validated_input s Σt.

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

Lemma validated_spec d s Σt :
  detect_dialect s = Some d -> validated d s Σt = true -> validated_input s Σt.
Proof.
  intros hd hv. unfold validated in hv. exists d. split; [exact hd|].
  destruct (parse_d (spec_of d) s) as [f|] eqn:hp; [|discriminate].
  destruct (validate_d_spec (spec_of d) f Σt (parse_wf_d (spec_of d) s f hp) hv)
    as [g [hb [e hparse]]].
  now exists f, g.
Qed.

Lemma export_checked_accepted_inv {gc : GuardChecker} s Σt out :
  kernel_checked Σt ->
  export_checked s Σt = CheckAccepted out -> exported_check s Σt out.
Proof.
  intros hk. unfold export_checked.
  destruct (detect_dialect s) as [d|] eqn:hd; [|discriminate].
  destruct (exportable_env Σt && validated d s Σt) eqn:hv; [|discriminate].
  apply andb_true_iff in hv as [hr hv].
  intros [= <-]. split; [exact (kernel_checked_printed Σt hr hk)|].
  exact (validated_spec d s Σt hd hv).
Qed.

(** A file that imports is accepted or unvalidated. *)
Lemma export_checked_cases s Σt d :
  detect_dialect s = Some d ->
  (exists out, export_checked s Σt = CheckAccepted out) \/
  export_checked s Σt = CheckUnvalidated d.
Proof.
  intros hd. unfold export_checked. rw hd.
  destruct (exportable_env Σt && validated d s Σt); [left; now eexists|now right].
Qed.

Lemma export_checked_not_parse_error s Σt : export_checked s Σt <> CheckParseError.
Proof. unfold export_checked. destruct detect_dialect; [|easy]. now destruct (exportable_env _ && validated _ _ _). Qed.

Lemma import_env_ok_dialect s raw :
  import_env s ↦ ImportOk raw -> exists d, detect_dialect s = Some d.
Proof.
  intros h. destruct (import_env_ok_inv s raw h) as [hp|[f [hp _]]].
  - exists DRocq. exact (detect_rocq s raw hp).
  - exists DLean. exact (detect_lean s f hp).
Qed.

(** ** Soundness

    This is the statement about the extracted executable, which runs
    [unified_main]. *)

Lemma import_value {s} (h : defined (import_env s)) : import_env s ↦ value (import_env s) h.
Proof. now apply (hasdef_equiv _ _ h). Qed.

Theorem unified_main_sound {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop certificate s h out :
  unified_main sprop certificate s h = CheckAccepted out ->
  exists raw Σt,
    import_env s ↦ ImportOk raw /\
    check_template_kernel_environment sprop raw certificate = Some Σt /\
    exported_check s Σt out.
Proof.
  unfold unified_main, outcome_of_import.
  pose proof (import_value h) as himp.
  destruct (value (import_env s) h) as [raw| | |]; try discriminate.
  destruct check_template_kernel_environment as [Σt|] eqn:hcheck; [|discriminate].
  intros acc. exists raw, Σt. split; [exact himp|]. split; [exact hcheck|].
  exact (export_checked_accepted_inv s Σt out
    (check_template_kernel_environment_sound sprop raw certificate Σt hcheck) acc).
Qed.

Lemma unified_main_parse_error {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop certificate s h :
  unified_main sprop certificate s h = CheckParseError <-> import_env s ↦ ImportParseError.
Proof.
  unfold unified_main, outcome_of_import. rw (hasdef_equiv _ ImportParseError h).
  destruct (value (import_env s) h) as [raw| | |]; split; try easy.
  destruct check_template_kernel_environment as [Σt|]; [|discriminate].
  now intros e%export_checked_not_parse_error.
Qed.

Lemma unified_main_rocq {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop certificate s Σ h :
  parse_env s = Some Σ ->
  unified_main sprop certificate s h = outcome_of_import sprop certificate s (ImportOk Σ).
Proof.
  intros hp. unfold unified_main.
  now rw (proj1 (hasdef_equiv _ _ h) (import_env_rocq s Σ hp)).
Qed.

(** ** The round trip

    An accepted file parses in its dialect to [f], and the back-translation
    of the environment [Σt] the checker returned ([back_d], given [f])
    prints as the normal form of [f] ([norm_d]), and that printed file
    parses to the normal form of [f]. *)
Theorem unified_roundtrip {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop certificate s h out :
  unified_main sprop certificate s h = CheckAccepted out ->
  exists d (f : F (spec_of d)) raw Σt,
    detect_dialect s = Some d /\ parse_d (spec_of d) s = Some f /\
    import_env s ↦ ImportOk raw /\
    check_template_kernel_environment sprop raw certificate = Some Σt /\
    kernel_checked Σt /\
    out = print_env Σt /\ parse_env out = Some (canon_env Σt) /\ reprint out = Some out /\
    exists g, back_d (spec_of d) f Σt = Some g /\
      print_d (spec_of d) g = print_d (spec_of d) (norm_d (spec_of d) f) /\
      parse_d (spec_of d) (print_d (spec_of d) g) = Some (norm_d (spec_of d) f).
Proof.
  intros e. destruct (unified_main_sound sprop certificate s h out e)
    as [raw [Σt [himp [hcheck [pc vi]]]]].
  destruct vi as [d [hd [f [g [hp [hb [hprint hparse]]]]]]].
  destruct pc as (hk & _ & hout & hpo & _ & _ & _ & hre).
  exists d, f, raw, Σt.
  do 8 (split; [assumption|]). now exists g.
Qed.

(** An accepted [rocq4all] file is imported as the environment it parses
    to, and the environment the checker returned, printed, is that
    environment up to the normal form [norm_template]: casts removed,
    [pinvert] erased, inductive and constructor heads eta-contracted, and
    universe sets in canonical form ([TemplateContract]). *)
Corollary unified_roundtrip_rocq {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop certificate s h out :
  detect_dialect s = Some DRocq ->
  unified_main sprop certificate s h = CheckAccepted out ->
  exists f Σt,
    parse_env s = Some f /\ import_env s ↦ ImportOk f /\
    check_template_kernel_environment sprop f certificate = Some Σt /\
    kernel_checked Σt /\
    out = print_env Σt /\ parse_env out = Some (canon_env Σt) /\ reprint out = Some out /\
    print_env (norm_template Σt) = print_env (norm_template f) /\
    parse_env (print_env (norm_template Σt)) = Some (norm_template f).
Proof.
  intros hd e. destruct (unified_roundtrip sprop certificate s h out e)
    as (d & f & raw & Σt & hd' & hp & himp & hcheck & hk & hout & hpo & hre & g & hb & hprint & hparse).
  rw hd in hd'. injection hd' as <-. cbn in f, hp, hb, hprint, hparse.
  injection hb as <-.
  pose proof (hasdef_fun _ _ _ himp (import_env_rocq s f hp)) as e'. injection e' as ->.
  exists f, Σt.
  split; [exact hp|]. split; [exact (import_env_rocq s f hp)|]. split; [exact hcheck|].
  repeat (split; [assumption|]). assumption.
Qed.

(** An accepted Lean export [f] is translated to an environment the
    checker accepts, and the Lean file read back from the environment the
    checker returned ([back_lean]) prints as the normal form [norm_lean]
    of [f] and parses to it ([LeanNorm]: names, levels, literals and heads
    normalised, declarations sorted; each specialisation at a sort mask
    compared with the input's declaration at that mask). *)
Corollary unified_roundtrip_lean {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop certificate s h out :
  detect_dialect s = Some DLean ->
  unified_main sprop certificate s h = CheckAccepted out ->
  exists f raw Σt,
    parse_lean s = Some f /\ import_lean f ↦ ImportOk raw /\
    check_template_kernel_environment sprop raw certificate = Some Σt /\
    kernel_checked Σt /\
    out = print_env Σt /\ parse_env out = Some (canon_env Σt) /\ reprint out = Some out /\
    exists g, back_lean f Σt = Some g /\ print_lean g = print_lean (norm_lean f) /\
      parse_lean (print_lean g) = Some (norm_lean f).
Proof.
  intros hd e. destruct (unified_roundtrip sprop certificate s h out e)
    as (d & f & raw & Σt & hd' & hp & himp & hcheck & hk & hout & hpo & hre & g & hb & hprint & hparse).
  rw hd in hd'. injection hd' as <-. cbn in f, hp, g, hb, hprint, hparse.
  rw (import_env_lean_eq s f hp) in himp.
  exists f, raw, Σt.
  do 7 (split; [assumption|]). now exists g.
Qed.

(** What [CheckUnvalidated DRocq] means: the input parses, the checker
    accepts it, and either the environment the checker returned is not exportable
    (primitive values are not exported) or the round-trip check fails on it. *)
Lemma unified_main_unvalidated_rocq {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop certificate s h :
  unified_main sprop certificate s h = CheckUnvalidated DRocq ->
  exists f Σt,
    parse_env s = Some f /\
    check_template_kernel_environment sprop f certificate = Some Σt /\
    (exportable_env Σt = false \/ validate_d rocq_spec f Σt = false).
Proof.
  unfold unified_main, outcome_of_import.
  pose proof (import_value h) as himp.
  destruct (value (import_env s) h) as [raw| | |]; try discriminate.
  destruct check_template_kernel_environment as [Σt|] eqn:hcheck; [|discriminate].
  unfold export_checked.
  destruct detect_dialect as [d|] eqn:hd; [|discriminate].
  destruct (exportable_env Σt) eqn:hr; cbn [andb].
  2: { intros [= ->]. destruct (parse_env s) as [f|] eqn:hp.
       - pose proof (hasdef_fun _ _ _ himp (import_env_rocq s f hp)) as e. injection e as ->.
         exists f, Σt. split; [reflexivity|]. split; [exact hcheck|]. now left.
       - destruct (import_env_ok_inv s raw himp) as [hp'|[f [hl _]]]; [congruence|].
         rw (detect_lean s f hl) in hd. discriminate. }
  destruct validated eqn:hv; [discriminate|]. intros [= ->].
  change (match parse_env s with Some f => validate_d rocq_spec f Σt | None => false end = false) in hv.
  destruct (parse_env s) as [f|] eqn:hp.
  - pose proof (hasdef_fun _ _ _ himp (import_env_rocq s f hp)) as e. injection e as ->.
    exists f, Σt. split; [reflexivity|]. split; [exact hcheck|]. now right.
  - destruct (import_env_ok_inv s raw himp) as [hp'|[f [hl _]]]; [congruence|].
    rw (detect_lean s f hl) in hd. discriminate.
Qed.
