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
      is printed, and the printed file is of the [rocq4all] dialect,
      imports back to the canonical form of [Σt] and reprints to itself.
      Acceptance depends on the checker alone, in either dialect
      ([unified_main_accepted]);
    - [unified_roundtrip] states the round trip of an accepted input, in
      either dialect and in one shape: (R1) [Σt] is the checker's view of
      the imported environment ([TemplateKernelView.kernel_env_view]);
      when the input is [admitted], a property of the input alone
      ([TemplateRocqRoundtrip.rocq_admissible],
      [LeanAdmissible.lean_admissible]), (R2) the read-back of [Σt] is the
      normal form of the input ([rocq_roundtrip_proved],
      [TemplateLeanRoundtrip.lean_roundtrip_proved]), and every
      environment with that read-back is [back_equiv_d] to [Σt]; (R4) the
      input is [equiv_d] to its normal form; (R3) the declarations of the
      input are in [Σt] ([decls_in_d]) and [Σt] has no others
      ([decls_cover_d]).  An input that is not admissible is accepted
      with (R1) and the printed output only.  [unified_roundtrip_rocq] and
      [unified_roundtrip_lean] are its instances, clause for clause;
      [unified_roundtrip_rocq] adds the extras of [rocq4all]
      (DialectSpec, header). *)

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

(** Every environment the checker returns on an import is exportable:
    in the [rocq4all] dialect, the parsed file is exportable
    ([parse_env_exportable]) and so is its view
    ([rocq_checked_exportable]); in the Lean dialect, the import registers
    no primitive type ([lean_checked_exportable]). *)
Lemma checked_import_exportable {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop certificate s raw Σt :
  import_env s ↦ ImportOk raw ->
  check_template_kernel_environment sprop raw certificate = Some Σt ->
  exportable_env Σt = true.
Proof.
  intros himp hcheck. destruct (import_env_ok_inv s raw himp) as [hp|[f [_ himp']]].
  - exact (rocq_checked_exportable sprop raw certificate Σt (ExportJsonEnv.parse_env_exportable s raw hp) hcheck).
  - exact (lean_checked_exportable sprop f raw certificate Σt himp' hcheck).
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
  exact (export_checked_accepted_inv s Σt out (checked_import_exportable sprop certificate s raw Σt himp hcheck)
    (check_template_kernel_environment_sound sprop raw certificate Σt hcheck) acc).
Qed.

(** Acceptance depends on the checker alone: an input that imports to an
    environment the checker accepts is accepted, in either dialect,
    admissible or not. *)
Theorem unified_main_accepted {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop certificate s h raw Σt :
  import_env s ↦ ImportOk raw ->
  check_template_kernel_environment sprop raw certificate = Some Σt ->
  unified_main sprop certificate s h = CheckAccepted (print_env Σt).
Proof.
  intros himp hcheck. unfold unified_main, outcome_of_import.
  rw (proj1 (hasdef_equiv _ _ h) himp). rw hcheck.
  destruct (import_env_ok_dialect s raw himp) as [d hd].
  unfold export_checked. now rw hd.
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

(** An accepted file of the dialect [d] parses to [f] and imports to
    [raw] ([f] itself for [rocq4all]); the checker returns [Σt], and
    (R1) [Σt] is the checker's view of [raw].  If [f] is [admitted]:
    (R2) the read-back of [Σt]
    ([back_d], given [f]) is the normal form of [f] ([norm_d]), and every
    environment with that read-back is [back_equiv_d] to [Σt]; (R4) [f]
    is [equiv_d] to its normal form, the read-back; (R3) the declarations
    of [f] are in [Σt] ([decls_in_d]), and [Σt] has no others
    ([decls_cover_d]). *)
Theorem unified_roundtrip {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop certificate s h out :
  unified_main sprop certificate s h = CheckAccepted out ->
  exists d (f : F (spec_of d)) raw Σt,
    detect_dialect s = Some d /\ parse_d (spec_of d) s = Some f /\
    import_env s ↦ ImportOk raw /\
    check_template_kernel_environment sprop raw certificate = Some Σt /\
    kernel_checked Σt /\
    Σt = kernel_env_view raw /\
    out = print_env Σt /\ parse_env out = Some (canon_env Σt) /\ reprint out = Some out /\
    (admitted d f = true ->
      back_d (spec_of d) f Σt = Some (norm_d (spec_of d) f) /\
      (forall Σ', back_d (spec_of d) f Σ' = Some (norm_d (spec_of d) f) -> back_equiv_d (spec_of d) Σt Σ') /\
      equiv_d (spec_of d) f (norm_d (spec_of d) f) /\
      decls_in_d d f Σt /\
      decls_cover_d d f Σt).
Proof.
  intros e. destruct (unified_main_sound sprop certificate s h out e)
    as [raw [Σt [himp [hcheck [pc _]]]]].
  pose proof pc as (hk & _ & hout & hpo & _ & _ & _ & hre).
  destruct (check_template_kernel_environment_view sprop raw certificate Σt hcheck) as [hview _].
  destruct (import_env_ok_dialect s raw himp) as [d hd].
  assert (round : forall f : F (spec_of d), parse_d (spec_of d) s = Some f -> admitted d f = true ->
      back_d (spec_of d) f Σt = Some (norm_d (spec_of d) f) /\
      (forall Σ', back_d (spec_of d) f Σ' = Some (norm_d (spec_of d) f) -> back_equiv_d (spec_of d) Σt Σ') /\
      equiv_d (spec_of d) f (norm_d (spec_of d) f) /\
      decls_in_d d f Σt /\
      decls_cover_d d f Σt).
  { intros f hp adm. pose proof (parse_wf_d (spec_of d) s f hp) as hwf.
    assert (hb : back_d (spec_of d) f Σt = Some (norm_d (spec_of d) f) /\
      equiv_d (spec_of d) f (norm_d (spec_of d) f) /\ decls_in_d d f Σt /\ decls_cover_d d f Σt).
    { destruct d; cbn in f, hp, adm, hwf |- *.
      - destruct (import_env_ok_inv s raw himp) as [hp'|[f' [hl _]]].
        2: { rw (detect_lean s f' hl) in hd. discriminate. }
        rw hp in hp'. injection hp' as <-.
        split; [exact (rocq_roundtrip_proved sprop f certificate Σt hwf adm hcheck)|].
        split; [apply norm_template_erased; [exact hwf|now apply norm_template_exportable|]|].
        { symmetry. now apply norm_template_idem. }
        split; [exact (rocq_decls_in sprop f certificate Σt hwf adm hcheck)|].
        exact (rocq_decls_cover sprop f certificate Σt hcheck).
      - destruct (import_env_ok_inv s raw himp) as [hp'|[f' [hl himp']]].
        { rw (detect_rocq s raw hp') in hd. discriminate. }
        rw hp in hl. injection hl as <-.
        pose proof (lean_roundtrip_proved sprop f raw certificate Σt adm himp' hcheck) as hb.
        split; [exact hb|]. split; [exact (lean_back_equiv_input f Σt hb)|].
        split; [exact (lean_decls_in f Σt hwf hb)|exact (lean_decls_cover f Σt hwf hb)]. }
    destruct hb as (hb & heq & hin & hcov).
    split; [exact hb|]. split; [|split; [exact heq|split; [exact hin|exact hcov]]].
    intros Σ' hb'. exact (DialectSpec.back_inj_d (spec_of d) f Σt Σ' _ hb hb'). }
  assert (hpf : exists f : F (spec_of d), parse_d (spec_of d) s = Some f).
  { destruct (import_env_ok_inv s raw himp) as [hp|[f [hp _]]]; destruct d.
    - now exists raw.
    - rw (detect_rocq s raw hp) in hd. discriminate.
    - rw (detect_lean s f hp) in hd. discriminate.
    - now exists f. }
  destruct hpf as [f hp].
  exists d, f, raw, Σt. do 9 (split; [assumption|]). exact (round f hp).
Qed.

(** The two instances of [unified_roundtrip], clause for clause.  After
    the run ([parse], import, check, (R1), the printed output) comes the
    round trip under the admissibility hypothesis of the dialect, in the
    order (R2) read-back, (R2) uniqueness, (R4) equivalence of the input
    and its normal form, (R3) in, (R3) cover; then, for [rocq4all], its
    extras. *)

(** The [rocq4all] instance.  An accepted [rocq4all] file is imported as
    the environment [f] it parses to, and the checker returns
    [Σt = kernel_env_view f].  If [f] is admissible: (R2) the read-back
    of [Σt] is [norm_template f], and every environment with that
    read-back is [env_erased] to [Σt]; (R4) [f] is [env_erased] to
    [norm_template f]; (R3) every declaration of [f] is in [Σt] up to the
    erasure ([rocq_decl_in]), and every declaration of [Σt] is one of [f]
    ([rocq_entry]).  Extras, for [rocq4all] only: if [f] is admissible,
    [f] and [Σt] are themselves equal up to the erasure; on every
    accepted input, [f] and [Σt] are equal up to the erasure once
    constructors name their own block ([kernel_name_env]); and if the
    view leaves every type of [f] unchanged ([types_plain], which implies
    admissible), every declaration of [f] is in [Σt] with the same types
    ([rocq_decl_verbatim]).  (R4) and (R3) cover hold without the
    admissibility hypothesis ([norm_template_erased],
    [rocq_decls_cover]). *)
Corollary unified_roundtrip_rocq {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop certificate s h out :
  detect_dialect s = Some DRocq ->
  unified_main sprop certificate s h = CheckAccepted out ->
  exists f Σt,
    parse_env s = Some f /\ import_env s ↦ ImportOk f /\
    check_template_kernel_environment sprop f certificate = Some Σt /\
    kernel_checked Σt /\
    Σt = kernel_env_view f /\
    out = print_env Σt /\ parse_env out = Some (canon_env Σt) /\ reprint out = Some out /\
    (rocq_admissible f = true ->
      back_rocq f Σt = Some (norm_template f) /\
      (forall Σ', back_rocq f Σ' = Some (norm_template f) -> env_erased Σt Σ') /\
      env_erased f (norm_template f) /\
      (forall kd, In kd f.(Ast.Env.declarations) -> rocq_decl_in Σt kd) /\
      (forall k d, In (k, d) Σt.(Ast.Env.declarations) -> rocq_entry f k d)) /\
    (* extras *)
    (rocq_admissible f = true -> env_erased f Σt) /\
    env_erased (kernel_name_env f) (kernel_name_env Σt) /\
    (types_plain f = true -> rocq_admissible f = true /\
      forall kd, In kd f.(Ast.Env.declarations) -> rocq_decl_verbatim Σt kd).
Proof.
  intros hd e. destruct (unified_roundtrip sprop certificate s h out e)
    as (d & f & raw & Σt & hd' & hp & himp & hcheck & hk & hview & hout & hpo & hre & hround).
  rw hd in hd'. injection hd' as <-. cbn in f, hp, hround.
  pose proof (hasdef_fun _ _ _ himp (import_env_rocq s f hp)) as e'. injection e' as ->.
  pose proof (parse_env_exportable s f hp) as hf.
  exists f, Σt.
  do 8 (split; [assumption|]). split; [exact hround|].
  split; [intros adm; exact (rocq_erased sprop f certificate Σt hf adm hcheck)|].
  split; [exact (rocq_named_erased sprop f certificate Σt hf hcheck)|].
  intros plain. split; [exact (rocq_types_admissible f plain)|].
  exact (rocq_decls_verbatim sprop f certificate Σt plain hcheck).
Qed.

(** The Lean instance.  An accepted Lean export [f] is translated to an
    environment [raw] the checker accepts, and the checker returns
    [Σt = kernel_env_view raw].  If [f] is admissible
    ([LeanAdmissible.lean_admissible]): (R2) the Lean file read back from
    [Σt] ([back_lean]; each specialisation at a sort mask compared with
    the input's declaration at that mask) is the normal form
    [norm_lean f] ([LeanNorm]), and every environment with that read-back
    is [lean_back_equiv] to [Σt] ([LeanBackInj.lean_back_inj],
    [lean_back_cover]); (R4) [f] is [lean_equiv] to [norm_lean f]
    ([LeanEquiv]: names that render alike, levels of equal value,
    literals as [Nat.succ] chains, eta-expanded heads, the order of
    declarations, recursors and rules, the binder names of constructor
    parameters and the theorem flag; nothing else,
    [LeanEquiv.norm_lean_equiv]); (R3) every declaration of the normal
    form of [f] is in [Σt] at sort mask 0 with its type, body and
    recursor rules read back exactly, and its constructor types in normal
    form once the block is named ([lean_decl_in]), and every declaration of [norm_template Σt] is one
    of these, a specialisation of one at another mask, a fixed quotient
    primitive or a certificate ([lean_entry]).  No extras: a Lean export
    is not an environment, so there is no counterpart of the [rocq4all]
    extras, which relate the input and [Σt] directly. *)
Corollary unified_roundtrip_lean {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop certificate s h out :
  detect_dialect s = Some DLean ->
  unified_main sprop certificate s h = CheckAccepted out ->
  exists f raw Σt,
    parse_lean s = Some f /\ import_lean f ↦ ImportOk raw /\
    check_template_kernel_environment sprop raw certificate = Some Σt /\
    kernel_checked Σt /\
    Σt = kernel_env_view raw /\
    out = print_env Σt /\ parse_env out = Some (canon_env Σt) /\ reprint out = Some out /\
    (lean_admissible f = true ->
      back_lean f Σt = Some (norm_lean f) /\
      (forall Σ', back_lean f Σ' = Some (norm_lean f) -> lean_back_equiv Σt Σ') /\
      lean_equiv f (norm_lean f) /\
      (forall x, In x (lean_norm_decls f) -> lean_decl_in Σt x) /\
      (forall k d, In (k, d) (norm_template Σt).(Ast.Env.declarations) -> lean_entry Σt f k d)).
Proof.
  intros hd e. destruct (unified_roundtrip sprop certificate s h out e)
    as (d & f & raw & Σt & hd' & hp & himp & hcheck & hk & hview & hout & hpo & hre & hround).
  rw hd in hd'. injection hd' as <-. cbn in f, hp, hround.
  rw (import_env_lean_eq s f hp) in himp.
  exists f, raw, Σt.
  do 8 (split; [assumption|]). exact hround.
Qed.
