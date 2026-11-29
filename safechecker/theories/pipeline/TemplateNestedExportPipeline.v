(* Distributed under the terms of the MIT license. *)
(** Import, nested check, and print, as a partial computation. The runtime
    entry requires neither a kernel certificate nor a termination proof.
    Certificates are hypotheses of acceptance soundness only. A completed
    refusal returns CheckRejected; a divergent run returns no outcome. *)
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuard.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectInductiveCorrectness TemplateDirectKernelEnvironment
  TemplateExportSupport TemplateKernelView TemplateKernelViewErase TemplateRocqRoundtrip TemplateLeanRoundtrip.
From MetaRocq.Template Require Ast.
From MetaRocq.Export Require ExportJsonEnv LeanFormat LeanQuotient LeanTranslate LeanImport LeanNorm LeanBack ImportUnified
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
Import LeanTranslate(import_result(..), resolve).
Import LeanImport(import_lean).
Import ImportUnified(dialect(..), detect_dialect, import_env, detect_rocq, detect_lean,
  import_env_rocq, import_env_lean_eq, import_env_ok_inv, reprint, reprint_print_env, hasdef_bind_inv,
  hasdef_ret_inv, hasdef_fun).
From Stdlib Require Import ssreflect ssrbool.

Set Default Goal Selector "!".
Local Open Scope type_scope.


From MetaRocq.SafeChecker Require Import TemplateExportPipeline TemplateNestedKernel.

Definition run_outcome_of_import {tgc : TemplateGuardChecker} sprop s r : partial checker_outcome :=
  match r with
  | ImportOk raw => p_bind (run_template_nested_kernel_environment sprop raw)
      (fun checked => p_ret (match checked with
       | Some Σt => export_checked s Σt | None => CheckRejected end))
  | ImportParseError => p_ret CheckParseError
  | ImportDeclined m => p_ret (CheckDeclined m)
  | ImportRejected m => p_ret (CheckImportRejected m)
  end.

Definition run_unified_main {tgc : TemplateGuardChecker} sprop s : partial checker_outcome :=
  p_bind (import_env s) (run_outcome_of_import sprop s).

Lemma nested_checked_import_exportable {gc : GuardChecker} {tgc : TemplateGuardChecker}
    sprop (certificate : direct_kernel_environment_certificate sprop) s raw Σt :
  import_env s ↦ ImportOk raw ->
  run_template_nested_kernel_environment sprop raw ↦ Some Σt ->
  exportable_env Σt = true.
Proof.
  intros himp hcheck.
  pose proof (run_template_nested_kernel_environment_view sprop raw Σt hcheck) as hview.
  destruct (import_env_ok_inv s raw himp) as [hp|[f [_ hi]]].
  - exact (rocq_checked_exportable_of_view raw Σt (parse_env_exportable s raw hp) hview).
  - eapply integrated_lean_exportable_of_view; [exact hi|exact hview|].
    destruct (run_template_nested_kernel_environment_sound sprop raw certificate Σt hcheck)
      as [[cf [Σ [wfΣ [translated]]]]].
    apply sq. exists cf, Σ. now split.
Qed.

Theorem run_unified_main_sound {gc : GuardChecker} {tgc : TemplateGuardChecker}
    sprop (certificate : direct_kernel_environment_certificate sprop) s out :
  run_unified_main sprop s ↦ CheckAccepted out ->
  exists raw Σt, import_env s ↦ ImportOk raw /\
    run_template_nested_kernel_environment sprop raw ↦ Some Σt /\
    exported_check s Σt out.
Proof.
  unfold run_unified_main. intros h.
  apply kernel_bind_inv in h as [r [himp h]].
  destruct r as [raw| | |]; cbn [run_outcome_of_import] in h;
    try (apply kernel_ret_inv in h; discriminate).
  apply kernel_bind_inv in h as [[Σt|] [hcheck h]];
    apply kernel_ret_inv in h; [|discriminate].
  exists raw, Σt. split; [exact himp|]. split; [exact hcheck|].
  eapply (export_checked_accepted_inv s Σt out
    (nested_checked_import_exportable sprop certificate s raw Σt himp hcheck)); [|exact h].
  destruct (run_template_nested_kernel_environment_sound sprop raw certificate Σt hcheck)
    as [[cf [Σ [wfΣ [translated]]]]].
  apply sq. exists cf, Σ. now split.
Qed.

Theorem run_unified_main_accepted {tgc : TemplateGuardChecker} sprop s raw Σt :
  import_env s ↦ ImportOk raw ->
  run_template_nested_kernel_environment sprop raw ↦ Some Σt ->
  run_unified_main sprop s ↦ CheckAccepted (print_env Σt).
Proof.
  intros hi hc. unfold run_unified_main. eapply hasdef_bind; [exact hi|].
  cbn [run_outcome_of_import]. eapply hasdef_bind; [exact hc|].
  destruct (import_env_ok_dialect s raw hi) as [d hd].
  unfold export_checked. rw hd. apply hasdef_ret.
Qed.

Lemma run_unified_main_rejected {tgc : TemplateGuardChecker} sprop s raw :
  import_env s ↦ ImportOk raw ->
  run_template_nested_kernel_environment sprop raw ↦ None ->
  run_unified_main sprop s ↦ CheckRejected.
Proof.
  intros hi hc. unfold run_unified_main. eapply hasdef_bind; [exact hi|].
  cbn [run_outcome_of_import]. eapply hasdef_bind; [exact hc|apply hasdef_ret].
Qed.

(** An accepted file of the dialect [d] parses to [f] and imports to
    [raw] ([f] itself for [rocq4all]); the checker returns [Σt], and
    (R1) [Σt] is the checker's view of [raw].  If [f] is [admitted]:
    (R2) the read-back of [Σt]
    ([back_d], given [f]) is the normal form of [f] ([norm_d]), and every
    environment with that read-back is [back_equiv_d] to [Σt]; (R4) [f]
    is [equiv_d] to its normal form, the read-back; (R3) the declarations
    of [f] are in [Σt] ([decls_in_d]), and [Σt] has no others
    ([decls_cover_d]). *)
Theorem run_unified_roundtrip {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop (certificate : direct_kernel_environment_certificate sprop) s out :
  run_unified_main sprop s ↦ CheckAccepted out ->
  exists d (f : F (spec_of d)) raw Σt,
    detect_dialect s = Some d /\ parse_d (spec_of d) s = Some f /\
    import_env s ↦ ImportOk raw /\
    run_template_nested_kernel_environment sprop raw ↦ Some Σt /\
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
  intros e. destruct (run_unified_main_sound sprop certificate s out e)
    as [raw [Σt [himp [hcheck [pc _]]]]].
  pose proof pc as (hk & _ & hout & hpo & _ & _ & _ & hre).
  pose proof (run_template_nested_kernel_environment_view sprop raw Σt hcheck) as hv.
  destruct hv as [hview hok].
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
        split; [exact (rocq_roundtrip_proved_of_view f Σt hwf adm (conj hview hok))|].
        split; [apply norm_template_erased; [exact hwf|now apply norm_template_exportable|]|].
        { symmetry. now apply norm_template_idem. }
        split; [exact (rocq_decls_in_of_view f Σt hwf adm (conj hview hok))|].
        exact (rocq_decls_cover_of_view f Σt (conj hview hok)).
      - destruct (import_env_ok_inv s raw himp) as [hp'|[f' [hl himp']]].
        { rw (detect_rocq s raw hp') in hd. discriminate. }
        rw hp in hl. injection hl as <-.
        assert (ordinary : LeanImport.import_lean f = LeanTranslate.import_lean f).
        { unfold lean_admissible in adm.
          destruct (resolve f) as [ds|msg|msg] eqn:resolved; try discriminate.
          destruct (canon_x ds) as [canonical|] eqn:normalized;try discriminate.
          exact (LeanImport.import_ordinary _ _ _ resolved normalized). }
        rw ordinary in himp'.
        pose proof (lean_roundtrip_of_view f raw Σt adm himp' (conj hview hok)) as hb.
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

(** The two instances of [run_unified_roundtrip], clause for clause.  After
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
Corollary run_unified_roundtrip_rocq {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop (certificate : direct_kernel_environment_certificate sprop) s out :
  detect_dialect s = Some DRocq ->
  run_unified_main sprop s ↦ CheckAccepted out ->
  exists f Σt,
    parse_env s = Some f /\ import_env s ↦ ImportOk f /\
    run_template_nested_kernel_environment sprop f ↦ Some Σt /\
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
  intros hd e. destruct (run_unified_roundtrip sprop certificate s out e)
    as (d & f & raw & Σt & hd' & hp & himp & hcheck & hk & hview & hout & hpo & hre & hround).
  rw hd in hd'. injection hd' as <-. cbn in f, hp, hround.
  pose proof (hasdef_fun _ _ _ himp (import_env_rocq s f hp)) as e'. injection e' as ->.
  pose proof (parse_env_exportable s f hp) as hf.
  exists f, Σt.
  do 8 (split; [assumption|]). split; [exact hround|].
  split; [intros adm; exact (rocq_erased sprop f Σt hf adm hcheck)|].
  split; [exact (rocq_named_erased sprop f Σt hf hcheck)|].
  intros plain. split; [exact (rocq_types_admissible f plain)|].
  exact (rocq_decls_verbatim sprop f Σt plain hcheck).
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
Corollary run_unified_roundtrip_lean {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop (certificate : direct_kernel_environment_certificate sprop) s out :
  detect_dialect s = Some DLean ->
  run_unified_main sprop s ↦ CheckAccepted out ->
  exists f raw Σt,
    parse_lean s = Some f /\ import_lean f ↦ ImportOk raw /\
    run_template_nested_kernel_environment sprop raw ↦ Some Σt /\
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
  intros hd e. destruct (run_unified_roundtrip sprop certificate s out e)
    as (d & f & raw & Σt & hd' & hp & himp & hcheck & hk & hview & hout & hpo & hre & hround).
  rw hd in hd'. injection hd' as <-. cbn in f, hp, hround.
  rw (import_env_lean_eq s f hp) in himp.
  exists f, raw, Σt.
  do 8 (split; [assumption|]). exact hround.
Qed.
