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

Set Default Goal Selector "!".
Local Open Scope type_scope.


From MetaRocq.SafeChecker Require Import TemplateExportPipeline TemplateNestedKernelEnvironment
  TemplateNestedKernelView.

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
  - eapply lean_exportable_of_view; [exact hi|exact hview|].
    exact (run_template_nested_kernel_environment_sound sprop raw certificate Σt hcheck).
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
  exact (export_checked_accepted_inv s Σt out
    (nested_checked_import_exportable sprop certificate s raw Σt himp hcheck)
    (run_template_nested_kernel_environment_sound sprop raw certificate Σt hcheck) h).
Qed.

Theorem run_unified_main_accepted {tgc : TemplateGuardChecker} sprop s raw Σt :
  import_env s ↦ ImportOk raw ->
  run_template_nested_kernel_environment sprop raw ↦ Some Σt ->
  run_unified_main sprop s ↦ CheckAccepted (print_env Σt).
Proof.
  intros hi hc. unfold run_unified_main. eapply hasdef_bind; [exact hi|].
  cbn [run_outcome_of_import]. eapply hasdef_bind; [exact hc|].
  destruct (import_env_ok_dialect s raw hi) as [d hd].
  unfold export_checked. rewrite hd. apply hasdef_ret.
Qed.

Lemma run_unified_main_rejected {tgc : TemplateGuardChecker} sprop s raw :
  import_env s ↦ ImportOk raw ->
  run_template_nested_kernel_environment sprop raw ↦ None ->
  run_unified_main sprop s ↦ CheckRejected.
Proof.
  intros hi hc. unfold run_unified_main. eapply hasdef_bind; [exact hi|].
  cbn [run_outcome_of_import]. eapply hasdef_bind; [exact hc|apply hasdef_ret].
Qed.

(** Round-trip guarantees depend on the accepted view and typed output,
    not on the choice of positivity algorithm. *)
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
