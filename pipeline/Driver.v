(* Distributed under the terms of the MIT license. *)
(** Extraction of the partial import, nested-check, print pipeline.

    [streamed_main] is equal to [run_unified_main]. Acceptance soundness and
    the admissible round trip are proved under a kernel certificate; no
    certificate or global termination assumption is a runtime argument.
    A completed refusal is CheckRejected. Nontermination has no verdict.

    Lean input uses structural recursion checks, including descent through
    constructor cases and verified list eliminators. Rocq input retains the
    shape-only guard for self-checking. Soundness still requires the guard
    and kernel certificates, including the additional typing obligations.
    Rocq extraction, OCaml primitive realizations, derived-index/preparation
    sharing, syntax-sharing realizations, and the shell are trusted.
    Diagnostics do not change the verdict. *)
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config Kernames.
From MetaRocq.Pipeline Require NatLitExtract DeclarationIndexExtract SyntaxSharingExtract.
From MetaRocq.PCUIC Require Import PCUICGuard PCUICBodyWeakeningEnv.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectKernelEnvironment
  TemplateExportPipeline TemplateNestedExportPipeline TemplateNestedKernel TemplateKernelViewErase
  TemplateRocqRoundtrip TemplateIncrementalLean TemplateIncrementalRocq TemplateIncrementalVerdict
  TemplateSealedKernel TemplateIncrementalLeanSealed TemplateDirectInductiveCorrectness
  TemplateLNSealedKernel TemplateIncrementalLeanLN.
From MetaRocq.SafeChecker.GuardChecker Require Import TemplateDirectUnguardedGuard TemplateLeanGuard.
From MetaRocq.SafeChecker Require Import TemplateDirectCheck TemplateDirectInductive
  TemplateDirectEnvCheck TemplateNestedUniformPositivity TemplateConversionLazyDeltaCorrectness.
From MetaRocq.PCUIC Require PCUICEnvUniverses.
Import TemplateLazyDeltaCorrectness.
From MetaRocq.Export Require LeanStringPrimitive ExportJsonEnv LeanFormat LeanTranslate LeanMutualTranslate LeanStringTranslate LeanStringComparison ImportUnified DialectSpec LeanStream LeanAdmissible.
Import LeanTranslate(import_result(..)).
Import ImportUnified(dialect(..), detect_dialect, import_env, reprint).
From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlChar ExtrOCamlInt63
  ExtrOCamlFloats ExtrOCamlPString ExtrOCamlPArray.

(** Primitive arrays are the kernel's persistent arrays. The stock directive
    of [ExtrOCamlPArray] prints the type parameter twice in interfaces;
    the two lines below restate it. *)
Extract Constant PrimArray.array "'a" => "Parray.t".
Extraction Inline PrimArray.array.

(** Compact trusted representation, preserving the two string constructors
    and their eliminator. The parser itself remains extracted Rocq code. *)
Extract Inductive bytestring.String.t => "Byte_string.t"
  [ "Byte_string.empty" "Byte_string.cons" ] "Byte_string.case".
Extract Constant bytestring.String.append => "Byte_string.append".
Extract Constant bytestring.String.eqb => "Byte_string.eqb".
Extract Constant bytestring.String.compare =>
  "(fun a b -> match Byte_string.compare a b with 0 -> Eq | n -> if n < 0 then Lt else Gt)".

(** Exact native realizations of bounded byte packing and canonical UTF-8 decoding. *)
Extract Constant LeanStringPrimitive.primitive_payload => "Lean_string_runtime.primitive_payload".
Extract Constant LeanStringPrimitive.literal_payload => "Lean_string_runtime.literal_payload".

(** ** The executable *)

(** Both executable builds use this guard for Lean. Only a detected Rocq
    export selects the shape-only compatibility path. In particular, the
    absence of a command-line dialect flag never disables the guard. *)
Definition executable_template_guard : TemplateGuardChecker :=
  lean_template_guard.

Definition executable_guard_for (source : option dialect) : TemplateGuardChecker :=
  match source with
  | Some DRocq => direct_unguarded_template_guard
  | _ => executable_template_guard
  end.

(** The fused reader and original reader give the same partial pipeline. *)
Definition streamed_main {tgc : TemplateGuardChecker} sprop s : partial checker_outcome :=
  p_bind (LeanStream.import_env_stream s) (run_outcome_of_import sprop s).

(** Opt-in declaration-at-a-time execution. Its accepted prefix carries an
    observation of the same kernel checker. The ordinary read-back theorem
    below continues to describe [streamed_main], not the incremental Lean importer. Rocq execution preserves exact parser
    resolution and observes the same checker on the parsed environment. *)
Definition incremental_main {tgc : TemplateGuardChecker} sprop s : partial checker_outcome :=
 match detect_dialect s with
 | Some DLean => incremental_lean_main sprop s
 | Some DRocq => incremental_rocq_main sprop s
 | _ => streamed_main sprop s
 end.

(** No-output incremental checking runs the same parser and kernel, retaining
    all diagnostics. Its acceptance payload is empty rather than serialized.
    For Lean it stores sealable constants (theorems and [opaque] declarations)
    without their bodies once the retroknowledge is complete, see
    [incremental_lean_sealed_verdict]; Rocq and other inputs run exactly the
    output path's computation. *)
Definition incremental_verdict {tgc : TemplateGuardChecker} sprop s : partial checker_outcome :=
 match detect_dialect s with
 | Some DLean => incremental_lean_sealed_verdict sprop s
 | Some DRocq => incremental_rocq_verdict sprop s
 | _ => discard_run (streamed_main sprop s)
 end.
(** Outside Lean the verdict is the output path's outcome without its payload. *)
Theorem incremental_verdict_reference {tgc : TemplateGuardChecker} sprop s result :
 detect_dialect s <> Some DLean ->
 incremental_verdict sprop s ↦ result <-> exists full,
 incremental_main sprop s ↦ full /\ result = discard_checked_output full.
Proof.
 unfold incremental_verdict,incremental_main.
 destruct (detect_dialect s) as [[]|]; intros notlean.
 - apply incremental_rocq_verdict_reference.
 - now destruct notlean.
 - apply discard_run_reference.
Qed.

(** For Lean an accepted verdict means that the stored environment, in which
    sealed constants have no body, is the output of the sealed kernel run and
    is kernel checked, and so is the same environment with every sealed body
    given back. *)
Theorem incremental_verdict_lean_sound {gc : GuardChecker} {tgc : TemplateGuardChecker}
 (gbs : forall cf, @GuardBodyStable cf gc) sprop
 (certificate : direct_kernel_environment_certificate sprop) s payload :
 detect_dialect s = Some DLean ->
 incremental_verdict sprop s ↦ CheckAccepted payload ->
 exists raw stored checked_full,
   run_template_sealed_kernel_environment sprop raw ↦ Some stored /\
   kernel_checked stored /\ kernel_checked checked_full /\
   stored.(Ast.Env.universes) = checked_full.(Ast.Env.universes) /\
   stored.(Ast.Env.retroknowledge) = checked_full.(Ast.Env.retroknowledge) /\
   map fst stored.(Ast.Env.declarations) = map fst checked_full.(Ast.Env.declarations).
Proof.
 unfold incremental_verdict. intros ->.
 exact (incremental_lean_sealed_verdict_checked gbs sprop certificate s payload).
Qed.

(** Opt-in ([--ln]) no-output checking in which each Lean declaration is
    checked by the fuel-free locally nameless checker
    ([TemplateIncrementalLeanLN]); other inputs run [incremental_verdict]. *)
Definition incremental_ln_verdict {tgc : TemplateGuardChecker} sprop s : partial checker_outcome :=
 match detect_dialect s with
 | Some DLean => incremental_lean_ln_verdict sprop s
 | _ => incremental_verdict sprop s
 end.

(** A typed boundary for the two-phase driver. The translation program is
    built once from the complete export and reused through the import. *)
Definition template_first_translation_program syms sks groups policy (strings : bool) :=
 let base := LeanMutualTranslate.mutual_step_with syms groups sks policy in
 if strings then LeanStringTranslate.primitive_string_step syms
   (LeanStringComparison.string_comparison_step syms base) else base.

Definition template_first_translate program state declaration :
    partial (LeanQuotient.ires LeanTranslate.istate) :=
  p_bind (@LeanTranslate.translator_pfix LeanTranslate.call LeanTranslate.cret
    program (LeanTranslate.CImport state (declaration :: nil)))
    (fun result : LeanQuotient.ires LeanTranslate.istate => p_ret result).

(** The index travels with the exact prefix returned by the checker. A
    temporary signature never becomes part of that prefix. *)
Record template_first_prefix := {
  batch_checked : Ast.Env.global_declarations;
  batch_index : option (DeclarationIndexExtract.checked_prefix_indices batch_checked)
}.

Definition template_first_observer :=
  kername -> Ast.Env.global_declarations ->
  partial (option template_first_prefix) -> partial (option template_first_prefix).

Definition template_first_worker :=
  Ast.Env.global_declarations -> kername -> Ast.Env.global_decl ->
  partial (option Ast.Env.global_decl).

Definition template_first_check_step (worker : template_first_worker) seal
    (observe : template_first_observer) prefix kn raw :
    partial (option template_first_prefix) :=
  let ds := batch_checked prefix in
  let check := DeclarationIndexExtract.with_checked_prefix ds (batch_index prefix)
    (fun _ => worker ds kn raw) in
  observe kn ds (direct_bind check (fun checked =>
    let sealed := template_seal_decl seal checked in
    p_ret (Some {| batch_checked := (kn, sealed) :: ds;
                  batch_index := option_map (DeclarationIndexExtract.checked_prefix_extend ds kn sealed)
                    (batch_index prefix) |}))).

Fixpoint template_first_replay worker seal observe
    (todo : Ast.Env.global_declarations) prefix : partial (option Ast.Env.global_declarations) :=
  match todo with
  | nil => p_ret (Some (batch_checked prefix))
  | (kn, raw) :: rest => direct_bind (template_first_check_step worker seal observe prefix kn raw)
      (template_first_replay worker seal observe rest)
  end.

Definition template_first_check source sprop (raw : Ast.Env.global_env) (carry : bool) observe :=
  if PCUICEnvUniverses.on_global_univs_dec raw.(Ast.Env.universes) then
  let guard := @template_recursive_guard (executable_guard_for source) in
  let check_ind := ln_nested_inductive sprop guard template_uniform_positivity_check in
  let worker := ln_declaration sprop (direct_completed_guard guard) check_ind
    raw.(Ast.Env.universes) raw.(Ast.Env.retroknowledge) in
  template_first_replay worker (sealing_enabled raw.(Ast.Env.retroknowledge)) observe
    (List.rev_append raw.(Ast.Env.declarations) nil)
    {| batch_checked := nil;
       batch_index := if carry then Some DeclarationIndexExtract.checked_prefix_empty else None |}
  else p_ret None.

Lemma template_first_replay_accepts sprop guard check_ind u retro seal observe
    (observes : forall kn ds p, observe kn ds p = p) todo prefix raws checked :
  ln_direct_sealed_declarations sprop guard check_ind u retro seal raws ↦ Some (batch_checked prefix) ->
  template_first_replay (ln_declaration sprop guard check_ind u retro) seal observe todo prefix ↦ Some checked ->
  ln_direct_sealed_declarations sprop guard check_ind u retro seal (List.rev todo ++ raws)%list ↦ Some checked.
Proof.
  induction todo as [|[kn raw] rest IH] in prefix, raws, checked |- *.
  - intros base run. apply hasdef_ret_inv in run. now inversion run.
  - intros base run. cbn [template_first_replay] in run.
    unfold direct_bind at 1 in run.
    apply hasdef_bind_inv in run as [[next|] [step run]]; [|now apply hasdef_ret_inv in run].
    unfold template_first_check_step in step. rewrite observes in step.
    unfold DeclarationIndexExtract.with_checked_prefix, direct_bind in step.
    apply hasdef_bind_inv in step as [[view|] [worker result]]; [|now apply hasdef_ret_inv in result].
    apply hasdef_ret_inv in result. inversion result; subst next.
    cbn [List.rev]. rewrite <- List.app_assoc.
    eapply (IH _ ((kn, raw) :: raws)%list checked); [|exact run].
    cbn [ln_direct_sealed_declarations]. unfold direct_bind.
    eapply hasdef_bind; [exact base|].
    eapply hasdef_bind; [exact worker|apply hasdef_ret].
Qed.

(** Replay of an already translated export has the sealed kernel's
    acceptance semantics, including the final universe/retroknowledge view. *)
Theorem template_first_check_accepts source sprop raw carry observe checked :
  (forall kn ds p, observe kn ds p = p) ->
  template_first_check source sprop raw carry observe ↦ Some checked ->
  @run_template_ln_sealed_kernel_environment (executable_guard_for source) sprop raw ↦
    Some (direct_prefix raw.(Ast.Env.universes) raw.(Ast.Env.retroknowledge) checked).
Proof.
  intros observes.
  unfold template_first_check, run_template_ln_sealed_kernel_environment,
    ln_nested_sealed_environment, ln_direct_sealed_environment.
  destruct PCUICEnvUniverses.on_global_univs_dec; intro run.
  2: now apply hasdef_ret_inv in run.
  set (initial := {| batch_checked := nil;
    batch_index := if carry then Some DeclarationIndexExtract.checked_prefix_empty else None |}) in run.
  pose proof (template_first_replay_accepts _ _ _ _ _ _ _ observes _ initial nil _
    (hasdef_ret _ _) run) as exact_run.
  rewrite <- List.rev_alt in exact_run.
  rewrite List.rev_involutive, List.app_nil_r in exact_run.
  unfold direct_bind. eapply hasdef_bind; [exact exact_run|apply hasdef_ret].
Qed.

Theorem template_first_check_sound {gc : GuardChecker} source
    (gbs : forall cf, @GuardBodyStable cf gc) sprop
    (certificate : @direct_kernel_environment_certificate gc (executable_guard_for source) sprop)
    raw carry observe checked :
  (forall kn ds p, observe kn ds p = p) ->
  template_first_check source sprop raw carry observe ↦ Some checked ->
  kernel_checked (direct_prefix raw.(Ast.Env.universes) raw.(Ast.Env.retroknowledge) checked).
Proof.
  intros observes run.
  destruct (run_template_ln_sealed_kernel_environment_sound (tgc := executable_guard_for source)
    gbs sprop raw certificate _
    (template_first_check_accepts source sprop raw carry observe checked observes run))
    as [[cf [Σ [valid [translated]]]]].
  apply sq. exists cf, Σ. exact (valid, translated).
Qed.

Theorem incremental_ln_verdict_reference {tgc : TemplateGuardChecker} sprop s :
 detect_dialect s <> Some DLean -> incremental_ln_verdict sprop s = incremental_verdict sprop s.
Proof.
 unfold incremental_ln_verdict. destruct (detect_dialect s) as [[]|]; intros notlean; try reflexivity.
 now destruct notlean.
Qed.

(** For Lean an accepted [--ln] verdict means the same as for
    [incremental_verdict_lean_sound], for the run of the sealed kernel whose
    per-declaration check is the locally nameless one. *)
Theorem incremental_ln_verdict_lean_sound {gc : GuardChecker} {tgc : TemplateGuardChecker}
 (gbs : forall cf, @GuardBodyStable cf gc) sprop
 (certificate : direct_kernel_environment_certificate sprop) s payload :
 detect_dialect s = Some DLean ->
 incremental_ln_verdict sprop s ↦ CheckAccepted payload ->
 exists raw stored checked_full,
   run_template_ln_sealed_kernel_environment sprop raw ↦ Some stored /\
   kernel_checked stored /\ kernel_checked checked_full /\
   stored.(Ast.Env.universes) = checked_full.(Ast.Env.universes) /\
   stored.(Ast.Env.retroknowledge) = checked_full.(Ast.Env.retroknowledge) /\
   map fst stored.(Ast.Env.declarations) = map fst checked_full.(Ast.Env.declarations).
Proof.
 unfold incremental_ln_verdict. intros ->.
 exact (incremental_lean_ln_verdict_checked gbs sprop certificate s payload).
Qed.

Theorem streamed_main_equiv {tgc : TemplateGuardChecker} sprop s :
  streamed_main sprop s = run_unified_main sprop s.
Proof.
  unfold streamed_main, run_unified_main. now rewrite LeanStream.import_env_stream_spec.
Qed.

Import DialectSpec(F, spec_of, parse_d, back_d, norm_d, back_equiv_d, equiv_d).
Import ExportJsonEnv(print_env, parse_env, canon_env).
Import TemplateKernelView(kernel_env_view).
Corollary streamed_roundtrip {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop (certificate : direct_kernel_environment_certificate sprop) s out :
  streamed_main sprop s ↦ CheckAccepted out ->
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
  rewrite streamed_main_equiv. apply (run_unified_roundtrip sprop certificate).
Qed.

(** ** Bisection (diagnostics only)

    The declarations of [Σ] are newest first; [prefix Σ k] keeps the [k]
    oldest.  The binary search keeps a [lo] whose prefix is accepted (the
    empty one, at first) and a [hi] whose prefix is rejected (the whole
    environment), and returns the first rejected prefix length [k] with
    the name of its newest declaration. *)
Definition prefix (Σ : Ast.Env.global_env) (k : nat) : Ast.Env.global_env :=
  let ds := Σ.(Ast.Env.declarations) in
  {| Ast.Env.universes := Σ.(Ast.Env.universes);
     Ast.Env.declarations := skipn (#|ds| - k) ds;
     Ast.Env.retroknowledge := Σ.(Ast.Env.retroknowledge) |}.

Section Diagnostics.
Context {tgc : TemplateGuardChecker} (sprop : bool).

Definition accepts (Σ : Ast.Env.global_env) : partial bool :=
  p_bind (run_template_nested_kernel_environment sprop Σ)
    (fun result => p_ret (match result with Some _ => true | None => false end)).

Fixpoint bisect_search (Σ : Ast.Env.global_env) (steps lo hi : nat) : partial nat :=
  match steps with
  | 0 => p_ret hi
  | S steps =>
    if hi - lo <=? 1 then p_ret hi else
    let mid := Nat.div (lo + hi) 2 in
    p_bind (accepts (prefix Σ mid)) (fun accepted =>
      if accepted then bisect_search Σ steps mid hi else bisect_search Σ steps lo mid)
  end.

Definition bisect (s : string) : partial (option (nat * string)) :=
  p_bind (import_env s) (fun imported => match imported with
  | ImportOk Σ =>
    let ds := Σ.(Ast.Env.declarations) in
    p_bind (accepts Σ) (fun accepted => if accepted then p_ret None else
      p_bind (bisect_search Σ #|ds| 0 #|ds|) (fun k => p_ret (
        match nth_error ds (#|ds| - k) with
        | Some (kn, _) => Some (k, string_of_kername kn) | None => None end)))
  | _ => p_ret None
  end).

Definition explain (s : string) : partial (option (string * string * string)) :=
  p_bind (import_env s) (fun imported => match imported with
  | ImportOk Σ => p_bind (run_template_nested_kernel_environment sprop Σ) (fun checked => p_ret (
    match checked with
    | Some Σt => match ExportJsonEnv.parse_env s, LeanFormat.parse_lean s with
      | Some f, _ => DialectSpec.first_mismatch_rocq f Σt
      | None, Some f => DialectSpec.first_mismatch_lean f Σt
      | _, _ => None end
    | None => None end))
  | _ => p_ret None
  end).
End Diagnostics.

(** ** The back-translation of an accepted file (diagnostics only)

    [back_of s out]: the read-back ([DialectSpec.back_d]) of the output
    [out] of an accepted input [s], printed in the dialect of [s] (for a
    Lean input, a lean4export 3.1 file).  [out] parses to the canonical
    form of the environment [Σt] the checker returned, and the read-back
    does not see the canonical form ([DialectSpec.back_d_canon]): this is
    the read-back of [Σt]. *)
Definition back_of (s out : string) : option string :=
  match ImportUnified.detect_dialect s, ExportJsonEnv.parse_env out with
  | Some d, Some Σ =>
    let D := DialectSpec.spec_of d in
    match DialectSpec.parse_d D s with
    | Some f => option_map (DialectSpec.print_d D) (DialectSpec.back_d D f Σ)
    | None => None
    end
  | _, _ => None
  end.

(** ** What an accepted [rocq4all] file is (reported, not a verdict)

    [plain_report s]: for a [rocq4all] file [s] that parses to [f],
    [Some (types_plain f, rocq_admissible f)]: whether the checked
    environment has the declarations of [f] with their types
    ([TemplateRocqRoundtrip.rocq_decls_verbatim]), and whether it is [f]
    up to the erasure ([rocq_decls_in], [rocq_roundtrip_proved]); both are
    computed from [f] alone. *)
Definition plain_report (s : string) : option (bool * bool) :=
  match ImportUnified.detect_dialect s, ExportJsonEnv.parse_env s with
  | Some ImportUnified.DRocq, Some f => Some (types_plain f, rocq_admissible f)
  | _, _ => None
  end.

(** ** What an accepted Lean export is (reported, not a verdict)

    [lean_report s]: for a Lean export [s] that parses to [f],
    [Some (lean_admissible f)]: whether its round trip is proved
    ([TemplateLeanRoundtrip.lean_roundtrip_proved]); computed from [f]
    alone. *)
Definition lean_report (s : string) : option bool :=
  match ImportUnified.detect_dialect s, LeanFormat.parse_lean s with
  | Some ImportUnified.DLean, Some f => Some (LeanAdmissible.lean_admissible f)
  | _, _ => None
  end.

(** Telemetry observes completed prefix extensions; it never supplies results. *)
Extract Constant TemplateIncrementalKernel.incremental_declaration_progress =>
  "Declaration_progress.watch".

Extract Constant TemplateIncrementalKernel.incremental_environment_progress =>
  "Declaration_progress.watch_environment".
