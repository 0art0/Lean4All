(* Distributed under the terms of the MIT license. *)
(** Incremental verdicts without constructing an unused serialized environment.
    Parsing, declaration checking, progress and failures are unchanged. The
    execution correspondence below retains every original result/diagnostic;
    only an accepted output payload is discarded. *)
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Export Require Import ExportJsonEnv LeanFormat LeanQuotient LeanIncrementalStream ImportUnified.
From MetaRocq.SafeChecker Require Import TemplateIncrementalLean TemplateIncrementalRocq
 TemplateIncrementalKernel TemplateGuardSpecification TemplateExportPipeline
 TemplateDirectKernelEnvironment.
Local Open Scope bs_scope.
Set Default Goal Selector "!".

Definition discard_checked_output (outcome : checker_outcome) : checker_outcome :=
 match outcome with CheckAccepted _ => CheckAccepted "" | other => other end.

Lemma return_output_map a b (same : b = discard_checked_output a) result :
 p_ret b ↦ result <-> exists full, p_ret a ↦ full /\ result = discard_checked_output full.
Proof.
 split.
 - intro observed. apply hasdef_ret_inv in observed. subst result.
   exists a. split; [apply hasdef_ret|exact same].
 - intros [full [observed same_result]]. apply hasdef_ret_inv in observed.
   subst full. rewrite same_result,<-same. apply hasdef_ret.
Qed.
Lemma bind_output_map {A} (pa : partial A) (f g : A -> partial checker_outcome)
 (maps : forall a result, g a ↦ result <->
    exists full, f a ↦ full /\ result = discard_checked_output full) result :
 p_bind pa g ↦ result <->
 exists full, p_bind pa f ↦ full /\ result = discard_checked_output full.
Proof.
 split.
 - intro observed. apply hasdef_bind_inv in observed as [a [first rest]].
   apply maps in rest as [full [rest same]]. exists full. split; [|exact same].
   eapply hasdef_bind; eassumption.
 - intros [full [observed same]]. apply hasdef_bind_inv in observed as [a [first rest]].
   eapply hasdef_bind; [exact first|]. apply maps. exists full. now split.
Qed.

Definition discard_run (run : partial checker_outcome) :=
 p_bind run (fun outcome => p_ret (discard_checked_output outcome)).
Lemma discard_run_reference run result :
 discard_run run ↦ result <-> exists full, run ↦ full /\ result = discard_checked_output full.
Proof.
 unfold discard_run. split.
 - intro observed. apply hasdef_bind_inv in observed as [full [first returned]].
   apply hasdef_ret_inv in returned. exists full. now split.
 - intros [full [first same]]. eapply hasdef_bind; [exact first|].
   rewrite same. apply hasdef_ret.
Qed.

Section Incremental.
Context {tgc : TemplateGuardChecker} (sprop : bool).
Definition lean_verdict_outcome source (state : incremental_lean_state sprop) : checker_outcome :=
 match (incremental_failed sprop state) with
 | Some (LeanTranslate.ImportRejected msg) => CheckImportRejected msg
 | Some (LeanTranslate.ImportDeclined msg) => CheckDeclined msg
 | Some _ => CheckRejected
 | None => match (incremental_prefix sprop state) with
   | None => CheckRejected
   | Some _ => match detect_dialect source with
     | Some _ => CheckAccepted "" | None => CheckRejected end
   end
 end.
Lemma lean_verdict_outcome_exact source state :
 lean_verdict_outcome source state =
 discard_checked_output (incremental_outcome sprop source state).
Proof.
 unfold lean_verdict_outcome,incremental_outcome.
 destruct (incremental_failed sprop state) as [failure|]; [now destruct failure|].
 destruct (incremental_prefix sprop state); [|reflexivity].
 unfold export_checked. now destruct (detect_dialect source).
Qed.

Definition lean_run_with (finish : incremental_lean_state sprop -> checker_outcome) source :=
 p_bind (incremental_lean (incremental_consume sprop) (fun _ state => state) source (incremental_lean_initial sprop))
  (fun read => match read with
   | None => p_ret CheckParseError
   | Some (IReject msg,_) => p_ret (CheckImportRejected msg)
   | Some (IDecline msg,_) => p_ret (CheckDeclined msg)
   | Some (IOk (_,groups),state) =>
     p_bind (incremental_finish sprop groups state) (fun finished => p_ret (finish finished))
   end).
Lemma lean_run_with_map source f g
 (maps : forall state, g state = discard_checked_output (f state)) result :
 lean_run_with g source ↦ result <-> exists full,
 lean_run_with f source ↦ full /\ result = discard_checked_output full.
Proof.
 unfold lean_run_with. apply bind_output_map. intros read outcome.
 destruct read as [[resolution state]|].
 - destruct resolution as [[resolved groups]|msg|msg]; cbn.
   + apply bind_output_map. intros finished returned. apply return_output_map,maps.
   + apply return_output_map. reflexivity.
   + apply return_output_map. reflexivity.
 - apply return_output_map. reflexivity.
Qed.
Definition incremental_lean_verdict source := lean_run_with (lean_verdict_outcome source) source.
Theorem incremental_lean_verdict_reference source result :
 incremental_lean_verdict source ↦ result <-> exists full,
 incremental_lean_main sprop source ↦ full /\ result = discard_checked_output full.
Proof.
 change (lean_run_with (lean_verdict_outcome source) source ↦ result <->
  exists full, lean_run_with (incremental_outcome sprop source) source ↦ full /\
   result = discard_checked_output full).
 apply lean_run_with_map,lean_verdict_outcome_exact.
Qed.

Definition rocq_verdict_outcome st (cache : rocq_cache sprop st) : checker_outcome :=
 match env_of_state st with
 | None => CheckParseError
 | Some _ => match (rocq_cached sprop st cache) with
   | None => CheckRejected | Some _ => CheckAccepted "" end
 end.
Lemma rocq_verdict_outcome_exact st cache :
 rocq_verdict_outcome st cache = discard_checked_output (rocq_outcome sprop st cache).
Proof.
 unfold rocq_verdict_outcome,rocq_outcome.
 destruct (env_of_state st); [now destruct (rocq_cached sprop st cache)|reflexivity].
Qed.
Definition rocq_run_with (finish : forall st, rocq_cache sprop st -> checker_outcome) source :=
 p_bind (rocq_scan sprop source) (fun scanned => p_ret (match scanned with
  | None => CheckParseError | Some packed => finish (projT1 packed) (projT2 packed) end)).
Definition incremental_rocq_verdict source := rocq_run_with rocq_verdict_outcome source.
Theorem incremental_rocq_verdict_reference source result :
 incremental_rocq_verdict source ↦ result <-> exists full,
 incremental_rocq_main sprop source ↦ full /\ result = discard_checked_output full.
Proof.
 change (rocq_run_with rocq_verdict_outcome source ↦ result <->
  exists full, rocq_run_with (rocq_outcome sprop) source ↦ full /\
   result = discard_checked_output full).
 unfold rocq_run_with. apply bind_output_map. intros [packed|] returned.
 - destruct packed as [st cache]. apply return_output_map,rocq_verdict_outcome_exact.
 - apply return_output_map. reflexivity.
Qed.
Corollary incremental_lean_verdict_checked {gc : PCUICGuard.GuardChecker}
 (certificate : direct_kernel_environment_certificate sprop) source payload :
 incremental_lean_verdict source ↦ CheckAccepted payload ->
 exists checked, kernel_checked checked.
Proof.
 intro accepted. apply incremental_lean_verdict_reference in accepted as [full [run same]].
 destruct full; try discriminate.
 destruct (incremental_lean_main_checked sprop certificate _ _ run) as [checked [sound printed]].
 now exists checked.
Qed.
Corollary incremental_rocq_verdict_checked {gc : PCUICGuard.GuardChecker}
 (certificate : direct_kernel_environment_certificate sprop) source payload :
 incremental_rocq_verdict source ↦ CheckAccepted payload ->
 exists raw checked, parse_env source = Some raw /\ kernel_checked checked.
Proof.
 intro accepted. apply incremental_rocq_verdict_reference in accepted as [full [run same]].
 destruct full; try discriminate.
 destruct (incremental_rocq_main_checked sprop certificate _ _ run)
  as [raw [checked [parsed [sound printed]]]].
 exists raw,checked. now split.
Qed.
End Incremental.
