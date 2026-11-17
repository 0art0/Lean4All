(* Distributed under the terms of the MIT license. *)
(** Opt-in compatibility checking in a visibly extended theory. The old
    [WellFounded.fixF_eq] proof is replaced by an axiom only after its standard
    signature is checked. All output types and other bodies still pass the
    unchanged kernel checker. No Lean source read-back theorem is claimed. *)
From Stdlib Require Import List.
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Export Require Import ExportJsonEnv LeanAst LeanQuotient LeanTranslate
 LeanStream LeanIncrementalStream LeanAccessibilityCompatibility ImportUnified.
From MetaRocq.SafeChecker Require Import TemplateIncrementalLean TemplateIncrementalKernel
 TemplateNestedKernel TemplateDirectKernelEnvironment TemplateExportPipeline TemplateGuardSpecification.
Import ListNotations.
Local Open Scope ires_scope.

Fixpoint accessibility_assume_declarations ds : ires (list xdecl) :=
 match ds with
 | [] => IOk []
 | d::ds => ilet d := accessibility_assume_declaration d in
   ilet ds := accessibility_assume_declarations ds in IOk (d::ds)
 end.
Definition accessibility_pending pending decl : ires pending_state :=
 match pending with
 | IOk (state,groups) =>
   let count := incremental_record_count decl in
   ilet recent := accessibility_assume_declarations (firstn count state.(rs_decls)) in
   IOk (IOk ({| rs_names := state.(rs_names); rs_levels := state.(rs_levels);
     rs_exprs := state.(rs_exprs); rs_reserved := state.(rs_reserved);
     rs_decls := recent ++ skipn count state.(rs_decls) |},groups))
 | _ => IOk pending
 end.
Section Compatibility.
Context {tgc : TemplateGuardChecker} (sprop : bool).
Definition accessibility_consume pending decl (state : incremental_lean_state sprop) :=
 match accessibility_pending pending decl with
 | IOk prepared => incremental_consume sprop prepared decl state
 | IReject msg | IDecline msg =>
   p_ret {| incremental_symbols := (incremental_symbols sprop state);
     incremental_strings := (incremental_strings sprop state);
     incremental_translated := (incremental_translated sprop state);
     incremental_waiting := (incremental_waiting sprop state);
     incremental_failed := Some (ImportRejected msg);
     incremental_prefix := (incremental_prefix sprop state) |}
 end.
Definition accessibility_lean_main source : partial checker_outcome :=
 p_bind (incremental_lean accessibility_consume source (incremental_lean_initial sprop))
   (fun read => match read with
   | None => p_ret CheckParseError
   | Some (IReject msg,_) => p_ret (CheckImportRejected msg)
   | Some (IDecline msg,_) => p_ret (CheckDeclined msg)
   | Some (IOk (_,groups),state) =>
     p_bind (incremental_finish sprop groups state)
       (fun finished => p_ret (incremental_outcome sprop source finished))
   end).
Theorem accessibility_lean_main_resolution source out :
 accessibility_lean_main source ↦ CheckAccepted out ->
 exists resolved groups, parse_resolve_lean source = Some (IOk (resolved,groups)).
Proof.
 unfold accessibility_lean_main. intro run.
 apply hasdef_bind_inv in run as [read [scanned run]].
 destruct read as [[resolved state]|]; [|now apply hasdef_ret_inv in run].
 destruct resolved as [[resolved groups]|msg|msg]; try (now apply hasdef_ret_inv in run).
 exists resolved,groups. now eapply incremental_lean_resolution.
Qed.

Theorem accessibility_lean_main_reference source out :
 accessibility_lean_main source ↦ CheckAccepted out ->
 exists raw checked,
  run_template_nested_kernel_environment sprop raw ↦ Some checked /\
  out = print_env checked.
Proof.
 unfold accessibility_lean_main. intro run.
 apply hasdef_bind_inv in run as [read [scanned run]].
 destruct read as [[resolved state]|]; [|now apply hasdef_ret_inv in run].
 destruct resolved as [[resolved groups]|msg|msg]; try (now apply hasdef_ret_inv in run).
 apply hasdef_bind_inv in run as [finished [checked returned]].
 apply hasdef_ret_inv in returned. now eapply incremental_outcome_reference.
Qed.
Corollary accessibility_lean_main_checked {gc : PCUICGuard.GuardChecker}
 (certificate : direct_kernel_environment_certificate sprop) source out :
 accessibility_lean_main source ↦ CheckAccepted out ->
 exists checked, kernel_checked checked /\ out = print_env checked.
Proof.
 intro accepted.
 destruct (accessibility_lean_main_reference _ _ accepted)
   as [raw [checked [run printed]]].
 exists checked. split; [|exact printed].
 exact (run_template_nested_kernel_environment_sound sprop raw certificate checked run).
Qed.
End Compatibility.
