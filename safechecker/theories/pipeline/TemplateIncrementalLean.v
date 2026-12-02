(* Distributed under the terms of the MIT license. *)
(** Incremental Lean import/check orchestration. Only complete translator
    transactions are submitted to the persistent checker. Missing dependencies
    postpone a transaction; temporary arities/signatures are never accepted.
    Parsing continues after a checking failure so later malformed input wins.
    This opt-in pipeline proves kernel acceptance, not a new Lean read-back
    theorem or an equality of translation order with the batch importer. *)
From Stdlib Require Import List Bool NArith.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames Universes BasicAst Environment.
From MetaRocq.Template Require Ast.
From MetaRocq.Export Require Import ExportJsonEnv LeanAst LeanFormat LeanQuotient
  LeanTranslate LeanMutualTranslate LeanStringTranslate LeanStringComparison LeanImport LeanStream
  LeanIncrementalStream ImportUnified.
From MetaRocq.SafeChecker Require Import TemplateIncrementalKernel
  TemplateGuardSpecification TemplateNestedKernel TemplateExportPipeline TemplateDirectKernelEnvironment.
Import ListNotations.
Local Open Scope bs_scope.
Set Default Goal Selector "!".

Definition incremental_symbol_add := (fun m d =>
    match d with
    | XDConst c => KernameMap.add (name_key (xc_name c)) (SymC c) m
    | XDQuot q => KernameMap.add (name_key (xq_name q)) (SymQ q) m
    | XDInd i =>
      let m := KernameMap.add (name_key (xi_name i)) (SymI i) m in
      let m := fold_left (fun m '(j, c) => KernameMap.add (name_key (xk_name c)) (SymK i j) m)
        (combine (seq 0 (List.length (xi_ctors i))) (xi_ctors i)) m in
      fold_left (fun m r => KernameMap.add (name_key (xrec_name r)) (SymR i r) m) (xi_recs i) m
    end).
Definition incremental_symbols_extend ds syms := fold_left incremental_symbol_add ds syms.
Lemma incremental_symbol_table ds :
 incremental_symbols_extend ds (KernameMap.empty _) = symbol_table ds.
Proof. reflexivity. Qed.

Definition incremental_record_count decl :=
 match decl with LInductive members _ _ => List.length members | _ => 1 end.

(** Find the new output before the old head. Translator output lists share
    their older tail; checking below never receives [st_globals], which also
    contains temporary signatures. A missing anchor is an internal refusal. *)
Fixpoint incremental_new_output (anchor : option kername)
 (ds : Ast.Env.global_declarations) : option Ast.Env.global_declarations :=
 match ds with
 | [] => match anchor with None => Some [] | Some _ => None end
 | (kn,d)::rest => match anchor with
   | Some old => if Kername.eqb old kn then Some [] else
       option_map (cons (kn,d)) (incremental_new_output anchor rest)
   | None => Some ds
   end
 end.
Definition incremental_output_retro state :=
 let declared name := let key := kn name 0 in
   if KernameMap.mem key state.(st_globals) then Some key else None in
 {| Retroknowledge.retro_int63 := None; Retroknowledge.retro_float64 := None;
    Retroknowledge.retro_string := None; Retroknowledge.retro_array := None;
    Retroknowledge.retro_quot := declared quot_name;
    Retroknowledge.retro_quot_mk := declared quot_mk_name;
    Retroknowledge.retro_eq := declared eq_name |}.

Section Incremental.
Context {tgc : TemplateGuardChecker} (sprop : bool).
Record incremental_lean_state := {
 incremental_symbols : symbols;
 incremental_strings : bool;
 incremental_translated : istate;
 incremental_waiting : list xdecl;
 incremental_failed : option import_result;
 incremental_prefix : option (incremental_kernel_prefix sprop)
}.
Definition incremental_lean_initial :=
 {| incremental_symbols := KernameMap.empty _; incremental_strings := false;
    incremental_translated := st_init; incremental_waiting := [];
    incremental_failed := None; incremental_prefix := Some (incremental_empty sprop) |}.

Definition incremental_translation_program syms sks groups (strings : bool) :=
 let base := mutual_step syms groups sks in
 if strings then primitive_string_step syms (string_comparison_step syms base) else base.

(** Quotient registrations describe a package. Its first emitted declaration
    cannot be checked under a half-built registration. Buffer it until complete,
    and force any unfinished package through the real checker at EOF. *)
Definition incremental_commit final state (prefix : option (incremental_kernel_prefix sprop)) :
 partial (option (incremental_kernel_prefix sprop)) :=
 let retro := incremental_output_retro state in
 let incomplete := match retro.(Retroknowledge.retro_quot) with
   | None => false
   | Some _ => match retro.(Retroknowledge.retro_quot_mk),retro.(Retroknowledge.retro_eq) with
     | Some _,Some _ => false | _,_ => true end
   end in
 if incomplete && negb final then p_ret prefix else
 match prefix with
 | None => p_ret None
 | Some prefix =>
   let anchor := match (incremental_raw sprop prefix) with [] => None | (kn,_)::_ => Some kn end in
   match incremental_new_output anchor state.(st_decls) with
   | None => p_ret None
   | Some delta => incremental_extend sprop retro delta prefix
   end
 end.

Fixpoint incremental_drain syms groups strings (state : istate)
 (prefix : option (incremental_kernel_prefix sprop)) (todo : list xdecl)
 (final : bool) : partial incremental_lean_state :=
 let done_state waiting failure checked :=
   {| incremental_symbols := syms; incremental_strings := strings;
      incremental_translated := state; incremental_waiting := waiting;
      incremental_failed := failure; incremental_prefix := checked |} in
 match todo with
 | [] => p_bind (incremental_commit final state prefix)
     (fun prefix => p_ret (done_state [] None prefix))
 | decl::rest => p_bind
     (translator_pfix (incremental_translation_program syms (KernameMap.empty _) groups strings) (CImport state [decl]))
     (fun result => match result with
      | IDecline msg =>
        if negb final && String.prefix "unexported dependency " msg then
          p_ret (done_state todo None prefix)
        else p_ret (done_state [] (Some (ImportDeclined msg)) prefix)
      | IReject msg => p_ret (done_state [] (Some (ImportRejected msg)) prefix)
      | IOk next =>
        p_bind (incremental_commit false next prefix)
          (fun prefix => match prefix with
           (* the checker rejected: translating the rest cannot change the verdict *)
           | None => p_ret (done_state [] None None)
           | Some _ => incremental_drain syms groups strings next prefix rest final
           end)
      end)
 end.

Definition incremental_consume pending decl state : partial incremental_lean_state :=
 match pending,state.(incremental_failed),state.(incremental_prefix) with
 | IOk (resolved,groups),None,Some _ =>
   let ds := List.rev (firstn (incremental_record_count decl) resolved.(rs_decls)) in
   let syms := incremental_symbols_extend ds state.(incremental_symbols) in
   let strings := if state.(incremental_strings) then true else existsb declaration_has_string ds in
   incremental_drain syms groups strings state.(incremental_translated) state.(incremental_prefix)
     (state.(incremental_waiting) ++ ds) false
 | _,_,_ => p_ret state
 end.
Definition incremental_finish groups state : partial incremental_lean_state :=
 match state.(incremental_failed),state.(incremental_prefix) with
 | Some _,_ | None,None => p_ret state
 | None,Some _ => incremental_drain state.(incremental_symbols) groups state.(incremental_strings)
     state.(incremental_translated) state.(incremental_prefix) state.(incremental_waiting) true
 end.
Definition incremental_outcome source state : checker_outcome :=
 match state.(incremental_failed) with
 | Some (ImportRejected msg) => CheckImportRejected msg
 | Some (ImportDeclined msg) => CheckDeclined msg
 | Some _ => CheckRejected
 | None => match state.(incremental_prefix) with
   | None => CheckRejected
   | Some prefix => export_checked source (incremental_checked_environment sprop prefix)
   end
 end.
Definition incremental_lean_main source : partial checker_outcome :=
 p_bind (incremental_lean (incremental_consume) (fun _ state => state) source incremental_lean_initial)
   (fun read => match read with
   | None => p_ret CheckParseError
   | Some (IReject msg,_) => p_ret (CheckImportRejected msg)
   | Some (IDecline msg,_) => p_ret (CheckDeclined msg)
   | Some (IOk (_,groups),state) =>
     p_bind (incremental_finish groups state)
       (fun finished => p_ret (incremental_outcome source finished))
   end).

Theorem incremental_outcome_reference source state out :
 incremental_outcome source state = CheckAccepted out ->
 exists raw checked,
  run_template_nested_kernel_environment sprop raw ↦ Some checked /\
  out = print_env checked.
Proof.
 unfold incremental_outcome. destruct state.(incremental_failed) as [failure|];
   [destruct failure; discriminate|].
 destruct state.(incremental_prefix) as [prefix|]; [|discriminate].
 unfold export_checked. destruct (detect_dialect source); [|discriminate].
 intro same. injection same as <-.
 exists (incremental_raw_environment sprop prefix), (incremental_checked_environment sprop prefix).
 split; [apply incremental_kernel_reference|reflexivity].
Qed.
Theorem incremental_lean_main_resolution source out :
 incremental_lean_main source ↦ CheckAccepted out ->
 exists resolved groups, parse_resolve_lean source = Some (IOk (resolved,groups)).
Proof.
 unfold incremental_lean_main. intro run.
 apply hasdef_bind_inv in run as [read [scanned run]].
 destruct read as [[resolved state]|]; [|now apply hasdef_ret_inv in run].
 destruct resolved as [[resolved groups]|msg|msg]; try (now apply hasdef_ret_inv in run).
 exists resolved,groups. now eapply incremental_lean_resolution.
Qed.

Theorem incremental_lean_main_reference source out :
 incremental_lean_main source ↦ CheckAccepted out ->
 exists raw checked,
  run_template_nested_kernel_environment sprop raw ↦ Some checked /\
  out = print_env checked.
Proof.
 unfold incremental_lean_main. intro run.
 apply hasdef_bind_inv in run as [read [scanned run]].
 destruct read as [[resolved state]|]; [|now apply hasdef_ret_inv in run].
 destruct resolved as [[resolved groups]|msg|msg]; try (now apply hasdef_ret_inv in run).
 apply hasdef_bind_inv in run as [finished [checked returned]].
 apply hasdef_ret_inv in returned. now eapply incremental_outcome_reference.
Qed.
Corollary incremental_lean_main_checked {gc : PCUICGuard.GuardChecker}
 (certificate : direct_kernel_environment_certificate sprop) source out :
 incremental_lean_main source ↦ CheckAccepted out ->
 exists checked, kernel_checked checked /\ out = print_env checked.
Proof.
 intro accepted.
 destruct (incremental_lean_main_reference _ _ accepted)
   as [raw [checked [run printed]]].
 exists checked. split; [|exact printed].
 destruct (run_template_nested_kernel_environment_sound sprop raw certificate checked run)
   as [[cf [Σ [wfΣ [translated]]]]].
 apply sq. exists cf, Σ. now split.
Qed.
End Incremental.
