(* Distributed under the terms of the MIT license. *)
(** * TemplateIncrementalLeanLN

    The sealed Lean incremental checker of [TemplateIncrementalLeanSealed]
    in which each declaration is checked by the fuel-free locally nameless
    checker: untagged constants go through
    [TemplateLNConstantCheck.check_encoded_view], every other declaration
    through the direct reference walk ([TemplateLNSealedKernel]).
    Translation, parsing, sealing of the translator state and the stored
    prefix layout are those of the sealed checker; only the per-declaration
    check differs.  [incremental_lean_ln_verdict_checked] states what an
    acceptance means, with the same conclusion and assumptions as
    [incremental_lean_sealed_verdict_checked]. *)
From Stdlib Require Import List Bool.
From Partial Require Import Util Partial PFix.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import config Kernames Universes BasicAst Environment.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuard PCUICBodyWeakeningEnv PCUICBodyWeakeningWf.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Export Require Import ExportJsonEnv LeanAst LeanFormat LeanQuotient
  LeanTranslate LeanMutualTranslate LeanStringTranslate LeanStringComparison LeanImport LeanStream
  LeanIncrementalStream ImportUnified.
From MetaRocq.SafeChecker Require Import TemplateIncrementalKernel TemplateIncrementalSealedKernel PCUICStructuralGuard PCUICStructuralGuardBodyStable
  TemplateSealedKernel TemplateGuardSpecification TemplateNestedKernel TemplateExportPipeline
  TemplateDirectKernelEnvironment TemplateDirectInductiveCorrectness TemplateIncrementalLean
  TemplateConversionLazyDeltaCorrectness TemplateIncrementalLeanSealed TemplateLNSealedKernel.
Import ListNotations.
Import TemplateLazyDeltaCorrectness.
Local Open Scope bs_scope.
Set Default Goal Selector "!".

Section Incremental.
Context {tgc : TemplateGuardChecker} (sprop : bool).
Record ln_lean_state := {
 ln_symbols : symbols;
 ln_strings : bool;
 ln_translated : istate;
 ln_waiting : list xdecl;
 ln_failed : option import_result;
 ln_prefix : option (ln_kernel_prefix sprop);
 (* sharing skeletons ([LeanTranslate.skstate]): performance data only *)
 ln_skel : skstate;
 ln_sks : sktable
}.
Definition ln_lean_initial :=
 {| ln_symbols := KernameMap.empty _; ln_strings := false;
    ln_translated := st_init; ln_waiting := [];
    ln_failed := None; ln_prefix := Some (ln_empty sprop);
    ln_skel := sk_init; ln_sks := KernameMap.empty _ |}.

(** Record the sharing skeleton of an expression line. *)
Definition ln_observe (line : lline) (state : ln_lean_state) : ln_lean_state :=
 match line with
 | LExpr _ _ =>
   {| ln_symbols := state.(ln_symbols); ln_strings := state.(ln_strings);
      ln_translated := state.(ln_translated); ln_waiting := state.(ln_waiting);
      ln_failed := state.(ln_failed); ln_prefix := state.(ln_prefix);
      ln_skel := sk_line line state.(ln_skel); ln_sks := state.(ln_sks) |}
 | _ => state
 end.

(** [incremental_commit] on the sealed prefix; the translator state is sealed
    once its new output is accepted. *)
Definition ln_commit final state (prefix : option (ln_kernel_prefix sprop)) :
 partial (istate * option (ln_kernel_prefix sprop)) :=
 let retro := incremental_output_retro state in
 let incomplete := match retro.(Retroknowledge.retro_quot) with
   | None => false
   | Some _ => match retro.(Retroknowledge.retro_quot_mk),retro.(Retroknowledge.retro_eq) with
     | Some _,Some _ => false | _,_ => true end
   end in
 if incomplete && negb final then p_ret (state, prefix) else
 match prefix with
 | None => p_ret (state, None)
 | Some prefix =>
   let anchor := match (ln_checked sprop prefix) with [] => None | (kn,_)::_ => Some kn end in
   match incremental_new_output anchor state.(st_decls) with
   | None => p_ret (state, None)
   | Some delta => p_bind (ln_extend sprop retro delta prefix) (fun extended =>
       match extended with
       | None => p_ret (state, None)
       | Some next => p_ret (seal_istate (sealing_enabled retro) anchor delta state, Some next)
       end)
   end
 end.

Fixpoint ln_drain syms skel sks groups strings (state : istate)
 (prefix : option (ln_kernel_prefix sprop)) (todo : list xdecl)
 (final : bool) : partial ln_lean_state :=
 let done_state state waiting failure checked :=
   {| ln_symbols := syms; ln_strings := strings;
      ln_translated := state; ln_waiting := waiting;
      ln_failed := failure; ln_prefix := checked;
      ln_skel := skel; ln_sks := sks |} in
 match todo with
 | [] => p_bind (ln_commit final state prefix)
     (fun '(state, prefix) => p_ret (done_state state [] None prefix))
 | decl::rest => p_bind
     (translator_pfix (incremental_translation_program syms sks groups strings) (CImport state [decl]))
     (fun result => match result with
      | IDecline msg =>
        if negb final && String.prefix "unexported dependency " msg then
          p_ret (done_state state todo None prefix)
        else p_ret (done_state state [] (Some (ImportDeclined msg)) prefix)
      | IReject msg => p_ret (done_state state [] (Some (ImportRejected msg)) prefix)
      | IOk next =>
        p_bind (ln_commit false next prefix)
          (fun '(next, prefix) => match prefix with
           | None => p_ret (done_state next [] None None)
           | Some _ => ln_drain syms skel sks groups strings next prefix rest final
           end)
      end)
 end.

Definition ln_consume pending decl state : partial ln_lean_state :=
 match pending,state.(ln_failed),state.(ln_prefix) with
 | IOk (resolved,groups),None,Some _ =>
   let ds := List.rev (firstn (incremental_record_count decl) resolved.(rs_decls)) in
   let syms := incremental_symbols_extend ds state.(ln_symbols) in
   let strings := if state.(ln_strings) then true else existsb declaration_has_string ds in
   let sks := match ds, sk_decl state.(ln_skel) decl with
     | [XDConst c], Some k => KernameMap.add (name_key (xc_name c)) k state.(ln_sks)
     | _, _ => state.(ln_sks)
     end in
   ln_drain syms state.(ln_skel) sks groups strings state.(ln_translated) state.(ln_prefix)
     (state.(ln_waiting) ++ ds) false
 | _,_,_ => p_ret state
 end.
Definition ln_finish groups state : partial ln_lean_state :=
 match state.(ln_failed),state.(ln_prefix) with
 | Some _,_ | None,None => p_ret state
 | None,Some _ => ln_drain state.(ln_symbols) state.(ln_skel) state.(ln_sks) groups state.(ln_strings)
     state.(ln_translated) state.(ln_prefix) state.(ln_waiting) true
 end.
Definition ln_verdict_outcome source state : checker_outcome :=
 match state.(ln_failed) with
 | Some (ImportRejected msg) => CheckImportRejected msg
 | Some (ImportDeclined msg) => CheckDeclined msg
 | Some _ => CheckRejected
 | None => match state.(ln_prefix) with
   | None => CheckRejected
   | Some _ => match detect_dialect source with
     | Some _ => CheckAccepted "" | None => CheckRejected end
   end
 end.
Definition incremental_lean_ln_verdict source : partial checker_outcome :=
 p_bind (incremental_lean ln_consume ln_observe source ln_lean_initial)
   (fun read => match read with
   | None => p_ret CheckParseError
   | Some (IReject msg,_) => p_ret (CheckImportRejected msg)
   | Some (IDecline msg,_) => p_ret (CheckDeclined msg)
   | Some (IOk (_,groups),state) =>
     p_bind (ln_finish groups state)
       (fun finished => p_ret (ln_verdict_outcome source finished))
   end).

Lemma ln_verdict_outcome_accepted source state payload :
 ln_verdict_outcome source state = CheckAccepted payload ->
 exists prefix, state.(ln_prefix) = Some prefix.
Proof.
 unfold ln_verdict_outcome. destruct state.(ln_failed) as [failure|];
   [destruct failure; discriminate|].
 destruct state.(ln_prefix) as [prefix|]; [now exists prefix|discriminate].
Qed.

Theorem incremental_lean_ln_verdict_prefix source payload :
 incremental_lean_ln_verdict source ↦ CheckAccepted payload ->
 exists prefix : ln_kernel_prefix sprop, True.
Proof.
 unfold incremental_lean_ln_verdict. intro run.
 apply hasdef_bind_inv in run as [read [scanned run]].
 destruct read as [[resolved state]|]; [|now apply hasdef_ret_inv in run].
 destruct resolved as [[resolved groups]|msg|msg]; try (now apply hasdef_ret_inv in run).
 apply hasdef_bind_inv in run as [finished [checked returned]].
 apply hasdef_ret_inv in returned.
 destruct (ln_verdict_outcome_accepted _ _ _ returned) as [prefix _]. now exists prefix.
Qed.
End Incremental.

(** ** Soundness *)

(** An accepted sealed verdict: the stored environment is kernel checked,
    and so is the same environment with every sealed body given back. *)
Theorem incremental_lean_ln_verdict_checked {gc : GuardChecker} {tgc : TemplateGuardChecker}
 (gbs : forall cf, @GuardBodyStable cf gc) sprop
 (certificate : direct_kernel_environment_certificate sprop) source payload :
 incremental_lean_ln_verdict sprop source ↦ CheckAccepted payload ->
 exists raw stored checked_full,
   run_template_ln_sealed_kernel_environment sprop raw ↦ Some stored /\
   kernel_checked stored /\ kernel_checked checked_full /\
   stored.(Ast.Env.universes) = checked_full.(Ast.Env.universes) /\
   stored.(Ast.Env.retroknowledge) = checked_full.(Ast.Env.retroknowledge) /\
   map fst stored.(Ast.Env.declarations) = map fst checked_full.(Ast.Env.declarations).
Proof.
 intro accepted.
 destruct (incremental_lean_ln_verdict_prefix sprop source payload accepted) as [prefix _].
 destruct (ln_kernel_reference sprop prefix) as [raw [_ [_ run]]].
 set (stored := ln_checked_environment sprop prefix) in run.
 destruct (run_template_ln_sealed_kernel_environment_full_sound gbs sprop raw certificate _ run)
   as [[cf [Σ [full [[[wfΣ translated] rel] wffull]]]]].
 destruct translated as [translated].
 destruct Σ as [univs ds retro]. cbn in rel, wffull, translated.
 unfold trans_global_env in translated. cbn in translated.
 fold (trans_global_decls ds) in translated.
 destruct (trans_global_decls ds) as [checked|] eqn:ht; cbn in translated; [|discriminate translated].
 clearbody stored. injection translated as estored. subst stored.
 destruct (strip_rel_trans _ _ _ _ _ rel ht) as [checked_full hfull].
 eexists raw, _,
   {| Ast.Env.universes := univs; Ast.Env.declarations := checked_full; Ast.Env.retroknowledge := retro |}.
 cbn.
 split; [exact run|]. split; [|split; [|split; [reflexivity|split; [reflexivity|]]]].
 - apply sq. exists cf, {| universes := univs; declarations := ds; retroknowledge := retro |}.
   split; [exact wfΣ|]. unfold trans_global_env. cbn. fold (trans_global_decls ds). now rewrite ht.
 - apply sq. exists cf, (strip_env univs retro full). split; [exact wffull|].
   unfold trans_global_env, strip_env. cbn. fold (trans_global_decls full). now rewrite hfull.
 - cbn. rewrite <- (trans_global_decls_names _ _ ht), <- (trans_global_decls_names _ _ hfull).
   exact (strip_rel_names _ _ _ _ rel).
Qed.

(** The structural guard discharges [GuardBodyStable]. *)
Corollary incremental_lean_ln_verdict_structural {tgc : TemplateGuardChecker} sprop
 (certificate : @direct_kernel_environment_certificate structural_guard_checker tgc sprop) source payload :
 incremental_lean_ln_verdict sprop source ↦ CheckAccepted payload ->
 exists raw stored checked_full,
   run_template_ln_sealed_kernel_environment sprop raw ↦ Some stored /\
   @kernel_checked structural_guard_checker stored /\ @kernel_checked structural_guard_checker checked_full /\
   stored.(Ast.Env.universes) = checked_full.(Ast.Env.universes) /\
   stored.(Ast.Env.retroknowledge) = checked_full.(Ast.Env.retroknowledge) /\
   map fst stored.(Ast.Env.declarations) = map fst checked_full.(Ast.Env.declarations).
Proof.
 exact (incremental_lean_ln_verdict_checked (gc:=structural_guard_checker)
   (fun cf => structural_guard_body_stable) sprop certificate source payload).
Qed.
