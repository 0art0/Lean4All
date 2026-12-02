(* Distributed under the terms of the MIT license. *)
(** * TemplateIncrementalLeanSealed

    The no-output Lean incremental checker in which every source-opaque
    constant (a Lean theorem or [opaque] declaration, [sealable_constant]) is
    stored without its body once it has been checked and the
    retroknowledge is complete ([sealing_enabled]).  The body is dropped from
    every stored copy: the checked prefix ([TemplateIncrementalSealedKernel]),
    and the translator's declarations and globals.  The raw declarations
    survive only inside the proof of the prefix invariant.

    Translation, parsing and the per-declaration check are those of
    [TemplateIncrementalLean]; only the stored environment differs.
    [incremental_lean_sealed_verdict_checked] states what an acceptance means:
    the stored environment is kernel checked, and so is the environment in
    which every sealed constant keeps its checked body. *)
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
  TemplateConversionLazyDeltaCorrectness.
Import ListNotations.
Import TemplateLazyDeltaCorrectness.
Local Open Scope bs_scope.
Set Default Goal Selector "!".

(** ** Sealing the translator state *)

(** Seal the new output (the declarations before the anchor), sharing the
    older, already sealed, tail. *)
Fixpoint seal_new_output (enabled : bool) (anchor : option kername)
 (ds : Ast.Env.global_declarations) : Ast.Env.global_declarations :=
 match ds with
 | [] => []
 | (kn,d)::rest => match anchor with
   | Some old => if Kername.eqb old kn then ds else
       (kn, template_seal_decl enabled d) :: seal_new_output enabled anchor rest
   | None => (kn, template_seal_decl enabled d) :: seal_new_output enabled anchor rest
   end
 end.

Definition seal_globals (enabled : bool) (delta : Ast.Env.global_declarations) (globals : genv) : genv :=
 fold_left (fun g '(kn,d) => match d with
   | Ast.Env.ConstantDecl c =>
     if template_opaque_constant enabled c then KernameMap.add kn (template_seal_decl enabled d) g else g
   | Ast.Env.InductiveDecl _ => g end) delta globals.

Definition seal_istate (enabled : bool) (anchor : option kername)
  (delta : Ast.Env.global_declarations) (st : istate) : istate :=
 if enabled then
 {| st_globals := seal_globals enabled delta st.(st_globals); st_busy := st.(st_busy);
    st_done := st.(st_done); st_decls := seal_new_output enabled anchor st.(st_decls) |}
 else st.

Section Incremental.
Context {tgc : TemplateGuardChecker} (sprop : bool).
Record sealed_lean_state := {
 sealed_symbols : symbols;
 sealed_strings : bool;
 sealed_translated : istate;
 sealed_waiting : list xdecl;
 sealed_failed : option import_result;
 sealed_prefix : option (sealed_kernel_prefix sprop);
 (* sharing skeletons ([LeanTranslate.skstate]): performance data only *)
 sealed_skel : skstate;
 sealed_sks : sktable
}.
Definition sealed_lean_initial :=
 {| sealed_symbols := KernameMap.empty _; sealed_strings := false;
    sealed_translated := st_init; sealed_waiting := [];
    sealed_failed := None; sealed_prefix := Some (sealed_empty sprop);
    sealed_skel := sk_init; sealed_sks := KernameMap.empty _ |}.

(** Record the sharing skeleton of an expression line. *)
Definition sealed_observe (line : lline) (state : sealed_lean_state) : sealed_lean_state :=
 match line with
 | LExpr _ _ =>
   {| sealed_symbols := state.(sealed_symbols); sealed_strings := state.(sealed_strings);
      sealed_translated := state.(sealed_translated); sealed_waiting := state.(sealed_waiting);
      sealed_failed := state.(sealed_failed); sealed_prefix := state.(sealed_prefix);
      sealed_skel := sk_line line state.(sealed_skel); sealed_sks := state.(sealed_sks) |}
 | _ => state
 end.

(** [incremental_commit] on the sealed prefix; the translator state is sealed
    once its new output is accepted. *)
Definition sealed_commit final state (prefix : option (sealed_kernel_prefix sprop)) :
 partial (istate * option (sealed_kernel_prefix sprop)) :=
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
   let anchor := match (sealed_checked sprop prefix) with [] => None | (kn,_)::_ => Some kn end in
   match incremental_new_output anchor state.(st_decls) with
   | None => p_ret (state, None)
   | Some delta => p_bind (sealed_extend sprop retro delta prefix) (fun extended =>
       match extended with
       | None => p_ret (state, None)
       | Some next => p_ret (seal_istate (sealing_enabled retro) anchor delta state, Some next)
       end)
   end
 end.

Fixpoint sealed_drain syms skel sks groups strings (state : istate)
 (prefix : option (sealed_kernel_prefix sprop)) (todo : list xdecl)
 (final : bool) : partial sealed_lean_state :=
 let done_state state waiting failure checked :=
   {| sealed_symbols := syms; sealed_strings := strings;
      sealed_translated := state; sealed_waiting := waiting;
      sealed_failed := failure; sealed_prefix := checked;
      sealed_skel := skel; sealed_sks := sks |} in
 match todo with
 | [] => p_bind (sealed_commit final state prefix)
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
        p_bind (sealed_commit false next prefix)
          (fun '(next, prefix) => match prefix with
           | None => p_ret (done_state next [] None None)
           | Some _ => sealed_drain syms skel sks groups strings next prefix rest final
           end)
      end)
 end.

Definition sealed_consume pending decl state : partial sealed_lean_state :=
 match pending,state.(sealed_failed),state.(sealed_prefix) with
 | IOk (resolved,groups),None,Some _ =>
   let ds := List.rev (firstn (incremental_record_count decl) resolved.(rs_decls)) in
   let syms := incremental_symbols_extend ds state.(sealed_symbols) in
   let strings := if state.(sealed_strings) then true else existsb declaration_has_string ds in
   let sks := match ds, sk_decl state.(sealed_skel) decl with
     | [XDConst c], Some k => KernameMap.add (name_key (xc_name c)) k state.(sealed_sks)
     | _, _ => state.(sealed_sks)
     end in
   sealed_drain syms state.(sealed_skel) sks groups strings state.(sealed_translated) state.(sealed_prefix)
     (state.(sealed_waiting) ++ ds) false
 | _,_,_ => p_ret state
 end.
Definition sealed_finish groups state : partial sealed_lean_state :=
 match state.(sealed_failed),state.(sealed_prefix) with
 | Some _,_ | None,None => p_ret state
 | None,Some _ => sealed_drain state.(sealed_symbols) state.(sealed_skel) state.(sealed_sks) groups state.(sealed_strings)
     state.(sealed_translated) state.(sealed_prefix) state.(sealed_waiting) true
 end.
Definition sealed_verdict_outcome source state : checker_outcome :=
 match state.(sealed_failed) with
 | Some (ImportRejected msg) => CheckImportRejected msg
 | Some (ImportDeclined msg) => CheckDeclined msg
 | Some _ => CheckRejected
 | None => match state.(sealed_prefix) with
   | None => CheckRejected
   | Some _ => match detect_dialect source with
     | Some _ => CheckAccepted "" | None => CheckRejected end
   end
 end.
Definition incremental_lean_sealed_verdict source : partial checker_outcome :=
 p_bind (incremental_lean sealed_consume sealed_observe source sealed_lean_initial)
   (fun read => match read with
   | None => p_ret CheckParseError
   | Some (IReject msg,_) => p_ret (CheckImportRejected msg)
   | Some (IDecline msg,_) => p_ret (CheckDeclined msg)
   | Some (IOk (_,groups),state) =>
     p_bind (sealed_finish groups state)
       (fun finished => p_ret (sealed_verdict_outcome source finished))
   end).

Lemma sealed_verdict_outcome_accepted source state payload :
 sealed_verdict_outcome source state = CheckAccepted payload ->
 exists prefix, state.(sealed_prefix) = Some prefix.
Proof.
 unfold sealed_verdict_outcome. destruct state.(sealed_failed) as [failure|];
   [destruct failure; discriminate|].
 destruct state.(sealed_prefix) as [prefix|]; [now exists prefix|discriminate].
Qed.

Theorem incremental_lean_sealed_verdict_prefix source payload :
 incremental_lean_sealed_verdict source ↦ CheckAccepted payload ->
 exists prefix : sealed_kernel_prefix sprop, True.
Proof.
 unfold incremental_lean_sealed_verdict. intro run.
 apply hasdef_bind_inv in run as [read [scanned run]].
 destruct read as [[resolved state]|]; [|now apply hasdef_ret_inv in run].
 destruct resolved as [[resolved groups]|msg|msg]; try (now apply hasdef_ret_inv in run).
 apply hasdef_bind_inv in run as [finished [checked returned]].
 apply hasdef_ret_inv in returned.
 destruct (sealed_verdict_outcome_accepted _ _ _ returned) as [prefix _]. now exists prefix.
Qed.
End Incremental.

(** ** Soundness *)

Lemma strip_rel_trans retro typed ds full checked :
 strip_rel retro typed ds full -> trans_global_decls ds = Some checked ->
 exists checked_full, trans_global_decls full = Some checked_full.
Proof.
 intros rel. induction rel in checked |- *; unfold trans_global_decls; cbn [map map_option_out fst snd].
 - intros _. now exists [].
 - destruct (trans_global_decl kn d) as [g|]; cbn; [|discriminate].
   destruct (map_option_out _) as [rest|] eqn:hr; [|discriminate]. intros _.
   destruct (IHrel rest hr) as [rest' hr']. unfold trans_global_decls in hr'. rewrite hr'.
   now eexists.
 - cbn. destruct (map_option_out _) as [rest|] eqn:hr; [|discriminate]. intros _.
   destruct (IHrel rest hr) as [rest' hr']. unfold trans_global_decls in hr'. rewrite hr'.
   now eexists.
Qed.

Lemma trans_global_decls_names ds checked :
 trans_global_decls ds = Some checked -> map fst ds = map fst checked.
Proof.
 induction ds as [|[kn d] ds ih] in checked |- *; unfold trans_global_decls; cbn.
 - now intros [= <-].
 - destruct (trans_global_decl kn d); cbn; [|discriminate].
   destruct (map_option_out _) as [rest|] eqn:hr; [|discriminate]. intros [= <-]. cbn.
   f_equal. apply ih. exact hr.
Qed.

(** An accepted sealed verdict: the stored environment is kernel checked,
    and so is the same environment with every sealed body given back. *)
Theorem incremental_lean_sealed_verdict_checked {gc : GuardChecker} {tgc : TemplateGuardChecker}
 (gbs : forall cf, @GuardBodyStable cf gc) sprop
 (certificate : direct_kernel_environment_certificate sprop) source payload :
 incremental_lean_sealed_verdict sprop source ↦ CheckAccepted payload ->
 exists raw stored checked_full,
   run_template_sealed_kernel_environment sprop raw ↦ Some stored /\
   kernel_checked stored /\ kernel_checked checked_full /\
   stored.(Ast.Env.universes) = checked_full.(Ast.Env.universes) /\
   stored.(Ast.Env.retroknowledge) = checked_full.(Ast.Env.retroknowledge) /\
   map fst stored.(Ast.Env.declarations) = map fst checked_full.(Ast.Env.declarations).
Proof.
 intro accepted.
 destruct (incremental_lean_sealed_verdict_prefix sprop source payload accepted) as [prefix _].
 destruct (sealed_kernel_reference sprop prefix) as [raw [_ [_ run]]].
 set (stored := sealed_checked_environment sprop prefix) in run.
 destruct (run_template_sealed_kernel_environment_full_sound gbs sprop raw certificate _ run)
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
Corollary incremental_lean_sealed_verdict_structural {tgc : TemplateGuardChecker} sprop
 (certificate : @direct_kernel_environment_certificate structural_guard_checker tgc sprop) source payload :
 incremental_lean_sealed_verdict sprop source ↦ CheckAccepted payload ->
 exists raw stored checked_full,
   run_template_sealed_kernel_environment sprop raw ↦ Some stored /\
   @kernel_checked structural_guard_checker stored /\ @kernel_checked structural_guard_checker checked_full /\
   stored.(Ast.Env.universes) = checked_full.(Ast.Env.universes) /\
   stored.(Ast.Env.retroknowledge) = checked_full.(Ast.Env.retroknowledge) /\
   map fst stored.(Ast.Env.declarations) = map fst checked_full.(Ast.Env.declarations).
Proof.
 exact (incremental_lean_sealed_verdict_checked (gc:=structural_guard_checker)
   (fun cf => structural_guard_body_stable) sprop certificate source payload).
Qed.
