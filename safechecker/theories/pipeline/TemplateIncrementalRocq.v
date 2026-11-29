(* Distributed under the terms of the MIT license. *)
(** Declaration-at-a-time Rocq checking. Cached results observe the unchanged
    checker on exactly the parsed prefix, including its global universes.
    The parser continues after rejection so trailing malformed input wins. *)
From Stdlib Require Import List.
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import Kernames Universes Environment.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require Import PCUICEnvUniverses.
From MetaRocq.Export Require Import ExportJsonEnv ImportUnified.
From MetaRocq.SafeChecker Require Import TemplateIncrementalKernel
 TemplateGuardSpecification TemplateNestedKernel TemplateNestedInductive
 TemplateNestedUniformPositivity TemplateNestedPositivityLinks TemplateDirectEnvCheck
 TemplateDirectCheck TemplateDirectInductive TemplateExportPipeline TemplateDirectKernelEnvironment.
Import ListNotations.
Set Default Goal Selector "!".

Section Rocq.
Context {tgc : TemplateGuardChecker} (sprop : bool).
Local Definition checker := run_template_nested_kernel_environment sprop.
Local Definition declaration univs retro prefix kn raw :=
 direct_global_declaration sprop (direct_completed_guard template_recursive_guard)
  (nested_inductive sprop template_recursive_guard template_uniform_positivity_check)
  univs retro prefix kn raw.

Definition rocq_append univs retro kn raw (previous : option Ast.Env.global_env) :=
 match previous with
 | None => p_ret None
 | Some checked => incremental_environment_progress kn checked.(Ast.Env.declarations) (p_bind (declaration univs retro checked.(Ast.Env.declarations) kn raw)
   (fun body => p_ret (option_map (fun body =>
    direct_prefix univs retro ((kn,body)::checked.(Ast.Env.declarations))) body)))
 end.

Lemma rocq_append_reference univs retro raws previous kn raw answer :
 checker (direct_prefix univs retro raws) ↦ previous ->
 rocq_append univs retro kn raw previous ↦ answer ->
 checker (direct_prefix univs retro ((kn,raw)::raws)) ↦ answer.
Proof.
 unfold checker,run_template_nested_kernel_environment,nested_kernel_environment,
   direct_global_environment. cbn [direct_prefix Ast.Env.universes Ast.Env.retroknowledge Ast.Env.declarations].
 destruct (on_global_univs_dec univs) as [valid|invalid].
 - unfold direct_bind at 1. intro previous_run.
   apply hasdef_bind_inv in previous_run as [[prefix|] [first returned]].
   + apply hasdef_ret_inv in returned. subst previous.
     cbn [rocq_append direct_prefix Ast.Env.declarations]. intro extended.
     apply hasdef_bind_inv in extended as [[body|] [checked returned]];
       apply hasdef_ret_inv in returned; subst answer.
     * eapply direct_bind_some.
       -- eapply direct_bind_some; [exact first|].
          eapply direct_bind_some; [exact checked|apply hasdef_ret].
       -- apply hasdef_ret.
     * apply direct_bind_none. eapply direct_bind_some; [exact first|].
       now apply direct_bind_none.
   + apply hasdef_ret_inv in returned. subst previous.
     cbn [rocq_append]. intro extended. apply hasdef_ret_inv in extended. subst answer.
     apply direct_bind_none. now apply direct_bind_none.
 - intro previous_run. apply hasdef_ret_inv in previous_run. subst previous.
   cbn [rocq_append]. intro extended. apply hasdef_ret_inv in extended. subst answer.
   apply hasdef_ret.
Qed.

Record rocq_cache (st : rstate) := {
 rocq_cached : option Ast.Env.global_env;
 rocq_observed : forall raw, env_of_state st = Some raw -> checker raw ↦ rocq_cached
}.
Definition rocq_unstarted st (empty : env_of_state st = None) : rocq_cache st.
Proof. refine {| rocq_cached := None |}. intros raw same. rewrite empty in same. discriminate. Defined.
Definition rocq_reuse st next (same : env_of_state st = env_of_state next)
 (cache : rocq_cache st) : rocq_cache next.
Proof. refine {| rocq_cached := cache.(rocq_cached st) |}.
 intros raw parsed. apply cache.(rocq_observed st). now rewrite same. Defined.
Definition rocq_start st : partial (rocq_cache st).
Proof.
 destruct (env_of_state st) as [raw|] eqn:parsed.
 - refine (p_bind (incremental_observe (checker raw)) (fun observed => _)).
   destruct observed as [answer run]. refine (p_ret {| rocq_cached := answer |}).
   intros other same. rewrite parsed in same. injection same as <-. exact run.
 - exact (p_ret (rocq_unstarted st parsed)).
Defined.

Lemma rocq_nonterm tb j : is_term_line j = false -> parse_term_line tb j = None.
Proof.
 destruct j; cbn [is_term_line parse_term_line jdec c_term_line jdec_term_line];
   try reflexivity.
 intro missing. repeat match goal with
 | h : (_ || _)%bool = false |- _ => apply Bool.orb_false_iff in h; destruct h
 end.
 unfold parse_term_line.
 change (match jdec_term_line (JObj kvs) with Some line => tline_step tb line | None => None end = None).
 unfold jdec_term_line. now rewrite H,H1,H0.
Qed.

Definition rocq_consume st j next (advanced : env_step st j = Some next)
 (cache : rocq_cache st) : partial (rocq_cache next).
Proof.
 destruct (is_term_line j) eqn:term_line.
 - refine (p_ret (rocq_reuse st next _ cache)).
   unfold env_step in advanced.
   destruct (parse_term_line (rs_table st) j) as [table|].
   + injection advanced as <-. reflexivity.
   + rewrite term_line in advanced. discriminate.
 - destruct (rs_univs st) as [univs|] eqn:universes; [|exact (rocq_start next)].
   destruct (rs_retro st) as [retro|] eqn:registration; [|exact (rocq_start next)].
   assert (shape : rs_univs next = Some univs /\ rs_retro next = Some retro /\
     exists kd, rs_decls next = kd :: rs_decls st).
   { unfold env_step in advanced. rewrite (rocq_nonterm _ _ term_line),term_line in advanced.
     unfold header_or_decl in advanced. rewrite universes,registration in advanced.
     destruct (decl_line (rs_table st) j) as [kd|]; [|discriminate].
     injection advanced as <-. cbn. split; [reflexivity|].
     split; [reflexivity|]. now exists kd. }
   destruct (rs_decls next) as [|[kn raw] tail] eqn:new_declarations.
   + exfalso. destruct shape as [_ [_ [kd impossible]]].
     discriminate.
   + refine (p_bind (incremental_observe
       (rocq_append univs retro kn raw cache.(rocq_cached st))) (fun observed => _)).
     destruct observed as [answer run]. refine (p_ret {| rocq_cached := answer |}).
     intros other parsed. destruct shape as [new_universes [new_registration [kd extension]]].
     injection extension as head tail_equal.
     unfold env_of_state in parsed. rewrite new_universes,new_registration,new_declarations in parsed.
     injection parsed as <-. rewrite tail_equal.
     eapply rocq_append_reference; [|exact run].
     apply cache.(rocq_observed st). unfold env_of_state. now rewrite universes,registration.
Defined.

Definition rocq_transition st j (step : option rstate) (advanced : env_step st j = step)
 (cache : rocq_cache st) : partial (option { next : rstate & rocq_cache next }).
Proof.
 destruct step as [next|].
 - exact (p_bind (rocq_consume st j next advanced cache)
     (fun checked => p_ret (Some (@existT _ _ next checked)))).
 - exact (p_ret None).
Defined.

Lemma rocq_transition_result st j step advanced cache result :
 rocq_transition st j step advanced cache ↦ result ->
 step = option_map (@projT1 _ _) result.
Proof.
 destruct step as [next|]; cbn [rocq_transition].
 - intro observed. apply hasdef_bind_inv in observed as [next_cache [_ returned]].
   apply hasdef_ret_inv in returned. now subst result.
 - intro observed. apply hasdef_ret_inv in observed. now subst result.
Qed.

Fixpoint rocq_items (ticks input : string) st (cache : rocq_cache st) {struct ticks} :
 partial (option { final : rstate & rocq_cache final }) :=
 match skip_ws input with
 | String.EmptyString => p_ret (Some (@existT _ _ st cache))
 | remaining => match ticks with
   | String.EmptyString => p_ret None
   | String.String _ fuel => match parse_line remaining with
     | None => p_ret None
     | Some (j, rest) =>
       p_bind (rocq_transition st j (env_step st j) eq_refl cache)
        (fun prepared => match prepared with
         | None => p_ret None
         | Some packed => rocq_items fuel rest (projT1 packed) (projT2 packed)
         end)
     end
   end
 end.

Lemma rocq_items_resolution ticks input st cache result :
 rocq_items ticks input st cache ↦ result ->
 run env_step ticks st input = option_map (@projT1 _ _) result.
Proof.
 induction ticks in input,st,cache,result |- *; cbn [rocq_items run];
   destruct (skip_ws input); try (intro observed; apply hasdef_ret_inv in observed; now subst result).
 destruct (parse_line (String.String b0 t)) as [[j rest]|];
   [|intro observed; apply hasdef_ret_inv in observed; now subst result].
 intro observed. apply hasdef_bind_inv in observed as [[[next next_cache]|] [checked remaining]];
   apply rocq_transition_result in checked; cbn in checked; rewrite checked.
 - now apply (IHticks _ _ next_cache).
 - apply hasdef_ret_inv in remaining. now subst result.
Qed.
Definition rocq_scan (source : string) :=
 match parse_line source with
 | Some (j, rest) => match jdec_meta j with
   | Some meta => if rocq_meta_wf meta then
      rocq_items rest rest init_rstate (rocq_unstarted init_rstate eq_refl)
     else p_ret None
   | None => p_ret None
   end
 | None => p_ret None
 end.

Lemma rocq_scan_resolution source result :
 rocq_scan source ↦ result ->
 parse_env source = match result with
  | None => None
  | Some packed => env_of_state (projT1 packed)
  end.
Proof.
 unfold rocq_scan,parse_env.
 destruct (parse_line source) as [[j rest]|];
   [|intro observed; apply hasdef_ret_inv in observed; now subst result].
 destruct (jdec_meta j) as [meta|];
   [|intro observed; apply hasdef_ret_inv in observed; now subst result].
 destruct (rocq_meta_wf meta);
   [|intro observed; apply hasdef_ret_inv in observed; now subst result].
 intro observed. apply rocq_items_resolution in observed. rewrite observed.
 now destruct result as [[st cached]|].
Qed.

Definition rocq_outcome st (cache : rocq_cache st) : checker_outcome :=
 match env_of_state st with
 | None => CheckParseError
 | Some _ => match cache.(rocq_cached st) with
   | None => CheckRejected
   | Some checked => CheckAccepted (print_env checked)
   end
 end.
Definition incremental_rocq_main source : partial checker_outcome :=
 p_bind (rocq_scan source) (fun scanned => p_ret (match scanned with
  | None => CheckParseError
  | Some packed => rocq_outcome (projT1 packed) (projT2 packed)
  end)).

Theorem incremental_rocq_main_reference source out :
 incremental_rocq_main source ↦ CheckAccepted out ->
 exists raw checked, parse_env source = Some raw /\
  checker raw ↦ Some checked /\ out = print_env checked.
Proof.
 unfold incremental_rocq_main. intro observed.
 apply hasdef_bind_inv in observed as [[[st cache]|] [scanned returned]];
   apply hasdef_ret_inv in returned; [|discriminate].
 pose proof (rocq_scan_resolution _ _ scanned) as parsed. cbn in parsed.
 cbn [projT1 projT2] in returned. unfold rocq_outcome in returned.
 destruct (env_of_state st) as [raw|] eqn:finished; [|discriminate].
 destruct (rocq_cached st cache) as [checked|] eqn:accepted; [|discriminate].
 injection returned as <-. exists raw,checked. split; [exact parsed|]. split; [|reflexivity].
 rewrite <- accepted. exact (rocq_observed st cache raw finished).
Qed.

Theorem incremental_rocq_main_rejected source :
 incremental_rocq_main source ↦ CheckRejected ->
 exists raw, parse_env source = Some raw /\ checker raw ↦ None.
Proof.
 unfold incremental_rocq_main. intro observed.
 apply hasdef_bind_inv in observed as [[[st cache]|] [scanned returned]];
   apply hasdef_ret_inv in returned; [|discriminate].
 pose proof (rocq_scan_resolution _ _ scanned) as parsed. cbn in parsed.
 cbn [projT1 projT2] in returned. unfold rocq_outcome in returned.
 destruct (env_of_state st) as [raw|] eqn:finished; [|discriminate].
 destruct (rocq_cached st cache) as [checked|] eqn:accepted; [discriminate|].
 exists raw. split; [exact parsed|].
 rewrite <- accepted. exact (rocq_observed st cache raw finished).
Qed.

Theorem incremental_rocq_main_parse_error source :
 incremental_rocq_main source ↦ CheckParseError -> parse_env source = None.
Proof.
 unfold incremental_rocq_main. intro observed.
 apply hasdef_bind_inv in observed as [[[st cache]|] [scanned returned]];
   apply hasdef_ret_inv in returned.
 - pose proof (rocq_scan_resolution _ _ scanned) as parsed. cbn in parsed.
   cbn [projT1 projT2] in returned. unfold rocq_outcome in returned.
   destruct (env_of_state st) as [raw|]; [|exact parsed].
   now destruct (rocq_cached st cache).
 - exact (rocq_scan_resolution _ _ scanned).
Qed.

Corollary incremental_rocq_main_checked {gc : PCUICGuard.GuardChecker}
 (certificate : direct_kernel_environment_certificate sprop) source out :
 incremental_rocq_main source ↦ CheckAccepted out ->
 exists raw checked, parse_env source = Some raw /\ kernel_checked checked /\
  out = print_env checked.
Proof.
 intro accepted. destruct (incremental_rocq_main_reference _ _ accepted)
  as [raw [checked [parsed [run printed]]]].
 exists raw,checked. split; [exact parsed|]. split; [|exact printed].
 destruct (run_template_nested_kernel_environment_sound sprop raw certificate checked run)
   as [[cf [Σ [wfΣ [translated]]]]].
 apply sq. exists cf, Σ. now split.
Qed.
End Rocq.
