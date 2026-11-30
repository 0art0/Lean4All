(* Distributed under the terms of the MIT license. *)

(** * TemplateSealedKernel

    The production environment checker of the Lean pipeline, in which a
    proof constant becomes an axiom once it is registered.  A constant is
    sealed when it is [sealable_constant] (opaque in the source: a Lean
    theorem or [opaque] declaration; not a quotient constant; with a body)
    and the retroknowledge is complete ([sealing_enabled]): the body is checked in the current prefix exactly as by
    [nested_kernel_environment], and the declaration is then stored with
    [cst_body := None].  Primitive constants have no body, so sealing
    leaves them alone.  Later declarations, and every algorithm checking
    them, see an axiom.

    [direct_sealed_declarations] is [direct_global_declarations] with the
    sealing step after each accepted declaration; the per-declaration check
    is unchanged, so its soundness and completeness lemmas are reused.

    Soundness has two conclusions:
    - the sealed environment (the one the checker returns) is well formed;
    - the environment in which the sealed constants keep their checked
      bodies is well formed too ([strip_on_global_env]), so an accepted run
      still certifies every proof.

    The Rocq pipeline does not use this file. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICCumulativitySpec PCUICPrimitiveFree PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICBodyWeakeningEnv PCUICBodyWeakeningWf.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateEnvWalk.
From MetaRocq.SafeChecker Require Import TemplateNestedInductive
  TemplateNestedPositivityLinks TemplateDirectInductiveCorrectness
  TemplateDirectInductive TemplateDirectEnvCheck TemplateDirectDeclarationCheck
  TemplateDirectCheck TemplateStaged TemplateNestedKernel TemplateSyntaxSharingScope
  TemplateGuardSpecification TemplateDirectCheckCompleteness TemplateDirectConversionModel
  TemplateNestedUniformPositivity TemplateDirectCheckEliminations
  TemplateDeclarationUniformityKernel TemplateDeclarationUniformity.
From MetaRocq.PCUIC Require Import PCUICUniformParameters PCUICComparisonPositivity PCUICUniformPositivity.
From MetaRocq.PCUIC Require Import PCUICEnvUniverses.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** ** Sealing

    [enabled] switches sealing on; the Lean pipeline enables it once its
    retroknowledge is complete ([sealing_enabled]), so that a sealed body is
    never needed for a re-check under a different retroknowledge. *)

Definition sealing_enabled (retro : Retroknowledge.t) : bool :=
  match retro.(Retroknowledge.retro_quot), retro.(Retroknowledge.retro_quot_mk),
    retro.(Retroknowledge.retro_eq) with
  | Some _, Some _, Some _ => true
  | _, _, _ => false
  end.

(** [sealable_constant] on Template constants (Template's [Env] is not an
    instance of the [Environment] functor). *)
Definition template_sealable_constant (c : Ast.Env.constant_body) : bool :=
  c.(Ast.Env.cst_opaque) && match c.(Ast.Env.cst_quot) with None => true | Some _ => false end
    && match c.(Ast.Env.cst_body) with Some _ => true | None => false end.

Definition template_opaque_constant (enabled : bool) (c : Ast.Env.constant_body) : bool :=
  enabled && template_sealable_constant c.

Definition template_seal_constant enabled (c : Ast.Env.constant_body) : Ast.Env.constant_body :=
  if template_opaque_constant enabled c then
    {| Ast.Env.cst_type := c.(Ast.Env.cst_type); Ast.Env.cst_body := None;
       Ast.Env.cst_universes := c.(Ast.Env.cst_universes);
       Ast.Env.cst_relevance := c.(Ast.Env.cst_relevance);
       Ast.Env.cst_quot := c.(Ast.Env.cst_quot);
       Ast.Env.cst_height := c.(Ast.Env.cst_height);
       Ast.Env.cst_abbrev := c.(Ast.Env.cst_abbrev);
       Ast.Env.cst_opaque := c.(Ast.Env.cst_opaque) |}
  else c.

Definition template_seal_decl enabled (d : Ast.Env.global_decl) : Ast.Env.global_decl :=
  match d with
  | Ast.Env.ConstantDecl c => Ast.Env.ConstantDecl (template_seal_constant enabled c)
  | Ast.Env.InductiveDecl m => Ast.Env.InductiveDecl m
  end.

Definition opaque_constant (enabled : bool) (c : constant_body) : bool :=
  enabled && sealable_constant c.

Definition seal_constant enabled (c : constant_body) : constant_body :=
  if opaque_constant enabled c then strip_constant c else c.

Definition seal_decl enabled (d : global_decl) : global_decl :=
  match d with
  | ConstantDecl c => ConstantDecl (seal_constant enabled c)
  | InductiveDecl m => InductiveDecl m
  end.

Lemma opaque_constant_trans enabled c :
  template_opaque_constant enabled (trans_constant_body c) = opaque_constant enabled c.
Proof.
  unfold template_opaque_constant, opaque_constant, template_sealable_constant, sealable_constant,
    trans_constant_body. cbn.
  now destruct (cst_quot c), (cst_body c).
Qed.

Lemma trans_seal_constant enabled c :
  trans_constant_body (seal_constant enabled c) =
  template_seal_constant enabled (trans_constant_body c).
Proof.
  unfold seal_constant, template_seal_constant. rw opaque_constant_trans.
  now destruct (opaque_constant enabled c).
Qed.

Lemma trans_seal_decl enabled kn d checked :
  trans_global_decl kn d = Some checked ->
  trans_global_decl kn (seal_decl enabled d) = Some (template_seal_decl enabled checked).
Proof.
  destruct d as [c|m]; cbn.
  - intros [= <-]. cbn. now rw trans_seal_constant.
  - destruct (trans_minductive_body kn m); cbn; intros [= <-]; reflexivity.
Qed.

Lemma opaque_constant_body enabled c : opaque_constant enabled c = true ->
  c.(cst_quot) = None /\ exists b, c.(cst_body) = Some b.
Proof.
  unfold opaque_constant, sealable_constant.
  destruct enabled, (cst_opaque c), (cst_quot c), (cst_body c); cbn; try discriminate.
  intros _. split; eauto.
Qed.

(** A sealed declaration keeps its well-formedness: the type part of a
    checked constant does not mention its body. *)
Lemma seal_on_global_decls_data {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} enabled univs retro ds kn d :
  on_global_decls_data (lift_typing typing) univs retro ds kn d ->
  on_global_decls_data (lift_typing typing) univs retro ds kn (seal_decl enabled d).
Proof.
  intros [fresh ud ond ondd]. destruct d as [c|m]; cbn.
  2:{ constructor; [exact fresh|exact ond|exact ondd]. }
  unfold seal_constant. destruct (opaque_constant enabled c) eqn:op.
  2:{ constructor; [exact fresh|exact ond|exact ondd]. }
  destruct (opaque_constant_body enabled c op) as [hq _].
  constructor; [exact fresh|exact ond|]. cbn in ondd |- *.
  destruct ondd as [typed quot]. split.
  - exact (lift_sorting_forget_body typed).
  - unfold on_quot_decl in *. cbn. rw hq. first [exact (box I)|constructor; exact I|exact quot].
Qed.

(** An opaque constant accepted in a prefix satisfying the retroknowledge
    invariants is no primitive constant (those have no body). *)
Lemma opaque_not_primitive enabled univs retro ds kn c :
  retroknowledge_wellformed_env (mk_global_env univs ((kn, ConstantDecl c) :: ds) retro) ->
  opaque_constant enabled c = true -> not_primitive retro kn.
Proof.
  intros hretro op p hp.
  destruct (opaque_constant_body enabled c op) as [_ [b hb]].
  have hd : declared_constant (mk_global_env univs ((kn, ConstantDecl c) :: ds) retro) kn c by now left.
  destruct (hretro p kn c hp hd) as [inv _].
  destruct p; cbn in inv; destruct inv as [_ e _]; congruence.
Qed.

Lemma seal_retroknowledge enabled univs retro ds kn d :
  retroknowledge_wellformed_env (mk_global_env univs ds retro) ->
  retroknowledge_wellformed_env (mk_global_env univs ((kn, d) :: ds) retro) ->
  retroknowledge_wellformed_env (mk_global_env univs ((kn, seal_decl enabled d) :: ds) retro).
Proof.
  intros prefix full. apply retroknowledge_wellformed_cons; [exact prefix|].
  intros tag cdecl hp hd. destruct d as [c|m]; [|discriminate]. injection hd as <-.
  have hc : declared_constant (mk_global_env univs ((kn, ConstantDecl c) :: ds) retro) kn c by now left.
  destruct (full tag kn c hp hc) as [inv hq].
  unfold seal_constant. destruct (opaque_constant enabled c) eqn:op; [|now split].
  destruct (opaque_constant_body enabled c op) as [_ [b hb]].
  destruct tag; cbn in inv; destruct inv as [_ e _]; congruence.
Qed.

Lemma seal_surface enabled univs retro ds kn d :
  surface_inductives (mk_global_env univs ((kn, d) :: ds) retro) ->
  surface_inductives (mk_global_env univs ((kn, seal_decl enabled d) :: ds) retro).
Proof.
  intros h kn' m. specialize (h kn' m). unfold PCUICEnvironment.lookup_env in *. cbn in *.
  destruct (kn' == kn); [|exact h]. destruct d; cbn; [discriminate|exact h].
Qed.

(** ** The sealed walk *)

Definition direct_sealed_declarations sprop guard check_ind univs retro (enabled : bool) :
    Ast.Env.global_declarations -> partial (option Ast.Env.global_declarations) :=
  fix walk raws := match raws with
  | [] => p_ret (Some [])
  | (kn, raw) :: rest => direct_bind (walk rest) (fun decls =>
      direct_bind (template_syntax_scope
        (direct_global_declaration sprop guard check_ind univs retro decls kn raw))
        (fun d => p_ret (Some ((kn, template_seal_decl enabled d) :: decls))))
  end.

Definition direct_sealed_environment sprop guard check_ind (raw : Ast.Env.global_env) :
    partial (option Ast.Env.global_env) :=
  if on_global_univs_dec raw.(Ast.Env.universes) then
    direct_bind (direct_sealed_declarations sprop guard check_ind raw.(Ast.Env.universes)
      raw.(Ast.Env.retroknowledge) (sealing_enabled raw.(Ast.Env.retroknowledge)) raw.(Ast.Env.declarations))
      (fun ds => p_ret (Some (direct_prefix raw.(Ast.Env.universes) raw.(Ast.Env.retroknowledge) ds)))
  else p_ret None.

Definition nested_sealed_environment sprop guard positivity :=
  direct_sealed_environment sprop (direct_completed_guard guard) (nested_inductive sprop guard positivity).

Definition run_template_sealed_kernel_environment {tgc : TemplateGuardChecker} sprop raw :=
  nested_sealed_environment sprop template_recursive_guard template_uniform_positivity_check raw.

(** Environments in stored form: every opaque constant is sealed. *)
Definition sealed_decls enabled (ds : global_declarations) : Prop :=
  Forall (fun kd => seal_decl enabled kd.2 = kd.2) ds.
Definition sealed_env (Σ : global_env) : Prop :=
  sealed_decls (sealing_enabled Σ.(retroknowledge)) Σ.(declarations).

Lemma trans_sealed_decls enabled ds decls : sealed_decls enabled ds -> trans_global_decls ds = Some decls ->
  Forall (fun kd => template_seal_decl enabled kd.2 = kd.2) decls.
Proof.
 induction ds as [|[kn d] ds ih] in decls |- *; intros sealed.
 - intros [= <-]. constructor.
 - unfold trans_global_decls. cbn [map map_option_out fst snd].
   destruct (trans_global_decl kn d) as [g|] eqn:ht; cbn; [|discriminate].
   destruct (map_option_out _) as [rest|] eqn:hr; [|discriminate].
   intros [= <-]. constructor.
   + cbn. have hs := trans_seal_decl enabled kn d g ht.
     have hd : seal_decl enabled d = d by exact (Forall_inv sealed).
     rw hd ht in hs. injection hs as hs. now symmetry.
   + exact (ih rest (Forall_inv_tail sealed) hr).
Qed.

(** ** Completeness of the sealed walk

    On declarations that are already sealed, the sealed walk computes what the
    ordinary walk computes: every prefix it extends is the ordinary one. *)
Lemma sealed_declarations_of_fixed sprop guard check_ind univs retro enabled raws decls :
  direct_global_declarations sprop guard check_ind univs retro raws ↦ Some decls ->
  Forall (fun kd => template_seal_decl enabled kd.2 = kd.2) decls ->
  direct_sealed_declarations sprop guard check_ind univs retro enabled raws ↦ Some decls.
Proof.
 induction raws as [|[kn raw] rest ih] in decls |- *; intros execution fixed.
 - exact execution.
 - cbn [direct_global_declarations direct_sealed_declarations] in execution |- *.
   apply nested_direct_bind_some_inv in execution as [prefix [computed remaining]].
   apply nested_direct_bind_some_inv in remaining as [head [accepted returned]].
   destruct returned as [domain finished]. specialize (finished domain). cbn in finished.
   injection finished as <-.
   pose proof (Forall_inv fixed) as hhead. cbn in hhead.
   apply (direct_bind_some _ _ prefix); [exact (ih prefix computed (Forall_inv_tail fixed))|].
   apply (direct_bind_some _ _ head); [exact accepted|].
   rw hhead. apply hasdef_ret.
Qed.

(** ** Soundness of the sealed walk

    [ds] is the annotated stored environment (sealed) and [full] the same
    declarations with every sealed body given back. *)
Section Correctness.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc:GuardCheckerCorrect} {gbs : GuardBodyStable} guard
 (resources:direct_inductive_resources guard)
 positivity (psound:nested_positivity_sound positivity) (univs:ContextSet.t) (retro:Retroknowledge.t)
 (hunivs:on_global_univs univs) (enabled : bool).

Theorem nested_sealed_declarations_sound raws checked
 (execution:direct_sealed_declarations use_sprop (direct_completed_guard guard) (nested_inductive use_sprop guard positivity)
   univs retro enabled raws ↦ Some checked) :
 ∥ ∑ ds full, on_global_decls (lift_typing typing) univs retro ds * (trans_global_decls ds=Some checked) *
   retroknowledge_wellformed_env (mk_global_env univs ds retro) *
   surface_inductives (mk_global_env univs ds retro) *
   strip_rel retro (body_typed univs retro) ds full ∥.
Proof.
 induction raws as [|[kn raw] rest ih] in checked,execution |- *.
 - destruct execution as [domain finished]. specialize(finished domain). cbn in finished. injection finished as <-.
   apply sq. exists [], []. split; [split; [split; [split; [constructor|reflexivity]|apply retroknowledge_wellformed_nil]|]|constructor].
   intros kn' m. discriminate.
 - cbn[direct_sealed_declarations] in execution.
   apply nested_direct_bind_some_inv in execution as [decls [computed remaining]].
   apply nested_direct_bind_some_inv in remaining as [head [accepted returned]].
   destruct returned as [domain finished]. specialize(finished domain). cbn in finished. injection finished as <-.
   destruct(ih decls computed) as [[ds [full [[[[wfds translated] hretro] surface] rel]]]].
   destruct(nested_kernel_declaration_sound guard resources positivity psound univs retro hunivs
     ds decls wfds translated hretro surface kn raw head accepted) as [[d [[[typed erased] hretro'] surface']]].
   have nd : NoDup (map fst ds) by (eapply NoDup_on_global_decls; exact wfds).
   apply sq. exists ((kn, seal_decl enabled d) :: ds).
   assert (rel' : strip_rel retro (body_typed univs retro) ((kn, seal_decl enabled d) :: ds)
     ((kn, d) :: full)).
   { destruct d as [c|m]; [|exact (strip_keep _ _ _ _ kn _ rel)].
     cbn. unfold seal_constant. destruct (opaque_constant enabled c) eqn:op; [|exact (strip_keep _ _ _ _ kn _ rel)].
     destruct (opaque_constant_body enabled c op) as [hq _].
     apply strip_drop; [exact rel|exact hq|exact (opaque_not_primitive _ _ _ _ _ _ hretro' op)|].
     pose proof (on_global_decl_d _ _ _ _ _ _ typed) as hd. cbn in hd. destruct hd as [ct _].
     exact (body_typed_of_stripped univs retro _ _ kn c rel nd ct). }
   exists ((kn, d) :: full). split; [split; [split; [split|]|]|exact rel'].
   + constructor; [exact wfds|exact (seal_on_global_decls_data _ _ _ _ _ _ typed)].
   + apply trans_global_declarations_cons; [exact (trans_seal_decl _ _ _ _ erased)|exact translated].
   + exact (seal_retroknowledge _ _ _ _ _ _ hretro hretro').
   + exact (seal_surface _ _ _ _ _ _ surface').
Qed.
End Correctness.

Theorem nested_sealed_environment_sound {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion}
 {pst : PositivityStable} {gcc:GuardCheckerCorrect} {gbs : GuardBodyStable} guard
 (resources:direct_inductive_resources guard) positivity (psound:nested_positivity_sound positivity) raw checked
 (execution:nested_sealed_environment use_sprop guard positivity raw ↦ Some checked) :
 ∥ ∑ Σ full,(wf Σ * Box (trans_global_env Σ=Some checked)) * Box (retroknowledge_wellformed_env Σ) *
   strip_rel Σ.(retroknowledge) (body_typed Σ.(universes) Σ.(retroknowledge)) Σ.(declarations) full ∥.
Proof.
 unfold nested_sealed_environment,direct_sealed_environment in execution.
 destruct(on_global_univs_dec raw.(Ast.Env.universes)) as [univs|bad].
 2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
 apply nested_direct_bind_some_inv in execution as [decls [computed returned]].
 destruct returned as [domain finished]. specialize(finished domain). cbn in finished. injection finished as <-.
 destruct(nested_sealed_declarations_sound guard resources positivity psound raw.(Ast.Env.universes) raw.(Ast.Env.retroknowledge)
   univs (sealing_enabled raw.(Ast.Env.retroknowledge)) raw.(Ast.Env.declarations) decls computed) as [[sources [full [[[[wfdecls translated] hretro] _] rel]]]].
 apply sq. exists(mk_global_env raw.(Ast.Env.universes) sources raw.(Ast.Env.retroknowledge)), full.
 split; [split; [split|exact (box hretro)]|exact rel].
 - exact(box univs,wfdecls).
 - apply box. unfold trans_global_env. cbn[declarations universes retroknowledge]. now rw translated.
Qed.

(** ** The production sealed checker

    [run_template_sealed_kernel_environment_sound] is the statement of
    [run_template_nested_kernel_environment_sound] for the sealed checker:
    the returned (sealed) environment is the translation of a well-formed
    one.  [run_template_sealed_kernel_environment_full_sound] adds that the
    same environment with every sealed body given back is well formed; it
    needs the guard to ignore constant bodies ([GuardBodyStable], proved for
    the structural guard in [PCUICStructuralGuardBodyStable]). *)
Theorem run_template_sealed_kernel_environment_uniform_sound {gc:GuardChecker}{tgc:TemplateGuardChecker}
 (gbs : forall cf, @GuardBodyStable cf gc)
 sprop raw(certificate:direct_kernel_environment_certificate sprop)checked:
 run_template_sealed_kernel_environment sprop raw ↦ Some checked ->
 ∥∑ (cf:checker_flags) Σ full,
 (@wf (uniform_comparison_positivity_criterion(convSpec0 typing)) cf gc Σ *
 Box (trans_global_env Σ=Some checked)) *
 strip_rel Σ.(retroknowledge) (body_typed Σ.(universes) Σ.(retroknowledge)) Σ.(declarations) full∥.
Proof.
 intro computed. destruct certificate as [cf gcc tgco tgob -> assumptions].
 destruct(nested_sealed_environment_sound (pc:=uniform_comparison_positivity_criterion (convSpec0 typing))
   (pst:=uniform_comparison_positivity_stable) (gbs:=gbs cf) template_recursive_guard
   (template_guard_resources (pc:=uniform_comparison_positivity_criterion (convSpec0 typing)) (pst:=uniform_comparison_positivity_stable) (gcc:=gcc) (tgco:=uniform_guard_coincide tgco) (tgob:=uniform_guard_obligations tgob) (uniform_kernel_assumptions (gcc:=gcc) assumptions))
   template_uniform_positivity_check template_uniform_positivity_sound raw checked computed)
   as [[Σ [full [[[wellformed translated] _] rel]]]].
 apply sq. exists cf,Σ,full. split; [now split|exact rel].
Qed.

Theorem run_template_sealed_kernel_environment_sound {gc:GuardChecker} {tgc:TemplateGuardChecker}
 (gbs : forall cf, @GuardBodyStable cf gc)
 sprop raw (certificate:direct_kernel_environment_certificate sprop) checked :
 run_template_sealed_kernel_environment sprop raw ↦ Some checked ->
 ∥ ∑ (cf:checker_flags) Σ,wf Σ * Box (trans_global_env Σ=Some checked) ∥.
Proof.
 intro computed.
 destruct(run_template_sealed_kernel_environment_uniform_sound gbs sprop raw certificate checked computed)
   as [[cf [Σ [full [[wellformed translated] _]]]]].
 apply sq. exists cf,Σ. split; [exact (wf_uniform_production _ wellformed)|exact translated].
Qed.

Theorem run_template_sealed_kernel_environment_full_sound {gc:GuardChecker} {tgc:TemplateGuardChecker}
 (gbs : forall cf, @GuardBodyStable cf gc)
 sprop raw (certificate:direct_kernel_environment_certificate sprop) checked :
 run_template_sealed_kernel_environment sprop raw ↦ Some checked ->
 ∥ ∑ (cf:checker_flags) Σ full, (wf Σ * Box (trans_global_env Σ=Some checked)) *
   strip_rel Σ.(retroknowledge) (body_typed Σ.(universes) Σ.(retroknowledge)) Σ.(declarations) full *
   wf (strip_env Σ.(universes) Σ.(retroknowledge) full) ∥.
Proof.
 intro computed. destruct certificate as [cf gcc tgco tgob -> assumptions].
 destruct(nested_sealed_environment_sound (pc:=uniform_comparison_positivity_criterion (convSpec0 typing))
   (pst:=uniform_comparison_positivity_stable) (gbs:=gbs cf) template_recursive_guard
   (template_guard_resources (pc:=uniform_comparison_positivity_criterion (convSpec0 typing)) (pst:=uniform_comparison_positivity_stable) (gcc:=gcc) (tgco:=uniform_guard_coincide tgco) (tgob:=uniform_guard_obligations tgob) (uniform_kernel_assumptions (gcc:=gcc) assumptions))
   template_uniform_positivity_check template_uniform_positivity_sound raw checked computed)
   as [[Σ [full [[[wellformed translated] _] rel]]]].
 have production := wf_uniform_production _ wellformed.
 apply sq. exists cf,Σ,full. split; [split; [split; [exact production|exact translated]|exact rel]|].
 destruct Σ as [univs ds retro]. cbn in rel |- *.
 exact (strip_on_global_env (gcc:=gcc) (gbs:=gbs cf) univs retro ds full rel production).
Qed.

(** Completeness against the stored environment: on a well-formed
    environment in stored form whose ordinary run terminates, the sealed run
    returns the environment unchanged. *)
Theorem run_template_sealed_kernel_environment_complete
 {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {tgc:TemplateGuardChecker}{tgco:TemplateGuardCoincide}{tgob:TemplateGuardObligations}(assumptions:direct_kernel_assumptions)
 Σ raw(valid:wf (positivity_criterion:=uniform_comparison_positivity_criterion (convSpec0 typing)) Σ)(erased:trans_global_env Σ=Some raw)(hretro:retroknowledge_wellformed_env Σ)
 (fixfree:nested_env_fixfree Σ)(certificate:direct_kernel_environment_certificate use_sprop)
 (sealed : sealed_env Σ)
 (terminates:defined(run_template_nested_kernel_environment use_sprop raw)) :
 run_template_sealed_kernel_environment use_sprop raw ↦ Some raw.
Proof.
 have complete := check_template_nested_kernel_environment_complete assumptions Σ raw valid erased hretro fixfree certificate terminates.
 have run : run_template_nested_kernel_environment use_sprop raw ↦ Some raw.
 { rw -complete. unfold check_template_nested_kernel_environment.
   exact (proj2 (hasdef_equiv _ _ terminates) eq_refl). }
 destruct Σ as [univs ds retro].
 change (option_map (fun decls => {| Ast.Env.universes := univs; Ast.Env.declarations := decls; Ast.Env.retroknowledge := retro |})
   (trans_global_decls ds) = Some raw) in erased.
 destruct (trans_global_decls ds) as [decls|] eqn:translated; [|discriminate]. cbn in erased. injection erased as <-.
 unfold run_template_nested_kernel_environment, nested_kernel_environment, direct_global_environment in run.
 unfold run_template_sealed_kernel_environment, nested_sealed_environment, direct_sealed_environment.
 cbn in run |- *.
 destruct (on_global_univs_dec univs) as [u|bad].
 2:{ destruct run as [domain impossible]. discriminate (impossible domain). }
 apply nested_direct_bind_some_inv in run as [decls' [computed returned]].
 apply (direct_bind_some _ _ decls'); [|exact returned].
 apply sealed_declarations_of_fixed; [exact computed|].
 destruct returned as [domain finished]. specialize (finished domain). cbn in finished.
 injection finished as hd. subst decls'.
 exact (trans_sealed_decls _ ds decls sealed translated).
Qed.
