From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
(* Distributed under the terms of the MIT license. *)
(** A complete environment-checking path using container-nested positivity.
    This module proves soundness of accepted partial executions; definedness
    of every execution is a separate termination obligation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICCumulativitySpec.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedInductiveCorrectness TemplateNestedInductiveCheck
 TemplateNestedInductiveTyping TemplateDirectKernelEnvironment TemplateDirectInductiveCorrectness TemplateDirectInductiveCheck
 TemplateDirectEnvCheck TemplateDirectDeclarationCheck TemplateDirectCheck TemplateDirectCheckAcceptance
 TemplateDirectConversionModel TemplateStagedEnvironment TemplateEnvUniverses TemplateEnvWalk
 TemplateNestedPositivityLinks.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Definition nested_kernel_environment sprop guard positivity :=
 direct_global_environment sprop (direct_completed_guard guard) (nested_inductive sprop guard positivity).

Section Correctness.
Context {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard)
 positivity (psound:nested_positivity_sound positivity) (univs:ContextSet.t) (retro:Retroknowledge.t)
 (hunivs:on_global_univs univs).
Lemma nested_kernel_declaration_sound ds decls
 (wfds:on_global_decls (lift_typing typing) univs retro ds)
 (translated:trans_global_decls ds=Some decls)
 (hretro:retroknowledge_wellformed_env (mk_global_env univs ds retro))
 (surface:surface_inductives (mk_global_env univs ds retro)) kn raw checked
 (execution:direct_global_declaration use_sprop (direct_completed_guard guard) (nested_inductive use_sprop guard positivity)
   univs retro decls kn raw ↦ Some checked) :
 ∥ ∑ d,on_global_decls_data (lift_typing typing) univs retro ds kn d *
   (trans_global_decl kn d=Some checked) *
   retroknowledge_wellformed_env (mk_global_env univs ((kn,d)::ds) retro) *
   surface_inductives (mk_global_env univs ((kn,d)::ds) retro) ∥.
Proof.
 destruct raw as [rawc|rawm].
 - destruct (direct_kernel_constant_correct_with guard resources (nested_inductive use_sprop guard positivity) univs retro hunivs
     ds decls wfds translated hretro surface kn rawc) as [result [computed sound]].
   assert (same : result = Some checked).
   { eapply direct_hasdef_unique; [exact computed|exact execution]. }
   now subst result.
 - unfold direct_global_declaration in execution. try rw direct_declaration_universes_prepare in execution. fold (on_udecl_dec univs) in execution.
   destruct(direct_freshb kn decls) eqn:fresh.
   2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
   apply(direct_freshb_spec _ _ _ translated) in fresh.
   destruct(on_udecl_dec univs(raw_universes_decl (Ast.Env.InductiveDecl rawm))) as [udecl|bad].
   2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
   pose(Σ:=(mk_global_env univs ds retro,raw_universes_decl (Ast.Env.InductiveDecl rawm)):global_env_ext).
   assert(wfΣ:wf Σ) by exact(box hunivs,wfds).
   apply nested_direct_bind_some_inv in execution as [result [computed returned]].
   destruct returned as [domain finished]. specialize(finished domain). cbn in finished. injection finished as <-.
   destruct(nested_inductive_sound guard resources positivity psound Σ decls wfΣ translated kn rawm result eq_refl
     (hretroW:=retroknowledge_wellformed_of_env Σ hretro) computed)
     as [[md [[[typed erased] equal] surfaceM]]].
   apply sq. exists(InductiveDecl md). split; [split; [split|]|]; cycle 3.
   { apply surface_inductives_cons; [exact surface|now intros ? [= <-]]. }
   + refine {|kn_fresh:=fresh; on_udecl_udecl:=_; on_global_decl_d:=_|}.
     * cbn. rw equal. exact udecl.
     * cbn. rw equal. exact typed.
   + cbn. now rw erased.
   + apply (retroknowledge_wellformed_cons _ _ _ _ _ hretro).
     intros tag cdecl _ e. discriminate e.
Qed.
Theorem nested_kernel_declarations_sound raws checked
 (execution:direct_global_declarations use_sprop (direct_completed_guard guard) (nested_inductive use_sprop guard positivity)
   univs retro raws ↦ Some checked) :
 ∥ ∑ ds,on_global_decls (lift_typing typing) univs retro ds * (trans_global_decls ds=Some checked) *
   retroknowledge_wellformed_env (mk_global_env univs ds retro) *
   surface_inductives (mk_global_env univs ds retro) ∥.
Proof.
 induction raws as [|[kn raw] rest ih] in checked,execution |- *.
 - destruct execution as [domain finished]. specialize(finished domain). cbn in finished. injection finished as <-.
   apply sq. exists []; split; [split; [split; [constructor|reflexivity]|apply retroknowledge_wellformed_nil]|].
   intros kn' m. discriminate.
 - cbn[direct_global_declarations] in execution.
   apply nested_direct_bind_some_inv in execution as [decls [computed remaining]].
   apply nested_direct_bind_some_inv in remaining as [head [accepted returned]].
   destruct returned as [domain finished]. specialize(finished domain). cbn in finished. injection finished as <-.
   destruct(ih decls computed) as [[ds [[[wfds translated] hretro] surface]]].
   destruct(nested_kernel_declaration_sound ds decls wfds translated hretro surface kn raw head accepted) as [[d [[[typed erased] hretro'] surface']]].
   apply sq. exists((kn,d)::ds). split; [split; [split; [constructor;assumption|now apply trans_global_declarations_cons]|exact hretro']|exact surface'].
Qed.
End Correctness.
Theorem nested_kernel_environment_sound {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard) positivity (psound:nested_positivity_sound positivity) raw checked
 (execution:nested_kernel_environment use_sprop guard positivity raw ↦ Some checked) :
 ∥ ∑ Σ,(wf Σ * (trans_global_env Σ=Some checked)) * retroknowledge_wellformed_env Σ ∥.
Proof.
 unfold nested_kernel_environment,direct_global_environment in execution.
 destruct(on_global_univs_dec raw.(Ast.Env.universes)) as [univs|bad].
 2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
 apply nested_direct_bind_some_inv in execution as [decls [computed returned]].
 destruct returned as [domain finished]. specialize(finished domain). cbn in finished. injection finished as <-.
 destruct(nested_kernel_declarations_sound guard resources positivity psound raw.(Ast.Env.universes) raw.(Ast.Env.retroknowledge)
   univs raw.(Ast.Env.declarations) decls computed) as [[sources [[[wfdecls translated] hretro] _]]].
 apply sq. exists(mk_global_env raw.(Ast.Env.universes) sources raw.(Ast.Env.retroknowledge)). split; [split|exact hretro].
 - exact(box univs,wfdecls).
 - unfold trans_global_env. cbn[declarations universes retroknowledge]. now rw translated.
Qed.

From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectKernelEnvironment.
(** Public partial API. Running the checker does not require a kernel
    certificate or a proof that this input terminates. Correctness resources
    belong to the acceptance theorem, not to the executable interface.
    [None] is a completed refusal; absence of a result is not [None]. *)
Definition run_template_nested_kernel_environment {tgc:TemplateGuardChecker}
 sprop raw : partial (option Ast.Env.global_env) :=
 nested_kernel_environment sprop template_recursive_guard template_nested_positivity_check raw.

Theorem run_template_nested_kernel_environment_sound {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw (certificate:direct_kernel_environment_certificate sprop) checked :
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 ∥ ∑ (cf:checker_flags) Σ,wf Σ * (trans_global_env Σ=Some checked) ∥.
Proof.
 intro computed. destruct certificate as [cf gcc tgco tgob -> assumptions].
 destruct(nested_kernel_environment_sound template_recursive_guard (template_guard_resources assumptions)
   template_nested_positivity_check template_nested_positivity_sound raw checked computed)
   as [[Σ [[wellformed translated] hretro]]].
 apply sq. exists cf,Σ. now split.
Qed.

(** Criterion-generic acceptance: see
    [check_template_kernel_environment_criterion_sound]. *)
Theorem run_template_nested_kernel_environment_criterion_sound {gc:GuardChecker} {tgc:TemplateGuardChecker}
 {pc:PositivityCriterion} (accepts:forall cf,@accepts_production_positivity cf gc pc)
 sprop raw (certificate:direct_kernel_environment_certificate sprop) checked :
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 ∥ ∑ (cf:checker_flags) Σ,@wf pc cf gc Σ * (trans_global_env Σ=Some checked) ∥.
Proof.
 intro computed.
 destruct(run_template_nested_kernel_environment_sound sprop raw certificate checked computed) as [[cf [Σ [wfΣ translated]]]].
 apply sq. exists cf,Σ. split;[exact(wf_production_transfer(accepts cf) Σ wfΣ)|exact translated].
Qed.

(** Compatibility value API for callers that already have definedness of
    this particular run. This is not the entry point for arbitrary inputs;
    erasing its proof arguments does not discharge their logical obligations. *)
Definition check_template_nested_kernel_environment {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw (_:direct_kernel_environment_certificate sprop)
 (terminates:defined(nested_kernel_environment sprop template_recursive_guard template_nested_positivity_check raw)) : option Ast.Env.global_env :=
 value (run_template_nested_kernel_environment sprop raw) terminates.
Theorem check_template_nested_kernel_environment_sound {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw certificate terminates checked :
 check_template_nested_kernel_environment sprop raw certificate terminates=Some checked ->
 ∥ ∑ (cf:checker_flags) Σ,wf Σ * (trans_global_env Σ=Some checked) ∥.
Proof.
 intro accepted. pose proof(computed:=proj2(hasdef_equiv _ _ terminates) accepted).
 exact(run_template_nested_kernel_environment_sound sprop raw certificate checked computed).
Qed.
