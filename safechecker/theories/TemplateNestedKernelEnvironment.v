(* Distributed under the terms of the MIT license. *)
(** A complete environment-checking path using container-nested positivity.
    This module proves soundness of accepted partial executions; definedness
    of every execution is a separate termination obligation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICCumulativitySpec.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedInductiveCorrectness TemplateNestedInductiveCheck
 TemplateNestedInductiveTyping TemplateDirectInductiveCorrectness TemplateDirectInductiveCheck
 TemplateDirectEnvCheck TemplateDirectDeclarationCheck TemplateDirectCheck TemplateDirectCheckAcceptanceHelpers
 TemplateDirectConversionModel TemplateStagedEnvironment TemplateEnvUniverses TemplateEnvWalk.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Definition nested_kernel_environment sprop guard :=
 direct_global_environment sprop (direct_completed_guard guard) (nested_inductive sprop guard).

Section Correctness.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard) (univs:ContextSet.t) (retro:Retroknowledge.t)
 (hunivs:on_global_univs univs).
Lemma nested_kernel_declaration_sound ds decls
 (wfds:on_global_decls (lift_typing typing) univs retro ds)
 (translated:trans_global_decls ds=Some decls) kn raw checked
 (execution:direct_global_declaration use_sprop (direct_completed_guard guard) (nested_inductive use_sprop guard)
   univs retro decls kn raw ↦ Some checked) :
 ∥ ∑ d,on_global_decls_data (lift_typing typing) univs retro ds kn d *
   (trans_global_decl kn d=Some checked) ∥.
Proof.
 unfold direct_global_declaration in execution.
 destruct(direct_freshb kn decls) eqn:fresh.
 2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
 apply(direct_freshb_spec _ _ _ translated) in fresh.
 destruct(on_udecl_dec univs(raw_universes_decl raw)) as [udecl|bad].
 2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
 pose(Σ:=(mk_global_env univs ds retro,raw_universes_decl raw):global_env_ext).
 assert(wfΣ:wf Σ) by exact(hunivs,wfds).
 destruct resources as [injectivity normalization comparison guardCorrect].
 destruct(injectivity Σ wfΣ) as [hInj],(normalization Σ wfΣ) as [hNorm],(comparison Σ wfΣ) as [hComparison].
 destruct(guardCorrect Σ _ wfΣ (staged_translation_completed _ _ translated)) as [guarded].
 destruct raw as [rawc|rawm].
 - apply nested_direct_bind_some_inv in execution as [s [computed returned]].
   destruct returned as [domain finished]. specialize(finished domain). cbn in finished. injection finished as <-.
   destruct(direct_constant_declaration_correct wfΣ hInj hNorm hComparison
     (completed_direct_environment_contract wfΣ decls translated)
     (completed_direct_conversion_contract wfΣ hInj hNorm hComparison decls translated)
     (direct_sortb use_sprop(global_ext_levels Σ)) (direct_instanceb(global_ext_levels Σ) Σ)
     (direct_sortb_spec Σ) (direct_instanceb_spec _ _) _ guarded rawc) as [result [actual sound]].
   pose proof(direct_hasdef_unique _ _ _ actual computed) as same. subst result.
   destruct sound as [[d [typed erased]]]. apply sq. exists(ConstantDecl d). split.
   + assert(equal:d.(cst_universes)=rawc.(Ast.Env.cst_universes)) by exact(f_equal Ast.Env.cst_universes erased).
     refine {|kn_fresh:=fresh; on_udecl_udecl:=_; on_global_decl_d:=_|}.
     * cbn. now rw equal.
     * cbn. rw equal. exact typed.
   + cbn. now rw erased.
 - apply nested_direct_bind_some_inv in execution as [result [computed returned]].
   destruct returned as [domain finished]. specialize(finished domain). cbn in finished. injection finished as <-.
   assert(res:direct_inductive_resources guard) by (constructor;assumption).
   destruct(nested_inductive_sound guard res Σ decls wfΣ translated kn rawm result eq_refl computed)
     as [[md [[typed erased] equal]]].
   apply sq. exists(InductiveDecl md). split.
   + refine {|kn_fresh:=fresh; on_udecl_udecl:=_; on_global_decl_d:=_|}.
     * cbn. rw equal. exact udecl.
     * cbn. rw equal. exact typed.
   + cbn. now rw erased.
Qed.
Theorem nested_kernel_declarations_sound raws checked
 (execution:direct_global_declarations use_sprop (direct_completed_guard guard) (nested_inductive use_sprop guard)
   univs retro raws ↦ Some checked) :
 ∥ ∑ ds,on_global_decls (lift_typing typing) univs retro ds * (trans_global_decls ds=Some checked) ∥.
Proof.
 induction raws as [|[kn raw] rest ih] in checked,execution |- *.
 - destruct execution as [domain finished]. specialize(finished domain). cbn in finished. injection finished as <-.
   apply sq. exists []; split; [constructor|reflexivity].
 - cbn[direct_global_declarations] in execution.
   apply nested_direct_bind_some_inv in execution as [decls [computed remaining]].
   apply nested_direct_bind_some_inv in remaining as [head [accepted returned]].
   destruct returned as [domain finished]. specialize(finished domain). cbn in finished. injection finished as <-.
   destruct(ih decls computed) as [[ds [wfds translated]]].
   destruct(nested_kernel_declaration_sound ds decls wfds translated kn raw head accepted) as [[d [typed erased]]].
   apply sq. exists((kn,d)::ds). split; [constructor;assumption|now apply trans_global_declarations_cons].
Qed.
End Correctness.
Theorem nested_kernel_environment_sound {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard) raw checked
 (execution:nested_kernel_environment use_sprop guard raw ↦ Some checked) :
 ∥ ∑ Σ,wf Σ * (trans_global_env Σ=Some checked) ∥.
Proof.
 unfold nested_kernel_environment,direct_global_environment in execution.
 destruct(on_global_univs_dec raw.(Ast.Env.universes)) as [univs|bad].
 2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
 apply nested_direct_bind_some_inv in execution as [decls [computed returned]].
 destruct returned as [domain finished]. specialize(finished domain). cbn in finished. injection finished as <-.
 destruct(nested_kernel_declarations_sound guard resources raw.(Ast.Env.universes) raw.(Ast.Env.retroknowledge)
   univs raw.(Ast.Env.declarations) decls computed) as [[sources [wfdecls translated]]].
 apply sq. exists(mk_global_env raw.(Ast.Env.universes) sources raw.(Ast.Env.retroknowledge)). split.
 - exact(univs,wfdecls).
 - unfold trans_global_env. cbn[declarations universes retroknowledge]. now rw translated.
Qed.

From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectKernelEnvironment.
(** Public partial API. Running the checker does not require a kernel
    certificate or a proof that this input terminates. Correctness resources
    belong to the acceptance theorem, not to the executable interface.
    [None] is a completed refusal; absence of a result is not [None]. *)
Definition run_template_nested_kernel_environment {tgc:TemplateGuardChecker}
 sprop raw : partial (option Ast.Env.global_env) :=
 nested_kernel_environment sprop template_guard raw.

Theorem run_template_nested_kernel_environment_sound {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw (certificate:direct_kernel_environment_certificate sprop) checked :
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 ∥ ∑ (cf:checker_flags) Σ,wf Σ * (trans_global_env Σ=Some checked) ∥.
Proof.
 intro computed. destruct certificate as [cf gcc tgco -> assumptions].
 destruct(nested_kernel_environment_sound template_guard (template_guard_resources assumptions) raw checked computed)
   as [[Σ [wellformed translated]]].
 apply sq. exists cf,Σ. now split.
Qed.

(** Compatibility value API for callers that already have definedness of
    this particular run. This is not the entry point for arbitrary inputs;
    erasing its proof arguments does not discharge their logical obligations. *)
Definition check_template_nested_kernel_environment {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw (_:direct_kernel_environment_certificate sprop)
 (terminates:defined(nested_kernel_environment sprop template_guard raw)) : option Ast.Env.global_env :=
 value (run_template_nested_kernel_environment sprop raw) terminates.
Theorem check_template_nested_kernel_environment_sound {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw certificate terminates checked :
 check_template_nested_kernel_environment sprop raw certificate terminates=Some checked ->
 ∥ ∑ (cf:checker_flags) Σ,wf Σ * (trans_global_env Σ=Some checked) ∥.
Proof.
 intro accepted. pose proof(computed:=proj2(hasdef_equiv _ _ terminates) accepted).
 exact(run_template_nested_kernel_environment_sound sprop raw certificate checked computed).
Qed.
