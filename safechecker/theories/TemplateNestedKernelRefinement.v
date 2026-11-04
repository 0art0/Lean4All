(* Distributed under the terms of the MIT license. *)
(** The nested environment path preserves every successful ordinary execution,
    including its exact checked output. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivityLinks.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedInductiveRefinement TemplateNestedInductiveCheck
 TemplateNestedInductiveTyping TemplateNestedKernelCore TemplateDirectInductiveCorrectness
 TemplateDirectInductiveCheck TemplateDirectKernelCore TemplateDirectEnvCheck
 TemplateDirectCheck TemplateDirectCheckAcceptanceHelpers TemplateStagedEnvironment
 TemplateEnvUniverses TemplateEnvWalk TemplateGuardSpecification
 TemplateDirectKernelCompleteness TemplateDirectInductiveCompleteness.
From MetaRocq.SafeChecker Require Import TemplateDirectKernelEnvironment TemplateNestedKernelEnvironment
 TemplateDeclarationUniformityEnvironment UniformPrefixSelection.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Section Declarations.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard) (univs:ContextSet.t) (retro:Retroknowledge.t)
 (hunivs:on_global_univs univs).
Lemma nested_declaration_preserves_direct_acceptance ds decls
 (wfds:on_global_decls (lift_typing typing) univs retro ds)
 (translated:trans_global_decls ds=Some decls) (hretro:retroknowledge_wellformed_env (mk_global_env univs ds retro)) kn raw checked
 (execution:direct_global_declaration use_sprop (direct_completed_guard guard) (direct_inductive use_sprop guard)
   univs retro decls kn raw ↦ Some checked) :
 direct_global_declaration use_sprop (direct_completed_guard guard) (nested_inductive use_sprop guard template_nested_positivity_check)
   univs retro decls kn raw ↦ Some checked.
Proof.
 unfold direct_global_declaration in execution |- *. try rw direct_declaration_universes_prepare in execution |- *. fold (on_udecl_dec univs) in execution |- *.
 destruct(direct_freshb kn decls).
 2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
 destruct(on_udecl_dec univs(raw_universes_decl raw)) as [udecl|bad].
 2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
 destruct raw as [rawc|rawm]; [exact execution|].
 apply nested_direct_bind_some_inv in execution as [result [computed returned]].
 pose(Σ:=(mk_global_env univs ds retro,rawm.(Ast.Env.ind_universes)):global_env_ext).
 assert(wfΣ:wf Σ) by exact(box hunivs,wfds).
 eapply direct_bind_some; [|exact returned].
 exact(nested_inductive_preserves_direct_acceptance guard resources (hretroW := retroknowledge_wellformed_of_env Σ hretro) Σ decls wfΣ translated
   kn rawm result eq_refl computed).
Qed.
Theorem nested_declarations_preserve_direct_acceptance raws checked
 (execution:direct_global_declarations use_sprop (direct_completed_guard guard) (direct_inductive use_sprop guard)
   univs retro raws ↦ Some checked) :
 direct_global_declarations use_sprop (direct_completed_guard guard) (nested_inductive use_sprop guard template_nested_positivity_check)
   univs retro raws ↦ Some checked.
Proof.
 induction raws as [|[kn raw] rest ih] in checked,execution |- *; [exact execution|].
 cbn[direct_global_declarations] in execution |- *.
 apply nested_direct_bind_some_inv in execution as [decls [computed remaining]].
 apply nested_direct_bind_some_inv in remaining as [head [accepted returned]].
 pose proof(ih decls computed) as nested_tail.
 destruct(nested_kernel_declarations_sound guard resources template_nested_positivity_check template_nested_positivity_sound univs retro hunivs rest decls nested_tail)
   as [[ds [[wfds translated] hretro]]].
 eapply direct_bind_some; [exact nested_tail|].
 eapply direct_bind_some; [|exact returned].
 exact(nested_declaration_preserves_direct_acceptance ds decls wfds translated hretro kn raw head accepted).
Qed.
End Declarations.
Theorem nested_kernel_preserves_direct_acceptance {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect} guard
 (resources:direct_inductive_resources guard) raw checked
 (execution:direct_kernel_environment use_sprop guard raw ↦ Some checked) :
 nested_kernel_environment use_sprop guard template_nested_positivity_check raw ↦ Some checked.
Proof.
 unfold direct_kernel_environment,nested_kernel_environment,direct_global_environment in execution |- *.
 destruct(on_global_univs_dec raw.(Ast.Env.universes)) as [univs|bad].
 2:{ destruct execution as [domain impossible]. discriminate(impossible domain). }
 apply nested_direct_bind_some_inv in execution as [decls [computed returned]].
 eapply direct_bind_some; [|exact returned].
 exact(nested_declarations_preserve_direct_acceptance guard resources raw.(Ast.Env.universes)
   raw.(Ast.Env.retroknowledge) univs raw.(Ast.Env.declarations) decls computed).
Qed.
Theorem nested_kernel_executes_on_direct_acceptance {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw certificate checked :
 check_template_kernel_environment sprop raw certificate=Some checked ->
 nested_kernel_environment sprop template_recursive_guard template_nested_positivity_check raw ↦ Some checked.
Proof.
 intro accepted. pose proof(computed:=proj2(hasdef_equiv _ _ _) accepted).
 apply with_declaration_uniformity_observed in computed as[computed validated].
 destruct certificate as [cf gcc tgco tgob -> assumptions].
 exact(nested_kernel_preserves_direct_acceptance template_recursive_guard (template_guard_resources assumptions)
   raw checked computed).
Qed.
Corollary nested_kernel_defined_on_direct_acceptance {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw certificate checked :
 check_template_kernel_environment sprop raw certificate=Some checked ->
 defined(nested_kernel_environment sprop template_recursive_guard template_nested_positivity_check raw).
Proof.
 intro accepted. destruct(nested_kernel_executes_on_direct_acceptance sprop raw certificate checked accepted)
   as [domain computed]. exact domain.
Qed.
Theorem run_template_nested_preserves_direct_acceptance {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw certificate checked :
 check_template_kernel_environment sprop raw certificate=Some checked ->
 run_template_nested_kernel_environment sprop raw ↦ Some checked.
Proof.
 intro accepted.
 pose proof(proj2(hasdef_equiv _ _ _)accepted)as execution.
 apply with_declaration_uniformity_observed in execution as[computed validated].
 eapply hasdef_bind;[exact(nested_kernel_executes_on_direct_acceptance sprop raw certificate checked accepted)|exact validated].
Qed.
Theorem check_template_nested_preserves_direct_acceptance {gc:GuardChecker} {tgc:TemplateGuardChecker}
 sprop raw certificate terminates checked :
 check_template_kernel_environment sprop raw certificate=Some checked ->
 check_template_nested_kernel_environment sprop raw certificate terminates=Some checked.
Proof.
 intro accepted. apply(proj1(hasdef_equiv _ _ _)).
 exact(run_template_nested_preserves_direct_acceptance sprop raw certificate checked accepted).
Qed.

(** Declarative completeness and termination for the ordinary fragment follow
    from the existing checker, without a nested-inspection premise. *)
Corollary nested_kernel_environment_ordinary_complete {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 guard (resources:direct_inductive_resources guard) (complete:direct_inductive_guard_complete guard)
 Σ raw (valid:wf Σ) (ordinary:direct_environment_ordinary_positivity Σ)
 (erased:trans_global_env Σ=Some raw) (hretro:retroknowledge_wellformed_env Σ) :
 nested_kernel_environment use_sprop guard template_nested_positivity_check raw ↦ Some raw.
Proof.
 apply(nested_kernel_preserves_direct_acceptance guard resources).
 exact(direct_kernel_environment_complete guard resources complete Σ raw valid ordinary erased hretro).
Qed.
Corollary nested_kernel_environment_ordinary_terminates {cf:checker_flags} {gc:GuardChecker} {gcc:GuardCheckerCorrect}
 guard (resources:direct_inductive_resources guard) (complete:direct_inductive_guard_complete guard)
 Σ raw (valid:wf Σ) (ordinary:direct_environment_ordinary_positivity Σ)
 (erased:trans_global_env Σ=Some raw) (hretro:retroknowledge_wellformed_env Σ) :
 defined(nested_kernel_environment use_sprop guard template_nested_positivity_check raw).
Proof.
 destruct(nested_kernel_environment_ordinary_complete guard resources complete Σ raw valid ordinary erased hretro)
   as [domain computed]. exact domain.
Qed.
Theorem check_template_nested_kernel_environment_ordinary_complete {cf:checker_flags} {gc:GuardChecker}
 {gcc:GuardCheckerCorrect} {tgc:TemplateGuardChecker} {tgco:TemplateGuardCoincide}{tgob:TemplateGuardObligations}
 (assumptions:direct_kernel_assumptions) Σ raw (valid:wf Σ)
 (ordinary:direct_environment_ordinary_positivity Σ) (erased:trans_global_env Σ=Some raw) (hretro:retroknowledge_wellformed_env Σ)
 (certificate:direct_kernel_environment_certificate use_sprop) terminates
 (uniform:validate_declaration_uniformity raw ↦ Some raw) :
 check_template_nested_kernel_environment use_sprop raw certificate terminates=Some raw.
Proof.
 pose proof(nested_kernel_environment_ordinary_complete template_recursive_guard (template_guard_resources assumptions)
   (fun Σ ds valid translated=>sq(template_guard_complete Σ ds translated valid)) Σ raw valid ordinary erased hretro)as computed.
 apply(proj1(hasdef_equiv _ _ _)). eapply hasdef_bind;[exact computed|exact uniform].
Qed.
