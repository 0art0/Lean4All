(* Distributed under the terms of the MIT license. *)
(** Completed checking of a well-formed nested environment returns its exact
    erasure. The public API characterizes well-formed erasures and cannot reject
    them. Definedness is supplied separately; all typing/normalization and guard
    resources are the existing kernel contract. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectKernelEnvironment TemplateDirectInductiveCompleteness
  TemplateDirectInductiveCorrectness TemplateDirectInductiveCheck TemplateDirectEnvCheck
  TemplateDirectArityCheck TemplateDirectDeclarationCheck TemplateDirectCheckCompleteness
  TemplateDirectCheck TemplateDirectCheckAcceptanceHelpers TemplateDirectConversionModel
  TemplateStagedEnvironment TemplateEnvUniverses TemplateEnvWalk PCUICEqualityDec.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateNestedInductiveExecution TemplateNestedInductiveCheck
 TemplateNestedKernelEnvironment TemplateNestedPositivityRawSoundness.
Section Complete.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard (resources : direct_inductive_resources guard)
  (complete : direct_inductive_guard_complete guard)
  univs (retro : Retroknowledge.t) (hunivs : on_global_univs univs).

Lemma nested_kernel_declaration_execution_complete ds decls
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls) kn d raw
    (valid : on_global_decls_data (lift_typing typing) univs retro ds kn d)
    (erased : trans_global_decl kn d = Some raw) :
  forall result,direct_global_declaration use_sprop(direct_completed_guard guard)(nested_inductive use_sprop guard)
    univs retro decls kn raw ↦ result -> result=Some raw.
Proof.
 intros result execution.
  destruct valid as [fresh own universesValid valid].
  assert (freshb : direct_freshb kn decls = true) by (now apply (direct_freshb_spec _ _ _ translated)).
  assert (universes : raw_universes_decl raw = universes_decl_of_decl d).
  { destruct d as [cd|md]; cbn in erased.
    - injection erased as <-. reflexivity.
    - destruct (trans_minductive_body kn md) as [rawmd|] eqn:body; [|discriminate].
      injection erased as <-. exact (f_equal signature_universes (completed_mutual_signature_trans _ _ _ body)). }
  unfold direct_global_declaration in execution. rw freshb in execution.
  destruct (on_udecl_dec univs (raw_universes_decl raw)) as [udecl|bad].
  2: { exfalso. apply bad. now rw universes. }
  pose (Σ := (mk_global_env univs ds retro, universes_decl_of_decl d) : global_env_ext).
  assert (wfΣ : wf Σ) by exact (hunivs, wfds).
  destruct resources as [injectivity normalization comparison guardCorrect].
  destruct (injectivity Σ wfΣ) as [hInj], (normalization Σ wfΣ) as [hNorm], (comparison Σ wfΣ) as [hComparison].
  pose proof (prefix := staged_translation_completed _ _ translated).
  destruct (guardCorrect Σ _ wfΣ prefix) as [guarded], (complete Σ _ wfΣ prefix) as [completeGuard].
  pose (settings := TemplateDirectCheckCompleteness.public_direct_settings wfΣ hInj hNorm hComparison translated
    (direct_sortb use_sprop (global_ext_levels Σ)) (direct_sortb_spec Σ) _ guarded completeGuard).
  destruct d as [cd|md].
  - cbn in erased. injection erased as <-. cbn[raw_universes_decl]in execution.
    destruct (direct_constant_declaration_complete settings cd valid) as [view [s computed]].
    pose proof(nested_direct_bind_known_some _ _ s result computed execution)as returned.
    rw view in returned. symmetry. eapply direct_hasdef_unique;[apply hasdef_ret|exact returned].
  - cbn in erased. destruct (trans_minductive_body kn md) as [rawmd|] eqn:body; [|discriminate].
    injection erased as <-. cbn[raw_universes_decl]in execution.
    assert (res : direct_inductive_resources guard) by (constructor; assumption).
    unfold direct_bind in execution. apply nested_partial_bind_inv in execution as[value[checked returned]].
    assert(value=Some rawmd).
    { eapply(nested_inductive_execution_complete guard res complete Σ decls wfΣ translated
        kn md rawmd value eq_refl fresh universesValid valid body). exact checked. }
    subst value. symmetry. eapply direct_hasdef_unique;[apply hasdef_ret|exact returned].
Qed.

Theorem nested_kernel_declarations_execution_complete ds raws
 (valid:on_global_decls(lift_typing typing)univs retro ds)
 (erased:trans_global_decls ds=Some raws):
 forall result,direct_global_declarations use_sprop(direct_completed_guard guard)(nested_inductive use_sprop guard)
  univs retro raws ↦ result->result=Some raws.
Proof.
 induction valid as[|ds kn d formed ih valid]in raws,erased|-*;intros result execution.
 - cbn in erased. injection erased as <-. symmetry. eapply direct_hasdef_unique;[apply hasdef_ret|exact execution].
 - change(match option_map(fun d=>(kn,d))(trans_global_decl kn d),trans_global_decls ds with
     Some kd,Some ds=>Some(kd::ds)|_,_=>None end=Some raws)in erased.
   destruct(trans_global_decl kn d)as[raw|]eqn:decl,(trans_global_decls ds)as[rest|]eqn:tail;try discriminate.
   injection erased as <-. cbn[direct_global_declarations]in execution. unfold direct_bind at 1 in execution.
   apply nested_partial_bind_inv in execution as[prefix[checked_tail remaining]].
   assert(prefix=Some rest)by(exact(ih rest eq_refl prefix checked_tail)). subst prefix.
   cbn in remaining. unfold direct_bind in remaining.
   apply nested_partial_bind_inv in remaining as[head[checked_head returned]].
   assert(head=Some raw)by(eapply nested_kernel_declaration_execution_complete;eassumption). subst head.
   symmetry. eapply direct_hasdef_unique;[apply hasdef_ret|exact returned].
Qed.
End Complete.

Theorem nested_kernel_environment_execution_complete
 {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}guard
 (resources:direct_inductive_resources guard)(complete:direct_inductive_guard_complete guard)
 Σ raw result(valid:wf Σ)(erased:trans_global_env Σ=Some raw):
 nested_kernel_environment use_sprop guard raw ↦ result->result=Some raw.
Proof.
 intro execution. destruct Σ as[univs ds retro].
 change(option_map(fun decls=>{|Ast.Env.universes:=univs;Ast.Env.declarations:=decls;Ast.Env.retroknowledge:=retro|})
   (trans_global_decls ds)=Some raw)in erased.
 destruct(trans_global_decls ds)as[decls|]eqn:translated;[|discriminate]. cbn in erased. injection erased as <-.
 unfold nested_kernel_environment,direct_global_environment in execution. cbn in execution.
 destruct(on_global_univs_dec univs)as[universes|bad];[|exact(False_rect _(bad valid.1))].
 unfold direct_bind in execution. apply nested_partial_bind_inv in execution as[checked[computed returned]].
 assert(checked=Some decls).
 { exact(nested_kernel_declarations_execution_complete guard resources complete univs retro valid.1
     ds decls valid.2 translated checked computed). }
 subst checked. symmetry. eapply direct_hasdef_unique;[apply hasdef_ret|exact returned].
Qed.

Theorem check_template_nested_kernel_environment_complete
 {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {tgc:TemplateGuardChecker}{tgco:TemplateGuardCoincide}(assumptions:direct_kernel_assumptions)
 Σ raw(valid:wf Σ)(erased:trans_global_env Σ=Some raw)
 (certificate:direct_kernel_environment_certificate use_sprop)
 (terminates:defined(nested_kernel_environment use_sprop template_guard raw)):
 check_template_nested_kernel_environment use_sprop raw certificate terminates=Some raw.
Proof.
 eapply(nested_kernel_environment_execution_complete template_guard(template_guard_resources assumptions)
  (fun Σ ds _ translated=>sq(template_guard_complete Σ ds translated))Σ raw _ valid erased).
 exact(proj2(hasdef_equiv _ _ terminates)eq_refl).
Qed.

Theorem check_template_nested_kernel_environment_iff
 {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {tgc:TemplateGuardChecker}{tgco:TemplateGuardCoincide}(assumptions:direct_kernel_assumptions)
 raw(certificate:direct_kernel_environment_certificate use_sprop)
 (terminates:defined(nested_kernel_environment use_sprop template_guard raw)):
 check_template_nested_kernel_environment use_sprop raw certificate terminates=Some raw <->
 ∥ ∑ Σ,wf Σ*(trans_global_env Σ=Some raw) ∥.
Proof.
 split.
 - intro accepted. apply(nested_kernel_environment_sound template_guard(template_guard_resources assumptions)raw raw).
   exact(proj2(hasdef_equiv _ _ terminates)accepted).
 - intros[[Σ[valid erased]]].
   exact(check_template_nested_kernel_environment_complete assumptions Σ raw valid erased certificate terminates).
Qed.

Theorem check_template_nested_kernel_environment_rejects
 {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {tgc:TemplateGuardChecker}{tgco:TemplateGuardCoincide}(assumptions:direct_kernel_assumptions)
 raw(certificate:direct_kernel_environment_certificate use_sprop)
 (terminates:defined(nested_kernel_environment use_sprop template_guard raw)):
 check_template_nested_kernel_environment use_sprop raw certificate terminates=None ->
 ~∥ ∑ Σ,wf Σ*(trans_global_env Σ=Some raw) ∥.
Proof.
 intros rejected wellformed.
 pose proof(proj2(check_template_nested_kernel_environment_iff assumptions raw certificate terminates)wellformed)as accepted.
 congruence.
Qed.
