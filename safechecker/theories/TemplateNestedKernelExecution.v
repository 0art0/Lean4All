(* Distributed under the terms of the MIT license. *)
(** Completed checking of a well-formed nested environment returns its exact
    erasure. The public API also requires successful recorded-prefix validation.
    The core completeness result is retained separately. Definedness is supplied separately; all typing/normalization and guard
    resources are the existing kernel contract. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.SafeChecker Require Import TemplateDirectKernelCompleteness.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectKernelCore TemplateDirectInductiveCompleteness
  TemplateDirectInductiveCorrectness TemplateDirectInductiveCheck TemplateDirectEnvCheck
  TemplateDirectArityCheck TemplateDirectDeclarationCheck TemplateDirectCheckCompleteness
  TemplateDirectCheck TemplateDirectCheckAcceptanceHelpers TemplateDirectConversionModel
  TemplateStagedEnvironment TemplateEnvUniverses TemplateEnvWalk PCUICEqualityDec.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateNestedInductiveExecution TemplateNestedInductiveCheck
 TemplateNestedKernelCore TemplateNestedPositivityRawSoundness TemplateNestedPositivityFixfree
 TemplateNestedPositivityLinks.
From MetaRocq.PCUIC Require Import PCUICCumulativitySpec.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.

(** Completeness of a positivity check is relative to a condition on the
    inductive blocks, checked at their own prefix ([nested_env_condition]).
    For the production check the condition is fixpoint-freedom with
    decreasing openings ([nested_env_fixfree]). *)
Definition nested_decl_condition {cf : checker_flags} (condition : nested_positivity_condition) univs retro ds kn d : Type :=
  match d with
  | InductiveDecl md =>
      match trans_global_decls ds with
      | Some decls => nested_block_condition condition
          (mk_global_env univs ds retro, universes_decl_of_decl (InductiveDecl md)) kn md
          (nested_checked_declarations decls kn md)
      | None => unit
      end
  | ConstantDecl _ => unit
  end.
Fixpoint nested_decls_condition {cf : checker_flags} condition univs retro (ds : global_declarations) : Type :=
  match ds with
  | [] => unit
  | (kn, d) :: ds => nested_decl_condition condition univs retro ds kn d * nested_decls_condition condition univs retro ds
  end.
Definition nested_env_condition {cf : checker_flags} condition (Σ : global_env) : Type :=
  nested_decls_condition condition Σ.(universes) Σ.(retroknowledge) Σ.(declarations).
Definition nested_env_fixfree {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env) : Type :=
  nested_env_condition nested_fixfree_condition Σ.

Section Complete.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard (resources : direct_inductive_resources guard)
  (complete : direct_inductive_guard_complete guard)
  positivity condition (pcomplete : nested_positivity_complete positivity condition)
  univs (retro : Retroknowledge.t) (hunivs : on_global_univs univs).

Lemma nested_kernel_declaration_execution_complete ds decls
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls) kn d raw
    (valid : on_global_decls_data (lift_typing typing) univs retro ds kn d)
    (fixfree : nested_decl_condition condition univs retro ds kn d)
    (erased : trans_global_decl kn d = Some raw)
    (hinv : forall tag cdecl, direct_primitive_constant retro tag = Some kn -> d = ConstantDecl cdecl ->
      primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None)
    (hprefix : retroknowledge_wellformed_env (mk_global_env univs ds retro)) :
  forall result,direct_global_declaration use_sprop(direct_completed_guard guard)(nested_inductive use_sprop guard positivity)
    univs retro decls kn raw ↦ result -> result=Some raw.
Proof.
 intros result execution.
  destruct d as [cd|md].
  - pose proof (computed := direct_kernel_declaration_complete guard resources complete univs retro hunivs
      ds decls wfds translated kn (ConstantDecl cd) raw valid tt erased hinv hprefix).
    cbn in erased. injection erased as <-.
    eapply direct_hasdef_unique; [exact execution|exact computed].
  - rename md into d.
  destruct valid as [fresh own universesValid valid].
  assert (freshb : direct_freshb kn decls = true) by (now apply (direct_freshb_spec _ _ _ translated)).
  assert (universes : raw_universes_decl raw = universes_decl_of_decl (InductiveDecl d)).
  { cbn in erased.
    destruct (trans_minductive_body kn d) as [rawmd|] eqn:body; [|discriminate].
    injection erased as <-. exact (f_equal signature_universes (completed_mutual_signature_trans _ _ _ body)). }
  unfold direct_global_declaration in execution. try rw direct_declaration_universes_prepare in execution. fold (on_udecl_dec univs) in execution. rw freshb in execution.
  destruct (on_udecl_dec univs (raw_universes_decl raw)) as [udecl|bad].
  2: { exfalso. apply bad. now rw universes. }
  pose (Σ := (mk_global_env univs ds retro, universes_decl_of_decl (InductiveDecl d)) : global_env_ext).
  assert (wfΣ : wf Σ) by exact (box hunivs, wfds).
  cbn in erased. destruct (trans_minductive_body kn d) as [rawmd|] eqn:body; [|discriminate].
    injection erased as <-. cbn[raw_universes_decl]in execution.
    unfold direct_bind in execution. apply nested_partial_bind_inv in execution as[value[checked returned]].
    assert(value=Some rawmd).
    { eapply(nested_inductive_execution_complete guard resources complete positivity condition pcomplete (hretroW := retroknowledge_wellformed_of_env Σ hprefix) Σ decls wfΣ translated
        kn d rawmd value eq_refl fresh universesValid valid (ltac:(cbn in fixfree; rw translated in fixfree; exact fixfree)) body). exact checked. }
    subst value. symmetry. eapply direct_hasdef_unique;[apply hasdef_ret|exact returned].
Qed.

Theorem nested_kernel_declarations_execution_complete ds raws
 (valid:on_global_decls(lift_typing typing)univs retro ds)
 (erased:trans_global_decls ds=Some raws)
 (hretro : forall kn d, In (kn, d) ds -> forall tag cdecl, direct_primitive_constant retro tag = Some kn ->
   d = ConstantDecl cdecl -> primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None)
 (fixfree:nested_decls_condition condition univs retro ds):
 forall result,direct_global_declarations use_sprop(direct_completed_guard guard)(nested_inductive use_sprop guard positivity)
  univs retro raws ↦ result->result=Some raws.
Proof.
 induction valid as[|ds kn d formed ih valid]in raws,erased,hretro,fixfree|-*;intros result execution.
 - cbn in erased. injection erased as <-. symmetry. eapply direct_hasdef_unique;[apply hasdef_ret|exact execution].
 - destruct fixfree as [here there].
   change(match option_map(fun d=>(kn,d))(trans_global_decl kn d),trans_global_decls ds with
     Some kd,Some ds=>Some(kd::ds)|_,_=>None end=Some raws)in erased.
   destruct(trans_global_decl kn d)as[raw|]eqn:decl,(trans_global_decls ds)as[rest|]eqn:tail;try discriminate.
   injection erased as <-. cbn[direct_global_declarations]in execution. unfold direct_bind at 1 in execution.
   apply nested_partial_bind_inv in execution as[prefix[checked_tail remaining]].
   assert(prefix=Some rest)by(exact(ih rest eq_refl (fun kn' d' hin => hretro kn' d' (or_intror hin)) there prefix checked_tail)). subst prefix.
   cbn in remaining. unfold direct_bind in remaining.
   apply nested_partial_bind_inv in remaining as[head[checked_head returned]].
   assert(head=Some raw).
   { eapply nested_kernel_declaration_execution_complete; try eassumption.
     - exact (hretro kn d (or_introl eq_refl)).
     - exact (retroknowledge_wellformed_env_of_decls _ _ _ (fun kn' d' hin => hretro kn' d' (or_intror hin))). }
   subst head.
   symmetry. eapply direct_hasdef_unique;[apply hasdef_ret|exact returned].
Qed.
End Complete.

Theorem nested_kernel_environment_execution_complete
 {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}guard
 (resources:direct_inductive_resources guard)(complete:direct_inductive_guard_complete guard)
 positivity condition (pcomplete:nested_positivity_complete positivity condition)
 Σ raw result(valid:wf Σ)(erased:trans_global_env Σ=Some raw)(hretro:retroknowledge_wellformed_env Σ)
 (fixfree:nested_env_condition condition Σ):
 nested_kernel_environment use_sprop guard positivity raw ↦ result->result=Some raw.
Proof.
 intro execution. pose proof (hdecls := retroknowledge_wellformed_decls Σ hretro). destruct Σ as[univs ds retro].
 change(option_map(fun decls=>{|Ast.Env.universes:=univs;Ast.Env.declarations:=decls;Ast.Env.retroknowledge:=retro|})
   (trans_global_decls ds)=Some raw)in erased.
 destruct(trans_global_decls ds)as[decls|]eqn:translated;[|discriminate]. cbn in erased. injection erased as <-.
 unfold nested_kernel_environment,direct_global_environment in execution. cbn in execution.
 destruct(on_global_univs_dec univs)as[universes|bad];[|exact(False_rect _(bad (unbox valid.1)))].
 unfold direct_bind in execution. apply nested_partial_bind_inv in execution as[checked[computed returned]].
 assert(checked=Some decls).
 { exact(nested_kernel_declarations_execution_complete guard resources complete positivity condition pcomplete univs retro (unbox valid.1)
     ds decls valid.2 translated hdecls fixfree checked computed). }
 subst checked. symmetry. eapply direct_hasdef_unique;[apply hasdef_ret|exact returned].
Qed.

Theorem nested_core_check_complete
 {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {tgc:TemplateGuardChecker}{tgco:TemplateGuardCoincide}{tgob:TemplateGuardObligations}(assumptions:direct_kernel_assumptions)
 Σ raw(valid:wf Σ)(erased:trans_global_env Σ=Some raw)(hretro:retroknowledge_wellformed_env Σ)
 (fixfree:nested_env_fixfree Σ)(certificate:direct_kernel_environment_certificate use_sprop)
 (terminates:defined(nested_kernel_environment use_sprop template_recursive_guard template_nested_positivity_check raw)):
 TemplateNestedKernelCore.check_template_nested_kernel_environment use_sprop raw certificate terminates=Some raw.
Proof.
 eapply(nested_kernel_environment_execution_complete template_recursive_guard(template_guard_resources assumptions)
  (fun Σ ds valid translated=>sq(template_guard_complete Σ ds translated valid))
  template_nested_positivity_check nested_fixfree_condition template_nested_positivity_complete Σ raw _ valid erased hretro fixfree).
 exact(proj2(hasdef_equiv _ _ terminates)eq_refl).
Qed.

From MetaRocq.SafeChecker Require Import TemplateNestedKernelEnvironment
 TemplateDeclarationUniformityEnvironment UniformPrefixSelection.

Theorem check_template_nested_kernel_environment_complete
 {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {tgc:TemplateGuardChecker}{tgco:TemplateGuardCoincide}{tgob:TemplateGuardObligations}(assumptions:direct_kernel_assumptions)
 Σ raw(valid:wf Σ)(erased:trans_global_env Σ=Some raw)(hretro:retroknowledge_wellformed_env Σ)
 (fixfree:nested_env_fixfree Σ)(certificate:direct_kernel_environment_certificate use_sprop)
 (terminates:defined(nested_kernel_environment use_sprop template_recursive_guard template_nested_positivity_check raw))
 (uniform:validate_declaration_uniformity raw ↦ Some raw):
 check_template_nested_kernel_environment use_sprop raw certificate terminates=Some raw.
Proof.
 pose proof(proj2(hasdef_equiv _ _ terminates)
   (nested_core_check_complete assumptions Σ raw valid erased hretro fixfree certificate terminates))as computed.
 apply(proj1(hasdef_equiv _ _ _)). eapply hasdef_bind;[exact computed|exact uniform].
Qed.

Theorem check_template_nested_kernel_environment_correct
 {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {tgc:TemplateGuardChecker}{tgco:TemplateGuardCoincide}{tgob:TemplateGuardObligations}(assumptions:direct_kernel_assumptions)
 raw(certificate:direct_kernel_environment_certificate use_sprop)
 (terminates:defined(nested_kernel_environment use_sprop template_recursive_guard template_nested_positivity_check raw)):
 (check_template_nested_kernel_environment use_sprop raw certificate terminates=Some raw ->
  ∥ ∑ Σ,(wf Σ*(trans_global_env Σ=Some raw))*retroknowledge_wellformed_env Σ ∥) /\
 (∥ ∑ Σ,(wf Σ*(trans_global_env Σ=Some raw))*retroknowledge_wellformed_env Σ*nested_env_fixfree Σ*
     (validate_declaration_uniformity raw ↦ Some raw) ∥ ->
  check_template_nested_kernel_environment use_sprop raw certificate terminates=Some raw).
Proof.
 split.
 - intro accepted. pose proof(proj2(hasdef_equiv _ _ _)accepted)as execution.
   apply with_declaration_uniformity_observed in execution as[computed validated].
   apply(nested_kernel_environment_sound template_recursive_guard(template_guard_resources assumptions)
   template_nested_positivity_check template_nested_positivity_sound raw raw).
   exact computed.
 - intros[[Σ[[[[valid erased] hretro] fixfree] uniform]]].
   exact(check_template_nested_kernel_environment_complete assumptions Σ raw valid erased hretro fixfree certificate terminates uniform).
Qed.

Theorem check_template_nested_kernel_environment_rejects
 {cf:checker_flags}{gc:GuardChecker}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {tgc:TemplateGuardChecker}{tgco:TemplateGuardCoincide}{tgob:TemplateGuardObligations}(assumptions:direct_kernel_assumptions)
 raw(certificate:direct_kernel_environment_certificate use_sprop)
 (terminates:defined(nested_kernel_environment use_sprop template_recursive_guard template_nested_positivity_check raw)):
 check_template_nested_kernel_environment use_sprop raw certificate terminates=None ->
 ~∥ ∑ Σ,(wf Σ*(trans_global_env Σ=Some raw))*retroknowledge_wellformed_env Σ*nested_env_fixfree Σ*
     (validate_declaration_uniformity raw ↦ Some raw) ∥.
Proof.
 intros rejected wellformed.
 pose proof(proj2(check_template_nested_kernel_environment_correct assumptions raw certificate terminates)wellformed)as accepted.
 congruence.
Qed.
