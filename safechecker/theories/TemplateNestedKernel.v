(* Distributed under the terms of the MIT license. *)

(** * TemplateNestedKernelEnvironment *)

(** Public environment checking includes recorded-prefix validation. The core
    stays below typed readers to avoid a cyclic correctness dependency. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICUniformParameters PCUICGuardSpecification PCUICPrimitiveFree
 PCUICPositivityDefault PCUICComparisonPositivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Export TemplateNestedKernelCore.
From MetaRocq.SafeChecker Require Import TemplateDeclarationUniformityKernel
  TemplateDeclarationUniformity TemplateGuardSpecification TemplateDirectCheck
  TemplateDirectKernelCore TemplateNestedPositivityLinks.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Template Require Ast.
From MetaRocq.SafeChecker Require TemplateKernelView TemplateDirectInductiveCheck TemplateDirectEnvCheck TemplateDirectArityCheck TemplateStagedEnvironment TemplateEnvUniverses TemplateDirectKernelCompleteness TemplateDirectInductiveCompleteness TemplateDirectInductiveCorrectness TemplateDirectDeclarationCheck TemplateDirectCheckCompleteness TemplateDirectCheckAcceptanceHelpers TemplateDirectConversionModel TemplateEnvWalk PCUICEqualityDec TemplateNestedInductive TemplateNestedPositivitySoundness TemplateNestedPositivityChecker TemplateDirectKernelEnvironment.
From MetaRocq.TemplatePCUIC Require PCUICToTemplateVariance.
From Partial Require PFix.
From MetaRocq.PCUIC Require PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition run_template_nested_kernel_environment {tgc:TemplateGuardChecker} sprop raw :=
 with_declaration_uniformity(nested_kernel_environment sprop template_recursive_guard
   template_nested_positivity_check raw).

Theorem run_template_nested_kernel_environment_uniform_sound {gc:GuardChecker}{tgc:TemplateGuardChecker}
 sprop raw(certificate:direct_kernel_environment_certificate sprop)checked:
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 ∥∑ (cf:checker_flags)Σ,
 @wf (uniform_comparison_positivity_criterion(cumulSpec0 typing)) cf gc Σ *
 (trans_global_env Σ=Some checked)∥.
Proof.
 intro execution. destruct certificate as[cf gcc tgco tgob -> assumptions].
 apply with_declaration_uniformity_observed in execution as[computed validated].
 destruct(nested_kernel_environment_sound template_recursive_guard(template_guard_resources assumptions)
   template_nested_positivity_check template_nested_positivity_sound raw checked computed)
 as[[Σ[[formed translated]retro]]].
 destruct(declaration_uniform_validation assumptions _ _ formed translated retro)as[total sound].
 destruct(sound checked validated)as[_ [uniform]]. apply sq. exists cf,Σ. split;assumption.
Qed.

Theorem run_template_nested_kernel_environment_sound {gc:GuardChecker}{tgc:TemplateGuardChecker}
 sprop raw(certificate:direct_kernel_environment_certificate sprop)checked:
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 ∥∑ (cf:checker_flags)Σ,@wf _ cf gc Σ*(trans_global_env Σ=Some checked)∥.
Proof.
 intro execution. apply with_declaration_uniformity_observed in execution as[computed validated].
 exact(TemplateNestedKernelCore.run_template_nested_kernel_environment_sound sprop raw certificate checked computed).
Qed.

Theorem run_template_nested_kernel_environment_criterion_sound {gc:GuardChecker}{tgc:TemplateGuardChecker}
 {pc:PositivityCriterion}(accepts:forall cf,@accepts_production_positivity cf gc pc)
 sprop raw(certificate:direct_kernel_environment_certificate sprop)checked:
 run_template_nested_kernel_environment sprop raw ↦ Some checked ->
 ∥∑ (cf:checker_flags)Σ,@wf pc cf gc Σ*(trans_global_env Σ=Some checked)∥.
Proof.
 intro execution. destruct(run_template_nested_kernel_environment_sound sprop raw certificate checked execution)
 as[[cf[Σ[formed translated]]]]. apply sq. exists cf,Σ. split;
 [exact(wf_production_transfer(accepts cf)Σ formed)|exact translated].
Qed.

Definition nested_uniform_environment_domain {gc:GuardChecker}{tgc:TemplateGuardChecker} sprop raw
 (certificate:direct_kernel_environment_certificate sprop)
 (terminates:defined(nested_kernel_environment sprop template_recursive_guard template_nested_positivity_check raw)):
 defined(run_template_nested_kernel_environment sprop raw).
Proof.
 destruct certificate as[cf gcc tgco tgob -> assumptions].
 eapply declaration_uniform_wrapper_domain;[exact assumptions| |exact terminates].
 intros checked execution. exact(nested_kernel_environment_sound template_recursive_guard
   (template_guard_resources assumptions)template_nested_positivity_check template_nested_positivity_sound raw checked execution).
Qed.

Definition check_template_nested_kernel_environment {gc:GuardChecker}{tgc:TemplateGuardChecker}
 sprop raw certificate terminates :=
 value(run_template_nested_kernel_environment sprop raw)
   (nested_uniform_environment_domain sprop raw certificate terminates).

Theorem check_template_nested_kernel_environment_sound {gc:GuardChecker}{tgc:TemplateGuardChecker}
 sprop raw certificate terminates checked:
 check_template_nested_kernel_environment sprop raw certificate terminates=Some checked ->
 ∥∑ (cf:checker_flags)Σ,@wf _ cf gc Σ*(trans_global_env Σ=Some checked)∥.
Proof.
 intro accepted. apply(run_template_nested_kernel_environment_sound sprop raw certificate checked).
 exact(proj2(hasdef_equiv _ _ _)accepted).
Qed.

(** Exact acceptance characterization, including the newly required policy. *)
Theorem run_template_nested_kernel_environment_acceptance {tgc:TemplateGuardChecker} sprop raw checked:
 run_template_nested_kernel_environment sprop raw ↦ Some checked <->
 (nested_kernel_environment sprop template_recursive_guard template_nested_positivity_check raw) ↦ Some checked /\
 validate_declaration_uniformity checked ↦ Some checked.
Proof.
 split;[apply with_declaration_uniformity_observed|].
 intros[computed validated]. eapply hasdef_bind;[exact computed|exact validated].
Qed.

(** * TemplateNestedKernelView *)

(** Successful nested checks have the same syntactic view as ordinary checks.
    Only the acceptance predicate for positivity changes. No termination
    hypothesis is needed to invert an accepted partial execution. *)
Import utils.
Import config BasicAst Universes.
Import TemplateKernelView TemplateNestedPositivityLinks TemplateDirectInductiveCheck TemplateDirectEnvCheck TemplateDirectArityCheck TemplateDirectCheck TemplateStagedEnvironment TemplateGuardSpecification TemplateEnvUniverses.
Import Util Partial.
Import ssreflect ssrbool.
Import PCUICToTemplateVariance.
Import TemplateDeclarationUniformity.
Set Default Goal Selector "!".

Lemma nested_kernel_inductive_bodies_inv positivity ds prefix levels constraints valid_sort guard kn signature rawmd i
    bodies raws checked :
  nested_inductive_bodies positivity ds prefix levels constraints valid_sort guard kn signature rawmd i bodies raws ↦ Some checked ->
  checked = kernel_bodies_view ds (direct_instanceb levels constraints) kn
    #|signature.(signature_bodies)| #|signature.(signature_params)|
    (Instance.of_level_instance (abstract_instance signature.(signature_universes))) bodies raws.
Proof.
  induction bodies as [|body bodies ih] in i, raws, checked |- *; destruct raws as [|raw raws];
    cbn [nested_inductive_bodies kernel_bodies_view]; intros h;
    try kernel_none.
  - apply kernel_ret_inv in h. now injection h as <-.
  - apply kernel_direct_bind_inv in h as [one [hone h]].
    apply kernel_direct_bind_inv in h as [rest [hrest h]].
    apply kernel_ret_inv in h. injection h as <-. f_equal; [|exact (ih _ _ _ hrest)].
    unfold nested_inductive_body in hone.
    apply kernel_direct_bind_inv in hone as [datas [hdatas hone]].
    unfold nested_finish_constructor_checks in hone.
    apply kernel_bind_inv in hone as [positive [_ hone]].
    unfold direct_finish_constructor_metadata, direct_prepared_finish_constructor_metadata in hone.
    destruct (_ && _ && _); [|kernel_none].
    apply kernel_ret_inv in hone. injection hone as <-.
    unfold direct_finished_body, kernel_body_view. f_equal.
    exact (kernel_staged_constructors_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdatas).
Qed.

Lemma nested_kernel_inductive_inv sprop guard positivity (env : Ast.Env.global_env_ext) kn raw checked :
  nested_inductive sprop guard positivity env kn raw ↦ Some checked ->
  checked = kernel_inductive_view env.1.(Ast.Env.universes) env.1.(Ast.Env.declarations) kn raw /\
  kernel_decl_ok (Ast.Env.InductiveDecl raw).
Proof.
  unfold nested_inductive. cbv zeta.
  unfold direct_arities_worker, direct_prepared_arities_worker. rw direct_arities_with_prepared_universes. intros h.
  apply kernel_direct_bind_inv in h as [signature [hsignature h]].
  apply kernel_arities_inv in hsignature as [-> hok].
  apply kernel_direct_bind_inv in h as [bodies [hbodies h]].
  rw nested_prepared_inductive_bodies_prepare in hbodies.
  destruct (template_variance_okb _); [|kernel_none].
  apply kernel_ret_inv in h. injection h as <-.
  apply (nested_kernel_inductive_bodies_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _) in hbodies as ->. split; [reflexivity|exact hok].
Qed.

Lemma nested_kernel_global_declaration_inv sprop guard iguard positivity univs retro decls kn raw d :
  direct_global_declaration sprop guard (nested_inductive sprop iguard positivity) univs retro decls kn raw ↦ Some d ->
  d = kernel_decl_view univs retro decls kn raw /\ kernel_decl_ok raw.
Proof.
  unfold direct_global_declaration. try rw direct_declaration_universes_prepare. fold (on_udecl_dec univs). intros h.
  destruct (direct_freshb _ _); [|kernel_none].
  destruct (on_udecl_dec _ _); [|kernel_none].
  destruct raw as [c|m].
  - cbn [kernel_decl_view]. destruct (direct_registered_tags retro kn).
    + apply kernel_direct_bind_inv in h as [? [_ h]].
      apply kernel_ret_inv in h. injection h as <-. split; [reflexivity|exact I].
    + destruct forallb; [|kernel_none].
      apply kernel_ret_inv in h. injection h as <-. split; [reflexivity|exact I].
  - apply kernel_direct_bind_inv in h as [checked [hchecked h]].
    apply kernel_ret_inv in h. injection h as <-.
    apply nested_kernel_inductive_inv in hchecked as [-> hok]. split; [reflexivity|exact hok].
Qed.

Lemma nested_kernel_global_declarations_inv sprop guard iguard positivity univs retro raws ds :
  direct_global_declarations sprop guard (nested_inductive sprop iguard positivity) univs retro raws ↦ Some ds ->
  ds = kernel_decls_view univs retro raws /\ Forall (fun kd => kernel_decl_ok kd.2) raws.
Proof.
  induction raws as [|[kn raw] rest ih] in ds |- *; cbn [direct_global_declarations kernel_decls_view].
  - intros h. apply kernel_ret_inv in h. injection h as <-. split; [reflexivity|constructor].
  - intros h. apply kernel_direct_bind_inv in h as [decls [hdecls h]].
    apply ih in hdecls as [-> hok].
    apply kernel_direct_bind_inv in h as [d [hd h]].
    apply kernel_ret_inv in h. injection h as <-.
    apply nested_kernel_global_declaration_inv in hd as [-> hd]. split; [reflexivity|now constructor].
Qed.

Lemma nested_kernel_environment_inv sprop guard positivity raw Σt :
  nested_kernel_environment sprop guard positivity raw ↦ Some Σt -> Σt = kernel_env_view raw /\ kernel_env_ok raw.
Proof.
  unfold nested_kernel_environment, direct_global_environment. intros h.
  destruct (on_global_univs_dec _); [|kernel_none].
  apply kernel_direct_bind_inv in h as [ds [hds h]].
  apply kernel_ret_inv in h. injection h as <-.
  apply nested_kernel_global_declarations_inv in hds as [-> hok]. split; [reflexivity|exact hok].
Qed.


Theorem run_template_nested_kernel_environment_view {tgc : TemplateGuardChecker}
    sprop raw checked :
  run_template_nested_kernel_environment sprop raw ↦ Some checked ->
  checked = kernel_env_view raw /\ kernel_env_ok raw.
Proof.
 intro computed. apply with_declaration_uniformity_observed in computed as [computed validated].
 exact (nested_kernel_environment_inv _ _ _ _ _ computed).
Qed.

(** * TemplateNestedKernelExecution *)

(** Completed checking of a well-formed nested environment returns its exact
    erasure. The public API also requires successful recorded-prefix validation.
    The core completeness result is retained separately. Definedness is supplied separately; all typing/normalization and guard
    resources are the existing kernel contract. *)
Import PCUICPrimitiveFree.
Import TemplateDirectKernelCompleteness.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping.
Import PCUICToTemplate.
Import TemplateGuardSpecification TemplateDirectKernelCore TemplateDirectInductiveCompleteness TemplateDirectInductiveCorrectness TemplateDirectInductiveCheck TemplateDirectEnvCheck TemplateDirectArityCheck TemplateDirectDeclarationCheck TemplateDirectCheckCompleteness TemplateDirectCheck TemplateDirectCheckAcceptanceHelpers TemplateDirectConversionModel TemplateStagedEnvironment TemplateEnvUniverses TemplateEnvWalk PCUICEqualityDec.
Import Util Partial PFix.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateNestedInductive TemplateNestedPositivityLinks TemplateNestedPositivitySoundness TemplateNestedPositivityChecker.
Import PCUICCumulativitySpec.
Import PCUICPositivityDefault.
Import PCUICWeakeningEnvTyp.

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

Import TemplateDeclarationUniformity.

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

(** * TemplateNestedKernelRefinement *)

(** The nested environment path preserves every successful ordinary execution,
    including its exact checked output. *)
Import PCUICPrimitiveFree.
Import TemplateNestedPositivityLinks.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGuardSpecification.
Import PCUICToTemplate.
Import TemplateNestedInductive TemplateNestedPositivityLinks TemplateDirectInductiveCorrectness TemplateDirectInductiveCheck TemplateDirectKernelCore TemplateDirectEnvCheck TemplateDirectCheck TemplateDirectCheckAcceptanceHelpers TemplateStagedEnvironment TemplateEnvUniverses TemplateEnvWalk TemplateGuardSpecification TemplateDirectKernelCompleteness TemplateDirectInductiveCompleteness.
Import TemplateDirectKernelEnvironment TemplateDeclarationUniformity.
Import Util Partial.
Import ssreflect ssrbool.
Import PCUICPositivityDefault.
Import PCUICWeakeningEnvTyp.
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
