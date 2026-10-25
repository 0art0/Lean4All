(* Distributed under the terms of the MIT license. *)
(** Exact acceptance of erased well-formed environments. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectKernelEnvironment TemplateDirectInductiveCompleteness
  TemplateDirectInductiveCorrectness TemplateDirectInductiveCheck TemplateDirectEnvCheck
  TemplateDirectArityCheck TemplateDirectDeclarationCheck TemplateDirectCheckCompleteness TemplateConversionFoundations
  TemplateDirectCheck TemplateDirectCheckAcceptanceHelpers TemplateDirectConversionModel
  TemplateStagedEnvironment TemplateEnvUniverses TemplateEnvWalk PCUICEqualityDec.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Complete.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard (resources : direct_inductive_resources guard)
  (complete : direct_inductive_guard_complete guard)
  univs (retro : Retroknowledge.t) (hunivs : on_global_univs univs).

Lemma direct_kernel_declaration_complete ds decls
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls) kn d raw
    (valid : on_global_decls_data (lift_typing typing) univs retro ds kn d)
    (erased : trans_global_decl kn d = Some raw) :
  direct_global_declaration use_sprop (direct_completed_guard guard) (direct_inductive use_sprop guard)
    univs retro decls kn raw ↦ Some raw.
Proof.
  destruct valid as [fresh own universesValid valid].
  assert (freshb : direct_freshb kn decls = true) by (now apply (direct_freshb_spec _ _ _ translated)).
  assert (universes : raw_universes_decl raw = universes_decl_of_decl d).
  { destruct d as [cd|md]; cbn in erased.
    - injection erased as <-. reflexivity.
    - destruct (trans_minductive_body kn md) as [rawmd|] eqn:body; [|discriminate].
      injection erased as <-. exact (f_equal signature_universes (completed_mutual_signature_trans _ _ _ body)). }
  unfold direct_global_declaration. rw freshb.
  destruct (on_udecl_dec univs (raw_universes_decl raw)) as [udecl|bad].
  2: { exfalso. apply bad. now rw universes. }
  pose (Σ := (mk_global_env univs ds retro, universes_decl_of_decl d) : global_env_ext).
  assert (wfΣ : wf Σ) by exact (hunivs, wfds).
  destruct resources as [injectivity normalization comparison guardCorrect].
  destruct (injectivity Σ wfΣ) as [hInj], (normalization Σ wfΣ) as [hNorm], (comparison Σ wfΣ) as [hComparison].
  pose proof (hHeads := comparison_neutral_injectivity hComparison).
  pose proof (prefix := staged_translation_completed _ _ translated).
  destruct (guardCorrect Σ _ wfΣ prefix) as [guarded], (complete Σ _ wfΣ prefix) as [completeGuard].
  pose (settings := TemplateDirectCheckCompleteness.public_direct_settings wfΣ hInj hHeads hNorm hComparison translated
    (direct_sortb use_sprop (global_ext_levels Σ)) (direct_sortb_spec Σ) _ guarded completeGuard).
  destruct d as [cd|md].
  - cbn in erased. injection erased as <-. cbn [raw_universes_decl].
    have forward : direct_forward_translation settings.
    { intros kn' d' look.
      destruct (template_lookup_translated_some ds decls kn' d' translated look) as [rd [erased' found]].
      exists rd. split; [exact erased'|exact found]. }
    destruct (direct_constant_declaration_complete settings forward kn cd valid) as [view [s computed]].
    eapply direct_bind_some; [exact computed|]. rw view. apply hasdef_ret.
  - cbn in erased. destruct (trans_minductive_body kn md) as [rawmd|] eqn:body; [|discriminate].
    injection erased as <-. cbn [raw_universes_decl].
    assert (res : direct_inductive_resources guard) by (constructor; assumption).
    pose proof (checked := TemplateDirectInductiveCompleteness.direct_inductive_complete guard res complete
      Σ decls wfΣ translated kn md rawmd eq_refl fresh universesValid valid body).
    eapply direct_bind_some; [exact checked|apply hasdef_ret].
Qed.

Theorem direct_kernel_declarations_complete ds raws
    (valid : on_global_decls (lift_typing typing) univs retro ds)
    (erased : trans_global_decls ds = Some raws) :
  direct_global_declarations use_sprop (direct_completed_guard guard) (direct_inductive use_sprop guard)
    univs retro raws ↦ Some raws.
Proof.
  induction valid as [|ds kn d formed ih valid] in raws, erased |- *.
  - cbn in erased. injection erased as <-. apply hasdef_ret.
  - change (match option_map (fun d => (kn,d)) (trans_global_decl kn d), trans_global_decls ds with
      Some kd, Some ds => Some (kd :: ds) | _, _ => None end = Some raws) in erased.
    destruct (trans_global_decl kn d) as [raw|] eqn:decl,
      (trans_global_decls ds) as [rest|] eqn:tail; try discriminate.
    injection erased as <-. cbn [direct_global_declarations].
    eapply direct_bind_some; [exact (ih _ eq_refl)|].
    eapply direct_bind_some; [eapply direct_kernel_declaration_complete; eassumption|apply hasdef_ret].
Qed.
End Complete.

Theorem direct_kernel_environment_complete {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard
    (resources : direct_inductive_resources guard) (complete : direct_inductive_guard_complete guard)
    Σ raw (valid : wf Σ) (erased : trans_global_env Σ = Some raw) :
  direct_kernel_environment use_sprop guard raw ↦ Some raw.
Proof.
  destruct Σ as [univs ds retro].
  change (option_map (fun decls => {| Ast.Env.universes := univs; Ast.Env.declarations := decls;
    Ast.Env.retroknowledge := retro |}) (trans_global_decls ds) = Some raw) in erased.
  destruct (trans_global_decls ds) as [decls|] eqn:translated; [|discriminate].
  cbn in erased. injection erased as <-.
  unfold direct_kernel_environment, direct_global_environment. cbn.
  destruct (on_global_univs_dec univs) as [universes|bad]; [|exact (False_rect _ (bad valid.1))].
  eapply direct_bind_some.
  - exact (direct_kernel_declarations_complete guard resources complete univs retro valid.1 ds decls valid.2 translated).
  - apply hasdef_ret.
Qed.

Theorem check_template_kernel_environment_complete {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {tgc : TemplateGuardChecker} {tgco : TemplateGuardCoincide}
    {tgob : TemplateGuardObligations} (assumptions : direct_kernel_assumptions)
    Σ raw (valid : wf Σ) (erased : trans_global_env Σ = Some raw)
    (certificate : direct_kernel_environment_certificate use_sprop) :
  check_template_kernel_environment use_sprop raw certificate = Some raw.
Proof.
  unfold check_template_kernel_environment.
  apply (proj1 (hasdef_equiv _ _ _)).
  exact (direct_kernel_environment_complete template_recursive_guard (template_guard_resources assumptions)
    (fun Σ ds wfΣ translated => sq (template_guard_complete Σ ds translated wfΣ)) Σ raw valid erased).
Qed.
