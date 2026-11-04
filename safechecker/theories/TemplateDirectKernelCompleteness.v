(* Distributed under the terms of the MIT license. *)
(** Exact acceptance on the ordinary-positivity fragment supported by the checker. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectKernelCore TemplateDirectInductiveCompleteness
  TemplateDirectInductiveCorrectness TemplateDirectInductiveCheck TemplateDirectEnvCheck
  TemplateDirectArityCheck TemplateDirectDeclarationCheck TemplateDirectCheckCompleteness TemplateConversionFoundations
  TemplateDirectCheck TemplateDirectCheckAcceptanceHelpers TemplateDirectConversionModel
  TemplateStagedEnvironment TemplateEnvUniverses TemplateEnvWalk PCUICEqualityDec.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition direct_declaration_ordinary_positivity univs retro ds kn d : Type :=
  match d with
  | ConstantDecl _ => unit
  | InductiveDecl md => direct_ordinary_positivity
      (mk_global_env univs ds retro, md.(ind_universes)) kn md
  end.

Fixpoint direct_declarations_ordinary_positivity univs retro ds : Type :=
  match ds with
  | [] => unit
  | (kn, d) :: ds =>
      direct_declarations_ordinary_positivity univs retro ds *
      direct_declaration_ordinary_positivity univs retro ds kn d
  end.

Definition direct_environment_ordinary_positivity (Σ : global_env) :=
  direct_declarations_ordinary_positivity Σ.(universes) Σ.(retroknowledge) Σ.(declarations).

Section Complete.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard (resources : direct_inductive_resources guard)
  (complete : direct_inductive_guard_complete guard)
  univs (retro : Retroknowledge.t) (hunivs : on_global_univs univs).

Lemma direct_kernel_declaration_complete ds decls
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls) kn d raw
    (valid : on_global_decls_data (lift_typing typing) univs retro ds kn d)
    (ordinary : direct_declaration_ordinary_positivity univs retro ds kn d)
    (erased : trans_global_decl kn d = Some raw)
    (hinv : forall tag cdecl, direct_primitive_constant retro tag = Some kn -> d = ConstantDecl cdecl ->
      primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None)
    (hprefix : retroknowledge_wellformed_env (mk_global_env univs ds retro)) :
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
  unfold direct_global_declaration. try rw direct_declaration_universes_prepare. fold (on_udecl_dec univs). rw freshb.
  destruct (on_udecl_dec univs (raw_universes_decl raw)) as [udecl|bad].
  2: { exfalso. apply bad. now rw universes. }
  pose (Σ := (mk_global_env univs ds retro, universes_decl_of_decl d) : global_env_ext).
  pose proof (retroI := retroknowledge_wellformed_of_env Σ hprefix).
  assert (wfΣ : wf Σ) by exact (box hunivs, wfds).
  destruct resources as [injectivity normalization comparison guardCorrect].
  destruct (injectivity Σ wfΣ) as [hInj], (normalization Σ wfΣ) as [hNorm], (comparison Σ wfΣ) as [hComparison].
  pose proof (hHeads := comparison_neutral_injectivity hComparison).
  pose proof (prefix := staged_translation_completed _ _ translated).
  destruct (guardCorrect Σ _ wfΣ prefix) as [guarded], (complete Σ _ wfΣ prefix) as [completeGuard].
  pose (settings := TemplateDirectCheckCompleteness.public_direct_settings wfΣ hInj hHeads hNorm hComparison translated
    (direct_sortb use_sprop (global_ext_levels Σ)) (direct_sortb_spec Σ) _ guarded completeGuard).
  destruct d as [cd|md].
  - cbn in erased. injection erased as <-. cbn [raw_universes_decl].
    destruct (direct_registered_tags retro kn) as [|tag tags] eqn:registered.
    2: { assert (shapes : forallb (fun tag => direct_primitive_shape tag (trans_constant_body cd)) (tag :: tags) = true).
         { apply forallb_forall. intros tag' hin. rw -registered in hin.
           apply (proj1 (direct_registered_tags_spec _ _ _)) in hin.
           exact (direct_primitive_shape_complete _ _ kn wfΣ hNorm hInj tag' (hinv tag' cd hin eq_refl) valid). }
         rw shapes. apply hasdef_ret. }
    have forward : direct_forward_translation settings.
    { intros kn' d' look.
      destruct (template_lookup_translated_some ds decls kn' d' translated look) as [rd [erased' found]].
      exists rd. split; [exact erased'|exact found]. }
    destruct (direct_constant_declaration_complete settings forward kn cd valid) as [view [s computed]].
    try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). eapply direct_bind_some; [exact computed|]. rw view. apply hasdef_ret.
  - cbn in erased. destruct (trans_minductive_body kn md) as [rawmd|] eqn:body; [|discriminate].
    injection erased as <-. cbn [raw_universes_decl].
    assert (res : direct_inductive_resources guard) by (constructor; assumption).
    pose proof (checked := TemplateDirectInductiveCompleteness.direct_inductive_complete guard res complete (hretroW := retroknowledge_wellformed_of_env Σ hprefix)
      Σ decls wfΣ translated kn md rawmd eq_refl fresh universesValid valid ordinary body).
    eapply direct_bind_some; [exact checked|apply hasdef_ret].
Qed.

Theorem direct_kernel_declarations_complete ds raws
    (valid : on_global_decls (lift_typing typing) univs retro ds)
    (ordinary : direct_declarations_ordinary_positivity univs retro ds)
    (erased : trans_global_decls ds = Some raws)
    (hretro : forall kn d, In (kn, d) ds -> forall tag cdecl, direct_primitive_constant retro tag = Some kn ->
      d = ConstantDecl cdecl -> primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None)
  :
  direct_global_declarations use_sprop (direct_completed_guard guard) (direct_inductive use_sprop guard)
    univs retro raws ↦ Some raws.
Proof.
  induction valid as [|ds kn d formed ih valid] in raws, ordinary, erased, hretro |- *.
  - cbn in erased. injection erased as <-. apply hasdef_ret.
  - destruct ordinary as [ordinaryTail ordinaryHere].
    change (match option_map (fun d => (kn,d)) (trans_global_decl kn d), trans_global_decls ds with
      Some kd, Some ds => Some (kd :: ds) | _, _ => None end = Some raws) in erased.
    destruct (trans_global_decl kn d) as [raw|] eqn:decl,
      (trans_global_decls ds) as [rest|] eqn:tail; try discriminate.
    injection erased as <-. cbn [direct_global_declarations].
    eapply direct_bind_some; [exact (ih _ ordinaryTail eq_refl (fun kn' d' hin => hretro kn' d' (or_intror hin)))|].
    eapply direct_bind_some; [|apply hasdef_ret].
    eapply direct_kernel_declaration_complete; try eassumption.
    all: first [exact (hretro kn d (or_introl eq_refl))|exact (retroknowledge_wellformed_env_of_decls _ _ _ (fun kn' d' hin => hretro kn' d' (or_intror hin)))].
Qed.
End Complete.

Theorem direct_kernel_environment_complete {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard
    (resources : direct_inductive_resources guard) (complete : direct_inductive_guard_complete guard)
    Σ raw (valid : wf Σ) (ordinary : direct_environment_ordinary_positivity Σ)
    (erased : trans_global_env Σ = Some raw)
    (hretro : retroknowledge_wellformed_env Σ) :
  direct_kernel_environment use_sprop guard raw ↦ Some raw.
Proof.
  pose proof (hdecls := retroknowledge_wellformed_decls Σ hretro). clear hretro.
  destruct Σ as [univs ds retro]. cbn [declarations retroknowledge] in hdecls.
  change (option_map (fun decls => {| Ast.Env.universes := univs; Ast.Env.declarations := decls;
    Ast.Env.retroknowledge := retro |}) (trans_global_decls ds) = Some raw) in erased.
  destruct (trans_global_decls ds) as [decls|] eqn:translated; [|discriminate].
  cbn in erased. injection erased as <-.
  unfold direct_kernel_environment, direct_global_environment. cbn.
  destruct (on_global_univs_dec univs) as [universes|bad]; [|exact (False_rect _ (bad (unbox valid.1)))].
  eapply direct_bind_some.
  - exact (direct_kernel_declarations_complete guard resources complete univs retro (unbox valid.1) ds decls valid.2 ordinary translated hdecls).
  - apply hasdef_ret.
Qed.

Theorem direct_core_check_complete {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {tgc : TemplateGuardChecker} {tgco : TemplateGuardCoincide}
    {tgob : TemplateGuardObligations} (assumptions : direct_kernel_assumptions)
    Σ raw (valid : wf Σ) (ordinary : direct_environment_ordinary_positivity Σ)
    (erased : trans_global_env Σ = Some raw)
    (hretro : retroknowledge_wellformed_env Σ)
    (certificate : direct_kernel_environment_certificate use_sprop) :
  check_template_kernel_environment use_sprop raw certificate = Some raw.
Proof.
  unfold check_template_kernel_environment.
  apply (proj1 (hasdef_equiv _ _ _)).
  exact (direct_kernel_environment_complete template_recursive_guard (template_guard_resources assumptions)
    (fun Σ ds wfΣ translated => sq (template_guard_complete Σ ds translated wfΣ)) Σ raw valid ordinary erased hretro).
Qed.

From MetaRocq.SafeChecker Require Import TemplateDirectKernelEnvironment TemplateDeclarationUniformityEnvironment.
Theorem check_template_kernel_environment_complete {cf:checker_flags}{gc:GuardChecker}
 {pc:PositivityCriterion}{pst:PositivityStable}{gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {tgc:TemplateGuardChecker}{tgco:TemplateGuardCoincide}{tgob:TemplateGuardObligations}
 (assumptions:direct_kernel_assumptions) Σ raw(valid:wf Σ)
 (ordinary:direct_environment_ordinary_positivity Σ)(erased:trans_global_env Σ=Some raw)
 (hretro:retroknowledge_wellformed_env Σ)(certificate:direct_kernel_environment_certificate use_sprop)
 (uniform:validate_declaration_uniformity raw ↦ Some raw):
 check_template_kernel_environment use_sprop raw certificate=Some raw.
Proof.
 pose proof(direct_kernel_environment_complete template_recursive_guard(template_guard_resources assumptions)
  (fun Σ ds wfΣ translated=>sq(template_guard_complete Σ ds translated wfΣ))Σ raw valid ordinary erased hretro)as computed.
 apply(proj1(hasdef_equiv _ _ _)). eapply hasdef_bind;[exact computed|exact uniform].
Qed.
