(* Distributed under the terms of the MIT license. *)
(** Total execution and kernel soundness of direct mutual-inductive checking. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateVariance.
From MetaRocq.SafeChecker Require Import TemplateDirectInductiveAssembly TemplateDirectInductiveCheck
  TemplateDirectInductiveTyping TemplateStagedEnvironment TemplateDirectArityCheck
  TemplateDirectEnvCheck TemplateDirectCheck TemplateDirectCheckRecursive TemplateDirectCheckAcceptanceHelpers
  TemplateGuardSpecification TemplateDirectDeclarationCheck TemplateDirectConversionModel
  TemplateEnvUniverses TemplateEnvWalk PCUICEqualityDec.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Record direct_inductive_resources {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (guard : direct_staged_guard) : Prop := {
  direct_inductive_injectivity : forall Σ : global_env_ext, wf Σ -> ∥ Property1 Σ ∥;
  direct_inductive_normalization : forall Σ : global_env_ext, wf Σ -> ∥ TypingCertificates.DeepNormalizationIn Σ ∥;
  direct_inductive_comparison : forall Σ : global_env_ext, wf Σ -> ∥ DeclarativeComparisonInjectivity Σ ∥;
  direct_inductive_guard : forall (Σ : global_env_ext) ds, wf Σ ->
    staged_declarations_translation Σ.1.(declarations) ds ->
    ∥ direct_recursive_guard_spec (Σ := Σ)
        (guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds) ∥
}.

Theorem direct_inductive_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard
    (resources : direct_inductive_resources guard) (Σ : global_env_ext) decls
    (wfΣ : wf Σ) (translated : trans_global_decls Σ.1.(declarations) = Some decls)
    kn raw (own : raw.(Ast.Env.ind_universes) = Σ.2) {hretroW : RetroknowledgeWellformed Σ} :
  exists result, direct_inductive use_sprop guard (direct_raw_ext Σ decls) kn raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ completed,
        on_inductive (lift_typing typing) Σ kn completed *
        (trans_minductive_body kn completed = Some checked) * (completed.(ind_universes) = Σ.2) ∥
    end.
Proof.
  destruct resources as [injectivity normalization comparison guarded].
  destruct (injectivity Σ wfΣ) as [hInj], (normalization Σ wfΣ) as [hNorm],
    (comparison Σ wfΣ) as [hComparison].
  pose proof (hHeads := comparison_neutral_injectivity hComparison).
  pose proof (prefix := staged_translation_completed _ _ translated).
  destruct (guarded Σ _ wfΣ prefix) as [guardPrefix].
  unfold direct_inductive, direct_raw_ext, direct_prefix. cbn.
  unfold direct_arities_worker, direct_prepared_arities_worker. rw direct_arities_with_prepared_universes. rw own.
  destruct (direct_arities_correct wfΣ hInj hHeads hNorm hComparison translated
    (direct_sortb use_sprop (global_ext_levels Σ)) (direct_instanceb (global_ext_levels Σ) Σ)
    (direct_sortb_spec Σ) (direct_instanceb_spec _ _)
    (guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) (stage_completed decls)) guardPrefix kn raw own)
    as [[signature|] [computed accepted]].
  all: try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated).
  2: { exists None. split; [now apply direct_bind_none|exact I]. }
  destruct accepted as [[md [[wfAr erased] sameUniverses]]]. subst signature.
  pose proof (pending := stage_arities_translation Σ decls kn md translated).
  destruct (injectivity _ wfAr) as [hInjAr], (normalization _ wfAr) as [hNormAr],
    (comparison _ wfAr) as [hComparisonAr], (guarded _ _ wfAr pending) as [guardPending].
  pose proof (hQuotAr := comparison_neutral_injectivity hComparisonAr).
  destruct (direct_inductive_bodies_correct Σ kn md wfΣ wfAr sameUniverses
    hInjAr hQuotAr hNormAr hComparisonAr _ pending
    (direct_sortb use_sprop (global_ext_levels (arities_env Σ kn md)))
    (direct_sortb_spec (arities_env Σ kn md)) _ guardPending 0 md.(ind_bodies)
    raw.(Ast.Env.ind_bodies) (direct_all_bodies_selected md.(ind_bodies)))
    as [[bodies|] [checked valid]].
  2: { exists None. split; [eapply direct_bind_some; [exact computed|now apply direct_bind_none]|exact I]. }
  destruct (template_variance_okb (direct_finished_block (trans_mutual_signature md) bodies)) eqn:variance.
  2: { exists None. split; [|exact I].
       eapply direct_bind_some; [exact computed|]. eapply direct_bind_some; [exact checked|].
       cbv beta. rw variance. apply hasdef_ret. }
  eexists. split.
  - eapply direct_bind_some; [exact computed|]. eapply direct_bind_some; [exact checked|].
    cbv beta. rw variance. apply hasdef_ret.
  - destruct valid as [[completed [[[same formed] erased] readback]]].
    pose proof (finished := direct_finished_block_erasure kn md completed bodies same erased).
    apply sq. exists (direct_source_finished_block md completed). split; [split|].
    + refine (direct_finished_block_correct Σ kn md completed same
        (direct_arities_formation Σ kn md sameUniverses wfAr) formed _).
      now rw -(template_variance_okb_trans _ _ _ finished).
    + exact finished.
    + exact sameUniverses.
Qed.

Inductive direct_inductive_certificate {gc : GuardChecker} sprop guard env raw : Prop :=
| certify_direct_inductive {cf : checker_flags} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (Σ : global_env_ext) decls :
    sprop = use_sprop -> direct_inductive_resources guard -> ∥ wf Σ ∥ -> ∥ RetroknowledgeWellformed Σ ∥ ->
    trans_global_decls Σ.1.(declarations) = Some decls ->
    env = direct_raw_ext Σ decls -> raw.(Ast.Env.ind_universes) = Σ.2 ->
    direct_inductive_certificate sprop guard env raw.

Definition direct_inductive_domain {gc : GuardChecker} sprop guard env kn raw
    (certificate : direct_inductive_certificate sprop guard env raw) :
  defined (direct_inductive sprop guard env kn raw).
Proof.
  destruct certificate as [cf gcc Σ decls -> resources [wfΣ] [hretroW] translated -> own].
  destruct (direct_inductive_sound guard resources Σ decls wfΣ translated kn raw own (hretroW := hretroW))
    as [result [[domain computed] sound]]. exact domain.
Qed.

Definition check_template_direct_inductive {gc : GuardChecker} sprop guard env kn raw certificate :=
  value (direct_inductive sprop guard env kn raw)
    (direct_inductive_domain sprop guard env kn raw certificate).

Theorem check_template_direct_inductive_sound {gc : GuardChecker} sprop guard env kn raw certificate checked :
  check_template_direct_inductive sprop guard env kn raw certificate = Some checked ->
  ∥ ∑ (cf : checker_flags) (Σ : global_env_ext) decls completed,
      (env = direct_raw_ext Σ decls) * (trans_global_decls Σ.1.(declarations) = Some decls) *
      on_inductive (lift_typing (@typing cf gc)) Σ kn completed *
      (trans_minductive_body kn completed = Some checked) * (completed.(ind_universes) = Σ.2) ∥.
Proof.
  intro accepted. pose proof (computed := proj2 (hasdef_equiv _ _ _) accepted).
  destruct certificate as [cf gcc Σ decls -> resources [wfΣ] [hretroW] translated -> own].
  destruct (direct_inductive_sound guard resources Σ decls wfΣ translated kn raw own (hretroW := hretroW))
    as [result [actual sound]].
  pose proof (same := direct_hasdef_unique _ _ _ actual computed). subst result.
  destruct sound as [[completed [[typed erased] univs]]].
  apply sq. exists cf, Σ, decls, completed. repeat first [assumption | reflexivity | split].
Qed.

(** The constant case of declaration checking never runs the inductive
    worker, so it is sound for any positivity criterion and any worker. *)
Section ConstantCorrectness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard (resources : direct_inductive_resources guard) (check_ind : direct_inductive_worker)
  (univs : ContextSet.t) (retro : Retroknowledge.t) (hunivs : on_global_univs univs).

Lemma direct_kernel_constant_correct_with ds decls
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls)
    (hretro : retroknowledge_wellformed_env (mk_global_env univs ds retro)) kn rawc :
  exists result,
    direct_global_declaration use_sprop (direct_completed_guard guard) check_ind
      univs retro decls kn (Ast.Env.ConstantDecl rawc) ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ d,
        on_global_decls_data (lift_typing typing) univs retro ds kn d *
        (trans_global_decl kn d = Some checked) *
        retroknowledge_wellformed_env (mk_global_env univs ((kn, d) :: ds) retro) ∥
    end.
Proof.
  unfold direct_global_declaration. try rw direct_declaration_universes_prepare. fold (on_udecl_dec univs).
  destruct (direct_freshb kn decls) eqn:fresh.
  2: { exists None. split; [apply hasdef_ret|exact I]. }
  apply (direct_freshb_spec _ _ _ translated) in fresh.
  destruct (on_udecl_dec univs (raw_universes_decl (Ast.Env.ConstantDecl rawc))) as [udecl|bad].
  2: { exists None. split; [apply hasdef_ret|exact I]. }
  pose (Σ := (mk_global_env univs ds retro, raw_universes_decl (Ast.Env.ConstantDecl rawc)) : global_env_ext).
  assert (wfΣ : wf Σ) by exact (box hunivs, wfds).
  destruct resources as [injectivity normalization comparison guardCorrect].
  destruct (injectivity Σ wfΣ) as [hInj], (normalization Σ wfΣ) as [hNorm],
    (comparison Σ wfΣ) as [hComparison].
  pose proof (hHeads := comparison_neutral_injectivity hComparison).
  destruct (guardCorrect Σ _ wfΣ (staged_translation_completed _ _ translated)) as [guarded].
  - destruct (direct_registered_tags retro kn) as [|tag tags] eqn:registered.
    2: { destruct (forallb (fun tag => direct_primitive_shape tag rawc) (tag :: tags)) eqn:shapes.
         2: { exists None. split; [apply hasdef_ret|exact I]. }
         exists (Some (Ast.Env.ConstantDecl rawc)). split; [apply hasdef_ret|].
         assert (shape : forall tag', In tag' (tag :: tags) -> direct_primitive_shape tag' rawc = true).
         { intros tag' hin. exact (proj1 (forallb_forall _ _) shapes tag' hin). }
         destruct (direct_primitive_shape_sound (mk_global_env univs ds retro) kn tag rawc (shape tag (or_introl eq_refl)))
           as [d [typed [erased invs]]].
         apply sq. exists (ConstantDecl d).
         assert (equal : d.(cst_universes) = rawc.(Ast.Env.cst_universes)).
         { exact (f_equal Ast.Env.cst_universes erased). }
         split; [split|].
         - refine {| kn_fresh := fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
           + cbn. now rw equal.
           + cbn. rw equal. exact typed.
         - cbn. now rw erased.
         - apply (retroknowledge_wellformed_cons _ _ _ _ _ hretro). intros tag' cdecl hc e. injection e as <-.
           rw direct_primitive_constant_env in hc.
           apply (proj2 (direct_registered_tags_spec _ _ _)) in hc. rw registered in hc.
           exact (invs _ (shape _ hc)). }
    pose proof (retroI := retroknowledge_wellformed_of_env Σ hretro).
    destruct (direct_constant_declaration_correct wfΣ hInj hNorm hComparison
      (completed_direct_environment_contract wfΣ decls translated)
      (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison decls translated)
      (direct_sortb use_sprop (global_ext_levels Σ)) (direct_instanceb (global_ext_levels Σ) Σ)
      (direct_sortb_spec Σ) (direct_instanceb_spec _ _) _ guarded kn rawc)
      as [[s|] [computed sound]].
    + eexists. split.
      * try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). eapply direct_bind_some; [exact computed|apply hasdef_ret].
      * destruct sound as [[d [typed erased]]]. apply sq. exists (ConstantDecl d).
        assert (equal : d.(cst_universes) = rawc.(Ast.Env.cst_universes)).
        { exact (f_equal Ast.Env.cst_universes erased). }
        split; [split|].
        -- refine {| kn_fresh := fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
           ++ cbn. now rw equal.
           ++ cbn. rw equal. exact typed.
        -- cbn. now rw erased.
        -- apply (retroknowledge_wellformed_cons _ _ _ _ _ hretro). intros tag' cdecl hc _. exfalso.
           rw direct_primitive_constant_env in hc.
           apply (proj2 (direct_registered_tags_spec _ _ _)) in hc. rw registered in hc. exact hc.
    + try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). exists None. split; [now apply direct_bind_none|exact I].
Qed.
End ConstantCorrectness.

(** What the checker assumes besides the guard, whose coincidence with the
    PCUIC guard [TemplateGuardSpecification] states as a class hypothesis. *)
Record direct_kernel_assumptions {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} : Prop := {
  kernel_injectivity : forall Σ : global_env_ext, wf Σ -> ∥ Property1 Σ ∥;
  kernel_normalization : forall Σ : global_env_ext, wf Σ -> ∥ TypingCertificates.DeepNormalizationIn Σ ∥;
  kernel_comparison : forall Σ : global_env_ext, wf Σ -> ∥ DeclarativeComparisonInjectivity Σ ∥
}.

Lemma template_guard_resources {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {tgc : TemplateGuardChecker} {tgco : TemplateGuardCoincide} {tgob : TemplateGuardObligations}
    (assumptions : direct_kernel_assumptions) :
  direct_inductive_resources template_recursive_guard.
Proof.
  destruct assumptions as [injectivity normalization comparison].
  constructor; [exact injectivity|exact normalization|exact comparison|].
  intros Σ ds wfΣ translated. destruct (injectivity Σ wfΣ) as [hInj].
  exact (sq (template_guard_sound Σ ds translated wfΣ hInj)).
Qed.

(** The guard checkers are parameters, as everywhere; the flags, the
    correctness of the PCUIC guard and the coincidence of the Template guard
    with it are part of the certificate, since they depend on the flags. *)
Inductive direct_kernel_environment_certificate {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop : Prop :=
| certify_direct_kernel_environment {cf : checker_flags} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {tgco : TemplateGuardCoincide} {tgob : TemplateGuardObligations} :
    sprop = use_sprop -> direct_kernel_assumptions -> direct_kernel_environment_certificate sprop.
