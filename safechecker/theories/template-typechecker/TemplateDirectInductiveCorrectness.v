From MetaRocq.SafeChecker Require Import TemplateNatStagedContext.
(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC Require PCUICPrimitiveFree PCUICAst PCUICTyping PCUICCumulativitySpec PCUICPositivityDefault PCUICWeakeningEnvTyp PCUICCtxInst.
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC.Conversion Require PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate PCUICToTemplateVariance.
From MetaRocq.SafeChecker Require TemplateDirectInductive TemplateStaged TemplateDirectArityCheck TemplateDirectEnvCheck TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectCheckCompleteness TemplateGuardSpecification TemplateDirectDeclarationCheck TemplateDirectConversionModel.
From MetaRocq.PCUIC Require PCUICEnvUniverses.
From MetaRocq.TemplatePCUIC Require TemplateEnvWalk.
From MetaRocq.PCUIC Require PCUICIndProjCheck.
From MetaRocq.SafeChecker Require TemplateDirectConstructorCheck TemplateConversionEnvironmentModel TemplateConstructorCompleteness TemplateCheckCompleteness TemplateIndCheck.
From MetaRocq.PCUIC Require PCUICTelescopeType PCUICConstructorType PCUICNestedPositivity.
From Partial Require Util Partial PFix.
From Stdlib Require ssreflect ssrbool.
From MetaRocq.PCUIC.Typing Require PCUICWeakeningEnvTyp.

(** * TemplateDirectInductiveCorrectness *)
(** Total execution and kernel soundness of direct mutual-inductive checking. *)
Import PCUICPrimitiveFree.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec.
Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
Import PCUICToTemplate PCUICToTemplateVariance.
Import TemplateDirectInductive TemplateStaged TemplateDirectArityCheck TemplateDirectEnvCheck TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectCheckCompleteness TemplateGuardSpecification TemplateDirectDeclarationCheck TemplateDirectConversionModel PCUICEnvUniverses TemplateEnvWalk PCUICIndProjCheck.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import PCUICPositivityDefault.
Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICErasureNormalDeterminism.
From MetaRocq.SafeChecker Require Import TemplateDirectCheckCompleteness.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Record direct_inductive_resources {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (guard : direct_staged_guard) : Prop := {
  direct_inductive_injectivity : forall Σ : global_env_ext, wf Σ -> ∥ DeepTypeCtorInjStatement Σ ∥;
  direct_inductive_normalization : forall Σ : global_env_ext, wf Σ -> ∥ TypingCertificates.DeepNormalizationIn Σ ∥;
  direct_inductive_comparison : forall Σ : global_env_ext, wf Σ -> ∥ DeclarativeComparisonInjectivity Σ ∥;
  direct_inductive_guard : forall (Σ : global_env_ext) ds, wf Σ ->
    staged_declarations_translation Σ.1.(declarations) ds ->
    direct_recursive_guard_spec (Σ := Σ)
      (guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds)
}.

Lemma direct_finished_block_positivity {cf : checker_flags} {gc : GuardChecker}
    (Σ : global_env_ext) kn md completed
    (same : All2 direct_same_signature md.(ind_bodies) completed)
    (positive : Alli (fun i body => All (fun cd =>
      positive_cstr Σ kn md i [] cd.(cstr_type)) body.(ind_ctors)) 0 completed) :
  positive_inductive (PositivityCriterion := pcuic_positivity_criterion)
    Σ kn (direct_source_finished_block md completed).
Proof.
  change (Alli (fun i body => All (fun cd =>
    comparison_positive_constructor (convSpec0 typing) Σ kn
      (direct_source_finished_block md completed) i [] cd.(cstr_type)) body.(ind_ctors))
    0 completed).
  assert (same_arities : All2 (fun body body' => Box (ind_realargs body = ind_realargs body'))
    md.(ind_bodies) completed).
  { eapply All2_impl; [exact same|]. intros body body' equal.
    apply box. now apply direct_same_signature_realargs. }
  eapply Alli_impl; [exact positive|]. intros i body typed.
  eapply All_impl; [exact typed|]. intros cd constructor_positive.
  eapply (PCUICNestedPositivity.comparison_positive_constructor_block_transport
    (convSpec0 typing) Σ kn md (direct_source_finished_block md completed)).
  - reflexivity.
  - exact same_arities.
  - exact (positive_constructor_is_comparison_nested (convSpec0 typing) _ _ _ _ _ _
      constructor_positive).
Qed.

(** The finished block keeps the signature's telescopes, which carry no root
    lift, and its typed constructors give the index clause (TO_REVIEW.md, 54). *)
Lemma direct_finished_block_surface {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    (Σ : global_env_ext) kn md completed (wfAr : wf (arities_env Σ kn md))
    (hNorm : TypingCertificates.DeepNormalizationIn (arities_env Σ kn md)) (hInj : DeepTypeCtorInjStatement (arities_env Σ kn md))
    (surfaceMd : forall b, In b md.(ind_bodies) ->
      Forall (fun d => not_up d.(decl_type)) (md.(ind_params) ,,, b.(ind_indices)))
    (same : All2 direct_same_signature md.(ind_bodies) completed)
    (formed : Alli (on_ind_body (lift_typing typing) Σ kn md) 0 completed) :
  inductive_surface (direct_source_finished_block md completed).
Proof.
  intros b hin. cbn in hin |- *. split.
  - clear formed. induction same as [|b0 b' sig rest same tl ih]; [destruct hin|].
    destruct hin as [<-|hin]; [|apply ih; [intros b1 h1; apply surfaceMd; now right|exact hin]].
    have e : b0.(ind_indices) = b'.(ind_indices) by exact (f_equal ind_indices same).
    rw -e. apply surfaceMd. now left.
  - clear same. set (k0 := 0) in formed. clearbody k0.
    induction formed as [k|k b' rest ob formed ih]; [destruct hin|].
    destruct hin as [<-|hin]; [|exact (ih hin)].
    exact (on_ind_body_constructor_surface Σ kn md wfAr hNorm hInj k b' ob).
Qed.

Theorem direct_inductive_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard
    (resources : direct_inductive_resources guard) (Σ : global_env_ext) decls
    (wfΣ : wf Σ) (translated : trans_global_decls Σ.1.(declarations) = Some decls)
    kn raw (own : raw.(Ast.Env.ind_universes) = Σ.2) {hretroW : RetroknowledgeWellformed Σ} :
  exists result, direct_inductive use_sprop guard (direct_raw_ext Σ decls) kn raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ completed,
        on_inductive (lift_typing typing) Σ kn completed *
        (trans_minductive_body kn completed = Some checked) * (completed.(ind_universes) = Σ.2) *
        inductive_surface completed ∥
    end.
Proof.
  destruct resources as [injectivity normalization comparison guarded].
  destruct (injectivity Σ wfΣ) as [hInj], (normalization Σ wfΣ) as [hNorm],
    (comparison Σ wfΣ) as [hComparison].
  pose proof (hHeads := comparison_neutral_injectivity hComparison).
  pose proof (prefix := staged_translation_completed _ _ translated).
  pose proof (guarded Σ _ wfΣ prefix) as guardPrefix.
  unfold direct_inductive, direct_raw_ext, direct_prefix. cbn.
  unfold direct_arities_worker, direct_prepared_arities_worker. rw direct_arities_with_prepared_universes. rw own.
  destruct (direct_arities_correct wfΣ hInj hHeads hNorm hComparison translated
    (direct_sortb use_sprop (global_ext_levels Σ)) (direct_instanceb (global_ext_levels Σ) Σ)
    (direct_sortb_spec Σ) (direct_instanceb_spec _ _)
    (guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) (stage_completed decls)) guardPrefix kn raw own)
    as [[signature|] [computed accepted]].
  all: try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated).
  2: { exists None. split; [now apply direct_bind_none|exact I]. }
  destruct accepted as [[md [[[wfAr erased] sameUniverses] surfaceMd]]]. subst signature.
  pose proof (pending := stage_arities_translation Σ decls kn md translated).
  destruct (injectivity _ wfAr) as [hInjAr], (normalization _ wfAr) as [hNormAr],
    (comparison _ wfAr) as [hComparisonAr].
  pose proof (guarded _ _ wfAr pending) as guardPending.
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
  - destruct valid as [[completed [[[[same formed] erased] readback] positive]]].
    pose proof (finished := direct_finished_block_erasure kn md completed bodies same erased).
    apply sq. exists (direct_source_finished_block md completed). split; [split; [split|]|].
    + refine (direct_finished_block_correct Σ kn md completed same
        (direct_arities_formation Σ kn md sameUniverses wfAr) formed _
        (direct_finished_block_positivity Σ kn md completed same positive)).
      now rw -(template_variance_okb_trans _ _ _ finished).
    + exact finished.
    + exact sameUniverses.
    + exact (direct_finished_block_surface Σ kn md completed wfAr hNormAr hInjAr surfaceMd same formed).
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
  destruct sound as [[completed [[[typed erased] univs] _]]].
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
    (hretro : retroknowledge_wellformed_env (mk_global_env univs ds retro))
    (surface : surface_inductives (mk_global_env univs ds retro)) kn rawc :
  exists result,
    direct_global_declaration use_sprop (direct_completed_guard guard) check_ind
      univs retro decls kn (Ast.Env.ConstantDecl rawc) ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ d,
        on_global_decls_data (lift_typing typing) univs retro ds kn d *
        (trans_global_decl kn d = Some checked) *
        retroknowledge_wellformed_env (mk_global_env univs ((kn, d) :: ds) retro) *
        surface_inductives (mk_global_env univs ((kn, d) :: ds) retro) ∥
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
  pose proof (guardCorrect Σ _ wfΣ (staged_translation_completed _ _ translated)) as guarded.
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
         split; [split; [split|]|]; cycle 3.
         { apply surface_inductives_cons; [exact surface|discriminate]. }
         - refine {| kn_fresh := fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
           + cbn. now rw equal.
           + cbn. rw equal. exact typed.
         - cbn. now rw erased.
         - apply (retroknowledge_wellformed_cons _ _ _ _ _ hretro). intros tag' cdecl hc e. injection e as <-.
           rw direct_primitive_constant_env in hc.
           apply (proj2 (direct_registered_tags_spec _ _ _)) in hc. rw registered in hc.
           exact (invs _ (shape _ hc)). }
    pose proof (retroI := retroknowledge_wellformed_of_env Σ hretro).
    destruct (direct_arithmetic_constant_check_correct wfΣ hInj hHeads hNorm hComparison
      decls translated
      (direct_sortb use_sprop (global_ext_levels Σ)) (direct_instanceb (global_ext_levels Σ) Σ)
      (direct_sortb_spec Σ) (direct_instanceb_spec _ _) _ guarded
      (surface_inductives_quot_eq _ (Retroknowledge.retro_eq retro) surface) kn rawc)
      as [[s|] [computed sound]].
    + eexists. split.
      * try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated). eapply direct_bind_some; [exact computed|apply hasdef_ret].
      * destruct sound as [sound ->]. destruct sound as [[d [typed erased]]]. apply sq. exists (ConstantDecl d).
        assert (equal : d.(cst_universes) = rawc.(Ast.Env.cst_universes)).
        { exact (f_equal Ast.Env.cst_universes erased). }
        split; [split; [split|]|]; cycle 3.
        { apply surface_inductives_cons; [exact surface|discriminate]. }
        -- refine {| kn_fresh := fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
           ++ cbn. now rw equal.
           ++ cbn. rw equal. exact typed.
        -- cbn. rw direct_constant_view_shared_eq. now rw erased.
        -- apply (retroknowledge_wellformed_cons _ _ _ _ _ hretro). intros tag' cdecl hc _. exfalso.
           rw direct_primitive_constant_env in hc.
           apply (proj2 (direct_registered_tags_spec _ _ _)) in hc. rw registered in hc. exact hc.
    + try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated). exists None. split; [now apply direct_bind_none|exact I].
Qed.
End ConstantCorrectness.

(** What the checker assumes besides the guard, whose coincidence with the
    PCUIC guard [TemplateGuardSpecification] states as a class hypothesis. *)
Record direct_kernel_assumptions {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} : Prop := {
  kernel_injectivity : forall Σ : global_env_ext, wf Σ -> ∥ DeepTypeCtorInjStatement Σ ∥;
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
  destruct (normalization Σ wfΣ) as [hNorm].
  exact (template_guard_sound Σ ds translated wfΣ hInj hNorm).
Qed.

(** The guard checkers are parameters, as everywhere; the flags, the
    correctness of the PCUIC guard and the coincidence of the Template guard
    with it are part of the certificate, since they depend on the flags. *)
Inductive direct_kernel_environment_certificate {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop : Prop :=
| certify_direct_kernel_environment {cf : checker_flags} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {tgco : TemplateGuardCoincide} {tgob : TemplateGuardObligations} :
    sprop = use_sprop -> direct_kernel_assumptions -> direct_kernel_environment_certificate sprop.

(** * TemplateDirectInductiveCompleteness *)
Set Default Goal Selector "1".
(** Completed declarations in the ordinary-positivity fragment are accepted
    without recovering annotations. *)
Import PCUICPrimitiveFree.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICCtxInst.
Import PCUICWeakeningEnvTyp.
Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
Import PCUICToTemplate PCUICToTemplateVariance.
Import TemplateDirectArityCheck TemplateDirectEnvCheck PCUICEnvUniverses TemplateStaged TemplateDirectInductive TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectCheckCompleteness TemplateDirectConstructorCheck TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateConstructorCompleteness TemplateCheckCompleteness TemplateIndCheck PCUICTelescopeType PCUICConstructorType.
Import Util Partial PFix.
Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICConstructorType.
From MetaRocq.SafeChecker Require Import TemplateDirectEnvCheckCompleteness.
From MetaRocq.SafeChecker Require TemplateStagedDirectCheckCompleteness.
From MetaRocq.SafeChecker Require Import TemplateDirectArityCheckCompleteness.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** The executable positivity checker still implements ordinary positivity.
    Its completeness statement therefore names that supported fragment; typing
    itself also admits nested containers. *)
Definition direct_ordinary_positivity (Σ : global_env_ext) kn md :=
  Alli (fun i body => All (fun cd => positive_cstr Σ kn md i [] cd.(cstr_type))
    body.(ind_ctors)) 0 md.(ind_bodies).

Section Bodies.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (Σ : global_env_ext) kn md
  (wfΣ : wf Σ) {hretroW : RetroknowledgeWellformed Σ} (wfAr : wf (arities_env Σ kn md))
  (own : md.(ind_universes) = Σ.2)
  (hInj : DeepTypeCtorInjStatement (arities_env Σ kn md)) (hHeads : DeclarativeNeutralInjectivity (arities_env Σ kn md))
  (hNorm : TypingCertificates.DeepNormalizationIn (arities_env Σ kn md))
  (hComparison : DeclarativeComparisonInjectivity (arities_env Σ kn md))
  ds (translated : staged_declarations_translation (arities_env Σ kn md).1.(declarations) ds).
Local Definition view := @direct_environment_view _ _ _ _ (staged_direct_environment_contract wfAr ds translated).

Lemma direct_finish_constructor_metadata_complete i body raw datas
    (valid : on_ind_body (lift_typing typing) Σ kn md i body)
    (erased : trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) body = Some raw)
    (same : Forall2 (fun cd data => trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)|
        (abstract_ind_instance md) cd = data.(direct_constructor_checked) /\
      Forall2 (direct_sort_below (arities_env Σ kn md)) (map decl_sort cd.(cstr_args)) data.(direct_constructor_sorts)) body.(ind_ctors) datas) :
  direct_finish_constructor_metadata Σ kn (trans_mutual_signature md) i
    (trans_inductive_signature body) raw datas true ↦ Some raw.
Proof.
  assert (sorts : direct_block_sorts kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md)
      Σ body.(ind_kelim) datas md.(ind_finite) body.(ind_sort) = true).
  { eapply direct_block_sorts_complete_below; [exact same|].
    rw (source_constructor_sorts _ _ _ _ _ _ _ _ (onConstructors valid)). exact (ind_sorts valid). }
  assert (names : map (fun data => direct_name_constructor kn #|md.(ind_bodies)| #|md.(ind_params)|
      (abstract_ind_instance md) data.(direct_constructor_checked)) datas = map direct_named_constructor_erasure body.(ind_ctors)).
  { clear -same. induction same as [|cd data cds datas [encoded _] same ih]; cbn; [reflexivity|].
    now rw -encoded direct_name_constructor_trans ih. }
  assert (projections : direct_block_projections kn #|md.(ind_bodies)| i (abstract_ind_instance md) md.(ind_npars)
    (trans_local md.(ind_params)) (trans_local body.(ind_indices)) body.(ind_kelim) md.(ind_finite) datas
    (map trans_projection_body body.(ind_projs)) = true).
  { unfold direct_block_projections. rw trans_local_length names.
    exact (direct_projections_complete md body kn i body.(ind_indices) (onProjections valid)). }
  assert (fields : map direct_constructor_checked datas =
    map (trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md)) body.(ind_ctors)).
  { clear -same. induction same as [|cd data cds datas [encoded _] same ih]; cbn; [reflexivity|]. now rw -encoded ih. }
  unfold trans_one_ind_body in erased. destruct body.(ind_kelim) as [kelim|] eqn:elimination; [|discriminate].
  cbn in erased. injection erased as <-.
  unfold direct_finish_constructor_metadata, direct_prepared_finish_constructor_metadata.
  cbv beta iota zeta delta [TemplateDirectInductive.ninds TemplateDirectInductive.params TemplateDirectInductive.u
    TemplateDirectInductive.arities trans_mutual_signature trans_inductive_signature signature_bodies signature_params signature_universes
    signature_finite signature_npars signature_sort signature_indices].
  rw ?length_map ?trans_local_length.
  fold (abstract_ind_instance md).
  rw ?elimination in sorts, projections. cbn. unfold direct_block_sorts in sorts. rw sorts projections.
  unfold direct_finished_body, trans_inductive_signature. cbn. rw fields. apply hasdef_ret.
Qed.

Lemma direct_staged_projection_metadata_complete i body raw datas
    (valid : on_ind_body (lift_typing typing) Σ kn md i body)
    (erased : trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) body = Some raw)
    (same : Forall2 (fun cd data => trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)|
        (abstract_ind_instance md) cd = data.(direct_constructor_checked) /\
      Forall2 (direct_sort_below (arities_env Σ kn md)) (map decl_sort cd.(cstr_args)) data.(direct_constructor_sorts)) body.(ind_ctors) datas) :
  forall ds' vi, direct_staged_projection_metadata ds' vi kn (trans_mutual_signature md) i
    (trans_inductive_signature body) raw datas = raw.
Proof.
  intros ds' vi.
  assert (names : map (fun data => direct_name_constructor kn #|md.(ind_bodies)| #|md.(ind_params)|
      (abstract_ind_instance md) data.(direct_constructor_checked)) datas = map direct_named_constructor_erasure body.(ind_ctors)).
  { clear -same. induction same as [|cd data cds datas [encoded _] same ih]; cbn; [reflexivity|].
    now rw -encoded direct_name_constructor_trans ih. }
  assert (projections : direct_block_projections kn #|md.(ind_bodies)| i (abstract_ind_instance md) md.(ind_npars)
    (trans_local md.(ind_params)) (trans_local body.(ind_indices)) body.(ind_kelim) md.(ind_finite) datas
    (map trans_projection_body body.(ind_projs)) = true).
  { unfold direct_block_projections. rw trans_local_length names.
    exact (direct_projections_complete md body kn i body.(ind_indices) (onProjections valid)). }
  unfold trans_one_ind_body in erased. destruct body.(ind_kelim) as [kelim|] eqn:elimination; [|discriminate].
  cbn in erased. injection erased as <-.
  unfold direct_staged_projection_metadata, direct_projection_metadata.
  cbn [trans_mutual_signature trans_inductive_signature signature_bodies signature_universes
    signature_npars signature_params signature_indices signature_finite].
  rw length_map. fold (abstract_ind_instance md).
  unfold direct_block_projections in projections. rw map_map.
  cbn in projections. now rw projections.
Qed.

Lemma direct_finish_constructor_checks_complete i body raw datas
    (valid : on_ind_body (lift_typing typing) Σ kn md i body)
    (ordinary : All (fun cd => positive_cstr Σ kn md i [] cd.(cstr_type)) body.(ind_ctors))
    (erased : trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) body = Some raw)
    (same : Forall2 (fun cd data => trans_constructor_body kn #|md.(ind_bodies)| #|md.(ind_params)|
        (abstract_ind_instance md) cd = data.(direct_constructor_checked) /\
      Forall2 (direct_sort_below (arities_env Σ kn md)) (map decl_sort cd.(cstr_args)) data.(direct_constructor_sorts)) body.(ind_ctors) datas) :
  direct_finish_constructor_checks ds Σ kn (trans_mutual_signature md) i
    (trans_inductive_signature body) raw datas ↦ Some raw.
Proof.
  assert (typed : All (fun cd => (∑ s, typing (arities_env Σ kn md) [] cd.(cstr_type) (tSort s)) *
      constructor_spine_shaped cd.(cstr_type)) body.(ind_ctors)).
  { pose proof (constructors := onConstructors valid). clear -constructors.
    induction constructors as [|cd us cds sortss formed rest ih]; [constructor|].
    constructor; [|exact ih]. destruct (on_ctype formed) as [_ [s [typed _]]]. split; [now exists s|].
    rw (cstr_eq formed). unfold cstr_canonical.
    apply constructor_spine_shaped_it_mkProd_or_LetIn, constructor_spine_shaped_it_mkProd_or_LetIn. exact I. }
  assert (inputs : ∥ All2 (direct_positive_constructor_input (arities_env Σ kn md)
    kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md)) body.(ind_ctors) datas ∥).
  { clear -typed same. induction same as [|cd data cds datas [encoded sorts] same ih]; [apply sq; constructor|].
    destruct (ih (TemplateDirectInductive.All_tl typed)) as [tail]. apply sq. constructor; [|exact tail].
    split; [split; [exact (TemplateDirectInductive.All_hd typed).1|exact encoded]|exact (TemplateDirectInductive.All_hd typed).2]. }

  destruct inputs as [inputs].
  assert (positive : All (fun cd => positive_cstr (arities_env Σ kn md) kn md i [] cd.(cstr_type)) body.(ind_ctors)).
  { clear -ordinary wfAr.
    induction ordinary as [|cd cds positive rest ih]; [constructor|].
    constructor; [|exact ih]. eapply positive_cstr_red_impl; [|exact positive].
    intros Γ t u reduction. destruct Σ as [env universes]. eapply weakening_env_positivity_reduction;
      [exact wfAr|apply extends_add_global_decl|exact reduction]. }
  pose proof (positivity := direct_block_positivity_complete wfAr hInj hHeads hNorm view kn md
    #|md.(ind_bodies)| #|md.(ind_params)| i _ _ inputs positive).
  unfold direct_finish_constructor_checks, direct_prepared_finish_constructor_checks.
  cbv beta iota zeta delta [TemplateDirectInductive.ninds TemplateDirectInductive.params TemplateDirectInductive.u
    TemplateDirectInductive.arities trans_mutual_signature trans_inductive_signature signature_bodies signature_params signature_universes].
  rw ?length_map ?trans_local_length (direct_arities_signature_counts Σ kn md (direct_arities_formation Σ kn md own wfAr)).
  fold (abstract_ind_instance md). eapply hasdef_bind with(w:=true); [exact positivity|].
  exact(direct_finish_constructor_metadata_complete i body raw datas valid erased same).
Qed.

Context (valid_sort : sort -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort (arities_env Σ kn md) s)
  guard (guarded : direct_recursive_guard_spec (Σ := arities_env Σ kn md) guard)
  (complete_guard : direct_recursive_guard_complete (Σ := arities_env Σ kn md) guard).
Local Definition settings := TemplateStagedDirectCheckCompleteness.staged_direct_settings wfAr hInj hHeads hNorm hComparison ds translated valid_sort sorts guard guarded complete_guard.

Theorem direct_inductive_body_complete i body raw
    (selected : nth_error md.(ind_bodies) i = Some body)
    (valid : on_ind_body (lift_typing typing) Σ kn md i body)
    (ordinary : All (fun cd => positive_cstr Σ kn md i [] cd.(cstr_type)) body.(ind_ctors))
    (erased : trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) body = Some raw) :
  direct_inductive_body ds (global_ext_levels (arities_env Σ kn md)) (arities_env Σ kn md) (arities_env Σ kn md).1.(retroknowledge)
    valid_sort guard kn (trans_mutual_signature md) i (trans_inductive_signature body) raw ↦ Some raw.
Proof.
  destruct (direct_pending_metadata Σ kn md wfΣ wfAr own i body selected) as [metadata].
  assert (ready : All (fun cd => wf_local (arities_env Σ kn md) (md.(ind_params) ,,, cd.(cstr_args)) *
      ctx_inst (typing (arities_env Σ kn md)) (md.(ind_params) ,,, cd.(cstr_args)) cd.(cstr_indices)
        (List.rev (lift_context #|cd.(cstr_args)| 0 body.(ind_indices))) *
      (∑ r, typing (arities_env Σ kn md) [] cd.(cstr_type) (tSort r)) *
      (cd.(cstr_type) = cstr_canonical (abstract_ind_instance md) kn i md.(ind_params) cd.(cstr_args) cd.(cstr_indices) body.(ind_sort)) *
      (context_assumptions cd.(cstr_args) = cd.(cstr_arity))) body.(ind_ctors)).
  { pose proof (constructors := onConstructors valid). clear -constructors wfAr gcc pc pst.
    induction constructors as [|cd us cds sortss formed rest ih]; [constructor|]. constructor; [|exact ih].
    pose proof (ctx := source_constructor_context wfAr formed).
    pose proof (inst := source_constructor_indices_typing formed).
    pose proof (shape := cstr_eq formed). pose proof (arity := cstr_args_length formed).
    destruct (on_ctype formed) as [_ [r [typed _]]]. repeat split; try assumption. now exists r. }
  destruct (direct_block_constructors_complete_sorts settings kn #|md.(ind_bodies)| i (abstract_ind_instance md)
    md.(ind_params) body.(ind_indices) body.(ind_sort) body.(ind_ctors)
    (pending_indices_typed _ _ _ _ _ metadata) ready) as [datas [checked same]].
  pose proof (finished := direct_finish_constructor_checks_complete i body raw datas valid ordinary erased same).
  assert (rawctors : raw.(Ast.Env.ind_ctors) = map (trans_constructor_body kn #|md.(ind_bodies)|
    #|md.(ind_params)| (abstract_ind_instance md)) body.(ind_ctors)).
  { unfold trans_one_ind_body in erased. destruct body.(ind_kelim); [|discriminate].
    cbn in erased. now injection erased as <-. }
  unfold direct_inductive_body, direct_prepared_inductive_body. eapply (direct_bind_some _ _ datas).
  2: { unfold direct_prepared_inductive_body in *.
       rw (direct_staged_projection_metadata_complete i body raw datas valid erased same).
       exact finished. }
  cbv beta iota zeta delta [TemplateDirectInductive.ninds TemplateDirectInductive.u
    TemplateDirectInductive.params trans_mutual_signature trans_inductive_signature
    signature_bodies signature_params signature_universes signature_indices].
  try unfold TemplateDirectConstructorCheck.staged_prepared_block_constructors. try rw (staged_summary_translated _ _ translated). rw length_map rawctors. exact checked.
Qed.

Theorem direct_inductive_bodies_complete i bodies raws
    (selected : Alli (fun i body => nth_error md.(ind_bodies) i = Some body) i bodies)
    (valid : Alli (on_ind_body (lift_typing typing) Σ kn md) i bodies)
    (ordinary : Alli (fun i body => All (fun cd => positive_cstr Σ kn md i [] cd.(cstr_type)) body.(ind_ctors)) i bodies)
    (erased : All2 (fun body raw => Box (trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
      (abstract_ind_instance md) body = Some raw)) bodies raws) :
  direct_inductive_bodies ds (global_ext_levels (arities_env Σ kn md)) (arities_env Σ kn md) (arities_env Σ kn md).1.(retroknowledge)
    valid_sort guard kn (trans_mutual_signature md) i (map trans_inductive_signature bodies) raws ↦ Some raws.
Proof.
  induction erased as [|body raw bodies raws [erased] rest ih] in i, selected, valid, ordinary |- *.
  - apply hasdef_ret.
  - inversion selected; subst. inversion valid; subst. inversion ordinary; subst. cbn [map direct_inductive_bodies].
    eapply direct_bind_some; [eapply direct_inductive_body_complete; eassumption|].
    eapply direct_bind_some; [apply ih; assumption|apply hasdef_ret].
Qed.
End Bodies.

Definition direct_inductive_guard_complete {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (guard : direct_staged_guard) : Prop :=
  forall (Σ : global_env_ext) ds, wf Σ -> staged_declarations_translation Σ.1.(declarations) ds ->
    direct_recursive_guard_complete (Σ := Σ) (guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) ds).

Lemma direct_translated_bodies kn md raw (erased : trans_minductive_body kn md = Some raw) :
  All2 (fun body rawbody => Box (trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
    (abstract_ind_instance md) body = Some rawbody)) md.(ind_bodies) raw.(Ast.Env.ind_bodies).
Proof.
  unfold trans_minductive_body in erased. destruct (map_option_out _) as [bodies|] eqn:translated; [|discriminate].
  cbn in erased. injection erased as <-. cbn.
  exact (All2_map_left' _ _ _ _ (map_option_Some _ _ _ translated)).
Qed.

Theorem direct_inductive_complete {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard
    (resources : direct_inductive_resources guard) (guards_complete : direct_inductive_guard_complete guard)
    (Σ : global_env_ext) decls (wfΣ : wf Σ) {hretroW : RetroknowledgeWellformed Σ}
    (translated : trans_global_decls Σ.1.(declarations) = Some decls)
    kn md raw (own : md.(ind_universes) = Σ.2)
    (fresh : fresh_global kn Σ.1.(declarations)) (universesValid : on_udecl Σ.1.(universes) md.(ind_universes))
    (valid : on_inductive (lift_typing typing) Σ kn md)
    (ordinary : direct_ordinary_positivity Σ kn md)
    (erased : trans_minductive_body kn md = Some raw) :
  direct_inductive use_sprop guard (direct_raw_ext Σ decls) kn raw ↦ Some raw.
Proof.
  assert (wfAr : wf (arities_env Σ kn md)).
  { destruct Σ as [[univs source retro] udecl]. cbn in *. subst udecl.
    exact (wf_arities_env (unbox wfΣ.1) wfΣ.2 fresh universesValid valid). }
  pose proof (signature := completed_mutual_signature_trans kn md raw erased).
  assert (rawown : raw.(Ast.Env.ind_universes) = Σ.2).
  { pose proof (equal := f_equal signature_universes signature). cbn in equal. now rw equal. }
  destruct resources as [injectivity normalization comparison guarded].
  destruct (injectivity Σ wfΣ) as [hInj], (normalization Σ wfΣ) as [hNorm], (comparison Σ wfΣ) as [hComparison].
  pose proof (hHeads := comparison_neutral_injectivity hComparison).
  pose proof (prefix := staged_translation_completed _ _ translated).
  pose proof (guarded Σ _ wfΣ prefix) as guardPrefix.
  pose proof (guards_complete Σ _ wfΣ prefix) as completePrefix.
  pose (settings := TemplateDirectCheckCompleteness.public_direct_settings wfΣ hInj hHeads hNorm hComparison translated
    (direct_sortb use_sprop (global_ext_levels Σ)) (direct_sortb_spec Σ) _ guardPrefix completePrefix).
  pose proof (arity := direct_arities_complete settings translated kn md raw valid fresh ltac:(now rw rawown -own) signature).
  pose proof (pending := stage_arities_translation Σ decls kn md translated).
  destruct (injectivity _ wfAr) as [hInjAr], (normalization _ wfAr) as [hNormAr], (comparison _ wfAr) as [hComparisonAr].
  pose proof (guarded _ _ wfAr pending) as guardPending.
  pose proof (guards_complete _ _ wfAr pending) as completePending.
  pose proof (hQuotAr := comparison_neutral_injectivity hComparisonAr).
  pose proof (bodies := direct_inductive_bodies_complete Σ kn md wfΣ wfAr own hInjAr hQuotAr hNormAr hComparisonAr _ pending
    (direct_sortb use_sprop (global_ext_levels (arities_env Σ kn md))) (direct_sortb_spec (arities_env Σ kn md))
    _ guardPending completePending 0 md.(ind_bodies) raw.(Ast.Env.ind_bodies)
    (direct_all_bodies_selected md.(ind_bodies)) (onInductives valid) ordinary (direct_translated_bodies kn md raw erased)).
  unfold direct_inductive, direct_raw_ext, direct_prefix. cbn.
  unfold direct_arities_worker, direct_prepared_arities_worker. rw direct_arities_with_prepared_universes. rw rawown. try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated).
  eapply direct_bind_some; [exact arity|]. eapply direct_bind_some; [exact bodies|].
  cbv beta. rw -signature.
  have finished : direct_finished_block (completed_mutual_signature raw) raw.(Ast.Env.ind_bodies) = raw
    by destruct raw.
  rw finished (template_variance_okb_trans _ _ _ erased).
  rw (onVariance valid : pcuic_inductive_variance_ok kn md = true). apply hasdef_ret.
Qed.
