(* Distributed under the terms of the MIT license. *)
(** A concrete recovery-free environment checker, including inductives. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectInductiveCorrectness TemplateDirectInductiveCheck
  TemplateDirectEnvCheck TemplateDirectDeclarationCheck TemplateDirectCheck
  TemplateDirectCheckAcceptance TemplateDirectConversionModel TemplateStagedEnvironment
  TemplateEnvUniverses  TemplateEnvWalk TemplateDirectArityCheck PCUICEqualityDec.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition direct_kernel_environment sprop guard :=
  direct_global_environment sprop (direct_completed_guard guard) (direct_inductive sprop guard).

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
    destruct (direct_constant_check_correct wfΣ hInj hNorm hComparison
      (completed_direct_environment_contract wfΣ decls translated)
      (completed_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison decls translated)
      (direct_sortb use_sprop (global_ext_levels Σ)) (direct_instanceb (global_ext_levels Σ) Σ)
      (direct_sortb_spec Σ) (direct_instanceb_spec _ _) _ guarded
      (surface_inductives_quot_eq _ (Retroknowledge.retro_eq retro) surface) kn rawc)
      as [[c|] [computed spec]].
    + destruct spec as [sound shape]. eexists. split.
      * try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). eapply direct_bind_some; [exact computed|apply hasdef_ret].
      * assert (same : c.(Ast.Env.cst_universes) = rawc.(Ast.Env.cst_universes)).
        { now destruct shape as [->|[b [plan [_ ->]]]]. }
        destruct sound as [[d [typed erased]]]. apply sq. exists (ConstantDecl d).
        assert (equal : d.(cst_universes) = rawc.(Ast.Env.cst_universes)).
        { etransitivity; [exact (f_equal Ast.Env.cst_universes erased)|exact same]. }
        split; [split; [split|]|]; cycle 3.
        { apply surface_inductives_cons; [exact surface|discriminate]. }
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

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard (resources : direct_inductive_resources guard)
  (univs : ContextSet.t) (retro : Retroknowledge.t) (hunivs : on_global_univs univs).

Lemma direct_kernel_declaration_correct ds decls
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls)
    (hretro : retroknowledge_wellformed_env (mk_global_env univs ds retro))
    (surface : surface_inductives (mk_global_env univs ds retro)) kn raw :
  exists result,
    direct_global_declaration use_sprop (direct_completed_guard guard) (direct_inductive use_sprop guard)
      univs retro decls kn raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ d,
        on_global_decls_data (lift_typing typing) univs retro ds kn d *
        (trans_global_decl kn d = Some checked) *
        retroknowledge_wellformed_env (mk_global_env univs ((kn, d) :: ds) retro) *
        surface_inductives (mk_global_env univs ((kn, d) :: ds) retro) ∥
    end.
Proof.
  destruct raw as [rawc|rawm].
  - exact (direct_kernel_constant_correct_with guard resources (direct_inductive use_sprop guard) univs retro hunivs ds decls wfds translated hretro surface kn rawc).
  -
    unfold direct_global_declaration. try rw direct_declaration_universes_prepare. fold (on_udecl_dec univs).
    destruct (direct_freshb kn decls) eqn:fresh.
    2: { exists None. split; [apply hasdef_ret|exact I]. }
    apply (direct_freshb_spec _ _ _ translated) in fresh.
    destruct (on_udecl_dec univs (raw_universes_decl (Ast.Env.InductiveDecl rawm))) as [udecl|bad].
    2: { exists None. split; [apply hasdef_ret|exact I]. }
    pose (Σ := (mk_global_env univs ds retro, raw_universes_decl (Ast.Env.InductiveDecl rawm)) : global_env_ext).
    assert (wfΣ : wf Σ) by exact (box hunivs, wfds).
    destruct resources as [injectivity normalization comparison guardCorrect].
    destruct (injectivity Σ wfΣ) as [hInj], (normalization Σ wfΣ) as [hNorm],
      (comparison Σ wfΣ) as [hComparison].
    pose proof (hHeads := comparison_neutral_injectivity hComparison).
    destruct (guardCorrect Σ _ wfΣ (staged_translation_completed _ _ translated)) as [guarded].
    assert (res : direct_inductive_resources guard) by (constructor; assumption).
    destruct (direct_inductive_sound guard res Σ decls wfΣ translated kn rawm eq_refl (hretroW := retroknowledge_wellformed_of_env Σ hretro))
      as [[checked|] [computed sound]].
    + exists (Some (Ast.Env.InductiveDecl checked)). split.
      * try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). eapply direct_bind_some; [exact computed|apply hasdef_ret].
      * destruct sound as [[m [[[typed erased] equal] surfaceM]]]. apply sq. exists (InductiveDecl m).
        split; [split; [split|]|]; cycle 3.
        { apply surface_inductives_cons; [exact surface|now intros ? [= <-]]. }
        -- refine {| kn_fresh := fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
           ++ cbn. rw equal. exact udecl.
           ++ cbn. rw equal. exact typed.
        -- cbn. now rw erased.
        -- apply (retroknowledge_wellformed_cons _ _ _ _ _ hretro). intros tag' cdecl _ e. discriminate e.
    + try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). exists None. split; [now apply direct_bind_none|exact I].
Qed.

Theorem direct_kernel_declarations_correct raws :
  exists result,
    direct_global_declarations use_sprop (direct_completed_guard guard) (direct_inductive use_sprop guard)
      univs retro raws ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ ds,
        on_global_decls (lift_typing typing) univs retro ds * (trans_global_decls ds = Some checked) *
        retroknowledge_wellformed_env (mk_global_env univs ds retro) *
        surface_inductives (mk_global_env univs ds retro) ∥
    end.
Proof.
  induction raws as [|[kn raw] rest ih].
  - exists (Some []). split; [apply hasdef_ret|]. apply sq. exists [].
    split; [split; [split; [constructor|reflexivity]|apply retroknowledge_wellformed_nil]|].
    intros kn' m. discriminate.
  - destruct ih as [[decls|] [computed sound]].
    all: try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). 2: { exists None. split; [now apply direct_bind_none|exact I]. }
    destruct sound as [[ds [[[wfds translated] hretro] surface]]].
    destruct (direct_kernel_declaration_correct ds decls wfds translated hretro surface kn raw)
      as [[checked|] [accepted sound]].
    + exists (Some ((kn, checked) :: decls)). split.
      * try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). eapply direct_bind_some; [exact computed|]. eapply direct_bind_some; [exact accepted|apply hasdef_ret].
      * destruct sound as [[d [[[typed erased] hretro'] surface']]]. apply sq. exists ((kn, d) :: ds).
        split; [split; [split|exact hretro']|exact surface'].
        -- constructor; assumption.
        -- now apply trans_global_declarations_cons.
    + try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). exists None. split; [|exact I]. eapply direct_bind_some; [exact computed|now apply direct_bind_none].
Qed.
End Correctness.

Theorem direct_kernel_environment_correct {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard
    (resources : direct_inductive_resources guard) raw :
  exists result, direct_kernel_environment use_sprop guard raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ Σ, wf Σ * (trans_global_env Σ = Some checked) * retroknowledge_wellformed_env Σ ∥
    end.
Proof.
  unfold direct_kernel_environment, direct_global_environment.
  destruct (on_global_univs_dec raw.(Ast.Env.universes)) as [univs|invalid].
  2: { exists None. split; [apply hasdef_ret|exact I]. }
  destruct (direct_kernel_declarations_correct guard resources raw.(Ast.Env.universes)
    raw.(Ast.Env.retroknowledge) univs raw.(Ast.Env.declarations)) as [[ds|] [computed sound]].
  - try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). eexists. split; [eapply direct_bind_some; [exact computed|apply hasdef_ret]|].
    destruct sound as [[decls [[[wfdecls translated] hretro] _]]]. apply sq.
    exists (mk_global_env raw.(Ast.Env.universes) decls raw.(Ast.Env.retroknowledge)). split; [split|exact hretro].
    + exact (box univs, wfdecls).
    + unfold trans_global_env. cbn [declarations universes retroknowledge]. now rw translated.
  - try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_quot_names_translated _ _ translated). exists None. split; [now apply direct_bind_none|exact I].
Qed.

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
  destruct (normalization Σ wfΣ) as [hNorm].
  exact (sq (template_guard_sound Σ ds translated wfΣ hInj hNorm)).
Qed.

(** The guard checkers are parameters, as everywhere; the flags, the
    correctness of the PCUIC guard and the coincidence of the Template guard
    with it are part of the certificate, since they depend on the flags. *)
Inductive direct_kernel_environment_certificate {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop : Prop :=
| certify_direct_kernel_environment {cf : checker_flags} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {tgco : TemplateGuardCoincide} {tgob : TemplateGuardObligations} :
    sprop = use_sprop -> direct_kernel_assumptions -> direct_kernel_environment_certificate sprop.

Definition direct_kernel_environment_domain {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop raw
    (certificate : direct_kernel_environment_certificate sprop) :
  defined (direct_kernel_environment sprop template_recursive_guard raw).
Proof.
  destruct certificate as [cf gcc tgco tgob -> assumptions].
  destruct (direct_kernel_environment_correct template_recursive_guard (template_guard_resources assumptions) raw)
    as [r [[domain computed] sound]]. exact domain.
Qed.

(** The checker the pipeline extracts, running the Template guard it is given
    together with the kernel's restrictions on recursive blocks. *)
Definition check_template_kernel_environment {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop raw certificate :=
  value (direct_kernel_environment sprop template_recursive_guard raw) (direct_kernel_environment_domain sprop raw certificate).

Theorem check_template_kernel_environment_sound {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop raw certificate checked :
  check_template_kernel_environment sprop raw certificate = Some checked ->
  ∥ ∑ (cf : checker_flags) Σ, @wf _ cf gc Σ * (trans_global_env Σ = Some checked) ∥.
Proof.
  intro accepted. pose proof (computed := proj2 (hasdef_equiv _ _ _) accepted).
  destruct certificate as [cf gcc tgco tgob -> assumptions].
  destruct (direct_kernel_environment_correct template_recursive_guard (template_guard_resources assumptions) raw)
    as [result [actual sound]].
  pose proof (same := direct_hasdef_unique _ _ _ actual computed). subst result.
  destruct sound as [[Σ sound]]. apply sq. exists cf, Σ. exact (fst sound).
Qed.

(** The kernel's positivity checks certify the production criterion, so an
    accepted environment is well formed for every criterion that accepts at
    least as much, just as it is for every [GuardChecker] the executable guard
    meets. *)
Theorem check_template_kernel_environment_criterion_sound {gc : GuardChecker} {tgc : TemplateGuardChecker}
    {pc : PositivityCriterion} (accepts : forall cf, @accepts_production_positivity cf gc pc)
    sprop raw certificate checked :
  check_template_kernel_environment sprop raw certificate = Some checked ->
  ∥ ∑ (cf : checker_flags) Σ, @wf pc cf gc Σ * (trans_global_env Σ = Some checked) ∥.
Proof.
  intro accepted.
  destruct (check_template_kernel_environment_sound sprop raw certificate checked accepted) as [[cf [Σ [wfΣ translated]]]].
  apply sq. exists cf, Σ. split; [exact (wf_production_transfer (accepts cf) Σ wfΣ)|exact translated].
Qed.
