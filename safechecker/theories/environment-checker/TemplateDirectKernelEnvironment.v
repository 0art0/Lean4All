(* Distributed under the terms of the MIT license. *)
(** The direct environment checker. Each inductive block is checked by the
    direct worker and then, before it enters the environment, its recorded
    uniform-parameter prefix is checked constructor by constructor
    ([declaration_uniform_block]). Accepted environments are therefore well
    formed at the uniform comparison criterion. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICUniformParameters PCUICGuardSpecification PCUICPrimitiveFree
 PCUICPositivityDefault PCUICComparisonPositivity PCUICWeakeningEnvTyp PCUICUniformDeclaration.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Export TemplateDirectInductiveCorrectness.
From MetaRocq.SafeChecker Require Import TemplateGuardSpecification TemplateDirectInductiveCorrectness TemplateDirectInductive TemplateDirectEnvCheck TemplateDirectDeclarationCheck TemplateDirectCheck TemplateDirectCheckCompleteness TemplateDirectConversionModel TemplateStaged.
From MetaRocq.PCUIC Require Import PCUICEnvUniverses.
From MetaRocq.TemplatePCUIC Require Import TemplateEnvWalk.
From MetaRocq.SafeChecker Require Import TemplateDirectArityCheck.
From MetaRocq.PCUIC Require Import PCUICIndProjCheck.
From MetaRocq.SafeChecker Require Import TemplateUniformityPrimitives TemplateDeclarationUniformity TemplateDeclarationUniformityKernel.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** The positivity environment of a raw environment: its global constraints
    and retroknowledge. On [direct_raw_ext Σ decls] it is
    [nested_positivity_environment_of Σ.1]. *)
Definition direct_uniform_environment (env : Ast.Env.global_env) : nested_positivity_environment :=
  {| nested_global_constraints := env.(Ast.Env.universes).2;
     nested_retroknowledge := env.(Ast.Env.retroknowledge) |}.

(** The inductive worker: the direct block checks, then the uniform-parameter
    check of the checked block against the prefix. *)
Definition direct_uniform_inductive sprop guard : direct_inductive_worker :=
  fun env kn raw =>
    direct_bind (direct_inductive sprop guard env kn raw) (fun out =>
      p_bind (declaration_uniform_block env.1.(Ast.Env.declarations) (direct_uniform_environment env.1) kn out)
        (fun accepted => p_ret (if accepted then Some out else None))).

Definition direct_kernel_environment sprop guard :=
  direct_global_environment sprop (direct_completed_guard guard) (direct_uniform_inductive sprop guard).

(** The base direct checker, without the uniform-parameter check; only used
    by regression tests to show what the uniform check adds. *)
Definition direct_base_kernel_environment sprop guard :=
  direct_global_environment sprop (direct_completed_guard guard) (direct_inductive sprop guard).

(** The per-declaration part of [uniform_declaration_certificates]. *)
Definition direct_uniform_certificate {cf : checker_flags} {gc : GuardChecker} univs retro ds kn (d : global_decl) : Prop :=
  match d with
  | ConstantDecl _ => True
  | InductiveDecl md => forall i body, nth_error md.(ind_bodies) i = Some body ->
      forall cd, In cd body.(ind_ctors) ->
      ∥ constructor_uniform (convSpec0 typing) (mk_global_env univs ds retro, md.(ind_universes)) kn md cd.(cstr_type) ∥
  end.

Lemma direct_constant_declaration_shape sprop guard check_ind univs retro decls kn c checked :
  direct_global_declaration sprop guard check_ind univs retro decls kn (Ast.Env.ConstantDecl c) ↦ Some checked ->
  exists c', checked = Ast.Env.ConstantDecl c'.
Proof.
  cbv beta zeta delta [direct_global_declaration].
  destruct (direct_freshb kn decls); [|intro h; apply uniform_return_observation in h; discriminate].
  match goal with |- (if ?b then _ else _) ↦ _ -> _ => destruct b end;
    [|intro h; apply uniform_return_observation in h; discriminate].
  destruct (direct_registered_tags retro kn).
  - intro h. unfold direct_bind in h. apply uniform_bind_observation in h as [[a|] [_ h]];
      apply uniform_return_observation in h; [injection h as <-; eauto|discriminate].
  - destruct forallb; intro h; apply uniform_return_observation in h; [injection h as <-; eauto|discriminate].
Qed.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard (resources : direct_inductive_resources guard)
  (univs : ContextSet.t) (retro : Retroknowledge.t) (hunivs : on_global_univs univs).

Lemma direct_uniform_inductive_sound ds decls
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls)
    (hretro : retroknowledge_wellformed_env (mk_global_env univs ds retro)) kn rawm
    (fresh : fresh_global kn ds)
    (udecl : on_udecl univs (raw_universes_decl (Ast.Env.InductiveDecl rawm))) :
  let Σ := (mk_global_env univs ds retro, raw_universes_decl (Ast.Env.InductiveDecl rawm)) : global_env_ext in
  exists result,
    direct_uniform_inductive use_sprop guard (direct_raw_ext Σ decls) kn rawm ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ m,
        on_inductive (lift_typing typing) Σ kn m *
        (trans_minductive_body kn m = Some checked) * (m.(ind_universes) = Σ.2) *
        inductive_surface m *
        (forall i body, nth_error m.(ind_bodies) i = Some body ->
         forall cd, In cd body.(ind_ctors) ->
         ∥ constructor_uniform (convSpec0 typing) (mk_global_env univs ds retro, m.(ind_universes)) kn m cd.(cstr_type) ∥) ∥
    end.
Proof.
  intro Σ.
  assert (wfΣ : wf Σ) by exact (box hunivs, wfds).
  destruct resources as [injectivity normalization comparison guardCorrect].
  destruct (direct_inductive_sound guard resources Σ decls wfΣ translated kn rawm eq_refl
    (hretroW := retroknowledge_wellformed_of_env Σ hretro)) as [[checked|] [computed sound]].
  2: { exists None. split; [now apply direct_bind_none|exact I]. }
  destruct sound as [[m [[[typed erased] equal] surfaceM]]].
  assert (formed : wf (arities_env (mk_global_env univs ds retro, m.(ind_universes)) kn m)).
  { eapply wf_arities_env; try eassumption. all: cbn; rw equal; assumption. }
  pose proof (retroknowledge_wellformed_of_env
    (mk_global_env univs ds retro, m.(ind_universes)) hretro) as prefix_retro.
  destruct (injectivity _ formed) as [injective], (normalization _ formed) as [normal],
    (comparison _ formed) as [comparable].
  assert (typed' : on_inductive (lift_typing typing) (mk_global_env univs ds retro, m.(ind_universes)) kn m)
    by (rw equal; exact typed).
  assert (retroW : RetroknowledgeWellformed (arities_env (mk_global_env univs ds retro, m.(ind_universes)) kn m))
    by (apply retroknowledge_wellformed_arities_env; exact prefix_retro).
  destruct (declaration_checked_block_total (mk_global_env univs ds retro) decls kn m checked
    translated erased (onNpars typed') formed (hretroW := retroW) injective normal comparable typed')
    as [answer block].
  exists (if answer then Some checked else None). split.
  - eapply direct_bind_some; [exact computed|]. eapply hasdef_bind; [exact block|apply hasdef_ret].
  (* MERGE-CHECK: the added inductive_surface conjunct (from direct_inductive_sound) is expected to close by try assumption *)
  - destruct answer; [|exact I]. apply sq. exists m. split; [split; [split; [split|]|]|]; try assumption.
    exact (declaration_checked_block_sound (mk_global_env univs ds retro) decls kn m checked
      translated erased (onNpars typed') formed (hretroW := retroW) injective normal comparable typed' block).
Qed.


Lemma direct_kernel_declaration_correct ds decls
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls)
    (hretro : retroknowledge_wellformed_env (mk_global_env univs ds retro))
    (surface : surface_inductives (mk_global_env univs ds retro)) kn raw :
  exists result,
    direct_global_declaration use_sprop (direct_completed_guard guard) (direct_uniform_inductive use_sprop guard)
      univs retro decls kn raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ d,
        on_global_decls_data (lift_typing typing) univs retro ds kn d *
        (trans_global_decl kn d = Some checked) *
        retroknowledge_wellformed_env (mk_global_env univs ((kn, d) :: ds) retro) *
        (direct_uniform_certificate univs retro ds kn d *
         surface_inductives (mk_global_env univs ((kn, d) :: ds) retro)) ∥
    end.
Proof.
  destruct raw as [rawc|rawm].
  - destruct (direct_kernel_constant_correct_with guard resources (direct_uniform_inductive use_sprop guard)
      univs retro hunivs ds decls wfds translated hretro surface kn rawc) as [result [computed sound]].
    exists result. split; [exact computed|]. destruct result as [checked|]; [|exact I].
    destruct (direct_constant_declaration_shape _ _ _ _ _ _ _ _ _ computed) as [c' ->].
    destruct sound as [[d [[[data erased] retro'] surface']]]. apply sq. exists d.
    split; [split; [split|]|]; try assumption.
    split; [|exact surface'].
    destruct d as [|md]; [exact I|].
    cbn in erased. destruct (trans_minductive_body kn md); cbn in erased; discriminate.
  - unfold direct_global_declaration. try rw direct_declaration_universes_prepare. fold (on_udecl_dec univs).
    destruct (direct_freshb kn decls) eqn:fresh.
    2: { exists None. split; [apply hasdef_ret|exact I]. }
    apply (direct_freshb_spec _ _ _ translated) in fresh.
    destruct (on_udecl_dec univs (raw_universes_decl (Ast.Env.InductiveDecl rawm))) as [udecl|bad].
    2: { exists None. split; [apply hasdef_ret|exact I]. }
    destruct (direct_uniform_inductive_sound ds decls wfds translated hretro kn rawm fresh udecl)
      as [[checked|] [computed sound]].
    + exists (Some (Ast.Env.InductiveDecl checked)). split.
      * try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated).
        eapply direct_bind_some; [exact computed|apply hasdef_ret].
      * destruct sound as [[m [[[[typed erased] equal] surfaceM] certificates]]]. apply sq. exists (InductiveDecl m).
        split; [split; [split|]|].
        -- refine {| kn_fresh := fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
           ++ cbn. rw equal. exact udecl.
           ++ cbn. rw equal. exact typed.
        -- cbn. now rw erased.
        -- apply (retroknowledge_wellformed_cons _ _ _ _ _ hretro). intros tag' cdecl _ e. discriminate e.
        -- split; [exact certificates|].
           apply surface_inductives_cons; [exact surface|now intros ? [= <-]].
    + try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated).
      exists None. split; [now apply direct_bind_none|exact I].
Qed.

Theorem direct_kernel_declarations_correct raws :
  exists result,
    direct_global_declarations use_sprop (direct_completed_guard guard) (direct_uniform_inductive use_sprop guard)
      univs retro raws ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ ds,
        on_global_decls (lift_typing typing) univs retro ds * (trans_global_decls ds = Some checked) *
        retroknowledge_wellformed_env (mk_global_env univs ds retro) *
        (uniform_declaration_certificates univs retro ds *
         surface_inductives (mk_global_env univs ds retro)) ∥
    end.
Proof.
  induction raws as [|[kn raw] rest ih].
  - exists (Some []). split; [apply hasdef_ret|]. apply sq. exists [].
    split; [split; [split; [constructor|reflexivity]|apply retroknowledge_wellformed_nil]|].
    split; [exact I|]. intros kn' m. discriminate.
  - destruct ih as [[decls|] [computed sound]].
    all: try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated). 2: { exists None. split; [now apply direct_bind_none|exact I]. }
    destruct sound as [[ds [[[wfds translated] hretro] [certificates surface]]]].
    destruct (direct_kernel_declaration_correct ds decls wfds translated hretro surface kn raw)
      as [[checked|] [accepted sound]].
    + exists (Some ((kn, checked) :: decls)). split.
      * try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated). eapply direct_bind_some; [exact computed|]. eapply direct_bind_some; [exact accepted|apply hasdef_ret].
      * destruct sound as [[d [[[typed erased] hretro'] [certificate surface']]]]. apply sq. exists ((kn, d) :: ds).
        split; [split; [split|exact hretro']|split; [|exact surface']].
        -- constructor; assumption.
        -- now apply trans_global_declarations_cons.
        -- split; [exact certificates|]. destruct d; exact certificate.
    + exists None. split; [|exact I]. eapply direct_bind_some; [exact computed|now apply direct_bind_none].
Qed.
End Correctness.

(** Accepted environments are well formed at the uniform criterion. *)
Theorem direct_kernel_environment_uniform_correct {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard
    (resources : direct_inductive_resources guard) raw :
  exists result, direct_kernel_environment use_sprop guard raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ Σ, @wf (uniform_comparison_positivity_criterion (convSpec0 typing)) cf gc Σ *
        (trans_global_env Σ = Some checked) * retroknowledge_wellformed_env Σ ∥
    end.
Proof.
  unfold direct_kernel_environment, direct_global_environment.
  destruct (on_global_univs_dec raw.(Ast.Env.universes)) as [univs|invalid].
  2: { exists None. split; [apply hasdef_ret|exact I]. }
  destruct (direct_kernel_declarations_correct guard resources raw.(Ast.Env.universes)
    raw.(Ast.Env.retroknowledge) univs raw.(Ast.Env.declarations)) as [[ds|] [computed sound]].
  - eexists. split; [eapply direct_bind_some; [exact computed|apply hasdef_ret]|].
    destruct sound as [[decls [[[wfdecls translated] hretro] [certificates _]]]].
    destruct (uniform_global_environment (mk_global_env raw.(Ast.Env.universes) decls raw.(Ast.Env.retroknowledge))
      (box univs, wfdecls) certificates) as [uniform].
    apply sq. exists (mk_global_env raw.(Ast.Env.universes) decls raw.(Ast.Env.retroknowledge)).
    split; [split|exact hretro].
    + exact uniform.
    + unfold trans_global_env. cbn [declarations universes retroknowledge]. now rw translated.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

(** Uniform well-formedness implies production well-formedness. *)
Lemma direct_wf_uniform_production {cf : checker_flags} {gc : GuardChecker} (Σ : global_env) :
  @wf (uniform_comparison_positivity_criterion (convSpec0 typing)) cf gc Σ ->
  @wf pcuic_positivity_criterion cf gc Σ.
Proof.
  apply on_global_env_criterion_transfer. intros Σ' kn md positive.
  eapply Alli_impl; [exact positive|]. intros i body constructors.
  eapply All_impl; [exact constructors|]. exact (fun _ certificate => fst certificate).
Qed.

Theorem direct_kernel_environment_correct {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard
    (resources : direct_inductive_resources guard) raw :
  exists result, direct_kernel_environment use_sprop guard raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ Σ, wf Σ * (trans_global_env Σ = Some checked) * retroknowledge_wellformed_env Σ ∥
    end.
Proof.
  destruct (direct_kernel_environment_uniform_correct guard resources raw) as [result [computed sound]].
  exists result. split; [exact computed|]. destruct result as [checked|]; [|exact I].
  destruct sound as [[Σ [[uniform translated] hretro]]]. apply sq. exists Σ.
  split; [split|]; [exact (direct_wf_uniform_production Σ uniform)|assumption|assumption].
Qed.

Definition direct_kernel_environment_domain {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop raw
    (certificate : direct_kernel_environment_certificate sprop) :
  defined (direct_kernel_environment sprop template_recursive_guard raw).
Proof.
  destruct certificate as [cf gcc tgco tgob -> assumptions].
  destruct (direct_kernel_environment_uniform_correct template_recursive_guard (template_guard_resources assumptions) raw)
    as [r [[domain computed] sound]]. exact domain.
Qed.

(** The checker the pipeline extracts, running the Template guard it is given
    together with the kernel's restrictions on recursive blocks. *)
Definition check_template_kernel_environment {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop raw certificate :=
  value (direct_kernel_environment sprop template_recursive_guard raw) (direct_kernel_environment_domain sprop raw certificate).

(** The partial run of the public checker. *)
Definition run_template_kernel_environment {tgc : TemplateGuardChecker} sprop raw :=
  direct_kernel_environment sprop template_recursive_guard raw.

Theorem run_template_kernel_environment_uniform_sound {gc : GuardChecker} {tgc : TemplateGuardChecker}
    sprop raw (certificate : direct_kernel_environment_certificate sprop) checked :
  run_template_kernel_environment sprop raw ↦ Some checked ->
  ∥ ∑ (cf : checker_flags) Σ,
    @wf (uniform_comparison_positivity_criterion (convSpec0 typing)) cf gc Σ *
    (trans_global_env Σ = Some checked) ∥.
Proof.
  intro execution. destruct certificate as [cf gcc tgco tgob -> assumptions].
  destruct (direct_kernel_environment_uniform_correct template_recursive_guard (template_guard_resources assumptions) raw)
    as [result [actual sound]].
  pose proof (same := direct_hasdef_unique _ _ _ actual execution). subst result.
  destruct sound as [[Σ [[uniform translated] _]]]. apply sq. exists cf, Σ. split; assumption.
Qed.

Theorem check_template_kernel_environment_sound {gc : GuardChecker} {tgc : TemplateGuardChecker} sprop raw certificate checked :
  check_template_kernel_environment sprop raw certificate = Some checked ->
  ∥ ∑ (cf : checker_flags) Σ,
    @wf (uniform_comparison_positivity_criterion (convSpec0 typing)) cf gc Σ * (trans_global_env Σ = Some checked) ∥.
Proof.
  intro accepted.
  exact (run_template_kernel_environment_uniform_sound sprop raw certificate checked
    (proj2 (hasdef_equiv _ _ _) accepted)).
Qed.

(** The kernel's checks certify the production criterion, so an accepted
    environment is well formed for every criterion that accepts at least as
    much, just as it is for every [GuardChecker] the executable guard meets. *)
Theorem check_template_kernel_environment_criterion_sound {gc : GuardChecker} {tgc : TemplateGuardChecker}
    {pc : PositivityCriterion} (accepts : forall cf, @accepts_production_positivity cf gc pc)
    sprop raw certificate checked :
  check_template_kernel_environment sprop raw certificate = Some checked ->
  ∥ ∑ (cf : checker_flags) Σ, @wf pc cf gc Σ * (trans_global_env Σ = Some checked) ∥.
Proof.
  intro accepted.
  destruct (check_template_kernel_environment_sound sprop raw certificate checked accepted) as [[cf [Σ [wfΣ translated]]]].
  apply sq. exists cf, Σ.
  split; [exact (wf_production_transfer (accepts cf) Σ (direct_wf_uniform_production Σ wfΣ))|exact translated].
Qed.
