(* Distributed under the terms of the MIT license. *)
(** Total execution and kernel soundness of direct mutual-inductive checking. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction PCUICErasureNormalDeterminism.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateDirectInductiveAssembly TemplateDirectInductiveCheck
  TemplateDirectInductiveTyping TemplateStagedEnvironment TemplateDirectArityCheck
  TemplateDirectEnvCheck TemplateDirectCheck TemplateDirectCheckRecursive TemplateDirectCheckAcceptance TemplateDirectDeclarationCheck.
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

(** The finished block keeps the signature's telescopes, which carry no root
    lift, and its typed constructors give the index clause (TO_REVIEW.md, 54). *)
Lemma direct_finished_block_surface {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    (Σ : global_env_ext) kn md completed (wfAr : wf (arities_env Σ kn md))
    (hNorm : TypingCertificates.DeepNormalizationIn (arities_env Σ kn md)) (hInj : Property1 (arities_env Σ kn md))
    (surfaceMd : forall b, In b md.(ind_bodies) ->
      Forall (fun d => not_up d.(decl_type)) (app_context md.(ind_params) b.(ind_indices)))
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
  destruct accepted as [[md [[[wfAr erased] sameUniverses] surfaceMd]]]. subst signature.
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
  eexists. split.
  - eapply direct_bind_some; [exact computed|]. eapply direct_bind_some; [exact checked|apply hasdef_ret].
  - destruct valid as [[completed [[[same formed] erased] readback]]].
    apply sq. exists (direct_source_finished_block md completed). split; [split; [split|]|].
    + exact (direct_finished_block_correct Σ kn md completed same
        (direct_arities_formation Σ kn md sameUniverses wfAr) formed).
    + exact (direct_finished_block_erasure kn md completed bodies same erased).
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
