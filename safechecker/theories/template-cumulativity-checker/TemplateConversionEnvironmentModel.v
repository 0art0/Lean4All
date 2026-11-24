(* Distributed under the terms of the MIT license. *)
(** Source facts used by split comparison. Pending arities may supply a type;
    constructor and elimination metadata require their respective evidence. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGlobalEnv
  PCUICCumulativitySpec PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICComputationalNormalSound.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionFoundations TemplateConversionAgreements.
From MetaRocq.Utils Require Import PartialFixpoint.
From Partial Require Import Util PFix.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionEnvironment TemplateConversionTranslation TemplateConversionRecordTelescope.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Definition template_completed_inductive_translation {cf : checker_flags} (Σ : global_env_ext)
    declarations ind md id : Prop :=
  exists rmd rid,
    (trans_minductive_body ind.(inductive_mind) md = Some rmd /\
     trans_one_ind_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
       (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rid) /\
    template_inductive declarations ind = Some (rmd, rid).

Record template_environment_view {cf : checker_flags} (Σ : global_env_ext) declarations : Prop := {
  template_view_constant : forall kn cb, declared_constant Σ kn cb ->
    template_lookup declarations kn = Some (Ast.Env.ConstantDecl (trans_constant_body cb));
  template_view_eliminable : forall ind md id, declared_inductive Σ ind md id ->
    id.(ind_kelim) <> None -> template_completed_inductive_translation Σ declarations ind md id;
  template_view_constructor : forall ind k md id cd, declared_constructor Σ (ind,k) md id cd ->
    template_completed_inductive_translation Σ declarations ind md id;
  template_view_nonrecord : forall ind md id, declared_inductive Σ ind md id -> eta_record id = false ->
    (match template_inductive declarations ind with
     | Some (_,rid) => template_eta_record rid | None => false end) = false
}.

Definition template_completed_environment_view {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    (wfΣ : wf Σ) declarations
    (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations) :
    template_environment_view Σ declarations.
Proof.
  constructor.
  - intros. eapply template_declared_constant; eassumption.
  - intros ind md id declared permission.
    destruct (template_declared_inductive wfΣ translated declared) as [rmd [rid [[block one] lookup]]].
    exists rmd, rid. exact (conj (conj block one) lookup).
  - intros ind k md id cd declared.
    destruct (template_declared_inductive wfΣ translated (proj1 declared)) as [rmd [rid [[block one] lookup]]].
    exists rmd, rid. exact (conj (conj block one) lookup).
  - intros ind md id declared nonrecord.
    destruct (template_declared_inductive wfΣ translated declared) as [rmd [rid [[block one] lookup]]].
    rw lookup (template_translated_eta_record _ _ _ _ _ _ one). exact nonrecord.
Qed.

Lemma template_typed_case_eliminable {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    (wfΣ : wf Σ) Γ ci p c brs T md id
    (typed : Σ ⨾ Γ ⊢ tCase ci p c brs : T)
    (declared : declared_inductive Σ ci.(ci_ind) md id) : id.(ind_kelim) <> None.
Proof.
  destruct (ComputationalSoundness.annotated_case_parts typed)
    as [ps [md' [id' [actual [returned [scrutinee [side branches]]]]]]].
  destruct (declared_inductive_inj
    (declared_inductive_to_gen (wfΣ := wfΣ) declared)
    (declared_inductive_to_gen (wfΣ := wfΣ) actual)) as [-> ->].
  destruct side. intro absent. rw absent in allowed_elim. discriminate allowed_elim.
Qed.

Class template_split_source_reader {cf : checker_flags} (Σ : global_env_ext) declarations universes
    (backend : template_split_backend declarations universes) : Prop := {
  template_view_inductive_reader : forall Γ ind inst md id,
    declared_inductive Σ ind md id ->
    graph (@template_split_body declarations universes backend)
      (split_local (request_infer Γ (Ast.tInd ind inst)))
      (Some (trans (subst_instance inst id.(ind_type))))
}.

Definition template_completed_source_reader {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    (wfΣ : wf Σ) declarations
    (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations) universes :
    template_split_source_reader Σ declarations universes (template_completed_backend declarations universes).
Proof.
  constructor. intros Γ ind inst md id declared.
  destruct (template_declared_inductive wfΣ translated declared) as [rmd [rid [[block one] lookup]]].
  unfold graph. cbn [template_completed_backend template_reference_backend template_backend_driver template_split_body TemplateSplit.step TemplatePartial.step TemplatePartial.whnf_share TemplatePartial.p_infer_step].
  rw lookup /=. rw (template_translated_inductive_type _ _ _ _ _ _ one) trans_subst_instance.
  constructor.
Qed.
