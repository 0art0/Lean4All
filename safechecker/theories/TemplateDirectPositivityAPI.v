(* Distributed under the terms of the MIT license. *)
(** Total positivity checking, with source witnesses confined to proofs. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPositivityReduction.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateDirectPositivityTotal
  TemplateDirectPositivityCorrectness TemplateDirectPositivityCompleteness
  TemplateConversionEnvironmentModel PCUICPositivityStaged PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section TypedAPI.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations} (view : template_environment_view Σ declarations)
  (kn : kername) (md : mutual_inductive_body).

Theorem check_template_direct_positive_argument_spec Γ t T
  (typed : typing Σ Γ t T) certificate :
  check_template_direct_positivity declarations kn (abstract_ind_instance md)
    (map ind_realargs md.(ind_bodies)) None (trans t) certificate = true <->
  ∥ positive_cstr_arg Σ kn md Γ t ∥.
Proof.
  pose proof (execution := check_template_direct_positivity_graph declarations kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)) None (trans t) certificate).
  split.
  - intro accepted. rw accepted in execution.
    exact (direct_positive_argument_sound wfΣ hInj hHeads hNorm view kn md _ _ _ typed execution).
  - intros [positive].
    exact (graph_functional _ _ _ _ execution
      (direct_positive_argument_complete wfΣ hInj hHeads hNorm view kn md _ _ positive _ typed)).
Qed.

Theorem check_template_direct_positive_constructor_spec i Γ t T
  (typed : typing Σ Γ t T) (shaped : constructor_spine_shaped t) certificate :
  check_template_direct_positivity declarations kn (abstract_ind_instance md)
    (map ind_realargs md.(ind_bodies)) (Some i) (trans t) certificate = true <->
  ∥ positive_cstr Σ kn md i Γ t ∥.
Proof.
  pose proof (execution := check_template_direct_positivity_graph declarations kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)) (Some i) (trans t) certificate).
  split.
  - intro accepted. rw accepted in execution.
    exact (direct_positive_constructor_sound wfΣ hInj hHeads hNorm view kn md _ _ _ _ typed shaped execution).
  - intros [positive].
    exact (graph_functional _ _ _ _ execution
      (direct_positive_constructor_complete wfΣ hInj hHeads hNorm view kn md _ _ _ positive _ typed)).
Qed.

(** In a staged block, typing is retained in the arities environment; the
    resulting positivity judgment uses the completed declaration prefix. *)
Corollary check_template_direct_positive_constructor_prefix (prefix : global_env_ext)
  (reflects : positivity_environment_prefix prefix Σ) i Γ t T
  (typed : typing Σ Γ t T) (shaped : constructor_spine_shaped t) certificate :
  check_template_direct_positivity declarations kn (abstract_ind_instance md)
    (map ind_realargs md.(ind_bodies)) (Some i) (trans t) certificate = true ->
  ∥ positive_cstr prefix kn md i Γ t ∥.
Proof.
  intro accepted.
  destruct (proj1 (check_template_direct_positive_constructor_spec _ _ _ _ typed shaped certificate) accepted) as [positive].
  apply sq. exact (positive_constructor_prefix wfΣ reflects hInj hHeads hNorm _ _ _ _ _ positive _ typed).
Qed.
End TypedAPI.
