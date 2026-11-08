(* Distributed under the terms of the MIT license. *)
(** Every typed kernel-positive type is accepted by the raw checker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityReduction
  PCUICTelescopeWf PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.PCUIC Require PCUICConversionBoundary.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateDirectPositivityReduction
  TemplateConversionSimulations TemplateConversionFoundations TemplateConversionEnvironmentModel
  PCUICPositivityTypedReduction PCUICPositivityStaged PCUICPositivityReduce PartialFixpointGraph.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TemplateConversionTranslation TemplateConversionSimulation.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations} (view : template_environment_view Σ declarations)
  (kn : kername) (md : mutual_inductive_body).
Let worker := direct_positivity_body declarations kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)).

Lemma direct_positive_free_arguments Γ args (free : All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args) :
  forallb (template_no_ind_occ kn) (map trans args) = true.
Proof.
  induction free as [|a args [free] rest ih]; cbn; [reflexivity|]. rw no_ind_occ_trans ih Bool.andb_true_r.
  move/andP: free => [_ free]. exact free.
Qed.

Lemma direct_positive_occurrence_complete Γ ind args id
  (count : #|args| = ind_realargs id) (free : All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args)
  (declared : mdecl_at_i kn md id ind) :
  direct_positive_occurrence kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies))
    (trans (tInd ind (abstract_ind_instance md) args)) = true.
Proof.
  cbn [trans]. unfold direct_positive_occurrence.
  rw (AstUtils.decompose_app_mkApps (Ast.tInd ind (abstract_ind_instance md)) _ eq_refl).
  destruct declared as [name found]. cbn [inductive_mind].
  rw name !eqb_refl nth_error_map found. cbn [option_map].
  rw length_map count Nat.eqb_refl. cbn. exact (direct_positive_free_arguments _ _ free).
Qed.

Lemma direct_positive_conclusion_complete i Γ args (free : All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args) :
  direct_positive_conclusion kn (abstract_ind_instance md) i
    (trans (tInd (mkInd kn i) (abstract_ind_instance md) args)) = true.
Proof.
  cbn [trans]. unfold direct_positive_conclusion.
  rw (AstUtils.decompose_app_mkApps (Ast.tInd (mkInd kn i) (abstract_ind_instance md)) _ eq_refl).
  rw !eqb_refl. cbn. exact (direct_positive_free_arguments _ _ free).
Qed.

Lemma direct_positive_step_complete Γ t result (step : positivity_step Σ Γ t result) T
  (typed : typing Σ Γ t T)
  (accepted : graph worker (positive_argument_request (trans result)) true) :
  graph worker (positive_argument_request (trans t)) true.
Proof.
  unfold graph, worker. cbn [direct_positivity_body].
  destruct (template_no_ind_occ kn (trans t)); [constructor|].
  assert (fallback : orec_returns worker
    (if direct_positive_occurrence kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)) (trans t)
     then o_ret true else match direct_positivity_reduct declarations (trans t) with
     | Some next => o_rec (positive_argument_request next) o_ret | None => o_ret false end) true).
  { destruct (direct_positive_occurrence kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)) (trans t)); [constructor|].
    rw (direct_positivity_step_trans wfΣ hInj hNorm view _ _ _ step _ typed).
    eapply returns_call; [exact accepted|constructor]. }
  destruct (trans t) eqn:erased; try (apply orec_returns_graph; exact fallback).
  destruct (template_trans_product_inv _ _ _ _ erased) as [sa [sb [A [B [[shape left] right]]]]].
  exfalso. destruct t; cbn [source_surface_core] in shape; try discriminate shape;
    exact (step_shape _ _ _ _ step).
Qed.

Lemma direct_positive_reduction_complete Γ t result (red : positivity_reduction Σ Γ t result) :
  forall T, typing Σ Γ t T -> graph worker (positive_argument_request (trans result)) true ->
  graph worker (positive_argument_request (trans t)) true.
Proof.
  induction red as [t|t u v reduction red ih]; intros T typed accepted; [exact accepted|].
  eapply direct_positive_step_complete; [exact reduction|exact typed|].
  exact (ih _ (positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ reduction _ typed).1 accepted).
Qed.

Theorem direct_positive_argument_complete Γ t (positive : positive_cstr_arg Σ kn md Γ t) :
  forall T, typing Σ Γ t T -> graph worker (positive_argument_request (trans t)) true.
Proof.
  induction positive as
    [Γ ty free|Γ l ind idecl count free declared|Γ na s b ty ty' T positive ih|
     Γ na sa sb ty ty' free positive ih|Γ ty ty' reduction positive ih|Γ s s' ty positive ih];
    intros result_type typed.
  - unfold graph, worker. cbn [direct_positivity_body].
    move/andP: free => [_ absent]. rw no_ind_occ_trans absent. constructor.
  - unfold graph, worker. cbn [direct_positivity_body].
    destruct (template_no_ind_occ kn (trans (tInd ind (abstract_ind_instance md) l))); [constructor|].
    pose proof (direct_positive_occurrence_complete Γ ind l idecl count free declared) as occurs.
    cbn [trans] in occurs |- *. destruct l; cbn in occurs |- *;
      rw occurs; constructor.
  - pose proof (ih _ (positivity_step_typing wfΣ hInj hHeads hNorm _ _ _
      (pos_zeta Σ Γ na s b ty ty' T) _ typed).1) as accepted.
    unfold graph, worker. cbn [direct_positivity_body].
    destruct (template_no_ind_occ kn (trans (tLetIn na s b ty ty' T))); [constructor|].
    cbn [trans]. rw -(trans_subst ty' [b] 0).
    apply orec_returns_graph. eapply returns_call; [exact accepted|constructor].
  - pose proof (ih _ (inversion_Prod_codom typed)) as accepted.
    unfold graph, worker. cbn [direct_positivity_body trans template_no_ind_occ].
    move/andP: free => [_ absent]. rw no_ind_occ_trans absent.
    destruct (template_no_ind_occ kn (trans ty')); [constructor|].
    apply orec_returns_graph. eapply returns_call; [exact accepted|constructor].
  - eapply direct_positive_reduction_complete; [exact reduction|exact typed|].
    exact (ih _ (positivity_reduction_typing wfΣ hInj hHeads hNorm _ _ _ reduction _ typed)).
  - cbn [trans]. exact (ih _ (PCUICConversionBoundary.inversion_tUp typed).1).
Qed.

Theorem direct_positive_constructor_complete i Γ t (positive : positive_cstr Σ kn md i Γ t) :
  forall T, typing Σ Γ t T -> graph worker (positive_constructor_request i (trans t)) true.
Proof.
  induction positive as [Γ l free|Γ na s b ty ty' T positive ih|Γ na sa sb ty ty' argument positive ih]; intros result_type typed.
  - unfold graph, worker. cbn [direct_positivity_body].
    pose proof (direct_positive_conclusion_complete i Γ l free) as conclusion.
    cbn [trans] in conclusion |- *. destruct l; cbn in conclusion |- *; rw conclusion; constructor.
  - pose proof (ih _ (positivity_step_typing wfΣ hInj hHeads hNorm _ _ _
      (pos_zeta Σ Γ na s b ty ty' T) _ typed).1) as accepted.
    unfold graph, worker. cbn [direct_positivity_body trans]. rw -(trans_subst ty' [b] 0).
    apply orec_returns_graph. eapply returns_call; [exact accepted|constructor].
  - pose proof (direct_positive_argument_complete _ _ argument _ (unlift_TypUniv (annotated_prod_decl typed))) as domain.
    pose proof (ih _ (inversion_Prod_codom typed)) as codomain.
    unfold graph, worker. cbn [direct_positivity_body trans].
    apply orec_returns_graph. eapply returns_call; [exact domain|].
    eapply returns_call; [exact codomain|constructor].
Qed.
End Completeness.
