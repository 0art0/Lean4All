(* Distributed under the terms of the MIT license. *)
(** * Direct checking of projections

    Infer the scrutinee before exposing its type. Declaration lookup and
    structural substitution then suffice: typing of the exposed inductive
    already certifies its universe instance and parameter arguments. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Reflect.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity
  PCUICNormalCertificate PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations
  TemplateConversionSimulations TemplateConversionAgreements TemplateProjectionCompleteness
  TemplateAnnotationSearch TemplateDirectCheck TemplateDirectCheckHeads.
From MetaRocq.SafeChecker Require Import TemplateDirectConversionModel TemplateConversionEnvironmentModel TemplateConversionTwoContexts.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.

Definition direct_projection_decl declarations p : option Ast.Env.projection_body :=
  match template_inductive declarations p.(proj_ind) with
  | Some (md, id) =>
      if Nat.eqb md.(Ast.Env.ind_npars) p.(proj_npars) then
        match nth_error id.(Ast.Env.ind_ctors) 0 with
        | Some _ => nth_error id.(Ast.Env.ind_projs) p.(proj_arg)
        | None => None
        end
      else None
  | None => None
  end.

Definition direct_projection_result declarations p c H : option Ast.term :=
  let '(head, args) := AstUtils.decompose_app H in
  match head with
  | Ast.tInd ind inst =>
      if eqb ind p.(proj_ind) && Nat.eqb #|args| p.(proj_npars) then
        option_map (fun pd => template_projection_type inst pd c args)
          (direct_projection_decl declarations p)
      else None
  | _ => None
  end.

Definition direct_projection declarations universes
    `{backend : template_split_backend declarations universes} Γ p c inferred : partial (option Ast.term) :=
  direct_bind inferred (fun A =>
    direct_bind (direct_head declarations universes Γ A) (fun H =>
      p_ret (direct_projection_result declarations p c H))).

Section Lookup.
Context {cf : checker_flags} {Σ : global_env_ext} {declarations}
  `{signatures : direct_signature_backend declarations}
  (translated : direct_environment_contract Σ declarations signatures).

Lemma direct_projection_lookup p rawpd :
  direct_projection_decl declarations p = Some rawpd ->
  ∑ md id cd pd, declared_projection Σ p md id cd pd * (trans_projection_body pd = rawpd).
Proof.
  unfold direct_projection_decl.
  destruct (template_inductive declarations p.(proj_ind)) as [[rmd rid]|] eqn:lookup;
    [|discriminate].
  destruct (direct_inductive_lookup translated _ _ _ lookup) as [md [id [[declared block] body]]].
  rw (template_translated_npars _ _ _ block).
  destruct (Nat.eqb md.(ind_npars) p.(proj_npars)) eqn:count; [|discriminate].
  apply Nat.eqb_eq in count.
  rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map.
  destruct (nth_error id.(ind_ctors) 0) as [cd|] eqn:constructor; [|discriminate].
  cbn [option_map].
  rw (template_translated_projections _ _ _ _ _ _ body) nth_error_map.
  destruct (nth_error id.(ind_projs) p.(proj_arg)) as [pd|] eqn:field; [|discriminate].
  cbn [option_map]. intro same. injection same as <-.
  exists md, id, cd, pd. split; [|reflexivity].
  split; [now split|now split].
Qed.
End Lookup.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signatures : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signatures)
  (conversion : direct_conversion_contract Σ declarations backend).
Local Abbreviation universes := (template_universes Σ).

Lemma direct_projection_decl_complete p md id cd pd
    (declared : declared_projection Σ p md id cd pd) :
  direct_projection_decl declarations p = Some (trans_projection_body pd).
Proof.
  destruct (template_view_constructor _ _
    (@direct_environment_view cf Σ declarations signatures translated) _ _ _ _ _ (proj1 declared))
    as [rmd [rid [[block body] lookup]]].
  unfold direct_projection_decl. rw lookup (template_translated_npars _ _ _ block)
    (proj2 (proj2 declared)) Nat.eqb_refl.
  rw (template_translated_inductive_constructors _ _ _ _ _ _ body)
    nth_error_map (proj2 (proj1 declared)). cbn [option_map].
  rw (template_translated_projections _ _ _ _ _ _ body) nth_error_map (proj1 (proj2 declared)).
  reflexivity.
Qed.

Lemma direct_projection_type_trans u pd c pars :
  template_projection_type u (trans_projection_body pd) (trans c) (map trans pars) =
    trans (subst0 (c :: List.rev pars) pd.(proj_type)@[u]).
Proof.
  unfold template_projection_type. rw trans_subst trans_subst_instance.
  cbn [map trans_projection_body]. now rw map_rev.
Qed.

Lemma direct_projection_result_complete p md id cd pd c u pars
    (declared : declared_projection Σ p md id cd pd)
    (count : #|pars| = md.(ind_npars)) :
  direct_projection_result declarations p (trans c) (trans (tInd p.(proj_ind) u pars)) =
    Some (trans (subst0 (c :: List.rev pars) pd.(proj_type)@[u])).
Proof.
  assert (decomposed : AstUtils.decompose_app (trans (tInd p.(proj_ind) u pars)) =
    (Ast.tInd p.(proj_ind) u, map trans pars)).
  { destruct pars; reflexivity. }
  unfold direct_projection_result. rw decomposed eqb_refl length_map count
    (proj2 (proj2 declared)) Nat.eqb_refl. cbn [andb].
  rw (direct_projection_decl_complete _ _ _ _ _ declared). cbn [option_map].
  now rw direct_projection_type_trans.
Qed.

Lemma direct_projection_result_sound Γ p c H s A
    (typed : typing Σ Γ c H) (sorted : typing Σ Γ H (tSort s))
    (computed : direct_projection_result declarations p (trans c) (trans H) = Some A) :
  direct_inference_spec (Σ := Σ) Γ (Ast.tProj p (trans c)) (Some A).
Proof.
  unfold direct_projection_result in computed.
  destruct (AstUtils.decompose_app (trans H)) as [head args] eqn:decomposed.
  destruct head; try discriminate.
  destruct (eqb ind p.(proj_ind) && Nat.eqb #|args| p.(proj_npars)) eqn:accepted;
    [|discriminate].
  move/andP: accepted=> [same count].
  apply eqb_eq in same. subst ind. apply Nat.eqb_eq in count.
  destruct (direct_projection_decl declarations p) as [rawpd|] eqn:lookup; [|discriminate].
  cbn [option_map] in computed. injection computed as <-.
  destruct (direct_projection_lookup translated _ _ lookup) as [md [id [cd [pd [declared <-]]]]].
  destruct (template_trans_inductive_typed wfΣ hInj hNorm typed sorted decomposed)
    as [pars [s' [[<- typedI] sortedI]]].
  rw length_map -(proj2 (proj2 declared)) in count.
  pose proof (parameters := typed_inductive_arguments wfΣ (proj1 (proj1 declared)) sortedI).
  rw (projection_parameter_telescope wfΣ declared u) in parameters.
  apply sq. exists (tProj p u pars pd.(proj_sort)@[u] c),
    (subst0 (c :: List.rev pars) pd.(proj_type)@[u]).
  split; [split; [|reflexivity]|].
  - exact (declared_projection_typing (wfΣ := wfΣ) declared typedI count parameters).
  - symmetry. apply direct_projection_type_trans.
Qed.

Lemma direct_projection_correct Γ p rawc inferred
    (correct : direct_inference_correct (Σ := Σ) Γ rawc inferred) :
  direct_inference_correct (Σ := Σ) Γ (Ast.tProj p rawc)
    (direct_projection declarations universes (trans_local Γ) p rawc inferred).
Proof.
  destruct correct as [[A|] [computed sound]].
  - destruct sound as [[c [T [[typed erased] type_erased]]]]. subst rawc A.
    destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s sorted].
    destruct (direct_head_total wfΣ hInj hNorm hComparison translated conversion _ _ _ sorted)
      as [H [exposed [[typedH converted]]]].
    exists (direct_projection_result declarations p (trans c) (trans H)). split.
    + unfold direct_projection. eapply direct_bind_some; [exact computed|].
      eapply direct_bind_some; [exact exposed|apply hasdef_ret].
    + destruct (direct_projection_result declarations p (trans c) (trans H)) eqn:result;
        [|exact I].
      eapply direct_projection_result_sound; [|exact typedH|exact result].
      eapply type_Conv; eassumption.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.
End Correctness.
