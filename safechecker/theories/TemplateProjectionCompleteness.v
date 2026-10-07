(* Distributed under the terms of the MIT license. *)
(** * Completeness of projection annotation recovery *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCases PCUICEquality
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection
  PCUICWfUniverses PCUICCtxInst PCUICConversionBoundary PCUICGlobalEnv PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComplete PCUICAlphaCase PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateBidirectional
  TemplateAnnotationSearch TemplateAnnotationCompleteness TemplateMetadataCompleteness
  TemplateElaborationCompleteness TemplateCaseCompleteness.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.Template Require Ast.
From Stdlib Require Import ssreflect ssrbool Logic.Eqdep_dec.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section ProjectionCompleteness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hApp : CertifiedNeutralAppComparison Σ) (normalize : normalization_function (Σ := Σ))
  (conversion_budget head_fuel : nat)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).
Local Abbreviation uniform :=
  (uniform_reconstruction wfΣ hInj hNorm hApp normalize conversion_budget head_fuel guards).

(** Records with projections have no indices: their saturated inductive
    telescope consists precisely of their parameters. *)
Lemma projection_parameter_telescope {p md id cd pd}
    (declared : declared_projection Σ p md id cd pd) u :
  ind_telescope md id u = subst_instance u md.(ind_params).
Proof.
  destruct (on_declared_projection declared) as [[_ _] [[[_ projections] _] _]].
  pose proof (empty := on_projs_noidx _ _ _ _ _ _ projections).
  apply length_zero_iff_nil in empty. unfold ind_telescope. now rw empty.
Qed.

(** The executable checker retains the scrutinee's inferred parameters and
    instance; projection congruence compares them with the source annotations. *)
Theorem uniform_reconstruction_Proj Γ (hwΓ : wf_local Σ Γ) p rawc c u args s md id cd pd
    (declared : declared_projection Σ p md id cd pd)
    (instance : consistent_instance_ext Σ md.(ind_universes) u)
    (hc : typing Σ Γ c (tInd p.(proj_ind) u args))
    (length : #|args| = md.(ind_npars))
    (hT : typing Σ Γ (subst0 (c :: List.rev args) pd.(proj_type)@[u]) (tSort s))
    (sorts : compare_sort Σ Conv pd.(proj_sort)@[u] s)
    (complete : uniform Γ rawc c (tInd p.(proj_ind) u args)) :
  uniform Γ (Ast.tProj p rawc) (tProj p u args s c)
    (subst0 (c :: List.rev args) pd.(proj_type)@[u]).
Proof.
  destruct complete as [bound ready]. exists (S bound).
  intros fuel enough Γ' contexts hwΓ'. destruct fuel as [|fuel]; [lia|].
  pose proof (hcΓ' := context_conversion_typing (wfΣ := wfΣ) contexts hwΓ' hc).
  pose proof (hTΓ' := context_conversion_typing (wfΣ := wfΣ) contexts hwΓ' hT).
  destruct (ready fuel ltac:(lia) Γ' contexts hwΓ') as [scrutinee [found compared]].
  pose proof (lookup := declared_projection_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared).
  apply declared_projection_lookup_gen in lookup.
  change (lookup_projection Σ p = Some (md, id, cd, pd)) in lookup.
  pose proof (npars := proj2 (proj2 declared)).
  unfold inference_agreement. cbn [infer_template]. unfold infer_projection.
  eapply from_some_complete; [exact lookup|]. intro lookup_certificate.
  cbn -[Nat.eq_dec instance_dec check_argument_certificates].
  match goal with
  | |- context [match ?test with left _ => _ | right _ => _ end] =>
    destruct test as [nparsChecked|invalid]; [|contradiction]
  end.
  rw found. destruct scrutinee as [c' [I [hc' readc]]]. cbn in compared |- *.
  pose proof (head_agreement := reconstructed_inductive_head wfΣ hInj normalize head_fuel
    (existT _ c' (existT _ I (hc', readc))) compared).
  destruct (certified_type_head wfΣ normalize head_fuel hc') as [head red] eqn:head_found.
  cbn in head_agreement. rw head_found in head_agreement. cbn in head_agreement.
  destruct head_agreement as [u' [args' [md0 [id0 [head_equal [declared0 [cu0 [cu0' [instances arguments]]]]]]]]].
  assert (declarations : md0 = md /\ id0 = id).
  { exact (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) (proj1 (proj1 declared)))
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)). }
  destruct declarations as [-> ->]. subst head. cbn -[Classes.eq_dec].
  destruct (Classes.eq_dec p.(proj_ind) p.(proj_ind)) as [same|different]; [|contradiction].
  assert (identity : same = eq_refl) by (apply UIP_dec; exact Classes.eq_dec).
  subst same. cbn -[instance_dec check_argument_certificates].
  destruct (instance_dec (Σ := Σ) md.(ind_universes) u') as [valid|invalid]; [|contradiction].
  assert (length' : #|args'| = md.(ind_npars)).
  { pose proof (sizes := All2_length (cumul_ctx_inst_All2 arguments)). lia. }
  destruct (Nat.eq_dec #|args'| md.(ind_npars)) as [count|invalid]; [|contradiction].
  match goal with |- context [annotated_typing_boundary ?typedHead] =>
    destruct (annotated_typing_boundary typedHead) as [headSort headTyped]
  end.
  cbn -[check_argument_certificates].
  match goal with
  | |- context [check_argument_certificates _ _ _ _ _ _ _ _ _ _ ?tel ?hwTel _ ?known] =>
    pose proof (typedArguments := TemplateAnnotationSearch.typed_inductive_arguments wfΣ (proj1 (proj1 declared)) headTyped);
    rw (projection_parameter_telescope declared u') in typedArguments;
    destruct (check_argument_certificates_complete wfΣ hInj hNorm hApp normalize conversion_budget
      head_fuel Γ' hwΓ' tel args' typedArguments #|tel| ltac:(reflexivity) hwTel known)
      as [checkedArguments accepted]
  end.
  rw List.length_rev in accepted. rw accepted.
  assert (newScrutinee : typing Σ Γ' c' (tInd p.(proj_ind) u' args'))
    by exact (transport_reduced_type wfΣ hInj hc' red).
  pose proof (newType := declared_projection_sorting (wfΣ := wfΣ) declared newScrutinee length' checkedArguments).
  assert (annotationSorts : compare_sort Σ Conv s pd.(proj_sort)@[u']).
  { eapply compare_sort_trans; [symmetry; exact sorts|].
    apply (compare_sort_substu _ Conv). exact instances. }
  rw (projection_parameter_telescope declared u) in arguments.
  eexists. split; [reflexivity|].
  eapply cumul_Proj; try eassumption.
  exact (typing_wf_sort wfΣ newType).
Qed.
End ProjectionCompleteness.
