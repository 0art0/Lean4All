(* Distributed under the terms of the MIT license. *)
(** Projection type reading from translated declaration metadata. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCases PCUICEquality
  PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICCtxInst PCUICWfUniverses
  PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedCumulTyping
  PCUICAnnotatedProjection PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity
  PCUICComputationalNormalSound PCUICUnivSubstitutionConv.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionEnvironment TemplateConversionInferenceSoundness TemplateMetadataCompleteness
  TemplateProjectionCompleteness TemplateAnnotationSearch.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma template_translated_projections kn count npars inst id raw :
  trans_one_ind_body kn count npars inst id = Some raw ->
  raw.(Ast.Env.ind_projs) = map trans_projection_body id.(ind_projs).
Proof.
  unfold trans_one_ind_body. destruct id.(ind_kelim); [|discriminate].
  intros computed. inversion computed. reflexivity.
Qed.

Section SourceTyping.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

(** The inferred instance and parameters may differ from the node's caches.
    Projection congruence transports the original subject to the read type. *)
Lemma template_projection_retyping {Γ p u pars s c T md id cd pd v args}
  (typed : typing Σ Γ (tProj p u pars s c) T)
  (declared : declared_projection Σ p md id cd pd)
  (exposed : typing Σ Γ c (tInd p.(proj_ind) v args)) :
  (#|args| = md.(ind_npars)) *
  typing Σ Γ (tProj p u pars s c) (subst0 (c :: List.rev args) pd.(proj_type)@[v]).
Proof.
  destruct (annotated_projection_inversion typed)
    as [md' [id' [cd' [pd' [declared' [cu [old [count [walk [sorted [sorts rest]]]]]]]]]]].
  destruct (annotated_projection_unique (wfΣ := wfΣ) declared declared')
    as [-> [-> [-> ->]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) old) as [sold old_head].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) exposed) as [snew new_head].
  pose proof (heads := ComputationalSoundness.chain_comparison_at_sort wfΣ
    (typing_unique wfΣ Γ c _ _ old exposed) old_head).
  destruct (property1_ind_injective hInj _ _ _ _ _ _ _ _ _ old_head new_head heads)
    as [md0 [id0 [declared0 [old_instance [new_instance [instances arguments]]]]]].
  assert (same : md0 = md' /\ id0 = id').
  { exact (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) (proj1 (proj1 declared')))
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)). }
  destruct same as [-> ->].
  pose proof (sizes := All2_length (cumul_ctx_inst_All2 arguments)).
  assert (count' : #|args| = md'.(ind_npars)) by lia.
  pose proof (new_walk := TemplateAnnotationSearch.typed_inductive_arguments wfΣ
    (proj1 (proj1 declared')) new_head).
  rw (projection_parameter_telescope wfΣ declared' v) in new_walk.
  rw (projection_parameter_telescope wfΣ declared' u) in arguments.
  pose proof (new_sorted := declared_projection_sorting (wfΣ := wfΣ) declared' exposed count' new_walk).
  assert (sorts' : compare_sort Σ Conv s pd'.(proj_sort)@[v]).
  { eapply compare_sort_trans; [symmetry; exact sorts|].
    apply (compare_sort_substu _ Conv). exact instances. }
  assert (compared : cumulSpec0 typing Σ Γ Conv
    (tProj p u pars s c) (tProj p v args pd'.(proj_sort)@[v] c)
    (subst0 (c :: List.rev pars) pd'.(proj_type)@[u])).
  { eapply cumul_Proj; try eassumption.
    - exact (typing_wf_sort wfΣ new_sorted).
    - exact (cumul_Refl typing Σ Γ Conv c _ old). }
  pose proof (right_old := (cumul_typing wfΣ _ Conv _ _ _ compared).2).
  pose proof (right_new := declared_projection_typing (wfΣ := wfΣ) declared' exposed count' new_walk).
  split; [exact count'|].
  eapply typing_along_cumul_path.
  - exact (typing_unique_path wfΣ _ _ _ _ right_old right_new).
  - eapply template_source_head_typing; [exact wfΣ|exact typed|].
    now econstructor.
Qed.
End SourceTyping.

Section ProjectionReader.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (universes : template_universe_comparison).

Lemma template_infer_trans_projection n {Γ p u pars s c C md id cd pd v args}
  (declared : declared_projection Σ p md id cd pd)
  (count : #|args| = md.(ind_npars))
  (read : template_infer declarations universes n (trans_local Γ) (trans c) = Some (trans C))
  (exposed : template_whnf declarations universes n (trans_local Γ) (trans C) =
    Some (trans (tInd p.(proj_ind) v args))) :
  template_infer declarations universes (S n) (trans_local Γ) (trans (tProj p u pars s c)) =
    Some (trans (subst0 (c :: List.rev args) pd.(proj_type)@[v])).
Proof.
  destruct (template_declared_inductive wfΣ translated (proj1 (proj1 declared)))
    as [rawmd [rawid [[block body] lookup]]].
  rw template_infer_next /template_infer_step /= read exposed.
  change ((let '(head,arguments) := AstUtils.decompose_app
      (Ast.mkApps (Ast.tInd p.(proj_ind) v) (map trans args)) in
    match head with
    | Ast.tInd ind inst => if eqb ind p.(proj_ind) then
        match template_inductive declarations ind with
        | Some (md,id) => match nth_error id.(Ast.Env.ind_projs) p.(proj_arg) with
          | Some pd => Some (template_projection_type inst pd (trans c) (firstn p.(proj_npars) arguments))
          | None => None end
        | None => None end
      else None
    | _ => None end) = Some (trans (subst0 (c :: List.rev args) pd.(proj_type)@[v]))).
  rw (AstUtils.decompose_app_mkApps (Ast.tInd p.(proj_ind) v) _ eq_refl).
  rw ReflectEq.eqb_refl lookup (template_translated_projections _ _ _ _ _ _ body).
  rw nth_error_map (proj1 (proj2 declared)) /=.
  rw firstn_map -(proj2 (proj2 declared)) -count firstn_all.
  unfold template_projection_type. cbn [trans_projection_body].
  rw -trans_subst_instance trans_subst /= map_rev. reflexivity.
Qed.

Theorem template_projection_reader_complete (hInj : Property1 Σ)
  {Γ p u pars s c T md id cd pd C v args}
  (typed : typing Σ Γ (tProj p u pars s c) T)
  (declared : declared_projection Σ p md id cd pd)
  (scrutinee : typing Σ Γ c (tInd p.(proj_ind) v args)) :
  eventually (fun fuel => template_infer declarations universes fuel
    (trans_local Γ) (trans c) = Some (trans C)) ->
  eventually (fun fuel => template_whnf declarations universes fuel
    (trans_local Γ) (trans C) = Some (trans (tInd p.(proj_ind) v args))) ->
  template_reader_complete Σ declarations universes Γ (tProj p u pars s c).
Proof.
  intros read exposed.
  destruct (template_projection_retyping wfΣ hInj typed declared scrutinee) as [count retyped].
  exists (subst0 (c :: List.rev args) pd.(proj_type)@[v]). split; [exact retyped|].
  destruct (eventually_pair _ _ read exposed) as [bound ready].
  exists (S bound). intros [|fuel] enough; [lia|].
  destruct (ready fuel ltac:(lia)) as [read_c exposed_C].
  exact (template_infer_trans_projection fuel declared count read_c exposed_C).
Qed.
End ProjectionReader.
