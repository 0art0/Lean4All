(* Distributed under the terms of the MIT license. *)
(** Case readers retain the indices exposed by inference. These need not
    be syntactically equal to the annotations of the original source. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCases
  PCUICAnnotatedTypingBoundary PCUICConversionBoundary PCUICWeakeningEnvTyp
  PCUICGlobalEnv PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionChain
  PCUICAnnotatedCumulTyping PCUICCtxInst PCUICEquality.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICComputationalNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion
  TemplateConversionCase TemplateConversionEnvironment TemplateConversionInferenceSoundness TemplateCaseCompleteness
  TemplateAnnotationSearch TemplateMetadataCompleteness TemplateElaborationCompleteness.
From MetaRocq.Template Require AstUtils.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition template_case_with_indices (p : predicate term) indices : predicate term :=
  {| pparams := p.(pparams); pindices := indices; psort := p.(psort);
     puinst := p.(puinst); pcontext := p.(pcontext); preturn := p.(preturn) |}.

Lemma template_case_with_indices_erasure ci p c brs indices :
  trans (tCase ci (template_case_with_indices p indices) c brs) =
  trans (tCase ci p c brs).
Proof. reflexivity. Qed.

Section IndexTransport.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** The new telescope walk follows from the independently typed exposed
    head. The old walk and the old equality of cached indices are unused. *)
Lemma template_case_side_exposed_indices {Γ ci p ps md id old indices s}
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id old
    (case_predicate_context ci.(ci_ind) md id p))
  (scrutinee : typing Σ Γ (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices))
    (tSort s)) :
  case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci
    (template_case_with_indices p indices) ps md id indices
    (case_predicate_context ci.(ci_ind) md id (template_case_with_indices p indices)).
Proof.
  destruct side. constructor; try assumption; try reflexivity.
  exact (TemplateAnnotationSearch.typed_inductive_arguments wfΣ declared scrutinee).
Qed.

Lemma template_case_branches_exposed_indices {Γ ci p ps md id brs} indices
  (branches : case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id
    (case_motive (case_predicate_context ci.(ci_ind) md id p) p) brs) :
  case_branch_typing (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci
    (template_case_with_indices p indices) ps md id
    (case_motive (case_predicate_context ci.(ci_ind) md id (template_case_with_indices p indices))
      (template_case_with_indices p indices)) brs.
Proof. destruct branches. constructor; assumption. Qed.
End IndexTransport.

(** The comparison telescope is instantiated with the left arguments.
    Replacing a prefix of the right arguments by the corresponding left
    arguments therefore preserves its comparison certificates. *)
Lemma template_cumul_arguments_keep_prefix {cf : checker_flags} {Σ : global_env_ext}
  {Γ args args' tel}
  (compared : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args' tel) count :
  cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args
    (firstn count args ++ skipn count args') tel.
Proof.
  induction compared as [|na sd A a b args args' tel related tail ih|
    na sd b A args args' tel tail ih] in count |- *.
  - destruct count; constructor.
  - destruct count; [constructor; assumption|].
    cbn [firstn skipn app]. constructor; [|exact (ih count)].
    exact (cumul_Refl typing Σ Γ Conv a A related.2.1, (related.2.1, related.2.1)).
  - constructor. exact (ih count).
Qed.

Section ExposedScrutinee.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

(** The inferred instance and parameters may differ from the source caches.
    Keep the source prefix, retaining only the newly exposed indices. *)
Lemma template_case_scrutinee_exposed_head {Γ ci p c old_indices ps md id inst args}
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p ps md id old_indices
    (case_predicate_context ci.(ci_ind) md id p))
  (old : typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ old_indices)))
  (exposed : typing Σ Γ c (tInd ci.(ci_ind) inst args)) :
  typing Σ Γ c
    (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ skipn ci.(ci_npar) args)).
Proof.
  destruct (annotated_typing_boundary (wfΣ := wfΣ) old) as [sold old_head].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) exposed) as [snew new_head].
  pose proof (heads := ComputationalSoundness.chain_comparison_at_sort wfΣ
    (typing_unique wfΣ Γ c _ _ old exposed) old_head).
  destruct (property1_ind_injective hInj _ _ _ _ _ _ _ _ _ old_head new_head heads)
    as [md0 [id0 [declared0 [cu [cu' [instances arguments]]]]]].
  assert (same : md0 = md /\ id0 = id).
  { exact (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)). }
  destruct same as [-> ->].
  assert (typed_arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
    (p.(pparams) ++ old_indices) args (List.rev (ind_telescope md id p.(puinst)))).
  { eapply cumul_ctx_inst_impl; [exact arguments|]. intros a b A compared.
    exact (compared, cumul_typing wfΣ _ Conv _ _ _ compared). }
  pose proof (mixed := template_cumul_arguments_keep_prefix typed_arguments ci.(ci_npar)).
  assert (count : #|p.(pparams)| = ci.(ci_npar)).
  { destruct side. exact (eq_trans (proj1 wf_pred) eq_npars). }
  rw -count (firstn_app_left _ _ _ eq_refl) in mixed.
  rw count in mixed.
  pose proof (telescope := conv_boundary_ind_telescope (wfΣ := wfΣ)
    (typing_wf_local old) declared cu).
  pose proof (walk := (cumul_ctx_inst_subslet (wfΣ := wfΣ) telescope.1 mixed).1).
  eapply type_Cumul; [exact old| |].
  - apply type_Ind with (mdecl := md) (idecl := id); try assumption.
    exact (typing_wf_local old).
  - eapply cumul_Ind; try eassumption.
    + exact (typing_wf_local old).
    + apply cmp_universe_instance_refl. intro z. reflexivity.
    + eapply cumul_ctx_inst_impl; [exact mixed|]. intros a b A compared. exact compared.1.
Qed.
End ExposedScrutinee.

Section CaseReaderTransport.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ).

(** Changing only the erased index cache preserves every assigned type.
    Inductive injectivity and motive congruence supply the transport. *)
Lemma template_case_retyping_exposed_indices {Γ ci p c brs T md id R indices}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (scrutinee : typing Σ Γ c (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ indices)))
  (retyped : typing Σ Γ (tCase ci (template_case_with_indices p indices) c brs) R) :
  typing Σ Γ (tCase ci p c brs) R.
Proof.
  destruct (ComputationalSoundness.annotated_case_parts typed)
    as [ps [md' [id' [declared' [returned [old [side branches]]]]]]].
  assert (same : md' = md /\ id' = id).
  { exact (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared')). }
  destruct same as [-> ->].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) scrutinee) as [s head].
  pose proof (new_side := template_case_side_exposed_indices wfΣ declared side head).
  pose proof (new_branches := template_case_branches_exposed_indices indices branches).
  pose proof (sorted := case_type_sorting (wfΣ := wfΣ)
    (p := template_case_with_indices p indices) declared returned new_side scrutinee).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) old) as [sold old_head].
  pose proof (heads := ComputationalSoundness.chain_comparison_at_sort wfΣ
    (typing_unique wfΣ Γ c _ _ old scrutinee) old_head).
  destruct (property1_ind_injective hInj _ _ _ _ _ _ _ _ _ old_head head heads)
    as [md0 [id0 [declared0 [cu [cu' [instances arguments]]]]]].
  assert (same : md0 = md /\ id0 = id).
  { exact (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)). }
  destruct same as [-> ->].
  assert (typed_arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
    (p.(pparams) ++ p.(pindices)) (p.(pparams) ++ indices)
    (List.rev (ind_telescope md id p.(puinst)))).
  { eapply cumul_ctx_inst_impl; [exact arguments|]. intros a b A compared.
    exact (compared, cumul_typing wfΣ _ Conv _ _ _ compared). }
  assert (same_sort : p.(psort) = ps) by (destruct side; assumption).
  subst ps.
  assert (shape : wf_predicate md id p) by (destruct side; assumption).
  assert (cache : eq_context_upto_names p.(pcontext) (ind_predicate_context ci.(ci_ind) md id))
    by (destruct side; assumption).
  pose proof (conversion := reconstructed_motive_spine_conversion wfΣ hInj hNorm
    (p' := template_case_with_indices p indices)
    declared shape shape cu cu' cache cache
    returned returned old scrutinee instances typed_arguments
    (cumul_Refl typing Σ Γ Conv c _ old)
    (cumul_ctx_pb_refl (typing_wf_local returned))
    (cumul_Refl typing Σ _ Conv p.(preturn) _ returned)).
  pose proof (old_sorted := case_type_sorting (wfΣ := wfΣ) declared returned side old).
  pose proof (old_typed := type_Case Σ Γ ci p c brs p.(pindices) p.(psort) md id
    declared returned old side branches old_sorted).
  pose proof (new_typed := type_Case Σ Γ ci (template_case_with_indices p indices) c brs
    indices p.(psort) md id declared returned scrutinee new_side new_branches sorted).
  eapply typing_along_cumul_path.
  - exact (typing_unique_path wfΣ _ _ _ _ new_typed retyped).
  - eapply type_Cumul; [exact old_typed| |exact conversion].
    exact (cumul_typing wfΣ _ Conv _ _ _ conversion).2.
Qed.
End CaseReaderTransport.

Section ExposedMotive.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ).

(** The computed motive is convertible to the original case result, even
    when the exposed type uses different instance and parameter annotations. *)
Theorem template_case_motive_from_exposed_head {Γ ci p c brs T md id inst args rawmd rawid}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (scrutinee : typing Σ Γ c (tInd ci.(ci_ind) inst args))
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
    (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid) :
  {R : term &
    (template_motive_apply rawmd rawid (template_erased_predicate p)
      (map trans (skipn ci.(ci_npar) args)) (trans c) = Some (trans R)) *
    cumulSpec0 typing Σ Γ Conv
      (case_type (case_predicate_context ci.(ci_ind) md id p) p p.(pindices) c)
      R (tSort p.(psort))}.
Proof.
  destruct (ComputationalSoundness.annotated_case_parts typed)
    as [ps [md' [id' [declared' [returned [old [side branches]]]]]]].
  assert (same : md' = md /\ id' = id).
  { exact (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared')). }
  destruct same as [-> ->].
  assert (same_sort : p.(psort) = ps) by (destruct side; assumption).
  subst ps.
  pose proof (mixed := template_case_scrutinee_exposed_head wfΣ hInj declared side old scrutinee).
  destruct (annotated_typing_boundary (wfΣ := wfΣ) mixed) as [s head].
  pose proof (new_side := template_case_side_exposed_indices wfΣ declared side head).
  pose proof (new_branches := template_case_branches_exposed_indices (skipn ci.(ci_npar) args) branches).
  pose proof (sorted := case_type_sorting (wfΣ := wfΣ)
    (p := template_case_with_indices p (skipn ci.(ci_npar) args))
    declared returned new_side mixed).
  destruct (template_case_motive_sound wfΣ
    (p := template_case_with_indices p (skipn ci.(ci_npar) args))
    declared returned mixed new_side block body) as [R [computed converted]].
  assert (retyped : typing Σ Γ (tCase ci (template_case_with_indices p (skipn ci.(ci_npar) args)) c brs) R).
  { eapply type_Cumul.
    - exact (type_Case Σ Γ ci (template_case_with_indices p (skipn ci.(ci_npar) args))
        c brs _ p.(psort) md id declared returned mixed new_side new_branches sorted).
    - exact (cumul_typing wfΣ _ Conv _ _ _ converted).2.
    - exact converted. }
  pose proof (source := template_case_retyping_exposed_indices wfΣ hInj hNorm typed declared mixed retyped).
  pose proof (old_sorted := case_type_sorting (wfΣ := wfΣ) declared returned side old).
  pose proof (old_typed := type_Case Σ Γ ci p c brs p.(pindices) p.(psort) md id
    declared returned old side branches old_sorted).
  exists R. split; [exact computed|].
  exact (ComputationalSoundness.chain_comparison_at_sort wfΣ
    (typing_unique wfΣ Γ _ _ _ old_typed source) old_sorted).
Qed.
End ExposedMotive.

Section GeneralCaseReader.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (universes : template_universe_comparison).

(** Neither the instance nor the parameters of the exposed head have to
    match the source annotations. Its indices are transported back to the
    source parameter telescope, exactly as the executable reader needs. *)
Theorem template_case_reader_complete_from_exposed_head {Γ ci p c brs T md id C inst args}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (scrutinee : typing Σ Γ c (tInd ci.(ci_ind) inst args)) :
  eventually (fun fuel => template_infer declarations universes fuel
    (trans_local Γ) (trans c) = Some (trans C)) ->
  eventually (fun fuel => template_whnf declarations universes fuel
    (trans_local Γ) (trans C) = Some (trans (tInd ci.(ci_ind) inst args))) ->
  template_reader_complete Σ declarations universes Γ (tCase ci p c brs).
Proof.
  intros read exposed.
  destruct (ComputationalSoundness.annotated_case_parts typed)
    as [ps [md' [id' [declared' [returned [old [side branches]]]]]]].
  assert (same : md' = md /\ id' = id).
  { exact (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared')). }
  destruct same as [-> ->].
  destruct (template_declared_inductive wfΣ translated declared) as [rawmd [rawid [[block body] lookup]]].
  destruct (template_case_motive_from_exposed_head wfΣ hInj hNorm typed declared
    scrutinee block body) as [R [computed converted]].
  assert (same_sort : p.(psort) = ps) by (destruct side; assumption).
  subst ps.
  pose proof (sorted := case_type_sorting (wfΣ := wfΣ) declared returned side old).
  exists R. split.
  - eapply type_Cumul.
    + exact (type_Case Σ Γ ci p c brs p.(pindices) p.(psort) md id
        declared returned old side branches sorted).
    + exact (cumul_typing wfΣ _ Conv _ _ _ converted).2.
    + exact converted.
  - destruct (eventually_pair _ _ read exposed) as [bound complete].
    exists (S bound). intros [|fuel] enough; [lia|].
    destruct (complete fuel ltac:(lia)) as [read_c exposed_C].
    rw template_infer_next /template_infer_step /= read_c exposed_C.
    change ((let '(head,arguments) := AstUtils.decompose_app
        (Ast.mkApps (Ast.tInd ci.(ci_ind) inst) (map trans args)) in
      match head with
      | Ast.tInd ind _ => if eqb ind ci.(ci_ind) then
          match template_inductive declarations ind with
          | Some (md,id) => template_motive_apply md id (template_erased_predicate p)
              (skipn ci.(ci_npar) arguments) (trans c)
          | None => None end
        else None
      | _ => None end) = Some (trans R)).
    rw (AstUtils.decompose_app_mkApps (Ast.tInd ci.(ci_ind) inst) _ eq_refl).
    rw ReflectEq.eqb_refl lookup -map_skipn.
    exact computed.
Qed.
End GeneralCaseReader.
