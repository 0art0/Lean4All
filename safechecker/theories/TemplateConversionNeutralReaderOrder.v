(* Distributed under the terms of the MIT license. *)
(** Reader plans whose actual query lists decrease in normal-form size. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
 PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique
 PCUICAlphaAdmissible PCUICClosedTyp PCUICWfUniverses PCUICCases PCUICGlobalEnv
 PCUICWeakeningEnvTyp PCUICConversionBoundary PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICNormalSound PCUICComputationalNormalSound
 PCUICNormalRenaming.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComplete.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionContexts
 TemplateConversionTranslation TemplateConversionReaderPlan TemplateConversionReaderOrder TemplateConversionSpine
 TemplateConversionInference TemplateConversionInferenceSoundness
 TemplateConversionVariables TemplateConversionGlobalSoundness TemplateConversionEnvironment
 TemplateConversionProjection TemplateConversionCase TemplateConversionCaseTransport
 TemplateMetadataCompleteness PCUICNormalizationCertificateTypes.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations.Prop Require Import DepElim.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section BoundedPlans.
Context {cf : checker_flags} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).

Definition template_reader_plan_below bound Γ t : Type :=
 {plan : template_reader_plan (Σ := Σ) declarations universes Γ t &
   forall query, In query (plan_queries _ _ _ _ plan) ->
     template_query_form_size query < bound}.

Lemma template_reader_plan_below_weaken bound larger Γ t :
 bound <= larger -> template_reader_plan_below bound Γ t ->
 template_reader_plan_below larger Γ t.
Proof.
 intros lower [plan bounded]. exists plan. intros query selected.
 specialize (bounded query selected). lia.
Qed.

Lemma template_reader_plan_below_complete bound Γ t :
 template_reader_complete Σ declarations universes Γ t ->
 template_reader_plan_below bound Γ t.
Proof.
 intros [X [typed read]].
 exists {| plan_type := X; plan_typing := typed; plan_queries := [];
   plan_reads := fun _ => read |}.
 intros query selected. contradiction selected.
Qed.
End BoundedPlans.

Section ApplicationPlans.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (universes : template_universe_comparison).

(** Inference does not inspect the argument. Its reader dependencies are
    exactly those of the function, followed by one product-exposure query. *)
Theorem template_application_reader_plan_below Γ na sa sb A B f a nf nA nB narg
 (domain : C.deep_type Σ Γ A nA sa)
 (codomain : C.deep_type Σ (Γ ,, vass na sa A) B nB sb)
 (function : typing Σ Γ f (tProd na sa sb A B)) (argument : typing Σ Γ a A)
 (prior : template_reader_plan_below (Σ := Σ) declarations universes (nf_size nf) Γ f) :
 template_reader_plan_below (Σ := Σ) declarations universes
   (nf_size (nfApp na.(binder_relevance) sa sb nf nA nB narg)) Γ
   (tApp na sa sb A B f a).
Proof.
 destruct prior as [[X inferred queries read] bounded].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sx sortedX].
 pose (query := template_query_of_typing wfΣ hNorm Γ X sx sortedX).
 pose proof (converted := template_query_conversion query).
 pose proof (normal := template_query_head_normal query).
 destruct (annotated_typing_boundary (wfΣ := wfΣ) function) as [sp sortedP].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ function inferred sortedP).
 pose proof (convertedP := conv_retarget (wfΣ := wfΣ) converted
   (cumul_typing wfΣ _ Conv _ _ _ types).2).
 assert (product_to_H : cumulSpec0 typing Σ Γ Conv (tProd na sa sb A B)
   (query_head query) (tSort sp)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) function)|exact types|exact convertedP]. }
 destruct (property1_product_left hInj Γ Conv na sa sb A B (query_head query) sp sx sp
   (C.dn_whnf_prod Σ Γ na sa sb A B) normal sortedP
   (cumul_typing wfΣ _ Conv _ _ _ converted).2 product_to_H)
   as [na' [sa' [sb' [A' [B' [shape rest]]]]]].
 assert (new_function : typing Σ Γ f (tProd na' sa' sb' A' B')).
 { rw -shape. eapply type_Cumul; [exact inferred| |exact converted].
   exact (cumul_typing wfΣ _ Conv _ _ _ converted).2. }
 unshelve eexists.
 - refine {| plan_type := subst0 [a] B';
     plan_typing := template_application_retyping wfΣ hInj function argument new_function;
     plan_queries := queries ++ [template_pack_query query] |}.
   intro ready.
   pose proof (read_f := read (template_queries_left _ _ _ _ ready)).
   pose proof (head_X := (template_queries_right _ _ _ _ ready) _ (or_introl eq_refl)).
   change (eventually (fun fuel => template_whnf declarations universes fuel
     (trans_local Γ) (trans X) = Some (trans (query_head query)))) in head_X.
   rw shape in head_X.
   destruct (eventually_pair _ _ read_f head_X) as [bound done].
   exists (S bound). intros [|fuel] enough; [lia|].
   apply (@template_infer_trans_application declarations universes fuel Γ na sa sb A B f a X na' sa' sb' A' B').
   + destruct (Ast.isApp (trans f)).
     * exact (done (S fuel) ltac:(lia)).1.
     * exact (done fuel ltac:(lia)).1.
   + exact (done fuel ltac:(lia)).2.
 - intros child selected. cbn [plan_queries] in selected.
   apply in_app_or in selected. destruct selected as [before|[same|absent]]; [|subst child|contradiction].
   + specialize (bounded child before). cbn [nf_size]. lia.
   + exact (template_application_query_decreases wfΣ hNorm hInj hComparison
       Γ f X na sa sb A B nf nA nB narg sx domain codomain inferred function query).
Qed.
End ApplicationPlans.

Section ProjectionCache.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_reader_inductive_relevance {i md id md' id'}
 (left : declared_inductive Σ i md id) (right : declared_inductive Σ i md' id') :
 id.(ind_relevance) = id'.(ind_relevance).
Proof.
 unshelve eapply declared_inductive_to_gen in left, right; tea.
 destruct (declared_inductive_inj left right) as [<- <-]. reflexivity.
Qed.

Lemma template_inductive_argument_cache Γ i u args md id nI nargs sr
 (declared : declared_inductive Σ i md id)
 (cache : C.deep_type Σ Γ (tInd i u args) nI sr)
 (arguments : C.deep_args Σ Γ args (List.rev (ind_telescope md id u)) nargs) :
 C.deep_type Σ Γ (tInd i u args) (nfInd i (normal_instance u) nargs) sr.
Proof.
 destruct (deep_type_reduction_certificate Σ _ _ _ _ cache) as [H [red normal]].
 assert (same : H = tInd i u args).
 { unfold C.deep_red_type in red. depelim red.
   exact (PCUICNormalComplete.red_from_value_former Γ (tInd i u args) H eq_refl red1). }
 subst H. unfold C.deep_type_whnf in normal. depelim normal.
 - pose proof declared as original.
   unshelve eapply declared_inductive_to_gen in original, d; tea.
   destruct (declared_inductive_inj original d) as [<- <-].
   eapply C.dn_type_red with (A' := tInd i u args).
   + eapply C.dn_red_type; [exact t|apply C.dn_red_refl|apply C.dn_whnf_ind|].
     exact (cumul_Refl typing Σ Γ Conv _ _ t).
   + eapply C.dn_type_ind; eassumption.
 - exfalso.
   pose proof (PCUICNormalComplete.whne_not_value_former _ _ normal1) as impossible.
   discriminate impossible.
Qed.

(** Record parameters have the same telescope in the type cache and in
    the projection form. Reuse that parameter certificate explicitly. *)
Lemma template_projection_parameter_cache Γ p u params md id cd pd nI nparams sr
 (declared : declared_projection Σ p md id cd pd)
 (cache : C.deep_type Σ Γ (tInd p.(proj_ind) u params) nI sr)
 (parameters : C.deep_args Σ Γ params
   (List.rev (subst_instance u md.(ind_params))) nparams) :
 C.deep_type Σ Γ (tInd p.(proj_ind) u params)
   (nfInd p.(proj_ind) (normal_instance u) nparams) sr.
Proof.
 destruct (on_declared_projection (wfΣ := wfΣ) declared) as [[_ _] [[[_ projections] _] _]].
 pose proof (on_projs_noidx _ _ _ _ _ _ projections) as no_indices.
 apply length_zero_iff_nil in no_indices.
 eapply template_inductive_argument_cache; [exact (proj1 (proj1 declared))|exact cache|].
 unfold ind_telescope. rw no_indices. exact parameters.
Qed.
End ProjectionCache.

Section ProjectionPlans.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).

Theorem template_projection_reader_plan_below Γ p u params s c md id cd pd nI nparams nc sr T
 (declared : declared_projection Σ p md id cd pd)
 (cache : C.deep_type Σ Γ (tInd p.(proj_ind) u params) nI sr)
 (parameters : C.deep_args Σ Γ params
   (List.rev (subst_instance u md.(ind_params))) nparams)
 (scrutinee : typing Σ Γ c (tInd p.(proj_ind) u params))
 (typed : typing Σ Γ (tProj p u params s c) T)
 (prior : template_reader_plan_below (Σ := Σ) declarations universes (nf_size nc) Γ c) :
 template_reader_plan_below (Σ := Σ) declarations universes
   (nf_size (nfProj p (normal_instance u) nparams s nc)) Γ (tProj p u params s c).
Proof.
 destruct prior as [[X inferred queries read] bounded].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sx sortedX].
 pose (query := template_query_of_typing wfΣ hNorm Γ X sx sortedX).
 pose proof (converted := template_query_conversion query).
 pose proof (normal := template_query_head_normal query).
 pose proof (sortedI := C.deep_type_has_type Σ _ _ _ _ cache).
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ scrutinee inferred sortedI).
 pose proof (convertedI := conv_retarget (wfΣ := wfΣ) converted
   (cumul_typing wfΣ _ Conv _ _ _ types).2).
 assert (ind_to_H : cumulSpec0 typing Σ Γ Conv (tInd p.(proj_ind) u params)
   (query_head query) (tSort sr)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) scrutinee)|exact types|exact convertedI]. }
 destruct (property1_ind_left hInj Γ Conv p.(proj_ind) u params (query_head query) sr sx sr
   (C.dn_whnf_ind Σ Γ p.(proj_ind) u params) normal sortedI
   (cumul_typing wfΣ _ Conv _ _ _ converted).2 ind_to_H)
   as [v [args [md' [id' [shape rest]]]]].
 assert (new_scrutinee : typing Σ Γ c (tInd p.(proj_ind) v args)).
 { rw -shape. eapply type_Cumul; [exact inferred| |exact converted].
   exact (cumul_typing wfΣ _ Conv _ _ _ converted).2. }
 destruct (template_projection_retyping wfΣ hInj typed declared new_scrutinee) as [count field].
 unshelve eexists.
 - refine {| plan_type := subst0 (c :: List.rev args) pd.(proj_type)@[v];
     plan_typing := field; plan_queries := queries ++ [template_pack_query query] |}.
   intro ready.
   pose proof (read_c := read (template_queries_left _ _ _ _ ready)).
   pose proof (head_X := (template_queries_right _ _ _ _ ready) _ (or_introl eq_refl)).
   change (eventually (fun fuel => template_whnf declarations universes fuel
     (trans_local Γ) (trans X) = Some (trans (query_head query)))) in head_X.
   rw shape in head_X.
   destruct (eventually_pair _ _ read_c head_X) as [bound done].
   exists (S bound). intros [|fuel] enough; [lia|].
   destruct (done fuel ltac:(lia)) as [read_c' exposed].
   exact (template_infer_trans_projection wfΣ translated universes fuel declared count read_c' exposed).
 - intros child selected. cbn [plan_queries] in selected.
   apply in_app_or in selected. destruct selected as [before|[same|absent]]; [|subst child|contradiction].
   + specialize (bounded child before). cbn [nf_size]. lia.
   + exact (template_projection_query_decreases wfΣ hNorm hInj hComparison
       Γ c X p u params sr (normal_instance u) nparams s nc sx
       (template_projection_parameter_cache wfΣ _ _ _ _ _ _ _ _ _ _ _ declared cache parameters)
       inferred scrutinee query).
Qed.
End ProjectionPlans.

Section CasePlans.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).

Theorem template_case_reader_plan_below Γ ci p c brs md id nI nparams nctx nret nbs nc nts sr T
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (cache : C.deep_type Σ Γ
   (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sr)
 (parameters : C.deep_args Σ Γ (p.(pparams) ++ p.(pindices))
   (List.rev (ind_telescope md id p.(puinst))) nparams)
 (scrutinee : typing Σ Γ c
   (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))))
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (prior : template_reader_plan_below (Σ := Σ) declarations universes (nf_size nc) Γ c) :
 template_reader_plan_below (Σ := Σ) declarations universes
   (nf_size (nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
     (normal_instance p.(puinst)) nparams nctx nret nbs nc nts)) Γ (tCase ci p c brs).
Proof.
 destruct prior as [[X inferred queries read] bounded].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sx sortedX].
 pose (query := template_query_of_typing wfΣ hNorm Γ X sx sortedX).
 pose proof (converted := template_query_conversion query).
 pose proof (normal := template_query_head_normal query).
 pose proof (sortedI := C.deep_type_has_type Σ _ _ _ _ cache).
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ scrutinee inferred sortedI).
 pose proof (convertedI := conv_retarget (wfΣ := wfΣ) converted
   (cumul_typing wfΣ _ Conv _ _ _ types).2).
 assert (ind_to_H : cumulSpec0 typing Σ Γ Conv
   (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
   (query_head query) (tSort sr)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) scrutinee)|exact types|exact convertedI]. }
 destruct (property1_ind_left hInj Γ Conv ci.(ci_ind) p.(puinst)
   (p.(pparams) ++ p.(pindices)) (query_head query) sr sx sr
   (C.dn_whnf_ind Σ Γ ci.(ci_ind) _ _) normal sortedI
   (cumul_typing wfΣ _ Conv _ _ _ converted).2 ind_to_H)
   as [v [args [md' [id' [shape rest]]]]].
 assert (new_scrutinee : typing Σ Γ c (tInd ci.(ci_ind) v args)).
 { rw -shape. eapply type_Cumul; [exact inferred| |exact converted].
   exact (cumul_typing wfΣ _ Conv _ _ _ converted).2. }
 destruct (template_declared_inductive wfΣ translated declared)
   as [rawmd [rawid [[block body] lookup]]].
 destruct (template_case_motive_from_exposed_head wfΣ hInj hNorm typed declared new_scrutinee block body)
   as [R [computed result_conversion]].
 destruct (ComputationalSoundness.annotated_case_parts typed)
   as [ps [md0 [id0 [declared0 [returned [old_scrutinee [side branches]]]]]]].
 pose proof declared as original. pose proof declared0 as duplicate.
 unshelve eapply declared_inductive_to_gen in original, duplicate; tea.
 destruct (declared_inductive_inj original duplicate) as [<- <-].
 assert (same_sort : p.(psort) = ps) by (destruct side; assumption). subst ps.
 pose proof (sorted := case_type_sorting (wfΣ := wfΣ) declared returned side old_scrutinee).
 assert (result_typing : typing Σ Γ (tCase ci p c brs) R).
 { eapply type_Cumul.
   - exact (type_Case Σ Γ ci p c brs p.(pindices) p.(psort) _ _ declared
       returned old_scrutinee side branches sorted).
   - exact (cumul_typing wfΣ _ Conv _ _ _ result_conversion).2.
   - exact result_conversion. }
 unshelve eexists.
 - refine {| plan_type := R; plan_typing := result_typing;
     plan_queries := queries ++ [template_pack_query query] |}.
   intro ready.
   pose proof (read_c := read (template_queries_left _ _ _ _ ready)).
   pose proof (head_X := (template_queries_right _ _ _ _ ready) _ (or_introl eq_refl)).
   change (eventually (fun fuel => template_whnf declarations universes fuel
     (trans_local Γ) (trans X) = Some (trans (query_head query)))) in head_X.
   rw shape in head_X.
   destruct (eventually_pair _ _ read_c head_X) as [bound done].
   exists (S bound). intros [|fuel] enough; [lia|].
   destruct (done fuel ltac:(lia)) as [read_c' exposed].
   rw template_infer_next /template_infer_step /= read_c' exposed.
   change ((let '(head, arguments) := AstUtils.decompose_app
       (Ast.mkApps (Ast.tInd ci.(ci_ind) v) (map trans args)) in
     match head with
     | Ast.tInd ind _ => if eqb ind ci.(ci_ind) then
         match template_inductive declarations ind with
         | Some (md,id) => template_motive_apply md id (template_erased_predicate p)
             (skipn ci.(ci_npar) arguments) (trans c)
         | None => None end else None
     | _ => None end) = Some (trans R)).
   rw (AstUtils.decompose_app_mkApps (Ast.tInd ci.(ci_ind) v) _ eq_refl)
     ReflectEq.eqb_refl lookup -map_skipn. exact computed.
 - intros child selected. cbn [plan_queries] in selected.
   apply in_app_or in selected. destruct selected as [before|[same|absent]]; [|subst child|contradiction].
   + specialize (bounded child before). cbn [nf_size]. lia.
   + pose proof (normalI := template_inductive_argument_cache wfΣ _ _ _ _ _ _ _ _ _
       declared cache parameters).
     pose proof (same := template_inferred_query_form wfΣ hNorm hInj hComparison
       Γ c X _ _ sr sx inferred scrutinee normalI query).
     cbn [template_query_form_size template_pack_query].
     rw same. pose proof (nf_size_pos nctx). cbn [nf_size]. lia.
Qed.
End CasePlans.

Section SpinePlans.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).

Definition template_spine_type_reader_order_statement (j : C.normalization_judgment) : Type :=
 match j with
 | C.nj_spine Γ h T args n B => forall X, typing Σ Γ h X ->
     {R : term & typing Σ Γ (mkApps h args) R *
       {queries : list (template_packed_query (Σ := Σ)) &
         (forall query, In query queries -> template_query_form_size query < nf_size n) *
         (template_queries_complete declarations universes queries ->
          eventually (fun fuel => template_apply_type (template_whnf declarations universes fuel)
            (trans_local Γ) (trans X) (map (fun a => trans a.(aa_arg)) args) = Some (trans R)))}}
 | _ => unit
 end.

(** The argument list is traversed without reading its values. Retyping the
    partial application connects the next principal type to the next
    retained spine certificate. *)
Theorem template_spine_type_reader_order j (cert : C.certified_derivation Σ j) :
 template_spine_type_reader_order_statement j.
Proof.
 induction cert; cbn [template_spine_type_reader_order_statement] in *; try exact tt.
 - intros X typed. exists X. split; [exact typed|]. exists []. split.
   + intros query selected. contradiction selected.
   + intro ready. exists 0. intros fuel enough. reflexivity.
 - intros X inferred.
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sx sortedX].
   pose (query := template_query_of_typing wfΣ hNorm Γ X sx sortedX).
   pose proof (converted := template_query_conversion query).
   pose proof (normal := template_query_head_normal query).
   destruct (annotated_typing_boundary (wfΣ := wfΣ) t0) as [sp sortedP].
   pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ t0 inferred sortedP).
   pose proof (convertedP := conv_retarget (wfΣ := wfΣ) converted
     (cumul_typing wfΣ _ Conv _ _ _ types).2).
   assert (product_to_H : cumulSpec0 typing Σ Γ Conv
     (tProd a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod))
     (query_head query) (tSort sp)).
   { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) t0)|exact types|exact convertedP]. }
   destruct (property1_product_left hInj Γ Conv a.(aa_name) a.(aa_sdom) a.(aa_scod)
     a.(aa_dom) a.(aa_cod) (query_head query) sp sx sp
     (C.dn_whnf_prod Σ Γ _ _ _ _ _) normal sortedP
     (cumul_typing wfΣ _ Conv _ _ _ converted).2 product_to_H)
     as [na' [sa' [sb' [A' [B' [shape rest]]]]]].
   assert (new_head : typing Σ Γ h (tProd na' sa' sb' A' B')).
   { rw -shape. eapply type_Cumul; [exact inferred| |exact converted].
     exact (cumul_typing wfΣ _ Conv _ _ _ converted).2. }
   pose proof (partial := template_application_retyping wfΣ hInj t0
     (C.normal_derivation_typing Σ _ cert3) new_head).
   destruct (IHcert4 _ partial) as [R [typedR [queries [bounded run]]]].
   exists R. split; [exact typedR|]. exists (template_pack_query query :: queries). split.
   + intros child [same|selected].
     * subst child.
       destruct (certified_inferred_product_cache wfΣ hNorm hInj hComparison
         Γ h X a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) nA nB
         cert1 cert2 inferred t0) as [nX [cache agrees]].
       pose proof (same := template_inferred_query_form wfΣ hNorm hInj hComparison
         Γ h X X nX _ sx inferred inferred cache query).
       change (nf_size (query_form query) <
         nf_size (nfCons (nfArg a.(aa_name).(binder_relevance) a.(aa_sdom) a.(aa_scod)
           nA nB narg) nargs)).
       rw same. exact (spine_inferred_cache_smaller _ _ _ _ _ _ _ _ _ agrees).
     * specialize (bounded child selected). cbn [nf_size]. lia.
   + intro ready.
     pose proof (head_X := ready (template_pack_query query) (or_introl eq_refl)).
     assert (tail_ready : template_queries_complete declarations universes queries).
     { intros child selected. apply ready. now right. }
     destruct (eventually_pair _ _ head_X (run tail_ready)) as [bound done].
     exists bound. intros fuel enough. destruct (done fuel enough) as [exposed tail].
     change (template_whnf declarations universes fuel (trans_local Γ) (trans X) =
       Some (trans (query_head query))) in exposed.
     rw shape in exposed. cbn [map template_apply_type]. rw exposed.
     cbn [trans]. rw -(trans_subst B' [a.(aa_arg)] 0). exact tail.
Qed.

Theorem template_fix_spine_reader_plan_below Γ ds idx (decl : def sort term) args nargs A nds
 (selected : nth_error ds idx = Some decl)
 (head_typed : typing Σ Γ (tFix ds idx) decl.(dtype))
 (spine : C.deep_spine Σ Γ (tFix ds idx) decl.(dtype) args nargs A) :
 template_reader_plan_below (Σ := Σ) declarations universes
   (nf_size (nfFix idx nds nargs)) Γ (mkApps (tFix ds idx) args).
Proof.
 destruct (template_spine_type_reader_order _ spine _ head_typed)
   as [R [typedR [queries [bounded run]]]].
 unshelve eexists.
 - refine {| plan_type := R; plan_typing := typedR; plan_queries := queries |}.
   intro ready. destruct (run ready) as [bound done].
   exists (S (S bound)). intros [|[|fuel]] enough; try lia.
   pose proof (read_head := template_infer_trans_fix declarations universes fuel Γ ds idx decl selected).
   rw trans_mkApps.
   destruct args as [|a args].
   + cbn [Ast.mkApps].
     rw (template_infer_trans_fix declarations universes (S fuel) Γ ds idx decl selected).
     exact (done (S fuel) ltac:(lia)).
   + rw (template_infer_append declarations universes (S fuel) (trans_local Γ)
       (trans (tFix ds idx)) (map (fun a => trans a.(aa_arg)) (a :: args)) ltac:(discriminate)).
     cbn [trans Ast.isApp]. rw read_head. exact (done (S fuel) ltac:(lia)).
 - intros query selected_query. specialize (bounded query selected_query).
   cbn [nf_size]. lia.
Qed.
End SpinePlans.

(** Arguments may have arbitrary syntax. The reader follows assumptions,
    constants, fixpoints, applications, projections and relevant cases. *)
Inductive template_spine_reader_source {Σ : global_env_ext} : term -> Type :=
| tsrs_rel i : template_spine_reader_source (Σ := Σ) (tRel i)
| tsrs_const kn u : template_spine_reader_source (Σ := Σ) (tConst kn u)
| tsrs_fix ds idx : template_spine_reader_source (Σ := Σ) (tFix ds idx)
| tsrs_app na sa sb A B f a : template_spine_reader_source (Σ := Σ) f ->
    template_spine_reader_source (Σ := Σ) (tApp na sa sb A B f a)
| tsrs_proj p u params s c : template_spine_reader_source (Σ := Σ) c ->
    template_spine_reader_source (Σ := Σ) (tProj p u params s c)
| tsrs_case ci p c brs md id : declared_inductive Σ ci.(ci_ind) md id ->
    id.(ind_relevance) = Relevant -> template_spine_reader_source (Σ := Σ) c ->
    template_spine_reader_source (Σ := Σ) (tCase ci p c brs).
Derive Signature for template_spine_reader_source.

Section CertifiedSpineReaders.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).

Definition template_spine_reader_order_statement (j : C.normalization_judgment) : Type :=
 match j with
 | C.nj_neutral Γ t n A s => template_spine_reader_source (Σ := Σ) t ->
     template_reader_plan_below (Σ := Σ) declarations universes (nf_size n) Γ t
 | _ => unit
 end.

(** Every pending query of these actual reader plans is strictly smaller.
    This is a bound on the whole list, including nested applications, rather
    than just on the final product query. *)
Theorem template_certified_spine_reader_order j (cert : C.certified_derivation Σ j) :
 template_spine_reader_order_statement j.
Proof.
 induction cert; cbn [template_spine_reader_order_statement] in *; try exact tt.
 - intro source. apply template_reader_plan_below_complete.
   exact (template_rel_reader_complete wfΣ declarations universes
     (type_Rel Σ Γ i decl (typing_wf_local t) e)).
 - intro source. apply template_reader_plan_below_complete.
   exact (template_constant_reader_complete wfΣ translated universes t).
 - intro source. depelim source.
   apply (template_application_reader_plan_below wfΣ hInj hNorm hComparison universes
     Γ na sA sB A B f a nf nA nB narg cert3 cert4).
   + eapply type_Cumul.
     * exact (C.normal_derivation_typing Σ _ cert2).
     * exact (cumul_typing wfΣ _ Conv _ _ _ c).2.
     * exact c.
   + exact (C.normal_derivation_typing Σ _ cert5).
   + exact (IHcert2 source).
 - intro source. depelim source.
   assert (scrutinee : typing Σ Γ c (tInd p.(proj_ind) u params)).
   { eapply type_Cumul.
     - exact (C.normal_derivation_typing Σ _ cert4).
     - exact (C.deep_type_has_type Σ _ _ _ _ cert2).
     - exact c1. }
   assert (typed : typing Σ Γ (tProj p u params s c)
     (subst0 (c :: List.rev params) pdecl.(proj_type)@[u])).
   { apply (C.normal_derivation_typing Σ (C.nj_neutral Γ (tProj p u params s c)
       (nfProj p (normal_instance u) nparams s nc)
       (subst0 (c :: List.rev params) pdecl.(proj_type)@[u]) s)).
     eapply C.dn_neutral_proj; eassumption. }
   exact (template_projection_reader_plan_below wfΣ hInj hNorm hComparison translated universes
     Γ p u params s c mdecl idecl cdecl pdecl nI nparams nc sr _ d cert2 cert3
     scrutinee typed (IHcert4 source)).
 - intro source. depelim source.
   assert (cache : C.deep_type Σ Γ
     (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))) nI sI).
   { eapply C.dn_type_red with
       (A' := tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices))).
     - pose proof (sorted := C.normal_derivation_type_sorting Σ _ cert6).
       eapply C.dn_red_type; [exact sorted|apply C.dn_red_refl|apply C.dn_whnf_ind|].
       exact (cumul_Refl typing Σ Γ Conv _ _ sorted).
     - exact cert6. }
   exact (template_case_reader_plan_below wfΣ hInj hNorm hComparison translated universes
     Γ ci p c brs mdecl idecl nI nparams nctx nret nbs nc nfNil sI _
     d cache cert2 t0 t (IHcert7 source)).
 - intro source. depelim source.
   exfalso.
   pose proof (template_reader_inductive_relevance wfΣ d.(C.ic_declared) d0) as same.
   rw d.(C.ic_relevance) e0 in same. discriminate same.
 - intro source. depelim source.
   exfalso.
   pose proof (template_reader_inductive_relevance wfΣ d d0) as same.
   rw e0 e1 in same. discriminate same.
 - intro source.
   apply (template_fix_spine_reader_plan_below wfΣ hInj hNorm hComparison declarations universes
     Γ mfix idx decl args nargs A nds e).
   + eapply type_Fix; [exact (typing_wf_local t)|eassumption..].
   + exact cert3.
 - exact IHcert1.
Qed.

Theorem template_spine_reader_query_plan {Γ t n A s}
 (cert : C.deep_neutral Σ Γ t n A s) (source : template_spine_reader_source (Σ := Σ) t)
 (parent : template_packed_query (Σ := Σ))
 (enough : nf_size n <= template_query_form_size parent) :
 {plan : template_reader_plan (Σ := Σ) declarations universes Γ t &
   forall child, In child (plan_queries _ _ _ _ plan) -> template_query_lt child parent}.
Proof.
 destruct (template_certified_spine_reader_order _ cert source) as [plan bounded].
 exists plan. intros child selected. left.
 specialize (bounded child selected). lia.
Qed.

(** This reader can be discharged by the recursive hypothesis of the
    existing query order; it needs no additional type-head assumption. *)
Theorem template_spine_reader_progress {Γ t n A s}
 (cert : C.deep_neutral Σ Γ t n A s) (source : template_spine_reader_source (Σ := Σ) t)
 (parent : template_packed_query (Σ := Σ))
 (enough : nf_size n <= template_query_form_size parent)
 (earlier : forall child, template_query_lt child parent ->
   template_query_complete declarations universes child) :
 template_reader_complete Σ declarations universes Γ t.
Proof.
 destruct (template_spine_reader_query_plan cert source parent enough) as [plan bounded].
 exists (plan_type _ _ _ _ plan). split; [exact (plan_typing _ _ _ _ plan)|].
 apply (plan_reads _ _ _ _ plan). intros child selected.
 exact (earlier child (bounded child selected)).
Qed.
End CertifiedSpineReaders.
