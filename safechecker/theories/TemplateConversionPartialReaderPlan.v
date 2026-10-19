(* Distributed under the terms of the MIT license. *)
(** Finite, certified dependencies of the partial type reader. The plans
    retain normalization queries for actual inferred types, including the
    instance and parameters computed underneath projections. *)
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
 TemplateConversionProjection TemplateConversionCase
 TemplateMetadataCompleteness PCUICNormalizationCertificateTypes.
From MetaRocq.SafeChecker Require Import TemplateConversionPartial
 TemplateConversionPartialGraph TemplateConversionPartialInference
 TemplateConversionPartialReaderProgress PartialFixpointGraph TemplateConversionNeutralReaderOrder.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations.Prop Require Import DepElim.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Plans.
Context {cf : checker_flags} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplatePartial.step declarations universes.

Definition template_partial_query_complete (q : template_packed_query (Σ := Σ)) : Type :=
 let '(Γ; A; s; data) := q in
 graph body (request_whnf (trans_local Γ) (trans A)) (Some (trans data.(query_head))).
Definition template_partial_queries_complete (qs : list (template_packed_query (Σ := Σ))) : Type :=
 forall q, In q qs -> template_partial_query_complete q.

Lemma template_partial_queries_left left right :
 template_partial_queries_complete (left ++ right) -> template_partial_queries_complete left.
Proof. intros ready q selected. apply ready. apply in_or_app. now left. Qed.
Lemma template_partial_queries_right left right :
 template_partial_queries_complete (left ++ right) -> template_partial_queries_complete right.
Proof. intros ready q selected. apply ready. apply in_or_app. now right. Qed.

Record template_partial_reader_plan Γ t : Type := {
 partial_plan_type : term;
 partial_plan_typing : typing Σ Γ t partial_plan_type;
 partial_plan_queries : list (template_packed_query (Σ := Σ));
 partial_plan_reads : template_partial_queries_complete partial_plan_queries ->
   graph body (request_infer (trans_local Γ) (trans t)) (Some (trans partial_plan_type))
}.
Definition template_partial_reader_plan_below bound Γ t : Type :=
 {plan : template_partial_reader_plan Γ t &
   forall query, In query (partial_plan_queries _ _ plan) ->
     template_query_form_size query < bound}.

Lemma template_partial_plan_below_complete bound Γ t :
 template_partial_reader_complete Σ declarations universes Γ t ->
 template_partial_reader_plan_below bound Γ t.
Proof.
 intros [X [typed read]].
 exists {| partial_plan_type := X; partial_plan_typing := typed;
   partial_plan_queries := []; partial_plan_reads := fun _ => read |}.
 intros query selected. contradiction selected.
Qed.
End Plans.

Section ApplicationPlans.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (universes : template_universe_comparison).

(** Inference does not inspect the argument. Its reader dependencies are
    exactly those of the function, followed by one product-exposure query. *)
Theorem template_partial_application_reader_plan_below Γ na sa sb A B f a nf nA nB narg
 (domain : C.deep_type Σ Γ A nA sa)
 (codomain : C.deep_type Σ (Γ ,, vass na sa A) B nB sb)
 (function : typing Σ Γ f (tProd na sa sb A B)) (argument : typing Σ Γ a A)
 (prior : template_partial_reader_plan_below (Σ := Σ) declarations universes (nf_size nf) Γ f) :
 template_partial_reader_plan_below (Σ := Σ) declarations universes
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
 - refine {| partial_plan_type := subst0 [a] B';
     partial_plan_typing := template_application_retyping wfΣ hInj function argument new_function;
     partial_plan_queries := queries ++ [template_pack_query query] |}.
   intro ready.
   pose proof (read_f := read (template_partial_queries_left _ _ _ _ ready)).
   pose proof (head_X := (template_partial_queries_right _ _ _ _ ready) _ (or_introl eq_refl)).
   change (graph (TemplatePartial.step declarations universes)
     (request_whnf (trans_local Γ) (trans X)) (Some (trans (query_head query)))) in head_X.
   rw shape in head_X. cbn [trans]. rw trans_subst.
   exact (template_partial_infer_mkApp declarations universes _ _ _ _ _ _ _ read_f head_X).
 - intros child selected. cbn [partial_plan_queries] in selected.
   apply in_app_or in selected. destruct selected as [before|[same|absent]]; [|subst child|contradiction].
   + specialize (bounded child before). cbn [nf_size]. lia.
   + exact (template_application_query_decreases wfΣ hNorm hInj hComparison
       Γ f X na sa sb A B nf nA nB narg sx domain codomain inferred function query).
Qed.
End ApplicationPlans.

Section ProjectionPlans.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).

Theorem template_partial_projection_reader_plan_below Γ p u params s c md id cd pd nI nparams nc sr T
 (declared : declared_projection Σ p md id cd pd)
 (cache : C.deep_type Σ Γ (tInd p.(proj_ind) u params) nI sr)
 (parameters : C.deep_args Σ Γ params
   (List.rev (subst_instance u md.(ind_params))) nparams)
 (scrutinee : typing Σ Γ c (tInd p.(proj_ind) u params))
 (typed : typing Σ Γ (tProj p u params s c) T)
 (prior : template_partial_reader_plan_below (Σ := Σ) declarations universes (nf_size nc) Γ c) :
 template_partial_reader_plan_below (Σ := Σ) declarations universes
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
 - refine {| partial_plan_type := subst0 (c :: List.rev args) pd.(proj_type)@[v];
     partial_plan_typing := field; partial_plan_queries := queries ++ [template_pack_query query] |}.
   intro ready.
   pose proof (read_c := read (template_partial_queries_left _ _ _ _ ready)).
   pose proof (head_X := (template_partial_queries_right _ _ _ _ ready) _ (or_introl eq_refl)).
   change (graph (TemplatePartial.step declarations universes)
     (request_whnf (trans_local Γ) (trans X)) (Some (trans (query_head query)))) in head_X.
   rw shape in head_X.
   exact (template_partial_infer_projection wfΣ translated universes _ _ _ _ _ _ _ _ _ _ _ _ _
     declared count read_c head_X).
 - intros child selected. cbn [partial_plan_queries] in selected.
   apply in_app_or in selected. destruct selected as [before|[same|absent]]; [|subst child|contradiction].
   + specialize (bounded child before). cbn [nf_size]. lia.
   + exact (template_projection_query_decreases wfΣ hNorm hInj hComparison
       Γ c X p u params sr (normal_instance u) nparams s nc sx
       (template_projection_parameter_cache wfΣ _ _ _ _ _ _ _ _ _ _ _ declared cache parameters)
       inferred scrutinee query).
Qed.
End ProjectionPlans.

Section SpinePlans.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).

Definition template_partial_spine_type_reader_order_statement (j : C.normalization_judgment) : Type :=
 match j with
 | C.nj_spine Γ h T args n B => forall X, typing Σ Γ h X ->
     {R : term & typing Σ Γ (mkApps h args) R *
       {queries : list (template_packed_query (Σ := Σ)) &
         (forall query, In query queries -> template_query_form_size query < nf_size n) *
         (template_partial_queries_complete declarations universes queries ->
          orec_returns (TemplatePartial.step declarations universes)
            (TemplatePartial.p_apply_type TemplatePartial.call_whnf
              (trans_local Γ) (trans X) (map (fun a => trans a.(aa_arg)) args)) (Some (trans R)))}}
 | _ => unit
 end.

(** The argument list is traversed without reading its values. Retyping the
    partial application connects the next principal type to the next
    retained spine certificate. *)
Theorem template_partial_spine_type_reader_order j (cert : C.certified_derivation Σ j) :
 template_partial_spine_type_reader_order_statement j.
Proof.
 induction cert; cbn [template_partial_spine_type_reader_order_statement] in *; try exact tt.
 - intros X typed. exists X. split; [exact typed|]. exists []. split.
   + intros query selected. contradiction selected.
   + intro ready. constructor.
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
     assert (tail_ready : template_partial_queries_complete declarations universes queries).
     { intros child selected. apply ready. now right. }
     change (graph (TemplatePartial.step declarations universes)
       (request_whnf (trans_local Γ) (trans X)) (Some (trans (query_head query)))) in head_X.
     rw shape in head_X.
     apply template_partial_apply_type_cons with (na := na') (dom := trans A') (cod := trans B').
     * exact head_X.
     * rw -(trans_subst B' [a.(aa_arg)] 0). exact (run tail_ready).
Qed.

Theorem template_partial_fix_spine_reader_plan_below Γ ds idx (decl : BasicAst.def sort term) args nargs A nds
 (selected : nth_error ds idx = Some decl)
 (head_typed : typing Σ Γ (tFix ds idx) decl.(dtype))
 (spine : C.deep_spine Σ Γ (tFix ds idx) decl.(dtype) args nargs A) :
 template_partial_reader_plan_below (Σ := Σ) declarations universes
   (nf_size (nfFix idx nds nargs)) Γ (mkApps (tFix ds idx) args).
Proof.
 destruct (template_partial_spine_type_reader_order _ spine _ head_typed)
   as [R [typedR [queries [bounded run]]]].
 unshelve eexists.
 - refine {| partial_plan_type := R; partial_plan_typing := typedR; partial_plan_queries := queries |}.
   intro ready. rw trans_mkApps.
   eapply template_partial_infer_mkApps with (A := trans decl.(dtype)).
   + apply (template_partial_immediate_inference declarations universes (trans_local Γ)
       (trans (tFix ds idx)) (trans decl.(dtype)) 1 I).
     exact (template_infer_trans_fix declarations universes 0 Γ ds idx decl selected).
   + exact (run ready).
 - intros query selected_query. specialize (bounded query selected_query).
   cbn [nf_size]. lia.
Qed.
End SpinePlans.


Section NeutralPlans.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).

Definition template_partial_neutral_plan_statement (j : C.normalization_judgment) : Type :=
 match j with
 | C.nj_neutral Γ t n A s =>
     template_partial_reader_plan_below (Σ := Σ) declarations universes (nf_size n) Γ t
 | _ => unit
 end.

(** Every neutral family, including nested projections and recursive spines,
    has a finite plan. Constructing the plan does not assume that the partial
    evaluator terminates on any of its queries. *)
Theorem template_partial_neutral_plan j (cert : C.certified_derivation Σ j) :
 template_partial_neutral_plan_statement j.
Proof.
 induction cert; cbn [template_partial_neutral_plan_statement] in *; try exact tt.
 - apply template_partial_plan_below_complete.
   apply (template_partial_reader_immediate universes); [exact I|].
   exact (template_rel_reader_complete wfΣ declarations universes
     (type_Rel Σ Γ i decl (typing_wf_local t) e)).
 - apply template_partial_plan_below_complete.
   apply (template_partial_reader_immediate universes); [exact I|].
   exact (template_constant_reader_complete wfΣ translated universes t).
 - apply (template_partial_application_reader_plan_below wfΣ hInj hNorm hComparison universes
     Γ na sA sB A B f a nf nA nB narg cert3 cert4).
   + eapply type_Cumul.
     * exact (C.normal_derivation_typing Σ _ cert2).
     * exact (cumul_typing wfΣ _ Conv _ _ _ c).2.
     * exact c.
   + exact (C.normal_derivation_typing Σ _ cert5).
   + exact IHcert2.
 - assert (scrutinee : typing Σ Γ c (tInd p.(proj_ind) u params)).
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
   exact (template_partial_projection_reader_plan_below wfΣ hInj hNorm hComparison translated universes
     Γ p u params s c mdecl idecl cdecl pdecl nI nparams nc sr _ d cert2 cert3
     scrutinee typed IHcert4).
 - apply template_partial_plan_below_complete.
   apply (template_partial_reader_immediate universes).
   + eexists. reflexivity.
   + exact (template_case_reader_complete wfΣ translated universes t).
 - apply template_partial_plan_below_complete.
   apply (template_partial_reader_immediate universes).
   + eexists. reflexivity.
   + exact (template_case_reader_complete wfΣ translated universes d.(C.ic_case_typing)).
 - apply template_partial_plan_below_complete.
   apply (template_partial_reader_immediate universes).
   + eexists. reflexivity.
   + exact (template_case_reader_complete wfΣ translated universes t).
 - apply (template_partial_fix_spine_reader_plan_below wfΣ hInj hNorm hComparison declarations universes
     Γ mfix idx decl args nargs A nds e).
   + eapply type_Fix; [exact (typing_wf_local t)|eassumption..].
   + exact cert3.
 - exact IHcert1.
Qed.

(** Reader progress asks only for this input's smaller queries, instead of
    an evaluator for all well-typed types. *)
Corollary template_partial_neutral_reader_from_queries Γ t n A s
 (cert : C.deep_neutral Σ Γ t n A s)
 (earlier : forall query : template_packed_query (Σ := Σ), template_query_form_size query < nf_size n ->
   template_partial_query_complete declarations universes query) :
 template_partial_reader_complete Σ declarations universes Γ t.
Proof.
 destruct (template_partial_neutral_plan _ cert) as [[X typed queries read] bounded].
 exists X. split; [exact typed|]. apply read. intros query selected.
 apply earlier. exact (bounded query selected).
Qed.

Corollary template_partial_neutral_reader_before Γ t n A s
 (cert : C.deep_neutral Σ Γ t n A s)
 (parent : template_packed_query (Σ := Σ))
 (enough : nf_size n <= template_query_form_size parent)
 (earlier : forall child, template_query_lt child parent ->
   template_partial_query_complete declarations universes child) :
 template_partial_reader_complete Σ declarations universes Γ t.
Proof.
 apply (template_partial_neutral_reader_from_queries _ _ _ _ _ cert).
 intros child lower. apply earlier. left. lia.
Qed.

Corollary template_partial_neutral_reader_conversion Γ t n A s
 (cert : C.deep_neutral Σ Γ t n A s)
 (earlier : forall query : template_packed_query (Σ := Σ),
   template_query_form_size query < nf_size n ->
   template_partial_query_complete declarations universes query) :
 {X : term & {sx : sort &
   (typing Σ Γ t X * typing Σ Γ X (tSort sx) *
    cumulSpec0 typing Σ Γ Conv X A (tSort sx)) *
   graph (TemplatePartial.step declarations universes)
     (request_infer (trans_local Γ) (trans t)) (Some (trans X))}}.
Proof.
 destruct (template_partial_neutral_reader_from_queries _ _ _ _ _ cert earlier)
   as [X [inferred read]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sx sortedX].
 pose proof (assigned := C.normal_derivation_typing Σ _ cert).
 pose proof (converted := ComputationalSoundness.typing_types_comparison wfΣ inferred assigned sortedX).
 exists X, sx. exact (((inferred, sortedX), converted), read).
Qed.

Corollary template_partial_neutral_reader_domain Γ t n A s
 (cert : C.deep_neutral Σ Γ t n A s)
 (earlier : forall query : template_packed_query (Σ := Σ),
   template_query_form_size query < nf_size n ->
   template_partial_query_complete declarations universes query) :
 domain (TemplatePartial.step declarations universes)
   (request_infer (trans_local Γ) (trans t)).
Proof.
 destruct (template_partial_neutral_reader_from_queries _ _ _ _ _ cert earlier)
   as [X [inferred read]].
 exists (Some (trans X)). exact read.
Qed.
End NeutralPlans.
