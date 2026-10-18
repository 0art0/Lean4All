(* Distributed under the terms of the MIT license. *)
(** Reader dependencies and guard progress for singleton elimination. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
 PCUICConversionChain PCUICAlphaAdmissible PCUICCases PCUICWfUniverses
 PCUICAnnotatedSpine PCUICClosedTyp.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal PCUICNormalCertificate
 PCUICNormalSound PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalRenaming
 PCUICComputationalNormalSound PCUICComputationalNormalCertification.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComplete.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionContexts
 TemplateConversionCase TemplateConversionEnvironment TemplateConversionSingleton
 TemplateConversionComparison TemplateConversionReaderPlan TemplateConversionReaderOrder
 TemplateMetadataCompleteness TemplateConversionCongruenceProgress.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module D := PCUICDeepNormal.
Module C := TypingCertificates.

Section Plans.
Context {cf : checker_flags} {Σ : global_env_ext}
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).

Record template_singleton_plan {Γ ci p c brs} (d : D.irrelevant_case_data Σ Γ ci p c brs) : Type := {
 singleton_plan_left : term;
 singleton_plan_right : term;
 singleton_plan_sort : sort;
 singleton_plan_queries : list (template_packed_query (Σ := Σ));
 singleton_plan_left_conversion : cumulSpec0 typing Σ (D.ic_context d) Conv
   (D.ic_left d) singleton_plan_left (tSort p.(psort));
 singleton_plan_branch_typing : typing Σ (D.ic_context d) d.(D.ic_branch).(bbody) singleton_plan_right;
 singleton_plan_left_sorting : typing Σ (D.ic_context d) singleton_plan_left (tSort singleton_plan_sort);
 singleton_plan_right_sorting : typing Σ (D.ic_context d) singleton_plan_right (tSort singleton_plan_sort);
 singleton_plan_run : forall guard result,
   template_queries_complete declarations universes singleton_plan_queries ->
   eventually (fun fuel => template_compare_with fuel (template_compare_worker declarations universes fuel)
     (trans_local (D.ic_context d)) (Ast.tSort singleton_plan_sort) (Sort.super singleton_plan_sort)
     (trans singleton_plan_left) (trans singleton_plan_right) = Some guard) ->
   (guard = true -> eventually (fun fuel => template_whnf declarations universes fuel
     (trans_local Γ) (trans (D.ic_reduct d)) = Some result)) ->
   eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
     (trans (tCase ci p c brs)) = if guard then Some result else Some (trans (tCase ci p c brs)))
}.
End Plans.
Arguments singleton_plan_left {cf Σ declarations universes Γ ci p c brs d} _.
Arguments singleton_plan_right {cf Σ declarations universes Γ ci p c brs d} _.
Arguments singleton_plan_sort {cf Σ declarations universes Γ ci p c brs d} _.
Arguments singleton_plan_queries {cf Σ declarations universes Γ ci p c brs d} _.
Arguments singleton_plan_left_conversion {cf Σ declarations universes Γ ci p c brs d} _.
Arguments singleton_plan_branch_typing {cf Σ declarations universes Γ ci p c brs d} _.
Arguments singleton_plan_left_sorting {cf Σ declarations universes Γ ci p c brs d} _.
Arguments singleton_plan_right_sorting {cf Σ declarations universes Γ ci p c brs d} _.
Arguments singleton_plan_run {cf Σ declarations universes Γ ci p c brs d} _ guard result _ _ _.

Section Construction.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).

(** The reader outputs, the sort and the comparison inputs are chosen before
    any of the finite dependencies are assumed to succeed. *)
Theorem template_singleton_finite_plan {Γ ci p c brs T}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T) :
 template_singleton_plan declarations universes d.
Proof.
 pose proof (data := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
 destruct (template_plan_inductive wfΣ hInj hNorm declarations universes translated data.1
   (template_reader_finite_plan wfΣ hInj hNorm declarations universes translated c Γ _ data.1))
   as [X [inst [args [scrutinee [queriesC readsC]]]]].
 destruct (template_declared_inductive wfΣ translated d.(D.ic_declared))
   as [rawmd [rawid [[block body] lookup]]].
 destruct (template_singleton_motive_from_exposed_head wfΣ d hInj hNorm typed scrutinee block body)
   as [R [motive left]].
 pose proof (branch := template_singleton_body_typing wfΣ d typed).
 destruct (template_reader_finite_plan wfΣ hInj hNorm declarations universes translated
   d.(D.ic_branch).(bbody) (D.ic_context d) _ branch)
   as [B inferredB queriesB readsB].
 pose proof (left_typed := (cumul_typing wfΣ _ Conv _ _ _ left).2).
 destruct (template_sort_finite_plan wfΣ hInj hNorm declarations universes translated left_typed)
   as [read_sort left_read queriesL sortsL].
 pose proof (right := ComputationalSoundness.chain_comparison_at_sort wfΣ
   (typing_unique wfΣ (D.ic_context d) _ _ _ branch inferredB) data.2.2.2.2.2).
 pose proof (right_typed := (cumul_typing wfΣ _ Conv _ _ _ right).2).
 pose proof (same_sort := PCUICNormalComplete.sort_of_type_unique wfΣ hNorm hInj left_typed left_read).
 pose proof (right_read := typing_sort_move (typing_wf_sort wfΣ left_typed)
   (typing_wf_sort wfΣ left_read) same_sort (typing_wf_local right_typed) right_typed).
 refine {| singleton_plan_left := _; singleton_plan_right := B; singleton_plan_sort := read_sort;
   singleton_plan_queries := queriesC ++ queriesB ++ queriesL;
   singleton_plan_left_conversion := left; singleton_plan_branch_typing := inferredB;
   singleton_plan_left_sorting := left_read; singleton_plan_right_sorting := right_read |}.
 intros guard result ready compared continued.
 destruct (readsC (template_queries_left _ _ _ _ ready)) as [read_c exposed].
 pose proof (remaining := template_queries_right _ _ _ _ ready).
 exact (template_singleton_eventually wfΣ universes d result typed block body lookup motive
   read_c exposed (readsB (template_queries_left _ _ _ _ remaining))
   (sortsL (template_queries_right _ _ _ _ remaining)) compared continued).
Qed.
End Construction.

From MetaRocq.SafeChecker Require Import TemplateConversionCompleteness
 TemplateFixpointCompleteness PCUICNormalizationCompleteness
 TemplateConversionCorrectness PCUICCertifiedHeadComputation.

Section GuardProgress.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
 (compatible : annotation_recursive_compatibility (Σ := Σ))
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

Lemma template_type_forms_verdict Γ A B n m s r
 (left : C.deep_type Σ Γ A n s) (right : C.deep_type Σ Γ B m r) :
 template_verdict Σ Γ (tSort s) A B (normal_form_eqb Σ n m).
Proof.
 split.
 - intro equal. sq.
   exact (normal_derivation_comparison_sound wfΣ _ left Γ Γ A B m s r
     (normal_ctx_bridge_refl (typing_wf_local (C.deep_type_has_type Σ Γ A n s left)))
     left right equal).
 - intros [converted].
   exact (certified_type_chain_agreement wfΣ hNorm hInj hComparison Γ A B
     (chain_cons (existT _ s converted) (chain_nil Σ Γ B)) n m s r left right).
Qed.

Lemma template_singleton_plan_guard_verdict {Γ ci p c brs T}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (plan : template_singleton_plan declarations universes d) fuel answer
 (computed : template_compare_with fuel (template_compare_worker declarations universes fuel)
   (trans_local (D.ic_context d)) (Ast.tSort (singleton_plan_sort plan))
   (Sort.super (singleton_plan_sort plan))
   (trans (singleton_plan_left plan)) (trans (singleton_plan_right plan)) = Some answer) :
 template_verdict Σ (D.ic_context d) (tSort p.(psort)) (D.ic_left d) (D.ic_right d) answer.
Proof.
 pose proof (left := singleton_plan_left_sorting plan).
 pose proof (right := singleton_plan_right_sorting plan).
 pose proof (sorted := type_Sort Σ _ _ (typing_wf_local left) (typing_wf_sort wfΣ left)).
 pose proof (verdict := template_direct_verdict wfΣ hInj hNorm hComparison guards compatible translated fuel
   sorted left right computed).
 pose proof (left_old := (cumul_typing wfΣ _ Conv _ _ _ (singleton_plan_left_conversion plan)).2).
 apply (template_singleton_guard_correct wfΣ d typed (singleton_plan_left_conversion plan)
   (singleton_plan_branch_typing plan)).
 exact ((proj2 (template_verdict_retype wfΣ left_old left)) verdict).
Qed.

(** Once the guard returns, its answer is the retained certificates' boolean,
    including when the principal branch type or read sort has changed. *)
Lemma template_singleton_plan_guard_answer {Γ ci p c brs T nl nr s}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (plan : template_singleton_plan declarations universes d)
 (left : C.deep_type Σ (D.ic_context d) (D.ic_left d) nl s)
 (right : C.deep_type Σ (D.ic_context d) (D.ic_right d) nr s) fuel answer
 (computed : template_compare_with fuel (template_compare_worker declarations universes fuel)
   (trans_local (D.ic_context d)) (Ast.tSort (singleton_plan_sort plan))
   (Sort.super (singleton_plan_sort plan))
   (trans (singleton_plan_left plan)) (trans (singleton_plan_right plan)) = Some answer) :
 answer = normal_form_eqb Σ nl nr.
Proof.
 pose proof (verdict := template_singleton_plan_guard_verdict d typed plan fuel answer computed).
 pose proof (data := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
 pose proof (at_sort := (proj1 (template_verdict_retype wfΣ data.2.2.2.2.1
   (C.deep_type_has_type Σ _ _ _ _ left))) verdict).
 pose proof (normal := template_type_forms_verdict _ _ _ _ _ _ _ left right).
 destruct answer, (normal_form_eqb Σ nl nr); try reflexivity.
 - exfalso. discriminate ((proj2 normal) ((proj1 at_sort) eq_refl)).
 - exfalso. discriminate ((proj2 at_sort) ((proj1 normal) eq_refl)).
Qed.

(** Only definedness of this one guard comparison is required. Agreement
    fixes its boolean uniformly, so the same bound works at all later fuel. *)
Theorem template_singleton_plan_progress {Γ ci p c brs T nl nr s}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (plan : template_singleton_plan declarations universes d)
 (left : C.deep_type Σ (D.ic_context d) (D.ic_left d) nl s)
 (right : C.deep_type Σ (D.ic_context d) (D.ic_right d) nr s) result :
 template_queries_complete declarations universes (singleton_plan_queries plan) ->
 eventually (fun fuel => {answer : bool &
   template_compare_with fuel (template_compare_worker declarations universes fuel)
     (trans_local (D.ic_context d)) (Ast.tSort (singleton_plan_sort plan))
     (Sort.super (singleton_plan_sort plan))
     (trans (singleton_plan_left plan)) (trans (singleton_plan_right plan)) = Some answer}) ->
 (normal_form_eqb Σ nl nr = true -> eventually (fun fuel => template_whnf declarations universes fuel
   (trans_local Γ) (trans (D.ic_reduct d)) = Some result)) ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans (tCase ci p c brs)) =
   if normal_form_eqb Σ nl nr then Some result else Some (trans (tCase ci p c brs))).
Proof.
 intros ready [bound compared] continued.
 apply (singleton_plan_run plan (normal_form_eqb Σ nl nr) result ready); [|exact continued].
 exists bound. intros fuel enough. destruct (compared fuel enough) as [answer computed].
 rw -(template_singleton_plan_guard_answer d typed plan left right fuel answer computed).
 exact computed.
Qed.

(** A successful singleton guard also transfers bounds under a projection or
    relevant case, followed by any sequence of evaluation contexts. *)
Theorem template_singleton_iota_context_progress {Γ ci p c brs T nl nr s}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (plan : template_singleton_plan declarations universes d)
 (left : C.deep_type Σ (D.ic_context d) (D.ic_left d) nl s)
 (right : C.deep_type Σ (D.ic_context d) (D.ic_right d) nr s)
 (equal : normal_form_eqb Σ nl nr = true) frame frames endpoint result :
 template_head_frame_inspects declarations frame ->
 template_queries_complete declarations universes (singleton_plan_queries plan) ->
 eventually (fun fuel => {answer : bool &
   template_compare_with fuel (template_compare_worker declarations universes fuel)
     (trans_local (D.ic_context d)) (Ast.tSort (singleton_plan_sort plan))
     (Sort.super (singleton_plan_sort plan))
     (trans (singleton_plan_left plan)) (trans (singleton_plan_right plan)) = Some answer}) ->
 eventually (fun fuel => template_whnf declarations universes fuel
   (trans_local Γ) (trans (D.ic_reduct d)) = Some endpoint) ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (template_head_context_apply declarations (frame :: frames) (trans (D.ic_reduct d))) = Some result) ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (template_head_context_apply declarations (frame :: frames) (trans (tCase ci p c brs))) = Some result).
Proof.
 intros inspected ready compared continued.
 apply (template_head_inspecting_context_progress declarations universes (trans_local Γ)
   frame frames (trans (tCase ci p c brs)) (trans (D.ic_reduct d)) result inspected).
 apply (template_head_eventually_equal_value declarations universes (trans_local Γ) _ _ endpoint);
   [|exact continued].
 pose proof (progress := template_singleton_plan_progress d typed plan left right endpoint
   ready compared (fun _ => continued)).
 now rw equal in progress.
Qed.
End GuardProgress.

Section GuardQueries.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations} {universes : template_universe_comparison}.

(** Principal types can change the guard's syntax, but not its normal forms.
    These statements hold for every choice of normalization certificates. *)
Lemma template_singleton_guard_query_forms {Γ ci p c brs T nl nr s rL rR}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (plan : template_singleton_plan declarations universes d)
 (left : C.deep_type Σ (D.ic_context d) (D.ic_left d) nl s)
 (right : C.deep_type Σ (D.ic_context d) (D.ic_right d) nr s)
 (queryL : template_type_query (Σ := Σ) (D.ic_context d) (singleton_plan_left plan) rL)
 (queryR : template_type_query (Σ := Σ) (D.ic_context d) (singleton_plan_right plan) rR) :
 normal_form_eqb Σ nl (query_form queryL) = true /\
 normal_form_eqb Σ nr (query_form queryR) = true.
Proof.
 split.
 - exact (certified_type_chain_agreement wfΣ hNorm hInj hComparison _ _ _
     (chain_cons (existT _ p.(psort) (singleton_plan_left_conversion plan))
       (chain_nil Σ _ (singleton_plan_left plan)))
     _ _ _ _ left (template_query_certificate queryL)).
 - exact (certified_type_chain_agreement wfΣ hNorm hInj hComparison _ _ _
     (typing_unique wfΣ _ _ _ _ (template_singleton_body_typing wfΣ d typed)
       (singleton_plan_branch_typing plan))
     _ _ _ _ right (template_query_certificate queryR)).
Qed.

(** A rejected singleton keeps both guard forms in its neutral form. Each
    actual guard query therefore decreases the reader's form-size order. *)
Lemma template_singleton_neutral_guard_queries_lt
 {Γ ci p c brs T nl nr s rL rR S nparams nctx nret nbs nc}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (plan : template_singleton_plan declarations universes d)
 (left : C.deep_type Σ (D.ic_context d) (D.ic_left d) nl s)
 (right : C.deep_type Σ (D.ic_context d) (D.ic_right d) nr s)
 (queryL : template_type_query (Σ := Σ) (D.ic_context d) (singleton_plan_left plan) rL)
 (queryR : template_type_query (Σ := Σ) (D.ic_context d) (singleton_plan_right plan) rR)
 (parent : template_type_query (Σ := Σ) Γ (tCase ci p c brs) S)
 (form : query_form parent =
   nfCase ci.(ci_ind) ci.(ci_npar) ci.(ci_relevance) p.(psort)
     (normal_instance p.(puinst)) nparams nctx nret nbs nc
     (nfCons nl (nfCons nr nfNil))) :
 template_query_lt (template_pack_query queryL) (template_pack_query parent) /\
 template_query_lt (template_pack_query queryR) (template_pack_query parent).
Proof.
 destruct (template_singleton_guard_query_forms d typed plan left right queryL queryR)
   as [sameL sameR].
 pose proof (sizeL := normal_form_eqb_size _ _ _ sameL).
 pose proof (sizeR := normal_form_eqb_size _ _ _ sameR).
 split; apply template_query_form_decreases; rw form; cbn [nf_size]; lia.
Qed.
End GuardQueries.

Section CertifiedSingletons.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
 (compatible : annotation_recursive_compatibility (Σ := Σ))
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

Definition template_certified_singleton_plan {Γ ci p c brs}
 (d : C.irrelevant_case_data Σ Γ ci p c brs) :
 template_singleton_plan declarations universes (computational_case_data wfΣ Γ ci p c brs d) :=
 template_singleton_finite_plan wfΣ hInj hNorm translated universes
   (computational_case_data wfΣ Γ ci p c brs d) d.(C.ic_case_typing).

(** These are local progress rules for the two certified singleton states.
    Reader readiness and guard definedness are explicit recursive tasks. *)
Lemma template_certified_singleton_iota_progress {Γ ci p c brs nl nr}
 (d : C.irrelevant_case_data Σ Γ ci p c brs)
 (plan : template_singleton_plan declarations universes (computational_case_data wfΣ Γ ci p c brs d))
 (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
 (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
 (equal : normal_form_eqb Σ nl nr = true) result :
 template_queries_complete declarations universes (singleton_plan_queries plan) ->
 eventually (fun fuel => {answer : bool &
   template_compare_with fuel (template_compare_worker declarations universes fuel)
     (trans_local (C.ic_context d)) (Ast.tSort (singleton_plan_sort plan))
     (Sort.super (singleton_plan_sort plan))
     (trans (singleton_plan_left plan)) (trans (singleton_plan_right plan)) = Some answer}) ->
 eventually (fun fuel => template_whnf declarations universes fuel
   (trans_local Γ) (trans (C.ic_reduct d)) = Some result) ->
 eventually (fun fuel => template_whnf declarations universes fuel
   (trans_local Γ) (trans (tCase ci p c brs)) = Some result).
Proof.
 intros ready compared continued.
 pose proof (progress := template_singleton_plan_progress wfΣ hInj hNorm hComparison guards compatible
   translated (computational_case_data wfΣ Γ ci p c brs d) d.(C.ic_case_typing)
   plan left right result ready compared (fun _ => continued)).
 now rw equal in progress.
Qed.

Lemma template_certified_singleton_stuck_progress {Γ ci p c brs nl nr}
 (d : C.irrelevant_case_data Σ Γ ci p c brs)
 (plan : template_singleton_plan declarations universes (computational_case_data wfΣ Γ ci p c brs d))
 (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
 (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
 (different : normal_form_eqb Σ nl nr = false) :
 template_queries_complete declarations universes (singleton_plan_queries plan) ->
 eventually (fun fuel => {answer : bool &
   template_compare_with fuel (template_compare_worker declarations universes fuel)
     (trans_local (C.ic_context d)) (Ast.tSort (singleton_plan_sort plan))
     (Sort.super (singleton_plan_sort plan))
     (trans (singleton_plan_left plan)) (trans (singleton_plan_right plan)) = Some answer}) ->
 eventually (fun fuel => template_whnf declarations universes fuel
   (trans_local Γ) (trans (tCase ci p c brs)) = Some (trans (tCase ci p c brs))).
Proof.
 intros ready compared.
 pose proof (progress := template_singleton_plan_progress wfΣ hInj hNorm hComparison guards compatible
   translated (computational_case_data wfΣ Γ ci p c brs d) d.(C.ic_case_typing)
   plan left right (trans (tCase ci p c brs)) ready compared
   ltac:(intro equal; congruence)).
 now rw different in progress.
Qed.
End CertifiedSingletons.

Section ShortcutProgress.
Context {cf : checker_flags} {Σ : global_env_ext}
 {declarations : Ast.Env.global_declarations} {universes : template_universe_comparison}.

(** A syntax shortcut needs no recursive comparison bound, even though the
    reader dependencies and the reduct still need their own bounds. *)
Lemma template_singleton_plan_shortcut_progress {Γ ci p c brs}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (plan : template_singleton_plan declarations universes d) result :
 template_queries_complete declarations universes (singleton_plan_queries plan) ->
 eventually (fun fuel => TemplateSyntacticComparison.template_syntax_equal fuel
   (trans (singleton_plan_left plan)) (trans (singleton_plan_right plan)) = true) ->
 eventually (fun fuel => template_whnf declarations universes fuel
   (trans_local Γ) (trans (D.ic_reduct d)) = Some result) ->
 eventually (fun fuel => template_whnf declarations universes fuel
   (trans_local Γ) (trans (tCase ci p c brs)) = Some result).
Proof.
 intros ready [bound shortcut] continued.
 apply (singleton_plan_run plan true result ready); [|exact (fun _ => continued)].
 exists bound. intros fuel enough. unfold template_compare_with. now rw (shortcut fuel enough).
Qed.

Corollary template_singleton_plan_reflexive_progress {Γ ci p c brs}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (plan : template_singleton_plan declarations universes d) result :
 trans (singleton_plan_left plan) = trans (singleton_plan_right plan) ->
 template_queries_complete declarations universes (singleton_plan_queries plan) ->
 eventually (fun fuel => template_whnf declarations universes fuel
   (trans_local Γ) (trans (D.ic_reduct d)) = Some result) ->
 eventually (fun fuel => template_whnf declarations universes fuel
   (trans_local Γ) (trans (tCase ci p c brs)) = Some result).
Proof.
 intros same ready continued.
 apply (template_singleton_plan_shortcut_progress d plan result ready); [|exact continued].
 exists 0. intros fuel _. rw same. apply template_syntax_equal_refl.
Qed.

Corollary template_singleton_shortcut_context_progress {Γ ci p c brs}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (plan : template_singleton_plan declarations universes d) frame frames endpoint result :
 template_head_frame_inspects declarations frame ->
 template_queries_complete declarations universes (singleton_plan_queries plan) ->
 eventually (fun fuel => TemplateSyntacticComparison.template_syntax_equal fuel
   (trans (singleton_plan_left plan)) (trans (singleton_plan_right plan)) = true) ->
 eventually (fun fuel => template_whnf declarations universes fuel
   (trans_local Γ) (trans (D.ic_reduct d)) = Some endpoint) ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (template_head_context_apply declarations (frame :: frames) (trans (D.ic_reduct d))) = Some result) ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (template_head_context_apply declarations (frame :: frames) (trans (tCase ci p c brs))) = Some result).
Proof.
 intros inspected ready shortcut continued.
 apply (template_head_inspecting_context_progress declarations universes (trans_local Γ)
   frame frames (trans (tCase ci p c brs)) (trans (D.ic_reduct d)) result inspected).
 apply (template_head_eventually_equal_value declarations universes (trans_local Γ) _ _ endpoint);
   [|exact continued].
 exact (template_singleton_plan_shortcut_progress d plan endpoint ready shortcut continued).
Qed.
End ShortcutProgress.


From MetaRocq.SafeChecker Require Import TemplateConversionSortProgress TemplateConversionQueryResidual.
From Equations Require Import Equations.

Section TypeHeadSingletons.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations} {universes : template_universe_comparison}.

Lemma template_singleton_type_left {Γ ci p c brs s}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) (tSort s))
 (plan : template_singleton_plan declarations universes d) :
 cumulSpec0 typing Σ (D.ic_context d) Conv (singleton_plan_left plan) (tSort s) (tSort p.(psort)).
Proof.
 pose proof (data := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
 destruct (ComputationalCertification.certification_case_parts wfΣ
   d.(D.ic_declared) d.(D.ic_constraints) typed) as [returned [scrutinee [side rest]]].
 pose proof (sorted := case_type_sorting (wfΣ := wfΣ) d.(D.ic_declared) returned side scrutinee).
 pose proof (converted := ComputationalSoundness.chain_comparison_at_sort wfΣ
   (typing_unique wfΣ Γ _ _ _ data.2.2.1 typed) sorted).
 pose proof (lifted := weakening_cumulSpec0_0 (wfΣ := wfΣ) data.2.2.2.1
   (typing_closed_context (wfΣ := wfΣ) typed) converted).
 change (cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) (tSort s) (tSort p.(psort))) in lifted.
 eapply cumul_Trans.
 - exact (wf_local_closed_context (wfΣ := wfΣ) data.2.2.2.1).
 - exact (cumul_Sym typing Σ _ Conv _ _ _ (singleton_plan_left_conversion plan)).
 - exact lifted.
Qed.
End TypeHeadSingletons.

Section GuardPlan.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

Theorem template_singleton_type_guard_finite_plan {Γ ci p c brs s}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) (tSort s))
 (plan : template_singleton_plan declarations universes d) :
 {queries : list (template_packed_query (Σ := Σ)) &
   template_queries_complete declarations universes queries ->
   template_queries_complete declarations universes (singleton_plan_queries plan) *
   eventually (fun fuel => {answer : bool &
     template_compare_with fuel (template_compare_worker declarations universes fuel)
       (trans_local (D.ic_context d)) (Ast.tSort (singleton_plan_sort plan))
       (Sort.super (singleton_plan_sort plan))
       (trans (singleton_plan_left plan)) (trans (singleton_plan_right plan)) = Some answer})}.
Proof.
 pose (queryL := template_query_of_typing wfΣ hNorm _ _ _ (singleton_plan_left_sorting plan)).
 pose (queryR := template_query_of_typing wfΣ hNorm _ _ _ (singleton_plan_right_sorting plan)).
 exists (singleton_plan_queries plan ++
   template_query_requirements wfΣ hInj hNorm declarations universes translated queryL ++
   template_query_requirements wfΣ hInj hNorm declarations universes translated queryR).
 intro ready. split.
 - exact (template_queries_left _ _ _ _ ready).
 - apply (template_sort_query_comparison_defined wfΣ hInj hNorm hComparison declarations
     (singleton_plan_sort plan) queryL queryR
     (conversion_retype wfΣ (template_singleton_type_left wfΣ d typed plan)
       (singleton_plan_left_sorting plan))).
   + apply (template_query_requirements_complete wfΣ hInj hNorm declarations universes translated queryL).
     exact (template_queries_left _ _ _ _ (template_queries_right _ _ _ _ ready)).
   + apply (template_query_requirements_complete wfΣ hInj hNorm declarations universes translated queryR).
     exact (template_queries_right _ _ _ _ (template_queries_right _ _ _ _ ready)).
Qed.
End GuardPlan.

Section TypeSingletonProgress.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
 (compatible : annotation_recursive_compatibility (Σ := Σ))
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

(** For a singleton used as a type, finite reader readiness suffices to
    decide the guard. No recursive comparison-progress premise is needed. *)
Theorem template_singleton_type_finite_progress_plan {Γ ci p c brs s nl nr r}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) (tSort s))
 (plan : template_singleton_plan declarations universes d)
 (left : C.deep_type Σ (D.ic_context d) (D.ic_left d) nl r)
 (right : C.deep_type Σ (D.ic_context d) (D.ic_right d) nr r) :
 {queries : list (template_packed_query (Σ := Σ)) & forall result,
   template_queries_complete declarations universes queries ->
   (normal_form_eqb Σ nl nr = true ->
     eventually (fun fuel => template_whnf declarations universes fuel
       (trans_local Γ) (trans (D.ic_reduct d)) = Some result)) ->
   eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
     (trans (tCase ci p c brs)) =
     if normal_form_eqb Σ nl nr then Some result else Some (trans (tCase ci p c brs)))}.
Proof.
 destruct (template_singleton_type_guard_finite_plan wfΣ hInj hNorm hComparison translated d typed plan)
   as [queries run].
 exists queries. intros result ready continued. destruct (run ready) as [readers compared].
 exact (template_singleton_plan_progress wfΣ hInj hNorm hComparison guards compatible translated
   d typed plan left right result readers compared continued).
Qed.
End TypeSingletonProgress.

Section SingletonQueryPlans.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
 (compatible : annotation_recursive_compatibility (Σ := Σ))
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

(** Expand an accepted singleton type query into reader dependencies and a
    query for the reduct. The supplied reduct query can retain the original
    reduction tail; its normalization certificate need not be chosen afresh. *)
Theorem template_singleton_iota_query_plan {Γ ci p c brs nl nr s r}
 (d : C.irrelevant_case_data Σ Γ ci p c brs)
 (plan : template_singleton_plan declarations universes (computational_case_data wfΣ Γ ci p c brs d))
 (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
 (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
 (equal : normal_form_eqb Σ nl nr = true)
 (source : template_type_query (Σ := Σ) Γ (tCase ci p c brs) s)
 (target : template_type_query (Σ := Σ) Γ (C.ic_reduct d) r) :
 {queries : list (template_packed_query (Σ := Σ)) &
   template_queries_complete declarations universes queries ->
   template_query_complete declarations universes (template_pack_query source)}.
Proof.
 destruct (template_singleton_type_guard_finite_plan wfΣ hInj hNorm hComparison translated
   (computational_case_data wfΣ Γ ci p c brs d) (template_query_source_typing source) plan)
   as [queries run].
 exists (queries ++ template_query_requirements wfΣ hInj hNorm declarations universes translated target).
 intro ready. destruct (run (template_queries_left _ _ _ _ ready)) as [readers compared].
 apply (template_query_progress_prefix wfΣ hInj hNorm declarations universes source target
   (C.dn_red_step Σ Γ _ _ _ (C.dn_iota_irrel Σ Γ ci p c brs d nl nr left right equal)
     (C.dn_red_refl Σ Γ (C.ic_reduct d)))).
 - intro raw. exact (template_certified_singleton_iota_progress wfΣ hInj hNorm hComparison
     guards compatible translated d plan left right equal raw readers compared).
 - apply (template_query_requirements_complete wfΣ hInj hNorm declarations universes translated target).
   exact (template_queries_right _ _ _ _ ready).
Qed.

(** A rejected singleton needs only its reader dependencies. Its retained
    neutrality certificate identifies the queried endpoint with the source. *)
Theorem template_singleton_stuck_query_plan {Γ ci p c brs nl nr s}
 (d : C.irrelevant_case_data Σ Γ ci p c brs)
 (plan : template_singleton_plan declarations universes (computational_case_data wfΣ Γ ci p c brs d))
 (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
 (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
 (different : normal_form_eqb Σ nl nr = false)
 (source : template_type_query (Σ := Σ) Γ (tCase ci p c brs) s) :
 {queries : list (template_packed_query (Σ := Σ)) &
   template_queries_complete declarations universes queries ->
   template_query_complete declarations universes (template_pack_query source)}.
Proof.
 destruct (template_singleton_type_guard_finite_plan wfΣ hInj hNorm hComparison translated
   (computational_case_data wfΣ Γ ci p c brs d) (template_query_source_typing source) plan)
   as [queries run].
 exists queries. intro ready. destruct (run ready) as [readers compared].
 apply (template_query_progress_stable wfΣ hInj hNorm declarations universes source
   (C.dn_whnf_ne Σ Γ _ (C.dn_whne_case_irrel Σ Γ ci p c brs d nl nr left right different))).
 exact (template_certified_singleton_stuck_progress wfΣ hInj hNorm hComparison
   guards compatible translated d plan left right different readers compared).
Qed.
End SingletonQueryPlans.

Section SingletonQueryExpansion.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
 (compatible : annotation_recursive_compatibility (Σ := Σ))
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

Definition template_query_singleton_step_plan {Γ A B s r}
 (step : C.whred1 Σ Γ A B)
 (source : template_type_query (Σ := Σ) Γ A s)
 (target : template_type_query (Σ := Σ) Γ B r) :
 option ({queries : list (template_packed_query (Σ := Σ)) &
   template_queries_complete declarations universes queries ->
   template_query_complete declarations universes (template_pack_query source)}).
Proof.
 unfold C.whred1 in step. depelim step.
 all: first
   [ lazymatch goal with
     | d : C.irrelevant_case_data _ _ _ _ _ _ |- _ =>
       refine (Some _);
       eapply (template_singleton_iota_query_plan wfΣ hInj hNorm hComparison guards compatible translated
         d (template_certified_singleton_plan wfΣ hInj hNorm translated d)); eassumption
     end
   | exact None ].
Defined.

(** Automatically expand a query whose first retained step is singleton iota.
    The reduct query has a proved decrease. Other inferred reader queries
    remain explicit dependencies; this result does not assert their decrease. *)
Definition template_query_singleton_expansion {Γ A s}
 (source : template_type_query (Σ := Σ) Γ A s) :
 option ({B : term & {target : template_type_query (Σ := Σ) Γ B s &
   template_query_lt (template_pack_query target) (template_pack_query source) *
   {queries : list (template_packed_query (Σ := Σ)) &
     template_queries_complete declarations universes queries ->
     template_query_complete declarations universes (template_pack_query source)}}}).
Proof.
 destruct (template_query_first_step wfΣ hInj hNorm hComparison source)
   as [[B [target [[step same] smaller]]]|]; [|exact None].
 destruct (template_query_singleton_step_plan step source target) as [plan|]; [|exact None].
 exact (Some (B; target; (smaller, plan))).
Defined.

(** Singleton iota is recognized, rather than merely handled conditionally
    on an expansion having been returned. *)
Lemma template_query_singleton_expansion_available Γ ci p c brs
 (d : C.irrelevant_case_data Σ Γ ci p c brs) nl nr
 (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
 (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
 (equal : normal_form_eqb Σ nl nr = true) H s n
 (sorted : typing Σ Γ (tCase ci p c brs) (tSort s))
 (tail : C.whred Σ Γ (C.ic_reduct d) H) (stopped : C.whnf Σ Γ H)
 (converted : cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) H (tSort s))
 (normal : C.deep_type_whnf Σ Γ H n s) :
 let source : template_type_query (Σ := Σ) Γ (tCase ci p c brs) s :=
   {| query_head := H; query_form := n;
      query_reduction := C.dn_red_type Σ Γ _ H s sorted
        (C.dn_red_step Σ Γ _ (C.ic_reduct d) H
          (C.dn_iota_irrel Σ Γ ci p c brs d nl nr left right equal) tail)
        stopped converted;
      query_normal := normal |} in
 {expansion : _ & template_query_singleton_expansion source = Some expansion}.
Proof. intro source. eexists. reflexivity. Qed.

Definition template_query_singleton_neutral_expansion {Γ A s}
 (neutral : C.whne Σ Γ A) (source : template_type_query (Σ := Σ) Γ A s) :
 option ({queries : list (template_packed_query (Σ := Σ)) &
   template_queries_complete declarations universes queries ->
   template_query_complete declarations universes (template_pack_query source)}).
Proof.
 unfold C.whne in neutral. depelim neutral.
 all: first
   [ lazymatch goal with
     | d : C.irrelevant_case_data _ _ _ _ _ _ |- _ =>
       refine (Some _);
       eapply (template_singleton_stuck_query_plan wfΣ hInj hNorm hComparison guards compatible translated
         d (template_certified_singleton_plan wfΣ hInj hNorm translated d)); eassumption
     end
   | exact None ].
Defined.

Lemma template_query_singleton_neutral_expansion_available {Γ ci p c brs nl nr s}
 (d : C.irrelevant_case_data Σ Γ ci p c brs)
 (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
 (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
 (different : normal_form_eqb Σ nl nr = false)
 (source : template_type_query (Σ := Σ) Γ (tCase ci p c brs) s) :
 {expansion : _ & template_query_singleton_neutral_expansion
   (C.dn_whne_case_irrel Σ Γ ci p c brs d nl nr left right different) source = Some expansion}.
Proof. eexists. reflexivity. Qed.
End SingletonQueryExpansion.
