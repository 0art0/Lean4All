(* Distributed under the terms of the MIT license. *)
(** Ranked progress of readers, sorts, singletons, applications and comparisons.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

(** * [TemplateConversionQueryResidual] *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICClosedTyp PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICComputationalNormalCertification.
From MetaRocq.SafeChecker Require TemplateConversionHeadRanks PCUICCertifiedHeadComputation PCUICCertifiedNormalComputation.
From Equations Require Equations.
From Stdlib Require ssreflect ssrbool Lia.
Module TemplateConversionQueryResidual.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Remove a retained head step without selecting another normalization witness. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICClosedTyp PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICComputationalNormalCertification.
Import TemplateConversionHeadRanks.TemplateConversionReaderPlan TemplateConversionHeadRanks.TemplateConversionReaderOrder PCUICCertifiedHeadComputation PCUICCertifiedNormalComputation.
Import Equations.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section ResidualQueries.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).

Definition template_query_step_conversion {Γ A B s}
 (query : template_type_query (Σ := Σ) Γ A s) (step : C.whred1 Σ Γ A B) :
 cumulSpec0 typing Σ Γ Conv A B (tSort s).
Proof.
 pose proof (source := template_query_source_typing query).
 pose proof (computed := certified_head_derivation_computation wfΣ hNorm hInj
   (certified_type_computation wfΣ hNorm hInj hComparison) _ step _ source).
 exact (ComputationalCertification.computation_step_sound wfΣ hInj computed source).2.
Defined.

Definition template_query_after_step {Γ A B s}
 (query : template_type_query (Σ := Σ) Γ A s)
 (step : C.whred1 Σ Γ A B) (tail : C.whred Σ Γ B (query_head query))
 (stopped : C.whnf Σ Γ (query_head query)) :
 template_type_query (Σ := Σ) Γ B s.
Proof.
 pose proof (converted := template_query_step_conversion query step).
 refine {| query_head := query_head query; query_form := query_form query;
   query_normal := query_normal query;
   query_reduction := C.dn_red_type Σ Γ B (query_head query) s
     (cumul_typing wfΣ _ Conv _ _ _ converted).2 tail stopped _ |}.
 eapply cumul_Trans.
 - exact (wf_local_closed_context (wfΣ := wfΣ) (typing_wf_local (template_query_source_typing query))).
 - exact (cumul_Sym typing Σ Γ Conv _ _ _ converted).
 - exact (template_query_conversion query).
Defined.

Lemma template_query_after_step_form {Γ A B s}
 (query : template_type_query (Σ := Σ) Γ A s)
 (step : C.whred1 Σ Γ A B) (tail : C.whred Σ Γ B (query_head query))
 (stopped : C.whnf Σ Γ (query_head query)) :
 query_form (template_query_after_step query step tail stopped) = query_form query.
Proof. reflexivity. Qed.

(** The residual is smaller when the removed step is the first step of the
    source certificate, rather than merely another path to the same head. *)
Lemma template_query_after_first_step_lt Γ A B H s n
 (sorted : typing Σ Γ A (tSort s))
 (step : C.whred1 Σ Γ A B) (tail : C.whred Σ Γ B H) (stopped : C.whnf Σ Γ H)
 (converted : cumulSpec0 typing Σ Γ Conv A H (tSort s))
 (normal : C.deep_type_whnf Σ Γ H n s) :
 let source : template_type_query (Σ := Σ) Γ A s :=
   {| query_head := H; query_form := n;
      query_reduction := C.dn_red_type Σ Γ A H s sorted
        (C.dn_red_step Σ Γ A B H step tail) stopped converted;
      query_normal := normal |} in
 template_query_lt (template_pack_query (template_query_after_step source step tail stopped))
   (template_pack_query source).
Proof.
 intro source. apply template_query_retained_decreases; [reflexivity|].
 unfold template_query_after_step.
 apply template_query_residual_decreases.
Qed.

(** Expose the first step and retain the exact reduction tail and endpoint
    certificate. The returned decrease is independent of certificate padding. *)
Definition template_query_first_step {Γ A s} (source : template_type_query (Σ := Σ) Γ A s) :
 option ({B : term & {target : template_type_query (Σ := Σ) Γ B s &
   C.whred1 Σ Γ A B *
   (query_head target = query_head source) *
   template_query_lt (template_pack_query target) (template_pack_query source)}}).
Proof.
 destruct source as [H n reduction normal].
 unfold C.deep_red_type in reduction. depelim reduction.
 rename reduction2 into stopped. rename reduction1 into prefix. depelim prefix.
 - exact None.
 - let parent := constr:({| query_head := H; query_form := n;
       query_reduction := C.dn_red_type Σ Γ A H s t
         (C.dn_red_step Σ Γ A u H prefix1 prefix2) stopped c;
       query_normal := normal |}) in
   refine (Some (u; template_query_after_step parent prefix1 prefix2 stopped; _)).
   split; [split; [exact prefix1|reflexivity]|].
   apply template_query_after_first_step_lt.
Defined.
End ResidualQueries.
End TemplateConversionQueryResidual.

(** * [TemplateConversionSortProgress] *)
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require PCUICNormalRenaming PCUICComputationalNormalSound PCUICNormalSound PCUICNormalComplete.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations TemplateMetadataCompleteness.
From Equations.Prop Require DepElim.
Module TemplateConversionSortProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Sort-headed comparisons need weak-head bounds, without recursive comparison. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICWfUniverses PCUICAlphaAdmissible PCUICClosedTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
Import PCUICNormalRenaming PCUICComputationalNormalSound PCUICNormalSound.


Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts TemplateConversionHeadRanks.TemplateConversionTypeHeadShape TemplateConversionHeadRanks.TemplateConversionReaderPlan TemplateConversionHeadRanks.TemplateConversionReaderOrder TemplateConversionFoundations.TemplateConversionCorrectness TemplateMetadataCompleteness.
Import ssreflect ssrbool Lia.
Import DepElim.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section RawComparison.
Context (declarations : Ast.Env.global_declarations) (constraints : UnivConstraintSet.t).
Local Abbreviation universes := (template_constraint_universes constraints).

Lemma template_neutral_sort_head_defined fuel Γ s h :
 template_supported_type_view h ->
 {answer : bool & template_compare_neutral declarations universes (S fuel) Γ (Ast.tSort s) h = Some answer}.
Proof.
 intro supported. destruct h;
   cbn [template_supported_type_view template_supported_type_head AstUtils.decompose_app] in supported;
   try contradiction.
 all: cbn [template_compare_neutral];
   destruct (TemplateSyntacticComparison.template_syntax_equal (S fuel) (Ast.tSort s) _);
   eexists; reflexivity.
Qed.

Lemma template_worker_sort_head_defined fuel Γ read_sort t u sl h
 (left : template_whnf declarations universes (S fuel) Γ t = Some (Ast.tSort sl))
 (right : template_whnf declarations universes (S fuel) Γ u = Some h)
 (supported : template_supported_type_view h) :
 {answer : bool & template_compare_worker declarations universes (S (S fuel)) Γ
   (Ast.tSort read_sort) (Sort.super read_sort) t u = Some answer}.
Proof.
 change ({answer : bool & template_compare_step declarations universes
   (template_whnf declarations universes (S fuel))
   (template_compare_with (S fuel) (template_compare_worker declarations universes (S fuel)))
   (template_compare_neutral declarations universes (S fuel)) Γ
   (Ast.tSort read_sort) (Sort.super read_sort) t u = Some answer}).
 unfold template_compare_step.
 assert (assigned : template_whnf declarations universes (S fuel) Γ (Ast.tSort read_sort) =
   Some (Ast.tSort read_sort)) by reflexivity.
 rw assigned. cbv beta iota zeta. rw left. cbv beta iota zeta. rw right.
 cbn [AstUtils.decompose_app].
 destruct h; try exact (template_neutral_sort_head_defined fuel Γ sl _ supported).
 all: eexists; reflexivity.
Qed.

Theorem template_sort_head_comparison_defined Γ read_sort t u sl h :
 template_supported_type_view h ->
 eventually (fun fuel => template_whnf declarations universes fuel Γ t = Some (Ast.tSort sl)) ->
 eventually (fun fuel => template_whnf declarations universes fuel Γ u = Some h) ->
 eventually (fun fuel => {answer : bool &
   template_compare_with fuel (template_compare_worker declarations universes fuel)
     Γ (Ast.tSort read_sort) (Sort.super read_sort) t u = Some answer}).
Proof.
 intros supported read_left read_right.
 destruct (eventually_pair _ _ read_left read_right) as [bound read].
 exists (S (S bound)). intros [|[|fuel]] enough; try lia.
 unfold template_compare_with.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S (S fuel)) t u);
   [exists true; reflexivity|].
 assert (relevant : Sort.is_sprop (Sort.super read_sort) = false) by (destruct read_sort; reflexivity).
 rw relevant. destruct (read (S fuel) ltac:(lia)) as [left right].
 exact (template_worker_sort_head_defined fuel Γ read_sort t u sl h left right supported).
Qed.
End RawComparison.

Section QueryComparison.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (declarations : Ast.Env.global_declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

(** The query's head is determined by sort injectivity. Its certificate may
    have been obtained independently of the conversion to the sort. *)
Lemma template_query_sort_head {Γ A r s}
 (query : template_type_query (Σ := Σ) Γ A r)
 (converted : cumulSpec0 typing Σ Γ Conv A (tSort s) (tSort r)) :
 {sr : sort & query_head query = tSort sr}.
Proof.
 assert (at_head : cumulSpec0 typing Σ Γ Conv (tSort s) (query_head query) (tSort r)).
 { eapply cumul_Trans.
   - exact (wf_local_closed_context (wfΣ := wfΣ) (typing_wf_local (cumul_typing wfΣ _ Conv _ _ _ converted).1)).
   - exact (cumul_Sym typing Σ Γ Conv _ _ _ converted).
   - exact (template_query_conversion query). }
 destruct (PCUICNormalComplete.whnf_conv_sort wfΣ hInj
   (template_query_head_normal query) at_head) as [sr [form related]].
 now exists sr.
Qed.

(** A sort-headed query has the smallest possible form size, independently
    of its reduction prefix and the normalization witness chosen for it. *)
Lemma template_query_sort_form_size {Γ A r s}
 (query : template_type_query (Σ := Σ) Γ A r)
 (converted : cumulSpec0 typing Σ Γ Conv A (tSort s) (tSort r)) :
 nf_size (query_form query) = 1.
Proof.
 destruct (template_query_sort_head query converted) as [sr shape].
 pose proof (normal := query_normal query). rw shape in normal.
 unfold C.deep_type_whnf in normal. depelim normal.
 - now rw H.
 - exfalso.
   pose proof (PCUICNormalComplete.whne_not_value_former _ _ normal1) as impossible.
   discriminate impossible.
Qed.

(** The final head query made by a sort reader normalizes the inferred
    type of a type. Its form is a sort even when inference does not return
    the syntactically assigned sort. *)
Lemma template_sort_reader_query_form_size {Γ A X s r}
 (typed : typing Σ Γ A (tSort s)) (inferred : typing Σ Γ A X)
 (query : template_type_query (Σ := Σ) Γ X r) :
 nf_size (query_form query) = 1.
Proof.
 apply (template_query_sort_form_size query (s := s)).
 apply (conversion_retype wfΣ (A := tSort (Sort.super s))).
 - apply cumul_Sym.
   apply (ComputationalSoundness.typing_types_comparison wfΣ typed inferred).
   apply type_Sort; [exact (typing_wf_local typed)|exact (typing_wf_sort wfΣ typed)].
 - exact (template_query_source_typing query).
Qed.

Lemma template_sort_reader_query_lt {Γ A X s r Δ B u}
 (typed : typing Σ Γ A (tSort s)) (inferred : typing Σ Γ A X)
 (child : template_type_query (Σ := Σ) Γ X r)
 (parent : template_type_query (Σ := Σ) Δ B u)
 (composite : 1 < nf_size (query_form parent)) :
 template_query_lt (template_pack_query child) (template_pack_query parent).
Proof.
 apply template_query_form_decreases.
 rw (template_sort_reader_query_form_size typed inferred child). exact composite.
Qed.

Theorem template_sort_query_comparison_defined {Γ A B rL rR s} read_sort
 (queryL : template_type_query (Σ := Σ) Γ A rL)
 (queryR : template_type_query (Σ := Σ) Γ B rR)
 (converted : cumulSpec0 typing Σ Γ Conv A (tSort s) (tSort rL)) :
 template_query_complete declarations universes (template_pack_query queryL) ->
 template_query_complete declarations universes (template_pack_query queryR) ->
 eventually (fun fuel => {answer : bool &
   template_compare_with fuel (template_compare_worker declarations universes fuel)
     (trans_local Γ) (Ast.tSort read_sort) (Sort.super read_sort)
     (trans A) (trans B) = Some answer}).
Proof.
 intros read_left read_right.
 destruct (template_query_sort_head queryL converted) as [sr form].
 apply (template_sort_head_comparison_defined declarations Σ (trans_local Γ) read_sort
   (trans A) (trans B) sr (trans (query_head queryR))).
 - exact (template_certified_type_head_supported wfΣ hInj hNorm hComparison
     (cumul_typing wfΣ _ Conv _ _ _ (template_query_conversion queryR)).2
     (template_query_head_normal queryR)).
 - change (eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
     (trans A) = Some (trans (tSort sr)))).
   now rw -form.
 - exact read_right.
Qed.
End QueryComparison.
End TemplateConversionSortProgress.

(** * [TemplateConversionSingletonProgress] *)
From MetaRocq.PCUIC Require PCUICAnnotatedTypingUnique PCUICConversionChain PCUICCases PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormal.
From MetaRocq.SafeChecker Require TemplateConversionAgreements TemplateConversionVerdicts TemplateFixpointCompleteness PCUICNormalizationCompleteness.
Module TemplateConversionSingletonProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Reader dependencies and guard progress for singleton elimination. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICConversionChain PCUICAlphaAdmissible PCUICCases PCUICWfUniverses PCUICAnnotatedSpine PCUICClosedTyp.
Import PCUICContextConversionTyp PCUICWeakeningTyp.
Import PCUICDeepNormal PCUICNormalCertificate PCUICNormalSound PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalRenaming PCUICComputationalNormalSound PCUICComputationalNormalCertification.


Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionCase TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionAgreements.TemplateConversionSingleton TemplateConversionFoundations.TemplateConversionComparison TemplateConversionHeadRanks.TemplateConversionReaderPlan TemplateConversionHeadRanks.TemplateConversionReaderOrder TemplateMetadataCompleteness TemplateConversionHeadRanks.TemplateConversionCongruenceProgress.
Import ssreflect ssrbool Lia.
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
 singleton_plan_left_conversion : cumulSpec0 typing Σ (D.ic_context d) Conv
   (D.ic_left d) singleton_plan_left (tSort p.(psort));
 singleton_plan_right_conversion : cumulSpec0 typing Σ (D.ic_context d) Conv
   (D.ic_right d) singleton_plan_right (tSort p.(psort));
 singleton_plan_left_sorting : typing Σ (D.ic_context d) singleton_plan_left (tSort singleton_plan_sort);
 singleton_plan_right_sorting : typing Σ (D.ic_context d) singleton_plan_right (tSort singleton_plan_sort);
 singleton_plan_run : forall guard result,
   eventually (fun fuel => template_compare_with fuel (template_compare_worker declarations universes fuel)
     (trans_local (D.ic_context d)) (Ast.tSort singleton_plan_sort) (Sort.super singleton_plan_sort)
     (trans singleton_plan_left) (trans singleton_plan_right) = Some guard) ->
   (constructor_fields_are_proofs d.(D.ic_cdecl) && guard = true -> eventually (fun fuel => template_whnf declarations universes fuel
     (trans_local Γ) (trans (D.ic_reduct d)) = Some result)) ->
   eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
     (trans (tCase ci p c brs)) = if constructor_fields_are_proofs d.(D.ic_cdecl) && guard then Some result else Some (trans (tCase ci p c brs)))
}.
End Plans.
Arguments singleton_plan_left {cf Σ declarations universes Γ ci p c brs d} _.
Arguments singleton_plan_right {cf Σ declarations universes Γ ci p c brs d} _.
Arguments singleton_plan_sort {cf Σ declarations universes Γ ci p c brs d} _.
Arguments singleton_plan_left_conversion {cf Σ declarations universes Γ ci p c brs d} _.
Arguments singleton_plan_right_conversion {cf Σ declarations universes Γ ci p c brs d} _.
Arguments singleton_plan_left_sorting {cf Σ declarations universes Γ ci p c brs d} _.
Arguments singleton_plan_right_sorting {cf Σ declarations universes Γ ci p c brs d} _.
Arguments singleton_plan_run {cf Σ declarations universes Γ ci p c brs d} _ guard result _ _.

Section Construction.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).

(** The motive and declared branch type determine the guard inputs without
    a reader call. The source sort is used only to prove the plan correct. *)
Theorem template_singleton_finite_plan {Γ ci p c brs T}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) T) :
 template_singleton_plan declarations universes d.
Proof.
 pose proof (data := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
 refine {| singleton_plan_left := D.ic_left d; singleton_plan_right := D.ic_right d;
   singleton_plan_sort := p.(psort);
   singleton_plan_left_conversion := cumul_Refl typing Σ _ Conv _ _ data.2.2.2.2.1;
   singleton_plan_right_conversion := cumul_Refl typing Σ _ Conv _ _ data.2.2.2.2.2;
   singleton_plan_left_sorting := data.2.2.2.2.1;
   singleton_plan_right_sorting := data.2.2.2.2.2 |}.
 destruct (template_declared_inductive wfΣ translated d.(D.ic_declared))
   as [rawmd [rawid [[block body] lookup]]].
 intros guard result compared continued.
 exact (template_singleton_eventually universes d result body lookup
   (template_singleton_motive_application wfΣ d typed block body)
   (template_singleton_branch_application wfΣ d typed block body) compared continued).
Defined.
End Construction.

Import TemplateConversionVerdicts.TemplateConversionCompleteness TemplateFixpointCompleteness PCUICNormalizationCompleteness TemplateConversionFoundations.TemplateConversionCorrectness PCUICCertifiedHeadComputation.

Section GuardProgress.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
 (compatible : @PCUICGuardAnnotationInterface.GuardAnnotationInvariant cf)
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
   (singleton_plan_right_conversion plan)).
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
 eventually (fun fuel => {answer : bool &
   template_compare_with fuel (template_compare_worker declarations universes fuel)
     (trans_local (D.ic_context d)) (Ast.tSort (singleton_plan_sort plan))
     (Sort.super (singleton_plan_sort plan))
     (trans (singleton_plan_left plan)) (trans (singleton_plan_right plan)) = Some answer}) ->
 (normal_case_guard Σ d.(D.ic_cdecl) nl nr = true -> eventually (fun fuel => template_whnf declarations universes fuel
   (trans_local Γ) (trans (D.ic_reduct d)) = Some result)) ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans (tCase ci p c brs)) =
   if normal_case_guard Σ d.(D.ic_cdecl) nl nr then Some result else Some (trans (tCase ci p c brs))).
Proof.
 intros [bound compared] continued.
 unfold normal_case_guard.
 apply (singleton_plan_run plan (normal_form_eqb Σ nl nr) result); [|exact continued].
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
 (equal : normal_case_guard Σ d.(D.ic_cdecl) nl nr = true) frame frames endpoint result :
 template_head_frame_inspects declarations frame ->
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
 intros inspected compared continued.
 apply (template_head_inspecting_context_progress declarations universes (trans_local Γ)
   frame frames (trans (tCase ci p c brs)) (trans (D.ic_reduct d)) result inspected).
 apply (template_head_eventually_equal_value declarations universes (trans_local Γ) _ _ endpoint);
   [|exact continued].
 pose proof (progress := template_singleton_plan_progress d typed plan left right endpoint
   compared (fun _ => continued)).
 now rw equal in progress.
Qed.
End GuardProgress.

Section GuardQueries.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations} {universes : template_universe_comparison}.

(** Computing the guard inputs can change their syntax, but not their normal forms.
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
     (chain_cons (existT _ p.(psort) (singleton_plan_right_conversion plan))
       (chain_nil Σ _ (singleton_plan_right plan)))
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
 (compatible : @PCUICGuardAnnotationInterface.GuardAnnotationInvariant cf)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

Definition template_certified_singleton_plan {Γ ci p c brs}
 (d : C.irrelevant_case_data Σ Γ ci p c brs) :
 template_singleton_plan declarations universes (computational_case_data wfΣ Γ ci p c brs d) :=
 template_singleton_finite_plan wfΣ translated universes
   (computational_case_data wfΣ Γ ci p c brs d) d.(C.ic_case_typing).

(** The guard's runtime operands are exactly the operands retained in its
    certified step, including their unreduced motive applications. *)
Lemma template_certified_singleton_plan_left {Γ ci p c brs}
 (d : C.irrelevant_case_data Σ Γ ci p c brs) :
 singleton_plan_left (template_certified_singleton_plan d) = C.ic_left d.
Proof. reflexivity. Qed.

Lemma template_certified_singleton_plan_right {Γ ci p c brs}
 (d : C.irrelevant_case_data Σ Γ ci p c brs) :
 singleton_plan_right (template_certified_singleton_plan d) = C.ic_right d.
Proof. reflexivity. Qed.

(** These are local progress rules for the two certified singleton states.
    Guard definedness is the remaining recursive task. *)
Lemma template_certified_singleton_iota_progress {Γ ci p c brs nl nr}
 (d : C.irrelevant_case_data Σ Γ ci p c brs)
 (plan : template_singleton_plan declarations universes (computational_case_data wfΣ Γ ci p c brs d))
 (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
 (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
 (equal : normal_case_guard Σ d.(C.ic_cdecl) nl nr = true) result :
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
 intros compared continued.
 pose proof (progress := template_singleton_plan_progress wfΣ hInj hNorm hComparison guards compatible
   translated (computational_case_data wfΣ Γ ci p c brs d) d.(C.ic_case_typing)
   plan left right result compared (fun _ => continued)).
 now rw equal in progress.
Qed.

Lemma template_certified_singleton_stuck_progress {Γ ci p c brs nl nr}
 (d : C.irrelevant_case_data Σ Γ ci p c brs)
 (plan : template_singleton_plan declarations universes (computational_case_data wfΣ Γ ci p c brs d))
 (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
 (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
 (different : normal_case_guard Σ d.(C.ic_cdecl) nl nr = false) :
 eventually (fun fuel => {answer : bool &
   template_compare_with fuel (template_compare_worker declarations universes fuel)
     (trans_local (C.ic_context d)) (Ast.tSort (singleton_plan_sort plan))
     (Sort.super (singleton_plan_sort plan))
     (trans (singleton_plan_left plan)) (trans (singleton_plan_right plan)) = Some answer}) ->
 eventually (fun fuel => template_whnf declarations universes fuel
   (trans_local Γ) (trans (tCase ci p c brs)) = Some (trans (tCase ci p c brs))).
Proof.
 intros compared.
 pose proof (progress := template_singleton_plan_progress wfΣ hInj hNorm hComparison guards compatible
   translated (computational_case_data wfΣ Γ ci p c brs d) d.(C.ic_case_typing)
   plan left right (trans (tCase ci p c brs)) compared
   ltac:(intro equal; change (normal_case_guard Σ d.(C.ic_cdecl) nl nr = true) in equal;
     rw different in equal; discriminate)).
 now rw different in progress.
Qed.
End CertifiedSingletons.

Section ShortcutProgress.
Context {cf : checker_flags} {Σ : global_env_ext}
 {declarations : Ast.Env.global_declarations} {universes : template_universe_comparison}.

(** A syntax shortcut needs no recursive comparison bound, even though the
    reduct still needs its own bound. *)
Lemma template_singleton_plan_shortcut_progress {Γ ci p c brs}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (fields : constructor_fields_are_proofs d.(D.ic_cdecl) = true)
 (plan : template_singleton_plan declarations universes d) result :
 eventually (fun fuel => TemplateSyntacticComparison.template_syntax_equal fuel
   (trans (singleton_plan_left plan)) (trans (singleton_plan_right plan)) = true) ->
 eventually (fun fuel => template_whnf declarations universes fuel
   (trans_local Γ) (trans (D.ic_reduct d)) = Some result) ->
 eventually (fun fuel => template_whnf declarations universes fuel
   (trans_local Γ) (trans (tCase ci p c brs)) = Some result).
Proof.
 intros [bound shortcut] continued.
 replace (Some result) with
   (if constructor_fields_are_proofs d.(D.ic_cdecl) && true then Some result
    else Some (trans (tCase ci p c brs))) by (now rw fields).
 apply (singleton_plan_run plan true result); [|exact (fun _ => continued)].
 exists bound. intros fuel enough. unfold template_compare_with. now rw (shortcut fuel enough).
Qed.

Corollary template_singleton_plan_reflexive_progress {Γ ci p c brs}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (fields : constructor_fields_are_proofs d.(D.ic_cdecl) = true)
 (plan : template_singleton_plan declarations universes d) result :
 trans (singleton_plan_left plan) = trans (singleton_plan_right plan) ->
 eventually (fun fuel => template_whnf declarations universes fuel
   (trans_local Γ) (trans (D.ic_reduct d)) = Some result) ->
 eventually (fun fuel => template_whnf declarations universes fuel
   (trans_local Γ) (trans (tCase ci p c brs)) = Some result).
Proof.
 intros same continued.
 apply (template_singleton_plan_shortcut_progress d fields plan result); [|exact continued].
 exists 0. intros fuel _. rw same. apply template_syntax_equal_refl.
Qed.

Corollary template_singleton_shortcut_context_progress {Γ ci p c brs}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (fields : constructor_fields_are_proofs d.(D.ic_cdecl) = true)
 (plan : template_singleton_plan declarations universes d) frame frames endpoint result :
 template_head_frame_inspects declarations frame ->
 eventually (fun fuel => TemplateSyntacticComparison.template_syntax_equal fuel
   (trans (singleton_plan_left plan)) (trans (singleton_plan_right plan)) = true) ->
 eventually (fun fuel => template_whnf declarations universes fuel
   (trans_local Γ) (trans (D.ic_reduct d)) = Some endpoint) ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (template_head_context_apply declarations (frame :: frames) (trans (D.ic_reduct d))) = Some result) ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (template_head_context_apply declarations (frame :: frames) (trans (tCase ci p c brs))) = Some result).
Proof.
 intros inspected shortcut continued.
 apply (template_head_inspecting_context_progress declarations universes (trans_local Γ)
   frame frames (trans (tCase ci p c brs)) (trans (D.ic_reduct d)) result inspected).
 apply (template_head_eventually_equal_value declarations universes (trans_local Γ) _ _ endpoint);
   [|exact continued].
 exact (template_singleton_plan_shortcut_progress d fields plan endpoint shortcut continued).
Qed.
End ShortcutProgress.


Import TemplateConversionSortProgress TemplateConversionQueryResidual.
Import Equations.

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
   eventually (fun fuel => {answer : bool &
     template_compare_with fuel (template_compare_worker declarations universes fuel)
       (trans_local (D.ic_context d)) (Ast.tSort (singleton_plan_sort plan))
       (Sort.super (singleton_plan_sort plan))
       (trans (singleton_plan_left plan)) (trans (singleton_plan_right plan)) = Some answer})}.
Proof.
 pose (queryL := template_query_of_typing wfΣ hNorm _ _ _ (singleton_plan_left_sorting plan)).
 pose (queryR := template_query_of_typing wfΣ hNorm _ _ _ (singleton_plan_right_sorting plan)).
 exists (template_query_requirements wfΣ hInj hNorm declarations universes translated queryL ++
   template_query_requirements wfΣ hInj hNorm declarations universes translated queryR).
 intro ready.
 apply (template_sort_query_comparison_defined wfΣ hInj hNorm hComparison declarations
     (singleton_plan_sort plan) queryL queryR
     (conversion_retype wfΣ (template_singleton_type_left wfΣ d typed plan)
       (singleton_plan_left_sorting plan))).
   + apply (template_query_requirements_complete wfΣ hInj hNorm declarations universes translated queryL).
     exact (template_queries_left _ _ _ _ ready).
   + apply (template_query_requirements_complete wfΣ hInj hNorm declarations universes translated queryR).
     exact (template_queries_right _ _ _ _ ready).
Qed.
End GuardPlan.

Section TypeSingletonProgress.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
 (compatible : @PCUICGuardAnnotationInterface.GuardAnnotationInvariant cf)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).

(** For a singleton used as a type, finite head queries suffice to
    decide the guard. No recursive comparison-progress premise is needed. *)
Theorem template_singleton_type_finite_progress_plan {Γ ci p c brs s nl nr r}
 (d : D.irrelevant_case_data Σ Γ ci p c brs)
 (typed : typing Σ Γ (tCase ci p c brs) (tSort s))
 (plan : template_singleton_plan declarations universes d)
 (left : C.deep_type Σ (D.ic_context d) (D.ic_left d) nl r)
 (right : C.deep_type Σ (D.ic_context d) (D.ic_right d) nr r) :
 {queries : list (template_packed_query (Σ := Σ)) & forall result,
   template_queries_complete declarations universes queries ->
   (normal_case_guard Σ d.(D.ic_cdecl) nl nr = true ->
     eventually (fun fuel => template_whnf declarations universes fuel
       (trans_local Γ) (trans (D.ic_reduct d)) = Some result)) ->
   eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
     (trans (tCase ci p c brs)) =
     if normal_case_guard Σ d.(D.ic_cdecl) nl nr then Some result else Some (trans (tCase ci p c brs)))}.
Proof.
 destruct (template_singleton_type_guard_finite_plan wfΣ hInj hNorm hComparison translated d typed plan)
   as [queries run].
 exists queries. intros result ready continued. pose proof (compared := run ready).
 exact (template_singleton_plan_progress wfΣ hInj hNorm hComparison guards compatible translated
   d typed plan left right result compared continued).
Qed.
End TypeSingletonProgress.

Section SingletonQueryPlans.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
 (compatible : @PCUICGuardAnnotationInterface.GuardAnnotationInvariant cf)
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
 (equal : normal_case_guard Σ d.(C.ic_cdecl) nl nr = true)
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
 intro ready. pose proof (compared := run (template_queries_left _ _ _ _ ready)).
 apply (template_query_progress_prefix wfΣ hInj hNorm declarations universes source target
   (C.dn_red_step Σ Γ _ _ _ (C.dn_iota_irrel Σ Γ ci p c brs d nl nr left right equal)
     (C.dn_red_refl Σ Γ (C.ic_reduct d)))).
 - intro raw. exact (template_certified_singleton_iota_progress wfΣ hInj hNorm hComparison
     guards compatible translated d plan left right equal raw compared).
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
 (different : normal_case_guard Σ d.(C.ic_cdecl) nl nr = false)
 (source : template_type_query (Σ := Σ) Γ (tCase ci p c brs) s) :
 {queries : list (template_packed_query (Σ := Σ)) &
   template_queries_complete declarations universes queries ->
   template_query_complete declarations universes (template_pack_query source)}.
Proof.
 destruct (template_singleton_type_guard_finite_plan wfΣ hInj hNorm hComparison translated
   (computational_case_data wfΣ Γ ci p c brs d) (template_query_source_typing source) plan)
   as [queries run].
 exists queries. intro ready. pose proof (compared := run ready).
 apply (template_query_progress_stable wfΣ hInj hNorm declarations universes source
   (C.dn_whnf_ne Σ Γ _ (C.dn_whne_case_irrel Σ Γ ci p c brs d nl nr left right different))).
 exact (template_certified_singleton_stuck_progress wfΣ hInj hNorm hComparison
   guards compatible translated d plan left right different compared).
Qed.
End SingletonQueryPlans.

Section SingletonQueryExpansion.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
 (compatible : @PCUICGuardAnnotationInterface.GuardAnnotationInvariant cf)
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
         d (template_certified_singleton_plan wfΣ translated d)); eassumption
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
 (equal : normal_case_guard Σ d.(C.ic_cdecl) nl nr = true) H s n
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
         d (template_certified_singleton_plan wfΣ translated d)); eassumption
     end
   | exact None ].
Defined.

Lemma template_query_singleton_neutral_expansion_available {Γ ci p c brs nl nr s}
 (d : C.irrelevant_case_data Σ Γ ci p c brs)
 (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
 (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
 (different : normal_case_guard Σ d.(C.ic_cdecl) nl nr = false)
 (source : template_type_query (Σ := Σ) Γ (tCase ci p c brs) s) :
 {expansion : _ & template_query_singleton_neutral_expansion
   (C.dn_whne_case_irrel Σ Γ ci p c brs d nl nr left right different) source = Some expansion}.
Proof. eexists. reflexivity. Qed.
End SingletonQueryExpansion.
End TemplateConversionSingletonProgress.

(** * [TemplateConversionRankProgress] *)
From MetaRocq.PCUIC Require PCUICAstUtils PCUICAnnotatedProjection.
From MetaRocq.SafeChecker Require PCUICCertifiedComparisonOrder PCUICFixArgumentRelevance TemplateConversionSimulations.
Module TemplateConversionRankProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Runtime progress rules for the shared certificate order.

    The premise [earlier] is the induction hypothesis for strictly smaller
    tasks, not a global termination assumption. In particular singleton
    guards use exactly the two certificates retained by their caller. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICAstUtils PCUICAnnotatedSpine PCUICAnnotatedProjection PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound PCUICComputationalNormalSound PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts PCUICCertifiedComparisonOrder TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionHeadRanks.TemplateConversionHeadOrder TemplateConversionSingletonProgress TemplateConversionHeadRanks.TemplateConversionReaderPlan TemplateConversionVerdicts.TemplateConversionReaderProgress TemplateConversionHeadRanks.TemplateConversionHeadProgress TemplateConversionHeadRanks.TemplateConversionFixProgress TemplateConversionFoundations.TemplateConversionHeadReduction TemplateConversionFoundations.TemplateConversionEnvironment PCUICFixArgumentRelevance TemplateConversionSimulations.TemplateConversionSpine TemplateConversionVerdicts.TemplateConversionWhnfApplication TemplateConversionHeadRanks.TemplateConversionCongruenceProgress TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionApplication TemplateMetadataCompleteness TemplateFixpointCompleteness.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Progress.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (compatible : @PCUICGuardAnnotationInterface.GuardAnnotationInvariant cf)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation universes := (template_constraint_universes Σ).

Definition template_task_progress (task : template_task (Σ := Σ)) : Type :=
  match task with
  | task_head Γ t h => forall A, typing Σ Γ t A ->
      eventually (fun fuel => template_whnf declarations universes fuel
        (trans_local Γ) (trans t) = Some (trans h.(head_task_end)))
  | task_types Γ A B s _ =>
      eventually (fun fuel => ∑ answer,
        isconv_template_direct declarations universes fuel (trans_local Γ)
          (trans (tSort s)) (Sort.super s) (trans A) (trans B) = Some answer)
  | task_values Γ t u A s _ =>
      eventually (fun fuel => ∑ answer,
        isconv_template_direct declarations universes fuel (trans_local Γ)
          (trans A) s (trans t) (trans u) = Some answer)
  end.

(** The first two operations of a type comparison expose the operands.
    Both calls follow retained traces at a strictly smaller rank. *)
Lemma template_ranked_type_heads Γ A B s (parent : template_type_task (Σ := Σ) Γ A B s)
  (earlier : forall child, template_task_lt child (task_types Γ A B s parent) ->
    template_task_progress child) :
  ∑ left : template_head_task (Σ := Σ) Γ A,
  ∑ right : template_head_task (Σ := Σ) Γ B,
    template_task_progress (task_head Γ A left) *
    template_task_progress (task_head Γ B right).
Proof.
  destruct (template_type_left_head_smaller Γ A B s parent) as [left smaller_left].
  destruct (template_type_right_head_smaller Γ A B s parent) as [right smaller_right].
  exists left, right. split; apply earlier; assumption.
Qed.

(** Only relevance decides whether a value needs its type and subjects
    exposed. The source typing proof is passed on unchanged to each query. *)
Lemma template_ranked_value_heads Γ t u A s (parent : template_value_task (Σ := Σ) Γ t u A s)
  (nonproof : Sort.is_sprop s = false)
  (earlier : forall child, template_task_lt child (task_values Γ t u A s parent) ->
    template_task_progress child) :
  (∑ head : template_head_task (Σ := Σ) Γ A, template_task_progress (task_head Γ A head)) *
  (∑ head : template_head_task (Σ := Σ) Γ t, template_task_progress (task_head Γ t head)) *
  (∑ head : template_head_task (Σ := Σ) Γ u, template_task_progress (task_head Γ u head)).
Proof.
  destruct (template_value_type_head_smaller Γ t u A s parent nonproof) as [type_head smaller_type].
  destruct (template_value_left_head_smaller Γ t u A s parent nonproof) as [left smaller_left].
  destruct (template_value_right_head_smaller Γ t u A s parent nonproof) as [right smaller_right].
  split; [split|]; eexists; apply earlier; eassumption.
Qed.

Lemma template_retained_singleton_guard Γ ci p c brs
  (d : C.irrelevant_case_data Σ Γ ci p c brs) :
  (eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel (trans_local (C.ic_context d))
      (trans (tSort d.(C.ic_sort))) (Sort.super d.(C.ic_sort))
      (trans (C.ic_left d)) (trans (C.ic_right d)) = Some answer)) ->
  eventually (fun fuel => ∑ answer,
    template_compare_with fuel (template_compare_worker declarations universes fuel)
      (trans_local (C.ic_context d))
      (Ast.tSort (singleton_plan_sort (template_certified_singleton_plan wfΣ translated d)))
      (Sort.super (singleton_plan_sort (template_certified_singleton_plan wfΣ translated d)))
      (trans (singleton_plan_left (template_certified_singleton_plan wfΣ translated d)))
      (trans (singleton_plan_right (template_certified_singleton_plan wfΣ translated d))) = Some answer).
Proof.
  intros [bound complete]. exists bound. intros fuel enough.
  destruct (complete fuel enough) as [answer computed]. exists answer.
  rw template_certified_singleton_plan_left template_certified_singleton_plan_right.
  rw (template_compare_type_sort_irrelevant declarations universes fuel _ _ d.(C.ic_sort)).
  exact computed.
Qed.

Lemma template_ranked_singleton_step Γ ci p c brs
  (d : C.irrelevant_case_data Σ Γ ci p c brs) nl nr
  (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
  (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
  (equal : normal_case_guard Σ d.(C.ic_cdecl) nl nr = true) w (rest : C.whred Σ Γ (C.ic_reduct d) w)
  (stop : C.whnf Σ Γ w)
  (earlier : forall child, template_task_lt child
    (task_head Γ (tCase ci p c brs)
      {| head_task_end := w;
         head_task_red := C.dn_red_step Σ Γ _ _ w
           (C.dn_iota_irrel Σ Γ ci p c brs d nl nr left right equal) rest;
         head_task_stop := stop |}) -> template_task_progress child) :
  template_task_progress
    (task_head Γ (tCase ci p c brs)
      {| head_task_end := w;
         head_task_red := C.dn_red_step Σ Γ _ _ w
           (C.dn_iota_irrel Σ Γ ci p c brs d nl nr left right equal) rest;
         head_task_stop := stop |}).
Proof.
  intros A typed.
  pose (plan := template_certified_singleton_plan wfΣ translated d).
  pose proof (guard_progress := earlier _
    (template_step_guard_smaller Γ ci p c brs d nl nr left right equal w rest stop)).
  pose proof (reduct_progress := earlier _
    (template_head_reduct_smaller Γ _ _ w
      (C.dn_iota_irrel Σ Γ ci p c brs d nl nr left right equal) rest stop)).
  apply (template_certified_singleton_iota_progress wfΣ hInj hNorm hComparison
    guards compatible translated d plan left right equal (trans w)).
  - exact (template_retained_singleton_guard Γ ci p c brs d guard_progress).
  - apply (reduct_progress A).
    exact (template_head_step_preserves_typing wfΣ hInj hNorm hComparison typed
      (C.dn_iota_irrel Σ Γ ci p c brs d nl nr left right equal)).
Qed.

Lemma template_ranked_singleton_stop Γ ci p c brs
  (d : C.irrelevant_case_data Σ Γ ci p c brs) nl nr
  (left : C.deep_type Σ (C.ic_context d) (C.ic_left d) nl d.(C.ic_sort))
  (right : C.deep_type Σ (C.ic_context d) (C.ic_right d) nr d.(C.ic_sort))
  (different : normal_case_guard Σ d.(C.ic_cdecl) nl nr = false)
  (red : C.whred Σ Γ (tCase ci p c brs) (tCase ci p c brs))
  (earlier : forall child, template_task_lt child
    (task_head Γ (tCase ci p c brs)
      {| head_task_end := tCase ci p c brs; head_task_red := red;
         head_task_stop := C.dn_whnf_ne Σ Γ _
           (C.dn_whne_case_irrel Σ Γ ci p c brs d nl nr left right different) |}) ->
    template_task_progress child) :
  template_task_progress
    (task_head Γ (tCase ci p c brs)
      {| head_task_end := tCase ci p c brs; head_task_red := red;
         head_task_stop := C.dn_whnf_ne Σ Γ _
           (C.dn_whne_case_irrel Σ Γ ci p c brs d nl nr left right different) |}).
Proof.
  intros A typed.
  pose (plan := template_certified_singleton_plan wfΣ translated d).
  pose proof (guard_progress := earlier _
    (template_stuck_guard_smaller Γ ci p c brs d nl nr left right different red)).
  apply (template_certified_singleton_stuck_progress wfΣ hInj hNorm hComparison
    guards compatible translated d plan left right different).
  exact (template_retained_singleton_guard Γ ci p c brs d guard_progress).
Qed.

(** An endpoint only invokes guards contained in its neutral certificate.
    Their bounds are local to that certificate, including underneath a
    relevant match, a projection, and a blocked recursive argument. *)
Definition template_endpoint_guard_budget bound : Type :=
  forall Γ A B s (task : template_type_task (Σ := Σ) Γ A B s),
    template_type_task_size task < bound -> template_task_progress (task_types Γ A B s task).

Lemma template_endpoint_guard_budget_weaken small large : small <= large ->
  template_endpoint_guard_budget large -> template_endpoint_guard_budget small.
Proof. intros bounded ready Γ A B s task smaller. apply ready. lia. Qed.

Definition template_ranked_neutral_endpoint_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_whne Γ t => fun cert =>
      template_endpoint_guard_budget (S (S (csize cert))) ->
      forall T, typing Σ Γ t T ->
      template_neutral_endpoint_progress (declarations := declarations) universes Γ t
  | _ => fun _ => unit
  end cert.

Theorem template_ranked_neutral_endpoint j (cert : C.certified_derivation Σ j) :
  template_ranked_neutral_endpoint_statement j cert.
Proof.
 induction cert; cbn [template_ranked_neutral_endpoint_statement] in *; try exact tt.
 - intros ready T typed. clear ready. apply template_neutral_endpoint_spine. intro args.
   destruct (nth_error Γ i) as [decl|] eqn:selected; [|discriminate e].
   cbn in e. injection e as empty.
   exact (template_assumption_spine_eventually (declarations := declarations) universes Γ i decl args selected empty).
 - intros ready T typed. apply template_neutral_endpoint_spine. intro args.
   exact (template_axiom_spine_eventually wfΣ translated universes Γ c u decl args d e).
 - intros ready T typed.
   destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
   assert (child_ready : template_endpoint_guard_budget (S (S (csize cert)))).
   { eapply template_endpoint_guard_budget_weaken; [|exact ready].
     change (S (S (csize cert)) <= S (S (S (csize cert)))). lia. }
   destruct (IHcert child_ready _ function) as [bare spine].
   apply template_neutral_endpoint_spine. intro args.
   cbn [trans]. rw AstUtils.mkApps_app. exact (spine e (trans a :: args)).
 - intros ready U typed.
   assert (child_ready : template_endpoint_guard_budget (S (S (csize cert)))).
   { eapply template_endpoint_guard_budget_weaken; [|exact ready].
     change (S (S (csize cert)) <= S (S (S (csize cert)))). lia. }
   destruct (IHcert child_ready T t) as [bare spine].
   apply template_neutral_endpoint_spine. intro args.
   exact (template_relevant_case_spine_eventually wfΣ translated universes Γ ci p c brs mdecl idecl args
     d e cert bare).
 - intros ready T typed.
   pose (plan := template_certified_singleton_plan wfΣ translated d).
   pose (guard_task := ({| type_task_left := cert1; type_task_right := cert2 |} :
     template_type_task (Σ := Σ) (C.ic_context d) (C.ic_left d) (C.ic_right d) d.(C.ic_sort))).
   assert (smaller : template_type_task_size guard_task <
     S (S (S (csize cert1 + csize cert2)))).
   { change (csize cert1 + csize cert2 < S (S (S (csize cert1 + csize cert2)))). lia. }
   pose proof (compared := template_retained_singleton_guard Γ ci p c brs d
     (ready _ _ _ _ guard_task smaller)).
   pose proof (bare := template_certified_singleton_stuck_progress wfΣ hInj hNorm hComparison
     guards compatible translated d plan cert1 cert2 e compared).
   apply template_neutral_endpoint_spine. intro args.
   apply template_ordinary_spine_eventually; try reflexivity. exact bare.
 - intros ready T typed. clear ready. apply template_neutral_endpoint_spine. intro args. subst brs.
   exact (template_empty_case_spine_eventually wfΣ translated universes Γ ci p c mdecl idecl args d e e0).
 - intros ready T typed.
   destruct (annotated_projection_inversion typed) as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
   assert (child_ready : template_endpoint_guard_budget (S (S (csize cert)))).
   { eapply template_endpoint_guard_budget_weaken; [|exact ready].
     change (S (S (csize cert)) <= S (S (S (csize cert)))). lia. }
   destruct (IHcert child_ready _ scrutinee) as [bare spine].
   apply template_neutral_endpoint_spine. intro args.
   exact (template_projection_spine_eventually (Σ := Σ) (declarations := declarations)
     universes Γ p u pars s c args cert bare).
 - intros ready T typed.
   change (template_neutral_endpoint_progress (declarations := declarations) universes Γ (mkApps (tFix mfix idx) [])).
   apply template_fix_endpoint_spine.
   change (eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
     (trans (tFix mfix idx)) = Some (trans (tFix mfix idx)))).
   exists 1. intros [|fuel] enough; [lia|reflexivity].
 - intros ready T typed. apply template_fix_endpoint_spine.
   exact (template_short_fix_eventually (declarations := declarations) universes Γ mfix idx args narg fn e e0).
 - intros ready T typed.
   change (template_endpoint_guard_budget (S (S (S (csize cert))))) in ready.
   destruct (nth_error args narg) as [annot|] eqn:selected.
   2: { rw nth_error_map selected in e0. discriminate e0. }
   rw nth_error_map selected in e0. injection e0 as <-.
   destruct (ComputationalSoundness.annotated_mkApps_argument typed selected) as [argument sorted].
   pose proof (relevance := template_fix_relevance_typed wfΣ hInj typed e selected argument sorted).
   assert (child_ready : template_endpoint_guard_budget (S (S (csize cert)))).
   { eapply template_endpoint_guard_budget_weaken; [|exact ready].
     change (S (S (csize cert)) <= S (S (S (csize cert)))). lia. }
   apply template_fix_endpoint_spine.
   destruct (relevance_of_sort annot.(aa_sdom)).
   + exact (template_stuck_fix_eventually universes Γ mfix idx args narg fn annot
       e selected cert relevance (IHcert child_ready _ argument).1).
   + exact (template_irrelevant_fix_eventually universes Γ mfix idx args narg fn annot
       e selected relevance).
 - intros ready T typed. apply template_fix_endpoint_spine.
   exact (template_typed_irrelevant_fix_progress wfΣ hInj universes Γ mfix idx args T narg fn a Targ
     typed e e0 t i).
Qed.

Theorem template_ranked_whnf_endpoint Γ t (normal : C.whnf Σ Γ t)
  (earlier : forall child, template_task_lt child
    (task_head Γ t {| head_task_end := t; head_task_red := C.dn_red_refl Σ Γ t;
      head_task_stop := normal |}) -> template_task_progress child) :
  template_task_progress
    (task_head Γ t {| head_task_end := t; head_task_red := C.dn_red_refl Σ Γ t;
      head_task_stop := normal |}).
Proof.
  intros A typed. unfold C.whnf in normal. depelim normal.
  all: try solve [exists 1; intros [|fuel] enough; [lia|reflexivity]].
  - assert (ready : template_endpoint_guard_budget (S (S (csize normal)))).
    { intros Δ X Y s task smaller. apply earlier. left.
      change (template_type_task_size task < S (S (csize normal))). exact smaller. }
    exact (template_ranked_neutral_endpoint _ normal ready _ typed).1.
  - exists 2. intros [|[|fuel]] enough; try lia.
    exact (template_whnf_inductive universes fuel Γ i u args).
  - exists 2. intros [|[|fuel]] enough; try lia.
    exact (template_whnf_constructor universes fuel Γ i k u args).
  - exists 2. intros [|[|fuel]] enough; try lia.
    apply template_whnf_cofix_spine.
Qed.

Definition template_retained_red_typing_statement j : Type :=
  match j with
  | C.nj_red Γ t u => forall A, typing Σ Γ t A -> typing Σ Γ u A
  | _ => unit
  end.

Lemma template_retained_red_typing j (red : C.certified_derivation Σ j) :
  template_retained_red_typing_statement j.
Proof.
  induction red; cbn [template_retained_red_typing_statement] in *; try exact tt.
  - intros A typed. exact typed.
  - intros A typed. apply IHred2.
    exact (template_head_step_preserves_typing wfΣ hInj hNorm hComparison typed red1).
Qed.

(** A context that forces a child can reuse the child's retained endpoint
    and the caller's reduction tail. [context_equal] is an equation for the
    concrete evaluator context; it contains no definedness assumption. *)
Lemma template_ranked_head_context_progress Γ t T (F : term -> term)
  (typed_child : typing Σ Γ t T)
  (parent : template_head_task (Σ := Σ) Γ (F t))
  (inner : template_head_task (Σ := Σ) Γ t)
  (inner_smaller : template_task_lt (task_head Γ t inner) (task_head Γ (F t) parent))
  (prefix : C.whred Σ Γ (F t) (F inner.(head_task_end)))
  (reduces : 0 < template_red_length prefix)
  (context_equal :
    template_head_eventually_equal declarations universes (trans_local Γ)
      (trans t) (trans inner.(head_task_end)) ->
    template_head_eventually_equal declarations universes (trans_local Γ)
      (trans (F t)) (trans (F inner.(head_task_end))))
  (earlier : forall child, template_task_lt child (task_head Γ (F t) parent) ->
    template_task_progress child) :
  template_task_progress (task_head Γ (F t) parent).
Proof.
  intros A typed.
  pose proof (child_ready := earlier _ inner_smaller T typed_child).
  pose proof (endpoint_smaller := template_head_endpoint_smaller Γ t inner _ inner_smaller).
  pose proof (endpoint_typed := template_retained_red_typing _ inner.(head_task_red) T typed_child).
  pose proof (endpoint_ready := earlier _ endpoint_smaller T endpoint_typed).
  pose proof (same := template_head_eventually_equal_value declarations universes (trans_local Γ)
    _ _ (trans inner.(head_task_end)) child_ready endpoint_ready).
  destruct (template_head_after_nonempty_prefix wfΣ hNorm hInj Γ _ _ prefix reduces parent)
    as [residual [endpoint residual_smaller]].
  pose proof (residual_typed := template_retained_red_typing _ prefix A typed).
  pose proof (continued := earlier _ residual_smaller A residual_typed).
  rw endpoint in continued.
  exact (template_head_eventually_equal_progress declarations universes (trans_local Γ)
    _ _ (trans parent.(head_task_end)) (context_equal same) continued).
Qed.

(** When the function of a flattened application reduces, evaluate it and
    continue with the caller's retained tail. The normalized function may
    itself have a spine, including a short or blocked fixpoint spine. *)
Theorem template_ranked_reducing_application_head Γ h args
  (not_app : isApp h = false) (nonempty : args <> [])
  (parent : template_head_task (Σ := Σ) Γ (mkApps h args))
  (inner : template_head_task (Σ := Σ) Γ h)
  (inner_smaller : template_task_lt (task_head Γ h inner) (task_head Γ (mkApps h args) parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ (mkApps h args) parent) ->
    template_task_progress child) :
  template_task_progress (task_head Γ (mkApps h args) parent).
Proof.
  intros A typed.
  destruct (template_mkApps_components_typed typed) as [[F head_typed] arguments_typed].
  pose proof (head_ready := earlier _ inner_smaller F head_typed).
  destruct (template_map_head_reduction _ inner.(head_task_red)
    (fun f => mkApps f args) (fun f g step => template_head_step_mkApps Γ f g args step))
    as [prefix same_length].
  destruct (template_head_after_prefix wfΣ hNorm hInj _ prefix parent)
    as [residual [[endpoint bounded] strict]].
  assert (smaller : template_head_task_size residual < template_head_task_size parent).
  { apply strict. now rw same_length. }
  pose proof (residual_typed := template_retained_red_typing _ prefix A typed).
  assert (residual_lower : template_task_lt
    (task_head Γ _ residual) (task_head Γ (mkApps h args) parent)) by (now left).
  pose proof (continued := earlier _ residual_lower A residual_typed).
  rw endpoint in continued.
  destruct (decompose_app inner.(head_task_end)) as [g pre] eqn:decomposed.
  pose proof (rebuilt := decompose_app_inv decomposed).
  pose proof (g_atom := decompose_app_notApp _ _ _ decomposed).
  assert (flattened : mkApps inner.(head_task_end) args = mkApps g (pre ++ args)).
  { rw rebuilt -mkApps_app. reflexivity. }
  pose (flat_task := template_head_task_transport flattened residual).
  destruct (template_spine_head_bound Γ g (pre ++ args) flat_task) as [atom_task atom_bounded].
  pose proof (same_size := template_head_task_transport_size (Γ := Γ) flattened residual).
  fold flat_task in same_size.
  assert (atom_smaller : template_task_lt
    (task_head Γ g atom_task) (task_head Γ (mkApps h args) parent)).
  { left. change (template_head_task_size atom_task < template_head_task_size parent). lia. }
  assert (flat_typed : typing Σ Γ (mkApps g (pre ++ args)) A) by (now rw -flattened).
  destruct (template_mkApps_components_typed flat_typed) as [[G atom_typed] _].
  assert (atom_normal : C.whnf Σ Γ g).
  { apply (template_certified_spine_head_whnf Γ g pre).
    rw -rebuilt. exact inner.(head_task_stop). }
  pose proof (atom_endpoint := PCUICNormalComplete.whnf_reduct_unique wfΣ hNorm hInj
    atom_task.(head_task_red) atom_task.(head_task_stop) (C.dn_red_refl Σ Γ g) atom_normal).
  pose proof (atom_ready := earlier _ atom_smaller G atom_typed).
  rw atom_endpoint in atom_ready.
  assert (source_atom : Ast.isApp (trans h) = false).
  { rw (template_origin_trans h not_app)
      (template_application_spine_no_prefix wfΣ hInj nonempty typed).
    cbn [map Ast.mkApps]. exact (template_origin_head_not_app h not_app). }
  assert (full_nonempty : pre ++ args <> []).
  { intro empty. apply app_eq_nil in empty as [_ empty]. contradiction. }
  assert (target_atom : Ast.isApp (trans g) = false).
  { rw (template_origin_trans g g_atom)
      (template_application_spine_no_prefix wfΣ hInj full_nonempty flat_typed).
    cbn [map Ast.mkApps]. exact (template_origin_head_not_app g g_atom). }
  assert (raw_nonempty : map (fun a => trans a.(aa_arg)) args <> []).
  { destruct args; [contradiction|discriminate]. }
  rw rebuilt trans_mkApps in head_ready.
  rw flattened trans_mkApps map_app in continued.
  change (eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans (mkApps h args)) = Some (trans parent.(head_task_end)))).
  rw trans_mkApps.
  exact (template_flat_application_progress declarations universes (trans_local Γ)
    (trans h) (trans g) (map (fun a => trans a.(aa_arg)) pre)
    (map (fun a => trans a.(aa_arg)) args) (trans parent.(head_task_end))
    source_atom target_atom raw_nonempty head_ready atom_ready continued).
Qed.

Theorem template_ranked_reducing_projection Γ p u pars s c T
  (typed_child : typing Σ Γ c T)
  (parent : template_head_task (Σ := Σ) Γ (tProj p u pars s c))
  (inner : template_head_task (Σ := Σ) Γ c)
  (inner_smaller : template_task_lt (task_head Γ c inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_task_progress child) :
  template_task_progress (task_head Γ _ parent).
Proof.
  destruct (template_map_head_reduction _ inner.(head_task_red)
    (fun c => tProj p u pars s c) (fun x y step => C.dn_step_proj Σ Γ p u pars s x y step))
    as [prefix same_length].
  eapply (template_ranked_head_context_progress Γ c T (fun c => tProj p u pars s c)
    typed_child parent inner inner_smaller prefix).
  - now rw same_length.
  - intro equal.
    exact (template_head_eventually_equal_projection declarations universes (trans_local Γ)
      p (trans c) (trans inner.(head_task_end)) equal []).
  - exact earlier.
Qed.

Theorem template_ranked_reducing_case Γ ci p c brs T md id
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (relevant : id.(ind_relevance) = Relevant) (typed_child : typing Σ Γ c T)
  (parent : template_head_task (Σ := Σ) Γ (tCase ci p c brs))
  (inner : template_head_task (Σ := Σ) Γ c)
  (inner_smaller : template_task_lt (task_head Γ c inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_task_progress child) :
  template_task_progress (task_head Γ _ parent).
Proof.
  destruct (template_map_invariant_head_reduction _ inner.(head_task_red)
    (fun c => typing Σ Γ c T) (fun c => tCase ci p c brs) typed_child
    (fun x y typed step => template_head_step_preserves_typing wfΣ hInj hNorm hComparison typed step)
    (fun x y typed step => C.dn_step_case Σ Γ ci p x y brs T md id declared relevant typed step))
    as [prefix same_length].
  eapply (template_ranked_head_context_progress Γ c T (fun c => tCase ci p c brs)
    typed_child parent inner inner_smaller prefix).
  - now rw same_length.
  - intro equal.
    destruct (template_declared_inductive wfΣ translated declared)
      as [rawmd [rawid [[block body] lookup]]].
    assert (raw_relevant : rawid.(Ast.Env.ind_relevance) = Relevant).
    { now rw (template_translated_relevance _ _ _ _ _ _ body). }
    exact (template_head_eventually_equal_relevant_case declarations universes (trans_local Γ)
      ci (template_erased_predicate p) (trans c) (trans inner.(head_task_end))
      (map template_erased_branch brs) rawmd rawid lookup raw_relevant equal []).
  - exact earlier.
Qed.

Theorem template_ranked_reducing_fix_argument Γ ds idx pre a suffix fn Targ
  (unfolded : unfold_fix ds idx = Some (#|pre|, fn))
  (typed_child : typing Σ Γ a.(aa_arg) Targ) (relevant : is_relevant typing Σ Γ Targ)
  (parent : template_head_task (Σ := Σ) Γ (mkApps (tFix ds idx) (pre ++ a :: suffix)))
  (inner : template_head_task (Σ := Σ) Γ a.(aa_arg))
  (inner_smaller : template_task_lt (task_head Γ a.(aa_arg) inner) (task_head Γ _ parent))
  (reduces : 0 < template_red_length inner.(head_task_red))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_task_progress child) :
  template_task_progress (task_head Γ _ parent).
Proof.
  pose (F := fun x => mkApps (tFix ds idx) (pre ++ template_replace_argument a x :: suffix)).
  destruct a as [na sa sb dom cod arg]. cbn in typed_child, inner, inner_smaller, reduces.
  change (typing Σ Γ arg Targ) in typed_child.
  destruct (template_map_invariant_head_reduction _ inner.(head_task_red)
    (fun x => typing Σ Γ x Targ) F typed_child
    (fun x y typed step => template_head_step_preserves_typing wfΣ hInj hNorm hComparison typed step)
    (fun x y typed step => C.dn_fix_arg Σ Γ ds idx pre
      (mk_app_annot na sa sb dom cod x) suffix y #|pre| fn Targ
      unfolded eq_refl typed relevant step)) as [prefix same_length].
  intros A typed.
  assert (context_equal :
    template_head_eventually_equal declarations universes (trans_local Γ)
      (trans arg) (trans inner.(head_task_end)) ->
    template_head_eventually_equal declarations universes (trans_local Γ)
      (trans (F arg)) (trans (F inner.(head_task_end)))).
  { exact (template_fix_argument_eventually_equal wfΣ hInj universes Γ ds idx pre
      (mk_app_annot na sa sb dom cod arg) suffix inner.(head_task_end) fn A Targ
      typed unfolded typed_child relevant). }
  assert (prefix_reduces : 0 < template_red_length prefix) by (now rw same_length).
  exact (template_ranked_head_context_progress Γ arg Targ F typed_child parent inner
    inner_smaller prefix prefix_reduces context_equal earlier A typed).
Qed.

(** Cancel one certified source step, keeping the caller's actual endpoint
    and tail. This works even when the step's typing evidence was obtained
    independently of the caller's certificate. *)
Lemma template_ranked_step_continuation Γ t u (step : C.whred1 Σ Γ t u)
  (parent : template_head_task (Σ := Σ) Γ t)
  (earlier : forall child, template_task_lt child (task_head Γ t parent) -> template_task_progress child)
  A (typed : typing Σ Γ t A) :
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans u) = Some (trans parent.(head_task_end))).
Proof.
  pose (prefix := C.dn_red_step Σ Γ t u u step (C.dn_red_refl Σ Γ u)).
  assert (reduces : 0 < template_red_length prefix) by (change (0 < 1); lia).
  destruct (template_head_after_nonempty_prefix wfΣ hNorm hInj Γ t u prefix reduces parent)
    as [residual [endpoint smaller]].
  pose proof (reduct_typed := template_head_step_preserves_typing wfΣ hInj hNorm hComparison typed step).
  pose proof (ready := earlier _ smaller A reduct_typed). now rw endpoint in ready.
Qed.

Lemma template_ranked_primitive_step Γ t u (step : C.whred1 Σ Γ t u)
  (contraction : template_head_contraction Σ Γ t u)
  (parent : template_head_task (Σ := Σ) Γ t)
  (earlier : forall child, template_task_lt child (task_head Γ t parent) -> template_task_progress child) :
  template_task_progress (task_head Γ t parent).
Proof.
  intros A typed.
  exact (template_head_contractions_eventually wfΣ translated universes
    (template_head_next Σ Γ t u u contraction (template_head_done Σ Γ u)) _
    (template_ranked_step_continuation Γ t u step parent earlier A typed)).
Qed.

Lemma template_ranked_atom_step_spine Γ t u (step : C.whred1 Σ Γ t u) args
  (atom : isApp t = false) (nonempty : args <> [])
  (parent : template_head_task (Σ := Σ) Γ (mkApps t args))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_task_progress child) :
  template_task_progress (task_head Γ _ parent).
Proof.
  destruct (template_spine_head_smaller Γ t args nonempty parent) as [inner smaller].
  exact (template_ranked_reducing_application_head Γ t args atom nonempty parent inner smaller
    (template_head_task_reduces wfΣ hNorm hInj Γ t u step inner) earlier).
Qed.

Lemma template_ranked_head_transport Γ t u (same : t = u)
  (parent : template_head_task (Σ := Σ) Γ t)
  (earlier : forall child, template_task_lt child (task_head Γ t parent) -> template_task_progress child) :
  (forall child, template_task_lt child (task_head Γ u (template_head_task_transport same parent)) ->
    template_task_progress child) *
  (template_task_progress (task_head Γ u (template_head_task_transport same parent)) ->
    template_task_progress (task_head Γ t parent)).
Proof. destruct same. split; [exact earlier|exact (fun ready => ready)]. Qed.

Lemma template_ranked_atom_primitive_spine Γ t u (step : C.whred1 Σ Γ t u)
  (contraction : template_head_contraction Σ Γ t u) (atom : isApp t = false) outer
  (parent : template_head_task (Σ := Σ) Γ (mkApps t outer))
  (earlier : forall child, template_task_lt child (task_head Γ _ parent) -> template_task_progress child) :
  template_task_progress (task_head Γ _ parent).
Proof.
  destruct outer as [|a outer].
  - exact (template_ranked_primitive_step Γ t u step contraction parent earlier).
  - exact (template_ranked_atom_step_spine Γ t u step (a :: outer) atom
      ltac:(discriminate) parent earlier).
Qed.

Definition template_ranked_step_statement j (step : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_step Γ t u => fun step => forall outer
      (parent : template_head_task (Σ := Σ) Γ (mkApps t outer)),
      csize step < template_head_task_size parent ->
      (forall child, template_task_lt child (task_head Γ _ parent) -> template_task_progress child) ->
      template_task_progress (task_head Γ _ parent)
  | _ => fun _ => unit
  end step.

Local Ltac ranked_primitive_spine source_step outer parent earlier :=
  lazymatch type of source_step with
  | C.certified_derivation ?env (C.nj_step ?ctx ?src ?dst) =>
      let primitive := fresh "primitive" in
      assert (primitive : template_head_contraction env ctx src dst) by (econstructor; eassumption);
      exact (template_ranked_atom_primitive_spine ctx src dst source_step primitive eq_refl outer parent earlier)
  end.

Theorem template_ranked_head_step j (cert : C.certified_derivation Σ j) :
  template_ranked_step_statement j cert.
Proof.
  induction cert; cbn [template_ranked_step_statement] in *; try exact tt.
  all: intros outer parent bounded earlier.
  all: lazymatch type of bounded with
    | certified_derivation_size _ ?step < _ => pose (source_step := step)
    end.
  - intros X typed.
    pose proof (next := template_ranked_step_continuation Γ _ _
      (template_head_step_mkApps Γ _ _ outer source_step) parent earlier X typed).
    exact (template_beta_spine_eventually (declarations := declarations) universes Γ
      na' sA' sB' A' B' b (mk_app_annot na sA sB A B a) outer (trans parent.(head_task_end)) next).
  - ranked_primitive_spine source_step outer parent earlier.
  - assert (selected : ∑ decl, (nth_error Γ i = Some decl) * (decl.(decl_body) = Some body)).
    { clear -e. destruct (nth_error Γ i) as [decl|] eqn:found; [|discriminate e].
      cbn in e. injection e as defined. exists decl. exact (eq_refl, defined). }
    destruct selected as [decl [found defined]]. ranked_primitive_spine source_step outer parent earlier.
  - ranked_primitive_spine source_step outer parent earlier.
  - destruct outer as [|a outer].
    + intros X typed.
      exact (template_typed_iota_eventually wfΣ hInj translated (trans parent.(head_task_end))
        d e e0 e1 typed (template_ranked_step_continuation Γ _ _ source_step parent earlier X typed)).
    + exact (template_ranked_atom_step_spine Γ _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) parent earlier).
  - destruct outer as [|a outer].
    + intros X typed.
      pose (plan := template_certified_singleton_plan wfΣ translated d).
      pose (guard_task := ({| type_task_left := cert1; type_task_right := cert2 |} :
        template_type_task (Σ := Σ) (C.ic_context d) (C.ic_left d) (C.ic_right d) d.(C.ic_sort))).
      assert (guard_lower : template_task_lt (task_types _ _ _ _ guard_task)
        (task_head Γ _ parent)).
      { left. change (csize cert1 + csize cert2 < template_head_task_size parent).
        change (S (csize cert1 + csize cert2) < template_head_task_size parent) in bounded. lia. }
      apply (template_certified_singleton_iota_progress wfΣ hInj hNorm hComparison
        guards compatible translated d plan cert1 cert2 e (trans parent.(head_task_end))).
      * exact (template_retained_singleton_guard Γ ci p c brs d (earlier _ guard_lower)).
      * exact (template_ranked_step_continuation Γ _ _ source_step parent earlier X typed).
    + exact (template_ranked_atom_step_spine Γ _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) parent earlier).
  - ranked_primitive_spine source_step outer parent earlier.
  - ranked_primitive_spine source_step outer parent earlier.
  - intros X typed.
    pose proof (next := template_ranked_step_continuation Γ _ _
      (template_head_step_mkApps Γ _ _ outer source_step) parent earlier X typed).
    pose (value := trans parent.(head_task_end)).
    change (eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
      (trans (mkApps (mkApps fn args) outer)) = Some value)) in next.
    change (eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
      (trans (mkApps (mkApps (tFix mfix idx) args) outer)) = Some value)).
    rw -mkApps_app in next.
    rewrite <- mkApps_app.
    assert (typed_flat : typing Σ Γ (mkApps (tFix mfix idx) (args ++ outer)) X).
    { rw mkApps_app. exact typed. }
    assert (inside : narg < #|args|) by (apply nth_error_Some; rw e1; discriminate).
    assert (selected : nth_error (args ++ outer) narg = Some a).
    { rw nth_error_app1; assumption. }
    assert (constructor : isConstruct_app a.(aa_arg) = true).
    { pose proof e0 as selected_constructor. unfold is_constructor in selected_constructor.
      now rw nth_error_map e1 in selected_constructor. }
    exact (template_typed_constructor_fix_progress wfΣ hInj universes Γ mfix idx (args ++ outer)
      X narg fn a Targ value typed_flat e selected constructor t0 i next).
  - subst narg.
    assert (flattened : mkApps (mkApps (tFix mfix idx) (pre ++ a :: suffix)) outer =
      mkApps (tFix mfix idx) (pre ++ a :: (suffix ++ outer))).
    { rw -mkApps_app -app_assoc. reflexivity. }
    pose (flat_parent := template_head_task_transport flattened parent).
    destruct (template_ranked_head_transport Γ _ _ flattened parent earlier) as [flat_earlier readback].
    apply readback.
    destruct (template_fix_argument_smaller wfΣ hInj hNorm hComparison a e eq_refl
      (Targ; (t, i)) flat_parent) as [inner smaller].
    exact (template_ranked_reducing_fix_argument Γ mfix idx pre a (suffix ++ outer) fn Targ
      e t i flat_parent inner smaller
      (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) flat_earlier).
  - apply (IHcert (mk_app_annot na sA sB A B a :: outer) parent).
    + change (S (csize cert) < template_head_task_size parent) in bounded.
      change (csize cert < template_head_task_size parent). lia.
    + exact earlier.
  - destruct outer as [|a outer].
    + destruct (template_case_scrutinee_smaller wfΣ d e parent) as [inner smaller].
      exact (template_ranked_reducing_case Γ ci p c brs T mdecl idecl d e t parent inner smaller
        (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) earlier).
    + exact (template_ranked_atom_step_spine Γ _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) parent earlier).
  - destruct outer as [|a outer].
    + intros X typed.
      destruct (annotated_projection_inversion typed)
        as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
      destruct (template_projection_scrutinee_smaller parent) as [inner smaller].
      exact (template_ranked_reducing_projection Γ p u pars s c _ scrutinee parent inner smaller
        (template_head_task_reduces wfΣ hNorm hInj Γ _ _ cert inner) earlier X typed).
    + exact (template_ranked_atom_step_spine Γ _ _ source_step (a :: outer) eq_refl
        ltac:(discriminate) parent earlier).
Qed.

(** The head part of the joint induction covers every certified reduction
    constructor. Only the comparison part of that induction remains to be
    supplied. *)
Theorem template_ranked_head_body Γ t (parent : template_head_task (Σ := Σ) Γ t)
  (earlier : forall child, template_task_lt child (task_head Γ t parent) -> template_task_progress child) :
  template_task_progress (task_head Γ t parent).
Proof.
  destruct parent as [w red stop]. unfold C.whred in red. depelim red.
  - exact (template_ranked_whnf_endpoint Γ t stop earlier).
  - pose proof (step_progress := template_ranked_head_step _ red1).
    cbn [template_ranked_step_statement] in step_progress.
    apply (step_progress [] {| head_task_end := w;
      head_task_red := C.dn_red_step Σ Γ t u w red1 red2; head_task_stop := stop |}); [|exact earlier].
    change (csize red1 < S (csize red1 + csize red2) + csize stop). lia.
Qed.

End Progress.
End TemplateConversionRankProgress.

(** * [TemplateConversionApplicationProgress] *)
From MetaRocq.PCUIC Require PCUICGlobalEnv.
Module TemplateConversionApplicationProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Application progress from the inferred product retained by the neutral
    certificate. Declaration heads have an exact reader and a retained trace
    from that declaration's type to the product used for its argument. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionCorrectness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionAgreements.TemplateConversionPositive TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionRankProgress TemplateConversionFoundations.TemplateConversionInference PCUICCertifiedComparisonOrder TemplateMetadataCompleteness TemplateFixpointCompleteness.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Definition template_declared_head (t : term) : Prop :=
  match t with tRel _ | tConst _ _ => True | _ => False end.

(** These are precisely the neutral spines whose reader starts at a local
    variable or a declared constant and only exposes product types. *)
Fixpoint template_declared_spine (t : term) : Prop :=
  match t with
  | tRel _ | tConst _ _ => True
  | tApp _ _ _ _ _ f _ => template_declared_spine f
  | _ => False
  end.

Lemma template_declared_spine_head t :
  template_declared_spine t -> template_declared_head (head t).
Proof.
  induction t; cbn [template_declared_spine head template_declared_head];
    intro spine; try contradiction; try exact I.
  change (template_declared_head (head (mkApp (mk_app_annot na sA sB t1 t2 t4) t3))).
  rw head_tapp. exact (IHt3 spine).
Qed.

Definition template_declared_application_head (n : normal_form) : option term :=
  match n with
  | nfApp _ _ _ (nfRel i) _ _ _ => Some (tRel i)
  | nfApp _ _ _ (nfConst kn inst) _ _ _ => option_map (tConst kn) (read_normal_instance inst)
  | _ => None
  end.

Lemma template_declared_application_neutral n i :
  template_declared_application_head n = Some i -> neutral_nf n = true.
Proof.
  destruct n; cbn [template_declared_application_head neutral_nf]; intro found; try discriminate.
  destruct n1; try discriminate found; reflexivity.
Qed.

Definition template_declared_application_pair n m :
  option (sigT (fun index : term => (template_declared_application_head n = Some index) *
    (template_declared_application_head m = Some index))).
Proof.
  destruct (template_declared_application_head n) as [i|] eqn:left; [|exact None].
  destruct (template_declared_application_head m) as [j|] eqn:right; [|exact None].
  destruct (eq_dec i j) as [same|different]; [subst j|exact None].
  exact (Some (existT _ i (eq_refl, eq_refl))).
Defined.

Record template_declared_application (index : term) (t : term) : Type := {
  application_name : aname;
  application_domain_sort : sort;
  application_codomain_sort : sort;
  application_domain : term;
  application_codomain : term;
  application_argument : term;
  application_equation : t = tApp application_name application_domain_sort
    application_codomain_sort application_domain application_codomain
    index application_argument
}.

Lemma template_compare_neutral_reflexive declarations universes fuel Γ t :
  template_compare_neutral declarations universes fuel Γ t t = Some true.
Proof.
  destruct fuel; cbn [template_compare_neutral]; now rw template_syntax_equal_refl.
Qed.

Lemma template_declared_head_application f na sa sb dom cod a : template_declared_head f ->
  trans (tApp na sa sb dom cod f a) = Ast.tApp (trans f) [trans a].
Proof. destruct f; cbn [template_declared_head]; intro atomic; try contradiction; reflexivity. Qed.

Section RetainedInference.
Context {cf : checker_flags} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).

Inductive template_declared_head_type (Γ : context) : term -> term -> Type :=
| declared_head_rel i d : nth_error Γ i = Some d ->
    template_declared_head_type Γ (tRel i) (lift0 (S i) d.(decl_type))
| declared_head_const kn inst cb : declared_constant Σ kn cb ->
    template_declared_head_type Γ (tConst kn inst) cb.(cst_type)@[inst].
Derive Signature for template_declared_head_type.

Definition template_compose_red_size_statement j (first : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_red Γ t u => fun first => forall v (second : C.whred Σ Γ u v),
      ∑ combined : C.whred Σ Γ t v, csize combined + 1 <= csize first + csize second
  | _ => fun _ => unit
  end first.

Lemma template_compose_red_size j (first : C.certified_derivation Σ j) :
  template_compose_red_size_statement j first.
Proof.
  induction first; cbn [template_compose_red_size_statement] in *; try exact tt.
  - intros v second. exists second. change (csize second + 1 <= 1 + csize second). lia.
  - intros w second. destruct (IHfirst2 w second) as [tail smaller].
    exists (C.dn_red_step Σ Γ t u w first1 tail).
    change (S (csize first1 + csize tail) + 1 <= S (csize first1 + csize first2) + csize second). lia.
Qed.

Lemma template_declared_head_not_fix_spine ds idx args :
  template_declared_head (mkApps (tFix ds idx) args) -> False.
Proof.
  intro atomic. destruct (mkApps_shape (tFix ds idx) args) as [at_head|app].
  - rw at_head in atomic. exact atomic.
  - destruct (mkApps (tFix ds idx) args); cbn [template_declared_head] in atomic;
      try contradiction; discriminate app.
Qed.

Definition template_declared_head_trace_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_neutral Γ f _ A s => fun cert => template_declared_head f ->
      ∑ T, ∑ red : C.whred Σ Γ T A,
        (template_declared_head_type Γ f T * typing Σ Γ T (tSort s)) * (csize red < csize cert)
  | _ => fun _ => unit
  end cert.

Lemma template_declared_head_trace j (cert : C.certified_derivation Σ j) :
  template_declared_head_trace_statement j cert.
Proof.
  induction cert; cbn [template_declared_head_trace_statement] in *; try exact tt.
  all: intro atomic; cbn [template_declared_head] in atomic; try contradiction.
  - exists (lift0 (S i) decl.(decl_type)), (C.dn_red_refl Σ Γ _).
    split; [split; [now constructor|exact t]|].
    change (1 < S (csize cert)). pose proof (certified_derivation_size_positive _ cert). lia.
  - exists decl.(cst_type)@[u], (C.dn_red_refl Σ Γ _).
    split; [split; [now constructor|exact t0]|].
    change (1 < S (csize cert)). pose proof (certified_derivation_size_positive _ cert). lia.
  - exfalso. exact (template_declared_head_not_fix_spine _ _ _ atomic).
  - destruct (IHcert1 atomic) as [T [prefix [[declared sorted] smaller]]].
    unfold C.deep_red_type in cert2. depelim cert2.
    destruct (template_compose_red_size _ prefix _ cert2_1) as [combined bounded].
    exists T, combined. split; [exact (declared, sorted)|].
    change (csize combined < S (csize cert1 + S (csize cert2_1 + csize cert2_2))). lia.
Qed.

Record template_application_certificates Γ f a : Type := {
  app_certificate_name : aname;
  app_certificate_domain_sort : sort;
  app_certificate_codomain_sort : sort;
  app_certificate_domain : term;
  app_certificate_codomain : term;
  app_certificate_head_sort : sort;
  app_certificate_head_form : normal_form;
  app_certificate_argument_form : normal_form;
  app_certificate_domain_form : normal_form;
  app_certificate_product_form : normal_form;
  app_certificate_head : C.deep_neutral Σ Γ f app_certificate_head_form
    (tProd app_certificate_name app_certificate_domain_sort app_certificate_codomain_sort
      app_certificate_domain app_certificate_codomain) app_certificate_head_sort;
  app_certificate_argument : C.deep_normal Σ Γ a app_certificate_argument_form
    app_certificate_domain app_certificate_domain_form app_certificate_domain_sort;
  app_certificate_product : C.deep_type Σ Γ
    (tProd app_certificate_name app_certificate_domain_sort app_certificate_codomain_sort
      app_certificate_domain app_certificate_codomain) app_certificate_product_form app_certificate_head_sort
}.
Arguments app_certificate_head {Γ f a} _.
Arguments app_certificate_argument {Γ f a} _.
Arguments app_certificate_product {Γ f a} _.

Definition template_retained_declared_application_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_neutral Γ t _ _ _ => fun cert => forall na sa sb dom cod f a,
      t = tApp na sa sb dom cod f a -> template_declared_head f ->
      ∑ view : template_application_certificates Γ f a,
        csize view.(app_certificate_head) + csize view.(app_certificate_argument) < csize cert
  | _ => fun _ => unit
  end cert.

Lemma template_retained_declared_application j (cert : C.certified_derivation Σ j) :
  template_retained_declared_application_statement j cert.
Proof.
  induction cert; cbn [template_retained_declared_application_statement] in *; try exact tt.
  all: intros na0 sa0 sb0 dom cod f0 arg0 same atomic; try discriminate same.
  - noconf same.
    pose (view := ({| app_certificate_head := cert2;
      app_certificate_argument := cert7; app_certificate_product := cert6 |} :
      template_application_certificates Γ f a)).
    exists view. change (csize cert2 + csize cert7 <
      Datatypes.S (csize cert1 + csize cert2 + csize cert3 + csize cert4 + csize cert5 + csize cert6 + csize cert7)). lia.
  - exfalso. pose proof (f_equal head same) as heads.
    change (head (mkApps (tFix mfix idx) args) =
      head (mkApp (mk_app_annot na0 sa0 sb0 dom cod arg0) f0)) in heads.
    rw head_mkApps head_tapp in heads.
    destruct f0; cbn [template_declared_head] in atomic; try contradiction; discriminate heads.
  - destruct (IHcert1 na0 sa0 sb0 dom cod f0 arg0 same atomic) as [view smaller].
    exists view. change (csize view.(app_certificate_head) + csize view.(app_certificate_argument) <
      S (csize cert1 + csize cert2)). lia.
Qed.

Definition template_neutral_rel_source_statement (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_neutral _ t n _ _ => forall i, n = nfRel i -> t = tRel i
  | _ => unit
  end.

Lemma template_neutral_rel_source j (cert : C.certified_derivation Σ j) :
  template_neutral_rel_source_statement j.
Proof.
  induction cert; cbn [template_neutral_rel_source_statement] in *; try exact tt.
  all: intros index shape; try discriminate shape.
  - injection shape as <-. reflexivity.
  - exact (IHcert1 index shape).
Qed.

Definition template_neutral_declared_source_statement (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_neutral _ t n _ _ => forall f, normal_atom n = Some f ->
      template_declared_head f -> t = f
  | _ => unit
  end.

Lemma template_neutral_declared_source j (cert : C.certified_derivation Σ j) :
  template_neutral_declared_source_statement j.
Proof.
  induction cert; cbn [template_neutral_declared_source_statement] in *; try exact tt.
  all: intros atom_head found atomic; cbn [normal_atom] in found; try discriminate found.
  - injection found as <-. reflexivity.
  - rw read_normal_instance_encode in found. injection found as <-. reflexivity.
  - exact (IHcert1 atom_head found atomic).
Qed.

Definition template_neutral_declared_application_statement (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_neutral _ t n _ _ => forall f,
      template_declared_application_head n = Some f ->
      (template_declared_head f * template_declared_application f t)
  | _ => unit
  end.

Lemma template_neutral_declared_application j (cert : C.certified_derivation Σ j) :
  template_neutral_declared_application_statement j.
Proof.
  induction cert; cbn [template_neutral_declared_application_statement] in *; try exact tt.
  all: intros index shape; try discriminate shape.
  - destruct nf; cbn [template_declared_application_head] in shape; try discriminate shape.
    + injection shape as <-.
      pose proof (source := template_neutral_rel_source _ cert2 _ eq_refl).
      subst f. exact (I, {| application_equation := eq_refl |}).
    + destruct (read_normal_instance nf) as [inst|] eqn:decoded; try discriminate shape.
      injection shape as <-.
      assert (source : f = tConst name inst).
      { eapply (template_neutral_declared_source _ cert2); [|exact I].
        cbn [normal_atom]. now rw decoded. }
      subst f. exact (I, {| application_equation := eq_refl |}).
  - exact (IHcert1 index shape).
Qed.

Definition template_retained_neutral_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_type_whnf Γ t n _ | C.nj_normal_whnf Γ t n _ _ _ => fun cert => neutral_nf n = true ->
      ∑ T s, ∑ inner : C.deep_neutral Σ Γ t n T s, csize inner < csize cert
  | _ => fun _ => unit
  end cert.

Lemma template_retained_neutral j (cert : C.certified_derivation Σ j) :
  template_retained_neutral_statement j cert.
Proof.
  induction cert; cbn [template_retained_neutral_statement] in *; try exact tt.
  all: intro neutral; cbn [neutral_nf] in neutral; try discriminate neutral.
  - exists (tSort s'), S, cert2. change (csize cert2 < Datatypes.S (csize cert1 + csize cert2)). lia.
  - exists A', s', cert2. change (csize cert2 < Datatypes.S (csize cert1 + csize cert2 + csize cert3)). lia.
Qed.

End RetainedInference.

Arguments app_certificate_head {cf Σ Γ f a} _.
Arguments app_certificate_argument {cf Σ Γ f a} _.
Arguments app_certificate_product {cf Σ Γ f a} _.

Section ExactReader.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Lemma template_declared_head_type_unique Γ f T U
  (left : template_declared_head_type (Σ := Σ) Γ f T)
  (right : template_declared_head_type (Σ := Σ) Γ f U) : T = U.
Proof.
  destruct left; depelim right.
  - rw e in e0. injection e0 as <-. reflexivity.
  - pose proof (same := declared_constant_inj _ _
      (declared_constant_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d)
      (declared_constant_to_gen (P := lift_typing typing) (wfΣ := wfΣ) d0)).
    now subst cb0.
Qed.

Lemma template_declared_head_reader universes Γ f T
  (declared : template_declared_head_type (Σ := Σ) Γ f T) :
  eventually (fun fuel => template_infer declarations universes fuel
    (trans_local Γ) (trans f) = Some (trans T)).
Proof.
  destruct declared.
  - exists 1. intros [|fuel] enough; [lia|]. now apply template_infer_trans_rel.
  - exists 1. intros [|fuel] enough; [lia|].
    exact (template_infer_trans_constant wfΣ translated universes fuel Γ kn inst cb d).
Qed.
End ExactReader.

Section RawApplication.
Context (declarations : Ast.Env.global_declarations) (constraints : UnivConstraintSet.t).
Local Abbreviation universes := (template_constraint_universes constraints).

Lemma template_single_application_neutral_progress Γ f a b T na dom cod :
  eventually (fun fuel => template_infer declarations universes fuel Γ f = Some T) ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ T = Some (Ast.tProd na dom cod)) ->
  eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel Γ dom
      (template_relevance_sort na.(binder_relevance)) a b = Some answer) ->
  eventually (fun fuel => ∑ answer,
    template_compare_neutral declarations universes fuel Γ (Ast.tApp f [a]) (Ast.tApp f [b]) = Some answer).
Proof.
  intros reader head argument.
  destruct (eventually_pair _ _ reader (eventually_pair _ _ head argument)) as [bound complete].
  exists (S bound). intros [|fuel] enough; [lia|].
  destruct (complete fuel ltac:(lia)) as [read [exposed [answer computed]]].
  cbn [template_compare_neutral].
  destruct (TemplateSyntacticComparison.template_syntax_equal (S fuel) _ _);
    [exists true; reflexivity|].
  rw (template_compare_neutral_reflexive declarations universes fuel Γ f).
  change (∑ result, (match template_infer declarations universes fuel Γ f with
    | Some ftype => match template_whnf declarations universes fuel Γ ftype with
      | Some (Ast.tProd name domain _) => template_and
          (template_compare_with fuel (template_compare_worker declarations universes fuel)
            Γ domain (template_relevance_sort name.(binder_relevance)) a b)
          (fun _ => Some true)
      | _ => None end
    | None => None end) = Some result).
  rw read exposed.
  unfold isconv_template_direct, template_compare in computed.
  rw computed. destruct answer; eexists; reflexivity.
Qed.
End RawApplication.

Section RankedApplication.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation progress := (template_task_progress (cf := cf) (Σ := Σ) (declarations := declarations)).

Definition template_declared_spine_reader_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_neutral Γ f _ A s => fun cert => forall parent : template_task (Σ := Σ),
      csize cert <= template_task_certificate parent ->
      (forall child, template_task_lt child parent -> progress child) ->
      template_declared_spine f ->
      ∑ T, ∑ red : C.whred Σ Γ T A,
        (typing Σ Γ T (tSort s) * (csize red < csize cert)) *
        eventually (fun fuel => template_infer declarations universes fuel
          (trans_local Γ) (trans f) = Some (trans T))
  | _ => fun _ => unit
  end cert.

(** Every product query made while reading a declaration-headed spine is
    bounded by an existing head certificate. The reader's result may differ
    from the assigned type; the retained trace records that difference. *)
Theorem template_declared_spine_reader j (cert : C.certified_derivation Σ j) :
  template_declared_spine_reader_statement j cert.
Proof.
  induction cert; cbn [template_declared_spine_reader_statement] in *; try exact tt.
  all: intros parent bounded earlier spine; cbn [template_declared_spine] in spine; try contradiction.
  - exists (lift0 (S i) decl.(decl_type)), (C.dn_red_refl Σ Γ _).
    split; [split; [exact t|]|].
    + change (1 < S (csize cert)). pose proof (certified_derivation_size_positive _ cert). lia.
    + exact (template_declared_head_reader wfΣ translated universes Γ _ _ (declared_head_rel Γ i decl e)).
  - exists decl.(cst_type)@[u], (C.dn_red_refl Σ Γ _).
    split; [split; [exact t0|]|].
    + change (1 < S (csize cert)). pose proof (certified_derivation_size_positive _ cert). lia.
    + exact (template_declared_head_reader wfΣ translated universes Γ _ _ (declared_head_const Γ _ u decl d)).
  - assert (smaller : csize cert2 < template_task_certificate parent).
    { eapply Nat.lt_le_trans; [|exact bounded].
      change (csize cert2 < Datatypes.S (csize cert1 + csize cert2 + csize cert3 +
        csize cert4 + csize cert5 + csize cert6 + csize cert7)). lia. }
    destruct (IHcert2 parent (Nat.lt_le_incl _ _ smaller) earlier spine)
      as [T [trace [[sorted trace_smaller] read]]].
    pose (query := ({| head_task_end := tProd na' sA' sB' A' B'; head_task_red := trace;
      head_task_stop := C.dn_whnf_prod Σ Γ na' sA' sB' A' B' |} : template_head_task (Σ := Σ) Γ T)).
    assert (query_smaller : template_task_lt (task_head Γ T query) parent).
    { left. change (csize trace + 1 < template_task_certificate parent). lia. }
    pose proof (exposed := earlier _ query_smaller _ sorted).
    exists (subst0 [a] B'), (C.dn_red_refl Σ Γ _). split; [split; [exact t0|]|].
    + change (1 < Datatypes.S (csize cert1 + csize cert2 + csize cert3 +
        csize cert4 + csize cert5 + csize cert6 + csize cert7)).
      pose proof (certified_derivation_size_positive _ cert1). lia.
    + destruct (eventually_pair _ _ read exposed) as [bound complete].
      exists (Datatypes.S bound). intros [|fuel] enough; [lia|].
      apply (@template_infer_trans_application declarations universes fuel Γ na sA sB A B f a T na' sA' sB' A' B').
      * destruct (Ast.isApp (trans f)).
        -- exact (complete (Datatypes.S fuel) ltac:(lia)).1.
        -- exact (complete fuel ltac:(lia)).1.
      * exact (complete fuel ltac:(lia)).2.
  - exfalso. pose proof (atomic := template_declared_spine_head _ spine).
    rw head_mkApps in atomic. exact atomic.
  - assert (smaller : csize cert1 <= template_task_certificate parent).
    { eapply Nat.le_trans; [|exact bounded]. change (csize cert1 <= S (csize cert1 + csize cert2)). lia. }
    destruct (IHcert1 parent smaller earlier spine) as [T [prefix [[sorted lower] read]]].
    unfold C.deep_red_type in cert2. depelim cert2.
    destruct (template_compose_red_size _ prefix _ cert2_1) as [combined combined_size].
    exists T, combined. split; [split; [exact sorted|]|exact read].
    change (csize combined < S (csize cert1 + S (csize cert2_1 + csize cert2_2))). lia.
Qed.

(** The comparison's type query and argument query both lie below its
    caller. Product agreement follows from the two retained traces of the
    same declaration type, rather than choosing a fresh normalization. *)
Theorem template_ranked_declared_application (parent : template_task (Σ := Σ)) Γ
  na sa sb A B nb sc sd D E f a b n m T U s r
  (left : C.deep_neutral Σ Γ (tApp na sa sb A B f a) n T s)
  (right : C.deep_neutral Σ Γ (tApp nb sc sd D E f b) m U r)
  (atomic : template_declared_head f)
  (bounded : csize left + csize right <= template_task_certificate parent)
  (earlier : forall child, template_task_lt child parent -> progress child) :
  eventually (fun fuel => ∑ answer,
    template_compare_neutral declarations universes fuel (trans_local Γ)
      (trans (tApp na sa sb A B f a)) (trans (tApp nb sc sd D E f b)) = Some answer).
Proof.
  destruct (template_retained_declared_application _ left na sa sb A B f a eq_refl atomic)
    as [left_data smaller_left].
  destruct (template_retained_declared_application _ right nb sc sd D E f b eq_refl atomic)
    as [right_data smaller_right].
  destruct left_data as [nameL saL sbL domL codL sortL nfL arg_formL dom_formL prod_formL headL argL prodL].
  destruct right_data as [nameR saR sbR domR codR sortR nfR arg_formR dom_formR prod_formR headR argR prodR].
  cbn [app_certificate_head app_certificate_argument] in smaller_left, smaller_right.
  destruct (template_declared_head_trace _ headL atomic)
    as [TL [traceL [[declaredL sortedL] trace_smallerL]]].
  destruct (template_declared_head_trace _ headR atomic)
    as [TR [traceR [[declaredR sortedR] trace_smallerR]]].
  pose proof (same_type := template_declared_head_type_unique wfΣ Γ f TL TR declaredL declaredR).
  subst TR.
  pose proof (same_product := whnf_reduct_unique wfΣ hNorm hInj traceL
    (C.dn_whnf_prod Σ Γ nameL saL sbL domL codL) traceR
    (C.dn_whnf_prod Σ Γ nameR saR sbR domR codR)).
  injection same_product as names domainsorts codomainsorts domains codomains.
  subst nameR saR sbR domR codR.
  pose (head_task := ({| head_task_end := tProd nameL saL sbL domL codL;
    head_task_red := traceL; head_task_stop := C.dn_whnf_prod Σ Γ nameL saL sbL domL codL |} :
    template_head_task (Σ := Σ) Γ TL)).
  assert (head_smaller : template_task_lt (task_head Γ TL head_task) parent).
  { left. change (csize traceL + 1 < template_task_certificate parent).
    rw Nat.add_1_r. eapply Nat.le_lt_trans; [exact trace_smallerL|].
    eapply Nat.le_lt_trans; [apply Nat.le_add_r|].
    eapply Nat.lt_le_trans; [exact smaller_left|].
    eapply Nat.le_trans; [apply Nat.le_add_r|exact bounded]. }
  pose proof (head_progress := earlier _ head_smaller _ sortedL).
  pose (arguments := ({| value_task_left := argL; value_task_right := argR |} :
    template_value_task (Σ := Σ) Γ a b domL saL)).
  assert (arguments_smaller : template_task_lt (task_values Γ a b domL saL arguments) parent).
  { left. change (csize argL + csize argR < template_task_certificate parent).
    eapply Nat.lt_le_trans; [|exact bounded]. apply Nat.add_lt_mono.
    - eapply Nat.le_lt_trans; [apply Nat.le_add_l|exact smaller_left].
    - eapply Nat.le_lt_trans; [apply Nat.le_add_l|exact smaller_right]. }
  pose proof (arguments_progress := earlier _ arguments_smaller).
  pose proof (product_sorted := C.deep_type_has_type Σ _ _ _ _ prodL).
  pose proof (relevance := template_binder_relevance_sort (inversion_tProd product_sorted).1).
  rw (template_declared_head_application f na sa sb A B a atomic)
    (template_declared_head_application f nb sc sd D E b atomic).
  eapply (template_single_application_neutral_progress declarations Σ (trans_local Γ)
    (trans f) (trans a) (trans b) (trans TL) nameL (trans domL) (trans codL)).
  - exact (template_declared_head_reader wfΣ translated universes Γ f TL declaredL).
  - exact head_progress.
  - destruct arguments_progress as [bound complete]. exists bound. intros fuel enough.
    destruct (complete fuel enough) as [answer computed]. exists answer.
    unfold isconv_template_direct, template_compare in computed |- *.
    rw (template_compare_relevance_only declarations universes fuel _ _
      (template_relevance_sort nameL.(binder_relevance)) saL _ _ relevance).
    exact computed.
Qed.

Theorem template_ranked_atomic_application (parent : template_task (Σ := Σ)) Γ t u n m T U s r
  (left : C.deep_neutral Σ Γ t n T s) (right : C.deep_neutral Σ Γ u m U r) index
  (left_index : template_declared_application_head n = Some index)
  (right_index : template_declared_application_head m = Some index)
  (bounded : csize left + csize right <= template_task_certificate parent)
  (earlier : forall child, template_task_lt child parent -> progress child) :
  eventually (fun fuel => ∑ answer,
    template_compare_neutral declarations universes fuel (trans_local Γ) (trans t) (trans u) = Some answer).
Proof.
  destruct (template_neutral_declared_application _ left index left_index)
    as [atomic [na sa sb A B a same_left]].
  destruct (template_neutral_declared_application _ right index right_index)
    as [_ [nb sc sd D E b same_right]]. subst t u.
  exact (template_ranked_declared_application parent Γ na sa sb A B nb sc sd D E
    index a b n m T U s r left right atomic bounded earlier).
Qed.
End RankedApplication.
End TemplateConversionApplicationProgress.

(** * [TemplateConversionCertificateRenameSize] *)
From MetaRocq.PCUIC Require PCUICRenameDef PCUICLiftSubst PCUICSigmaCalculus.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificateRename.
Module TemplateConversionCertificateRenameSize.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Renaming preserves the size of retained normalization certificates. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICRenameDef PCUICLiftSubst PCUICSigmaCalculus.
Import PCUICNormalCertificate PCUICNormalRenaming PCUICNormalCertificateRename.
Import PCUICCertifiedComparisonOrder.
Import ssreflect ssrbool.
Import DepElim.
Import TypingCertificates.
Set Default Goal Selector "!".
Local Open Scope nat_scope.

Section Size.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
(** Branch certificates need the same well-formedness metadata as renaming. *)
Definition rename_size_goal Δ f j (source : certified_derivation Σ j)
 (renamed : nj_rename_goal (Σ := Σ) Δ f j) : Prop :=
 match j as j' return certified_derivation Σ j' -> nj_rename_goal (Σ := Σ) Δ f j' -> Prop with
 | nj_branches _ ci md id p k ctors brs n => fun source renamed =>
     forall wfp declared branches,
     certified_derivation_size _ (renamed wfp declared branches) = certified_derivation_size _ source
 | _ => fun source renamed => certified_derivation_size _ renamed = certified_derivation_size _ source
 end source renamed.

(** Reindexing a certificate changes no constructors. *)
Lemma certificate_size_reindex {I : Type} (J : I -> normalization_judgment) x y (same : x = y)
 (cert : certified_derivation Σ (J x)) :
 certified_derivation_size _ (eq_rect x (fun z => certified_derivation Σ (J z)) cert y same) =
 certified_derivation_size _ cert.
Proof. destruct same. reflexivity. Qed.

Lemma reindex_application {I : Type} (F G : I -> Type) x y (same : x = y)
 (f : F x -> G x) (arg : F y) :
 (eq_rect x (fun z => F z -> G z) f y same) arg =
 eq_rect x G (f (eq_rect y F arg x (eq_sym same))) y same.
Proof. destruct same. reflexivity. Qed.

Local Ltac push_size_casts :=
 repeat multimatch goal with
 | |- context [(@eq_rect ?I ?x ?P ?fn ?y ?same) ?arg] =>
   let F := constr:(fun z : I => ltac:(let T := eval cbv beta in (P z) in
     lazymatch T with ?A -> ?B => exact A end)) in
   let G := constr:(fun z : I => ltac:(let T := eval cbv beta in (P z) in
     lazymatch T with ?A -> ?B => exact B end)) in
   rw (reindex_application F G x y same fn arg)
 end.

Local Ltac erase_size_casts :=
 repeat multimatch goal with
 | |- context [@eq_rect ?I ?x ?P ?cert ?y ?same] =>
   let J := constr:(fun z : I => ltac:(
     let T := eval cbv beta in (P z) in
     lazymatch T with certified_derivation _ ?index => exact index end)) in
   let preserved := fresh "preserved" in
   pose proof (certificate_size_reindex J x y same cert) as preserved;
   first [rw preserved | unfold certified_derivation_size in preserved; rw preserved];
   clear preserved
 end.

Local Ltac refold_renamed_children :=
 repeat multimatch goal with
 | child : certified_derivation Σ ?j |- context[?F ?j ?c ?D ?g ?r] =>
   constr_eq child c;
   let old := constr:(@F j child D g r) in
   let new := constr:(@certified_derivation_rename cf Σ wfΣ j child D g r) in
   tryif constr_eq old new then fail else change old with new
 end.

Local Ltac variable_spine_absurd :=
 match goal with
 | same : ?t = mkApps ?head ?args |- _ =>
   destruct (mkApps_nisApp (eq_sym same) eq_refl) as [impossible _]; discriminate impossible
 | same : mkApps ?head ?args = ?t |- _ =>
   destruct (mkApps_nisApp same eq_refl) as [impossible _]; discriminate impossible
 end.

Section VariableRules.
Context {Γ Δ : context} {f : nat -> nat}.
Lemma any_rel_step_size i u (step : whred1 Σ Γ (tRel i) u) :
 certified_derivation_size _ step = 1.
Proof. unfold whred1 in step. depelim step; try variable_spine_absurd. reflexivity. Qed.

Lemma any_rel_stop_size i (stop : whne Σ Γ (tRel i)) :
 certified_derivation_size _ stop = 1.
Proof. unfold whne in stop. depelim stop; try variable_spine_absurd. reflexivity. Qed.
Lemma neutral_rel_rename_size (hr : nren (Σ := Σ) Γ Δ f) i decl s
 (found : nth_error Γ i = Some decl)
 (hne : certified_derivation Σ (nj_whne Δ (rename f (tRel i))))
 (typed : typing Σ Γ (lift0 (S i) decl.(decl_type)) (tSort s))
 (sorted : normal_sort_eqb Σ s decl.(decl_sort) = true) :
 certified_derivation_size _ (ren_neutral_rel hr found hne typed sorted) =
 S (certified_derivation_size _ hne).
Proof.
 destruct hr as [[wfD preserves] [injective [assumptions sorts]]].
 unfold ren_neutral_rel. cbn [fst snd].
 match goal with
 | |- context [preserves ?k ?decl ?ok ?located] =>
   destruct (preserves k decl ok located) as [decl' [found' [names [types bodies]]]]
 end.
 unfold eq_rect_r. push_size_casts. erase_size_casts.
 cbn [certified_derivation_size certified_derivation_rec].
 unfold eq_rect_r. push_size_casts. erase_size_casts.
 reflexivity.
Qed.
End VariableRules.

Theorem certified_derivation_rename_size j (h : certified_derivation Σ j) :
 forall Δ f (hr : nren (Σ := Σ) (nj_ctx j) Δ f),
 rename_size_goal Δ f j h (certified_derivation_rename h Δ f hr).
Proof.
 induction h; intros Θ ff hr; cbn [rename_size_goal] in *.
 all: intros.
 all: (lazy beta iota zeta delta [certified_derivation_rename certified_derivation_rect certified_derivation_rec];
 refold_renamed_children;
 lazy beta iota zeta delta [ren_delta ren_rel ren_cofix_proj ren_whne_case ren_whne_case_empty
   ren_whne_fix_short ren_whne_fix_stuck ren_whne_fix_irrel ren_type_ind ren_normal_ind
   ren_normal_construct ren_neutral_proj ren_type_prod ren_normal_prod ren_context_assum
   ren_context_def ren_args_ass ren_args_def ren_mfix_cons ren_neutral_rel ren_neutral_const
   ren_whne_case_irrel ren_iota_irrel ren_fix ren_fix_arg ren_type_neutral ren_normal_fun
   ren_normal_record ren_neutral_red ren_iota ren_proj ren_spine_cons ren_neutral_app ren_whne_rel
   ren_whne_app ren_whne_fix_undef ren_branches_cons ren_neutral_fix ren_normal_cofix ren_conj_of
   ren_neutral_case ren_neutral_case_empty ren_neutral_case_irrel ren_normal_neutral];
 unfold eq_rect_r;
 push_size_casts; erase_size_casts;
 cbn [certified_derivation_size certified_derivation_rec];
 push_size_casts; erase_size_casts;
 cbn [certified_derivation_size certified_derivation_rec];
 push_size_casts; erase_size_casts;
 repeat match goal with IH : context[certified_derivation_size] |- _ =>
   unfold certified_derivation_size in IH end;
 repeat multimatch goal with IH : context[certified_derivation_rename] |- _ =>
   progress rw IH end;
 try reflexivity).
 - apply any_rel_step_size.
 - apply any_rel_stop_size.
 - change (certified_derivation_size _
     (ren_neutral_rel hr e
       (certified_derivation_rename h Θ ff hr) t e0) =
     S (certified_derivation_size _ h)).
   rw neutral_rel_rename_size. apply f_equal. exact (IHh Θ ff hr).
Qed.
End Size.
End TemplateConversionCertificateRenameSize.

(** * [TemplateConversionNeutralProgress] *)
Module TemplateConversionNeutralProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Neutral comparisons that follow projections make only structural
    recursive calls. Their progress does not require a type reader. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping.
Import PCUICNormalCertificate PCUICNormalSound.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionSimulations.TemplateConversionSpine TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionCorrectness.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Module C := TypingCertificates.

Fixpoint template_projection_chain (t : Ast.term) : Prop :=
  match t with
  | Ast.tRel _ | Ast.tSort _ | Ast.tConst _ _ | Ast.tInd _ _ | Ast.tConstruct _ _ _ => True
  | Ast.tProj _ c => template_projection_chain c
  | _ => False
  end.

(** The neutral fallback also receives sorts and products. Only the
    scrutinees of projections are inspected before a head mismatch returns. *)
Fixpoint template_neutral_comparison_shape (t : Ast.term) : Prop :=
  match t with
  | Ast.tRel _ | Ast.tSort _ | Ast.tProd _ _ _ | Ast.tApp _ _
  | Ast.tConst _ _ | Ast.tInd _ _ | Ast.tConstruct _ _ _
  | Ast.tCase _ _ _ _ | Ast.tFix _ _ | Ast.tCoFix _ _ => True
  | Ast.tProj _ c => template_neutral_comparison_shape c
  | _ => False
  end.

Section RawProgress.
Context (declarations : Ast.Env.global_declarations) (constraints : UnivConstraintSet.t).
Local Abbreviation universes := (template_constraint_universes constraints).

Lemma template_neutral_projection_progress Γ p q c d :
  eventually (fun fuel => ∑ answer,
    template_compare_neutral declarations universes fuel Γ c d = Some answer) ->
  eventually (fun fuel => ∑ answer,
    template_compare_neutral declarations universes fuel Γ (Ast.tProj p c) (Ast.tProj q d) = Some answer).
Proof.
  intros [bound complete]. exists (S bound). intros [|fuel] enough; [lia|].
  cbn [template_compare_neutral].
  destruct (TemplateSyntacticComparison.template_syntax_equal (S fuel) _ _);
    [exists true; reflexivity|].
  destruct (eqb p q); [exact (complete fuel ltac:(lia))|exists false; reflexivity].
Qed.

Lemma template_neutral_projection_mismatch_progress Γ p c u :
  template_neutral_comparison_shape u ->
  (match u with Ast.tProj _ _ => False | _ => True end) ->
  eventually (fun fuel => ∑ answer,
    template_compare_neutral declarations universes fuel Γ (Ast.tProj p c) u = Some answer).
Proof.
  intros shape other. destruct u; cbn [template_neutral_comparison_shape] in shape;
    try contradiction.
  all: exists 1; intros [|fuel] enough; [lia|]; cbn [template_compare_neutral];
    destruct (TemplateSyntacticComparison.template_syntax_equal (S fuel) _ _);
    eexists; reflexivity.
Qed.

Theorem template_projection_chain_neutral_progress Γ : forall t u,
  template_projection_chain t -> template_neutral_comparison_shape u ->
  eventually (fun fuel => ∑ answer,
    template_compare_neutral declarations universes fuel Γ t u = Some answer).
Proof.
  fix walk 1. intros t u chain shape.
  destruct t; cbn [template_projection_chain] in chain; try contradiction.
  all: destruct u; cbn [template_neutral_comparison_shape] in shape; try contradiction.
  all: try solve [
    exists 1; intros [|fuel] enough; [lia|]; cbn [template_compare_neutral];
    destruct (TemplateSyntacticComparison.template_syntax_equal (S fuel) _ _);
    repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    eexists; reflexivity].
  match goal with
  | chain : template_projection_chain ?c, shape : template_neutral_comparison_shape ?d |- _ =>
      destruct (walk c d chain shape) as [bound complete]
  end.
  exists (S bound). intros [|fuel] enough; [lia|].
  cbn [template_compare_neutral].
  destruct (TemplateSyntacticComparison.template_syntax_equal (S fuel) _ _);
    [exists true; reflexivity|].
  destruct (eqb _ _); [exact (complete fuel ltac:(lia))|exists false; reflexivity].
Qed.
End RawProgress.

Lemma template_trans_not_projection t :
  (match t with tProj _ _ _ _ _ => False | _ => True end) ->
  match trans t with Ast.tProj _ _ => False | _ => True end.
Proof.
  destruct t; intro other; cbn [trans]; try exact I; try contradiction.
  - destruct (trans t3); exact I.
  - destruct args; exact I.
  - destruct args; exact I.
  - destruct prim as [tag value]. destruct value; exact I.
Qed.

Lemma template_trans_not_product t :
  (match t with tProd _ _ _ _ _ => False | _ => True end) ->
  match trans t with Ast.tProd _ _ _ => False | _ => True end.
Proof.
  destruct t; intro other; cbn [trans]; try exact I; try contradiction.
  - destruct (trans t3); exact I.
  - destruct args; exact I.
  - destruct args; exact I.
  - destruct prim as [tag value]. destruct value; exact I.
Qed.

Definition template_certified_neutral_shape_statement (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_whne _ t | C.nj_type_whnf _ t _ _ | C.nj_neutral _ t _ _ _ =>
      template_neutral_comparison_shape (trans t)
  | _ => unit
  end.

Lemma template_neutral_shape_mkApps h args :
  template_neutral_comparison_shape h ->
  template_neutral_comparison_shape (Ast.mkApps h args).
Proof.
  intro shape. destruct args as [|a args]; [exact shape|].
  destruct h; exact I.
Qed.

Lemma template_certified_neutral_shape {cf : checker_flags} {Σ : global_env_ext}
  j (cert : C.certified_derivation Σ j) : template_certified_neutral_shape_statement j.
Proof.
  induction cert; cbn [template_certified_neutral_shape_statement] in *; try exact tt.
  all: try exact I.
  all: try (cbn [trans]; apply template_neutral_shape_mkApps; first [exact IHcert | exact I]).
  all: try (rw trans_mkApps; apply template_neutral_shape_mkApps; exact I).
  all: first [exact IHcert | exact IHcert1 | exact IHcert4].
Qed.

Fixpoint template_projection_form (n : normal_form) : Prop :=
  match n with
  | nfRel _ | nfSort _ | nfConst _ _ => True
  | nfProj _ _ _ _ c => template_projection_form c
  | _ => False
  end.

Lemma template_projection_form_dec n : {template_projection_form n} + {~ template_projection_form n}.
Proof.
  revert n. fix decide 1. intro n. destruct n; cbn [template_projection_form];
    try (left; exact I); try (right; tauto).
  apply decide.
Defined.

Definition template_certified_projection_statement (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_type_whnf _ t n _ | C.nj_neutral _ t n _ _ | C.nj_normal_whnf _ t n _ _ _ =>
      template_projection_form n -> template_projection_chain (trans t)
  | _ => unit
  end.

Lemma template_certified_projection {cf : checker_flags} {Σ : global_env_ext}
  j (cert : C.certified_derivation Σ j) : template_certified_projection_statement j.
Proof.
  induction cert; cbn [template_certified_projection_statement] in *; try exact tt.
  all: intro chain; cbn [template_projection_form] in chain; try contradiction.
  all: first [exact I | apply IHcert1; exact chain | apply IHcert2; exact chain |
    apply IHcert4; exact chain].
Qed.

Definition template_type_without_eta {cf : checker_flags} (Σ : global_env_ext) (A : term) : Prop :=
  (match A with tProd _ _ _ _ _ => False | _ => True end) /\
  (forall i u args md id, A = tInd i u args -> declared_inductive Σ i md id -> eta_record id = false).

Definition template_projection_value_type_statement {cf : checker_flags} (Σ : global_env_ext)
  (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_normal_whnf Γ _ n A nA s => template_projection_form n ->
      (C.deep_type_whnf Σ Γ A nA s * template_type_without_eta Σ A)%type
  | _ => unit
  end.

Lemma template_projection_value_type {cf : checker_flags} {Σ : global_env_ext}
  j (cert : C.certified_derivation Σ j) : template_projection_value_type_statement Σ j.
Proof.
  induction cert; cbn [template_projection_value_type_statement] in *; try exact tt.
  all: intro chain; cbn [template_projection_form] in chain; try contradiction.
  - split; [exact cert|]. split; [exact I|]. intros i u args md id impossible. discriminate impossible.
  - split; [exact cert1|]. split; assumption.
Qed.

Definition template_neutral_value_type_statement {cf : checker_flags} (Σ : global_env_ext)
  (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_normal_whnf Γ _ n A nA s => neutral_nf n = true ->
      (C.deep_type_whnf Σ Γ A nA s * template_type_without_eta Σ A)%type
  | _ => unit
  end.

Lemma template_neutral_value_type {cf : checker_flags} {Σ : global_env_ext}
  j (cert : C.certified_derivation Σ j) : template_neutral_value_type_statement Σ j.
Proof.
  induction cert; cbn [template_neutral_value_type_statement] in *; try exact tt.
  all: intro neutral; cbn [neutral_nf] in neutral; try discriminate neutral.
  split; [exact cert1|]. split; assumption.
Qed.

Definition template_certified_value_shape_statement {cf : checker_flags} (Σ : global_env_ext)
  (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_normal_whnf _ t _ A _ _ =>
      template_type_without_eta Σ A -> template_neutral_comparison_shape (trans t)
  | _ => unit
  end.

Lemma template_certified_value_shape {cf : checker_flags} {Σ : global_env_ext}
  j (cert : C.certified_derivation Σ j) : template_certified_value_shape_statement Σ j.
Proof.
  induction cert; cbn [template_certified_value_shape_statement] in *; try exact tt.
  all: intros [nonproduct nonrecord]; try exact I; try contradiction.
  all: try (cbn [trans]; apply template_neutral_shape_mkApps; exact I).
  all: try (rw trans_mkApps; apply template_neutral_shape_mkApps; exact I).
  - exfalso. pose proof (nonrecord ind u params mdecl idecl eq_refl (proj1 d)). congruence.
  - exact (template_certified_neutral_shape _ cert2).
Qed.

Definition template_neutral_type_head (t : Ast.term) : Prop :=
  match (AstUtils.decompose_app t).1 with
  | Ast.tRel _ | Ast.tConst _ _ | Ast.tCase _ _ _ _ | Ast.tProj _ _ | Ast.tFix _ _ => True
  | _ => False
  end.

Definition template_source_neutral_type_head (t : term) : Prop :=
  match head t with
  | tRel _ | tConst _ _ | tCase _ _ _ _ | tProj _ _ _ _ _ | tFix _ _ => True
  | _ => False
  end.

Lemma template_neutral_type_head_trans t :
  template_source_neutral_type_head t -> template_neutral_type_head (trans t).
Proof.
  unfold template_source_neutral_type_head, template_neutral_type_head, head.
  destruct (decompose_app t) as [h args] eqn:spine.
  rw (template_decompose_trans spine). cbn [fst].
  destruct h; cbn [template_origin_head] in *; tauto.
Qed.

Lemma template_certified_neutral_type_head_only {cf : checker_flags} {Σ : global_env_ext} Γ t :
  C.whne Σ Γ t -> template_neutral_type_head (trans t).
Proof.
  intro neutral. apply template_neutral_type_head_trans.
  change (match C.nj_whne Γ t with
    | C.nj_whne _ t => template_source_neutral_type_head t | _ => True end).
  induction neutral; cbn; try exact I.
  - change (template_source_neutral_type_head (mkApps f [mk_app_annot na sA sB A B a])).
    unfold template_source_neutral_type_head in *. now rw head_mkApps.
  - unfold template_source_neutral_type_head. now rw head_mkApps.
  - unfold template_source_neutral_type_head. now rw head_mkApps.
  - unfold template_source_neutral_type_head. now rw head_mkApps.
Qed.

Lemma template_neutral_type_head_not_former t : template_neutral_type_head t ->
  match t with Ast.tSort _ | Ast.tProd _ _ _ => False | _ => True end.
Proof. destruct t; cbn [template_neutral_type_head AstUtils.decompose_app]; intro shape; exact shape || exact I. Qed.

Theorem template_neutral_projection_form_progress {cf : checker_flags} {Σ : global_env_ext}
  declarations Γ t u n m A B s r
  (left : C.deep_neutral Σ Γ t n A s) (right : C.deep_neutral Σ Γ u m B r)
  (chain : template_projection_form n) :
  eventually (fun fuel => ∑ answer,
    template_compare_neutral declarations (template_constraint_universes Σ) fuel
      (trans_local Γ) (trans t) (trans u) = Some answer).
Proof.
  exact (template_projection_chain_neutral_progress declarations Σ (trans_local Γ)
    (trans t) (trans u) (template_certified_projection _ left chain)
    (template_certified_neutral_shape _ right)).
Qed.
End TemplateConversionNeutralProgress.

(** * [TemplateConversionComparisonProgress] *)
From MetaRocq.SafeChecker Require TemplateSyntaxEquality.
Module TemplateConversionComparisonProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Comparison branches of the joint progress induction. Recursive calls
    use certificates retained by the comparison's operands. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICAstUtils PCUICAnnotatedCumulTyping PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalSound PCUICNormalComplete.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionCorrectness TemplateConversionHeadRanks.TemplateConversionTypeHeadShape TemplateConversionSortProgress TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionRankProgress TemplateConversionNeutralProgress TemplateConversionApplicationProgress TemplateConversionFoundations.TemplateConversionComparison TemplateConversionAgreements.TemplateConversionPositive TemplateConversionVerdicts.TemplateConversionCompleteness TemplateConversionVerdicts.TemplateConversionTermPositive TemplateConversionVerdicts.TemplateConversionWorkerPositive TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionAgreements.TemplateConversionRecordTelescope TemplateConversionHeadRanks.TemplateConversionReaderPlan TemplateConversionVerdicts.TemplateConversionReaderProgress TemplateSyntaxEquality PCUICCertifiedComparisonOrder TemplateMetadataCompleteness TemplateFixpointCompleteness.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Definition template_atomic_type_view (t : Ast.term) : Prop :=
  match t with
  | Ast.tRel _ | Ast.tSort _ | Ast.tConst _ _ | Ast.tInd _ _ => True
  | _ => False
  end.

Definition template_atomic_type_form (n : normal_form) : Prop :=
  match n with nfSort _ | nfRel _ | nfConst _ _ => True | _ => False end.

Definition template_certified_atomic_view_statement (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_type_whnf _ t n _ | C.nj_neutral _ t n _ _ =>
      template_atomic_type_form n -> template_atomic_type_view (trans t)
  | _ => unit
  end.

Lemma template_certified_atomic_view {cf : checker_flags} {Σ : global_env_ext}
  j (cert : C.certified_derivation Σ j) : template_certified_atomic_view_statement j.
Proof.
  induction cert; cbn [template_certified_atomic_view_statement] in *; try exact tt.
  all: intro atomic; cbn [template_atomic_type_form] in atomic; try contradiction.
  all: first [exact I | apply IHcert1; exact atomic | apply IHcert2; exact atomic].
Qed.

Section RawProgress.
Context (declarations : Ast.Env.global_declarations) (constraints : UnivConstraintSet.t).
Local Abbreviation universes := (template_constraint_universes constraints).

(** The outer shortcuts may accept before the worker is needed. A worker
    bound therefore suffices even when the shortcut changes with the fuel. *)
Lemma template_comparison_worker_progress Γ A s t u :
  eventually (fun fuel => ∑ answer,
    template_compare_worker declarations universes fuel Γ A s t u = Some answer) ->
  eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel Γ A s t u = Some answer).
Proof.
  intros [bound complete]. exists bound. intros fuel enough.
  unfold isconv_template_direct, template_compare, template_compare_with.
  destruct (TemplateSyntacticComparison.template_syntax_equal fuel t u);
    [exists true; reflexivity|].
  destruct (Sort.is_sprop s); [exists true; reflexivity|].
  exact (complete fuel enough).
Qed.

Lemma template_neutral_head_comparison_progress Γ A s t u H h k
  (not_product : match H with Ast.tProd _ _ _ => False | _ => True end)
  (not_former : match h with Ast.tSort _ | Ast.tProd _ _ _ => False | _ => True end)
  (observations : forall compare neutral,
    template_compare_observations declarations universes compare neutral Γ H h k =
    template_compare_ready_heads universes compare neutral Γ h k) :
  eventually (fun fuel => template_whnf declarations universes fuel Γ A = Some H) ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ t = Some h) ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ u = Some k) ->
  eventually (fun fuel => ∑ answer,
    template_compare_neutral declarations universes fuel Γ h k = Some answer) ->
  eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel Γ A s t u = Some answer).
Proof.
  intros type_head left right neutral. apply template_comparison_worker_progress.
  destruct (eventually_pair _ _ type_head
    (eventually_pair _ _ left (eventually_pair _ _ right neutral))) as [bound complete].
  exists (S bound). intros [|fuel] enough; [lia|].
  destruct (complete fuel ltac:(lia)) as [exposed_type [exposed_left [exposed_right [answer computed]]]].
  rw template_compare_worker_step.
  erewrite template_compare_step_observations;
    [|exact not_product|exact exposed_type|exact exposed_left|exact exposed_right].
  rw observations. unfold template_compare_ready_heads.
  destruct h; try contradiction; exact (existT _ answer computed).
Qed.

Lemma template_function_comparison_progress Γ A s t u na dom cod :
  eventually (fun fuel => template_whnf declarations universes fuel Γ A =
    Some (Ast.tProd na dom cod)) ->
  eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel (Ast.Env.vass na dom :: Γ) cod s
      (Ast.mkApps (Ast.lift 1 0 t) [Ast.tRel 0])
      (Ast.mkApps (Ast.lift 1 0 u) [Ast.tRel 0]) = Some answer) ->
  eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel Γ A s t u = Some answer).
Proof.
  intros head body. apply template_comparison_worker_progress.
  destruct (eventually_pair _ _ head body) as [bound complete].
  exists (S bound). intros [|fuel] enough; [lia|].
  destruct (complete fuel ltac:(lia)) as [exposed [answer computed]].
  exists answer. rw template_compare_worker_step. unfold template_compare_step.
  rw exposed. exact computed.
Qed.

(** With an identical domain the two codomains live in the same context.
    The domain comparison accepts by reflexivity at every fuel. *)
Lemma template_common_domain_comparison_progress Γ read_sort t u na dom cod cod' :
  eventually (fun fuel => template_whnf declarations universes fuel Γ t =
    Some (Ast.tProd na dom cod)) ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ u =
    Some (Ast.tProd na dom cod')) ->
  eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel (Ast.Env.vass na dom :: Γ)
      (Ast.tSort Sort.type0) (Sort.super Sort.type0) cod cod' = Some answer) ->
  eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel Γ (Ast.tSort read_sort)
      (Sort.super read_sort) t u = Some answer).
Proof.
  intros left right body. apply template_comparison_worker_progress.
  destruct (eventually_pair _ _ left (eventually_pair _ _ right body)) as [bound complete].
  exists (S (S bound)). intros [|[|fuel]] enough; try lia.
  destruct (complete (S fuel) ltac:(lia)) as [exposed_left [exposed_right [answer computed]]].
  exists answer. rw template_compare_worker_step. unfold template_compare_step.
  change (template_whnf declarations universes (S fuel) Γ (Ast.tSort read_sort))
    with (Some (Ast.tSort read_sort)).
  cbv beta iota zeta. rw exposed_left. cbv beta iota zeta. rw exposed_right.
  cbn [AstUtils.decompose_app]. rw ReflectEq.eqb_refl.
  unfold template_compare_types.
  change (template_compare_with (S fuel) (template_compare_worker declarations universes (S fuel))
    Γ (Ast.tSort Sort.type0) (Sort.super Sort.type0) dom dom)
    with (isconv_template_direct declarations universes (S fuel) Γ
      (Ast.tSort Sort.type0) (Sort.super Sort.type0) dom dom).
  rw template_compare_reflexive. exact computed.
Qed.

Lemma template_rejected_domain_comparison_progress Γ read_sort t u na na' dom dom' cod cod' :
  eventually (fun fuel => template_whnf declarations universes fuel Γ t =
    Some (Ast.tProd na dom cod)) ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ u =
    Some (Ast.tProd na' dom' cod')) ->
  eventually (fun fuel =>
    template_compare_types (template_compare_with fuel (template_compare_worker declarations universes fuel))
      Γ dom dom' = Some false) ->
  eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel Γ (Ast.tSort read_sort)
      (Sort.super read_sort) t u = Some answer).
Proof.
  intros left right domain. apply template_comparison_worker_progress.
  destruct (eventually_pair _ _ left (eventually_pair _ _ right domain)) as [bound complete].
  exists (S (S bound)). intros [|[|fuel]] enough; try lia.
  destruct (complete (S fuel) ltac:(lia)) as [exposed_left [exposed_right rejected]].
  exists false. rw template_compare_worker_step. unfold template_compare_step.
  change (template_whnf declarations universes (S fuel) Γ (Ast.tSort read_sort))
    with (Some (Ast.tSort read_sort)).
  cbv beta iota zeta. rw exposed_left. cbv beta iota zeta. rw exposed_right.
  cbn [AstUtils.decompose_app]. destruct (eqb na.(binder_relevance) na'.(binder_relevance));
    [now rw rejected|reflexivity].
Qed.

Lemma template_product_relevance_mismatch_progress Γ read_sort t u na na' dom dom' cod cod'
  (different : na.(binder_relevance) <> na'.(binder_relevance)) :
  eventually (fun fuel => template_whnf declarations universes fuel Γ t =
    Some (Ast.tProd na dom cod)) ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ u =
    Some (Ast.tProd na' dom' cod')) ->
  eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel Γ (Ast.tSort read_sort)
      (Sort.super read_sort) t u = Some answer).
Proof.
  intros left right. apply template_comparison_worker_progress.
  destruct (eventually_pair _ _ left right) as [bound complete].
  exists (S (S bound)). intros [|[|fuel]] enough; try lia.
  destruct (complete (S fuel) ltac:(lia)) as [exposed_left exposed_right].
  exists false. rw template_compare_worker_step. unfold template_compare_step.
  change (template_whnf declarations universes (S fuel) Γ (Ast.tSort read_sort))
    with (Some (Ast.tSort read_sort)).
  cbv beta iota zeta. rw exposed_left. cbv beta iota zeta. rw exposed_right.
  cbn [AstUtils.decompose_app].
  destruct (eqb na.(binder_relevance) na'.(binder_relevance)) eqn:same; [|reflexivity].
  apply ReflectEq.eqb_eq in same. contradiction.
Qed.

(** An atomic left head either compares indices/universes or disagrees
    with the right head's constructor. Neither path makes a recursive call. *)
Lemma template_atomic_neutral_comparison_defined fuel Γ t u :
  template_atomic_type_view t -> template_supported_type_view u ->
  ∑ answer, template_compare_neutral declarations universes (S fuel) Γ t u = Some answer.
Proof.
  intros atomic supported. destruct t; cbn [template_atomic_type_view] in atomic;
    try contradiction.
  all: destruct u;
    cbn [template_supported_type_view template_supported_type_head AstUtils.decompose_app] in supported;
    try contradiction.
  all: cbn [template_compare_neutral];
    destruct (TemplateSyntacticComparison.template_syntax_equal (S fuel) _ _);
    try (eexists; reflexivity).
  all: repeat match goal with
    | |- context [if ?b then _ else _] => destruct b
    end; eexists; reflexivity.
Qed.

Theorem template_atomic_type_comparison_progress Γ read_sort t u h k :
  template_atomic_type_view h -> template_supported_type_view k ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ t = Some h) ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ u = Some k) ->
  eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel Γ (Ast.tSort read_sort)
      (Sort.super read_sort) t u = Some answer).
Proof.
  intros atomic supported left right. apply template_comparison_worker_progress.
  destruct (eventually_pair _ _ left right) as [bound complete].
  exists (S (S bound)). intros [|[|fuel]] enough; try lia.
  destruct (complete (S fuel) ltac:(lia)) as [exposed_left exposed_right].
  rw template_compare_worker_step. unfold template_compare_step.
  change (template_whnf declarations universes (S fuel) Γ (Ast.tSort read_sort))
    with (Some (Ast.tSort read_sort)).
  cbv beta iota zeta. rw exposed_left. cbv beta iota zeta. rw exposed_right.
  cbn [AstUtils.decompose_app].
  destruct h; cbn [template_atomic_type_view] in atomic; try contradiction.
  all: cbv beta iota zeta.
  all: try (match type of exposed_left with
    | _ = Some ?h => exact (template_atomic_neutral_comparison_defined fuel Γ h k atomic supported)
    end).
  all: destruct k; try (match type of exposed_left with
    | _ = Some ?h => match type of exposed_right with
      | _ = Some ?k => exact (template_atomic_neutral_comparison_defined fuel Γ h k atomic supported)
      end
    end).
  all: eexists; reflexivity.
Qed.

Theorem template_projection_head_comparison_progress Γ A s t u H h k
  (not_product : match H with Ast.tProd _ _ _ => False | _ => True end)
  (observations : forall compare neutral,
    template_compare_observations declarations universes compare neutral Γ H h k =
    template_compare_ready_heads universes compare neutral Γ h k) :
  template_projection_chain h -> template_neutral_comparison_shape k ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ A = Some H) ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ t = Some h) ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ u = Some k) ->
  eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel Γ A s t u = Some answer).
Proof.
  intros chain shape type_head left right. apply template_comparison_worker_progress.
  pose proof (neutral := template_projection_chain_neutral_progress declarations constraints Γ h k chain shape).
  destruct (eventually_pair _ _ type_head
    (eventually_pair _ _ left (eventually_pair _ _ right neutral))) as [bound complete].
  exists (S (S bound)). intros [|[|fuel]] enough; try lia.
  destruct (complete (S fuel) ltac:(lia)) as [exposed_type [exposed_left [exposed_right [answer computed]]]].
  rw template_compare_worker_step.
  erewrite template_compare_step_observations;
    [|exact not_product|exact exposed_type|exact exposed_left|exact exposed_right].
  rw observations. unfold template_compare_ready_heads.
  destruct h; cbn [template_projection_chain] in chain; try contradiction.
  all: destruct k; try exact (existT _ answer computed).
  all: eexists; reflexivity.
Qed.

Theorem template_projection_value_comparison_progress Γ A s t u assigned h k :
  template_projection_chain h -> template_neutral_comparison_shape k ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ A = Some (Ast.tSort assigned)) ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ t = Some h) ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ u = Some k) ->
  eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel Γ A s t u = Some answer).
Proof.
  exact (template_projection_head_comparison_progress Γ A s t u (Ast.tSort assigned) h k
    I ltac:(intros; reflexivity)).
Qed.

Theorem template_projection_type_comparison_progress Γ read_sort t u h k :
  template_projection_chain h -> template_neutral_comparison_shape k ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ t = Some h) ->
  eventually (fun fuel => template_whnf declarations universes fuel Γ u = Some k) ->
  eventually (fun fuel => ∑ answer,
    isconv_template_direct declarations universes fuel Γ (Ast.tSort read_sort)
      (Sort.super read_sort) t u = Some answer).
Proof.
  intros chain shape left right.
  eapply template_projection_value_comparison_progress; try eassumption.
  exists 1. intros [|fuel] enough; [lia|reflexivity].
Qed.
End RawProgress.

Section RetainedComponents.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Definition template_retained_projection_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_neutral Γ t _ _ _ => fun cert => forall p u params field_sort c,
      t = tProj p u params field_sort c ->
      ∑ nc Tc sc, ∑ child : C.deep_neutral Σ Γ c nc Tc sc, csize child < csize cert
  | _ => fun _ => unit
  end cert.

Lemma template_retained_projection j (cert : C.certified_derivation Σ j) :
  template_retained_projection_statement j cert.
Proof.
  induction cert; cbn [template_retained_projection_statement] in *; try exact tt.
  all: intros pr inst pars field_sort0 scrutinee same; try discriminate same.
  - noconf same. exists nc, _, src, cert4.
    change (csize cert4 < S (csize cert1 + csize cert2 + csize cert3 +
      csize cert4 + csize cert5 + csize cert6 + csize cert7)). lia.
  - exfalso. destruct (mkApps_shape (tFix mfix idx) args) as [head|app].
    + rw head in same. discriminate same.
    + rw same in app. discriminate app.
  - destruct (IHcert1 pr inst pars field_sort0 scrutinee same) as [nc [Tc [sc [child smaller]]]].
    exists nc, Tc, sc, child. change (csize child < S (csize cert1 + csize cert2)). lia.
Qed.

(** A stopped source has no hidden prefix before its eta certificate. The
    selected body is consequently a strict subcertificate, even though its
    syntax is larger than that of the source. *)
Lemma template_retained_stopped_eta Γ f A n nA s
  (cert : C.deep_normal Σ Γ f n A nA s)
  (nonproof : Sort.is_sprop s = false) (stopped : C.whnf Σ Γ f)
  na sa sb dom cod (type_head : C.whred Σ Γ A (tProd na sa sb dom cod)) :
  ∑ nf nB, ∑ body : C.deep_normal Σ (Γ ,, vass na sa dom)
    (tApp na sa sb (lift0 1 dom) (lift 1 1 cod) (lift0 1 f) (tRel 0)) nf cod nB sb,
    csize body < csize cert.
Proof.
  unfold C.deep_normal in cert. depelim cert; [|discriminate nonproof].
  unfold C.deep_red_type in cert1. depelim cert1.
  pose proof (same_type := whnf_reduct_unique wfΣ hNorm hInj cert1_1 cert1_2
    type_head (C.dn_whnf_prod Σ Γ na sa sb dom cod)). subst A'.
  unfold C.deep_red_term in cert2. depelim cert2.
  pose proof (same_term := whnf_reduct_unique wfΣ hNorm hInj cert2_1 cert2_2
    (C.dn_red_refl Σ Γ f) stopped). subst t'.
  unfold C.deep_normal_whnf in cert3. depelim cert3; [|contradiction].
  exists nf, nB, cert3_3.
  change (csize cert3_3 <
    S (S (csize cert1_1 + csize cert1_2) + S (csize cert2_1 + csize cert2_2) +
      S (csize cert3_1 + csize cert3_2 + csize cert3_3))). lia.
Qed.

Lemma template_retained_product_codomain Γ T n s
  (cert : C.deep_type Σ Γ T n s) na sa sb dom cod
  (type_head : C.whred Σ Γ T (tProd na sa sb dom cod)) :
  ∑ nB, ∑ body : C.deep_type Σ (Γ ,, vass na sa dom) cod nB sb,
    csize body < csize cert.
Proof.
  unfold C.deep_type in cert. depelim cert.
  unfold C.deep_red_type in cert1. depelim cert1.
  pose proof (same := whnf_reduct_unique wfΣ hNorm hInj cert1_1 cert1_2
    type_head (C.dn_whnf_prod Σ Γ na sa sb dom cod)). subst A'.
  unfold C.deep_type_whnf in cert2. depelim cert2.
  - exists nB, cert2_2.
    change (csize cert2_2 < S (S (csize cert1_1 + csize cert1_2) +
      S (csize cert2_1 + csize cert2_2))). lia.
  - exfalso. pose proof (whne_not_value_former _ _ cert2_1) as impossible.
    discriminate impossible.
Qed.

Lemma template_retained_product_domain Γ T n s
  (cert : C.deep_type Σ Γ T n s) na sa sb dom cod
  (type_head : C.whred Σ Γ T (tProd na sa sb dom cod)) :
  ∑ nA, ∑ domain : C.deep_type Σ Γ dom nA sa,
    csize domain < csize cert.
Proof.
  unfold C.deep_type in cert. depelim cert.
  unfold C.deep_red_type in cert1. depelim cert1.
  pose proof (same := whnf_reduct_unique wfΣ hNorm hInj cert1_1 cert1_2
    type_head (C.dn_whnf_prod Σ Γ na sa sb dom cod)). subst A'.
  unfold C.deep_type_whnf in cert2. depelim cert2.
  - exists nA, cert2_1.
    change (csize cert2_1 < S (S (csize cert1_1 + csize cert1_2) +
      S (csize cert2_1 + csize cert2_2))). lia.
  - exfalso. pose proof (whne_not_value_former _ _ cert2_1) as impossible.
    discriminate impossible.
Qed.
End RetainedComponents.

Section RankedComparisons.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (compatible : @PCUICGuardAnnotationInterface.GuardAnnotationInvariant cf)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).
Local Abbreviation progress := (template_task_progress (cf := cf) (Σ := Σ) (declarations := declarations)).

Definition template_neutral_progress_below bound : Type :=
  forall Γ t u n m A B s r (left : C.deep_neutral Σ Γ t n A s)
    (right : C.deep_neutral Σ Γ u m B r), csize left + csize right < bound ->
    eventually (fun fuel => ∑ answer,
      template_compare_neutral declarations universes fuel (trans_local Γ) (trans t) (trans u) = Some answer).

Definition template_neutral_recursive_head (t : term) : Prop :=
  match trans t with
  | Ast.tApp _ _ | Ast.tCase _ _ _ _ | Ast.tFix _ _ => True
  | _ => False
  end.

Definition template_neutral_progress_statement (j : C.normalization_judgment) : Type :=
  match j with
  | C.nj_neutral Γ t n A s => forall original : C.deep_neutral Σ Γ t n A s,
      forall u m B r, C.deep_neutral Σ Γ u m B r ->
      eventually (fun fuel => ∑ answer,
        template_compare_neutral declarations universes fuel (trans_local Γ) (trans t) (trans u) = Some answer)
  | _ => unit
  end.

(** Projection descent and changes of inferred type are handled here.
    The remaining premise names exactly the heads whose comparison calls
    the type reader, compares case components, or compares a recursive block. *)
Theorem template_neutral_progress_from_recursive_heads
  (remaining : forall Γ t u n m A B s r,
    C.deep_neutral Σ Γ t n A s -> C.deep_neutral Σ Γ u m B r ->
    template_neutral_recursive_head t ->
    eventually (fun fuel => ∑ answer,
      template_compare_neutral declarations universes fuel (trans_local Γ) (trans t) (trans u) = Some answer)) :
  forall j (cert : C.certified_derivation Σ j), template_neutral_progress_statement j.
Proof.
  intros j cert. induction cert; cbn [template_neutral_progress_statement] in *; try exact tt.
  all: intros original rhs rhsform rhsTy rhssort rhsCert.
  - apply template_projection_chain_neutral_progress; [exact I|].
    exact (template_certified_neutral_shape _ rhsCert).
  - apply template_projection_chain_neutral_progress; [exact I|].
    exact (template_certified_neutral_shape _ rhsCert).
  - eapply (remaining _ _ _ _ _ _ _ _ _ original rhsCert).
    unfold template_neutral_recursive_head. cbn [trans]. destruct (trans f); exact I.
  - destruct rhs; try solve [
      apply template_neutral_projection_mismatch_progress;
      [exact (template_certified_neutral_shape _ rhsCert) | apply template_trans_not_projection; exact I]].
    match type of rhsCert with
    | C.deep_neutral _ _ (tProj ?q ?inst ?params ?fs ?d) _ _ _ =>
        destruct (template_retained_projection _ rhsCert q inst params fs d eq_refl)
          as [nd [Td [sd [child_right smaller_right]]]]
    end.
    apply template_neutral_projection_progress.
    exact (IHcert4 cert4 _ _ _ _ child_right).
  - exact (remaining _ _ _ _ _ _ _ _ _ original rhsCert I).
  - exact (remaining _ _ _ _ _ _ _ _ _ original rhsCert I).
  - exact (remaining _ _ _ _ _ _ _ _ _ original rhsCert I).
  - eapply (remaining _ _ _ _ _ _ _ _ _ original rhsCert).
    unfold template_neutral_recursive_head. rw trans_mkApps. destruct args; exact I.
  - exact (IHcert1 cert1 _ _ _ _ rhsCert).
Qed.

(** Both scrutinee certificates retain their own inferred types and sorts.
    Projection congruence needs no agreement between those annotations. *)
Theorem template_ranked_neutral_projection Γ p q inst inst' params params' field_sort field_sort'
  c d n m A B s r
  (left : C.deep_neutral Σ Γ (tProj p inst params field_sort c) n A s)
  (right : C.deep_neutral Σ Γ (tProj q inst' params' field_sort' d) m B r)
  (earlier : template_neutral_progress_below (csize left + csize right)) :
  eventually (fun fuel => ∑ answer,
    template_compare_neutral declarations universes fuel (trans_local Γ)
      (trans (tProj p inst params field_sort c))
      (trans (tProj q inst' params' field_sort' d)) = Some answer).
Proof.
  destruct (template_retained_projection _ left p inst params field_sort c eq_refl)
    as [nc [Tc [sc [child_left smaller_left]]]].
  destruct (template_retained_projection _ right q inst' params' field_sort' d eq_refl)
    as [nd [Td [sd [child_right smaller_right]]]].
  apply template_neutral_projection_progress.
  exact (earlier Γ c d nc nd Tc Td sc sd child_left child_right ltac:(lia)).
Qed.

Lemma template_ranked_proof_comparison Γ t u A
  (parent : template_value_task (Σ := Σ) Γ t u A sSProp) :
  progress (task_values Γ t u A sSProp parent).
Proof.
  exists 0. intros fuel _. exists true. apply template_compare_irrelevant.
Qed.

Lemma template_ranked_reflexive_comparison Γ t A s
  (parent : template_value_task (Σ := Σ) Γ t t A s) :
  progress (task_values Γ t t A s parent).
Proof.
  exists 0. intros fuel _. exists true. apply template_compare_reflexive.
Qed.

Lemma template_ranked_type_heads_at Γ A B s
  (parent : template_type_task (Σ := Σ) Γ A B s) H K
  (left_head : C.whred Σ Γ A H) (normal_left : C.whnf Σ Γ H)
  (right_head : C.whred Σ Γ B K) (normal_right : C.whnf Σ Γ K)
  (earlier : forall child, template_task_lt child (task_types Γ A B s parent) -> progress child) :
  (eventually (fun fuel => template_whnf declarations universes fuel
    (trans_local Γ) (trans A) = Some (trans H))) *
  (eventually (fun fuel => template_whnf declarations universes fuel
    (trans_local Γ) (trans B) = Some (trans K))).
Proof.
  destruct (template_ranked_type_heads Γ A B s parent earlier) as [left [right [read_left read_right]]].
  pose proof (same_left := whnf_reduct_unique wfΣ hNorm hInj left.(head_task_red)
    left.(head_task_stop) left_head normal_left).
  pose proof (same_right := whnf_reduct_unique wfΣ hNorm hInj right.(head_task_red)
    right.(head_task_stop) right_head normal_right).
  split.
  - rw -same_left. exact (read_left _ (C.deep_type_has_type Σ _ _ _ _ parent.(type_task_left))).
  - rw -same_right. exact (read_right _ (C.deep_type_has_type Σ _ _ _ _ parent.(type_task_right))).
Qed.

Lemma template_certified_observations_without_eta Γ T n s
  (cert : C.deep_type_whnf Σ Γ T n s) (without_eta : template_type_without_eta Σ T)
  compare neutral Δ t u :
  template_compare_observations declarations universes compare neutral Δ (trans T) t u =
  template_compare_ready_heads universes compare neutral Δ t u.
Proof.
  destruct without_eta as [nonproduct nonrecord].
  unfold C.deep_type_whnf in cert. depelim cert.
  - reflexivity.
  - contradiction.
  - destruct (template_declared_inductive wfΣ translated d)
      as [rawmd [rawid [[block body] lookup]]].
    unfold template_compare_observations.
    change (trans (tInd i u args)) with (Ast.mkApps (Ast.tInd i u) (map trans args)).
    rw (AstUtils.decompose_app_mkApps (Ast.tInd i u) _ eq_refl) lookup
      (template_translated_eta_record _ _ _ _ _ _ body)
      (nonrecord i u args mdecl idecl eq_refl d). reflexivity.
  - pose proof (shape := template_certified_neutral_type_head_only Γ T cert1).
    unfold template_neutral_type_head in shape. unfold template_compare_observations.
    destruct (AstUtils.decompose_app (trans T)) as [h args]. cbn [fst] in shape.
    destruct h; try contradiction; reflexivity.
Qed.

(** Neutral comparison keeps each operand's own inferred type. The enclosing
    type comparison supplies the smaller head queries; the continuation
    follows the two retained neutral certificates at a smaller total size. *)
Theorem template_ranked_neutral_type_comparison Γ A B s
  (parent : template_type_task (Σ := Σ) Γ A B s)
  (neutral_left : neutral_nf parent.(type_task_left_form) = true)
  (neutral_right : neutral_nf parent.(type_task_right_form) = true)
  (finish : forall t u T U st su
    (left : C.deep_neutral Σ Γ t parent.(type_task_left_form) T st)
    (right : C.deep_neutral Σ Γ u parent.(type_task_right_form) U su),
    csize left + csize right < template_type_task_size parent ->
    eventually (fun fuel => ∑ answer,
      template_compare_neutral declarations universes fuel (trans_local Γ) (trans t) (trans u) = Some answer))
  (earlier : forall child, template_task_lt child (task_types Γ A B s parent) -> progress child) :
  progress (task_types Γ A B s parent).
Proof.
  remember parent.(type_task_left) as left eqn:same_left.
  remember parent.(type_task_right) as right eqn:same_right.
  unfold C.deep_type in left, right. depelim left. depelim right.
  destruct (template_retained_neutral _ left2 neutral_left) as [T [st [inner_left smaller_left]]].
  destruct (template_retained_neutral _ right2 neutral_right) as [U [su [inner_right smaller_right]]].
  assert (smaller : csize inner_left + csize inner_right < template_type_task_size parent).
  { unfold template_type_task_size. rw -same_left -same_right.
    change (csize inner_left + csize inner_right <
      S (csize left1 + csize left2) + S (csize right1 + csize right2)). lia. }
  pose proof (neutral := finish _ _ _ _ _ _ inner_left inner_right smaller).
  unfold C.deep_red_type in left1, right1. depelim left1. depelim right1.
  destruct (template_ranked_type_heads_at Γ A B s parent _ _ left1_1 left1_2
    right1_1 right1_2 earlier) as [read_left read_right].
  eapply (template_neutral_head_comparison_progress declarations Σ (trans_local Γ)
    (trans (tSort s)) (Sort.super s) (trans A) (trans B) (trans (tSort s))
    (trans A') (trans A'0)).
  - exact I.
  - apply template_neutral_type_head_not_former.
    exact (template_certified_neutral_type_head_only Γ A'
      (normal_derivation_neutral_whne wfΣ inner_left)).
  - intros. reflexivity.
  - exists 1. intros [|fuel] enough; [lia|reflexivity].
  - exact read_left.
  - exact read_right.
  - exact neutral.
Qed.

Theorem template_ranked_atomic_application_types Γ A B s
  (parent : template_type_task (Σ := Σ) Γ A B s) index
  (left_index : template_declared_application_head parent.(type_task_left_form) = Some index)
  (right_index : template_declared_application_head parent.(type_task_right_form) = Some index)
  (earlier : forall child, template_task_lt child (task_types Γ A B s parent) -> progress child) :
  progress (task_types Γ A B s parent).
Proof.
  eapply template_ranked_neutral_type_comparison.
  - exact (template_declared_application_neutral _ _ left_index).
  - exact (template_declared_application_neutral _ _ right_index).
  - intros t u T U st su left right smaller.
    exact (template_ranked_atomic_application wfΣ hInj hNorm translated (task_types Γ A B s parent)
      Γ t u _ _ T U st su left right index left_index right_index (Nat.lt_le_incl _ _ smaller) earlier).
  - exact earlier.
Qed.

Theorem template_ranked_neutral_value_comparison Γ t u A s
  (parent : template_value_task (Σ := Σ) Γ t u A s) (nonproof : Sort.is_sprop s = false)
  (neutral_left : neutral_nf (value_task_left_form Γ t u A s parent) = true)
  (neutral_right : neutral_nf (value_task_right_form Γ t u A s parent) = true)
  (finish : forall ht hu T U st su
    (left : C.deep_neutral Σ Γ ht (value_task_left_form Γ t u A s parent) T st)
    (right : C.deep_neutral Σ Γ hu (value_task_right_form Γ t u A s parent) U su),
    csize left + csize right < template_value_task_size parent ->
    eventually (fun fuel => ∑ answer,
      template_compare_neutral declarations universes fuel (trans_local Γ) (trans ht) (trans hu) = Some answer))
  (earlier : forall child, template_task_lt child (task_values Γ t u A s parent) -> progress child) :
  progress (task_values Γ t u A s parent).
Proof.
  destruct (template_ranked_value_heads Γ t u A s parent nonproof earlier)
    as [[[type_head_task read_type] [left_head_task read_left]] [right_head_task read_right]].
  pose proof (sorted := C.deep_type_has_type Σ _ _ _ _
    (C.deep_normal_boundary Σ _ _ _ _ _ _ parent.(value_task_left))).
  pose proof (readA := read_type _ sorted).
  pose proof (readt := read_left _ (C.normal_derivation_typing Σ _ parent.(value_task_left))).
  pose proof (readu := read_right _ (C.normal_derivation_typing Σ _ parent.(value_task_right))).
  remember parent.(value_task_left) as left eqn:same_left.
  remember parent.(value_task_right) as right eqn:same_right.
  unfold C.deep_normal in left, right.
  depelim left; [|discriminate nonproof]. depelim right; [|discriminate nonproof].
  destruct (template_retained_neutral _ left3 neutral_left) as [T [st [inner_left smaller_left]]].
  destruct (template_retained_neutral _ right3 neutral_right) as [U [su [inner_right smaller_right]]].
  assert (smaller : csize inner_left + csize inner_right < template_value_task_size parent).
  { unfold template_value_task_size. rw -same_left -same_right.
    change (csize inner_left + csize inner_right <
      S (csize left1 + csize left2 + csize left3) + S (csize right1 + csize right2 + csize right3)). lia. }
  pose proof (neutral := finish _ _ _ _ _ _ inner_left inner_right smaller).
  unfold C.deep_red_type in left1, right1. depelim left1. depelim right1.
  pose proof (same_type_right := whnf_reduct_unique wfΣ hNorm hInj right1_1 right1_2 left1_1 left1_2).
  subst A'0.
  unfold C.deep_red_term in left2, right2. depelim left2. depelim right2.
  destruct (template_neutral_value_type _ left3 neutral_left) as [type_cert without_eta].
  pose proof (same_type := whnf_reduct_unique wfΣ hNorm hInj type_head_task.(head_task_red)
    type_head_task.(head_task_stop) left1_1 left1_2).
  pose proof (same_head_left := whnf_reduct_unique wfΣ hNorm hInj left_head_task.(head_task_red)
    left_head_task.(head_task_stop) left2_1 left2_2).
  pose proof (same_head_right := whnf_reduct_unique wfΣ hNorm hInj right_head_task.(head_task_red)
    right_head_task.(head_task_stop) right2_1 right2_2).
  eapply (template_neutral_head_comparison_progress declarations Σ (trans_local Γ)
    (trans A) s (trans t) (trans u) (trans A') (trans t') (trans t'0)).
  - exact (template_trans_not_product A' (proj1 without_eta)).
  - apply template_neutral_type_head_not_former.
    exact (template_certified_neutral_type_head_only Γ t' (normal_derivation_neutral_whne wfΣ inner_left)).
  - intros compare neutral_compare.
    exact (template_certified_observations_without_eta Γ A' _ s type_cert without_eta
      compare neutral_compare (trans_local Γ) (trans t') (trans t'0)).
  - now rw -same_type.
  - now rw -same_head_left.
  - now rw -same_head_right.
  - exact neutral.
Qed.

Theorem template_ranked_atomic_application_values Γ t u A s
  (parent : template_value_task (Σ := Σ) Γ t u A s) (nonproof : Sort.is_sprop s = false) index
  (left_index : template_declared_application_head (value_task_left_form Γ t u A s parent) = Some index)
  (right_index : template_declared_application_head (value_task_right_form Γ t u A s parent) = Some index)
  (earlier : forall child, template_task_lt child (task_values Γ t u A s parent) -> progress child) :
  progress (task_values Γ t u A s parent).
Proof.
  eapply template_ranked_neutral_value_comparison; [exact nonproof| | | |exact earlier].
  - exact (template_declared_application_neutral _ _ left_index).
  - exact (template_declared_application_neutral _ _ right_index).
  - intros ht hu T U st su left right smaller.
    exact (template_ranked_atomic_application wfΣ hInj hNorm translated (task_values Γ t u A s parent)
      Γ ht hu _ _ T U st su left right index left_index right_index (Nat.lt_le_incl _ _ smaller) earlier).
Qed.

Theorem template_ranked_atomic_type_comparison Γ A B s
  (parent : template_type_task (Σ := Σ) Γ A B s) H
  (left_head : C.whred Σ Γ A H) (normal_left : C.whnf Σ Γ H)
  (atomic : template_atomic_type_view (trans H))
  (earlier : forall child, template_task_lt child (task_types Γ A B s parent) -> progress child) :
  progress (task_types Γ A B s parent).
Proof.
  destruct (template_ranked_type_heads Γ A B s parent earlier) as [left [right [read_left read_right]]].
  pose proof (typed_left := C.deep_type_has_type Σ _ _ _ _ parent.(type_task_left)).
  pose proof (typed_right := C.deep_type_has_type Σ _ _ _ _ parent.(type_task_right)).
  pose proof (same := whnf_reduct_unique wfΣ hNorm hInj left.(head_task_red)
    left.(head_task_stop) left_head normal_left).
  eapply (template_atomic_type_comparison_progress declarations Σ (trans_local Γ) s
    (trans A) (trans B) (trans H) (trans right.(head_task_end))).
  - exact atomic.
  - eapply (template_certified_type_head_supported wfΣ hInj hNorm hComparison
      (s := s)); [|exact right.(head_task_stop)].
    exact (template_retained_red_typing wfΣ hInj hNorm hComparison _ right.(head_task_red) _ typed_right).
  - rw -same. exact (read_left _ typed_left).
  - exact (read_right _ typed_right).
Qed.

(** No head query is supplied by the caller here: the atomic form selects
    both the endpoint and its trace from the original type certificate. *)
Theorem template_ranked_atomic_form_comparison Γ A B s
  (parent : template_type_task (Σ := Σ) Γ A B s)
  (atomic : template_atomic_type_form parent.(type_task_left_form))
  (earlier : forall child, template_task_lt child (task_types Γ A B s parent) -> progress child) :
  progress (task_types Γ A B s parent).
Proof.
  pose proof (cert := parent.(type_task_left)).
  unfold C.deep_type in cert. depelim cert.
  pose proof (view := template_certified_atomic_view _ cert2 atomic).
  unfold C.deep_red_type in cert1. depelim cert1.
  exact (template_ranked_atomic_type_comparison Γ A B s parent A'
    cert1_1 cert1_2 view earlier).
Qed.

Theorem template_ranked_projection_form_comparison Γ A B s
  (parent : template_type_task (Σ := Σ) Γ A B s)
  (chain : template_projection_form parent.(type_task_left_form))
  (earlier : forall child, template_task_lt child (task_types Γ A B s parent) -> progress child) :
  progress (task_types Γ A B s parent).
Proof.
  pose proof (left := parent.(type_task_left)).
  pose proof (right := parent.(type_task_right)).
  unfold C.deep_type in left, right. depelim left. depelim right.
  pose proof (left_shape := template_certified_projection _ left2 chain).
  pose proof (right_shape := template_certified_neutral_shape _ right2).
  unfold C.deep_red_type in left1, right1. depelim left1. depelim right1.
  destruct (template_ranked_type_heads_at Γ A B s parent _ _ left1_1 left1_2
    right1_1 right1_2 earlier) as [read_left read_right].
  exact (template_projection_type_comparison_progress declarations Σ (trans_local Γ) s
    (trans A) (trans B) (trans A') (trans A'0) left_shape right_shape read_left read_right).
Qed.

(** The left projection form certifies that neither function nor record eta
    applies at the exposed type. Subject reductions may be nonempty: their
    original retained head tasks supply the bounds. *)
Theorem template_ranked_projection_value_comparison Γ t u A s
  (parent : template_value_task (Σ := Σ) Γ t u A s)
  (nonproof : Sort.is_sprop s = false)
  (chain : template_projection_form (value_task_left_form Γ t u A s parent))
  (earlier : forall child, template_task_lt child (task_values Γ t u A s parent) -> progress child) :
  progress (task_values Γ t u A s parent).
Proof.
  destruct (template_ranked_value_heads Γ t u A s parent nonproof earlier)
    as [[[type_head_task read_type] [left_head_task read_left]] [right_head_task read_right]].
  pose proof (sorted := C.deep_type_has_type Σ _ _ _ _
    (C.deep_normal_boundary Σ _ _ _ _ _ _ parent.(value_task_left))).
  pose proof (readA := read_type _ sorted).
  pose proof (readt := read_left _ (C.normal_derivation_typing Σ _ parent.(value_task_left))).
  pose proof (readu := read_right _ (C.normal_derivation_typing Σ _ parent.(value_task_right))).
  pose proof (left := parent.(value_task_left)).
  pose proof (right := parent.(value_task_right)).
  unfold C.deep_normal in left, right.
  depelim left; [|discriminate nonproof]. depelim right; [|discriminate nonproof].
  unfold C.deep_red_type in left1, right1. depelim left1. depelim right1.
  pose proof (same_type_right := whnf_reduct_unique wfΣ hNorm hInj right1_1 right1_2
    left1_1 left1_2). subst A'0.
  unfold C.deep_red_term in left2, right2. depelim left2. depelim right2.
  destruct (template_projection_value_type _ left3 chain) as [type_cert without_eta].
  pose proof (left_shape := template_certified_projection _ left3 chain).
  pose proof (right_shape := template_certified_value_shape _ right3 without_eta).
  pose proof (same_type := whnf_reduct_unique wfΣ hNorm hInj type_head_task.(head_task_red)
    type_head_task.(head_task_stop) left1_1 left1_2).
  pose proof (same_left := whnf_reduct_unique wfΣ hNorm hInj left_head_task.(head_task_red)
    left_head_task.(head_task_stop) left2_1 left2_2).
  pose proof (same_right := whnf_reduct_unique wfΣ hNorm hInj right_head_task.(head_task_red)
    right_head_task.(head_task_stop) right2_1 right2_2).
  eapply (template_projection_head_comparison_progress declarations Σ (trans_local Γ)
    (trans A) s (trans t) (trans u) (trans A') (trans t') (trans t'0)).
  - exact (template_trans_not_product A' (proj1 without_eta)).
  - intros compare neutral.
    exact (template_certified_observations_without_eta Γ A' _ s type_cert without_eta
      compare neutral (trans_local Γ) (trans t') (trans t'0)).
  - exact left_shape.
  - exact right_shape.
  - now rw -same_type.
  - now rw -same_left.
  - now rw -same_right.
Qed.

(** Products with the same domain select their codomain certificates in
    exactly the context used by the executable comparison. *)
Theorem template_ranked_common_domain_comparison Γ A B s
  (parent : template_type_task (Σ := Σ) Γ A B s) na sa sb dom cod cod'
  (left_head : C.whred Σ Γ A (tProd na sa sb dom cod))
  (right_head : C.whred Σ Γ B (tProd na sa sb dom cod'))
  (earlier : forall child, template_task_lt child (task_types Γ A B s parent) -> progress child) :
  progress (task_types Γ A B s parent).
Proof.
  destruct (template_retained_product_codomain wfΣ hInj hNorm Γ A _ s
    parent.(type_task_left) na sa sb dom cod left_head) as [nB [left smaller_left]].
  destruct (template_retained_product_codomain wfΣ hInj hNorm Γ B _ s
    parent.(type_task_right) na sa sb dom cod' right_head) as [nB' [right smaller_right]].
  pose (bodies := ({| type_task_left := left; type_task_right := right |} :
    template_type_task (Σ := Σ) (Γ ,, vass na sa dom) cod cod' sb)).
  assert (body_smaller : template_task_lt
    (task_types _ _ _ _ bodies) (task_types Γ A B s parent)).
  { left. change (csize left + csize right < template_type_task_size parent).
    unfold template_type_task_size. lia. }
  pose proof (body_progress := earlier _ body_smaller).
  destruct (template_ranked_type_heads Γ A B s parent earlier)
    as [head_left [head_right [read_left read_right]]].
  pose proof (same_left := whnf_reduct_unique wfΣ hNorm hInj head_left.(head_task_red)
    head_left.(head_task_stop) left_head (C.dn_whnf_prod Σ Γ na sa sb dom cod)).
  pose proof (same_right := whnf_reduct_unique wfΣ hNorm hInj head_right.(head_task_red)
    head_right.(head_task_stop) right_head (C.dn_whnf_prod Σ Γ na sa sb dom cod')).
  eapply (template_common_domain_comparison_progress declarations Σ (trans_local Γ) s
    (trans A) (trans B) na (trans dom) (trans cod) (trans cod')).
  - change (eventually (fun fuel => template_whnf declarations universes fuel
      (trans_local Γ) (trans A) = Some (trans (tProd na sa sb dom cod)))).
    rw -same_left. exact (read_left _ (C.deep_type_has_type Σ _ _ _ _ parent.(type_task_left))).
  - change (eventually (fun fuel => template_whnf declarations universes fuel
      (trans_local Γ) (trans B) = Some (trans (tProd na sa sb dom cod')))).
    rw -same_right. exact (read_right _ (C.deep_type_has_type Σ _ _ _ _ parent.(type_task_right))).
  - destruct body_progress as [bound complete]. exists bound. intros fuel enough.
    destruct (complete fuel enough) as [answer computed]. exists answer.
    unfold isconv_template_direct, template_compare in computed |- *.
    rw (template_compare_type_sort_irrelevant declarations universes fuel _ _ sb).
    exact computed.
Qed.

Theorem template_ranked_disjoint_domain_comparison Γ A B s
  (parent : template_type_task (Σ := Σ) Γ A B s) na na' sa sb sb' dom dom' cod cod'
  (left_head : C.whred Σ Γ A (tProd na sa sb dom cod))
  (right_head : C.whred Σ Γ B (tProd na' sa sb' dom' cod'))
  (different : cumulSpec0 typing Σ Γ Conv dom dom' (tSort sa) -> False)
  (earlier : forall child, template_task_lt child (task_types Γ A B s parent) -> progress child) :
  progress (task_types Γ A B s parent).
Proof.
  destruct (template_retained_product_domain wfΣ hInj hNorm Γ A _ s
    parent.(type_task_left) na sa sb dom cod left_head) as [nA [left smaller_left]].
  destruct (template_retained_product_domain wfΣ hInj hNorm Γ B _ s
    parent.(type_task_right) na' sa sb' dom' cod' right_head) as [nA' [right smaller_right]].
  pose (domains := ({| type_task_left := left; type_task_right := right |} :
    template_type_task (Σ := Σ) Γ dom dom' sa)).
  assert (domain_smaller : template_task_lt
    (task_types _ _ _ _ domains) (task_types Γ A B s parent)).
  { left. change (csize left + csize right < template_type_task_size parent).
    unfold template_type_task_size. lia. }
  destruct (template_ranked_type_heads_at Γ A B s parent _ _ left_head
    (C.dn_whnf_prod Σ Γ na sa sb dom cod) right_head
    (C.dn_whnf_prod Σ Γ na' sa sb' dom' cod') earlier) as [read_left read_right].
  eapply (template_rejected_domain_comparison_progress declarations Σ (trans_local Γ) s
    (trans A) (trans B) na na' (trans dom) (trans dom') (trans cod) (trans cod')).
  - exact read_left.
  - exact read_right.
  - destruct (earlier _ domain_smaller) as [bound complete].
    exists bound. intros fuel enough. rw (template_compare_types_at_sort declarations universes fuel _ sa).
    destruct (complete fuel enough) as [answer computed].
    assert (rejected : answer = false).
    { destruct answer; [|reflexivity]. exfalso.
      pose proof (typed_left := C.deep_type_has_type Σ _ _ _ _ left).
      pose proof (typed_right := C.deep_type_has_type Σ _ _ _ _ right).
      pose proof (sorted := type_Sort Σ Γ sa (typing_wf_local typed_left) (typing_wf_sort wfΣ typed_left)).
      destruct ((proj1 (template_direct_verdict wfΣ hInj hNorm hComparison guards compatible translated
        fuel sorted typed_left typed_right computed)) eq_refl) as [converted].
      exact (different converted). }
    now subst answer.
Qed.

Theorem template_ranked_product_relevance_mismatch Γ A B s
  (parent : template_type_task (Σ := Σ) Γ A B s) na na' sa sa' sb sb' dom dom' cod cod'
  (left_head : C.whred Σ Γ A (tProd na sa sb dom cod))
  (right_head : C.whred Σ Γ B (tProd na' sa' sb' dom' cod'))
  (different : na.(binder_relevance) <> na'.(binder_relevance))
  (earlier : forall child, template_task_lt child (task_types Γ A B s parent) -> progress child) :
  progress (task_types Γ A B s parent).
Proof.
  destruct (template_ranked_type_heads_at Γ A B s parent _ _ left_head
    (C.dn_whnf_prod Σ Γ na sa sb dom cod) right_head
    (C.dn_whnf_prod Σ Γ na' sa' sb' dom' cod') earlier) as [read_left read_right].
  exact (template_product_relevance_mismatch_progress declarations Σ (trans_local Γ) s
    (trans A) (trans B) na na' (trans dom) (trans dom') (trans cod) (trans cod')
    different read_left read_right).
Qed.

(** This is the function branch of comparison, rather than a head-evaluation
    premise: both eta applications are selected from the operands' retained
    derivations and compared using the joint induction hypothesis. *)
Theorem template_ranked_stopped_function_comparison Γ t u A s
  (parent : template_value_task (Σ := Σ) Γ t u A s)
  (nonproof : Sort.is_sprop s = false)
  (stopped_left : C.whnf Σ Γ t) (stopped_right : C.whnf Σ Γ u)
  na sa sb dom cod (type_head : C.whred Σ Γ A (tProd na sa sb dom cod))
  (earlier : forall child, template_task_lt child (task_values Γ t u A s parent) -> progress child) :
  progress (task_values Γ t u A s parent).
Proof.
  destruct (template_retained_stopped_eta wfΣ hInj hNorm Γ t A _ _ s
    parent.(value_task_left) nonproof stopped_left na sa sb dom cod type_head)
    as [nf [nB [left smaller_left]]].
  destruct (template_retained_stopped_eta wfΣ hInj hNorm Γ u A _ _ s
    parent.(value_task_right) nonproof stopped_right na sa sb dom cod type_head)
    as [ng [nB' [right smaller_right]]].
  pose (bodies := ({| value_task_left := left; value_task_right := right |} :
    template_value_task (Σ := Σ) (Γ ,, vass na sa dom)
      (tApp na sa sb (lift0 1 dom) (lift 1 1 cod) (lift0 1 t) (tRel 0))
      (tApp na sa sb (lift0 1 dom) (lift 1 1 cod) (lift0 1 u) (tRel 0)) cod sb)).
  assert (body_smaller : template_task_lt
    (task_values _ _ _ _ _ bodies) (task_values Γ t u A s parent)).
  { left. change (csize left + csize right < template_value_task_size parent).
    unfold template_value_task_size. lia. }
  pose proof (body_progress := earlier _ body_smaller).
  destruct (template_value_type_head_smaller Γ t u A s parent nonproof) as [head smaller].
  pose proof (sorted := C.deep_type_has_type Σ _ _ _ _
    (C.deep_normal_boundary Σ _ _ _ _ _ _ parent.(value_task_left))).
  pose proof (same_head := whnf_reduct_unique wfΣ hNorm hInj head.(head_task_red)
    head.(head_task_stop) type_head (C.dn_whnf_prod Σ Γ na sa sb dom cod)).
  pose proof (head_progress := earlier _ smaller (tSort s) sorted).
  assert (product_sorted : typing Σ Γ (tProd na sa sb dom cod) (tSort s)).
  { exact (template_retained_red_typing wfΣ hInj hNorm hComparison _ type_head _ sorted). }
  eapply (template_function_comparison_progress declarations Σ
    (trans_local Γ) (trans A) s (trans t) (trans u) na (trans dom) (trans cod)).
  - change (eventually (fun fuel => template_whnf declarations universes fuel
      (trans_local Γ) (trans A) = Some (trans (tProd na sa sb dom cod)))).
    now rw -same_head.
  - change (eventually (fun fuel => ∑ answer,
      isconv_template_direct declarations universes fuel
        (trans_local (Γ ,, vass na sa dom)) (trans cod) s
        (Ast.mkApps (Ast.lift 1 0 (trans t)) [Ast.tRel 0])
        (Ast.mkApps (Ast.lift 1 0 (trans u)) [Ast.tRel 0]) = Some answer)).
    destruct body_progress as [bound complete]. exists bound. intros fuel enough.
    destruct (complete fuel enough) as [answer computed]. exists answer.
    unfold isconv_template_direct, template_compare in computed |- *.
    rw (template_compare_relevance_only declarations universes fuel _ _ s sb _ _
      (template_product_relevance wfΣ hInj product_sorted)).
    rw -(template_trans_eta na sa sb dom cod t) -(template_trans_eta na sa sb dom cod u).
    exact computed.
Qed.
(** Head evaluation needs only comparison progress: normalization provides
    its initial certificate, and the shared order discharges every recursive
    head call and every guard nested in that certificate. *)
Theorem template_ranked_progress_from_comparisons
  (comparisons : forall Γ A s t u, typing Σ Γ A (tSort s) ->
    typing Σ Γ t A -> typing Σ Γ u A ->
    eventually (fun fuel => ∑ answer,
      isconv_template_direct declarations universes fuel (trans_local Γ)
        (trans A) s (trans t) (trans u) = Some answer)) :
  forall task, progress task.
Proof.
  intro task. induction (template_task_lt_well_founded task) as [task predecessors earlier].
  destruct task as [Γ t parent|Γ A B s parent|Γ t u A s parent].
  - exact (template_ranked_head_body wfΣ hInj hNorm hComparison guards compatible translated Γ t parent earlier).
  - destruct (eqb_template_term (trans A) (trans B)) eqn:identical.
    { apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
      exists 0. intros fuel _. exists true. cbn [template_task_progress].
      rw identical. apply template_compare_reflexive. }
    destruct (template_projection_form_dec parent.(type_task_left_form)) as [chain|other].
    { exact (template_ranked_projection_form_comparison Γ A B s parent chain earlier). }
    destruct (template_declared_application_pair parent.(type_task_left_form) parent.(type_task_right_form))
      as [[index [left_index right_index]]|].
    { exact (template_ranked_atomic_application_types Γ A B s parent index left_index right_index earlier). }
    pose proof (left := C.deep_type_has_type Σ _ _ _ _ parent.(type_task_left)).
    pose proof (right := C.deep_type_has_type Σ _ _ _ _ parent.(type_task_right)).
    apply comparisons; [|exact left|exact right].
    exact (type_Sort Σ Γ s (typing_wf_local left) (typing_wf_sort wfΣ left)).
  - destruct (Sort.is_sprop s) eqn:irrelevant.
    { destruct s; try discriminate irrelevant.
      exact (template_ranked_proof_comparison Γ t u A parent). }
    destruct (eqb_template_term (trans t) (trans u)) eqn:identical.
    { apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
      exists 0. intros fuel _. exists true. cbn [template_task_progress].
      rw identical. apply template_compare_reflexive. }
    destruct (template_projection_form_dec (value_task_left_form Γ t u A s parent)) as [chain|other].
    { exact (template_ranked_projection_value_comparison Γ t u A s parent irrelevant chain earlier). }
    destruct (template_declared_application_pair (value_task_left_form Γ t u A s parent)
      (value_task_right_form Γ t u A s parent)) as [[index [left_index right_index]]|].
    { exact (template_ranked_atomic_application_values Γ t u A s parent irrelevant index left_index right_index earlier). }
    apply comparisons.
    + exact (C.deep_type_has_type Σ _ _ _ _
        (C.deep_normal_boundary Σ _ _ _ _ _ _ parent.(value_task_left))).
    + exact (C.normal_derivation_typing Σ _ parent.(value_task_left)).
    + exact (C.normal_derivation_typing Σ _ parent.(value_task_right)).
Qed.

Theorem template_type_head_progress_from_comparisons
  (comparisons : forall Γ A s t u, typing Σ Γ A (tSort s) ->
    typing Σ Γ t A -> typing Σ Γ u A ->
    eventually (fun fuel => ∑ answer,
      isconv_template_direct declarations universes fuel (trans_local Γ)
        (trans A) s (trans t) (trans u) = Some answer)) Γ A s
  (sorted : typing Σ Γ A (tSort s)) :
  template_type_head_complete Σ declarations universes Γ A s.
Proof.
  pose (query := template_query_of_typing wfΣ hNorm Γ A s sorted).
  pose (task := ({| head_task_end := query_head query;
    head_task_red := template_query_steps query;
    head_task_stop := template_query_head_normal query |} : template_head_task (Σ := Σ) Γ A)).
  exists (query_head query). split.
  - exact (template_query_conversion query, template_query_head_normal query).
  - exact (template_ranked_progress_from_comparisons comparisons (task_head Γ A task) (tSort s) sorted).
Qed.
End RankedComparisons.
End TemplateConversionComparisonProgress.

Export TemplateConversionQueryResidual TemplateConversionSortProgress TemplateConversionSingletonProgress TemplateConversionRankProgress TemplateConversionApplicationProgress TemplateConversionCertificateRenameSize TemplateConversionNeutralProgress TemplateConversionComparisonProgress.
