(* Distributed under the terms of the MIT license. *)
(** The certificate rank, head orders and reader plans.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

(** * [TemplateConversionTypeHeadShape] *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICComputationalNormalCertification.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversionSimulations PCUICSafeConversionHeadComparison TemplateConversion TemplateConversionFoundations TemplateConversionVerdicts TemplateFixpointCompleteness.
From Stdlib Require ssreflect ssrbool.
From Equations Require Equations.
Module TemplateConversionTypeHeadShape.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Every certified weak-head type has a head supported by comparison. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.

Import PCUICToTemplate.
Import TemplateConversionSimulations.TemplateConversionSpine PCUICSafeConversionHeadComparison.
Import ssreflect ssrbool.
Import Equations.
Set Default Goal Selector "!".
Module C := TypingCertificates.

Definition template_supported_type_head (t : Ast.term) : Prop :=
 match (AstUtils.decompose_app t).1 with
 | Ast.tSort _ | Ast.tInd _ _
 | Ast.tRel _ | Ast.tConst _ _ | Ast.tCase _ _ _ _ | Ast.tProj _ _ | Ast.tFix _ _ => True
 | _ => False
 end.
Definition template_supported_type_view (t : Ast.term) : Prop :=
 match t with
 | Ast.tProd _ _ _ => True
 | _ => template_supported_type_head t
 end.

Lemma template_supported_type_head_view t :
 template_supported_type_head t -> template_supported_type_view t.
Proof. destruct t; cbn [template_supported_type_view]; tauto. Qed.

Definition template_supported_source_type_head (t : term) : Prop :=
 match head t with
 | tSort _ | tInd _ _ _
 | tRel _ | tConst _ _ | tCase _ _ _ _ | tProj _ _ _ _ _ | tFix _ _ => True
 | _ => False
 end.

Lemma template_supported_type_head_trans t :
 template_supported_source_type_head t -> template_supported_type_head (trans t).
Proof.
 unfold template_supported_source_type_head, template_supported_type_head, head.
 destruct (decompose_app t) as [h args] eqn:spine.
 rw (template_decompose_trans spine). cbn [fst].
 destruct h; cbn [template_origin_head trans AstUtils.decompose_app]; tauto.
Qed.

Lemma template_certified_neutral_type_head {cf : checker_flags} {Σ : global_env_ext} Γ t :
 C.whne Σ Γ t -> template_supported_type_head (trans t).
Proof.
 intro neutral. apply template_supported_type_head_trans.
 change (match C.nj_whne Γ t with
   | C.nj_whne _ t => template_supported_source_type_head t | _ => True end).
 induction neutral; cbn; try exact I.
 - change (template_supported_source_type_head (mkApps f [mk_app_annot na sA sB A B a])).
   unfold template_supported_source_type_head in *. now rw head_mkApps.
 - unfold template_supported_source_type_head. now rw head_mkApps.
 - unfold template_supported_source_type_head. now rw head_mkApps.
 - unfold template_supported_source_type_head. now rw head_mkApps.
Qed.

Theorem template_certified_type_head_supported {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ) {Γ A s}
 (typed : typing Σ Γ A (tSort s)) (normal : C.whnf Σ Γ A) :
 template_supported_type_view (trans A).
Proof.
 destruct (typed_type_head_certificate (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
   Γ A s (sq typed) (sq normal)) as [[n certificate]].
 unfold C.deep_type_whnf in certificate. depelim certificate.
 - exact I.
 - exact I.
 - apply template_supported_type_head_view. unfold template_supported_type_head. cbn [trans].
   now rw (AstUtils.decompose_app_mkApps (Ast.tInd _ _) _ eq_refl).
 - apply template_supported_type_head_view. exact (template_certified_neutral_type_head _ _ certificate1).
Qed.

Import PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICWfUniverses.
Import PCUICComputationalNormalCertification.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts TemplateConversionVerdicts.TemplateConversionCompleteness TemplateConversionVerdicts.TemplateConversionWhnfSimulation TemplateFixpointCompleteness.

(** This applies to the actual raw output, rather than a caller-supplied
    source head. Unsupported type heads therefore cannot account for [None]
    after successful evaluation of a well-typed comparison type. *)
Theorem template_evaluated_type_head_supported {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
 (compatible : @PCUICGuardAnnotationInterface.GuardAnnotationInvariant cf)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 fuel {Γ A s raw} (typed : typing Σ Γ A (tSort s))
 (computed : template_whnf declarations (template_constraint_universes Σ) fuel
   (trans_local Γ) (trans A) = Some raw) : template_supported_type_view raw.
Proof.
 pose proof (sorted := type_Sort Σ Γ s (typing_wf_local typed) (typing_wf_sort wfΣ typed)).
 assert (nonproof : Sort.is_sprop (Sort.super s) = false) by (destruct s; reflexivity).
 destruct (template_whnf_certified wfΣ hInj hNorm hComparison guards compatible translated fuel
   typed sorted nonproof computed) as [[H [erased [converted normal]]]].
 pose proof (typedH := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
 pose proof (certified := ComputationalCertification.computational_derivation_certification wfΣ hInj normal _ typedH).
 rewrite <- erased.
 exact (template_certified_type_head_supported wfΣ hInj hNorm hComparison typedH certified).
Qed.
End TemplateConversionTypeHeadShape.

(** * [TemplateConversionHeadProgress] *)
From MetaRocq.PCUIC Require PCUICCases PCUICLiftSubst PCUICAlphaAdmissible PCUICSubstitution PCUICCumulativitySpec.
From MetaRocq.SafeChecker Require TemplateMetadataCompleteness.
From Stdlib Require Lia.
Module TemplateConversionHeadProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Forward weak-head evaluation with bounds on the actual recursive calls. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases PCUICAnnotatedTypingBoundary PCUICLiftSubst PCUICAlphaAdmissible PCUICAnnotatedCumulTyping PCUICSubstitution.
Import PCUICNormalCertificate PCUICNormalInjectivity.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionSpine TemplateConversionFoundations.TemplateConversionHeadReduction TemplateConversionTypeHeadShape TemplateMetadataCompleteness TemplateConversionSimulations.TemplateConversionApplication TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionFoundations.TemplateConversionInference TemplateConversionSimulations.TemplateConversionTelescope.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section RawHeads.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).

Lemma template_application_eventually Γ f args h raw :
 eventually (fun fuel => template_whnf declarations universes fuel Γ f = Some h) ->
 eventually (fun fuel => let '(head, prefix) := AstUtils.decompose_app h in
   template_application_step (template_whnf declarations universes fuel)
   Γ head (prefix ++ args) = Some raw) ->
 eventually (fun fuel => template_whnf declarations universes fuel Γ (Ast.tApp f args) = Some raw).
Proof.
 intros exposed continued. destruct (eventually_pair _ _ exposed continued) as [bound complete].
 exists (S bound). intros [|fuel] enough; [lia|].
 destruct (complete fuel ltac:(lia)) as [head next].
 rw template_whnf_application_next head.
 destruct (AstUtils.decompose_app h); exact next.
Qed.

(** An ordinary neutral head ignores its application spine. Its arguments
    need no evaluation, even when they contain reducible terms. *)
Lemma template_ordinary_spine_eventually Γ h args
 (not_app : Ast.isApp h = false) (not_lambda : Ast.isLambda h = false)
 (not_fix : match h with Ast.tFix _ _ => False | _ => True end) :
 eventually (fun fuel => template_whnf declarations universes fuel Γ h = Some h) ->
 eventually (fun fuel => template_whnf declarations universes fuel Γ (Ast.mkApps h args) =
   Some (Ast.mkApps h args)).
Proof.
 intros [bound complete]. destruct args as [|a args]; [exists bound; exact complete|].
 exists (S bound). intros [|fuel] enough; [lia|].
 assert (head := complete fuel ltac:(lia)).
 replace (Ast.mkApps h (a :: args)) with (Ast.tApp h (a :: args))
   by (destruct h; reflexivity || discriminate not_app).
 rw template_whnf_application_next head.
 rw (AstUtils.atom_decompose_app h ltac:(now rw not_app)).
 destruct h; try discriminate not_app; try discriminate not_lambda; try contradiction not_fix; reflexivity.
Qed.

Lemma template_projection_neutral_eventually Γ pr c
 (neutral : template_supported_type_head c) :
 eventually (fun fuel => template_whnf declarations universes fuel Γ c = Some c) ->
 eventually (fun fuel => template_whnf declarations universes fuel Γ (Ast.tProj pr c) = Some (Ast.tProj pr c)).
Proof.
 intros [bound complete]. exists (S bound). intros [|fuel] enough; [lia|].
 rw template_whnf_projection_next (complete fuel ltac:(lia)).
 unfold template_supported_type_head in neutral.
 destruct (AstUtils.decompose_app c) as [h args]; destruct h; try contradiction; reflexivity.
Qed.
End RawHeads.

Section SourceHeads.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).

Lemma template_assumption_spine_eventually Γ i d args
 (selected : nth_error Γ i = Some d) (assumption : d.(decl_body) = None) :
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (Ast.mkApps (Ast.tRel i) args) = Some (Ast.mkApps (Ast.tRel i) args)).
Proof.
 apply template_ordinary_spine_eventually; try reflexivity.
 exists 1. intros [|fuel] enough; [lia|].
 exact (template_whnf_trans_assumption declarations universes fuel Γ i d selected assumption).
Qed.

Lemma template_axiom_spine_eventually Γ kn u cb args
 (declared : declared_constant Σ kn cb) (axiom : cb.(cst_body) = None) :
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (Ast.mkApps (Ast.tConst kn u) args) = Some (Ast.mkApps (Ast.tConst kn u) args)).
Proof.
 apply template_ordinary_spine_eventually; try reflexivity.
 exists 1. intros [|fuel] enough; [lia|].
 exact (template_whnf_trans_axiom wfΣ translated universes fuel Γ kn u cb declared axiom).
Qed.

Lemma template_projection_spine_eventually Γ p u params s c args
 (neutral : C.whne Σ Γ c) :
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans c) = Some (trans c)) ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (Ast.mkApps (trans (tProj p u params s c)) args) =
   Some (Ast.mkApps (trans (tProj p u params s c)) args)).
Proof.
 intro complete. apply template_ordinary_spine_eventually; try reflexivity.
 exact (template_projection_neutral_eventually declarations universes (trans_local Γ) p (trans c)
   (template_certified_neutral_type_head _ _ neutral) complete).
Qed.
Lemma template_relevant_case_spine_eventually Γ ci p c brs md id args
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (relevant : id.(ind_relevance) = Relevant) (neutral : C.whne Σ Γ c) :
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans c) = Some (trans c)) ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (Ast.mkApps (trans (tCase ci p c brs)) args) =
   Some (Ast.mkApps (trans (tCase ci p c brs)) args)).
Proof.
 intro complete. apply template_ordinary_spine_eventually; try reflexivity.
 destruct (template_declared_inductive wfΣ translated declared)
   as [rawmd [rawid [[block body] lookup]]].
 destruct complete as [bound complete]. exists (S bound). intros [|fuel] enough; [lia|].
 change (template_whnf declarations universes (S fuel) (trans_local Γ)
   (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs)) =
     Some (Ast.tCase ci (template_erased_predicate p) (trans c) (map template_erased_branch brs))).
 rw template_whnf_case_next /template_case_step lookup
   (template_translated_relevance _ _ _ _ _ _ body) relevant (complete fuel ltac:(lia)).
 pose proof (supported := template_certified_neutral_type_head _ _ neutral).
 unfold template_supported_type_head in supported.
 destruct (AstUtils.decompose_app (trans c)) as [h values].
 destruct h; try contradiction; reflexivity.
Qed.

Lemma template_empty_case_spine_eventually Γ ci p c md id args
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (irrelevant : id.(ind_relevance) = Irrelevant) (empty : id.(ind_ctors) = []) :
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (Ast.mkApps (trans (tCase ci p c [])) args) =
   Some (Ast.mkApps (trans (tCase ci p c [])) args)).
Proof.
 apply template_ordinary_spine_eventually; try reflexivity.
 destruct (template_declared_inductive wfΣ translated declared)
   as [rawmd [rawid [[block body] lookup]]].
 exists 1. intros [|fuel] enough; [lia|].
 change (template_whnf declarations universes (S fuel) (trans_local Γ)
   (Ast.tCase ci (template_erased_predicate p) (trans c) []) =
     Some (Ast.tCase ci (template_erased_predicate p) (trans c) [])).
 rw template_whnf_case_next /template_case_step lookup
   (template_translated_relevance _ _ _ _ _ _ body) irrelevant.
 assert (empty_raw : rawid.(Ast.Env.ind_ctors) = []).
 { unfold trans_one_ind_body in body. destruct (ind_kelim id); [|discriminate].
   injection body as <-. now cbn; rw empty. }
 now rw empty_raw.
Qed.

(** A short recursive spine stops before any inferred-type query. *)
Lemma template_short_fix_eventually Γ ds idx args narg body
 (unfolded : unfold_fix ds idx = Some (narg, body))
 (short : nth_error (map aa_arg args) narg = None) :
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans (mkApps (tFix ds idx) args)) = Some (trans (mkApps (tFix ds idx) args))).
Proof.
 exists 2. intros [|[|fuel]] enough; try lia.
 rw trans_mkApps.
 assert (raw_short : nth_error (map (fun a => trans a.(aa_arg)) args) narg = None).
 { change (nth_error (map (fun a => trans (aa_arg a)) args) narg = None).
   rw -map_map nth_error_map short. reflexivity. }
 destruct args as [|a args]; [reflexivity|].
 change (template_whnf declarations universes (S (S fuel)) (trans_local Γ)
   (Ast.tApp (Ast.tFix (map template_erased_definition ds) idx)
     (map (fun a => trans a.(aa_arg)) (a :: args))) =
   Some (Ast.tApp (Ast.tFix (map template_erased_definition ds) idx)
     (map (fun a => trans a.(aa_arg)) (a :: args)))).
 rw template_whnf_application_next.
 cbn [template_whnf AstUtils.decompose_app template_application_step].
 rw trans_unfold_fix unfolded /= raw_short. reflexivity.
Qed.

(** A recursive argument declared irrelevant is never inspected: the
    evaluator reads the relevance from the fixpoint's declared type. *)
Lemma template_irrelevant_fix_eventually Γ ds idx args narg body a
 (unfolded : unfold_fix ds idx = Some (narg, body))
 (selected : nth_error args narg = Some a)
 (relevance : template_fix_relevance (map template_erased_definition ds) idx = Some Irrelevant) :
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans (mkApps (tFix ds idx) args)) = Some (trans (mkApps (tFix ds idx) args))).
Proof.
 exists 2. intros [|[|fuel]] enough; try lia.
 assert (raw_selected : nth_error (map (fun a => trans a.(aa_arg)) args) narg = Some (trans a.(aa_arg))).
 { now rw nth_error_map selected. }
 rw trans_mkApps.
 destruct args as [|first args]; [destruct narg; discriminate selected|].
 rw template_whnf_application_next.
 change (template_application_step (template_whnf declarations universes (S fuel))
   (trans_local Γ) (Ast.tFix (map template_erased_definition ds) idx)
   (map (fun a => trans a.(aa_arg)) (first :: args)) = Some (Ast.mkApps (Ast.tFix (map template_erased_definition ds) idx)
     (map (fun a => trans a.(aa_arg)) (first :: args)))).
 unfold template_application_step. rw trans_unfold_fix unfolded.
 cbn -[template_whnf trans template_fix_relevance].
 now rw raw_selected relevance.
Qed.

(** Only the selected argument is inspected by a blocked fixpoint whose
    recursive argument is declared relevant. *)
Lemma template_stuck_fix_eventually Γ ds idx args narg body a
 (unfolded : unfold_fix ds idx = Some (narg, body))
 (selected : nth_error args narg = Some a) (neutral : C.whne Σ Γ a.(aa_arg))
 (relevance : template_fix_relevance (map template_erased_definition ds) idx = Some Relevant) :
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans a.(aa_arg)) = Some (trans a.(aa_arg))) ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans (mkApps (tFix ds idx) args)) = Some (trans (mkApps (tFix ds idx) args))).
Proof.
 intros [bound exposed].
 exists (S (S bound)). intros [|[|fuel]] enough; try lia.
 pose proof (head_a := exposed (S fuel) ltac:(lia)).
 assert (raw_selected : nth_error (map (fun a => trans a.(aa_arg)) args) narg = Some (trans a.(aa_arg))).
 { now rw nth_error_map selected. }
 assert (raw_split := template_spine_selected_split _ _ _ raw_selected).
 pose proof (supported := template_certified_neutral_type_head _ _ neutral).
 rw trans_mkApps.
 destruct args as [|first args]; [destruct narg; discriminate selected|].
 rw template_whnf_application_next.
 change (template_application_step (template_whnf declarations universes (S fuel))
   (trans_local Γ) (Ast.tFix (map template_erased_definition ds) idx)
   (map (fun a => trans a.(aa_arg)) (first :: args)) = Some (Ast.mkApps (Ast.tFix (map template_erased_definition ds) idx)
     (map (fun a => trans a.(aa_arg)) (first :: args)))).
 unfold template_application_step. rw trans_unfold_fix unfolded.
 cbn -[template_whnf trans template_fix_relevance].
 rw raw_selected relevance head_a.
 unfold template_supported_type_head in supported.
 destruct (AstUtils.decompose_app (trans a.(aa_arg))) as [h values].
 destruct h; try contradiction; now rw -raw_split.
Qed.

(** A constructor at a relevant recursive position unfolds the fixpoint. *)
Lemma template_constructor_fix_eventually Γ ds idx args narg body a raw
 (unfolded : unfold_fix ds idx = Some (narg, body))
 (selected : nth_error args narg = Some a)
 (constructor : isConstruct_app a.(aa_arg) = true)
 (relevance : template_fix_relevance (map template_erased_definition ds) idx = Some Relevant) :
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans (mkApps body args)) = Some raw) ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans (mkApps (tFix ds idx) args)) = Some raw).
Proof.
 intros [bound continued].
 assert (shape : ∑ ind k u values, a.(aa_arg) = tConstruct ind k u values).
 { destruct a.(aa_arg); try discriminate constructor. repeat eexists. }
 destruct shape as [ind [k [u [values shape]]]].
 exists (S (S (S bound))). intros [|[|[|fuel]]] enough; try lia.
 pose proof (next := continued (S (S fuel)) ltac:(lia)).
 assert (raw_selected : nth_error (map (fun a => trans a.(aa_arg)) args) narg = Some (trans a.(aa_arg))).
 { now rw nth_error_map selected. }
 assert (raw_split := template_spine_selected_split _ _ _ raw_selected).
 rw trans_mkApps.
 destruct args as [|first args]; [destruct narg; discriminate selected|].
 rw template_whnf_application_next.
 change (template_application_step (template_whnf declarations universes (S (S fuel)))
   (trans_local Γ) (Ast.tFix (map template_erased_definition ds) idx)
   (map (fun a => trans a.(aa_arg)) (first :: args)) = Some raw).
 unfold template_application_step. rw trans_unfold_fix unfolded.
 cbn -[template_whnf trans template_fix_relevance].
 rw raw_selected relevance.
 rw shape in raw_split |- *. rw template_whnf_constructor.
 cbn [trans].
 rw (AstUtils.decompose_app_mkApps (Ast.tConstruct ind k u) _ eq_refl) -raw_split.
 rw -trans_mkApps. exact next.
Qed.

Lemma template_beta_spine_eventually Γ na sa sb A B body a args raw :
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans (mkApps (subst0 [a.(aa_arg)] body) args)) = Some raw) ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans (mkApps (tLambda na sa sb A B body) (a :: args))) = Some raw).
Proof.
 intros [bound complete]. exists (S (S bound)). intros [|[|fuel]] enough; try lia.
 rw trans_mkApps.
 change (template_whnf declarations universes (S (S fuel)) (trans_local Γ)
   (Ast.tApp (Ast.tLambda na (trans A) (trans body))
     (trans a.(aa_arg) :: map (fun a => trans a.(aa_arg)) args)) = Some raw).
 rw template_whnf_application_next.
 change (template_whnf declarations universes (S fuel) (trans_local Γ)
   (Ast.mkApps (Ast.subst0 [trans a.(aa_arg)] (trans body))
     (map (fun a => trans a.(aa_arg)) args)) = Some raw).
 pose proof (next := complete (S fuel) ltac:(lia)).
 rw trans_mkApps trans_subst in next. exact next.
Qed.

End SourceHeads.

Import PCUICCumulativitySpec.
Import TemplateConversionVerdicts.TemplateConversionReaderProgress.

Section TypedRecursiveHeads.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 {declarations : Ast.Env.global_declarations} (universes : template_universe_comparison).

(** For a typed application the declared relevance is the relevance of the
    recursive argument's type. No type of the argument is inferred. *)
Lemma template_typed_fix_relevance {Γ ds idx args T narg body a Targ r}
 (typed : typing Σ Γ (mkApps (tFix ds idx) args) T)
 (unfolded : unfold_fix ds idx = Some (narg, body))
 (selected : nth_error args narg = Some a) (argument : typing Σ Γ a.(aa_arg) Targ)
 (sorted : ∑ s, typing Σ Γ Targ (tSort s) × isSortRel s r) :
 template_fix_relevance (map template_erased_definition ds) idx = Some r.
Proof.
 destruct sorted as [s [sorted relevance]].
 rw (template_fix_relevance_typed wfΣ hInj typed unfolded selected argument sorted).
 now rw relevance.
Qed.

Lemma template_typed_constructor_fix_progress Γ ds idx args T narg body a Targ raw
 (typed : typing Σ Γ (mkApps (tFix ds idx) args) T)
 (unfolded : unfold_fix ds idx = Some (narg, body))
 (selected : nth_error args narg = Some a)
 (constructor : isConstruct_app a.(aa_arg) = true)
 (argument : typing Σ Γ a.(aa_arg) Targ) (relevant : is_relevant typing Σ Γ Targ) :
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans (mkApps body args)) = Some raw) ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans (mkApps (tFix ds idx) args)) = Some raw).
Proof.
 exact (template_constructor_fix_eventually universes Γ ds idx args narg body a raw
   unfolded selected constructor (template_typed_fix_relevance typed unfolded selected argument relevant)).
Qed.

Lemma template_typed_irrelevant_fix_progress Γ ds idx args T narg body a Targ
 (typed : typing Σ Γ (mkApps (tFix ds idx) args) T)
 (unfolded : unfold_fix ds idx = Some (narg, body))
 (selected : nth_error args narg = Some a)
 (argument : typing Σ Γ a.(aa_arg) Targ) (irrelevant : is_irrelevant typing Σ Γ Targ) :
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans (mkApps (tFix ds idx) args)) = Some (trans (mkApps (tFix ds idx) args))).
Proof.
 exact (template_irrelevant_fix_eventually universes Γ ds idx args narg body a
   unfolded selected (template_typed_fix_relevance typed unfolded selected argument irrelevant)).
Qed.

Lemma template_typed_stuck_fix_progress Γ ds idx args T narg body a Targ
 (typed : typing Σ Γ (mkApps (tFix ds idx) args) T)
 (unfolded : unfold_fix ds idx = Some (narg, body))
 (selected : nth_error args narg = Some a)
 (argument : typing Σ Γ a.(aa_arg) Targ) (relevant : is_relevant typing Σ Γ Targ)
 (neutral : C.whne Σ Γ a.(aa_arg)) :
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans a.(aa_arg)) = Some (trans a.(aa_arg))) ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans (mkApps (tFix ds idx) args)) = Some (trans (mkApps (tFix ds idx) args))).
Proof.
 exact (template_stuck_fix_eventually universes Γ ds idx args narg body a
   unfolded selected neutral (template_typed_fix_relevance typed unfolded selected argument relevant)).
Qed.
End TypedRecursiveHeads.

(** A fixpoint blocked on a local assumption needs no typing at all: the
    assumption is its own head, whatever the declared relevance. *)
Section VariableRecursiveArgument.
Context {cf : checker_flags} {Σ : global_env_ext}
 {declarations : Ast.Env.global_declarations} (universes : template_universe_comparison).

Lemma template_variable_fix_progress Γ ds idx args narg body a i d r
 (unfolded : unfold_fix ds idx = Some (narg, body))
 (selected : nth_error args narg = Some a) (source : a.(aa_arg) = tRel i)
 (context : nth_error Γ i = Some d) (assumption : d.(decl_body) = None)
 (relevance : template_fix_relevance (map template_erased_definition ds) idx = Some r) :
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans (mkApps (tFix ds idx) args)) = Some (trans (mkApps (tFix ds idx) args))).
Proof.
 destruct r.
 - refine (template_stuck_fix_eventually (Σ := Σ) universes Γ ds idx args narg body a
     unfolded selected _ relevance _).
   + rw source. apply C.dn_whne_rel. now rw context /= assumption.
   + exists 1. intros [|fuel] enough; [lia|]. rw source.
     exact (template_whnf_trans_assumption declarations universes fuel Γ i d context assumption).
 - exact (template_irrelevant_fix_eventually universes Γ ds idx args narg body a
     unfolded selected relevance).
Qed.
End VariableRecursiveArgument.

Section SortLetHeads.
Context {cf : checker_flags} {Σ : global_env_ext}.
Lemma template_sort_let_contractions t : template_type_head_shape false t = true ->
 forall σ Γ, {r : sort & template_head_contractions Σ Γ (subst0 σ t) (tSort r)}.
Proof.
 induction t; intro shape; cbn [template_type_head_shape] in shape; try discriminate shape;
   intros σ Γ.
 - eexists. apply template_head_done.
 - destruct (IHt3 shape (subst0 σ t1 :: σ) Γ) as [r steps].
   exists r. cbn [subst0 subst].
   eapply template_head_next; [apply template_head_zeta|].
   change (template_head_contractions Σ Γ ((subst σ 1 t3){0 := subst0 σ t1}) (tSort r)).
   rw /subst1 -(subst_app_simpl [subst0 σ t1] σ 0). exact steps.
Qed.
End SortLetHeads.

Section InductiveLetReaders.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).

Lemma template_inductive_let_reader t : forall Γ T, typing Σ Γ t T ->
 template_type_head_shape true t = true ->
 {C : term & typing Σ Γ t C * ((template_type_head_shape false C = true) *
   eventually (fun fuel => template_infer declarations universes fuel (trans_local Γ)
     (trans t) = Some (trans C)))}.
Proof.
 induction t; intros Γ T typed shape; cbn [template_type_head_shape] in shape; try discriminate shape.
 - destruct (inversion_tLetIn typed) as [sortB [judge [cached body]]].
   destruct judge as [value [sx [domain [same relevance]]]]. cbn in same. subst sx.
   destruct (IHt3 _ _ body shape) as [C [inferred [shapeC complete]]].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sC sortedC].
   exists (subst0 [t1] C). split.
   + exact (template_let_retyping wfΣ hInj hNorm domain relevance value cached body sortedC inferred).
   + split; [now apply template_type_head_shape_subst|].
     now apply template_infer_let_eventually.
 - exact (template_inductive_reader_shaped wfΣ translated universes typed).
Qed.

Lemma template_inductive_let_sort_complete {Γ t T} (typed : typing Σ Γ t T)
 (shape : template_type_head_shape true t = true) :
 template_sort_complete Σ declarations universes Γ t.
Proof.
 destruct (template_inductive_let_reader t Γ T typed shape) as [C [inferred [shapeC read]]].
 destruct (template_sort_let_contractions (Σ := Σ) C shapeC [] Γ) as [r steps].
 rw subst_empty in steps.
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sC sortedC].
 exact (template_sort_complete_from_reader wfΣ declarations universes Γ t C r sC inferred
   (template_head_contractions_sound wfΣ hInj steps _ sortedC)
   read (template_head_contractions_sort wfΣ translated universes steps)).
Qed.

End InductiveLetReaders.

Section SpineContractions.
Context {cf : checker_flags} {Σ : global_env_ext}
 {declarations : Ast.Env.global_declarations} (universes : template_universe_comparison).

Lemma template_spine_contraction_eventually {Γ t u}
 (step : template_spine_contraction (Σ := Σ) Γ t u) raw :
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans u) = Some raw) ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans t) = Some raw).
Proof.
 destruct step.
 - exact (template_beta_spine_eventually (declarations := declarations)
     universes Γ na sa sb A B body a args raw).
 - exact (template_constructor_fix_eventually universes Γ ds idx args narg body a raw e e0 e1 e2).
Qed.
End SpineContractions.
End TemplateConversionHeadProgress.

(** * [TemplateConversionLiteralReader] *)
From MetaRocq.Template Require TemplateBasicAst.
Module TemplateConversionLiteralReader.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Source-structural type reads that need only literal type heads. *)
Import utils.
Import BasicAst Universes.

Import TemplateConversion TemplateConversionFoundations.TemplateConversionInference TemplateConversionSimulations.TemplateConversionApplication TemplateMetadataCompleteness.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition template_literal_type_head (_ : Ast.Env.context) (A : Ast.term) : option Ast.term :=
 match A with
 | Ast.tSort _ | Ast.tProd _ _ _ | Ast.tInd _ _ => Some A
 | Ast.tApp (Ast.tInd i u) args => Some (Ast.mkApps (Ast.tInd i u) args)
 | _ => None
 end.

Definition template_literal_sort
 (infer : Ast.Env.context -> Ast.term -> option Ast.term) Γ A : option sort :=
 match infer Γ A with Some (Ast.tSort s) => Some s | _ => None end.

(** A match that stores no indices may be typed through its scrutinee's
    head, which literal heads cannot predict, so it is not read literally. *)
Definition template_stores_indices (t : Ast.term) : bool :=
 match t with
 | Ast.tCase _ p _ _ => match p.(Ast.pinvert) with Some _ => true | None => false end
 | _ => true
 end.

Fixpoint template_literal_infer declarations fuel Γ t : option Ast.term :=
 match fuel with
 | 0 => None
 | S fuel => if template_stores_indices t then
     template_infer_step declarations template_literal_type_head
       (template_literal_sort (template_literal_infer declarations fuel))
       (template_literal_infer declarations fuel) Γ t
   else None
 end.

(** Only the source nodes traversed by inference contribute to this bound.
    Arguments and recursive bodies are not visited by the reader. *)
Fixpoint template_reader_height (t : Ast.term) : nat :=
 match t with
 | Ast.tProd _ A B => S (Nat.max (template_reader_height A) (template_reader_height B))
 | Ast.tLambda _ _ body | Ast.tLetIn _ _ _ body => S (template_reader_height body)
 | Ast.tApp f _ => S (template_reader_height f)
 | Ast.tCase _ _ c _ | Ast.tProj _ c => S (template_reader_height c)
 | _ => 1
 end.

Section CallbackSimulation.
Context (declarations : Ast.Env.global_declarations).
Variables (head head' : Ast.Env.context -> Ast.term -> option Ast.term)
 (sort_of sort_of' : Ast.Env.context -> Ast.term -> option sort)
 (infer infer' : Ast.Env.context -> Ast.term -> option Ast.term).
Hypothesis heads : forall Γ A H, head Γ A = Some H -> head' Γ A = Some H.
Hypothesis sorts : forall Γ A s, sort_of Γ A = Some s -> sort_of' Γ A = Some s.
Hypothesis readers : forall Γ t A, infer Γ t = Some A -> infer' Γ t = Some A.

Lemma template_apply_type_callback_simulation args : forall Γ A B,
 template_apply_type head Γ A args = Some B -> template_apply_type head' Γ A args = Some B.
Proof.
 induction args as [|a args ih]; intros Γ A B run; [exact run|].
 cbn [template_apply_type] in run |- *.
 destruct (head Γ A) as [H|] eqn:exposed; [|discriminate run].
 rw (heads _ _ _ exposed). destruct H; try discriminate run.
 exact (ih _ _ _ run).
Qed.

Lemma template_infer_step_callback_simulation Γ t A :
 template_stores_indices t ->
 template_infer_step declarations head sort_of infer Γ t = Some A ->
 template_infer_step declarations head' sort_of' infer' Γ t = Some A.
Proof.
 destruct t; cbn [template_infer_step template_stores_indices]; intros stored run;
   try exact run; try discriminate run.
 - destruct (sort_of Γ t1) as [sa|] eqn:domain; [|discriminate run].
   destruct (sort_of (Ast.Env.vass na t1 :: Γ) t2) as [sb|] eqn:codomain; [|discriminate run].
   now rw (sorts _ _ _ domain) (sorts _ _ _ codomain).
 - destruct (infer (Ast.Env.vass na t1 :: Γ) t2) as [B|] eqn:body; [|discriminate run].
   now rw (readers _ _ _ body).
 - destruct (infer (Ast.Env.vdef na t1 t2 :: Γ) t3) as [B|] eqn:body; [|discriminate run].
   now rw (readers _ _ _ body).
 - destruct (infer Γ t) as [X|] eqn:function; [|discriminate run].
   rw (readers _ _ _ function). exact (template_apply_type_callback_simulation _ _ _ _ run).
 - destruct (Ast.pinvert type_info) as [indices|]; [exact run|discriminate stored].
 - destruct (infer Γ t) as [X|] eqn:scrutinee; [|discriminate run].
   destruct (head Γ X) as [H|] eqn:exposed; [|discriminate run].
   now rw (readers _ _ _ scrutinee) (heads _ _ _ exposed).
Qed.
End CallbackSimulation.

Section SourceBudgets.
Context (declarations : Ast.Env.global_declarations).

Lemma template_literal_infer_monotone budget : forall larger Γ t A,
 budget <= larger -> template_literal_infer declarations budget Γ t = Some A ->
 template_literal_infer declarations larger Γ t = Some A.
Proof.
 induction budget as [|budget ih]; intros [|larger] Γ t A enough run;
   try discriminate run; try lia.
 cbn [template_literal_infer] in run |- *.
 destruct (template_stores_indices t) eqn:stored; [|discriminate run].
 eapply template_infer_step_callback_simulation; [| | |exact stored|exact run].
 - intros. assumption.
 - intros Δ X s sorted. unfold template_literal_sort in sorted |- *.
   destruct (template_literal_infer declarations budget Δ X) as [R|] eqn:read;
     [|discriminate sorted].
   now rw (ih larger Δ X R ltac:(lia) read).
 - intros Δ x R read. exact (ih larger Δ x R ltac:(lia) read).
Qed.

(** The recognition budget is fixed by source structure. Increasing it
    cannot recognize additional sources, so it is not an evaluation limit. *)
Theorem template_literal_infer_height_suffices t : forall budget Γ A,
 template_literal_infer declarations budget Γ t = Some A ->
 template_literal_infer declarations (template_reader_height t) Γ t = Some A.
Proof.
 induction t; intros [|budget] Γ A run; try discriminate run;
   cbn [template_literal_infer template_reader_height template_infer_step template_literal_sort
     template_stores_indices] in run |- *; try exact run; try discriminate run.
 - unfold template_literal_sort in run |- *.
   destruct (template_literal_infer declarations budget Γ t1) as [X|] eqn:domain;
     [|discriminate run].
   destruct X; try discriminate run.
   destruct (template_literal_infer declarations budget (Ast.Env.vass na t1 :: Γ) t2)
     as [Y|] eqn:codomain; [|discriminate run].
   destruct Y; try discriminate run.
   rw (template_literal_infer_monotone (template_reader_height t1)
     (Nat.max (template_reader_height t1) (template_reader_height t2)) Γ t1 _
     (Nat.le_max_l _ _) (IHt1 budget _ _ domain)).
   now rw (template_literal_infer_monotone (template_reader_height t2)
     (Nat.max (template_reader_height t1) (template_reader_height t2))
     (Ast.Env.vass na t1 :: Γ) t2 _ (Nat.le_max_r _ _) (IHt2 budget _ _ codomain)).
 - destruct (template_literal_infer declarations budget (Ast.Env.vass na t1 :: Γ) t2)
     as [X|] eqn:body; [|discriminate run].
   now rw (IHt2 budget _ _ body).
 - destruct (template_literal_infer declarations budget (Ast.Env.vdef na t1 t2 :: Γ) t3)
     as [X|] eqn:body; [|discriminate run].
   now rw (IHt3 budget _ _ body).
 - destruct (template_literal_infer declarations budget Γ t) as [X|] eqn:function;
     [|discriminate run].
   now rw (IHt budget _ _ function).
 - destruct (Ast.pinvert type_info) as [indices|]; [exact run|discriminate run].
 - destruct (template_literal_infer declarations budget Γ t) as [X|] eqn:scrutinee;
     [|discriminate run].
   now rw (IHt budget _ _ scrutinee).
Qed.
End SourceBudgets.

Section LiteralSimulation.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).

Lemma template_literal_head_compute fuel Γ A H :
 template_literal_type_head Γ A = Some H ->
 template_whnf declarations universes (S (S fuel)) Γ A = Some H.
Proof.
 destruct A; cbn [template_literal_type_head]; intro run; try discriminate run;
   try (injection run as <-; reflexivity).
 destruct A; try discriminate run. injection run as <-. destruct args; reflexivity.
Qed.

Theorem template_literal_infer_bound budget : forall fuel Γ t A,
 (2 * budget + 2 <= fuel)%nat ->
 template_literal_infer declarations budget Γ t = Some A ->
 template_infer declarations universes fuel Γ t = Some A.
Proof.
 induction budget as [|budget ih]; intros fuel Γ t A enough run; [discriminate run|].
 destruct fuel as [|[|[|[|fuel]]]]; try lia.
 cbn [template_literal_infer] in run.
 destruct (template_stores_indices t) eqn:stored; [|discriminate run].
 rw template_infer_next.
 eapply template_infer_step_callback_simulation; [| | |exact stored|exact run].
 - intros Δ X H literal. exact (template_literal_head_compute (S fuel) Δ X H literal).
 - intros Δ X s literal. unfold template_literal_sort in literal.
   destruct (template_literal_infer declarations budget Δ X) as [R|] eqn:inferred;
     [|discriminate literal].
   destruct R; try discriminate literal. injection literal as ->.
   rw template_sort_next (ih (S (S fuel)) Δ X (Ast.tSort s) ltac:(lia) inferred).
   reflexivity.
 - intros Δ x R inferred. exact (ih (S (S (S fuel))) Δ x R ltac:(lia) inferred).
Qed.

Definition template_literal_reader_progress Γ t :
 option ({A : Ast.term & eventually (fun fuel =>
   template_infer declarations universes fuel Γ t = Some A)}).
Proof.
 destruct (template_literal_infer declarations (template_reader_height t) Γ t) as [A|] eqn:read;
   [|exact None].
 refine (Some (A; _)). exists ((2 * template_reader_height t + 2)%nat).
 intros fuel enough. exact (template_literal_infer_bound _ fuel Γ t A enough read).
Defined.

Definition template_literal_sort_progress Γ t :
 option ({s : sort & eventually (fun fuel =>
   template_sort declarations universes fuel Γ t = Some s)}).
Proof.
 destruct (template_literal_reader_progress Γ t) as [[A read]|]; [|exact None].
 destruct A;
   try (lazymatch type of read with
     | eventually (fun fuel => _ = Some (Ast.tSort _)) => fail
     | _ => exact None
     end).
 refine (Some (s; _)). destruct read as [bound done].
 exists (S (S bound)). intros [|[|fuel]] enough; try lia.
 rw template_sort_next (done (S fuel) ltac:(lia)). reflexivity.
Defined.

Definition template_literal_argument_progress Γ t :
 option ({A : Ast.term & {s : sort &
   eventually (fun fuel => template_infer declarations universes fuel Γ t = Some A) *
   eventually (fun fuel => template_sort declarations universes fuel Γ A = Some s)}}).
Proof.
 destruct (template_literal_reader_progress Γ t) as [[A read]|]; [|exact None].
 destruct (template_literal_sort_progress Γ A) as [[s sorted]|]; [|exact None].
 exact (Some (A; s; (read, sorted))).
Defined.

(** The evaluator reads the recursive argument's relevance from the
    fixpoint's declared type, so neither of these endpoints reads a type. *)
Lemma template_raw_irrelevant_fix_eventually Γ ds idx args narg body arg
 (unfolded : template_unfold false ds idx = Some (narg, body))
 (selected : nth_error args narg = Some arg)
 (relevance : template_fix_relevance ds idx = Some Irrelevant) :
 eventually (fun fuel => template_whnf declarations universes fuel Γ
   (Ast.mkApps (Ast.tFix ds idx) args) = Some (Ast.mkApps (Ast.tFix ds idx) args)).
Proof.
 exists 2. intros [|[|fuel]] enough; try lia.
 destruct args as [|first args]; [destruct narg; discriminate selected|].
 rw template_whnf_application_next.
 change (template_application_step (template_whnf declarations universes (S fuel))
   Γ (Ast.tFix ds idx) (first :: args) = Some (Ast.mkApps (Ast.tFix ds idx) (first :: args))).
 unfold template_application_step. now rw unfolded selected relevance.
Qed.

Definition template_nonconstructor_head (t : Ast.term) : bool :=
 match (AstUtils.decompose_app t).1 with Ast.tConstruct _ _ _ => false | _ => true end.

Lemma template_raw_stuck_fix_eventually Γ ds idx args narg body arg
 (unfolded : template_unfold false ds idx = Some (narg, body))
 (selected : nth_error args narg = Some arg) (blocked : template_nonconstructor_head arg = true)
 (relevance : template_fix_relevance ds idx = Some Relevant) :
 eventually (fun fuel => template_whnf declarations universes fuel Γ arg = Some arg) ->
 eventually (fun fuel => template_whnf declarations universes fuel Γ
   (Ast.mkApps (Ast.tFix ds idx) args) = Some (Ast.mkApps (Ast.tFix ds idx) args)).
Proof.
 intros [bound exposed].
 exists (S (S bound)). intros [|[|fuel]] enough; try lia.
 pose proof (head_arg := exposed (S fuel) ltac:(lia)).
 pose proof (split_args := template_spine_selected_split _ _ _ selected).
 destruct args as [|first args]; [destruct narg; discriminate selected|].
 rw template_whnf_application_next.
 change (template_application_step (template_whnf declarations universes (S fuel))
   Γ (Ast.tFix ds idx) (first :: args) = Some (Ast.mkApps (Ast.tFix ds idx) (first :: args))).
 unfold template_application_step. rw unfolded selected relevance head_arg.
 unfold template_nonconstructor_head in blocked.
 destruct (AstUtils.decompose_app arg) as [h values].
 destruct h; try discriminate blocked; now rw -split_args.
Qed.

Definition template_literal_stuck_fix_progress Γ ds idx args narg body arg
 (unfolded : template_unfold false ds idx = Some (narg, body))
 (selected : nth_error args narg = Some arg) (blocked : template_nonconstructor_head arg = true) :
 option ((eventually (fun fuel => template_whnf declarations universes fuel Γ arg = Some arg)) ->
   eventually (fun fuel => template_whnf declarations universes fuel Γ
     (Ast.mkApps (Ast.tFix ds idx) args) = Some (Ast.mkApps (Ast.tFix ds idx) args))).
Proof.
 destruct (template_fix_relevance ds idx) as [[]|] eqn:relevance; [| |exact None].
 - exact (Some (template_raw_stuck_fix_eventually Γ ds idx args narg body arg
     unfolded selected blocked relevance)).
 - exact (Some (fun _ => template_raw_irrelevant_fix_eventually Γ ds idx args narg body arg
     unfolded selected relevance)).
Defined.

(** A fixpoint whose recursive argument is declared irrelevant is a head
    normal form as soon as the argument is present. *)
Definition template_literal_irrelevant_fix_progress Γ ds idx args :
 option (eventually (fun fuel => template_whnf declarations universes fuel Γ
   (Ast.mkApps (Ast.tFix ds idx) args) = Some (Ast.mkApps (Ast.tFix ds idx) args))).
Proof.
 destruct (template_unfold false ds idx) as [[narg body]|] eqn:unfolded; [|exact None].
 destruct (nth_error args narg) as [arg|] eqn:selected; [|exact None].
 destruct (template_fix_relevance ds idx) as [[]|] eqn:relevance; [exact None| |exact None].
 exact (Some (template_raw_irrelevant_fix_eventually Γ ds idx args narg body arg
   unfolded selected relevance)).
Defined.
End LiteralSimulation.
End TemplateConversionLiteralReader.

(** * [TemplateConversionReaderPlan] *)
From MetaRocq.PCUIC Require PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICClosedTyp PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp PCUICInduction PCUICSize.
From MetaRocq.PCUIC.Conversion Require PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase PCUICDeepNormal PCUICNormalStructuralComplete.
From MetaRocq.SafeChecker Require PCUICNormalizationCompleteness PCUICCertifiedComparisonOrder.
Module TemplateConversionReaderPlan.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Finite normalization queries for the direct Template type reader. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase PCUICDeepNormal PCUICComputationalNormalCertification.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction TemplateConversionHeadProgress.
Import TemplateConversionLiteralReader TemplateConversionTypeHeadShape.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import PCUICInduction PCUICSize.
Module C := TypingCertificates.

Import PCUICNormalizationCompleteness.
Import PCUICNormalStructuralComplete.

(** A fixpoint blocked on a local assumption is a head normal form whatever
    the declared relevance of its recursive binder. *)
Section VariableFixEndpoints.
Context {cf : checker_flags} {Σ : global_env_ext}
 {declarations : Ast.Env.global_declarations} (universes : template_universe_comparison).
Definition template_variable_fix_endpoint Γ ds idx args :
 option (C.whne Σ Γ (mkApps (tFix ds idx) args) *
   (wf_local Σ Γ -> eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
     (trans (mkApps (tFix ds idx) args)) = Some (trans (mkApps (tFix ds idx) args))))).
Proof.
 destruct (unfold_fix ds idx) as [[narg body]|] eqn:unfolded; [|exact None].
 destruct (nth_error args narg) as [a|] eqn:selected; [|exact None].
 destruct a.(aa_arg) as [i|ident|i es|r|na sa sb dom cod|na sa sb dom cod b|
   na sa value dom b cod|na sa sb dom cod f value|kn inst|ind inst xs|
   ind k inst xs|ci p c brs|p inst pars r c|defs j|defs j|prim] eqn:source.
 all: try (lazymatch type of source with
 | _ = tRel _ => fail
 | _ => exact None
 end).
 destruct (nth_error Γ i) as [d|] eqn:context; [|exact None].
 destruct d.(decl_body) eqn:assumption; [exact None|].
 destruct (template_fix_relevance (map template_erased_definition ds) idx) as [r|] eqn:relevance;
   [|exact None].
 refine (Some (_, _)).
 - eapply C.dn_whne_fix_stuck with (a := tRel i).
   + exact unfolded.
   + rw nth_error_map selected. change (Some a.(aa_arg) = Some (tRel i)). now rw source.
   + apply C.dn_whne_rel. now rw context /= assumption.
 - intros _. exact (template_variable_fix_progress (Σ := Σ) universes Γ ds idx args narg body a i d r
     unfolded selected source context assumption relevance).
Defined.
End VariableFixEndpoints.

(** Endpoint progress follows the retained neutral certificate, including
    short recursive spines underneath projections and relevant cases. *)
Section CertifiedNeutralEndpoints.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).

Definition template_neutral_endpoint_progress Γ t : Type :=
 (eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
    (trans t) = Some (trans t))) *
 (C.isFixApp t = false -> forall args,
    eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
      (Ast.mkApps (trans t) args) = Some (Ast.mkApps (trans t) args))).

Lemma template_neutral_endpoint_spine Γ t :
 (forall args, eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
      (Ast.mkApps (trans t) args) = Some (Ast.mkApps (trans t) args))) ->
 template_neutral_endpoint_progress Γ t.
Proof. intro complete. split; [exact (complete [])|intros _; exact complete]. Qed.

Lemma template_fix_endpoint_spine Γ ds idx args :
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans (mkApps (tFix ds idx) args)) = Some (trans (mkApps (tFix ds idx) args))) ->
 template_neutral_endpoint_progress Γ (mkApps (tFix ds idx) args).
Proof.
 intro complete. split; [exact complete|].
 unfold C.isFixApp. rw head_mkApps. discriminate.
Qed.

Definition template_certified_neutral_endpoint_statement (j : C.normalization_judgment) : Type :=
 match j with
 | C.nj_whne Γ t => option (wf_local Σ Γ -> template_neutral_endpoint_progress Γ t)
 | _ => unit
 end.
Definition template_certified_neutral_endpoint j (cert : C.certified_derivation Σ j) :
 template_certified_neutral_endpoint_statement j.
Proof.
 induction cert; cbn [template_certified_neutral_endpoint_statement] in *; try exact tt.
 - refine (Some _). intro wfΓ. apply template_neutral_endpoint_spine. intro args.
   destruct (nth_error Γ i) as [d|] eqn:selected; [|discriminate e].
   cbn in e. injection e as empty.
   exact (template_assumption_spine_eventually (declarations := declarations) universes Γ i d args selected empty).
 - refine (Some _). intro wfΓ. apply template_neutral_endpoint_spine. intro args.
   exact (template_axiom_spine_eventually wfΣ translated universes Γ c u decl args d e).
 - destruct IHcert as [prior|]; [|exact None].
   refine (Some _). intro wfΓ. destruct (prior wfΓ) as [bare spine].
   apply template_neutral_endpoint_spine. intro args.
   cbn [trans]. rw AstUtils.mkApps_app. exact (spine e (trans a :: args)).
 - destruct IHcert as [prior|]; [|exact None].
   refine (Some _). intro wfΓ. destruct (prior wfΓ) as [bare spine].
   apply template_neutral_endpoint_spine. intro args.
   exact (template_relevant_case_spine_eventually wfΣ translated universes Γ ci p c brs mdecl idecl args
     d e cert bare).
 - exact None.
 - refine (Some _). intro wfΓ. apply template_neutral_endpoint_spine. intro args. subst brs.
   exact (template_empty_case_spine_eventually wfΣ translated universes Γ ci p c mdecl idecl args d e e0).
 - destruct IHcert as [prior|]; [|exact None].
   refine (Some _). intro wfΓ. destruct (prior wfΓ) as [bare spine].
   apply template_neutral_endpoint_spine. intro args.
   exact (template_projection_spine_eventually (Σ := Σ) (declarations := declarations)
     universes Γ p u pars s c args cert bare).
 - refine (Some _). intro wfΓ. change (template_neutral_endpoint_progress Γ (mkApps (tFix mfix idx) [])).
   apply template_fix_endpoint_spine. exists 1. intros [|fuel] enough; [lia|reflexivity].
 - refine (Some _). intro wfΓ. apply template_fix_endpoint_spine.
   exact (template_short_fix_eventually (declarations := declarations) universes Γ mfix idx args narg fn e e0).
 - destruct (nth_error args narg) as [annot|] eqn:selected.
   2: { rw nth_error_map selected in e0. discriminate e0. }
   rw nth_error_map selected in e0. injection e0 as <-.
   assert (unfolded : template_unfold false (map template_erased_definition mfix) idx =
     Some (narg, trans fn)) by (now rw trans_unfold_fix e).
   assert (raw_selected : nth_error (map (fun a => trans a.(aa_arg)) args) narg =
     Some (trans annot.(aa_arg))) by (now rw nth_error_map selected).
   assert (blocked : template_nonconstructor_head (trans annot.(aa_arg)) = true).
   { pose proof (supported := template_certified_neutral_type_head _ _ cert).
     unfold template_nonconstructor_head, template_supported_type_head in *.
     destruct (AstUtils.decompose_app (trans annot.(aa_arg))) as [h values] eqn:parts.
     rw parts in supported.
     destruct h; cbn in supported |- *; try reflexivity; contradiction. }
   destruct (template_literal_stuck_fix_progress declarations universes (trans_local Γ)
     (map template_erased_definition mfix) idx (map (fun a => trans a.(aa_arg)) args)
     narg (trans fn) (trans annot.(aa_arg)) unfolded raw_selected blocked) as [run|].
   1: destruct IHcert as [prior|].
   1: { refine (Some _). intro wfΓ. apply template_fix_endpoint_spine.
        rw trans_mkApps. exact (run (prior wfΓ).1). }
   all: destruct (template_variable_fix_endpoint (Σ := Σ) (declarations := declarations) universes Γ mfix idx args)
     as [[neutral complete]|]; [|exact None].
   all: refine (Some _); intro wfΓ; apply template_fix_endpoint_spine; exact (complete wfΓ).
 - destruct (template_literal_irrelevant_fix_progress declarations universes (trans_local Γ)
     (map template_erased_definition mfix) idx (map (fun a => trans a.(aa_arg)) args))
     as [complete|]; [|exact None].
   refine (Some _). intro wfΓ. apply template_fix_endpoint_spine.
   now rw trans_mkApps.
Defined.
Definition template_certified_type_endpoint {Γ A n s}
 (wfΓ : wf_local Σ Γ) (normal : C.deep_type_whnf Σ Γ A n s) :
 option (eventually (fun fuel => template_whnf declarations universes fuel
   (trans_local Γ) (trans A) = Some (trans A))).
Proof.
 unfold C.deep_type_whnf in normal. depelim normal.
 - refine (Some _). exists 1. intros [|fuel] enough; [lia|reflexivity].
 - refine (Some _). exists 1. intros [|fuel] enough; [lia|reflexivity].
 - refine (Some _). exists 2. intros [|[|fuel]] enough; try lia.
   exact (template_whnf_inductive universes fuel Γ i u args).
 - destruct (template_certified_neutral_endpoint _ normal1) as [prior|];
     [exact (Some (prior wfΓ).1)|exact None].
Defined.
End CertifiedNeutralEndpoints.

Section Plans.
Context {cf : checker_flags} {Σ : global_env_ext}.

Record template_type_query (Γ : context) (A : term) (s : sort) : Type := {
 query_head : term;
 query_form : normal_form;
 query_reduction : C.deep_red_type Σ Γ A query_head s;
 query_normal : C.deep_type_whnf Σ Γ query_head query_form s
}.
Arguments query_head {Γ A s} _.
Arguments query_form {Γ A s} _.
Arguments query_reduction {Γ A s} _.
Arguments query_normal {Γ A s} _.
Definition template_packed_query := ∑ Γ A s, template_type_query Γ A s.
Definition template_pack_query {Γ A s} (q : template_type_query Γ A s) : template_packed_query :=
 (Γ; A; s; q).
Definition template_query_complete declarations universes (q : template_packed_query) : Type :=
 let '(Γ; A; s; data) := q in
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans A) =
   Some (trans data.(query_head))).
Definition template_queries_complete declarations universes (qs : list template_packed_query) : Type :=
 forall q, In q qs -> template_query_complete declarations universes q.

Lemma template_queries_left declarations universes left right :
 template_queries_complete declarations universes (left ++ right) ->
 template_queries_complete declarations universes left.
Proof. intros ready q seen. apply ready. apply in_or_app. now left. Qed.
Lemma template_queries_right declarations universes left right :
 template_queries_complete declarations universes (left ++ right) ->
 template_queries_complete declarations universes right.
Proof. intros ready q seen. apply ready. apply in_or_app. now right. Qed.

Lemma template_query_conversion {Γ A s} (q : template_type_query Γ A s) :
 cumulSpec0 typing Σ Γ Conv A q.(query_head) (tSort s).
Proof. destruct q as [H n reduction normal]. unfold C.deep_red_type in reduction. depelim reduction. assumption. Qed.
Definition template_query_certificate {Γ A s} (q : template_type_query Γ A s) :
 C.deep_type Σ Γ A q.(query_form) s :=
 C.dn_type_red Σ Γ A q.(query_head) q.(query_form) s q.(query_reduction) q.(query_normal).

Lemma template_query_source_typing {Γ A s} (q : template_type_query Γ A s) :
 typing Σ Γ A (tSort s).
Proof. destruct q as [H n reduction normal]. unfold C.deep_red_type in reduction. depelim reduction. assumption. Qed.

Lemma template_query_steps {Γ A s} (q : template_type_query Γ A s) :
 C.whred Σ Γ A q.(query_head).
Proof. destruct q as [H n reduction normal]. unfold C.deep_red_type in reduction. depelim reduction. assumption. Qed.

Lemma template_query_head_normal {Γ A s} (q : template_type_query Γ A s) :
 C.whnf Σ Γ q.(query_head).
Proof. exact (deep_type_red_whnf q.(query_reduction)). Qed.

Context (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ).
Lemma template_query_of_typing Γ A s (typed : typing Σ Γ A (tSort s)) : template_type_query Γ A s.
Proof.
 destruct (certified_type_normalization wfΣ hNorm Γ A s typed) as [n cert].
 unfold C.deep_type in cert. depelim cert.
 exact {| query_head := A'; query_form := _; query_reduction := cert1; query_normal := cert2 |}.
Qed.

Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation ready := (template_queries_complete declarations universes).
(** Already exposed values do not generate a recursive query. The endpoint
    chosen by logical normalization agrees with the value by determinism. *)
Lemma template_query_stopped_complete {Γ A s} (query : template_type_query Γ A s)
 (stopped : C.whnf Σ Γ A)
 (computed : eventually (fun fuel => template_whnf declarations universes fuel
   (trans_local Γ) (trans A) = Some (trans A))) :
 template_query_complete declarations universes (template_pack_query query).
Proof.
 assert (same : query.(query_head) = A).
 { exact (PCUICNormalComplete.whnf_reduct_unique wfΣ hNorm hInj
     (template_query_steps query) (template_query_head_normal query)
     (C.dn_red_refl Σ Γ A) stopped). }
 unfold template_query_complete, template_pack_query. now rw same.
Qed.

Definition template_query_immediate_basic {Γ A s} (query : template_type_query Γ A s) :
 option (template_query_complete declarations universes (template_pack_query query)).
Proof.
 destruct A as [i|ident|i es|r|na sa sb A B|na sa sb A B b|
   na sa a A b B|na sa sb A B f a|kn inst|ind inst args|
   ind k inst args|ci p c brs|p inst pars r c|ds k|ds k|prim].
 all: try (lazymatch type of query with
 | template_type_query _ (tRel _) _ => fail
 | template_type_query _ (tSort _) _ => fail
 | template_type_query _ (tProd _ _ _ _ _) _ => fail
 | template_type_query _ (tInd _ _ _) _ => fail
 | _ => exact None
 end).
 - destruct (nth_error Γ i) as [d|] eqn:selected; [|exact None].
   destruct d.(decl_body) eqn:body; [exact None|].
   refine (Some (template_query_stopped_complete query
     (C.dn_whnf_ne Σ Γ _ (C.dn_whne_rel Σ Γ i _)) _)).
   + now rw selected /= body.
   + exists 1. intros [|fuel] enough; [lia|].
     exact (template_whnf_trans_assumption declarations universes fuel Γ i d selected body).
 - refine (Some (template_query_stopped_complete query (C.dn_whnf_sort Σ Γ r) _)).
   exists 1. intros [|fuel] enough; [lia|reflexivity].
 - refine (Some (template_query_stopped_complete query (C.dn_whnf_prod Σ Γ na sa sb A B) _)).
   exists 1. intros [|fuel] enough; [lia|reflexivity].
 - refine (Some (template_query_stopped_complete query (C.dn_whnf_ind Σ Γ ind inst args) _)).
   exists 2. intros [|[|fuel]] enough; try lia. apply template_whnf_inductive.
Defined.

(** A fixpoint blocked on a local assumption needs no query. The classifier
    inspects syntax and metadata only. *)
Definition template_query_variable_fix_immediate {Γ A s} (query : template_type_query Γ A s) :
 option (template_query_complete declarations universes (template_pack_query query)).
Proof.
 destruct (decompose_app A) as [h args] eqn:spine.
 destruct h as [i|ident|i es|r|na sa sb dom cod|na sa sb dom cod b|
   na sa a dom b cod|na sa sb dom cod f a|kn inst|ind inst xs|
   ind k inst xs|ci p c brs|p inst pars r c|ds idx|ds idx|prim].
 all: try (lazymatch type of spine with
 | _ = (tFix _ _, _) => fail
 | _ => exact None
 end).
 destruct (template_variable_fix_endpoint (Σ := Σ) (declarations := declarations) universes Γ ds idx args)
   as [[neutral complete]|]; [|exact None].
 refine (Some _). revert query. rw (decompose_app_inv spine). intro query.
 apply (template_query_stopped_complete query (C.dn_whnf_ne Σ Γ _ neutral)).
 exact (complete (typing_wf_local (template_query_source_typing query))).
Defined.

Definition template_query_endpoint_immediate {Γ A s} (query : template_type_query Γ A s) :
 option (template_query_complete declarations universes (template_pack_query query)) :=
 match template_query_immediate_basic query with
 | Some complete => Some complete
 | None => template_query_variable_fix_immediate query
 end.

(** The head's normalization is retained when a finite reduction prefix
    is removed. No fresh normalization witness is selected here. *)
Definition template_query_at_endpoint {Γ A s} (query : template_type_query Γ A s) :
 template_type_query Γ query.(query_head) s.
Proof.
 pose proof (sorted := (cumul_typing wfΣ _ Conv _ _ _ (template_query_conversion query)).2).
 refine {| query_head := query.(query_head); query_form := query.(query_form);
   query_normal := query.(query_normal) |}.
 exact (C.dn_red_type Σ Γ _ _ s sorted (C.dn_red_refl Σ Γ _)
   (template_query_head_normal query) (cumul_Refl typing Σ Γ Conv _ _ sorted)).
Defined.

(** Every successful result is a bound on an actual evaluator call.
    Fixpoint unfolding reads the declared relevance of the recursive binder;
    no global type-head progress premise is used by these reduction cases. *)
Definition template_certified_step_progress {Γ t u} (step : C.whred1 Σ Γ t u) :
 option (forall raw,
   eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans u) = Some raw) ->
   eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans t) = Some raw)).
Proof.
 destruct (template_spine_contraction_certificate wfΣ hInj _ step) as [spine|].
 { refine (Some _). intro raw.
   exact (template_spine_contraction_eventually (declarations := declarations) universes spine raw). }
 destruct (template_primitive_step step) as [primitive_step|] eqn:primitive.
 - refine (Some _). intros raw continued.
   refine (template_head_contractions_eventually wfΣ translated universes _ raw continued).
   econstructor; [exact primitive_step|constructor].
 - unfold C.whred1 in step. depelim step; try discriminate primitive.
   all: clear primitive.
   + lazymatch goal with
     | typed_case : typing Σ ?ctx (tCase ?ci ?p (tConstruct _ _ ?inst _) _) _ |- _ =>
       destruct (universes.(template_instance_compare) inst p.(puinst)) as [same|] eqn:instances
     end; [|exact None].
     destruct same; [|exact None].
     refine (Some _). intros raw continued.
     eapply template_typed_iota_with_instances_eventually; eassumption.
   + exact None.
   + exact None.
   + exact None.
   + exact None.
   + exact None.
   + exact None.
Defined.

Definition template_certified_red_progress_statement (j : C.normalization_judgment) : Type :=
 match j with
 | C.nj_red Γ t u => option (forall raw,
     eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans u) = Some raw) ->
     eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans t) = Some raw))
 | _ => unit
 end.
Definition template_certified_red_progress j (cert : C.certified_derivation Σ j) :
 template_certified_red_progress_statement j.
Proof.
 induction cert; cbn [template_certified_red_progress_statement] in *; try exact tt.
 - exact (Some (fun raw continued => continued)).
 - destruct (template_certified_step_progress cert1) as [first|]; [|exact None].
   destruct IHcert2 as [rest|]; [|exact None].
   exact (Some (fun raw continued => first raw (rest raw continued))).
Defined.

Definition template_query_normal_head_complete {Γ A s} (query : template_type_query Γ A s) :
 option (eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans query.(query_head)) = Some (trans query.(query_head)))).
Proof.
 destruct (template_certified_type_endpoint wfΣ translated universes
   (typing_wf_local (template_query_source_typing query)) query.(query_normal))
   as [complete|].
 - exact (Some complete).
 - exact (template_query_endpoint_immediate (template_query_at_endpoint query)).
Defined.

Definition template_query_immediate {Γ A s} (query : template_type_query Γ A s) :
 option (template_query_complete declarations universes (template_pack_query query)).
Proof.
 destruct (template_query_endpoint_immediate query) as [complete|]; [exact (Some complete)|].
 destruct (template_certified_red_progress _ (template_query_steps query)) as [prefix|]; [|exact None].
 destruct (template_query_normal_head_complete query) as [endpoint|]; [|exact None].
 refine (Some _).
 exact (prefix _ endpoint).
Defined.

Definition template_query_requirements {Γ A s} (query : template_type_query Γ A s) :
 list template_packed_query :=
 match template_query_immediate query with
 | Some _ => []
 | None => [template_pack_query query]
 end.

Lemma template_query_requirements_complete {Γ A s} (query : template_type_query Γ A s) :
 ready (template_query_requirements query) ->
 template_query_complete declarations universes (template_pack_query query).
Proof.
 unfold template_query_requirements. destruct (template_query_immediate query) as [complete|].
 - intros _. exact complete.
 - intro complete. apply complete. now left.
Qed.

Record template_reader_plan Γ t : Type := {
 plan_type : term;
 plan_typing : typing Σ Γ t plan_type;
 plan_queries : list template_packed_query;
 plan_reads : ready plan_queries -> eventually (fun fuel =>
   template_infer declarations universes fuel (trans_local Γ) (trans t) = Some (trans plan_type))
}.
Record template_sort_plan Γ A : Type := {
 plan_sort : sort;
 plan_sorting : typing Σ Γ A (tSort plan_sort);
 plan_sort_queries : list template_packed_query;
 plan_sorts : ready plan_sort_queries -> eventually (fun fuel =>
   template_sort declarations universes fuel (trans_local Γ) (trans A) = Some plan_sort)
}.
Record template_reader_head_plan Γ t : Type := {
 plan_read_type : term;
 plan_type_head : term;
 plan_type_sort : sort;
 plan_subject_typed : typing Σ Γ t plan_read_type;
 plan_type_typed : typing Σ Γ plan_read_type (tSort plan_type_sort);
 plan_head_converted : cumulSpec0 typing Σ Γ Conv plan_read_type plan_type_head (tSort plan_type_sort);
 plan_head_normal : C.whnf Σ Γ plan_type_head;
 plan_head_queries : list template_packed_query;
 plan_read_heads : ready plan_head_queries ->
  eventually (fun fuel => template_infer declarations universes fuel (trans_local Γ) (trans t) = Some (trans plan_read_type)) *
  eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans plan_read_type) = Some (trans plan_type_head))
}.

Lemma template_plan_from_complete Γ t :
 template_reader_complete Σ declarations universes Γ t -> template_reader_plan Γ t.
Proof.
 intros [X [typed read]]. exact {| plan_type := X; plan_typing := typed;
   plan_queries := []; plan_reads := fun _ => read |}.
Qed.

Lemma template_plan_expose {Γ t} (plan : template_reader_plan Γ t) : template_reader_head_plan Γ t.
Proof.
 destruct plan as [X inferred queries read].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sx sortedX].
 pose (query := template_query_of_typing Γ X sx sortedX).
 refine {| plan_read_type := X; plan_type_head := query.(query_head); plan_type_sort := sx;
   plan_subject_typed := inferred; plan_type_typed := sortedX;
   plan_head_converted := template_query_conversion query;
   plan_head_normal := template_query_head_normal query;
   plan_head_queries := queries ++ template_query_requirements query |}.
 intro complete. split.
 - exact (read (template_queries_left _ _ _ _ complete)).
 - apply template_query_requirements_complete.
   exact (template_queries_right _ _ _ _ complete).
Qed.

Lemma template_plan_sort_from_reader {Γ A s} (typed : typing Σ Γ A (tSort s)) :
 template_reader_plan Γ A -> template_sort_plan Γ A.
Proof.
 intro plan. destruct (template_plan_expose plan) as [X H sx inferred sortedX converted normal queries complete].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typed inferred
   (type_Sort Σ Γ s (typing_wf_local typed) (typing_wf_sort wfΣ typed))).
 assert (sort_to_H : cumulSpec0 typing Σ Γ Conv (tSort s) H (tSort sx)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)| |exact converted].
   apply cumul_Sym. exact (conv_retarget (wfΣ := wfΣ) (cumul_Sym typing Σ Γ Conv _ _ _ types) sortedX). }
 destruct (PCUICNormalComplete.whnf_conv_sort wfΣ hInj normal sort_to_H) as [target [shape sorts]].
 subst H. refine {| plan_sort := target; plan_sort_queries := queries |}.
 - eapply type_Cumul; [exact inferred|exact (cumul_typing wfΣ _ Conv _ _ _ converted).2|exact converted].
 - intro ready_queries. destruct (complete ready_queries) as [read exposed].
   destruct (eventually_pair _ _ read exposed) as [bound done].
   exists (S bound). intros [|fuel] enough; [lia|].
   destruct (done fuel ltac:(lia)) as [read_A head_X].
   now rw template_sort_next read_A head_X.
Qed.
Lemma template_plan_product {Γ f na sa sb A B}
 (typed : typing Σ Γ f (tProd na sa sb A B)) (plan : template_reader_plan Γ f) :
 ∑ X na' sa' sb' A' B', typing Σ Γ f (tProd na' sa' sb' A' B') *
   ∑ queries, ready queries ->
    eventually (fun fuel => template_infer declarations universes fuel (trans_local Γ) (trans f) = Some (trans X)) *
    eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans X) = Some (trans (tProd na' sa' sb' A' B'))).
Proof.
 destruct (template_plan_expose plan) as [X H sx inferred sortedX converted normal queries complete].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sp sortedP].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typed inferred sortedP).
 pose proof (convertedP := conv_retarget (wfΣ := wfΣ) converted (cumul_typing wfΣ _ Conv _ _ _ types).2).
 assert (product_to_H : cumulSpec0 typing Σ Γ Conv (tProd na sa sb A B) H (tSort sp)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact types|exact convertedP]. }
 destruct (property1_product_left hInj Γ Conv na sa sb A B H sp sx sp
   (C.dn_whnf_prod Σ Γ na sa sb A B) normal sortedP (cumul_typing wfΣ _ Conv _ _ _ converted).2 product_to_H)
   as [na' [sa' [sb' [A' [B' [shape rest]]]]]]. subst H.
 exists X, na', sa', sb', A', B'. split.
 - eapply type_Cumul; [exact inferred|exact (cumul_typing wfΣ _ Conv _ _ _ converted).2|exact converted].
 - exists queries. exact complete.
Qed.

Lemma template_plan_inductive {Γ c ind u args}
 (typed : typing Σ Γ c (tInd ind u args)) (plan : template_reader_plan Γ c) :
 ∑ X u' args', typing Σ Γ c (tInd ind u' args') *
   ∑ queries, ready queries ->
    eventually (fun fuel => template_infer declarations universes fuel (trans_local Γ) (trans c) = Some (trans X)) *
    eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans X) = Some (trans (tInd ind u' args'))).
Proof.
 destruct (template_plan_expose plan) as [X H sx inferred sortedX converted normal queries complete].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [si sortedI].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typed inferred sortedI).
 pose proof (convertedI := conv_retarget (wfΣ := wfΣ) converted (cumul_typing wfΣ _ Conv _ _ _ types).2).
 assert (ind_to_H : cumulSpec0 typing Σ Γ Conv (tInd ind u args) H (tSort si)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact types|exact convertedI]. }
 destruct (property1_ind_left hInj Γ Conv ind u args H si sx si
   (C.dn_whnf_ind Σ Γ ind u args) normal sortedI (cumul_typing wfΣ _ Conv _ _ _ converted).2 ind_to_H)
   as [u' [args' [md [id [shape rest]]]]]. subst H.
 exists X, u', args'. split.
 - eapply type_Cumul; [exact inferred|exact (cumul_typing wfΣ _ Conv _ _ _ converted).2|exact converted].
 - exists queries. exact complete.
Qed.


(** Saturated inductive types read their sort directly from the declared
    arity. Their trailing lets need no recursive normalization query. *)
Lemma template_plan_sort {Γ A s} (typed : typing Σ Γ A (tSort s)) :
 template_reader_plan Γ A -> template_sort_plan Γ A.
Proof.
 intro plan. destruct (template_type_head_shape true A) eqn:shape.
 - destruct (template_inductive_let_sort_complete wfΣ hInj hNorm translated universes typed shape)
     as [r [sorted complete]].
   exact {| plan_sort := r; plan_sorting := sorted;
     plan_sort_queries := []; plan_sorts := fun _ => complete |}.
 - exact (template_plan_sort_from_reader typed plan).
Qed.

(** Construction of this finite dependency list uses logical normalization,
    and does not assume that any Template head evaluation succeeds. *)
Theorem template_reader_finite_plan t : forall Γ T, typing Σ Γ t T -> template_reader_plan Γ t.
Proof.
 revert t. refine (well_founded_induction_type (well_founded_ltof term size) _ _).
 intros t ih Γ T typed.
 pose proof (supported := template_source_supported typed).
 destruct t as [i|ident|i es|s|na sa sb A B|na sa sb A B b|
   na sa a A b B|na sa sb A B f a|kn inst|ind inst args|
   ind k inst args|ci p c brs|p inst pars s c|ds k|ds k|prim]; try contradiction.
 - apply template_plan_from_complete. exact (template_rel_reader_complete wfΣ declarations universes typed).
 - apply template_plan_from_complete. exact (template_sort_reader_complete wfΣ declarations universes typed).
 - destruct (inversion_tProd typed) as [judge codomain].
   destruct judge as [_ [sx [domain [same relevance]]]]. cbn in same. subst sx.
   destruct (template_plan_sort domain (ih A ltac:(unfold ltof; cbn; lia) Γ _ domain))
     as [readA typedA queriesA completeA].
   destruct (template_plan_sort codomain (ih B ltac:(unfold ltof; cbn; lia) (Γ ,, vass na sa A) _ codomain))
     as [readB typedB queriesB completeB].
   refine {| plan_type := tSort (Sort.sort_of_product readA readB);
     plan_typing := template_product_retyping wfΣ hInj hNorm domain relevance codomain typedA typedB;
     plan_queries := queriesA ++ queriesB |}.
   intro complete. apply template_infer_product_eventually.
   + exact (completeA (template_queries_left _ _ _ _ complete)).
   + exact (completeB (template_queries_right _ _ _ _ complete)).
 - destruct (inversion_tLambda typed) as [judge [cached body]].
   destruct judge as [_ [sx [domain [same relevance]]]]. cbn in same. subst sx.
   destruct (ih b ltac:(unfold ltof; cbn; lia) (Γ ,, vass na sa A) _ body) as [X inferred queries complete].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sX sortedX].
   refine {| plan_type := tProd na sa sX A X;
     plan_typing := template_lambda_retyping wfΣ hInj hNorm domain relevance cached body sortedX inferred;
     plan_queries := queries |}.
   intro ready_queries. exact (template_infer_lambda_eventually declarations universes Γ na sa sb A B b X sX
     (complete ready_queries)).
 - destruct (inversion_tLetIn typed) as [sortB [judge [cached body]]].
   destruct judge as [value [sx [domain [same relevance]]]]. cbn in same. subst sx.
   destruct (ih b ltac:(unfold ltof; cbn; lia) (Γ ,, vdef na sa a A) _ body) as [X inferred queries complete].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sX sortedX].
   refine {| plan_type := subst0 [a] X;
     plan_typing := template_let_retyping wfΣ hInj hNorm domain relevance value cached body sortedX inferred;
     plan_queries := queries |}.
   intro ready_queries. exact (template_infer_let_eventually declarations universes Γ na sa a A b B X
     (complete ready_queries)).
 - destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
   destruct (template_plan_product function (ih f ltac:(unfold ltof; cbn; lia) Γ _ function))
     as [X [na' [sa' [sb' [A' [B' [new_function [queries complete]]]]]]]].
   refine {| plan_type := subst0 [a] B';
     plan_typing := template_application_retyping wfΣ hInj function argument new_function;
     plan_queries := queries |}.
   intro ready_queries. destruct (complete ready_queries) as [read exposed].
   destruct (eventually_pair _ _ read exposed) as [bound done].
   exists (S bound). intros [|fuel] enough; [lia|].
   apply (@template_infer_trans_application declarations universes fuel Γ na sa sb A B f a X na' sa' sb' A' B').
   + destruct (Ast.isApp (trans f)).
     * exact (done (S fuel) ltac:(lia)).1.
     * exact (done fuel ltac:(lia)).1.
   + exact (done fuel ltac:(lia)).2.
 - apply template_plan_from_complete. exact (template_constant_reader_complete wfΣ translated universes typed).
 - apply template_plan_from_complete. exact (template_inductive_reader_complete wfΣ translated universes typed).
 - apply template_plan_from_complete. exact (template_constructor_reader_complete wfΣ translated universes typed).
 - apply template_plan_from_complete. exact (template_case_reader_complete wfΣ translated universes typed).
 - destruct (inversion_tProj typed) as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
   destruct (template_plan_inductive scrutinee (ih c ltac:(unfold ltof; cbn; lia) Γ _ scrutinee))
     as [X [v [args [new_scrutinee [queries complete]]]]].
   destruct (template_projection_retyping wfΣ hInj typed declared new_scrutinee) as [count inferred].
   refine {| plan_type := subst0 (c :: List.rev args) pd.(proj_type)@[v];
     plan_typing := inferred; plan_queries := queries |}.
   intro ready_queries. destruct (complete ready_queries) as [read exposed].
   destruct (eventually_pair _ _ read exposed) as [bound done].
   exists (S bound). intros [|fuel] enough; [lia|].
   destruct (done fuel ltac:(lia)) as [read_c exposed_C].
   exact (template_infer_trans_projection wfΣ translated universes fuel declared count read_c exposed_C).
 - apply template_plan_from_complete. exact (template_fix_reader_complete wfΣ declarations universes typed).
 - apply template_plan_from_complete. exact (template_cofix_reader_complete wfΣ declarations universes typed).
Qed.

Theorem template_sort_finite_plan {Γ A s} (typed : typing Σ Γ A (tSort s)) : template_sort_plan Γ A.
Proof. exact (template_plan_sort typed (template_reader_finite_plan A Γ _ typed)). Qed.
End Plans.
Arguments query_head {cf Σ Γ A s} _.
Arguments query_form {cf Σ Γ A s} _.
Arguments query_reduction {cf Σ Γ A s} _.
Arguments query_normal {cf Σ Γ A s} _.

Section QueryProgress.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).

Lemma template_query_head_unique {Γ A B sa sb}
 (left : template_type_query (Σ := Σ) Γ A sa) (right : template_type_query (Σ := Σ) Γ B sb)
 (prefix : C.whred Σ Γ A B) : query_head left = query_head right.
Proof.
 exact (PCUICNormalComplete.whnf_reduct_unique wfΣ hNorm hInj
   (template_query_steps left) (template_query_head_normal left)
   (PCUICNormalComplete.whred_trans prefix (template_query_steps right)) (template_query_head_normal right)).
Qed.

(** The certificates may have been obtained independently. Determinism
    aligns their endpoints before transferring the computational bound. *)
Lemma template_query_progress_prefix {Γ A B sa sb}
 (left : template_type_query (Σ := Σ) Γ A sa) (right : template_type_query (Σ := Σ) Γ B sb)
 (prefix : C.whred Σ Γ A B)
 (compute_prefix : forall raw,
   eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans B) = Some raw) ->
   eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans A) = Some raw)) :
 template_query_complete declarations universes (template_pack_query right) ->
 template_query_complete declarations universes (template_pack_query left).
Proof.
 intro ready. change (eventually (fun fuel => template_whnf declarations universes fuel
   (trans_local Γ) (trans A) = Some (trans (query_head left)))).
 rw (template_query_head_unique left right prefix). exact (compute_prefix _ ready).
Qed.

Lemma template_query_progress_stable {Γ A s} (query : template_type_query (Σ := Σ) Γ A s)
 (normal : C.whnf Σ Γ A) :
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans A) = Some (trans A)) ->
 template_query_complete declarations universes (template_pack_query query).
Proof.
 intro ready.
 pose proof (same := PCUICNormalComplete.whnf_reduct_unique wfΣ hNorm hInj
   (template_query_steps query) (template_query_head_normal query) (C.dn_red_refl Σ Γ A) normal).
 change (eventually (fun fuel => template_whnf declarations universes fuel
   (trans_local Γ) (trans A) = Some (trans (query_head query)))).
 now rw same.
Qed.

Lemma template_query_sort_progress {Γ s r} (query : template_type_query (Σ := Σ) Γ (tSort s) r) :
 template_query_complete declarations universes (template_pack_query query).
Proof.
 apply (template_query_progress_stable query (C.dn_whnf_sort Σ Γ s)).
 exists 1. intros [|fuel] enough; [lia|reflexivity].
Qed.

Lemma template_query_product_progress {Γ na sa sb A B r}
 (query : template_type_query (Σ := Σ) Γ (tProd na sa sb A B) r) :
 template_query_complete declarations universes (template_pack_query query).
Proof.
 apply (template_query_progress_stable query (C.dn_whnf_prod Σ Γ na sa sb A B)).
 exists 1. intros [|fuel] enough; [lia|reflexivity].
Qed.

Lemma template_query_inductive_progress {Γ ind u args r}
 (query : template_type_query (Σ := Σ) Γ (tInd ind u args) r) :
 template_query_complete declarations universes (template_pack_query query).
Proof.
 apply (template_query_progress_stable query (C.dn_whnf_ind Σ Γ ind u args)).
 exists 2. intros [|[|fuel]] enough; try lia. apply template_whnf_inductive.
Qed.

Lemma template_query_assumption_progress {Γ i d r}
 (query : template_type_query (Σ := Σ) Γ (tRel i) r)
 (selected : nth_error Γ i = Some d) (assumption : d.(decl_body) = None) :
 template_query_complete declarations universes (template_pack_query query).
Proof.
 apply (template_query_progress_stable query).
 - apply C.dn_whnf_ne. apply C.dn_whne_rel. now rw selected /= assumption.
 - exists 1. intros [|fuel] enough; [lia|].
   exact (template_whnf_trans_assumption declarations universes fuel Γ i d selected assumption).
Qed.

Context (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Lemma template_query_axiom_progress {Γ kn u cb r}
 (query : template_type_query (Σ := Σ) Γ (tConst kn u) r)
 (declared : declared_constant Σ kn cb) (axiom : cb.(cst_body) = None) :
 template_query_complete declarations universes (template_pack_query query).
Proof.
 apply (template_query_progress_stable query).
 - apply C.dn_whnf_ne. exact (C.dn_whne_const Σ Γ kn u cb declared axiom).
 - exists 1. intros [|fuel] enough; [lia|].
   exact (template_whnf_trans_axiom wfΣ translated universes fuel Γ kn u cb declared axiom).
Qed.

Lemma template_query_primitive_step_progress {Γ A B sa sb}
 (left : template_type_query (Σ := Σ) Γ A sa) (right : template_type_query (Σ := Σ) Γ B sb)
 (step : template_head_contraction Σ Γ A B) (certified : C.whred1 Σ Γ A B) :
 template_query_complete declarations universes (template_pack_query right) ->
 template_query_complete declarations universes (template_pack_query left).
Proof.
 intro ready.
 apply (template_query_progress_prefix left right (C.dn_red_step Σ Γ A B B certified (C.dn_red_refl Σ Γ B))).
 - intros raw continued.
   refine (template_head_contractions_eventually wfΣ translated universes _ raw continued).
   econstructor; [exact step|constructor].
 - exact ready.
Qed.
End QueryProgress.

Import PCUICCertifiedComparisonOrder.
Section QueryOrder.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** Removing a head step keeps the endpoint normalization. This uses the
    original certificates, so it does not compare a freshly chosen witness
    against its parent. *)
Lemma template_query_residual_decreases Γ A B H s n
 (sortedA : typing Σ Γ A (tSort s)) (sortedB : typing Σ Γ B (tSort s))
 (step : C.whred1 Σ Γ A B) (tail : C.whred Σ Γ B H) (stopped : C.whnf Σ Γ H)
 (convertedA : cumulSpec0 typing Σ Γ Conv A H (tSort s))
 (convertedB : cumulSpec0 typing Σ Γ Conv B H (tSort s))
 (normal : C.deep_type_whnf Σ Γ H n s) :
 let parent : template_type_query (Σ := Σ) Γ A s :=
   {| query_head := H; query_form := n;
      query_reduction := C.dn_red_type Σ Γ A H s sortedA
        (C.dn_red_step Σ Γ A B H step tail) stopped convertedA;
      query_normal := normal |} in
 let residual : template_type_query (Σ := Σ) Γ B s :=
   {| query_head := H; query_form := n;
      query_reduction := C.dn_red_type Σ Γ B H s sortedB tail stopped convertedB;
      query_normal := normal |} in
 comparison_certificate_lt
   (pack_comparison_certificate (template_query_certificate residual))
   (pack_comparison_certificate (template_query_certificate parent)).
Proof.
 unfold comparison_certificate_lt.
 cbv beta iota zeta delta [template_query_certificate pack_comparison_certificate
   comparison_certificate_size certified_derivation_size C.certified_derivation_rec
   query_head query_form query_reduction query_normal projT1 projT2].
 lia.
Qed.
End QueryOrder.
End TemplateConversionReaderPlan.

(** * [TemplateConversionHeadOrder] *)
From Stdlib Require Arith.Wf_nat.
From MetaRocq.SafeChecker Require PCUICSafeConversionView PCUICCertifiedHeadComputation PCUICCertifiedNormalComputation.
Module TemplateConversionHeadOrder.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** A reduction-height order for weak-head evaluation and forced subterms. *)
Import utils.
Import config.
Import PCUICAst PCUICSize PCUICTyping.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete PCUICNormalComparisonInduction.
Import ssreflect ssrbool Lia Arith.Wf_nat.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Lengths.
Context {cf : checker_flags} {Σ : global_env_ext}.

Definition template_reduction_length_statement (j : C.normalization_judgment) : Type :=
 match j with C.nj_red _ _ _ => nat | _ => unit end.

Definition template_reduction_length j (cert : C.certified_derivation Σ j) :
 template_reduction_length_statement j.
Proof.
 induction cert; cbn [template_reduction_length_statement] in *; try exact tt.
 - exact 0.
 - exact (S IHcert2).
Defined.

Definition template_red_length {Γ t u} (red : C.whred Σ Γ t u) : nat :=
 template_reduction_length _ red.

Definition template_head_height_bound Γ t bound : Prop :=
 forall u (red : C.whred Σ Γ t u), template_red_length red <= bound.

Lemma template_head_height_step Γ t u bound (step : C.whred1 Σ Γ t u)
 (bounded : template_head_height_bound Γ t bound) :
 template_head_height_bound Γ u (Nat.pred bound) /\ Nat.pred bound < bound.
Proof.
 assert (positive : 0 < bound).
 { pose proof (bounded u (C.dn_red_step Σ Γ t u u step (C.dn_red_refl Σ Γ u))) as enough.
   change (1 <= bound) in enough. lia. }
 split; [|lia]. intros v red.
 pose proof (bounded v (C.dn_red_step Σ Γ t u v step red)) as enough.
 change (S (template_red_length red) <= bound) in enough. lia.
Qed.

Definition template_mapped_red_statement j (cert : C.certified_derivation Σ j) : Type :=
 match j as j0 return C.certified_derivation Σ j0 -> Type with
 | C.nj_red Γ t u => fun red => forall F : term -> term,
   (forall x y, C.whred1 Σ Γ x y -> C.whred1 Σ Γ (F x) (F y)) ->
   {mapped : C.whred Σ Γ (F t) (F u) & template_red_length mapped = template_red_length red}
 | _ => fun _ => unit
 end cert.

Lemma template_map_head_reduction j (cert : C.certified_derivation Σ j) :
 template_mapped_red_statement j cert.
Proof.
 induction cert; cbn [template_mapped_red_statement] in *; try exact tt.
 - intros F lift_step. exists (C.dn_red_refl Σ Γ (F t)). reflexivity.
 - intros F lift_step. destruct (IHcert2 F lift_step) as [tail length].
   exists (C.dn_red_step Σ Γ (F t) (F u) (F v) (lift_step _ _ cert1) tail).
   change (S (template_red_length tail) = S (template_red_length cert2)). now rw length.
Qed.

(** Every reduction of a forced subterm lifts to a reduction of its context.
    Such a subterm inherits the parent's height bound even when its syntax
    is erased by deep normalization. *)
Lemma template_head_height_forced_subterm Γ t bound (F : term -> term)
 (lift_step : forall x y, C.whred1 Σ Γ x y -> C.whred1 Σ Γ (F x) (F y)) :
 template_head_height_bound Γ (F t) bound -> template_head_height_bound Γ t bound.
Proof.
 intros bounded u red. destruct (template_map_head_reduction _ red F lift_step) as [mapped length].
 rw -length. exact (bounded _ mapped).
Qed.

Lemma template_head_step_mkApps Γ f g args (step : C.whred1 Σ Γ f g) :
 C.whred1 Σ Γ (mkApps f args) (mkApps g args).
Proof.
 induction args as [|a args ih] in f, g, step |- *; [exact step|].
 cbn [mkApps]. apply ih. destruct a. now apply C.dn_step_app.
Qed.

Definition template_invariant_mapped_red_statement j (cert : C.certified_derivation Σ j) : Type :=
 match j as j0 return C.certified_derivation Σ j0 -> Type with
 | C.nj_red Γ t u => fun red => forall (P : term -> Type) (F : term -> term),
   P t ->
   (forall x y, P x -> C.whred1 Σ Γ x y -> P y) ->
   (forall x y, P x -> C.whred1 Σ Γ x y -> C.whred1 Σ Γ (F x) (F y)) ->
   {mapped : C.whred Σ Γ (F t) (F u) & template_red_length mapped = template_red_length red}
 | _ => fun _ => unit
 end cert.

Lemma template_map_invariant_head_reduction j (cert : C.certified_derivation Σ j) :
 template_invariant_mapped_red_statement j cert.
Proof.
 induction cert; cbn [template_invariant_mapped_red_statement] in *; try exact tt.
 - intros P F invariant preserve lift_step. exists (C.dn_red_refl Σ Γ (F t)). reflexivity.
 - intros P F invariant preserve lift_step.
   destruct (IHcert2 P F (preserve _ _ invariant cert1) preserve lift_step) as [tail length].
   exists (C.dn_red_step Σ Γ (F t) (F u) (F v) (lift_step _ _ invariant cert1) tail).
   change (S (template_red_length tail) = S (template_red_length cert2)). now rw length.
Qed.

Lemma template_head_height_invariant_subterm Γ t bound (P : term -> Type) (F : term -> term)
 (invariant : P t)
 (preserve : forall x y, P x -> C.whred1 Σ Γ x y -> P y)
 (lift_step : forall x y, P x -> C.whred1 Σ Γ x y -> C.whred1 Σ Γ (F x) (F y)) :
 template_head_height_bound Γ (F t) bound -> template_head_height_bound Γ t bound.
Proof.
 intros bounded u red.
 destruct (template_map_invariant_head_reduction _ red P F invariant preserve lift_step) as [mapped length].
 rw -length. exact (bounded _ mapped).
Qed.

Context (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ).

Definition template_normal_trace_bound_statement j (cert : C.certified_derivation Σ j) : Type :=
 match j as j0 return C.certified_derivation Σ j0 -> Type with
 | C.nj_red Γ t u => fun red => C.whnf Σ Γ u ->
   template_head_height_bound Γ t (template_red_length red)
 | _ => fun _ => unit
 end cert.

Theorem template_normal_trace_bounds_reductions j (cert : C.certified_derivation Σ j) :
 template_normal_trace_bound_statement j cert.
Proof.
 induction cert; cbn [template_normal_trace_bound_statement] in *; try exact tt.
 - intros stopped u red. depelim red.
   + change (0 <= 0). lia.
   + exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj stopped red1).
 - intros stopped w red. depelim red.
   + change (0 <= S (template_red_length cert2)). lia.
   + pose proof (PCUICNormalComplete.weak_head_step_unique wfΣ _ _ _ _ cert1 red1) as same.
     subst u0.
     pose proof (IHcert2 stopped _ red2) as smaller.
     change (S (template_red_length red2) <= S (template_red_length cert2)). lia.
Qed.
End Lengths.

Import PCUICSafeConversionView.

Section Calls.
Context {cf : checker_flags} {Σ : global_env_ext} (Γ : context).

Record template_ranked_head : Type := {
 ranked_head_term : term;
 ranked_head_height : nat;
 ranked_head_bound : template_head_height_bound (Σ := Σ) Γ ranked_head_term ranked_head_height
}.

Definition template_head_call_lt (child parent : template_ranked_head) : Prop :=
 ranked_head_height child < ranked_head_height parent \/
 (ranked_head_height child = ranked_head_height parent /\
  size (ranked_head_term child) < size (ranked_head_term parent)).

Theorem template_head_call_well_founded : well_founded template_head_call_lt.
Proof.
 assert (ranked : forall height syntax task,
   ranked_head_height task = height -> size (ranked_head_term task) = syntax ->
   Acc template_head_call_lt task).
 { intro height. induction height as [height before_height] using lt_wf_ind.
   intro syntax. induction syntax as [syntax before_syntax] using lt_wf_ind.
   intros task same_height same_syntax. constructor.
   intros child [less_height|[equal_height less_syntax]].
   - exact (before_height (ranked_head_height child) ltac:(lia)
       (size (ranked_head_term child)) child eq_refl eq_refl).
   - exact (before_syntax (size (ranked_head_term child)) ltac:(lia)
       child ltac:(lia) eq_refl). }
 intro task. exact (ranked _ _ task eq_refl eq_refl).
Qed.

Definition template_ranked_head_reduct (parent : template_ranked_head) u
 (step : C.whred1 Σ Γ parent.(ranked_head_term) u) : template_ranked_head :=
 {| ranked_head_term := u; ranked_head_height := Nat.pred parent.(ranked_head_height);
    ranked_head_bound := (proj1 (template_head_height_step _ _ _ _ step parent.(ranked_head_bound))) |}.

Lemma template_ranked_head_reduct_smaller parent u step :
 template_head_call_lt (template_ranked_head_reduct parent u step) parent.
Proof.
 left. exact (proj2 (template_head_height_step _ _ _ _ step parent.(ranked_head_bound))).
Qed.

Definition template_ranked_head_subterm (parent : template_ranked_head) t F
 (source : parent.(ranked_head_term) = F t)
 (lift_step : forall x y, C.whred1 Σ Γ x y -> C.whred1 Σ Γ (F x) (F y)) : template_ranked_head.
Proof.
 refine {| ranked_head_term := t; ranked_head_height := parent.(ranked_head_height) |}.
 apply (template_head_height_forced_subterm _ _ _ _ lift_step).
 rw -source. exact parent.(ranked_head_bound).
Defined.

Definition template_ranked_invariant_subterm (parent : template_ranked_head) t P F
 (source : parent.(ranked_head_term) = F t) (invariant : P t)
 (preserve : forall x y, P x -> C.whred1 Σ Γ x y -> P y)
 (lift_step : forall x y, P x -> C.whred1 Σ Γ x y -> C.whred1 Σ Γ (F x) (F y)) : template_ranked_head.
Proof.
 refine {| ranked_head_term := t; ranked_head_height := parent.(ranked_head_height) |}.
 apply (template_head_height_invariant_subterm _ _ _ _ _ invariant preserve lift_step).
 rw -source. exact parent.(ranked_head_bound).
Defined.

Lemma template_ranked_invariant_subterm_smaller parent t P F source invariant preserve lift_step
 (smaller : size t < size parent.(ranked_head_term)) :
 template_head_call_lt (template_ranked_invariant_subterm parent t P F source invariant preserve lift_step) parent.
Proof. right. exact (conj eq_refl smaller). Qed.

Lemma template_ranked_head_subterm_smaller parent t F source lift_step
 (smaller : size t < size parent.(ranked_head_term)) :
 template_head_call_lt (template_ranked_head_subterm parent t F source lift_step) parent.
Proof. right. exact (conj eq_refl smaller). Qed.

Definition template_ranked_spine_head (parent : template_ranked_head) h args
 (source : parent.(ranked_head_term) = mkApps h args) : template_ranked_head :=
 template_ranked_head_subterm parent h (fun t => mkApps t args) source
   (fun x y step => template_head_step_mkApps Γ x y args step).

Lemma template_ranked_spine_head_smaller parent h args source (nonempty : args <> []) :
 template_head_call_lt (template_ranked_spine_head parent h args source) parent.
Proof.
 apply template_ranked_head_subterm_smaller.
 rw source size_mkApps. destruct args; [contradiction|]. cbn. lia.
Qed.

Definition template_ranked_projection_scrutinee (parent : template_ranked_head) p u params s c
 (source : parent.(ranked_head_term) = tProj p u params s c) : template_ranked_head :=
 template_ranked_head_subterm parent c (fun t => tProj p u params s t) source
   (fun x y step => C.dn_step_proj Σ Γ p u params s x y step).

Lemma template_ranked_projection_scrutinee_smaller parent p u params s c source :
 template_head_call_lt (template_ranked_projection_scrutinee parent p u params s c source) parent.
Proof. apply template_ranked_head_subterm_smaller. rw source. cbn. lia. Qed.

(** Logical normalization supplies the initial height; the running evaluator
    never reads the certificate or this rank. *)
Definition template_ranked_nonproof_head (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : C.DeepNormalizationIn Σ) t A s
 (typed : typing Σ Γ t A) (sorted : typing Σ Γ A (tSort s))
 (nonproof : Sort.is_sprop s = false) :
 {task : template_ranked_head & task.(ranked_head_term) = t}.
Proof.
 destruct (@C.deep_type_normalization_in cf Σ hNorm Γ t A s typed sorted) as [nA [n normal]].
 destruct (certified_deep_normal_head normal nonproof) as [endpoint [red stopped]].
 exists {| ranked_head_term := t; ranked_head_height := template_red_length red;
   ranked_head_bound := template_normal_trace_bounds_reductions wfΣ hInj hNorm _ red stopped |}.
 reflexivity.
Defined.
End Calls.

Arguments ranked_head_term {cf Σ Γ} _.
Arguments ranked_head_height {cf Σ Γ} _.
Arguments ranked_head_bound {cf Σ Γ} _.

Import PCUICCertifiedHeadComputation PCUICCertifiedNormalComputation.
Import PCUICComputationalNormalCertification.

Section TypedCalls.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma template_head_step_preserves_typing {Γ t u A}
 (typed : typing Σ Γ t A) (step : C.whred1 Σ Γ t u) : typing Σ Γ u A.
Proof.
 pose proof (computed := certified_head_derivation_computation wfΣ hNorm hInj
   (certified_type_computation wfΣ hNorm hInj hComparison) _ step A typed).
 exact (ComputationalCertification.computation_step_sound wfΣ hInj computed typed).1.
Qed.

Definition template_ranked_case_scrutinee Γ (parent : template_ranked_head (Σ := Σ) Γ)
 ci p c brs T md id
 (source : parent.(ranked_head_term) = tCase ci p c brs)
 (declared : declared_inductive Σ ci.(ci_ind) md id) (relevant : id.(ind_relevance) = Relevant)
 (typed : typing Σ Γ c T) : template_ranked_head Γ :=
 template_ranked_invariant_subterm Γ parent c (fun t => typing Σ Γ t T)
   (fun t => tCase ci p t brs) source typed
   (fun x y hx step => template_head_step_preserves_typing hx step)
   (fun x y hx step => C.dn_step_case Σ Γ ci p x y brs T md id declared relevant hx step).

Lemma template_ranked_case_scrutinee_smaller Γ parent ci p c brs T md id source declared relevant typed :
 template_head_call_lt Γ
   (template_ranked_case_scrutinee Γ parent ci p c brs T md id source declared relevant typed) parent.
Proof. apply template_ranked_invariant_subterm_smaller. rw source. cbn. lia. Qed.

Definition template_ranked_fix_argument Γ (parent : template_ranked_head (Σ := Σ) Γ)
 ds idx pre (a : app_annot) suffix narg fn Targ
 (source : parent.(ranked_head_term) = mkApps (tFix ds idx) (pre ++ a :: suffix))
 (unfolded : unfold_fix ds idx = Some (narg, fn)) (position : #|pre| = narg)
 (typed : typing Σ Γ a.(aa_arg) Targ) (relevant : is_relevant typing Σ Γ Targ) :
 template_ranked_head (Σ := Σ) Γ.
Proof.
 set (F := fun t => mkApps (tFix ds idx)
   (pre ++ mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) t :: suffix)).
 assert (shape : parent.(ranked_head_term) = F a.(aa_arg)).
 { rw source. unfold F. destruct a. reflexivity. }
 refine (template_ranked_invariant_subterm Γ parent a.(aa_arg) (fun t => typing Σ Γ t Targ)
   F shape typed (fun x y hx step => template_head_step_preserves_typing hx step) _).
 intros x y hx step. unfold F.
 exact (C.dn_fix_arg Σ Γ ds idx pre
   (mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) x)
   suffix y narg fn Targ unfolded position hx relevant step).
Defined.

Lemma template_ranked_fix_argument_smaller Γ parent ds idx pre a suffix narg fn Targ
 source unfolded position typed relevant :
 template_head_call_lt Γ
   (template_ranked_fix_argument Γ parent ds idx pre a suffix narg fn Targ
     source unfolded position typed relevant) parent.
Proof.
 right. split; [reflexivity|].
 change (size a.(aa_arg) < size parent.(ranked_head_term)).
 assert (selected : nth_error (pre ++ a :: suffix) #|pre| = Some a).
 { clear -pre a suffix. induction pre; cbn; auto. }
 pose proof (nth_error_size (annot_size size) selected) as included.
 rw source size_mkApps. unfold annot_size in included |- *. lia.
Qed.
End TypedCalls.

Import TemplateConversionReaderPlan.

Section Queries.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ).

Definition template_type_query_head_task {Γ A s} (query : template_type_query (Σ := Σ) Γ A s) :
 template_ranked_head (Σ := Σ) Γ :=
 {| ranked_head_term := A;
    ranked_head_height := template_red_length (template_query_steps query);
    ranked_head_bound := template_normal_trace_bounds_reductions wfΣ hInj hNorm _
      (template_query_steps query) (template_query_head_normal query) |}.

Lemma template_type_query_reduct_smaller {Γ A s B}
 (query : template_type_query (Σ := Σ) Γ A s) (step : C.whred1 Σ Γ A B) :
 template_head_call_lt Γ
   (template_ranked_head_reduct Γ (template_type_query_head_task query) B step)
   (template_type_query_head_task query).
Proof. apply template_ranked_head_reduct_smaller. Qed.
End Queries.
End TemplateConversionHeadOrder.

(** * [TemplateConversionRank] *)
From MetaRocq.PCUIC.Conversion Require PCUICNormalForms.
From MetaRocq.SafeChecker Require PCUICFixArgumentRelevance.
Module TemplateConversionRank.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** * One rank for the direct checker's recursive calls

    A call is ranked by the normalization certificates it follows: a head
    evaluation by a certified reduction of its term and a certificate of the
    weak-head normal form it reaches, and type and value comparisons by
    their operands' deep certificates. Every call head evaluation makes is
    then ranked by a piece of its caller's certificates. A reduct keeps the rest of the
    reduction, a guard keeps the two type certificates its step or its stuck
    form carries, and a forced subterm keeps the steps its frame lifts.

    A forced subterm's certificate can be as large as its frame's (a
    fixpoint head under its spine is as stuck as the spine), so the rank is
    lexicographic: certificate size first, then the size of the syntax. *)
Import utils.
Import config.
Import PCUICAst PCUICAstUtils PCUICSize PCUICTyping PCUICGlobalEnv.
Import PCUICNormalForms PCUICNormalCertificate PCUICNormalSound.
Import PCUICCumulativitySpec PCUICAnnotatedCumulTyping.
Import PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICNormalComplete PCUICComputationalNormalSound.
Import PCUICCertifiedComparisonOrder PCUICFixArgumentRelevance TemplateConversionHeadOrder.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

(** A spine is its head or an application, so it is no other node. *)
Lemma mkApps_shape f args : (mkApps f args = f) + (isApp (mkApps f args) = true).
Proof.
  induction args as [|a args ih] in f |- *; [now left|right].
  cbn [mkApps]. destruct (ih (mkApp a f)) as [same|app]; [now rw same|exact app].
Qed.

Ltac spine_absurd :=
  match goal with
  | h : ?t = mkApps ?f ?args |- _ =>
    let copy := fresh in pose proof h as copy;
    destruct (mkApps_shape f args) as [same|app];
    [rw same in copy; discriminate copy|rw -copy in app; cbn in app; discriminate app]
  | h : mkApps ?f ?args = ?t |- _ =>
    let copy := fresh in pose proof h as copy;
    destruct (mkApps_shape f args) as [same|app];
    [rw same in copy; discriminate copy|rw copy in app; cbn in app; discriminate app]
  end.

Section Rank.
Context {cf : checker_flags} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).

Lemma certified_derivation_size_positive j (cert : C.certified_derivation Σ j) :
  0 < certified_derivation_size j cert.
Proof. destruct cert; cbn; lia. Qed.

Lemma size_red_refl Γ t : csize (C.dn_red_refl Σ Γ t) = 1.
Proof. reflexivity. Qed.
Lemma size_red_step Γ t u v (step : C.whred1 Σ Γ t u) (rest : C.whred Σ Γ u v) :
  csize (C.dn_red_step Σ Γ t u v step rest) = S (csize step + csize rest).
Proof. reflexivity. Qed.
Lemma size_whnf_ne Γ t (neutral : C.whne Σ Γ t) : csize (C.dn_whnf_ne Σ Γ t neutral) = S (csize neutral).
Proof. reflexivity. Qed.
Lemma size_step_case Γ ci p c c' brs T md id declared relevant typed (inner : C.whred1 Σ Γ c c') :
  csize (C.dn_step_case Σ Γ ci p c c' brs T md id declared relevant typed inner) = S (csize inner).
Proof. reflexivity. Qed.
Lemma size_whne_case Γ ci p c brs T md id declared relevant typed (inner : C.whne Σ Γ c) :
  csize (C.dn_whne_case Σ Γ ci p c brs T md id declared relevant typed inner) = S (csize inner).
Proof. reflexivity. Qed.
Lemma size_iota_irrel Γ ci p c brs d nl nr hl hr agree :
  csize (C.dn_iota_irrel Σ Γ ci p c brs d nl nr hl hr agree) = S (csize hl + csize hr).
Proof. reflexivity. Qed.
Lemma size_whne_case_irrel Γ ci p c brs d nl nr hl hr disagree :
  csize (C.dn_whne_case_irrel Σ Γ ci p c brs d nl nr hl hr disagree) = S (csize hl + csize hr).
Proof. reflexivity. Qed.

(** A head evaluation: a certified reduction of [t] to a certified weak-head
    normal form. *)
Record template_head_task Γ t : Type := {
  head_task_end : term;
  head_task_red : C.whred Σ Γ t head_task_end;
  head_task_stop : C.whnf Σ Γ head_task_end }.
Arguments head_task_end {Γ t} _.
Arguments head_task_red {Γ t} _.
Arguments head_task_stop {Γ t} _.

Definition template_head_task_size {Γ t} (h : template_head_task Γ t) : nat :=
  csize h.(head_task_red) + csize h.(head_task_stop).

(** A comparison of two types at one sort, by their deep certificates. *)
Record template_type_task Γ A B s : Type := {
  type_task_left_form : normal_form;
  type_task_right_form : normal_form;
  type_task_left : C.deep_type Σ Γ A type_task_left_form s;
  type_task_right : C.deep_type Σ Γ B type_task_right_form s }.
Arguments type_task_left_form {Γ A B s} _.
Arguments type_task_right_form {Γ A B s} _.
Arguments type_task_left {Γ A B s} _.
Arguments type_task_right {Γ A B s} _.

Definition template_type_task_size {Γ A B s} (h : template_type_task Γ A B s) : nat :=
  csize h.(type_task_left) + csize h.(type_task_right).

(** Value comparison retains the normalizations of both subjects. Their
    type forms need not be syntactically the same: the comparison rules
    transport typing after accepting the preceding dependent components. *)
Record template_value_task Γ t u A s : Type := {
  value_task_left_form : normal_form;
  value_task_right_form : normal_form;
  value_task_left_type_form : normal_form;
  value_task_right_type_form : normal_form;
  value_task_left : C.deep_normal Σ Γ t value_task_left_form A value_task_left_type_form s;
  value_task_right : C.deep_normal Σ Γ u value_task_right_form A value_task_right_type_form s }.
Arguments value_task_left {Γ t u A s} _.
Arguments value_task_right {Γ t u A s} _.

Definition template_value_task_size {Γ t u A s} (h : template_value_task Γ t u A s) : nat :=
  csize h.(value_task_left) + csize h.(value_task_right).

Inductive template_task : Type :=
| task_head Γ t (h : template_head_task Γ t)
| task_types Γ A B s (h : template_type_task Γ A B s)
| task_values Γ t u A s (h : template_value_task Γ t u A s).

Definition template_task_certificate (x : template_task) : nat :=
  match x with
  | task_head _ _ h => template_head_task_size h
  | task_types _ _ _ _ h => template_type_task_size h
  | task_values _ _ _ _ _ h => template_value_task_size h
  end.

Definition template_task_syntax (x : template_task) : nat :=
  match x with
  | task_head _ t _ => size t
  | task_types _ A B _ _ => size A + size B
  | task_values _ t u A _ _ => size A + size t + size u
  end.

Definition template_task_lt (child parent : template_task) : Prop :=
  template_task_certificate child < template_task_certificate parent \/
  (template_task_certificate child = template_task_certificate parent /\
   template_task_syntax child < template_task_syntax parent).

Theorem template_task_lt_well_founded : well_founded template_task_lt.
Proof.
  assert (ranked : forall certificate syntax task,
    template_task_certificate task = certificate -> template_task_syntax task = syntax ->
    Acc template_task_lt task).
  { intro certificate. induction certificate as [certificate before_certificate] using lt_wf_ind.
    intro syntax. induction syntax as [syntax before_syntax] using lt_wf_ind.
    intros task same_certificate same_syntax. constructor.
    intros child [less|[equal less]].
    - exact (before_certificate (template_task_certificate child) ltac:(lia)
        (template_task_syntax child) child eq_refl eq_refl).
    - exact (before_syntax (template_task_syntax child) ltac:(lia) child ltac:(lia) eq_refl). }
  intro task. exact (ranked _ _ task eq_refl eq_refl).
Qed.

Lemma template_task_lt_certificate child parent :
  template_task_certificate child < template_task_certificate parent ->
  template_task_lt child parent.
Proof. now left. Qed.

(** ** Reducts and guards *)

Local Lemma guard_in_step a b r w : a + b < S (S (a + b) + r) + w.
Proof. lia. Qed.
Local Lemma guard_at_stop a b r : 0 < r -> a + b < r + S (S (a + b)).
Proof. lia. Qed.

(** Evaluation continues with the reduct, ranked by the rest of the
    reduction. *)
Lemma template_head_reduct_smaller Γ t u w (step : C.whred1 Σ Γ t u)
  (rest : C.whred Σ Γ u w) (stop : C.whnf Σ Γ w) :
  template_task_lt
    (task_head Γ u {| head_task_end := w; head_task_red := rest; head_task_stop := stop |})
    (task_head Γ t {| head_task_end := w;
      head_task_red := C.dn_red_step Σ Γ t u w step rest; head_task_stop := stop |}).
Proof.
  left. unfold template_task_certificate, template_task_syntax, template_head_task_size, template_type_task_size; cbn [head_task_red head_task_stop head_task_end type_task_left type_task_right]. rw size_red_step.
  pose proof (certified_derivation_size_positive _ step). lia.
Qed.

(** The guard of an irrelevant singleton match compares the two types whose
    certificates the step carries. *)
Lemma template_step_guard_smaller Γ ci p c brs (d : C.irrelevant_case_data Σ Γ ci p c brs)
  nl nr hl hr agree w (rest : C.whred Σ Γ (C.ic_reduct d) w) (stop : C.whnf Σ Γ w) :
  template_task_lt
    (task_types (C.ic_context d) (C.ic_left d) (C.ic_right d) d.(C.ic_sort)
      {| type_task_left := hl; type_task_right := hr |})
    (task_head Γ (tCase ci p c brs) {| head_task_end := w;
      head_task_red := C.dn_red_step Σ Γ _ _ w (C.dn_iota_irrel Σ Γ ci p c brs d nl nr hl hr agree) rest;
      head_task_stop := stop |}).
Proof.
  left. unfold template_task_certificate, template_task_syntax, template_head_task_size, template_type_task_size; cbn [head_task_red head_task_stop head_task_end type_task_left type_task_right]. rw size_red_step size_iota_irrel. apply guard_in_step.
Qed.

(** The same comparison decides that the match is stuck. *)
Lemma template_stuck_guard_smaller Γ ci p c brs (d : C.irrelevant_case_data Σ Γ ci p c brs)
  nl nr hl hr disagree (red : C.whred Σ Γ (tCase ci p c brs) (tCase ci p c brs)) :
  template_task_lt
    (task_types (C.ic_context d) (C.ic_left d) (C.ic_right d) d.(C.ic_sort)
      {| type_task_left := hl; type_task_right := hr |})
    (task_head Γ (tCase ci p c brs) {| head_task_end := tCase ci p c brs; head_task_red := red;
      head_task_stop := C.dn_whnf_ne Σ Γ _ (C.dn_whne_case_irrel Σ Γ ci p c brs d nl nr hl hr disagree) |}).
Proof.
  left. unfold template_task_certificate, template_task_syntax, template_head_task_size, template_type_task_size; cbn [head_task_red head_task_stop head_task_end type_task_left type_task_right]. rw size_whnf_ne size_whne_case_irrel.
  apply guard_at_stop. apply certified_derivation_size_positive.
Qed.

(** ** Head queries made by type comparison

    Type comparison first exposes its operands. Keep the head trace already
    stored by [dn_type_red]; asking normalization for a new trace would lose
    the size bound needed by the joint induction. *)
Definition template_retained_type_head_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_red_type Γ A _ _ => fun cert =>
      ∑ head : template_head_task Γ A, template_head_task_size head < csize cert
  | C.nj_type Γ A _ _ => fun cert =>
      ∑ head : template_head_task Γ A, template_head_task_size head < csize cert
  | _ => fun _ => unit
  end cert.

Lemma template_retained_type_head j (cert : C.certified_derivation Σ j) :
  template_retained_type_head_statement j cert.
Proof.
  induction cert; cbn [template_retained_type_head_statement] in *; try exact tt.
  - exists {| head_task_end := A'; head_task_red := cert1; head_task_stop := cert2 |}.
    unfold template_head_task_size. cbn [head_task_red head_task_stop].
    change (csize cert1 + csize cert2 < S (csize cert1 + csize cert2)). lia.
  - destruct IHcert1 as [head smaller]. exists head.
    change (template_head_task_size head < S (csize cert1 + csize cert2)). lia.
Qed.

Corollary template_type_left_head_smaller Γ A B s (parent : template_type_task Γ A B s) :
  ∑ head : template_head_task Γ A,
    template_task_lt (task_head Γ A head) (task_types Γ A B s parent).
Proof.
  destruct (template_retained_type_head _ parent.(type_task_left)) as [head smaller].
  exists head. left. change (template_head_task_size head < template_type_task_size parent).
  unfold template_type_task_size. lia.
Qed.

Corollary template_type_right_head_smaller Γ A B s (parent : template_type_task Γ A B s) :
  ∑ head : template_head_task Γ B,
    template_task_lt (task_head Γ B head) (task_types Γ A B s parent).
Proof.
  destruct (template_retained_type_head _ parent.(type_task_right)) as [head smaller].
  exists head. left. change (template_head_task_size head < template_type_task_size parent).
  unfold template_type_task_size. lia.
Qed.

(** A relevant value normalization stores two head traces: one for its
    type, one for its subject. Both are retained, so neither call needs a
    fresh normalization witness. Proof values are accepted before head
    evaluation and do not require either trace. *)
Definition template_retained_value_heads_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_red_term Γ t _ _ _ => fun cert =>
      ∑ head : template_head_task Γ t, template_head_task_size head < csize cert
  | C.nj_normal Γ t _ A _ s => fun cert => Sort.is_sprop s = false ->
      (∑ head : template_head_task Γ A, template_head_task_size head < csize cert) *
      (∑ head : template_head_task Γ t, template_head_task_size head < csize cert)
  | _ => fun _ => unit
  end cert.

Lemma template_retained_value_heads j (cert : C.certified_derivation Σ j) :
  template_retained_value_heads_statement j cert.
Proof.
  induction cert; cbn [template_retained_value_heads_statement] in *; try exact tt.
  - exists {| head_task_end := t'; head_task_red := cert1; head_task_stop := cert2 |}.
    unfold template_head_task_size. cbn [head_task_red head_task_stop].
    change (csize cert1 + csize cert2 < S (csize cert1 + csize cert2)). lia.
  - intros nonproof.
    destruct (template_retained_type_head _ cert1) as [type_head type_smaller].
    destruct IHcert2 as [term_head term_smaller].
    split; [exists type_head|exists term_head].
    + change (template_head_task_size type_head < S (csize cert1 + csize cert2 + csize cert3)). lia.
    + change (template_head_task_size term_head < S (csize cert1 + csize cert2 + csize cert3)). lia.
  - intros nonproof. discriminate nonproof.
Qed.

Corollary template_value_type_head_smaller Γ t u A s (parent : template_value_task Γ t u A s)
  (nonproof : Sort.is_sprop s = false) :
  ∑ head : template_head_task Γ A,
    template_task_lt (task_head Γ A head) (task_values Γ t u A s parent).
Proof.
  destruct (template_retained_value_heads _ parent.(value_task_left) nonproof)
    as [[head smaller] _].
  exists head. left. change (template_head_task_size head < template_value_task_size parent).
  unfold template_value_task_size. lia.
Qed.

Corollary template_value_left_head_smaller Γ t u A s (parent : template_value_task Γ t u A s)
  (nonproof : Sort.is_sprop s = false) :
  ∑ head : template_head_task Γ t,
    template_task_lt (task_head Γ t head) (task_values Γ t u A s parent).
Proof.
  destruct (template_retained_value_heads _ parent.(value_task_left) nonproof)
    as [_ [head smaller]].
  exists head. left. change (template_head_task_size head < template_value_task_size parent).
  unfold template_value_task_size. lia.
Qed.

Corollary template_value_right_head_smaller Γ t u A s (parent : template_value_task Γ t u A s)
  (nonproof : Sort.is_sprop s = false) :
  ∑ head : template_head_task Γ u,
    template_task_lt (task_head Γ u head) (task_values Γ t u A s parent).
Proof.
  destruct (template_retained_value_heads _ parent.(value_task_right) nonproof)
    as [_ [head smaller]].
  exists head. left. change (template_head_task_size head < template_value_task_size parent).
  unfold template_value_task_size. lia.
Qed.

(** ** Forced subterms

    A frame forces its hole when each of its steps is a step of the hole, or
    happens once the hole is in weak-head normal form, and when its stuck
    forms are stuck because the hole is. *)
Definition template_frame_steps Γ (F : term -> term) (P : term -> Type) : Type :=
  forall x y, P x -> forall step : C.whred1 Σ Γ (F x) y,
    (∑ x' (inner : C.whred1 Σ Γ x x'), (y = F x') * P x' * (csize inner <= csize step)) +
    (∑ stop : C.whnf Σ Γ x, csize stop <= 2).

Definition template_frame_stops Γ (F : term -> term) (P : term -> Type) : Type :=
  forall x, P x -> forall stop : C.whnf Σ Γ (F x), ∑ inner : C.whnf Σ Γ x, csize inner <= csize stop.

Definition template_forced_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_red Γ t w => fun red => forall F P, template_frame_steps Γ F P -> template_frame_stops Γ F P ->
      forall x, P x -> t = F x -> forall stop : C.whnf Σ Γ w,
      ∑ inner : template_head_task Γ x, template_head_task_size inner <= csize red + csize stop
  | _ => fun _ => unit
  end cert.

Lemma template_forced_reduction j (cert : C.certified_derivation Σ j) :
  template_forced_statement j cert.
Proof.
  induction cert; cbn [template_forced_statement] in *; try exact tt.
  - intros F P steps stops x invariant -> stop.
    destruct (stops x invariant stop) as [inner smaller].
    exists {| head_task_end := x; head_task_red := C.dn_red_refl Σ Γ x; head_task_stop := inner |}.
    unfold template_task_certificate, template_task_syntax, template_head_task_size, template_type_task_size; cbn [head_task_red head_task_stop head_task_end type_task_left type_task_right]. rw !size_red_refl. lia.
  - intros F P steps stops x invariant -> stop.
    destruct (steps x u invariant cert1) as [[x' [inner [[-> invariant'] smaller]]]|[inner small]].
    + destruct (IHcert2 F P steps stops x' invariant' eq_refl stop) as [rest bounded].
      exists {| head_task_end := rest.(head_task_end);
        head_task_red := C.dn_red_step Σ Γ x x' _ inner rest.(head_task_red);
        head_task_stop := rest.(head_task_stop) |}.
      unfold template_task_certificate, template_task_syntax, template_head_task_size, template_type_task_size in *; cbn [head_task_red head_task_stop head_task_end type_task_left type_task_right] in *. rw !size_red_step. lia.
    + exists {| head_task_end := x; head_task_red := C.dn_red_refl Σ Γ x; head_task_stop := inner |}.
      unfold template_task_certificate, template_task_syntax, template_head_task_size, template_type_task_size; cbn [head_task_red head_task_stop head_task_end type_task_left type_task_right]. rw !size_red_refl !size_red_step.
      pose proof (certified_derivation_size_positive _ cert1).
      pose proof (certified_derivation_size_positive _ cert2).
      pose proof (certified_derivation_size_positive _ stop). lia.
Qed.

Theorem template_forced_subterm_smaller Γ F P x (steps : template_frame_steps Γ F P)
  (stops : template_frame_stops Γ F P) (invariant : P x) (syntax : size x < size (F x))
  (parent : template_head_task Γ (F x)) :
  ∑ inner : template_head_task Γ x, template_task_lt (task_head Γ x inner) (task_head Γ (F x) parent).
Proof.
  destruct parent as [w red stop].
  destruct (template_forced_reduction _ red F P steps stops x invariant eq_refl stop) as [inner bounded].
  exists inner.
  destruct (Nat.lt_ge_cases (template_head_task_size inner) (csize red + csize stop)) as [less|more].
  - left. exact less.
  - right. split; [|exact syntax].
    change (template_head_task_size inner = csize red + csize stop)%nat. lia.
Qed.

(** *** The scrutinee of a relevant match *)

Lemma template_same_inductive (wfΣ : wf Σ) {ind md id md' id'}
  (declared : declared_inductive Σ ind md id) (declared' : declared_inductive Σ ind md' id') :
  id' = id.
Proof.
  pose proof (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared) as first.
  pose proof (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared') as second.
  now destruct (declared_inductive_inj first second).
Qed.

Lemma template_irrelevant_case_relevant (wfΣ : wf Σ) {Γ ci p c brs md id}
  (declared : declared_inductive Σ ci.(ci_ind) md id) (relevant : id.(ind_relevance) = Relevant)
  (d : C.irrelevant_case_data Σ Γ ci p c brs) : False.
Proof.
  pose proof (template_same_inductive wfΣ declared d.(C.ic_declared)) as same.
  pose proof d.(C.ic_relevance) as irrelevant. rw same relevant in irrelevant. discriminate.
Qed.

Section CaseFrame.
Context (wfΣ : wf Σ) {Γ : context} {ci : case_info} {p : predicate term} {brs : list (branch term)}
  {md : mutual_inductive_body} {id : one_inductive_body}
  (declared : declared_inductive Σ ci.(ci_ind) md id) (relevant : id.(ind_relevance) = Relevant).

Lemma template_case_frame_steps : template_frame_steps Γ (fun c => tCase ci p c brs) (fun _ => True).
Proof.
  intros x y _ step. depelim step.
  all: try solve [exfalso; spine_absurd].
  - right. exists (C.dn_whnf_construct Σ Γ _ k u args). change (1 <= 2)%nat. lia.
  - exfalso. exact (template_irrelevant_case_relevant wfΣ declared relevant d).
  - left. match goal with inner : C.certified_derivation Σ (C.nj_step _ _ ?x') |- _ =>
      exists x', inner end.
    split; [split; [reflexivity|exact I]|]. rw size_step_case. lia.
Qed.

Lemma template_case_frame_stops : template_frame_stops Γ (fun c => tCase ci p c brs) (fun _ => True).
Proof.
  intros x _ stop. depelim stop.
  all: try solve [exfalso; spine_absurd].
  depelim stop.
  all: try solve [exfalso; spine_absurd].
  - exists (C.dn_whnf_ne Σ Γ x stop). rw !size_whnf_ne size_whne_case. lia.
  - exfalso. exact (template_irrelevant_case_relevant wfΣ declared relevant d).
  - exfalso. pose proof (template_same_inductive wfΣ declared d) as same. subst. congruence.
Qed.
End CaseFrame.

Corollary template_case_scrutinee_smaller (wfΣ : wf Σ) {Γ ci p c brs md id}
  (declared : declared_inductive Σ ci.(ci_ind) md id) (relevant : id.(ind_relevance) = Relevant)
  (parent : template_head_task Γ (tCase ci p c brs)) :
  ∑ inner : template_head_task Γ c,
    template_task_lt (task_head Γ c inner) (task_head Γ (tCase ci p c brs) parent).
Proof.
  apply (template_forced_subterm_smaller Γ (fun c => tCase ci p c brs) (fun _ => True) c
    (template_case_frame_steps wfΣ declared relevant) (template_case_frame_stops wfΣ declared relevant) I).
  cbn. lia.
Qed.

(** *** The scrutinee of a projection *)

Lemma size_step_proj Γ p u pars s c c' (inner : C.whred1 Σ Γ c c') :
  csize (C.dn_step_proj Σ Γ p u pars s c c' inner) = S (csize inner).
Proof. reflexivity. Qed.
Lemma size_whne_proj Γ p u pars s c (inner : C.whne Σ Γ c) :
  csize (C.dn_whne_proj Σ Γ p u pars s c inner) = S (csize inner).
Proof. reflexivity. Qed.

Lemma template_projection_frame_steps Γ p u pars s :
  template_frame_steps Γ (fun c => tProj p u pars s c) (fun _ => True).
Proof.
  intros x y _ step. depelim step.
  all: try solve [exfalso; spine_absurd].
  - right. exists (C.dn_whnf_cofix_app Σ Γ mfix idx args). change (1 <= 2)%nat. lia.
  - right. exists (C.dn_whnf_construct Σ Γ _ 0 u' args). change (1 <= 2)%nat. lia.
  - left. match goal with inner : C.certified_derivation Σ (C.nj_step _ _ ?x') |- _ =>
      exists x', inner end.
    split; [split; [reflexivity|exact I]|]. rw size_step_proj. lia.
Qed.

Lemma template_projection_frame_stops Γ p u pars s :
  template_frame_stops Γ (fun c => tProj p u pars s c) (fun _ => True).
Proof.
  intros x _ stop. depelim stop.
  all: try solve [exfalso; spine_absurd].
  depelim stop.
  all: try solve [exfalso; spine_absurd].
  exists (C.dn_whnf_ne Σ Γ x stop). rw !size_whnf_ne size_whne_proj. lia.
Qed.

Corollary template_projection_scrutinee_smaller {Γ p u pars s c}
  (parent : template_head_task Γ (tProj p u pars s c)) :
  ∑ inner : template_head_task Γ c,
    template_task_lt (task_head Γ c inner) (task_head Γ (tProj p u pars s c) parent).
Proof.
  apply (template_forced_subterm_smaller Γ (fun c => tProj p u pars s c) (fun _ => True) c
    (template_projection_frame_steps Γ p u pars s) (template_projection_frame_stops Γ p u pars s) I).
  cbn. lia.
Qed.

(** *** The function of an application

    A fixpoint spine gains an argument when it is applied, and its steps then
    happen in the shorter spine or once the shorter spine is too short to
    reach its recursive argument. *)

Lemma size_step_app Γ na sA sB A B f f' a (inner : C.whred1 Σ Γ f f') :
  csize (C.dn_step_app Σ Γ na sA sB A B f f' a inner) = S (csize inner).
Proof. reflexivity. Qed.
Lemma size_whne_app Γ na sA sB A B f a (inner : C.whne Σ Γ f) nofix :
  csize (C.dn_whne_app Σ Γ na sA sB A B f a inner nofix) = S (csize inner).
Proof. reflexivity. Qed.

Lemma spine_snoc_inv h args na sA sB A B x a (napp : isApp h = false)
  (same : mkApps h args = tApp na sA sB A B x a) :
  ∑ args', (args = args' ++ [mk_app_annot na sA sB A B a]) × (x = mkApps h args').
Proof.
  destruct args as [|b args _] using rev_ind.
  - cbn in same. subst h. discriminate napp.
  - rw mkApps_app in same. cbn in same. unfold mkApp in same. noconf same.
    exists args. split; [|reflexivity]. destruct b; cbn in *; now subst.
Qed.

Lemma template_short_fix_whnf Γ mfix idx args narg fn
  (unfolded : unfold_fix mfix idx = Some (narg, fn)) (short : #|args| <= narg) :
  ∑ stop : C.whnf Σ Γ (mkApps (tFix mfix idx) args), csize stop <= 2.
Proof.
  unshelve eexists (C.dn_whnf_ne Σ Γ _ (C.dn_whne_fix_short Σ Γ mfix idx args narg fn unfolded _)).
  - apply nth_error_None. rw length_map. exact short.
  - change (2 <= 2)%nat. lia.
Qed.

Definition template_application_step_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_step Γ t y => fun step => forall na sA sB A B x a, t = tApp na sA sB A B x a ->
      (∑ x' (inner : C.whred1 Σ Γ x x'), (y = tApp na sA sB A B x' a) * (csize inner <= csize step)) +
      (∑ stop : C.whnf Σ Γ x, csize stop <= 2)
  | _ => fun _ => unit
  end cert.

Lemma template_application_step j (cert : C.certified_derivation Σ j) :
  template_application_step_statement j cert.
Proof.
  destruct cert; cbn [template_application_step_statement]; try exact tt.
  all: intros na0 sA0 sB0 A0 B0 x a0 same; try discriminate same.
  - noconf same. right. exists (C.dn_whnf_lambda Σ Γ na' sA' sB' A' B' b). change (1 <= 2)%nat. lia.
  - destruct (spine_snoc_inv (tFix mfix idx) _ _ _ _ _ _ _ _ eq_refl same) as [args' [-> ->]].
    destruct (Compare_dec.lt_dec narg #|args'|) as [inside|outside].
    + left. exists (mkApps fn args').
      pose proof t as typed. rw mkApps_app in typed. cbn [mkApps mkApp] in typed.
      destruct (inversion_App_parts typed) as [_ [_ [function _]]].
      unshelve eexists (C.dn_fix Σ Γ mfix idx args' narg fn a Targ _ function e _ _ t0 i).
      * unfold is_constructor in *. rw map_app nth_error_app1 in e0; [now rw length_map|exact e0].
      * rw nth_error_app1 in e1; [exact inside|exact e1].
      * split; [now rw mkApps_app|]. change (1 <= 1)%nat. lia.
    + right. apply (template_short_fix_whnf Γ mfix idx args' narg fn e).
      apply nth_error_Some_length in e1. rw length_app in e1. cbn in e1. lia.
  - destruct (spine_snoc_inv (tFix mfix idx) _ _ _ _ _ _ _ _ eq_refl same) as [args' [shape ->]].
    destruct suffix as [|b suffix _] using rev_ind.
    + apply app_inj_tail in shape as [<- _].
      right. apply (template_short_fix_whnf Γ mfix idx pre narg fn e). lia.
    + rw app_comm_cons app_assoc in shape. apply app_inj_tail in shape as [<- ->].
      left. eexists _, (C.dn_fix_arg Σ Γ mfix idx pre a suffix a' narg fn Targ e e0 t i cert).
      split; [|change (S (csize cert) <= S (csize cert))%nat; lia].
      now rw app_comm_cons app_assoc mkApps_app.
  - noconf same. left. exists f', cert. split; [reflexivity|]. change (csize cert <= S (csize cert))%nat. lia.
Qed.

Lemma template_application_frame_steps Γ na sA sB A B a :
  template_frame_steps Γ (fun f => tApp na sA sB A B f a) (fun _ => True).
Proof.
  intros x y _ step.
  destruct (template_application_step _ step na sA sB A B x a eq_refl) as [[x' [inner [same small]]]|done].
  - left. exists x', inner. exact (same, I, small).
  - now right.
Qed.

Definition template_application_stop_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_whne Γ t => fun stuck => forall na sA sB A B x a, t = tApp na sA sB A B x a ->
      ∑ inner : C.whnf Σ Γ x, csize inner <= S (csize stuck)
  | _ => fun _ => unit
  end cert.

Lemma template_application_stuck j (cert : C.certified_derivation Σ j) :
  template_application_stop_statement j cert.
Proof.
  destruct cert; cbn [template_application_stop_statement]; try exact tt.
  all: intros na0 sA0 sB0 A0 B0 x a0 same; try discriminate same.
  - noconf same. exists (C.dn_whnf_ne Σ Γ f cert).
    change (S (csize cert) <= S (S (csize cert)))%nat. lia.
  - destruct (spine_snoc_inv (tFix mfix idx) _ _ _ _ _ _ _ _ eq_refl same) as [args' [-> ->]].
    destruct (template_short_fix_whnf Γ mfix idx args' narg fn e) as [inner small].
    + pose proof e0 as none. apply nth_error_None in none. rw length_map length_app in none. cbn in none. lia.
    + exists inner. change (csize inner <= 2)%nat. exact small.
  - destruct (spine_snoc_inv (tFix mfix idx) _ _ _ _ _ _ _ _ eq_refl same) as [args' [-> ->]].
    destruct (Compare_dec.lt_dec narg #|args'|) as [inside|outside].
    + pose proof e0 as found. rw map_app nth_error_app1 in found; [now rw length_map|].
      exists (C.dn_whnf_ne Σ Γ _ (C.dn_whne_fix_stuck Σ Γ mfix idx args' narg fn a e found cert)).
      change (S (S (csize cert)) <= S (S (csize cert)))%nat. lia.
    + destruct (template_short_fix_whnf Γ mfix idx args' narg fn e) as [inner small]; [lia|].
      exists inner. pose proof (certified_derivation_size_positive _ cert).
      change (csize inner <= S (S (csize cert)))%nat. lia.
  - destruct (spine_snoc_inv (tFix mfix idx) _ _ _ _ _ _ _ _ eq_refl same) as [args' [-> ->]].
    destruct (Compare_dec.lt_dec narg #|args'|) as [inside|outside].
    + pose proof e0 as found. rw nth_error_app1 in found; [exact inside|].
      exists (C.dn_whnf_ne Σ Γ _ (C.dn_whne_fix_irrel Σ Γ mfix idx args' narg fn a Targ e found t i)).
      change (2 <= 2)%nat. lia.
    + destruct (template_short_fix_whnf Γ mfix idx args' narg fn e) as [inner small]; [lia|].
      exists inner. change (csize inner <= 2)%nat. exact small.
Qed.

Definition template_application_whnf_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_whnf Γ t => fun stop => forall na sA sB A B x a, t = tApp na sA sB A B x a ->
      ∑ inner : C.whnf Σ Γ x, csize inner <= csize stop
  | _ => fun _ => unit
  end cert.

Lemma template_application_whnf j (cert : C.certified_derivation Σ j) :
  template_application_whnf_statement j cert.
Proof.
  destruct cert; cbn [template_application_whnf_statement]; try exact tt.
  all: intros na0 sA0 sB0 A0 B0 x a0 same; try discriminate same.
  - subst t. destruct (template_application_stuck _ cert na0 sA0 sB0 A0 B0 x a0 eq_refl) as [inner small].
    exists inner. rw size_whnf_ne. exact small.
  - destruct (spine_snoc_inv (tCoFix mfix idx) _ _ _ _ _ _ _ _ eq_refl same) as [args' [-> ->]].
    exists (C.dn_whnf_cofix_app Σ Γ mfix idx args'). change (1 <= 1)%nat. lia.
Qed.

Lemma template_application_frame_stops Γ na sA sB A B a :
  template_frame_stops Γ (fun f => tApp na sA sB A B f a) (fun _ => True).
Proof. intros x _ stop. exact (template_application_whnf _ stop na sA sB A B x a eq_refl). Qed.

Lemma size_transport_red Γ t t' w (same : t = t') (red : C.whred Σ Γ t w) :
  csize (eq_rect t (fun t => C.whred Σ Γ t w) red t' same) = csize red.
Proof. now destruct same. Qed.

(** The function of an application, and by iteration the head of a spine,
    is ranked by its caller's certificates. *)
Lemma template_spine_head_bound Γ h args (parent : template_head_task Γ (mkApps h args)) :
  ∑ inner : template_head_task Γ h, template_head_task_size inner <= template_head_task_size parent.
Proof.
  revert parent. induction args as [|b args ih] using rev_ind; intro parent.
  - exists parent. apply le_n.
  - destruct parent as [w red stop].
    pose (red' := eq_rect _ (fun t => C.whred Σ Γ t w) red _ (mkApps_app h args [b])).
    destruct (template_forced_reduction _ red' _ (fun _ => True)
      (template_application_frame_steps Γ b.(aa_name) b.(aa_sdom) b.(aa_scod) b.(aa_dom) b.(aa_cod) b.(aa_arg))
      (template_application_frame_stops Γ b.(aa_name) b.(aa_sdom) b.(aa_scod) b.(aa_dom) b.(aa_cod) b.(aa_arg))
      (mkApps h args) I eq_refl stop) as [shorter bounded].
    destruct (ih shorter) as [inner smaller].
    exists inner. unfold template_head_task_size in *. cbn [head_task_red head_task_stop head_task_end] in *.
    pose proof (size_transport_red Γ _ _ w (mkApps_app h args [b]) red) as same.
    fold red' in same. lia.
Qed.

Corollary template_spine_head_smaller Γ h args (nonempty : args <> [])
  (parent : template_head_task Γ (mkApps h args)) :
  ∑ inner : template_head_task Γ h,
    template_task_lt (task_head Γ h inner) (task_head Γ (mkApps h args) parent).
Proof.
  destruct (template_spine_head_bound Γ h args parent) as [inner bounded].
  exists inner.
  destruct (Compare_dec.lt_dec (template_head_task_size inner) (template_head_task_size parent))
    as [less|more].
  - now left.
  - right. split; [cbn [template_task_certificate]; lia|].
    cbn [template_task_syntax]. rw size_mkApps. destruct args; [contradiction|]. cbn. lia.
Qed.
End Rank.

(** *** The recursive argument of a fixpoint

    A relevant recursive argument stays relevant along its reduction, which
    is what keeps the spine from being stuck on an irrelevant argument
    instead. *)
Section FixArgument.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Definition template_relevant_argument Γ x : Type :=
  ∑ T, typing Σ Γ x T * is_relevant typing Σ Γ T.

Lemma template_relevant_not_irrelevant {Γ x T} (relevant : template_relevant_argument Γ x)
  (typed : typing Σ Γ x T) (irrelevant : is_irrelevant typing Σ Γ T) : False.
Proof.
  destruct relevant as [U [typedU [s [sortedU relevantU]]]].
  destruct irrelevant as [s' [sortedT irrelevantT]].
  pose proof (ComputationalSoundness.typing_types_comparison wfΣ typedU typed sortedU) as converted.
  pose proof ((cumul_typing wfΣ _ Conv _ _ _ converted).2) as sortedTs.
  pose proof (sort_relevance_unique wfΣ hInj sortedTs sortedT) as same.
  cbn in *. congruence.
Qed.

Lemma template_relevant_argument_step {Γ x x'} (relevant : template_relevant_argument Γ x)
  (step : C.whred1 Σ Γ x x') : template_relevant_argument Γ x'.
Proof.
  destruct relevant as [T [typed rel]]. exists T. split; [|exact rel].
  exact (template_head_step_preserves_typing wfΣ hInj hNorm hComparison typed step).
Qed.

Context {Γ : context} {mfix : mfixpoint} {idx narg : nat} {fn : term} {pre : list app_annot}
  (unfolded : unfold_fix mfix idx = Some (narg, fn)) (length_pre : #|pre| = narg).

Lemma template_short_spine_whnf : C.whnf Σ Γ (mkApps (tFix mfix idx) pre).
Proof.
  apply C.dn_whnf_ne. apply (C.dn_whne_fix_short Σ Γ mfix idx pre narg fn unfolded).
  apply nth_error_None. rw length_map. lia.
Qed.

Lemma template_fix_spine_inv mfix' idx' args na sA sB A B x
  (same : mkApps (tFix mfix' idx') args = tApp na sA sB A B (mkApps (tFix mfix idx) pre) x) :
  (mfix' = mfix) * (idx' = idx) * (args = pre ++ [mk_app_annot na sA sB A B x]).
Proof.
  destruct (spine_snoc_inv (tFix mfix' idx') _ _ _ _ _ _ _ _ eq_refl same) as [args' [-> heads]].
  destruct (mkApps_eq_inj heads eq_refl eq_refl) as [head ->]. noconf head. now split.
Qed.

Definition template_fix_argument_step_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_step Δ t y => fun step => Δ = Γ -> forall na sA sB A B x,
      t = tApp na sA sB A B (mkApps (tFix mfix idx) pre) x ->
      (∑ x' (inner : C.whred1 Σ Γ x x'),
        (y = tApp na sA sB A B (mkApps (tFix mfix idx) pre) x') * (csize inner <= csize step)) +
      (∑ stop : C.whnf Σ Γ x, csize stop <= 2)
  | _ => fun _ => unit
  end cert.

Lemma template_fix_argument_step j (cert : C.certified_derivation Σ j) :
  template_fix_argument_step_statement j cert.
Proof.
  destruct cert; cbn [template_fix_argument_step_statement]; try exact tt.
  all: intros -> na0 sA0 sB0 A0 B0 x same; try discriminate same.
  - noconf same. exfalso. symmetry in H. spine_absurd.
  - destruct (template_fix_spine_inv _ _ _ _ _ _ _ _ _ same) as [[-> ->] ->].
    pose proof e as same_unfold. rw unfolded in same_unfold. noconf same_unfold.
    pose proof e0 as found. unfold is_constructor in found.
    rw map_app nth_error_app2 in found; [rw length_map; lia|].
    rw length_map -length_pre Nat.sub_diag in found. cbn in found.
    revert found. destruct x; cbn; try discriminate; intros _.
    right. exists (C.dn_whnf_construct Σ Γ _ _ _ _). change (1 <= 2)%nat. lia.
  - destruct (template_fix_spine_inv _ _ _ _ _ _ _ _ _ same) as [[-> ->] shape].
    pose proof e as same_unfold. rw unfolded in same_unfold. noconf same_unfold.
    pose proof (f_equal (@length _) shape) as sizes. rw !length_app in sizes. cbn in sizes.
    destruct suffix; [|cbn in sizes; lia].
    apply app_inj_tail in shape as [-> ->].
    left. exists a', cert. split; [now rw mkApps_app|]. change (csize cert <= S (csize cert))%nat. lia.
  - noconf same. exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj template_short_spine_whnf cert).
Qed.
Definition template_fix_argument_stuck_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_whne Δ t => fun stuck => Δ = Γ -> forall na sA sB A B x, template_relevant_argument Γ x ->
      t = tApp na sA sB A B (mkApps (tFix mfix idx) pre) x ->
      ∑ inner : C.whnf Σ Γ x, csize inner <= S (csize stuck)
  | _ => fun _ => unit
  end cert.

Lemma template_fix_argument_stuck j (cert : C.certified_derivation Σ j) :
  template_fix_argument_stuck_statement j cert.
Proof.
  destruct cert; cbn [template_fix_argument_stuck_statement]; try exact tt.
  all: intros -> na0 sA0 sB0 A0 B0 x relevant same; try discriminate same.
  - noconf same. exfalso. unfold C.isFixApp in e. rw head_mkApps in e. discriminate e.
  - destruct (template_fix_spine_inv _ _ _ _ _ _ _ _ _ same) as [[-> ->] ->].
    exfalso. pose proof e as same_unfold. rw unfolded in same_unfold. noconf same_unfold.
    pose proof e0 as none. apply nth_error_None in none. rw length_map length_app in none. cbn in none. lia.
  - destruct (template_fix_spine_inv _ _ _ _ _ _ _ _ _ same) as [[-> ->] ->].
    pose proof e as same_unfold. rw unfolded in same_unfold. noconf same_unfold.
    pose proof e0 as found. rw map_app nth_error_app2 in found; [rw length_map; lia|].
    rw length_map -length_pre Nat.sub_diag in found. cbn in found. noconf found.
    exists (C.dn_whnf_ne Σ Γ _ cert). change (S (csize cert) <= S (S (csize cert)))%nat. lia.
  - destruct (template_fix_spine_inv _ _ _ _ _ _ _ _ _ same) as [[-> ->] ->].
    exfalso. pose proof e as same_unfold. rw unfolded in same_unfold. noconf same_unfold.
    pose proof e0 as found. rw nth_error_app2 in found; [lia|].
    rw -length_pre Nat.sub_diag in found. cbn in found. noconf found.
    exact (template_relevant_not_irrelevant relevant t i).
Qed.

Definition template_fix_argument_whnf_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_whnf Δ t => fun stop => Δ = Γ -> forall na sA sB A B x, template_relevant_argument Γ x ->
      t = tApp na sA sB A B (mkApps (tFix mfix idx) pre) x ->
      ∑ inner : C.whnf Σ Γ x, csize inner <= csize stop
  | _ => fun _ => unit
  end cert.

Lemma template_fix_argument_whnf j (cert : C.certified_derivation Σ j) :
  template_fix_argument_whnf_statement j cert.
Proof.
  destruct cert; cbn [template_fix_argument_whnf_statement]; try exact tt.
  all: intros -> na0 sA0 sB0 A0 B0 x relevant same; try discriminate same.
  - subst t. destruct (template_fix_argument_stuck _ cert eq_refl na0 sA0 sB0 A0 B0 x relevant eq_refl)
      as [inner small]. exists inner. rw size_whnf_ne. exact small.
  - exfalso. destruct (spine_snoc_inv (tCoFix mfix0 idx0) _ _ _ _ _ _ _ _ eq_refl same) as [args' [_ heads]].
    destruct (mkApps_eq_inj heads eq_refl eq_refl) as [head _]. discriminate head.
Qed.

Lemma template_fix_argument_frame_steps na sA sB A B :
  template_frame_steps (Σ := Σ) Γ (fun x => tApp na sA sB A B (mkApps (tFix mfix idx) pre) x)
    (template_relevant_argument Γ).
Proof.
  intros x y relevant step.
  destruct (template_fix_argument_step _ step eq_refl na sA sB A B x eq_refl)
    as [[x' [inner [same small]]]|done].
  - left. exists x', inner. exact (same, template_relevant_argument_step relevant inner, small).
  - now right.
Qed.

Lemma template_fix_argument_frame_stops na sA sB A B :
  template_frame_stops (Σ := Σ) Γ (fun x => tApp na sA sB A B (mkApps (tFix mfix idx) pre) x)
    (template_relevant_argument Γ).
Proof.
  intros x relevant stop. exact (template_fix_argument_whnf _ stop eq_refl na sA sB A B x relevant eq_refl).
Qed.
End FixArgument.

Section Transport.
Context {cf : checker_flags} {Σ : global_env_ext}.

Definition template_head_task_transport {Γ t t'} (same : t = t') (task : template_head_task (Σ := Σ) Γ t) :
  template_head_task (Σ := Σ) Γ t' :=
  eq_rect t (template_head_task Γ) task t' same.

Lemma template_head_task_transport_size {Γ t t'} (same : t = t') task :
  template_head_task_size (template_head_task_transport (Γ := Γ) same task) = template_head_task_size task.
Proof. now destruct same. Qed.
End Transport.

(** The evaluator reduces the recursive argument of a fixpoint spine once it
    knows the argument is relevant. *)
Corollary template_fix_argument_smaller {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
  {Γ mfix idx narg fn pre suffix} (b : app_annot)
  (unfolded : unfold_fix mfix idx = Some (narg, fn)) (length_pre : #|pre| = narg)
  (relevant : template_relevant_argument (Σ := Σ) Γ b.(aa_arg))
  (parent : template_head_task (Σ := Σ) Γ (mkApps (tFix mfix idx) (pre ++ b :: suffix))) :
  ∑ inner : template_head_task Γ b.(aa_arg),
    template_task_lt (task_head Γ b.(aa_arg) inner) (task_head Γ _ parent).
Proof.
  pose (whole := template_head_task_transport
    (eq_trans (f_equal (mkApps (tFix mfix idx)) (app_assoc pre [b] suffix))
      (mkApps_app (tFix mfix idx) (pre ++ [b]) suffix)) parent).
  destruct (template_spine_head_bound Γ _ suffix whole) as [spine bounded].
  pose (spine' := template_head_task_transport (mkApps_app (tFix mfix idx) pre [b]) spine).
  destruct spine' as [w red stop] eqn:spine_shape.
  destruct (template_forced_reduction _ red _ _
    (template_fix_argument_frame_steps wfΣ hInj hNorm hComparison unfolded length_pre
      b.(aa_name) b.(aa_sdom) b.(aa_scod) b.(aa_dom) b.(aa_cod))
    (template_fix_argument_frame_stops wfΣ hInj unfolded length_pre
      b.(aa_name) b.(aa_sdom) b.(aa_scod) b.(aa_dom) b.(aa_cod))
    b.(aa_arg) relevant eq_refl stop) as [inner smaller].
  exists inner.
  assert (chain : template_head_task_size inner <= template_head_task_size parent).
  { pose proof (template_head_task_transport_size (Γ := Γ) (mkApps_app (tFix mfix idx) pre [b]) spine) as same1.
    fold spine' in same1.
    pose proof (template_head_task_transport_size (Γ := Γ)
      (eq_trans (f_equal (mkApps (tFix mfix idx)) (app_assoc pre [b] suffix))
        (mkApps_app (tFix mfix idx) (pre ++ [b]) suffix)) parent) as same2.
    fold whole in same2.
    assert (shape : template_head_task_size spine' = (certified_derivation_size _ red + certified_derivation_size _ stop)%nat) by (rw spine_shape; reflexivity).
    change (pre ++ [b] ++ suffix) with (pre ++ b :: suffix) in same2. lia. }
  destruct (Compare_dec.lt_dec (template_head_task_size inner) (template_head_task_size parent))
    as [less|more].
  - now left.
  - right. split; [cbn [template_task_certificate]; lia|].
    cbn [template_task_syntax]. rw size_mkApps list_size_app. cbn.
    destruct b; unfold annot_size; cbn. lia.
Qed.

Arguments head_task_end {cf Σ Γ t} _.
Arguments head_task_red {cf Σ Γ t} _.
Arguments head_task_stop {cf Σ Γ t} _.
Arguments type_task_left_form {cf Σ Γ A B s} _.
Arguments type_task_right_form {cf Σ Γ A B s} _.
Arguments type_task_left {cf Σ Γ A B s} _.
Arguments type_task_right {cf Σ Γ A B s} _.
Arguments value_task_left {cf Σ Γ t u A s} _.
Arguments value_task_right {cf Σ Γ t u A s} _.

(** Removing a forced reduction prefix retains the caller's actual tail.
    In particular it does not select a fresh normalization certificate for
    the partially evaluated application or fixpoint spine. *)
Section Prefixes.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Definition template_head_prefix_statement j (prefix : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_red Γ t u => fun prefix => forall parent : template_head_task (Σ := Σ) Γ t,
      ∑ residual : template_head_task (Σ := Σ) Γ u,
        (residual.(head_task_end) = parent.(head_task_end)) *
        (template_head_task_size residual <= template_head_task_size parent) *
        (0 < template_red_length prefix ->
          template_head_task_size residual < template_head_task_size parent)
  | _ => fun _ => unit
  end prefix.

Lemma template_head_after_prefix j (prefix : C.certified_derivation Σ j) :
  template_head_prefix_statement j prefix.
Proof.
  induction prefix; cbn [template_head_prefix_statement] in *; try exact tt.
  - intro parent. exists parent. split; [split; [reflexivity|lia]|].
    intro positive. change (0 < 0) in positive. lia.
  - intros [w red stopped]. unfold C.whred in red. depelim red.
    + exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj stopped prefix1).
    + pose proof (same := PCUICNormalComplete.weak_head_step_unique wfΣ _ _ _ _ prefix1 red1).
      subst u0.
      destruct (IHprefix2 {| head_task_end := w; head_task_red := red2;
        head_task_stop := stopped |}) as [residual [[endpoint bounded] strict]].
      assert (smaller : template_head_task_size residual <
        template_head_task_size {| head_task_end := w;
          head_task_red := C.dn_red_step Σ Γ t u w red1 red2; head_task_stop := stopped |}).
      { change (template_head_task_size residual <= csize red2 + csize stopped) in bounded.
        change (template_head_task_size residual < S (csize red1 + csize red2) + csize stopped).
        lia. }
      exists residual. split; [split; [exact endpoint|lia]|]. intros positive. exact smaller.
Qed.

Corollary template_head_after_nonempty_prefix Γ t u (prefix : C.whred Σ Γ t u)
  (nonempty : 0 < template_red_length prefix) (parent : template_head_task (Σ := Σ) Γ t) :
  ∑ residual : template_head_task (Σ := Σ) Γ u,
    (residual.(head_task_end) = parent.(head_task_end)) *
    template_task_lt (task_head Γ u residual) (task_head Γ t parent).
Proof.
  destruct (template_head_after_prefix _ prefix parent) as [residual [[endpoint bounded] smaller]].
  exists residual. split; [exact endpoint|]. left. exact (smaller nonempty).
Qed.
End Prefixes.

Section EndpointOrder.
Context {cf : checker_flags} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).

Lemma template_task_lt_trans (child middle parent : template_task (Σ := Σ)) :
  template_task_lt child middle -> template_task_lt middle parent -> template_task_lt child parent.
Proof.
  unfold template_task_lt. intros [first|[first syntax1]] [second|[second syntax2]].
  all: first [left; lia|right; split; lia].
Qed.

(** Rechecking the endpoint of a smaller head task is smaller too. A
    nonempty reduction strictly decreases the certificate component; a
    reflexive reduction leaves the original task unchanged. *)
Lemma template_head_endpoint_smaller Γ t (inner : template_head_task (Σ := Σ) Γ t)
  (parent : template_task (Σ := Σ))
  (smaller : template_task_lt (task_head Γ t inner) parent) :
  template_task_lt
    (task_head Γ inner.(head_task_end)
      {| head_task_end := inner.(head_task_end);
         head_task_red := C.dn_red_refl Σ Γ inner.(head_task_end);
         head_task_stop := inner.(head_task_stop) |}) parent.
Proof.
  destruct inner as [w red stop]. unfold C.whred in red. depelim red; [exact smaller|].
  destruct smaller as [less|[same syntax]]; left.
  - change (1 + csize stop < template_task_certificate parent).
    change (S (csize red1 + csize red2) + csize stop < template_task_certificate parent) in less.
    pose proof (certified_derivation_size_positive _ red1).
    pose proof (certified_derivation_size_positive _ red2). lia.
  - change (1 + csize stop < template_task_certificate parent).
    change ((S (csize red1 + csize red2) + csize stop)%nat = template_task_certificate parent) in same.
    pose proof (certified_derivation_size_positive _ red1).
    pose proof (certified_derivation_size_positive _ red2). lia.
Qed.
End EndpointOrder.

Section NonemptyHeads.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ).
Lemma template_head_task_reduces Γ t u (step : C.whred1 Σ Γ t u)
  (task : template_head_task (Σ := Σ) Γ t) :
  0 < template_red_length task.(head_task_red).
Proof.
  destruct task as [w red stop]. unfold C.whred in red. depelim red.
  - exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj stop step).
  - change (0 < S (template_red_length red2)). lia.
Qed.
End NonemptyHeads.
End TemplateConversionRank.

(** * [TemplateConversionCongruenceProgress] *)
Module TemplateConversionCongruenceProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Eventual weak-head agreement through evaluation contexts. *)
Import utils.
Import BasicAst Universes.

Import TemplateConversion TemplateConversionFoundations.TemplateConversionInference TemplateConversionSimulations.TemplateConversionApplication TemplateConversionFoundations.TemplateConversionHeadReduction TemplateMetadataCompleteness.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Congruence.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Local Abbreviation head := (template_whnf declarations universes).

Definition template_head_eventually_equal Γ t u : Type :=
 eventually (fun fuel => head fuel Γ t = head fuel Γ u).

(** Include application spines because erasure flattens nested applications.
    Agreement of bare heads alone does not account for that flattening. *)
Definition template_spine_eventually_equal Γ t u : Type :=
 forall args, template_head_eventually_equal Γ (Ast.mkApps t args) (Ast.mkApps u args).

Lemma template_head_eventually_equal_refl Γ t : template_head_eventually_equal Γ t t.
Proof. exists 0. reflexivity. Qed.

Lemma template_head_eventually_equal_sym Γ t u :
 template_head_eventually_equal Γ t u -> template_head_eventually_equal Γ u t.
Proof. intros [bound same]. exists bound. intros fuel enough. symmetry. exact (same fuel enough). Qed.

Lemma template_head_eventually_equal_trans Γ t u v :
 template_head_eventually_equal Γ t u -> template_head_eventually_equal Γ u v ->
 template_head_eventually_equal Γ t v.
Proof.
 intros left right. destruct (eventually_pair _ _ left right) as [bound same].
 exists bound. intros fuel enough. destruct (same fuel enough) as [first second]. congruence.
Qed.

Lemma template_head_eventually_equal_value Γ t u value :
 eventually (fun fuel => head fuel Γ t = Some value) ->
 eventually (fun fuel => head fuel Γ u = Some value) ->
 template_head_eventually_equal Γ t u.
Proof.
 intros left right. destruct (eventually_pair _ _ left right) as [bound same].
 exists bound. intros fuel enough. destruct (same fuel enough) as [first second]. congruence.
Qed.

Lemma template_head_eventually_equal_progress Γ t u value :
 template_head_eventually_equal Γ t u ->
 eventually (fun fuel => head fuel Γ u = Some value) ->
 eventually (fun fuel => head fuel Γ t = Some value).
Proof.
 intros equal ready. destruct (eventually_pair _ _ equal ready) as [bound same].
 exists bound. intros fuel enough. destruct (same fuel enough) as [first second]. congruence.
Qed.

Lemma template_head_eventually_equal_application Γ f g args :
 template_head_eventually_equal Γ f g ->
 template_head_eventually_equal Γ (Ast.tApp f args) (Ast.tApp g args).
Proof.
 intros [bound same]. exists (S bound). intros [|fuel] enough; [lia|].
 rw !template_whnf_application_next (same fuel ltac:(lia)). reflexivity.
Qed.

(** A normalized head may itself contain an application prefix. Exposing
    its atom separately lets the enclosing flattened application use the
    same dispatch as the normalized spine. All bounds are uniform; no fuel
    monotonicity of the untyped evaluator is assumed. *)
Lemma template_flat_application_progress Γ source h prefix args value
 (source_atom : Ast.isApp source = false) (head_atom : Ast.isApp h = false)
 (nonempty : args <> []) :
 eventually (fun fuel => head fuel Γ source = Some (Ast.mkApps h prefix)) ->
 eventually (fun fuel => head fuel Γ h = Some h) ->
 eventually (fun fuel => head fuel Γ (Ast.mkApps h (prefix ++ args)) = Some value) ->
 eventually (fun fuel => head fuel Γ (Ast.mkApps source args) = Some value).
Proof.
 intros source_ready atom_ready continued.
 destruct (eventually_pair _ _ source_ready (eventually_pair _ _ atom_ready continued))
   as [bound complete].
 exists (S bound). intros [|fuel] enough; [lia|].
 destruct (complete fuel ltac:(lia)) as [source_done [atom_done _]].
 pose proof (next := (complete (S fuel) ltac:(lia)).2.2).
 destruct args as [|a args]; [exfalso; apply nonempty; reflexivity|].
 replace (Ast.mkApps source (a :: args)) with (Ast.tApp source (a :: args))
   by (destruct source; reflexivity || discriminate source_atom).
 assert (target_application : Ast.mkApps h (prefix ++ a :: args) =
   Ast.tApp h (prefix ++ a :: args)).
 { destruct prefix; destruct h; try reflexivity; discriminate head_atom. }
 rw target_application template_whnf_application_next atom_done in next.
 rw (AstUtils.atom_decompose_app h ltac:(now rw head_atom)) in next.
 cbn [app] in next.
 rw template_whnf_application_next source_done.
 rw (AstUtils.decompose_app_mkApps h prefix ltac:(now rw head_atom)). exact next.
Qed.

Lemma template_atom_spine_eventually_equal Γ t u :
 Ast.isApp t = false -> Ast.isApp u = false ->
 template_head_eventually_equal Γ t u -> template_spine_eventually_equal Γ t u.
Proof.
 intros atom_t atom_u same [|arg args]; [exact same|].
 replace (Ast.mkApps t (arg :: args)) with (Ast.tApp t (arg :: args))
   by (destruct t; reflexivity || discriminate atom_t).
 replace (Ast.mkApps u (arg :: args)) with (Ast.tApp u (arg :: args))
   by (destruct u; reflexivity || discriminate atom_u).
 exact (template_head_eventually_equal_application Γ t u _ same).
Qed.

Lemma template_spine_eventually_equal_application Γ f g args :
 template_spine_eventually_equal Γ f g ->
 template_spine_eventually_equal Γ (Ast.mkApps f args) (Ast.mkApps g args).
Proof.
 intros same suffix. rw !AstUtils.mkApps_app. exact (same (args ++ suffix)).
Qed.

Lemma template_head_eventually_equal_projection Γ pr t u :
 template_head_eventually_equal Γ t u ->
 template_spine_eventually_equal Γ (Ast.tProj pr t) (Ast.tProj pr u).
Proof.
 intro same. apply template_atom_spine_eventually_equal; try reflexivity.
 destruct same as [bound same]. exists (S bound). intros [|fuel] enough; [lia|].
 rw !template_whnf_projection_next (same fuel ltac:(lia)). reflexivity.
Qed.

Lemma template_head_eventually_equal_relevant_case Γ ci p t u brs md id :
 template_inductive declarations ci.(ci_ind) = Some (md, id) ->
 id.(Ast.Env.ind_relevance) = Relevant ->
 template_head_eventually_equal Γ t u ->
 template_spine_eventually_equal Γ (Ast.tCase ci p t brs) (Ast.tCase ci p u brs).
Proof.
 intros declared relevant same. apply template_atom_spine_eventually_equal; try reflexivity.
 destruct same as [bound same]. exists (S bound). intros [|fuel] enough; [lia|].
 rw !template_whnf_case_next /template_case_step declared relevant (same fuel ltac:(lia)). reflexivity.
Qed.

(** Every frame describes an actual evaluator context. A case frame carries
    relevance metadata: singleton guards also inspect the original scrutinee,
    so agreement of its weak-head evaluations does not suffice there. *)
Inductive template_head_frame : Type :=
| template_application_frame (args : list Ast.term)
| template_projection_frame (pr : projection)
| template_relevant_case_frame ci (p : Ast.predicate Ast.term) (brs : list (Ast.branch Ast.term)) md id
    (declared : template_inductive declarations ci.(ci_ind) = Some (md, id))
    (relevant : id.(Ast.Env.ind_relevance) = Relevant).

Definition template_head_frame_apply frame t : Ast.term :=
 match frame with
 | template_application_frame args => Ast.mkApps t args
 | template_projection_frame pr => Ast.tProj pr t
 | template_relevant_case_frame ci p brs _ _ _ _ => Ast.tCase ci p t brs
 end.

Lemma template_spine_eventually_equal_frame Γ frame t u :
 template_spine_eventually_equal Γ t u ->
 template_spine_eventually_equal Γ (template_head_frame_apply frame t) (template_head_frame_apply frame u).
Proof.
 intro same. destruct frame; cbn [template_head_frame_apply].
 - exact (template_spine_eventually_equal_application Γ t u args same).
 - exact (template_head_eventually_equal_projection Γ pr t u (same [])).
 - exact (template_head_eventually_equal_relevant_case Γ ci p t u brs md id declared relevant (same [])).
Qed.

Definition template_head_frame_inspects frame : Prop :=
 match frame with template_application_frame _ => False | _ => True end.

Lemma template_head_eventually_equal_frame Γ frame t u :
 template_head_frame_inspects frame ->
 template_head_eventually_equal Γ t u ->
 template_spine_eventually_equal Γ (template_head_frame_apply frame t) (template_head_frame_apply frame u).
Proof.
 destruct frame; cbn [template_head_frame_inspects template_head_frame_apply].
 - contradiction.
 - intros _ same. exact (template_head_eventually_equal_projection Γ pr t u same).
 - intros _ same.
   exact (template_head_eventually_equal_relevant_case Γ ci p t u brs md id declared relevant same).
Qed.

Fixpoint template_head_context_apply (frames : list template_head_frame) t : Ast.term :=
 match frames with
 | [] => t
 | frame :: frames => template_head_context_apply frames (template_head_frame_apply frame t)
 end.

Theorem template_spine_eventually_equal_context Γ frames t u :
 template_spine_eventually_equal Γ t u ->
 template_spine_eventually_equal Γ (template_head_context_apply frames t) (template_head_context_apply frames u).
Proof.
 induction frames as [|frame frames ih] in t, u |- *; [exact (fun same => same)|].
 intro same. apply ih. exact (template_spine_eventually_equal_frame Γ frame t u same).
Qed.

Corollary template_head_context_progress Γ frames t u value :
 template_spine_eventually_equal Γ t u ->
 eventually (fun fuel => head fuel Γ (template_head_context_apply frames u) = Some value) ->
 eventually (fun fuel => head fuel Γ (template_head_context_apply frames t) = Some value).
Proof.
 intro same. exact (template_head_eventually_equal_progress Γ _ _ value
   (template_spine_eventually_equal_context Γ frames t u same [])).
Qed.

(** The innermost projection or relevant case evaluates its child directly.
    Outer frames may include arbitrary flattened application spines. *)
Corollary template_head_inspecting_context_progress Γ frame frames t u value :
 template_head_frame_inspects frame ->
 template_head_eventually_equal Γ t u ->
 eventually (fun fuel => head fuel Γ (template_head_context_apply (frame :: frames) u) = Some value) ->
 eventually (fun fuel => head fuel Γ (template_head_context_apply (frame :: frames) t) = Some value).
Proof.
 intros inspected same. exact (template_head_context_progress Γ frames _ _ value
   (template_head_eventually_equal_frame Γ frame t u inspected same)).
Qed.
End Congruence.

Import config.
Import PCUICAst PCUICTyping.
Import PCUICToTemplate.
Import TemplateConversionFoundations.TemplateConversionContexts.

Section SourceContractions.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).

(** A retained primitive reduction trace and its endpoint's head bound suffice
    beneath every inspecting frame, without a global type-head hypothesis. *)
Theorem template_head_contractions_context_progress {Γ t u}
 (steps : template_head_contractions Σ Γ t u) frame frames endpoint value :
 template_head_frame_inspects declarations frame ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans u) = Some endpoint) ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (template_head_context_apply declarations (frame :: frames) (trans u)) = Some value) ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (template_head_context_apply declarations (frame :: frames) (trans t)) = Some value).
Proof.
 intros inspected ready.
 apply (template_head_inspecting_context_progress declarations universes (trans_local Γ)
   frame frames (trans t) (trans u) value inspected).
 apply (template_head_eventually_equal_value declarations universes (trans_local Γ) _ _ endpoint);
   [|exact ready].
 exact (template_head_contractions_eventually wfΣ translated universes steps endpoint ready).
Qed.
End SourceContractions.
End TemplateConversionCongruenceProgress.

(** * [TemplateConversionFixProgress] *)
Module TemplateConversionFixProgress.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Plans for fixpoint dispatch, which reads the recursive binder's declared relevance. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICWfUniverses.
Import PCUICNormalCertificate PCUICNormalInjectivity.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionSimulations.TemplateConversionApplication TemplateConversionHeadProgress TemplateConversionVerdicts.TemplateConversionReaderProgress TemplateConversionReaderPlan TemplateConversionCongruenceProgress TemplateMetadataCompleteness.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

(** The evaluator reads a recursive argument's relevance from the fixpoint's
    declared type, so these plans contain no queries: the relevance agrees
    with the argument's sort by [template_fix_relevance_typed]. *)
Section FiniteReaders.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 {declarations : Ast.Env.global_declarations} (universes : template_universe_comparison).

Theorem template_fix_irrelevant_finite_plan Γ ds idx args T narg body a Targ
 (typed : typing Σ Γ (mkApps (tFix ds idx) args) T)
 (unfolded : unfold_fix ds idx = Some (narg, body))
 (selected : nth_error args narg = Some a)
 (argument : typing Σ Γ a.(aa_arg) Targ) (irrelevant : is_irrelevant typing Σ Γ Targ) :
 {queries : list (template_packed_query (Σ := Σ)) &
   template_queries_complete declarations universes queries ->
   eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
     (trans (mkApps (tFix ds idx) args)) = Some (trans (mkApps (tFix ds idx) args)))}.
Proof.
 exists []. intros _.
 exact (template_typed_irrelevant_fix_progress wfΣ hInj universes Γ ds idx args T narg body a Targ
   typed unfolded selected argument irrelevant).
Qed.

Theorem template_fix_stuck_finite_plan Γ ds idx args T narg body a Targ
 (typed : typing Σ Γ (mkApps (tFix ds idx) args) T)
 (unfolded : unfold_fix ds idx = Some (narg, body))
 (selected : nth_error args narg = Some a)
 (argument : typing Σ Γ a.(aa_arg) Targ) (neutral : C.whne Σ Γ a.(aa_arg)) :
 {queries : list (template_packed_query (Σ := Σ)) &
   template_queries_complete declarations universes queries ->
   eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
     (trans a.(aa_arg)) = Some (trans a.(aa_arg))) ->
   eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
     (trans (mkApps (tFix ds idx) args)) = Some (trans (mkApps (tFix ds idx) args)))}.
Proof.
 exists []. intros _ exposed.
 destruct (annotated_typing_boundary (wfΣ := wfΣ) argument) as [s sorted].
 pose proof (relevance := template_fix_relevance_typed wfΣ hInj typed unfolded selected argument sorted).
 destruct (relevance_of_sort s) eqn:declared.
 - exact (template_stuck_fix_eventually universes Γ ds idx args narg body a
     unfolded selected neutral relevance exposed).
 - exact (template_irrelevant_fix_eventually universes Γ ds idx args narg body a
     unfolded selected relevance).
Qed.
End FiniteReaders.

Section RawArguments.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).

Local Lemma recursive_argument_parts {X} (pre : list X) arg suffix :
 nth_error (pre ++ arg :: suffix) #|pre| = Some arg /\
 firstn #|pre| (pre ++ arg :: suffix) = pre /\
 skipn (S #|pre|) (pre ++ arg :: suffix) = suffix.
Proof.
 induction pre as [|x pre ih]; cbn; [auto|]. destruct ih as [selected [prefix tail]].
 repeat split; congruence.
Qed.

Lemma template_recursive_argument_step_equal fuel Γ ds idx body pre arg arg' suffix
 (unfolded : template_unfold false ds idx = Some (#|pre|, body))
 (relevance : template_fix_relevance ds idx = Some Relevant)
 (same : template_whnf declarations universes fuel Γ arg = template_whnf declarations universes fuel Γ arg') :
 template_application_step (template_whnf declarations universes fuel)
   Γ (Ast.tFix ds idx) (pre ++ arg :: suffix) =
 template_application_step (template_whnf declarations universes fuel)
   Γ (Ast.tFix ds idx) (pre ++ arg' :: suffix).
Proof.
 destruct (recursive_argument_parts pre arg suffix) as [selected [prefix tail]].
 destruct (recursive_argument_parts pre arg' suffix) as [selected' [prefix' tail']].
 unfold template_application_step. rw unfolded selected selected' relevance
   same prefix prefix' tail tail'. reflexivity.
Qed.

Lemma template_whnf_fix_arguments_next fuel Γ ds idx pre arg suffix :
 template_whnf declarations universes (S (S fuel)) Γ
   (Ast.mkApps (Ast.tFix ds idx) (pre ++ arg :: suffix)) =
 template_application_step (template_whnf declarations universes (S fuel))
   Γ (Ast.tFix ds idx) (pre ++ arg :: suffix).
Proof. destruct pre; reflexivity. Qed.
End RawArguments.

Section ArgumentCongruence.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 {declarations : Ast.Env.global_declarations} (universes : template_universe_comparison).

(** Replacing a relevant recursive argument by one with the same head result
    does not change the fixpoint's evaluation. *)
Lemma template_fix_argument_eventually_equal Γ ds idx pre a suffix a' body T Targ
 (typed : typing Σ Γ (mkApps (tFix ds idx) (pre ++ a :: suffix)) T)
 (unfolded : unfold_fix ds idx = Some (#|pre|, body))
 (left : typing Σ Γ a.(aa_arg) Targ) (relevant : is_relevant typing Σ Γ Targ) :
 template_head_eventually_equal declarations universes (trans_local Γ) (trans a.(aa_arg)) (trans a') ->
 template_head_eventually_equal declarations universes (trans_local Γ)
   (trans (mkApps (tFix ds idx) (pre ++ a :: suffix)))
   (trans (mkApps (tFix ds idx) (pre ++ template_replace_argument a a' :: suffix))).
Proof.
 intros [bound same].
 assert (selected : nth_error (pre ++ a :: suffix) #|pre| = Some a).
 { clear. induction pre; cbn; auto. }
 pose proof (relevance := template_typed_fix_relevance wfΣ hInj typed unfolded selected left relevant).
 exists (S (S bound)). intros [|[|fuel]] enough; try lia.
 pose proof (same' := same (S fuel) ltac:(lia)).
 rw !trans_mkApps !map_app.
 change (template_whnf declarations universes (S (S fuel)) (trans_local Γ)
   (Ast.mkApps (Ast.tFix (map template_erased_definition ds) idx)
     (map (fun a => trans a.(aa_arg)) pre ++ trans a.(aa_arg) :: map (fun a => trans a.(aa_arg)) suffix)) =
   template_whnf declarations universes (S (S fuel)) (trans_local Γ)
   (Ast.mkApps (Ast.tFix (map template_erased_definition ds) idx)
     (map (fun a => trans a.(aa_arg)) pre ++ trans a' :: map (fun a => trans a.(aa_arg)) suffix))).
 rw !template_whnf_fix_arguments_next.
 refine (template_recursive_argument_step_equal declarations universes (S fuel) (trans_local Γ)
   _ idx (trans body) _ _ _ _ _ relevance same').
 now rw trans_unfold_fix unfolded /= length_map.
Qed.

Theorem template_fix_argument_finite_plan Γ ds idx pre a suffix a' body T Targ
 (typed : typing Σ Γ (mkApps (tFix ds idx) (pre ++ a :: suffix)) T)
 (unfolded : unfold_fix ds idx = Some (#|pre|, body))
 (left : typing Σ Γ a.(aa_arg) Targ) (relevant : is_relevant typing Σ Γ Targ) :
 {queries : list (template_packed_query (Σ := Σ)) &
   template_queries_complete declarations universes queries ->
   template_head_eventually_equal declarations universes (trans_local Γ) (trans a.(aa_arg)) (trans a') ->
   template_head_eventually_equal declarations universes (trans_local Γ)
     (trans (mkApps (tFix ds idx) (pre ++ a :: suffix)))
     (trans (mkApps (tFix ds idx) (pre ++ template_replace_argument a a' :: suffix)))}.
Proof.
 exists []. intros _.
 exact (template_fix_argument_eventually_equal Γ ds idx pre a suffix a' body T Targ
   typed unfolded left relevant).
Qed.
End ArgumentCongruence.
End TemplateConversionFixProgress.

(** * [TemplateConversionReaderOrder] *)
From MetaRocq.PCUIC.Conversion Require PCUICNormalFormEquality PCUICNormalRenaming.
From MetaRocq.SafeChecker Require PCUICNormalizationCertificateTypes.
Module TemplateConversionReaderOrder.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Normal-form bounds for types produced by the direct Template reader. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICGlobalEnv PCUICWfUniverses PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique.
Import PCUICNormalForms PCUICNormalFormEquality PCUICNormalRenaming PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComparisonInduction.

Import PCUICNormalizationCertificateTypes PCUICNormalizationCompleteness TemplateConversionReaderPlan.
Export PCUICCertifiedComparisonOrder.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

(** Comparison preserves form size even when universe expressions differ. *)
Lemma normal_form_eqb_size phi n m :
  normal_form_eqb phi n m = true -> nf_size n = nf_size m.
Proof.
  induction n in m |- *; destruct m; cbn [normal_form_eqb nf_size];
    try discriminate; intro equal.
  all: repeat match goal with
    | H : andb _ _ = true |- _ => apply andb_prop in H; destruct H
    end.
  all: repeat match goal with
    | IH : forall m, normal_form_eqb ?phi ?n m = true -> nf_size ?n = nf_size m,
      H : normal_form_eqb ?phi ?n ?m = true |- _ => specialize (IH m H)
    end.
  all: lia.
Qed.

Lemma application_inferred_cache_smaller phi r sa sb nf nA nB narg nT :
  normal_form_eqb phi nT (nfProd r sa sb nA nB) = true ->
  nf_size nT < nf_size (nfApp r sa sb nf nA nB narg).
Proof.
  intro agrees. rw (normal_form_eqb_size _ _ _ agrees).
  pose proof (nf_size_pos nf). pose proof (nf_size_pos narg).
  cbn [nf_size]. lia.
Qed.

Lemma spine_inferred_cache_smaller phi r sa sb nA nB narg nargs nT :
  normal_form_eqb phi nT (nfProd r sa sb nA nB) = true ->
  nf_size nT < nf_size (nfCons (nfArg r sa sb nA nB narg) nargs).
Proof.
  intro agrees. rw (normal_form_eqb_size _ _ _ agrees).
  pose proof (nf_size_pos narg). pose proof (nf_size_pos nargs).
  cbn [nf_size]. lia.
Qed.

Lemma projection_inferred_cache_smaller phi i p u params s nc nT :
  normal_form_eqb phi nT (nfInd i u params) = true ->
  nf_size nT < nf_size (nfProj p u params s nc).
Proof.
  intro agrees. rw (normal_form_eqb_size _ _ _ agrees).
  pose proof (nf_size_pos nc). cbn [nf_size]. lia.
Qed.

Section CacheMeasures.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hInj : Property1 Σ) (hComparison : DeclarativeComparisonInjectivity Σ).

(** This is a decrease for the fresh certified cache itself, rather than an
    assumption about which certificate the normalization oracle chooses. *)
Lemma certified_application_cache_decreases Γ f T na sa sb A B nf nA nB narg
    (domain : TypingCertificates.deep_type Σ Γ A nA sa)
    (codomain : TypingCertificates.deep_type Σ (Γ ,, vass na sa A) B nB sb) :
  typing Σ Γ f T -> typing Σ Γ f (tProd na sa sb A B) ->
  {nT : normal_form &
    (TypingCertificates.deep_type Σ Γ T nT (Sort.sort_of_product sa sb) *
    (nf_size nT < nf_size (nfApp na.(binder_relevance) sa sb nf nA nB narg)))%type}.
Proof.
  intros inferred annotated.
  destruct (certified_inferred_product_cache wfΣ hNorm hInj hComparison
    Γ f T na sa sb A B nA nB domain codomain inferred annotated) as [nT [cache agrees]].
  exists nT. split; [exact cache|].
  exact (application_inferred_cache_smaller _ _ _ _ _ _ _ _ _ agrees).
Defined.

End CacheMeasures.

Section InferredQueries.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).

(** The reader's principal type may differ from an assigned type. Every
    query for it has the same normal-form size, regardless of the chosen
    certificate or the number of head reductions. *)
Lemma template_inferred_query_form Γ t T A nA s r
 (inferred : typing Σ Γ t T) (assigned : typing Σ Γ t A)
 (cache : C.deep_type Σ Γ A nA s)
 (query : template_type_query (Σ := Σ) Γ T r) :
 nf_size (query_form query) = nf_size nA.
Proof.
 apply (normal_form_eqb_size Σ).
 exact (certified_type_chain_agreement wfΣ hNorm hInj hComparison
   Γ T A (typing_unique wfΣ Γ t T A inferred assigned)
   _ _ _ _ (template_query_certificate query) cache).
Qed.

(** For a neutral application, reading the function's inferred type descends
    in form size even when its type differs from the stored product. *)
Lemma template_application_query_decreases Γ f T na sa sb A B nf nA nB narg r
 (domain : C.deep_type Σ Γ A nA sa)
 (codomain : C.deep_type Σ (Γ ,, vass na sa A) B nB sb)
 (inferred : typing Σ Γ f T) (assigned : typing Σ Γ f (tProd na sa sb A B))
 (query : template_type_query (Σ := Σ) Γ T r) :
 nf_size (query_form query) < nf_size (nfApp na.(binder_relevance) sa sb nf nA nB narg).
Proof.
 destruct (certified_application_cache_decreases wfΣ hNorm hInj hComparison Γ f T na sa sb A B nf nA nB narg
   domain codomain inferred assigned) as [nT [normal lower]].
 rw (template_inferred_query_form Γ f T T nT _ r inferred inferred normal query).
 exact lower.
Qed.

Lemma template_projection_query_decreases Γ c T p u params sr nu nparams s nc r
 (cache : C.deep_type Σ Γ (tInd p.(proj_ind) u params) (nfInd p.(proj_ind) nu nparams) sr)
 (inferred : typing Σ Γ c T) (assigned : typing Σ Γ c (tInd p.(proj_ind) u params))
 (query : template_type_query (Σ := Σ) Γ T r) :
 nf_size (query_form query) < nf_size (nfProj p nu nparams s nc).
Proof.
 rw (template_inferred_query_form Γ c T _ _ sr r inferred assigned cache query).
 pose proof (nf_size_pos nc). cbn [nf_size]. lia.
Qed.

Lemma template_spine_query_decreases Γ h T a args nA nB narg nargs T' r
 (cert : C.deep_spine Σ Γ h T (a :: args)
   (nfCons (nfArg a.(aa_name).(binder_relevance) a.(aa_sdom) a.(aa_scod) nA nB narg) nargs) T')
 (query : template_type_query (Σ := Σ) Γ T r) :
 nf_size (query_form query) <
   nf_size (nfCons (nfArg a.(aa_name).(binder_relevance) a.(aa_sdom) a.(aa_scod) nA nB narg) nargs).
Proof.
 depelim cert. injection H as -> -> -> ->.
 destruct (certified_inferred_product_cache wfΣ hNorm hInj hComparison
   _ _ _ _ _ _ _ _ _ _ cert1 cert2 t t0) as [incomingForm [normal agrees]].
 rw (template_inferred_query_form Γ h T T incomingForm _ r t t normal query).
 exact (spine_inferred_cache_smaller _ _ _ _ _ _ _ _ _ agrees).
Qed.

(** Selecting a later argument retains its domain certificate too. This
    includes proof arguments: erasure discards their values, not domains. *)
Lemma template_selected_argument_query_decreases Γ h T args nargs T' k a X r
 (spine : C.deep_spine Σ Γ h T args nargs T')
 (selected : nth_error args k = Some a)
 (inferred : typing Σ Γ a.(aa_arg) X)
 (query : template_type_query (Σ := Σ) Γ X r) :
 nf_size (query_form query) < nf_size nargs.
Proof.
 destruct (comparison_spine_selected_normal spine k a selected)
   as [nA [narg [domain [argument [smaller_domain smaller_argument]]]]].
 pose proof (C.normal_derivation_typing Σ _ argument) as assigned.
 rw (template_inferred_query_form Γ a.(aa_arg) X a.(aa_dom) nA a.(aa_sdom) r
   inferred assigned domain query).
 exact smaller_domain.
Qed.
End InferredQueries.

(** Form size controls inference on neutral forms; retained evidence controls
    reduction prefixes at an unchanged form. Certificate padding cannot
    invalidate a strict decrease in the first component. *)
Section QueryOrder.
Context {cf : checker_flags} {Σ : global_env_ext}.

Definition template_query_form_size (query : template_packed_query (Σ := Σ)) : nat :=
 let '(Γ; A; s; data) := query in nf_size (query_form data).
Definition template_query_certificate_size (query : template_packed_query (Σ := Σ)) : nat :=
 let '(Γ; A; s; data) := query in
   comparison_certificate_size (pack_comparison_certificate (template_query_certificate data)).

Definition template_query_lt (child parent : template_packed_query (Σ := Σ)) : Prop :=
 template_query_form_size child < template_query_form_size parent \/
 (template_query_form_size child = template_query_form_size parent /\
  template_query_certificate_size child < template_query_certificate_size parent).

Theorem template_query_lt_well_founded : well_founded template_query_lt.
Proof.
 assert (ranked : forall n m query,
   template_query_form_size query = n ->
   template_query_certificate_size query = m -> Acc template_query_lt query).
 { intro n. induction n as [n before_form] using lt_wf_ind.
   intro m. induction m as [m before_certificate] using lt_wf_ind.
   intros query form certificate. constructor.
   intros child [smaller_form|[same_form smaller_certificate]].
   - exact (before_form (template_query_form_size child) ltac:(lia)
       (template_query_certificate_size child) child eq_refl eq_refl).
   - exact (before_certificate (template_query_certificate_size child) ltac:(lia)
       child ltac:(lia) eq_refl). }
 intro query. exact (ranked _ _ query eq_refl eq_refl).
Qed.

Lemma template_query_form_decreases {Γ A s Δ B r}
 (child : template_type_query (Σ := Σ) Γ A s)
 (parent : template_type_query (Σ := Σ) Δ B r) :
 nf_size (query_form child) < nf_size (query_form parent) ->
 template_query_lt (template_pack_query child) (template_pack_query parent).
Proof. intro smaller. now left. Qed.

Lemma template_query_retained_decreases {Γ A s Δ B r}
 (child : template_type_query (Σ := Σ) Γ A s)
 (parent : template_type_query (Σ := Σ) Δ B r) :
 query_form child = query_form parent ->
 comparison_certificate_lt (pack_comparison_certificate (template_query_certificate child))
   (pack_comparison_certificate (template_query_certificate parent)) ->
 template_query_lt (template_pack_query child) (template_pack_query parent).
Proof. intros same smaller. right. split; [now cbn; rw same|exact smaller]. Qed.
End QueryOrder.

Section ReaderQueryDescent.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).

Lemma template_application_reader_query_lt Γ f a T na sa sb A B nf nA nB narg r s
 (domain : C.deep_type Σ Γ A nA sa)
 (codomain : C.deep_type Σ (Γ ,, vass na sa A) B nB sb)
 (inferred : typing Σ Γ f T) (assigned : typing Σ Γ f (tProd na sa sb A B))
 (child : template_type_query (Σ := Σ) Γ T r)
 (parent : template_type_query (Σ := Σ) Γ (tApp na sa sb A B f a) s)
 (form : query_form parent = nfApp na.(binder_relevance) sa sb nf nA nB narg) :
 template_query_lt (template_pack_query child) (template_pack_query parent).
Proof.
 apply template_query_form_decreases. rw form.
 exact (template_application_query_decreases wfΣ hNorm hInj hComparison
   Γ f T na sa sb A B nf nA nB narg r domain codomain inferred assigned child).
Qed.

Lemma template_projection_reader_query_lt Γ c T p u params sr nu nparams s nc r S
 (cache : C.deep_type Σ Γ (tInd p.(proj_ind) u params) (nfInd p.(proj_ind) nu nparams) sr)
 (inferred : typing Σ Γ c T) (assigned : typing Σ Γ c (tInd p.(proj_ind) u params))
 (child : template_type_query (Σ := Σ) Γ T r)
 (parent : template_type_query (Σ := Σ) Γ (tProj p u params s c) S)
 (form : query_form parent = nfProj p nu nparams s nc) :
 template_query_lt (template_pack_query child) (template_pack_query parent).
Proof.
 apply template_query_form_decreases. rw form.
 exact (template_projection_query_decreases wfΣ hNorm hInj hComparison
   Γ c T p u params sr nu nparams s nc r cache inferred assigned child).
Qed.

Lemma template_fix_argument_reader_query_lt Γ ds idx (decl : def sort term) args nds nargs A k a X r s
 (spine : C.deep_spine Σ Γ (tFix ds idx) decl.(dtype) args nargs A)
 (selected : nth_error args k = Some a)
 (inferred : typing Σ Γ a.(aa_arg) X)
 (child : template_type_query (Σ := Σ) Γ X r)
 (parent : template_type_query (Σ := Σ) Γ (mkApps (tFix ds idx) args) s)
 (form : query_form parent = nfFix idx nds nargs) :
 template_query_lt (template_pack_query child) (template_pack_query parent).
Proof.
 apply template_query_form_decreases. rw form.
 pose proof (template_selected_argument_query_decreases wfΣ hNorm hInj hComparison
   Γ (tFix ds idx) decl.(dtype) args nargs A k a X r spine selected inferred child).
 cbn [nf_size]. lia.
Qed.
End ReaderQueryDescent.
End TemplateConversionReaderOrder.

Export TemplateConversionTypeHeadShape TemplateConversionHeadProgress TemplateConversionLiteralReader TemplateConversionReaderPlan TemplateConversionHeadOrder TemplateConversionRank TemplateConversionCongruenceProgress TemplateConversionFixProgress TemplateConversionReaderOrder.
