(* Distributed under the terms of the MIT license. *)
(** Forward weak-head evaluation with bounds on the actual recursive calls. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
 TemplateConversionContexts TemplateConversionVariables TemplateConversionEnvironment
 TemplateConversionCase TemplateConversionSpine TemplateConversionHeadReduction
 TemplateConversionTypeHeadShape TemplateMetadataCompleteness TemplateConversionApplication.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section RawHeads.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).

Lemma template_application_eventually Γ f args h raw :
 eventually (fun fuel => template_whnf declarations universes fuel Γ f = Some h) ->
 eventually (fun fuel => let '(head, prefix) := AstUtils.decompose_app h in
   template_application_step (template_whnf declarations universes fuel)
     (template_infer declarations universes fuel) (template_sort declarations universes fuel)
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

(** Only the selected argument is inspected by a blocked fixpoint.
    Independent bounds for reading its type, reading the sort and exposing
    its head are combined at the caller. *)
Lemma template_stuck_fix_eventually Γ ds idx args narg body a X s
 (unfolded : unfold_fix ds idx = Some (narg, body))
 (selected : nth_error args narg = Some a) (neutral : C.whne Σ Γ a.(aa_arg)) :
 eventually (fun fuel => template_infer declarations universes fuel (trans_local Γ)
   (trans a.(aa_arg)) = Some (trans X)) ->
 eventually (fun fuel => template_sort declarations universes fuel (trans_local Γ)
   (trans X) = Some s) ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans a.(aa_arg)) = Some (trans a.(aa_arg))) ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans (mkApps (tFix ds idx) args)) = Some (trans (mkApps (tFix ds idx) args))).
Proof.
 intros read sort_read exposed.
 destruct (eventually_pair _ _ read (eventually_pair _ _ sort_read exposed)) as [bound complete].
 exists (S (S bound)). intros [|[|fuel]] enough; try lia.
 destruct (complete (S fuel) ltac:(lia)) as [read_a [read_s head_a]].
 assert (raw_selected : nth_error (map (fun a => trans a.(aa_arg)) args) narg = Some (trans a.(aa_arg))).
 { now rw nth_error_map selected. }
 assert (raw_split := template_spine_selected_split _ _ _ raw_selected).
 pose proof (supported := template_certified_neutral_type_head _ _ neutral).
 rw trans_mkApps.
 destruct args as [|first args]; [destruct narg; discriminate selected|].
 rw template_whnf_application_next.
 change (template_application_step (template_whnf declarations universes (S fuel))
   (template_infer declarations universes (S fuel)) (template_sort declarations universes (S fuel))
   (trans_local Γ) (Ast.tFix (map template_erased_definition ds) idx)
   (map (fun a => trans a.(aa_arg)) (first :: args)) =
   Some (Ast.mkApps (Ast.tFix (map template_erased_definition ds) idx)
     (map (fun a => trans a.(aa_arg)) (first :: args)))).
 unfold template_application_step.
 rw trans_unfold_fix unfolded.
 cbn -[template_infer template_sort template_whnf trans].
 rw raw_selected read_a read_s.
 destruct (Sort.is_sprop s); [reflexivity|]. rw head_a.
 unfold template_supported_type_head in supported.
 destruct (AstUtils.decompose_app (trans a.(aa_arg))) as [h values].
 destruct h; try contradiction; now rw -raw_split.
Qed.

Lemma template_constructor_fix_eventually Γ ds idx args narg body a X s raw
 (unfolded : unfold_fix ds idx = Some (narg, body))
 (selected : nth_error args narg = Some a)
 (constructor : isConstruct_app a.(aa_arg) = true) (nonproof : Sort.is_sprop s = false) :
 eventually (fun fuel => template_infer declarations universes fuel (trans_local Γ)
   (trans a.(aa_arg)) = Some (trans X)) ->
 eventually (fun fuel => template_sort declarations universes fuel (trans_local Γ)
   (trans X) = Some s) ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans (mkApps body args)) = Some raw) ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans (mkApps (tFix ds idx) args)) = Some raw).
Proof.
 intros read sort_read continued.
 assert (shape : ∑ ind k u values, a.(aa_arg) = tConstruct ind k u values).
 { destruct a.(aa_arg); try discriminate constructor. repeat eexists. }
 destruct shape as [ind [k [u [values shape]]]].
 assert (exposed : eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans a.(aa_arg)) = Some (trans a.(aa_arg)))).
 { rw shape. exists 2. intros [|[|fuel]] enough; try lia. apply template_whnf_constructor. }
 destruct (eventually_pair _ _ read (eventually_pair _ _ sort_read
   (eventually_pair _ _ exposed continued))) as [bound complete].
 exists (S (S bound)). intros [|[|fuel]] enough; try lia.
 destruct (complete (S fuel) ltac:(lia)) as [read_a [read_s [head_a next]]].
 assert (raw_selected : nth_error (map (fun a => trans a.(aa_arg)) args) narg = Some (trans a.(aa_arg))).
 { now rw nth_error_map selected. }
 assert (raw_split := template_spine_selected_split _ _ _ raw_selected).
 rw trans_mkApps.
 destruct args as [|first args]; [destruct narg; discriminate selected|].
 rw template_whnf_application_next.
 change (template_application_step (template_whnf declarations universes (S fuel))
   (template_infer declarations universes (S fuel)) (template_sort declarations universes (S fuel))
   (trans_local Γ) (Ast.tFix (map template_erased_definition ds) idx)
   (map (fun a => trans a.(aa_arg)) (first :: args)) = Some raw).
 unfold template_application_step. rw trans_unfold_fix unfolded.
 cbn -[template_infer template_sort template_whnf trans].
 rw raw_selected read_a read_s nonproof head_a.
 rw shape in raw_split |- *. cbn [trans].
 rw (AstUtils.decompose_app_mkApps (Ast.tConstruct ind k u) _ eq_refl) -raw_split.
 now rw -trans_mkApps.
Qed.

(** Proof arguments are skipped. No head-normalization premise for the
    argument is needed or available from proof erasure. *)
Lemma template_irrelevant_fix_eventually Γ ds idx args narg body a X s
 (unfolded : unfold_fix ds idx = Some (narg, body))
 (selected : nth_error args narg = Some a) (proof_sort : Sort.is_sprop s = true) :
 eventually (fun fuel => template_infer declarations universes fuel (trans_local Γ)
   (trans a.(aa_arg)) = Some (trans X)) ->
 eventually (fun fuel => template_sort declarations universes fuel (trans_local Γ)
   (trans X) = Some s) ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans (mkApps (tFix ds idx) args)) = Some (trans (mkApps (tFix ds idx) args))).
Proof.
 intros read sort_read.
 destruct (eventually_pair _ _ read sort_read) as [bound complete].
 exists (S (S bound)). intros [|[|fuel]] enough; try lia.
 destruct (complete (S fuel) ltac:(lia)) as [read_a read_s].
 assert (raw_selected : nth_error (map (fun a => trans a.(aa_arg)) args) narg = Some (trans a.(aa_arg))).
 { now rw nth_error_map selected. }
 rw trans_mkApps.
 destruct args as [|first args]; [destruct narg; discriminate selected|].
 rw template_whnf_application_next.
 change (template_application_step (template_whnf declarations universes (S fuel))
   (template_infer declarations universes (S fuel)) (template_sort declarations universes (S fuel))
   (trans_local Γ) (Ast.tFix (map template_erased_definition ds) idx)
   (map (fun a => trans a.(aa_arg)) (first :: args)) =
   Some (Ast.mkApps (Ast.tFix (map template_erased_definition ds) idx)
     (map (fun a => trans a.(aa_arg)) (first :: args)))).
 unfold template_application_step. rw trans_unfold_fix unfolded.
 cbn -[template_infer template_sort template_whnf trans].
 now rw raw_selected read_a read_s proof_sort.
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

From MetaRocq.PCUIC Require Import PCUICCumulativitySpec.
From MetaRocq.SafeChecker Require Import TemplateConversionReaderProgress.

Section TypedRecursiveHeads.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Hypothesis type_heads : forall Γ A s, typing Σ Γ A (tSort s) ->
 template_type_head_complete Σ declarations universes Γ A s.

Lemma template_typed_constructor_fix_progress Γ ds idx args narg body a Targ raw
 (unfolded : unfold_fix ds idx = Some (narg, body))
 (selected : nth_error args narg = Some a)
 (constructor : isConstruct_app a.(aa_arg) = true)
 (argument : typing Σ Γ a.(aa_arg) Targ) (relevant : is_relevant typing Σ Γ Targ) :
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans (mkApps body args)) = Some raw) ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans (mkApps (tFix ds idx) args)) = Some raw).
Proof.
 intro continued.
 destruct (template_reader_with_sort_progress wfΣ hInj hNorm translated universes type_heads argument)
   as [X [s [[inferred sortedX] [read sort_read]]]].
 destruct relevant as [old_sort [sorted_old relevant]].
 assert (nonproof : Sort.is_sprop s = false).
 { rw -(template_assigned_sort_relevance wfΣ hInj hNorm argument inferred sorted_old sortedX).
   destruct old_sort; try reflexivity. discriminate relevant. }
 exact (template_constructor_fix_eventually universes Γ ds idx args narg body a X s raw
   unfolded selected constructor nonproof read sort_read continued).
Qed.

Lemma template_typed_irrelevant_fix_progress Γ ds idx args narg body a Targ
 (unfolded : unfold_fix ds idx = Some (narg, body))
 (selected : nth_error args narg = Some a)
 (argument : typing Σ Γ a.(aa_arg) Targ) (irrelevant : is_irrelevant typing Σ Γ Targ) :
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans (mkApps (tFix ds idx) args)) = Some (trans (mkApps (tFix ds idx) args))).
Proof.
 destruct (template_reader_with_sort_progress wfΣ hInj hNorm translated universes type_heads argument)
   as [X [s [[inferred sortedX] [read sort_read]]]].
 destruct irrelevant as [old_sort [sorted_old irrelevant]].
 assert (proof_sort : Sort.is_sprop s = true).
 { rw -(template_assigned_sort_relevance wfΣ hInj hNorm argument inferred sorted_old sortedX).
   destruct old_sort; try reflexivity; discriminate irrelevant. }
 exact (template_irrelevant_fix_eventually universes Γ ds idx args narg body a X s
   unfolded selected proof_sort read sort_read).
Qed.
Lemma template_typed_stuck_fix_progress Γ ds idx args narg body a Targ
 (unfolded : unfold_fix ds idx = Some (narg, body))
 (selected : nth_error args narg = Some a)
 (argument : typing Σ Γ a.(aa_arg) Targ) (neutral : C.whne Σ Γ a.(aa_arg)) :
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans a.(aa_arg)) = Some (trans a.(aa_arg))) ->
 eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ)
   (trans (mkApps (tFix ds idx) args)) = Some (trans (mkApps (tFix ds idx) args))).
Proof.
 intro exposed.
 destruct (template_reader_with_sort_progress wfΣ hInj hNorm translated universes type_heads argument)
   as [X [s [[inferred sortedX] [read sort_read]]]].
 exact (template_stuck_fix_eventually universes Γ ds idx args narg body a X s
   unfolded selected neutral read sort_read exposed).
Qed.
End TypedRecursiveHeads.
