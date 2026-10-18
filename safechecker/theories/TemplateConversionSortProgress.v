(* Distributed under the terms of the MIT license. *)
(** Sort-headed comparisons need weak-head bounds, without recursive comparison. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICWfUniverses PCUICAlphaAdmissible
 PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalRenaming
 PCUICComputationalNormalSound PCUICNormalSound.
From MetaRocq.PCUIC.Conversion Require PCUICNormalComplete.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionContexts
 TemplateConversionTypeHeadShape TemplateConversionReaderPlan TemplateConversionReaderOrder TemplateConversionCorrectness
 TemplateMetadataCompleteness.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations.Prop Require Import DepElim.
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
   (template_sort declarations universes (S fuel))
   (template_infer declarations universes (S fuel))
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
