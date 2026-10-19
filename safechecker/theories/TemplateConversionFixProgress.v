(* Distributed under the terms of the MIT license. *)
(** Plans for fixpoint dispatch, which reads the recursive binder's declared relevance. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
 PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionContexts
 TemplateConversionTranslation TemplateConversionApplication TemplateConversionHeadProgress
 TemplateConversionReaderProgress TemplateConversionReaderPlan TemplateConversionCongruenceProgress
 TemplateMetadataCompleteness.
From Stdlib Require Import ssreflect ssrbool Lia.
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
