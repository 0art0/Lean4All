(* Distributed under the terms of the MIT license. *)
(** Forward weak-head evaluation with bounds on the actual recursive calls. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases
 PCUICAnnotatedTypingBoundary PCUICLiftSubst PCUICAlphaAdmissible
 PCUICAnnotatedCumulTyping PCUICSubstitution.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
 TemplateConversionContexts TemplateConversionVariables TemplateConversionEnvironment
 TemplateConversionCase TemplateConversionSpine TemplateConversionHeadReduction
 TemplateConversionTypeHeadShape TemplateMetadataCompleteness TemplateConversionApplication
 TemplateConversionGlobalSoundness TemplateConversionInferenceSoundness
 TemplateConversionInference TemplateConversionTelescope.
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

From MetaRocq.PCUIC Require Import PCUICCumulativitySpec.
From MetaRocq.SafeChecker Require Import TemplateConversionReaderProgress.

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
