(* Distributed under the terms of the MIT license. *)
(** Source preservation for opaque weak-head exposure.  Recursive calls retain
    both their real execution graph and their source conversion invariant. *)
From MetaRocq.Utils Require Import utils PartialFixpoint.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedProjection PCUICAnnotatedSpine PCUICConversionBoundary PCUICWfUniverses PCUICClosedTyp.
From MetaRocq.PCUIC Require Import PCUICBranchInstantiation PCUICGlobalEnv PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSound
  PCUICComputationalNormalSound PCUICNormalCertificate PCUICNormalInjectivity
  PCUICComputationalNormalCertification PCUICDeepNormal.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionTwoContexts TemplateConversionExecution TemplateConversionDeltaFree
  TemplateConversionDeltaFocus TemplateConversionDeltaFocusSoundness
  TemplateConversionSimulations TemplateConversionDeltaHeightSoundness.
From MetaRocq.SafeChecker Require TemplateBetaSpine.
From MetaRocq.Template Require TemplateSyntaxSharing.
From Partial Require Import Util Partial PFix.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Import ListNotations.
Local Open Scope type_scope.
Set Default Goal Selector "!".

From MetaRocq.SafeChecker Require Import TemplateConversionFoundations
  TemplateConversionHeadRanks TemplateConversionPartialProofs TemplateConversionDeltaFreeSoundness.
Import TemplateConversionFoundations.TemplateConversionTranslation.
Import TemplateConversionFoundations.TemplateConversionContexts.
Import TemplateDeltaFreeSource ComputationalSoundness.

Module TemplateDeltaFreeApplications.
Section Source.
Context {pc : PositivityCriterion} {pst : PositivityStable}
 {cf : checker_flags} {gc : GuardChecker}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ).

Lemma projection_cofix_source Γ p u pars s subject A raw_definitions index raw_arguments rarg raw_body
 (typed : Σ ⨾ Γ ⊢ tProj p u pars s subject : A)
 (head : AstUtils.decompose_app (trans subject) =
   (Ast.tCoFix raw_definitions index,raw_arguments))
 (unfolded : template_unfold true raw_definitions index = Some (rarg,raw_body)) :
 result (Σ:=Σ) Γ (tProj p u pars s subject) A
   (Some (Ast.tProj p (Ast.mkApps raw_body raw_arguments))).
Proof.
 destruct (annotated_projection_inversion typed)
   as [md [id [cd [pd [decl [valid [scrutinee rest]]]]]]].
 destruct (TemplateConversionSimulation.template_trans_cofix_spine_inv
   wfΣ hInj hNorm scrutinee ltac:(apply PCUICConversionChain.chain_nil) head)
   as [definitions [arguments [[source definition_erasure] argument_erasure]]].
 subst subject. subst raw_definitions.
 rewrite trans_unfold_cofix in unfolded.
 destruct (unfold_cofix definitions index) as [[source_rarg body]|] eqn:source_unfolded;
   cbn in unfolded; [|discriminate]. injection unfolded as <- <-.
 assert (step : PCUICDeepNormal.whred1 Σ Γ
   (tProj p u pars s (mkApps (tCoFix definitions index) arguments))
   (tProj p u pars s (mkApps body arguments))).
 { eapply PCUICDeepNormal.dn_cofix_proj. exact source_unfolded. }
 destruct (ComputationalCertification.computation_step_sound wfΣ hNorm hInj hHeads step typed)
   as [checked converted].
 apply sq. exists (tProj p u pars s (mkApps body arguments)). split.
 - cbn [trans]. now rewrite trans_mkApps argument_erasure.
 - now split.
Qed.

(** The lemmas suffixed [_generic] are stated for any call invariant [P] whose weak
    head answers preserve the source ([head_call]).  The unsuffixed lemmas are
    their instances at the invariant of the opaque evaluator
    ([TemplateDeltaFreeSource.call_invariant]); the oracle evaluator uses the
    generic statements at its own invariant. *)
Section Calls.
Context (declarations : Ast.Env.global_declarations)
 (P : forall q, template_response q -> Prop)
 (head_call : forall Γ source A answer,
   Σ ⨾ Γ ⊢ source : A -> is_relevant typing Σ Γ A -> answer <> None ->
   TemplateDeltaFreeSource.under P (TemplatePartial.call_whnf (trans_local Γ) (trans source)) answer ->
   TemplateDeltaFreeSource.result (Σ:=Σ) Γ source A answer).
Local Abbreviation invariant := P.

Lemma result_follow_generic Γ source A middle raw
 (relevant : is_relevant typing Σ Γ A)
 (prefix : result (Σ:=Σ) Γ source A (Some middle))
 (execution : under invariant
   (TemplatePartial.call_whnf (trans_local Γ) middle) (Some raw)) :
 result (Σ:=Σ) Γ source A (Some raw).
Proof.
 destruct prefix as [[target [erased [checked converted]]]].
 injection erased as erased. subst middle.
 eapply result_conversion; [exact wfΣ|exact converted|].
 eapply head_call; [exact checked|exact relevant|discriminate|exact execution].
Qed.

Lemma spine_head_source_generic Γ head arguments A raw
 (typed : Σ ⨾ Γ ⊢ mkApps head arguments : A)
 (relevant : is_relevant typing Σ Γ A)
 (execution : under invariant
   (TemplatePartial.call_whnf (trans_local Γ) (trans head)) (Some raw)) :
 result (Σ:=Σ) Γ (mkApps head arguments) A
   (Some (Ast.mkApps raw (map (fun a => trans a.(aa_arg)) arguments))).
Proof.
 destruct (annotated_mkApps_head typed) as [X checked].
 pose proof (head_call Γ head X (Some raw) checked
   (TemplateConversionPartialEndpoint.template_mkApps_head_relevant wfΣ hInj hNorm typed relevant checked)
   ltac:(discriminate) execution) as exposed.
 destruct exposed as [[target [erased [checked' converted]]]].
 injection erased as erased. subst raw.
 pose proof (ComputationalSoundness.mkApps_head_comparison_sound wfΣ Γ head target arguments
   (fun B assigned => conversion_retype wfΣ converted assigned) A typed) as whole.
 apply sq. exists (mkApps target arguments). split.
 - now rewrite trans_mkApps.
 - split; [|exact whole]. exact (snd (conv_typing wfΣ _ _ _ _ whole)).
Qed.

Lemma spine_argument_source_generic Γ head before arg after A raw
 (typed : Σ ⨾ Γ ⊢ mkApps head (before ++ arg :: after) : A)
 (argument_relevant : is_relevant typing Σ Γ arg.(aa_dom))
 (execution : under invariant
   (TemplatePartial.call_whnf (trans_local Γ) (trans arg.(aa_arg))) (Some raw)) :
 result (Σ:=Σ) Γ (mkApps head (before ++ arg :: after)) A
 (Some (Ast.mkApps (trans head)
   (map (fun a => trans a.(aa_arg)) before ++ raw ::
    map (fun a => trans a.(aa_arg)) after))).
Proof.
 assert (selected : nth_error (before ++ arg :: after) (length before) = Some arg).
 { clear. induction before; cbn; auto. }
 destruct (annotated_mkApps_argument typed selected) as [checked sorted].
 pose proof (head_call Γ arg.(aa_arg) arg.(aa_dom) (Some raw) checked argument_relevant ltac:(discriminate) execution) as exposed.
 destruct exposed as [[target [erased [checked' converted]]]].
 injection erased as erased. subst raw.
 pose (replacement := mk_app_annot arg.(aa_name) arg.(aa_sdom) arg.(aa_scod)
   arg.(aa_dom) arg.(aa_cod) target).
 pose proof (ComputationalSoundness.mkApps_argument_comparison_sound wfΣ
   typed (fun B assigned => conversion_retype wfΣ converted assigned)) as whole.
 apply sq. exists (mkApps head (before ++ replacement :: after)). split.
 - rewrite !trans_mkApps !map_app. reflexivity.
 - split; [|exact whole].
   exact (snd (conv_typing wfΣ _ _ _ _ whole)).
Qed.
Lemma result_surface_next Γ source A middle raw
 (prefix : result (Σ:=Σ) Γ source A (Some middle))
 (computed : template_surface_step middle = Some raw) :
 result (Σ:=Σ) Γ source A (Some raw).
Proof.
 destruct prefix as [[target [erased [checked converted]]]].
 injection erased as erased. subst middle.
 eapply result_conversion; [exact wfΣ|exact converted|].
 eapply result_surface_step; [exact wfΣ|exact hNorm|exact hInj|exact checked|exact computed].
Qed.

(** A multi-argument beta step is reached from single beta by surface steps. *)
Lemma result_beta_spine Γ source A args : forall a older body,
 List.map (Ast.subst [] 0) older = older ->
 result (Σ:=Σ) Γ source A (Some (Ast.mkApps (Ast.subst (a :: older) 0 body) args)) ->
 result (Σ:=Σ) Γ source A (Some (TemplateBetaSpine.beta_spine a older body args)).
Proof.
 induction args as [|c args IH]; intros a older body normal prefix.
 - exact prefix.
 - assert (lambda_or_other : (exists na B u, body = Ast.tLambda na B u) \/ (forall na B u, body <> Ast.tLambda na B u)).
   { destruct body as [ | | | | | | na B u | | | | | | | | | | | | | | ];
     first [left; now do 3 eexists|right; intros; discriminate]. }
   destruct lambda_or_other as [[na [B [u ->]]]|other].
   + change (TemplateBetaSpine.beta_spine a older (Ast.tLambda na B u) (c :: args)) with
       (TemplateBetaSpine.beta_spine c (Ast.subst [] 0 a :: older) u args).
     apply IH; [cbn [List.map]; rewrite TemplateBetaSpine.beta_norm_idem normal; reflexivity|].
     eapply result_surface_next; [exact prefix|]. cbn [Ast.mkApps Ast.subst template_surface_step].
     rewrite TemplateSyntaxSharing.shared_subst_exact.
     rewrite (TemplateBetaSpine.beta_subst_subst [c] (a :: older) 0 1 u eq_refl).
     cbn [app List.map]. rewrite normal. reflexivity.
   + rewrite (TemplateBetaSpine.beta_spine_cons_other a older body c args other).
     destruct (Ast.subst (a :: older) 0 body) as [ | | | | | | na B u | | | | | | | | | | | | | | ];
       try exact prefix.
     apply (IH c [] u eq_refl).
     eapply result_surface_next; [exact prefix|]. reflexivity.
Qed.

Lemma lambda_dispatch_generic Γ na sa sb domain codomain body arguments A raw
 (typed : Σ ⨾ Γ ⊢ mkApps (tLambda na sa sb domain codomain body) arguments : A)
 (relevant : is_relevant typing Σ Γ A)
 (execution : under invariant
   (TemplateDeltaFree.application_step declarations (template_universes Σ)
     (trans_local Γ) (trans (tLambda na sa sb domain codomain body))
     (map (fun a => trans a.(aa_arg)) arguments)) (Some raw)) :
 result (Σ:=Σ) Γ (mkApps (tLambda na sa sb domain codomain body) arguments) A (Some raw).
Proof.
 destruct arguments as [|argument arguments].
 - cbn [TemplateDeltaFree.application_step TemplatePartial.p_application_step] in execution.
   depelim execution. apply result_refl. exact typed.
 - cbn [TemplateDeltaFree.application_step TemplatePartial.p_application_step trans map] in execution.
   eapply result_follow_generic; [exact relevant| |exact execution].
   apply (result_beta_spine Γ _ A _ _ [] _ eq_refl).
   eapply result_surface_step; [exact wfΣ|exact hNorm|exact hInj|exact typed|].
   rewrite trans_mkApps. reflexivity.
Qed.

Lemma result_spine_refl Γ head arguments A
 (typed : Σ ⨾ Γ ⊢ mkApps head arguments : A) :
 result (Σ:=Σ) Γ (mkApps head arguments) A
   (Some (Ast.mkApps (trans head) (map (fun a => trans a.(aa_arg)) arguments))).
Proof. rewrite <- trans_mkApps. now apply result_refl. Qed.

Lemma fix_dispatch_generic Γ definitions index arguments A raw
 (typed : Σ ⨾ Γ ⊢ mkApps (tFix definitions index) arguments : A)
 (relevant : is_relevant typing Σ Γ A)
 (execution : under invariant
   (TemplateDeltaFree.application_step declarations (template_universes Σ)
     (trans_local Γ) (trans (tFix definitions index))
     (map (fun a => trans a.(aa_arg)) arguments)) (Some raw)) :
 result (Σ:=Σ) Γ (mkApps (tFix definitions index) arguments) A (Some raw).
Proof.
 cbn [TemplateDeltaFree.application_step TemplatePartial.p_application_step trans] in execution.
 rewrite trans_unfold_fix in execution.
 destruct (unfold_fix definitions index) as [[rarg body]|] eqn:unfolded;
   cbn [option_map fst snd TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
 2: { depelim execution. }
 rewrite nth_error_map in execution.
 destruct (nth_error arguments rarg) as [argument|] eqn:selected;
   cbn [option_map fst snd TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
 2: { depelim execution. exact (result_spine_refl Γ (tFix definitions index) arguments A typed). }
 fold template_erased_definition in execution.
 destruct (template_fix_relevance (map template_erased_definition definitions) index)
   as [[|]|] eqn:relevance;
   cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind] in execution.
 - apply under_bind_inv in execution.
   destruct execution as [answer [argument_execution continuation]].
   destruct answer as [exposed|]; cbn in continuation; [|depelim continuation].
   destruct (annotated_mkApps_argument typed selected) as [checked sorted].
   assert (source_relevance : isSortRel argument.(aa_sdom) Relevant).
   { pose proof (template_fix_relevance_typed wfΣ hInj hNorm typed unfolded selected checked sorted) as relevance'.
     rewrite relevance in relevance'. now injection relevance'. }
   assert (argument_relevant : is_relevant typing Σ Γ argument.(aa_dom)).
   { exists argument.(aa_sdom). split; [exact sorted|constructor; exact source_relevance]. }
   pose proof (head_call Γ argument.(aa_arg) argument.(aa_dom)
     (Some exposed) checked argument_relevant ltac:(discriminate) argument_execution) as prefix.
   destruct prefix as [[target [erased [checked' converted]]]].
   injection erased as erased. subst exposed.
   pose proof (template_spine_selected_split arguments rarg argument selected) as split_arguments.
   pose (replacement := mk_app_annot argument.(aa_name) argument.(aa_sdom) argument.(aa_scod)
      argument.(aa_dom) argument.(aa_cod) target).
   pose (arguments' := firstn rarg arguments ++ replacement :: skipn (S rarg) arguments).
   pose proof (mkApps_argument_comparison_sound wfΣ
     ltac:(rewrite <- split_arguments; exact typed)
     (fun B assigned => conversion_retype wfΣ converted assigned)) as whole.
   rewrite <- split_arguments in whole.
   assert (checked_whole : typing Σ Γ (mkApps (tFix definitions index) arguments') A).
   { exact (snd (conv_typing wfΣ _ _ _ _ whole)). }
   destruct (AstUtils.decompose_app (trans target)) as [head fields] eqn:decomposed.
   assert (raw_arguments : map (fun a => trans a.(aa_arg)) arguments' =
     firstn rarg (map (fun a => trans a.(aa_arg)) arguments) ++
     trans target :: skipn (S rarg) (map (fun a => trans a.(aa_arg)) arguments)).
   { unfold arguments'. rewrite map_app. cbn [map replacement].
     now rewrite -firstn_map -skipn_map. }
   destruct head; cbn in continuation.
   all: try solve [depelim continuation;
     eapply result_conversion; [exact wfΣ|exact whole|];
     rewrite <- raw_arguments;
     exact (result_spine_refl Γ (tFix definitions index) arguments' A checked_whole)].
   destruct (template_trans_constructor_inv wfΣ hInj hNorm checked' decomposed)
     as [fields' [target_shape fields_erased]].
   subst target.
   assert (selected' : nth_error arguments' rarg = Some replacement).
   { assert (bound : rarg < length arguments).
     { apply nth_error_Some. rewrite selected. discriminate. }
     assert (length_prefix : length (firstn rarg arguments) = rarg).
     { rewrite length_firstn. lia. }
     unfold arguments'. rewrite nth_error_app2.
     - rewrite length_prefix. lia.
     - now rewrite length_prefix Nat.sub_diag. }
   assert (constructor : is_constructor rarg (map aa_arg arguments') = true).
   { unfold is_constructor. rewrite nth_error_map selected'. reflexivity. }
   pose proof (fix_step_comparison_sound wfΣ checked_whole unfolded constructor selected' source_relevance)
     as fix_conversion.
   eapply result_conversion; [exact wfΣ|exact whole|].
   eapply result_follow_generic; [exact relevant| |].
   + apply sq. exists (mkApps body arguments'). split.
     * rewrite trans_mkApps raw_arguments. reflexivity.
     * split; [exact (snd (conv_typing wfΣ _ _ _ _ fix_conversion))|exact fix_conversion].
   + exact continuation.
 - depelim execution. exact (result_spine_refl Γ (tFix definitions index) arguments A typed).
 - depelim execution.
Qed.

Lemma projection_dispatch_generic Γ p u pars s subject A raw
 (typed : Σ ⨾ Γ ⊢ tProj p u pars s subject : A)
 (relevant : is_relevant typing Σ Γ A)
 (execution : under invariant
  (TemplatePartial.whnf_step declarations (template_universes Σ) (trans_local Γ)
   (trans (tProj p u pars s subject))) (Some raw)) :
 result (Σ:=Σ) Γ (tProj p u pars s subject) A (Some raw).
Proof.
 destruct (annotated_projection_inversion typed)
   as [md [id [cd [pd [decl [valid [checked rest]]]]]]].
 cbn [trans TemplatePartial.whnf_step] in execution.
 cbn [TemplatePartial.action_bind] in execution.
 apply under_bind_inv in execution.
 destruct execution as [answer [exposed continuation]].
 destruct answer as [value|]; cbn [TemplatePartial.p_projection_step] in continuation;
   [|depelim continuation].
 pose proof (head_call Γ subject _ (Some value) checked
  (TemplateConversionPartialEndpoint.template_projection_scrutinee_relevant
    wfΣ hInj hNorm typed relevant checked) ltac:(discriminate) exposed) as prefix.
 destruct prefix as [[target [erased [checked' converted]]]].
 injection erased as erased. subst value.
 pose proof (projection_scrutinee_comparison_sound wfΣ typed
   (fun B assigned => conversion_retype wfΣ converted assigned)) as whole.
 pose proof (snd (conv_typing wfΣ _ _ _ _ whole)) as typed'.
 eapply result_conversion; [exact wfΣ|exact whole|].
 unfold TemplatePartial.p_projection_step in continuation.
 destruct (AstUtils.decompose_app (trans target)) as [head args] eqn:shape.
 destruct head;
 try (cbn in continuation; depelim continuation; apply result_refl; exact typed').
 - destruct (eq_inductive ind p.(proj_ind)) eqn:inductive; [|depelim continuation].
   apply eqb_eq in inductive. subst ind.
   assert (index_zero : idx = 0).
   { destruct (TemplateConversionSimulation.template_trans_constructor_inv
       wfΣ hInj hNorm checked' shape) as [source_args [source argument_erasure]].
     subst target. destruct (inversion_tConstruct_decl checked')
       as [md0 [id0 [cd0 [constructor consistent]]]].
     assert (same : md0 = md /\ id0 = id).
     { pose proof (proj1 constructor) as left. pose proof (proj1 (proj1 decl)) as right.
       unshelve eapply declared_inductive_to_gen in left; tea.
       unshelve eapply declared_inductive_to_gen in right; tea.
       exact (declared_inductive_inj right left). }
     destruct same as [-> ->].
     destruct (on_declared_projection decl) as [[onind constructors] rest'].
     destruct constructor as [actual index]. rewrite constructors in index.
     destruct idx; [reflexivity|]. destruct idx; discriminate. }
   subst idx.
   destruct (nth_error args (p.(proj_npars)+p.(proj_arg))) as [field|] eqn:selected;
    cbn in continuation; [|depelim continuation].
   eapply result_follow_generic; [exact relevant| |exact continuation].
   exact (result_projection wfΣ hNorm hInj hHeads Γ p u pars s target A _ _ field
      typed' shape selected).
 - lazymatch type of shape with _ = (Ast.tCoFix ?ds ?index,_) =>
     rename ds into rawdefs; rename index into rawidx end.
   destruct (template_unfold true rawdefs rawidx) as [[rarg body]|] eqn:unfolded;
     cbn in continuation; [|depelim continuation].
   eapply result_follow_generic; [exact relevant| |exact continuation].
   exact (projection_cofix_source Γ p u pars s target A rawdefs rawidx args rarg body typed' shape unfolded).
Qed.

End Calls.

Section Reference.
Context (declarations : Ast.Env.global_declarations)
 {backend : template_split_backend declarations (template_universes Σ)}.
Let invariant := call_invariant (Σ:=Σ) declarations.

Lemma result_follow Γ source A middle raw
 (relevant : is_relevant typing Σ Γ A)
 (prefix : result (Σ:=Σ) Γ source A (Some middle))
 (execution : under invariant
   (TemplatePartial.call_whnf (trans_local Γ) middle) (Some raw)) :
 result (Σ:=Σ) Γ source A (Some raw).
Proof. intros; eapply result_follow_generic with (P := call_invariant (Σ:=Σ) declarations); first [exact (under_head_call declarations)|eassumption]. Qed.

Lemma spine_head_source Γ head arguments A raw
 (typed : Σ ⨾ Γ ⊢ mkApps head arguments : A)
 (relevant : is_relevant typing Σ Γ A)
 (execution : under invariant
   (TemplatePartial.call_whnf (trans_local Γ) (trans head)) (Some raw)) :
 result (Σ:=Σ) Γ (mkApps head arguments) A
   (Some (Ast.mkApps raw (map (fun a => trans a.(aa_arg)) arguments))).
Proof. intros; eapply spine_head_source_generic with (P := call_invariant (Σ:=Σ) declarations); first [exact (under_head_call declarations)|eassumption]. Qed.

Lemma spine_argument_source Γ head before arg after A raw
 (typed : Σ ⨾ Γ ⊢ mkApps head (before ++ arg :: after) : A)
 (argument_relevant : is_relevant typing Σ Γ arg.(aa_dom))
 (execution : under invariant
   (TemplatePartial.call_whnf (trans_local Γ) (trans arg.(aa_arg))) (Some raw)) :
 result (Σ:=Σ) Γ (mkApps head (before ++ arg :: after)) A
 (Some (Ast.mkApps (trans head)
   (map (fun a => trans a.(aa_arg)) before ++ raw ::
    map (fun a => trans a.(aa_arg)) after))).
Proof. intros; eapply spine_argument_source_generic with (P := call_invariant (Σ:=Σ) declarations); first [exact (under_head_call declarations)|eassumption]. Qed.

Lemma lambda_dispatch Γ na sa sb domain codomain body arguments A raw
 (typed : Σ ⨾ Γ ⊢ mkApps (tLambda na sa sb domain codomain body) arguments : A)
 (relevant : is_relevant typing Σ Γ A)
 (execution : under invariant
   (TemplateDeltaFree.application_step declarations (template_universes Σ)
     (trans_local Γ) (trans (tLambda na sa sb domain codomain body))
     (map (fun a => trans a.(aa_arg)) arguments)) (Some raw)) :
 result (Σ:=Σ) Γ (mkApps (tLambda na sa sb domain codomain body) arguments) A (Some raw).
Proof. intros; eapply lambda_dispatch_generic with (P := call_invariant (Σ:=Σ) declarations); first [exact (under_head_call declarations)|eassumption]. Qed.

Lemma fix_dispatch Γ definitions index arguments A raw
 (typed : Σ ⨾ Γ ⊢ mkApps (tFix definitions index) arguments : A)
 (relevant : is_relevant typing Σ Γ A)
 (execution : under invariant
   (TemplateDeltaFree.application_step declarations (template_universes Σ)
     (trans_local Γ) (trans (tFix definitions index))
     (map (fun a => trans a.(aa_arg)) arguments)) (Some raw)) :
 result (Σ:=Σ) Γ (mkApps (tFix definitions index) arguments) A (Some raw).
Proof. intros; eapply fix_dispatch_generic with (P := call_invariant (Σ:=Σ) declarations); first [exact (under_head_call declarations)|eassumption]. Qed.

Lemma projection_dispatch Γ p u pars s subject A raw
 (typed : Σ ⨾ Γ ⊢ tProj p u pars s subject : A)
 (relevant : is_relevant typing Σ Γ A)
 (execution : under invariant
  (TemplatePartial.whnf_step declarations (template_universes Σ) (trans_local Γ)
   (trans (tProj p u pars s subject))) (Some raw)) :
 result (Σ:=Σ) Γ (tProj p u pars s subject) A (Some raw).
Proof. intros; eapply projection_dispatch_generic with (P := call_invariant (Σ:=Σ) declarations); first [exact (under_head_call declarations)|eassumption]. Qed.

End Reference.
End Source.
End TemplateDeltaFreeApplications.
