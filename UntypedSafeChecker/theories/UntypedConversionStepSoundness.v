(* Distributed under the terms of the MIT license. *)
(** Soundness of the conversion step (TO_REVIEW.md, section 5.3): the
    syntactic shortcut, proof irrelevance, weak head reduction of both sides
    and the comparison of sorts. The other head shapes are obligations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAlphaAdmissible
  PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICConversionBoundary PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICComputationalNormalSound PCUICNormalForms.
From MetaRocq.PCUIC.Syntax Require Import PCUICOnFreeVars.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionSimulations TemplateConversionSplitNeutrals PartialFixpoint PartialFixpointGraph.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
  UntypedConversionSoundness.
From Partial Require Import Util Partial PFix.
Import TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSyntactic.
Set Default Goal Selector "!".

Section Step.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_constraint_universes Σ).
Local Abbreviation under := (returns_under declarations universes (sound_request (Σ := Σ))).

Lemma sprop_irrelevant (s : sort) : Sort.is_sprop s = true -> isSortRel s Irrelevant.
Proof. destruct s; cbn; [reflexivity|discriminate|discriminate]. Qed.

(** The head shapes not treated here. *)
Record untyped_step_obligations := {
 (* a proof whose type is a sort, against another type: the sort of a type is
    never [SProp], so this never happens *)
 obligation_irrelevant_type : forall Γ t u s s' X sX,
   typing Σ Γ t (tSort s) -> typing Σ Γ u (tSort s') -> typing Σ Γ t X ->
   typing Σ Γ X (tSort sX) -> Sort.is_sprop sX = true ->
   ∥ cumulSpec0 typing Σ Γ Conv t u (tSort s) ∥;
 obligation_product : forall Γ na A B nb A' B' r,
   under (Untyped.head_step declarations universes Γ (Ast.tProd na A B) (Ast.tProd nb A' B')) r ->
   comparison_sound (Σ := Σ) Γ (Ast.tProd na A B) (Ast.tProd nb A' B') r;
 obligation_lambda : forall Γ t' u' r, Ast.isLambda t' || Ast.isLambda u' = true ->
   under (Untyped.head_step declarations universes Γ t' u') r -> comparison_sound (Σ := Σ) Γ t' u' r;
 obligation_default : forall Γ t' u' r,
   under (Untyped.bind (Untyped.record_projections declarations Γ t') (fun projs =>
     match projs with
     | Some projections => Untyped.all_conv Γ (projections [] t') (projections [] u')
     | None => Untyped.neutral Γ t' u'
     end)) r ->
   comparison_sound (Σ := Σ) Γ t' u' r }.

Lemma sort_head_sound Γ' a b r :
 under (Untyped.head_step declarations universes Γ' (Ast.tSort a) (Ast.tSort b)) r ->
 comparison_sound (Σ := Σ) Γ' (Ast.tSort a) (Ast.tSort b) r.
Proof.
 intro execution. intros -> Γ t u -> et eu A B left right _.
 cbn in execution. apply under_ret_inv in execution. injection execution as equal.
 apply normal_sort_eqb_spec in equal.
 symmetry in et, eu. apply template_trans_sort_inv in et, eu. subst t u.
 apply sq. eapply (conversion_retype wfΣ); [|exact left].
 apply cumul_Sort; [exact (typing_wf_local left)| | |exact equal].
 - exact (typing_sort_wf wfΣ left).
 - exact (typing_sort_wf wfΣ right).
Qed.

Lemma head_step_sound (ob : untyped_step_obligations) Γ' t' u' r :
 under (Untyped.head_step declarations universes Γ' t' u') r -> comparison_sound (Σ := Σ) Γ' t' u' r.
Proof.
 intro execution. pose proof (original := execution).
 destruct (Ast.isLambda t' || Ast.isLambda u') eqn:lambda.
 { exact (ob.(obligation_lambda) _ _ _ _ lambda original). }
 unfold Untyped.head_step in execution.
 destruct t'; destruct u'; try discriminate lambda; cbn beta iota match in execution;
   try (intros same; subst r; apply under_ret_inv in execution; discriminate execution);
   try exact (ob.(obligation_default) _ _ _ _ execution).
 - exact (sort_head_sound _ _ _ _ original).
 - exact (ob.(obligation_product) _ _ _ _ _ _ _ _ original).
Qed.

Lemma irrelevance_sound Γ t u A B X s
 (left : typing Σ Γ t A) (right : typing Σ Γ u B) (comparable : comparable_types (Σ := Σ) Γ A B)
 (typedX : typing Σ Γ t X) (sorted : typing Σ Γ X (tSort s)) (sprop : Sort.is_sprop s = true)
 (ob : untyped_step_obligations) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
 destruct comparable as [[sA types]|(sa & sb & -> & ->)].
 - destruct (cumul_typing wfΣ _ _ _ _ _ types) as [typedA typedB].
   pose proof (toX := ComputationalSoundness.typing_types_comparison wfΣ left typedX typedA).
   destruct (cumul_typing wfΣ _ _ _ _ _ toX) as [_ typedX'].
   assert (closed : is_closed_context Γ) by exact (wf_local_closed_context (typing_wf_local left)).
   assert (right' : typing Σ Γ u X).
   { eapply type_Cumul; [exact right|exact typedX'|].
     eapply cumul_Trans; [exact closed|apply cumul_Sym; exact types|exact toX]. }
   apply sq. eapply (conversion_retype wfΣ); [|exact left].
   apply cumul_PI; [exact typedX|exact right'|].
   exists s. split; [exact sorted|exact (sprop_irrelevant s sprop)].
 - exact (ob.(obligation_irrelevant_type) Γ t u sa sb X s left right typedX sorted sprop).
Qed.

Theorem conv_step_sound (ob : untyped_step_obligations) Γ' t' u' r :
 under (Untyped.conv_step declarations universes Γ' t' u') r -> comparison_sound (Σ := Σ) Γ' t' u' r.
Proof.
 intro execution. intros -> Γ t u -> -> ->.
 unfold Untyped.conv_step in execution.
 destruct (template_partial_shortcut (trans t) (trans u)) eqn:shortcut.
 { exact (shortcut_sound wfΣ hInj hNorm _ _ _ shortcut eq_refl Γ t u eq_refl eq_refl eq_refl). }
 apply under_bind_inv in execution as [[_ bad]|[proof [proof_execution execution]]]; [discriminate bad|].
 intros A B left right comparable.
 destruct proof.
 - (* proof irrelevance *)
   unfold Untyped.is_proof in proof_execution.
   apply under_bind_inv in proof_execution as [[_ bad]|[X [inferred rest]]]; [discriminate bad|].
   apply under_bind_inv in rest as [[_ bad]|[s [sorted rest]]]; [discriminate bad|].
   apply under_ret_inv in rest. injection rest as sprop.
   apply under_infer in inferred. apply under_sort_of in sorted.
   destruct (inferred Γ t A eq_refl eq_refl left X eq_refl) as [[X0 [eX typedX]]].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) typedX) as [sX boundary].
   destruct (sorted Γ X0 (tSort sX) eq_refl (eq_sym eX) boundary s eq_refl) as [sortedX].
   exact (irrelevance_sound Γ t u A B X0 s left right comparable typedX sortedX sprop ob).
 - (* weak head normal forms *)
   apply under_bind_inv in execution as [[_ bad]|[w [headT execution]]]; [discriminate bad|].
   apply under_bind_inv in execution as [[_ bad]|[w' [headU execution]]]; [discriminate bad|].
   apply under_whnf in headT.
   apply under_whnf in headU.
   destruct (headT Γ t A eq_refl eq_refl left w eq_refl) as [[t0 [ew redT]]].
   destruct (headU Γ u B eq_refl eq_refl right w' eq_refl) as [[u0 [ew' redU]]].
   destruct (cumul_typing wfΣ _ _ _ _ _ redT) as [_ leftW].
   destruct (cumul_typing wfΣ _ _ _ _ _ redU) as [_ rightW].
   assert (closed : is_closed_context Γ) by exact (wf_local_closed_context (typing_wf_local left)).
   assert (heads : ∥ cumulSpec0 typing Σ Γ Conv t0 u0 A ∥).
   { destruct (template_partial_shortcut w w') eqn:shortcut'.
     - rewrite <- ew, <- ew' in shortcut'.
       exact (shortcut_sound wfΣ hInj hNorm _ _ _ shortcut' eq_refl Γ t0 u0 eq_refl eq_refl eq_refl
         A B leftW rightW comparable).
     - subst w w'.
       exact (head_step_sound ob _ _ _ _ execution eq_refl Γ t0 u0 eq_refl eq_refl eq_refl
         A B leftW rightW comparable). }
   destruct heads as [heads].
   destruct (cumul_typing wfΣ _ _ _ _ _ heads) as [_ rightA].
   apply sq. eapply cumul_Trans; [exact closed|exact redT|].
   eapply cumul_Trans; [exact closed|exact heads|].
   exact (conversion_retype wfΣ (cumul_Sym typing Σ Γ Conv _ _ _ redU) rightA).
Qed.
End Step.
