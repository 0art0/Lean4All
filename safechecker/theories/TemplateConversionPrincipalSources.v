(* Distributed under the terms of the MIT license. *)
(** Proof-only reannotation of neutral readers and recursive spines.
    The erased term stays fixed; no reconstruction is added to the runtime. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
 PCUICAnnotatedSpine PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICAnnotatedTypingBoundary
 PCUICAlphaAdmissible PCUICAnnotatedProjection PCUICConversionBoundary PCUICWeakeningEnvTyp PCUICCtxInst PCUICClosedTyp PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICComputationalNormalSound PCUICNormalComplete PCUICNormalComparisonInduction PCUICNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionPrincipalReaderOrder
 TemplateConversionReaderPlan TemplateConversionApplicationProgress
 TemplateConversionCoherence TemplateConversionInferenceSoundness
 TemplateFixpointCompleteness TemplateMetadataCompleteness TemplateElaborationCompleteness.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Inductive template_principal_shape : term -> Type :=
| principal_shape_rel i : template_principal_shape (tRel i)
| principal_shape_const kn u : template_principal_shape (tConst kn u)
| principal_shape_app na sa sb A B f a : template_principal_shape f ->
    template_principal_shape (tApp na sa sb A B f a)
| principal_shape_proj p u pars s c : template_principal_shape c ->
    template_principal_shape (tProj p u pars s c)
| principal_shape_case ci p c brs : template_principal_shape (tCase ci p c brs)
| principal_shape_fix ds idx : template_principal_shape (tFix ds idx)
| principal_shape_cofix ds idx : template_principal_shape (tCoFix ds idx).

Lemma template_principal_shape_mkApps h args : template_principal_shape h ->
 template_principal_shape (mkApps h args).
Proof.
 induction args as [|a args ih] in h |- *; intro source; [exact source|].
 apply ih. destruct a. now apply principal_shape_app.
Qed.

Definition template_principal_shape_statement (j : C.normalization_judgment) : Type :=
 match j with C.nj_neutral _ t _ _ _ => template_principal_shape t | _ => unit end.

Lemma template_neutral_principal_shape {cf : checker_flags} {Σ : global_env_ext}
 j (cert : C.certified_derivation Σ j) : template_principal_shape_statement j.
Proof.
 induction cert; cbn [template_principal_shape_statement] in *; try exact tt.
 - constructor.
 - constructor.
 - now constructor.
 - now constructor.
 - constructor.
 - constructor.
 - constructor.
 - apply template_principal_shape_mkApps. constructor.
 - exact IHcert1.
Qed.

Section Exposure.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ).

Lemma template_principal_product_exposure Γ f T na sa sb A B
 (inferred : typing Σ Γ f T) (typed : typing Σ Γ f (tProd na sa sb A B)) :
 {nb : aname & {sc : sort & {sd : sort & {D : term & {E : term &
 C.whred Σ Γ T (tProd nb sc sd D E) * typing Σ Γ f (tProd nb sc sd D E)}}}}}.
Proof.
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sx sortedX].
 pose (query := template_query_of_typing wfΣ hNorm Γ T sx sortedX).
 pose proof (converted := template_query_conversion query).
 pose proof (normal := template_query_head_normal query).
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sp sortedP].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typed inferred sortedP).
 pose proof (convertedP := conv_retarget (wfΣ := wfΣ) converted (cumul_typing wfΣ _ Conv _ _ _ types).2).
 assert (product_to_H : cumulSpec0 typing Σ Γ Conv (tProd na sa sb A B) (query_head query) (tSort sp)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact types|exact convertedP]. }
 destruct (property1_product_left hInj Γ Conv na sa sb A B (query_head query) sp sx sp
   (C.dn_whnf_prod Σ Γ na sa sb A B) normal sortedP
   (cumul_typing wfΣ _ Conv _ _ _ converted).2 product_to_H)
   as [nb [sc [sd [D [E [shape rest]]]]]].
 exists nb, sc, sd, D, E. split.
 - rw -shape. exact (template_query_steps query).
 - rw -shape. eapply type_Cumul; [exact inferred| |exact converted].
   exact (cumul_typing wfΣ _ Conv _ _ _ converted).2.
Qed.

Lemma template_principal_inductive_exposure Γ c T ind u pars
 (inferred : typing Σ Γ c T) (typed : typing Σ Γ c (tInd ind u pars)) :
 {v : Instance.t & {args : list term &
 C.whred Σ Γ T (tInd ind v args) * typing Σ Γ c (tInd ind v args)}}.
Proof.
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sx sortedX].
 pose (query := template_query_of_typing wfΣ hNorm Γ T sx sortedX).
 pose proof (converted := template_query_conversion query).
 pose proof (normal := template_query_head_normal query).
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [si sortedI].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typed inferred sortedI).
 pose proof (convertedI := conv_retarget (wfΣ := wfΣ) converted (cumul_typing wfΣ _ Conv _ _ _ types).2).
 assert (ind_to_H : cumulSpec0 typing Σ Γ Conv (tInd ind u pars) (query_head query) (tSort si)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact types|exact convertedI]. }
 destruct (property1_ind_left hInj Γ Conv ind u pars (query_head query) si sx si
   (C.dn_whnf_ind Σ Γ ind u pars) normal sortedI
   (cumul_typing wfΣ _ Conv _ _ _ converted).2 ind_to_H)
   as [v [args [md [id [shape rest]]]]].
 exists v, args. split.
 - rw -shape. exact (template_query_steps query).
 - rw -shape. eapply type_Cumul; [exact inferred| |exact converted].
   exact (cumul_typing wfΣ _ Conv _ _ _ converted).2.
Qed.
End Exposure.

Section Reannotation.
Context {cf : checker_flags} {Σ : global_env_ext}
 (wfΣ : wf Σ) (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
 (compatible : annotation_recursive_compatibility (Σ := Σ)).

(** This establishes alignment on this reader grammar, rather than assuming
    it for the original caches. Argument values are retained verbatim because
    inference does not read them. *)
Theorem template_principal_reannotation t (shape : template_principal_shape t) :
 forall Γ A, typing Σ Γ t A ->
 ∥ {t' : term & {T : term & template_principal_source (Σ := Σ) Γ t' T *
   typing Σ Γ t' T * typing Σ Γ t' A * (trans t' = trans t)}} ∥.
Proof.
 induction shape; intros Γ X typed.
 - destruct (typing_head_chain typed) as [T [canonical chain]]. depelim canonical.
   apply sq. exists (tRel i), (lift0 (S i) decl.(decl_type)).
   repeat split; try exact typed; try reflexivity.
   + apply principal_declaration. now apply declared_head_rel.
   + exact (template_source_head_typing wfΣ typed (head_Rel Σ Γ i decl e)).
 - destruct (typing_head_chain typed) as [T [canonical chain]]. depelim canonical.
   apply sq. exists (tConst kn u), decl.(cst_type)@[u].
   repeat split; try exact typed; try reflexivity.
   + apply principal_declaration. now apply declared_head_const.
   + exact (template_source_head_typing wfΣ typed (head_Const Σ Γ kn u decl d)).
 - destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
   destruct (IHshape Γ _ function) as [[f' [T [[[source inferred] old] erased]]]].
   destruct (template_principal_product_exposure wfΣ hNorm hInj Γ f' T na sa sb A B inferred old)
     as [nb [sc [sd [D [E [exposed new_function]]]]]].
   pose (t' := tApp nb sc sd D E f' a).
   pose proof (compared := reconstructed_application_conversion wfΣ hInj
     (cumul_Refl typing Σ Γ Conv f' _ old)
     (cumul_Refl typing Σ Γ Conv a _ argument) new_function).
   pose proof (right_typed := (cumul_typing wfΣ _ Conv _ _ _ compared).2).
   pose proof (new_typed := template_source_head_typing wfΣ right_typed
     (head_App Σ Γ nb sc sd D E f' a)).
   assert (same : trans t' = trans (tApp na sa sb A B f a)).
   { change (Ast.mkApps (trans f') [trans a] = Ast.mkApps (trans f) [trans a]). now rw erased. }
   destruct (typed_erasure_retyping wfΣ hInj hNorm hComparison guards compatible new_typed typed same)
     as [old_typed].
   apply sq. exists t', (subst0 [a] E). repeat split; try assumption.
   eapply principal_application; eassumption.
 - destruct (annotated_projection_inversion typed)
     as [md [id [cd [pd [declared [consistent [scrutinee rest]]]]]]].
   destruct (IHshape Γ _ scrutinee) as [[c' [T [[[source inferred] old] erased]]]].
   destruct (template_principal_inductive_exposure wfΣ hNorm hInj Γ c' T p.(proj_ind) u pars inferred old)
     as [v [args [exposed new_scrutinee]]].
   pose proof (sorted_ind := annotated_typing_boundary (wfΣ := wfΣ) new_scrutinee).
   destruct sorted_ind as [si sorted_ind].
   pose proof (walk := TemplateAnnotationSearch.typed_inductive_arguments wfΣ
     (proj1 (proj1 declared)) sorted_ind).
   rw (TemplateProjectionCompleteness.projection_parameter_telescope wfΣ declared v) in walk.
   pose proof (count' := ctx_inst_length walk).
   pose proof (npars := (on_declared_inductive (wfΣ := wfΣ) (proj1 (proj1 declared))).1.(onNpars)).
   assert (length_args : #|args| = md.(ind_npars)).
   { rw context_assumptions_rev context_assumptions_subst_instance in count'. lia. }
   pose (t' := tProj p v args (subst_instance_sort v pd.(proj_sort)) c').
   pose proof (new_typed := declared_projection_typing (wfΣ := wfΣ) declared new_scrutinee length_args walk).
   assert (same : trans t' = trans (tProj p u pars s c)) by (cbn [t' trans]; now rw erased).
   destruct (typed_erasure_retyping wfΣ hInj hNorm hComparison guards compatible new_typed typed same)
     as [old_typed].
   apply sq. exists t', (subst0 (c' :: List.rev args) pd.(proj_type)@[v]).
   repeat split; try assumption.
   eapply principal_projection; eassumption.
 - destruct (ComputationalSoundness.annotated_case_parts typed)
     as [ps [md [id [declared [returned [scrutinee [side branches]]]]]]].
   apply sq. exists (tCase ci p c brs), (C.case_result_type ci md id p p.(pindices) c).
   repeat split; try exact typed; try reflexivity.
   + now apply principal_case.
   + exact (template_source_head_typing wfΣ typed
       (head_Case Σ Γ ci p c brs p.(pindices) md id declared eq_refl)).
 - destruct (typing_head_chain typed) as [T [canonical chain]]. depelim canonical.
   apply sq. exists (tFix ds idx), decl.(dtype).
   repeat split; try exact typed; try reflexivity.
   + now apply principal_fix.
   + exact (template_source_head_typing wfΣ typed (head_Fix Σ Γ ds idx decl e)).
 - destruct (typing_head_chain typed) as [T [canonical chain]]. depelim canonical.
   apply sq. exists (tCoFix ds idx), decl.(dtype).
   repeat split; try exact typed; try reflexivity.
   + now apply principal_cofix.
   + exact (template_source_head_typing wfΣ typed (head_CoFix Σ Γ ds idx decl e)).
Qed.

Corollary template_neutral_principal_reannotation Γ t n A s
 (cert : C.deep_neutral Σ Γ t n A s) :
 ∥ {t' : term & {T : term & template_principal_source (Σ := Σ) Γ t' T *
   typing Σ Γ t' T * typing Σ Γ t' A * (trans t' = trans t)}} ∥.
Proof.
 exact (template_principal_reannotation t (template_neutral_principal_shape _ cert)
   Γ A (C.normal_derivation_typing Σ _ cert)).
Qed.
End Reannotation.
