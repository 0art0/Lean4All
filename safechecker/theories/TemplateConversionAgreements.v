(* Distributed under the terms of the MIT license. *)
(** Acceptance and agreement of comparisons: matches, singletons, recursive blocks, neutrals.

    Each module below was a file of its own; the file was produced by
    [tools/consolidate_template_conversion.py]. *)

(** * [TemplateConversionPositive] *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations TemplateConversionSimulations TemplateMetadataCompleteness TemplateElaborationCompleteness PCUICFixArgumentRelevance.
From Stdlib Require ssreflect ssrbool Lia.
From Equations Require Equations.
Module TemplateConversionPositive.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Acceptance soundness for direct comparison wrappers and application spines. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness.
Import PCUICFixArgumentRelevance.

Definition template_compare_argument_spine
 (head : Ast.Env.context -> Ast.term -> option Ast.term)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 Γ := fix arguments A xs ys : option bool :=
 match xs,ys with
 | [],[] => Some true
 | x::xs,y::ys => match head Γ A with
   | Some ty => match ty with
     | Ast.tProd na dom cod => template_and
         (compare Γ dom (template_relevance_sort na.(binder_relevance)) x y) (fun _ =>
           arguments (Ast.subst0 [x] cod) xs ys)
     | _ => None end
   | None => None end
 | _,_ => Some false
 end.

(** A binder records the relevance of its domain's sort, so the sort the
    comparison of an argument is given decides proof irrelevance as the
    domain's own sort does. *)
Lemma template_relevance_sort_of (s : sort) :
 Sort.is_sprop (template_relevance_sort (relevance_of_sort s)) = Sort.is_sprop s.
Proof. now destruct s. Qed.

Lemma template_binder_relevance_sort {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} {Γ} {na : aname} {A s}
 (binder : lift_typing typing Σ Γ (j_vass_s na A s)) :
 Sort.is_sprop (template_relevance_sort na.(binder_relevance)) = Sort.is_sprop s.
Proof.
 destruct binder as [_ (s0 & _ & e & relevant)]. cbn in e. subst s0.
 rw -relevant. apply template_relevance_sort_of.
Qed.

Lemma template_is_sprop_relevance (s r : sort) :
 relevance_of_sort s = relevance_of_sort r -> Sort.is_sprop s = Sort.is_sprop r.
Proof. destruct s, r; cbn in *; first [reflexivity|discriminate|idtac]. all: intro same; discriminate same. Qed.

Lemma template_product_sort_relevance (sa sb : sort) :
 Sort.is_sprop (Sort.sort_of_product sa sb) = Sort.is_sprop sb.
Proof. destruct sa, sb; reflexivity. Qed.

(** A product is a proof exactly when its codomain is. *)
Lemma template_product_relevance {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) {Γ na sa sb A B s}
 (sorted : typing Σ Γ (tProd na sa sb A B) (tSort s)) : Sort.is_sprop s = Sort.is_sprop sb.
Proof.
 pose proof (parts := inversion_tProd (wfΣ := wfΣ) sorted).
 pose proof (principal := type_Prod Σ Γ na A B sa sb parts.1 parts.2).
 rw -(template_product_sort_relevance sa sb).
 exact (template_is_sprop_relevance _ _ (sort_relevance_unique wfΣ hInj sorted principal)).
Qed.

Section ApplicationArguments.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

Lemma template_argument_retyping {Γ na na' sa sa' sb sb' A A' B B' f a}
 (old : typing Σ Γ f (tProd na sa sb A B)) (argument : typing Σ Γ a A)
 (new : typing Σ Γ f (tProd na' sa' sb' A' B')) : typing Σ Γ a A'.
Proof.
 destruct (annotated_typing_boundary (wfΣ := wfΣ) old) as [s sorted].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) new) as [s' sorted'].
 destruct (reconstructed_type_conversion wfΣ (cumul_Refl typing Σ Γ Conv f _ old) new) as [r products].
 destruct (property1_product_injective hInj _ _ _ _ _ _ _ _ _ _ _ _ _ _ sorted sorted' products)
   as [names [sorts [wf_sorts [codom_sorts [wf_codom [domains codomains]]]]]].
 eapply type_Cumul; [exact argument|exact (cumul_typing wfΣ _ Conv _ _ _ domains).2|exact domains].
Qed.

Variables (head : Ast.Env.context -> Ast.term -> option Ast.term)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis terms : forall Γ A s r t u,
 typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Theorem template_compare_argument_spine_accepts args : forall Γ f g other T U C,
 typing Σ Γ (mkApps f args) T -> typing Σ Γ (mkApps g other) U ->
 typing Σ Γ f C -> cumulSpec0 typing Σ Γ Conv f g C ->
 template_compare_argument_spine head compare (trans_local Γ) (trans C)
   (map (fun a => trans a.(aa_arg)) args) (map (fun a => trans a.(aa_arg)) other) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv (mkApps f args) (mkApps g other) T ∥.
Proof.
 induction args as [|a args ih]; intros Γ f g other T U C left right inferred agreed computed;
   destruct other as [|b other]; try discriminate computed.
 - exact (sq (conv_retarget (wfΣ := wfΣ) agreed left)).
 - cbn [template_compare_argument_spine map] in computed.
   destruct (head (trans_local Γ) (trans C)) as [rawprod|] eqn:exposed; [|discriminate].
   destruct rawprod; try discriminate.
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [s sortedC].
   destruct (heads _ _ _ _ sortedC exposed) as [[H [erased converted]]].
   destruct (template_trans_product_inv _ _ _ _ erased)
     as [sa [sb [A [B [[shape erasedA] erasedB]]]]]. subst H.
   pose proof (sortedH := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
   assert (new_left : typing Σ Γ f (tProd na sa sb A B)).
   { eapply type_Cumul; [exact inferred|exact sortedH|exact converted]. }
   pose proof (new_right := (cumul_typing wfΣ _ Conv _ _ _
     (conv_retarget (wfΣ := wfΣ) agreed new_left)).2).
   change (typing Σ Γ (mkApps (mkApp a f) args) T) in left.
   change (typing Σ Γ (mkApps (mkApp b g) other) U) in right.
   destruct (template_mkApps_components_typed left) as [[F prefix_left] _].
   destruct (template_mkApps_components_typed right) as [[G prefix_right] _].
   pose proof (a_left := annotated_app_argument prefix_left).
   pose proof (b_right := annotated_app_argument prefix_right).
   pose proof (a_new := template_argument_retyping (annotated_app_head prefix_left) a_left new_left).
   pose proof (b_new := template_argument_retyping (annotated_app_head prefix_right) b_right new_right).
   rw -erasedA in computed.
   pose proof (binder := (inversion_tProd sortedH).1).
   pose proof (domain := conv_boundary_vass_typ binder).
   destruct (compare (trans_local Γ) (trans A) (template_relevance_sort na.(binder_relevance))
     (trans a.(aa_arg)) (trans b.(aa_arg))) as [accepted|] eqn:compared; [|discriminate].
   destruct accepted; [|discriminate].
   destruct (terms _ _ _ _ _ _ domain (template_binder_relevance_sort binder) a_new b_new compared)
     as [arguments].
   destruct (template_application_heterogeneous_conversion wfΣ hInj
     (fun X Y atX atY => sq (conv_retarget (wfΣ := wfΣ) agreed atX))
     (fun X Y atX atY => sq (conv_retarget (wfΣ := wfΣ) arguments atX))
     _ _ prefix_left prefix_right) as [prefix_agreement].
   pose proof (prefix_type := template_application_retyping wfΣ hInj
     (annotated_app_head prefix_left) a_left new_left).
   rw -erasedB -(trans_subst B [a.(aa_arg)] 0) in computed.
   exact (ih Γ (mkApp a f) (mkApp b g) other T U (subst0 [a.(aa_arg)] B)
     left right prefix_type (conv_retarget (wfΣ := wfΣ) prefix_agreement prefix_type) computed).
Qed.
End ApplicationArguments.

Import TemplateConversionSimulations.TemplateConversionReadiness.

End TemplateConversionPositive.

(** * [TemplateConversionAgreement] *)
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonSteps.
Module TemplateConversionAgreement.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Declarative agreement preserved by successful Template comparisons. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness.

Import TemplateConversionPositive.

Section ApplicationAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).
Variables (head : Ast.Env.context -> Ast.term -> option Ast.term)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis complete : forall Γ A s r t u answer,
 typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some answer -> answer = true.

Theorem template_compare_argument_spine_agrees args : forall Γ f g other T U C answer,
 typing Σ Γ (mkApps f args) T -> typing Σ Γ (mkApps g other) U ->
 typing Σ Γ f C -> cumulSpec0 typing Σ Γ Conv f g C ->
 All2 (fun a b => ∑ X, cumulSpec0 typing Σ Γ Conv a.(aa_arg) b.(aa_arg) X) args other ->
 template_compare_argument_spine head compare (trans_local Γ) (trans C)
   (map (fun a => trans a.(aa_arg)) args) (map (fun a => trans a.(aa_arg)) other) = Some answer -> answer = true.
Proof.
 induction args as [|a args ih]; intros Γ f g other T U C answer left right inferred agreed pairs computed;
   depelim pairs.
 - injection computed as <-. reflexivity.
 - cbn [template_compare_argument_spine map] in computed.
   destruct (head (trans_local Γ) (trans C)) as [rawprod|] eqn:exposed; [|discriminate].
   destruct rawprod; try discriminate.
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sortC sortedC].
   destruct (heads _ _ _ _ sortedC exposed) as [[H [erased converted]]].
   destruct (template_trans_product_inv _ _ _ _ erased)
     as [sa [sb [A [B [[shape erasedA] erasedB]]]]]. subst H.
   pose proof (sortedH := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
   assert (new_left : typing Σ Γ f (tProd na sa sb A B)).
   { eapply type_Cumul; [exact inferred|exact sortedH|exact converted]. }
   pose proof (new_right := (cumul_typing wfΣ _ Conv _ _ _
     (conv_retarget (wfΣ := wfΣ) agreed new_left)).2).
   change (typing Σ Γ (mkApps (mkApp a f) args) T) in left.
   change (typing Σ Γ (mkApps (mkApp y g) l') U) in right.
   destruct (template_mkApps_components_typed left) as [[F prefix_left] _].
   destruct (template_mkApps_components_typed right) as [[G prefix_right] _].
   pose proof (a_left := annotated_app_argument prefix_left).
   pose proof (b_right := annotated_app_argument prefix_right).
   pose proof (a_new := template_argument_retyping wfΣ hInj (annotated_app_head prefix_left) a_left new_left).
   pose proof (b_new := template_argument_retyping wfΣ hInj (annotated_app_head prefix_right) b_right new_right).
   rw -erasedA in computed.
   pose proof (binder := (inversion_tProd sortedH).1).
   pose proof (domain := conv_boundary_vass_typ binder).
   destruct (compare (trans_local Γ) (trans A) (template_relevance_sort na.(binder_relevance))
     (trans a.(aa_arg)) (trans y.(aa_arg))) as [accepted|] eqn:compared; [|discriminate].
   destruct s as [X arguments].
   pose proof (arguments_at_A := conv_retarget (wfΣ := wfΣ) arguments a_new).
   pose proof (yes := complete _ _ _ _ _ _ _ domain (template_binder_relevance_sort binder)
     a_new b_new arguments_at_A compared).
   subst accepted.
   destruct (template_application_heterogeneous_conversion wfΣ hInj
     (fun X Y atX atY => sq (conv_retarget (wfΣ := wfΣ) agreed atX))
     (fun X Y atX atY => sq (conv_retarget (wfΣ := wfΣ) arguments atX))
     _ _ prefix_left prefix_right) as [prefix_agreement].
   pose proof (prefix_type := template_application_retyping wfΣ hInj
     (annotated_app_head prefix_left) a_left new_left).
   rw -erasedB -(trans_subst B [a.(aa_arg)] 0) in computed.
   exact (ih Γ (mkApp a f) (mkApp y g) l' T U (subst0 [a.(aa_arg)] B) answer
     left right prefix_type (conv_retarget (wfΣ := wfΣ) prefix_agreement prefix_type) pairs computed).
Qed.
End ApplicationAgreement.

Import PCUICNormalComparisonSteps.
Import TemplateConversionSimulations.TemplateConversionReadiness.

End TemplateConversionAgreement.

(** * [TemplateConversionCaseTelescope] *)
From MetaRocq.PCUIC.Typing Require PCUICSubstCongr.
From MetaRocq.SafeChecker Require PCUICConversionCongruence.
Module TemplateConversionCaseTelescope.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** The Template walk of an inductive node's arguments along the declared
    telescope, related to [cumul_ctx_inst] in both directions. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICConversionBoundary PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICGlobalEnv.
Import PCUICSubstCongr.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionCase TemplateConversionPositive PCUICConversionCongruence.
Import ssreflect ssrbool.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma template_inductive_telescope_trans kn md id rawmd rawid inst
  (block : trans_minductive_body kn md = Some rawmd)
  (body : trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
    (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid) :
  template_inductive_telescope inst rawmd rawid = trans_local (List.rev (ind_telescope md id inst)).
Proof.
  unfold template_inductive_telescope, ind_telescope, trans_local.
  rw (template_translated_parameters _ _ _ block) (template_translated_indices _ _ _ _ _ _ body).
  rw map_rev. f_equal. change (map trans_decl ?x) with (trans_local x).
  rw trans_local_subst_instance. unfold app_context, trans_local. now rw map_app.
Qed.

Section TelescopeWalk.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ).
Variable compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool.

Lemma prefix_head_relevance {Γ Δ tel} {na : aname} {sd T}
  (h : wf_local Σ (Γ ,,, Δ ,,, List.rev (vass na sd T :: tel))) :
  Sort.is_sprop (template_relevance_sort na.(binder_relevance)) = Sort.is_sprop sd.
Proof.
  cbn in h. rw /app_context -app_assoc in h.
  change (wf_local Σ (((Γ ,,, Δ) ,, vass na sd T) ,,, List.rev tel)) in h.
  exact (template_binder_relevance_sort (All_local_env_tip (All_local_env_app_inv h).1).2).
Qed.

End TelescopeWalk.
End TemplateConversionCaseTelescope.

(** * [TemplateConversionCasePositive] *)
From MetaRocq.PCUIC.Conversion Require PCUICUnivSubstitutionConv.
From MetaRocq.SafeChecker Require PCUICSafeConversionComplete.
From MetaRocq.PCUIC Require PCUICCaseInstantiation PCUICRenameTyp PCUICUnivSubst PCUICLiftSubst PCUICEquality.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
Module TemplateConversionCasePositive.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Acceptance soundness for neutral case comparison. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICUnivSubstitutionConv PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness PCUICConversionCongruence PCUICSafeConversionComplete TemplateConversionPositive TemplateConversionCaseTelescope.

Import PCUICCaseInstantiation PCUICRenameTyp PCUICUnivSubst PCUICLiftSubst PCUICEquality.
Import PCUICContextConversionTyp.

Definition template_compare_case_branches
 (compare : Ast.Env.context -> Ast.term -> Ast.term -> option bool)
 Γ ci md id p := fix branches k xs ys : option bool :=
 match xs,ys with
 | [],[] => Some true
 | x::xs,y::ys =>
   match nth_error id.(Ast.Env.ind_ctors) k with
   | None => None
   | Some cd => match template_branch_application ci md id p cd k x.(Ast.bcontext) with
     | None => None
     | Some (fields,_) => match template_context_names y.(Ast.bcontext) fields with
       | None => None
       | Some _ => template_and (compare (fields ++ Γ) x.(Ast.bbody) y.(Ast.bbody))
           (fun _ => branches (S k) xs ys)
       end
     end
   end
 | _,_ => Some false
 end.

Definition template_compare_case_branches_at
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool)
 Γ ci md id p := fix branches k xs ys : option bool :=
 match xs,ys with
 | [],[] => Some true
 | x::xs,y::ys =>
   match nth_error id.(Ast.Env.ind_ctors) k with
   | None => None
   | Some cd => match template_branch_application ci md id p cd k x.(Ast.bcontext) with
     | None => None
     | Some (fields,result) => match template_context_names y.(Ast.bcontext) fields with
       | None => None
       | Some _ => template_and
           (compare (fields ++ Γ) result (template_relevance_sort ci.(ci_relevance))
             x.(Ast.bbody) y.(Ast.bbody))
           (fun _ => branches (S k) xs ys)
       end
     end
   end
 | _,_ => Some false
 end.

Local Notation "x &&? y" := (template_and x (fun _ => y)) (at level 45, right associativity).
Local Notation "'let*' x ':=' a 'in' b" :=
 (match a with Some x => b | None => None end) (at level 10, x pattern, a at level 100, b at level 200).

Section CaseTypes.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_translated_sort kn count npars inst id raw :
  trans_one_ind_body kn count npars inst id = Some raw ->
  raw.(Ast.Env.ind_sort) = id.(ind_sort).
Proof.
  unfold trans_one_ind_body. destruct (ind_kelim id); [|discriminate].
  intro computed. inversion computed. reflexivity.
Qed.

Lemma template_case_motive_term {Γ ci p md id rawmd rawid}
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
   (case_predicate_context ci.(ci_ind) md id p))
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid) :
 template_motive ci rawmd rawid (template_erased_predicate p) =
 Some (trans (case_motive (case_predicate_context ci.(ci_ind) md id p) p)).
Proof.
 unfold template_motive.
 rw (template_predicate_context_source wfΣ declared side block body) /=.
 unfold case_motive. now rw trans_it_mkLambda_or_LetIn.
Qed.

(** A branch's type, computed as the typing rule states it. *)
Lemma template_case_branch_application {Γ ci p md id k cd br rawmd rawid}
 (declared : declared_constructor Σ (ci.(ci_ind), k) md id cd)
 (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
   (case_predicate_context ci.(ci_ind) md id p))
 (block : trans_minductive_body ci.(ci_ind).(inductive_mind) md = Some rawmd)
 (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
   (Instance.of_level_instance (abstract_instance md.(ind_universes))) id = Some rawid)
 (shape : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd)) :
 template_branch_application ci rawmd rawid (template_erased_predicate p)
   (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
     (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)
   k (map decl_name br.(bcontext)) =
 Some (trans_local (inst_case_branch_context p br),
   trans (case_branch_type ci.(ci_ind) md id p br
     (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2).
Proof.
 pose proof (parameters := template_case_parameters wfΣ (proj1 declared) side).
 pose proof side as side0.
 destruct side0 as [_ _ consistent _ cache _ _ _ _ _ _ _].
 pose proof (computed := template_branch_application_trans (Σ := Σ) (Γ := Γ) ci md cd rawmd rawid p br k
   _ block consistent parameters shape (template_case_motive_term (proj1 declared) side block body)).
 cbn zeta in computed. rw computed. do 2 f_equal.
 rw case_branch_type_snd trans_mkApps_app_spine; [exact (branch_type_spine_arity wfΣ declared cache)|].
 now rw trans_lift.
Qed.

Lemma template_case_branch_relevance {Γ ci p md id}
 (side : case_side_conditions (fun Σ Γ => wf_local Σ Γ) typing Σ Γ ci p p.(psort) md id p.(pindices)
   (case_predicate_context ci.(ci_ind) md id p)) :
 Sort.is_sprop (template_relevance_sort ci.(ci_relevance)) = Sort.is_sprop p.(psort).
Proof.
 destruct side as [_ _ _ _ _ _ elim _ _ _ _ _].
 rw -elim. apply template_relevance_sort_of.
Qed.
End CaseTypes.

End TemplateConversionCasePositive.

(** * [TemplateConversionSingleton] *)
From MetaRocq.PCUIC Require PCUICSigmaCalculus PCUICAnnotatedBeta PCUICClosed.
From MetaRocq.PCUIC.Typing Require PCUICRenameTyp PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require PCUICDeepNormal PCUICComputationalNormalCertification.
From MetaRocq.SafeChecker Require TemplateSyntaxEquality.
Module TemplateConversionSingleton.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Singleton guard and reduct simulation for direct Template conversion. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCases PCUICCumulativitySpec PCUICEquality PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICConversionBoundary PCUICLiftSubst PCUICSigmaCalculus PCUICCtxInst PCUICClosedTyp.
Import PCUICRenameTyp PCUICWeakeningTyp.
Import PCUICDeepNormal PCUICComputationalNormalCertification PCUICComputationalNormalSound PCUICNormalSound PCUICNormalCertificate PCUICNormalInjectivity.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionCase TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionComparison TemplateMetadataCompleteness TemplateSyntaxEquality PCUICConversionCongruence TemplateConversionCasePositive.
Import PCUICAnnotatedBeta PCUICAnnotatedSpine PCUICGlobalEnv PCUICCaseInstantiation PCUICClosed PCUICWfUniverses PCUICAnnotatedTypingBoundary PCUICContextSubst PCUICCtxInst PCUICCases.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module D := PCUICDeepNormal.

Lemma template_constructor_proof_fields kn count npars inst cd :
  template_constructor_fields_are_proofs (trans_constructor_body kn count npars inst cd) =
  constructor_fields_are_proofs cd.
Proof.
  unfold template_constructor_fields_are_proofs, trans_constructor_body,
    abstract_block_context, constructor_fields_are_proofs. cbn.
  rw /trans_local mapi_map.
  transitivity (forallb template_field_is_proof
    (mapi (fun _ d => trans_decl d) cd.(cstr_args))).
  - apply All_Forall.forallb_mapi. intros k [na [b|] A s] selected; reflexivity.
  - rw mapi_cst_map forallb_map.
    apply forallb_ext. intros [na [b|] A s]; reflexivity.
Qed.

Lemma template_constructor_field_names kn count npars inst cd :
  map TemplateBasicAst.decl_name
    (trans_constructor_body kn count npars inst cd).(Ast.Env.cstr_args) = map decl_name cd.(cstr_args).
Proof.
  unfold trans_constructor_body, abstract_block_context. cbn.
  rw map_mapi /trans_local mapi_map.
  transitivity (mapi (fun _ d => decl_name d) cd.(cstr_args)).
  - apply mapi_ext. intros i [na body A sd]. reflexivity.
  - apply mapi_cst_map.
Qed.

Lemma template_branch_field_names ind md cd :
  map decl_name (cstr_branch_context ind md cd) = map decl_name cd.(cstr_args).
Proof.
  change (forget_types (cstr_branch_context ind md cd) = forget_types cd.(cstr_args)).
  unfold cstr_branch_context, expand_lets_ctx, expand_lets_k_ctx, subst_context, lift_context.
  now rw !forget_types_fold_context_k.
Qed.

Section SourceData.
Context {cf : checker_flags} {Σ : global_env_ext} {Γ ci p c brs}
  (d : D.irrelevant_case_data Σ Γ ci p c brs).
Let Δ := (PCUICNormalSyntax.case_branch_result ci d.(D.ic_mdecl) d.(D.ic_idecl) p d.(D.ic_branch) d.(D.ic_cdecl)).1.

Lemma template_singleton_branch_context : Δ = inst_case_branch_context p d.(D.ic_branch).
Proof.
  unfold Δ, PCUICNormalSyntax.case_branch_result. rw case_branch_type_fst.
  exact (case_branch_context_eq d.(D.ic_branch_context)).
Qed.

Lemma template_singleton_context_trans :
  trans_local (D.ic_context d) = trans_local Δ ++ trans_local Γ.
Proof. unfold D.ic_context, trans_local, app_context. apply map_app. Qed.

Lemma template_singleton_reduct_trans :
  let rawcd := trans_constructor_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_cdecl) in
  {values : list term &
    (template_context_values (trans_local Δ)
      (List.rev (template_make_projections ci (template_erased_predicate p) (trans c)
        (map TemplateBasicAst.decl_name rawcd.(Ast.Env.cstr_args)) #|trans_local Δ| (trans_local Δ))) =
      Some (map trans values)) *
    (Ast.subst0 (map trans values) (trans d.(D.ic_branch).(bbody)) = trans (D.ic_reduct d))}.
Proof.
  intro rawcd. unfold rawcd. rw template_constructor_field_names -(template_branch_field_names ci.(ci_ind) d.(D.ic_mdecl) d.(D.ic_cdecl)).
  rw trans_local_length template_make_projections_trans -map_rev.
  assert (arity : #|List.rev (make_projections (mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant)
      c p.(pparams) p.(pindices) p.(puinst) p.(pcontext)
      (cstr_branch_context ci.(ci_ind) d.(D.ic_mdecl) d.(D.ic_cdecl)) Δ Δ)| =
    (0 + context_assumptions d.(D.ic_branch).(bcontext))%nat).
  { rw List.length_rev make_projections_length template_singleton_branch_context.
    unfold inst_case_branch_context. now rw inst_case_context_assumptions. }
  destruct (template_iota_substitution 0 p d.(D.ic_branch) _ arity) as [values [computed reduct]].
  exists values. split.
  - rw -template_singleton_branch_context in computed. exact computed.
  - exact reduct.
Qed.
End SourceData.

Section GuardSimulation.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  {Γ ci p c brs} (d : D.irrelevant_case_data Σ Γ ci p c brs).
Let Δ := (PCUICNormalSyntax.case_branch_result ci d.(D.ic_mdecl) d.(D.ic_idecl) p d.(D.ic_branch) d.(D.ic_cdecl)).1.

(** The runtime computes the motive as a function, as the source rule states
    it. *)
Lemma template_singleton_motive_term {T rawmd rawid}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid) :
  template_motive ci rawmd rawid (template_erased_predicate p) =
  Some (trans (PCUICNormalSyntax.case_predicate_term ci d.(D.ic_mdecl) d.(D.ic_idecl) p)).
Proof.
  pose proof (parts := ComputationalCertification.certification_case_parts wfΣ
    d.(D.ic_declared) d.(D.ic_constraints) typed).
  destruct parts as [returned [scrutinee [side rest]]].
  unfold template_motive.
  rw (template_predicate_context_source wfΣ d.(D.ic_declared) side block body) /=.
  unfold PCUICNormalSyntax.case_predicate_term, case_motive. now rw trans_it_mkLambda_or_LetIn.
Qed.

(** The runtime computes the branch's declared type exactly as the source
    rule states it, so the right side of the guard is the type the
    certificate's premise describes. *)
Lemma template_singleton_branch_application {T rawmd rawid}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid) :
  template_branch_application ci rawmd rawid (template_erased_predicate p)
    (trans_constructor_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
      #|d.(D.ic_mdecl).(ind_params)|
      (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_cdecl))
    0 (map decl_name d.(D.ic_branch).(bcontext)) = Some (trans_local Δ, trans (D.ic_right d)).
Proof.
  set (md := d.(D.ic_mdecl)) in *. set (id := d.(D.ic_idecl)) in *. set (cd := d.(D.ic_cdecl)) in *.
  set (br := d.(D.ic_branch)) in *.
  pose proof (declared := d.(D.ic_declared)).
  pose proof (parts := ComputationalCertification.certification_case_parts wfΣ
    declared d.(D.ic_constraints) typed).
  destruct parts as [returned [scrutinee [side rest]]].
  pose proof (data := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
  pose proof (parameters := template_case_parameters wfΣ declared side).
  assert (hd : declared_constructor Σ (ci.(ci_ind), 0) md id cd).
  { split; [exact declared|]. unfold id, cd. now rw d.(D.ic_one_constructor). }
  pose proof side as side0.
  destruct side0 as [eq_npars wf_pred consistent wf_pctx cache _ _ _ _ _ _ _].
  pose proof (computed := template_branch_application_trans (Σ := Σ) (Γ := Γ) ci md cd rawmd rawid p br 0
    _ block consistent parameters d.(D.ic_branch_context) (template_singleton_motive_term typed block body)).
  cbn zeta in computed.
  rw -(template_singleton_branch_context d) in computed.
  rw computed. do 2 f_equal.
  unfold D.ic_right, PCUICNormalSyntax.case_branch_result, PCUICNormalSyntax.case_predicate_term.
  rw case_branch_type_snd trans_mkApps_app_spine; [exact (branch_type_spine_arity wfΣ hd cache)|].
  now rw trans_lift.
Qed.

Theorem template_singleton_branch_type {T rawmd rawid}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid) :
  {R : term &
    (template_branch_application ci rawmd rawid (template_erased_predicate p)
      (trans_constructor_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
        #|d.(D.ic_mdecl).(ind_params)|
        (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_cdecl))
      0 (map decl_name d.(D.ic_branch).(bcontext)) = Some (trans_local Δ, trans R)) *
    cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_right d) R (tSort p.(psort))}.
Proof.
  pose proof (data := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
  exists (D.ic_right d). split; [exact (template_singleton_branch_application typed block body)|].
  apply cumul_Refl. exact data.2.2.2.2.2.
Qed.

(** The guard compares the motive at the scrutinee's indices with the
    branch's declared type, up to the conversions the two sides carry. *)
Theorem template_singleton_guard_correct {T L B answer}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (left : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) L (tSort p.(psort)))
  (right : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_right d) B (tSort p.(psort)))
  (compared : template_verdict Σ (D.ic_context d) (tSort p.(psort)) L B answer) :
  template_verdict Σ (D.ic_context d) (tSort p.(psort)) (D.ic_left d) (D.ic_right d) answer.
Proof.
  pose proof (data := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
  pose proof (closed := wf_local_closed_context (wfΣ := wfΣ) data.2.2.2.1).
  unfold template_verdict in *. split.
  - intro accepted. destruct ((proj1 compared) accepted) as [converted]. apply sq.
    eapply cumul_Trans; [exact closed|exact left|].
    eapply cumul_Trans; [exact closed|exact converted|]. now apply cumul_Sym.
  - intros [guard]. apply (proj2 compared). apply sq.
    eapply cumul_Trans; [exact closed|apply cumul_Sym; exact left|].
    eapply cumul_Trans; [exact closed|exact guard|exact right].
Qed.

Corollary template_singleton_accepted_sound {T L B}
  (fields : constructor_fields_are_proofs d.(D.ic_cdecl) = true)
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (left : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) L (tSort p.(psort)))
  (right : cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_right d) B (tSort p.(psort)))
  (compared : template_verdict Σ (D.ic_context d) (tSort p.(psort)) L B true) :
  ∥ cumulSpec0 typing Σ Γ Conv (tCase ci p c brs) (D.ic_reduct d) T ∥.
Proof.
  destruct ((proj1 (template_singleton_guard_correct typed left right compared)) eq_refl) as [guard].
  apply sq. exact (ComputationalSoundness.irrelevant_iota_step_comparison_sound wfΣ
    d fields guard typed).
Qed.

(** The left side of the guard is the source result type itself, so after
    lifting it is [D.ic_left d]. *)
Lemma template_singleton_motive_application {T rawmd rawid}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid) :
  template_motive_application ci rawmd rawid (template_erased_predicate p) (map trans p.(pindices)) (trans c) =
  Some (trans (PCUICNormalSyntax.case_result_type ci d.(D.ic_mdecl) d.(D.ic_idecl) p p.(pindices) c)).
Proof.
  pose proof (parts := ComputationalCertification.certification_case_parts wfΣ
    d.(D.ic_declared) d.(D.ic_constraints) typed).
  destruct parts as [returned [scrutinee [side rest]]].
  unfold template_motive_application. rw (template_singleton_motive_term typed block body) /=.
  unfold PCUICNormalSyntax.case_result_type, case_type.
  rw trans_mkApps_app_spine.
  - pose proof (walk := case_predicate_ctx_inst (wfΣ := wfΣ) (typing_wf_local scrutinee)
      d.(D.ic_declared) side scrutinee).
    pose proof (bound := ctx_inst_length walk). now rw context_assumptions_rev in bound.
  - now rw map_app.
Qed.

Theorem template_singleton_motive {T rawmd rawid}
  (typed : typing Σ Γ (tCase ci p c brs) T)
  (block : trans_minductive_body ci.(ci_ind).(inductive_mind) d.(D.ic_mdecl) = Some rawmd)
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid) :
  {R : term &
    (template_motive_application ci rawmd rawid (template_erased_predicate p) (map trans p.(pindices)) (trans c) = Some (trans R)) *
    cumulSpec0 typing Σ (D.ic_context d) Conv (D.ic_left d) (lift0 #|Δ| R) (tSort p.(psort))}.
Proof.
  pose proof (data := ComputationalCertification.certification_case_data_typing_from_source wfΣ d typed).
  exists (PCUICNormalSyntax.case_result_type ci d.(D.ic_mdecl) d.(D.ic_idecl) p p.(pindices) c).
  split; [exact (template_singleton_motive_application typed block body)|].
  apply cumul_Refl. exact data.2.2.2.2.1.
Qed.

End GuardSimulation.

Section SingletonComputation.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (universes : template_universe_comparison)
  {Γ ci p c brs} (d : D.irrelevant_case_data Σ Γ ci p c brs).
Let Δ := (PCUICNormalSyntax.case_branch_result ci d.(D.ic_mdecl) d.(D.ic_idecl) p d.(D.ic_branch) d.(D.ic_cdecl)).1.

Lemma template_singleton_permission rawid
  (body : trans_one_ind_body ci.(ci_ind).(inductive_mind) #|d.(D.ic_mdecl).(ind_bodies)|
    #|d.(D.ic_mdecl).(ind_params)|
    (Instance.of_level_instance (abstract_instance d.(D.ic_mdecl).(ind_universes))) d.(D.ic_idecl) = Some rawid) :
  rawid.(Ast.Env.ind_kelim) = IntoAny.
Proof.
  pose proof (allowed := d.(D.ic_elimination) Sort.type0).
  rw (template_translated_elimination _ _ _ _ _ _ body) in allowed.
  destruct rawid.(Ast.Env.ind_kelim); try reflexivity; discriminate allowed.
Qed.

End SingletonComputation.
End TemplateConversionSingleton.

(** * [TemplateConversionCaseSimulation] *)
From MetaRocq.PCUIC Require PCUICContextConversionTyp.
Module TemplateConversionCaseSimulation.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Typed simulation of direct Template case evaluation. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase PCUICDeepNormal PCUICComputationalNormalCertification.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionSingleton TemplateConversionFoundations.TemplateConversionComparison TemplateSyntaxEquality.

Section RelevantCase.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison) (n : nat).
Lemma template_constructor_case_arity {Γ ci md id cd br k inst args A}
 (constructor : declared_constructor Σ (ci.(ci_ind), k) md id cd)
 (npars : md.(ind_npars) = ci.(ci_npar))
 (shape : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
 (typed : typing Σ Γ (tConstruct ci.(ci_ind) k inst args) A) :
 #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat.
Proof.
 pose proof (walk := ComputationalSoundness.constructor_telescope_typing wfΣ constructor typed).
 pose proof (sizes := ctx_inst_length walk).
 rw context_assumptions_rev /cstr_telescope context_assumptions_app
   !context_assumptions_subst_instance in sizes.
 destruct (on_declared_inductive (wfΣ := wfΣ) (proj1 constructor)) as [block body].
 pose proof (count := onNpars block).
 pose proof (branch_count := eq_context_upto_names_context_assumptions _ _ shape).
 rw cstr_branch_context_assumptions in branch_count. lia.
Qed.

End RelevantCase.

Section CaseConstraints.
Context {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} (wfΣ : wf Σ).
Lemma template_source_case_constraints {Γ ci p c brs T md id}
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (declared : declared_inductive Σ ci.(ci_ind) md id) :
 D.normal_case_constraints Σ ci p p.(psort) md id.
Proof.
 destruct (ComputationalSoundness.annotated_case_parts typed)
   as [ps [md' [id' [declared' [returned [scrutinee [side branches]]]]]]].
 destruct (declared_inductive_inj
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared')) as [-> ->].
 destruct side. subst ps. constructor; assumption || reflexivity.
Qed.
End CaseConstraints.

End TemplateConversionCaseSimulation.

(** * [TemplateConversionArgumentTypes] *)
From MetaRocq.PCUIC Require PCUICSubstCongr.
Module TemplateConversionArgumentTypes.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Declared argument telescopes for direct neutral comparison. *)

(** Typed origins for the mutually recursive Template evaluator and reader. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICLiftSubst PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness.

Inductive template_argument_types {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (Γ : context) :
 term -> list term -> Type :=
| template_argument_types_nil C s : typing Σ Γ C (tSort s) ->
    template_argument_types Σ Γ C []
| template_argument_types_cons C s na sa sb A B a args :
    cumulSpec0 typing Σ Γ Conv C (tProd na sa sb A B) (tSort s) ->
    typing Σ Γ a A -> template_argument_types Σ Γ (subst0 [a] B) args ->
    template_argument_types Σ Γ C (a :: args).
Derive Signature for template_argument_types.

Section ArgumentTypes.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_argument_types_sorted {Γ C args}
 (walk : template_argument_types Σ Γ C args) : ∑ s, typing Σ Γ C (tSort s).
Proof.
 destruct walk.
 - now eexists.
 - eexists. exact (cumul_typing wfΣ _ Conv _ _ _ c).1.
Qed.

Lemma template_argument_types_convert {Γ C D args s}
 (converted : cumulSpec0 typing Σ Γ Conv C D (tSort s))
 (walk : template_argument_types Σ Γ C args) : template_argument_types Σ Γ D args.
Proof.
 destruct walk.
 - eapply template_argument_types_nil.
   exact (cumul_typing wfΣ _ Conv _ _ _ (conv_retarget (wfΣ := wfΣ) converted t)).2.
 - pose proof (comparison := conv_retarget (wfΣ := wfΣ) converted
     (cumul_typing wfΣ _ Conv _ _ _ c).1).
   eapply template_argument_types_cons; [|exact t|exact walk].
   eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) (cumul_typing wfΣ _ Conv _ _ _ comparison).2)|
     now apply cumul_Sym|exact c].
Qed.

Lemma template_telescope_argument_types tel : forall Γ s T σ args,
 ctx_inst (typing Σ) Γ args (subst_telescope σ 0 tel) ->
 typing Σ Γ (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T))
   (tSort (it_sort_of_prod (List.rev tel) s)) ->
 template_argument_types Σ Γ (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T)) args.
Proof.
 induction tel as [|[na [body|] A sd] tel ih]; intros Γ s T σ args instances sorted;
   destruct args as [|a args].
 all: try solve [eapply template_argument_types_nil; exact sorted].
 - cbn [subst_telescope subst_context fold_context_k] in instances. depelim instances.
 - rw subst_telescope_cons in instances. cbn in instances. depelim instances.
   rw template_telescope_product_cons in sorted |- *. cbn [mkProd_or_LetIn subst] in sorted |- *.
   pose proof (step := ComputationalSoundness.let_step_comparison_sound wfΣ sorted).
   destruct (annotated_let_body sorted) as [judge body_sorted].
   pose proof (residual := substitution_let body_sorted).
   rw /subst1 -(subst_app_simpl [subst0 σ body] σ 0) in residual.
   rw -(subst_app_telescope [subst0 σ body] σ 0 tel) in instances.
   pose proof (tail := ih Γ s T (subst0 σ body :: σ) (a::args) instances residual).
   apply (template_argument_types_convert (cumul_Sym typing Σ Γ Conv _ _ _ step)).
   now rw /subst1 -(subst_app_simpl [subst0 σ body] σ 0).
 - rw subst_telescope_cons in instances. cbn in instances. depelim instances.
   rw template_telescope_product_cons in sorted |- *. cbn [mkProd_or_LetIn subst] in sorted |- *.
   eapply template_argument_types_cons; [now apply cumul_Refl|exact t0|].
   pose proof (residual := substitution0 (inversion_Prod_codom sorted) t0).
   rw /subst1 -(subst_app_simpl [a] σ 0) in residual |- *.
   rw -(subst_app_telescope [a] σ 0 tel) in instances.
   exact (ih Γ s T (a::σ) args instances residual).
Qed.
End ArgumentTypes.

Import PCUICSubstCongr.
Import TemplateConversionPositive.

Section ExposedArgumentTypes.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

Lemma template_argument_types_expose {Γ C a args na sa sb A B s}
 (walk : template_argument_types Σ Γ C (a::args))
 (exposed : cumulSpec0 typing Σ Γ Conv C (tProd na sa sb A B) (tSort s)) :
 typing Σ Γ a A * template_argument_types Σ Γ (subst0 [a] B) args.
Proof.
 depelim walk.
 pose proof (old_sorted := (cumul_typing wfΣ _ Conv _ _ _ c).2).
 pose proof (at_old_sort := conv_retarget (wfΣ := wfΣ) exposed (cumul_typing wfΣ _ Conv _ _ _ c).1).
 pose proof (new_sorted := (cumul_typing wfΣ _ Conv _ _ _ at_old_sort).2).
 assert (products : cumulSpec0 typing Σ Γ Conv (tProd na0 sa0 sb0 A0 B0)
     (tProd na sa sb A B) (tSort s0)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) old_sorted)|
     now apply cumul_Sym|exact at_old_sort]. }
 destruct (property1_product_injective hInj _ _ _ _ _ _ _ _ _ _ _ _ _ _ old_sorted new_sorted products)
   as [names [sorts [wf_sorts [codom_sorts [wf_codom [domains codomains]]]]]].
 split.
 - eapply type_Cumul; [exact t|exact (cumul_typing wfΣ _ Conv _ _ _ domains).2|exact domains].
 - apply (template_argument_types_convert wfΣ
     (conv_boundary_subst0_cong (wfΣ := wfΣ) (inversion_Prod_codom old_sorted) codomains
       t t (cumul_Refl typing Σ Γ Conv _ _ t)) walk).
Qed.

Variables (head : Ast.Env.context -> Ast.term -> option Ast.term)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis terms : forall Γ A s r t u,
 typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Theorem template_compare_declared_arguments_accepts args : forall Γ C other,
 template_argument_types Σ Γ C args -> template_argument_types Σ Γ C other ->
 template_compare_argument_spine head compare (trans_local Γ) (trans C)
   (map trans args) (map trans other) = Some true ->
 ∥ All2 (ComputationalSoundness.retypable_conv Σ Γ) args other ∥.
Proof.
 induction args as [|a args ih]; intros Γ C other left right computed;
   destruct other as [|b other]; try discriminate computed.
 - sq. constructor.
 - cbn [template_compare_argument_spine map] in computed.
   destruct (head (trans_local Γ) (trans C)) as [rawprod|] eqn:exposed; [|discriminate].
   destruct rawprod; try discriminate.
   destruct (template_argument_types_sorted wfΣ left) as [s sortedC].
   destruct (heads _ _ _ _ sortedC exposed) as [[H [erased converted]]].
   destruct (template_trans_product_inv _ _ _ _ erased)
     as [sa [sb [A [B [[shape erasedA] erasedB]]]]]. subst H.
   destruct (template_argument_types_expose left converted) as [typed_a tail_left].
   destruct (template_argument_types_expose right converted) as [typed_b tail_right].
   pose proof (sortedH := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
   pose proof (binder := (inversion_tProd sortedH).1).
   pose proof (domain := conv_boundary_vass_typ binder).
   rw -erasedA in computed.
   destruct (compare (trans_local Γ) (trans A) (template_relevance_sort na.(binder_relevance)) (trans a) (trans b))
     as [accepted|] eqn:compared; [|discriminate].
   destruct accepted; [|discriminate].
   destruct (terms _ _ _ _ _ _ domain (template_binder_relevance_sort binder) typed_a typed_b compared)
     as [arguments].
   pose proof (codomain := inversion_Prod_codom sortedH).
   pose proof (type_agreement := conv_subst0 (wfΣ := wfΣ) codomain typed_b typed_a
     (cumul_Sym typing Σ Γ Conv _ _ _ arguments)).
   pose proof (tail_right' := template_argument_types_convert wfΣ type_agreement tail_right).
   rw -erasedB -(trans_subst B [a] 0) in computed.
   destruct (ih Γ (subst0 [a] B) other tail_left tail_right' computed) as [tail].
   sq. constructor; [|exact tail].
   intros A' typed. exact (conv_retarget (wfΣ := wfΣ) arguments typed).
Qed.
End ExposedArgumentTypes.

Theorem template_argument_types_of_telescope {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}
 (wfΣ : wf Σ) Γ tel s T args
 (arguments : ctx_inst (typing Σ) Γ args (List.rev tel))
 (sorted : typing Σ Γ (it_mkProd_or_LetIn tel s T) (tSort (it_sort_of_prod tel s))) :
 template_argument_types Σ Γ (it_mkProd_or_LetIn tel s T) args.
Proof.
 pose proof (walk := template_telescope_argument_types wfΣ (List.rev tel) Γ s T [] args).
 rw subst_telescope_empty rev_involutive subst_empty in walk.
 exact (walk arguments sorted).
Qed.
End TemplateConversionArgumentTypes.

(** * [TemplateConversionGlobalPositive] *)
Module TemplateConversionGlobalPositive.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Acceptance soundness for saturated inductive and constructor heads. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICEquality PCUICLiftSubst PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness PCUICConversionCongruence.

Import TemplateConversionArgumentTypes TemplateConversionPositive TemplateConversionSimulations.TemplateConversionReadiness.

Definition template_global_head_agree {cf : checker_flags} (Σ : global_env_ext) h g : Prop :=
 match h,g with
 | Ast.tInd i u, Ast.tInd j v => i = j /\ cmp_universe_instance (compare_universe Σ Conv) u v
 | Ast.tConstruct i k u, Ast.tConstruct j l v =>
     i = j /\ k = l /\ cmp_universe_instance (compare_universe Σ Conv) u v
 | _,_ => False
 end.

Section GlobalMetadata.
Context {cf : checker_flags} {Σ : global_env_ext}.
Lemma template_constraint_instance_accepts u v :
 (template_constraint_universes Σ).(template_instance_compare) u v = Some true ->
 cmp_universe_instance (compare_universe Σ Conv) u v.
Proof.
 intro computed. rw template_constraint_instance_eqb in computed.
 injection computed as accepted. now apply normal_instance_eqb_spec in accepted.
Qed.

Lemma template_global_head_agree_refl h (global : template_global_head h = true) :
 template_global_head_agree Σ h h.
Proof.
 destruct h; try discriminate global; cbn [template_global_head_agree];
   repeat split; try reflexivity; apply cmp_universe_instance_refl; intro z; reflexivity.
Qed.

Lemma template_global_spine_ready h args (global : template_global_head h = true) :
 template_head_ready (Ast.mkApps h args).
Proof.
 destruct h; try discriminate global; apply template_head_ready_mkApps; reflexivity || exact I.
Qed.

End GlobalMetadata.

End TemplateConversionGlobalPositive.

(** * [TemplateConversionGlobalAgreement] *)
Module TemplateConversionGlobalAgreement.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Declarative agreement for saturated inductive and constructor comparisons. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICEquality PCUICLiftSubst PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness PCUICConversionCongruence.

Import TemplateConversionArgumentTypes TemplateConversionPositive TemplateConversionSimulations.TemplateConversionReadiness.

Import TemplateConversionGlobalPositive.
Import PCUICSubstCongr.
Section DeclaredArgumentAgreement.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).
Variables (head : Ast.Env.context -> Ast.term -> option Ast.term)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis complete : forall Γ A s r t u answer,
 typing Σ Γ A (tSort s) -> Sort.is_sprop r = Sort.is_sprop s -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) r (trans t) (trans u) = Some answer -> answer = true.

Theorem template_compare_declared_arguments_agree args : forall Γ C other answer,
 template_argument_types Σ Γ C args -> template_argument_types Σ Γ C other ->
 All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args other ->
 template_compare_argument_spine head compare (trans_local Γ) (trans C)
   (map trans args) (map trans other) = Some answer -> answer = true.
Proof.
 induction args as [|a args ih]; intros Γ C other answer left right pairs computed; depelim pairs.
 - now injection computed.
 - cbn [template_compare_argument_spine map] in computed.
   destruct (head (trans_local Γ) (trans C)) as [rawprod|] eqn:exposed; [|discriminate].
   destruct rawprod; try discriminate.
   destruct (template_argument_types_sorted wfΣ left) as [sortC sortedC].
   destruct (heads _ _ _ _ sortedC exposed) as [[H [erased converted]]].
   destruct (template_trans_product_inv _ _ _ _ erased)
     as [sa [sb [A [B [[shape erasedA] erasedB]]]]]. subst H.
   destruct (template_argument_types_expose wfΣ hInj left converted) as [typed_a tail_left].
   destruct (template_argument_types_expose wfΣ hInj right converted) as [typed_b tail_right].
   pose proof (sortedH := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
   pose proof (binder := (inversion_tProd sortedH).1).
   pose proof (domain := conv_boundary_vass_typ binder).
   rw -erasedA in computed.
   destruct (compare (trans_local Γ) (trans A) (template_relevance_sort na.(binder_relevance)) (trans a) (trans y))
     as [accepted|] eqn:compared; [|discriminate].
   destruct s as [X arguments].
   pose proof (atA := conv_retarget (wfΣ := wfΣ) arguments typed_a).
   pose proof (yes := complete _ _ _ _ _ _ _ domain (template_binder_relevance_sort binder)
     typed_a typed_b atA compared). subst accepted.
   pose proof (codomain := inversion_Prod_codom sortedH).
   pose proof (type_agreement := conv_subst0 (wfΣ := wfΣ) codomain typed_b typed_a
     (cumul_Sym typing Σ Γ Conv _ _ _ atA)).
   pose proof (tail_right' := template_argument_types_convert wfΣ type_agreement tail_right).
   rw -erasedB -(trans_subst B [a] 0) in computed.
   exact (ih Γ (subst0 [a] B) l' answer tail_left tail_right' pairs computed).
Qed.
End DeclaredArgumentAgreement.

End TemplateConversionGlobalAgreement.

(** * [TemplateConversionRecursivePositive] *)
Module TemplateConversionRecursivePositive.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Acceptance soundness for recursive block comparison. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness PCUICConversionCongruence PCUICSafeConversionComplete TemplateConversionPositive.

Lemma template_compare_list_positive_trace {X} (check : X -> X -> option bool) xs ys
 (computed : template_compare_list check xs ys = Some true) :
 All2 (fun x y => check x y = Some true) xs ys.
Proof.
 revert ys computed. induction xs as [|x xs ih]; intros [|y ys] computed;
   cbn [template_compare_list] in computed; try discriminate.
 - constructor.
 - destruct (check x y) as [b|] eqn:checked; [|discriminate].
   destruct b; [|discriminate]. constructor; [exact checked|now apply ih].
Qed.

Lemma template_compare_block_positive_trace compare_type compare_body ds es
 (computed : template_compare_block compare_type compare_body
   (map template_erased_definition ds) (map template_erased_definition es) = Some true) :
 All2 (fun d e => compare_type (trans d.(dtype)) (trans e.(dtype)) = Some true) ds es *
 All2 (fun d e => compare_body (template_erased_definition d) (trans d.(dbody)) (trans e.(dbody)) = Some true) ds es.
Proof.
 unfold template_compare_block in computed. rw !template_compare_list_map in computed.
 cbn [template_erased_definition] in computed.
 destruct (template_compare_list _ ds es) as [b|] eqn:types; [|discriminate].
 destruct b; [|discriminate]. split.
 - pose proof (pairs := template_compare_list_positive_trace _ _ _ types).
   eapply All2_impl; [exact pairs|]. intros d e pair.
   change ((if Nat.eqb d.(rarg) e.(rarg) && eqb d.(dname).(binder_relevance) e.(dname).(binder_relevance) then compare_type (trans d.(dtype)) (trans e.(dtype)) else Some false) = Some true) in pair.
   destruct (Nat.eqb d.(rarg) e.(rarg) && eqb d.(dname).(binder_relevance) e.(dname).(binder_relevance)); [exact pair|discriminate].
 - exact (template_compare_list_positive_trace _ _ _ computed).
Qed.

End TemplateConversionRecursivePositive.

(** * [TemplateConversionHeadAgreement] *)
Module TemplateConversionHeadAgreement.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Head agreement shared by direct Template comparison proofs. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICAnnotatedSpine PCUICEquality PCUICLiftSubst PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionTelescope TemplateConversionSimulations.TemplateConversionGlobalSoundness TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionFoundations.TemplateConversionCase TemplateConversionSimulations.TemplateConversionProjection TemplateConversionSimulations.TemplateConversionSpine TemplateConversionSimulations.TemplateConversionSyntactic TemplateMetadataCompleteness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionHeadReduction.
Import ssreflect ssrbool Lia.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Import TemplateConversionSimulations.TemplateConversionSimulation TemplateConversionFoundations.TemplateConversionComparison TemplateConversionFoundations.TemplateConversionCorrectness TemplateElaborationCompleteness PCUICConversionCongruence.

Import TemplateConversionArgumentTypes TemplateConversionPositive TemplateConversionSimulations.TemplateConversionReadiness.

Import TemplateConversionGlobalPositive.
Import PCUICSubstCongr.

Inductive template_declarative_head_agree {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) Γ : term -> term -> Type :=
| tdha_neutral t u : declarative_neutral_agree Σ Γ t u -> template_declarative_head_agree Σ Γ t u
| tdha_ind ind u v args other :
 cmp_universe_instance (compare_universe Σ Conv) u v ->
 All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args other ->
 template_declarative_head_agree Σ Γ (tInd ind u args) (tInd ind v other)
| tdha_constructor ind k u v args other :
 cmp_universe_instance (compare_universe Σ Conv) u v ->
 All2 (fun a b => ∑ T, cumulSpec0 typing Σ Γ Conv a b T) args other ->
 template_declarative_head_agree Σ Γ (tConstruct ind k u args) (tConstruct ind k v other).
Derive Signature for template_declarative_head_agree.

Import TemplateConversionGlobalAgreement.
End TemplateConversionHeadAgreement.

(** * [TemplateConversionRecordTelescope] *)
Module TemplateConversionRecordTelescope.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Record eta as a walk of the constructor's telescope: the Template walk
    over the parameters and the two sides' projections decides the
    conversion of the two record values. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICConversionBoundary PCUICCtxInst PCUICGlobalEnv PCUICAnnotatedProjection.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionFoundations.TemplateConversionContexts TemplateConversionFoundations.TemplateConversionEnvironment TemplateConversionSimulations.TemplateConversionProjection TemplateConversionFoundations.TemplateConversionBlock TemplateConversionFoundations.TemplateConversionCase TemplateConversionCaseTelescope PCUICConversionCongruence.
Import ssreflect ssrbool.
Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma template_translated_npars kn md raw
 (translated : trans_minductive_body kn md = Some raw) : raw.(Ast.Env.ind_npars) = md.(ind_npars).
Proof.
 unfold trans_minductive_body in translated. destruct (map_option_out _) as [bodies|]; [|discriminate].
 injection translated as <-. reflexivity.
Qed.

Lemma template_assumptions_map_terms (f : nat -> Ast.term -> Ast.term) ctx start :
 template_assumptions (mapi_rec (fun k d => TemplateBasicAst.map_decl (f k) d) ctx start) =
 template_assumptions ctx.
Proof.
 induction ctx as [|[na [b|] A] ctx ih] in start |- *;
   cbn [mapi_rec TemplateBasicAst.map_decl template_assumptions]; now rw ?ih.
Qed.

Lemma template_translated_eta_record kn ninds npars inst id rawid
 (translated : trans_one_ind_body kn ninds npars inst id = Some rawid) :
 template_eta_record rawid = eta_record id.
Proof.
 unfold trans_one_ind_body in translated.
 destruct id.(ind_kelim); [|discriminate]. injection translated as <-.
 unfold template_eta_record, eta_record.
 cbn. destruct id.(ind_ctors) as [|cd [|cd' ctors]]; try reflexivity.
 destruct id.(ind_indices) as [|d indices]; [|reflexivity].
 change (Nat.eqb #|map trans_projection_body id.(ind_projs)|
   (template_assumptions (abstract_block_context kn ninds npars inst (trans_local cd.(cstr_args)))) =
   Nat.eqb #|id.(ind_projs)| (context_assumptions cd.(cstr_args))).
 rw length_map.
 unfold abstract_block_context, mapi.
 rw template_assumptions_map_terms trans_context_assumptions. reflexivity.
Qed.

Lemma template_constructor_telescope_trans {cf : checker_flags} {Σ : global_env_ext} ind md cd rawmd inst
 (block : trans_minductive_body ind.(inductive_mind) md = Some rawmd)
 (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
 template_constructor_telescope ind inst rawmd
   (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
     (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd) =
 trans_local (List.rev (cstr_telescope ind md cd inst)).
Proof.
 unfold template_constructor_telescope.
 pose proof (parameters := template_translated_parameters _ _ _ block).
 assert (count : List.length rawmd.(Ast.Env.ind_params) = #|md.(ind_params)|).
 { now rw parameters trans_local_length. }
 rw count (template_constructor_fields_restored ind inst md rawmd cd block consistent).
 rw parameters -trans_local_subst_instance.
 unfold cstr_telescope, app_context, trans_local. now rw map_rev map_app.
Qed.

Lemma template_record_projections_trans ind md id rawmd rawid inst args x kn count npars instance
 (block : trans_minductive_body kn md = Some rawmd)
 (body : trans_one_ind_body kn count npars instance id = Some rawid) :
 map trans (PCUICCumulativitySpec.record_projections ind md id inst args x) =
 template_record_projections ind rawmd.(Ast.Env.ind_npars) rawid.(Ast.Env.ind_projs) (trans x).
Proof.
 unfold record_projections, template_record_projections.
 rw (template_translated_npars _ _ _ block) (template_translated_projections _ _ _ _ _ _ body).
 rw map_mapi mapi_map. apply mapi_ext. reflexivity.
Qed.

End TemplateConversionRecordTelescope.

Export TemplateConversionPositive TemplateConversionAgreement TemplateConversionCaseTelescope TemplateConversionCasePositive TemplateConversionSingleton TemplateConversionCaseSimulation TemplateConversionArgumentTypes TemplateConversionGlobalPositive TemplateConversionGlobalAgreement TemplateConversionRecursivePositive TemplateConversionHeadAgreement TemplateConversionRecordTelescope.
