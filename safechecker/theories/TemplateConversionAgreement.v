(* Distributed under the terms of the MIT license. *)
(** Declarative agreement preserved by successful Template comparisons. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution
  PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionInference TemplateConversionInferenceSoundness
  TemplateConversionTelescope TemplateConversionGlobalSoundness TemplateConversionEnvironment
  TemplateConversionCase TemplateConversionCaseTransport TemplateConversionProjection
  TemplateConversionSpine TemplateConversionSyntactic TemplateMetadataCompleteness
  TemplateConversionVariables TemplateConversionBlock TemplateConversionHeadReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionComparison TemplateConversionCorrectness TemplateElaborationCompleteness.

From MetaRocq.SafeChecker Require Import TemplateConversionPositive.

Section ApplicationAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).
Variables (head : Ast.Env.context -> Ast.term -> option Ast.term)
 (sort_of : Ast.Env.context -> Ast.term -> option sort)
 (compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 sort_of (trans_local Γ) (trans t) = Some s -> ∥ typing Σ Γ t (tSort s) ∥.
Hypothesis complete : forall Γ A s t u answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true.

Theorem template_compare_argument_spine_agrees args : forall Γ f g other T U C answer,
 typing Σ Γ (mkApps f args) T -> typing Σ Γ (mkApps g other) U ->
 typing Σ Γ f C -> cumulSpec0 typing Σ Γ Conv f g C ->
 All2 (fun a b => ∑ X, cumulSpec0 typing Σ Γ Conv a.(aa_arg) b.(aa_arg) X) args other ->
 template_compare_argument_spine head sort_of compare (trans_local Γ) (trans C)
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
   destruct (sort_of (trans_local Γ) (trans A)) as [read_sa|] eqn:read_domain; [|discriminate].
   pose proof (domain := conv_boundary_vass_typ (inversion_tProd sortedH).1).
   destruct (sorts _ _ _ _ domain read_domain) as [domain_read].
   destruct (compare (trans_local Γ) (trans A) read_sa (trans a.(aa_arg)) (trans y.(aa_arg)))
     as [accepted|] eqn:compared; [|discriminate].
   destruct s as [X arguments].
   pose proof (arguments_at_A := conv_retarget (wfΣ := wfΣ) arguments a_new).
   pose proof (yes := complete _ _ _ _ _ _ domain_read a_new b_new arguments_at_A compared).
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

From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonSteps.
From MetaRocq.SafeChecker Require Import TemplateConversionReadiness.

Section NeutralApplicationAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison) (n : nat).
Local Abbreviation head := (template_whnf declarations universes n).
Local Abbreviation infer := (template_infer declarations universes n).
Local Abbreviation sort_of := (template_sort declarations universes n).
Local Abbreviation compare := (template_compare_with n (template_compare_worker declarations universes n)).
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis readers : forall Γ t A raw, typing Σ Γ t A ->
 infer (trans_local Γ) (trans t) = Some raw -> ∥ template_reader_origin Σ Γ t raw ∥.
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 sort_of (trans_local Γ) (trans t) = Some s -> ∥ typing Σ Γ t (tSort s) ∥.
Hypothesis complete : forall Γ A s t u answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true.
Hypothesis neutral_sound : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 template_compare_neutral declarations universes n (trans_local Γ) (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis neutral_complete : forall Γ t u A B answer,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 declarative_neutral_agree Σ Γ t u ->
 template_compare_neutral declarations universes n (trans_local Γ) (trans t) (trans u) = Some answer -> answer = true.

Theorem template_neutral_spines_agree {Γ f g args other T U answer}
 (left : typing Σ Γ (mkApps f args) T) (right : typing Σ Γ (mkApps g other) U)
 (left_head : isApp f = false) (right_head : isApp g = false)
 (left_nonempty : args <> []) (right_nonempty : other <> [])
 (left_ready : template_head_ready (trans (mkApps f args)))
 (right_ready : template_head_ready (trans (mkApps g other)))
 (agreement : declarative_neutral_agree Σ Γ (mkApps f args) (mkApps g other))
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (trans (mkApps f args)) (trans (mkApps g other)) = Some answer) : answer = true.
Proof.
 pose proof (left_prefix := template_application_spine_no_prefix wfΣ hInj left_nonempty left).
 pose proof (right_prefix := template_application_spine_no_prefix wfΣ hInj right_nonempty right).
 pose proof (left_erased := template_trans_application_spine f args left_head left_prefix left_nonempty).
 pose proof (right_erased := template_trans_application_spine g other right_head right_prefix right_nonempty).
 pose proof (decomposed := declarative_agreement_decompose_app_rec agreement [] [] All2_nil).
 change (declarative_neutral_agree Σ Γ (decompose_app (mkApps f args)).1
   (decompose_app (mkApps g other)).1 *
   All2 (spine_entry_declarative_agreement Σ Γ) (decompose_app (mkApps f args)).2
     (decompose_app (mkApps g other)).2) in decomposed.
 rw (decompose_app_mkApps f args ltac:(now rw left_head))
   (decompose_app_mkApps g other ltac:(now rw right_head)) in decomposed.
 pose proof (argument_agreements := All2_map_inv
   (observer_declarative_spine_arguments left_head right_head agreement)).
 rw left_erased right_erased template_neutral_application_next in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tApp (trans f) (map (fun a => trans a.(aa_arg)) args))
   (Ast.tApp (trans g) (map (fun a => trans a.(aa_arg)) other))) eqn:shortcut.
 - now injection computed.
 - destruct (template_compare_neutral declarations universes n (trans_local Γ) (trans f) (trans g))
     as [accepted|] eqn:compared_heads; [|discriminate].
   destruct (template_mkApps_components_typed left) as [[F f_typed] _].
   destruct (template_mkApps_components_typed right) as [[G g_typed] _].
   rw left_erased in left_ready. rw right_erased in right_ready.
   pose proof (yes := neutral_complete _ _ _ _ _ _ f_typed g_typed
     (proj1 (proj2 (proj2 left_ready))) (proj1 (proj2 (proj2 right_ready))) decomposed.1 compared_heads).
   subst accepted.
   destruct (infer (trans_local Γ) (trans f)) as [rawC|] eqn:read_head; [|discriminate].
   destruct (neutral_sound _ _ _ _ _ f_typed g_typed
     (proj1 (proj2 (proj2 left_ready))) (proj1 (proj2 (proj2 right_ready))) compared_heads) as [agreed].
   destruct (readers _ _ _ _ f_typed read_head) as [[C [erasedC inferredC]]].
   rw -erasedC in computed.
   exact (template_compare_argument_spine_agrees wfΣ hInj head sort_of compare heads sorts complete args
     Γ f g other T U C answer left right inferredC (conv_retarget (wfΣ := wfΣ) agreed inferredC)
     argument_agreements computed).
Qed.


Theorem template_neutral_source_applications_agree {Γ t u T U answer}
 (left : typing Σ Γ t T) (right : typing Σ Γ u U)
 (left_app : isApp t = true) (right_app : isApp u = true)
 (left_ready : template_head_ready (trans t)) (right_ready : template_head_ready (trans u))
 (agreement : declarative_neutral_agree Σ Γ t u)
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (trans t) (trans u) = Some answer) : answer = true.
Proof.
 destruct (decompose_app t) as [f args] eqn:decomposed.
 destruct (decompose_app u) as [g other] eqn:decomposed'.
 pose proof (left_head := decompose_app_notApp _ _ _ decomposed).
 pose proof (right_head := decompose_app_notApp _ _ _ decomposed').
 pose proof (left_rebuilt := decompose_app_inv decomposed).
 pose proof (right_rebuilt := decompose_app_inv decomposed').
 assert (left_nonempty : args <> []).
 { intro empty. rw left_rebuilt empty /= in left_app. congruence. }
 assert (right_nonempty : other <> []).
 { intro empty. rw right_rebuilt empty /= in right_app. congruence. }
 rw left_rebuilt right_rebuilt in computed, left_ready, right_ready, agreement.
 rw left_rebuilt in left. rw right_rebuilt in right.
 exact (template_neutral_spines_agree left right left_head right_head left_nonempty right_nonempty
   left_ready right_ready agreement computed).
Qed.

Theorem template_neutral_projections_agree {Γ p q u v pars other s r c d T U answer}
 (left : typing Σ Γ (tProj p u pars s c) T) (right : typing Σ Γ (tProj q v other r d) U)
 (left_ready : template_head_ready (trans (tProj p u pars s c)))
 (right_ready : template_head_ready (trans (tProj q v other r d)))
 (agreement : declarative_neutral_agree Σ Γ (tProj p u pars s c) (tProj q v other r d))
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (trans (tProj p u pars s c)) (trans (tProj q v other r d)) = Some answer) : answer = true.
Proof.
 depelim agreement.
 change ((if TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tProj p (trans c)) (Ast.tProj p (trans d)) then Some true else
   if eqb p p then template_compare_neutral declarations universes n (trans_local Γ) (trans c) (trans d)
   else Some false) = Some answer) in computed.
 rw ReflectEq.eqb_refl in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
   (Ast.tProj p (trans c)) (Ast.tProj p (trans d))) eqn:shortcut.
 - now injection computed.
 - destruct (inversion_tProj left) as [md [id [cd [pd [declared [cu [typed_c rest]]]]]]].
   destruct (inversion_tProj right) as [md' [id' [cd' [pd' [declared' [cv [typed_d rest']]]]]]].
   eapply (neutral_complete _ _ _ _ _ _ typed_c typed_d left_ready right_ready); eassumption.
Qed.
End NeutralApplicationAgreement.

Section TypedAgreement.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).
Variable fuel : nat.
Variable infer : Ast.Env.context -> Ast.term -> option Ast.term.
Variable sort_of : Ast.Env.context -> Ast.term -> option sort.
Variable compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool.
Hypothesis readers : forall Γ t A raw, typing Σ Γ t A ->
 infer (trans_local Γ) (trans t) = Some raw -> ∥ template_reader_origin Σ Γ t raw ∥.
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 sort_of (trans_local Γ) (trans t) = Some s -> ∥ typing Σ Γ t (tSort s) ∥.
Hypothesis types : forall Γ A B sa sb answer,
 typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
 cumulSpec0 typing Σ Γ Conv A B (tSort sa) ->
 compare (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans A) (trans B) = Some answer -> answer = true.
Hypothesis terms : forall Γ A s t u answer,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 cumulSpec0 typing Σ Γ Conv t u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer -> answer = true.

Theorem template_compare_typed_agrees {Γ t u A B answer}
 (left : typing Σ Γ t A) (right : typing Σ Γ u B)
 (converted : cumulSpec0 typing Σ Γ Conv t u A)
 (computed : template_compare_typed fuel infer sort_of compare (trans_local Γ) (trans t) (trans u) = Some answer) :
 answer = true.
Proof.
 unfold template_compare_typed in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u)) eqn:syntactic.
 - now injection computed.
 - destruct (infer (trans_local Γ) (trans t)) as [rawA|] eqn:read_left; [|discriminate].
   destruct (readers _ _ _ _ left read_left) as [[C [erasedC inferredC]]].
   rw -erasedC in computed.
   destruct (sort_of (trans_local Γ) (trans C)) as [s|] eqn:read_sort; [|discriminate].
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferredC) as [sc sortedC].
   destruct (sorts _ _ _ _ sortedC read_sort) as [Cread].
   destruct (infer (trans_local Γ) (trans u)) as [rawB|] eqn:read_right; [|discriminate].
   destruct (readers _ _ _ _ right read_right) as [[D [erasedD inferredD]]].
   rw -erasedD in computed.
   destruct (annotated_typing_boundary (wfΣ := wfΣ) inferredD) as [sd sortedD].
   pose proof (converted_at_C := conv_retarget (wfΣ := wfΣ) converted inferredC).
   pose proof (right_at_C := (cumul_typing wfΣ _ Conv _ _ _ converted_at_C).2).
   pose proof (converted_types := ComputationalSoundness.typing_types_comparison wfΣ right_at_C inferredD Cread).
   destruct (compare (trans_local Γ) (Ast.tSort s) (Sort.super s) (trans C) (trans D))
     as [same|] eqn:compared_types; [|discriminate].
   pose proof (yes := types _ _ _ _ _ _ Cread sortedD converted_types compared_types). subst same.
   exact (terms _ _ _ _ _ _ Cread inferredC right_at_C converted_at_C computed).
Qed.
End TypedAgreement.
