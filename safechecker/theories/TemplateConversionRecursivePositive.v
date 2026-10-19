(* Distributed under the terms of the MIT license. *)
(** Acceptance soundness for recursive block comparison. *)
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
  TemplateConversionCase TemplateConversionProjection
  TemplateConversionSpine TemplateConversionSyntactic TemplateMetadataCompleteness
  TemplateConversionVariables TemplateConversionBlock TemplateConversionHeadReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionComparison TemplateConversionCorrectness TemplateElaborationCompleteness PCUICConversionCongruence PCUICSafeConversionComplete
 TemplateConversionPositive.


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

Section RecursiveAcceptance.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison) (n : nat).
Local Abbreviation compare := (template_compare_with n (template_compare_worker declarations universes n)).
Hypothesis accepts : forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis types : forall Γ A B sa sb,
 typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
 compare (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans A) (trans B) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv A B (tSort sa) ∥.

Theorem template_recursive_block_accepts {Γ ds es}
 (context : ∥ wf_local Σ (Γ ,,, fix_context ds) ∥)
 (left_types : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds ∥)
 (right_types : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) es ∥)
 (left_bodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥)
 (right_bodies : ∥ All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ∥)
 (computed : template_compare_recursive_block compare (trans_local Γ)
   (map template_erased_definition ds) (map template_erased_definition es) = Some true) :
 ∥ cumul_mfixpoint (fun Δ t u A => cumulSpec0 typing Σ Δ Conv t u A)
   (compare_sort Σ Conv) Γ ds es ∥.
Proof.
 assert (context_trans : trans_local (Γ ,,, fix_context ds) =
     template_fix_context (map template_erased_definition ds) ++ trans_local Γ).
 { change (map trans_decl (fix_context ds ++ Γ) = template_fix_context (map template_erased_definition ds) ++ trans_local Γ). rw map_app.
   change (trans_local (fix_context ds) ++ trans_local Γ = template_fix_context (map template_erased_definition ds) ++ trans_local Γ). now rw trans_fix_context. }
 unfold template_compare_recursive_block in computed.
 destruct (template_compare_block_positive_trace _ _ _ _ computed) as [type_trace bodies].
 refine ((proj1 (template_compare_block_correct wfΣ hInj hNorm _ _ context
   left_types right_types left_bodies right_bodies _ _ computed)) eq_refl).
 - intros k d e selected selected' b checked.
   pose proof (accepted := All2_nth_error k d e type_trace selected selected').
   rw accepted in checked. injection checked as <-. split; [intro trivial|reflexivity].
   destruct left_types as [lt], right_types as [rt].
   destruct (def_type_typing (sq (All_nth_error _ _ _ _ _ lt selected))) as [ld].
   destruct (def_type_typing (sq (All_nth_error _ _ _ _ _ rt selected'))) as [rd].
   rw (template_compare_types_at_sort declarations universes n _ d.(dsort)) in accepted.
   assert (sort_sort : typing Σ Γ (tSort d.(dsort)) (tSort (Sort.super d.(dsort))))
     by (eapply type_Sort; [exact (typing_wf_local ld)|exact (typing_wf_sort wfΣ ld)]).
   exact (types _ _ _ _ _ ld rd accepted).
 - intros k d e selected selected' moved b checked.
   pose proof (accepted := All2_nth_error k d e bodies selected selected').
   rw accepted in checked. injection checked as <-. split; [intro trivial|reflexivity].
   destruct left_types as [lt], left_bodies as [lb], moved as [rd].
   pose proof (declared := All_nth_error _ _ _ _ _ lt selected).
   destruct (def_type_typing (sq declared)) as [sorted].
   destruct (def_body_typing (sq (All_nth_error _ _ _ _ _ lb selected))) as [ld].
   destruct (def_lifted_sorting (sq wfΣ) (sq ld) (sq sorted)) as [lifted].
   cbn [template_erased_definition TemplateBasicAst.dtype TemplateBasicAst.dname] in accepted.
   rw length_map -fix_context_length -trans_lift -context_trans in accepted.
   rw -(template_compare_relevance_only declarations universes n _ _ d.(dsort) _ _ _
     (eq_sym (template_binder_relevance_sort declared))) in accepted.
   exact (accepts _ _ _ _ _ lifted ld rd accepted).
Qed.
End RecursiveAcceptance.

Section NeutralRecursiveAcceptance.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison) (n : nat).
Local Abbreviation compare := (template_compare_with n (template_compare_worker declarations universes n)).
Hypothesis terms : forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis types : forall Γ A B sa sb,
 typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
 compare (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans A) (trans B) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv A B (tSort sa) ∥.
Hypothesis shortcuts : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 TemplateSyntacticComparison.template_syntax_equal (S n) (trans t) (trans u) = true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Theorem template_neutral_recursive_accepts {Γ ds es k l T U} is_cofix
 (left : typing Σ Γ (template_recursive_source is_cofix ds k) T)
 (right : typing Σ Γ (template_recursive_source is_cofix es l) U)
 (computed : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (trans (template_recursive_source is_cofix ds k))
   (trans (template_recursive_source is_cofix es l)) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv (template_recursive_source is_cofix ds k)
   (template_recursive_source is_cofix es l) T ∥.
Proof.
 assert (step : template_compare_neutral declarations universes (S n) (trans_local Γ)
   (trans (template_recursive_source is_cofix ds k))
   (trans (template_recursive_source is_cofix es l)) =
   if TemplateSyntacticComparison.template_syntax_equal (S n)
     (trans (template_recursive_source is_cofix ds k))
     (trans (template_recursive_source is_cofix es l)) then Some true else
   if Nat.eqb k l then template_compare_recursive_block compare (trans_local Γ)
     (map template_erased_definition ds) (map template_erased_definition es) else Some false).
 { destruct is_cofix; reflexivity. }
 rw step in computed.
 destruct (TemplateSyntacticComparison.template_syntax_equal (S n)
   (trans (template_recursive_source is_cofix ds k))
   (trans (template_recursive_source is_cofix es l))) eqn:shortcut.
 - exact (shortcuts _ _ _ _ _ left right shortcut).
 - destruct (Nat.eqb k l) eqn:indices; [|discriminate].
   apply Nat.eqb_eq in indices. subst l.
   assert (left_context : ∥ wf_local Σ (Γ ,,, fix_context ds) ∥).
   { destruct is_cofix; [exact (cofix_block_context_wf (sq wfΣ) (sq left))|
       exact (fix_block_context_wf (sq wfΣ) (sq left))]. }
   assert (left_data : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds *
       All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥).
   { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) (sq left))|
       exact (fix_block_data (sq wfΣ) (sq left))]. }
   assert (right_data : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) es *
       All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ∥).
   { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) (sq right))|
       exact (fix_block_data (sq wfΣ) (sq right))]. }
   assert (context_trans : trans_local (Γ ,,, fix_context ds) =
       template_fix_context (map template_erased_definition ds) ++ trans_local Γ).
   { change (map trans_decl (fix_context ds ++ Γ) = template_fix_context (map template_erased_definition ds) ++ trans_local Γ). rw map_app.
     change (trans_local (fix_context ds) ++ trans_local Γ = template_fix_context (map template_erased_definition ds) ++ trans_local Γ). now rw trans_fix_context. }
   destruct (template_recursive_block_accepts wfΣ hInj hNorm declarations universes n terms types left_context
     (map_squash fst left_data) (map_squash fst right_data)
     (map_squash snd left_data) (map_squash snd right_data) computed) as [block].
   apply sq. destruct is_cofix.
   + destruct (inversion_tCoFix (wfΣ := wfΣ) left)
       as [decl [local [guard [selected [ltypes [bodies wf_block]]]]]].
     destruct (inversion_tCoFix (wfΣ := wfΣ) right)
       as [decl' [local' [guard' [selected' [types' [bodies' wf_block']]]]]].
     eapply conversion_retype; [exact wfΣ| |exact left].
     eapply cumul_CoFix; eassumption.
   + destruct (inversion_tFix (wfΣ := wfΣ) left)
       as [decl [local [guard [selected [ltypes [bodies wf_block]]]]]].
     destruct (inversion_tFix (wfΣ := wfΣ) right)
       as [decl' [local' [guard' [selected' [types' [bodies' wf_block']]]]]].
     eapply conversion_retype; [exact wfΣ| |exact left].
     eapply cumul_Fix; eassumption.
Qed.
End NeutralRecursiveAcceptance.
