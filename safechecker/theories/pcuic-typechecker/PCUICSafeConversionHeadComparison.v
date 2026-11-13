(* Distributed under the terms of the MIT license. *)
(** * Progress of stopped-head comparison *)
From MetaRocq.Utils Require Import utils.
From Equations Require Import Equations.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICEquality PCUICGlobalEnv PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique PCUICWfUniverses.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComplete PCUICNormalSound PCUICNormalFormEquality PCUICNormalComparisonInduction PCUICComputationalNormalSound.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView PCUICSafeConversionAttemptProperties PCUICSafeConversionHeadProgress PCUICConversionCongruence PCUICSafeConversionCaseProgress.
From MetaRocq.PCUIC Require Import PCUICIndProjCheck.
From MetaRocq.PCUIC Require Import PCUICConversionChain.
From MetaRocq.PCUIC.Conversion Require Import PCUICChainCollapse.
From MetaRocq.PCUIC Require PCUICEraseAnnotations.
From MetaRocq.PCUIC.Conversion Require PCUICTowerNormal.
Section OptionalHeads.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Local Opaque Acc_intro_generator.
Lemma try_origin_function_optional_total (guards : typed_view_attempt (Σ := Σ)) (parent : origin_view_problem (Σ := Σ)) na sa sb dom cod na' sa' sb' dom' cod'
 (shape : parent.(origin_request).(problem_type) = tProd na sa sb dom cod)
 (own_shape : parent.(request_origin).(origin_type) = tProd na' sa' sb' dom' cod')
 (annots : eq_binder_annot na na')
 (sortsA : relevance_of_sort sa = relevance_of_sort sa') (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
 (sortsB : relevance_of_sort sb = relevance_of_sort sb') (wsB : wf_sort Σ sb) (wsB' : wf_sort Σ sb')
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None)
 (left_head : ∥ TypingCertificates.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
 (right_head : ∥ TypingCertificates.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
 (left_guards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_left))
 (right_guards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(origin_request).(problem_right)) :
 try_origin_function_optional wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later <> None.
Proof.
 destruct parent as [[Γ t u A s kind ht hu hs] [Δ R sr own ownSort contexts osorts]]. cbn in *.
 subst A R kind. unfold try_origin_function_optional. cbn.
 destruct (binder_relevance_agree (Σ := Σ) na sa sb na' sa' sb')
   as [[annots' [sortsA' [wA [wA' [sortsB' [wB wB']]]]]]|] eqn:checked.
 - lazymatch goal with
   | |- context [try_compare_origin_function _ _ _ _ _ _ ?request] =>
     exact (try_compare_origin_function_total wfΣ hInj hHeads hNorm hComparison guards request
       na sa sb dom cod na' sa' sb' dom' cod' eq_refl eq_refl annots' sortsA' wA wA' sortsB' wB'
       eq_refl nonproof supported later later_total left_head right_head left_guards right_guards)
   end.
 - exfalso. exact (binder_relevance_agree_present annots sortsA sortsB wsA wsA' wsB wsB' checked).
Qed.
Lemma try_origin_head_rejection_total (guards : typed_view_attempt (Σ := Σ)) (parent : origin_view_problem (Σ := Σ))
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (different : eqb (source_head_tag parent.(origin_request).(problem_left))
    (source_head_tag parent.(origin_request).(problem_right)) = false)
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (ownPositive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 (head : ∥ TypingCertificates.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
 (ownHead : ∥ TypingCertificates.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
 (leftGuards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_left))
 (rightGuards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(origin_request).(problem_right))
 (typeGuards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_type))
 (distinct : var_pair (Σ := Σ) (lift_core parent.(origin_request).(problem_left))
    (lift_core parent.(origin_request).(problem_right)) -> False)
 (ownTypeGuards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(request_origin).(origin_type)) :
 try_origin_head_rejection wfΣ hInj hHeads hNorm hComparison guards parent nonproof <> None.
Proof.
 unfold try_origin_head_rejection.
 eapply boolean_false_check_progress; [exact different|intro tagEvidence].
 destruct (var_pair_test _ _ _) as [pair|distinct']; [exfalso; exact (distinct pair)|].
 destruct (decide_positive_type_typed_using wfΣ hInj hHeads hNorm hComparison guards parent.(origin_request).(problem_type_sorted)) eqn:leftType.
 2: { exfalso. destruct positive as [positive]. exact (decide_positive_type_using_total wfΣ hInj hHeads hNorm hComparison guards typeGuards parent.(origin_request).(problem_type_sorted) positive leftType). }
 destruct (decide_positive_type_typed_using wfΣ hInj hHeads hNorm hComparison guards parent.(request_origin).(origin_type_sorted)) eqn:rightType.
 2: { exfalso. destruct ownPositive as [ownPositiveWitness]. exact (decide_positive_type_using_total wfΣ hInj hHeads hNorm hComparison guards ownTypeGuards parent.(request_origin).(origin_type_sorted) ownPositiveWitness rightType). }
 destruct (guarded_whnf_head_using wfΣ hInj hHeads hNorm hComparison guards _ _ parent.(origin_request).(problem_left_typed)) eqn:leftHead.
 2: { exfalso. destruct head as [head]. exact (guarded_whnf_head_total wfΣ hInj hHeads hNorm hComparison guards leftGuards parent.(origin_request).(problem_left_typed) head leftHead). }
 destruct (guarded_whnf_head_using wfΣ hInj hHeads hNorm hComparison guards _ _ parent.(request_origin).(origin_right_typed)) eqn:rightHead.
 2: { exfalso. destruct ownHead as [ownHeadWitness]. exact (guarded_whnf_head_total wfΣ hInj hHeads hNorm hComparison guards rightGuards parent.(request_origin).(origin_right_typed) ownHeadWitness rightHead). }
 discriminate.
Qed.

(** Two stuck lifts at a sort get an answer. *)
Lemma try_origin_lifts_optional_total (guards : typed_view_attempt (Σ := Σ)) (parent : origin_view_problem (Σ := Σ))
 S S' s s' X t t' Y
 (type_shape : parent.(origin_request).(problem_type) = tSort S)
 (own_shape : parent.(request_origin).(origin_type) = tSort S')
 (left_shape : parent.(origin_request).(problem_left) = tUp s s' X)
 (right_shape : parent.(origin_request).(problem_right) = tUp t t' Y)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None)
 (head : ∥ TypingCertificates.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
 (ownHead : ∥ TypingCertificates.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
 (leftGuards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_left))
 (distinct : var_pair (Σ := Σ) X Y -> False)
 (rightGuards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(origin_request).(problem_right)) :
 try_origin_lifts_optional wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later <> None.
Proof.
 destruct parent as [[Γ l r A sp kind ht hu hs] [Δ R sr own ownSort contexts osorts]]. cbn in *. subst A R l r kind.
 unfold try_origin_lifts_optional.
 cbn [origin_request request_origin problem_context problem_left problem_right problem_type problem_sort problem_kind
   problem_left_typed problem_right_typed problem_type_sorted origin_context origin_type origin_sort
   origin_right_typed origin_type_sorted origin_contexts origin_sorts].
 destruct (guarded_whnf_head_using wfΣ hInj hHeads hNorm hComparison guards _ _ ht) eqn:leftHead.
 2: { exfalso. destruct head as [head]. exact (guarded_whnf_head_total wfΣ hInj hHeads hNorm hComparison guards leftGuards ht head leftHead). }
 destruct (guarded_whnf_head_using wfΣ hInj hHeads hNorm hComparison guards _ _ own) eqn:rightHead.
 2: { exfalso. destruct ownHead as [ownHeadWitness]. exact (guarded_whnf_head_total wfΣ hInj hHeads hNorm hComparison guards rightGuards own ownHeadWitness rightHead). }
 cbv beta iota zeta.
 destruct (var_pair_test _ X Y) as [pair|ordinary]; [exfalso; exact (distinct pair)|].
 cbv beta iota zeta.
 eapply boolean_cases_progress; [intro agree|intro agree; discriminate].
 cbv beta iota zeta.
 destruct (andb_prop _ _ agree) as [eS eS'].
 repeat (cbv beta iota zeta; first
 [ lazymatch goal with |- context [later ?child ?lower] =>
     let r := fresh "answer" in let c := fresh "computed" in
     destruct (later child lower) as [r|] eqn:c; [|exfalso; exact (later_total child lower c)] end
 | lazymatch goal with |- context [retained_value_decision ?q ?v ?a] => destruct (retained_value_decision q v a) end
 | lazymatch goal with |- context [match ?answer with _ => _ end] => destruct answer end ]); try discriminate.
Qed.

(** Once the peels are exhausted, neither type is a stuck lift. *)
Lemma try_origin_peel_lift_stopped (guards : typed_view_attempt (Σ := Σ)) (parent : origin_view_problem (Σ := Σ))
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None)
 (ownGuards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(request_origin).(origin_type))
 (ownHead : ∥ TypingCertificates.whnf Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 (failed : try_origin_peel_lift wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later = None) :
 lift_core parent.(request_origin).(origin_type) = parent.(request_origin).(origin_type).
Proof.
 destruct parent as [[Γ l r A sp kind ht hu hs] [Δ R sr own ownSort contexts osorts]].
 unfold try_origin_peel_lift in failed.
 cbn [origin_request request_origin problem_context problem_left problem_right problem_type problem_sort problem_kind
   problem_left_typed problem_right_typed problem_type_sorted origin_context origin_type origin_sort
   origin_right_typed origin_type_sorted origin_contexts origin_sorts] in *.
 destruct R; try reflexivity. exfalso. cbv beta iota in failed.
 destruct (guarded_whnf_head_using wfΣ hInj hHeads hNorm hComparison guards _ _ ownSort) eqn:stuck.
 - unfold option_map in failed.
   lazymatch type of failed with context [later ?child ?lower] =>
     destruct (later child lower) eqn:computed; [discriminate failed|exact (later_total child lower computed)] end.
 - destruct ownHead as [ownHead].
   exact (guarded_whnf_head_total wfΣ hInj hHeads hNorm hComparison guards ownGuards ownSort ownHead stuck).
Qed.

Lemma try_origin_peel_common_lift_stopped (guards : typed_view_attempt (Σ := Σ)) (parent : origin_view_problem (Σ := Σ))
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None)
 (typeGuards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_type))
 (typeHead : ∥ TypingCertificates.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (failed : try_origin_peel_common_lift wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later = None) :
 lift_core parent.(origin_request).(problem_type) = parent.(origin_request).(problem_type).
Proof.
 destruct parent as [[Γ l r A sp kind ht hu hs] [Δ R sr own ownSort contexts osorts]].
 unfold try_origin_peel_common_lift in failed.
 cbn [origin_request request_origin problem_context problem_left problem_right problem_type problem_sort problem_kind
   problem_left_typed problem_right_typed problem_type_sorted origin_context origin_type origin_sort
   origin_right_typed origin_type_sorted origin_contexts origin_sorts] in *.
 destruct A; try reflexivity. exfalso. cbv beta iota in failed.
 destruct (guarded_whnf_head_using wfΣ hInj hHeads hNorm hComparison guards _ _ hs) eqn:stuck.
 - unfold option_map in failed.
   lazymatch type of failed with context [later ?child ?lower] =>
     destruct (later child lower) eqn:computed; [|exact (later_total child lower computed)] end.
   repeat (cbv beta iota zeta in failed; first
   [ lazymatch type of failed with context [retained_value_decision ?q ?v ?a] => destruct (retained_value_decision q v a) end
   | lazymatch type of failed with context [match ?answer with _ => _ end] => destruct answer end ]); discriminate failed.
 - destruct typeHead as [typeHead].
   exact (guarded_whnf_head_total wfΣ hInj hHeads hNorm hComparison guards typeGuards hs typeHead stuck).
Qed.

Lemma try_origin_value_neutral_total (guards : typed_view_attempt (Σ := Σ)) (parent : origin_view_problem (Σ := Σ))
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None)
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (ownPositive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 (head : ∥ TypingCertificates.whne Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
 (ownHead : ∥ TypingCertificates.whne Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
 (leftGuards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_left))
 (rightGuards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(origin_request).(problem_right))
 (typeGuards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_type))
 (ownTypeGuards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(request_origin).(origin_type)) :
 try_origin_value_neutral wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later <> None.
Proof.
 unfold try_origin_value_neutral.
 destruct (decide_positive_type_typed_using wfΣ hInj hHeads hNorm hComparison guards parent.(origin_request).(problem_type_sorted)) eqn:leftType.
 2: { exfalso. destruct positive as [witness].
   exact (decide_positive_type_using_total wfΣ hInj hHeads hNorm hComparison guards typeGuards parent.(origin_request).(problem_type_sorted) witness leftType). }
 destruct (decide_positive_type_typed_using wfΣ hInj hHeads hNorm hComparison guards parent.(request_origin).(origin_type_sorted)) eqn:rightType.
 2: { exfalso. destruct ownPositive as [witness].
   exact (decide_positive_type_using_total wfΣ hInj hHeads hNorm hComparison guards ownTypeGuards parent.(request_origin).(origin_type_sorted) witness rightType). }
 destruct (guarded_neutral_head_typed_using wfΣ hInj hHeads hNorm hComparison guards _ parent.(origin_request).(problem_left_typed)) eqn:leftHead.
 2: { exfalso. destruct head as [witness].
   exact (guarded_neutral_head_total wfΣ hInj hHeads hNorm hComparison guards leftGuards _ witness leftHead). }
 destruct (guarded_neutral_head_typed_using wfΣ hInj hHeads hNorm hComparison guards _ parent.(request_origin).(origin_right_typed)) eqn:rightHead.
 2: { exfalso. destruct ownHead as [witness].
   exact (guarded_neutral_head_total wfΣ hInj hHeads hNorm hComparison guards rightGuards _ witness rightHead). }
 cbv beta iota zeta.
 lazymatch goal with |- context [later ?child ?lower] =>
   let answer := fresh "answer" in let computed := fresh "computed" in
   destruct (later child lower) as [answer|] eqn:computed;
   [discriminate|exfalso; exact (later_total child lower computed)]
 end.
Qed.

Lemma try_application_components_with_origins_total
    {Γ na sa sb dom cod f a na' sa' sb' dom' cod' f' a' T}
    (hl : ∥ typing Σ Γ (tApp na sa sb dom cod f a) T ∥)
    (hr : ∥ typing Σ Γ (tApp na' sa' sb' dom' cod' f' a') T ∥)
    {Δ R} (own : ∥ typing Σ Δ (tApp na' sa' sb' dom' cod' f' a') R ∥)
    (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
    (annots : eq_binder_annot na na')
    (sortsA : compare_sort Σ Conv sa sa') (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
    (sortsB : compare_sort Σ Conv sb sb') (wsB : wf_sort Σ sb) (wsB' : wf_sort Σ sb')
    (compare : forall q (origin : view_problem_origin q),
      application_request_component Γ na sa sb dom cod f a q ->
      application_origin_component Δ na' sa' sb' dom' cod' f' a' q origin -> option (retained_view_result q))
 (compare_total : forall q o left right, compare q o left right <> None) :
 try_application_components_with_origins wfΣ hInj hNorm hComparison hl hr own contexts annots sortsA wsA wsA' sortsB wsB wsB' compare <> None.
Proof.
 unfold try_application_components_with_origins. cbn beta iota zeta.
 repeat (cbn beta iota zeta; first
 [ solve [discriminate]
 | lazymatch goal with |- context [compare ?q ?o ?l ?r] =>
     let answer := fresh "answer" in let computed := fresh "computed" in
     destruct (compare q o l r) as [answer|] eqn:computed;
     [|exfalso; exact (compare_total q o l r computed)] end
 | lazymatch goal with |- context [retained_value_decision ?q ?value ?answer] =>
     destruct (retained_value_decision q value answer) end
 | progress cbn [option_map]
 | lazymatch goal with |- context [match ?answer with _ => _ end] => destruct answer end
 ]); discriminate.
Qed.

End OptionalHeads.

Lemma neutral_heads_fix_agree t u : neutral_heads_eqb t u = true ->
 PCUICNormalSyntax.isFixApp t = PCUICNormalSyntax.isFixApp u.
Proof.
 revert u. induction t; intros other same; destruct other; cbn [neutral_heads_eqb] in same; try discriminate same; try reflexivity.
 change (PCUICNormalSyntax.isFixApp (mkApp (mk_app_annot na sA sB t1 t2 t4) t3) =
   PCUICNormalSyntax.isFixApp (mkApp (mk_app_annot na0 sA0 sB0 other1 other2 other4) other3)).
 unfold PCUICNormalSyntax.isFixApp. rewrite !head_tapp.
 apply IHt3. exact same.
Qed.
Lemma boolean_check_none_true {X : Type} (test : bool)
 (yes : test = true -> option X) (no : test = false -> option X)
 (no_total : forall checked, no checked <> None)
 (failed : (if test as actual return test = actual -> option X then yes else no) eq_refl = None) :
 test = true.
Proof. destruct test; [reflexivity|exfalso; exact (no_total eq_refl failed)]. Qed.
Section NeutralShapeFacts.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥).
Lemma reject_origin_neutral_none (parent : origin_view_problem (Σ := Σ))
 (failed : reject_origin_neutral_agreement parent = None) :
 neutral_heads_eqb parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) = true /\
 reject_neutral_metadata (Σ := Σ) parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) = None /\
 reject_application_annotations parent.(origin_request).(problem_left_typed) parent.(origin_request).(problem_right_typed) = None.
Proof.
 unfold reject_origin_neutral_agreement in failed.
 destruct (reject_neutral_metadata _ _ _) as [refuted|] eqn:metadata; [discriminate failed|].
 destruct (reject_application_annotations _ _) as [refuted|] eqn:annotations; [discriminate failed|].
 assert (heads : neutral_heads_eqb parent.(origin_request).(problem_left) parent.(origin_request).(problem_right) = true).
 { eapply boolean_check_none_true in failed; [exact failed|intros; discriminate]. }
 repeat split; assumption || reflexivity.
Qed.
Lemma reject_neutral_metadata_none Γ t u (failed : reject_neutral_metadata (Σ := Σ) Γ t u = None) :
 neutral_metadata_agree (Σ := Σ) t u = true.
Proof.
 unfold reject_neutral_metadata in failed.
 eapply boolean_check_none_true in failed; [exact failed|intros; discriminate].
Qed.
End NeutralShapeFacts.

Section NeutralApplication.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Local Opaque Acc_intro_generator.
Lemma try_origin_neutral_application_optional_total (parent : origin_view_problem (Σ := Σ))
 na sa sb dom cod f arg na' sa' sb' dom' cod' f' arg'
 (left_shape : parent.(origin_request).(problem_left) = tApp na sa sb dom cod f arg)
 (right_shape : parent.(origin_request).(problem_right) = tApp na' sa' sb' dom' cod' f' arg')
 (annots : eq_binder_annot na na')
 (sortsA : compare_sort Σ Conv sa sa') (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
 (sortsB : compare_sort Σ Conv sb sb') (wsB : wf_sort Σ sb) (wsB' : wf_sort Σ sb')
 (nonfix : PCUICNormalSyntax.isFixApp f = false) (nonfix' : PCUICNormalSyntax.isFixApp f' = false)
 (neutral : parent.(origin_request).(problem_kind) = CompareNeutral)
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None) :
 try_origin_neutral_application_optional wfΣ hInj hHeads hNorm hComparison parent neutral supported later <> None.
Proof.
 destruct parent as [[Γ t u A s kind ht hu hs] [Δ R sr own ownSort contexts osorts]]. cbn in *.
 subst t u kind. unfold try_origin_neutral_application_optional.
 cbn [origin_request request_origin problem_context problem_left problem_right problem_type problem_sort problem_kind
   problem_left_typed problem_right_typed problem_type_sorted origin_context origin_type origin_sort
   origin_right_typed origin_type_sorted origin_contexts origin_sorts].
 destruct (binder_sorts_agree (Σ := Σ) na sa sb na' sa' sb')
   as [[annots' [sortsA' [wA [wA' [sortsB' [wB wB']]]]]]|] eqn:checked.
 2: { exfalso. exact (binder_sorts_agree_present annots sortsA sortsB wsA wsA' wsB wsB' checked). }
 eapply boolean_false_check_progress; [exact nonfix|intro fixEvidence].
 eapply boolean_false_check_progress; [exact nonfix'|intro ownFixEvidence].
 cbn beta iota zeta.
 lazymatch goal with
 | |- context [try_application_components_with_origins ?w ?wi ?wn ?wc ?hl ?hr ?ho ?ctx ?ann ?sA ?wa ?wa' ?sB ?wb ?wb' ?compare] =>
   let result := fresh "result" in let computed := fresh "computed" in
   destruct (try_application_components_with_origins w wi wn wc hl hr ho ctx ann sA wa wa' sB wb wb' compare)
     as [result|] eqn:computed;
   [destruct result as [yes|[error no]]; discriminate|exfalso;
    eapply (try_application_components_with_origins_total w wi wn wc hl hr ho ctx ann sA wa wa' sB wb wb' compare);
    [intros q origin left right;
     lazymatch goal with |- later ?child ?lower <> None => exact (later_total child lower) end
    |exact computed]]
 end.
Qed.
End NeutralApplication.

Section NeutralEliminators.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Local Opaque Acc_intro_generator.
Lemma instance_agree_total inst inst' (related : cmp_universe_instance (compare_universe Σ Conv) inst inst') :
 instance_agree (Σ := Σ) inst inst' <> None.
Proof.
 unfold instance_agree. destruct (eq_dec inst' inst); [discriminate|].
 eapply boolean_check_progress; [now apply normal_instance_eqb_spec|intros; discriminate].
Qed.
Lemma try_origin_neutral_frame_neutral_total (guards : typed_view_attempt (Σ := Σ)) (parent : origin_view_problem (Σ := Σ))
 (neutral : parent.(origin_request).(problem_kind) = CompareNeutral)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported parent) :
 try_origin_neutral_frame wfΣ hInj hHeads hNorm hComparison guards parent supported <> None.
Proof.
 destruct parent as [[Γ t u A s kind ht hu hs] [Δ R sr own ownSort contexts osorts]]. cbn in *. subst kind.
 unfold try_origin_neutral_frame. cbn.
 eapply boolean_false_check_progress; [exact nonproof|intros; discriminate].
Qed.
Lemma try_origin_projection_neutral_total (guards : typed_view_attempt (Σ := Σ)) (parent : origin_view_problem (Σ := Σ))
 pr inst pars ps c inst' pars' ps' c' md id cd pd
 (shape : parent.(origin_request).(problem_left) = tProj pr inst pars ps c)
 (right_shape : parent.(origin_request).(problem_right) = tProj pr inst' pars' ps' c')
 (declared : declared_projection Σ pr md id cd pd)
 (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst')
 (sorts : compare_sort Σ Conv ps ps') (ws' : wf_sort Σ ps')
 (neutral : parent.(origin_request).(problem_kind) = CompareNeutral)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None) :
 try_origin_projection_optional wfΣ hInj hHeads hNorm hComparison guards parent supported later <> None.
Proof.
 destruct parent as [[Γ t u A s kind ht hu hs] [Δ R sr own ownSort contexts osorts]]. cbn in *. subst t u kind.
 unfold try_origin_projection_optional.
 cbn [origin_request request_origin problem_context problem_left problem_right problem_type problem_sort problem_kind
   problem_left_typed problem_right_typed problem_type_sorted origin_context origin_type origin_sort
   origin_right_typed origin_type_sorted origin_contexts origin_sorts].
 eapply boolean_check_progress; [apply eqb_refl|intro fieldEvidence].
 destruct (instance_agree (Σ := Σ) inst inst') as [related|] eqn:instanceCheck.
 2: { exfalso. exact (instance_agree_total inst inst' instances instanceCheck). }
 eapply boolean_check_progress; [now apply normal_sort_eqb_spec|intro sortEvidence].
 destruct (wf_sort_dec (Σ := Σ) ps') as [sorted|notSorted]; [|contradiction].
 eapply option_pair_check_progress; [exact (head_declared_inductive_lookup wfΣ _ _ _ (proj1 (proj1 declared)))|intro lookup].
 eapply option_check_progress; [exact (proj2 (proj1 declared))|intro ctor].
 eapply option_check_progress; [exact (proj1 (proj2 declared))|intro projection].
 eapply boolean_check_progress; [rewrite (proj2 (proj2 declared)); apply eqb_refl|intro npars].
 cbn beta iota zeta.
 lazymatch goal with |- context [try_origin_neutral_frame ?w ?inj ?quot ?norm ?comp ?g ?p ?support] =>
   let frame := fresh "frame" in let computed := fresh "computed" in
   destruct (try_origin_neutral_frame w inj quot norm comp g p support) as [frame|] eqn:computed;
   [|exfalso; exact (try_origin_neutral_frame_neutral_total g p eq_refl nonproof support computed)]
 end.
 lazymatch goal with
 | |- context [try_compare_origin_projection ?w ?inj ?quot ?norm ?comp ?p ?pr ?inst ?pars ?ps ?c ?inst' ?pars' ?ps' ?c' ?md ?id ?cd ?pd ?shape ?right ?decl ?instances ?sorts ?sorted ?frame ?support ?next] =>
   let result := fresh "result" in let computed := fresh "computed" in
   destruct (try_compare_origin_projection w inj quot norm comp p pr inst pars ps c inst' pars' ps' c' md id cd pd shape right decl instances sorts sorted frame support next)
     as [result|] eqn:computed;
   [discriminate|exfalso;
    exact (try_compare_origin_projection_total w inj quot norm comp p pr inst pars ps c inst' pars' ps' c' md id cd pd shape right decl instances sorts sorted frame support next later_total computed)]
 end.
Qed.
Lemma try_origin_case_neutral_total (guards : typed_view_attempt (Σ := Σ)) (parent : origin_view_problem (Σ := Σ))
 ci p c brs p' c' brs' md id
 (shape : parent.(origin_request).(problem_left) = tCase ci p c brs)
 (right_shape : parent.(origin_request).(problem_right) = tCase ci p' c' brs')
 (declared : declared_inductive Σ ci.(ci_ind) md id)
 (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
 (relevances : relevance_of_sort p.(psort) = relevance_of_sort p'.(psort)) (lengths : #|brs'| = #|brs|)
 (neutral : parent.(origin_request).(problem_kind) = CompareNeutral)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None)
 (el_total_plain : forall st below accessible,
   el_compare wfΣ hInj hHeads hNorm hComparison (fun _ _ _ _ _ _ _ _ => None) parent supported later
     st below accessible <> None) :
 try_origin_case_optional wfΣ hInj hHeads hNorm hComparison guards parent supported later <> None.
Proof.
 destruct parent as [[Γ t u A s kind ht hu hs] [Δ R sr own ownSort contexts osorts]]. cbn in *. subst t u kind.
 unfold try_origin_case_optional.
 cbn [origin_request request_origin problem_context problem_left problem_right problem_type problem_sort problem_kind
   problem_left_typed problem_right_typed problem_type_sorted origin_context origin_type origin_sort
   origin_right_typed origin_type_sorted origin_contexts origin_sorts].
 eapply boolean_check_progress; [apply eqb_refl|intro info].
 destruct (instance_agree (Σ := Σ) p.(puinst) p'.(puinst)) as [related|] eqn:instanceCheck.
 2: { exfalso. exact (instance_agree_total _ _ instances instanceCheck). }
 eapply boolean_check_progress; [rewrite relevances; apply eqb_refl|intro sortEvidence].
 eapply boolean_check_progress; [rewrite lengths; apply eqb_refl|intro branchLengths].
 eapply option_pair_check_progress; [exact (head_declared_inductive_lookup wfΣ _ _ _ declared)|intro lookup].
 eapply boolean_false_check_progress; [exact nonproof|intro relevant].
 cbn beta iota zeta.
 lazymatch goal with
 | |- context [try_compare_origin_cases ?w ?inj ?quot ?norm ?comp ?g ?parent ?ci ?p ?c ?brs ?p' ?c' ?brs' ?md ?id ?shape ?right ?decl ?instances ?sorts ?len ?np ?pos ?ownPos ?neutralL ?neutralR ?support ?next] =>
   let result := fresh "result" in let computed := fresh "computed" in
   destruct (try_compare_origin_cases w inj quot norm comp g parent ci p c brs p' c' brs' md id shape right decl instances sorts len np pos ownPos neutralL neutralR support next)
     as [result|] eqn:computed;
   [destruct result as [yes|[error no]]; discriminate|exfalso;
    exact (try_compare_origin_cases_total w inj quot norm comp g parent ci p c brs p' c' brs' md id shape right decl instances sorts len np pos ownPos neutralL neutralR support next later_total el_total_plain computed)]
 end.
Qed.

End NeutralEliminators.

Section NeutralLeaves.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Local Opaque Acc_intro_generator.
Lemma try_origin_neutral_rejection_neutral_total (guards : typed_view_attempt (Σ := Σ)) (parent : origin_view_problem (Σ := Σ))
 (neutral : parent.(origin_request).(problem_kind) = CompareNeutral)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (present : reject_origin_neutral_agreement parent <> None) :
 try_origin_neutral_rejection wfΣ hInj hHeads hNorm hComparison guards parent nonproof <> None.
Proof.
 destruct parent as [[Γ t u A s kind ht hu hs] [Δ R sr own ownSort contexts osorts]]. cbn in *. subst kind.
 unfold try_origin_neutral_rejection.
 lazymatch goal with |- context [reject_origin_neutral_agreement ?p] =>
   destruct (reject_origin_neutral_agreement p) as [[error no]|] eqn:checked;
   [discriminate|exfalso; apply present; reflexivity]
 end.
Qed.
Lemma try_origin_leaf_sort_total (parent : origin_view_problem (Σ := Σ)) s s'
 (left : parent.(origin_request).(problem_left) = tSort s)
 (right : parent.(origin_request).(problem_right) = tSort s') :
 try_origin_leaf wfΣ hInj hHeads hNorm parent <> None.
Proof.
 destruct parent as [[Γ t u A sr kind ht hu hs] [Δ R ss own ownSort contexts osorts]]. cbn in *. subst t u.
 unfold try_origin_leaf, try_sort_conversion.
 cbn [origin_request request_origin problem_left problem_right problem_left_typed problem_right_typed]. discriminate.
Qed.
Lemma try_origin_leaf_const_total (parent : origin_view_problem (Σ := Σ)) name inst inst' decl
 (left : parent.(origin_request).(problem_left) = tConst name inst)
 (right : parent.(origin_request).(problem_right) = tConst name inst')
 (declared : declared_constant Σ name decl)
 (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst') :
 try_origin_leaf wfΣ hInj hHeads hNorm parent <> None.
Proof.
 assert (lookup : lookup_env Σ name = Some (ConstantDecl decl)).
 { destruct wfΣ as [w]. unshelve eapply declared_constant_to_gen in declared; tea. }
 destruct parent as [[Γ t u A sr kind ht hu hs] [Δ R ss own ownSort contexts osorts]]. cbn in *. subst t u.
 unfold try_origin_leaf, try_sort_conversion.
 cbn [origin_request request_origin problem_left problem_right problem_left_typed problem_right_typed].
 eapply boolean_check_progress; [apply eqb_refl|intro family].
 destruct (instance_agree (Σ := Σ) inst inst') as [related|] eqn:checked.
 2: { exfalso.
   assert (available : instance_agree (Σ := Σ) inst inst' <> None).
   { unfold instance_agree. destruct (Classes.eq_dec inst' inst); [discriminate|].
     eapply boolean_check_progress; [now apply normal_instance_eqb_spec|intros; discriminate]. }
   exact (available checked). }
 eapply option_check_progress; [exact lookup|intro looked]. discriminate.
Qed.
End NeutralLeaves.

Lemma relevance_of_nonproof (s : sort) (nonproof : Sort.is_sprop s = false) : relevance_of_sort s = Relevant.
Proof. destruct s; cbn in nonproof |- *; try discriminate; reflexivity. Qed.
Section PositiveHeads.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Lemma positive_type_of_certificate Γ A nA s
 (normal : TypingCertificates.deep_type_whnf Σ Γ A nA s)
 (nonproof : Sort.is_sprop s = false)
 (nonfunction : match A with tProd _ _ _ _ _ => False | _ => True end)
 (nonlift : match A with tUp _ _ _ => False | _ => True end)
 (nonrecord : forall i inst args md id, A = tInd i inst args -> declared_inductive Σ i md id -> eta_record id = false) :
 ∥ declarative_positive_type Σ Γ A ∥.
Proof.
 unfold TypingCertificates.deep_type_whnf in normal. depelim normal.
 - exact (sq (dpt_sort Σ Γ _)).
 - contradiction.
 - apply sq. eapply dpt_ind; [exact d|eapply nonrecord; reflexivity || exact d|].
   apply relevance_of_nonproof.
   match goal with e : normal_sort_eqb _ _ _ = true |- _ =>
     pose proof (PCUICNormalComplete.compare_sort_is_prop (Σ := Σ)  _ _
       (proj1 (normal_sort_eqb_spec Σ _ _) e)) as relevance end.
   rewrite <- relevance. exact nonproof.
 - apply sq. eapply dpt_ind; [exact d|eapply nonrecord; reflexivity || exact d|].
   apply relevance_of_nonproof.
   match goal with e : normal_sort_eqb _ _ _ = true |- _ =>
     pose proof (PCUICNormalComplete.compare_sort_is_prop (Σ := Σ)  _ _
       (proj1 (normal_sort_eqb_spec Σ _ _) e)) as relevance end.
   rewrite <- relevance. exact nonproof.
 - apply sq. eapply dpt_neutral; [eassumption|eassumption|apply relevance_of_nonproof; exact nonproof].
 - contradiction.
Qed.
Lemma positive_neutral_of_tag Γ t A s
 (typed : ∥ typing Σ Γ t A ∥) (sorted : ∥ typing Σ Γ A (tSort s) ∥)
 (nonproof : Sort.is_sprop s = false) (positive : ∥ declarative_positive_type Σ Γ A ∥)
 (head : ∥ TypingCertificates.whnf Σ Γ t ∥) (tag : source_head_tag t = 6) :
 ∥ TypingCertificates.whne Σ Γ t ∥.
Proof.
 pose proof (positive_type_head wfΣ positive) as [stable [nonfunction nonrecord]].
 destruct (typed_stable_normal wfΣ hInj hHeads hNorm hComparison Γ t A s typed sorted nonproof stable head) as [[n [nA normal]]].
 unfold TypingCertificates.deep_normal_whnf in normal. depelim normal;
   try (cbn [source_head_tag] in tag; discriminate tag).
 - contradiction.
 - exfalso. specialize (nonrecord ind u params mdecl idecl eq_refl (declared_constructor_inductive' d)). congruence.
 - rewrite cofix_source_head_tag in tag. discriminate tag.
 - pose proof wfΣ as [w]. exact (sq (PCUICNormalComplete.normal_derivation_neutral_whne w normal2)).
 - (* a lifted type is not positive *)
   cbn in nonfunction. contradiction.
Qed.
Lemma neutral_type_positive_in_context Γ Δ A s
 (typed : ∥ typing Σ Γ A (tSort s) ∥) (ownTyped : ∥ typing Σ Δ A (tSort s) ∥)
 (head : ∥ TypingCertificates.whne Σ Γ A ∥)
 (nonproof : Sort.is_sprop s = false) (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥) :
 ∥ declarative_positive_type Σ Δ A ∥.
Proof.
 assert (ownHead : ∥ TypingCertificates.whne Σ Δ A ∥).
 { eapply (positive_neutral_context_conversion wfΣ hInj hHeads hNorm hComparison);
     [exact typed|exact (sorted_sort wfΣ typed)|exact head|constructor; apply dpt_sort
     |apply successor_sort_nonproof|exact contexts|exact (typing_context ownTyped)]. }
 destruct ownHead as [ownNeutral], ownTyped as [ownType]. apply sq.
 exact (dpt_neutral Σ Δ A s ownNeutral ownType (relevance_of_nonproof s nonproof)).
Qed.
Lemma origin_positive_own (parent : origin_view_problem (Σ := Σ))
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (agreement : ∥ deep_type_ctor_agree Σ parent.(origin_request).(problem_context)
   parent.(origin_request).(problem_type) parent.(request_origin).(origin_type) ∥)
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (ownCore : lift_core parent.(request_origin).(origin_type) = parent.(request_origin).(origin_type)) :
 ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥.
Proof.
 assert (ownNonproof : Sort.is_sprop parent.(request_origin).(origin_sort) = false).
 { rewrite (origin_relevance wfΣ hInj hNorm parent.(request_origin)). exact nonproof. }
 pose proof (origin_sorted_common wfΣ parent.(request_origin)) as commonSorted.
 destruct parent as [[Γ t u A s kind ht hu hs] [Δ R sr own ownSort contexts osorts]]. cbn in *.
 destruct positive as [positive], agreement as [agreement].
 destruct positive as [sl|i inst args md id declared nonrecord relevant|T ts neutralHead sourceType relevant].
 - depelim agreement.
   + exact (sq (dpt_sort Σ Δ _)).
   + exfalso. eapply deep_whne_not_sort; eassumption.
   + exfalso. match goal with l : lift_pair _ _ _ _ |- _ => depelim l end.
 - depelim agreement.
   + apply sq. eapply dpt_ind; [exact declared|exact nonrecord|].
     rewrite relevance_subst_eq. rewrite relevance_subst_eq in relevant. exact relevant.
   + exfalso. eapply deep_whne_not_ind; eassumption.
   + (* a node of a movable block: the own type is not a lift *)
     match goal with l : lift_pair _ _ _ _ |- _ => depelim l end.
     * apply sq. eapply dpt_ind; [exact declared|exact nonrecord|].
       rewrite relevance_subst_eq. rewrite relevance_subst_eq in relevant. exact relevant.
     * exfalso. cbn in ownCore. discriminate ownCore.
 - depelim agreement.
   all: try solve [pose proof (PCUICNormalComplete.whne_not_value_former _ _ neutralHead) as impossible; discriminate impossible].
   eapply (neutral_type_positive_in_context Γ Δ _ sr); [exact commonSorted|exact ownSort|constructor; eassumption|exact ownNonproof|exact contexts].
 all: exfalso.
 all: try solve [exact (PCUICNormalSound.certified_whne_not_up _ _ _ _ _ neutralHead)].
 all: match goal with l : lift_pair _ _ _ _ |- _ => depelim l end.
 all: try solve [exact (PCUICNormalSound.certified_whne_not_up _ _ _ _ _ neutralHead)].
 all: eapply deep_whne_not_ind; eassumption.
Qed.


Lemma typed_type_head_certificate Γ A s
 (typed : ∥ typing Σ Γ A (tSort s) ∥) (head : ∥ TypingCertificates.whnf Σ Γ A ∥) :
 ∥ ∑ n, TypingCertificates.deep_type_whnf Σ Γ A n s ∥.
Proof.
 pose proof hNorm as [norm]. pose proof wfΣ as [w]. pose proof typed as [source].
 pose proof (sorted_sort wfΣ typed) as [sorted].
 destruct (@TypingCertificates.deep_type_normalization_in cf gc Σ norm Γ A (tSort s) (Sort.super s) source sorted)
   as [nS [n normal]].
 pose (typeNormal := PCUICNormalComplete.deep_normal_sort_type w normal).
 destruct (retained_type_head wfΣ hInj hHeads hNorm hComparison Γ A A s n typeNormal
   (sq (TypingCertificates.dn_red_refl Σ Γ A)) head) as [endpoint below].
 exact (sq (existT _ n endpoint)).
Qed.


End PositiveHeads.

Section ValueHeads.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Local Opaque Acc_intro_generator.
Lemma try_origin_record_optional_total (guards : typed_view_attempt (Σ := Σ)) (parent : origin_view_problem (Σ := Σ))
 ind inst args inst' args' md id cd
 (shape : parent.(origin_request).(problem_type) = tInd ind inst args)
 (own_shape : parent.(request_origin).(origin_type) = tInd ind inst' args')
 (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst')
 (declared : declared_constructor Σ (ind,0) md id cd) (record : eta_record id = true)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None)
 (left_head : ∥ TypingCertificates.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
 (right_head : ∥ TypingCertificates.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
 (left_guards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_left))
 (right_guards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(origin_request).(problem_right)) :
 try_origin_record_optional wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later <> None.
Proof.
 destruct parent as [[Γ t u A s kind ht hu hs] [Δ R sr own ownSort contexts osorts]]. cbn in *. subst A R kind.
 unfold try_origin_record_optional.
 cbn [origin_request request_origin problem_context problem_left problem_right problem_type problem_sort problem_kind
   problem_left_typed problem_right_typed problem_type_sorted origin_context origin_type origin_sort
   origin_right_typed origin_type_sorted origin_contexts origin_sorts].
 eapply boolean_check_progress; [apply eqb_refl|intro family].
 destruct (instance_agree (Σ := Σ) inst inst') as [related|] eqn:instanceCheck.
 2: { exfalso. exact (instance_agree_total inst inst' instances instanceCheck). }
 eapply option_pair_check_progress; [exact (head_declared_inductive_lookup wfΣ _ _ _ (proj1 declared))|intro lookup].
 eapply option_check_progress; [exact (proj2 declared)|intro ctor].
 eapply boolean_check_progress; [exact record|intro recordEvidence].
 lazymatch goal with
 | |- context [try_compare_origin_record ?w ?inj ?quot ?norm ?comp ?g ?p ?ind ?inst ?args ?inst' ?args' ?md ?id ?cd ?shape ?own_shape ?instances ?declared ?record ?value ?np ?support ?next] =>
   exact (try_compare_origin_record_total w inj quot norm comp g p ind inst args inst' args' md id cd shape own_shape instances declared record value np support next later_total left_head right_head left_guards right_guards)
 end.
Qed.
Lemma try_origin_products_optional_total (parent : origin_view_problem (Σ := Σ))
    na sa sb dom cod na' sa' sb' dom' cod' S S'
    (type_shape : parent.(origin_request).(problem_type) = tSort S)
    (own_shape : parent.(request_origin).(origin_type) = tSort S')
    (left_shape : parent.(origin_request).(problem_left) = tProd na sa sb dom cod)
    (right_shape : parent.(origin_request).(problem_right) = tProd na' sa' sb' dom' cod')
    (annots : eq_binder_annot na na')
    (sortsA : compare_sort Σ Conv sa sa') (wsA : wf_sort Σ sa) (wsA' : wf_sort Σ sa')
    (sortsB : compare_sort Σ Conv sb sb') (wsB : wf_sort Σ sb) (wsB' : wf_sort Σ sb')
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None) :
 try_origin_products_optional wfΣ hInj hHeads hNorm hComparison parent value nonproof supported later <> None.
Proof.
 destruct parent as [[Γ t u A s kind ht hu hs] [Δ R sr own ownSort contexts osorts]]. cbn in *. subst A R kind t u.
 unfold try_origin_products_optional.
 cbn [origin_request request_origin problem_context problem_left problem_right problem_type problem_sort problem_kind
   problem_left_typed problem_right_typed problem_type_sorted origin_context origin_type origin_sort
   origin_right_typed origin_type_sorted origin_contexts origin_sorts].
 destruct (binder_sorts_agree (Σ := Σ) na sa sb na' sa' sb')
   as [[annots' [sortsA' [wA [wA' [sortsB' [wB wB']]]]]]|] eqn:checked.
 2: { exfalso. exact (binder_sorts_agree_present annots sortsA sortsB wsA wsA' wsB wsB' checked). }
 lazymatch goal with
 | |- try_compare_origin_products ?w ?inj ?quot ?norm ?comp ?p ?na ?sa ?sb ?dom ?cod ?na' ?sa' ?sb' ?dom' ?cod' ?S ?S' ?shape ?own ?left ?right ?ann ?sA ?wa ?wa' ?sB ?wb ?wb' ?mode ?np ?sup ?next <> None =>
   exact (try_compare_origin_products_total w inj quot norm comp p na sa sb dom cod na' sa' sb' dom' cod' S S' shape own left right ann sA wa wa' sB wb wb' mode np sup next later_total)
 end.
Qed.

Lemma compare_prim_values_total Γ A vs0 ws0 compare err
  (compare_total : forall v w hv hw, compare v w hv hw <> None) :
  forall vs ws hv hw, compare_prim_values (Σ := Σ) Γ A vs0 ws0 compare err vs ws hv hw <> None.
Proof.
 induction vs as [|v vs IH]; intros [|w ws] hv hw; cbn [compare_prim_values]; try discriminate.
 destruct (compare v w _ _) as [[head|e no]|] eqn:computed; [| |exfalso; exact (compare_total _ _ _ _ computed)].
 2: discriminate.
 destruct (compare_prim_values Γ A vs0 ws0 compare err vs ws _ _) as [[tail|e no]|] eqn:rest;
   [discriminate|discriminate|exfalso; exact (IH _ _ _ rest)].
Qed.

Lemma try_origin_prim_optional_total (guards : typed_view_attempt (Σ := Σ)) (parent : origin_view_problem (Σ := Σ)) p p'
    (left_shape : parent.(origin_request).(problem_left) = tPrim p)
    (right_shape : parent.(origin_request).(problem_right) = tPrim p')
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (later_total : forall child lower, later child lower <> None)
    (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
    (ownPositive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
    (typeGuards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_type))
    (ownTypeGuards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(request_origin).(origin_type)) :
  try_origin_prim_optional wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later <> None.
Proof.
 destruct parent as [[Γ t u A s kind ht hu hs] [Δ R sr own ownSort contexts osorts]]. cbn in *. subst kind t u.
 unfold try_origin_prim_optional.
 cbn [origin_request request_origin problem_context problem_left problem_right problem_type problem_sort problem_kind
   problem_left_typed problem_right_typed problem_type_sorted origin_context origin_type origin_sort
   origin_right_typed origin_type_sorted origin_contexts origin_sorts].
 destruct (decide_positive_type_typed_using wfΣ hInj hHeads hNorm hComparison guards hs) eqn:leftType.
 2: { exfalso. destruct positive as [witness].
   exact (decide_positive_type_using_total wfΣ hInj hHeads hNorm hComparison guards typeGuards hs witness leftType). }
 destruct (decide_positive_type_typed_using wfΣ hInj hHeads hNorm hComparison guards ownSort) eqn:rightType.
 2: { exfalso. destruct ownPositive as [witness].
   exact (decide_positive_type_using_total wfΣ hInj hHeads hNorm hComparison guards ownTypeGuards ownSort witness rightType). }
 destruct p as [tag m]; destruct m as [i|fl|st|a]; destruct p' as [tag' m']; destruct m' as [i'|fl'|st'|a'];
   cbv beta iota zeta; try discriminate.
 - destruct (ReflectEq.eqb_specT i i'); discriminate.
 - destruct (ReflectEq.eqb_specT fl fl'); discriminate.
 - destruct (prim_string_eq_dec st st'); discriminate.
 - destruct (bool_dec_eq (normal_universe_eqb Σ a.(array_universe) a'.(array_universe))) as [eU|eU]; [|discriminate].
   unfold try_compare_origin_prim_array. cbv beta iota zeta.
   lazymatch goal with |- context [later ?child ?lower] =>
     destruct (later child lower) as [resT|] eqn:cT; [|exfalso; exact (later_total child lower cT)] end.
   cbv beta iota zeta.
   lazymatch goal with |- context [retained_value_decision ?q ?v ?r] =>
     destruct (retained_value_decision q v r) as [convT|eT noT]; [|discriminate] end.
   cbv beta iota zeta.
   lazymatch goal with |- context [later ?child ?lower] =>
     destruct (later child lower) as [resD|] eqn:cD; [|exfalso; exact (later_total child lower cD)] end.
   cbv beta iota zeta.
   lazymatch goal with |- context [retained_value_decision ?q ?v ?r] =>
     destruct (retained_value_decision q v r) as [convD|eD noD]; [|discriminate] end.
   cbv beta iota zeta.
   lazymatch goal with |- context [compare_prim_values ?G ?B ?vs0 ?ws0 ?cmp ?err ?vs ?ws ?hv ?hw] =>
     destruct (compare_prim_values G B vs0 ws0 cmp err vs ws hv hw) as [[|]|] eqn:walk; [discriminate|discriminate|];
     exfalso; refine (compare_prim_values_total G B vs0 ws0 cmp err _ vs ws hv hw walk);
     intros v w hv' hw'; cbv beta zeta; unfold option_map;
     lazymatch goal with |- context [later ?child ?lower] =>
       destruct (later child lower) eqn:cV; [discriminate|exfalso; exact (later_total child lower cV)] end
   end.
Qed.
Lemma try_origin_inductive_optional_total (parent : origin_view_problem (Σ := Σ)) ind inst args inst' args' md id S0 S1
    (shape : parent.(origin_request).(problem_left) = tInd ind inst args)
    (right_shape : parent.(origin_request).(problem_right) = tInd ind inst' args')
    (type_shape : parent.(origin_request).(problem_type) = tSort S0)
    (own_shape : parent.(request_origin).(origin_type) = tSort S1)
    (declared : declared_inductive Σ ind md id)
    (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst')
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (later_total : forall child lower, later child lower <> None) :
 try_origin_inductive_optional wfΣ hInj hHeads hNorm hComparison parent value nonproof supported later <> None.
Proof.
 destruct parent as [[Γ t u A s kind ht hu hs] [Δ R sr own ownSort contexts osorts]]. cbn in *. subst A R kind t u.
 unfold try_origin_inductive_optional.
 cbn [origin_request request_origin problem_context problem_left problem_right problem_type problem_sort problem_kind
   problem_left_typed problem_right_typed problem_type_sorted origin_context origin_type origin_sort
   origin_right_typed origin_type_sorted origin_contexts origin_sorts].
 eapply boolean_check_progress; [apply eqb_refl|intro family].
 eapply option_pair_check_progress; [exact (head_declared_inductive_lookup wfΣ _ _ _ declared)|intro lookup].
 destruct (instance_agree (Σ := Σ) inst inst') as [related|] eqn:checked.
 2: { exfalso. exact (instance_agree_total inst inst' instances checked). }
 lazymatch goal with
 | |- try_compare_origin_inductive ?w ?inj ?quot ?norm ?comp ?p ?ind ?inst ?args ?inst' ?args' ?md ?id ?S ?S' ?shape ?right ?type_shape ?own_shape ?decl ?instances ?mode ?np ?sup ?next <> None =>
   exact (try_compare_origin_inductive_total w inj quot norm comp p ind inst args inst' args' md id S S' shape right type_shape own_shape decl instances mode np sup next later_total)
 end.
Qed.
Lemma try_origin_constructor_optional_total (parent : origin_view_problem (Σ := Σ)) ind k inst args inst' args' md id cd result_inst params own_inst own_params
    (shape : parent.(origin_request).(problem_left) = tConstruct ind k inst args)
    (right_shape : parent.(origin_request).(problem_right) = tConstruct ind k inst' args')
    (type_shape : parent.(origin_request).(problem_type) = tInd ind result_inst params)
    (own_shape : parent.(request_origin).(origin_type) = tInd ind own_inst own_params)
    (declared : declared_constructor Σ (ind,k) md id cd)
    (nonrecord : eta_record id = false)
    (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst' \/
      exists v, ind_var ind md id = Some v)
    (value : parent.(origin_request).(problem_kind) = CompareValue)
    (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
    (supported : origin_forest_supported parent)
    (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
    (later_total : forall child lower, later child lower <> None) :
 try_origin_constructor_optional wfΣ hInj hHeads hNorm hComparison parent value nonproof supported later <> None.
Proof.
 destruct parent as [[Γ t u A s kind ht hu hs] [Δ R sr own ownSort contexts osorts]]. cbn in *. subst A R kind t u.
 unfold try_origin_constructor_optional.
 cbn [origin_request request_origin problem_context problem_left problem_right problem_type problem_sort problem_kind
   problem_left_typed problem_right_typed problem_type_sorted origin_context origin_type origin_sort
   origin_right_typed origin_type_sorted origin_contexts origin_sorts].
 eapply boolean_check_progress; [apply eqb_refl|intro family].
 eapply boolean_check_progress; [apply eqb_refl|intro index].
 eapply boolean_check_progress; [apply eqb_refl|intro resultFamily].
 eapply boolean_check_progress; [apply eqb_refl|intro ownFamily].
 eapply option_pair_check_progress; [exact (head_declared_inductive_lookup wfΣ _ _ _ (proj1 declared))|intro lookup].
 eapply option_check_progress; [exact (proj2 declared)|intro ctor].
 eapply boolean_false_check_progress; [exact nonrecord|intro etaRecord].
 destruct (instance_agree (Σ := Σ) inst inst') as [related|] eqn:checked.
 2: { destruct instances as [instances|[v movable]].
      { exfalso. exact (instance_agree_total inst inst' instances checked). }
      rewrite movable.
      lazymatch goal with
      | |- try_compare_origin_constructor_var ?w ?inj ?quot ?norm ?comp ?p ?ind ?k ?inst ?args ?inst' ?args' ?md ?id ?cd ?result_inst ?params ?own_inst ?own_params ?shape ?right ?type_shape ?own_shape ?decl ?nr ?mode ?np ?sup ?next <> None =>
        exact (try_compare_origin_constructor_var_total w inj quot norm comp p ind k inst args inst' args' md id cd result_inst params own_inst own_params shape right type_shape own_shape decl nr mode np sup next later_total)
      end. }
 lazymatch goal with
 | |- try_compare_origin_constructor ?w ?inj ?quot ?norm ?comp ?p ?ind ?k ?inst ?args ?inst' ?args' ?md ?id ?cd ?result_inst ?params ?own_inst ?own_params ?shape ?right ?type_shape ?own_shape ?decl ?nr ?instances ?mode ?np ?sup ?next <> None =>
   exact (try_compare_origin_constructor_total w inj quot norm comp p ind k inst args inst' args' md id cd result_inst params own_inst own_params shape right type_shape own_shape decl nr instances mode np sup next later_total)
 end.
Qed.

End ValueHeads.

Section ValueShapeProperties.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Local Opaque Acc_intro_generator.
Lemma head_shapes_disagreeing_types_total Γ t u S s
 (ht : ∥ typing Σ Γ t (tSort S) ∥) (hu : ∥ typing Σ Γ u (tSort S) ∥)
 (hs : ∥ typing Σ Γ (tSort S) (tSort s) ∥) (different : type_formers_disagree (Σ := Σ) t u = true) :
 try_head_shapes wfΣ hInj hHeads hNorm hComparison Γ t u (tSort S) s ht hu hs <> None.
Proof.
 assert (rejected : reject_disagreeing_types wfΣ hInj ht hu <> None).
 { unfold reject_disagreeing_types. cbn beta iota zeta.
   eapply boolean_check_progress; [exact different|intros; discriminate]. }
 unfold try_head_shapes.
 destruct (try_sort_conversion _ _ _ _ ht hu); [discriminate|].
 destruct (reject_distinct_constructors _ _ _ _ _ ht hu hs) as [[error no]|]; [discriminate|].
 unfold reject_incompatible_heads.
 destruct (reject_distinct_neutral_shapes _ _ _ _ _ ht hu hs) as [[error no]|]; [discriminate|].
 destruct (reject_disagreeing_types wfΣ hInj ht hu) as [[error no]|]; [discriminate|exfalso; apply rejected; reflexivity].
Qed.
Lemma typed_constructor_family Γ ind k inst args target result_inst params
 (typed : ∥ typing Σ Γ (tConstruct ind k inst args) (tInd target result_inst params) ∥) :
 ind = target /\ exists md id cd, declared_constructor Σ (ind,k) md id cd.
Proof.
 destruct wfΣ as [w], hInj as [inj], hNorm as [norm], typed as [typed].
 destruct (ComputationalSoundness.typing_principal typed) as [A [head [principal chain]]].
 depelim head. cbn [cstr_node_type] in principal, chain.
 destruct (annotated_typing_boundary (wfΣ := w) principal) as [r sorted].
 destruct (annotated_typing_boundary (wfΣ := w) typed) as [r' sortedTarget].
 destruct (PCUICSafeConversionElChains.chain_cores w norm inj sorted
     (TypingCertificates.dn_whnf_ind Σ Γ _ _ _) (TypingCertificates.dn_whnf_ind Σ Γ _ _ _)
     eq_refl sorted sortedTarget chain) as [both|nodes].
 - pose proof (snd both) as cores. destruct (type_ctor_inj_ind_left inj Γ  ind inst _ (tInd target result_inst params) r r' r
     (TypingCertificates.dn_whnf_ind Σ Γ _ _ _) (TypingCertificates.dn_whnf_ind Σ Γ _ _ _)
     sorted sortedTarget cores)
     as [[inst0 [params0 [md0 [id0 [same rest]]]]]
        |[inst0 [params0 [md0 [id0 [v0 [hd0 [hv0 [cu0 [cu0' [ce0 [ca0 [same|[sb [sb' same]]]]]]]]]]]]]]].
   + split; [congruence|]. eexists _,_,_. eassumption.
   + split; [congruence|]. eexists _,_,_. eassumption.
   + discriminate same.
 - (* two nodes of one movable block (TO_REVIEW note 145) *)
   destruct nodes as [i [ul [ur [al [ar [md0 [id0 [v0 [el [er rest]]]]]]]]]].
   unfold cstr_node_type in el. cbn [lift_core] in el, er.
   injection el as -> _ _. injection er as -> _ _.
   split; [reflexivity|]. eexists _,_,_. eassumption.
Qed.
Lemma head_shapes_distinct_constructors_total Γ ind k k' inst inst' args args' result_inst params s md id cd cd'
 (declared : declared_constructor Σ (ind,k) md id cd)
 (declared' : declared_constructor Σ (ind,k') md id cd') (nonrecord : eta_record id = false)
 (nonproof : Sort.is_sprop s = false) (different : eqb k k' = false)
 (ht : ∥ typing Σ Γ (tConstruct ind k inst args) (tInd ind result_inst params) ∥)
 (hu : ∥ typing Σ Γ (tConstruct ind k' inst' args') (tInd ind result_inst params) ∥)
 (hs : ∥ typing Σ Γ (tInd ind result_inst params) (tSort s) ∥) :
 try_head_shapes wfΣ hInj hHeads hNorm hComparison Γ _ _ _ _ ht hu hs <> None.
Proof.
 assert (rejected : reject_distinct_constructors wfΣ hInj hHeads hNorm hComparison ht hu hs <> None).
 { unfold reject_distinct_constructors. cbn beta iota zeta.
   eapply boolean_false_check_progress; [exact nonproof|intro relevant].
   eapply boolean_check_progress; [apply eqb_refl|intro family].
   eapply boolean_check_progress; [apply eqb_refl|intro family'].
   eapply boolean_false_check_progress; [exact different|intro indices].
   eapply option_pair_check_progress; [exact (head_declared_inductive_lookup wfΣ _ _ _ (proj1 declared))|intro lookup].
   eapply boolean_false_check_progress; [exact nonrecord|intro record].
   eapply option_check_progress; [exact (proj2 declared)|intro ctor].
   eapply option_check_progress; [exact (proj2 declared')|intro ctor'].
   discriminate. }
 unfold try_head_shapes.
 destruct (try_sort_conversion wfΣ hInj hHeads hNorm ht hu); [discriminate|].
 destruct (reject_distinct_constructors wfΣ hInj hHeads hNorm hComparison ht hu hs) as [[error no]|];
   [discriminate|exfalso; apply rejected; reflexivity].
Qed.
Lemma try_origin_neutral_rejection_value_total (guards : typed_view_attempt (Σ := Σ)) (parent : origin_view_problem (Σ := Σ))
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (present : reject_origin_neutral_agreement parent <> None)
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (ownPositive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 (head : ∥ declarative_opaque_head Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
 (ownHead : ∥ declarative_opaque_head Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
 (leftGuards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_left))
 (rightGuards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(origin_request).(problem_right))
 (typeGuards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_type))
 (ownTypeGuards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(request_origin).(origin_type)) :
 try_origin_neutral_rejection wfΣ hInj hHeads hNorm hComparison guards parent nonproof <> None.
Proof.
 unfold try_origin_neutral_rejection.
 destruct (reject_origin_neutral_agreement parent) as [[error no]|] eqn:checked;
   [|exfalso; apply present; reflexivity].
 eapply value_check_progress; [exact value|intro modeEvidence].
 destruct (decide_positive_type_typed_using wfΣ hInj hHeads hNorm hComparison guards parent.(origin_request).(problem_type_sorted)) eqn:leftType.
 2: { exfalso. destruct positive as [witness].
   exact (decide_positive_type_using_total wfΣ hInj hHeads hNorm hComparison guards typeGuards parent.(origin_request).(problem_type_sorted) witness leftType). }
 destruct (decide_positive_type_typed_using wfΣ hInj hHeads hNorm hComparison guards parent.(request_origin).(origin_type_sorted)) eqn:rightType.
 2: { exfalso. destruct ownPositive as [witness].
   exact (decide_positive_type_using_total wfΣ hInj hHeads hNorm hComparison guards ownTypeGuards parent.(request_origin).(origin_type_sorted) witness rightType). }
 destruct (guarded_opaque_head_using wfΣ hInj hHeads hNorm hComparison guards _ parent.(origin_request).(problem_left_typed)) eqn:leftHead.
 2: { exfalso. destruct head as [witness].
   exact (guarded_opaque_head_total wfΣ hInj hHeads hNorm hComparison guards leftGuards _ witness leftHead). }
 destruct (guarded_opaque_head_using wfΣ hInj hHeads hNorm hComparison guards _ parent.(request_origin).(origin_right_typed)) eqn:rightHead.
 2: { exfalso. destruct ownHead as [witness].
   exact (guarded_opaque_head_total wfΣ hInj hHeads hNorm hComparison guards rightGuards _ witness rightHead). }
 discriminate.
Qed.


Lemma head_shapes_sorts_total Γ sl sr A s
 (ht : ∥ typing Σ Γ (tSort sl) A ∥) (hu : ∥ typing Σ Γ (tSort sr) A ∥)
 (hs : ∥ typing Σ Γ A (tSort s) ∥) :
 try_head_shapes wfΣ hInj hHeads hNorm hComparison Γ _ _ _ _ ht hu hs <> None.
Proof. unfold try_head_shapes, try_sort_conversion. discriminate. Qed.
Lemma failed_head_tags_agree (guards : typed_view_attempt (Σ := Σ)) (parent : origin_view_problem (Σ := Σ))
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (ownPositive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 (head : ∥ TypingCertificates.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
 (ownHead : ∥ TypingCertificates.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
 (leftGuards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_left))
 (rightGuards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(origin_request).(problem_right))
 (typeGuards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_type))
 (ownTypeGuards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(request_origin).(origin_type))
 (distinct : var_pair (Σ := Σ) (lift_core parent.(origin_request).(problem_left))
    (lift_core parent.(origin_request).(problem_right)) -> False)
 (failed : try_origin_head_rejection wfΣ hInj hHeads hNorm hComparison guards parent nonproof = None) :
 source_head_tag parent.(origin_request).(problem_left) = source_head_tag parent.(origin_request).(problem_right).
Proof.
 destruct (eqb (source_head_tag parent.(origin_request).(problem_left)) (source_head_tag parent.(origin_request).(problem_right))) eqn:equal.
 - now apply eqb_eq.
 - exfalso. exact (try_origin_head_rejection_total wfΣ hInj hHeads hNorm hComparison guards parent nonproof equal
     positive ownPositive head ownHead leftGuards rightGuards typeGuards distinct ownTypeGuards failed).
Qed.

Lemma failed_head_formers_agree Γ t u S s
 (ht : ∥ typing Σ Γ t (tSort S) ∥) (hu : ∥ typing Σ Γ u (tSort S) ∥)
 (hs : ∥ typing Σ Γ (tSort S) (tSort s) ∥)
 (failed : try_head_shapes wfΣ hInj hHeads hNorm hComparison Γ t u (tSort S) s ht hu hs = None) :
 type_formers_disagree (Σ := Σ) t u = false.
Proof.
 destruct (type_formers_disagree (Σ := Σ) t u) eqn:compared; [|reflexivity].
 exfalso. exact (head_shapes_disagreeing_types_total Γ t u S s ht hu hs compared failed).
Qed.
Lemma sort_agreement_right Γ S R
 (agreement : ∥ deep_type_ctor_agree Σ Γ  (tSort S) R ∥) : exists S', R = tSort S'.
Proof.
 destruct agreement as [agreement]. depelim agreement; [eexists; reflexivity| |].
 - exfalso. eapply deep_whne_not_sort; eassumption.
 - exfalso. match goal with l : lift_pair _ _ _ _ |- _ => depelim l end.
Qed.
Lemma product_annotation_sorts_wf Γ na sa sb dom cod S
 (typed : ∥ typing Σ Γ (tProd na sa sb dom cod) (tSort S) ∥) : wf_sort Σ sa /\ wf_sort Σ sb.
Proof.
 pose proof wfΣ as [w]. pose proof (prod_domain wfΣ typed) as [domain].
 pose proof (prod_codomain wfΣ typed) as [codomain].
 exact (conj (typing_wf_sort w domain) (typing_wf_sort w codomain)).
Qed.


End ValueShapeProperties.

Lemma source_sort_tag_shape t (tag : source_head_tag t = 1) : exists s, t = tSort s.
Proof.
 destruct t; cbn [source_head_tag] in tag; try discriminate tag; try solve [eexists; reflexivity].
 all: lazymatch type of tag with context [if ?test then _ else _] => destruct test; discriminate tag end.
Qed.
Lemma source_prod_tag_shape t (tag : source_head_tag t = 2) : exists na sa sb dom cod, t = tProd na sa sb dom cod.
Proof.
 destruct t; cbn [source_head_tag] in tag; try discriminate tag; try solve [do 5 eexists; reflexivity].
 all: lazymatch type of tag with context [if ?test then _ else _] => destruct test; discriminate tag end.
Qed.
Lemma source_ind_tag_shape t (tag : source_head_tag t = 3) : exists ind inst args, t = tInd ind inst args.
Proof.
 destruct t; cbn [source_head_tag] in tag; try discriminate tag; try solve [do 3 eexists; reflexivity].
 all: lazymatch type of tag with context [if ?test then _ else _] => destruct test; discriminate tag end.
Qed.
Lemma source_prim_tag_shape t (tag : source_head_tag t = 7) : exists p, t = tPrim p.
Proof.
 destruct t; cbn [source_head_tag] in tag; try discriminate tag; try solve [eexists; reflexivity].
 all: lazymatch type of tag with context [if ?test then _ else _] => destruct test; discriminate tag end.
Qed.
Lemma source_up_tag_shape t (tag : source_head_tag t = 8) : exists s s' X, t = tUp s s' X.
Proof.
 destruct t; cbn [source_head_tag] in tag; try discriminate tag; try solve [do 3 eexists; reflexivity].
 all: lazymatch type of tag with context [if ?test then _ else _] => destruct test; discriminate tag end.
Qed.
Lemma source_constructor_tag_shape t (tag : source_head_tag t = 4) : exists ind k inst args, t = tConstruct ind k inst args.
Proof.
 destruct t; cbn [source_head_tag] in tag; try discriminate tag; try solve [do 4 eexists; reflexivity].
 all: lazymatch type of tag with context [if ?test then _ else _] => destruct test; discriminate tag end.
Qed.
Lemma source_cofix_tag_shape t (tag : source_head_tag t = 5) :
 exists ds idx args, decompose_app t = (tCoFix ds idx,args).
Proof.
 assert (cofixHead : PCUICNormalSyntax.head_cofix t = true).
 { destruct t; cbn [source_head_tag] in tag; try discriminate tag.
   all: lazymatch type of tag with context [if ?test then _ else _] => destruct test; [reflexivity|discriminate tag] end. }
 unfold PCUICNormalSyntax.head_cofix, head in cofixHead.
 destruct (decompose_app t) as [h args] eqn:spine. destruct h; try discriminate cofixHead.
 exists mfix,idx,args. reflexivity.
Qed.

Section ConstructorDispatch.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Local Opaque Acc_intro_generator.
Lemma constructor_pair_not_stopped (parent : origin_view_problem (Σ := Σ))
 ind k inst args result_inst params own_inst own_params md id cd
 (shape : parent.(origin_request).(problem_left) = tConstruct ind k inst args)
 (type_shape : parent.(origin_request).(problem_type) = tInd ind result_inst params)
 (own_shape : parent.(request_origin).(origin_type) = tInd ind own_inst own_params)
 (tag : source_head_tag parent.(origin_request).(problem_right) = 4)
 (declared : declared_constructor Σ (ind,k) md id cd) (nonrecord : eta_record id = false)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None)
 (no_shapes : try_head_shapes wfΣ hInj hHeads hNorm hComparison _ _ _ _ _ parent.(origin_request).(problem_left_typed) parent.(origin_request).(problem_right_typed) parent.(origin_request).(problem_type_sorted) = None)
 (no_constructor : try_origin_constructor_optional wfΣ hInj hHeads hNorm hComparison parent value nonproof supported later = None) : False.
Proof.
 destruct parent as [[Γ t u A s kind ht hu hs] [Δ R sr own ownSort contexts osorts]].
 cbn [origin_request request_origin problem_context problem_left problem_right problem_type problem_sort problem_kind
   problem_left_typed problem_right_typed problem_type_sorted origin_context origin_type origin_sort
   origin_right_typed origin_type_sorted origin_contexts origin_sorts] in *.
 subst t A R kind.
 destruct (source_constructor_tag_shape u tag) as [ind' [k' [inst' [args' same]]]]. subst u.
 destruct (typed_constructor_family wfΣ hInj hNorm Γ ind' k' inst' args' ind result_inst params hu)
   as [family [md' [id' [cd' declared']]]]. subst ind'.
 destruct (Classes.eq_dec k' k) as [sameIndex|differentIndex].
 - subst k'. pose proof ht as [typedL]. pose proof hu as [typedR].
   pose proof (constructor_instance_at_family wfΣ hInj hNorm Γ ind k inst args result_inst params typedL) as instL.
   pose proof (constructor_instance_at_family wfΣ hInj hNorm Γ ind k inst' args' result_inst params typedR) as instR.
   assert (instances : cmp_universe_instance (compare_universe Σ Conv) inst inst' \/
     exists v, ind_var ind md id = Some v).
   { rewrite (node_instance_eqb_declared wfΣ _ _ (proj1 declared)) in instL.
     rewrite (node_instance_eqb_declared wfΣ _ _ (proj1 declared)) in instR.
     unfold PCUICDeepNormal.iota_instance_eqb in instL, instR.
     cbn [fst] in instL, instR.
     destruct (ind_var ind md id) as [v|]; [right; now exists v|left].
     apply normal_instance_eqb_spec. eapply normal_form_eqb_trans; [exact instL|].
     now apply normal_form_eqb_sym. }
   lazymatch type of no_constructor with
   | try_origin_constructor_optional ?w ?inj ?quot ?norm ?comp ?p ?mode ?np ?sup ?next = None =>
     exact (try_origin_constructor_optional_total w inj quot norm comp p ind k inst args inst' args' md id cd result_inst params own_inst own_params
       eq_refl eq_refl eq_refl eq_refl declared nonrecord instances mode np sup next later_total no_constructor)
   end.
 - assert (indices : eqb k k' = false).
   { destruct (eqb k k') eqn:compared; [exfalso; apply differentIndex; symmetry; now apply eqb_eq|reflexivity]. }
   pose proof (head_declared_inductive_lookup wfΣ _ _ _ (proj1 declared)) as leftLookup.
   pose proof (head_declared_inductive_lookup wfΣ _ _ _ (proj1 declared')) as rightLookup.
   change (lookup_inductive Σ ind = Some (md,id)) in leftLookup.
   change (lookup_inductive Σ ind = Some (md',id')) in rightLookup.
   rewrite leftLookup in rightLookup. injection rightLookup as sameMd sameId. subst md' id'.
   exact (head_shapes_distinct_constructors_total wfΣ hInj hHeads hNorm hComparison Γ ind k k' inst inst' args args' result_inst params s md id cd cd'
     declared declared' nonrecord nonproof indices ht hu hs no_shapes).
Qed.
End ConstructorDispatch.

Section ElTotality.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Context (guards : typed_view_attempt (Σ := Σ)) (parent : origin_view_problem (Σ := Σ))
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None).

Local Ltac el_answer :=
 repeat (cbv beta iota zeta; first
 [ lazymatch goal with |- context [?otherwise ?g ?l ?r ?a ?s ?hl ?hr ?ha] =>
     lazymatch type of otherwise with typed_view_attempt =>
     let result := fresh "result" in destruct (otherwise g l r a s hl hr ha) as [result|] end end
 | lazymatch goal with |- context [later ?child ?lower] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (later child lower) as [result|] eqn:computed;
     [|exfalso; exact (later_total child lower computed)] end
 | progress cbn [option_map] ]).

Lemma el_discover_coverage otherwise Γ' t T typed lower :
 neutral_guard_queries_total
   (el_discover wfΣ parent later otherwise Γ' t T typed lower) Γ' t.
Proof.
 unfold el_discover.
 destruct (find_retained_guard_query wfΣ _ _ _ _) as [found|] eqn:located.
 2: { apply neutral_guard_queries_absent. intro guard.
   eapply (find_retained_guard_query_total wfΣ hInj hNorm); eassumption. }
 el_answer; apply cached_discovered_guard_complete.
Qed.

Lemma el_discover_preserves otherwise Γ' t T typed lower Γ'' u
 (complete : neutral_guard_queries_total otherwise Γ'' u) :
 neutral_guard_queries_total
   (el_discover wfΣ parent later otherwise Γ' t T typed lower) Γ'' u.
Proof.
 unfold el_discover.
 destruct (find_retained_guard_query wfΣ _ _ _ _) as [found|]; [|exact complete].
 el_answer; apply cached_guard_queries_preserved; exact complete.
Qed.

Lemma el_state_guards_left st below :
 neutral_guard_queries_total (el_state_guards wfΣ hInj hNorm guards parent supported later st below)
   st.(el_context) st.(el_left).
Proof. unfold el_state_guards. apply el_discover_preserves, el_discover_coverage. Qed.

Lemma el_state_guards_right st below :
 neutral_guard_queries_total (el_state_guards wfΣ hInj hNorm guards parent supported later st below)
   st.(el_own) st.(el_right).
Proof. unfold el_state_guards. apply el_discover_coverage. Qed.

Lemma el_type_nonproof s : Sort.is_sprop (Sort.super s) = false.
Proof. destruct s; reflexivity. Qed.

Local Ltac el_progress recurse recurse_total :=
 repeat (cbv beta iota zeta; first
 [ discriminate
 | lazymatch goal with |- context [later ?child ?lower] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (later child lower) as [result|] eqn:computed;
     [|exfalso; exact (later_total child lower computed)] end
 | lazymatch goal with |- context [eq_binder_annot_dec ?a ?b] => destruct (eq_binder_annot_dec a b) end
 | lazymatch goal with
   | |- context [retained_value_decision ?q ?v ?answer] =>
     destruct (retained_value_decision q v answer) end
 | progress cbn [option_map]
 | apply bool_check_progress; intro
 | lazymatch goal with |- context [recurse ?s ?m] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (recurse s m) as [result|] eqn:computed;
     [|exfalso; exact (recurse_total s m computed)] end
 | lazymatch goal with |- context [match ?answer with _ => _ end] => destruct answer end ]).

Local Ltac head_of t := lazymatch t with ?f _ => head_of f | _ => t end.

Lemma hn_guards_coverage st below :
 neutral_guard_queries_total (hn_guards wfΣ hInj hNorm guards parent supported later st below)
   st.(hn_context) st.(hn_term).
Proof. unfold hn_guards. apply el_discover_coverage. Qed.

Lemma hn_normalize_total st below accessible s
 (sorted : ∥ typing Σ st.(hn_context) st.(hn_type) (tSort s) ∥) (nonproof : Sort.is_sprop s = false) :
 hn_normalize wfΣ hInj hHeads hNorm hComparison guards parent supported later st below accessible <> None.
Proof.
 revert st below accessible sorted. fix IH 3. intros st below [lower] sorted. cbn [hn_normalize].
 destruct (guarded_head_step_using wfΣ hInj hHeads hNorm hComparison
   (hn_guards wfΣ hInj hNorm guards parent supported later st below)
   st.(hn_context) st.(hn_term) _ st.(hn_typed)) as [[u [step both]]|] eqn:stepL.
 { cbv beta iota zeta.
   lazymatch goal with |- context [hn_normalize _ _ _ _ _ _ _ _ _ ?s ?b ?a] =>
     destruct (hn_normalize wfΣ hInj hHeads hNorm hComparison guards parent supported later s b a)
       as [[f [[r h] c]]|] eqn:computed; [discriminate|exfalso; exact (IH s b a sorted computed)] end. }
 pose proof (guarded_head_failure_whnf wfΣ hInj hHeads hNorm hComparison _ _ _ _ _ _
   sorted nonproof (hn_guards_coverage st below) stepL) as [wl].
 destruct (guarded_whnf_head_using wfΣ hInj hHeads hNorm hComparison _ st.(hn_context) st.(hn_term) st.(hn_typed))
   as [wX|] eqn:whnfL.
 2: { exfalso. exact (guarded_whnf_head_total wfΣ hInj hHeads hNorm hComparison _
        (hn_guards_coverage st below) _ wl whnfL). }
 discriminate.
Qed.

(* A tower over a product holds no guard, and its head search ends on a
   product (TO_REVIEW note 159). *)
Lemma tower_prod_no_guard Γ T : forall na sA sB D C,
 PCUICEraseAnnotations.up_core T = tProd na sA sB D C -> ~ has_singleton_guard (Σ := Σ) Γ T.
Proof.
 induction T; intros na0 sA0 sB0 D0 C0 e [q [position singleton]]; cbn in e; try discriminate e.
 all: try solve [eapply IHT; [exact e|]; exists q; split; [|exact singleton];
   eapply PCUICSafeConversionAttemptProperties.guard_position_up; exact position].
 depelim position.
 match goal with h : decompose_app _ = _ |- _ => cbn in h; discriminate h end.
Qed.

Lemma tower_head_total k : forall Γ T U typed na sA sB D C,
 PCUICEraseAnnotations.up_core T = tProd na sA sB D C ->
 (exists na1 sA1 sB1 D1 C1, T = tProd na1 sA1 sB1 D1 C1) \/ PCUICSize.size T <= k ->
 exists naW sAW sBW DW CW,
   projT1 (tower_head wfΣ hInj hHeads hNorm hComparison k Γ T U typed) = tProd naW sAW sBW DW CW.
Proof.
 induction k as [|k ih]; intros Γ T U typed na sA sB D C e bound; cbn [tower_head].
 - cbn [projT1]. destruct bound as [shape|small]; [exact shape|].
   exfalso. destruct T; cbn in e; try discriminate e; cbn in small; lia.
 - destruct (guarded_head_step_using wfΣ hInj hHeads hNorm hComparison empty_guards Γ T (tSort U) typed)
     as [[X [step both]]|] eqn:stepped; cbn [projT1].
   + pose proof step as [step0].
     destruct (PCUICTowerNormal.tower_prod_step T Γ X _ _ _ _ _ step0 e) as [b' [C' [eX _]]].
     apply (ih Γ X U _ _ _ _ _ _ eX).
     destruct T; cbn in e; try discriminate e.
     all: try solve [exfalso; pose proof (PCUICNormalSound.certified_step_not_value_former _ _ _ step0) as v;
       cbn in v; discriminate v].
     destruct bound as [[? [? [? [? [? shape]]]]]|small]; [discriminate shape|].
     cbn in small. clear -step0 small e.
     depelim step0.
     all: try solve [exfalso; eapply PCUICTowerNormal.mkApps_not_up; [|eassumption]; exact I].
     all: try solve [left; do 5 eexists; reflexivity].
     all: try solve [right; cbn in *; lia].
     exfalso. destruct T; cbn in e; try discriminate e; try contradiction.
     pose proof (PCUICNormalSound.certified_step_not_value_former _ _ _ step0) as v.
     cbn in v. discriminate v.
   + pose proof (guard_free_head_failure_whnf wfΣ hInj hHeads hNorm hComparison Γ T (tSort U) _ typed
       (sorted_sort wfΣ typed) (successor_sort_nonproof _) stepped (tower_prod_no_guard Γ T _ _ _ _ _ e)) as [head].
     rewrite (PCUICTowerNormal.tower_prod_whnf T Γ _ _ _ _ _ head e). do 5 eexists. reflexivity.
Qed.

Section VarWalkTotal.
Context (Γ Δ : context) (u u' : Instance.t) (moves : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
  (B : nat -> nat -> Prop)
  (bound : forall certs, origin_forest_represents parent certs ->
    exists bl br, B bl br /\ bl + br <= comparison_forest_size certs)
  (small : el_state (Σ := Σ) -> Type)
  (rec : forall st', small st' -> option (el_result st'))
  (cover_small : forall st',
    (forall bl br, B bl br -> exists certs', el_represents st' certs' /\
      comparison_forest_size certs' < bl + br) -> small st')
  (rec_total : forall st' sm, rec st' sm <> None).

Lemma vw_sort_total T T' l l' U U' a a' e e' c :
 vw_sort wfΣ hInj hNorm parent supported Γ Δ moves B bound small rec cover_small T T' l l' U U' a a' e e' c <> None.
Proof. unfold vw_sort. cbv beta zeta. match goal with |- rec ?s ?m <> None => exact (rec_total s m) end. Qed.

Lemma vw_other_total T T' U U' a a' c t r :
 vw_other parent supported later Γ Δ moves B bound T T' U U' a a' c t r <> None.
Proof.
 unfold vw_other. cbv beta zeta.
 lazymatch goal with |- context [later ?child ?lower] =>
   destruct (later child lower) as [result|] eqn:computed;
   [|exfalso; exact (later_total child lower computed)] end.
 discriminate.
Qed.

Lemma vw_arity_at_total T T' na sA sB D C l na' sA' sB' D' C' l' U U' a a'
 ha hT ha' hT' eT eC eT' eC' chD cover np np' W naW sAW sBW DW CW hW eW pW resL
 W' naW' sAW' sBW' DW' CW' hW' eW' pW' resR :
 vw_arity_at wfΣ hInj hHeads hNorm hComparison guards parent supported later Γ Δ moves B bound small rec cover_small
   T T' na sA sB D C l na' sA' sB' D' C' l' U U' a a'
   ha hT ha' hT' eT eC eT' eC' chD cover np np' W naW sAW sBW DW CW hW eW pW resL
   W' naW' sAW' sBW' DW' CW' hW' eW' pW' resR <> None.
Proof.
 unfold vw_arity_at. subst W W'.
 destruct pW as [-> [-> [-> eCW]]]. destruct pW' as [-> [-> [-> eCW']]].
 cbv beta iota zeta delta [eq_rect_r eq_rect eq_sym].
 match goal with |- context [match ?x with _ => _ end] =>
   let h := head_of x in constr_eq h (@hn_normalize);
   destruct x as [[f [[redL headL] convL]]|] eqn:eL end.
 2: { exfalso. revert eL. eapply hn_normalize_total; [exact (map_squash fst hW)|exact np]. }
 match goal with |- context [match ?x with _ => _ end] =>
   let h := head_of x in constr_eq h (@hn_normalize);
   destruct x as [[f' [[redR headR] convR]]|] eqn:eR end.
 2: { exfalso. revert eR. eapply hn_normalize_total; [exact (map_squash fst hW')|exact np']. }
 cbv beta zeta.
 match goal with |- context [rec ?s ?m] =>
   destruct (rec s m) as [[yes|e no]|] eqn:computed;
   [discriminate|discriminate|exfalso; exact (rec_total s m computed)] end.
Qed.

Lemma prod_view_prod na sA sB D C : prod_view (tProd na sA sB D C) <> None.
Proof. discriminate. Qed.

Lemma vw_arity_total T T' na sA sB D C l na' sA' sB' D' C' l' U U' a a' eT eC eT' eC' chD c np np' :
 vw_arity wfΣ hInj hHeads hNorm hComparison guards parent supported later Γ Δ moves B bound small rec cover_small
   T T' na sA sB D C l na' sA' sB' D' C' l' U U' a a' eT eC eT' eC' chD c np np' <> None.
Proof.
 unfold vw_arity.
 repeat match goal with |- context [match ?x with _ => _ end] =>
   let h := head_of x in first [constr_eq h (@vw_left_typed)|constr_eq h (@vw_right_typed)];
   destruct x as [? ?] end.
 cbv beta zeta.
 match goal with |- context [prod_view (projT1 (tower_head _ _ _ _ _ ?k Γ ?T0 ?U0 ?h))] =>
   destruct (tower_head_total k Γ T0 U0 h _ _ _ _ _ eT (or_intror (le_S _ _ (le_n _))))
     as [? [? [? [? [? eqW]]]]];
   destruct (prod_view (projT1 (tower_head wfΣ hInj hHeads hNorm hComparison k Γ T0 U0 h)))
     as [[naW [sAW [sBW [DW [CW eW]]]]]|] eqn:pv end.
 2: { exfalso. rewrite eqW in pv. discriminate pv. }
 match goal with |- context [prod_view (projT1 (tower_head _ _ _ _ _ ?k Δ ?T0 ?U0 ?h))] =>
   destruct (tower_head_total k Δ T0 U0 h _ _ _ _ _ eT' (or_intror (le_S _ _ (le_n _))))
     as [? [? [? [? [? eqW']]]]];
   destruct (prod_view (projT1 (tower_head wfΣ hInj hHeads hNorm hComparison k Δ T0 U0 h)))
     as [[naW' [sAW' [sBW' [DW' [CW' eW']]]]]|] eqn:pv' end.
 2: { exfalso. rewrite eqW' in pv'. discriminate pv'. }
 apply vw_arity_at_total.
Qed.

Lemma vw_nodes_total i args args' md id v s s' declared hv hl hr cover :
 @vw_nodes _ _ _ _ _ Σ wfΣ hInj hHeads hNorm hComparison guards parent supported later Γ Δ u u' moves B bound small rec cover_small
   i args args' md id v s s' declared hv hl hr cover <> None.
Proof.
 unfold vw_nodes.
 apply bool_check_progress; intro masks; [|discriminate]. cbv beta zeta.
 match goal with |- context [match ?x with _ => _ end] =>
   let h := head_of x in constr_eq h (@NW.walk);
   destruct x as [[yes|e no]|] eqn:computed end; try discriminate.
 exfalso. revert computed. apply NW.walk_total.
 - intros. apply vw_sort_total.
 - intros. apply vw_other_total.
 - intros. apply vw_arity_total.
Qed.
End VarWalkTotal.

Lemma el_dispatch_total st below wX wY recurse
 (recurse_total : forall st' smaller, recurse st' smaller <> None) :
 el_dispatch wfΣ hInj hHeads hNorm hComparison guards parent supported later st below wX wY recurse <> None.
Proof.
 destruct st as [Γ Δ X Y sX sY hX hYo contexts].
 unfold el_dispatch. cbn [el_context el_own el_left el_right el_left_sort el_right_sort] in *.
 apply bool_check_progress; intro pX; apply bool_check_progress; intro pY; cbv beta iota zeta.
 - destruct X; try discriminate pX. destruct Y; try discriminate pY.
   unfold el_products. el_progress recurse recurse_total.
 - discriminate.
 - discriminate.
 - unfold el_cores. destruct (var_pair_test _ _ _) as [pair|ordinary].
   + destruct pair as (i&u&u'&args&args'&md&id&v&eX&eY&declared&hv). cbv beta zeta.
     match goal with |- context [match ?x with _ => _ end] =>
       let h := head_of x in constr_eq h (@vw_nodes);
       destruct x as [[yes|e no]|] eqn:computed end; try discriminate.
     exfalso. revert computed. apply vw_nodes_total. exact recurse_total.
   + el_progress recurse recurse_total.
Qed.

Theorem el_compare_total st below accessible :
 el_compare wfΣ hInj hHeads hNorm hComparison guards parent supported later st below accessible <> None.
Proof.
 revert st below accessible. fix IH 3. intros st below [lower]. cbn [el_compare].
 destruct (guarded_head_step_using wfΣ hInj hHeads hNorm hComparison
   (el_state_guards wfΣ hInj hNorm guards parent supported later st below)
   st.(el_context) st.(el_left) _ st.(el_left_typed)) as [[u [step both]]|] eqn:stepL.
 { cbv beta iota zeta.
   lazymatch goal with |- context [el_compare _ _ _ _ _ _ _ _ _ ?s ?b ?a] =>
     destruct (el_compare wfΣ hInj hHeads hNorm hComparison guards parent supported later s b a)
       as [[|]|] eqn:computed; [discriminate|discriminate|exfalso; exact (IH s b a computed)] end. }
 destruct (guarded_head_step_using wfΣ hInj hHeads hNorm hComparison
   (el_state_guards wfΣ hInj hNorm guards parent supported later st below)
   st.(el_own) st.(el_right) _ st.(el_own_typed)) as [[u [step both]]|] eqn:stepR.
 { cbv beta iota zeta.
   lazymatch goal with |- context [el_compare _ _ _ _ _ _ _ _ _ ?s ?b ?a] =>
     destruct (el_compare wfΣ hInj hHeads hNorm hComparison guards parent supported later s b a)
       as [[|]|] eqn:computed; [discriminate|discriminate|exfalso; exact (IH s b a computed)] end. }
 pose proof (guarded_head_failure_whnf wfΣ hInj hHeads hNorm hComparison _ _ _ _ _ _
   (sorted_sort wfΣ st.(el_left_typed)) (el_type_nonproof _) (el_state_guards_left st below) stepL) as [wl].
 pose proof (guarded_head_failure_whnf wfΣ hInj hHeads hNorm hComparison _ _ _ _ _ _
   (sorted_sort wfΣ st.(el_own_typed)) (el_type_nonproof _) (el_state_guards_right st below) stepR) as [wr].
 unfold el_whnf.
 destruct (guarded_whnf_head_using wfΣ hInj hHeads hNorm hComparison _ st.(el_context) st.(el_left) st.(el_left_typed))
   as [wX|] eqn:whnfL.
 2: { exfalso. exact (guarded_whnf_head_total wfΣ hInj hHeads hNorm hComparison _
        (el_state_guards_left st below) _ wl whnfL). }
 destruct (guarded_whnf_head_using wfΣ hInj hHeads hNorm hComparison _ st.(el_own) st.(el_right) st.(el_own_typed))
   as [wY|] eqn:whnfR.
 2: { exfalso. exact (guarded_whnf_head_total wfΣ hInj hHeads hNorm hComparison _
        (el_state_guards_right st below) _ wr whnfR). }
 apply el_dispatch_total. intros st' smaller. apply IH.
Qed.

End ElTotality.

Section VarCoresTotality.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).

Local Ltac head_of t := lazymatch t with ?f _ => head_of f | _ => t end.

(** Two nodes of one movable block at a sort get an answer. *)
Lemma try_origin_var_cores_total (guards : typed_view_attempt (Σ := Σ)) (parent : origin_view_problem (Σ := Σ))
 S S'
 (type_shape : parent.(origin_request).(problem_type) = tSort S)
 (own_shape : parent.(request_origin).(origin_type) = tSort S')
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None)
 (pair : var_pair (Σ := Σ) (lift_core parent.(origin_request).(problem_left))
    (lift_core parent.(origin_request).(problem_right)))
 (head : ∥ TypingCertificates.whnf Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥)
 (ownHead : ∥ TypingCertificates.whnf Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥)
 (leftGuards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_left))
 (rightGuards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(origin_request).(problem_right)) :
 try_origin_var_cores wfΣ hInj hHeads hNorm hComparison guards parent value nonproof supported later <> None.
Proof.
 destruct parent as [[Γ l r A sp kind ht hu hs] [Δ R sr own ownSort contexts osorts]]. cbn in *. subst A R kind.
 unfold try_origin_var_cores.
 cbn [origin_request request_origin problem_context problem_left problem_right problem_type problem_sort problem_kind
   problem_left_typed problem_right_typed problem_type_sorted origin_context origin_type origin_sort
   origin_right_typed origin_type_sorted origin_contexts origin_sorts].
 destruct (var_pair_test _ _ _) as [pair'|no]; [|exfalso; exact (no pair)].
 destruct (guarded_whnf_head_using wfΣ hInj hHeads hNorm hComparison guards _ _ ht) eqn:leftHead.
 2: { exfalso. destruct head as [head]. exact (guarded_whnf_head_total wfΣ hInj hHeads hNorm hComparison guards leftGuards ht head leftHead). }
 destruct (guarded_whnf_head_using wfΣ hInj hHeads hNorm hComparison guards _ _ own) eqn:rightHead.
 2: { exfalso. destruct ownHead as [ownHeadWitness]. exact (guarded_whnf_head_total wfΣ hInj hHeads hNorm hComparison guards rightGuards own ownHeadWitness rightHead). }
 destruct pair' as (i&u&u'&args&args'&md&id&v&eX&eY&declared&hv). cbv beta zeta.
 match goal with |- context [match ?x with _ => _ end] =>
   let h := head_of x in constr_eq h (@vw_nodes);
   destruct x as [[yes|e no]|] eqn:computed end; try discriminate.
 exfalso. revert computed. apply vw_nodes_total; [exact later_total|].
 intros st' below. apply el_compare_total. exact later_total.
Qed.
End VarCoresTotality.

Section NeutralChainedApplication.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Local Opaque Acc_intro_generator.
Lemma try_chained_application_components_with_origins_total
    {Γ na sa sb dom cod f a na' sa' sb' dom' cod' f' a' T}
    (hl : ∥ typing Σ Γ (tApp na sa sb dom cod f a) T ∥)
    (hr : ∥ typing Σ Γ (tApp na' sa' sb' dom' cod' f' a') T ∥)
    {Δ R} (own : ∥ typing Σ Δ (tApp na' sa' sb' dom' cod' f' a') R ∥)
    (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
    (annots : eq_binder_annot na na')
    (relA : relevance_of_sort sa = relevance_of_sort sa')
    (compare : forall q (origin : view_problem_origin q),
      application_request_component Γ na sa sb dom cod f a q ->
      application_origin_component Δ na' sa' sb' dom' cod' f' a' q origin -> option (retained_view_result q))
    (elCompareD : ∥ typing Σ Γ dom (tSort sa) ∥ -> ∥ typing Σ Δ dom' (tSort sa') ∥ ->
      ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥ ->
      option (conversion_result (∥ Chain Σ Γ dom dom' ∥)))
    (elCompare : ∥ typing Σ (Γ ,, vass na sa dom) cod (tSort sb) ∥ ->
      ∥ typing Σ (Δ ,, vass na' sa' dom') cod' (tSort sb') ∥ ->
      ∥ EC.ctx_moves (Σ := Σ) (Γ ,, vass na sa dom) (Δ ,, vass na' sa' dom') ∥ ->
      option (conversion_result (∥ Chain Σ (Γ ,, vass na sa dom) cod cod' ∥)))
    (compare_total : forall q o l r, compare q o l r <> None)
    (elD_total : forall l r c, elCompareD l r c <> None)
    (el_total : forall l r c, elCompare l r c <> None) :
 try_chained_application_components_with_origins wfΣ hInj hNorm hComparison hl hr own contexts annots relA
   compare elCompareD elCompare <> None.
Proof.
 unfold try_chained_application_components_with_origins.
 cbv beta iota zeta.
 repeat (cbv beta iota zeta; first
 [ lazymatch goal with
   | |- context [compare ?q ?o ?l ?r] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (compare q o l r) as [result|] eqn:computed;
     [|exfalso; exact (compare_total q o l r computed)] end
 | lazymatch goal with
   | |- context [elCompareD ?l ?r ?c] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (elCompareD l r c) as [result|] eqn:computed;
     [|exfalso; exact (elD_total l r c computed)] end
 | lazymatch goal with
   | |- context [elCompare ?l ?r ?c] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (elCompare l r c) as [result|] eqn:computed;
     [|exfalso; exact (el_total l r c computed)] end
 | lazymatch goal with
   | |- context [retained_value_decision ?q ?v ?answer] =>
     destruct (retained_value_decision q v answer) end
 | progress cbn [option_map]
 | lazymatch goal with |- context [match ?answer with _ => _ end] => destruct answer end
 ]); try discriminate.
Qed.

(** Two neutral applications whose annotations agree up to the codomain
    sorts get an answer (TO_REVIEW 1.12, note 32). *)
Lemma try_origin_neutral_application_chained_total (parent : origin_view_problem (Σ := Σ))
 na sa sb dom cod f arg na' sa' sb' dom' cod' f' arg'
 (left_shape : parent.(origin_request).(problem_left) = tApp na sa sb dom cod f arg)
 (right_shape : parent.(origin_request).(problem_right) = tApp na' sa' sb' dom' cod' f' arg')
 (mismatch : binder_sorts_agree (Σ := Σ) na sa sb na' sa' sb' = None)
 (compatible : app_annotations_compatible na sa sb na' sa' sb' = true)
 (nonfix : PCUICNormalSyntax.isFixApp f = false) (nonfix' : PCUICNormalSyntax.isFixApp f' = false)
 (neutral : parent.(origin_request).(problem_kind) = CompareNeutral)
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None) :
 try_origin_neutral_application_optional wfΣ hInj hHeads hNorm hComparison parent neutral supported later <> None.
Proof.
 pose proof (fun st below accessible =>
   el_compare_total wfΣ hInj hHeads hNorm hComparison (fun _ _ _ _ _ _ _ _ => None) parent supported later
     later_total st below accessible) as el_total.
 revert el_total later_total.
 destruct parent as [[Γ t u A s kind ht hu hs] [Δ R sr own ownSort contexts osorts]]. cbn in *.
 subst t u kind. intros el_total later_total. unfold try_origin_neutral_application_optional.
 cbn [origin_request request_origin problem_context problem_left problem_right problem_type problem_sort problem_kind
   problem_left_typed problem_right_typed problem_type_sorted origin_context origin_type origin_sort
   origin_right_typed origin_type_sorted origin_contexts origin_sorts].
 destruct (binder_sorts_agree (Σ := Σ) na sa sb na' sa' sb')
   as [[annots' [sortsA' [wA [wA' [sortsB' [wB wB']]]]]]|]; [discriminate mismatch|].
 eapply boolean_check_progress; [exact compatible|intro compatibility].
 cbv beta iota zeta.
 destruct (app_annotations_compatible_parts compatibility) as [annots relA].
 eapply boolean_false_check_progress; [exact nonfix|intro fixEvidence].
 eapply boolean_false_check_progress; [exact nonfix'|intro ownFixEvidence].
 cbv beta iota zeta.
 lazymatch goal with
 | |- context [try_chained_application_components_with_origins ?w ?wi ?wn ?wc ?hl ?hr ?ho ?ctx ?ann ?sAb ?compare ?eld ?elc] =>
   let result := fresh "result" in let computed := fresh "computed" in
   destruct (try_chained_application_components_with_origins w wi wn wc hl hr ho ctx ann sAb compare eld elc)
     as [result|] eqn:computed;
   [destruct result as [yes|[error no]]; discriminate|exfalso;
    eapply (try_chained_application_components_with_origins_total hl hr ho ctx ann sAb compare eld elc);
    [intros q origin left right;
     lazymatch goal with |- later ?child ?lower <> None => exact (later_total child lower) end
    |intros l r c; cbv beta; lazymatch goal with |- el_compare ?w ?i ?h ?n ?c ?g ?p ?sp ?l ?st ?bl ?acc <> None => exact (el_compare_total w i h n c g p sp l later_total st bl acc) end
    |intros l r c; cbv beta; lazymatch goal with |- el_compare ?w ?i ?h ?n ?c ?g ?p ?sp ?l ?st ?bl ?acc <> None => exact (el_compare_total w i h n c g p sp l later_total st bl acc) end
    |exact computed]]
 end.
Qed.
End NeutralChainedApplication.

Section ProductChained.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Local Opaque Acc_intro_generator.
Lemma try_chained_product_components_with_origins_total
    {Γ na sa sb dom cod na' sa' sb' dom' cod' S}
    (hl : ∥ typing Σ Γ (tProd na sa sb dom cod) (tSort S) ∥)
    (hr : ∥ typing Σ Γ (tProd na' sa' sb' dom' cod') (tSort S) ∥)
    {Δ R} (own : ∥ typing Σ Δ (tProd na' sa' sb' dom' cod') R ∥)
    (contexts : ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥)
    (annots : eq_binder_annot na na')
    (relA : relevance_of_sort sa = relevance_of_sort sa')
    (compare : forall q (origin : view_problem_origin q),
      product_request_component Γ na sa sb dom cod q ->
      product_origin_component Δ na' sa' sb' dom' cod' q origin -> option (view_problem_result q))
    (elCompareD : ∥ typing Σ Γ dom (tSort sa) ∥ -> ∥ typing Σ Δ dom' (tSort sa') ∥ ->
      ∥ EC.ctx_moves (Σ := Σ) Γ Δ ∥ ->
      option (conversion_result (∥ Chain Σ Γ dom dom' ∥)))
    (elCompare : ∥ typing Σ (Γ ,, vass na sa dom) cod (tSort sb) ∥ ->
      ∥ typing Σ (Δ ,, vass na' sa' dom') cod' (tSort sb') ∥ ->
      ∥ EC.ctx_moves (Σ := Σ) (Γ ,, vass na sa dom) (Δ ,, vass na' sa' dom') ∥ ->
      option (conversion_result (∥ Chain Σ (Γ ,, vass na sa dom) cod cod' ∥)))
    (compare_total : forall q o l r, compare q o l r <> None)
    (elD_total : forall l r c, elCompareD l r c <> None)
    (el_total : forall l r c, elCompare l r c <> None) :
 try_chained_product_components_with_origins wfΣ hInj hNorm hComparison hl hr own contexts annots relA
   compare elCompareD elCompare <> None.
Proof.
 unfold try_chained_product_components_with_origins.
 cbv beta iota zeta.
 repeat (cbv beta iota zeta; first
 [ lazymatch goal with
   | |- context [compare ?q ?o ?l ?r] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (compare q o l r) as [result|] eqn:computed;
     [|exfalso; exact (compare_total q o l r computed)] end
 | lazymatch goal with
   | |- context [elCompareD ?l ?r ?c] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (elCompareD l r c) as [result|] eqn:computed;
     [|exfalso; exact (elD_total l r c computed)] end
 | lazymatch goal with
   | |- context [elCompare ?l ?r ?c] =>
     let result := fresh "result" in let computed := fresh "computed" in
     destruct (elCompare l r c) as [result|] eqn:computed;
     [|exfalso; exact (el_total l r c computed)] end
 | progress cbn [option_map]
 | lazymatch goal with |- context [match ?answer with _ => _ end] => destruct answer end
 ]); try discriminate.
Qed.

(** Two products whose annotations agree up to the codomain sorts get an
    answer (TO_REVIEW 1.12, note 32). *)
Lemma try_origin_products_chained_total (parent : origin_view_problem (Σ := Σ))
 na sa sb dom cod na' sa' sb' dom' cod' S S'
 (type_shape : parent.(origin_request).(problem_type) = tSort S)
 (own_shape : parent.(request_origin).(origin_type) = tSort S')
 (left_shape : parent.(origin_request).(problem_left) = tProd na sa sb dom cod)
 (right_shape : parent.(origin_request).(problem_right) = tProd na' sa' sb' dom' cod')
 (mismatch : binder_sorts_agree (Σ := Σ) na sa sb na' sa' sb' = None)
 (compatible : app_annotations_compatible na sa sb na' sa' sb' = true)
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None) :
 try_origin_products_optional wfΣ hInj hHeads hNorm hComparison parent value nonproof supported later <> None.
Proof.
 pose proof (fun st below accessible =>
   el_compare_total wfΣ hInj hHeads hNorm hComparison (fun _ _ _ _ _ _ _ _ => None) parent supported later
     later_total st below accessible) as el_total.
 revert el_total later_total.
 destruct parent as [[Γ t u A s kind ht hu hs] [Δ R sr own ownSort contexts osorts]]. cbn in *.
 subst A R kind t u. intros el_total later_total. unfold try_origin_products_optional.
 cbn [origin_request request_origin problem_context problem_left problem_right problem_type problem_sort problem_kind
   problem_left_typed problem_right_typed problem_type_sorted origin_context origin_type origin_sort
   origin_right_typed origin_type_sorted origin_contexts origin_sorts].
 destruct (binder_sorts_agree (Σ := Σ) na sa sb na' sa' sb')
   as [[annots' [sortsA' [wA [wA' [sortsB' [wB wB']]]]]]|]; [discriminate mismatch|].
 eapply boolean_check_progress; [exact compatible|intro compatibility].
 cbv beta iota zeta.
 destruct (app_annotations_compatible_parts compatibility) as [annots relA].
 unfold try_compare_origin_chained_products. cbv beta iota zeta.
 lazymatch goal with
 | |- context [try_chained_product_components_with_origins ?w ?wi ?wn ?wc ?hl ?hr ?ho ?ctx ?ann ?sAb ?compare ?eld ?elc] =>
   let result := fresh "result" in let computed := fresh "computed" in
   destruct (try_chained_product_components_with_origins w wi wn wc hl hr ho ctx ann sAb compare eld elc)
     as [result|] eqn:computed;
   [destruct result as [yes|error no]; discriminate|exfalso;
    eapply (try_chained_product_components_with_origins_total hl hr ho ctx ann sAb compare eld elc);
    [intros q origin left right; cbv beta;
     lazymatch goal with |- option_map _ (later ?child ?lower) <> None =>
       let answer := fresh "answer" in let found := fresh "found" in
       destruct (later child lower) as [answer|] eqn:found;
       [discriminate|exact (fun _ => later_total child lower found)] end
    |intros l r c; cbv beta; lazymatch goal with |- el_compare ?w ?i ?h ?n ?c ?g ?p ?sp ?l ?st ?bl ?acc <> None => exact (el_compare_total w i h n c g p sp l later_total st bl acc) end
    |intros l r c; cbv beta; lazymatch goal with |- el_compare ?w ?i ?h ?n ?c ?g ?p ?sp ?l ?st ?bl ?acc <> None => exact (el_compare_total w i h n c g p sp l later_total st bl acc) end
    |exact computed]]
 end.
Qed.
End ProductChained.

Section CofixDispatch.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : ∥ wf Σ ∥)
 (hInj : ∥ DeepTypeCtorInjStatement Σ ∥) (hHeads : ∥ DeclarativeNeutralInjectivity Σ ∥) (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
 (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥).
Local Opaque Acc_intro_generator.
Lemma guarded_opaque_cofix_spine_total guards Γ t T (typed : ∥ typing Σ Γ t T ∥) ds idx args
 (spine : decompose_app t = (tCoFix ds idx,args)) :
 guarded_opaque_head_using wfΣ hInj hHeads hNorm hComparison guards t typed <> None.
Proof.
 assert (raw : retained_opaque_head_typed wfΣ hInj hHeads hNorm hComparison t typed <> None).
 { unfold retained_opaque_head_typed.
   eapply (pair_check_progress _ _ (tCoFix ds idx) args); [exact spine|intro evidence]. discriminate. }
 unfold guarded_opaque_head_using. destruct (retained_opaque_head_typed _ _ _ _ _ _);
   [discriminate|exfalso; apply raw; reflexivity].
Qed.
Lemma cofix_pair_not_stopped (guards : typed_view_attempt (Σ := Σ)) (parent : origin_view_problem (Σ := Σ))
 ds idx args ds' idx' args'
 (spine : decompose_app parent.(origin_request).(problem_left) = (tCoFix ds idx,args))
 (spine' : decompose_app parent.(origin_request).(problem_right) = (tCoFix ds' idx',args'))
 (value : parent.(origin_request).(problem_kind) = CompareValue)
 (nonproof : Sort.is_sprop parent.(origin_request).(problem_sort) = false)
 (supported : origin_forest_supported parent)
 (later : forall child, origin_forest_lt child parent -> option (retained_view_result child.(origin_request)))
 (later_total : forall child lower, later child lower <> None)
 (positive : ∥ declarative_positive_type Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_type) ∥)
 (ownPositive : ∥ declarative_positive_type Σ parent.(request_origin).(origin_context) parent.(request_origin).(origin_type) ∥)
 (leftGuards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_left))
 (rightGuards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(origin_request).(problem_right))
 (typeGuards : neutral_guard_queries_total guards parent.(origin_request).(problem_context) parent.(origin_request).(problem_type))
 (ownTypeGuards : neutral_guard_queries_total guards parent.(request_origin).(origin_context) parent.(request_origin).(origin_type))
 (no_rejection : try_origin_neutral_rejection wfΣ hInj hHeads hNorm hComparison guards parent nonproof = None)
 (no_recursive : try_origin_recursive_optional wfΣ hInj hHeads hNorm hComparison guards parent supported later = None) : False.
Proof.
 assert (opaque : ∥ declarative_opaque_head Σ parent.(origin_request).(problem_context) parent.(origin_request).(problem_left) ∥).
 { rewrite (decompose_app_inv spine). constructor. apply doh_cofix. }
 assert (ownOpaque : ∥ declarative_opaque_head Σ parent.(request_origin).(origin_context) parent.(origin_request).(problem_right) ∥).
 { rewrite (decompose_app_inv spine'). constructor. apply doh_cofix. }
 destruct (reject_origin_neutral_agreement parent) as [refuted|] eqn:rejected.
 - assert (present : reject_origin_neutral_agreement parent <> None) by (rewrite rejected; discriminate).
   exact (try_origin_neutral_rejection_value_total wfΣ hInj hHeads hNorm hComparison guards parent value nonproof present
     positive ownPositive opaque ownOpaque leftGuards rightGuards typeGuards ownTypeGuards no_rejection).
 - pose proof (reject_origin_neutral_none parent rejected) as [heads rest].
   assert (leftType : decide_positive_type_typed_using wfΣ hInj hHeads hNorm hComparison guards parent.(origin_request).(problem_type_sorted) <> None).
   { destruct positive as [witness]. exact (decide_positive_type_using_total wfΣ hInj hHeads hNorm hComparison guards typeGuards _ witness). }
   assert (rightType : decide_positive_type_typed_using wfΣ hInj hHeads hNorm hComparison guards parent.(request_origin).(origin_type_sorted) <> None).
   { destruct ownPositive as [witness]. exact (decide_positive_type_using_total wfΣ hInj hHeads hNorm hComparison guards ownTypeGuards _ witness). }
   exact (try_origin_recursive_optional_cofix_total wfΣ hInj hHeads hNorm hComparison guards parent supported later later_total
     (el_compare_total wfΣ hInj hHeads hNorm hComparison guards parent supported later later_total)
     (el_compare_total wfΣ hInj hHeads hNorm hComparison (fun _ _ _ _ _ _ _ _ => None) parent supported later later_total)
     ds idx args ds' idx' args' spine spine' heads value nonproof leftType rightType
     (guarded_opaque_cofix_spine_total guards _ _ _ parent.(origin_request).(problem_left_typed) ds idx args spine)
     (guarded_opaque_cofix_spine_total guards _ _ _ parent.(origin_request).(problem_right_typed) ds' idx' args' spine') no_recursive).
Qed.
End CofixDispatch.
