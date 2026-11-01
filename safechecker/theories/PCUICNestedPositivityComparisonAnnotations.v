(* Distributed under the terms of the MIT license. *)
(** Nested positivity is invariant under reconstruction of annotation caches.
    Fresh markers remain symbolic. Closedness of instantiated fields is derived
    from checked original container declarations, not marker typing. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNestedPositivity PCUICClosed PCUICCaseInstantiation PCUICUnivSubst.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import PCUICPositivityAnnotations
 PCUICNestedPositivitySourceTyping TemplateNestedPositivityAbstractionReflection TemplateNestedPositivityInstantiation.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityAnnotations PCUICNestedPositivityComparisonInvariants.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section NestedAnnotations.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ : global_env_ext} {wfΣ : wf Σ} (cmp:global_env_ext->context->conv_pb->term->term->term->Type)
 (kn : kername) (md : mutual_inductive_body).

Fixpoint comparison_positive_argument_annotation_transport heads Γ t
 (positive : comparison_positive_argument cmp Σ kn md heads Γ t) {struct positive} :
 forall Γ' t', same_computational_annotations t t' -> closedn #|Γ'| t' ->
 comparison_positive_argument cmp Σ kn md heads Γ' t'
with comparison_positive_container_annotation_transport heads Γ marker u t
 (positive : comparison_positive_container cmp Σ kn md heads Γ marker u t) {struct positive} :
 forall Γ' t', same_computational_annotations t t' -> closedn #|Γ'| t' ->
 comparison_positive_container cmp Σ kn md heads Γ' marker u t'.
Proof.
 - intros Γ' t' same closed.
   destruct positive as
    [heads Γ t absent
    |heads Γ args ind body arity absent selected
    |heads Γ na sA sB A B absent positive
    |heads Γ na s b A B T positive
    |heads Γ t reduct red positive
    |heads Γ ind u args member absent
    |heads Γ ind u args container body nrec declared single independent index foreign
      npars bounded arity absent original_closed constructors].
   + apply cpa_closed. exact (same_annotations_block_absence _ _ _ _ _ same closed absent).
   + destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
     injection same as names instances arguments. rw -names -instances.
     eapply cpa_recursive; [|eapply same_annotations_arguments; eassumption|exact selected].
     pose proof (f_equal (@List.length term) arguments) as counts.
     rw !length_map in counts. now rw -counts.
   + destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
     injection same as names types bodies. cbn in closed. move/andP: closed=> [domain bodyclosed].
     apply cpa_product.
     * exact (same_annotations_block_absence _ _ _ _ _ types domain absent).
     * eapply comparison_positive_argument_annotation_transport; eassumption.
   + destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
     injection same as names values types bodies.
     apply cpa_let. eapply comparison_positive_argument_annotation_transport; [exact positive| |].
     * apply same_annotations_subst; [cbn; now rw values|exact bodies].
     * cbn in closed. move/andP: closed=> [/andP [/andP [value tyclosed] bodyclosed] cache].
       apply closedn_subst0; [cbn; now rw value|cbn; now rw Nat.add_1_r].
   + destruct (skeleton_reduction_simulation Σ Γ Γ' t reduct red t' same) as [u' [reduces aligned]].
     eapply cpa_reduction; [exact reduces|].
     eapply comparison_positive_argument_annotation_transport; [exact positive|exact aligned|].
     exact (positivity_reduction_closed _ _ _ _ reduces _ closed).
   + destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
     injection same as names instances arguments. rw -names -instances.
     apply cpa_head; [exact member|eapply same_annotations_arguments; eassumption].
   + destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
     injection same as names instances arguments. rw -names -instances.
     lazymatch type of arguments with map _ _ = map _ ?actual => rename actual into args' end.
     assert (same_params : map annotation_skeleton (firstn container.(ind_npars) args) =
       map annotation_skeleton (firstn container.(ind_npars) args')).
     { now rw -!firstn_map arguments. }
     assert (lengths : #|args| = #|args'|).
     { pose proof (f_equal (@List.length term) arguments) as counts. now rw !length_map in counts. }
     eapply cpa_nested with (container:=container) (body:=body) (nrec:=nrec).
     * exact declared.
     * exact single.
     * now rw -(nested_index_annotations kn u container.(ind_params) _ _ body same_params).
     * exact index.
     * exact foreign.
     * exact npars.
     * exact bounded.
     * now rw -lengths.
     * eapply same_annotations_arguments with (args := skipn nrec args).
       -- now rw -!skipn_map arguments.
       -- now apply forallb_skipn.
       -- exact absent.
     * exact closed.
     * intros marker missing different zero fresh_heads fresh_arguments fresh_sources.
       assert (old_fresh : All (fun occurrence_term => Box (no_ind_occ marker.(inductive_mind) occurrence_term)) args).
       { eapply nested_same_occurrences; [symmetry; exact arguments|exact fresh_arguments]. }
       specialize (constructors marker missing different zero fresh_heads old_fresh fresh_sources).
       assert (count : #|firstn container.(ind_npars) args'| = #|smash_context [] container.(ind_params)|).
       { rw length_firstn smash_context_length -npars. apply Nat.min_l.
         rw -lengths arity (nested_declared_inductive_arity (wfΣ := wfΣ) _ _ _ _ declared).
         rw npars. cbn. lia. }
       assert (sources : All (fun cd => closedn #|firstn container.(ind_npars) args'|
          (nested_constructor_source ind.(inductive_mind) container body cd)) body.(ind_ctors)).
       { rw count. destruct ind as [owner idx]. cbn in index. subst idx.
         pose proof (nested_declared_body_sources_typed (wfΣ := wfΣ) _ _ _ declared) as typed_sources.
         eapply All_impl; [exact typed_sources|]. intros cd [T typed].
         exact (subject_closed (Σ := (Σ.1,container.(ind_universes))) (wfΣ := wfΣ) typed). }
       revert constructors sources. generalize body.(ind_ctors). fix fields 2.
       intros cds constructors sources. destruct constructors as [|cd cds [abstracted [abstracts positive]] rest].
       -- constructor.
       -- destruct (nested_all_uncons sources) as [source_closed rest_closed].
          constructor; [exists abstracted; split; [exact abstracts|]|now apply fields].
          eapply comparison_positive_container_annotation_transport; [exact positive| |].
          ++ unfold nested_constructor_instance. apply same_annotations_subst; [|reflexivity].
             now rw !map_rev same_params.
          ++ eapply nested_comparison_constructor_instance_closed; [exact abstracts|exact source_closed|].
             apply All_forallb. apply All_firstn. now apply forallb_All.
 - intros Γ' t' same closed. destruct positive as
    [heads Γ marker u args absent
    |heads Γ marker u na sA sB A B argument body
    |heads Γ marker u na s b A B T positive
    |heads Γ marker u t reduct red positive].
   + destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
     injection same as names instances arguments. rw -names -instances.
     apply cpc_conclusion. eapply same_annotations_arguments; eassumption.
   + destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
     injection same as names types bodies. cbn in closed. move/andP: closed=> [domain bodyclosed].
     apply cpc_product.
     * eapply comparison_positive_argument_annotation_transport; eassumption.
     * eapply comparison_positive_container_annotation_transport; eassumption.
   + destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
     injection same as names values types bodies. apply cpc_let.
     eapply comparison_positive_container_annotation_transport; [exact positive| |].
     * apply same_annotations_subst; [cbn; now rw values|exact bodies].
     * cbn in closed. move/andP: closed=> [/andP [/andP [value tyclosed] bodyclosed] cache].
       apply closedn_subst0; [cbn; now rw value|cbn; now rw Nat.add_1_r].
   + destruct (skeleton_reduction_simulation Σ Γ Γ' t reduct red t' same) as [u' [reduces aligned]].
     eapply cpc_reduction; [exact reduces|].
     eapply comparison_positive_container_annotation_transport; [exact positive|exact aligned|].
     exact (positivity_reduction_closed _ _ _ _ reduces _ closed).
Defined.
Theorem comparison_positive_constructor_annotation_transport i Γ t
 (positive : comparison_positive_constructor cmp Σ kn md i Γ t) :
 forall Γ' t', same_computational_annotations t t' -> closedn #|Γ'| t' ->
 comparison_positive_constructor cmp Σ kn md i Γ' t'.
Proof.
 induction positive; intros Γ' t' same closed.
 - destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
   injection same as names instances arguments. rw -names -instances.
   apply cpc_outer_conclusion. eapply same_annotations_arguments; eassumption.
 - destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
   injection same as names types bodies. cbn in closed. move/andP: closed=> [domain bodyclosed].
   apply cpc_outer_product.
   + eapply comparison_positive_argument_annotation_transport; eassumption.
   + apply IHpositive; assumption.
 - destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
   injection same as names values types bodies. apply cpc_outer_let. apply IHpositive.
   + apply same_annotations_subst; [cbn; now rw values|exact bodies].
   + cbn in closed. move/andP: closed=> [/andP [/andP [value tyclosed] bodyclosed] cache].
     apply closedn_subst0; [cbn; now rw value|cbn; now rw Nat.add_1_r].
Qed.
End NestedAnnotations.
