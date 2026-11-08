(* Distributed under the terms of the MIT license. *)
(** Restoration respects computational skeletons. For a source excluding the
    older markers, restoring an instantiated term is computationally the same
    as instantiating it with restored actual parameters. Marker-containing
    actuals are allowed, including through a finite stack of restorations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICUnivSubst PCUICGuardSpecification PCUICTyping.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityMarkerRestoration
 PCUICNestedPositivityRestorationAccessibility PCUICNestedPositivityRestorationComputation
 PCUICPositivitySkeleton PCUICPositivityPreservation PCUICNestedPositivityRestorationReduction.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Lemma nested_restored_skeleton_parameters n parameters:
 map annotation_skeleton(map(lift n 0)parameters)=map(lift n 0)(map annotation_skeleton parameters).
Proof. rw !map_map. apply map_ext. intro t. apply annotation_skeleton_lift. Qed.
Lemma nested_restored_skeleton_parameters_comp n parameters:
 map(fun t=>annotation_skeleton(lift n 0 t))parameters=
 map(lift n 0)(map annotation_skeleton parameters).
Proof. rw -(map_map (lift n 0) annotation_skeleton). apply nested_restored_skeleton_parameters. Qed.
Ltac restored_skeleton_child :=
 match goal with
 | ih:forall parameters,_ |- annotation_skeleton(nested_restore_marker _ _ (map(lift ?n 0)?parameters)_) = _ =>
   let same:=fresh "same" in pose proof(ih (map(lift n 0)parameters))as same;
   rw nested_restored_skeleton_parameters ?map_map in same;exact same
 end.
Lemma nested_restore_marker_skeleton marker owner t:
 forall parameters,
 annotation_skeleton(nested_restore_marker marker owner parameters t)=
 nested_restore_marker marker owner(map annotation_skeleton parameters)(annotation_skeleton t).
Proof.
 induction t using term_forall_list_ind;intro parameters;cbn;
 unfold map_def,map_def_su in *;cbn in *;rw ?map_map ?length_map;
 try solve[solve_all;repeat progress(f_equal;solve_all);
  rw ?nested_restored_skeleton_parameters ?nested_restored_skeleton_parameters_comp;try solve[eauto];restored_skeleton_child].
 - assert(mapped:map(fun t=>annotation_skeleton(nested_restore_marker marker owner parameters t))args=
    map(fun t=>nested_restore_marker marker owner(map annotation_skeleton parameters)(annotation_skeleton t))args).
   { apply map_ext_in. intros t member. destruct(All_In _ _ _ member X)as[ih]. apply ih. }
   destruct(eqb_spec i marker);cbn;rw ?map_app ?map_map mapped;reflexivity.
 - unfold test_predicate_k,test_branch_k in *. destruct p;cbn in *.
   unfold erased_context;rw ?map_map ?length_map.
   f_equal;solve_all;f_equal;solve_all;cbn in *;
   rw ?length_map ?nested_restored_skeleton_parameters ?nested_restored_skeleton_parameters_comp;try solve[eauto].
 all: restored_skeleton_child.
Qed.
Lemma nested_restore_marker_same_skeleton marker owner parameters parameters' t t'
 (prefix:map annotation_skeleton parameters=map annotation_skeleton parameters')
 (same:annotation_skeleton t=annotation_skeleton t'):
 annotation_skeleton(nested_restore_marker marker owner parameters t)=
 annotation_skeleton(nested_restore_marker marker owner parameters' t').
Proof. now rw !nested_restore_marker_skeleton prefix same. Qed.
Lemma nested_restore_markers_same_skeleton entries t t'
 (same:annotation_skeleton t=annotation_skeleton t'):
 annotation_skeleton(nested_restore_markers entries t)=
 annotation_skeleton(nested_restore_markers entries t').
Proof.
 induction entries;[exact same|]. cbn[nested_restore_markers].
 apply nested_restore_marker_same_skeleton;[reflexivity|exact IHentries].
Qed.
Lemma nested_restore_marker_fresh_instance marker owner parameters u actual t
 (free:no_ind_occ marker.(inductive_mind)t):
 annotation_skeleton(nested_restore_marker marker owner parameters(nested_constructor_instance u actual t))=
 annotation_skeleton(nested_constructor_instance u(map(nested_restore_marker marker owner parameters)actual)t).
Proof.
 unfold nested_constructor_instance.
 pose proof(nested_restore_marker_computational_substitution marker owner(subst_instance u t)
   (List.rev actual)0 parameters)as same.
 rw map_lift0 in same. cbn in same.
 rw (nested_restore_marker_absent marker owner(subst_instance u t))in same;
 [now rw no_ind_occ_subst_instance|].
 rw same annotation_skeleton_subst !map_rev !map_map. reflexivity.
Qed.
Theorem nested_restore_markers_fresh_instance entries u actual t
 (free:All(fun entry=>no_ind_occ entry.(restoration_marker_head).(inductive_mind)t)entries):
 annotation_skeleton(nested_restore_markers entries(nested_constructor_instance u actual t))=
 annotation_skeleton(nested_constructor_instance u(map(nested_restore_markers entries)actual)t).
Proof.
 induction free.
 - cbn[nested_restore_markers]. rw map_id. reflexivity.
 - cbn[nested_restore_markers].
   etransitivity;[eapply nested_restore_marker_same_skeleton;[reflexivity|exact IHfree]|].
   rw nested_restore_marker_fresh_instance;[exact p|].
   unfold nested_constructor_instance. now rw map_map.
Qed.
Lemma nested_restore_markers_inductive entries ind u args
 (different:All(fun entry=>ind<>entry.(restoration_marker_head))entries):
 nested_restore_markers entries(tInd ind u args)=
 tInd ind u(map(nested_restore_markers entries)args).
Proof.
 induction different.
 - cbn[nested_restore_markers]. now rw map_id.
 - change(nested_restore_marker x.(restoration_marker_head) x.(restoration_owner_head)
     x.(restoration_omitted_parameters)(nested_restore_markers l(tInd ind u args)) =
     tInd ind u(map(fun t=>nested_restore_marker x.(restoration_marker_head) x.(restoration_owner_head)
       x.(restoration_omitted_parameters)(nested_restore_markers l t))args)).
   rw IHdifferent. cbn[nested_restore_marker].
   destruct(eqb_spec ind x.(restoration_marker_head));[contradiction|]. now rw map_map.
Qed.

Lemma nested_restore_markers_app entries next source:
 nested_restore_markers(entries++next)source=
 nested_restore_markers entries(nested_restore_markers next source).
Proof. unfold nested_restore_markers. apply fold_right_app. Qed.

Theorem nested_restorations_reduction {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)entries Γ source target
 (fresh:All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries)
 (reduced:positivity_reduction Σ Γ source target):
 ∑ actual,positivity_reduction Σ Γ(nested_restore_markers entries source)actual *
  (annotation_skeleton actual=annotation_skeleton(nested_restore_markers entries target)).
Proof.
 induction fresh.
 - exists target. split;[exact reduced|reflexivity].
 - destruct IHfresh as[intermediate[steps same]].
   destruct(nested_restoration_reduction wfΣ x.(restoration_marker_head)x.(restoration_owner_head)
     x.(restoration_omitted_parameters)p _ _ _ steps)as[actual[restored_steps alignment]].
   exists actual. split;[exact restored_steps|].
   etransitivity;[exact alignment|]. apply nested_restore_marker_same_skeleton;[reflexivity|exact same].
Qed.
(** Restoration is monotone for lift erasure: the omitted prefix is inserted
    identically on both sides. *)
Lemma nested_restore_marker_erasure marker owner t t' (e:lift_erasure t t'):
 forall parameters,lift_erasure(nested_restore_marker marker owner parameters t)
  (nested_restore_marker marker owner parameters t').
Proof.
 induction e using lift_erasure_rect';intros parameters;cbn[nested_restore_marker].
 all:try solve[constructor;auto].
 - constructor. apply All2_map. eapply All2_impl;[exact X0|]. auto.
 - destruct(eqb ind marker);constructor;[apply All2_app;[apply All2_refl;intros;apply lift_erasure_refl|]|];
   apply All2_map;eapply All2_impl;try exact X0;auto.
 - constructor. apply All2_map. eapply All2_impl;[exact X0|]. auto.
 - constructor;cbn;auto.
   + apply All2_map. eapply All2_impl;[exact X0|]. auto.
   + rw(erased_context_length _ _ H0). auto.
   + apply All2_map. eapply All2_impl;[exact X2|]. intros b b'[hctx hb]. cbn. split;[exact hctx|].
     rw(erased_context_length _ _ hctx). auto.
 - constructor. apply All2_map. rw(All2_length X). eapply All2_impl;[exact X0|].
   intros d d'[n'[ty[body ra]]]. cbn. repeat split;auto.
 - constructor. apply All2_map. rw(All2_length X). eapply All2_impl;[exact X0|].
   intros d d'[n'[ty[body ra]]]. cbn. repeat split;auto.
 - apply le_prim.
   change(tPrim(map_prim(nested_restore_marker marker owner parameters)p))
     with(nested_restore_marker marker owner parameters(tPrim p)).
   change(tPrim(map_prim(nested_restore_marker marker owner parameters)p'))
     with(nested_restore_marker marker owner parameters(tPrim p')).
   apply nested_restore_marker_same_skeleton;[reflexivity|exact H].
Qed.
Lemma nested_restore_markers_erasure entries t t' (e:lift_erasure t t'):
 lift_erasure(nested_restore_markers entries t)(nested_restore_markers entries t').
Proof.
 induction entries;[exact e|]. cbn[nested_restore_markers fold_right].
 apply nested_restore_marker_erasure,IHentries.
Qed.
