(* Distributed under the terms of the MIT license. *)
(** Restoration commutes computationally with arbitrary substitution, including
    inserted markers. Cached annotations are compared by their skeletons.
    All selected rules except constructor-case contraction are simulated,
    including fix/cofix unfolding and congruences; chains retain that explicit
    restriction. RestorationReduction completes the case-contraction rule and
    removes that restriction. No endpoint typing is required for simulation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICPositivityReduction PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICClosed PCUICGuardSpecification PCUICTyping.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityMarkerRestoration
 PCUICNestedPositivityRestorationSubstitution PCUICPositivitySkeleton
 PCUICPositivityReduce PCUICNestedPositivityFreshness PCUICPositivityPreservation.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Local Open Scope type_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Lemma nested_restore_prefix_lifts b k parameters:
 map(lift b 0)(map(lift k 0)parameters)=map(lift(b+k)0)parameters.
Proof. rw map_map. apply map_ext. intro t. apply simpl_lift;lia. Qed.
Lemma nested_restore_prefix_lifts_comp b k parameters:
 map(fun t=>lift b 0(lift k 0 t))parameters=map(lift(b+k)0)parameters.
Proof. rw -(map_map (lift k 0) (lift b 0)). apply nested_restore_prefix_lifts. Qed.
Lemma nested_restore_prefix_substitution values k parameters:
 map(subst values k)(map annotation_skeleton(map(lift(k+#|values|)0)parameters))=
 map annotation_skeleton(map(lift k 0)parameters).
Proof.
 rw !map_map. apply map_ext. intro t. rw !annotation_skeleton_lift.
 replace(k+#|values|)with(#|values|+k)by lia. apply simpl_subst_rec;lia.
Qed.
Ltac restored_substitution_child :=
 match goal with
 | ih:forall (values:list term)(k:nat)(parameters:list term), _ |- _ =>
   eapply ih
 end.
Lemma nested_restore_marker_computational_substitution marker owner t:
 forall values k parameters,
 annotation_skeleton(nested_restore_marker marker owner(map(lift k 0)parameters)(subst values k t))=
 subst(map(fun value=>annotation_skeleton(nested_restore_marker marker owner parameters value))values)k
  (annotation_skeleton(nested_restore_marker marker owner(map(lift(k+#|values|)0)parameters)t)).
Proof.
 induction t using term_forall_list_ind;intros values cutoff parameters;cbn;
 unfold map_def,map_def_su,map_predicate_k,map_branch_k in *;cbn in *;
 rw ?map_map ?length_map ?nested_restore_prefix_lifts_comp ?nested_restore_prefix_lifts;
 try solve[solve_all;repeat progress(f_equal;solve_all);try restored_substitution_child].
 - destruct(leb cutoff n);cbn;[|reflexivity]. rw nth_error_map.
   destruct(nth_error values(n-cutoff))as[value|]eqn:selected;cbn;
   [rw nested_restore_marker_lift annotation_skeleton_lift;reflexivity|now rw ?length_map].
 - assert(mapped:map(fun x=>annotation_skeleton(nested_restore_marker marker owner(map(lift cutoff 0)parameters)(subst values cutoff x)))args=
    map(fun x=>subst(map(fun value=>annotation_skeleton(nested_restore_marker marker owner parameters value))values)cutoff
      (annotation_skeleton(nested_restore_marker marker owner(map(lift(cutoff+#|values|)0)parameters)x)))args).
   { apply map_ext_in. intros x member. destruct(All_In _ _ _ member X)as[ih]. apply ih. }
   destruct(eqb_spec i marker);cbn;rw ?map_app ?map_map mapped;[|reflexivity].
   f_equal. f_equal.
   pose proof(nested_restore_prefix_substitution
     (map(fun value=>annotation_skeleton(nested_restore_marker marker owner parameters value))values)
     cutoff parameters)as normalized.
   rw !map_map length_map in normalized. exact(eq_sym normalized).

 - destruct p;cbn in *;unfold erased_context;rw ?map_map ?length_map;
   f_equal;solve_all;f_equal;solve_all;cbn in *;
   rw ?length_map ?nested_restore_prefix_lifts_comp ?nested_restore_prefix_lifts;
   try solve[eauto];try restored_substitution_child.
 all: cbn[id];rw !Nat.add_assoc;restored_substitution_child.
Qed.

Lemma nested_restore_marker_beta_substitution marker owner parameters body value:
 annotation_skeleton(subst0[nested_restore_marker marker owner parameters value]
   (nested_restore_marker marker owner(map(lift 1 0)parameters)body))=
 annotation_skeleton(nested_restore_marker marker owner parameters(subst0[value]body)).
Proof.
 pose proof(nested_restore_marker_computational_substitution marker owner body [value] 0 parameters)as same.
 rw map_lift0 in same. rw annotation_skeleton_subst. cbn in same |- *. now symmetry.
Qed.
Section Simulation.
Context {cf:checker_flags}(Σ:global_env_ext)(marker owner:inductive)(parameters:list term).
Lemma nested_restored_beta_step Γ na sa sb A B na' sa' sb' A' B' body value:
 ∑ next,positivity_step Σ Γ
   (nested_restore_marker marker owner parameters
    (tApp na sa sb A B(tLambda na' sa' sb' A' B' body)value))next *
   (annotation_skeleton next=
    annotation_skeleton(nested_restore_marker marker owner parameters(subst0[value]body))).
Proof.
 exists(subst0[nested_restore_marker marker owner parameters value]
   (nested_restore_marker marker owner(map(lift 1 0)parameters)body)).
 split;[apply pos_beta|apply nested_restore_marker_beta_substitution].
Qed.
Lemma nested_restored_zeta_step Γ na s value A body B:
 ∑ next,positivity_step Σ Γ
   (nested_restore_marker marker owner parameters(tLetIn na s value A body B))next *
   (annotation_skeleton next=
    annotation_skeleton(nested_restore_marker marker owner parameters(subst0[value]body))).
Proof.
 exists(subst0[nested_restore_marker marker owner parameters value]
   (nested_restore_marker marker owner(map(lift 1 0)parameters)body)).
 split;[apply pos_zeta|apply nested_restore_marker_beta_substitution].
Qed.
End Simulation.

Lemma nested_restore_marker_fix_spine marker owner parameters t:
 fix_spine(nested_restore_marker marker owner parameters t)=fix_spine t.
Proof.
 induction t using term_forall_list_ind;cbn[nested_restore_marker];try reflexivity.
 - now rw !fix_spine_app.
 - destruct(eqb_spec i marker);reflexivity.
Qed.
Section SelectedSimulation.
Context {cf:checker_flags}(Σ:global_env_ext)(marker owner:inductive)(parameters:list term).
Lemma nested_restored_projection_step Γ p u pars s inst args value
 (selected:nth_error args (p.(proj_npars)+p.(proj_arg))=Some value):
 positivity_step Σ Γ
  (nested_restore_marker marker owner parameters(tProj p u pars s(tConstruct p.(proj_ind) 0 inst args)))
  (nested_restore_marker marker owner parameters value).
Proof. apply pos_proj. now rw nth_error_map selected. Qed.
Lemma nested_restored_application_step Γ na sa sb A B f f' arg reduced
 (not_fix:fix_spine f=false)
 (step:positivity_step Σ Γ(nested_restore_marker marker owner parameters f)reduced)
 (same:annotation_skeleton reduced=annotation_skeleton(nested_restore_marker marker owner parameters f')):
 ∑ next,positivity_step Σ Γ
  (nested_restore_marker marker owner parameters(tApp na sa sb A B f arg))next *
  (annotation_skeleton next=annotation_skeleton(nested_restore_marker marker owner parameters(tApp na sa sb A B f' arg))).
Proof.
 exists(tApp na sa sb A B reduced(nested_restore_marker marker owner parameters arg)). split.
 - apply pos_step_app;[now rw nested_restore_marker_fix_spine|exact step].
 - cbn. now rw same.
Qed.
Lemma nested_restored_case_step Γ ci p c c' branches reduced mdecl idecl
 (declared:lookup_inductive Σ ci.(ci_ind)=Some(mdecl,idecl))
 (relevant:idecl.(ind_relevance)=Relevant)
 (step:positivity_step Σ Γ(nested_restore_marker marker owner parameters c)reduced)
 (same:annotation_skeleton reduced=annotation_skeleton(nested_restore_marker marker owner parameters c')):
 ∑ next,positivity_step Σ Γ
  (nested_restore_marker marker owner parameters(tCase ci p c branches))next *
  (annotation_skeleton next=annotation_skeleton(nested_restore_marker marker owner parameters(tCase ci p c' branches))).
Proof.
 cbn[nested_restore_marker]. eexists. split;[eapply pos_step_case;eassumption|]. cbn. now rw same.
Qed.
Lemma nested_restored_projection_congruence Γ p u pars s c c' reduced
 (step:positivity_step Σ Γ(nested_restore_marker marker owner parameters c)reduced)
 (same:annotation_skeleton reduced=annotation_skeleton(nested_restore_marker marker owner parameters c')):
 ∑ next,positivity_step Σ Γ
  (nested_restore_marker marker owner parameters(tProj p u pars s c))next *
  (annotation_skeleton next=annotation_skeleton(nested_restore_marker marker owner parameters(tProj p u pars s c'))).
Proof.
 cbn[nested_restore_marker]. eexists. split;[now apply pos_step_proj|]. cbn. now rw same.
Qed.
Context {gc:GuardChecker}{gcc:GuardCheckerCorrect}(wfΣ:wf Σ)
 (fresh:lookup_env Σ marker.(inductive_mind)=None).
Lemma nested_restored_delta_step Γ name u declaration body
 (declared:declared_constant Σ name declaration)(value:declaration.(cst_body)=Some body)
 (closed:closed body):
 positivity_step Σ Γ(nested_restore_marker marker owner parameters(tConst name u))
   (nested_restore_marker marker owner parameters(subst_instance u body)).
Proof.
 rw (nested_restore_marker_absent marker owner (subst_instance u body) parameters).
 - rw no_ind_occ_subst_instance. eapply declared_constant_body_fresh_absent;
     [exact wfΣ| |exact declared|exact value]. now apply fresh_global_iff_lookup_global_None.
 - apply pos_delta with(decl:=declaration);try assumption.
   exact(declared_constant_to_gen (wfΣ:=wfΣ) declared).
Qed.
End SelectedSimulation.

Definition nested_restored_definitions marker owner parameters (defs:mfixpoint):mfixpoint:=
 map(map_def(nested_restore_marker marker owner parameters)
   (nested_restore_marker marker owner(map(lift #|defs| 0)parameters)))defs.
Lemma nested_restore_fix_subst marker owner parameters defs:
 map(nested_restore_marker marker owner parameters)(fix_subst defs)=
 fix_subst(nested_restored_definitions marker owner parameters defs).
Proof.
 unfold fix_subst. change #|nested_restored_definitions marker owner parameters defs| with
 #|map(map_def(nested_restore_marker marker owner parameters)
   (nested_restore_marker marker owner(map(lift #|defs| 0)parameters)))defs|.
 rw length_map. generalize #|defs|. intro n. induction n;cbn;[reflexivity|now rw IHn].
Qed.
Lemma nested_restore_cofix_subst marker owner parameters defs:
 map(nested_restore_marker marker owner parameters)(cofix_subst defs)=
 cofix_subst(nested_restored_definitions marker owner parameters defs).
Proof.
 unfold cofix_subst. change #|nested_restored_definitions marker owner parameters defs| with
 #|map(map_def(nested_restore_marker marker owner parameters)
   (nested_restore_marker marker owner(map(lift #|defs| 0)parameters)))defs|.
 rw length_map. generalize #|defs|. intro n. induction n;cbn;[reflexivity|now rw IHn].
Qed.
Lemma nested_restored_unfold_fix marker owner parameters defs idx narg body
 (unfolds:unfold_fix defs idx=Some(narg,body)):
 ∑ restored,(unfold_fix(nested_restored_definitions marker owner parameters defs)idx=Some(narg,restored)) *
   (annotation_skeleton restored=annotation_skeleton(nested_restore_marker marker owner parameters body)).
Proof.
 unfold unfold_fix in unfolds |- *. unfold nested_restored_definitions at 1. rw nth_error_map.
 destruct(nth_error defs idx)as[d|];[|discriminate]. injection unfolds as <- <-. cbn.
 eexists. split;[reflexivity|].
 pose proof(nested_restore_marker_computational_substitution marker owner d.(dbody)(fix_subst defs)0 parameters)as same.
 rw map_lift0 fix_subst_length in same.
 rw annotation_skeleton_subst -nested_restore_fix_subst map_map. exact(eq_sym same).
Qed.
Lemma nested_restored_unfold_cofix marker owner parameters defs idx narg body
 (unfolds:unfold_cofix defs idx=Some(narg,body)):
 ∑ restored,(unfold_cofix(nested_restored_definitions marker owner parameters defs)idx=Some(narg,restored)) *
   (annotation_skeleton restored=annotation_skeleton(nested_restore_marker marker owner parameters body)).
Proof.
 unfold unfold_cofix in unfolds |- *. unfold nested_restored_definitions at 1. rw nth_error_map.
 destruct(nth_error defs idx)as[d|];[|discriminate]. injection unfolds as <- <-. cbn.
 eexists. split;[reflexivity|].
 pose proof(nested_restore_marker_computational_substitution marker owner d.(dbody)(cofix_subst defs)0 parameters)as same.
 rw map_lift0 cofix_subst_length in same.
 rw annotation_skeleton_subst -nested_restore_cofix_subst map_map. exact(eq_sym same).
Qed.

Definition nested_restored_annot marker owner parameters(a:app_annot):app_annot:=
 mk_app_annot a.(aa_name)a.(aa_sdom)a.(aa_scod)a.(aa_dom)a.(aa_cod)
  (nested_restore_marker marker owner parameters a.(aa_arg)).
Lemma nested_restore_marker_mkApps marker owner parameters t args:
 nested_restore_marker marker owner parameters(mkApps t args)=
 mkApps(nested_restore_marker marker owner parameters t)
   (map(nested_restored_annot marker owner parameters)args).
Proof. induction args in t|-*;cbn;[reflexivity|now rw IHargs]. Qed.
Lemma nested_restored_telescope marker owner parameters t n na:
 telescope_binder n t=Some na ->
 telescope_binder n(nested_restore_marker marker owner parameters t)=Some na.
Proof.
 induction t in parameters,n|-*;cbn;try discriminate.
 all: first [ apply IHt | destruct n; cbn; [trivial|apply IHt2] | apply IHt3 ].
Qed.
Lemma nested_restored_fix_relevance marker owner parameters defs idx rel:
 fix_recursive_relevance defs idx=Some rel ->
 fix_recursive_relevance(nested_restored_definitions marker owner parameters defs)idx=Some rel.
Proof.
 unfold fix_recursive_relevance,nested_restored_definitions. rw nth_error_map.
 destruct(nth_error defs idx)as[d|];cbn;[|discriminate].
 destruct(telescope_binder d.(rarg)d.(dtype))as[na|]eqn:found;[|discriminate].
 rw (nested_restored_telescope marker owner parameters _ _ _ found). trivial.
Qed.
Lemma nested_restored_constructor_argument marker owner parameters n args:
 is_constructor n args=true ->
 is_constructor n(map(nested_restore_marker marker owner parameters)args)=true.
Proof.
 unfold is_constructor. rw nth_error_map. destruct(nth_error args n)as[t|];cbn;[|discriminate].
 destruct t;cbn;try discriminate;reflexivity.
Qed.
Section RecursiveSimulation.
Context {cf:checker_flags}(Σ:global_env_ext)(marker owner:inductive)(parameters:list term).
Lemma nested_restored_fix_step Γ defs idx args narg fn
 (relevant:fix_recursive_relevance defs idx=Some Relevant)
 (unfolds:unfold_fix defs idx=Some(narg,fn))
 (constructor:is_constructor narg(map aa_arg args)=true):
 ∑ next,positivity_step Σ Γ(nested_restore_marker marker owner parameters(mkApps(tFix defs idx)args))next *
 (annotation_skeleton next=annotation_skeleton(nested_restore_marker marker owner parameters(mkApps fn args))).
Proof.
 destruct(nested_restored_unfold_fix marker owner parameters _ _ _ _ unfolds)as[restored[unfolded same]].
 exists(mkApps restored(map(nested_restored_annot marker owner parameters)args)). split.
 - rw nested_restore_marker_mkApps. eapply pos_fix.
   + now apply nested_restored_fix_relevance.
   + exact unfolded.
   + rw map_map. change(is_constructor narg(map(fun a=>nested_restore_marker marker owner parameters a.(aa_arg))args)=true).
     rw -(map_map aa_arg(nested_restore_marker marker owner parameters)args).
     now apply nested_restored_constructor_argument.
 - rw nested_restore_marker_mkApps !skeleton_mkApps same. reflexivity.
Qed.
Lemma nested_restored_cofix_projection Γ p u pars s defs idx args narg fn
 (unfolds:unfold_cofix defs idx=Some(narg,fn)):
 ∑ next,positivity_step Σ Γ
 (nested_restore_marker marker owner parameters(tProj p u pars s(mkApps(tCoFix defs idx)args)))next *
 (annotation_skeleton next=annotation_skeleton(nested_restore_marker marker owner parameters(tProj p u pars s(mkApps fn args)))).
Proof.
 destruct(nested_restored_unfold_cofix marker owner parameters _ _ _ _ unfolds)as[restored[unfolded same]].
 exists(tProj p u pars s(mkApps restored(map(nested_restored_annot marker owner parameters)args))). split.
 - cbn[nested_restore_marker]. rw nested_restore_marker_mkApps. now apply pos_cofix_proj with(narg:=narg).
 - cbn[nested_restore_marker annotation_skeleton]. rw nested_restore_marker_mkApps !skeleton_mkApps same. reflexivity.
Qed.
End RecursiveSimulation.

Section FixArgument.
Context {cf:checker_flags}(Σ:global_env_ext)(marker owner:inductive)(parameters:list term).
Lemma nested_restored_fix_argument Γ defs idx pre a suffix value reduced narg fn
 (relevant:fix_recursive_relevance defs idx=Some Relevant)
 (unfolds:unfold_fix defs idx=Some(narg,fn))(position:#|pre|=narg)
 (step:positivity_step Σ Γ(nested_restore_marker marker owner parameters a.(aa_arg))reduced)
 (same:annotation_skeleton reduced=annotation_skeleton(nested_restore_marker marker owner parameters value)):
 ∑ next,positivity_step Σ Γ
  (nested_restore_marker marker owner parameters(mkApps(tFix defs idx)(pre++a::suffix)))next *
  (annotation_skeleton next=annotation_skeleton(nested_restore_marker marker owner parameters
    (mkApps(tFix defs idx)(pre++mk_app_annot a.(aa_name)a.(aa_sdom)a.(aa_scod)a.(aa_dom)a.(aa_cod)value::suffix)))).
Proof.
 destruct(nested_restored_unfold_fix marker owner parameters _ _ _ _ unfolds)as[restored[unfolded matches]].
 exists(mkApps(tFix(nested_restored_definitions marker owner parameters defs)idx)
   (map(nested_restored_annot marker owner parameters)pre++
    mk_app_annot a.(aa_name)a.(aa_sdom)a.(aa_scod)a.(aa_dom)a.(aa_cod)reduced::
    map(nested_restored_annot marker owner parameters)suffix)). split.
 - rw nested_restore_marker_mkApps map_app. cbn[map].
   apply pos_fix_arg with(narg:=narg)(fn:=restored)(a:=nested_restored_annot marker owner parameters a).
   + now apply nested_restored_fix_relevance.
   + exact unfolded.
   + now rw length_map.
   + exact step.
 - rw nested_restore_marker_mkApps !skeleton_mkApps !map_app.
   unfold PCUICPositivitySkeleton.skeleton_annot,nested_restored_annot;cbn. now rw same.
Qed.
End FixArgument.

(** Proof-only classification: contraction of a constructor case is the
    remaining simulation rule. Congruences recursively inherit this condition. *)
Section SupportedSteps.
Context {cf:checker_flags}(Σ:global_env_ext).
Fixpoint nested_step_without_iota Γ t u(step:positivity_step Σ Γ t u){struct step}:Prop.
Proof.
 destruct step.
 - exact True.
 - exact True.
 - exact True.
 - exact False.
 - exact True.
 - exact True.
 - exact True.
  - match goal with child:positivity_step _ _ _ _ |- _=>exact(nested_step_without_iota _ _ _ child)end.
 - match goal with child:positivity_step _ _ _ _ |- _=>exact(nested_step_without_iota _ _ _ child)end.
 - match goal with child:positivity_step _ _ _ _ |- _=>exact(nested_step_without_iota _ _ _ child)end.
 - match goal with child:positivity_step _ _ _ _ |- _=>exact(nested_step_without_iota _ _ _ child)end.
Defined.
Fixpoint nested_reduction_without_iota Γ t u(reduced:positivity_reduction Σ Γ t u){struct reduced}:Prop.
Proof.
 destruct reduced.
 - exact True.
 - match goal with first:positivity_step _ _ _ _,tail:positivity_reduction _ _ _ _ |- _ =>
     exact(nested_step_without_iota _ _ _ first /\ nested_reduction_without_iota _ _ _ tail) end.
Defined.
End SupportedSteps.

Section StepSimulation.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(marker owner:inductive)(parameters:list term)
 (fresh:lookup_env Σ marker.(inductive_mind)=None).
Theorem nested_restoration_non_iota_step Γ source target
 (reduced:positivity_step Σ Γ source target):
 nested_step_without_iota Σ _ _ _ reduced ->
 ∑ actual,positivity_step Σ Γ(nested_restore_marker marker owner parameters source)actual *
  (annotation_skeleton actual=annotation_skeleton(nested_restore_marker marker owner parameters target)).
Proof.
 induction reduced;cbn[nested_step_without_iota];intro compatible.
 - apply nested_restored_beta_step.
 - apply nested_restored_zeta_step.
 - eexists. split;[eapply nested_restored_delta_step;try eassumption|reflexivity].
   now apply declared_constant_from_gen.
 - contradiction.
 - eapply nested_restored_cofix_projection;eassumption.
 - eexists. split;[eapply nested_restored_projection_step;eassumption|reflexivity].
 - eapply nested_restored_fix_step;eassumption.
 - destruct(IHreduced compatible)as[actual[step same]].
   eapply nested_restored_fix_argument;eassumption.
 - destruct(IHreduced compatible)as[actual[step same]].
   eapply nested_restored_application_step;eassumption.
 - destruct(IHreduced compatible)as[actual[step same]].
   eapply nested_restored_case_step;eassumption.
 - destruct(IHreduced compatible)as[actual[step same]].
   eapply nested_restored_projection_congruence;eassumption.
Qed.
Theorem nested_restoration_non_iota_reduction Γ source target
 (reduced:positivity_reduction Σ Γ source target):
 nested_reduction_without_iota Σ _ _ _ reduced ->
 ∑ actual,positivity_reduction Σ Γ(nested_restore_marker marker owner parameters source)actual *
  (annotation_skeleton actual=annotation_skeleton(nested_restore_marker marker owner parameters target)).
Proof.
 induction reduced as[t|t u v first rest ih];intro compatible.
 - eexists. split;[apply pos_red_refl|reflexivity].
 - destruct compatible as[head tail].
   destruct(nested_restoration_non_iota_step _ _ _ first head)as[actual[step same]].
   destruct(ih tail)as[endpoint[chain target_same]].
   destruct(skeleton_reduction_simulation Σ Γ Γ _ _ chain actual(eq_sym same))
     as[endpoint'[followed alignment]].
   exists endpoint'. split;[eapply pos_red_step;eassumption|].
   exact(eq_trans(eq_sym alignment)target_same).
Qed.
End StepSimulation.
