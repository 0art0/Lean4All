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
Lemma nested_All2_map_erasure {A}(f g:A->term) l:
 All(fun x=>lift_erasure(f x)(g x))l -> All2 lift_erasure(map f l)(map g l).
Proof. induction 1;constructor;auto. Qed.
Ltac re_child := match goal with
 | ih:forall (values:list term)(k:nat)(parameters:list term), _ |- lift_erasure _ _ => eapply ih end.
Ltac re_list := apply nested_All2_map_erasure;eapply All_impl;[eassumption|];cbn;
 let ih:=fresh "ih" in intros ? ih;eapply ih.
Lemma nested_All2_branch_erasure {A}(f g:A->branch term) l:
 All(fun x=>(erased_context(bcontext(f x))=erased_context(bcontext(g x)))×lift_erasure(bbody(f x))(bbody(g x)))l ->
 All2(fun b b':branch term=>(erased_context(bcontext b)=erased_context(bcontext b'))×lift_erasure(bbody b)(bbody b'))
  (map f l)(map g l).
Proof. induction 1;constructor;auto. Qed.
Ltac br_list := apply nested_All2_branch_erasure;eapply All_impl;[eassumption|];cbn;
 let ih:=fresh "ih" in intros ? [_ ih];unfold map_branch_k;cbn[id bcontext bbody];split;[reflexivity|];
 rw ?nested_restore_prefix_lifts ?Nat.add_assoc;eapply ih.
Lemma nested_All2_def_erasure {A}(f g:A->def sort term) l:
 All(fun x=>(dname(f x)=dname(g x))×(lift_erasure(dtype(f x))(dtype(g x))×(lift_erasure(dbody(f x))(dbody(g x))×(rarg(f x)=rarg(g x)))))l ->
 All2(fun d d':def sort term=>(dname d=dname d')×(lift_erasure(dtype d)(dtype d')×(lift_erasure(dbody d)(dbody d')×(rarg d=rarg d'))))
  (map f l)(map g l).
Proof. induction 1;constructor;auto. Qed.
Ltac def_list := apply nested_All2_def_erasure;eapply All_impl;[eassumption|];cbn;
 let ih:=fresh "ih" in let ih':=fresh "ih" in intros ? [ih ih'];
 split;[reflexivity|split;[eapply ih|split;[eapply ih'|reflexivity]]].
Lemma nested_prefix_subst_erasure σ n k P:
 n=#|σ| -> All2 lift_erasure(map(lift0 k)P)(map(fun x=>subst σ k(lift0(k+n)x))P).
Proof.
 intros ->. induction P;cbn;constructor;auto.
 replace(subst σ k(lift0(k+#|σ|)a))with(lift0 k a);[apply lift_erasure_refl|].
 replace(k+#|σ|)with(#|σ|+k)by lia. symmetry. apply simpl_subst_rec;lia.
Qed.
Lemma nested_restore_skeleton_substitution marker owner t values k parameters:
 annotation_skeleton(nested_restore_marker marker owner(map(lift0 k)parameters)(subst values k t))=
 annotation_skeleton(subst(map(nested_restore_marker marker owner parameters)values)k
  (nested_restore_marker marker owner(map(lift0(k+#|values|))parameters)t)).
Proof. rw annotation_skeleton_subst nested_restore_marker_computational_substitution map_map. reflexivity. Qed.
Lemma nested_restore_marker_substitution_erasure marker owner t:
 forall values k parameters,
 lift_erasure(nested_restore_marker marker owner(map(lift k 0)parameters)(subst values k t))
  (subst(map(nested_restore_marker marker owner parameters)values)k
    (nested_restore_marker marker owner(map(lift(k+#|values|)0)parameters)t)).
Proof.
 induction t using term_forall_list_ind;intros values k parameters;cbn;
 rw ?map_map ?length_map ?nested_restore_prefix_lifts_comp ?nested_restore_prefix_lifts.
 1:{ destruct(leb k n);cbn;[|constructor]. rw nth_error_map.
   destruct(nth_error values(n-k))as[value|]eqn:selected;cbn;[|rw ?length_map;constructor].
   change(lift0 k value)with(lift k 0 value). rw nested_restore_marker_lift. apply lift_erasure_refl. }
 all: try (match goal with |- lift_erasure(if eq_inductive ?i ?m then _ else _)_=>destruct(eq_inductive i m)end;
   cbn;rw ?map_app ?map_map;constructor;try apply All2_app;try (apply nested_prefix_subst_erasure;now rw length_map);re_list).
 all: try (apply le_prim;apply(nested_restore_skeleton_substitution _ _(tPrim _))).
 all: try match goal with h:tCasePredProp _ _ _ |- _ => destruct h as [? [_ [_ ?]]] end.
 all: try (apply le_up;re_child). all: try solve[constructor].
 all: try (constructor;cbn;
   repeat first[reflexivity|re_child|re_list|br_list|def_list|apply All2_app|progress rw map_map|progress rw !Nat.add_assoc]).
Qed.

Lemma nested_restore_marker_beta_erasure marker owner parameters body value:
 lift_erasure(nested_restore_marker marker owner parameters(subst0[value]body))
  (subst0[nested_restore_marker marker owner parameters value]
   (nested_restore_marker marker owner(map(lift 1 0)parameters)body)).
Proof.
 pose proof(nested_restore_marker_substitution_erasure marker owner body [value] 0 parameters)as same.
 rw map_lift0 in same. exact same.
Qed.

Section Simulation.
Context {cf:checker_flags}(Σ:global_env_ext)(marker owner:inductive)(parameters:list term).
Lemma nested_restored_beta_step Γ na sa sb A B na' sa' sb' A' B' body value:
 ∑ next (st:positivity_step Σ Γ
   (nested_restore_marker marker owner parameters
    (tApp na sa sb A B(tLambda na' sa' sb' A' B' body)value))next),(positivity_drop st=false) *
   (lift_erasure(nested_restore_marker marker owner parameters(subst0[value]body))next).
Proof.
 exists(subst0[nested_restore_marker marker owner parameters value]
   (nested_restore_marker marker owner(map(lift 1 0)parameters)body)).
 simple refine(_;(_,_));[apply pos_beta|reflexivity|apply nested_restore_marker_beta_erasure].
Qed.
Lemma nested_restored_zeta_step Γ na s value A body B:
 ∑ next (st:positivity_step Σ Γ
   (nested_restore_marker marker owner parameters(tLetIn na s value A body B))next),(positivity_drop st=false) *
   (lift_erasure(nested_restore_marker marker owner parameters(subst0[value]body))next).
Proof.
 exists(subst0[nested_restore_marker marker owner parameters value]
   (nested_restore_marker marker owner(map(lift 1 0)parameters)body)).
 simple refine(_;(_,_));[apply pos_zeta|reflexivity|apply nested_restore_marker_beta_erasure].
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
Proof. apply pos_proj. now rw nth_error_map selected. Defined.
Lemma nested_restored_application_step Γ na sa sb A B f f' arg reduced
 (not_fix:fix_spine f=false)
 (step:positivity_step Σ Γ(nested_restore_marker marker owner parameters f)reduced)
 (same:lift_erasure(nested_restore_marker marker owner parameters f')reduced):
 ∑ next (st:positivity_step Σ Γ
  (nested_restore_marker marker owner parameters(tApp na sa sb A B f arg))next),(positivity_drop st=positivity_drop step) *
  (lift_erasure(nested_restore_marker marker owner parameters(tApp na sa sb A B f' arg))next).
Proof.
 exists(tApp na sa sb A B reduced(nested_restore_marker marker owner parameters arg)). simple refine(_;(_,_)).
 - apply pos_step_app;[now rw nested_restore_marker_fix_spine|exact step].
 - reflexivity.
 - cbn. constructor;[exact same|apply lift_erasure_refl].
Qed.
Lemma nested_restored_case_step Γ ci p c c' branches reduced mdecl idecl
 (declared:lookup_inductive Σ ci.(ci_ind)=Some(mdecl,idecl))
 (relevant:idecl.(ind_relevance)=Relevant)
 (step:positivity_step Σ Γ(nested_restore_marker marker owner parameters c)reduced)
 (same:lift_erasure(nested_restore_marker marker owner parameters c')reduced):
 ∑ next (st:positivity_step Σ Γ
  (nested_restore_marker marker owner parameters(tCase ci p c branches))next),(positivity_drop st=positivity_drop step) *
  (lift_erasure(nested_restore_marker marker owner parameters(tCase ci p c' branches))next).
Proof.
 cbn[nested_restore_marker]. eexists. simple refine(_;(_,_));[eapply pos_step_case;eassumption|reflexivity|]. cbn. apply le_case;cbn;try reflexivity;try exact same;try apply lift_erasure_refl;
  apply All2_refl;intros;try split;try reflexivity;apply lift_erasure_refl.
Qed.
Lemma nested_restored_projection_congruence Γ p u pars s c c' reduced
 (step:positivity_step Σ Γ(nested_restore_marker marker owner parameters c)reduced)
 (same:lift_erasure(nested_restore_marker marker owner parameters c')reduced):
 ∑ next (st:positivity_step Σ Γ
  (nested_restore_marker marker owner parameters(tProj p u pars s c))next),(positivity_drop st=positivity_drop step) *
  (lift_erasure(nested_restore_marker marker owner parameters(tProj p u pars s c'))next).
Proof.
 cbn[nested_restore_marker]. eexists. simple refine(_;(_,_));[now apply pos_step_proj|reflexivity|]. cbn. constructor. exact same.
Qed.
Context {gc:GuardChecker}{gcc:GuardCheckerCorrect}(wfΣ:wf Σ)
 (fresh:lookup_env Σ marker.(inductive_mind)=None).
Lemma nested_restored_delta_step Γ name u declaration body
 (declared:declared_constant Σ name declaration)(value:declaration.(cst_body)=Some body)
 (closed:closed body):
 ∑ st:positivity_step Σ Γ(nested_restore_marker marker owner parameters(tConst name u))
   (nested_restore_marker marker owner parameters(subst_instance u body)),positivity_drop st=false.
Proof.
 rw (nested_restore_marker_absent marker owner (subst_instance u body) parameters).
 - rw no_ind_occ_subst_instance. eapply declared_constant_body_fresh_absent;
     [exact wfΣ| |exact declared|exact value]. now apply fresh_global_iff_lookup_global_None.
 - simple refine(_;_);[apply pos_delta with(decl:=declaration);try assumption|reflexivity].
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
   (lift_erasure(nested_restore_marker marker owner parameters body)restored).
Proof.
 unfold unfold_fix in unfolds |- *. unfold nested_restored_definitions at 1. rw nth_error_map.
 destruct(nth_error defs idx)as[d|];[|discriminate]. injection unfolds as <- <-. cbn.
 eexists. split;[reflexivity|].
 pose proof(nested_restore_marker_substitution_erasure marker owner d.(dbody)(fix_subst defs)0 parameters)as same.
 rw map_lift0 fix_subst_length nested_restore_fix_subst in same. exact same.
Qed.
Lemma nested_restored_unfold_cofix marker owner parameters defs idx narg body
 (unfolds:unfold_cofix defs idx=Some(narg,body)):
 ∑ restored,(unfold_cofix(nested_restored_definitions marker owner parameters defs)idx=Some(narg,restored)) *
   (lift_erasure(nested_restore_marker marker owner parameters body)restored).
Proof.
 unfold unfold_cofix in unfolds |- *. unfold nested_restored_definitions at 1. rw nth_error_map.
 destruct(nth_error defs idx)as[d|];[|discriminate]. injection unfolds as <- <-. cbn.
 eexists. split;[reflexivity|].
 pose proof(nested_restore_marker_substitution_erasure marker owner d.(dbody)(cofix_subst defs)0 parameters)as same.
 rw map_lift0 cofix_subst_length nested_restore_cofix_subst in same. exact same.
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
 ∑ next (st:positivity_step Σ Γ(nested_restore_marker marker owner parameters(mkApps(tFix defs idx)args))next),(positivity_drop st=false) *
 (lift_erasure(nested_restore_marker marker owner parameters(mkApps fn args))next).
Proof.
 destruct(nested_restored_unfold_fix marker owner parameters _ _ _ _ unfolds)as[restored[unfolded same]].
 rw !nested_restore_marker_mkApps.
 exists(mkApps restored(map(nested_restored_annot marker owner parameters)args)). simple refine(_;(_,_)).
 - eapply pos_fix.
   + now apply nested_restored_fix_relevance.
   + exact unfolded.
   + rw map_map. change(is_constructor narg(map(fun a=>nested_restore_marker marker owner parameters a.(aa_arg))args)=true).
     rw -(map_map aa_arg(nested_restore_marker marker owner parameters)args).
     now apply nested_restored_constructor_argument.
 - reflexivity.
 - apply lift_erasure_mkApps;[exact same|apply All2_refl;intro;apply lift_erasure_refl].
Qed.
Lemma nested_restored_cofix_projection Γ p u pars s defs idx args narg fn
 (unfolds:unfold_cofix defs idx=Some(narg,fn)):
 ∑ next (st:positivity_step Σ Γ
 (nested_restore_marker marker owner parameters(tProj p u pars s(mkApps(tCoFix defs idx)args)))next),(positivity_drop st=false) *
 (lift_erasure(nested_restore_marker marker owner parameters(tProj p u pars s(mkApps fn args)))next).
Proof.
 destruct(nested_restored_unfold_cofix marker owner parameters _ _ _ _ unfolds)as[restored[unfolded same]].
 cbn[nested_restore_marker]. rw !nested_restore_marker_mkApps.
 exists(tProj p u pars s(mkApps restored(map(nested_restored_annot marker owner parameters)args))). simple refine(_;(_,_)).
 - now apply pos_cofix_proj with(narg:=narg).
 - reflexivity.
 - constructor.
   apply lift_erasure_mkApps;[exact same|apply All2_refl;intro;apply lift_erasure_refl].
Qed.
End RecursiveSimulation.

Section FixArgument.
Context {cf:checker_flags}(Σ:global_env_ext)(marker owner:inductive)(parameters:list term).
Lemma nested_restored_fix_argument Γ defs idx pre a suffix value reduced narg fn
 (relevant:fix_recursive_relevance defs idx=Some Relevant)
 (unfolds:unfold_fix defs idx=Some(narg,fn))(position:#|pre|=narg)
 (step:positivity_step Σ Γ(nested_restore_marker marker owner parameters a.(aa_arg))reduced)
 (same:lift_erasure(nested_restore_marker marker owner parameters value)reduced):
 ∑ next (st:positivity_step Σ Γ
  (nested_restore_marker marker owner parameters(mkApps(tFix defs idx)(pre++a::suffix)))next),(positivity_drop st=positivity_drop step) *
  (lift_erasure(nested_restore_marker marker owner parameters
    (mkApps(tFix defs idx)(pre++mk_app_annot a.(aa_name)a.(aa_sdom)a.(aa_scod)a.(aa_dom)a.(aa_cod)value::suffix)))next).
Proof.
 destruct(nested_restored_unfold_fix marker owner parameters _ _ _ _ unfolds)as[restored[unfolded matches]].
 rw !nested_restore_marker_mkApps !map_app. cbn[map].
 exists(mkApps(tFix(nested_restored_definitions marker owner parameters defs)idx)
   (map(nested_restored_annot marker owner parameters)pre++
    mk_app_annot a.(aa_name)a.(aa_sdom)a.(aa_scod)a.(aa_dom)a.(aa_cod)reduced::
    map(nested_restored_annot marker owner parameters)suffix)). simple refine(_;(_,_)).
 - apply pos_fix_arg with(narg:=narg)(fn:=restored)(a:=nested_restored_annot marker owner parameters a).
   + now apply nested_restored_fix_relevance.
   + exact unfolded.
   + now rw length_map.
   + exact step.
 - reflexivity.
 -    apply lift_erasure_mkApps;[apply lift_erasure_refl|]. apply All2_app;[apply All2_refl;intro;apply lift_erasure_refl|].
   constructor;[exact same|apply All2_refl;intro;apply lift_erasure_refl].
Qed.
End FixArgument.

(** Proof-only classification: contraction of a constructor case is the
    remaining simulation rule. Congruences recursively inherit this condition. *)
Section SupportedSteps.
Context {cf:checker_flags}(Σ:global_env_ext).
Fixpoint nested_step_without_iota Γ t u(step:positivity_step Σ Γ t u){struct step}:Prop.
Proof.
 destruct step;[exact True|exact True|exact True|exact False|..];
 first[match goal with child:positivity_step _ _ _ _ |- _=>exact(nested_step_without_iota _ _ _ child)end|exact True].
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
 ∑ actual (st:positivity_step Σ Γ(nested_restore_marker marker owner parameters source)actual),
  (positivity_drop st=positivity_drop reduced) *
  (lift_erasure(nested_restore_marker marker owner parameters target)actual).
Proof.
 induction reduced;cbn[nested_step_without_iota];intro compatible.
 - apply nested_restored_beta_step.
 - apply nested_restored_zeta_step.
 - destruct(nested_restored_delta_step Σ marker owner parameters wfΣ fresh Γ c u decl body ltac:(now apply declared_constant_from_gen) e0 i)as[st dropped].
   exists _,st. split;[exact dropped|apply lift_erasure_refl].
 - contradiction.
 - eapply nested_restored_cofix_projection;eassumption.
 - eexists. simple refine(_;(_,_));[eapply nested_restored_projection_step;eassumption|reflexivity|apply lift_erasure_refl].
 - eapply nested_restored_fix_step;eassumption.
 - destruct(IHreduced compatible)as[actual[step[dropped same]]]. cbn[positivity_drop]. rw -dropped.
   eapply nested_restored_fix_argument;eassumption.
 - eexists. simple refine(_;(_,_));[cbn[nested_restore_marker];apply pos_up_app|reflexivity|apply lift_erasure_refl].
 - eexists. simple refine(_;(_,_));[cbn[nested_restore_marker];eapply pos_up_case;eassumption|reflexivity|apply lift_erasure_refl].
 - eexists. simple refine(_;(_,_));[cbn[nested_restore_marker];apply pos_up_proj|reflexivity|apply lift_erasure_refl].
 - match goal with unfolds:unfold_fix _ _=Some(?n,_), lifted:aa_arg _=tUp ?s ?s' ?x |- _ =>
     rename unfolds into unfolds0; rename lifted into lifted0 end.
   destruct(nested_restored_unfold_fix marker owner parameters _ _ _ _ unfolds0)as[restored[unfolded matches]].
   rw !nested_restore_marker_mkApps !map_app. cbn[map].
   eexists. simple refine(_;(_,_)).
   + eapply pos_up_fix_arg;[now apply nested_restored_fix_relevance|exact unfolded|now rw length_map|].
     unfold nested_restored_annot;cbn. rw lifted0. reflexivity.
   + reflexivity.
   + unfold nested_restored_annot;cbn. apply lift_erasure_refl.
 - destruct(IHreduced compatible)as[actual[step[dropped same]]]. cbn[positivity_drop]. rw -dropped.
   eapply nested_restored_application_step;eassumption.
 - destruct(IHreduced compatible)as[actual[step[dropped same]]]. cbn[positivity_drop]. rw -dropped.
   eapply nested_restored_case_step;eassumption.
 - destruct(IHreduced compatible)as[actual[step[dropped same]]]. cbn[positivity_drop]. rw -dropped.
   eapply nested_restored_projection_congruence;eassumption.
Qed.
Theorem nested_restoration_non_iota_reduction_erasure Γ source target
 (reduced:positivity_reduction Σ Γ source target):
 nested_reduction_without_iota Σ _ _ _ reduced ->
 ∑ actual,positivity_reduction Σ Γ(nested_restore_marker marker owner parameters source)actual *
  lift_erasure(nested_restore_marker marker owner parameters target)actual.
Proof.
 induction reduced as[t|t u v first rest ih];intro compatible.
 - eexists. split;[apply pos_red_refl|apply lift_erasure_refl].
 - destruct compatible as[head tail].
   destruct(nested_restoration_non_iota_step _ _ _ first head)as[actual[step[_ same]]].
   destruct(ih tail)as[endpoint[chain target_same]].
   destruct(lift_erasure_reduction_simulation Σ Γ Γ _ _ _ chain same)
     as[endpoint'[followed alignment]].
   exists endpoint'. split;[eapply pos_red_step;eassumption|].
   exact(lift_erasure_trans _ _ _ target_same alignment).
Qed.
Theorem nested_restoration_non_iota_reduction Γ source target
 (reduced:positivity_reduction Σ Γ source target):
 nested_reduction_without_iota Σ _ _ _ reduced ->
 ∑ actual,positivity_reduction Σ Γ(nested_restore_marker marker owner parameters source)actual *
  (annotation_skeleton actual=annotation_skeleton(nested_restore_marker marker owner parameters target)).
Proof.
 intro compatible.
 destruct(nested_restoration_non_iota_reduction_erasure _ _ _ reduced compatible)as[actual[chain erased]].
 exists actual. split;[exact chain|exact(eq_sym(lift_erasure_skeleton _ _ erased))].
Qed.
End StepSimulation.
