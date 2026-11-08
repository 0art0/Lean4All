(* Distributed under the terms of the MIT license. *)
(** Restore constructor-case contraction through declaration-derived field lets
    and arbitrary marker-containing actuals. Together with the other structural
    rules, restoration simulates every selected step and chain up to computational
    skeleton equality. Checked declarations and marker freshness suffice; neither
    symbolic endpoint needs a typing judgment. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases PCUICClosed PCUICLiftSubst
 PCUICSigmaCalculus PCUICContextSubst PCUICPositivityReduction PCUICTyping PCUICGuardSpecification.
From MetaRocq.SafeChecker Require Import PCUICPositivityReduce PCUICNestedPositivityMarkerRestoration
 PCUICNestedPositivityRestorationComputation PCUICNestedPositivityRestorationSubstitution
 PCUICNestedPositivityMarkerContexts PCUICPositivitySkeleton PCUICPositivityPreservation.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Local Open Scope type_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Definition nested_restore_context marker owner parameters (Γ:context):=
 fold_context_k(fun k=>nested_restore_marker marker owner(map(lift k 0)parameters))Γ.
Lemma nested_restore_context_length marker owner parameters Γ:
 #|nested_restore_context marker owner parameters Γ|=#|Γ|.
Proof. unfold nested_restore_context. apply fold_context_k_length. Qed.
Lemma nested_restored_context_subst marker owner parameters Γ args σ:
 context_subst Γ args σ ->
 context_subst(skeleton_context(nested_restore_context marker owner parameters Γ))
   (map(fun t=>annotation_skeleton(nested_restore_marker marker owner parameters t))args)
   (map(fun t=>annotation_skeleton(nested_restore_marker marker owner parameters t))σ).
Proof.
 intro supplied. induction supplied;unfold nested_restore_context in *;
 rw ?fold_context_k_snoc0;unfold skeleton_context,map_context;cbn;try constructor;try assumption.
 - rw map_app. cbn. constructor. exact IHsupplied.
 - pose proof(nested_restore_marker_computational_substitution marker owner b s 0 parameters)as same.
   rw map_lift0 in same. cbn in same. rw same.
   rw -(context_subst_length supplied). constructor. exact IHsupplied.
Qed.
Lemma nested_restored_iota_context marker owner parameters Γ args body:
 context_assumptions Γ=#|args| ->
 annotation_skeleton(nested_restore_marker marker owner parameters
   (subst0(List.rev args)(expand_lets Γ body)))=
 subst0(List.rev(map(fun t=>annotation_skeleton(nested_restore_marker marker owner parameters t))args))
  (expand_lets(skeleton_context(nested_restore_context marker owner parameters Γ))
   (annotation_skeleton(nested_restore_marker marker owner(map(lift #|Γ| 0)parameters)body))).
Proof.
 intro count. pose proof(mk_ctx_subst_spec count)as supplied.
 pose proof(nested_restored_context_subst marker owner parameters _ _ _ supplied)as mapped.
 rw -(context_subst_subst_expand_lets _ _ _ _ 0 supplied).
 rw -(context_subst_subst_expand_lets _ _ _ _ 0 mapped).
 pose proof(nested_restore_marker_computational_substitution marker owner body (mk_ctx_subst Γ args) 0 parameters)as same.
 rw map_lift0 in same. cbn in same. rw same (context_subst_length supplied). reflexivity.
Qed.
Lemma nested_restored_instantiated_context marker owner parameters actual Γ:
 test_context(no_ind_occ marker.(inductive_mind))Γ ->
 skeleton_context(nested_restore_context marker owner parameters(subst_context actual 0 Γ))=
 skeleton_context(subst_context(map(nested_restore_marker marker owner parameters)actual)0 Γ).
Proof.
 induction Γ as[|[na [b|] T s] Γ ih];intro free;[reflexivity| |];
 apply andb_and in free as[tail head];unfold test_decl in head;cbn in head;
 rw !subst_context_snoc;unfold nested_restore_context;
 rw fold_context_k_snoc0;unfold skeleton_context,map_context;cbn;
 rw ?subst_context_length;unfold subst_decl,map_decl;cbn.
 all: try (apply andb_and in head as[body typ]).
 all: rw ?Nat.add_0_r;f_equal;try exact(ih tail).
 all: unfold map_decl;cbn;f_equal.
 all: try match goal with |- Some _ = Some _ => f_equal end.
 all: match goal with
 | |- annotation_skeleton(nested_restore_marker _ _ _ (subst _ _ ?t)) = _ =>
   assert(absent:no_ind_occ marker.(inductive_mind)t)by assumption;
   rw (nested_restore_marker_computational_substitution marker owner t actual #|Γ| parameters);
   rw (nested_restore_marker_absent marker owner t _ absent) annotation_skeleton_subst map_map;
   reflexivity
 end.
Qed.
Definition nested_restored_predicate marker owner parameters (p:predicate term):predicate term:=
 {|puinst:=p.(puinst);psort:=p.(psort);
   pparams:=map(nested_restore_marker marker owner parameters)p.(pparams);
   pindices:=p.(pindices);pcontext:=p.(pcontext);
   preturn:=nested_restore_marker marker owner(map(lift #|p.(pcontext)| 0)parameters)p.(preturn)|}.
Definition nested_restored_branch marker owner parameters (b:branch term):branch term:=
 {|bcontext:=b.(bcontext);
   bbody:=nested_restore_marker marker owner(map(lift #|b.(bcontext)| 0)parameters)b.(bbody)|}.
Lemma nested_restored_iota marker owner parameters ind md cd npar p args br:
 #|args|=npar+context_assumptions cd.(cstr_args) ->
 test_context(no_ind_occ marker.(inductive_mind))(cstr_branch_context ind md cd) ->
 #|br.(bcontext)|=#|cd.(cstr_args)| ->
 annotation_skeleton(nested_restore_marker marker owner parameters
   (positivity_iota_red ind md cd npar p args br))=
 annotation_skeleton(positivity_iota_red ind md cd npar
   (nested_restored_predicate marker owner parameters p)
   (map(nested_restore_marker marker owner parameters)args)
   (nested_restored_branch marker owner parameters br)).
Proof.
 intros count absent binders. unfold positivity_iota_red.
 rw nested_restored_iota_context.
 1:{ unfold pre_case_branch_context_gen. rw inst_case_context_assumptions
     cstr_branch_context_assumptions length_skipn count. lia. }
 rw annotation_skeleton_subst skeleton_expand_lets.
 cbn -[expand_lets pre_case_branch_context_gen].
 rw ?map_rev ?skipn_map ?map_map. f_equal. f_equal.
 - unfold pre_case_branch_context_gen,inst_case_context.
   rw nested_restored_instantiated_context.
   + now apply nested_instance_context_absent.
   + now rw map_rev.
 - unfold pre_case_branch_context_gen. rw inst_case_context_length cstr_branch_context_length binders.
   reflexivity.
Qed.
Fixpoint nested_restored_bodies marker owner parameters (Γ Γ':context):Type:=
 match Γ,Γ' with
 |[],[]=>True
 |d::Γ0,d'::Γ0'=>nested_restored_bodies marker owner parameters Γ0 Γ0' *
   match d.(decl_body),d'.(decl_body) with
   |Some b,Some b'=>lift_erasure(nested_restore_marker marker owner(map(lift #|Γ0| 0)parameters)b)b'
   |None,None=>True
   |_,_=>False end
 |_,_=>False end.
Lemma nested_restored_context_subst_erasure marker owner parameters Γ args s:
 context_subst Γ args s -> forall Γ',nested_restored_bodies marker owner parameters Γ Γ' ->
 ∑ s',context_subst Γ'(map(nested_restore_marker marker owner parameters)args)s' *
  All2 lift_erasure(map(nested_restore_marker marker owner parameters)s)s'.
Proof.
 induction 1 as[|Γ args s na sT t a supplied ih|Γ args s na sT b t supplied ih];
 intros [|[na' [b'|] t' s'] Γ'] related;cbn in related;try contradiction;
 try destruct related as[related body];try contradiction.
 - exists []. split;constructor.
 - destruct(ih _ related)as[s0[sub0 all0]].
   exists(nested_restore_marker marker owner parameters a::s0). rw map_app. cbn. split;[now constructor|].
   constructor;[apply lift_erasure_refl|exact all0].
 - destruct(ih _ related)as[s0[sub0 all0]].
   exists(subst s0 0 b'::s0). split;[now constructor|]. cbn. constructor;[|exact all0].
   eapply lift_erasure_trans.
   + pose proof(nested_restore_marker_substitution_erasure marker owner b s 0 parameters)as e.
     rw map_lift0 in e. exact e.
   + apply lift_erasure_subst;[exact all0|]. cbn. rw -(context_subst_length supplied). exact body.
Qed.
Lemma nested_restored_bodies_subst_context marker owner parameters σ Γ:
 test_context(no_ind_occ marker.(inductive_mind))Γ ->
 nested_restored_bodies marker owner parameters(subst_context σ 0 Γ)
  (subst_context(map(nested_restore_marker marker owner parameters)σ)0 Γ).
Proof.
 induction Γ as[|[na [b|] T s] Γ ih];intro free;[exact I| |];
 apply andb_and in free as[tail head];unfold test_decl in head;cbn in head;
 rw !subst_context_snoc;cbn;split;try exact(ih tail);try exact I.
 apply andb_and in head as[body _]. rw subst_context_length Nat.add_0_r.
 eapply lift_erasure_trans;[exact(nested_restore_marker_substitution_erasure marker owner b σ #|Γ| parameters)|].
 rw (nested_restore_marker_absent marker owner b _ body). apply lift_erasure_refl.
Qed.
Lemma nested_restored_iota_erasure marker owner parameters ind md cd npar p args br:
 #|args|=npar+context_assumptions cd.(cstr_args) ->
 test_context(no_ind_occ marker.(inductive_mind))(cstr_branch_context ind md cd) ->
 #|br.(bcontext)|=#|cd.(cstr_args)| ->
 lift_erasure(nested_restore_marker marker owner parameters
   (positivity_iota_red ind md cd npar p args br))
  (positivity_iota_red ind md cd npar
   (nested_restored_predicate marker owner parameters p)
   (map(nested_restore_marker marker owner parameters)args)
   (nested_restored_branch marker owner parameters br)).
Proof.
 intros count absent binders. unfold positivity_iota_red,pre_case_branch_context_gen,inst_case_context.
 cbn. set(C:=subst_instance p.(puinst)(cstr_branch_context ind md cd)).
 assert(freeC:test_context(no_ind_occ marker.(inductive_mind))C) by now apply nested_instance_context_absent.
 set(Ctx:=subst_context(List.rev p.(pparams))0 C).
 assert(assumptions:context_assumptions Ctx=#|skipn npar args|).
 { unfold Ctx,C. rw context_assumptions_subst_context context_assumptions_subst_instance
     cstr_branch_context_assumptions length_skipn count. lia. }
 pose proof(mk_ctx_subst_spec assumptions)as supplied.
 rw -(context_subst_subst_expand_lets _ _ _ _ 0 supplied).
 pose proof(nested_restored_bodies_subst_context marker owner parameters(List.rev p.(pparams))C freeC)as related.
 destruct(nested_restored_context_subst_erasure _ _ _ _ _ _ supplied _ related)as[s'[sub' all']].
 rw map_rev in sub'. rw skipn_map.
 rw -(context_subst_subst_expand_lets _ _ _ _ 0 sub').
 eapply lift_erasure_trans.
 - pose proof(nested_restore_marker_substitution_erasure marker owner br.(bbody)(mk_ctx_subst Ctx(skipn npar args))0 parameters)as e.
   rw map_lift0 in e. exact e.
 - apply lift_erasure_subst;[exact all'|]. cbn.
   rw -(context_subst_length supplied). unfold Ctx,C.
   rw subst_context_length subst_instance_length cstr_branch_context_length binders. apply lift_erasure_refl.
Qed.
Section Iota.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(marker owner:inductive)(parameters:list term)
 (fresh:lookup_env Σ marker.(inductive_mind)=None).
Lemma nested_restored_iota_step Γ ci k u args p branches br md body cd
 (declared:lookup_inductive Σ ci.(ci_ind)=Some(md,body))
 (relevant:body.(ind_relevance)=Relevant)
 (constructor:nth_error body.(ind_ctors)k=Some cd)
 (branch_found:nth_error branches k=Some br)
 (count:#|args|=ci.(ci_npar)+context_assumptions cd.(cstr_args))
 (parameter_count:#|p.(pparams)|=md.(ind_npars))
 (closed:closedn_ctx md.(ind_npars)(cstr_branch_context ci.(ci_ind) md cd))
 (binders:#|br.(bcontext)|=#|cd.(cstr_args)|):
 ∑ next (st:positivity_step Σ Γ
   (nested_restore_marker marker owner parameters(tCase ci p(tConstruct ci.(ci_ind) k u args)branches))next),(positivity_drop st=false) *
  lift_erasure(nested_restore_marker marker owner parameters
    (positivity_iota_red ci.(ci_ind) md cd ci.(ci_npar) p args br))next.
Proof.
 exists(positivity_iota_red ci.(ci_ind) md cd ci.(ci_npar)
   (nested_restored_predicate marker owner parameters p)
   (map(nested_restore_marker marker owner parameters)args)
   (nested_restored_branch marker owner parameters br)). simple refine(_;(_,_)).
 - eapply pos_iota;try eassumption.
   + now rw nth_error_map branch_found.
   + now rw length_map.
   + cbn. now rw length_map.
 - reflexivity.
 - apply nested_restored_iota_erasure;try assumption.
   assert(checked:declared_constructor Σ (ci.(ci_ind),k)md body cd).
   { apply declared_constructor_from_gen. split;[now apply lookup_inductive_declared_gen|exact constructor]. }
   destruct(nested_declared_constructor_contexts_fresh wfΣ _ _ _ _ _ _ fresh checked)as[params fields].
   unfold cstr_branch_context. now apply nested_expand_context_absent.
Qed.
End Iota.
Section CompleteSimulation.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(marker owner:inductive)(parameters:list term)
 (fresh:lookup_env Σ marker.(inductive_mind)=None).
Theorem nested_restoration_step_drop Γ source target
 (reduced:positivity_step Σ Γ source target):
 ∑ actual (st:positivity_step Σ Γ(nested_restore_marker marker owner parameters source)actual),
  (positivity_drop st=positivity_drop reduced) *
  lift_erasure(nested_restore_marker marker owner parameters target)actual.
Proof.
 induction reduced.
 - apply nested_restored_beta_step.
 - apply nested_restored_zeta_step.
 - destruct(nested_restored_delta_step Σ marker owner parameters wfΣ fresh Γ c u decl body ltac:(now apply declared_constant_from_gen) e0 i)as[st dropped].
   exists _,st. split;[exact dropped|apply lift_erasure_refl].
 - eapply nested_restored_iota_step;eassumption.
 - eapply nested_restored_cofix_projection;eassumption.
 - eexists. simple refine(_;(_,_));[eapply nested_restored_projection_step;eassumption|reflexivity|apply lift_erasure_refl].
 - eapply nested_restored_fix_step;eassumption.
 - destruct IHreduced as[actual[step[dropped same]]]. cbn[positivity_drop]. rw -dropped. eapply nested_restored_fix_argument;eassumption.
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
 - destruct IHreduced as[actual[step[dropped same]]]. cbn[positivity_drop]. rw -dropped. eapply nested_restored_application_step;eassumption.
 - destruct IHreduced as[actual[step[dropped same]]]. cbn[positivity_drop]. rw -dropped. eapply nested_restored_case_step;eassumption.
 - destruct IHreduced as[actual[step[dropped same]]]. cbn[positivity_drop]. rw -dropped. eapply nested_restored_projection_congruence;eassumption.
Qed.
Theorem nested_restoration_step_erasure Γ source target
 (reduced:positivity_step Σ Γ source target):
 ∑ actual,positivity_step Σ Γ(nested_restore_marker marker owner parameters source)actual *
  lift_erasure(nested_restore_marker marker owner parameters target)actual.
Proof.
 destruct(nested_restoration_step_drop _ _ _ reduced)as[actual[step[_ same]]]. exact(actual;(step,same)).
Qed.
Theorem nested_restoration_reduction_erasure Γ source target
 (reduced:positivity_reduction Σ Γ source target):
 ∑ actual,positivity_reduction Σ Γ(nested_restore_marker marker owner parameters source)actual *
  lift_erasure(nested_restore_marker marker owner parameters target)actual.
Proof.
 induction reduced as[t|t u v first rest ih].
 - eexists. split;[apply pos_red_refl|apply lift_erasure_refl].
 - destruct(nested_restoration_step_erasure _ _ _ first)as[actual[step same]].
   destruct ih as[endpoint[chain target_same]].
   destruct(lift_erasure_reduction_simulation Σ Γ Γ _ _ _ chain same)
     as[endpoint'[followed alignment]].
   exists endpoint'. split;[eapply pos_red_step;eassumption|].
   exact(lift_erasure_trans _ _ _ target_same alignment).
Qed.
Theorem nested_restoration_step Γ source target
 (reduced:positivity_step Σ Γ source target):
 ∑ actual,positivity_step Σ Γ(nested_restore_marker marker owner parameters source)actual *
  (annotation_skeleton actual=annotation_skeleton(nested_restore_marker marker owner parameters target)).
Proof.
 destruct(nested_restoration_step_erasure _ _ _ reduced)as[actual[step erased]].
 exists actual. split;[exact step|exact(eq_sym(lift_erasure_skeleton _ _ erased))].
Qed.
Theorem nested_restoration_reduction Γ source target
 (reduced:positivity_reduction Σ Γ source target):
 ∑ actual,positivity_reduction Σ Γ(nested_restore_marker marker owner parameters source)actual *
  (annotation_skeleton actual=annotation_skeleton(nested_restore_marker marker owner parameters target)).
Proof.
 destruct(nested_restoration_reduction_erasure _ _ _ reduced)as[actual[chain erased]].
 exists actual. split;[exact chain|exact(eq_sym(lift_erasure_skeleton _ _ erased))].
Qed.
End CompleteSimulation.
