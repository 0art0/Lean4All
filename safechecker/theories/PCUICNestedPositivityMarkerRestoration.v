(* Distributed under the terms of the MIT license. *)
(** Restore a fresh symbolic inductive to its original owner and uniform prefix.
    Binder traversal lifts that prefix and retains annotation caches, matching
    constructor abstraction. For every typed source abstraction, restoration is
    typed at the original type and convertible to the source. Original uniformity
    witnesses justify prefix replacement even when their reductions are nontrivial.
    The symbolic output itself is never assigned a typing judgment. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst
 PCUICTyping PCUICClosedTyp PCUICGuardSpecification PCUICAnnotatedSpine PCUICTelescopeWf
 PCUICAnnotatedCumulTyping PCUICCumulativitySpec PCUICEquality PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalSound PCUICComputationalNormalSound.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityBinderTyping
 PCUICNestedPositivityAbsenceReduction PCUICNestedPositivityFreshness TemplateNestedPositivityAbstractionReflection
 PCUICPositivityStaged PCUICPositivityTypedReduction.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Fixpoint nested_restore_marker (marker owner:inductive)(parameters:list term)(t:term):term:=
 match t with
 | tRel _ | tVar _ | tSort _ | tConst _ _ => t
 | tUp s s' A => tUp s s' (nested_restore_marker marker owner parameters A)
 | tEvar ev args => tEvar ev(map(nested_restore_marker marker owner parameters)args)
 | tProd na sa sb A B => tProd na sa sb
     (nested_restore_marker marker owner parameters A)
     (nested_restore_marker marker owner (map(lift 1 0)parameters)B)
 | tLambda na sa sb A B b => tLambda na sa sb
     (nested_restore_marker marker owner parameters A) B
     (nested_restore_marker marker owner (map(lift 1 0)parameters)b)
 | tLetIn na s b A t B => tLetIn na s
     (nested_restore_marker marker owner parameters b)
     (nested_restore_marker marker owner parameters A)
     (nested_restore_marker marker owner (map(lift 1 0)parameters)t) B
 | tApp na sa sb A B f a => tApp na sa sb A B
     (nested_restore_marker marker owner parameters f)(nested_restore_marker marker owner parameters a)
 | tInd ind u args =>
     let restored:=map(nested_restore_marker marker owner parameters)args in
     if eqb ind marker then tInd owner u(parameters++restored) else tInd ind u restored
 | tConstruct ind c u args => tConstruct ind c u(map(nested_restore_marker marker owner parameters)args)
 | tCase ci p c branches => tCase ci
     {|puinst:=p.(puinst);psort:=p.(psort);
       pparams:=map(nested_restore_marker marker owner parameters)p.(pparams);
       pindices:=p.(pindices);pcontext:=p.(pcontext);
       preturn:=nested_restore_marker marker owner(map(lift #|p.(pcontext)| 0)parameters)p.(preturn)|}
     (nested_restore_marker marker owner parameters c)
     (map(fun b=>{|bcontext:=b.(bcontext);
       bbody:=nested_restore_marker marker owner(map(lift #|b.(bcontext)| 0)parameters)b.(bbody)|})branches)
 | tProj p u args s c => tProj p u args s(nested_restore_marker marker owner parameters c)
 | tFix defs i => tFix(map(map_def(nested_restore_marker marker owner parameters)
       (nested_restore_marker marker owner(map(lift #|defs| 0)parameters)))defs)i
 | tCoFix defs i => tCoFix(map(map_def(nested_restore_marker marker owner parameters)
       (nested_restore_marker marker owner(map(lift #|defs| 0)parameters)))defs)i
 | tPrim p => tPrim(map_prim(nested_restore_marker marker owner parameters)p)
 end.

Lemma nested_restore_marker_absent marker owner t :
 forall parameters,no_ind_occ marker.(inductive_mind)t -> nested_restore_marker marker owner parameters t=t.
Proof.
 induction t using term_forall_list_ind;intros parameters absent;cbn in *;
 unfold test_def,map_def in *;cbn in *;repeat rtoProp;
 try solve[solve_all;repeat progress(f_equal;solve_all)].
 - destruct(eqb_spec i marker)as[same|different].
   + subst i. rw eqb_refl in H. discriminate.
   + f_equal. solve_all.
 - unfold test_predicate_k,test_branch_k in *. cbn in *. repeat rtoProp.
   destruct p. cbn in *. solve_all;repeat progress(f_equal;solve_all).
Qed.

Section Typed.
Context {cf:checker_flags}{gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ).
Lemma nested_inductive_arguments_conversion Γ ind u args args' T
 (typed:typing Σ Γ (tInd ind u args)T)
 (related:All2(fun a b=>forall A,typing Σ Γ a A->cumulSpec0 typing Σ Γ Conv a b A)args args'):
 cumulSpec0 typing Σ Γ Conv(tInd ind u args)(tInd ind u args')T.
Proof.
 depind typed.
 - eapply cumul_Ind;try eassumption.
   + apply cmp_universe_instance_refl. intro level;reflexivity.
   + match goal with inputs:ctx_inst _ _ _ _ |- _ =>
       pose proof(cumul_ctx_inst_of_conv_pairs wfΣ _ _ _ _ inputs related)as compared end.
     eapply cumul_ctx_inst_impl;[exact compared|]. intros ? ? ? evidence;exact evidence.1.
 - eapply conversion_retype;[exact wfΣ| |eapply type_Conv;eassumption].
   eapply IHtyped1;try reflexivity;eassumption.
Qed.

Lemma nested_uniform_arguments_conversion Γ nrec args parameters
 (uniform:All2(positivity_reduction Σ Γ)(firstn nrec args)parameters):
 All2(fun a b=>forall A,typing Σ Γ a A->cumulSpec0 typing Σ Γ Conv a b A)
   args (parameters++skipn nrec args).
Proof.
 assert(tail:All2(fun a b=>forall A,typing Σ Γ a A->cumulSpec0 typing Σ Γ Conv a b A)
   (skipn nrec args)(skipn nrec args)).
 { apply All2_refl. intros a A typed. now apply cumul_Refl. }
 pose proof(All2_app _ _ _ _ _ _ _
   (All2_impl uniform (fun a b reduced=>nested_head_reduction_comparison wfΣ hInj hHeads Γ a b reduced))
   tail) as compared.
 now rw firstn_skipn in compared.
Qed.

Theorem nested_abstraction_restoration owner marker u nrec
 (fresh:lookup_env Σ marker.(inductive_mind)=None):
 forall parameters Γ source output,
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 forall T,typing Σ Γ source T -> no_ind_occ marker.(inductive_mind)source ->
 cumulSpec0 typing Σ Γ Conv source(nested_restore_marker marker owner parameters output)T.
Proof.
 fix restore 5. intros parameters Γ source output abstraction T typed missing.
 destruct abstraction as [parameters Γ t absent
 |parameters Γ args uniform absent
 |parameters Γ ind inst args outputs foreign fields
 |parameters Γ na sa sb A B A' B' domain body
 |parameters Γ na sa sb A B b A' b' domain body
 |parameters Γ t next output reduction rest].
 - rw (nested_restore_marker_absent marker owner t parameters missing). now apply cumul_Refl.
 - cbn[nested_restore_marker]. rw eqb_refl.
   assert(arguments:All(no_ind_occ marker.(inductive_mind))args).
   { cbn in missing. apply andb_and in missing as [_ free]. now apply forallb_All. }
   assert(unchanged:map(nested_restore_marker marker owner parameters)(skipn nrec args)=skipn nrec args).
   { transitivity(map(fun x:term=>x)(skipn nrec args));[|apply map_id].
     apply map_ext_in. intros arg member.
     destruct(All_In _ _ _ member (All_skipn (n:=nrec) arguments))as[free].
     now apply nested_restore_marker_absent. }
   rw unchanged. eapply nested_inductive_arguments_conversion;[exact typed|].
   now apply nested_uniform_arguments_conversion.
 - cbn[nested_restore_marker].
   assert(different:ind<>marker).
   { intro same;subst ind. cbn in missing. rw eqb_refl in missing. discriminate. }
   destruct(eqb_specT ind marker);[contradiction|].
   eapply nested_inductive_arguments_conversion;[exact typed|].
   cbn in missing. apply andb_and in missing as [_ free]. apply forallb_All in free.
   clear typed foreign different n. revert free.
   induction fields as[|arg out args outputs child children ih];intro free;cbn;[constructor|].
   destruct(nested_all_uncons free)as[head tail]. constructor.
   + intros A typed. exact(restore _ _ _ _ child _ typed head).
   + now apply ih.
 - cbn in missing. apply andb_and in missing as[freeA freeB]. cbn[nested_restore_marker].
   pose proof(annotated_prod_decl typed)as dom_typed.
   pose proof(inversion_Prod_codom typed)as body_typed.
   pose proof(restore _ _ _ _ domain _ (unlift_TypUniv dom_typed) freeA)as cA.
   pose proof(restore _ _ _ _ body _ body_typed freeB)as cB.
   assert(compared:cumulSpec0 typing Σ Γ Conv(tProd na sa sb A B)
     (tProd na sa sb(nested_restore_marker marker owner parameters A')
       (nested_restore_marker marker owner(map(lift 1 0)parameters)B'))
     (tSort(Sort.sort_of_product sa sb))).
   { eapply cumul_Prod;[reflexivity|apply compare_sort_refl| |apply compare_sort_refl| |exact dom_typed|exact cA|exact cB].
     - exact(typing_wf_sort wfΣ(unlift_TypUniv dom_typed)).
     - exact(typing_wf_sort wfΣ body_typed). }
   exact(conversion_retype wfΣ compared typed).
 - cbn in missing. apply andb_and in missing as[freeA freeb]. cbn[nested_restore_marker].
   destruct(ComputationalSoundness.annotated_lambda_parts typed)as[dom_typed[cod_typed body_typed]].
   pose proof(restore _ _ _ _ domain _ (unlift_TypUniv dom_typed) freeA)as cA.
   pose proof(restore _ _ _ _ body _ body_typed freeb)as cb.
   assert(compared:cumulSpec0 typing Σ Γ Conv(tLambda na sa sb A B b)
     (tLambda na sa sb(nested_restore_marker marker owner parameters A')B
       (nested_restore_marker marker owner(map(lift 1 0)parameters)b'))(tProd na sa sb A B)).
   { eapply cumul_Lambda;[reflexivity|apply compare_sort_refl| |apply compare_sort_refl| |exact dom_typed|exact cA| |exact cb].
     - exact(typing_wf_sort wfΣ(unlift_TypUniv dom_typed)).
     - exact(typing_wf_sort wfΣ cod_typed).
     - now apply cumul_Refl. }
   exact(conversion_retype wfΣ compared typed).
 - pose proof(positivity_reduction_typing wfΣ hInj hHeads _ _ _ reduction _ typed)as next_typed.
   pose proof(nested_no_ind_occ_reduction wfΣ marker.(inductive_mind) fresh _ _ _ reduction missing)as next_missing.
   pose proof(restore _ _ _ _ rest _ next_typed next_missing)as compared.
   eapply cumul_Trans;[exact(typing_closed_context typed)| |exact compared].
   exact(nested_head_reduction_comparison wfΣ hInj hHeads _ _ _ reduction _ typed).
Qed.

Corollary nested_fresh_abstraction_restoration owner marker u nrec parameters Γ source output T
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (abstraction:abstract_nested_constructor Σ owner marker u nrec parameters Γ source output)
 (typed:typing Σ Γ source T):
 cumulSpec0 typing Σ Γ Conv source(nested_restore_marker marker owner parameters output)T.
Proof.
 eapply nested_abstraction_restoration;[exact fresh|exact abstraction|exact typed|].
 eapply typing_undeclared_inductive_absent;eassumption.
Qed.
Corollary nested_fresh_abstraction_restoration_typing owner marker u nrec parameters Γ source output T
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (abstraction:abstract_nested_constructor Σ owner marker u nrec parameters Γ source output)
 (typed:typing Σ Γ source T):
 typing Σ Γ(nested_restore_marker marker owner parameters output)T.
Proof.
 eapply cumul_typing;[exact wfΣ|].
 eapply nested_fresh_abstraction_restoration;eassumption.
Qed.
End Typed.
