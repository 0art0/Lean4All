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
From MetaRocq.PCUIC Require PCUICConversionBoundary.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityBinderTyping
 PCUICNestedPositivityAbsenceReduction PCUICNestedPositivityFreshness TemplateNestedPositivityAbstractionReflection
 PCUICPositivityStaged PCUICPositivityTypedReduction.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICReflect PCUICConversionChain PCUICCtxInst PCUICContextSubst.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICSubstCongr.
From MetaRocq.PCUIC Require Import PCUICSubstitution PCUICSubslet PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICChainCollapse PCUICNormalComplete.
From MetaRocq.PCUIC Require PCUICAnnotatedTypingUnique.
From MetaRocq.SafeChecker Require Import TemplateTelescopeCompleteness.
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
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
 (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ).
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
 - eapply conversion_retype;[exact wfΣ| |econstructor;eassumption].
   first[eapply IHtyped1|eapply IHtyped2|eapply IHtyped3];try reflexivity;eassumption.
 - eapply conversion_retype;[exact wfΣ| |econstructor;eassumption].
   first[eapply IHtyped1|eapply IHtyped2|eapply IHtyped3];try reflexivity;eassumption.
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
   (All2_impl uniform (fun a b reduced=>nested_head_reduction_comparison wfΣ hInj hHeads hNorm Γ a b reduced))
   tail) as compared.
 now rw firstn_skipn in compared.
Qed.


Lemma nested_up_of_trans p q r : up_of p q -> up_of q r -> up_of p r.
Proof. intros pq qr. induction qr;[exact pq|now constructor]. Qed.

Lemma nested_up_of_peel p s s' r : up_of p (tUp s s' r) -> p <> tUp s s' r -> up_of p r.
Proof. intros h ne. inversion h; subst; [congruence|assumption]. Qed.
Lemma nested_up_of_other p w : up_of p w -> p <> w -> exists s s' r, w = tUp s s' r.
Proof. intros h ne. destruct h; [congruence|eauto]. Qed.

(** Note 59: a chain of lifts over [p] collapses to one lift. *)
Lemma nested_up_of_collapse Γ p w :
 forall s0 s, up_of p w -> typing Σ Γ p (tSort s0) -> typing Σ Γ w (tSort s) ->
 leq_sort Σ s0 s × cumulSpec0 typing Σ Γ Conv w (tUp s0 s p) (tSort s).
Proof.
 induction w;intros z0 z up tp tw;
 match goal with |- _ × cumulSpec0 _ _ _ _ ?w _ _ => destruct(eqb_specT p w)as[same|other] end;
 try(subst p;pose proof(sort_of_type_unique wfΣ hNorm hInj tp tw)as same;split;
   [now apply eq_leq_sort
   |apply cumul_Sym;apply cumul_up_refl;[exact tp|exact(typing_wf_sort wfΣ tw)|exact same]]);
 try(exfalso;destruct(nested_up_of_other _ _ up other)as(?&?&?&e);discriminate e).
 match goal with |- leq_sort _ ?x ?y × cumulSpec0 _ _ _ _ (tUp ?a ?b ?c) _ _ =>
   rename x into u0, y into u; rename a into v1, b into v1', c into r end. pose proof(nested_up_of_peel _ _ _ _ up other) as up'.
 destruct(PCUICConversionBoundary.inversion_tUp tw)as[tr[wv1' le1]].
 pose proof(type_Up _ _ _ _ _ tr wv1' le1)as tw'.
 pose proof(sort_of_type_unique wfΣ hNorm hInj tw' tw)as same.
 destruct(IHw _ _ up' tp tr)as[le0 c0].
 pose proof(typing_wf_sort wfΣ tp)as wu0. pose proof(typing_wf_sort wfΣ tr)as wv1.
 pose proof(typing_wf_sort wfΣ tw)as wu.
 assert(le01':leq_sort Σ u0 v1') by (etransitivity;eassumption).
 assert(lezs:leq_sort Σ u0 u) by (etransitivity;[exact le01'|now apply eq_leq_sort]).
 split;[exact lezs|].
 eapply conversion_retype;[exact wfΣ| |exact tw].
 eapply cumul_Trans;[exact(typing_closed_context tw)| |].
 { eapply cumul_Up;[exact wv1|exact wv1'|exact wv1|exact wv1'|apply compare_sort_refl|apply compare_sort_refl
     |exact le1|exact le1|exact c0]. }
 eapply cumul_Trans;[exact(typing_closed_context tw)| |].
 { eapply cumul_up_up;[exact tp|exact wv1|exact wv1'|exact le0|exact le1]. }
 eapply cumul_Up;[exact wu0|exact wv1'|exact wu0|exact wu|apply compare_sort_refl|exact same
   |exact le01'|exact lezs|now apply cumul_Refl].
Qed.

(** Note 59 squeeze: a lift chain over [p] sharing a type with [p] converts to [p]. *)
Lemma nested_up_of_squeeze Γ p w A (up:up_of p w) :
 typing Σ Γ w A -> typing Σ Γ p A -> cumulSpec0 typing Σ Γ Conv w p A.
Proof.
 intros tw tp. destruct(eqb_specT p w)as[same|other];[subst p;now apply cumul_Refl|].
 destruct w;try(exfalso;destruct(nested_up_of_other _ _ up other)as(?&?&?&e);discriminate e).
 match goal with |- cumulSpec0 _ _ _ _ (tUp ?a ?b ?c) _ _ => rename a into v1, b into v1', c into r end.
 pose proof(nested_up_of_peel _ _ _ _ up other)as up'.
 destruct(PCUICConversionBoundary.inversion_tUp tw)as[tr[wv1' le1]].
 pose proof(type_Up _ _ _ _ _ tr wv1' le1)as tw'.
 pose proof(chain_retype wfΣ (PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ tw tw') tp)as tp'.
 destruct(nested_up_of_collapse Γ p _ _ _ up tp' tw')as[_ collapsed].
 eapply conversion_retype;[exact wfΣ| |exact tw].
 eapply cumul_Trans;[exact(typing_closed_context tw)|exact collapsed|].
 apply cumul_up_refl;[exact tp'|exact wv1'|apply compare_sort_refl].
Qed.

(** Lifting a conversion [a ~ r] through the lifts of [up_of a a']. *)
Lemma nested_up_of_congruence Γ a r (h:forall A,typing Σ Γ a A->cumulSpec0 typing Σ Γ Conv a r A) a' :
 up_of a a' -> forall A,typing Σ Γ a' A ->
 ∑ w,up_of r w × typing Σ Γ w A × cumulSpec0 typing Σ Γ Conv a' w A.
Proof.
 induction a';intros up A ta';
 match goal with |- ∑ _, _ × _ × cumulSpec0 _ _ _ _ ?w _ _ => destruct(eqb_specT a w)as[same|other] end;
 try(subst a;exists r;pose proof(h _ ta')as c;split;[constructor|split;[exact(cumul_typing wfΣ _ _ _ _ _ c).2|exact c]]);
 try(exfalso;destruct(nested_up_of_other _ _ up other)as(?&?&?&e);discriminate e).
 match goal with |- ∑ _, _ × _ × cumulSpec0 _ _ _ _ (tUp ?x ?y ?z) _ _ => rename x into v, y into v', z into x0 end.
 pose proof(nested_up_of_peel _ _ _ _ up other)as up'.
 destruct(PCUICConversionBoundary.inversion_tUp ta')as[tx[wv' le]].
 match goal with IH:up_of a x0 -> _ |- _ => destruct(IH up' _ tx)as[w0[upw0[tw0 c0]]] end.
 exists(tUp v v' w0).
 assert(c:cumulSpec0 typing Σ Γ Conv(tUp v v' x0)(tUp v v' w0)A).
 { eapply conversion_retype;[exact wfΣ| |exact ta'].
   eapply cumul_Up;[exact(typing_wf_sort wfΣ tx)|exact wv'|exact(typing_wf_sort wfΣ tx)|exact wv'
     |apply compare_sort_refl|apply compare_sort_refl|exact le|exact le|exact c0]. }
 split;[now constructor|split;[exact(cumul_typing wfΣ _ _ _ _ _ c).2|exact c]].
Qed.

Lemma nested_up_reduct_conversion Γ a r (red:up_reduct Σ Γ a r) :
 forall a',up_of a a' -> forall A,typing Σ Γ a' A ->
 ∑ w,up_of r w × typing Σ Γ w A × cumulSpec0 typing Σ Γ Conv a' w A.
Proof.
 induction red as [a b reduced|s s' a b red IH|a b d red1 IH1 red2 IH2];intros a' up A ta'.
 - exact(nested_up_of_congruence Γ a b
     (nested_head_reduction_comparison wfΣ hInj hHeads hNorm Γ a b reduced) a' up A ta').
 - apply IH;[|exact ta']. eapply nested_up_of_trans;[|exact up]. constructor. constructor.
 - destruct(IH1 a' up A ta')as[w1[up1[tw1 c1]]].
   destruct(IH2 w1 up1 A tw1)as[w[upw[tw c]]].
   exists w. split;[exact upw|split;[exact tw|]].
   eapply cumul_Trans;[exact(typing_closed_context ta')|exact c1|exact c].
Qed.

(** A uniform argument reaching lifts of its parameter converts to it when both share a type. *)
Lemma nested_uniform_pair_conversion Γ a p A0
 (pair:∑ r,up_reduct Σ Γ a r * up_of p r)(ta:typing Σ Γ a A0)(tp:typing Σ Γ p A0) :
 forall A,typing Σ Γ a A->cumulSpec0 typing Σ Γ Conv a p A.
Proof.
 intros A ta'. destruct pair as [r[red up]].
 destruct(nested_up_reduct_conversion Γ a r red a (up_of_refl a) A ta')as[w[upw[tw c]]].
 pose proof(chain_retype wfΣ(PCUICAnnotatedTypingUnique.typing_unique wfΣ _ _ _ _ ta ta')tp)as tpA.
 pose proof(nested_up_of_squeeze Γ p w A(nested_up_of_trans _ _ _ up upw)tw tpA)as squeezed.
 eapply cumul_Trans;[exact(typing_closed_context ta')|exact c|exact squeezed].
Qed.

(** Note 71: walk the owner's parameter telescope. Arguments and parameters
    are instances of one telescope; each argument reaches lifts of its parameter. *)
Lemma nested_parameter_walk Γ (base:wf_local Σ Γ) Ξ :
 forall Δ σ args parameters extra,
 wf_local Σ (Γ ,,, Δ ,,, List.rev Ξ) ->
 conv_subslet2 (Σ:=Σ) Γ σ σ Δ Δ ->
 PCUICTyping.ctx_inst (typing Σ) Γ args (subst_telescope σ 0 Ξ) ->
 PCUICTyping.ctx_inst (typing Σ) Γ (parameters ++ extra) (subst_telescope σ 0 Ξ) ->
 All2 (fun a p => ∑ r, up_reduct Σ Γ a r * up_of p r) (firstn #|parameters| args) parameters ->
 All2 (fun a p => forall A, typing Σ Γ a A -> cumulSpec0 typing Σ Γ Conv a p A)
   (firstn #|parameters| args) parameters.
Proof.
 induction Ξ as [|d Ξ ih]; intros Δ σ args parameters extra source subs targs tparams pairs.
 - cbn in targs. depelim targs. rw firstn_nil in pairs |- *. depelim pairs. constructor.
 - pose proof (source' := source). cbn [List.rev] in source'. rw /app_context -!app_assoc in source'.
   pose proof (head := (All_local_env_app_inv source').1).
   rw PCUICContextSubst.subst_telescope_cons in targs tparams.
   destruct d as [na [b|] T sd]; cbn in targs, tparams.
   + depelim targs. depelim tparams.
     assert(body:typing Σ Γ (subst0 σ b) (subst0 σ T)).
     { exact (substitution (Δ := []) (conv_subslet2_left subs) (unlift_TermTyp (All_local_env_tip head).2)). }
     apply (ih (Δ ,, vdef na sd b T) (subst0 σ b :: σ) _ _ extra).
     * exact source'.
     * econstructor; [exact subs|exact body|exact body|now apply cumul_Refl].
     * rw (PCUICCtxInst.subst_app_telescope [subst0 σ b] σ 0 Ξ). eassumption.
     * rw (PCUICCtxInst.subst_app_telescope [subst0 σ b] σ 0 Ξ). eassumption.
     * exact pairs.
   + destruct parameters as [|p0 parameters];[cbn;constructor|].
     cbn [app] in tparams.
     depelim targs. depelim tparams. cbn [length firstn] in pairs |- *. depelim pairs.
     rename i into a, p0 into p.
     match goal with H:typing _ _ a _ |- _ => rename H into t0 end.
     match goal with H:typing _ _ p _ |- _ => rename H into t2 end.
     match goal with H:∑ r, up_reduct _ _ a r * _ |- _ => rename H into pair end.
     pose proof(nested_uniform_pair_conversion Γ a p _ pair t0 t2)as pairc.
     constructor;[exact pairc|].
     rw -(PCUICCtxInst.subst_app_telescope [a] σ 0 Ξ) in targs.
     rw -(PCUICCtxInst.subst_app_telescope [p] σ 0 Ξ) in tparams.
     pose proof(ctx_inst_telescope_conversion_aux wfΣ Γ base Ξ Ξ (Δ ,, vass na sd T) (Δ ,, vass na sd T)
       (p :: σ) (a :: σ) _ source' source' (cumul_ctx_pb_refl source')
       (conv_subslet2_ass _ _ _ _ _ _ _ _ _ _ _ _ _ subs t2 t0 (cumul_Sym _ _ _ _ _ _ _ (pairc _ t0)))
       tparams)as moved.
     apply (ih (Δ ,, vass na sd T) (a :: σ) _ _ extra);
       [exact source'|econstructor;[exact subs|exact t0|exact t0|now apply cumul_Refl]|exact targs|exact moved|exact pairs].
Qed.

Lemma nested_ind_typing_inversion Γ ind u args T (typed:typing Σ Γ (tInd ind u args) T):
 ∑ mdecl idecl, declared_inductive Σ ind mdecl idecl ×
   consistent_instance_ext Σ mdecl.(ind_universes) u ×
   PCUICTyping.ctx_inst (typing Σ) Γ args (List.rev (ind_telescope mdecl idecl u)).
Proof using pc.
 clear wfΣ hInj hHeads hNorm. depind typed;[do 2 eexists;split;[eassumption|split;eassumption]|..];
 first[eapply IHtyped1|eapply IHtyped2|eapply IHtyped3];try reflexivity;eassumption.
Qed.

(** Note 71: the parameters are a typed instance of a prefix of the owner's
    parameter telescope, in every extension of the context. *)
Definition nested_parameter_instance owner u Γ parameters :=
 ∑ mdecl idecl Ξp Ξr extra, declared_inductive Σ owner mdecl idecl ×
   (List.rev (ind_telescope mdecl idecl u) = Ξp ++ Ξr) ×
   (forall Δ, wf_local Σ (Γ ,,, Δ) ->
     PCUICTyping.ctx_inst (typing Σ) (Γ ,,, Δ) (map (lift0 #|Δ|) (parameters ++ extra)) Ξp).

Lemma nested_parameter_instance_lift owner u Γ parameters d :
 nested_parameter_instance owner u Γ parameters ->
 nested_parameter_instance owner u (d :: Γ) (map (lift 1 0) parameters).
Proof.
 intros (mdecl&idecl&Ξp&Ξr&extra&decl&split&inst).
 exists mdecl,idecl,Ξp,Ξr,(map (lift 1 0) extra). split;[exact decl|split;[exact split|]].
 intros Δ wfl. specialize(inst (Δ ++ [d])).
 rw /app_context -app_assoc /= in inst. rw /app_context in wfl.
 specialize(inst wfl). rw -map_app map_map.
 erewrite map_ext;[rw length_app /= in inst;exact inst|].
 intro t. apply simpl_lift;lia.
Qed.

Lemma nested_firstn_length_firstn {A} n (l:list A) :
 firstn n l = firstn #|firstn n l| l.
Proof. revert l;induction n;intros [|a l];cbn;f_equal;auto. Qed.

Lemma nested_parameter_instance_conversion owner u Γ nrec args parameters T
 (instance:nested_parameter_instance owner u Γ parameters)
 (typed:typing Σ Γ (tInd owner u args) T)
 (uniform:All2 (fun a p => ∑ r, up_reduct Σ Γ a r * up_of p r) (firstn nrec args) parameters):
 All2 (fun a b=>forall A,typing Σ Γ a A->cumulSpec0 typing Σ Γ Conv a b A)
   args (parameters ++ skipn nrec args).
Proof.
 destruct instance as (mdecl&idecl&Ξp&Ξr&extra&decl&split&inst).
 destruct(nested_ind_typing_inversion _ _ _ _ _ typed)as(mdecl'&idecl'&decl'&cons&targs).
 assert(same_decl:mdecl'=mdecl /\ idecl'=idecl).
 { pose proof decl as hd1. pose proof decl' as hd2.
   unshelve eapply declared_inductive_to_gen in hd1; tea.
   unshelve eapply declared_inductive_to_gen in hd2; tea.
   exact (PCUICGlobalEnv.declared_inductive_inj hd1 hd2). }
 destruct same_decl;subst mdecl' idecl'.
 pose proof(typing_wf_local typed)as base.
 specialize(inst [] base). cbn in inst. rw (map_ext _ id) in inst;[intro t;apply lift0_id|]. rw map_id in inst.
 rw split in targs. destruct(PCUICCtxInst.ctx_inst_app_inv targs)as[dom _].
 assert(bound:#|parameters| <= context_assumptions Ξp).
 { rw -(ctx_inst_length inst) length_app. lia. }
 assert(same:firstn nrec args=firstn #|parameters| (firstn (context_assumptions Ξp) args)).
 { rw firstn_firstn (Nat.min_l _ _ bound) nested_firstn_length_firstn (All2_length uniform). reflexivity. }
 destruct(PCUICConversionBoundary.conv_boundary_ind_telescope (Σ:=Σ) (Γ:=Γ) base decl cons)as[tele _].
 assert(prefix:wf_local Σ (Γ ,,, [] ,,, List.rev Ξp)).
 { rw -(List.rev_involutive (ind_telescope mdecl idecl u)) split List.rev_app_distr in tele.
   rw /app_context -app_assoc in tele. exact (All_local_env_app_inv tele).1. }
 pose proof(nested_parameter_walk Γ base Ξp [] [] (firstn (context_assumptions Ξp) args) parameters extra prefix (conv_subslet2_nil Γ)) as walk.
 rw PCUICCtxInst.subst_telescope_empty in walk.
 rw same in uniform.
 pose proof(walk dom inst uniform)as head. rw -same in head.
 assert(tail:All2(fun a b=>forall A,typing Σ Γ a A->cumulSpec0 typing Σ Γ Conv a b A)
   (skipn nrec args)(skipn nrec args)).
 { apply All2_refl. intros a A ta. now apply cumul_Refl. }
 pose proof(All2_app _ _ _ _ _ _ _ head tail)as all. now rw firstn_skipn in all.
Qed.

Theorem nested_abstraction_restoration owner marker u nrec
 (fresh:lookup_env Σ marker.(inductive_mind)=None):
 forall parameters Γ source output,
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 nested_parameter_instance owner u Γ parameters ->
 forall T,typing Σ Γ source T -> no_ind_occ marker.(inductive_mind)source ->
 cumulSpec0 typing Σ Γ Conv source(nested_restore_marker marker owner parameters output)T.
Proof.
 fix restore 5. intros parameters Γ source output abstraction instance T typed missing.
 destruct abstraction as [parameters Γ t absent
 |parameters Γ args uniform absent
 |parameters Γ ind inst args outputs foreign fields
 |parameters Γ na sa sb A B A' B' domain body
 |parameters Γ na sa sb A B b A' b' domain body
 |parameters Γ t next output reduction rest
 |parameters Γ s s' A A' inner].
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
   exact(nested_parameter_instance_conversion owner u Γ nrec args parameters T instance typed uniform).
 - cbn[nested_restore_marker].
   assert(different:ind<>marker).
   { intro same;subst ind. cbn in missing. rw eqb_refl in missing. discriminate. }
   destruct(eqb_specT ind marker);[contradiction|].
   eapply nested_inductive_arguments_conversion;[exact typed|].
   cbn in missing. apply andb_and in missing as [_ free]. apply forallb_All in free.
   clear typed foreign different n. revert free.
   induction fields as[|arg out args outputs child children ih];intro free;cbn;[constructor|].
   destruct(nested_all_uncons free)as[head tail]. constructor.
   + intros A typed. exact(restore _ _ _ _ child instance _ typed head).
   + now apply ih.
 - cbn in missing. apply andb_and in missing as[freeA freeB]. cbn[nested_restore_marker].
   pose proof(annotated_prod_decl typed)as dom_typed.
   pose proof(inversion_Prod_codom typed)as body_typed.
   pose proof(restore _ _ _ _ domain instance _ (unlift_TypUniv dom_typed) freeA)as cA.
   pose proof(restore _ _ _ _ body (nested_parameter_instance_lift _ _ _ _ _ instance) _ body_typed freeB)as cB.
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
   pose proof(restore _ _ _ _ domain instance _ (unlift_TypUniv dom_typed) freeA)as cA.
   pose proof(restore _ _ _ _ body (nested_parameter_instance_lift _ _ _ _ _ instance) _ body_typed freeb)as cb.
   assert(compared:cumulSpec0 typing Σ Γ Conv(tLambda na sa sb A B b)
     (tLambda na sa sb(nested_restore_marker marker owner parameters A')B
       (nested_restore_marker marker owner(map(lift 1 0)parameters)b'))(tProd na sa sb A B)).
   { eapply cumul_Lambda;[reflexivity|apply compare_sort_refl| |apply compare_sort_refl| |exact dom_typed|exact cA| |exact cb].
     - exact(typing_wf_sort wfΣ(unlift_TypUniv dom_typed)).
     - exact(typing_wf_sort wfΣ cod_typed).
     - now apply cumul_Refl. }
   exact(conversion_retype wfΣ compared typed).
 - pose proof(positivity_reduction_typing wfΣ hInj hHeads hNorm _ _ _ reduction _ typed)as next_typed.
   pose proof(nested_no_ind_occ_reduction wfΣ marker.(inductive_mind) fresh _ _ _ reduction missing)as next_missing.
   pose proof(restore _ _ _ _ rest instance _ next_typed next_missing)as compared.
   eapply cumul_Trans;[exact(typing_closed_context typed)| |exact compared].
   exact(nested_head_reduction_comparison wfΣ hInj hHeads hNorm _ _ _ reduction _ typed).
 - cbn in missing. cbn[nested_restore_marker].
   destruct(PCUICConversionBoundary.inversion_tUp typed) as [A_typed [wf_target order]].
   pose proof(restore _ _ _ _ inner instance _ A_typed missing) as cA.
   assert(compared:cumulSpec0 typing Σ Γ Conv(tUp s s' A)
     (tUp s s'(nested_restore_marker marker owner parameters A'))(tSort s')).
   { eapply cumul_Up; first [exact(typing_wf_sort wfΣ A_typed)|exact wf_target
       |apply compare_sort_refl|exact order|exact cA]. }
   exact(conversion_retype wfΣ compared typed).
Qed.

Corollary nested_fresh_abstraction_restoration owner marker u nrec parameters Γ source output T
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (abstraction:abstract_nested_constructor Σ owner marker u nrec parameters Γ source output)
 (instance:nested_parameter_instance owner u Γ parameters)
 (typed:typing Σ Γ source T):
 cumulSpec0 typing Σ Γ Conv source(nested_restore_marker marker owner parameters output)T.
Proof.
 eapply nested_abstraction_restoration;[exact fresh|exact abstraction|exact instance|exact typed|].
 eapply typing_undeclared_inductive_absent;eassumption.
Qed.
Corollary nested_fresh_abstraction_restoration_typing owner marker u nrec parameters Γ source output T
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (abstraction:abstract_nested_constructor Σ owner marker u nrec parameters Γ source output)
 (instance:nested_parameter_instance owner u Γ parameters)
 (typed:typing Σ Γ source T):
 typing Σ Γ(nested_restore_marker marker owner parameters output)T.
Proof.
 eapply cumul_typing;[exact wfΣ|].
 eapply nested_fresh_abstraction_restoration;eassumption.
Qed.
End Typed.
