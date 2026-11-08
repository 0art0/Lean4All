(* Distributed under the terms of the MIT license. *)
(** Hereditary source accessibility depends only on computational syntax.
    Cached annotations and the local context do not alter visited children or
    selected reduction. This theorem concerns PCUIC sources, not exact Template
    erasure, which retains some inversion metadata. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICWeakeningEnvTyp PCUICSize PCUICPositivityReduction.
From MetaRocq.SafeChecker Require Import PCUICPositivitySkeleton PCUICPositivityReduce TemplateNestedPositivityNormalization PCUICNestedPositivitySourceTyping.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Program.Equality Wellfounded.Inclusion.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Transport.
Context {cf:checker_flags}(Σ:global_env_ext).
Local Ltac spine' := first [reflexivity|apply lift_erasure_fix_spine; [eassumption|]];
  first [reflexivity|unfold decompose_app; rw decompose_app_rec_mkApps; reflexivity].
(** The simulation [lift_erasure_step_simulation], also recording that a
    step matched by no step (a lift drop) shrinks the side with more lifts. *)
Theorem nested_erasure_step_simulation_size Γ Γ' t u t' (st:positivity_step Σ Γ t u) :
  lift_erasure t t' ->
  (positivity_drop st = true × (lift_erasure u t' × size u < size t)) +
  ∑ u', (positivity_step Σ Γ' t' u' × lift_erasure u u') × (fix_spine t' = fix_spine t).
Proof.
  induction st in t' |- *; intros hle.
  - destruct (lift_erasure_app_inv _ _ _ _ _ _ _ _ hle) as [na1 [sA1 [sB1 [A1 [B1 [f1 [a1 [-> [hf ha]]]]]]]]].
    destruct (lift_erasure_lambda_inv _ _ _ _ _ _ _ hf) as [sA2 [sB2 [A2 [B2 [b2 [-> hb]]]]]].
    right. eexists. split; [|spine']. split; [apply pos_beta|]. apply lift_erasure_subst; [|exact hb]. now repeat constructor.
  - destruct (lift_erasure_letin_inv _ _ _ _ _ _ _ hle) as [s1 [b1 [A1 [t1 [T1 [-> [hb ht]]]]]]].
    right. eexists. split; [|spine']. split; [apply pos_zeta|]. apply lift_erasure_subst; [|exact ht]. now repeat constructor.
  - rw (lift_erasure_const_inv _ _ _ hle). right. eexists. split; [|spine']. split; [eapply pos_delta; eassumption|].
    apply lift_erasure_refl.
  - destruct (lift_erasure_case_inv _ _ _ _ _ hle) as [p1 [c1 [brs1 [-> [hu [hpars [_ [_ [hc hbrs]]]]]]]]].
    destruct (lift_erasure_construct_inv _ _ _ _ _ hc) as [args1 [-> hargs]].
    destruct (All2_nth_error_Some _ _ hbrs ltac:(eassumption)) as [br1 [hbr1 [hctx hbody]]].
    right. eexists. split; [|spine']. split.
    + eapply pos_iota; try eassumption.
      * rw -(All2_length hargs). assumption.
      * rw -(All2_length hpars). assumption.
      * rw -(erased_context_length _ _ hctx). assumption.
    + apply lift_erasure_iota; assumption.
  - destruct (lift_erasure_proj_inv _ _ _ _ _ _ hle) as [u1 [pars1 [s1 [c1 [-> hc]]]]].
    destruct (lift_erasure_mkApps_inv _ _ _ hc) as [f1 [args1 [-> [hf hargs]]]].
    destruct (lift_erasure_cofix_inv _ _ _ hf) as [mfix1 [-> hmfix]].
    destruct (lift_erasure_unfold_cofix _ _ _ _ _ hmfix ltac:(eassumption)) as [fn1 [hfn1 hfn]].
    right. eexists. split; [|spine']. split; [eapply pos_cofix_proj; exact hfn1|].
    apply le_proj. now apply lift_erasure_mkApps.
  - destruct (lift_erasure_proj_inv _ _ _ _ _ _ hle) as [u1 [pars1 [s1 [c1 [-> hc]]]]].
    destruct (lift_erasure_construct_inv _ _ _ _ _ hc) as [args1 [-> hargs]].
    destruct (All2_nth_error_Some _ _ hargs ltac:(eassumption)) as [arg1 [harg1 harg]].
    right. eexists. split; [|spine']. split; [eapply pos_proj; exact harg1|exact harg].
  - destruct (lift_erasure_mkApps_inv _ _ _ hle) as [f1 [args1 [-> [hf hargs]]]].
    destruct (lift_erasure_fix_inv _ _ _ hf) as [mfix1 [-> hmfix]].
    destruct (lift_erasure_unfold_fix _ _ _ _ _ hmfix ltac:(eassumption)) as [fn1 [hfn1 hfn]].
    right. eexists. split; [|spine']. split.
    + eapply pos_fix.
      * exact (lift_erasure_fix_relevance _ _ _ _ hmfix ltac:(eassumption)).
      * exact hfn1.
      * exact (lift_erasure_is_constructor _ _ _ hargs ltac:(eassumption)).
    + now apply lift_erasure_mkApps.
  - destruct (lift_erasure_mkApps_inv _ _ _ hle) as [f1 [args1 [-> [hf hargs]]]].
    destruct (lift_erasure_fix_inv _ _ _ hf) as [mfix1 [-> hmfix]].
    destruct (lift_erasure_unfold_fix _ _ _ _ _ hmfix ltac:(eassumption)) as [fn1 [hfn1 hfn]].
    destruct (All2_split_cons _ _ _ _ _ hargs) as [pre1 [a1 [suffix1 [-> [hpre [ha hsuffix]]]]]].
    destruct (IHst _ ha) as [[dropped [ha2 sz]]|[a2 [[sta ha2] _]]].
    + left. split;[first[reflexivity|exact dropped]|]. split.
      * apply lift_erasure_mkApps; [now constructor|].
        apply All2_app; [exact hpre|]. constructor; [exact ha2|exact hsuffix].
      * rw !size_mkApps !list_size_app. cbn. unfold annot_size in *. cbn. lia.
    + right. eexists. split; [|spine']. split.
      * eapply pos_fix_arg.
        -- exact (lift_erasure_fix_relevance _ _ _ _ hmfix ltac:(eassumption)).
        -- exact hfn1.
        -- rw -(All2_length hpre). assumption.
        -- exact sta.
      * apply lift_erasure_mkApps; [now constructor|].
        apply All2_app; [exact hpre|]. constructor; [exact ha2|exact hsuffix].
  - destruct (lift_erasure_app_inv _ _ _ _ _ _ _ _ hle) as [na1 [sA1 [sB1 [A1 [B1 [f1 [a1 [-> [hf ha]]]]]]]]].
    destruct (lift_erasure_up_inv _ _ _ _ hf) as [hf'|[r [r' [f2 [-> hf']]]]].
    + left. split;[first[reflexivity|exact dropped]|]. split; [now constructor|cbn; lia].
    + right. eexists. split; [split; [apply pos_up_app|now constructor]|reflexivity].
  - destruct (lift_erasure_case_inv _ _ _ _ _ hle) as [p1 [c1 [brs1 [-> [hu [hpars [hctx [hret [hc hbrs]]]]]]]]].
    destruct (lift_erasure_up_inv _ _ _ _ hc) as [hc'|[r [r' [c2 [-> hc']]]]].
    + left. split;[first[reflexivity|exact dropped]|]. split; [now constructor|cbn; lia].
    + right. eexists. split; [split; [eapply pos_up_case; eassumption|now constructor]|reflexivity].
  - destruct (lift_erasure_proj_inv _ _ _ _ _ _ hle) as [u1 [pars1 [s1 [c1 [-> hc]]]]].
    destruct (lift_erasure_up_inv _ _ _ _ hc) as [hc'|[r [r' [c2 [-> hc']]]]].
    + left. split;[first[reflexivity|exact dropped]|]. split; [now constructor|cbn; lia].
    + right. eexists. split; [split; [apply pos_up_proj|now constructor]|reflexivity].
  - destruct (lift_erasure_mkApps_inv _ _ _ hle) as [f1 [args1 [-> [hf hargs]]]].
    destruct (lift_erasure_fix_inv _ _ _ hf) as [mfix1 [-> hmfix]].
    destruct (lift_erasure_unfold_fix _ _ _ _ _ hmfix ltac:(eassumption)) as [fn1 [hfn1 hfn]].
    destruct (All2_split_cons _ _ _ _ _ hargs) as [pre1 [a1 [suffix1 [-> [hpre [ha hsuffix]]]]]].
    unfold annot_erasure in ha.
    match goal with H : aa_arg a = tUp _ _ _ |- _ => rw H in ha end.
    destruct (lift_erasure_up_inv _ _ _ _ ha) as [ha'|[r [r' [x1 [harg1 hx]]]]].
    + left. split;[first[reflexivity|exact dropped]|]. split.
      * apply lift_erasure_mkApps; [now constructor|].
        apply All2_app; [exact hpre|]. constructor; [exact ha'|exact hsuffix].
      * match goal with H : aa_arg a = tUp _ _ _ |- _ => rename H into lifted end.
        rw !size_mkApps !list_size_app. cbn. unfold annot_size. cbn. rw lifted. cbn. lia.
    + right. eexists. split; [|spine']. split.
      * eapply pos_up_fix_arg.
        -- exact (lift_erasure_fix_relevance _ _ _ _ hmfix ltac:(eassumption)).
        -- exact hfn1.
        -- rw -(All2_length hpre). assumption.
        -- exact harg1.
      * apply lift_erasure_mkApps; [now constructor|].
        apply All2_app; [exact hpre|]. constructor; [exact hx|exact hsuffix].
  - destruct (lift_erasure_app_inv _ _ _ _ _ _ _ _ hle) as [na1 [sA1 [sB1 [A1 [B1 [f1 [a1 [-> [hf ha]]]]]]]]].
    destruct (IHst _ hf) as [[dropped [hf2 sz]]|[f2 [[stf hf2] spine_eq]]].
    + left. split;[first[reflexivity|exact dropped]|]. split; [now constructor|cbn; lia].
    + right. eexists. split; [split|].
      * apply pos_step_app; [|exact stf]. rw spine_eq. assumption.
      * now constructor.
      * rw !fix_spine_app. exact spine_eq.
  - destruct (lift_erasure_case_inv _ _ _ _ _ hle) as [p1 [c1 [brs1 [-> [hu [hpars [hctx [hret [hc hbrs]]]]]]]]].
    destruct (IHst _ hc) as [[dropped [hc2 sz]]|[c2 [[stc hc2] _]]].
    + left. split;[first[reflexivity|exact dropped]|]. split; [now constructor|cbn; lia].
    + right. eexists. split; [split; [eapply pos_step_case; eassumption|now constructor]|reflexivity].
  - destruct (lift_erasure_proj_inv _ _ _ _ _ _ hle) as [u1 [pars1 [s1 [c1 [-> hc]]]]].
    destruct (IHst _ hc) as [[dropped [hc2 sz]]|[c2 [[stc hc2] _]]].
    + left. split;[first[reflexivity|exact dropped]|]. split; [now constructor|cbn; lia].
    + right. eexists. split; [split; [apply pos_step_proj; exact stc|now constructor]|reflexivity].
Qed.

Lemma nested_drop_step_size Γ t u (st:positivity_step Σ Γ t u):
 positivity_drop st = true -> size u < size t.
Proof.
 induction st;cbn[positivity_drop];intros dropped;try discriminate;
 try (specialize(IHst dropped));
 try (rw ?size_mkApps ?list_size_app;cbn;unfold annot_size;cbn;
  try match goal with h:aa_arg _=tUp _ _ _ |- _=>rw h;cbn end;lia).
Qed.
Lemma nested_All2_In_member {A B} (P:A->B->Type) l l' x:In x l->All2 P l l'->∥∑ x',In x' l' × P x x'∥.
Proof. intros member related. induction related;cbn in member;[contradiction|].
 destruct member as[->|member];[exact(sq(_;(or_introl eq_refl,r)))|].
 destruct(IHrelated member)as[[x'[m h]]]. exact(sq(x';(or_intror m,h))). Qed.

(** Hereditary accessibility passes from a term to any term erasing to it:
    lifts are peeled by [nsd_up] or dropped by a step, both shrinking the
    side with more lifts, and every other edge is matched (note 73). *)
Theorem nested_source_accessibility_erasure Γ' t'
 (accessible:Acc(nested_source_descent Σ)(Γ',t')):
 forall Γ t,lift_erasure t t' -> Acc(nested_source_descent Σ)(Γ,t).
Proof.
 remember(Γ',t')as state eqn:erased in accessible. revert Γ' t' erased.
 induction accessible as[state _ ih]. intros Γ' t' erased. subst state.
 intros Γ t. remember(size t)as n eqn:sized. revert Γ t sized.
 induction n as[n inner]using Wf_nat.lt_wf_ind. intros Γ t sized related. subst n.
 constructor. intros[Δ child]edge. dependent destruction edge.
 - destruct(lift_erasure_prod_inv _ _ _ _ _ _ related)as[sA'[sB'[A'[B'[->[hA hB]]]]]].
   exact(ih _ (nsd_product_domain _ _ _ _ _ _ _) _ _ eq_refl _ _ hA).
 - destruct(lift_erasure_prod_inv _ _ _ _ _ _ related)as[sA'[sB'[A'[B'[->[hA hB]]]]]].
   exact(ih _ (nsd_product_body _ _ _ _ _ _ _) _ _ eq_refl _ _ hB).
 - 
   dependent destruction related. exact(ih _ (nsd_lambda_domain _ _ _ _ _ _ _ _) _ _ eq_refl _ _ related1).
 - destruct(lift_erasure_lambda_inv _ _ _ _ _ _ _ related)as[sA'[sB'[A'[B'[b'[->hb]]]]]].
   exact(ih _ (nsd_lambda_body _ _ _ _ _ _ _ _) _ _ eq_refl _ _ hb).
 - destruct(lift_erasure_ind_inv _ _ _ _ related)as[args'[->hargs]].
   destruct(nested_All2_In_member _ _ _ _ H hargs)as[[a' [member ha]]].
   exact(ih _ (nsd_argument _ _ _ _ _ _ member) _ _ eq_refl _ _ ha).
 - destruct(nested_erasure_step_simulation_size Γ Γ' _ _ _ ltac:(eassumption) related)as[[_ [same smaller]]|[next[[step ha] _]]].
   + exact(inner _ smaller _ _ eq_refl same).
   + exact(ih _ (nsd_reduction _ _ _ _ step) _ _ eq_refl _ _ ha).
 - destruct(lift_erasure_up_inv _ _ _ _ related)as[same|[r[r'[A'[->hA]]]]].
   + exact(inner (size child) ltac:(cbn;lia) _ _ eq_refl same).
   + exact(ih _ (nsd_up _ _ _ _ _) _ _ eq_refl _ _ hA).
Qed.
Lemma nested_source_accessibility_reduction Γ t u
 (normal:Acc(nested_source_descent Σ)(Γ,t))(reduced:positivity_reduction Σ Γ t u):
 Acc(nested_source_descent Σ)(Γ,u).
Proof.
 induction reduced in normal|-*;[exact normal|].
 apply IHreduced. eapply Acc_inv;[exact normal|]. now apply nsd_reduction.
Qed.
End Transport.

(** Restrict normalization from a checked extension, such as staged arities,
    to the completed prefix used by raw reduction. *)
Lemma nested_source_descent_extension {cf:checker_flags}{gc:GuardChecker}
 (prefix full:global_env_ext)(valid:wf full)(extends_prefix:extends prefix.1 full.1)
 child parent : nested_source_descent prefix child parent -> nested_source_descent full child parent.
Proof.
 destruct prefix as[small u],full as[large v]. intro edge. destruct edge;
 try solve[constructor;assumption].
 apply nsd_reduction. eapply nested_positivity_step_universes.
 eapply weakening_env_positivity_step;eassumption.
Qed.
Theorem nested_source_accessibility_prefix {cf:checker_flags}{gc:GuardChecker}
 (prefix full:global_env_ext)(valid:wf full)(extends_prefix:extends prefix.1 full.1) state:
 Acc(nested_source_descent full)state -> Acc(nested_source_descent prefix)state.
Proof.
 apply Acc_incl. intros child parent edge.
 eapply nested_source_descent_extension;eassumption.
Qed.
