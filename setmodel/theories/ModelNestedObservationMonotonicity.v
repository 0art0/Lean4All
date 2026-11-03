(* Distributed under the terms of the MIT license. *)
(** Relate monotonicity of a source constructor's dependent telescope and
    result-index guard to monotonicity of its material observation. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelNestedConstructorObservations
 NestedExpansionNumbering NestedGenericCopyCaptures.
Module ModelNestedObservationMonotonicity (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedConstructorObservations.ModelNestedConstructorObservations Z C.
Import L.
Set Default Goal Selector "!".
Lemma constructor_observation_mono g g' md body u v v' args args' k :
 (forall bs,
  ctor_fits g (subst_instance_valuation u v) md body
    (firstn md.(ind_npars) args) (skipn md.(ind_npars) args) k bs ->
  ctor_fits g' (subst_instance_valuation u v') md body
    (firstn md.(ind_npars) args') (skipn md.(ind_npars) args') k bs) ->
 constructor_observation g md body u v args k ⊂ constructor_observation g' md body u v' args' k.
Proof.
 intros fit encoded present.
 apply (fstS (constructor_observation_values g md body u v args k encoded)) in present.
 apply (sndS (constructor_observation_values g' md body u v' args' k encoded)).
 destruct present as [bs [same valid]]. exists bs. split; [exact same|now apply fit].
Qed.
(** Assumption-only parameter telescopes do not inspect the recursive
    interpretation when they construct the parameter environment. *)
Lemma assumption_telescope_environment_agree g1 g2 v T :
 All (fun d : context_decl => d.(decl_body) = None) T ->
 forall γ bs i, tenv g1 v T γ bs i ≡ tenv g2 v T γ bs i.
Proof.
 intro assumptions. induction assumptions as [|d T hd ht IH]; intros γ bs i; cbn.
 - reflexivity.
 - cbn. rw hd. apply IH.
Qed.

(** A positive constructor telescope transports its actual field assignment
    and result indices as the candidate family grows.  Agreement of the
    parameter environments isolates the remaining parameter-dependence proof. *)
Lemma positive_constructor_fits_mono g0 owner bound owner_md result T result_ind result_u
  container body k cd R R' v pv iv bs :
 nth_error body.(ind_ctors) k = Some cd ->
 T = ctel cd ->
 postel owner owner_md result T (tInd result_ind result_u cd.(cstr_indices)) ->
 fam_le R R' ->
 (forall i, penv (gfam g0 owner bound R) v container pv i ≡
            penv (gfam g0 owner bound R') v container pv i) ->
 ctor_fits (gfam g0 owner bound R) v container body pv iv k bs ->
 ctor_fits (gfam g0 owner bound R') v container body pv iv k bs.
Proof.
 intros found -> positive growth parameters fits.
 unfold ctor_fits in fits |- *. rw found in fits |- *.
 destruct fits as [length [typed indices]]. split; [exact length|].
 pose proof (postel_mono g0 owner bound owner_md result (ctel cd)
   (tInd result_ind result_u cd.(cstr_indices)) positive result_ind result_u
   cd.(cstr_indices) eq_refl R R' growth v (penv (gfam g0 owner bound R) v container pv) bs)
   as [typing_mono index_agree].
 split.
 - eapply tsat_ext; [exact parameters|now apply typing_mono].
 - unfold cindices in indices |- *.
   pose proof (map_interp_ext (gfam g0 owner bound R') v
     (tenv (gfam g0 owner bound R') v (ctel cd) (penv (gfam g0 owner bound R) v container pv) bs)
     (tenv (gfam g0 owner bound R') v (ctel cd) (penv (gfam g0 owner bound R') v container pv) bs)
     cd.(cstr_indices) (tenv_ext _ _ _ _ _ _ parameters)) as environments.
   exact (trans (sym (trans index_agree environments)) indices).
Qed.

Lemma positive_constructor_observation_mono g0 owner bound owner_md result result_ind result_u
  container body k cd R R' u v args :
 nth_error body.(ind_ctors) k = Some cd ->
 postel owner owner_md result (ctel cd) (tInd result_ind result_u cd.(cstr_indices)) ->
 fam_le R R' ->
 (forall i, penv (gfam g0 owner bound R) (subst_instance_valuation u v) container
    (firstn container.(ind_npars) args) i ≡
  penv (gfam g0 owner bound R') (subst_instance_valuation u v) container
    (firstn container.(ind_npars) args) i) ->
 constructor_observation (gfam g0 owner bound R) container body u v args k ⊂
 constructor_observation (gfam g0 owner bound R') container body u v args k.
Proof.
 intros found positive growth parameters. apply constructor_observation_mono.
 intros bs fits. eapply positive_constructor_fits_mono; eauto.
Qed.

Corollary positive_constructor_observation_mono_assumptions
  g0 owner bound owner_md result result_ind result_u container body k cd R R' u v args :
 nth_error body.(ind_ctors) k = Some cd ->
 All (fun d : context_decl => d.(decl_body) = None) (ptel container) ->
 postel owner owner_md result (ctel cd) (tInd result_ind result_u cd.(cstr_indices)) ->
 fam_le R R' ->
 constructor_observation (gfam g0 owner bound R) container body u v args k ⊂
 constructor_observation (gfam g0 owner bound R') container body u v args k.
Proof.
 intros found assumptions positive growth.
 eapply positive_constructor_observation_mono; [exact found|exact positive|exact growth|].
 intros i. unfold penv. apply assumption_telescope_environment_agree. exact assumptions.
Qed.

Section Source.
Context {cf : checker_flags} {gc : GuardChecker}
 (Σ : global_env_ext) (owner : kername) (md : mutual_inductive_body)
 copy (origin : generic_copy_origin Σ owner md copy).
Theorem generic_constructor_source_mono_from_fits g v E g' v' E' :
 Sort.is_propositional (gco_body _ _ _ _ origin).(ind_sort) = false ->
 (forall k bs, k < #|(gco_body _ _ _ _ origin).(ind_ctors)| ->
  ctor_fits g (subst_instance_valuation copy.(nncopy_instance) v)
    (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
    (firstn (gco_block _ _ _ _ origin).(ind_npars) (generic_constructor_arguments copy g v E))
    (skipn (gco_block _ _ _ _ origin).(ind_npars) (generic_constructor_arguments copy g v E)) k bs ->
  ctor_fits g' (subst_instance_valuation copy.(nncopy_instance) v')
    (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
    (firstn (gco_block _ _ _ _ origin).(ind_npars) (generic_constructor_arguments copy g' v' E'))
    (skipn (gco_block _ _ _ _ origin).(ind_npars) (generic_constructor_arguments copy g' v' E')) k bs) ->
 ind_sem g (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   copy.(nncopy_instance) v (generic_constructor_arguments copy g v E) ⊂
 ind_sem g' (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin)
   copy.(nncopy_instance) v' (generic_constructor_arguments copy g' v' E').
Proof.
 intros informative fit. apply generic_constructor_source_mono; [exact informative|].
 intros k bounded encoded present.
 unfold generic_constructor_index in present |- *.
 pose proof (constructor_observation_lookup g (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin) copy.(nncopy_instance) v (generic_constructor_arguments copy g v E) k bounded) as left.
 pose proof (constructor_observation_lookup g' (gco_block _ _ _ _ origin) (gco_body _ _ _ _ origin) copy.(nncopy_instance) v' (generic_constructor_arguments copy g' v' E') k bounded) as right.
 apply (transpS (fun data => encoded ∈ data) (sym right)).
 eapply constructor_observation_mono; [intros bs valid; exact (fit k bs bounded valid)|].
 exact (transpS (fun data => encoded ∈ data) left present).
Qed.
End Source.
End ModelNestedObservationMonotonicity.
