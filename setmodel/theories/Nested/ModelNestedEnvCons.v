(* Distributed under the terms of the MIT license. *)
(** * M6 (B3c): extending a realized environment model by a nested block

    [env_model_cons_ind] is the generic part of [G.env_model_cons]: a
    realized model of [rest] at [g] extends to a realized model of
    [(kn, InductiveDecl md) :: rest] at any [g'] agreeing with [g] off [kn],
    as soon as the facts about the new block [kn] hold ([new_ind_model]).
    The facts about the old declarations are transported along the
    agreement exactly as in [G.env_model_cons].

    [nested_env_model_cons] instantiates it at the nested step
    [nested_step g0 kn tg mt], the new-block facts being read through the
    compiled target [(tg, mt)] (B2) by the transfer of B3b. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive.
From MetaRocq.SetModel Require Import ModelNestedSourceTransfer.

Module ModelNestedEnvCons (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedSourceTransfer.ModelNestedSourceTransfer Z C.
Import L.
Set Default Goal Selector "!".

(** The facts about the new block [kn] a realized model needs. *)
Record new_ind_model {cf : checker_flags} (Σ : global_env) (g : genv) (kn : kername) : Type := {
  ni_ind : forall φ ind mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    ind.(inductive_mind) = kn ->
    ind_informative idecl ->
    consistent_instance_ext (Σ, φ) mdecl.(ind_universes) u ->
    satisfies v (global_ext_constraints (Σ, φ)) ->
    pars_fit g mdecl (subst_instance_valuation u v) args ->
    Box (g.(g_ind) ind u v args ≡ ind_sem g mdecl idecl u v args);
  ni_sub : forall φ ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    ind.(inductive_mind) = kn ->
    ind_informative idecl -> satisfies v (global_ext_constraints (Σ, φ)) ->
    x ∈ g.(g_ind) ind u v args ->
    Box (pars_fit g mdecl (subst_instance_valuation u v) args ∧
         x ∈ ind_sem g mdecl idecl u v args ∧ projs_ok idecl x);
  ni_empty : forall ind mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    ind.(inductive_mind) = kn ->
    ~ ind_informative idecl ->
    pars_fit g mdecl (subst_instance_valuation u v) args ->
    Box (g.(g_ind) ind u v args ∈ interp_sort v (subst_instance_sort u idecl.(ind_sort)));
  ni_noctors : forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    ind.(inductive_mind) = kn ->
    idecl.(ind_ctors) = [] -> x ∈ g.(g_ind) ind u v args -> Box FalseS;
  ni_ctor : forall ind k mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    ind.(inductive_mind) = kn ->
    Box (g.(g_ctor) ind k u v args ≡ ctor_sem mdecl idecl k u v args);
  ni_branch : forall ind k mdecl idecl u v pv cv, declared_inductive Σ ind mdecl idecl ->
    ind.(inductive_mind) = kn ->
    Box (g.(g_branch) ind k u v pv cv ≡ branch_sem g mdecl idecl k u v pv cv);
  ni_closed : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    ind.(inductive_mind) = kn -> ind_closed (declared_name Σ) mdecl idecl;
  ni_udecl : forall mdecl, declared_minductive Σ kn mdecl ->
    on_udecl Σ.(universes) mdecl.(ind_universes);
  ni_small : forall ind mdecl idecl k cdecl v pv,
    declared_inductive Σ ind mdecl idecl -> ind.(inductive_mind) = kn ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g v (ptel mdecl) junk pv ->
    Box (tsmall g v (lvl v idecl.(ind_sort)) (ctel cdecl) (penv g v mdecl pv));
  ni_single_ctors : forall ind mdecl idecl (s : sort) k cdecl,
    declared_inductive Σ ind mdecl idecl -> ind.(inductive_mind) = kn ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) k = Some cdecl -> k = 0;
  ni_single_args : forall ind mdecl idecl (s : sort) cdecl v pv bs,
    declared_inductive Σ ind mdecl idecl -> ind.(inductive_mind) = kn ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g v (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat g v (ctel cdecl) (penv g v mdecl pv) bs ->
    Box (all_in (fun x => x ≡ ∅) bs);
  ni_irr : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl -> ind.(inductive_mind) = kn ->
    idecl.(ind_relevance) = Irrelevant -> Sort.is_propositional idecl.(ind_sort);
  ni_proj_rec : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl -> ind.(inductive_mind) = kn ->
    idecl.(ind_projs) <> [] ->
    ∑ cdecl, (idecl.(ind_ctors) = [cdecl]) ×
      on_projections mdecl ind.(inductive_mind) ind.(inductive_ind) idecl idecl.(ind_indices) cdecl ×
      (Sort.is_propositional idecl.(ind_sort) -> forallb Sort.is_propositional (asorts cdecl.(cstr_args)));
  ni_field_prop : forall ind mdecl idecl cdecl v pv bs, declared_inductive Σ ind mdecl idecl ->
    ind.(inductive_mind) = kn ->
    idecl.(ind_projs) <> [] -> nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g v (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat g v (ctel cdecl) (penv g v mdecl pv) bs ->
    forall j, j < #|bs| -> Sort.is_propositional (nth j (asorts cdecl.(cstr_args)) Sort.type0) ->
    Box (nth j bs ∅ ≡ ∅);
  ni_rec : forall φ mdecl u v (P : nat -> list ZFSet -> ZFSet -> SProp),
    declared_minductive Σ kn mdecl -> satisfies v (global_ext_constraints (Σ, φ)) ->
    #|u| = #|abstract_instance mdecl.(ind_universes)| ->
    rec_step g kn mdecl u v P ->
    forall j a x,
      x ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := j |} u v a ->
      Box (P j a x);
  ni_recarg : forall ind mdecl idecl k cdecl q dd Δd ind' u' args' s',
    declared_inductive Σ ind mdecl idecl -> ind.(inductive_mind) = kn ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
    FixShape.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) = ind.(inductive_mind) -> u' = abstract_ind_instance mdecl;
  ni_idxcl : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl -> ind.(inductive_mind) = kn ->
    tclosed (declared_name Σ) #|mdecl.(ind_params)| (List.rev idecl.(ind_indices));
  ni_cidx : forall ind mdecl idecl k cdecl v pv bs, declared_inductive Σ ind mdecl idecl ->
    ind.(inductive_mind) = kn ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g v (ptel mdecl) junk pv ->
    tsat g v (ctel cdecl) (penv g v mdecl pv) bs ->
    Box (tsat g v (List.rev idecl.(ind_indices)) (penv g v mdecl pv) (cindices g v mdecl cdecl pv bs));
  ni_var : forall φ ind mdecl idecl vr u u' v args, declared_inductive Σ ind mdecl idecl ->
    ind.(inductive_mind) = kn ->
    mdecl.(ind_variance) = Some vr ->
    consistent_instance_ext (Σ, φ) mdecl.(ind_universes) u ->
    consistent_instance_ext (Σ, φ) mdecl.(ind_universes) u' ->
    satisfies v (global_ext_constraints (Σ, φ)) ->
    irr_agree (irrelevant_positions vr) (subst_instance_valuation u v) (subst_instance_valuation u' v) ->
    pars_fit g mdecl (subst_instance_valuation u v) args ->
    pars_fit g mdecl (subst_instance_valuation u' v) args ->
    Box (g.(g_ind) ind u v args ≡ g.(g_ind) ind u' v args)
}.

Theorem env_model_cons_ind {cf : checker_flags} univs retro kn md rest (g g' : genv) :
  fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  genv_ok g' -> genv_agree (fun c => negb (kn == c)) g' g ->
  new_ind_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro) g' kn ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl md) :: rest) retro) g'.
Proof.
  intros hfresh IH hg1 hag NI.
  set (d := InductiveDecl md).
  pose proof (rm_ok _ _ IH) as hg0.
  assert (hgf : genv_agree (declared_name (mk_global_env univs rest retro)) g g').
  { apply (genv_agree_weaken (fun c => negb (kn == c))); [|exact (genv_agree_sym _ _ _ hag)].
    intros c hc. destruct (eqb_spec kn c) as [e|]; [|reflexivity].
    exfalso. exact (declared_name_fresh univs retro kn rest c hfresh hc (eq_sym e)). }
  pose proof (fstS hag) as hcg. pose proof (fstS (sndS hag)) as hig.
  pose proof (fstS (sndS (sndS hag))) as hkg. pose proof (sndS (sndS (sndS hag))) as hbg.
  assert (hagree : forall ind m idecl v,
    declared_inductive (mk_global_env univs rest retro) ind m idecl ->
    ind_agree g v g' v m idecl).
  { intros ind m idecl v hd. exact (ind_agree_closed _ _ _ v m idecl hgf (rm_closed _ _ IH ind m idecl hd)). }
  assert (hint : forall k t γ v, wfm (declared_name (mk_global_env univs rest retro)) k t ->
    interp g' v γ t ≡ interp g v γ t).
  { intros k t γ v h. exact (sym (interp_genv _ _ v k t γ _ h hgf)). }
  constructor; [exact hg1|]. constructor.
  - intros c cb hc.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[_ e]|[hne hc']]; [discriminate|].
    destruct (rm_wfm _ _ IH c cb hc') as [h1 h2]. split.
    + exact (wfm_impl _ _ _ _ (declared_name_cons _ _ _ _ _) h1).
    + intros b hb. exact (wfm_impl _ _ _ _ (declared_name_cons _ _ _ _ _) (h2 b hb)).
  - intros φ c cb u v γ hc hcu hv. constructor.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[_ e]|[hne hc']]; [discriminate|].
    destruct (rm_type _ _ IH φ c cb u v γ hc' hcu hv) as [h].
    refine (transpS (fun X => X ∈ _) (sym (hcg c u v (neq_negb _ _ hne))) _).
    destruct (rm_wfm _ _ IH c cb hc') as [hwty _].
    refine (transpS (fun X => _ ∈ X) _ h).
    refine (trans (interp_subst_instance _ _ _ _ _ hg0) _).
    refine (trans _ (sym (interp_subst_instance _ _ _ _ _ hg1))).
    exact (sym (hint 0 _ γ _ hwty)).
  - intros c cb b u v γ hc hb. constructor.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[_ e]|[hne hc']]; [discriminate|].
    destruct (rm_body _ _ IH c cb b u v γ hc' hb) as [h].
    refine (trans (hcg c u v (neq_negb _ _ hne)) _).
    destruct (rm_wfm _ _ IH c cb hc') as [_ hwb].
    refine (trans h _).
    refine (trans (interp_subst_instance _ _ _ _ _ hg0) _).
    refine (trans _ (sym (interp_subst_instance _ _ _ _ _ hg1))).
    exact (sym (hint 0 _ γ _ (hwb b hb))).
  - intros c cb k u v hc hk. constructor.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[_ e]|[hne hc']]; [discriminate|].
    destruct (rm_quot _ _ IH c cb k u v hc' hk) as [h].
    refine (trans (hcg c u v (neq_negb _ _ hne)) _).
    destruct (rm_wfm _ _ IH c cb hc') as [hwty _].
    refine (trans h _).
    exact (sym (quot_val_ext _ _ _ _ _ (fun k t γ h => hint k t γ _ h) (wfm_prod _) _ _ hwty)).
  - intros c cb k hc hk.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[_ e]|[hne hc']]; [discriminate|].
    exact (rm_quot_ty _ _ IH c cb k hc' hk).
  - intros c cb u v hc hk. constructor.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[_ e]|[hne hc']]; [discriminate|].
    destruct (rm_quot_lift _ _ IH c cb u v hc' hk) as [h].
    destruct (rm_wfm _ _ IH c cb hc') as [hwty _].
    exact (lift_ok_ext _ _ _ _ _ (fun k t γ h => hint k t γ _ h) (wfm_prod _) _ hwty h).
  - intros φ ind m idecl u v args hd hinf hu hv hpf.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em _]|[hne hdm']].
    + exact (ni_ind _ _ _ NI φ ind m idecl u v args hd em hinf hu hv hpf).
    + constructor.
      have ha := hagree ind m idecl (subst_instance_valuation u v) (conj hdm' hn).
      refine (trans _ (ind_sem_agree _ _ _ _ _ _ _ _ _ ha)).
      refine (trans (hig ind u v args (neq_negb _ _ hne)) _).
      assert (hpf' : pars_fit g m (subst_instance_valuation u v) args).
      { destruct hpf as [hle hp]. split; [exact hle|].
        exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha)) (fun _ => eqS_refl _) hp). }
      destruct (rm_ind _ _ IH φ ind m idecl u v args (conj hdm' hn) hinf hu hv hpf') as [h]. exact h.
  - intros ind m idecl u v args x hd φ hinf hsat hx.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em _]|[hne hdm']].
    + exact (ni_sub _ _ _ NI φ ind m idecl u v args x hd em hinf hsat hx).
    + constructor.
      have ha := hagree ind m idecl (subst_instance_valuation u v) (conj hdm' hn).
      have hx' := transpS (fun X => x ∈ X) (hig ind u v args (neq_negb _ _ hne)) hx.
      destruct (rm_sub _ _ IH φ ind m idecl u v args x (conj hdm' hn) hinf hsat hx') as [[[hle hp] [h hpo]]].
      split; [split; [exact hle|]|split; [exact (transpS (fun X => x ∈ X) (ind_sem_agree _ _ _ _ _ _ _ _ _ ha) h)|exact hpo]].
      exact (tsat_agree _ _ _ _ _ _ _ _ (fstS ha) (fun _ => eqS_refl _) hp).
  - intros ind m idecl u v args hd hni hpf.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em _]|[hne hdm']].
    + exact (ni_empty _ _ _ NI ind m idecl u v args hd em hni hpf).
    + constructor.
      have ha := hagree ind m idecl (subst_instance_valuation u v) (conj hdm' hn).
      refine (transpS (fun X => X ∈ _) (sym (hig ind u v args (neq_negb _ _ hne))) _).
      assert (hpf' : pars_fit g m (subst_instance_valuation u v) args).
      { destruct hpf as [hle hp]. split; [exact hle|].
        exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha)) (fun _ => eqS_refl _) hp). }
      destruct (rm_empty _ _ IH ind m idecl u v args (conj hdm' hn) hni hpf') as [h]. exact h.
  - intros ind m idecl u v args x hd hc hx.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em _]|[hne hdm']].
    + exact (ni_noctors _ _ _ NI ind m idecl u v args x hd em hc hx).
    + have hx' := transpS (fun X => x ∈ X) (hig ind u v args (neq_negb _ _ hne)) hx.
      exact (rm_noctors _ _ IH ind m idecl u v args x (conj hdm' hn) hc hx').
  - intros ind k m idecl u v args hd.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em _]|[hne hdm']].
    + exact (ni_ctor _ _ _ NI ind k m idecl u v args hd em).
    + constructor. refine (trans (hkg ind k u v args (neq_negb _ _ hne)) _).
      destruct (rm_ctor _ _ IH ind k m idecl u v args (conj hdm' hn)) as [h]. exact h.
  - intros ind k m idecl u v pv cv hd.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em _]|[hne hdm']].
    + exact (ni_branch _ _ _ NI ind k m idecl u v pv cv hd em).
    + constructor.
      have ha := hagree ind m idecl (subst_instance_valuation u v) (conj hdm' hn).
      refine (trans _ (branch_sem_agree _ _ _ _ _ _ _ _ _ _ _ ha)).
      refine (trans (hbg ind k u v pv cv (neq_negb _ _ hne)) _).
      destruct (rm_branch _ _ IH ind k m idecl u v pv cv (conj hdm' hn)) as [h]. exact h.
  - intros ind m idecl hd.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em _]|[_ hdm']].
    + exact (ni_closed _ _ _ NI ind m idecl hd em).
    + exact (ind_closed_impl _ _ _ _ (declared_name_cons _ _ _ _ _)
               (rm_closed _ _ IH ind m idecl (conj hdm' hn))).
  - intros kn' m hdm.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em _]|[_ hdm']].
    + subst kn'. exact (ni_udecl _ _ _ NI m hdm).
    + exact (rm_udecl _ _ IH _ _ hdm').
  - intros ind m idecl k cdecl v pv hd hk hv hps hpv hf.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em _]|[hne hdm']].
    + exact (ni_small _ _ _ NI ind m idecl k cdecl v pv hd em hk hv hps hpv hf).
    + constructor.
      destruct (hagree ind m idecl v (conj hdm' hn)) as [hp hc].
      destruct (hc k cdecl hk) as [ht _].
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
      destruct (rm_small _ _ IH ind m idecl k cdecl v pv (conj hdm' hn) hk hv hps hpv hfr) as [hr].
      exact (tsmall_agree _ _ _ _ _ _ _ _ ht (penv_agree _ _ _ _ _ _ hp) hr).
  - intros ind m idecl s k cdecl hd hip hs hel hk.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em _]|[_ hdm']].
    + exact (ni_single_ctors _ _ _ NI ind m idecl s k cdecl hd em hip hs hel hk).
    + exact (rm_single_ctors _ _ IH ind m idecl s k cdecl (conj hdm' hn) hip hs hel hk).
  - intros ind m idecl s cdecl v pv bs hd hip hs hel hk hv hpv hf hbl hbs.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em _]|[hne hdm']].
    + exact (ni_single_args _ _ _ NI ind m idecl s cdecl v pv bs hd em hip hs hel hk hv hpv hf hbl hbs).
    + constructor. destruct (hagree ind m idecl v (conj hdm' hn)) as [hp hc].
      destruct (hc 0 cdecl hk) as [ht _].
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ ht)
                    (fun i => sym (penv_agree _ _ _ _ _ _ hp i)) hbs) as hbr.
      destruct (rm_single_args _ _ IH ind m idecl s cdecl v pv bs (conj hdm' hn) hip hs hel hk hv hpv hfr hbl hbr) as [h]. exact h.
  - intros ind m idecl hd hirr.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em _]|[_ hdm']].
    + exact (ni_irr _ _ _ NI ind m idecl hd em hirr).
    + exact (rm_irr _ _ IH ind m idecl (conj hdm' hn) hirr).
  - intros ind m idecl hd hne.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (inductive_mind ind == kn) eqn:hk.
    + exact (ni_proj_rec _ _ _ NI ind m idecl hd (eqb_eq _ _ hk) hne).
    + have ne : inductive_mind ind <> kn by (intros e; rw e eqb_refl in hk; discriminate).
      have hdm' : declared_minductive (mk_global_env univs rest retro) (inductive_mind ind) m.
      { destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[e _]|[_ h]];
          [contradiction|exact h]. }
      exact (rm_proj_rec _ _ IH ind m idecl (conj hdm' hn) hne).
  - intros ind m idecl cdecl v pv bs hd hne hk hv hpv hf hbl hbs j hj hjs.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em _]|[hne' hdm']].
    + exact (ni_field_prop _ _ _ NI ind m idecl cdecl v pv bs hd em hne hk hv hpv hf hbl hbs j hj hjs).
    + constructor. destruct (hagree ind m idecl v (conj hdm' hn)) as [hp hc].
      destruct (hc 0 cdecl hk) as [ht _].
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ ht)
                    (fun i => sym (penv_agree _ _ _ _ _ _ hp i)) hbs) as hbr.
      destruct (rm_field_prop _ _ IH ind m idecl cdecl v pv bs (conj hdm' hn) hne hk hv hpv hfr hbl hbr j hj hjs) as [h]. exact h.
  - intros kn' m m' h1 h2.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh h1) as [[e1 hd1]|[ne1 h1']];
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh h2) as [[e2 hd2]|[ne2 h2']].
    + rw hd1 in hd2. now injection hd2.
    + contradiction.
    + contradiction.
    + exact (rm_uniq _ _ IH _ _ _ h1' h2').
  - exact (rm_prim_free _ _ IH).
  - intros kn' m u v P hdm φ hsat hu H j a x hx.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em _]|[hne hdm']].
    + subst kn'. exact (ni_rec _ _ _ NI φ m u v P hdm hsat hu H j a x hx).
    + have hcl : forall j idecl, nth_error (ind_bodies m) j = Some idecl ->
                   ind_closed (declared_name (mk_global_env univs rest retro)) m idecl
        by (intros j' idecl hn; exact (rm_closed _ _ IH {| inductive_mind := kn'; inductive_ind := j' |} m idecl
                                         (conj hdm' hn))).
      have H' := rec_step_agree _ _ _ kn' m u v P hgf (declared_name_In _ _ _ hdm') hcl H.
      have hx' := transpS (fun X => x ∈ X) (hig {| inductive_mind := kn'; inductive_ind := j |} u v a (neq_negb _ _ hne)) hx.
      exact (rm_rec _ _ IH φ kn' m u v P hdm' hsat hu H' j a x hx').
  - intros ind m idecl k cdecl q dd Δd ind' u' args' s' hd hk hq hb hdc hm.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em _]|[_ hdm']].
    + exact (ni_recarg _ _ _ NI ind m idecl k cdecl q dd Δd ind' u' args' s' hd em hk hq hb hdc hm).
    + exact (rm_recarg _ _ IH ind m idecl k cdecl q dd Δd ind' u' args' s' (conj hdm' hn) hk hq hb hdc hm).
  - intros ind m idecl hd.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em _]|[_ hdm']].
    + exact (ni_idxcl _ _ _ NI ind m idecl hd em).
    + exact (tclosed_impl _ _ _ _ (declared_name_cons _ _ _ _ _) (rm_idxcl _ _ IH ind m idecl (conj hdm' hn))).
  - intros ind m idecl k cdecl v pv bs hd hk hv hpv hf hbs.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em _]|[hne hdm']].
    + exact (ni_cidx _ _ _ NI ind m idecl k cdecl v pv bs hd em hk hv hpv hf hbs).
    + constructor.
      destruct (hagree ind m idecl v (conj hdm' hn)) as [hp hc].
      destruct (hc k cdecl hk) as [ht hci].
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ ht)
                    (fun i => sym (penv_agree _ _ _ _ _ _ hp i)) hbs) as hbr.
      destruct (rm_cidx _ _ IH ind m idecl k cdecl v pv bs (conj hdm' hn) hk hv hpv hfr hbr) as [hr].
      have hti := tagree_tclosed _ _ _ v _ _ hgf (rm_idxcl _ _ IH ind m idecl (conj hdm' hn)).
      have hr' := tsat_agree _ _ _ _ _ _ _ _ hti (penv_agree _ _ _ _ _ _ hp) hr.
      refine (transpS (fun l => tsat _ v _ _ l) _ hr').
      unfold cindices. refine (trans (hci _) _). apply map_interp_env.
      exact (tenv_agree _ _ _ _ _ _ _ _ ht (penv_agree _ _ _ _ _ _ hp)).
  - intros φ ind m idecl vr u u' v args hd hvr hu hu' hv hirr hpf hpf'.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em _]|[hne hdm']].
    + exact (ni_var _ _ _ NI φ ind m idecl vr u u' v args hd em hvr hu hu' hv hirr hpf hpf').
    + constructor.
      refine (trans (hig ind u v args (neq_negb _ _ hne)) _).
      refine (trans _ (sym (hig ind u' v args (neq_negb _ _ hne)))).
      have ha := hagree ind m idecl (subst_instance_valuation u v) (conj hdm' hn).
      have ha' := hagree ind m idecl (subst_instance_valuation u' v) (conj hdm' hn).
      assert (hq : pars_fit g m (subst_instance_valuation u v) args).
      { destruct hpf as [hle hp]. split; [exact hle|].
        exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha)) (fun _ => eqS_refl _) hp). }
      assert (hq' : pars_fit g m (subst_instance_valuation u' v) args).
      { destruct hpf' as [hle hp]. split; [exact hle|].
        exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha')) (fun _ => eqS_refl _) hp). }
      destruct (rm_var _ _ IH φ ind m idecl vr u u' v args (conj hdm' hn) hvr hu hu' hv hirr hq hq') as [h].
      exact h.
Qed.

End ModelNestedEnvCons.
