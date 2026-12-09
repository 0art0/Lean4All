(* Distributed under the terms of the MIT license. *)
(** * Realized environment models (generic mutual layer)

    A semantic environment for source declarations need not be the old
    recursive [genv_of]. Keep its complete obligations explicit, and derive
    typing/conversion soundness for a mutual-first realization.  Run 220:
    moved here from [Nested/ModelRealizedEnvironment.v] (the record and its
    generic consequences) and [Nested/ModelNestedGenv.v] (the plain block
    step [block_step] and its instance agreement). *)
From Stdlib Require Import ssreflect Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelFixOk ModelBlocks.
Module ModelRealizedEnv (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelBlocks.ModelBlocks Z C.
Import L.
Set Default Goal Selector "!".
Record realized_env_model {cf : checker_flags} (Σ : global_env) (g : genv) : Type := {
  rm_ok : genv_ok g;
  rm_wfm : forall c cb, declared_constant Σ c cb ->
    wfm (declared_name Σ) 0 cb.(cst_type) /\
    forall b, cb.(cst_body) = Some b -> wfm (declared_name Σ) 0 b;
  rm_type : forall φ c cb u v γ,
    declared_constant Σ c cb -> consistent_instance_ext (Σ, φ) cb.(cst_universes) u ->
    satisfies v (global_ext_constraints (Σ, φ)) ->
    Box (g.(g_const) c u v ∈
         interp g v γ (subst_instance u cb.(cst_type)));
  rm_body : forall c cb b u v γ,
    declared_constant Σ c cb -> cb.(cst_body) = Some b ->
    Box (g.(g_const) c u v ≡
         interp g v γ (subst_instance u b));
  rm_quot : forall c cb k u v,
    declared_constant Σ c cb -> cb.(cst_quot) = Some k ->
    Box (g.(g_const) c u v ≡
         quot_val g (subst_instance_valuation u v) k cb.(cst_type));
  rm_quot_ty : forall c cb k, declared_constant Σ c cb -> cb.(cst_quot) = Some k ->
    cb.(cst_body) = None /\ exists q m e, cb.(cst_type) = quot_type q m e k;
  rm_quot_lift : forall c cb u v, declared_constant Σ c cb -> cb.(cst_quot) = Some QuotLift ->
    Box (lift_ok g (subst_instance_valuation u v) cb.(cst_type));
  rm_ind : forall φ ind mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl ->
    consistent_instance_ext (Σ, φ) mdecl.(ind_universes) u ->
    satisfies v (global_ext_constraints (Σ, φ)) ->
    pars_fit g mdecl (subst_instance_valuation u v) args ->
    Box (g.(g_ind) ind u v args ≡
         ind_sem g mdecl idecl u v args);
  rm_sub : forall φ ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    ind_informative idecl -> satisfies v (global_ext_constraints (Σ, φ)) ->
    x ∈ g.(g_ind) ind u v args ->
    Box (pars_fit g mdecl (subst_instance_valuation u v) args ∧
         x ∈ ind_sem g mdecl idecl u v args ∧ projs_ok idecl x);
  rm_empty : forall ind mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    ~ ind_informative idecl ->
    pars_fit g mdecl (subst_instance_valuation u v) args ->
    Box (g.(g_ind) ind u v args ∈
         interp_sort v (subst_instance_sort u idecl.(ind_sort)));
  rm_noctors : forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_ctors) = [] ->
    x ∈ g.(g_ind) ind u v args -> Box FalseS;
  rm_ctor : forall ind k mdecl idecl u v args, declared_inductive Σ ind mdecl idecl ->
    Box (g.(g_ctor) ind k u v args ≡ ctor_sem mdecl idecl k u v args);
  rm_branch : forall ind k mdecl idecl u v pv cv, declared_inductive Σ ind mdecl idecl ->
    Box (g.(g_branch) ind k u v pv cv ≡
         branch_sem g mdecl idecl k u v pv cv);
  rm_closed : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    ind_closed (declared_name Σ) mdecl idecl;
  rm_udecl : forall kn mdecl, declared_minductive Σ kn mdecl ->
    on_udecl Σ.(universes) mdecl.(ind_universes);
  rm_small : forall ind mdecl idecl k cdecl v pv,
    declared_inductive Σ ind mdecl idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g v (ptel mdecl) junk pv ->
    Box (tsmall g v (lvl v idecl.(ind_sort)) (ctel cdecl)
           (penv g v mdecl pv));
  rm_single_ctors : forall ind mdecl idecl (s : sort) k cdecl,
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) k = Some cdecl -> k = 0;
  rm_single_args : forall ind mdecl idecl (s : sort) cdecl v pv bs,
    declared_inductive Σ ind mdecl idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g v (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat g v (ctel cdecl) (penv g v mdecl pv) bs ->
    Box (all_in (fun x => x ≡ ∅) bs);
  rm_irr : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_relevance) = Irrelevant -> Sort.is_propositional idecl.(ind_sort);
  rm_proj_rec : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl -> idecl.(ind_projs) <> [] ->
    ∑ cdecl, (idecl.(ind_ctors) = [cdecl]) ×
      on_projections mdecl ind.(inductive_mind) ind.(inductive_ind) idecl idecl.(ind_indices) cdecl ×
      (Sort.is_propositional idecl.(ind_sort) -> forallb Sort.is_propositional (asorts cdecl.(cstr_args)));
  rm_field_prop : forall ind mdecl idecl cdecl v pv bs, declared_inductive Σ ind mdecl idecl ->
    idecl.(ind_projs) <> [] -> nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g v (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat g v (ctel cdecl) (penv g v mdecl pv) bs ->
    forall j, j < #|bs| -> Sort.is_propositional (nth j (asorts cdecl.(cstr_args)) Sort.type0) ->
    Box (nth j bs ∅ ≡ ∅);
  rm_uniq : forall kn m m', declared_minductive Σ kn m -> declared_minductive Σ kn m' -> m = m';
  rm_prim_free : Σ.(retroknowledge) = Retroknowledge.empty;
  rm_rec : forall φ kn mdecl u v (P : nat -> list ZFSet -> ZFSet -> SProp),
    declared_minductive Σ kn mdecl -> satisfies v (global_ext_constraints (Σ, φ)) ->
    #|u| = #|abstract_instance mdecl.(ind_universes)| ->
    rec_step g kn mdecl u v P ->
    forall j a x,
      x ∈ g.(g_ind) {| inductive_mind := kn; inductive_ind := j |} u v a ->
      Box (P j a x);
  rm_recarg : forall ind mdecl idecl k cdecl q dd Δd ind' u' args' s',
    declared_inductive Σ ind mdecl idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
    FixShape.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) = ind.(inductive_mind) -> u' = abstract_ind_instance mdecl;
  rm_idxcl : forall ind mdecl idecl, declared_inductive Σ ind mdecl idecl ->
    tclosed (declared_name Σ) #|mdecl.(ind_params)| (List.rev idecl.(ind_indices));
  rm_cidx : forall ind mdecl idecl k cdecl v pv bs, declared_inductive Σ ind mdecl idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    satisfies v (global_ext_constraints (Σ, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat g v (ptel mdecl) junk pv ->
    tsat g v (ctel cdecl) (penv g v mdecl pv) bs ->
    Box (tsat g v (List.rev idecl.(ind_indices))
           (penv g v mdecl pv) (cindices g v mdecl cdecl pv bs));
  (* The interpretation of a block ignores the levels its variance declares
     irrelevant (TO_REVIEW notes 116.4 and 118.5). *)
  rm_var : forall φ ind mdecl idecl vr u u' v args, declared_inductive Σ ind mdecl idecl ->
    mdecl.(ind_variance) = Some vr ->
    consistent_instance_ext (Σ, φ) mdecl.(ind_universes) u ->
    consistent_instance_ext (Σ, φ) mdecl.(ind_universes) u' ->
    satisfies v (global_ext_constraints (Σ, φ)) ->
    irr_agree (irrelevant_positions vr) (subst_instance_valuation u v) (subst_instance_valuation u' v) ->
    pars_fit g mdecl (subst_instance_valuation u v) args ->
    pars_fit g mdecl (subst_instance_valuation u' v) args ->
    Box (g.(g_ind) ind u v args ≡ g.(g_ind) ind u' v args)
}.

Definition ordinary_realized_environment {cf : checker_flags} Σ (modeled : env_model Σ) :
 realized_env_model Σ (genv_of Σ.(declarations)).
Proof.
 constructor.
 - apply genv_of_ok.
 - exact (em_wfm Σ modeled).
 - exact (em_type Σ modeled).
 - exact (em_body Σ modeled).
 - exact (em_quot Σ modeled).
 - exact (em_quot_ty Σ modeled).
 - exact (em_quot_lift Σ modeled).
 - exact (em_ind Σ modeled).
 - intros φ ind mdecl idecl u v args x hd hinf _ hx. exact (em_sub Σ modeled ind mdecl idecl u v args x hd hinf hx).
 - exact (em_empty Σ modeled).
 - exact (em_noctors Σ modeled).
 - exact (em_ctor Σ modeled).
 - exact (em_branch Σ modeled).
 - exact (em_closed Σ modeled).
 - exact (em_udecl Σ modeled).
 - exact (em_small Σ modeled).
 - exact (em_single_ctors Σ modeled).
 - exact (em_single_args Σ modeled).
 - exact (em_irr Σ modeled).
 - exact (em_proj_rec Σ modeled).
 - exact (em_field_prop Σ modeled).
 - exact (em_uniq Σ modeled).
 - exact (em_prim_free Σ modeled).
 - intros φ kn mdecl u v P hd _. exact (em_rec Σ modeled kn mdecl u v P hd).
 - exact (em_recarg Σ modeled).
 - exact (em_idxcl Σ modeled).
 - exact (em_cidx Σ modeled).
 - exact (em_var Σ modeled).
Defined.

Lemma realized_indices {cf : checker_flags} (Σ : global_env) (g : genv) φ (Σ0 : global_env) :
  realized_env_model Σ g -> wf Σ0 -> Σ0.(universes) = Σ.(universes) ->
  forall ind mdecl idecl u v args x, declared_inductive Σ ind mdecl idecl ->
  ind_informative idecl -> consistent_instance_ext (Σ, φ) mdecl.(ind_universes) u ->
  satisfies v (global_ext_constraints (Σ, φ)) -> x ∈ g.(g_ind) ind u v args ->
  Box (tsat g (subst_instance_valuation u v) (List.rev idecl.(ind_indices))
         (penv g (subst_instance_valuation u v) mdecl (firstn mdecl.(ind_npars) args))
         (skipn mdecl.(ind_npars) args)).
Proof.
  intros hm wf0 e ind mdecl idecl u v args x hd hinf hu hv hx. constructor.
  destruct (rm_sub _ _ hm φ ind mdecl idecl u v args x hd hinf hv hx) as [[[hle hp] [hxs _]]].
  have hv' := instance_valuation_satisfies Σ Σ0 φ _ u v wf0 e (rm_udecl _ _ hm _ _ (proj1 hd)) hu hv.
  unfold ind_sem in hxs. apply ZFincomp in hxs. destruct hxs as [_ [k [bs [_ hfit]]]].
  unfold ctor_fits in hfit. destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|destruct hfit].
  destruct hfit as [hbl [hbs hci]].
  have hnp := ic_npars _ _ _ (rm_closed _ _ hm _ _ _ hd).
  destruct (Nat.leb_spec (ind_npars mdecl) #|args|) as [hle'|]; [|destruct hle].
  have hpv : #|firstn (ind_npars mdecl) args| = context_assumptions (ind_params mdecl) by (rw length_firstn; lia).
  destruct (rm_cidx _ _ hm ind mdecl idecl k cdecl _ _ bs hd hk hv' hpv hp hbs) as [h].
  exact (transpS (fun l => tsat _ _ _ _ l) hci h).
Qed.
Lemma realized_sound_in_fix_par {cf : checker_flags} (Σ : global_env) (g : genv) φ (Σ0 : global_env) :
  realized_env_model Σ g -> wf Σ0 -> Σ0.(universes) = Σ.(universes) ->
  fix_blocks (Σ, φ) g -> sound_par (Σ, φ) g.
Proof.
  intros hm wf0 e hfb. apply (model_sound_par).
  - exact (rm_ok _ _ hm).
  - intros c cb u v γ hc hu hv. destruct (rm_type _ _ hm φ c cb u v γ hc hu hv) as [h]. exact h.
  - intros c cb b u v γ hc hb. destruct (rm_body _ _ hm c cb b u v γ hc hb) as [h]. exact h.
  - intros c cb k u v hc hk. destruct (rm_quot _ _ hm c cb k u v hc hk) as [h]. exact h.
  - intros c cb k hc hk. exact (proj2 (rm_quot_ty _ _ hm c cb k hc hk)).
  - intros c cb u v hc hk. destruct (rm_quot_lift _ _ hm c cb u v hc hk) as [h]. exact h.
  - intros ind mdecl idecl u v args hd hinf hu hv hpf.
    destruct (rm_ind _ _ hm φ ind mdecl idecl u v args hd hinf hu hv hpf) as [h]. exact h.
  - intros ind mdecl idecl u v args x hd hinf hv hx.
    destruct (rm_sub _ _ hm φ ind mdecl idecl u v args x hd hinf hv hx) as [h]. exact h.
  - intros ind mdecl idecl u v args hd hni _ _ hpf.
    destruct (rm_empty _ _ hm ind mdecl idecl u v args hd hni hpf) as [h]. exact h.
  - intros. destruct (rm_ctor _ _ hm ind k mdecl idecl u v args ltac:(assumption)) as [h]. exact h.
  - intros. destruct (rm_branch _ _ hm ind k mdecl idecl u v pv cv ltac:(assumption)) as [h]. exact h.
  - exact (rm_closed _ _ hm).
  - intros ind mdecl idecl k cdecl u v pv hd hk hu hv hps hpv hf.
    have hv' := instance_valuation_satisfies Σ Σ0 φ _ u v wf0 e (rm_udecl _ _ hm _ _ (proj1 hd)) hu hv.
    destruct (rm_small _ _ hm ind mdecl idecl k cdecl _ pv hd hk hv' hps hpv hf) as [h]. exact h.
  - exact (rm_single_ctors _ _ hm).
  - intros ind mdecl idecl s cdecl u v pv bs hd hip hs hel hk hu hv hpv hf hbl hbs.
    have hv' := instance_valuation_satisfies Σ Σ0 φ _ u v wf0 e (rm_udecl _ _ hm _ _ (proj1 hd)) hu hv.
    destruct (rm_single_args _ _ hm ind mdecl idecl s cdecl _ pv bs hd hip hs hel hk hv' hpv hf hbl hbs)
      as [h].
    exact h.
  - exact (rm_irr _ _ hm).
  - exact (rm_proj_rec _ _ hm).
  - intros ind mdecl idecl cdecl u v pv bs hd hne hk hu hv hpv hf hbl hbs j hj hjs.
    have hv' := instance_valuation_satisfies Σ Σ0 φ _ u v wf0 e (rm_udecl _ _ hm _ _ (proj1 hd)) hu hv.
    destruct (rm_field_prop _ _ hm ind mdecl idecl cdecl _ pv bs hd hne hk hv' hpv hf hbl hbs j hj hjs) as [h].
    exact h.
  - intros Γ mfix hp. have hh := hfb Γ mfix hp.
    apply (fix_ok_block (Σ, φ) _ (rm_ok _ _ hm)); [| | | | | | | |exact hp|
      intros obs bf;
      exact (block_hyps_of (Σ, φ) _ (rm_ok _ _ hm) (rm_closed _ _ hm) (rm_uniq _ _ hm) (rm_recarg _ _ hm)
               (fun ind mdecl idecl u v args x hd hinf hu hv hx =>
                  match realized_indices Σ g φ Σ0 hm wf0 e ind mdecl idecl u v args x hd hinf hu hv hx with
                  | box h => h end)
               (fun ind mdecl idecl u v args x hd hinf hv hx =>
                  match rm_sub _ _ hm φ ind mdecl idecl u v args x hd hinf hv hx with box h => fstS h end)
               (rm_idxcl _ _ hm) Γ mfix obs bf hp (hh obs bf))].
    * intros. destruct (rm_ctor _ _ hm ind k mdecl idecl u v args ltac:(assumption)) as [h]. exact h.
    * exact (rm_closed _ _ hm).
    * intros. destruct (rm_branch _ _ hm ind k mdecl idecl u v pv cv ltac:(assumption)) as [h]. exact h.
    * intros ind mdecl idecl u v args x hd hinf hv hx.
      destruct (rm_sub _ _ hm φ ind mdecl idecl u v args x hd hinf hv hx) as [[h1 [h2 _]]]. split; [exact h1|exact h2].
    * exact (rm_single_ctors _ _ hm).
    * intros ind mdecl idecl s cdecl u v pv bs hd hip hs hel hk hu hv hpv hf hbl hbs.
      have hv' := instance_valuation_satisfies Σ Σ0 φ _ u v wf0 e (rm_udecl _ _ hm _ _ (proj1 hd)) hu hv.
      destruct (rm_single_args _ _ hm ind mdecl idecl s cdecl _ pv bs hd hip hs hel hk hv' hpv hf hbl hbs)
        as [h].
      exact h.
    * exact (rm_uniq _ _ hm).
    * intros kn mdecl u v P hd _ hv hu hs j a x hx. destruct (rm_rec _ _ hm φ kn mdecl u v P hd hv hu hs j a x hx) as [h].
      exact h.
  - intros Γ0 mfix0 [_ [hcg _]]. exact (PCUICGuardCorrectProofs.structural_cofix_guard_false _ _ _ hcg).
  - exact (rm_uniq _ _ hm).
  - exact (rm_prim_free _ _ hm).
  - intros ind mdecl idecl vr u u' v args hd hvr hu hu' hv hag hpf hpf'.
    destruct (rm_var _ _ hm φ ind mdecl idecl vr u u' v args hd hvr hu hu' hv hag hpf hpf') as [h]. exact h.
Qed.

Lemma realized_sound_in_fix {cf : checker_flags} (Σ : global_env) (g : genv) φ (Σ0 : global_env) :
  realized_env_model Σ g -> wf Σ0 -> Σ0.(universes) = Σ.(universes) ->
  fix_blocks (Σ, φ) g ->
  (forall Γ t T, (Σ, φ) ⨾ Γ ⊢ t : T -> Pty (Σ, φ) g Γ t T) ×
  (forall Γ  t u A, (Σ, φ) ⨾ Γ ⊢ t ≡ u : A ->
     Pcm (Σ, φ) g Γ  t u A).
Proof.
  intros hm wf0 e hfb. exact (fst (realized_sound_in_fix_par Σ g φ Σ0 hm wf0 e hfb)).
Qed.

Theorem realized_sound_in_par {cf : checker_flags} (Σ : global_env) (g : genv) φ (Σ0 : global_env) :
 realized_env_model Σ g -> wf Σ0 -> Σ0.(universes) = Σ.(universes) -> sound_par (Σ, φ) g.
Proof.
 intros modeled wellformed universes.
 exact (realized_sound_in_fix_par Σ g φ Σ0 modeled wellformed universes
   (fix_blocks_of_checks (Σ,φ) g (kernel_fix_checks_ok Σ))).
Qed.
Theorem realized_sound_in {cf : checker_flags} (Σ : global_env) (g : genv) φ (Σ0 : global_env) :
 realized_env_model Σ g -> wf Σ0 -> Σ0.(universes) = Σ.(universes) ->
 (forall Γ t T, (Σ, φ) ⨾ Γ ⊢ t : T -> Pty (Σ, φ) g Γ t T) ×
 (forall Γ  t u A, (Σ, φ) ⨾ Γ ⊢ t ≡ u : A -> Pcm (Σ, φ) g Γ  t u A).
Proof.
 intros modeled wellformed universes.
 exact (realized_sound_in_fix Σ g φ Σ0 modeled wellformed universes
   (fix_blocks_of_checks (Σ,φ) g (kernel_fix_checks_ok Σ))).
Qed.
(** These consistency consequences require the complete semantic contract.
    They do not claim that arbitrary nested declarations already construct it. *)
Theorem realized_consistency {cf : checker_flags} (Σ : global_env_ext) g
 (modeled : realized_env_model Σ.1 g) na s t :
 wf_ext Σ -> Sort.is_propositional s = true ->
 Σ ⨾ [] ⊢ t : tProd na (Sort.super s) s (tSort s) (tRel 0) -> False.
Proof.
 destruct Σ as [base φ]. cbn in modeled |- *.
 intros [wellformed legal] propositional typed.
 destruct (realized_sound_in base g φ base modeled wellformed eq_refl) as [sound conversion].
 destruct (sound [] _ _ typed) as [_ [semantic]].
 destruct legal as [[_ [_ [v valid]]]].
 have member := semantic v (fun _ => ∅) valid ttS. cbn in member. rw propositional in member.
 assert (empty_sort : ∅ ∈ interp_sort v s).
 { rw interp_sort_prop; [exact propositional|]. apply empty_in_power. }
 have contradiction := propPi_app _ _ _ ∅ member empty_sort. cbn in contradiction.
 destruct (ZFinempty _ contradiction).
Qed.
Theorem realized_empty_inductive {cf : checker_flags} (Σ : global_env_ext) g
 (modeled : realized_env_model Σ.1 g) ind md body u args t :
 wf_ext Σ -> declared_inductive Σ.1 ind md body -> body.(ind_ctors) = [] ->
 Σ ⨾ [] ⊢ t : tInd ind u args -> False.
Proof.
 destruct Σ as [base φ]. cbn in modeled |- *.
 intros [wellformed legal] declared empty typed.
 destruct (realized_sound_in base g φ base modeled wellformed eq_refl) as [sound conversion].
 destruct (sound [] _ _ typed) as [_ [semantic]].
 destruct legal as [[_ [_ [v valid]]]].
 have member := semantic v (fun _ => ∅) valid ttS.
 destruct (rm_noctors _ _ modeled ind md body u v _ _ declared empty member) as [contradiction].
 destruct contradiction.
Qed.


(** ** The interpretation *)

(** A plain block extends [g] as in [genv_of]. *)
Definition block_step (g : genv) (kn : kername) (mdecl : mutual_inductive_body) : genv :=
  mk_genv g.(g_const) (ind_of g kn mdecl) (ctor_of g kn mdecl) (branch_of g kn mdecl).

(** ** Instance agreement *)

Lemma const_step_ok g kn cb : genv_ok g -> genv_ok (mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)).
Proof.
  intros IH. pose proof IH as IH'. destruct IH' as [hc [hi [hk hb]]].
  split; [|split; [|split]]; [|exact hi|exact hk|exact hb].
  intros c u1 u2 v1 v2 [hm hp]. unfold const_of, const_val. cbn.
  destruct (c == kn); [|now apply hc; split].
  destruct cst_body; [|destruct cst_quot; [|apply (fequal ZFchoice)]].
  2: { apply (quot_val_ext _ _ _ _ (fun _ _ => true)); [|easy|reflexivity].
       intros k t γ _. apply interp_agree; [exact IH|]; split; [exact hm|exact hp]. }
  all: apply interp_agree; [exact IH|]; split; [exact hm|exact hp].
Qed.

Lemma block_step_ok g kn mdecl : genv_ok g -> genv_ok (block_step g kn mdecl).
Proof.
  intros IH. have hbase := block_base_ok _ kn mdecl IH.
  pose proof hbase as hbase'. destruct hbase' as [hc [_ [hk hb]]].
  pose proof IH as IH'. destruct IH' as [hc0 [hi _]].
  split; [exact hc0|split; [|split; [exact hk|exact hb]]].
  intros ind u1 u2 v1 v2 args hu. cbn. unfold ind_of.
  destruct (inductive_mind ind == kn); [|now apply hi].
  destruct block_noocc.
  + destruct nth_error; [|reflexivity]. apply comp_ext.
    * apply ind_sem_agree, ind_agree_vagree; [exact IH|]. exact (vagree_inst _ _ _ _ hu).
    * intros x [h1 h2]. split; [exact (pars_fit_vagree _ _ _ _ _ IH (vagree_inst _ _ _ _ hu) h1)|exact h2].
    * intros x [h1 h2]. split; [|exact h2].
      exact (pars_fit_vagree _ _ _ _ _ IH (vagree_sym _ _ (vagree_inst _ _ _ _ hu)) h1).
  + exact (fib_vagree mdecl _ _ _ _ args (block_lfp_inv _ kn mdecl) (vagree_inst _ _ _ _ hu)).
Qed.

End ModelRealizedEnv.
