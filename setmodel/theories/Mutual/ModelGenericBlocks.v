(* Distributed under the terms of the MIT license. *)
(** * M6 (B1): the plain-block extension proofs over an arbitrary global
      interpretation

    [env_model_cons], Section Rec, [block_ok] and [block_ok_of] of
    ModelGlobal.v / ModelRelBlock.v / ModelBlocks.v state the extension of a
    modelled environment by one declaration for the canonical interpretation
    [genv_of].  This file restates them, copied and generalised, for an
    arbitrary interpretation [g] of the declarations before the new one:
    the extended interpretation is [step_of g kn d] (the constant step, or
    [block_step g kn mdecl]), and the premise and conclusion are
    [realized_env_model] instead of [env_model].  Instantiating [g :=
    genv_of rest] gives back the originals, which are left unchanged.

    Everything lives in the submodule [G], so the copied names shadow the
    originals only there. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICWeakeningEnv PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.SafeChecker.GuardChecker Require PCUICFixShapeInst.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySyntax.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelPCUICLemmas ModelInterp ModelSound ModelRecursive
  ModelW ModelRel ModelFix ModelFixOk ModelFixSol ModelFixType ModelQuot ModelGlobal ModelRelBlock ModelAxioms
  ModelBlocks ConsistencySpec SupportedSpec SupportedPositivity ModelRealizedEnv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICNestedPositivity.

Set Default Goal Selector "!".

Module ModelGenericBlocks (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelRealizedEnv.ModelRealizedEnv Z C.
Import L.

Module G.

(** The interpretation of one more declaration over [g]. *)
Definition step_of (g : genv) (kn : kername) (d : global_decl) : genv :=
  match d with
  | ConstantDecl cb => mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)
  | InductiveDecl mdecl => block_step g kn mdecl
  end.

Lemma step_ok g kn d : genv_ok g -> genv_ok (step_of g kn d).
Proof. destruct d; cbn; [apply const_step_ok|apply block_step_ok]. Qed.

Lemma block_step_rec g kn mdecl :
  block_noocc kn mdecl = false ->
  block_step g kn mdecl = gV (block_base g kn mdecl) kn mdecl (block_lfp (block_base g kn mdecl) kn mdecl).
Proof. intros h. unfold block_step, ind_of, gV, block_base. now rw h. Qed.

Lemma step_fresh g kn d c u v :
  c <> kn -> (step_of g kn d).(g_const) c u v = g.(g_const) c u v.
Proof.
  intros hc. destruct d; cbn; [|reflexivity].
  unfold const_of. destruct (eqb_spec c kn); [contradiction|reflexivity].
Qed.

Lemma step_head g kn cb u v :
  (step_of g kn (ConstantDecl cb)).(g_const) kn u v = const_val g (subst_instance_valuation u v) cb.
Proof. cbn. unfold const_of. now rw eqb_refl. Qed.

Lemma genv_agree_fresh {g : genv} univs retro kn d rest :
  fresh_global kn rest ->
  genv_agree (declared_name (mk_global_env univs rest retro)) (step_of g kn d) g.
Proof.
  intros hfresh.
  have fr : forall c, declared_name (mk_global_env univs rest retro) c -> (c == kn) = false.
  { intros c hc. destruct (eqb_spec c kn) as [e|]; [|reflexivity].
    exfalso. exact (declared_name_fresh univs retro kn rest c hfresh hc e). }
  destruct d as [cb|mdecl]; (split; [|split; [|split]]); cbn; try (intros; reflexivity).
  - intros c u v hc. unfold const_of. now rw (fr c hc).
  - intros ind u v args hc. unfold ind_of. now rw (fr _ hc).
  - intros ind k u v args hc. unfold ctor_of. now rw (fr _ hc).
  - intros ind k u v pv cv hc. unfold branch_of. now rw (fr _ hc).
Qed.

Lemma genv_agree_other {g : genv} kn d (rest : global_declarations) :
  genv_agree (fun c => negb (kn == c)) (step_of g kn d) g.
Proof.
  have fr : forall c, negb (kn == c) -> (c == kn) = false.
  { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
  destruct d as [cb|mdecl]; (split; [|split; [|split]]); cbn; try (intros; reflexivity).
  - intros c u v hc. unfold const_of. now rw (fr c hc).
  - intros ind u v args hc. unfold ind_of. now rw (fr _ hc).
  - intros ind k u v args hc. unfold ctor_of. now rw (fr _ hc).
  - intros ind k u v pv cv hc. unfold branch_of. now rw (fr _ hc).
Qed.

Lemma interp_genv_fresh {g : genv} univs retro kn d rest v γ k t :
  fresh_global kn rest ->
  wfm (declared_name (mk_global_env univs rest retro)) k t ->
  interp (step_of g kn d) v γ t ≡ interp g v γ t.
Proof.
  intros hfresh ht. exact (interp_genv _ _ _ k _ _ _ ht (genv_agree_fresh univs retro kn d rest hfresh)).
Qed.

Section Gen.
Context {g : genv}.

(** What an inductive block, checked against the environment [Σr] before
    it, provides: its terms are in scope, its constructors' arguments are
    small when the type is not a proposition, its eliminations are those of
    a singleton when it is, its relevance is that of a proposition when it
    is irrelevant, and the types of its recursive arguments have domains and
    indices that do not mention it and conclude at its own instance. *)
Record block_ok {cf : checker_flags} (Σr : global_env) (g : genv) (kn : kername)
    (mdecl : mutual_inductive_body) : Type := {
  bo_udecl : on_udecl Σr.(universes) mdecl.(ind_universes);
  bo_params : tclosed (declared_name Σr) 0 (List.rev mdecl.(ind_params));
  bo_closed : forall i idecl, nth_error mdecl.(ind_bodies) i = Some idecl ->
    ind_closed (fun c => (kn == c) || declared_name Σr c) mdecl idecl;
  bo_small : forall i idecl k cdecl v pv, nth_error mdecl.(ind_bodies) i = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (block_step g kn mdecl) v (ptel mdecl) junk pv ->
    Box (tsmall (block_step g kn mdecl) v (lvl v idecl.(ind_sort)) (ctel cdecl)
           (penv (block_step g kn mdecl) v mdecl pv));
  bo_single_ctors : forall i idecl (s : sort) k cdecl, nth_error mdecl.(ind_bodies) i = Some idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) k = Some cdecl -> k = 0;
  bo_single_args : forall i idecl (s : sort) cdecl v pv bs,
    nth_error mdecl.(ind_bodies) i = Some idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (block_step g kn mdecl) v (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat (block_step g kn mdecl) v (ctel cdecl) (penv (block_step g kn mdecl) v mdecl pv) bs ->
    Box (all_in (fun x => x ≡ ∅) bs);
  bo_irr : forall i idecl, nth_error mdecl.(ind_bodies) i = Some idecl ->
    idecl.(ind_relevance) = Irrelevant -> Sort.is_propositional idecl.(ind_sort);
  bo_pos : forall i idecl k cdecl, nth_error mdecl.(ind_bodies) i = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    postel kn mdecl i (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl i cdecl);
  bo_proj_rec : forall i idecl, nth_error mdecl.(ind_bodies) i = Some idecl -> idecl.(ind_projs) <> [] ->
    ∑ cdecl, (idecl.(ind_ctors) = [cdecl]) ×
      on_projections mdecl kn i idecl idecl.(ind_indices) cdecl ×
      (Sort.is_propositional idecl.(ind_sort) -> forallb Sort.is_propositional (asorts cdecl.(cstr_args)));
  bo_field_prop : forall i idecl cdecl v pv bs, nth_error mdecl.(ind_bodies) i = Some idecl ->
    idecl.(ind_projs) <> [] -> nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (block_step g kn mdecl) v (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat (block_step g kn mdecl) v (ctel cdecl) (penv (block_step g kn mdecl) v mdecl pv) bs ->
    forall j, j < #|bs| -> Sort.is_propositional (nth j (asorts cdecl.(cstr_args)) Sort.type0) ->
    Box (nth j bs ∅ ≡ ∅);
  bo_recarg : forall i idecl k cdecl q dd Δd ind' u' args' s',
    nth_error mdecl.(ind_bodies) i = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
    FixShape.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) = kn ->
    dom_noocc kn dd.(decl_type) /\ u' = abstract_ind_instance mdecl /\ forallb (no_ind_occ kn) args';
  bo_idxcl : forall i idecl, nth_error mdecl.(ind_bodies) i = Some idecl ->
    tclosed (declared_name Σr) #|mdecl.(ind_params)| (List.rev idecl.(ind_indices));
  bo_cidx : forall i idecl k cdecl v pv bs, nth_error mdecl.(ind_bodies) i = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (block_step g kn mdecl) v (ptel mdecl) junk pv ->
    tsat (block_step g kn mdecl) v (ctel cdecl) (penv (block_step g kn mdecl) v mdecl pv) bs ->
    Box (tsat (block_step g kn mdecl) v (List.rev idecl.(ind_indices)) (penv (block_step g kn mdecl) v mdecl pv)
           (cindices (block_step g kn mdecl) v mdecl cdecl pv bs));
  (** A block with a variance denotes one set at two instances that differ
      at its irrelevant levels only, where the parameters fit at both. *)
  bo_var : forall vr i idecl u u' v v' args, mdecl.(ind_variance) = Some vr ->
    nth_error mdecl.(ind_bodies) i = Some idecl ->
    satisfies (subst_instance_valuation u v) (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
    satisfies (subst_instance_valuation u' v') (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
    irr_agree (irrelevant_positions vr) (subst_instance_valuation u v) (subst_instance_valuation u' v') ->
    pars_fit (block_step g kn mdecl) mdecl (subst_instance_valuation u v) args ->
    pars_fit (block_step g kn mdecl) mdecl (subst_instance_valuation u' v') args ->
    Box ((block_step g kn mdecl).(g_ind) (mkInd kn i) u v args ≡ (block_step g kn mdecl).(g_ind) (mkInd kn i) u' v' args)
}.

(** What a declaration, checked against the environment before it, provides:
    a constant's value inhabits its type (for an axiom, the type contains
    the element [ZFchoice] chooses), an inductive block is supported and
    satisfies [block_ok]. *)
Definition decl_ok {cf : checker_flags} (Σr : global_env) (g : genv) (kn : kername) (d : global_decl) : Type :=
  match d with
  | ConstantDecl cb =>
    on_udecl Σr.(universes) cb.(cst_universes) ×
    wfm (declared_name Σr) 0 cb.(cst_type) ×
    (forall b, cb.(cst_body) = Some b -> wfm (declared_name Σr) 0 b) ×
    (forall k, cb.(cst_quot) = Some k -> cb.(cst_body) = None /\ exists q m e, cb.(cst_type) = quot_type q m e k) ×
    Box (cb.(cst_quot) = Some QuotLift -> forall u v, lift_ok (g) (subst_instance_valuation u v) cb.(cst_type)) ×
    Box (forall v, satisfies v (global_ext_constraints (Σr, cst_universes cb)) ->
           const_val (g) v cb ∈ interp (g) v (fun _ => ∅) cb.(cst_type))
  | InductiveDecl mdecl => supported_decl kn mdecl × block_ok Σr g kn mdecl
  end.


(** The block's own global interpretation agrees with the one before it on
    the declarations before it. *)
Lemma gV_agree_rest univs retro kn m rest R :
  fresh_global kn rest ->
  genv_agree (declared_name (mk_global_env univs rest retro))
    (gV (block_base (g) kn m) kn m R) (g).
Proof.
  intros hfresh.
  have fr : forall c, declared_name (mk_global_env univs rest retro) c -> (c == kn) = false.
  { intros c hc. destruct (eqb_spec c kn) as [e|]; [|reflexivity].
    exfalso. exact (declared_name_fresh univs retro kn rest c hfresh hc e). }
  split; [|split; [|split]]; cbn; try (intros; reflexivity).
  - intros ind u v args hc. now rw (fr _ hc).
  - intros ind k u v args hc. unfold ctor_of. now rw (fr _ hc).
  - intros ind k u v pv cv hc. unfold branch_of. now rw (fr _ hc).
Qed.

(** The fields that are proofs of a value of a record hold the one proof,
    where the universe constraints hold. *)
Lemma block_projs_ok {cf : checker_flags} univs retro kn m rest
    (bo : block_ok (mk_global_env univs rest retro) g kn m) idecl i w args x :
  nth_error m.(ind_bodies) i = Some idecl ->
  satisfies w (global_ext_constraints (mk_global_env univs rest retro, m.(ind_universes))) ->
  pars_fit (block_step g kn m) m w args ->
  x ∈ ind_sem_v (block_step g kn m) m idecl w args ->
  projs_ok idecl x.
Proof.
  intros hn hw [hle hp] hx. unfold projs_ok.
  destruct (Sort.is_propositional (ind_sort idecl)) eqn:hip; [exact ttS|].
  intros j pdecl hj hps.
  have hne : idecl.(ind_projs) <> [] by (intros e; rw e in hj; destruct j; discriminate).
  destruct (bo_proj_rec _ _ _ _ bo i idecl hn hne) as [cdecl [hcs [hop _]]].
  destruct (proj_sort_eq {| inductive_mind := kn; inductive_ind := i |} _ _ _ _ _ hop hj) as [hjl hsj].
  have hnp := ic_npars _ _ _ (bo_closed _ _ _ _ bo i idecl hn).
  destruct (Nat.leb_spec m.(ind_npars) #|args|) as [hle'|]; [|destruct hle].
  apply in_ind_sem_v in hx. destruct hx as [k [bs [ex hfit]]].
  unfold ctor_fits in hfit. rw hcs in hfit. destruct k as [|k]; [|destruct k; destruct hfit].
  cbn in hfit. destruct hfit as [hbl [hbs _]]. apply (eqS_nat_elim _ _ _ hbl). intros hbl'.
  have hpv : #|firstn m.(ind_npars) args| = context_assumptions m.(ind_params) by (rw length_firstn; lia).
  destruct (bo_field_prop _ _ _ _ bo i idecl cdecl w _ bs hn hne (f_equal (fun l => nth_error l 0) hcs)
              hw hpv hp hbl' hbs j ltac:(lia) ltac:(now rw -hsj)) as [h].
  refine (trans (fequal (fun y => dnth j (psnd y)) ex) _).
  exact (trans (proj_dnth idecl j bs hip ltac:(lia)) h).
Qed.

Section Rec.
  Context {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
    (kn : kername) (m : mutual_inductive_body) (rest : global_declarations).
  Context (hfresh : fresh_global kn rest).
  Context (bo : block_ok (mk_global_env univs rest retro) g kn m).
  Context (hno : block_noocc kn m = false).
  Context (gok : genv_ok g).

  Abbreviation g0 := (block_base (g) kn m).
  Abbreviation L := (block_lfp g0 kn m).

  Lemma rec_hpar R R' w : tagree (gV g0 kn m R) w (gV g0 kn m R') w (ptel m).
  Proof.
    apply (tagree_tclosed (declared_name (mk_global_env univs rest retro)) _ _ w 0).
    - exact (genv_agree_trans _ _ _ _ (gV_agree_rest univs retro kn m rest R hfresh)
               (genv_agree_sym _ _ _ (gV_agree_rest univs retro kn m rest R' hfresh))).
    - exact (bo_params _ _ _ _ bo).
  Qed.

  Lemma rec_npars i idecl : nth_error m.(ind_bodies) i = Some idecl ->
    m.(ind_npars) = context_assumptions m.(ind_params).
  Proof. intros hn. exact (ic_npars _ _ _ (bo_closed _ _ _ _ bo i idecl hn)). Qed.

  Lemma rec_ind_eq ind idecl u v args :
    satisfies (subst_instance_valuation u v)
      (global_ext_constraints (mk_global_env univs rest retro, m.(ind_universes))) ->
    ind_sem_v (block_step g kn m) m idecl (subst_instance_valuation u v) args ⊂
      bbnd m (subst_instance_valuation u v) (inductive_ind ind) ->
    inductive_mind ind = kn ->
    nth_error m.(ind_bodies) (inductive_ind ind) = Some idecl ->
    pars_fit (block_step g kn m) m (subst_instance_valuation u v) args ∨
      exS ZFSet (fun x => x ∈ (block_step g kn m).(g_ind) ind u v args) ->
    (block_step g kn m).(g_ind) ind u v args ≡
    ind_sem (block_step g kn m) m idecl u v args.
  Proof.
    intros hw hb em hn hpre.
    assert (hpo : forall x,
      pars_fit (block_step g kn m) m (subst_instance_valuation u v) args ->
      x ∈ ind_sem_v (block_step g kn m) m idecl (subst_instance_valuation u v) args ->
      projs_ok idecl x).
    { intros x hf hx. exact (block_projs_ok univs retro kn m rest bo idecl _ _ args x hn hw hf hx). }
    rw (block_step_rec g kn m hno) in hpre hb hpo |- *.
    rw ind_sem_v_eq. cbn [g_ind gV] in hpre |- *. rw em eqb_refl in hpre |- *.
    set (w := subst_instance_valuation u v) in *.
    have hg0 := block_base_ok (g) kn m gok.
    have hnp := rec_npars _ _ hn.
    have hpos := bo_pos _ _ _ _ bo.
    assert (hfit : (if m.(ind_npars) <=? #|args| then TrueS else FalseS) ∧
                   tsat (gV g0 kn m L) w (ptel m) junk (firstn m.(ind_npars) args)).
    { destruct hpre as [[hle hp]|[x hx]]; [split; [exact hle|exact hp]|].
      destruct (fib_lfp_params g0 kn m hg0 hnp rec_hpar hpos w _ idecl args x hn hx) as [h1 [h2 _]].
      split; [exact h1|exact h2]. }
    destruct hfit as [hle hp].
    destruct (Nat.leb_spec m.(ind_npars) #|args|) as [hle'|]; [|destruct hle].
    apply (fib_lfp g0 kn m hg0 hnp rec_hpar hpos w _ idecl args hn hle' hp); [exact hb|].
    intros x hx. apply hpo; [split; [|exact hp]|exact hx].
    destruct (Nat.leb_spec m.(ind_npars) #|args|); [exact ttS|lia].
  Qed.

  (** A relevant type of the block is bounded by its universe, where the
      universe constraints hold and its parameters fit. *)
  Lemma rel_ind_bound idecl j w args :
    nth_error m.(ind_bodies) j = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false ->
    satisfies w (global_ext_constraints (mk_global_env univs rest retro, m.(ind_universes))) ->
    pars_fit (block_step g kn m) m w args ->
    ind_sem_v (block_step g kn m) m idecl w args ⊂ bbnd m w j.
  Proof.
    intros hn hrel hw [hle hp] x hx. unfold bbnd. rw hn hrel.
    apply ZFincomp in hx. destruct hx as [hx _]. refine (ZFuniv_trans _ _ _ hx _).
    have hnp := rec_npars _ _ hn.
    destruct (Nat.leb_spec m.(ind_npars) #|args|) as [hle'|]; [|destruct hle].
    have hpv : #|firstn m.(ind_npars) args| = context_assumptions m.(ind_params)
      by (rw length_firstn; lia).
    unfold ind_carrier. rw hrel.
    apply union_list_in_univ. apply all_in_mapi_rec. intros k cdecl hk. cbn.
    destruct (bo_small _ _ _ _ bo j idecl k cdecl w _ hn hk hw hrel hpv hp) as [hs].
    have ht := tset_in_univ _ _ _ _ _ hs.
    apply repl_in_univ; [exact ht|].
    intros e he. apply setMkPair_sorting; [apply tag_in_univ|].
    exact (ZFuniv_trans _ _ _ he ht).
  Qed.

  Lemma rec_sub ind idecl u v args x :
    inductive_mind ind = kn -> nth_error m.(ind_bodies) (inductive_ind ind) = Some idecl ->
    x ∈ (block_step g kn m).(g_ind) ind u v args ->
    pars_fit (block_step g kn m) m (subst_instance_valuation u v) args ∧
    x ∈ ind_sem (block_step g kn m) m idecl u v args ∧ projs_ok idecl x.
  Proof.
    intros em hn hx. rw (block_step_rec g kn m hno) in hx |- *.
    rw ind_sem_v_eq. cbn [g_ind gV] in hx. rw em eqb_refl in hx.
    have hg0 := block_base_ok (g) kn m gok.
    destruct (fib_lfp_params g0 kn m hg0 (rec_npars _ _ hn) rec_hpar (bo_pos _ _ _ _ bo)
                _ _ idecl args x hn hx) as [h1 [h2 [h3 h4]]].
    split; [split; [exact h1|exact h2]|split; [exact h3|exact h4]].
  Qed.

  (** Induction on the values of the block, along its least fixed point:
      the family of the values of the least fixed point of which [P] holds
      at the valuation of the instance is closed under the block's
      operator.  A recursive argument of a constructor whose arguments
      fit in that family, read at a tuple of its domains, is in the
      family at the block's own instance, which agrees with the valuation
      of the instance when the instance has the right length. *)
  Lemma rec_ind
    (hlets : forall i idecl, nth_error m.(ind_bodies) i = Some idecl ->
       Forall (fun cdecl => Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true)
                              cdecl.(cstr_args)) idecl.(ind_ctors))
    u v P j a x :
    #|u| = #|abstract_instance m.(ind_universes)| ->
    rec_step (block_step g kn m) kn m u v P ->
    x ∈ (block_step g kn m).(g_ind)
          {| inductive_mind := kn; inductive_ind := j |} u v a ->
    P j a x.
  Proof.
    intros hu H hx. rw (block_step_rec g kn m hno) in H hx.
    cbn [g_ind gV inductive_mind inductive_ind] in hx. rw eqb_refl in hx.
    apply ZFincomp in hx. destruct hx as [_ hx].
    have hg0 := block_base_ok (g) kn m gok.
    have hpos := bo_pos _ _ _ _ bo.
    destruct (nth_error m.(ind_bodies) 0) as [idecl0|] eqn:hn0.
    2:{ assert (hnil : m.(ind_bodies) = []) by (destruct (ind_bodies m); [reflexivity|discriminate]).
        assert (hf : vfam_le (blockΨ g0 kn m (fun _ _ _ _ => FalseS)) (fun _ _ _ _ => FalseS)).
        { intros w1 j1 a1 x1. unfold blockΨ. rw hnil. destruct j1; intros h; exact h. }
        destruct (block_lfp_least g0 kn m (fun _ _ _ _ => FalseS) (fun _ _ _ _ _ _ h => h) hf _ _ _ _ hx). }
    have hnp := rec_npars _ _ hn0.
    set (w := subst_instance_valuation u v) in *.
    pose (R := fun w1 j1 a1 x1 => L w1 j1 a1 x1 ∧ (vagree w1 w -> P j1 a1 x1)).
    assert (hRi : vfam_inv R).
    { intros w1 w2 h12 j1 a1 x1 [h1 h2]. split; [exact (block_lfp_inv _ _ _ w1 w2 h12 j1 a1 x1 h1)|].
      intros h2w. apply h2. exact (vagree_trans'' _ _ _ h12 h2w). }
    assert (hRl : vfam_le R L) by (intros w1 j1 a1 x1 h; exact (fstS h)).
    assert (hRc : vfam_le (blockΨ g0 kn m R) R).
    { intros w1 j1 a1 x1 h. split.
      - apply (block_lfp_closed g0 kn m hnp rec_hpar hpos).
        exact (blockΨ_mono g0 kn m hnp rec_hpar hpos R _ hRl w1 j1 a1 x1 h).
      - intros hw. have h1 := blockΨ_inv g0 kn m hg0 R hRi w1 w hw j1 a1 x1 h.
        unfold blockΨ in h1. destruct (nth_error (ind_bodies m) j1) as [idecl|] eqn:hn; [|destruct h1].
        destruct h1 as [hle [hp [hxs _]]].
        apply in_ind_sem_v in hxs. destruct hxs as [k [bs [ex hfit]]].
        destruct (Nat.leb_spec m.(ind_npars) #|a1|) as [hle'|]; [|destruct hle].
        have hpv : #|firstn (ind_npars m) a1| = ind_npars m by (rw length_firstn; lia).
        have hfitL := ctor_fits_vmono g0 kn m hnp hpos R L w j1 idecl _ _ k bs hRl hn hpv hp hfit.
        have hpL := tsat_agree _ _ _ _ _ _ _ _ (rec_hpar R L w) (fun _ => eqS_refl _) hp.
        unfold ctor_fits in hfit. destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|destruct hfit].
        destruct hfit as [_ [hts _]].
        assert (hl : Forall (fun d => option_default
                       (fun b => Box (forall E, interp (gV g0 kn m R) w E b ≡ interp (gV g0 kn m L) w E b))
                       d.(decl_body) True) (ctel cdecl)).
        { have hl := hlets _ _ hn. eapply Forall_forall in hl; [|exact (nth_error_In _ _ hk)].
          unfold ctel. apply Forall_rev. eapply Forall_impl; [exact hl|]. intros dd hdd.
          destruct (decl_body dd) as [b|] eqn:eb; [|exact I]. cbn. rw eb in hdd. cbn in hdd.
          constructor. intros E.
          exact (interp_genv_noocc (gV g0 kn m R) (gV g0 kn m L) _ b E kn (fun c u v => eqS_refl _) (gV_agree g0 kn m R L) hdd). }
        pose proof (tenv_lets _ _ _ _ _ _ bs hl (penv_agree _ _ _ _ _ (firstn (ind_npars m) a1) (rec_hpar R L w))) as hE.
        have hP := H j1 idecl k cdecl _ _ bs hn hk hpv hpL hfitL.
        rw firstn_skipn in hP. refine (transpS (fun y => P j1 a1 y) (sym ex) (hP _)).
        intros q dd Δd ind' u' args' s' hq hb hd hm e he _.
        destruct (bo_recarg _ _ _ _ bo _ _ _ _ _ _ _ _ _ _ _ hn hk hq hb hd hm) as [hdom [-> hargs]].
        have hql := nth_error_Some_length hq.
        assert (hq' : nth_error (ctel cdecl) (#|cstr_args cdecl| - S q) = Some dd).
        { unfold ctel. rw -nth_error_rev; [exact hql|exact hq]. }
        have hmem := tsat_nth _ _ _ _ _ _ _ hts hq' hb.
        have hlen : #|ctel cdecl| = #|cstr_args cdecl| by (unfold ctel; now rw List.length_rev).
        have e1 : #|cstr_args cdecl| - S (#|cstr_args cdecl| - S q) = q by lia.
        have e2 : #|cstr_args cdecl| - (#|cstr_args cdecl| - S q) = S q by lia.
        rw hlen e1 e2 in hmem.
        pose proof (dsetp_noocc (gV g0 kn m L) (gV g0 kn m R) w kn #|Δd| dd.(decl_type) _ _
                      (fun c u v => eqS_refl _) (gV_agree g0 kn m L R) hdom (fun i => sym (hE (S q + i))))
          as hds.
        have hres := uncn_in_p _ _ _ _ _ _ _ hmem (transpS (fun X => e ∈ X) hds he).
        rw (decompose_prods_concl_interp _ _ _ _ _ _ _ _ hd) in hres.
        cbn [interp g_ind gV] in hres. rw hm eqb_refl in hres.
        apply ZFincomp in hres. destruct hres as [_ hres].
        have hR := hRi _ _ (vagree_abstract m u v hu) _ _ _ hres.
        pose proof (trans (map_interp_noocc (gV g0 kn m R) (gV g0 kn m L) _ _ _ _ (fun c u v => eqS_refl _) (gV_agree g0 kn m R L) hargs)
                      (map_interp_env (gV g0 kn m L) w _ _ args' (tenvn_ext #|Δd| _ _ e (fun i => hE (S q + i)))))
          as eargs.
        pose proof (fequal (fun f => uncn #|Δd| dd.(decl_type) f e) (hE q)) as eunc.
        exact (transp2S (fun l y => P _ l y) eargs eunc (sndS hR (vagree_refl' w))). }
    exact (sndS (block_lfp_least g0 kn m R hRi hRc w j a x hx) (vagree_refl' w)).
  Qed.

  Lemma rec_noctors ind idecl u v args x :
    inductive_mind ind = kn -> nth_error m.(ind_bodies) (inductive_ind ind) = Some idecl ->
    idecl.(ind_ctors) = [] ->
    x ∈ (block_step g kn m).(g_ind) ind u v args -> FalseS.
  Proof.
    intros em hn hc hx. rw (block_step_rec g kn m hno) in hx. cbn [g_ind gV] in hx. rw em eqb_refl in hx.
    have hg0 := block_base_ok (g) kn m gok.
    destruct (fib_lfp_params g0 kn m hg0 (rec_npars _ _ hn) rec_hpar (bo_pos _ _ _ _ bo) _ _ idecl args x hn hx)
      as [_ [_ [h _]]].
    apply in_ind_sem_v in h. destruct h as [k [bs [_ hf]]].
    unfold ctor_fits in hf. rw hc in hf. destruct k; destruct hf.
  Qed.
End Rec.

(** Extending a modelled environment by a declaration that checks against it. *)
Theorem env_model_cons {cf : checker_flags} univs retro kn d rest (Σ0 : global_env) :
  wf Σ0 -> Σ0.(universes) = univs -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  decl_ok (mk_global_env univs rest retro) g kn d ->
  realized_env_model (mk_global_env univs ((kn, d) :: rest) retro) (step_of g kn d).
Proof.
  intros wf0 e0 hfresh IH hdecl.
  pose proof (rm_ok _ _ IH) as hg0. pose proof (step_ok g kn d hg0) as hg1.
  pose proof (genv_agree_sym _ _ _ (genv_agree_fresh (g:=g) univs retro kn d rest hfresh)) as hgf.
  pose proof (genv_agree_sym _ _ _ (genv_agree_other (g:=g) kn d rest)) as hgo.
  assert (hagree : forall ind m idecl v,
    declared_inductive (mk_global_env univs ((kn, d) :: rest) retro) ind m idecl ->
    (ind.(inductive_mind) = kn -> block_noocc kn m = true) ->
    ind_agree (g) v (step_of g kn d) v m idecl).
  { intros ind m idecl v [hdm hn] hno.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[_ hdm']].
    - destruct hdecl as [_ bo].
      apply (ind_agree_noocc (declared_name (mk_global_env univs rest retro)) _ _ v kn m idecl hgf
               (bo_params _ _ _ _ bo) (fun c u v => eqS_refl _) hgo).
      exact (block_noocc_ctors _ _ _ _ (hno em) hn).
    - exact (ind_agree_closed _ _ _ v m idecl hgf (rm_closed _ _ IH ind m idecl (conj hdm' hn))). }
  constructor.
  - exact hg1.
  - intros c cb hc.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct hdecl as [_ [hwty [hwb _]]].
      split; [exact (wfm_impl _ _ _ _ (declared_name_cons _ _ _ _ _) hwty)|].
      intros b e. exact (wfm_impl _ _ _ _ (declared_name_cons _ _ _ _ _) (hwb b e)).
    + destruct (rm_wfm _ _ IH c cb hc') as [h1 h2]. split.
      * exact (wfm_impl _ _ _ _ (declared_name_cons _ _ _ _ _) h1).
      * intros b hb. exact (wfm_impl _ _ _ _ (declared_name_cons _ _ _ _ _) (h2 b hb)).
  - intros φ c cb u v γ hc hcu hv. constructor.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct hdecl as [hud [hwty [_ [_ [_ [hsem]]]]]].
      rw step_head.
      have hv' := instance_valuation_satisfies (mk_global_env univs ((kn, ConstantDecl cb) :: rest) retro)
                    Σ0 φ (cst_universes cb) u v wf0 e0 hud hcu hv.
      refine (transpS (fun X => _ ∈ X) _ (hsem _ hv')).
      refine (trans _ (sym (interp_subst_instance _ _ _ _ _ hg1))).
      refine (trans _ (sym (interp_genv_fresh (g:=g) univs retro kn _ rest _ γ 0 _ hfresh hwty))).
      apply (interp_closed _ _ 0 _ _ _ _ hwty). intros n hn. lia.
    + destruct (rm_type _ _ IH φ c cb u v γ hc' hcu hv) as [h].
      rw step_fresh; [exact hne|].
      destruct (rm_wfm _ _ IH c cb hc') as [hwty _].
      refine (transpS (fun X => _ ∈ X) _ h).
      refine (trans (interp_subst_instance _ _ _ _ _ hg0) _).
      refine (trans _ (sym (interp_subst_instance _ _ _ _ _ hg1))).
      exact (sym (interp_genv_fresh (g:=g) univs retro kn d rest _ γ 0 _ hfresh hwty)).
  - intros c cb b u v γ hc hb. constructor.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct hdecl as [_ [_ [hwb _]]]. have hwb' := hwb b hb.
      rw step_head. unfold const_val. rw hb.
      refine (trans _ (sym (interp_subst_instance _ _ _ _ _ hg1))).
      refine (trans _ (sym (interp_genv_fresh (g:=g) univs retro kn _ rest _ γ 0 _ hfresh hwb'))).
      apply (interp_closed _ _ 0 _ _ _ _ hwb'). intros n hn. lia.
    + destruct (rm_body _ _ IH c cb b u v γ hc' hb) as [h].
      rw step_fresh; [exact hne|].
      destruct (rm_wfm _ _ IH c cb hc') as [_ hwb].
      refine (trans h _).
      refine (trans (interp_subst_instance _ _ _ _ _ hg0) _).
      refine (trans _ (sym (interp_subst_instance _ _ _ _ _ hg1))).
      exact (sym (interp_genv_fresh (g:=g) univs retro kn d rest _ γ 0 _ hfresh (hwb b hb))).
  - intros c cb k u v hc hk. constructor.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct hdecl as [_ [hwty [_ [hq _]]]]. destruct (hq k hk) as [hb _].
      rw step_head. unfold const_val. rw hb hk.
      exact (sym (quot_val_ext _ _ _ _ _ (fun k t γ h => interp_genv_fresh univs retro kn _ rest _ γ k t hfresh h)
        (wfm_prod _) _ _ hwty)).
    + destruct (rm_quot _ _ IH c cb k u v hc' hk) as [h].
      rw step_fresh; [exact hne|].
      destruct (rm_wfm _ _ IH c cb hc') as [hwty _].
      refine (trans h _).
      exact (sym (quot_val_ext _ _ _ _ _ (fun k t γ h => interp_genv_fresh univs retro kn d rest _ γ k t hfresh h)
        (wfm_prod _) _ _ hwty)).
  - intros c cb k hc hk.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct hdecl as [_ [_ [_ [hq _]]]]. exact (hq k hk).
    + exact (rm_quot_ty _ _ IH c cb k hc' hk).
  - intros c cb u v hc hk. constructor.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[-> ->]|[hne hc']].
    + destruct hdecl as [_ [hwty [_ [_ [[hl] _]]]]].
      exact (lift_ok_ext _ _ _ _ _ (fun k t γ h => interp_genv_fresh univs retro kn _ rest _ γ k t hfresh h)
        (wfm_prod _) _ hwty (hl hk u v)).
    + destruct (rm_quot_lift _ _ IH c cb u v hc' hk) as [h].
      destruct (rm_wfm _ _ IH c cb hc') as [hwty _].
      exact (lift_ok_ext _ _ _ _ _ (fun k t γ h => interp_genv_fresh univs retro kn d rest _ γ k t hfresh h)
        (wfm_prod _) _ hwty h).
  - intros φ ind m idecl u v args hd hinf hu hv hpf. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[hne hdm']].
    + destruct hdecl as [hsup bo]. destruct (block_noocc kn m) eqn:hno.
      * have ha := hagree ind m idecl (subst_instance_valuation u v) hd (fun _ => hno).
        refine (trans _ (ind_sem_agree _ _ _ _ _ _ _ _ _ ha)).
        cbn. unfold ind_of. rw em eqb_refl hno hn. apply comp_true. intros x hx. split.
        -- destruct hpf as [hle hp]. split; [exact hle|].
           exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha)) (fun _ => eqS_refl _) hp).
        -- refine (block_projs_ok univs retro kn m rest bo idecl _ _ args x hn _ _ _).
           ++ exact (instance_valuation_satisfies (mk_global_env univs ((kn, InductiveDecl m) :: rest) retro)
                       Σ0 φ _ u v wf0 e0 (bo_udecl _ _ _ _ bo) hu hv).
           ++ exact hpf.
           ++ exact (transpS (fun X => x ∈ X) (ind_sem_agree _ _ _ _ _ _ _ _ _ ha) hx).
      * refine (rec_ind_eq univs retro kn m rest hfresh bo hno hg0 ind idecl u v args _ _ em hn (orS_introl _ _ hpf)).
        { exact (instance_valuation_satisfies (mk_global_env univs ((kn, InductiveDecl m) :: rest) retro)
                   Σ0 φ _ u v wf0 e0 (bo_udecl _ _ _ _ bo) hu hv). }
        destruct (supported_rec _ _ hsup hno) as [hpb|hrb].
        -- exact (ind_sem_v_prop_sub _ _ _ _ _ _ hn (proj1 (prop_block_body _ _ _ _ hpb hn))).
        -- apply (rel_ind_bound univs retro kn m rest bo idecl _ _ args hn
                    (rel_block_relevant _ _ _ _ hrb hn)); [|exact hpf].
           exact (instance_valuation_satisfies (mk_global_env univs ((kn, InductiveDecl m) :: rest) retro)
                    Σ0 φ _ u v wf0 e0 (bo_udecl _ _ _ _ bo) hu hv).
    + have ha := hagree ind m idecl (subst_instance_valuation u v) hd (fun e => match hne e with end).
      refine (trans _ (ind_sem_agree _ _ _ _ _ _ _ _ _ ha)).
      destruct (genv_agree_other (g:=g) kn d rest) as [_ [hi _]].
      refine (trans (hi ind u v args (neq_negb _ _ hne)) _).
      assert (hpf' : pars_fit (g) m (subst_instance_valuation u v) args).
      { destruct hpf as [hle hp]. split; [exact hle|].
        exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha)) (fun _ => eqS_refl _) hp). }
      destruct (rm_ind _ _ IH φ ind m idecl u v args (conj hdm' hn) hinf hu hv hpf') as [h]. exact h.
  - intros φ ind m idecl u v args x hd hinf hsat hx. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[hne hdm']].
    + destruct hdecl as [hsup bo]. destruct (block_noocc kn m) eqn:hno.
      * have ha := hagree ind m idecl (subst_instance_valuation u v) hd (fun _ => hno).
        assert (hx2 : x ∈ { y ϵ ind_sem (g) m idecl u v args ∣
                              pars_fit (g) m (subst_instance_valuation u v) args ∧
                              projs_ok idecl y }).
        { revert hx. cbn. unfold ind_of. rw em eqb_refl hno hn. intros hx. exact hx. }
        clear hx. apply ZFincomp in hx2. destruct hx2 as [hx [[hle hp] hpo]]. split; [|split].
        -- split; [exact hle|].
           exact (tsat_agree _ _ _ _ _ _ _ _ (fstS ha) (fun _ => eqS_refl _) hp).
        -- exact (transpS (fun X => x ∈ X) (ind_sem_agree _ _ _ _ _ _ _ _ _ ha) hx).
        -- exact hpo.
      * exact (rec_sub univs retro kn m rest hfresh bo hno hg0 ind idecl u v args x em hn hx).

    + have ha := hagree ind m idecl (subst_instance_valuation u v) hd (fun e => match hne e with end).
      destruct (genv_agree_other (g:=g) kn d rest) as [_ [hi _]].
      have hx' := transpS (fun X => x ∈ X) (hi ind u v args (neq_negb _ _ hne)) hx.
      destruct (rm_sub _ _ IH φ ind m idecl u v args x (conj hdm' hn) hinf hsat hx') as [[[hle hp] [h hpo]]].
      split; [split; [exact hle|]|split; [exact (transpS (fun X => x ∈ X) (ind_sem_agree _ _ _ _ _ _ _ _ _ ha) h)|exact hpo]].
      exact (tsat_agree _ _ _ _ _ _ _ _ (fstS ha) (fun _ => eqS_refl _) hp).
  - intros ind m idecl u v args hd hni hpf. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[hne hdm']].
    + destruct hdecl as [hsup bo]. destruct (block_noocc kn m) eqn:hno.
      * cbn. unfold ind_of. rw em eqb_refl hno hn.
        apply comp_sorted. apply ind_sem_noctors_sorted. destruct (ind_ctors idecl) eqn:hce; [reflexivity|].
        exfalso. apply hni. left. rw hce. discriminate.
      * have hc : ind_ctors idecl = [].
        { destruct (ind_ctors idecl) eqn:hce; [reflexivity|]. exfalso. apply hni. left. rw hce. discriminate. }
        assert (e : (block_step g kn m).(g_ind) ind u v args ≡ ∅).
        { apply ZFext; intros x hx; [|destruct (ZFinempty _ hx)].
          destruct (rec_noctors univs retro kn m rest hfresh bo hno hg0 ind idecl u v args x em hn hc hx). }
        refine (transpS (fun X => X ∈ _) (sym e) _). unfold interp_sort.
        destruct Sort.to_csort; [apply empty_in_power|apply empty_in_power|apply empty_in_univ].
    + have ha := hagree ind m idecl (subst_instance_valuation u v) hd (fun e => match hne e with end).
      destruct (genv_agree_other (g:=g) kn d rest) as [_ [hi _]].
      refine (transpS (fun X => X ∈ _) (sym (hi ind u v args (neq_negb _ _ hne))) _).
      assert (hpf' : pars_fit (g) m (subst_instance_valuation u v) args).
      { destruct hpf as [hle hp]. split; [exact hle|].
        exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha)) (fun _ => eqS_refl _) hp). }
      destruct (rm_empty _ _ IH ind m idecl u v args (conj hdm' hn) hni hpf') as [h]. exact h.
  - intros ind m idecl u v args x hd hc hx. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[hne hdm']].
    + destruct hdecl as [hsup bo]. destruct (block_noocc kn m) eqn:hno.
      * cbn in hx. unfold ind_of in hx. rw em eqb_refl hno hn in hx.
        apply ZFincomp in hx. destruct hx as [hx _].
        unfold ind_sem in hx. apply ZFincomp in hx. destruct (sndS hx) as [k [bs [_ hf]]].
        unfold ctor_fits in hf. rw hc in hf. destruct k; destruct hf.
      * exact (rec_noctors univs retro kn m rest hfresh bo hno hg0 ind idecl u v args x em hn hc hx).
    + destruct (genv_agree_other (g:=g) kn d rest) as [_ [hi _]].
      have hx' := transpS (fun X => x ∈ X) (hi ind u v args (neq_negb _ _ hne)) hx.
      destruct (rm_noctors _ _ IH ind m idecl u v args x (conj hdm' hn) hc hx') as [h]. exact h.
  - intros ind k m idecl u v args [hdm hn]. constructor.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[hne hdm']].
    + cbn. try unfold ctor_of. rw em eqb_refl hn. reflexivity.
    + destruct (genv_agree_other (g:=g) kn d rest) as [_ [_ [hk _]]].
      refine (trans (hk ind k u v args (neq_negb _ _ hne)) _).
      destruct (rm_ctor _ _ IH ind k m idecl u v args (conj hdm' hn)) as [h]. exact h.
  - intros ind k m idecl u v pv cv hd. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[hne hdm']].
    + destruct hdecl as [hsup bo].
      refine (trans (_ : _ ≡ branch_sem (g) m idecl k u v pv cv) _).
      { cbn. unfold branch_of. rw em eqb_refl hn. reflexivity. }
      destruct (block_noocc kn m) eqn:hno.
      * exact (branch_sem_agree _ _ _ _ _ _ _ _ _ _ _ (hagree ind m idecl _ hd (fun _ => hno))).
      * apply branch_sem_lets.
        -- exact (tagree_tclosed _ _ _ _ 0 _ hgf (bo_params _ _ _ _ bo)).
        -- intros cdecl hk. have hl := rec_block_lets _ _ _ _ (supported_rec _ _ hsup hno) hn.
           eapply Forall_forall in hl; [|exact (nth_error_In _ _ hk)].
           unfold ctel. apply Forall_rev. eapply Forall_impl; [exact hl|]. intros dd hdd.
           destruct (decl_body dd) as [b|] eqn:eb; [|exact I]. cbn. rw eb in hdd. cbn in hdd.
           constructor. intros E.
           exact (interp_genv_noocc (g) (block_step g kn m) _ b E kn (fun c u v => eqS_refl _) hgo hdd).
    + have ha := hagree ind m idecl (subst_instance_valuation u v) hd (fun e => match hne e with end).
      refine (trans _ (branch_sem_agree _ _ _ _ _ _ _ _ _ _ _ ha)).
      destruct (genv_agree_other (g:=g) kn d rest) as [_ [_ [_ hb]]].
      refine (trans (hb ind k u v pv cv (neq_negb _ _ hne)) _).
      destruct (rm_branch _ _ IH ind k m idecl u v pv cv (conj hdm' hn)) as [h]. exact h.
  - intros ind m idecl [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[_ hdm']].
    + destruct hdecl as [_ bo]. exact (ind_closed_impl _ _ _ _ (fun c h => h) (bo_closed _ _ _ _ bo _ _ hn)).
    + exact (ind_closed_impl _ _ _ _ (declared_name_cons _ _ _ _ _)
               (rm_closed _ _ IH ind m idecl (conj hdm' hn))).
  - intros kn' m hdm.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[_ hdm']].
    + destruct hdecl as [_ bo]. exact (bo_udecl _ _ _ _ bo).
    + exact (rm_udecl _ _ IH _ _ hdm').
  - intros ind m idecl k cdecl v pv hd hk hv hps hpv hf. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[hne hdm']].
    + destruct hdecl as [_ bo]. destruct (bo_small _ _ _ _ bo _ _ _ _ v pv hn hk hv hps hpv hf) as [h].
      exact h.
    + destruct (hagree ind m idecl v hd (fun e => match hne e with end)) as [hp hc].
      destruct (hc k cdecl hk) as [ht _].
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
      destruct (rm_small _ _ IH ind m idecl k cdecl v pv (conj hdm' hn) hk hv hps hpv hfr) as [hr].
      exact (tsmall_agree _ _ _ _ _ _ _ _ ht (penv_agree _ _ _ _ _ _ hp) hr).
  - intros ind m idecl s k cdecl [hdm hn] hip hs hel hk.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[_ hdm']].
    + destruct hdecl as [_ bo]. exact (bo_single_ctors _ _ _ _ bo _ _ _ _ _ hn hip hs hel hk).
    + exact (rm_single_ctors _ _ IH ind m idecl s k cdecl (conj hdm' hn) hip hs hel hk).
  - intros ind m idecl s cdecl v pv bs hd hip hs hel hk hv hpv hf hbl hbs. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[hne hdm']].
    + destruct hdecl as [_ bo].
      destruct (bo_single_args _ _ _ _ bo _ _ _ _ v pv bs hn hip hs hel hk hv hpv hf hbl hbs) as [h].
      exact h.
    + destruct (hagree ind m idecl v hd (fun e => match hne e with end)) as [hp hc].
      destruct (hc 0 cdecl hk) as [ht _].
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ ht)
                    (fun i => sym (penv_agree _ _ _ _ _ _ hp i)) hbs) as hbr.
      destruct (rm_single_args _ _ IH ind m idecl s cdecl v pv bs (conj hdm' hn) hip hs hel hk hv hpv
                  hfr hbl hbr) as [h].
      exact h.
  - intros ind m idecl [hdm hn] hirr.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[_ hdm']].
    + destruct hdecl as [_ bo]. exact (bo_irr _ _ _ _ bo _ _ hn hirr).
    + exact (rm_irr _ _ IH ind m idecl (conj hdm' hn) hirr).
  - intros ind m idecl [hdm hn] hne.
    destruct (inductive_mind ind == kn) eqn:hk.
    + have em := eqb_eq _ _ hk.
      have ed : d = InductiveDecl m.
      { destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ e]|[ne _]];
          [exact e|contradiction]. }
      subst d. destruct hdecl as [_ bo]. rw em. exact (bo_proj_rec _ _ _ _ bo _ _ hn hne).
    + have ne : inductive_mind ind <> kn by (intros e; rw e eqb_refl in hk; discriminate).
      have hdm' : declared_minductive (mk_global_env univs rest retro) (inductive_mind ind) m.
      { destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[e _]|[_ h]];
          [contradiction|exact h]. }
      exact (rm_proj_rec _ _ IH ind m idecl (conj hdm' hn) hne).
  - intros ind m idecl cdecl v pv bs hd hne hk hv hpv hf hbl hbs j hj hjs. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[hne' hdm']].
    + destruct hdecl as [_ bo].
      destruct (bo_field_prop _ _ _ _ bo _ _ _ v pv bs hn hne hk hv hpv hf hbl hbs j hj hjs) as [h].
      exact h.
    + destruct (hagree ind m idecl v hd (fun e => match hne' e with end)) as [hp hc].
      destruct (hc 0 cdecl hk) as [ht _].
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ ht)
                    (fun i => sym (penv_agree _ _ _ _ _ _ hp i)) hbs) as hbr.
      destruct (rm_field_prop _ _ IH ind m idecl cdecl v pv bs (conj hdm' hn) hne hk hv hpv hfr hbl hbr j hj hjs)
        as [h].
      exact h.
  - intros kn' m m' h1 h2.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh h1) as [[e1 hd1]|[ne1 h1']];
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh h2) as [[e2 hd2]|[ne2 h2']].
    + rw hd1 in hd2. now injection hd2.
    + contradiction.
    + contradiction.
    + exact (rm_uniq _ _ IH _ _ _ h1' h2').
  - exact (rm_prim_free _ _ IH).
  - intros φ kn' m u v P hdm hsat hu H j a x hx. constructor.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[-> ->]|[hne hdm']].
    + destruct hdecl as [hsup bo]. destruct (block_noocc kn m) eqn:hno.
      * (* a variant: its values are its constructors' values, whose arguments do not mention it *)
        revert hx. cbn. unfold ind_of. cbn [inductive_mind inductive_ind]. rw eqb_refl hno.
        destruct (nth_error (ind_bodies m) j) as [idecl|] eqn:hn; [|intros hx; destruct (ZFinempty _ hx)].
        intros hx. apply ZFincomp in hx. destruct hx as [hx [[hle hp] _]].
        apply ZFincomp in hx. destruct hx as [_ [k [bs [ex hfit]]]].
        have hd : declared_inductive (mk_global_env univs ((kn, InductiveDecl m) :: rest) retro)
                    {| inductive_mind := kn; inductive_ind := j |} m idecl by (split; [exact hdm|exact hn]).
        have ha := hagree _ m idecl (subst_instance_valuation u v) hd (fun _ => hno).
        destruct (Nat.leb_spec m.(ind_npars) #|a|) as [hle'|]; [|destruct hle].
        have hpv : #|firstn (ind_npars m) a| = ind_npars m by (rw length_firstn; lia).
        have hfit' := ctor_fits_agree _ _ _ _ _ _ _ _ _ _ ha hfit.
        unfold ctor_fits in hfit. destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk; [|destruct hfit].
        have hP := H j idecl k cdecl _ _ bs hn hk hpv
                     (tsat_agree _ _ _ _ _ _ _ _ (fstS ha) (fun _ => eqS_refl _) hp) hfit'.
        rw firstn_skipn in hP. refine (transpS (fun y => P j a y) (sym ex) (hP _)).
        intros q dd Δd ind' u' args' s' hq hb hdec hm. exfalso.
        have hv := block_noocc_ctors _ _ _ _ hno hn.
        eapply Forall_forall in hv; [|exact (nth_error_In _ _ hk)].
        destruct hv as [hv _]. eapply Forall_forall in hv; [|exact (nth_error_In _ _ hq)].
        have hc := decompose_prods_noocc _ _ _ _ _ _ (proj1 hv) hdec. cbn in hc.
        rw hm eqb_refl in hc. discriminate.
      * exact (rec_ind univs retro kn m rest hfresh bo hno hg0
                 (fun i idecl hn => rec_block_lets _ _ _ _ (supported_rec _ _ hsup hno) hn) u v P j a x hu H hx).
    + have hcl : forall j idecl, nth_error (ind_bodies m) j = Some idecl ->
                   ind_closed (declared_name (mk_global_env univs rest retro)) m idecl
        by (intros j' idecl hn; exact (rm_closed _ _ IH {| inductive_mind := kn'; inductive_ind := j' |} m idecl
                                         (conj hdm' hn))).
      have H' := rec_step_agree _ _ _ kn' m u v P hgf (declared_name_In _ _ _ hdm') hcl H.
      destruct (genv_agree_other (g:=g) kn d rest) as [_ [hi _]].
      have hx' := transpS (fun X => x ∈ X) (hi {| inductive_mind := kn'; inductive_ind := j |} u v a (neq_negb _ _ hne)) hx.
      destruct (rm_rec _ _ IH φ kn' m u v P hdm' hsat hu H' j a x hx') as [h]. exact h.
  - intros ind m idecl k cdecl q dd Δd ind' u' args' s' [hdm hn] hk hq hb hd hm.
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[_ hdm']].
    + destruct hdecl as [_ bo]. rw em in hm.
      exact (proj1 (proj2 (bo_recarg _ _ _ _ bo _ _ _ _ _ _ _ _ _ _ _ hn hk hq hb hd hm))).
    + exact (rm_recarg _ _ IH ind m idecl k cdecl q dd Δd ind' u' args' s' (conj hdm' hn) hk hq hb hd hm).
  - intros ind m idecl [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[_ hdm']].
    + destruct hdecl as [_ bo]. exact (tclosed_impl _ _ _ _ (declared_name_cons _ _ _ _ _) (bo_idxcl _ _ _ _ bo _ _ hn)).
    + exact (tclosed_impl _ _ _ _ (declared_name_cons _ _ _ _ _) (rm_idxcl _ _ IH ind m idecl (conj hdm' hn))).
  - intros ind m idecl k cdecl v pv bs hd hk hv hpv hf hbs. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[_ ->]|[hne hdm']].
    + destruct hdecl as [_ bo]. destruct (bo_cidx _ _ _ _ bo _ _ _ _ v pv bs hn hk hv hpv hf hbs) as [h]. exact h.
    + destruct (hagree ind m idecl v hd (fun e => match hne e with end)) as [hp hc].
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
  - intros φ ind m idecl vr u u' v args hd hvr hu hu' hv hag hpf hpf'. constructor.
    have hd' := hd. destruct hd' as [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn d rest _ _ hfresh hdm) as [[em ->]|[hne hdm']].
    + destruct hdecl as [_ bo]. destruct ind as [mind i]. cbn in em. subst mind.
      destruct (bo_var _ _ _ _ bo vr i idecl u u' v v args hvr hn
        (instance_valuation_satisfies (mk_global_env univs ((kn, InductiveDecl m) :: rest) retro)
           Σ0 φ _ u v wf0 e0 (bo_udecl _ _ _ _ bo) hu hv)
        (instance_valuation_satisfies (mk_global_env univs ((kn, InductiveDecl m) :: rest) retro)
           Σ0 φ _ u' v wf0 e0 (bo_udecl _ _ _ _ bo) hu' hv)
        hag hpf hpf') as [h]. exact h.
    + destruct (genv_agree_other (g:=g) kn d rest) as [_ [hi _]].
      refine (trans (hi ind u v args (neq_negb _ _ hne)) _).
      refine (trans _ (sym (hi ind u' v args (neq_negb _ _ hne)))).
      have ha := hagree ind m idecl (subst_instance_valuation u v) hd (fun e => match hne e with end).
      have ha' := hagree ind m idecl (subst_instance_valuation u' v) hd (fun e => match hne e with end).
      assert (hq : pars_fit g m (subst_instance_valuation u v) args).
      { destruct hpf as [hle hp]. split; [exact hle|].
        exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha)) (fun _ => eqS_refl _) hp). }
      assert (hq' : pars_fit g m (subst_instance_valuation u' v) args).
      { destruct hpf' as [hle hp]. split; [exact hle|].
        exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha')) (fun _ => eqS_refl _) hp). }
      destruct (rm_var _ _ IH φ ind m idecl vr u u' v args (conj hdm' hn) hvr hu hu' hv hag hq hq') as [h].
      exact h.
Qed.


(** The arities of a block, which its constructors are checked against. *)
Lemma block_ok_arities {cf : checker_flags} univs retro kn mdecl rest :
  wf (mk_global_env univs rest retro) ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs mdecl.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl ->
  block_ok (mk_global_env univs rest retro) g kn (arities_decl mdecl).
Proof.
  intros wfr IH hud hoi.
  destruct (realized_sound_in _ _ (ind_universes mdecl) _ IH wfr eq_refl) as [snd _].
  have hp := wfl_tclosed _ _ snd _ (onParams hoi).
  split.
  - exact hud.
  - exact hp.
  - intros i idecl hn. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i) as [idecl0|]; [|discriminate]. cbn in hn. injection hn as <-.
    split; [exact (eq_sym (onNpars hoi))|exact (tclosed_impl _ _ _ _ (fun c h => or_right kn c _ h) hp)|].
    constructor.
  - intros i idecl k cdecl v pv hn hk. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i); [|discriminate]. cbn in hn. injection hn as <-. destruct k; cbn in hk; discriminate.
  - intros i idecl s k cdecl hn _ _ _ hk. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i); [|discriminate]. cbn in hn. injection hn as <-. destruct k; cbn in hk; discriminate.
  - intros i idecl s cdecl v pv bs hn _ _ _ hk. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i); [|discriminate]. cbn in hn. injection hn as <-. cbn in hk; discriminate.
  - intros i idecl hn hirr. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i) as [idecl0|] eqn:e; [|discriminate]. cbn in hn. injection hn as <-.
    have hb := Alli_nth_error _ _ _ _ _ _ (onInductives hoi) e.
    pose proof (ind_relevance_compat hb) as h. cbn in hirr. rw hirr in h.
    exact (irrelevant_propositional _ h).
  - intros i idecl k cdecl hn hk. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i); [|discriminate]. cbn in hn. injection hn as <-.
    destruct k; cbn in hk; discriminate.
  - intros i idecl hn hne. exfalso. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i); [|discriminate]. cbn in hn. injection hn as <-. now apply hne.
  - intros i idecl cdecl v pv bs hn hne. exfalso. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i); [|discriminate]. cbn in hn. injection hn as <-. now apply hne.
  - intros i idecl k cdecl q dd Δd ind' u' args' s' hn hk. exfalso. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i); [|discriminate]. cbn in hn. injection hn as <-.
    destruct k; cbn in hk; discriminate.
  - intros i idecl hn. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i) as [idecl0|] eqn:e; [|discriminate]. cbn in hn. injection hn as <-.
    exact (ind_indices_closed _ _ snd _ _ _ _ (Alli_nth_error _ _ _ _ _ _ (onInductives hoi) e)).
  - intros i idecl k cdecl v pv bs hn hk. exfalso. cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i); [|discriminate]. cbn in hn. injection hn as <-.
    destruct k; cbn in hk; discriminate.
  - intros vr i idecl u u' v v' args _ hn _ _ _ _ _. constructor.
    cbn in hn. rw nth_error_map in hn.
    destruct (nth_error (ind_bodies mdecl) i) as [idecl0|] eqn:e; [|discriminate]. cbn in hn. injection hn as <-.
    assert (hno : block_noocc kn (arities_decl mdecl) = true).
    { unfold block_noocc. apply forallb_forall. intros x hx. cbn in hx.
      apply in_map_iff in hx as [y [<- _]]. reflexivity. }
    unfold block_step. cbn [g_ind]. unfold ind_of. cbn [inductive_mind inductive_ind].
    rw eqb_refl hno. cbn [arities_decl ind_bodies]. rw nth_error_map e. cbn [option_map].
    apply ZFext; intros x hx; apply ZFincomp in hx; destruct hx as [hx _];
      destruct (ZFinempty _ (transpS (fun s => x ∈ s)
        (ind_sem_empty _ (arities_decl mdecl) (arities_body idecl0) _ _ args eq_refl) hx)).
Qed.

(** ** The arities read at the block's least fixed point

    A recursive block of propositions is checked against its arities, in
    which the block has no constructors and no eliminations.  The arities
    environment is still sound when its types are read off the block's least
    fixed point, since they only have to be propositions there.  This is
    what tells the values of a constructor's arguments apart. *)

Lemma genv_agree_weaken (P Q : kername -> bool) g1 g2 :
  (forall c, Q c -> P c) -> genv_agree P g1 g2 -> genv_agree Q g1 g2.
Proof.
  intros hqp [hc [hi [hk hb]]]. split; [|split; [|split]]; intros *; intros h.
  - exact (hc _ _ _ (hqp _ h)).
  - exact (hi _ _ _ _ (hqp _ h)).
  - exact (hk _ _ _ _ _ (hqp _ h)).
  - exact (hb _ _ _ _ _ _ (hqp _ h)).
Qed.

Lemma gV_agree_rest' univs retro kn m m' rest R :
  fresh_global kn rest ->
  genv_agree (declared_name (mk_global_env univs rest retro))
    (g) (gV (block_base (g) kn m') kn m R).
Proof.
  intros hfresh.
  have fr : forall c, declared_name (mk_global_env univs rest retro) c -> (c == kn) = false.
  { intros c hc. destruct (eqb_spec c kn) as [e|]; [|reflexivity].
    exfalso. exact (declared_name_fresh univs retro kn rest c hfresh hc e). }
  split; [|split; [|split]]; cbn; try (intros; reflexivity).
  - intros ind u v args hc. now rw (fr _ hc).
  - intros ind k u v args hc. unfold ctor_of. now rw (fr _ hc).
  - intros ind k u v pv cv hc. unfold branch_of. now rw (fr _ hc).
Qed.

(** The arities, read off a family [X] of the block's types: sound as soon
    as the fibres of [X] are in their sorts. *)
Definition gAr (g : genv) kn mdecl (X : vfam) : genv :=
  gV (block_base (g) kn (arities_decl mdecl)) kn mdecl X.

(** Both views expose only pending arities to typing. The completed view
    retains the original constructor/branch interpretation, which is useful
    for relating staged source proofs to the global block fixed point. *)
Definition gAr_source (completed : bool) (g : genv) kn mdecl (X : vfam) : genv :=
  gV (block_base (g) kn (if completed then mdecl else arities_decl mdecl)) kn mdecl X.

Lemma arities_rec_sound_source_par {cf : checker_flags} (completed : bool) univs retro kn mdecl rest φ (X : vfam) :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro) (block_step g kn (arities_decl mdecl)) ->
  vfam_inv X ->
  fix_blocks (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ) (gAr_source completed g kn mdecl X) ->
  (forall u v j idecl args,
     consistent_instance_ext (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
       mdecl.(ind_universes) u ->
     satisfies v (global_ext_constraints
       (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)) ->
     nth_error mdecl.(ind_bodies) j = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false ->
     pars_fit (gAr_source completed g kn mdecl X) mdecl (subst_instance_valuation u v) args ->
     fib (bbnd mdecl (subst_instance_valuation u v)) (X (subst_instance_valuation u v)) j args ∈
       𝕍 (lvl (subst_instance_valuation u v) idecl.(ind_sort))) ->
  sound_par (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
    (gAr_source completed g kn mdecl X).
Proof.
  intros wfr hfresh IH hma hXi hfb hX.
  set (gA := gAr_source completed g kn mdecl X).
  assert (hra : genv_agree (declared_name (mk_global_env univs rest retro)) (g) gA)
    by exact (gV_agree_rest' univs retro kn mdecl (if completed then mdecl else arities_decl mdecl) rest _ hfresh).
  have fr : forall c, c <> kn -> (c == kn) = false.
  { intros c hc. destruct (eqb_spec c kn); [contradiction|reflexivity]. }
  assert (hcases : forall ind m idecl,
    declared_inductive (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro) ind m idecl ->
    (inductive_mind ind = kn /\ m = arities_decl mdecl) \/
    (inductive_mind ind <> kn /\ declared_inductive (mk_global_env univs rest retro) ind m idecl)).
  { intros ind m idecl [hdm hn].
    destruct (declared_minductive_cons_inv univs retro kn _ rest _ _ hfresh hdm) as [[em e]|[hne hdm']].
    - left. split; [exact em|]. now injection e.
    - right. split; [exact hne|exact (conj hdm' hn)]. }
  assert (hagr : forall ind m idecl v, declared_inductive (mk_global_env univs rest retro) ind m idecl ->
    ind_agree (g) v gA v m idecl).
  { intros ind m idecl v hd. exact (ind_agree_closed _ _ _ v m idecl hra (rm_closed _ _ IH ind m idecl hd)). }
  assert (hgi : forall ind u v args, inductive_mind ind <> kn ->
    gA.(g_ind) ind u v args = (g).(g_ind) ind u v args).
  { intros ind u v args hne. cbn. now rw (fr _ hne). }
  pose (Σa := mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro).
  assert (hsubA : forall ind m idecl u v args x, declared_inductive Σa ind m idecl ->
    ind_informative idecl -> satisfies v (global_ext_constraints (Σa, φ)) -> x ∈ gA.(g_ind) ind u v args ->
    pars_fit gA m (subst_instance_valuation u v) args ∧ x ∈ ind_sem gA m idecl u v args ∧ projs_ok idecl x).
  { intros ind m idecl u v args x hd hinf hsat hx.
    destruct (hcases ind m idecl hd) as [[em ->]|[hne hd']].
    + exfalso. destruct hd as [_ hn]. cbn in hn. rw nth_error_map in hn.
      destruct (nth_error (ind_bodies mdecl) _); [|discriminate]. injection hn as <-.
      destruct hinf as [h|h]; apply h; reflexivity.
    + have ha := hagr ind m idecl (subst_instance_valuation u v) hd'.
      rw (hgi ind u v args hne) in hx.
      destruct (rm_sub _ _ IH φ ind m idecl u v args x hd' hinf hsat hx) as [[[hle hp] [h hpo]]].
      split; [split; [exact hle|]|split; [exact (transpS (fun X => x ∈ X) (ind_sem_agree _ _ _ _ _ _ _ _ _ ha) h)|exact hpo]].
      exact (tsat_agree _ _ _ _ _ _ _ _ (fstS ha) (fun _ => eqS_refl _) hp). }
  assert (hctorA : forall ind k m idecl u v args, declared_inductive Σa ind m idecl ->
    gA.(g_ctor) ind k u v args ≡ ctor_sem m idecl k u v args).
  { intros ind k m idecl u v args hd.
    destruct (hcases ind m idecl hd) as [[em ->]|[hne hd']].
    + destruct hd as [_ hn]. cbn in hn. rw nth_error_map in hn.
      destruct (nth_error mdecl.(ind_bodies) ind.(inductive_ind)) as [body|] eqn:found; [|discriminate].
      injection hn as <-. unfold gA, gAr_source, gV, block_base. cbn. unfold ctor_of.
      rw em eqb_refl. destruct completed; cbn; rw ?nth_error_map found; reflexivity.
    + cbn. unfold ctor_of. rw (fr _ hne).
      destruct (rm_ctor _ _ IH ind k m idecl u v args hd') as [h]. exact h. }
  assert (hbranchA : forall ind k m idecl u v pv cv, declared_inductive Σa ind m idecl ->
    forall cdecl, nth_error idecl.(ind_ctors) k = Some cdecl ->
    gA.(g_branch) ind k u v pv cv ≡ branch_sem gA m idecl k u v pv cv).
  { intros ind k m idecl u v pv cv hd cdecl constructor.
    destruct (hcases ind m idecl hd) as [[em ->]|[hne hd']].
    + destruct hd as [_ hn]. cbn in hn. rw nth_error_map in hn.
      destruct (nth_error (ind_bodies mdecl) _); [|discriminate]. injection hn as <-.
      cbn in constructor. destruct k; discriminate.
    + cbn. unfold branch_of. rw (fr _ hne).
      have ha := hagr ind m idecl (subst_instance_valuation u v) hd'.
      refine (trans _ (branch_sem_agree _ _ _ _ _ _ _ _ _ _ _ ha)).
      destruct (rm_branch _ _ IH ind k m idecl u v pv cv hd') as [h]. exact h. }
  assert (hsingle_argsA : forall ind m idecl (s : sort) cdecl u v pv bs,
    declared_inductive Σa ind m idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    consistent_instance_ext (Σa, φ) m.(ind_universes) u -> satisfies v (global_ext_constraints (Σa, φ)) ->
    #|pv| = context_assumptions m.(ind_params) ->
    tsat gA (subst_instance_valuation u v) (ptel m) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat gA (subst_instance_valuation u v) (ctel cdecl) (penv gA (subst_instance_valuation u v) m pv) bs ->
    all_in (fun x => x ≡ ∅) bs).
  { intros ind m idecl s cdecl u v pv bs hd hip hs hel hk hu hv hpv hf hbl hbs.
    destruct (hcases ind m idecl hd) as [[em ->]|[hne hd']].
    + exfalso. destruct hd as [_ hn]. cbn in hn. rw nth_error_map in hn.
      destruct (nth_error (ind_bodies mdecl) _); [|discriminate]. injection hn as <-.
      discriminate hk.
    + have ha := hagr ind m idecl (subst_instance_valuation u v) hd'.
      destruct ha as [hp hc]. destruct (hc 0 cdecl hk) as [ht _].
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ ht)
                    (fun i => sym (penv_agree _ _ _ _ _ _ hp i)) hbs) as hbr.
      have hv' := instance_valuation_satisfies (mk_global_env univs rest retro) (mk_global_env univs rest retro)
                    φ _ u v wfr eq_refl (rm_udecl _ _ IH _ _ (proj1 hd')) hu hv.
      destruct (rm_single_args _ _ IH ind m idecl s cdecl _ pv bs hd' hip hs hel hk hv' hpv hfr hbl hbr)
        as [h].
      exact h. }
  apply (model_sound_par).
  - exact (gV_ok _ kn mdecl (block_base_ok _ kn _ ((rm_ok _ _ IH))) _ hXi).
  - intros c cb u v γ hc hu hv. change (g_const gA) with (g_const g).
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[_ e]|[_ hc']]; [discriminate|].
    destruct (rm_type _ _ IH φ c cb u v γ hc' hu hv) as [h].
    destruct (rm_wfm _ _ IH c cb hc') as [hw _].
    refine (transpS (fun X => _ ∈ X) _ h).
    exact (interp_genv _ _ _ 0 _ γ _ (wfm_subst_instance _ _ _ _ hw) hra).
  - intros c cb b u v γ hc hb. change (g_const gA) with (g_const g).
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[_ e]|[_ hc']]; [discriminate|].
    destruct (rm_body _ _ IH c cb b u v γ hc' hb) as [h].
    destruct (rm_wfm _ _ IH c cb hc') as [_ hw].
    refine (trans h _).
    exact (interp_genv _ _ _ 0 _ γ _ (wfm_subst_instance _ _ _ _ (hw b hb)) hra).
  - intros c cb k u v hc hk. change (g_const gA) with (g_const g).
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[_ e]|[_ hc']]; [discriminate|].
    destruct (rm_quot _ _ IH c cb k u v hc' hk) as [h].
    destruct (rm_wfm _ _ IH c cb hc') as [hw _].
    refine (trans h _).
    exact (quot_val_ext _ _ _ _ _ (fun k t γ h => interp_genv _ _ _ k t γ _ h hra) (wfm_prod _) _ _ hw).
  - intros c cb k hc hk.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[_ e]|[_ hc']]; [discriminate|].
    exact (proj2 (rm_quot_ty _ _ IH c cb k hc' hk)).
  - intros c cb u v hc hk.
    destruct (declared_cons_inv _ _ _ _ _ _ _ hfresh hc) as [[_ e]|[_ hc']]; [discriminate|].
    destruct (rm_quot_lift _ _ IH c cb u v hc' hk) as [h].
    destruct (rm_wfm _ _ IH c cb hc') as [hw _].
    exact (lift_ok_ext _ _ _ _ _ (fun k t γ h => sym (interp_genv _ _ _ k t γ _ h hra)) (wfm_prod _) _ hw h).
  - intros ind m idecl u v args hd hinf hu hv hpf.
    destruct (hcases ind m idecl hd) as [[em ->]|[hne hd']].
    + exfalso. destruct hd as [_ hn]. cbn in hn. rw nth_error_map in hn.
      destruct (nth_error (ind_bodies mdecl) _); [|discriminate]. injection hn as <-.
      destruct hinf as [h|h]; apply h; reflexivity.
    + have ha := hagr ind m idecl (subst_instance_valuation u v) hd'.
      rw (hgi ind u v args hne).
      refine (trans _ (ind_sem_agree _ _ _ _ _ _ _ _ _ ha)).
      assert (hpf' : pars_fit (g) m (subst_instance_valuation u v) args).
      { destruct hpf as [hle hp]. split; [exact hle|].
        exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha)) (fun _ => eqS_refl _) hp). }
      destruct (rm_ind _ _ IH φ ind m idecl u v args hd' hinf hu hv hpf') as [h]. exact h.
  - exact hsubA.
  - intros ind m idecl u v args hd hni hu hv hpf.
    destruct (hcases ind m idecl hd) as [[em ->]|[hne hd']].
    + destruct hd as [_ hn]. cbn in hn. rw nth_error_map in hn.
      destruct (nth_error (ind_bodies mdecl) (inductive_ind ind)) as [idecl0|] eqn:e0; [|discriminate].
      injection hn as <-. cbn. rw em eqb_refl.
      destruct (Sort.is_propositional (ind_sort idecl0)) eqn:hprop.
      * rw interp_sort_prop; [rw is_propositional_subst_instance; exact hprop|].
        apply ZFinpower. intros x hx.
        apply ZFincomp in hx. destruct hx as [hx _]. unfold bbnd in hx. rw e0 hprop in hx. exact hx.
      * rw interp_sort_relevant; [rw is_propositional_subst_instance; exact hprop|].
        rw lvl_subst_instance. exact (hX u v _ idecl0 args hu hv e0 hprop hpf).
    + have ha := hagr ind m idecl (subst_instance_valuation u v) hd'.
      rw (hgi ind u v args hne).
      assert (hpf' : pars_fit (g) m (subst_instance_valuation u v) args).
      { destruct hpf as [hle hp]. split; [exact hle|].
        exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha)) (fun _ => eqS_refl _) hp). }
      destruct (rm_empty _ _ IH ind m idecl u v args hd' hni hpf') as [h]. exact h.
  - exact hctorA.
  - exact hbranchA.
  - exact (rm_closed _ _ hma).
  - intros ind m idecl k cdecl u v pv hd hk hu hv hps hpv hf.
    destruct (hcases ind m idecl hd) as [[em ->]|[hne hd']].
    + exfalso. destruct hd as [_ hn]. cbn in hn. rw nth_error_map in hn.
      destruct (nth_error (ind_bodies mdecl) _); [|discriminate]. injection hn as <-.
      destruct k; discriminate hk.
    + have ha := hagr ind m idecl (subst_instance_valuation u v) hd'.
      destruct ha as [hp hc]. destruct (hc k cdecl hk) as [ht _].
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
      have hv' := instance_valuation_satisfies (mk_global_env univs rest retro) (mk_global_env univs rest retro)
                    φ _ u v wfr eq_refl (rm_udecl _ _ IH _ _ (proj1 hd')) hu hv.
      destruct (rm_small _ _ IH ind m idecl k cdecl _ pv hd' hk hv' hps hpv hfr) as [hr].
      exact (tsmall_agree _ _ _ _ _ _ _ _ ht (penv_agree _ _ _ _ _ _ hp) hr).
  - exact (rm_single_ctors _ _ hma).
  - exact hsingle_argsA.
  - exact (rm_irr _ _ hma).
  - exact (rm_proj_rec _ _ hma).
  - intros ind m idecl cdecl u v pv bs hd hne hk hu hv hpv hf hbl hbs j hj hjs.
    destruct (hcases ind m idecl hd) as [[em ->]|[hne' hd']].
    + exfalso. destruct hd as [_ hn]. cbn in hn. rw nth_error_map in hn.
      destruct (nth_error (ind_bodies mdecl) _); [|discriminate]. injection hn as <-. now apply hne.
    + have ha := hagr ind m idecl (subst_instance_valuation u v) hd'.
      destruct ha as [hp hc]. destruct (hc 0 cdecl hk) as [ht _].
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ hp) (fun i => eqS_refl _) hf) as hfr.
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ ht)
                    (fun i => sym (penv_agree _ _ _ _ _ _ hp i)) hbs) as hbr.
      have hv' := instance_valuation_satisfies (mk_global_env univs rest retro) (mk_global_env univs rest retro)
                    φ _ u v wfr eq_refl (rm_udecl _ _ IH _ _ (proj1 hd')) hu hv.
      destruct (rm_field_prop _ _ IH ind m idecl cdecl _ pv bs hd' hne hk hv' hpv hfr hbl hbr j hj hjs) as [h].
      exact h.
  - intros Γ mfix hp. have hh := hfb Γ mfix hp.
    apply (fix_ok_block (Σa, φ) gA (gV_ok _ kn mdecl (block_base_ok _ kn _ ((rm_ok _ _ IH))) _ hXi));
      [exact hctorA|exact (rm_closed _ _ hma)|exact hbranchA| |exact (rm_single_ctors _ _ hma)|exact hsingle_argsA
      |exact (rm_uniq _ _ hma)| |exact hp|].
    * intros ind m idecl u v args x hd hinf hsat hx.
      destruct (hsubA ind m idecl u v args x hd hinf hsat hx) as [h1 [h2 _]]. split; [exact h1|exact h2].
    * (* the induction principle: the block's arities have no eliminations, the others are
         the environment's *)
      intros kn' m u v P hdm hck hsat hu hs j a x hx.
      destruct (declared_minductive_cons_inv univs retro kn _ rest _ _ hfresh hdm) as [[em e]|[hne hdm']].
      -- subst kn'. injection e as <-.
         cbn in hx. rw eqb_refl in hx. apply ZFincomp in hx. destruct hx as [hx _]. unfold bbnd in hx.
         destruct (nth_error (ind_bodies mdecl) j) as [idecl|] eqn:hn; [|destruct (ZFinempty _ hx)].
         have hl : lookup_env Σa kn = Some (InductiveDecl (arities_decl mdecl)) by (cbn; now rw eqb_refl).
         unfold check_recursivity_kind in hck. rw hl in hck. apply andb_prop in hck as [_ hck].
         have h := proj1 (forallb_forall _ _) hck _ (in_map arities_body _ _ (nth_error_In _ _ hn)).
         discriminate h.
      -- have hcl : forall j idecl, nth_error (ind_bodies m) j = Some idecl ->
           ind_closed (declared_name (mk_global_env univs rest retro)) m idecl
           := fun j idecl hn => rm_closed _ _ IH {| inductive_mind := kn'; inductive_ind := j |} m idecl (conj hdm' hn).
         have hs' := rec_step_agree _ _ _ kn' m u v P hra (declared_name_In _ _ _ hdm') hcl hs.
         rw (hgi {| inductive_mind := kn'; inductive_ind := j |} u v a hne) in hx.
         destruct (rm_rec _ _ IH φ kn' m u v P hdm' hsat hu hs' j a x hx) as [h]. exact h.
    * intros obs bf.
      refine (block_hyps_of (Σa, φ) gA (gV_ok _ kn mdecl (block_base_ok _ kn _ ((rm_ok _ _ IH))) _ hXi)
                (rm_closed _ _ hma) (rm_uniq _ _ hma) (rm_recarg _ _ hma) _
                (fun ind m idecl u v args x hd hinf hsat hx => fstS (hsubA ind m idecl u v args x hd hinf hsat hx))
                (rm_idxcl _ _ hma) Γ mfix obs bf hp (hh obs bf)).
      (* the indices of the values: the block's arities have no values, the others are the
         environment's *)
      intros ind m idecl u v args x hd hinf hu hv hx.
      destruct (hcases ind m idecl hd) as [[em ->]|[hne hd']].
      -- exfalso. destruct hd as [_ hn]. cbn in hn. rw nth_error_map in hn.
         destruct (nth_error (ind_bodies mdecl) _); [|discriminate]. injection hn as <-.
         destruct hinf as [h|h]; apply h; reflexivity.
      -- have ha := hagr ind m idecl (subst_instance_valuation u v) hd'.
         rw (hgi ind u v args hne) in hx.
         destruct (realized_indices (mk_global_env univs rest retro) g φ _ IH wfr eq_refl ind m idecl u v args x
                     hd' hinf hu hv hx) as [h].
         exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_tclosed _ _ _ _ _ _ hra (rm_idxcl _ _ IH _ _ _ hd'))
                  (penv_agree _ _ _ _ _ _ (fstS ha)) h).
  - intros Γ0 mfix0 [_ [hcg _]]. exact (PCUICGuardCorrectProofs.structural_cofix_guard_false _ _ _ hcg).
  - exact (rm_uniq _ _ hma).
  - exact (rm_prim_free _ _ hma).
  - intros ind m idecl vr u u' v args hd hvr hu hu' hv hag hpf hpf'.
    destruct (hcases ind m idecl hd) as [[em ->]|[hne hd']].
    + discriminate hvr.
    + rw (hgi ind u v args hne). rw (hgi ind u' v args hne).
      have ha := hagr ind m idecl (subst_instance_valuation u v) hd'.
      have ha' := hagr ind m idecl (subst_instance_valuation u' v) hd'.
      assert (hq : pars_fit g m (subst_instance_valuation u v) args).
      { destruct hpf as [hle hp]. split; [exact hle|].
        exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha)) (fun _ => eqS_refl _) hp). }
      assert (hq' : pars_fit g m (subst_instance_valuation u' v) args).
      { destruct hpf' as [hle hp]. split; [exact hle|].
        exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (fstS ha')) (fun _ => eqS_refl _) hp). }
      destruct (rm_var _ _ IH φ ind m idecl vr u u' v args hd' hvr hu hu' hv hag hq hq') as [h].
      exact h.
Qed.

Lemma arities_rec_sound_source {cf : checker_flags} (completed : bool) univs retro kn mdecl rest φ (X : vfam) :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro) (block_step g kn (arities_decl mdecl)) ->
  vfam_inv X ->
  fix_blocks (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ) (gAr_source completed g kn mdecl X) ->
  (forall u v j idecl args,
     consistent_instance_ext (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
       mdecl.(ind_universes) u ->
     satisfies v (global_ext_constraints
       (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)) ->
     nth_error mdecl.(ind_bodies) j = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false ->
     pars_fit (gAr_source completed g kn mdecl X) mdecl (subst_instance_valuation u v) args ->
     fib (bbnd mdecl (subst_instance_valuation u v)) (X (subst_instance_valuation u v)) j args ∈
       𝕍 (lvl (subst_instance_valuation u v) idecl.(ind_sort))) ->
  (forall Γ t T,
    (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ) ⨾ Γ ⊢ t : T ->
    Pty (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
      (gAr_source completed g kn mdecl X) Γ t T) ×
  (forall Γ  t u A,
    (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ) ⨾
      Γ ⊢ t ≡ u : A ->
    Pcm (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
      (gAr_source completed g kn mdecl X) Γ  t u A).
Proof.
  intros wfr hfresh IH hma hXi hfb hX.
  exact (fst (arities_rec_sound_source_par completed univs retro kn mdecl rest φ X wfr hfresh IH hma hXi hfb hX)).
Qed.

Lemma arities_rec_sound {cf : checker_flags} univs retro kn mdecl rest φ (X : vfam) :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro) (block_step g kn (arities_decl mdecl)) ->
  vfam_inv X ->
  fix_blocks (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ) (gAr g kn mdecl X) ->
  (forall u v j idecl args,
     consistent_instance_ext (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
       mdecl.(ind_universes) u ->
     satisfies v (global_ext_constraints
       (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)) ->
     nth_error mdecl.(ind_bodies) j = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false ->
     pars_fit (gAr g kn mdecl X) mdecl (subst_instance_valuation u v) args ->
     fib (bbnd mdecl (subst_instance_valuation u v)) (X (subst_instance_valuation u v)) j args ∈
       𝕍 (lvl (subst_instance_valuation u v) idecl.(ind_sort))) ->
  (forall Γ t T,
    (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ) ⨾ Γ ⊢ t : T ->
    Pty (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
      (gAr g kn mdecl X) Γ t T) ×
  (forall Γ  t u A,
    (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ) ⨾
      Γ ⊢ t ≡ u : A ->
    Pcm (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, φ)
      (gAr g kn mdecl X) Γ  t u A).
Proof.
 exact (arities_rec_sound_source false univs retro kn mdecl rest φ X).
Qed.
Section RelOk.
Context {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (kn : kername) (mdecl : mutual_inductive_body) (rest : global_declarations).
Context (wfr : wf (mk_global_env univs rest retro)) (hfresh : fresh_global kn rest).
Context (IH : realized_env_model (mk_global_env univs rest retro) g).
Context (hud : on_udecl univs mdecl.(ind_universes)).
Context (hoi : on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl).
Context (hrel : rel_block kn mdecl).
Context (hma : realized_env_model (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro) (block_step g kn (arities_decl mdecl))).
Context (hpp : plain_positivity kn mdecl).

Abbreviation Σr := (mk_global_env univs rest retro).
Abbreviation Σa := (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro).
Abbreviation g0 := (block_base (g) kn mdecl).
Abbreviation gT := (gAr g kn mdecl Tfam).
Abbreviation L := (block_lfp (block_base (g) kn mdecl) kn mdecl).
Abbreviation nb := #|mdecl.(ind_bodies)|.

Lemma ro_sndr : (forall Γ t T, (Σr, mdecl.(ind_universes)) ⨾ Γ ⊢ t : T ->
  Pty (Σr, mdecl.(ind_universes)) (g) Γ t T).
Proof. exact (fst (realized_sound_in _ _ (ind_universes mdecl) _ IH wfr eq_refl)). Qed.

Lemma ro_hp : tclosed (declared_name Σr) 0 (List.rev mdecl.(ind_params)).
Proof. exact (wfl_tclosed _ _ ro_sndr _ (onParams hoi)). Qed.

Lemma ro_hnp : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params).
Proof. exact (eq_sym (onNpars hoi)). Qed.

Lemma ro_hctor i idecl k cdecl : nth_error (ind_bodies mdecl) i = Some idecl ->
  nth_error (ind_ctors idecl) k = Some cdecl ->
  ∑ (hb : on_ind_body (lift_typing typing) (Σr, mdecl.(ind_universes)) kn mdecl i idecl) cunivs,
    (nth_error (ind_cunivs hb) k = Some cunivs) ×
    on_constructor (lift_typing typing) (Σr, mdecl.(ind_universes)) kn mdecl i idecl (ind_indices idecl) cdecl cunivs.
Proof.
  intros hn hk.
  have hb := Alli_nth_error _ _ _ _ _ _ (onInductives hoi) hn.
  destruct (All2_nth_error_Some _ _ (onConstructors hb) hk) as [cunivs [hc oc]].
  exact (hb; (cunivs; (hc, oc))).
Qed.

Lemma ro_hpos i idecl k cdecl : nth_error (ind_bodies mdecl) i = Some idecl ->
  nth_error (ind_ctors idecl) k = Some cdecl ->
  postel kn mdecl i (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl i cdecl).
Proof.
  intros hn hk. destruct (ro_hctor i idecl k cdecl hn hk) as [hb [cunivs [_ oc]]].
  eapply postel_of_ctor; [exact (plain_tel_ctor _ _ _ _ _ _ hpp hn hk)|exact oc|].
  eapply comparison_positivity_constructor; [exact hoi|exact hn|exact hk].
Qed.

Lemma ro_hplain i idecl k cdecl : nth_error (ind_bodies mdecl) i = Some idecl ->
  nth_error (ind_ctors idecl) k = Some cdecl -> plain_tel kn (ctel cdecl).
Proof.
  intros hn hk. have h := plain_tel_ctor _ _ _ _ _ _ hpp hn hk.
  unfold ctel, plain_tel. apply Forall_rev. exact (proj1 (proj1 (List.Forall_app _ _ _) h)).
Qed.

(** The constructors' arguments of a relevant body are in its universe. *)
Lemma ro_hq i idecl k cdecl v (hn : nth_error (ind_bodies mdecl) i = Some idecl)
    (hk : nth_error (ind_ctors idecl) k = Some cdecl) :
  satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  forall s, In s (projT1 (projT2 (ro_hctor i idecl k cdecl hn hk))) ->
  forall X, X ∈ interp_sort v s -> X ∈ 𝕍 (lvl v (ind_sort idecl)).
Proof.
  destruct (ro_hctor i idecl k cdecl hn hk) as [hb [cunivs [hcu oc]]]. cbn.
  intros hv hps. pose proof (ind_sorts hb) as [_ [hsm]]. revert hsm hps.
  destruct (ind_sort idecl) as [| |u']; cbn; [discriminate|discriminate|].
  intros hsm _ s hs X hX.
  have hall := proj1 (Forall_forall _ _) hsm cunivs (nth_error_In _ _ hcu).
  have hle := proj1 (Forall_forall _ _) hall s hs.
  destruct hle as [hprop|hle].
  { rw (interp_sort_prop v s hprop) in hX. apply sub_oneS_in_univ. now apply ZFinpower. }
  destruct s as [| |u]; cbn in hle; try contradiction. cbn in hX |- *.
  exact (univ_le_incl (hle v hv) X hX).
Qed.

Lemma ro_rest_agree X : genv_agree (declared_name Σr) (g) (gAr g kn mdecl X).
Proof. exact (gV_agree_rest' univs retro kn mdecl (arities_decl mdecl) rest X hfresh). Qed.

Lemma ro_rest_agree' R : genv_agree (declared_name Σr) (gV g0 kn mdecl R) (g).
Proof. exact (gV_agree_rest univs retro kn mdecl rest R hfresh). Qed.

Lemma ro_ptel g1 g2 w :
  genv_agree (declared_name Σr) g1 (g) -> genv_agree (declared_name Σr) g2 (g) ->
  tagree g1 w g2 w (ptel mdecl).
Proof.
  intros h1 h2. apply (tagree_tclosed (declared_name Σr) _ _ w 0); [|exact ro_hp].
  exact (genv_agree_trans _ _ _ _ h1 (genv_agree_sym _ _ _ h2)).
Qed.

(** The parameters' values satisfy the parameters' context in the arities,
    read off any family. *)
Lemma ro_psat X w pv :
  satisfies w (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
  tsat (gAr g kn mdecl X) w (ptel mdecl) junk pv ->
  sat_ctx (gAr g kn mdecl X) w (penv (gAr g kn mdecl X) w mdecl pv) (ind_params mdecl).
Proof.
  intros hv hs.
  have ha := ro_ptel (gAr g kn mdecl X) (g) w
               (genv_agree_sym _ _ _ (ro_rest_agree X)) (genv_agree_refl _ _).
  have hfr := tsat_agree _ _ _ _ _ _ _ _ ha (fun _ => eqS_refl _) hs.
  have h := params_sat _ _ ro_sndr _ w pv (onParams hoi) hv hfr.
  apply (sat_ctx_genv _ _ _ _ _ _ (ro_rest_agree X) ro_hp) in h.
  refine (sat_ctx_ext _ _ _ _ _ _ h). intros i. apply sym. exact (penv_agree _ _ _ _ _ _ ha i).
Qed.

(** The arities read off the trivial family are sound. *)
Lemma ro_sndT :
  (forall Γ t T, (Σa, mdecl.(ind_universes)) ⨾ Γ ⊢ t : T -> Pty (Σa, mdecl.(ind_universes)) gT Γ t T) ×
  (forall Γ  t u A, (Σa, mdecl.(ind_universes)) ⨾ Γ ⊢ t ≡ u : A ->
     Pcm (Σa, mdecl.(ind_universes)) gT Γ  t u A).
Proof.
  apply (arities_rec_sound univs retro kn mdecl rest _ Tfam wfr hfresh IH hma Tfam_inv
    (fix_blocks_of_checks (_, _) _ (kernel_fix_checks_ok _))).
  intros u v j idecl args _ _ _ _ _. apply sub_oneS_in_univ.
  intros x hx. apply ZFincomp in hx. apply in_oneS. exact (sndS hx).
Qed.

Lemma ro_hTbot v γ ind u l x : inductive_mind ind = kn -> x ∈ interp gT v γ (tInd ind u l) -> x ≡ ∅.
Proof.
  intros hk hx. cbn in hx. rw hk eqb_refl in hx. apply ZFincomp in hx. exact (sndS hx).
Qed.

Lemma ro_hbotT v γ ind u l : inductive_mind ind = kn -> inductive_ind ind < nb ->
  ∅ ∈ interp gT v γ (tInd ind u l).
Proof.
  intros hk hj. cbn. rw hk eqb_refl. apply ZFincomp. split; [|reflexivity].
  unfold bbnd. destruct (nth_error (ind_bodies mdecl) (inductive_ind ind)) as [idecl|] eqn:e.
  - destruct Sort.is_propositional; [exact empty_in_oneS|apply empty_in_univ].
  - apply nth_error_None in e. lia.
Qed.

Lemma ro_hag R : genv_agree (fun c => negb (kn == c)) (gV g0 kn mdecl R) gT.
Proof.
  have fr : forall c, negb (kn == c) -> (c == kn) = false.
  { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
  split; [|split; [|split]]; cbn; try (intros; reflexivity).
  - intros ind u w args h. now rw (fr _ h).
  - intros ind k u w args h. unfold ctor_of. now rw (fr _ h).
  - intros ind k u w pv cv h. unfold branch_of. now rw (fr _ h).
Qed.

Lemma ro_kctor c cdecl : kctor mdecl c = Some cdecl ->
  ∑ j idecl k, (nth_error mdecl.(ind_bodies) j = Some idecl) × (nth_error idecl.(ind_ctors) k = Some cdecl).
Proof.
  unfold kctor. destruct nth_error as [idecl|] eqn:hj; [|discriminate]. intros hk.
  exact (_; (idecl; (_; (hj, hk)))).
Qed.

Lemma ro_hrel c cdecl : kctor mdecl c = Some cdecl ->
  rec_args_strong kn mdecl [] (ctel cdecl) /\
  Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) (ctel cdecl).
Proof.
  intros hc. destruct (ro_kctor c cdecl hc) as [j [idecl [k [hj hk]]]].
  destruct (rel_block_body _ _ _ _ hrel hj) as [_ h].
  eapply Forall_forall in h; [|exact (nth_error_In _ _ hk)]. destruct h as [h1 h2].
  split; [exact (rec_args_of_positive _ _ _ _ (ro_hpos _ _ _ _ hj hk) h2 (ro_hplain _ _ _ _ hj hk))|]. unfold ctel. now apply Forall_rev.
Qed.

Lemma ro_hrelv j idecl : nth_error mdecl.(ind_bodies) j = Some idecl ->
  Sort.is_propositional idecl.(ind_sort) = false.
Proof. intros hj. exact (proj1 (rel_block_body _ _ _ _ hrel hj)). Qed.

Definition ro_Gd (w : valuation) : Prop :=
  vagree w (wabs mdecl w) /\ satisfies w (global_ext_constraints (Σa, mdecl.(ind_universes))).

Lemma ro_Gd_inv w w' : vagree w w' -> ro_Gd w -> ro_Gd w'.
Proof.
  intros hw [h1 h2]. split; [|exact (satisfies_vagree _ _ _ hw h2)].
  exact (vagree_trans' _ _ _ (vagree_sym' _ _ hw) (vagree_trans' _ _ _ h1 (wabs_vagree _ _ _ hw))).
Qed.

(** ** The parameters of the recursive arguments fit *)

Lemma ro_gTok : genv_ok gT.
Proof. exact (gV_ok _ kn mdecl (block_base_ok _ kn _ ((rm_ok _ _ IH))) Tfam Tfam_inv). Qed.

(** What the typing of a recursive argument's conclusion says of its
    arguments and its type of the block, within the universe [n]: the
    parameters fit, read at the block's own instance, and the type's
    universe is included in [𝕍 n]. *)
Definition ro_Fit (n : nat) (v : valuation) (j : nat) (al : list ZFSet) : SProp :=
  pars_fit gT mdecl (wabs mdecl v) al ∧ (interp_sort (wabs mdecl v) (ksort mdecl j) ⊂ 𝕍 n).

Lemma ro_hleaf n Γ ind l T v γ : inductive_mind ind = kn ->
  (Σa, mdecl.(ind_universes)) ⨾ Γ ⊢ tInd ind (abstract_ind_instance mdecl) l : T ->
  satisfies v (global_ext_constraints (Σa, mdecl.(ind_universes))) -> sat_ctx gT v γ Γ ->
  (∀ X ∈ interp gT v γ T, X ∈ 𝕍 n) ->
  ro_Fit n v (inductive_ind ind) (map (interp gT v γ) l).
Proof.
  intros hk ht hv hγ hTn.
  destruct (ind_tsat _ gT (fst ro_sndT) (snd ro_sndT) _ _ _ _ _ ht) as [m [idecl [hd [hlen [[hs] [hT]]]]]].
  have hcl := rm_closed _ _ hma _ _ _ hd.
  destruct (declared_minductive_cons_inv univs retro kn _ rest _ _ hfresh (proj1 hd)) as [[_ e]|[hne _]];
    [|contradiction].
  injection e as e. subst m.
  set (av := map (interp gT v γ) l).
  split.
  - destruct (ind_telescope_split gT ro_gTok v _ _ idecl γ av (ic_npars _ _ _ hcl) (hs v γ hv hγ)) as [hp _].
    have hpf := params_fit (Σa, mdecl.(ind_universes)) gT _ _ γ _ (ic_params _ _ _ hcl) hp.
    split; [|exact hpf].
    have hlen' : (arities_decl mdecl).(ind_npars) <= #|av|.
    { unfold av. rw length_map hlen (ic_npars _ _ _ hcl).
      unfold ind_telescope. rw context_assumptions_rev context_assumptions_subst_instance.
      rw context_assumptions_app. lia. }
    cbn in hlen'. destruct (Nat.leb_spec mdecl.(ind_npars) #|av|); [exact ttS|lia].
  - intros X hX. apply hTn. refine (transpS (fun Y => X ∈ Y) (sym (hT v γ hv hγ)) _).
    have hj := proj2 hd. unfold arities_decl in hj. cbn [ind_bodies] in hj. rw nth_error_map in hj.
    unfold ksort in hX. destruct (nth_error (ind_bodies mdecl) (inductive_ind ind)) as [idecl0|]; [|discriminate].
    injection hj as <-. cbn [ind_sort arities_body]. unfold wabs in hX.
    unfold interp_sort in hX |- *. rw subst_instance_sort_val'. exact hX.
Qed.

Lemma ro_ksort_rel j : Sort.is_propositional (ksort mdecl j) = false.
Proof.
  unfold ksort. destruct (nth_error (ind_bodies mdecl) j) eqn:hj; [exact (ro_hrelv _ _ hj)|reflexivity].
Qed.

(** The level of each type of the block. *)
Definition ro_nlv (w : valuation) (j : nat) : nat := lvl w (ksort mdecl j).

(** The typing of the constructors' arguments, in the universe of the
    constructor's type, with the fitting of the parameters of the recursive
    arguments' conclusions and the inclusion of their types' universes. *)
Lemma ro_htallf_body w pv c cdecl : ro_Gd w -> #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat gT w (ptel mdecl) junk pv -> kctor mdecl c = Some cdecl ->
  tallD gT w (QTf kn gT w (ro_nlv w (kbd mdecl c)) nb (abstract_ind_instance mdecl) (kFit gT mdecl w (ro_nlv w) c))
    (ctel cdecl) (kE0 mdecl gT w pv).
Proof.
  intros [hw hv] hpv hs hc. unfold kctor in hc.
  destruct (nth_error (ind_bodies mdecl) (c / kbound mdecl)) as [idecl|] eqn:hj; [|discriminate].
  assert (el : ro_nlv w (kbd mdecl c) = lvl w (ind_sort idecl)) by (unfold ro_nlv, ksort, kbd; now rw hj).
  have hq := ro_hq _ idecl _ cdecl w hj hc hv (ro_hrelv _ _ hj).
  destruct (ro_hctor _ idecl _ cdecl hj hc) as [hb [cunivs [hcu oc]]]. cbn in hq.
  rw el.
  apply (sorts_ctx_tallD _ gT (fst ro_sndT) _ _ _ _ (on_cargs oc) w hv); [|exact (ro_psat Tfam w pv hv hs)].
  intros Γ' t s ht hs' E hE.
  have hct := fun hr => canon_typed' _ gT (fst ro_sndT) (snd ro_sndT) kn nb (lvl w (ind_sort idecl))
                          (abstract_ind_instance mdecl) (ro_Fit (lvl w (ind_sort idecl))) ro_hbotT
                          (ro_hleaf (lvl w (ind_sort idecl))) t Γ' (tSort s) hr ht.
  split; [split|].
  - destruct (fst ro_sndT _ _ _ ht) as [_ [hm]]. exact (hq s hs' _ (hm w E hv hE)).
  - intros hr. destruct (hct hr) as [hcn].
    destruct (hcn w E hv hE (fun X hX => hq s hs' X hX)) as [h1 [h2 _]]. split; [exact h1|exact h2].
  - intros hps e he. destruct (hct (pos_shape_rtype _ _ _ _ hps)) as [hcn].
    destruct (sndS (sndS (hcn w E hv hE (fun X hX => hq s hs' X hX))) hps e he) as [hf hl].
    split; [exact (pars_fit_vagree _ _ _ _ _ ro_gTok (vagree_sym' _ _ hw) hf)|].
    rw el. intros X hX. apply hl. unfold ro_nlv in hX.
    rw -(interp_sort_relevant' w _ (ro_ksort_rel _)) in hX.
    unfold interp_sort in hX |- *. rw (to_csort_agree _ _ _ hw) in hX. exact hX.
Qed.

(** The values of the block are bounded by a family indexed by the paths
    of reachable parameters, at any parameters that fit, in any universe
    [𝕍 n], for the types of the block in [𝕍 n]. *)
Lemma ro_kbound' w pv0 n : ro_Gd w -> #|pv0| = context_assumptions mdecl.(ind_params) ->
  tsat gT w (ptel mdecl) junk pv0 ->
  exS (nat -> ZFSet -> nat -> ZFSet) (fun Sb => (forall k ρ j, Sb k ρ j ∈ 𝕍 n) ∧
    kclosed' kn mdecl gT w pv0 (ro_nlv w) n Sb).
Proof.
  intros hG hpv0 hfit0.
  exact (kbound_exists' kn mdecl gT w pv0 (ro_nlv w) n ro_hnp ro_hTbot
           (fun c cdecl hc => rec_args_ptypes _ _ _ _ (proj1 (ro_hrel c cdecl hc)))
           (fun pv c cdecl hpv hs hc => ro_htallf_body w pv c cdecl hG hpv hs hc) hpv0 hfit0).
Qed.

(** The fibres of the block's least fixed point are in their universe, where
    the typing of the constructors' arguments is known. *)
Lemma ro_hX u v j idecl args :
  consistent_instance_ext (Σa, mdecl.(ind_universes)) mdecl.(ind_universes) u ->
  satisfies v (global_ext_constraints (Σa, mdecl.(ind_universes))) ->
  nth_error mdecl.(ind_bodies) j = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false ->
  pars_fit (gAr g kn mdecl L) mdecl (subst_instance_valuation u v) args ->
  fib (bbnd mdecl (subst_instance_valuation u v)) (L (subst_instance_valuation u v)) j args ∈
    𝕍 (lvl (subst_instance_valuation u v) idecl.(ind_sort)).
Proof.
  intros hu hv hj _ [hle hp].
  set (w := subst_instance_valuation u v).
  have hG : ro_Gd w.
  { split; [exact (wabs_normal mdecl u v (consistent_instance_length hu))|].
    exact (instance_valuation_satisfies Σa Σr _ _ u v wfr eq_refl hud hu hv). }
  destruct (Nat.leb_spec mdecl.(ind_npars) #|args|) as [hle'|]; [|destruct hle].
  set (pv := firstn mdecl.(ind_npars) args) in *.
  have hnp := ro_hnp.
  have hpv : #|pv| = context_assumptions mdecl.(ind_params) by (unfold pv; rw length_firstn; lia).
  have hpT := tsat_agree _ _ _ _ _ _ _ _
                (ro_ptel (gAr g kn mdecl L) gT w (genv_agree_sym _ _ _ (ro_rest_agree L))
                   (genv_agree_sym _ _ _ (ro_rest_agree Tfam))) (fun _ => eqS_refl _) hp.
  set (n := lvl w idecl.(ind_sort)).
  assert (hjn : 𝕍 (ro_nlv w j) ⊂ 𝕍 n) by (unfold ro_nlv, ksort; rw hj; intros X hX; exact hX).
  destruct (ro_kbound' w pv n hG hpv hpT) as [Sb [hSs hScl]].
  assert (hroot : ∅ ∈ kPaths kn mdecl gT w pv (ro_nlv w) n 0) by (cbn; apply inSetSingl; reflexivity).
  assert (hend : kpv kn mdecl gT w pv 0 ∅ ≡ pv) by (unfold kpv; cbn [kend]; rw hnp -hpv; apply dec_enc).
  assert (hsub : fib (bbnd mdecl w) (L w) j args ⊂ Sb 0 ∅ j).
  { intros x hx. apply ZFincomp in hx. destruct hx as [_ hx].
    refine (lfp_in_closed kn mdecl g0 gT ro_nlv (block_base_ok _ kn mdecl ((rm_ok _ _ IH))) ro_hnp
              (fun R R' w => ro_ptel _ _ w (ro_rest_agree' R) (ro_rest_agree' R')) ro_hpos
              (fun c u v => eqS_refl _) ro_hag
              (fun R w => ro_ptel _ _ w (ro_rest_agree' R) (genv_agree_sym _ _ _ (ro_rest_agree Tfam)))
              ro_hrel ro_hrelv ro_Gd ro_Gd_inv (fun w hw => proj1 hw) ro_htallf_body w j args x pv n 0 ∅ Sb
              hG hjn hpv hpT hroot hend hScl hx). }
  exact (sub_in_univ _ _ _ hsub (hSs 0 ∅ j)).
Qed.

(** The same for a family below the fixed point. *)
Lemma ro_hX_le R (hRl : vfam_le R L) u v j idecl args :
  consistent_instance_ext (Σa, mdecl.(ind_universes)) mdecl.(ind_universes) u ->
  satisfies v (global_ext_constraints (Σa, mdecl.(ind_universes))) ->
  nth_error mdecl.(ind_bodies) j = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false ->
  pars_fit (gAr g kn mdecl R) mdecl (subst_instance_valuation u v) args ->
  fib (bbnd mdecl (subst_instance_valuation u v)) (R (subst_instance_valuation u v)) j args ∈
    𝕍 (lvl (subst_instance_valuation u v) idecl.(ind_sort)).
Proof.
  intros hu hv hj hnp0 [hle hp].
  refine (sub_in_univ _ _ _ _ (ro_hX u v j idecl args hu hv hj hnp0 _)).
  - intros x hx. apply ZFincomp in hx. destruct hx as [hx1 hx2].
    apply ZFincomp. split; [exact hx1|exact (hRl _ _ _ _ hx2)].
  - split; [exact hle|].
    exact (tsat_agree _ _ _ _ _ _ _ _
             (ro_ptel (gAr g kn mdecl R) (gAr g kn mdecl L) _ (genv_agree_sym _ _ _ (ro_rest_agree R))
                (genv_agree_sym _ _ _ (ro_rest_agree L))) (fun _ => eqS_refl _) hp).
Qed.

Lemma ro_sndL :
  (forall Γ t T, (Σa, mdecl.(ind_universes)) ⨾ Γ ⊢ t : T ->
     Pty (Σa, mdecl.(ind_universes)) (gAr g kn mdecl L) Γ t T) ×
  (forall Γ  t u A, (Σa, mdecl.(ind_universes)) ⨾ Γ ⊢ t ≡ u : A ->
     Pcm (Σa, mdecl.(ind_universes)) (gAr g kn mdecl L) Γ  t u A).
Proof. exact (arities_rec_sound univs retro kn mdecl rest _ L wfr hfresh IH hma (block_lfp_inv _ kn mdecl)
  (fix_blocks_of_checks (_, _) _ (kernel_fix_checks_ok _)) ro_hX). Qed.

Lemma ro_hag' R : genv_agree (fun c => negb (kn == c)) (gV g0 kn mdecl R) (gAr g kn mdecl R).
Proof.
  have fr : forall c, negb (kn == c) -> (c == kn) = false.
  { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
  split; [|split; [|split]]; cbn; try (intros; reflexivity).
  - intros ind k u w args h. unfold ctor_of. now rw (fr _ h).
  - intros ind k u w pv cv h. unfold branch_of. now rw (fr _ h).
Qed.

(** The constructors' arguments are in the block's universe, read in the
    block's own interpretation. *)
Lemma rel_small_le R (hRi : vfam_inv R) (hRl : vfam_le R L) i idecl k cdecl v pv :
  nth_error mdecl.(ind_bodies) i = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat (gV g0 kn mdecl R) v (ptel mdecl) junk pv ->
  tsmall (gV g0 kn mdecl R) v (lvl v idecl.(ind_sort)) (ctel cdecl) (penv (gV g0 kn mdecl R) v mdecl pv).
Proof.
  intros hn hk hv hps hpv hs.
  have hsR := arities_rec_sound univs retro kn mdecl rest _ R wfr hfresh IH hma hRi
                (fix_blocks_of_checks (_, _) _ (kernel_fix_checks_ok _)) (ro_hX_le R hRl).
  have hq := ro_hq i idecl k cdecl v hn hk hv hps.
  destruct (ro_hctor i idecl k cdecl hn hk) as [hb [cunivs [hcu oc]]]. cbn in hq.
  have ha := ro_ptel (gV g0 kn mdecl R) (gAr g kn mdecl R) v (ro_rest_agree' R)
               (genv_agree_sym _ _ _ (ro_rest_agree R)).
  have hsA := tsat_agree _ _ _ _ _ _ _ _ ha (fun _ => eqS_refl _) hs.
  have ht := sorts_ctx_tall _ _ (fst hsR) _ _ _ _ (on_cargs oc) v hv hq _ (ro_psat R v pv hv hsA).
  have hsm := tall_tsmall _ _ _ _ _ ht.
  destruct (rel_block_body _ _ _ _ hrel hn) as [_ hc].
  eapply Forall_forall in hc; [|exact (nth_error_In _ _ hk)]. destruct hc as [hl hok].
  have hok' := rec_args_of_positive _ _ _ _ (ro_hpos _ _ _ _ hn hk) hok (ro_hplain _ _ _ _ hn hk).
  refine (tsmall_agreeA _ _ _ _ _ _ _ _ _ (fun i => sym (penv_agree _ _ _ _ _ _ ha i)) hsm).
  apply (tagreeA_rec kn mdecl _ _ v []).
  - intros c u v'. reflexivity.
  - exact (genv_agree_sym _ _ _ (ro_hag' R)).
  - intros ind u v' args. reflexivity.
  - exact hok'.
  - unfold ctel. now apply Forall_rev.
Qed.

Lemma rel_small i idecl k cdecl v pv :
  nth_error mdecl.(ind_bodies) i = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat (gV g0 kn mdecl L) v (ptel mdecl) junk pv ->
  tsmall (gV g0 kn mdecl L) v (lvl v idecl.(ind_sort)) (ctel cdecl) (penv (gV g0 kn mdecl L) v mdecl pv).
Proof. exact (rel_small_le L (block_lfp_inv _ kn mdecl) (fun _ _ _ _ h => h) i idecl k cdecl v pv). Qed.

(** The constructors' arguments that are proofs hold the one proof, read in
    the block's own interpretation. *)
Lemma rel_field_prop i idecl k cdecl v pv bs :
  nth_error mdecl.(ind_bodies) i = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
  satisfies v (global_ext_constraints (Σr, mdecl.(ind_universes))) ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat (gV g0 kn mdecl L) v (ptel mdecl) junk pv ->
  #|bs| = context_assumptions cdecl.(cstr_args) ->
  tsat (gV g0 kn mdecl L) v (ctel cdecl) (penv (gV g0 kn mdecl L) v mdecl pv) bs ->
  forall j, j < #|bs| -> Sort.is_propositional (nth j (asorts cdecl.(cstr_args)) Sort.type0) ->
  nth j bs ∅ ≡ ∅.
Proof.
  intros hn hk hv hpv hs hbl hbs j hj hjs.
  destruct (ro_hctor i idecl k cdecl hn hk) as [hb [cunivs [hcu oc]]].
  have ha := ro_ptel (gV g0 kn mdecl L) (gAr g kn mdecl L) v (ro_rest_agree' L)
               (genv_agree_sym _ _ _ (ro_rest_agree L)).
  have hsA := tsat_agree _ _ _ _ _ _ _ _ ha (fun _ => eqS_refl _) hs.
  destruct (rel_block_body _ _ _ _ hrel hn) as [_ hc].
  eapply Forall_forall in hc; [|exact (nth_error_In _ _ hk)]. destruct hc as [hl hok].
  have hok' := rec_args_of_positive _ _ _ _ (ro_hpos _ _ _ _ hn hk) hok (ro_hplain _ _ _ _ hn hk).
  assert (hag : tagreeA (gV g0 kn mdecl L) v (gAr g kn mdecl L) v (ctel cdecl)).
  { apply (tagreeA_rec kn mdecl _ _ v []).
    - intros c u v'. reflexivity.
    - exact (ro_hag' L).
    - intros ind u v' args. reflexivity.
    - exact hok'.
    - unfold ctel. now apply Forall_rev. }
  have hbA := tsat_agreeA _ _ _ _ _ _ _ _ hag (fun i => penv_agree _ _ _ _ _ _ ha i) hbs.
  exact (sorts_ctx_props _ _ (fst ro_sndL) _ _ _ (on_cargs oc) v _ bs hv (ro_psat L v pv hv hsA) hbA hbl j hj hjs).
Qed.

End RelOk.
(** A block whose constructors are checked against its arities. *)
(** The scope closedness of a typed block, [bo_closed] of [block_ok]: it
    follows from the typing alone, plain or nested. *)
Lemma ind_closed_typed {cf : checker_flags} univs retro kn mdecl rest :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs mdecl.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl ->
  forall i idecl, nth_error mdecl.(ind_bodies) i = Some idecl ->
  ind_closed (fun c => (kn == c) || declared_name (mk_global_env univs rest retro) c) mdecl idecl.
Proof.
  intros wfr hfresh IH hud hoi i idecl hn.
  destruct (realized_sound_in _ _ (ind_universes mdecl) _ IH wfr eq_refl) as [sndr _].
  have hp := wfl_tclosed _ _ sndr _ (onParams hoi).
  have hma := env_model_cons univs retro kn (InductiveDecl (arities_decl mdecl)) rest
                (mk_global_env univs rest retro) wfr eq_refl hfresh IH
                (or_introl (variant_arities kn mdecl),
                 block_ok_arities univs retro kn mdecl rest wfr IH hud hoi).
  destruct (realized_sound_in _ _ (ind_universes mdecl) _ hma wfr eq_refl) as [snda _].
  split; [exact (eq_sym (onNpars hoi))|exact (tclosed_impl _ _ _ _ (fun c h => or_right kn c _ h) hp)|].
  apply Forall_forall. intros cdecl hin. destruct (In_nth_error _ _ hin) as [k hk].
  have hb := Alli_nth_error _ _ _ _ _ _ (onInductives hoi) hn.
  destruct (All2_nth_error_Some _ _ (onConstructors hb) hk) as [cunivs [_ oc]].
  split; [|split].
  - exact (tclosed_impl _ _ _ _ (fun c h => h) (sorts_tclosed _ _ snda _ _ _ (on_cargs oc))).
  - eapply (ctx_inst_forallb _ _ _ _ (on_cindices oc)). intros t U hj.
    destruct (snda _ _ _ hj.1) as [hw _]. rw app_context_length in hw.
    exact (wfm_impl _ _ _ _ (fun c h => h) hw).
  - have hl := ctx_inst_length (on_cindices oc).
    rw context_assumptions_rev context_assumptions_lift_context in hl. exact hl.
Qed.

Lemma arities_ind_empty_g kn mdecl ind u w a :
  ind.(inductive_mind) = kn ->
  (block_step g kn (arities_decl mdecl)).(g_ind) ind u w a ≡ ∅.
Proof.
  intros e. unfold block_step. cbn [g_ind]. unfold ind_of. rw e eqb_refl.
  rw (variant_block_noocc _ _ (variant_arities kn mdecl)). cbn [arities_decl ind_bodies]. rw nth_error_map.
  destruct (nth_error (ind_bodies mdecl) (inductive_ind ind)) as [idecl0|]; cbn [option_map]; [|reflexivity].
  apply ZFext; intros x hx; [|destruct (ZFinempty _ hx)].
  apply ZFincomp in hx; destruct hx as [hx _].
  destruct (ZFinempty _ (transpS (fun s => x ∈ s)
    (ind_sem_empty _ (arities_decl mdecl) (arities_body idecl0) _ _ a eq_refl) hx)).
Qed.

Lemma block_ok_of {cf : checker_flags} univs retro kn mdecl rest :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs mdecl.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl ->
  supported_decl kn mdecl -> plain_decl kn mdecl ->
  block_ok (mk_global_env univs rest retro) g kn mdecl.
Proof.
  intros wfr hfresh IH hud hoi hsup [hpp hspe].
  destruct (realized_sound_in _ _ (ind_universes mdecl) _ IH wfr eq_refl) as [sndr _].
  have hp := wfl_tclosed _ _ sndr _ (onParams hoi).
  have hma := env_model_cons univs retro kn (InductiveDecl (arities_decl mdecl)) rest
                (mk_global_env univs rest retro) wfr eq_refl hfresh IH
                (or_introl (variant_arities kn mdecl),
                 block_ok_arities univs retro kn mdecl rest wfr IH hud hoi).
  destruct (realized_sound_in _ _ (ind_universes mdecl) _ hma wfr eq_refl) as [snda _].
  pose proof (genv_agree_sym _ _ _ (genv_agree_fresh (g:=g) univs retro kn
                (InductiveDecl (arities_decl mdecl)) rest hfresh)) as hra.
  pose proof (genv_agree_other (g:=g) kn (InductiveDecl (arities_decl mdecl)) rest) as har.
  assert (hctor : forall i idecl k cdecl, nth_error (ind_bodies mdecl) i = Some idecl ->
    nth_error (ind_ctors idecl) k = Some cdecl ->
    ∑ (hb : on_ind_body (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes))
                kn mdecl i idecl) cunivs,
      (nth_error (ind_cunivs hb) k = Some cunivs) ×
      on_constructor (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes))
        kn mdecl i idecl (ind_indices idecl) cdecl cunivs).
  { intros i idecl k cdecl hn hk.
    have hb := Alli_nth_error _ _ _ _ _ _ (onInductives hoi) hn.
    destruct (All2_nth_error_Some _ _ (onConstructors hb) hk) as [cunivs [hc oc]].
    exact (hb; (cunivs; (hc, oc))). }
  assert (hpos : forall i idecl k cdecl, nth_error (ind_bodies mdecl) i = Some idecl ->
    nth_error (ind_ctors idecl) k = Some cdecl ->
    postel kn mdecl i (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl i cdecl)).
  { intros i idecl k cdecl hn hk. destruct (hctor i idecl k cdecl hn hk) as [hb [cunivs [_ oc]]].
    eapply postel_of_ctor; [exact (plain_tel_ctor _ _ _ _ _ _ hpp hn hk)|exact oc|].
    eapply comparison_positivity_constructor; [exact hoi|exact hn|exact hk]. }
  assert (hpsat : forall v pv,
    satisfies v (global_ext_constraints (mk_global_env univs rest retro, mdecl.(ind_universes))) ->
    tsat (g) v (ptel mdecl) junk pv ->
    sat_ctx (block_step g kn (arities_decl mdecl)) v
      (penv (g) v mdecl pv) (ind_params mdecl)).
  { intros v pv hv hf. apply (sat_ctx_genv _ _ _ _ _ _ hra hp).
    exact (params_sat _ _ sndr _ v pv (onParams hoi) hv hf). }
  assert (hvc : forall i idecl k cdecl, block_noocc kn mdecl = true ->
    nth_error (ind_bodies mdecl) i = Some idecl -> nth_error (ind_ctors idecl) k = Some cdecl ->
    Forall (fun d => no_ind_occ kn d.(decl_type) /\ option_default (no_ind_occ kn) d.(decl_body) true)
      (ctel cdecl)).
  { intros i idecl k cdecl hno hn hk. have hv := block_noocc_ctors _ _ _ _ hno hn.
    eapply Forall_forall in hv; [|exact (nth_error_In _ _ hk)].
    unfold ctel. apply Forall_rev. exact (proj1 hv). }
  assert (hctel : forall i idecl k cdecl v, block_noocc kn mdecl = true ->
    nth_error (ind_bodies mdecl) i = Some idecl -> nth_error (ind_ctors idecl) k = Some cdecl ->
    tagree (block_step g kn (arities_decl mdecl)) v (g) v (ctel cdecl)).
  { intros i idecl k cdecl v hno hn hk.
    exact (tagree_noocc (block_step g kn (arities_decl mdecl)) (g) _ kn _
             (fun c u v => eqS_refl _) har (hvc i idecl k cdecl hno hn hk)). }
  assert (hpg : forall v, tagree (g) v (block_step g kn mdecl) v
                            (ptel mdecl)).
  { intros v. exact (tagree_tclosed _ _ _ v 0 _
      (genv_agree_sym _ _ _ (genv_agree_fresh (g:=g) univs retro kn (InductiveDecl mdecl) rest hfresh)) hp). }
  assert (hcself : forall i idecl k cdecl v, block_noocc kn mdecl = true ->
    nth_error (ind_bodies mdecl) i = Some idecl -> nth_error (ind_ctors idecl) k = Some cdecl ->
    tagree (g) v (block_step g kn mdecl) v (ctel cdecl)).
  { intros i idecl k cdecl v hno hn hk.
    exact (tagree_noocc (g) (block_step g kn mdecl) _ kn _
             (fun c u v => eqS_refl _)
             (genv_agree_sym _ _ _ (genv_agree_other (g:=g) kn (InductiveDecl mdecl) rest))
             (hvc i idecl k cdecl hno hn hk)). }
  (** The arguments of a constructor of a proposition with singleton
      elimination are the one proof. *)
  assert (hsingle : forall i idecl (s : sort) cdecl v pv bs,
    nth_error mdecl.(ind_bodies) i = Some idecl ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    satisfies v (global_ext_constraints (mk_global_env univs rest retro, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat (block_step g kn mdecl) v (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat (block_step g kn mdecl) v (ctel cdecl)
      (penv (block_step g kn mdecl) v mdecl pv) bs ->
    Box (all_in (fun x => x ≡ ∅) bs)).
  { intros i idecl s cdecl v pv bs hn hip hs hel hk hv hpv hf hbl hbs. constructor.
  destruct (hctor i idecl 0 cdecl hn hk) as [hb [cunivs [hcu oc]]].
  destruct (singleton_elim_body _ _ _ _ _ _ hb hspe hn hip hs hel) as [e|[ss [e hss]]];
    rw e in hcu; cbn in hcu; [discriminate|]. injection hcu as ->.
  assert (hq : forall s, In s cunivs -> forall X, X ∈ interp_sort v s -> X ∈ 𝒫 oneS).
  { intros s' hs' X hX. rw interp_sort_prop in hX; [|exact hX].
    exact (proj1 (forallb_forall _ _) hss s' hs'). }
  have hfr := tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hpg v)) (fun _ => eqS_refl _) hf.
  have hbl' : #|bs| = context_assumptions (ctel cdecl) by (unfold ctel; now rw context_assumptions_rev).
  destruct (block_noocc kn mdecl) eqn:hno.
  + pose proof (sorts_ctx_tall _ _ snda _ _ _ _ (on_cargs oc) v hv hq _ (hpsat v pv hv hfr)) as ht.
    pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hcself i idecl 0 cdecl v eq_refl hn hk))
                  (fun i => sym (penv_agree _ _ _ _ _ _ (hpg v) i)) hbs) as hbr.
    pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hctel i idecl 0 cdecl v eq_refl hn hk))
                  (fun i => eqS_refl _) hbr) as hba.
    exact (tall_empty _ _ _ _ _ ht hba hbl').
  + destruct (supported_rec _ _ hsup hno) as [hpb|hrb];
      [|exfalso; now rw (rel_block_relevant _ _ _ _ hrb hn) in hip].
    have hall : forall j id, nth_error (ind_bodies mdecl) j = Some id -> Sort.is_propositional id.(ind_sort)
      by (intros j id hj; exact (proj1 (prop_block_body _ _ _ _ hpb hj))).
    set (gA := gV (block_base (g) kn (arities_decl mdecl)) kn mdecl
                 (block_lfp (block_base (g) kn mdecl) kn mdecl)).
    have snd' := fst (arities_rec_sound univs retro kn mdecl rest (ind_universes mdecl)
                        (block_lfp (block_base (g) kn mdecl) kn mdecl) wfr hfresh IH hma
                        (block_lfp_inv _ kn mdecl)
                        (fix_blocks_of_checks (_, _) _ (kernel_fix_checks_ok _))
                        (fun u v j idecl args _ _ hj hp _ => match eq_true_false_abs _ (hall j idecl hj) hp with end)).
    assert (hgA : genv_agree (declared_name (mk_global_env univs rest retro)) (g) gA)
      by exact (gV_agree_rest' univs retro kn mdecl (arities_decl mdecl) rest _ hfresh).
    have hpsatA := sat_ctx_genv _ _ _ _ _ _ hgA hp (params_sat _ _ sndr _ v pv (onParams hoi) hv hfr).
    pose proof (sorts_ctx_tall _ _ snd' _ _ _ _ (on_cargs oc) v hv hq _ hpsatA) as ht.
    (* the constructor's arguments, read in the arities at the fixed point *)
    have hca : context_assumptions (ptel mdecl) = #|pv| by (unfold ptel; rw context_assumptions_rev; lia).
    have hskip : skipn (context_assumptions (ptel mdecl)) (pv ++ bs) = bs
      by (rw hca; apply skipn_all_app).
    rw (block_step_rec g kn mdecl hno) in hf hbs.
    set (gS := gV (block_base (g) kn mdecl) kn mdecl
                 (block_lfp (block_base (g) kn mdecl) kn mdecl)) in hf, hbs.
    assert (htot : tsat gS v (ptel mdecl ++ ctel cdecl) junk (pv ++ bs)).
    { apply tsat_app. split.
      - exact (sndS (tsat_args_app_iff _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca)) hf).
      - rw hskip. refine (tsat_ext _ _ _ _ _ _ _ hbs). intros n.
        unfold penv. apply sym. exact (tenv_args_app _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca) n). }
    assert (hagS : genv_agree (fun c => negb (kn == c)) gS gA).
    { have fr : forall c, negb (kn == c) -> (c == kn) = false.
      { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
      split; [|split; [|split]]; cbn; try (intros; reflexivity).
      - intros ind k u w args h. unfold ctor_of. now rw (fr _ h).
      - intros ind k u w pv' cv h. unfold branch_of. now rw (fr _ h). }
    destruct (postel_sub2 kn mdecl gS gA v (fun _ _ _ => eqS_refl _) hagS
                (fun ind args hk' x hx => hx) i _ _ (hpos i idecl 0 cdecl hn hk) _ _ _ eq_refl junk (pv ++ bs))
      as [hm _].
    pose proof (hm htot) as htotA. apply tsat_app in htotA. destruct htotA as [_ hsA].
    rw hskip in hsA.
    assert (hpA : tagree gA v (g) v (ptel mdecl))
      by exact (tagree_tclosed _ _ _ v 0 _ (genv_agree_sym _ _ _ hgA) hp).
    assert (henv : forall n, tenv gA v (ptel mdecl) junk (pv ++ bs) n ≡ penv (g) v mdecl pv n).
    { intros n. refine (trans (tenv_args_app _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca) n) _).
      exact (penv_agree _ _ _ _ _ _ hpA n). }
    exact (tall_empty _ _ _ _ _ ht (tsat_ext _ _ _ _ _ _ henv hsA) hbl').
  }
  assert (hvar : forall vr i idecl u u' v v' args, mdecl.(ind_variance) = Some vr ->
    nth_error mdecl.(ind_bodies) i = Some idecl ->
    satisfies (subst_instance_valuation u v)
      (global_ext_constraints (mk_global_env univs rest retro, mdecl.(ind_universes))) ->
    satisfies (subst_instance_valuation u' v')
      (global_ext_constraints (mk_global_env univs rest retro, mdecl.(ind_universes))) ->
    irr_agree (irrelevant_positions vr) (subst_instance_valuation u v) (subst_instance_valuation u' v') ->
    pars_fit (block_step g kn mdecl) mdecl (subst_instance_valuation u v) args ->
    pars_fit (block_step g kn mdecl) mdecl (subst_instance_valuation u' v') args ->
    (block_step g kn mdecl).(g_ind) (mkInd kn i) u v args ⊂
    (block_step g kn mdecl).(g_ind) (mkInd kn i) u' v' args).
  { intros vr i idecl u u' v v' args hvr hn hw hw' ha hf hf'.
    set (irr := irrelevant_positions vr) in *.
    set (own := PCUICAst.own_occurrence kn #|ind_bodies mdecl|
                  (Instance.of_level_instance (abstract_instance (ind_universes mdecl)))).
    have hvok := onVariance hoi.
    apply andb_prop in hvok as [_ hvok]. unfold irrelevant_variance_ok in hvok. rw hvr in hvok.
    have hvb := proj1 (forallb_forall _ _) hvok idecl (nth_error_In _ _ hn).
    apply andb_prop in hvb as [hvcs _].
    destruct hf as [hle hft]. destruct hf' as [hle' hft'].
    have hfr := tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hpg _)) (fun _ => eqS_refl _) hft.
    have hfr' := tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hpg _)) (fun _ => eqS_refl _) hft'.
    destruct (realized_sound_in_par _ _ (ind_universes mdecl) _ IH wfr eq_refl) as [[sr _] parr].
    destruct (parr irr no_own (fun ind u0 md id w0 w0' a hown => match diff_false_true hown with end))
      as [hparr].
    set (w := subst_instance_valuation u v) in *. set (w' := subst_instance_valuation u' v') in *.
    set (pv := firstn mdecl.(ind_npars) args) in *.
    destruct (block_noocc kn mdecl) eqn:hno.
    + set (gR := g) in *.
      set (gA := block_step g kn (arities_decl mdecl)) in *.
      destruct (realized_sound_in_par _ _ (ind_universes mdecl) _ hma wfr eq_refl) as [[sa _] para].
      destruct (para irr own (fun ind u0 md id w0 w0' a hown _ _ _ _ _ _ _ =>
                  trans (arities_ind_empty_g kn mdecl ind u0 w0 a
                           (eqb_eq _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ hown))))))
                    (sym (arities_ind_empty_g kn mdecl ind u0 w0' a
                           (eqb_eq _ _ (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ hown)))))))))
        as [hpara].
      unfold block_step. cbn [g_ind]. unfold ind_of. cbn [inductive_mind inductive_ind].
      rw eqb_refl hno hn.
      intros x hx. apply ZFincomp in hx. destruct hx as [hx [_ hpo]].
      apply ZFincomp. split; [|split; [split; [exact hle'|exact hfr']|exact hpo]].
      change (x ∈ ind_sem_v gR mdecl idecl w args) in hx. change (x ∈ ind_sem_v gR mdecl idecl w' args).
      apply in_ind_sem_v in hx. apply in_ind_sem_v. destruct hx as [k [bs [e hfit]]].
      exists k. exists bs. split; [exact e|].
      destruct (nth_error (ind_ctors idecl) k) as [cdecl|] eqn:hk;
        [|unfold ctor_fits in hfit; rw hk in hfit; destruct hfit].
      destruct (hctor i idecl k cdecl hn hk) as [hb [cunivs [hcu oc]]].
      have hvc1 := proj1 (forallb_forall _ _) hvcs cdecl (nth_error_In _ _ hk).
      apply andb_prop in hvc1 as [hvc1 hfi]. apply andb_prop in hvc1 as [hlb hfa].
      have epR : forall n, penv gR w mdecl pv n ≡ penv gR w' mdecl pv n
        := tyctx_tenv _ gR irr no_own sr hparr [] (ind_params mdecl) w w' junk junk pv
             (tyctx_of_wfl _ _ (onParams hoi)) ha hw hw' hlb (fun _ => eqS_refl _) ttS ttS hfr hfr'.
      have hpRA : forall w0 n, penv gR w0 mdecl pv n ≡ penv gA w0 mdecl pv n
        := fun w0 => penv_agree _ _ _ _ _ _ (tagree_tclosed _ _ _ w0 0 _ hra hp).
      have epA : forall n, penv gA w mdecl pv n ≡ penv gA w' mdecl pv n
        := fun n => trans (sym (hpRA w n)) (trans (epR n) (hpRA w' n)).
      assert (hia : forall w0, ind_agree gA w0 gR w0 mdecl idecl).
      { intros w0. split; [exact (tagree_tclosed _ _ _ w0 0 _ (genv_agree_sym _ _ _ hra) hp)|].
        intros k0 cdecl0 hk0. split; [exact (hctel i idecl k0 cdecl0 w0 eq_refl hn hk0)|].
        intros γ. apply (map_interp_noocc gA gR _ kn _ _ (fun c u0 v0 => eqS_refl _) har).
        have hv' := block_noocc_ctors _ _ _ _ hno hn.
        eapply Forall_forall in hv'; [|exact (nth_error_In _ _ hk0)]. exact (proj2 hv'). }
      apply (ctor_fits_agree _ _ _ _ _ _ _ _ _ _ (hia w')).
      apply (ctor_fits_par _ gA irr own sa hpara mdecl idecl k cdecl cunivs _ w w' pv _ bs hk
               (on_cargs oc) (on_cindices oc) ha hw hw' hfa hfi epA
               (sat_ctx_ext _ _ _ _ _ (hpRA w) (hpsat w pv hw hfr))
               (sat_ctx_ext _ _ _ _ _ (hpRA w') (hpsat w' pv hw' hfr'))).
      exact (ctor_fits_agree _ _ _ _ _ _ _ _ _ _ (ind_agree_sym _ _ _ _ _ _ (hia w)) hfit).
    + set (g0 := block_base g kn mdecl).
      set (Σa := mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro).
      set (Σr := mk_global_env univs rest retro) in *.
      have hg0 := block_base_ok g kn mdecl (rm_ok _ _ IH).
      have hnp : ind_npars mdecl = context_assumptions (ind_params mdecl) := eq_sym (onNpars hoi).
      assert (hrestV : forall R, genv_agree (declared_name Σr) g (gV g0 kn mdecl R))
        by (intros R; exact (gV_agree_rest' univs retro kn mdecl mdecl rest R hfresh)).
      assert (hrV : forall R w0, tagree g w0 (gV g0 kn mdecl R) w0 (ptel mdecl))
        by (intros R w0; exact (tagree_tclosed _ _ _ w0 0 _ (hrestV R) hp)).
      assert (hparV : forall R R' w0, tagree (gV g0 kn mdecl R) w0 (gV g0 kn mdecl R') w0 (ptel mdecl))
        by (intros R R' w0; exact (tagree_trans _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hrV R w0)) (hrV R' w0))).
      
      rw (block_step_rec g kn mdecl hno) in hft hft' |- *.
      cbn [g_ind gV inductive_mind inductive_ind]. rw eqb_refl.
      refine (fib_lfp_irr g0 kn mdecl hnp hparV hpos (irr_agree irr) (irr_agree_trans irr)
                (vagree_irr_agree irr)
                (fun w0 => satisfies w0 (global_ext_constraints (Σr, ind_universes mdecl)))
                (fun w0 w0' h => satisfies_vagree _ _ _ h) _ _ w w' i args hw hw' ha hft hft').
      * (* the constructor values are within the bound *)
        intros R hRi hRl hRf w0 j jd a hG hj hlea hts.
        destruct (supported_rec _ _ hsup hno) as [hpb|hrb].
        { exact (ind_sem_v_prop_sub _ mdecl w0 j jd a hj (proj1 (prop_block_body _ _ _ _ hpb hj))). }
        have hrelj := rel_block_relevant _ _ _ _ hrb hj.
        intros x hx. unfold bbnd. rw hj hrelj.
        apply ZFincomp in hx. destruct hx as [hx _]. refine (ZFuniv_trans _ _ _ hx _).
        have hpv0 : #|firstn mdecl.(ind_npars) a| = context_assumptions mdecl.(ind_params)
          by (rw length_firstn; lia).
        unfold ind_carrier. rw hrelj.
        apply union_list_in_univ. apply all_in_mapi_rec. intros k cdecl hk. cbn.
        have hs := rel_small_le univs retro kn mdecl rest wfr hfresh IH hud hoi hrb hma hpp R hRi hRl j jd k cdecl w0 _
                     hj hk hG hrelj hpv0 hts.
        have ht := tset_in_univ _ _ _ _ _ hs.
        apply repl_in_univ; [exact ht|].
        intros e he. apply setMkPair_sorting; [apply tag_in_univ|].
        exact (ZFuniv_trans _ _ _ he ht).
      * (* the telescopes of a constructor, read in a family whose fibres are invariant *)
        intros R hRi hRl hRf w0 w0' j jd pv0 iv k bs hG hG' ha0 hj hpv0 hts hts' hfit.
        destruct (nth_error (ind_ctors jd) k) as [cdecl|] eqn:hk;
          [|unfold ctor_fits in hfit; rw hk in hfit; destruct hfit].
        destruct (hctor j jd k cdecl hj hk) as [hb [cunivs [hcu oc]]].
        have hvbj := proj1 (forallb_forall _ _) hvok jd (nth_error_In _ _ hj).
        apply andb_prop in hvbj as [hvcj _].
        have hvc1 := proj1 (forallb_forall _ _) hvcj cdecl (nth_error_In _ _ hk).
        apply andb_prop in hvc1 as [hvc1 hfi]. apply andb_prop in hvc1 as [hlb hfa].
        assert (hX : forall u0 v0 j0 jd0 a0,
          consistent_instance_ext (Σa, ind_universes mdecl) mdecl.(ind_universes) u0 ->
          satisfies v0 (global_ext_constraints (Σa, ind_universes mdecl)) ->
          nth_error mdecl.(ind_bodies) j0 = Some jd0 -> Sort.is_propositional jd0.(ind_sort) = false ->
          pars_fit (gAr_source true g kn mdecl R) mdecl (subst_instance_valuation u0 v0) a0 ->
          fib (bbnd mdecl (subst_instance_valuation u0 v0)) (R (subst_instance_valuation u0 v0)) j0 a0 ∈
            𝕍 (lvl (subst_instance_valuation u0 v0) jd0.(ind_sort))).
        { intros u0 v0 j0 jd0 a0 hu0 hv0 hj0 hnp0 [hle0 hp0].
          destruct (supported_rec _ _ hsup hno) as [hpb|hrb].
          - have e := proj1 (prop_block_body _ _ _ _ hpb hj0).
            destruct (Sort.is_propositional (ind_sort jd0)); [discriminate hnp0|discriminate e].
          - refine (sub_in_univ _ _ _ _ (ro_hX univs retro kn mdecl rest wfr hfresh IH hud hoi hrb hma hpp
                      u0 v0 j0 jd0 a0 hu0 hv0 hj0 hnp0 _)).
            + intros x hx. apply ZFincomp in hx. destruct hx as [hx1 hx2].
              apply ZFincomp. split; [exact hx1|exact (hRl _ _ _ _ hx2)].
            + split; [exact hle0|].
              refine (tsat_agree _ _ _ _ _ _ _ _ (tagree_tclosed (declared_name Σr) _ _ _ 0 _ _ hp)
                        (fun _ => eqS_refl _) hp0).
              exact (genv_agree_trans _ _ _ _ (genv_agree_sym _ _ _ (hrestV R))
                       (gV_agree_rest' univs retro kn mdecl (arities_decl mdecl) rest _ hfresh)). }
        destruct (arities_rec_sound_source_par true univs retro kn mdecl rest (ind_universes mdecl) R
                    wfr hfresh IH hma hRi (fix_blocks_of_checks (_, _) _ (kernel_fix_checks_ok _)) hX)
          as [[sa _] para].
        assert (hown : own_stmt (Σa, ind_universes mdecl) (gV g0 kn mdecl R) irr own).
        { intros ind u0 md id w1 w1' a hown [hdm hdn] hcons ha1 hs1 hs1' hpf hpf'.
          apply andb_prop in hown as [hown hu0]. apply andb_prop in hown as [hm _].
          apply eqb_eq in hm. apply eqb_eq in hu0. subst u0.
          destruct (declared_minductive_cons_inv univs retro kn _ rest _ _ hfresh hdm) as [[_ e]|[hne _]];
            [|contradiction].
          assert (emd : md = arities_decl mdecl) by (now injection e). subst md.
          cbn [g_ind gV]. rw hm eqb_refl.
          have hGa := instance_valuation_satisfies Σa Σr _ _ _ w1 wfr eq_refl hud hcons hs1.
          have hGa' := instance_valuation_satisfies Σa Σr _ _ _ w1' wfr eq_refl hud hcons hs1'.
          have ha1' := irr_agree_abstract irr (ind_universes mdecl) w1 w1' ha1.
          destruct hpf as [_ hpf]. destruct hpf' as [_ hpf'].
          apply ZFext.
          - exact (hRf _ _ (inductive_ind ind) a hGa hGa' ha1' hpf hpf').
          - exact (hRf _ _ (inductive_ind ind) a hGa' hGa (irr_agree_sym _ _ _ ha1') hpf' hpf). }
        destruct (para irr own hown) as [hpara].
        have hfr0 := tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hrV R w0)) (fun _ => eqS_refl _) hts.
        have hfr0' := tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hrV R w0')) (fun _ => eqS_refl _) hts'.
        have epR : forall n, penv g w0 mdecl pv0 n ≡ penv g w0' mdecl pv0 n
          := tyctx_tenv _ g irr no_own sr hparr [] (ind_params mdecl) w0 w0' junk junk pv0
               (tyctx_of_wfl _ _ (onParams hoi)) ha0 hG hG' hlb (fun _ => eqS_refl _) ttS ttS hfr0 hfr0'.
        have hpRV : forall w1 n, penv g w1 mdecl pv0 n ≡ penv (gV g0 kn mdecl R) w1 mdecl pv0 n
          := fun w1 => penv_agree _ _ _ _ _ _ (hrV R w1).
        have epV : forall n, penv (gV g0 kn mdecl R) w0 mdecl pv0 n ≡ penv (gV g0 kn mdecl R) w0' mdecl pv0 n
          := fun n => trans (sym (hpRV w0 n)) (trans (epR n) (hpRV w0' n)).
        have hsV : forall w1, satisfies w1 (global_ext_constraints (Σr, ind_universes mdecl)) ->
            tsat g w1 (ptel mdecl) junk pv0 ->
            sat_ctx (gV g0 kn mdecl R) w1 (penv (gV g0 kn mdecl R) w1 mdecl pv0) (ind_params mdecl)
          := fun w1 h1 h2 => sat_ctx_ext _ _ _ _ _ (hpRV w1)
               (sat_ctx_genv _ _ _ _ _ _ (genv_agree_trans _ _ _ _ (genv_agree_sym _ _ _ hra) (hrestV R)) hp
                  (hpsat w1 pv0 h1 h2)).
        exact (ctor_fits_par _ (gV g0 kn mdecl R) irr own sa hpara mdecl jd k cdecl cunivs _ w0 w0' pv0 iv bs hk
                 (on_cargs oc) (on_cindices oc) ha0 hG hG' hfa hfi epV (hsV w0 hG hfr0) (hsV w0' hG' hfr0') hfit). }
  split.
  - exact hud.
  - exact hp.
  - exact (ind_closed_typed univs retro kn mdecl rest wfr hfresh IH hud hoi).
  - intros i idecl k cdecl v pv hn hk hv hps hpv hf. constructor.
    destruct (block_noocc kn mdecl) eqn:hno.
    2:{ destruct (supported_rec _ _ hsup hno) as [hpb|hrb].
        - exfalso. destruct (prop_block_body _ _ _ _ hpb hn) as [hpr _]. now rw hpr in hps.
        - rw (block_step_rec g kn mdecl hno) in hf |- *.
          exact (rel_small univs retro kn mdecl rest wfr hfresh IH hud hoi hrb hma hpp i idecl k cdecl v pv
                   hn hk hv hps hpv hf). }
    have hfr := tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hpg v)) (fun _ => eqS_refl _) hf.
    destruct (hctor i idecl k cdecl hn hk) as [hb [cunivs [hcu oc]]].
    assert (hq : forall s, In s cunivs -> forall X, X ∈ interp_sort v s ->
                 X ∈ 𝕍 (lvl v (ind_sort idecl))).
    { pose proof (ind_sorts hb) as [_ [hsm]]. revert hsm hps.
      destruct (ind_sort idecl) as [| |u']; cbn; [discriminate|discriminate|].
      intros hsm _ s hs X hX.
      have hall := proj1 (Forall_forall _ _) hsm cunivs (nth_error_In _ _ hcu).
      have hle := proj1 (Forall_forall _ _) hall s hs.
      destruct hle as [hprop|hle].
      { rw (interp_sort_prop v s hprop) in hX. apply sub_oneS_in_univ. now apply ZFinpower. }
      destruct s as [| |u]; cbn in hle; try contradiction. cbn in hX |- *.
      exact (univ_le_incl (hle v hv) X hX). }
    pose proof (sorts_ctx_tall _ _ snda _ _ _ _ (on_cargs oc) v hv hq _ (hpsat v pv hv hfr)) as ht.
    have hr0 := tsmall_agree _ _ _ _ _ _ _ _ (hctel i idecl k cdecl v eq_refl hn hk) (fun i => eqS_refl _)
                  (tall_tsmall _ _ _ _ _ ht).
    exact (tsmall_agree _ _ _ _ _ _ _ _ (hcself i idecl k cdecl v eq_refl hn hk)
             (penv_agree _ _ _ _ _ _ (hpg v)) hr0).
  - intros i idecl s k cdecl hn hip hs hel hk.
    destruct (hctor i idecl k cdecl hn hk) as [hb [cunivs [hcu oc]]].
    have hl := All2_length (onConstructors hb). apply nth_error_Some_length in hk.
    destruct (singleton_elim_body _ _ _ _ _ _ hb hspe hn hip hs hel) as [e|[ss [e _]]];
      rw e in hl; cbn in hl; lia.
  - exact hsingle.
  - intros i idecl hn hirr.
    have hb := Alli_nth_error _ _ _ _ _ _ (onInductives hoi) hn.
    pose proof (ind_relevance_compat hb) as h. rw hirr in h.
    exact (irrelevant_propositional _ h).
  - exact hpos.
  - intros i idecl hn hne.
    have hb := Alli_nth_error _ _ _ _ _ _ (onInductives hoi) hn.
    have hop := onProjections hb. cbn in hop.
    have hcs := onConstructors hb.
    destruct (ind_projs idecl) as [|p0 ps] eqn:hps; [now exfalso|].
    destruct (ind_ctors idecl) as [|o [|o' os]] eqn:hcs'; [destruct hop| |destruct hop].
    exists o. split; [reflexivity|]. split; [exact hop|].
    intros hip.
    destruct (singleton_elim_body _ _ _ _ _ Sort.type0 hb hspe hn hip eq_refl
                ltac:(rw (on_projs_elim _ _ _ _ _ _ hop); reflexivity)) as [e|[ss [e hss]]].
    + exfalso. have hl := All2_length hcs. rw e in hl. cbn in hl. discriminate.
    + revert hcs. rw e. intros hcs. inversion hcs as [|? ? ? ? oc _]; subst.
      rw /asorts (sorts_ctx_sorts _ _ _ _ (on_cargs oc)) forallb_rev. exact hss.
  - intros i idecl cdecl v pv bs hn hne hk hv hpv hf hbl hbs j hj hjs. constructor.
    destruct (block_noocc kn mdecl) eqn:hno.
    2:{ destruct (supported_rec _ _ hsup hno) as [hpb|hrb].
        - assert (hel : ind_kelim idecl = Some IntoAny).
          { have hb := Alli_nth_error _ _ _ _ _ _ (onInductives hoi) hn.
            have hop := onProjections hb. cbn in hop.
            destruct (ind_projs idecl); [now exfalso|].
            destruct (ind_ctors idecl) as [|o [|o' os]]; [destruct hop|exact (on_projs_elim _ _ _ _ _ _ hop)|destruct hop]. }
          destruct (hsingle i idecl Sort.type0 cdecl v pv bs hn (proj1 (prop_block_body _ _ _ _ hpb hn)) eq_refl
                      ltac:(rw hel; reflexivity) hk hv hpv hf hbl hbs) as [h].
          exact (all_in_nth_empty _ _ h).
        - rw (block_step_rec g kn mdecl hno) in hf hbs.
          exact (rel_field_prop univs retro kn mdecl rest wfr hfresh IH hud hoi hrb hma hpp i idecl 0 cdecl v pv bs
                   hn hk hv hpv hf hbl hbs j hj hjs). }
    destruct (hctor i idecl 0 cdecl hn hk) as [hb [cunivs [hcu oc]]].
    have hfr := tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hpg v)) (fun _ => eqS_refl _) hf.
    pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hcself i idecl 0 cdecl v eq_refl hn hk))
                  (fun i => sym (penv_agree _ _ _ _ _ _ (hpg v) i)) hbs) as hbr.
    pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hctel i idecl 0 cdecl v eq_refl hn hk))
                  (fun i => eqS_refl _) hbr) as hba.
    exact (sorts_ctx_props _ _ snda _ _ _ (on_cargs oc) v _ bs hv (hpsat v pv hv hfr) hba hbl j hj hjs).
  - intros i idecl k cdecl q dd Δd ind' u' args' s' hn hk hq hb hd hm.
    have hps := recarg_pos_shape _ _ _ _ _ _ _ _ _ _ _ (hpos i idecl k cdecl hn hk) (plain_tel_ctor _ _ _ _ _ _ hpp hn hk) hq hb hd hm.
    destruct (pos_shape_concl _ _ _ _ _ _ _ _ _ _ hps hd) as [hu ha].
    split; [exact (pos_shape_dom _ _ _ _ hps)|split; [exact hu|exact ha]].
  - intros i idecl hn.
    exact (ind_indices_closed _ _ sndr _ _ _ _ (Alli_nth_error _ _ _ _ _ _ (onInductives hoi) hn)).
  - intros i idecl k cdecl v pv bs hn hk hv hpv hf hbs. constructor.
    destruct (hctor i idecl k cdecl hn hk) as [hb [cunivs [_ oc]]].
    have hic := ind_indices_closed _ _ sndr _ _ _ _ hb.
    have hfr := tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hpg v)) (fun _ => eqS_refl _) hf.
    have hself : genv_agree (declared_name (mk_global_env univs rest retro)) (g)
                   (block_step g kn mdecl)
      := genv_agree_sym _ _ _ (genv_agree_fresh (g:=g) univs retro kn (InductiveDecl mdecl) rest hfresh).
    destruct (block_noocc kn mdecl) eqn:hno.
    + (* a variant: its constructors' indices are typed in the arities, which agree with it *)
      set (gA := block_step g kn (arities_decl mdecl)).
      have hpRA : forall i, penv (g) v mdecl pv i ≡ penv gA v mdecl pv i
        := penv_agree _ _ _ _ _ _ (tagree_tclosed _ _ _ v 0 _ hra hp).
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hcself i idecl k cdecl v eq_refl hn hk))
                    (fun i => sym (penv_agree _ _ _ _ _ _ (hpg v) i)) hbs) as hbr.
      pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hctel i idecl k cdecl v eq_refl hn hk))
                    hpRA hbr) as hba.
      have hpsA := sat_ctx_ext _ _ _ _ _ hpRA (hpsat v pv hv hfr).
      have hres := cindices_tsat _ gA snda mdecl _ cdecl cunivs (on_cargs oc) (on_cindices oc) v pv bs hv hpsA hba.
      have h1 := tsat_agree _ _ _ _ _ _ _ _ (tagree_tclosed _ _ _ v _ _ (genv_agree_sym _ _ _ hra) hic)
                   (fun i => sym (hpRA i)) hres.
      have h2 := tsat_agree _ _ _ _ _ _ _ _ (tagree_tclosed _ _ _ v _ _ hself hic) (penv_agree _ _ _ _ _ _ (hpg v)) h1.
      refine (transpS (fun l => tsat _ v _ _ l) _ h2).
      have hnoi : forallb (no_ind_occ kn) cdecl.(cstr_indices).
      { have hv' := block_noocc_ctors _ _ _ _ hno hn. eapply Forall_forall in hv'; [|exact (nth_error_In _ _ hk)].
        exact (proj2 hv'). }
      unfold cindices.
      refine (trans (map_interp_noocc gA (g) _ kn _ _ (fun c u v => eqS_refl _) har hnoi) _).
      refine (trans (map_interp_env _ _ _ _ _ (tenv_agree _ _ _ _ _ _ _ _ (hctel i idecl k cdecl v eq_refl hn hk)
                                                 (fun i => sym (hpRA i)))) _).
      refine (trans (map_interp_noocc (g) (block_step g kn mdecl) _ kn _ _
                       (fun c u v => eqS_refl _)
                       (genv_agree_sym _ _ _ (genv_agree_other (g:=g) kn (InductiveDecl mdecl) rest)) hnoi) _).
      exact (map_interp_env _ _ _ _ _ (tenv_agree _ _ _ _ _ _ _ _ (hcself i idecl k cdecl v eq_refl hn hk)
                                         (penv_agree _ _ _ _ _ _ (hpg v)))).
    + (* a recursive block: they are typed in the arities at the block's fixed point *)
      set (L := block_lfp (block_base (g) kn mdecl) kn mdecl).
      set (gA := gAr g kn mdecl L).
      assert (hsndA : forall Γ t T,
        (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, mdecl.(ind_universes)) ;;; Γ |- t : T ->
        Pty (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, mdecl.(ind_universes)) gA Γ t T).
      { destruct (Sort.is_propositional (ind_sort idecl)) eqn:hip.
        - assert (hall : forall j id, nth_error (ind_bodies mdecl) j = Some id -> Sort.is_propositional id.(ind_sort)).
          { destruct (supported_rec _ _ hsup hno) as [hpb|hrb].
            - intros j id hj. exact (proj1 (prop_block_body _ _ _ _ hpb hj)).
            - exfalso. now rw (rel_block_relevant _ _ _ _ hrb hn) in hip. }
          exact (fst (arities_rec_sound univs retro kn mdecl rest (ind_universes mdecl) L wfr hfresh IH hma
                        (block_lfp_inv _ kn mdecl)
                        (fix_blocks_of_checks (_, _) _ (kernel_fix_checks_ok _))
                        (fun u v j idecl args _ _ hj hp _ => match eq_true_false_abs _ (hall j idecl hj) hp with end))).
        - assert (hrb : rel_block kn mdecl).
          { destruct (supported_rec _ _ hsup hno) as [hpb|hrb]; [|exact hrb].
            exfalso. rw (proj1 (prop_block_body _ _ _ _ hpb hn)) in hip. discriminate. }
          exact (fst (ro_sndL univs retro kn mdecl rest wfr hfresh IH hud hoi hrb hma hpp)). }
      assert (hgA : genv_agree (declared_name (mk_global_env univs rest retro)) (g) gA)
        by exact (gV_agree_rest' univs retro kn mdecl (arities_decl mdecl) rest _ hfresh).
      have hca : context_assumptions (ptel mdecl) = #|pv| by (unfold ptel; rw context_assumptions_rev; lia).
      have hskip : skipn (context_assumptions (ptel mdecl)) (pv ++ bs) = bs
        by (rw hca; apply skipn_all_app).
      rw (block_step_rec g kn mdecl hno) in hf hbs hself |- *.
      set (gS := gV (block_base (g) kn mdecl) kn mdecl L) in *.
      assert (htot : tsat gS v (ptel mdecl ++ ctel cdecl) junk (pv ++ bs)).
      { apply tsat_app. split.
        - exact (sndS (tsat_args_app_iff _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca)) hf).
        - rw hskip. refine (tsat_ext _ _ _ _ _ _ _ hbs). intros n.
          unfold penv. apply sym. exact (tenv_args_app _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca) n). }
      assert (hagS : genv_agree (fun c => negb (kn == c)) gS gA).
      { have fr : forall c, negb (kn == c) -> (c == kn) = false.
        { intros c h. destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
        split; [|split; [|split]]; cbn; try (intros; reflexivity).
        - intros ind k' u w args h. unfold ctor_of. now rw (fr _ h).
        - intros ind k' u w pv' cv h. unfold branch_of. now rw (fr _ h). }
      destruct (postel_sub2 kn mdecl gS gA v (fun _ _ _ => eqS_refl _) hagS
                  (fun ind args hk' x hx => hx) i _ _ (hpos i idecl k cdecl hn hk) _ _ _ eq_refl junk (pv ++ bs))
        as [hm hl].
      pose proof (hm htot) as htotA. apply tsat_app in htotA. destruct htotA as [_ hsA].
      rw hskip in hsA.
      assert (hpA : tagree gA v (g) v (ptel mdecl))
        by exact (tagree_tclosed _ _ _ v 0 _ (genv_agree_sym _ _ _ hgA) hp).
      assert (henv : forall g1 n, tenv g1 v (ptel mdecl) junk (pv ++ bs) n ≡ penv g1 v mdecl pv n).
      { intros g1 n. exact (tenv_args_app _ _ _ _ _ _ (Nat.eq_le_incl _ _ hca) n). }
      have hpsA := sat_ctx_genv _ _ _ _ _ _ hgA hp (params_sat _ _ sndr _ v pv (onParams hoi) hv hfr).
      have hpsA' := sat_ctx_ext _ _ _ _ _ (fun i => sym (penv_agree _ _ _ _ _ _ hpA i)) hpsA.
      have hres := cindices_tsat _ gA hsndA mdecl _ cdecl cunivs (on_cargs oc) (on_cindices oc) v pv bs hv hpsA'
                     (tsat_ext _ _ _ _ _ _ (henv gA) hsA).
      have hSr := gV_agree_rest univs retro kn mdecl rest L hfresh.
      have h1 := tsat_agree _ _ _ _ _ _ _ _ (tagree_tclosed _ _ _ v _ _ (genv_agree_sym _ _ _ hgA) hic)
                   (penv_agree _ _ _ _ _ _ hpA) hres.
      have h2 := tsat_agree _ _ _ _ _ _ _ _ (tagree_tclosed _ _ _ v _ _ (genv_agree_sym _ _ _ hSr) hic)
                   (penv_agree _ _ _ _ _ _ (tagree_tclosed _ _ _ v 0 _ (genv_agree_sym _ _ _ hSr) hp)) h1.
      refine (transpS (fun l => tsat _ v _ _ l) _ h2).
      have hl' := fequal (skipn #|to_extended_list_k mdecl.(ind_params) #|cdecl.(cstr_args)| |) hl.
      rw !map_app !skipn_all_app_eq in hl'; [now rw length_map|now rw length_map|].
      unfold cindices.
      assert (hE : forall g1, map (interp g1 v (tenv g1 v (ptel mdecl ++ ctel cdecl) junk (pv ++ bs))) cdecl.(cstr_indices) ≡
                             map (interp g1 v (tenv g1 v (ctel cdecl) (penv g1 v mdecl pv) bs)) cdecl.(cstr_indices)).
      { intros g1. apply map_interp_env. intros n. refine (trans (tenv_app _ _ _ _ _ _ n) _).
        rw hskip. apply tenv_ext. exact (henv g1). }
      exact (trans (sym (hE gA)) (trans (sym hl') (hE gS))).
  - intros vr i idecl u u' v v' args hvr hn hw hw' ha hf hf'. constructor. apply ZFext.
    + exact (hvar vr i idecl u u' v v' args hvr hn hw hw' ha hf hf').
    + exact (hvar vr i idecl u' u v' v args hvr hn hw' hw (irr_agree_sym _ _ _ ha) hf' hf).
Qed.

End Gen.

(** ** The generic extension steps *)

(** A declaration checked against the environment before it extends a
    realized model over any interpretation [g] (the original
    [env_model_cons] is the case [g := genv_of rest]). *)
Theorem realized_cons_decl {cf : checker_flags} univs retro kn d rest (g : genv) (Σ0 : global_env) :
  wf Σ0 -> Σ0.(universes) = univs -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  decl_ok (mk_global_env univs rest retro) g kn d ->
  realized_env_model (mk_global_env univs ((kn, d) :: rest) retro) (step_of g kn d).
Proof. exact (@env_model_cons g cf univs retro kn d rest Σ0). Qed.

(** A constant step. *)
Theorem realized_cons_const {cf : checker_flags} univs retro kn cb rest (g : genv) (Σ0 : global_env) :
  wf Σ0 -> Σ0.(universes) = univs -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  decl_ok (mk_global_env univs rest retro) g kn (ConstantDecl cb) ->
  realized_env_model (mk_global_env univs ((kn, ConstantDecl cb) :: rest) retro)
    (mk_genv (const_of g kn cb) g.(g_ind) g.(g_ctor) g.(g_branch)).
Proof. exact (@env_model_cons g cf univs retro kn (ConstantDecl cb) rest Σ0). Qed.

(** A supported plain block, checked against the environment before it,
    extends a realized model over any [g] by [block_step g kn mdecl]. *)
Theorem realized_cons_block {cf : checker_flags} univs retro kn mdecl rest (g : genv) :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  realized_env_model (mk_global_env univs rest retro) g ->
  on_udecl univs mdecl.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl ->
  supported_decl kn mdecl -> plain_decl kn mdecl ->
  realized_env_model (mk_global_env univs ((kn, InductiveDecl mdecl) :: rest) retro) (block_step g kn mdecl).
Proof.
  intros wfr hfresh IH hud hoi hsup hpl.
  exact (@env_model_cons g cf univs retro kn (InductiveDecl mdecl) rest _ wfr eq_refl hfresh IH
           (hsup, @block_ok_of g cf univs retro kn mdecl rest wfr hfresh IH hud hoi hsup hpl)).
Qed.

End G.

End ModelGenericBlocks.
