(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWeakeningEnv.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICStructuralGuard.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets
  ModelAxioms ConsistencySpec.
From MetaRocq.PCUIC Require Import PCUICNestedPositivity.
From MetaRocq.PCUIC Require Import PCUICGuardSpecification.
From MetaRocq.SetModel Require Import GuardShape PositivityShape.

(** * The interpretation of a well-formed environment is a model

    Each supported block, checked against its arities, provides what
    [env_model_cons] asks of it, so by induction on a well-formed
    environment with supported blocks whose axioms are true propositions,
    its interpretation is a model. *)

Module ModelBlocks (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelAxioms.ModelAxioms Z C.
Import L.

Set Default Goal Selector "!".

Lemma all_in_nth_empty (l : list ZFSet) j : all_in (fun x => x ≡ ∅) l -> nth j l ∅ ≡ ∅.
Proof.
  induction l as [|a l IH] in j |- *; destruct j as [|j]; cbn; try (intros; reflexivity).
  - intros [h _]. exact h.
  - intros [_ h]. exact (IH j h).
Qed.

(** ** The recursive arguments' types, taken apart

    Positivity says that the domains and the indices of a recursive
    argument's type do not mention the block, and that its conclusion is
    one of the block's types at the block's own instance. *)

Lemma pos_shape_dom kn nb u0 t : pos_shape kn nb u0 t -> dom_noocc kn t.
Proof.
  induction t; cbn; try (intros; reflexivity).
  - discriminate.
  - intros h. apply andb_prop in h as [h1 h2]. now rw h1 (IHt2 h2).
  - intros h. apply andb_prop in h as [prefix body]. now rw prefix (IHt3 body).
Qed.

Lemma pos_shape_concl kn nb u0 t s Δ ind u args s' :
  pos_shape kn nb u0 t -> FixShape.decompose_prods t s = (Δ, tInd ind u args, s') ->
  u = u0 /\ forallb (no_ind_occ kn) args.
Proof.
  induction t in s, Δ, s' |- *; cbn; try (intros h; discriminate h).
  - intros h. destruct (FixShape.decompose_prods t2 sB) as [[Δ' T'] s''] eqn:e. intros hd.
    injection hd as <- -> _. apply andb_prop in h as [_ h]. exact (IHt2 _ _ _ h e).
  - intros _ hd. discriminate hd.
  - intros h hd. injection hd as _ <- <- <- _.
    apply andb_prop in h as [h h4]. apply andb_prop in h as [_ h3].
    split; [exact (eqb_eq _ _ h3)|exact h4].
Qed.

Lemma recarg_pos_shape kn mdecl i cdecl q dd Δd ind' u' args' s' :
  postel kn mdecl i (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl i cdecl) ->
  plain_tel kn (cdecl.(cstr_args) ++ mdecl.(ind_params)) ->
  nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
  FixShape.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s') ->
  ind'.(inductive_mind) = kn ->
  pos_shape kn #|mdecl.(ind_bodies)| (abstract_ind_instance mdecl) dd.(decl_type).
Proof.
  intros hpos hpl hq hb hd hm.
  have hql := nth_error_Some_length hq.
  have hq' : nth_error (ptel mdecl ++ ctel cdecl) (#|ptel mdecl| + (#|cstr_args cdecl| - S q)) = Some dd.
  { rw nth_error_app2; [lia|].
    replace (#|ptel mdecl| + (#|cstr_args cdecl| - S q) - #|ptel mdecl|) with (#|cstr_args cdecl| - S q)
      by lia.
    unfold ctel. rw -nth_error_rev; [exact hql|exact hq]. }
  have hno : no_ind_occ kn dd.(decl_type) = false.
  { destruct (no_ind_occ kn (decl_type dd)) eqn:e; [|reflexivity].
    have hc := decompose_prods_noocc _ _ _ _ _ _ e hd. cbn in hc. rw hm eqb_refl in hc. discriminate. }
  (* The recursive argument's own type ends in the block: the block's
     [plain_tel] says so through [prod_ind_shape], which does not read
     through lifts (see NOTES CLASH on [decompose_prods_recursive_shape]). *)
  have hsh : prod_ind_shape kn dd.(decl_type).
  { apply (rec_args_prod_shape _ _ q _ hpl); [|exact hb|exact hno].
    rw (nth_error_app_lt _ _ _ (nth_error_Some_length hq)). exact hq. }
  destruct (postel_args _ _ _ _ _ hpos _ _ hq' hb) as [Γ [ty' [hs hp]]].
  apply (pos_shape_substs _ _ _ _ _ hs (prod_ind_pshape _ _ hsh)).
  apply (pos_shape_of_positive _ _ _ _ hp); [|exact (prod_shape_substs _ _ _ hs hsh)].
  destruct (no_ind_occ kn ty') eqn:e; [|reflexivity].
  now rw (noocc_substs _ _ _ hs e) in hno.
Qed.


(** The recursive arguments' shape that [GM.block_ok] asks of a block
    ([bo_recarg]), as a property of the declaration (run 250). *)
Definition recarg_ok kn mdecl : Prop :=
  forall i idecl k cdecl q dd Δd ind' u' args' s',
    nth_error mdecl.(ind_bodies) i = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
    nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
    FixShape.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) = kn ->
    dom_noocc kn dd.(decl_type) /\ u' = abstract_ind_instance mdecl /\ forallb (no_ind_occ kn) args'.

Lemma irr_agree_abstract irr univs w w' :
  irr_agree irr w w' ->
  irr_agree irr (subst_instance_valuation (Instance.of_level_instance (abstract_instance univs)) w)
    (subst_instance_valuation (Instance.of_level_instance (abstract_instance univs)) w').
Proof.
  intros [h1 h2]. split; [exact h1|]. intros n hn. cbn.
  destruct univs as [|[names cst]]; cbn.
  - destruct n; reflexivity.
  - destruct (Nat.ltb_spec n #|names|) as [h|h].
    + unfold Instance.of_level_instance.
      rw (nth_indep _ _ (Universe.of_level (Level.lvar 0))); [rw length_map mapi_length; lia|].
      rw map_nth nth_mapi_lvar; [lia|].
      have e := h2 n hn. cbn. lia.
    + rw !nth_overflow; [unfold Instance.of_level_instance; rw length_map mapi_length; lia|]. reflexivity.
Qed.

(** ** Blocks over any interpretation (run 221)

    The relevant-block facts and [block_ok_of], generic like [GM] in the
    interpretation [g] of the environment before the block and in the
    universe premise [Sp] of the model.  The ordinary [block_ok_of] below
    is the instance at [genv_of] with the trivial premise; the realized
    one ([G] in [ModelGenericBlocks]) is the instance with the universe
    constraints. *)
Module GMB.
Section Gen.
Context {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gsh : GuardShape} {g : genv} (Sp : global_env -> universes_decl -> valuation -> Prop)
  (hS : forall Σ φ v, satisfies v (global_ext_constraints (Σ, φ)) -> Sp Σ φ v)
  (hSu : forall univs d rest retro φ v,
     Sp (mk_global_env univs (d :: rest) retro) φ v -> Sp (mk_global_env univs rest retro) φ v)
  (GS : forall cf : checker_flags, @guard_sound cf gc).

(** The relevant-block facts of [GMRel] (in [ModelRelBlock]) at this section's parameters. *)
Local Abbreviation ro_hX := (GMRel.ro_hX (g:=g) (gsh:=gsh) Sp hS GS).
Local Abbreviation ro_sndL := (GMRel.ro_sndL (g:=g) (gsh:=gsh) Sp hS GS).
Local Abbreviation rel_small_le := (GMRel.rel_small_le (g:=g) (gsh:=gsh) Sp hS GS).
Local Abbreviation rel_small := (GMRel.rel_small (g:=g) (gsh:=gsh) Sp hS GS).
Local Abbreviation rel_field_prop := (GMRel.rel_field_prop (g:=g) (gsh:=gsh) Sp hS GS).

(** The scope closedness of a typed block, [bo_closed] of [GM.block_ok]: it
    follows from the typing alone, plain or nested. *)
Lemma ind_closed_typed {cf : checker_flags} {gcc : GuardCheckerCorrect} univs retro kn mdecl rest :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  genv_model Sp (mk_global_env univs rest retro) g ->
  on_udecl univs mdecl.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl ->
  forall i idecl, nth_error mdecl.(ind_bodies) i = Some idecl ->
  ind_closed (fun c => (kn == c) || declared_name (mk_global_env univs rest retro) c) mdecl idecl.
Proof.
  intros wfr hfresh IH hud hoi i idecl hn.
  destruct (gm_sound_in Sp hS (GS _) _ _ (ind_universes mdecl) _ IH wfr eq_refl) as [sndr _].
  have hp := wfl_tclosed _ _ sndr _ (onParams hoi).
  pose proof (GM.env_model_cons (gcc:=gcc) Sp hSu univs retro kn (InductiveDecl (arities_decl mdecl)) rest
                (mk_global_env univs rest retro) wfr eq_refl hfresh IH
                (or_introl (variant_arities kn mdecl),
                 GM.block_ok_arities (gsh:=gsh) (gcc:=gcc) Sp hS GS univs retro kn mdecl rest wfr IH hud hoi)) as hma.
  destruct (gm_sound_in Sp hS (GS _) _ _ (ind_universes mdecl) _ hma wfr eq_refl) as [snda _].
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

(** ** The blocks [block_ok_of] accepts (run 250)

    A plain block ([plain_positivity]), or a relevant block given by its
    semantic data: its constructors are monotone in the families, the fibres
    of its least fixed point are in the block's universe where the
    parameters fit, its constructors are [ctor_kfree] (the block is read
    only as an inductive type), and its recursive arguments have the shape
    [bo_recarg] asks.  The nested classes of [ModelNestedMono] and
    [ModelNestedGen] supply the first two ([qnested_ctor_mono],
    [qnested_lfp_small]); the last two are computed. *)
Definition nested_shape {cf : checker_flags} univs retro kn mdecl (rest : global_declarations) : Prop :=
  rel_block kn mdecl /\
  Box (ctor_mono_on (block_base g kn mdecl) kn mdecl
         (mono_sat (global_constraints (mk_global_env univs rest retro)))) /\
  Box (forall u v j idecl args,
    consistent_instance_ext (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro,
      mdecl.(ind_universes)) mdecl.(ind_universes) u ->
    satisfies v (global_ext_constraints (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro,
      mdecl.(ind_universes))) ->
    mono_sat (global_constraints (mk_global_env univs rest retro)) (subst_instance_valuation u v) ->
    nth_error mdecl.(ind_bodies) j = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false ->
    pars_fit (GM.gAr g kn mdecl (block_lfp (block_base g kn mdecl) kn mdecl)) mdecl
      (subst_instance_valuation u v) args ->
    fib (bbnd mdecl (subst_instance_valuation u v))
      (block_lfp (block_base g kn mdecl) kn mdecl (subst_instance_valuation u v)) j args ∈
      𝕍 (lvl (subst_instance_valuation u v) idecl.(ind_sort))) /\
  (forall i idecl k cdecl, nth_error mdecl.(ind_bodies) i = Some idecl ->
    nth_error idecl.(ind_ctors) k = Some cdecl -> ctor_kfree kn mdecl i cdecl) /\
  recarg_ok kn mdecl.

Definition shape_decl {cf : checker_flags} univs retro kn mdecl rest : Prop :=
  (plain_positivity kn mdecl \/ nested_shape univs retro kn mdecl rest) /\ sprop_elim_proofs mdecl.

Lemma shape_of_plain {cf : checker_flags} univs retro kn mdecl rest :
  plain_decl kn mdecl -> shape_decl univs retro kn mdecl rest.
Proof. intros [hpp hspe]. exact (conj (or_introl hpp) hspe). Qed.

Lemma block_ok_of {cf : checker_flags} {gcc : GuardCheckerCorrect} {psh : PositivityShape} univs retro kn mdecl rest :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  genv_model Sp (mk_global_env univs rest retro) g ->
  on_udecl univs mdecl.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl ->
  supported_decl kn mdecl -> shape_decl univs retro kn mdecl rest ->
  GM.block_ok (mk_global_env univs rest retro) g kn mdecl.
Proof.
  intros wfr hfresh IH hud hoi hsup [hsh hspe].
  destruct (gm_sound_in Sp hS (GS _) _ _ (ind_universes mdecl) _ IH wfr eq_refl) as [sndr _].
  have hp := wfl_tclosed _ _ sndr _ (onParams hoi).
  pose proof (GM.env_model_cons (gcc:=gcc) Sp hSu univs retro kn (InductiveDecl (arities_decl mdecl)) rest
                (mk_global_env univs rest retro) wfr eq_refl hfresh IH
                (or_introl (variant_arities kn mdecl),
                 GM.block_ok_arities (gsh:=gsh) (gcc:=gcc) Sp hS GS univs retro kn mdecl rest wfr IH hud hoi)) as hma.
  destruct (gm_sound_in Sp hS (GS _) _ _ (ind_universes mdecl) _ hma wfr eq_refl) as [snda _].
  pose proof (genv_agree_sym _ _ _ (step_agree_fresh (g:=g) univs retro kn
                (InductiveDecl (arities_decl mdecl)) rest hfresh)) as hra.
  pose proof (step_agree_other (g:=g) kn (InductiveDecl (arities_decl mdecl)) rest) as har.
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
  (* What the proof reads of the constructors' fields: from [plain_positivity]
     through [postel], or given ([nested_shape]). *)
  assert (hfacts :
    Box (ctor_mono_on (block_base g kn mdecl) kn mdecl
           (mono_sat (global_constraints (mk_global_env univs rest retro)))) /\
    Box (rel_block kn mdecl -> forall u v j idecl args,
      consistent_instance_ext (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro,
        mdecl.(ind_universes)) mdecl.(ind_universes) u ->
      satisfies v (global_ext_constraints (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro,
        mdecl.(ind_universes))) ->
      nth_error mdecl.(ind_bodies) j = Some idecl -> Sort.is_propositional idecl.(ind_sort) = false ->
      pars_fit (GM.gAr g kn mdecl (block_lfp (block_base g kn mdecl) kn mdecl)) mdecl
        (subst_instance_valuation u v) args ->
      fib (bbnd mdecl (subst_instance_valuation u v))
        (block_lfp (block_base g kn mdecl) kn mdecl (subst_instance_valuation u v)) j args ∈
        𝕍 (lvl (subst_instance_valuation u v) idecl.(ind_sort))) /\
    Box (rel_block kn mdecl -> forall R i idecl k cdecl v,
      nth_error mdecl.(ind_bodies) i = Some idecl -> nth_error idecl.(ind_ctors) k = Some cdecl ->
      tagreeA (gV (block_base g kn mdecl) kn mdecl R) v (GM.gAr g kn mdecl R) v (ctel cdecl)) /\
    Box (forall i idecl k cdecl v γ bs, nth_error (ind_bodies mdecl) i = Some idecl ->
      nth_error (ind_ctors idecl) k = Some cdecl ->
      (tsat (gV (block_base g kn mdecl) kn mdecl (block_lfp (block_base g kn mdecl) kn mdecl)) v
         (ptel mdecl ++ ctel cdecl) γ bs ->
       tsat (GM.gAr g kn mdecl (block_lfp (block_base g kn mdecl) kn mdecl)) v (ptel mdecl ++ ctel cdecl) γ bs) ∧
      map (interp (gV (block_base g kn mdecl) kn mdecl (block_lfp (block_base g kn mdecl) kn mdecl)) v
             (tenv (gV (block_base g kn mdecl) kn mdecl (block_lfp (block_base g kn mdecl) kn mdecl)) v
                (ptel mdecl ++ ctel cdecl) γ bs))
          (to_extended_list_k mdecl.(ind_params) #|cstr_args cdecl| ++ cstr_indices cdecl) ≡
      map (interp (GM.gAr g kn mdecl (block_lfp (block_base g kn mdecl) kn mdecl)) v
             (tenv (GM.gAr g kn mdecl (block_lfp (block_base g kn mdecl) kn mdecl)) v
                (ptel mdecl ++ ctel cdecl) γ bs))
          (to_extended_list_k mdecl.(ind_params) #|cstr_args cdecl| ++ cstr_indices cdecl)) /\
    recarg_ok kn mdecl).
  { assert (hagS : forall R, genv_agree2 (fun _ _ => true) (kfree_name kn)
                     (gV (block_base g kn mdecl) kn mdecl R) (GM.gAr g kn mdecl R)).
    { intros R. have fr : forall c, kfree_name kn c -> (c == kn) = false.
      { intros c h. unfold kfree_name in h.
        destruct (eqb_spec c kn) as [->|]; [now rw eqb_refl in h|reflexivity]. }
      split; [|split; [|split]]; cbn; try (intros; reflexivity).
      - intros ind k u w args h. unfold ctor_of. now rw (fr _ h).
      - intros ind k u w pv' cv h. unfold branch_of. now rw (fr _ h). }
    destruct hsh as [hpp|[_ [[hmono] [[hX] [hkf hrok]]]]].
    - assert (hpos : forall i idecl k cdecl, nth_error (ind_bodies mdecl) i = Some idecl ->
        nth_error (ind_ctors idecl) k = Some cdecl ->
        postel kn mdecl i (ptel mdecl ++ ctel cdecl) (cstr_concl kn mdecl i cdecl)).
      { intros i idecl k cdecl hn hk. destruct (hctor i idecl k cdecl hn hk) as [hb [cunivs [_ oc]]].
        eapply postel_of_ctor; [exact (plain_tel_ctor _ _ _ _ _ _ hpp hn hk)|exact oc|].
        eapply psh_ctor; [exact hoi|exact hn|exact hk]. }
      split; [constructor; exact (ctor_mono_on_of _ _ _ _ (mono_sat_closed _)
                                    (ctor_mono_of_postel _ kn mdecl (eq_sym (onNpars hoi)) hpos))|].
      split; [constructor; intros hrb; exact (ro_hX univs retro kn mdecl rest wfr hfresh IH hud hoi hrb hma hpp)|].
      split; [constructor; intros hrb; exact (GMRel.ro_agree univs retro kn mdecl rest hoi hrb hpp)|].
      split.
      + constructor. intros i idecl k cdecl v γ bs hn hk.
        exact (postel_sub2 kn mdecl (gV (block_base g kn mdecl) kn mdecl (block_lfp (block_base g kn mdecl) kn mdecl))
                 (GM.gAr g kn mdecl (block_lfp (block_base g kn mdecl) kn mdecl)) v
                 (fun _ _ _ => eqS_refl _) (GMRel.ro_hag' (g:=g) kn mdecl _)
                 (fun ind args hk'' x hx => hx) i _ _ (hpos i idecl k cdecl hn hk) _ _ _ eq_refl γ bs).
      + intros i idecl k cdecl q dd Δd ind' u' args' s' hn hk hq hb hd hm.
        have hps := recarg_pos_shape _ _ _ _ _ _ _ _ _ _ _ (hpos i idecl k cdecl hn hk)
                      (plain_tel_ctor _ _ _ _ _ _ hpp hn hk) hq hb hd hm.
        destruct (pos_shape_concl _ _ _ _ _ _ _ _ _ _ hps hd) as [hu ha].
        split; [exact (pos_shape_dom _ _ _ _ hps)|split; [exact hu|exact ha]].
    - split; [constructor; exact hmono|].
      split; [constructor; intros _ u v j idecl args hu hv;
              exact (hX u v j idecl args hu hv
                       (mono_sat_of_wf (mk_global_env univs rest retro) _ _ u v wfr eq_refl hv))|].
      split; [constructor; intros _ R i idecl k cdecl v hn hk;
              exact (tagreeA_kfree kn _ _ v _ _ (hagS R) (proj2 (andb_prop _ _
                       (tkfree_app_inv _ _ _ _ (proj1 (andb_prop _ _ (hkf i idecl k cdecl hn hk)))))))|].
      split; [|exact hrok].
      constructor. intros i idecl k cdecl v γ bs hn hk.
      exact (ctor_kfree_transfer kn mdecl i cdecl _ _ v γ bs (hagS _) (hkf i idecl k cdecl hn hk) _ _ _ eq_refl). }
  destruct hfacts as [[hmono] [[hXr] [[hagr] [[htr] hrecarg]]]].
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
      (genv_agree_sym _ _ _ (step_agree_fresh (g:=g) univs retro kn (InductiveDecl mdecl) rest hfresh)) hp). }
  assert (hcself : forall i idecl k cdecl v, block_noocc kn mdecl = true ->
    nth_error (ind_bodies mdecl) i = Some idecl -> nth_error (ind_ctors idecl) k = Some cdecl ->
    tagree (g) v (block_step g kn mdecl) v (ctel cdecl)).
  { intros i idecl k cdecl v hno hn hk.
    exact (tagree_noocc (g) (block_step g kn mdecl) _ kn _
             (fun c u v => eqS_refl _)
             (genv_agree_sym _ _ _ (step_agree_other (g:=g) kn (InductiveDecl mdecl) rest))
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
    pose proof (fst (GM.arities_rec_sound (gsh:=gsh) (gcc:=gcc) Sp hS GS univs retro kn mdecl rest (ind_universes mdecl)
                        (block_lfp (block_base (g) kn mdecl) kn mdecl) wfr hfresh IH hma
                        (block_lfp_inv _ kn mdecl)
                        (gs_fix (GS _) (_, _) _)
                        (fun u v j idecl args _ _ hj hp _ => match eq_true_false_abs _ (hall j idecl hj) hp with end))) as snd'.
    assert (hgA : genv_agree (declared_name (mk_global_env univs rest retro)) (g) gA)
      by exact (GM.gV_agree_rest' (g:=g) univs retro kn mdecl (arities_decl mdecl) rest _ hfresh).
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
    destruct (htr i idecl 0 cdecl v junk (pv ++ bs) hn hk) as [hm _].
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
    destruct (gm_sound_in_par Sp hS (GS _) _ _ (ind_universes mdecl) _ IH wfr eq_refl) as [[sr _] parr].
    destruct (parr irr no_own (fun ind u0 md id w0 w0' a hown => match diff_false_true hown with end))
      as [hparr].
    set (w := subst_instance_valuation u v) in *. set (w' := subst_instance_valuation u' v') in *.
    set (pv := firstn mdecl.(ind_npars) args) in *.
    destruct (block_noocc kn mdecl) eqn:hno.
    + set (gR := g) in *.
      set (gA := block_step g kn (arities_decl mdecl)) in *.
      destruct (gm_sound_in_par Sp hS (GS _) _ _ (ind_universes mdecl) _ hma wfr eq_refl) as [[sa _] para].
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
      have hg0 := block_base_ok g kn mdecl (gm_ok _ _ _ IH).
      have hnp : ind_npars mdecl = context_assumptions (ind_params mdecl) := eq_sym (onNpars hoi).
      assert (hrestV : forall R, genv_agree (declared_name Σr) g (gV g0 kn mdecl R))
        by (intros R; exact (GM.gV_agree_rest' (g:=g) univs retro kn mdecl mdecl rest R hfresh)).
      assert (hrV : forall R w0, tagree g w0 (gV g0 kn mdecl R) w0 (ptel mdecl))
        by (intros R w0; exact (tagree_tclosed _ _ _ w0 0 _ (hrestV R) hp)).
      assert (hparV : forall R R' w0, tagree (gV g0 kn mdecl R) w0 (gV g0 kn mdecl R') w0 (ptel mdecl))
        by (intros R R' w0; exact (tagree_trans _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hrV R w0)) (hrV R' w0))).

      rw (block_step_rec g kn mdecl hno) in hft hft' |- *.
      cbn [g_ind gV inductive_mind inductive_ind]. rw eqb_refl.
      refine (fib_lfp_irr g0 kn mdecl hnp hparV _ (mono_sat_closed _) hmono (irr_agree irr) (irr_agree_trans irr)
                (vagree_irr_agree irr)
                (fun w0 => satisfies w0 (global_ext_constraints (Σr, ind_universes mdecl)))
                (fun w0 w0' h => satisfies_vagree _ _ _ h)
                (fun w0 hs0 => ltac:(destruct wfr as [[hu0] _]; apply satisfies_union in hs0 as [_ hs0];
                                     exact (mono_sat_of_univs _ _ hu0 hs0)))
                _ _ w w' i args hw hw' ha hft hft').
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
        pose proof (rel_small_le univs retro kn mdecl rest wfr hfresh IH hoi hma (hXr hrb) (hagr hrb) R hRi hRl j jd k cdecl w0 _
                     hj hk hG hrelj hpv0 hts) as hs.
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
          pars_fit (GM.gAr_source true g kn mdecl R) mdecl (subst_instance_valuation u0 v0) a0 ->
          fib (bbnd mdecl (subst_instance_valuation u0 v0)) (R (subst_instance_valuation u0 v0)) j0 a0 ∈
            𝕍 (lvl (subst_instance_valuation u0 v0) jd0.(ind_sort))).
        { intros u0 v0 j0 jd0 a0 hu0 hv0 hj0 hnp0 [hle0 hp0].
          destruct (supported_rec _ _ hsup hno) as [hpb|hrb].
          - have e := proj1 (prop_block_body _ _ _ _ hpb hj0).
            destruct (Sort.is_propositional (ind_sort jd0)); [discriminate hnp0|discriminate e].
          - refine (sub_in_univ _ _ _ _ (hXr hrb
                      u0 v0 j0 jd0 a0 hu0 hv0 hj0 hnp0 _)).
            + intros x hx. apply ZFincomp in hx. destruct hx as [hx1 hx2].
              apply ZFincomp. split; [exact hx1|exact (hRl _ _ _ _ hx2)].
            + split; [exact hle0|].
              refine (tsat_agree _ _ _ _ _ _ _ _ (tagree_tclosed (declared_name Σr) _ _ _ 0 _ _ hp)
                        (fun _ => eqS_refl _) hp0).
              exact (genv_agree_trans _ _ _ _ (genv_agree_sym _ _ _ (hrestV R))
                       (GM.gV_agree_rest' (g:=g) univs retro kn mdecl (arities_decl mdecl) rest _ hfresh)). }
        destruct (GM.arities_rec_sound_source_par (gsh:=gsh) (gcc:=gcc) Sp hS GS true univs retro kn mdecl rest (ind_universes mdecl) R
                    wfr hfresh IH hma hRi (gs_fix (GS _) (_, _) _) hX)
          as [[sa _] para].
        assert (hown : own_stmt (Σa, ind_universes mdecl) (gV g0 kn mdecl R) irr own).
        { intros ind u0 md id w1 w1' a hown [hdm hdn] hcons ha1 hs1 hs1' hpf hpf'.
          apply andb_prop in hown as [hown hu0]. apply andb_prop in hown as [hm _].
          apply eqb_eq in hm. apply eqb_eq in hu0. subst u0.
          destruct (declared_minductive_cons_inv univs retro kn _ rest _ _ hfresh hdm) as [[_ e]|[hne _]];
            [|contradiction].
          assert (emd : md = arities_decl mdecl) by (now injection e). subst md.
          cbn [g_ind gV]. rw hm eqb_refl.
          pose proof (instance_valuation_satisfies (gcc:=gcc) Σa Σr _ _ _ w1 wfr eq_refl hud hcons hs1) as hGa.
          pose proof (instance_valuation_satisfies (gcc:=gcc) Σa Σr _ _ _ w1' wfr eq_refl hud hcons hs1') as hGa'.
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
          exact (rel_small univs retro kn mdecl rest wfr hfresh IH hoi hma (hXr hrb) (hagr hrb) i idecl k cdecl v pv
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
  - exact hmono.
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
          exact (rel_field_prop univs retro kn mdecl rest wfr hfresh IH hoi hma (hXr hrb) (hagr hrb) i idecl 0 cdecl v pv bs
                   hn hk hv hpv hf hbl hbs j hj hjs). }
    destruct (hctor i idecl 0 cdecl hn hk) as [hb [cunivs [hcu oc]]].
    have hfr := tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hpg v)) (fun _ => eqS_refl _) hf.
    pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hcself i idecl 0 cdecl v eq_refl hn hk))
                  (fun i => sym (penv_agree _ _ _ _ _ _ (hpg v) i)) hbs) as hbr.
    pose proof (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hctel i idecl 0 cdecl v eq_refl hn hk))
                  (fun i => eqS_refl _) hbr) as hba.
    exact (sorts_ctx_props _ _ snda _ _ _ (on_cargs oc) v _ bs hv (hpsat v pv hv hfr) hba hbl j hj hjs).
  - exact hrecarg.
  - intros i idecl hn.
    exact (ind_indices_closed _ _ sndr _ _ _ _ (Alli_nth_error _ _ _ _ _ _ (onInductives hoi) hn)).
  - intros i idecl k cdecl v pv bs hn hk hv hpv hf hbs. constructor.
    destruct (hctor i idecl k cdecl hn hk) as [hb [cunivs [_ oc]]].
    have hic := ind_indices_closed _ _ sndr _ _ _ _ hb.
    have hfr := tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (hpg v)) (fun _ => eqS_refl _) hf.
    have hself : genv_agree (declared_name (mk_global_env univs rest retro)) (g)
                   (block_step g kn mdecl)
      := genv_agree_sym _ _ _ (step_agree_fresh (g:=g) univs retro kn (InductiveDecl mdecl) rest hfresh).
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
                       (genv_agree_sym _ _ _ (step_agree_other (g:=g) kn (InductiveDecl mdecl) rest)) hnoi) _).
      exact (map_interp_env _ _ _ _ _ (tenv_agree _ _ _ _ _ _ _ _ (hcself i idecl k cdecl v eq_refl hn hk)
                                         (penv_agree _ _ _ _ _ _ (hpg v)))).
    + (* a recursive block: they are typed in the arities at the block's fixed point *)
      set (L := block_lfp (block_base (g) kn mdecl) kn mdecl).
      set (gA := GM.gAr g kn mdecl L).
      assert (hsndA : forall Γ t T,
        (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, mdecl.(ind_universes)) ;;; Γ |- t : T ->
        Pty (mk_global_env univs ((kn, InductiveDecl (arities_decl mdecl)) :: rest) retro, mdecl.(ind_universes)) gA Γ t T).
      { destruct (Sort.is_propositional (ind_sort idecl)) eqn:hip.
        - assert (hall : forall j id, nth_error (ind_bodies mdecl) j = Some id -> Sort.is_propositional id.(ind_sort)).
          { destruct (supported_rec _ _ hsup hno) as [hpb|hrb].
            - intros j id hj. exact (proj1 (prop_block_body _ _ _ _ hpb hj)).
            - exfalso. now rw (rel_block_relevant _ _ _ _ hrb hn) in hip. }
          exact (fst (GM.arities_rec_sound (gsh:=gsh) (gcc:=gcc) Sp hS GS univs retro kn mdecl rest (ind_universes mdecl) L wfr hfresh IH hma
                        (block_lfp_inv _ kn mdecl)
                        (gs_fix (GS _) (_, _) _)
                        (fun u v j idecl args _ _ hj hp _ => match eq_true_false_abs _ (hall j idecl hj) hp with end))).
        - assert (hrb : rel_block kn mdecl).
          { destruct (supported_rec _ _ hsup hno) as [hpb|hrb]; [|exact hrb].
            exfalso. rw (proj1 (prop_block_body _ _ _ _ hpb hn)) in hip. discriminate. }
          exact (fst (ro_sndL univs retro kn mdecl rest wfr hfresh IH hma (hXr hrb))). }
      assert (hgA : genv_agree (declared_name (mk_global_env univs rest retro)) (g) gA)
        by exact (GM.gV_agree_rest' (g:=g) univs retro kn mdecl (arities_decl mdecl) rest _ hfresh).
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
      destruct (htr i idecl k cdecl v junk (pv ++ bs) hn hk) as [hm hl].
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
      have hSr := GM.gV_agree_rest (g:=g) univs retro kn mdecl rest L hfresh.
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
End GMB.




(** A block whose constructors are checked against its arities. *)
Lemma block_ok_of {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} {psh : PositivityShape} univs retro kn mdecl rest :
  wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
  env_model (mk_global_env univs rest retro) ->
  on_udecl univs mdecl.(ind_universes) ->
  on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl ->
  supported_decl kn mdecl -> plain_decl kn mdecl ->
  block_ok (mk_global_env univs rest retro) kn mdecl.
Proof.
  intros wfr hfresh IH hud hoi hsup hpl.
  exact (GMB.block_ok_of (g:=genv_of rest) (fun _ _ _ => True) (fun _ _ _ _ => I) (fun _ _ _ _ _ _ x => x) (fun _ => shape_guard_sound)
    univs retro kn mdecl rest wfr hfresh (env_gm _ IH) hud hoi hsup (GMB.shape_of_plain univs retro kn mdecl rest hpl)).
Qed.

Lemma only_supported_tail univs retro kn d rest :
  only_supported (mk_global_env univs ((kn, d) :: rest) retro) ->
  only_supported (mk_global_env univs rest retro).
Proof. intros h. now inversion h. Qed.

(** ** The interpretation of quotients

    The value of a quotient constant ([ModelSound.quot_val]), the
    abstraction over the binders of its schema around [quot_sem], inhabits
    the schema: [Quot α r] denotes the set of the classes of [α] for the
    equivalence [r] generates, [Quot.mk α r a] the class of [a],
    [Quot.lift α r β f h q] the union of the image of [q] under [f], which
    is [f a] for [q] the class of [a] since [h] makes [f] constant on the
    classes, and [Quot.ind] a proof. *)

(** The abstractions over the first [n] products of [T] are in [T]. *)
Fixpoint pi_ok g v (n : nat) (body : (nat -> ZFSet) -> ZFSet) (T : term) (γ : nat -> ZFSet) : SProp :=
  match n, T with
  | 0, _ => body γ ∈ interp g v γ T
  | S n, tProd _ _ s2 A B =>
    if Sort.is_propositional s2 then FalseS
    else ∀ a ∈ interp g v γ A, pi_ok g v n body B (scons a γ)
  | S _, _ => FalseS
  end.

Lemma pi_lam_mem g v n : forall body T γ, headok g v γ T -> pi_ok g v n body T γ ->
  pi_lam_sem g v n body T γ ∈ interp g v γ T.
Proof.
  induction n as [|n IH]; intros body T γ hT h; [exact h|].
  destruct T; try (cbn [pi_ok] in h; destruct h; fail).
  cbn [pi_ok] in h. cbn [headok] in hT.
  match goal with h : context [Sort.is_propositional ?s] |- _ => destruct (Sort.is_propositional s) eqn:hs end;
    [destruct h|].
  cbn [pi_lam_sem interp]. rw hs. apply lam_in_pi.
  - intros a ha. exact (lvl_product_cod v _ _ _ hs (fstS (sndS hT a ha))).
  - intros a ha. exact (IH _ _ _ (sndS (sndS hT a ha)) (h a ha)).
Qed.

Definition quot_lu : Universe.t := Universe.make (LevelExpr.make (Level.lvar 0)).
Definition quot_kn : kername := (MPfile [], "").
Definition quot_rel : term :=
  match quot_type quot_kn quot_kn quot_kn QuotType with
  | tProd _ _ _ _ (tProd _ _ _ R _) => R
  | _ => tRel 0
  end.

Lemma quot_name_declared Σ c k : quot_name_kind Σ (Some c) k ->
  exists d, declared_constant Σ c d /\ d.(cst_quot) = Some k.
Proof.
  cbn. destruct (lookup_env Σ c) as [[d|]|] eqn:h; try easy.
  intros hk. exists d. split; [apply lookup_global_Some_if_In; exact h|exact hk].
Qed.

Lemma quot_type_value {cf : checker_flags} Σ q cbq v α r :
  env_model Σ -> declared_constant Σ q cbq -> cbq.(cst_quot) = Some QuotType ->
  α ∈ interp_sort v (sType quot_lu) ->
  r ∈ interp (genv_of Σ.(declarations)) v (scons α (fun _ => ∅)) quot_rel ->
  app (app ((genv_of Σ.(declarations)).(g_const) q [quot_lu] v) α) r ≡ quotSet α r.
Proof.
  intros hm hq hk hα hr.
  destruct (em_quot _ hm q cbq QuotType [quot_lu] v hq hk) as [e].
  destruct (em_quot_ty _ hm q cbq QuotType hq hk) as [_ [q' [m' [e' hT]]]].
  rw hT in e.
  refine (trans (fequal (fun X => app (app X α) r) e) _).
  cbn.
  refine (trans (fequal (fun X => app X r) (app_lam _ _ α hα)) _).
  exact (app_lam _ _ r hr).
Qed.

Lemma quot_mk_value {cf : checker_flags} Σ mk cbm v α r a :
  env_model Σ -> declared_constant Σ mk cbm -> cbm.(cst_quot) = Some QuotMk ->
  α ∈ interp_sort v (sType quot_lu) ->
  r ∈ interp (genv_of Σ.(declarations)) v (scons α (fun _ => ∅)) quot_rel ->
  a ∈ α ->
  app (app (app ((genv_of Σ.(declarations)).(g_const) mk [quot_lu] v) α) r) a ≡ qcls α r a.
Proof.
  intros hm hq hk hα hr ha.
  destruct (em_quot _ hm mk cbm QuotMk [quot_lu] v hq hk) as [e].
  destruct (em_quot_ty _ hm mk cbm QuotMk hq hk) as [_ [q' [m' [e' hT]]]].
  rw hT in e.
  refine (trans (fequal (fun X => app (app (app X α) r) a) e) _).
  cbn.
  refine (trans (fequal (fun X => app (app X r) a) (app_lam _ _ α hα)) _).
  refine (trans (fequal (fun X => app X a) (app_lam _ _ r hr)) _).
  exact (app_lam _ _ a ha).
Qed.

(** The domains of [Quot.lift]: its quotient argument is a class and its
    function respects the relation, by the equality [h] proves. *)
Lemma quot_lift_facts {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} univs retro rest q mk e w α r β f h x :
  env_model (mk_global_env univs rest retro) -> wf (mk_global_env univs rest retro) ->
  quot_name_kind (mk_global_env univs rest retro) (Some q) QuotType ->
  quot_eq_shape (mk_global_env univs rest retro) (Some e) ->
  tele_in (genv_of rest) w (quot_type q mk e QuotLift) (fun _ => ∅) [α; r; β; f; h; x] ->
  (∃ a ∈ α, x ≡ qcls α r a) ∧ (∀ a ∈ α, (∀ b ∈ α, qrel r a b -> app f a ≡ app f b)).
Proof.
  intros hm wfr hq he ht. destruct (quot_name_declared _ _ _ hq) as [dq [hdq hkq]].
  cbn in ht. destruct ht as [hα [hr [hβ [hf [hh [hx _]]]]]].
  have hx' := transpS (fun X => x ∈ X) (quot_type_value _ _ _ w α r hm hdq hkq hα hr) hx.
  refine (mkAndS (quotSet_inv _ _ _ hx') _).
  intros a ha b hb hab.
  have h1 := propPi_app _ _ _ _ hh ha.
  have h2 := propPi_app _ _ _ _ h1 hb.
  have h3 := propPi_app _ _ _ _ h2 hab.
  have hs := quot_eq_shaped _ wfr e he.
  eapply eq_elim; [eassumption|exact hs|exact h3].
Qed.

Lemma quot_mem {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} univs retro rest kn cb k v :
  env_model (mk_global_env univs rest retro) -> wf (mk_global_env univs rest retro) ->
  cb.(cst_quot) = Some k -> cb.(cst_body) = None ->
  quot_schema retro k = Some cb.(cst_type) -> quot_names_kinds (mk_global_env univs rest retro) kn k ->
  headok (genv_of rest) v (fun _ => ∅) cb.(cst_type) ->
  const_val (genv_of rest) v cb ∈ interp (genv_of rest) v (fun _ => ∅) cb.(cst_type).
Proof.
  intros hm wfr hk hb hs hn hh. unfold const_val, quot_val. rw hb hk.
  unfold quot_schema in hs.
  destruct (Retroknowledge.retro_quot retro) as [q|] eqn:eq; [|discriminate].
  destruct (Retroknowledge.retro_quot_mk retro) as [mk|] eqn:em; [|discriminate].
  destruct (Retroknowledge.retro_eq retro) as [e|] eqn:ee; [|discriminate].
  injection hs as hT. rw -hT in hh |- *.
  destruct k; cbn [quot_names_kinds retroknowledge] in hn.
  - apply pi_lam_mem; [exact hh|]. cbn. intros α hα r hr. exact (quotSet_in_univ _ α r hα).
  - destruct hn as [_ hq]. rw eq in hq. destruct (quot_name_declared _ _ _ hq) as [dq [hdq hkq]].
    apply pi_lam_mem; [exact hh|]. cbn. intros α hα r hr a ha.
    exact (transpS (fun X => qcls α r a ∈ X) (sym (quot_type_value _ _ _ v α r hm hdq hkq hα hr)) (qcls_in _ _ _ ha)).
  - destruct hn as [hq [_ he]]. rw eq in hq. rw ee in he.
    apply pi_lam_mem; [exact hh|]. cbn. intros α hα r hr β hβ f hf h hh' x hx.
    destruct (quot_lift_facts univs retro rest q mk e v α r β f h x hm wfr hq he
      (mkAndS hα (mkAndS hr (mkAndS hβ (mkAndS hf (mkAndS hh' (mkAndS hx ttS))))))) as [[a0 [ha0 ex]] hresp].
    refine (transpS (fun X => X ∈ β)
      (sym (trans (fequal (fun X => ⋃ (repl X (app f))) ex) (qlift_cls _ _ _ a0 hresp ha0))) _).
    exact (app_in_pi _ _ _ _ _ hf ha0).
  - destruct hn as [hq hmk]. rw eq in hq. rw em in hmk.
    destruct (quot_name_declared _ _ _ hq) as [dq [hdq hkq]].
    destruct (quot_name_declared _ _ _ hmk) as [dm [hdm hkm]].
    cbn. apply empty_in_propPi; intros α hα. apply empty_in_propPi; intros r hr.
    apply empty_in_propPi; intros β hβ. apply empty_in_propPi; intros h hh'.
    apply empty_in_propPi; intros x hx.
    have hx' := transpS (fun X => x ∈ X) (quot_type_value _ _ _ v α r hm hdq hkq hα hr) hx.
    destruct (quotSet_inv _ _ _ hx') as [a0 [ha0 ex]].
    have h1 := propPi_app _ _ _ _ hh' ha0.
    exact (transpS (fun X => ∅ ∈ app β X) (trans (quot_mk_value _ _ _ v α r a0 hm hdm hkm hα hr ha0) (sym ex)) h1).
Qed.

Lemma quot_decl_info Σ kn cb k : on_quot_decl Σ kn cb -> cb.(cst_quot) = Some k ->
  cb.(cst_body) = None /\ quot_schema Σ.1.(retroknowledge) k = Some cb.(cst_type) /\ quot_names_kinds Σ.1 kn k.
Proof. unfold on_quot_decl. intros h hk. rw hk in h. destruct h as [hb [_ [hs hn]]]. easy. Qed.

Lemma quot_schema_type retro k T : quot_schema retro k = Some T -> exists q m e, T = quot_type q m e k.
Proof.
  intros h. unfold quot_schema in h.
  destruct (Retroknowledge.retro_quot retro), (Retroknowledge.retro_quot_mk retro), (Retroknowledge.retro_eq retro);
    try discriminate h. injection h as <-. eexists _, _, _. reflexivity.
Qed.

(** Run 252, A1: the blocks of an environment given by their semantic data.
    Each block is supported and has a shape ([GMB.shape_decl]) over the
    interpretation [genv_of rest] of the declarations before it, given that
    this interpretation is a model (run 261: the shape check of a nested
    block may use the smallness of the earlier blocks; run 263: so are the
    interpretations of all the shorter prefixes, for the containers
    registered with the environment check): plain
    ([plain_decl], [shape_env_of_supported]) or nested through containers
    ([GMB.nested_shape]). *)
Fixpoint shape_env {cf : checker_flags} univs retro (decls : global_declarations) : Prop :=
  match decls with
  | [] => True
  | (kn, InductiveDecl mdecl) :: rest =>
      (supported_decl kn mdecl /\
       ((forall k, env_model (mk_global_env univs (skipn k rest) retro)) -> GMB.shape_decl (g:=genv_of rest) univs retro kn mdecl rest)) /\
      shape_env univs retro rest
  | (_, ConstantDecl _) :: rest => shape_env univs retro rest
  end.

Lemma shape_env_tail {cf : checker_flags} univs retro kn d rest :
  shape_env univs retro ((kn, d) :: rest) -> shape_env univs retro rest.
Proof. destruct d; cbn; [exact id|exact proj2]. Qed.

Lemma shape_env_of_supported {cf : checker_flags} univs retro decls :
  only_supported (mk_global_env univs decls retro) -> shape_env univs retro decls.
Proof.
  unfold only_supported; cbn. induction decls as [|[kn [cb|mdecl]] rest IH]; cbn; intros h; [exact I| |].
  - exact (IH (Forall_inv_tail h)).
  - destruct (Forall_inv h) as [hs hp].
    exact (conj (conj hs (fun _ => GMB.shape_of_plain univs retro kn mdecl rest hp)) (IH (Forall_inv_tail h))).
Qed.

(** ** What the model asks of positivity

    The counterpart of [guard_sound] for inductive types: a supported block
    that the kernel accepts over an environment that has a model (its
    positivity is part of [on_inductive], through [on_inductive_positive])
    has an interpretation, that is, the environment extended by the block
    has a model.  The statement is over any generic model [genv_model Sp]
    whose satisfaction predicate [Sp] contains the constraints and is
    stable under dropping declarations, so it serves both the ordinary chain
    ([Sp] trivial, [genv_of]) and the realized one ([Sp] the satisfaction of
    the constraints, any [genv]).  The model of a well-formed environment
    ([env_model_wf_pos]) and the realized block step
    ([ModelGenericBlocks.G.realized_cons_block_pos]) take it as a
    hypothesis.  It is stated for the criterion [pc] of [wf] and
    [on_inductive]; every criterion whose accepted constructors are positive
    in the comparison sense ([PositivityShape]) provides it
    ([comparison_positivity_sound]), the production criterion of PCUIC
    among them ([Instance/PositivityInst.v]). *)
Definition positivity_sound {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {gcc : GuardCheckerCorrect} : Type :=
  forall (Sp : global_env -> universes_decl -> valuation -> Prop),
    (forall Σ φ v, satisfies v (global_ext_constraints (Σ, φ)) -> Sp Σ φ v) ->
    (forall univs d rest retro φ v,
       Sp (mk_global_env univs (d :: rest) retro) φ v -> Sp (mk_global_env univs rest retro) φ v) ->
  forall (g : genv) univs retro kn mdecl rest,
    wf (mk_global_env univs rest retro) -> fresh_global kn rest ->
    genv_model Sp (mk_global_env univs rest retro) g ->
    on_udecl univs mdecl.(ind_universes) ->
    on_inductive (lift_typing typing) (mk_global_env univs rest retro, mdecl.(ind_universes)) kn mdecl ->
    supported_decl kn mdecl -> GMB.shape_decl (g:=g) univs retro kn mdecl rest ->
    genv_model Sp (mk_global_env univs ((kn, InductiveDecl mdecl) :: rest) retro) (block_step g kn mdecl).

Lemma comparison_positivity_sound {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} {psh : PositivityShape} :
  positivity_sound.
Proof.
  intros Sp hS hSu g univs retro kn mdecl rest wfr hfresh IH hud hon hs hp.
  exact (GM.env_model_cons (g:=g) Sp hSu univs retro kn (InductiveDecl mdecl) rest _ wfr eq_refl hfresh IH
    (hs, GMB.block_ok_of (g:=g) Sp hS hSu (fun _ => shape_guard_sound) univs retro kn mdecl rest wfr hfresh IH hud hon hs hp)).
Qed.

(** By induction on a well-formed environment with supported blocks whose
    axioms have types satisfying [P], its interpretation is a model, provided
    those types contain the element chosen in them and the blocks have
    interpretations ([positivity_sound]). *)
Theorem env_model_wf_pos {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} (P : global_declarations -> term -> Prop) univs retro decls :
  positivity_sound ->
  retro = Retroknowledge.empty ->
  (forall Σr φ T s, env_model Σr -> wf Σr -> P Σr.(declarations) T ->
     (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_ok Σr φ T) ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  shape_env univs retro decls ->
  axioms_ok P decls ->
  env_model (mk_global_env univs decls retro).
Proof.
  intros hpos hretro hval hu hdecls hov0 hna0.
  enough (hall : forall k, env_model (mk_global_env univs (skipn k decls) retro)) by exact (hall 0).
  revert hov0 hna0. induction hdecls as [|rest kn d hrest IHs hd]; intros hov hna.
  { intros k. destruct k; cbn [skipn];
      constructor; try exact hretro; intros *; intros hc; exfalso; first [exact hc|exact (proj1 hc)]. }
  have wfr : wf (mk_global_env univs rest retro) by (split; [exact (MRSquash.box hu)|exact hrest]).
  have IHall := IHs (shape_env_tail _ _ _ _ _ hov) (axioms_ok_tail _ _ _ _ hna).
  intros [|k]; [cbn [skipn]|exact (IHall k)].
  have IH : env_model (mk_global_env univs rest retro) := IHall 0.
  pose proof (kn_fresh _ _ _ _ _ _ hd) as hfresh. pose proof (on_udecl_udecl _ _ _ _ _ _ hd) as hud.
  pose proof (on_global_decl_d _ _ _ _ _ _ hd) as hon. cbn in hud, hon.
  destruct d as [cb|mdecl]; cbn in hud, hon.
  - apply (env_model_cons univs retro kn (ConstantDecl cb) rest _ wfr eq_refl hfresh IH). cbn.
    unfold on_constant_decl in hon. destruct hon as [hon [hquot]]. destruct hon as [hbody' [s [hty _]]].
    cbn in hbody', hty.
    destruct (sound_in _ (cst_universes cb) _ IH wfr eq_refl) as [snd _].
    destruct (snd [] _ _ hty) as [hwty [_ hhd]].
    split; [exact hud|]. split; [exact hwty|].
    have hqi : forall k, cst_quot cb = Some k -> cst_body cb = None /\ exists q m e, cst_type cb = quot_type q m e k.
    { intros k hk. destruct (quot_decl_info _ _ _ _ hquot hk) as [hb [hs _]].
      split; [exact hb|exact (quot_schema_type _ _ _ hs)]. }
    have hql : Box (cst_quot cb = Some QuotLift ->
      forall u v, lift_ok (genv_of rest) (subst_instance_valuation u v) (cst_type cb)).
    { constructor. intros hk u v. destruct (quot_decl_info _ _ _ _ hquot hk) as [_ [hs hn]].
      change (quot_schema retro QuotLift = Some (cst_type cb)) in hs. unfold quot_schema in hs.
      destruct (Retroknowledge.retro_quot retro) as [q|] eqn:eq; [|discriminate].
      destruct (Retroknowledge.retro_quot_mk retro) as [mk|] eqn:em; [|discriminate].
      destruct (Retroknowledge.retro_eq retro) as [e|] eqn:ee; [|discriminate].
      injection hs as hT.
      change (quot_names_kinds (mk_global_env univs rest retro) kn QuotLift) in hn.
      cbn [quot_names_kinds retroknowledge] in hn. destruct hn as [hq [_ he]]. rw eq in hq. rw ee in he.
      intros α r β f h x ht. rw -hT in ht.
      exact (quot_lift_facts univs retro rest q mk e _ α r β f h x IH wfr hq he ht). }
    cbn in hna. destruct (cst_body cb) as [b|] eqn:hb; cbn in hbody'.
    + destruct (snd [] _ _ hbody') as [hwb [hsem]].
      split; [intros b' e; injection e as <-; exact hwb|]. split; [exact hqi|]. split; [exact hql|].
      constructor. intros v hv. unfold const_val. rw hb. exact (hsem v (fun _ => ∅) hv ttS).
    + split; [intros b' e; discriminate e|]. split; [exact hqi|]. split; [exact hql|].
      destruct (cst_quot cb) as [k|] eqn:hk.
      * destruct (quot_decl_info _ _ _ _ hquot hk) as [_ [hs hn]].
        constructor. intros v hv.
        exact (quot_mem univs retro rest kn cb k v IH wfr hk hb hs hn (hhd v (fun _ => ∅) hv ttS)).
      * assert (hP : P rest (cst_type cb)) by (destruct hna as [h _]; exact (h eq_refl eq_refl)).
        constructor. intros v hv. unfold const_val. rw hb hk. exact (hval _ _ _ _ IH wfr hP hty v hv).
  - destruct hov as [hvar _].
    exact (gm_fields _ _ _ (hpos (fun _ _ _ => True) (fun _ _ _ _ => I) (fun _ _ _ _ _ _ x => x) (genv_of rest)
      univs retro kn mdecl rest wfr hfresh (env_gm _ IH) hud hon (proj1 hvar) (proj2 hvar IHall))).
Qed.

(** The same for a criterion with [PositivityShape], such as the
    production criterion of PCUIC. *)
Theorem env_model_wf_gen {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} {psh : PositivityShape} (P : global_declarations -> term -> Prop) univs retro decls :
  retro = Retroknowledge.empty ->
  (forall Σr φ T s, env_model Σr -> wf Σr -> P Σr.(declarations) T ->
     (Σr, φ) ⨾ [] ⊢ T : tSort s -> axiom_ok Σr φ T) ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  only_supported (mk_global_env univs decls retro) ->
  axioms_ok P decls ->
  env_model (mk_global_env univs decls retro).
Proof.
  intros hretro hval hu hdecls hov.
  exact (env_model_wf_pos P univs retro decls comparison_positivity_sound hretro hval hu hdecls
           (shape_env_of_supported univs retro decls hov)).
Qed.

(** By induction on a well-formed environment with supported blocks and
    safe axioms, its interpretation is a model. *)
Theorem env_model_wf {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {gsh : GuardShape} {psh : PositivityShape} em ac (hem : em = true -> em_hyp) (hac : ac = true -> ac_hyp)
    univs retro decls :
  retro = Retroknowledge.empty ->
  on_global_univs univs ->
  on_global_decls (lift_typing typing) univs retro decls ->
  only_supported (mk_global_env univs decls retro) ->
  safe_axioms_decls em ac decls ->
  env_model (mk_global_env univs decls retro).
Proof.
  intros hretro hu hdecls hov hsa.
  refine (env_model_wf_gen (fun rest T => safe_axiom_type em ac rest T) univs retro decls hretro _ hu hdecls hov
            (safe_axioms_ok _ _ _ hsa)).
  intros Σr φ T s hm wfr hT hty. exact (safe_axiom_ok Σr hm wfr em ac hem hac φ T s hT hty).
Qed.

End ModelBlocks.
