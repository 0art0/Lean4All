(* Distributed under the terms of the MIT license. *)
(** * M6 (B3c): the new-block facts of a nested block

    Two further documented decidable restrictions on a nested block, and
    their semantic consequences:
    - [closedu_mindb md]: the parameters, the sorts and indices of the
      bodies, and the arguments and indices of the constructors are
      universe-closed ([closedu 0]).  It is checked on the source block and
      on its compiled target [mvp_compile rest kn tg md] (computable).
      Universe-closed terms are interpreted alike at every valuation
      [subst_instance_valuation u v] and at [v] ([closedu_interp]), which
      bridges the arbitrary valuations of [rm_small], [rm_cidx], ... and the
      valuation [subst_instance_valuation [] v] the transfer works at.
      For a monomorphic block the restriction is derivable from typing
      (Task 4).
    - [no_projsb md]: the source bodies have no primitive projections (the
      compiled target never has any). *)

From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubst PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations NestedMvpCompile NestedMvpTarget ModelNestedGenv ModelNestedEnvCons.
From MetaRocq.SetModel Require Import ModelGenericBlockRealization.

(** ** The restrictions *)

Definition closedu_declb (d : context_decl) : bool :=
  closedu 0 d.(decl_type) && option_default (closedu 0) d.(decl_body) true.

Definition closedu_ctxb (Γ : context) : bool := forallb closedu_declb Γ.

Definition closedu_ctorb (c : constructor_body) : bool :=
  closedu_ctxb c.(cstr_args) && forallb (closedu 0) c.(cstr_indices).

Definition closedu_bodyb (b : one_inductive_body) : bool :=
  closedu_sort 0 b.(ind_sort) && closedu_ctxb b.(ind_indices) && forallb closedu_ctorb b.(ind_ctors).

Definition closedu_mindb (md : mutual_inductive_body) : bool :=
  closedu_ctxb md.(ind_params) && forallb closedu_bodyb md.(ind_bodies).

Definition no_projsb (md : mutual_inductive_body) : bool :=
  forallb (fun b => is_nil b.(ind_projs)) md.(ind_bodies).

(** ** Their specifications *)

Lemma closedu_ctxb_rev Γ : closedu_ctxb (List.rev Γ) = closedu_ctxb Γ.
Proof. rw /closedu_ctxb forallb_rev. reflexivity. Qed.

Lemma closedu_mindb_params md : closedu_mindb md -> closedu_ctxb md.(ind_params).
Proof. by move/andP=> []. Qed.

Lemma closedu_mindb_body md i b : closedu_mindb md -> nth_error md.(ind_bodies) i = Some b ->
  closedu_bodyb b.
Proof.
  move/andP=> [_ /forallb_forall h] hb. apply h. eapply nth_error_In; eassumption.
Qed.

Lemma closedu_bodyb_sort b : closedu_bodyb b -> closedu_sort 0 b.(ind_sort).
Proof. by move/andP=> [/andP [h _] _]. Qed.

Lemma closedu_bodyb_indices b : closedu_bodyb b -> closedu_ctxb b.(ind_indices).
Proof. by move/andP=> [/andP [_ h] _]. Qed.

Lemma closedu_bodyb_ctor b k c : closedu_bodyb b -> nth_error b.(ind_ctors) k = Some c ->
  closedu_ctorb c.
Proof.
  move/andP=> [_ /forallb_forall h] hc. apply h. eapply nth_error_In; eassumption.
Qed.

Lemma closedu_ctorb_args c : closedu_ctorb c -> closedu_ctxb c.(cstr_args).
Proof. by move/andP=> []. Qed.

Lemma closedu_ctorb_indices c : closedu_ctorb c -> forallb (closedu 0) c.(cstr_indices).
Proof. by move/andP=> []. Qed.

Lemma no_projsb_spec md i b : no_projsb md -> nth_error md.(ind_bodies) i = Some b ->
  b.(ind_projs) = [].
Proof.
  move/forallb_forall=> h hb. move: (h b (nth_error_In _ _ hb)).
  by destruct (ind_projs b).
Qed.

(** ** Direct recursive fields

    A field of an MVP source that concludes in the block itself has the
    shape [mvp_rec_shapeb]: products whose domains do not mention the block,
    concluding in [tInd kn j u args] at the block's own instance. *)
Lemma decompose_prods_noocc kn t s Δ T s' : no_ind_occ kn t ->
  FixShape.decompose_prods t s = (Δ, T, s') -> no_ind_occ kn T.
Proof.
  induction t in s, Δ, T, s' |- *; cbn; intros h hd; try (injection hd as _ <- _; exact h).
  { exact (IHt _ _ _ _ h hd). }
  { destruct (FixShape.decompose_prods t2 _) as [[Δ0 T0] s0] eqn:e. injection hd as _ <- _.
    apply andb_prop in h as [_ h]. exact (IHt2 _ _ _ _ h e). }
  (* the decomposition reads through an arity lift, as the occurrence test does *)
  exact (IHt2 _ _ _ _ h hd).
Qed.

Lemma decompose_prods_rec_shape kn u ars t s Δ T s' :
  mvp_rec_shapeb kn u ars t -> FixShape.decompose_prods t s = (Δ, T, s') ->
  exists ind args, T = tInd ind u args /\ ind.(inductive_mind) = kn /\ nth_error ars ind.(inductive_ind) = Some #|args| /\
    forallb (no_ind_occ kn) args.
Proof.
  induction t in s, Δ, T, s' |- *; cbn; intros h hd; try discriminate.
  - destruct (FixShape.decompose_prods t2 _) as [[Δ0 T0] s0] eqn:e. injection hd as _ <- _.
    apply andb_prop in h as [_ h]. exact (IHt2 _ _ _ _ h e).
  - injection hd as _ <- _. destruct (andb_prop _ _ h) as [h1 ha]. destruct (andb_prop _ _ h1) as [h2 h3].
    destruct (andb_prop _ _ h2) as [hm hu].
    move: hu; case: eqb_spec => // -> _. move: hm; case: eqb_spec => // hm _. move: h3; case: eqb_spec => // hlt _.
    now exists ind, args.
Qed.

Lemma decompose_prods_rename f t s Δ T s' : FixShape.decompose_prods t s = (Δ, T, s') ->
  exists Δ', FixShape.decompose_prods (nested_map_names f t) s = (Δ', nested_map_names f T, s') /\
    #|Δ'| = #|Δ|.
Proof.
  induction t in s, Δ, T, s' |- *; cbn; intros hd;
    try (injection hd as <- <- <-; exists []; split; reflexivity).
  { exact (IHt _ _ _ _ hd). }
  { destruct (FixShape.decompose_prods t2 _) as [[Δ0 T0] s0] eqn:e. injection hd as <- <- <-.
    destruct (IHt2 _ _ _ _ e) as [Δ' [e' hl]]. rw e'. eexists; split; [reflexivity|].
    rw !length_app hl //. }
  exact (IHt2 _ _ _ _ hd).
Qed.

Module ModelNestedNewInd (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedEnvCons.ModelNestedEnvCons Z C.

(** ** Scope closedness of a source block, as a decidable restriction

    [ind_closed] is what the plain path derives from the typing of a block
    (see [block_ok_of]).  For a nested source it is checked instead:
    [mvp_closedb P md] is the boolean mirror of [ind_closed P md b] for every
    body [b], with [P] the names declared in the environment of the block. *)
Definition ind_closedb (P : kername -> bool) (md : mutual_inductive_body) (b : one_inductive_body) : bool :=
  (md.(ind_npars) =? context_assumptions md.(ind_params)) &&
  tclosed P 0 (List.rev md.(ind_params)) &&
  forallb (fun c => tclosed P #|md.(ind_params)| (List.rev c.(cstr_args)) &&
    forallb (wfm P (#|c.(cstr_args)| + #|md.(ind_params)|)) c.(cstr_indices) &&
    (#|c.(cstr_indices)| =? context_assumptions b.(ind_indices))) b.(ind_ctors).

(** G4: the indices of every body are closed under the parameters too
    (on the plain path, [ind_indices_closed] from the typed arity). *)
Definition mvp_closedb (P : kername -> bool) (md : mutual_inductive_body) : bool :=
  forallb (fun b => ind_closedb P md b && tclosed P #|md.(ind_params)| (List.rev b.(ind_indices))) md.(ind_bodies).

Lemma ind_closedb_spec P md b : ind_closedb P md b -> ind_closed P md b.
Proof.
  rw /ind_closedb => /andP [/andP [/Nat.eqb_eq hn hp] /forallb_forall hc]. split; [exact hn|exact hp|].
  apply Forall_forall. intros c hin. move: (hc c hin) => /andP [/andP [h1 h2] /Nat.eqb_eq h3].
  now repeat split.
Qed.

Lemma ind_closedb_complete P md b : ind_closed P md b -> ind_closedb P md b.
Proof.
  intros [hn hp hc]. rw /ind_closedb hn Nat.eqb_refl hp /=.
  apply forallb_forall. intros c hin. move: (proj1 (Forall_forall _ _) hc c hin) => [h1 [h2 h3]].
  now rw h1 h2 h3 Nat.eqb_refl.
Qed.

Lemma mvp_closedb_spec P md i b : mvp_closedb P md -> nth_error md.(ind_bodies) i = Some b -> ind_closed P md b.
Proof.
  rw /mvp_closedb => /forallb_forall h hb.
  exact (ind_closedb_spec P md b (proj1 (andb_prop _ _ (h b (nth_error_In _ _ hb))))).
Qed.

Lemma mvp_closedb_indices P md i b : mvp_closedb P md -> nth_error md.(ind_bodies) i = Some b ->
  tclosed P #|md.(ind_params)| (List.rev b.(ind_indices)).
Proof.
  rw /mvp_closedb => /forallb_forall h hb. exact (proj2 (andb_prop _ _ (h b (nth_error_In _ _ hb)))).
Qed.

Import L.
Set Default Goal Selector "!".

(** ** Universe-closed terms do not see the instance *)

Lemma closedu_interp g v u γ t : genv_ok g -> closedu 0 t ->
  interp g (subst_instance_valuation u v) γ t ≡ interp g v γ t.
Proof.
  intros hg hc. pose proof (interp_subst_instance g v u t γ hg) as e.
  rw (closedu_subst_instance u t hc) in e. symmetry. exact e.
Qed.

Lemma closedu_lvl v u s : closedu_sort 0 s -> lvl (subst_instance_valuation u v) s = lvl v s.
Proof. intros hc. rw -lvl_subst_instance closedu_subst_instance_univ //. Qed.

Lemma closedu_tagree g v u T : genv_ok g -> closedu_ctxb T ->
  tagree g (subst_instance_valuation u v) g v T.
Proof.
  intros hg. induction T as [|d T IH]; cbn; [intros; exact ttS|].
  intros h. destruct (andb_prop _ _ h) as [h1 hT]. destruct (andb_prop _ _ h1) as [ht hb]. split.
  - intros γ. exact (closedu_interp g v u γ _ hg ht).
  - destruct (decl_body d) as [b|]; cbn in hb.
    + split; [intros γ; exact (closedu_interp g v u γ _ hg hb)|exact (IH hT)].
    + exact (IH hT).
Qed.

Lemma closedu_map_interp g v u γ l : genv_ok g -> forallb (closedu 0) l ->
  map (interp g (subst_instance_valuation u v) γ) l ≡ map (interp g v γ) l.
Proof.
  intros hg hl. apply ST.map_eqS. intros a ha.
  apply closedu_interp; [exact hg|]. move/forallb_forall: hl. now apply.
Qed.

(** The constructions of a universe-closed block do not see the instance. *)
Lemma closedu_ind_agree g v u md b : genv_ok g -> closedu_ctxb md.(ind_params) -> closedu_bodyb b ->
  ind_agree g (subst_instance_valuation u v) g v md b.
Proof.
  intros hg hp hb. split.
  - apply closedu_tagree; [exact hg|]. rw /ptel closedu_ctxb_rev. exact hp.
  - intros k c hc. pose proof (closedu_bodyb_ctor b k c hb hc) as hcc. split.
    + apply closedu_tagree; [exact hg|]. rw /ctel closedu_ctxb_rev. exact (closedu_ctorb_args c hcc).
    + intros γ. exact (closedu_map_interp g v u γ _ hg (closedu_ctorb_indices c hcc)).
Qed.

(** ** Semantic transport along the renaming [kn ↦ tg] *)
Lemma uncn_rename f m t F e : uncn m (nested_map_names f t) F e = uncn m t F e.
Proof.
  induction m as [|m IHm] in t, F, e |- *; [reflexivity|].
  induction t in F, e |- *; try reflexivity.
  - exact (IHt F e).
  - cbn. apply IHm.
Qed.

Lemma dsetp_renamed g0 kn tg mt nb v m t γ γ' : src_occb kn tg nb t -> (forall i, γ i ≡ γ' i) ->
  dsetp (nested_step g0 kn tg mt nb) v m t γ ≡
  dsetp (block_step g0 tg mt) v m (nested_map_names (mvp_rename kn tg) t) γ'.
Proof.
  induction m as [|m IH] in t, γ, γ' |- *; [intros; reflexivity|].
  induction t in γ, γ' |- *; try (intros; cbn; reflexivity).
  { intros ht e. exact (IHt γ γ' ht e). }
  cbn [nested_map_names dsetp]. intros ht e.
  rw /src_occb /= in ht. apply andb_prop in ht as [h1 h2].
  apply andb_prop in h1 as [hA1 hB1]. apply andb_prop in h2 as [hA2 hB2].
  assert (hA : src_occb kn tg nb t1) by (rw /src_occb hA1 hA2; reflexivity).
  assert (hB : src_occb kn tg nb t2) by (rw /src_occb hB1 hB2; reflexivity).
  assert (eA : interp (nested_step g0 kn tg mt nb) v γ t1 ≡
               interp (block_step g0 tg mt) v γ' (nested_map_names (mvp_rename kn tg) t1))
    by exact (trans (GR.nested_step_interp_renamed g0 kn tg mt nb v γ t1 hA) (interp_ext _ _ _ _ _ e)).
  apply fequal. apply repl_ext; [exact eA|]. intros a _.
  apply repl_ext; [|intros; reflexivity]. apply IH; [exact hB|].
  apply scons_ext; [reflexivity|exact e].
Qed.

Lemma tenv_assumptions_env g v g' v' T T' γ γ' bs :
  forallb is_assumption T -> forallb is_assumption T' -> #|T| = #|T'| -> (forall i, γ i ≡ γ' i) ->
  forall i, tenv g v T γ bs i ≡ tenv g' v' T' γ' bs i.
Proof.
  induction T as [|d T IH] in T', γ, γ', bs |- *; destruct T' as [|d' T']; cbn; try discriminate;
    [intros _ _ _ e; exact e|].
  rw /is_assumption. destruct (decl_body d), (decl_body d'); try discriminate.
  intros h h' hl e. apply IH; [exact h|exact h'|lia|]. apply scons_ext; [reflexivity|exact e].
Qed.

Lemma closedu_interp2 g v u u' γ t : genv_ok g -> closedu 0 t ->
  interp g (subst_instance_valuation u v) γ t ≡ interp g (subst_instance_valuation u' v) γ t.
Proof. intros hg hc. exact (trans (closedu_interp g v u γ t hg hc) (sym (closedu_interp g v u' γ t hg hc))). Qed.

Lemma closedu_tagree2 g v u u' T : genv_ok g -> closedu_ctxb T ->
  tagree g (subst_instance_valuation u v) g (subst_instance_valuation u' v) T.
Proof.
  intros hg hc. exact (tagree_trans _ _ _ _ _ _ _ (closedu_tagree g v u T hg hc)
                         (tagree_sym _ _ _ _ _ (closedu_tagree g v u' T hg hc))).
Qed.

Lemma closedu_ind_agree2c g v u u' md b : genv_ok g -> closedu_ctxb md.(ind_params) -> forallb closedu_ctorb b.(ind_ctors) ->
  ind_agree g (subst_instance_valuation u v) g (subst_instance_valuation u' v) md b.
Proof.
  intros hg hp hb. split.
  - apply closedu_tagree2; [exact hg|]. rw /ptel closedu_ctxb_rev. exact hp.
  - intros k c hc. have hcc : closedu_ctorb c by (move/forallb_forall: hb; apply; eapply nth_error_In; eassumption). split.
    + apply closedu_tagree2; [exact hg|]. rw /ctel closedu_ctxb_rev. exact (closedu_ctorb_args c hcc).
    + intros γ. exact (trans (closedu_map_interp g v u γ _ hg (closedu_ctorb_indices c hcc))
                          (sym (closedu_map_interp g v u' γ _ hg (closedu_ctorb_indices c hcc)))).
Qed.

Lemma closedu_ind_agree2 g v u u' md b : genv_ok g -> closedu_ctxb md.(ind_params) -> closedu_bodyb b ->
  ind_agree g (subst_instance_valuation u v) g (subst_instance_valuation u' v) md b.
Proof. intros hg hp hb. apply closedu_ind_agree2c; [exact hg|exact hp|]. by move/andP: hb => [_ ->]. Qed.

Lemma pars_fit_len g m w args : pars_fit g m w args -> m.(ind_npars) <= #|args|.
Proof.
  intros hf. destruct (Nat.leb_spec m.(ind_npars) #|args|) as [l|l]; [exact l|].
  move: (fstS hf). rw (proj2 (Nat.leb_gt _ _) l). intros [].
Qed.

Lemma pars_fit_firstn g m w args : pars_fit g m w args -> pars_fit g m w (firstn m.(ind_npars) args).
Proof.
  intros hf. have hl := pars_fit_len _ _ _ _ hf. split.
  - rw length_firstn Nat.min_l // Nat.leb_refl. exact ttS.
  - rw firstn_firstn Nat.min_id. exact (sndS hf).
Qed.

Lemma source_relevant md b : mvp_source_okb md -> In b md.(ind_bodies) ->
  Sort.is_propositional b.(ind_sort) = false.
Proof.
  rw /mvp_source_okb => /forallb_forall h hb. move: (h b hb) => /andP [hs _].
  by destruct (Sort.is_propositional b.(ind_sort)).
Qed.

Lemma not_informative_ctors b : ~ ind_informative b -> b.(ind_ctors) = [].
Proof. intros h. destruct (ind_ctors b) eqn:e; [reflexivity|]. elim h. left. rw e. discriminate. Qed.

(** ** The new block of a nested environment step *)
Section NewInd.
Context {orc : NestedMvpInfer.mvp_orc} {ft : NestedMvpCompile.mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf}.
  Context {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
    (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) (g0 : genv) (hftnil : NestedMvpCompile.mvp_ftl = []).
  Let tg := mvp_target_name rest kn.
  Let mt := mvp_compile rest kn tg md.
  Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
  Let Σc := mk_global_env univs ((kn, InductiveDecl md) :: rest) retro.
  Let gt := block_step g0 tg mt.
  Let gs := nested_step g0 kn tg mt #|md.(ind_bodies)|.
  Let o := #|mvp_originals rest kn tg md|.
  Let body' i b := nested_declaration_body tg (mvp_instance md) o (mvp_params md) i (mvp_original_body rest kn tg md b).
  Context (wft : wf Σt) (modeled : realized_env_model Σt gt) (hg0 : genv_ok g0)
    (fkn : fresh_global kn rest) (sht : forall sel, ModelNestedBlockRealization.iblock_shape mt sel)
    (transfer : mvp_transfer_okb rest kn tg md) (hcx : NestedMvpIContainer.mvp_cx = false)
    (hssw : NestedMvpIContainer.mvp_ssw = false) (copy : mvp_copy_okb rest kn tg md)
    (keys_consistent : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
       consistent_instance_ext (mk_global_env univs rest retro, md.(ind_universes)) cmd.(ind_universes) k.1.2)
    (src : mvp_source_okb md) (deps : mvp_deps_okb rest kn tg md) (fok : mvp_fields_okb rest kn tg md) (bnd : mvp_bounded_okb kn md)
    (idx : mvp_indices_okb kn tg md) (pnoc : mvp_params_noocb kn tg md) (hpa : forallb is_assumption md.(ind_params))
    (hnp : md.(ind_npars) = #|md.(ind_params)|)
    (cls : closedu_mindb md) (clt : closedu_mindb mt) (nop : no_projsb md)
    (udecl : on_udecl univs md.(ind_universes))
    (hnov : md.(ind_variance) = None).

  Let ne : kn <> tg := fun e => mvp_target_name_neq rest kn (eq_sym e).
  Let hgt : genv_ok gt := block_step_ok g0 tg mt hg0.
  Let hgs : genv_ok gs := nested_step_ok g0 kn tg mt #|md.(ind_bodies)| hg0.

  Lemma decl_new ind mdecl idecl : declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
    mdecl = md /\ nth_error md.(ind_bodies) ind.(inductive_ind) = Some idecl.
  Proof.
    intros [hdm hn] hm. rw hm in hdm.
    destruct (declared_minductive_cons_inv univs retro kn (InductiveDecl md) rest kn mdecl fkn hdm)
      as [[_ e]|[hne _]].
    - injection e as <-. split; [reflexivity|exact hn].
    - now elim hne.
  Qed.

  Lemma decl_target i b : nth_error md.(ind_bodies) i = Some b ->
    declared_inductive Σt (mkInd tg i) mt (body' i b).
  Proof.
    intros hb. split; [exact (ST.declared_target univs retro rest kn tg md)|].
    exact (ST.body_target rest kn tg md i b hb).
  Qed.

  Lemma gs_ind_kn j u v a : j < #|md.(ind_bodies)| -> gs.(g_ind) (mkInd kn j) u v a = gt.(g_ind) (mkInd tg j) u v a.
  Proof. intros hj. rw /gs /nested_step /= eqb_refl. by rw (proj2 (Nat.ltb_lt _ _) hj). Qed.

  Lemma gs_ctor_kn j k u v a : j < #|md.(ind_bodies)| -> gs.(g_ctor) (mkInd kn j) k u v a = gt.(g_ctor) (mkInd tg j) k u v a.
  Proof. intros hj. rw /gs /nested_step /= eqb_refl. by rw (proj2 (Nat.ltb_lt _ _) hj). Qed.

  Lemma gs_branch_kn j k u v pv cv : j < #|md.(ind_bodies)| -> gs.(g_branch) (mkInd kn j) k u v pv cv = gt.(g_branch) (mkInd tg j) k u v pv cv.
  Proof. intros hj. rw /gs /nested_step /= eqb_refl. by rw (proj2 (Nat.ltb_lt _ _) hj). Qed.

  Lemma informative_target i b : ind_informative (body' i b).
  Proof. right. discriminate. Qed.

  Lemma target_npars' : mt.(ind_npars) = md.(ind_npars).
  Proof. rw hnp. exact (ST.target_npars rest kn tg md). Qed.

  Lemma ptel_closed_src : closedu_ctxb (ptel md).
  Proof. rw /ptel closedu_ctxb_rev. exact (closedu_mindb_params md cls). Qed.

  Lemma ptel_closed_tgt : closedu_ctxb (ptel mt).
  Proof. rw /ptel closedu_ctxb_rev. exact (closedu_mindb_params mt clt). Qed.

  (** The parameter telescopes agree at every instance. *)
  Lemma params_agree_at v u : tagree gs (subst_instance_valuation u v) gt (subst_instance_valuation u v) (ptel md).
  Proof.
    refine (tagree_trans _ _ _ _ _ _ _ (closedu_tagree2 gs v u [] _ hgs ptel_closed_src) _).
    refine (tagree_trans _ _ _ _ _ _ _ (ST.params_tagree rest kn tg md g0 v pnoc hpa) _).
    have h := closedu_tagree2 gt v [] u (ptel mt) hgt ptel_closed_tgt.
    rw (ST.ptel_target rest kn tg md hpa) in h. exact h.
  Qed.

  Lemma pars_fit_fwd v u args : pars_fit gs md (subst_instance_valuation u v) args ->
    pars_fit gt mt (subst_instance_valuation u v) args.
  Proof.
    intros [h1 h2]. rw /pars_fit target_npars' (ST.ptel_target rest kn tg md hpa). split; [exact h1|].
    exact (tsat_agree _ _ _ _ _ _ _ _ (params_agree_at v u) (fun _ => eqS_refl _) h2).
  Qed.

  Lemma pars_fit_bwd v u args : pars_fit gt mt (subst_instance_valuation u v) args ->
    pars_fit gs md (subst_instance_valuation u v) args.
  Proof.
    rw /pars_fit target_npars' (ST.ptel_target rest kn tg md hpa). intros [h1 h2]. split; [exact h1|].
    exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (params_agree_at v u)) (fun _ => eqS_refl _) h2).
  Qed.

  Lemma pars_fit_inst g m v u u' args : genv_ok g -> closedu_ctxb (ptel m) ->
    pars_fit g m (subst_instance_valuation u v) args -> pars_fit g m (subst_instance_valuation u' v) args.
  Proof.
    intros hg hc [h1 h2]. split; [exact h1|].
    exact (tsat_agree _ _ _ _ _ _ _ _ (closedu_tagree2 g v u u' _ hg hc) (fun _ => eqS_refl _) h2).
  Qed.

  Section Valid.
  Context φ v (hv : satisfies v (global_ext_constraints (Σt, φ))).

  (** The source's values at [[]] are the target's. *)
  Lemma ind_sem_nil i b args : nth_error md.(ind_bodies) i = Some b ->
    pars_fit gs md (subst_instance_valuation [] v) args ->
    ind_sem gs md b [] v args ≡ ind_sem gt mt (body' i b) [] v args.
  Proof.
    intros hb hf. have hl := pars_fit_len _ _ _ _ hf. rw hnp in hl.
    have hf' := pars_fit_firstn _ _ _ _ hf. rw hnp in hf'.
    exact (ST.ind_sem_transfer univs retro rest kn tg md g0 hftnil wft modeled ne (mvp_target_name_fresh rest kn) sht transfer hcx hssw copy deps keys_consistent φ v hv
             pnoc hpa hnp src fok bnd idx i b hb args hl hf').
  Qed.

  Lemma ind_sem_at i b u args : nth_error md.(ind_bodies) i = Some b ->
    pars_fit gs md (subst_instance_valuation u v) args ->
    ind_sem gs md b u v args ≡ ind_sem gt mt (body' i b) u v args.
  Proof.
    intros hb hf.
    have hbc := closedu_mindb_body md i b cls hb.
    have hbt := closedu_mindb_body mt i (body' i b) clt (ST.body_target rest kn tg md i b hb).
    refine (trans (ind_sem_agree _ _ _ _ _ _ _ _ args
              (closedu_ind_agree2 gs v u [] md b hgs (closedu_mindb_params md cls) hbc)) _).
    refine (trans (ind_sem_nil i b args hb (pars_fit_inst _ _ _ _ _ _ hgs ptel_closed_src hf)) _).
    exact (ind_sem_agree _ _ _ _ _ _ _ _ args
              (closedu_ind_agree2 gt v [] u mt _ hgt (closedu_mindb_params mt clt) hbt)).
  Qed.
  End Valid.

  Let ctor' i b c := nested_declaration_constructor tg (mvp_instance md) o (mvp_params md) i b.(ind_sort)
    (mvp_original_constructor rest kn tg md c).

  Lemma body'_ctors i b : (body' i b).(ind_ctors) = map (ctor' i b) b.(ind_ctors).
  Proof. rw /body' /ctor' /= map_map. reflexivity. Qed.

  Lemma ctor_target i b k c : nth_error b.(ind_ctors) k = Some c ->
    nth_error (body' i b).(ind_ctors) k = Some (ctor' i b c).
  Proof. intros h. by rw body'_ctors nth_error_map h. Qed.

  Lemma ctor_target_inv i b k c' : nth_error (body' i b).(ind_ctors) k = Some c' ->
    exists c, nth_error b.(ind_ctors) k = Some c /\ c' = ctor' i b c.
  Proof.
    rw body'_ctors nth_error_map. destruct (nth_error (ind_ctors b) k) as [c|]; cbn; [|discriminate].
    intros [= <-]. now exists c.
  Qed.

  Lemma body'_sort i b : (body' i b).(ind_sort) = b.(ind_sort).
  Proof. reflexivity. Qed.

  Lemma body'_relevance i b : (body' i b).(ind_relevance) = b.(ind_relevance).
  Proof. reflexivity. Qed.

  Lemma source_mono : md.(ind_universes) = Monomorphic_ctx.
  Proof. exact (ST.source_mono rest kn tg md transfer). Qed.

  Lemma nil_instance φ u : consistent_instance_ext (Σc, φ) md.(ind_universes) u -> u = [].
  Proof. rw source_mono. cbn. destruct u; [reflexivity|discriminate]. Qed.

  Lemma projs_ok_nil b x : b.(ind_projs) = [] -> projs_ok b x.
  Proof.
    intros e. rw /projs_ok e. destruct (Sort.is_propositional (ind_sort b)); [exact ttS|].
    intros j p h. destruct j; discriminate.
  Qed.

  Lemma ni_ind_new : forall φ ind mdecl idecl u v args, declared_inductive Σc ind mdecl idecl ->
    ind.(inductive_mind) = kn -> ind_informative idecl ->
    consistent_instance_ext (Σc, φ) mdecl.(ind_universes) u ->
    satisfies v (global_ext_constraints (Σc, φ)) ->
    pars_fit gs mdecl (subst_instance_valuation u v) args ->
    Box (gs.(g_ind) ind u v args ≡ ind_sem gs mdecl idecl u v args).
  Proof.
    intros φ [m i] mdecl idecl u v args hd hm _ hcu hv hf.
    destruct (decl_new _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
    have hu := nil_instance φ u hcu. subst u. rw (gs_ind_kn i _ _ _ (nth_error_Some_length hb)).
    pose proof hf as hf0.
    destruct (rm_ind _ _ modeled φ (mkInd tg i) mt (body' i b) [] v args (decl_target i b hb)
                (informative_target i b) (ST.target_instance univs retro rest kn tg md transfer φ) hv
                (pars_fit_fwd v [] args hf0)) as [e].
    constructor. exact (trans e (sym (ind_sem_nil φ v hv i b args hb hf0))).
  Qed.

  Lemma ni_sub_new : forall φ ind mdecl idecl u v args x, declared_inductive Σc ind mdecl idecl ->
    ind.(inductive_mind) = kn ->
    ind_informative idecl -> satisfies v (global_ext_constraints (Σc, φ)) ->
    x ∈ gs.(g_ind) ind u v args ->
    Box (pars_fit gs mdecl (subst_instance_valuation u v) args ∧
         x ∈ ind_sem gs mdecl idecl u v args ∧ projs_ok idecl x).
  Proof.
    intros φ [m i] mdecl idecl u v args x hd hm _ hv hx.
    destruct (decl_new _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
    rw (gs_ind_kn i _ _ _ (nth_error_Some_length hb)) in hx.
    destruct (rm_sub _ _ modeled φ (mkInd tg i) mt (body' i b) u v args x (decl_target i b hb)
                (informative_target i b) hv hx) as [h].
    constructor. destruct h as [hf [hs _]].
    pose proof (pars_fit_bwd v u args hf) as hf'.
    split; [exact hf'|split].
    - exact (transpS (fun X => x ∈ X) (sym (ind_sem_at φ v hv i b u args hb hf')) hs).
    - apply projs_ok_nil. exact (no_projsb_spec md i b nop hb).
  Qed.

  Lemma ni_noctors_new : forall ind mdecl idecl u v args x, declared_inductive Σc ind mdecl idecl ->
    ind.(inductive_mind) = kn ->
    idecl.(ind_ctors) = [] -> x ∈ gs.(g_ind) ind u v args -> Box FalseS.
  Proof.
    intros [m i] mdecl idecl u v args x hd hm he hx.
    destruct (decl_new _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
    rw (gs_ind_kn i _ _ _ (nth_error_Some_length hb)) in hx.
    exact (rm_noctors _ _ modeled (mkInd tg i) mt (body' i b) u v args x (decl_target i b hb)
             ltac:(by rw body'_ctors he) hx).
  Qed.

  Lemma ni_empty_new : forall ind mdecl idecl u v args, declared_inductive Σc ind mdecl idecl ->
    ind.(inductive_mind) = kn -> ~ ind_informative idecl ->
    pars_fit gs mdecl (subst_instance_valuation u v) args ->
    Box (gs.(g_ind) ind u v args ∈ interp_sort v (subst_instance_sort u idecl.(ind_sort))).
  Proof.
    intros [m i] mdecl idecl u v args hd hm hni _.
    destruct (decl_new _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
    have he := not_informative_ctors _ hni.
    have hs := source_relevant md b src (nth_error_In _ _ hb).
    have hcb := closedu_mindb_body md i b cls hb.
    rw (closedu_subst_instance_univ u _ (closedu_bodyb_sort b hcb)) (interp_sort_relevant_lvl v _ hs).
    assert (e : gs.(g_ind) (mkInd kn i) u v args ≡ ∅).
    { apply ZFext; [|exact (empty_sub _)]. intros x hx.
      destruct (ni_noctors_new (mkInd kn i) md b u v args x hd eq_refl he hx) as [f]. destruct f. }
    constructor. exact (transpS (fun X => X ∈ 𝕍 (lvl v (ind_sort b))) (sym e) (empty_in_univ _)).
  Qed.

  Lemma ni_ctor_new : forall ind k mdecl idecl u v args, declared_inductive Σc ind mdecl idecl ->
    ind.(inductive_mind) = kn ->
    Box (gs.(g_ctor) ind k u v args ≡ ctor_sem mdecl idecl k u v args).
  Proof.
    intros [m i] k mdecl idecl u v args hd hm.
    destruct (decl_new _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
    rw (gs_ctor_kn i _ _ _ _ (nth_error_Some_length hb)).
    destruct (rm_ctor _ _ modeled (mkInd tg i) k mt (body' i b) u v args (decl_target i b hb)) as [e].
    constructor. refine (trans e _). rw /ctor_sem /ctor_val target_npars' body'_sort. reflexivity.
  Qed.

  Lemma ni_irr_new : forall ind mdecl idecl, declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
    idecl.(ind_relevance) = Irrelevant -> Sort.is_propositional idecl.(ind_sort).
  Proof.
    intros [m i] mdecl idecl hd hm hr.
    destruct (decl_new _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
    exact (rm_irr _ _ modeled (mkInd tg i) mt (body' i b) (decl_target i b hb) hr).
  Qed.

  Lemma ni_single_ctors_new : forall ind mdecl idecl (s : sort) k cdecl,
    declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) k = Some cdecl -> k = 0.
  Proof.
    intros [m i] mdecl idecl s k cdecl hd hm hp.
    destruct (decl_new _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
    by rw (source_relevant md b src (nth_error_In _ _ hb)) in hp.
  Qed.

  Lemma ni_proj_rec_new : forall ind mdecl idecl, declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
    idecl.(ind_projs) <> [] ->
    ∑ cdecl, (idecl.(ind_ctors) = [cdecl]) ×
      on_projections mdecl ind.(inductive_mind) ind.(inductive_ind) idecl idecl.(ind_indices) cdecl ×
      (Sort.is_propositional idecl.(ind_sort) -> forallb Sort.is_propositional (asorts cdecl.(cstr_args))).
  Proof.
    intros [m i] mdecl idecl hd hm hp.
    destruct (decl_new _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
    exfalso. exact (hp (no_projsb_spec md i b nop hb)).
  Qed.

  Lemma ni_udecl_new : forall mdecl, declared_minductive Σc kn mdecl -> on_udecl Σc.(universes) mdecl.(ind_universes).
  Proof.
    intros mdecl hdm.
    destruct (declared_minductive_cons_inv univs retro kn (InductiveDecl md) rest kn mdecl fkn hdm)
      as [[_ e]|[hne _]]; [|now elim hne].
    injection e as <-. exact udecl.
  Qed.

  Lemma ni_idxcl_new (clo : mvp_closedb (declared_name Σc) md) : forall ind mdecl idecl, declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
    tclosed (declared_name Σc) #|mdecl.(ind_params)| (List.rev idecl.(ind_indices)).
  Proof.
    intros [m i] mdecl idecl hd hm.
    destruct (decl_new _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
    exact (mvp_closedb_indices _ md i b clo hb).
  Qed.

  (** Valuation bridges over universe-closed telescopes. *)
  Lemma tsat_vw g v u T γ γ' bs : genv_ok g -> closedu_ctxb T -> (forall j, γ j ≡ γ' j) ->
    tsat g v T γ bs -> tsat g (subst_instance_valuation u v) T γ' bs.
  Proof. intros hg hc e. exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (closedu_tagree g v u T hg hc)) e). Qed.

  Lemma tsat_wv g v u T γ γ' bs : genv_ok g -> closedu_ctxb T -> (forall j, γ j ≡ γ' j) ->
    tsat g (subst_instance_valuation u v) T γ bs -> tsat g v T γ' bs.
  Proof. intros hg hc e. exact (tsat_agree _ _ _ _ _ _ _ _ (closedu_tagree g v u T hg hc) e). Qed.

  Lemma tsmall_vw g v u n T γ γ' : genv_ok g -> closedu_ctxb T -> (forall j, γ j ≡ γ' j) ->
    tsmall g v n T γ -> tsmall g (subst_instance_valuation u v) n T γ'.
  Proof. intros hg hc e. exact (tsmall_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (closedu_tagree g v u T hg hc)) e). Qed.

  Lemma tsmall_wv g v u n T γ γ' : genv_ok g -> closedu_ctxb T -> (forall j, γ j ≡ γ' j) ->
    tsmall g (subst_instance_valuation u v) n T γ -> tsmall g v n T γ'.
  Proof. intros hg hc e. exact (tsmall_agree _ _ _ _ _ _ _ _ (closedu_tagree g v u T hg hc) e). Qed.

  Lemma penv_vw g v u m pv : genv_ok g -> closedu_ctxb (ptel m) ->
    forall j, penv g v m pv j ≡ penv g (subst_instance_valuation u v) m pv j.
  Proof. intros hg hc. exact (penv_agree _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (closedu_tagree g v u _ hg hc))). Qed.

  Lemma cindices_vw g v u m c pv bs : genv_ok g -> closedu_ctxb (ptel m) -> closedu_ctxb (ctel c) ->
    forallb (closedu 0) c.(cstr_indices) ->
    cindices g v m c pv bs ≡ cindices g (subst_instance_valuation u v) m c pv bs.
  Proof.
    intros hg hp hc hi. unfold cindices.
    refine (trans (map_interp_env _ _ _ _ _ (tenv_agree _ _ _ _ _ _ _ bs
              (tagree_sym _ _ _ _ _ (closedu_tagree g v u _ hg hc)) (penv_vw g v u m pv hg hp))) _).
    apply ST.map_eqS. intros t ht. symmetry. apply closedu_interp; [exact hg|].
    exact (proj1 (forallb_forall _ _) hi t ht).
  Qed.

  (** G4: the indices of a compiled original are the renamed source indices. *)
  Lemma body'_indices i b : List.rev (body' i b).(ind_indices) =
    map (fun d => nested_binder_decl (mvp_index_binder kn tg d)) (List.rev b.(ind_indices)).
  Proof.
    rw /body' /= /nested_body_indices /nested_binders_context /mvp_original_indices /=.
    rw !map_rev map_map List.rev_involutive. reflexivity.
  Qed.

  Lemma params_target : mt.(ind_params) = md.(ind_params).
  Proof.
    have h := f_equal (@List.rev _) (ST.ptel_target (ft:=ft) (hxf:=hxf) rest kn tg md hpa). rw /ptel !List.rev_involutive in h. exact h.
  Qed.

  Lemma ctor_src_assum b c : In b md.(ind_bodies) -> In c b.(ind_ctors) -> forallb is_assumption c.(cstr_args).
  Proof.
    intros hb hc. have hT := ST.source_field_facts rest kn tg md hcx copy deps b c fok bnd hb hc.
    rw -forallb_rev. apply forallb_forall. intros d hd. apply In_nth_error in hd as [j hj].
    rw /is_assumption. now rw (proj1 (hT j d hj)).
  Qed.

  Lemma ctor_tgt_assum i b c : forallb is_assumption (ctor' i b c).(cstr_args).
  Proof.
    rw -forallb_rev. change (forallb is_assumption (ctel (ctor' i b c))).
    rw /ctor' ST.ctor_fields. apply ST.nested_fields_assumptions.
  Qed.

  Lemma ctor_len i b c : In b md.(ind_bodies) -> In c b.(ind_ctors) ->
    #|(ctor' i b c).(cstr_args)| = #|c.(cstr_args)|.
  Proof.
    intros hb hc. rw -(ST.context_assumptions_forallb _ (ctor_tgt_assum i b c))
      -(ST.context_assumptions_forallb _ (ctor_src_assum b c hb hc)).
    exact (ST.ctor_assumptions rest kn tg md src b hb c hc i (ind_sort b)).
  Qed.

  Lemma ctel_closed_src i b k c : nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) k = Some c ->
    closedu_ctxb (ctel c).
  Proof.
    intros hb hk. rw /ctel closedu_ctxb_rev.
    exact (closedu_ctorb_args c (closedu_bodyb_ctor b k c (closedu_mindb_body md i b cls hb) hk)).
  Qed.

  Lemma ctel_closed_tgt i b k c : nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) k = Some c ->
    closedu_ctxb (ctel (ctor' i b c)).
  Proof.
    intros hb hk. rw /ctel closedu_ctxb_rev.
    exact (closedu_ctorb_args _ (closedu_bodyb_ctor _ k _
             (closedu_mindb_body mt i _ clt (ST.body_target rest kn tg md i b hb)) (ctor_target i b k c hk))).
  Qed.

  Lemma params_agree_v v : tagree gs v gt v (ptel md).
  Proof.
    refine (tagree_trans _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (closedu_tagree gs v [] _ hgs ptel_closed_src)) _).
    refine (tagree_trans _ _ _ _ _ _ _ (params_agree_at v []) _).
    exact (closedu_tagree gt v [] _ hgt ptel_closed_src).
  Qed.

  Lemma ni_single_args_new : forall ind mdecl idecl (s : sort) cdecl v pv bs,
    declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
    Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
    is_allowed_ind_elimination idecl.(ind_kelim) s ->
    nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    satisfies v (global_ext_constraints (Σc, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat gs v (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat gs v (ctel cdecl) (penv gs v mdecl pv) bs ->
    Box (all_in (fun x => x ≡ ∅) bs).
  Proof.
    intros [m i] mdecl idecl s cdecl v pv bs hd hm hp.
    destruct (decl_new _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m.
    by rw (source_relevant md idecl src (nth_error_In _ _ hb)) in hp.
  Qed.

  Lemma ni_field_prop_new : forall ind mdecl idecl cdecl v pv bs, declared_inductive Σc ind mdecl idecl ->
    ind.(inductive_mind) = kn ->
    idecl.(ind_projs) <> [] -> nth_error idecl.(ind_ctors) 0 = Some cdecl ->
    satisfies v (global_ext_constraints (Σc, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat gs v (ptel mdecl) junk pv ->
    #|bs| = context_assumptions cdecl.(cstr_args) ->
    tsat gs v (ctel cdecl) (penv gs v mdecl pv) bs ->
    forall j, j < #|bs| -> Sort.is_propositional (nth j (asorts cdecl.(cstr_args)) Sort.type0) ->
    Box (nth j bs ∅ ≡ ∅).
  Proof.
    intros [m i] mdecl idecl cdecl v pv bs hd hm hp.
    destruct (decl_new _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m.
    exfalso. exact (hp (no_projsb_spec md i idecl nop hb)).
  Qed.

  Lemma ni_cidx_new : forall ind mdecl idecl k cdecl v pv bs, declared_inductive Σc ind mdecl idecl ->
    ind.(inductive_mind) = kn ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    satisfies v (global_ext_constraints (Σc, mdecl.(ind_universes))) ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat gs v (ptel mdecl) junk pv ->
    tsat gs v (ctel cdecl) (penv gs v mdecl pv) bs ->
    Box (tsat gs v (List.rev idecl.(ind_indices)) (penv gs v mdecl pv) (cindices gs v mdecl cdecl pv bs)).
  Proof.
    intros [m i] mdecl idecl k cdecl v pv bs hd hm.
    destruct (decl_new _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b, cdecl into c.
    intros hk hv hl hp hbs.
    have hbi := nth_error_In _ _ hb. have hci := nth_error_In _ _ hk.
    have hl' : #|pv| = context_assumptions mt.(ind_params) by rw params_target.
    have hP := ptel_closed_src.
    have hPt : closedu_ctxb (ptel mt) by rw (ST.ptel_target rest kn tg md hpa).
    assert (hpt : tsat gt v (ptel mt) junk pv).
    { rw (ST.ptel_target rest kn tg md hpa).
      exact (tsat_agree _ _ _ _ _ _ _ _ (params_agree_v v) (fun _ => eqS_refl _) hp). }
    have hnp' : #|pv| = #|ind_params md| by rw hl (ST.context_assumptions_forallb _ hpa).
    assert (fit : pars_fit gt mt (subst_instance_valuation [] v) pv).
    { have e := pars_fit_intro gt mt (subst_instance_valuation [] v) pv [] ltac:(by rw target_npars' hnp)
        (tsat_vw gt v [] _ _ _ pv hgt hPt (fun _ => eqS_refl _) hpt).
      rw List.app_nil_r in e. exact e. }
    have hpe := ST.penv_transfer (ft:=ft) (hxf:=hxf) rest kn tg md g0 v hpa pv.
    have hbw := tsat_vw gs v [] _ _ _ bs hgs (ctel_closed_src i b k c hb hk) (penv_vw gs v [] md pv hgs hP) hbs.
    pose proof (fstS (ST.ctor_tsat_transfer univs retro rest kn tg md g0 hftnil wft modeled ne (mvp_target_name_fresh rest kn) sht transfer hcx hssw copy deps keys_consistent
                  _ v hv fok bnd b hbi c hci pv hnp' fit hpe i (ind_sort b) bs) hbw) as hbtw.
    have hbt := tsat_wv gt v [] _ _ _ bs hgt (ctel_closed_tgt i b k c hb hk) (fun j => sym (penv_vw gt v [] mt pv hgt hPt j)) hbtw.
    destruct (rm_cidx _ _ modeled (mkInd tg i) mt (body' i b) k (ctor' i b c) v pv bs (decl_target i b hb)
                (ctor_target i b k c hk) hv hl' hpt hbt) as [h].
    constructor.
    have hbct := closedu_mindb_body mt i _ clt (ST.body_target rest kn tg md i b hb).
    have hcct := closedu_bodyb_ctor _ k _ hbct (ctor_target i b k c hk).
    have hbcs := closedu_mindb_body md i b cls hb.
    have hccs := closedu_bodyb_ctor b k c hbcs hk.
    have hit : closedu_ctxb (List.rev (body' i b).(ind_indices)).
    { rw closedu_ctxb_rev. move: hbct => /andP [/andP [_ e] _]. exact e. }
    have his : closedu_ctxb (List.rev b.(ind_indices)).
    { rw closedu_ctxb_rev. move: hbcs => /andP [/andP [_ e] _]. exact e. }
    have hw := tsat_vw gt v [] _ _ _ _ hgt hit (penv_vw gt v [] mt pv hgt hPt) h.
    assert (hcw : cindices gt v mt (ctor' i b c) pv bs ≡ cindices gs (subst_instance_valuation [] v) md c pv bs).
    { refine (trans (cindices_vw gt v [] mt _ pv bs hgt hPt (ctel_closed_tgt i b k c hb hk)
                (proj2 (andb_prop _ _ hcct))) _).
      symmetry. eapply (ST.ctor_cindices_transfer (hxf:=hxf)); eassumption. }
    have hw' := transpS (fun l => tsat _ _ _ _ l) hcw hw.
    rw body'_indices in hw'.
    have hs := sndS (ST.tsat_renamed g0 kn tg mt #|md.(ind_bodies)| (subst_instance_valuation [] v) _ _ _ _
                 (eq_ind_r (fun l => forallb _ l) (eq_trans (forallb_rev _ _) (mvp_indices_okb_body _ _ _ idx b hbi)) eq_refl)
                 hpe) hw'.
    have hs' := tsat_wv gs v [] _ _ _ _ hgs his (fun j => sym (penv_vw gs v [] md pv hgs hP j)) hs.
    refine (transpS (fun l => tsat _ _ _ _ l) _ hs').
    symmetry. exact (cindices_vw gs v [] md c pv bs hgs hP (ctel_closed_src i b k c hb hk) (proj2 (andb_prop _ _ hccs))).
  Qed.

  Lemma ni_branch_new : forall ind k mdecl idecl u v pv cv, declared_inductive Σc ind mdecl idecl ->
    ind.(inductive_mind) = kn ->
    Box (gs.(g_branch) ind k u v pv cv ≡ branch_sem gs mdecl idecl k u v pv cv).
  Proof.
    intros [m i] k mdecl idecl u v pv cv hd hm.
    destruct (decl_new _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
    rw (gs_branch_kn i _ _ _ _ _ (nth_error_Some_length hb)).
    destruct (rm_branch _ _ modeled (mkInd tg i) k mt (body' i b) u v pv cv (decl_target i b hb)) as [e].
    constructor. refine (trans e _).
    have hbc := closedu_mindb_body md i b cls hb.
    have hbt := closedu_mindb_body mt i (body' i b) clt (ST.body_target rest kn tg md i b hb).
    refine (trans (branch_sem_agree _ _ _ _ k _ _ [] v pv cv
              (closedu_ind_agree2 gt v u [] mt _ hgt (closedu_mindb_params mt clt) hbt)) _).
    refine (trans _ (branch_sem_agree _ _ _ _ k _ _ u v pv cv
              (closedu_ind_agree2 gs v [] u md b hgs (closedu_mindb_params md cls) hbc))).
    rw /branch_sem body'_ctors nth_error_map.
    destruct (nth_error (ind_ctors b) k) as [c|] eqn:hk; cbn; [|reflexivity].
    have hbi := nth_error_In _ _ hb. have hci := nth_error_In _ _ hk.
    rw (ST.ctor_assumptions rest kn tg md src b hbi c hci i (ind_sort b)) (ctor_len i b c hbi hci).
    apply ST.map_eqS. intros j _. apply tenv_assumptions_env.
    - rw /ctel forallb_rev. exact (ctor_tgt_assum i b c).
    - rw /ctel forallb_rev. exact (ctor_src_assum b c hbi hci).
    - exact (eq_trans (List.length_rev _) (eq_trans (ctor_len i b c hbi hci) (eq_sym (List.length_rev _)))).
    - intros q. exact (sym (ST.penv_transfer rest kn tg md g0 v hpa pv q)).
  Qed.

  Lemma ni_small_new : forall ind mdecl idecl k cdecl v pv,
    declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    satisfies v (global_ext_constraints (Σc, mdecl.(ind_universes))) ->
    Sort.is_propositional idecl.(ind_sort) = false ->
    #|pv| = context_assumptions mdecl.(ind_params) ->
    tsat gs v (ptel mdecl) junk pv ->
    Box (tsmall gs v (lvl v idecl.(ind_sort)) (ctel cdecl) (penv gs v mdecl pv)).
  Proof.
    intros [m i] mdecl idecl k cdecl v pv hd hm.
    destruct (decl_new _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b, cdecl into c.
    intros hk hv hs hl hp.
    have hbi := nth_error_In _ _ hb. have hci := nth_error_In _ _ hk.
    have hl' : #|pv| = context_assumptions mt.(ind_params) by rw params_target.
    have hP := ptel_closed_src.
    have hPt : closedu_ctxb (ptel mt) by rw (ST.ptel_target rest kn tg md hpa).
    assert (hpt : tsat gt v (ptel mt) junk pv).
    { rw (ST.ptel_target rest kn tg md hpa).
      exact (tsat_agree _ _ _ _ _ _ _ _ (params_agree_v v) (fun _ => eqS_refl _) hp). }
    destruct (rm_small _ _ modeled (mkInd tg i) mt (body' i b) k (ctor' i b c) v pv (decl_target i b hb)
                (ctor_target i b k c hk) hv hs hl' hpt) as [h].
    constructor.
    have hnp' : #|pv| = #|ind_params md| by rw hl (ST.context_assumptions_forallb _ hpa).
    assert (fit : pars_fit gt mt (subst_instance_valuation [] v) pv).
    { have e := pars_fit_intro gt mt (subst_instance_valuation [] v) pv [] ltac:(by rw target_npars' hnp)
        (tsat_vw gt v [] _ _ _ pv hgt hPt (fun _ => eqS_refl _) hpt).
      rw List.app_nil_r in e. exact e. }
    pose proof (tsmall_vw gt v [] _ _ _ _ hgt (ctel_closed_tgt i b k c hb hk) (penv_vw gt v [] mt pv hgt hPt) h) as hw.
    pose proof (sndS (ST.ctor_tsmall_transfer univs retro rest kn tg md g0 hftnil wft modeled ne (mvp_target_name_fresh rest kn) sht transfer hcx hssw copy deps keys_consistent
                  _ v hv fok bnd b hbi c hci pv hnp' fit (ST.penv_transfer rest kn tg md g0 v hpa pv)
                  i (ind_sort b) _) hw) as hw'.
    exact (tsmall_wv gs v [] _ _ _ _ hgs (ctel_closed_src i b k c hb hk)
             (fun j => sym (penv_vw gs v [] md pv hgs hP j)) hw').
  Qed.

  Lemma ni_closed_new (clo : mvp_closedb (declared_name Σc) md) :
    forall ind mdecl idecl, declared_inductive Σc ind mdecl idecl ->
    ind.(inductive_mind) = kn -> ind_closed (declared_name Σc) mdecl idecl.
  Proof.
    intros [m i] mdecl idecl hd hm.
    destruct (decl_new _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m.
    exact (mvp_closedb_spec _ md i idecl clo hb).
  Qed.

  Lemma ni_recarg_new : forall ind mdecl idecl k cdecl q dd Δd ind' u' args' s',
    declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
    nth_error idecl.(ind_ctors) k = Some cdecl ->
    nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
    FixShape.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) = ind.(inductive_mind) -> u' = abstract_ind_instance mdecl.
  Proof.
    intros [m i] mdecl idecl k cdecl q dd Δd ind' u' args' s' hd hm.
    destruct (decl_new _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b, cdecl into c.
    intros hk hq _ hdec hm'. cbn in hm'.
    have hbi := nth_error_In _ _ hb. have hci := nth_error_In _ _ hk.
    assert (h : mvp_field_okb rest kn tg md dd.(decl_type)).
    { move: fok => /forallb_forall /(_ b hbi) /forallb_forall /(_ c hci) /forallb_forall
        /(_ dd (nth_error_In _ _ hq)). exact. }
    move: h => /andP [_ /orP [/orP [hn|hn]|hn]].
    - destruct (decl_type dd) eqn:et; cbn in hn; try discriminate.
      cbn in hdec. injection hdec as _ e1 _ _ _. rw -e1 in hm'.
      move: hn => /andP [hn _]. by rw hm' eqb_refl in hn.
    - have h := decompose_prods_noocc kn _ _ _ _ _ hn hdec. cbn in h.
      move: h => /andP [h _]. by rw hm' eqb_refl in h.
    - destruct (decompose_prods_rec_shape _ _ _ _ _ _ _ _ hn hdec) as [ind0 [args0 [e _]]].
      injection e as _ e2 _. rw e2. reflexivity.
  Qed.

  (** ** Induction on the new block (decision (a))

      Out of range ([j >= #|ind_bodies md|]) the source block is empty.  In
      range, the source's induction premise gives the target's at the
      predicate [P'] that is [P] on the source's bodies and trivial on the
      copies, and the target's induction principle concludes. *)
  Lemma ncf_nth (t : kername) u oo f q0 L res i d' :
    nth_error (nested_constructor_fields t u oo (mvp_fields f q0 L res)) i = Some d' ->
    exists d, nth_error L i = Some d /\ d'.(decl_body) = None /\
      d'.(decl_type) = nested_field_target t u oo (f (q0 + i) d.(decl_type)).
  Proof.
    induction L as [|d L IH] in q0, i |- *; cbn; [destruct i; discriminate|].
    destruct i as [|i]; cbn.
    - intros [= <-]. exists d. rw Nat.add_0_r. now split.
    - intros h. destruct (IH _ _ h) as [d0 [h1 [h2 h3]]]. exists d0. rw h3.
      replace (q0 + S i) with (S q0 + i) by lia. now split.
  Qed.

  Lemma rec_arg_facts b c dd Δd ind' u' args' s' : In b md.(ind_bodies) -> In c b.(ind_ctors) ->
    In dd c.(cstr_args) ->
    FixShape.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s') -> ind'.(inductive_mind) = kn ->
    ind'.(inductive_ind) < #|md.(ind_bodies)| /\ forallb (no_ind_occ kn) args' /\
    (forall g q, mvp_occurrence rest kn tg md g q dd.(decl_type) = None) /\
    src_occb kn tg #|md.(ind_bodies)| dd.(decl_type).
  Proof.
    intros hbi hci hd hdec hm.
    assert (h : mvp_field_okb rest kn tg md dd.(decl_type)).
    { move: fok => /forallb_forall /(_ b hbi) /forallb_forall /(_ c hci) /forallb_forall /(_ dd hd). exact. }
    have hso : src_occb kn tg #|md.(ind_bodies)| dd.(decl_type).
    { rw /src_occb (mvp_bounded_okb_spec kn md bnd b c dd hbi hci hd). move: h => /andP [-> _]. reflexivity. }
    move: h => /andP [_ /orP [/orP [hn|hn]|hn]].
    - exfalso. destruct (decl_type dd) eqn:et; cbn in hn; try discriminate.
      cbn in hdec. injection hdec as _ e1 _ _ _. rw -e1 in hm.
      move: hn => /andP [hn _]. by rw hm eqb_refl in hn.
    - exfalso. have h := decompose_prods_noocc kn _ _ _ _ _ hn hdec. cbn in h.
      move: h => /andP [h _]. by rw hm eqb_refl in h.
    - destruct (decompose_prods_rec_shape _ _ _ _ _ _ _ _ hn hdec) as [ind0 [args0 [e [_ [hlt hargs]]]]].
      injection e as e1 _ e3. subst ind0 args0.
      have hlt' : inductive_ind ind' < #|md.(ind_bodies)|.
      { have hs : nth_error (mvp_arities #|md.(ind_params)| md.(ind_bodies)) (inductive_ind ind') <> None by rw hlt.
        apply nth_error_Some in hs. by rw /mvp_arities length_map in hs. }
      split; [exact hlt'|split; [exact hargs|split; [|exact hso]]].
      intros g q. rw /mvp_occurrence. destruct (mvp_iocc rest kn (decl_type dd)) eqn:hno; [|reflexivity].
      destruct (g <=? q); [|reflexivity].
      destruct (decl_type dd) eqn:et; try reflexivity.
      cbn in hdec. injection hdec as _ e1 _ _ _. rw -e1 in hm. cbn in hno.
      move: hno => /andP [hn' _]. by rw hm eqb_refl in hn'.
  Qed.

  Lemma ctor'_rec_arg i b c q dd Δd ind' u' args' s' :
    In b md.(ind_bodies) -> In c b.(ind_ctors) -> nth_error c.(cstr_args) q = Some dd ->
    FixShape.decompose_prods dd.(decl_type) sProp = (Δd, tInd ind' u' args', s') -> ind'.(inductive_mind) = kn ->
    exists dd', nth_error (ctor' i b c).(cstr_args) q = Some dd' /\ dd'.(decl_body) = None /\
      dd'.(decl_type) = nested_map_names (mvp_rename kn tg) dd.(decl_type).
  Proof.
    intros hbi hci hq hdec hm.
    destruct (rec_arg_facts b c dd Δd ind' u' args' s' hbi hci (nth_error_In _ _ hq) hdec hm) as [_ [_ [hocc _]]].
    have hlq := nth_error_Some_length hq.
    have hlen := ctor_len i b c hbi hci.
    destruct (nth_error (ctor' i b c).(cstr_args) q) as [dd'|] eqn:hq';
      [|apply nth_error_None in hq'; lia].
    exists dd'. split; [reflexivity|].
    move: hq'. rw /ctor' /= (ST.ctor_orig_sorts rest kn tg md hcx copy deps b hbi c hci) nth_error_rev.
    { move: hlq. rw -hlen /ctor' /= (ST.ctor_orig_sorts rest kn tg md hcx copy deps b hbi c hci) List.length_rev. lia. }
    rw List.rev_involutive List.length_rev.
    intros h. destruct (ncf_nth _ _ _ _ _ _ _ _ _ h) as [d0 [h1 [h2 h3]]].
    rw nth_error_rev in h1.
    { rw List.length_rev. move: hlq hlen. rw /ctor' /= (ST.ctor_orig_sorts rest kn tg md hcx copy deps b hbi c hci) !List.length_rev. lia. }
    move: h1. rw List.rev_involutive.
    have el : #|nested_constructor_fields tg (mvp_instance md) o
        (mvp_fields (mvp_original_field rest kn tg md (mvp_first_occ rest kn (List.rev (cstr_args c)))) 0 (List.rev (cstr_args c))
           (fun q0 => mvp_params_at (mvp_npars md) q0 ++ map (nested_map_names (mvp_rename kn tg)) (cstr_indices c)))|
      = #|c.(cstr_args)|.
    { move: hlen. rw /ctor' /= (ST.ctor_orig_sorts rest kn tg md hcx copy deps b hbi c hci) List.length_rev. exact. }
    rw el List.length_rev. replace (#|cstr_args c| - S (#|cstr_args c| - S q)) with q by lia.
    rw hq. intros [= <-]. split; [exact h2|].
    rw h3 /mvp_original_field hocc. exact (mvp_view_of_term_target _ _ _ _).
  Qed.

  Lemma ni_rec_new : forall φ mdecl u v (P : nat -> list ZFSet -> ZFSet -> SProp),
    declared_minductive Σc kn mdecl -> satisfies v (global_ext_constraints (Σc, φ)) ->
    #|u| = #|abstract_instance mdecl.(ind_universes)| ->
    rec_step gs kn mdecl u v P ->
    forall j a x, x ∈ gs.(g_ind) {| inductive_mind := kn; inductive_ind := j |} u v a -> Box (P j a x).
  Proof.
    intros φ mdecl u v P hdm hv hu hs j a x hx.
    destruct (declared_minductive_cons_inv univs retro kn (InductiveDecl md) rest kn mdecl fkn hdm)
      as [[_ e]|[hne _]]; [|now elim hne].
    injection e as <-.
    rw source_mono in hu. destruct u; [|discriminate]. clear hu.
    destruct (Nat.ltb_spec j #|md.(ind_bodies)|) as [hj|hj]; cycle 1.
    { move: hx. rw /gs /nested_step /= eqb_refl (proj2 (Nat.ltb_ge _ _) hj). intros hx.
      destruct (ZFinempty x hx). }
    rw (gs_ind_kn j _ _ _ hj) in hx.
    pose (P' := fun j' a' x' => if j' <? #|md.(ind_bodies)| then P j' a' x' else TrueS).
    assert (hstep : rec_step gt tg mt [] v P').
    { intros j' idecl' k cdecl' pv iv bs hj' hk' hpv hpt hfit hih.
      rw /P'. destruct (Nat.ltb_spec j' #|md.(ind_bodies)|) as [hjn|hjn]; [|exact ttS].
      destruct (nth_error md.(ind_bodies) j') as [b|] eqn:hb; [|apply nth_error_None in hb; lia].
      rw (ST.body_target rest kn tg md j' b hb) in hj'. injection hj' as <-.
      destruct (ctor_target_inv _ _ _ _ hk') as [c [hk ->]].
      have hbi := nth_error_In _ _ hb. have hci := nth_error_In _ _ hk.
      have hnp' : #|pv| = #|md.(ind_params)| by rw hpv target_npars' hnp.
      assert (fit : pars_fit gt mt (subst_instance_valuation [] v) pv).
      { have e := pars_fit_intro gt mt (subst_instance_valuation [] v) pv [] hpv hpt.
        rw List.app_nil_r in e. exact e. }
      change (P j' (pv ++ iv) (ctor_val b k bs)).
      assert (hE : forall i, tenv gs (subst_instance_valuation [] v) (ctel c) (penv gs (subst_instance_valuation [] v) md pv) bs i ≡
          tenv gt (subst_instance_valuation [] v) (ctel (ctor' j' b c)) (penv gt (subst_instance_valuation [] v) mt pv) bs i).
      { apply tenv_assumptions_env.
        - rw /ctel forallb_rev. exact (ctor_src_assum b c hbi hci).
        - rw /ctel forallb_rev. exact (ctor_tgt_assum j' b c).
        - exact (eq_trans (List.length_rev _) (eq_trans (eq_sym (ctor_len j' b c hbi hci)) (eq_sym (List.length_rev _)))).
        - intros q. exact (ST.penv_transfer rest kn tg md g0 v hpa pv q). }
      apply (hs j' b k c pv iv bs hb hk).
      - rw target_npars' in hpv. exact hpv.
      - rw (ST.ptel_target rest kn tg md hpa) in hpt.
        exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (params_agree_at v [])) (fun _ => eqS_refl _) hpt).
      - exact (sndS (ST.ctor_fits_transfer univs retro rest kn tg md g0 hftnil wft modeled ne (mvp_target_name_fresh rest kn) sht transfer hcx hssw copy deps keys_consistent φ v hv
                       hpa src fok bnd idx j' b hb pv iv k bs hnp' fit) hfit).
      - intros q dd Δd ind' u' args' s' hq hbd hdec hm e he hmem.
        destruct (rec_arg_facts b c dd Δd ind' u' args' s' hbi hci (nth_error_In _ _ hq) hdec hm)
          as [hlt [hargs [_ hso]]].
        destruct (ctor'_rec_arg j' b c q dd Δd ind' u' args' s' hbi hci hq hdec hm) as [dd' [hq' [hbd' hty']]].
        destruct (decompose_prods_rename (mvp_rename kn tg) _ _ _ _ _ hdec) as [Δ' [hdec' hlen]].
        rw -hty' in hdec'. cbn in hdec'.
        destruct ind' as [m' i']. cbn in hm, hlt |- *. subst m'.
        have hm' : (nested_map_inductive (mvp_rename kn tg) (mkInd kn i')).(inductive_mind) = tg
          by rw /nested_map_inductive /mvp_rename /= eqb_refl.
        pose proof (hih q dd' Δ' _ _ _ s' hq' hbd' hdec' hm') as H.
        rw hlen in H. rw /nested_map_inductive /mvp_rename /= eqb_refl in H.
        rw /P' /= (proj2 (Nat.ltb_lt _ _) hlt) in H.
        set (E := tenv gs _ _ _ bs) in *. set (E' := tenv gt _ _ _ bs) in *.
        assert (hγ : forall i, E (S q + i) ≡ E' (S q + i)) by (intros; apply hE).
        pose proof (dsetp_renamed g0 kn tg mt #|md.(ind_bodies)| (subst_instance_valuation [] v) #|Δd|
          dd.(decl_type) _ _ hso hγ) as hd.
        rw -hty' in hd.
        pose proof (transpS (fun X => e ∈ X) hd he) as he'.
        assert (hu : uncn #|Δd| dd'.(decl_type) (E' q) e ≡ uncn #|Δd| dd.(decl_type) (E q) e).
        { rw hty' uncn_rename. exact (fequal (fun F => uncn #|Δd| (decl_type dd) F e) (sym (hE q))). }
        assert (hA : map (interp gs (subst_instance_valuation [] v) (tenvn #|Δd| (fun i => E (S q + i)) e)) args' ≡
                  map (interp gt (subst_instance_valuation [] v) (tenvn #|Δd| (fun i => E' (S q + i)) e))
                    (map (nested_map_names (mvp_rename kn tg)) args')).
        { rw map_map. apply ST.map_eqS. intros a0 ha0.
          have hs0 : src_occb kn tg #|md.(ind_bodies)| a0.
          { have hT := decompose_prods_noocc tg _ _ _ _ _ (proj1 (andb_prop _ _ hso)) hdec. cbn in hT.
            move: hT => /andP [_ /forallb_forall /(_ a0 ha0) ht].
            rw /src_occb ht /=. apply (ind_occ_ok_impl (fun i => negb (kn == i.(inductive_mind)))).
            - intros [mi ii] hi. rw /kn_bounded /=. cbn in hi. destruct (eqb_spec mi kn) as [->|]; [by rw eqb_refl in hi|reflexivity].
            - apply no_ind_occ_ok. move: hargs => /forallb_forall. now apply. }
          refine (trans (GR.nested_step_interp_renamed g0 kn tg mt #|md.(ind_bodies)| _ _ a0 hs0) _).
          apply interp_ext. apply tenvn_ext. exact hγ. }
        assert (hmem' : uncn #|Δd| dd'.(decl_type) (E' q) e ∈
            gt.(g_ind) (mkInd tg i') [] v
              (map (interp gt (subst_instance_valuation [] v) (tenvn #|Δd| (fun i => E' (S q + i)) e))
                 (map (nested_map_names (mvp_rename kn tg)) args'))).
        { refine (transpS (fun X => X ∈ _) (sym hu) _).
          refine (transpS (fun l => _ ∈ gt.(g_ind) (mkInd tg i') [] v l) hA _).
          rw -(gs_ind_kn i' _ _ _ hlt). exact hmem. }
        pose proof (H e he' hmem') as hP.
        refine (transpS (fun l => P i' l _) (sym hA) _).
        exact (transpS (fun X => P i' _ X) hu hP). }
    destruct (rm_rec _ _ modeled φ tg mt [] v P' (ST.declared_target univs retro rest kn tg md) hv
                ltac:(by cbn; rw source_mono) hstep j a x hx) as [h].
    constructor. move: h. rw /P' (proj2 (Nat.ltb_lt _ _) hj). exact.
  Qed.

  (** A nested block carries no variance ([mvp_block_okb]), so the statement
      about irrelevant levels is vacuous for it. *)
  Lemma ni_var_new : forall φ ind mdecl idecl vr u u' v args, declared_inductive Σc ind mdecl idecl ->
    ind.(inductive_mind) = kn ->
    mdecl.(ind_variance) = Some vr ->
    consistent_instance_ext (Σc, φ) mdecl.(ind_universes) u ->
    consistent_instance_ext (Σc, φ) mdecl.(ind_universes) u' ->
    satisfies v (global_ext_constraints (Σc, φ)) ->
    irr_agree (irrelevant_positions vr) (subst_instance_valuation u v) (subst_instance_valuation u' v) ->
    pars_fit gs mdecl (subst_instance_valuation u v) args ->
    pars_fit gs mdecl (subst_instance_valuation u' v) args ->
    Box (gs.(g_ind) ind u v args ≡ gs.(g_ind) ind u' v args).
  Proof.
    intros φ ind mdecl idecl vr u u' v args hd hm hvr.
    destruct (decl_new _ _ _ hd hm) as [-> _]. rewrite hnov in hvr. discriminate.
  Qed.

  (** ** The new block's model and the environment step *)
  Definition nested_new_ind_model (clo : mvp_closedb (declared_name Σc) md) : new_ind_model Σc gs kn :=
    {| ni_ind := ni_ind_new; ni_sub := ni_sub_new; ni_empty := ni_empty_new; ni_noctors := ni_noctors_new;
       ni_ctor := ni_ctor_new; ni_branch := ni_branch_new; ni_closed := ni_closed_new clo;
       ni_udecl := ni_udecl_new; ni_small := ni_small_new; ni_single_ctors := ni_single_ctors_new;
       ni_single_args := ni_single_args_new; ni_irr := ni_irr_new; ni_proj_rec := ni_proj_rec_new;
       ni_field_prop := ni_field_prop_new; ni_rec := ni_rec_new; ni_recarg := ni_recarg_new;
       ni_idxcl := ni_idxcl_new clo; ni_cidx := ni_cidx_new; ni_var := ni_var_new |}.

  Theorem nested_env_model_cons (clo : mvp_closedb (declared_name Σc) md)
    (IH : realized_env_model (mk_global_env univs rest retro) g0) :
    realized_env_model Σc gs.
  Proof.
    exact (env_model_cons_ind univs retro kn md rest g0 gs fkn IH hgs
             (ST.gs_g0_agree rest kn tg md g0) (nested_new_ind_model clo)).
  Qed.

End NewInd.

End ModelNestedNewInd.
