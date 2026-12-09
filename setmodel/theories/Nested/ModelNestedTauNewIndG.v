(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia MetaRocq.Utils.utils.
Require MetaRocq.Common.config MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.SafeChecker.GuardChecker.PCUICFixShape MetaRocq.SetModel.Nested.SupportedNestedSpec.
Require MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMutualSyntax.
Require MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget.
Require MetaRocq.SetModel.Nested.NestedMvpIContainerIx MetaRocq.SetModel.Nested.ModelNestedNewInd.

(* ---- run 212: merged from ModelNestedFieldOkG.v ---- *)
Module ModelNestedFieldOkG.
(** * Run 140: the field check [mvp_fields_okb] generic in the occurrence recogniser

    [mvp_fields_okb] (NestedMvpTarget.v) accepts a field when it has no
    target occurrence and is a container occurrence ([mvp_iocc]), free of
    [kn], or a recursive argument.  The generic [TauNewIndG] only uses the
    recursive-argument consequences, and of the recogniser only that it
    never accepts a head in [kn] ([mvp_ihead_notkn]).  [mvp_fields_okb_g io]
    abstracts the recogniser: the compile route is [io := mvp_iocc Σ kn]
    (definitionally), the born route is [io := mvp_iocc_ix Σ kn]. *)
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool Stdlib.micromega.Lia.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Import MetaRocq.SafeChecker.GuardChecker.PCUICFixShape.
Import MetaRocq.SetModel.Nested.SupportedNestedSpec MetaRocq.SetModel.Nested.NestedMvpIContainer MetaRocq.SetModel.Nested.NestedMutualSyntax MetaRocq.SetModel.Nested.NestedMvpCompile MetaRocq.SetModel.Nested.NestedMvpTarget.
Import MetaRocq.SetModel.Nested.NestedMvpIContainerIx MetaRocq.SetModel.Nested.ModelNestedNewInd.

Definition mvp_ihead_notkn (kn : kername) (t : term) : bool :=
  match t with tInd ind _ _ => negb (ind.(inductive_mind) == kn) | _ => false end.

Definition mvp_field_okb_g (io : term -> bool) kn target md (t : term) : bool :=
  no_ind_occ target t &&
  (io t || no_ind_occ kn t || mvp_rec_shapeb kn (mvp_instance md) (mvp_arities (mvp_npars md) md.(ind_bodies)) t).

Definition mvp_fields_okb_g (io : term -> bool) kn target md : bool :=
  forallb (fun b => forallb (fun c => forallb (fun d => mvp_field_okb_g io kn target md d.(decl_type)) c.(cstr_args))
    b.(ind_ctors)) md.(ind_bodies).

Lemma mvp_fields_okb_flat {hxf : mvp_hxf} Σ kn target md :
  mvp_fields_okb Σ kn target md = mvp_fields_okb_g (mvp_iocc Σ kn) kn target md.
Proof. reflexivity. Qed.

Lemma mvp_iocc_ihead {hxf : mvp_hxf} Σ kn t : mvp_iocc Σ kn t -> mvp_ihead_notkn kn t.
Proof. destruct t; cbn; try discriminate. by move/andP => []. Qed.

Lemma mvp_iocc_ix_ihead {hxf : mvp_hxf} Σ kn t : mvp_iocc_ix Σ kn t -> mvp_ihead_notkn kn t.
Proof.
  destruct t; try (rw /mvp_iocc_ix /mvp_iocc_ix_r191 /mvp_iocc_ix_zz; by destruct mvp_gsw).
  move=> h. destruct (mvp_iocc_ix_inv _ _ _ _ _ h) as (? & ? & ? & _ & _ & _ & hne & _). by rw /= hne.
Qed.

(** The recursive-argument consequences of the check. *)
Lemma mvp_field_okb_g_rec (io : term -> bool) kn target (md : mutual_inductive_body) (t : term) Δ ind' u' args' s s' :
  (forall t, io t -> mvp_ihead_notkn kn t) ->
  mvp_field_okb_g io kn target md t ->
  FixShape.decompose_prods t s = (Δ, tInd ind' u' args', s') -> ind'.(inductive_mind) = kn ->
  ind'.(inductive_ind) < #|md.(ind_bodies)| /\ forallb (no_ind_occ kn) args' /\ u' = mvp_instance md.
Proof.
  intros hio h hdec hm. move: h => /andP [_ /orP [/orP [hn|hn]|hn]].
  - exfalso. have h := hio _ hn. destruct t; cbn in h; try discriminate.
    cbn in hdec. injection hdec as _ e1 _ _ _. subst ind'. by rw hm eqb_refl in h.
  - exfalso. have h := decompose_prods_noocc kn _ _ _ _ _ hn hdec. cbn in h.
    move: h => /andP [h _]. by rw hm eqb_refl in h.
  - destruct (decompose_prods_rec_shape _ _ _ _ _ _ _ _ hn hdec) as [ind0 [args0 [e [_ [hlt hargs]]]]].
    injection e as e1 e2 e3. subst ind0 args0.
    split; [|split; [exact hargs|exact e2]].
    have hs : nth_error (mvp_arities (mvp_npars md) md.(ind_bodies)) (inductive_ind ind') <> None by rw hlt.
    apply nth_error_Some in hs. by rw /mvp_arities length_map in hs.
Qed.

Lemma mvp_fields_okb_g_at (io : term -> bool) kn target (md : mutual_inductive_body) b c d :
  mvp_fields_okb_g io kn target md -> In b md.(ind_bodies) -> In c b.(ind_ctors) -> In d c.(cstr_args) ->
  mvp_field_okb_g io kn target md d.(decl_type).
Proof.
  move=> /forallb_forall h hb hc hd. move: (h b hb) => /forallb_forall /(_ c hc) /forallb_forall /(_ d hd). exact.
Qed.
End ModelNestedFieldOkG.

(* ---- run 212: host file ModelNestedTauNewIndG.v ---- *)
(** * The value translation τ: the model of a new capturing nested block

    Milestone G6b, option S1.  A nested block whose container keys capture
    earlier constructor fields is compiled to a target block whose container
    copies carry the captured values as extra leading fields.  The source
    inductive is therefore not interpreted by the target original itself but
    by its image under the value translation τ ([nested_tau_step]).  This file
    is the τ counterpart of [ModelNestedNewInd]: every field of
    [new_ind_model] for the source block read through τ.

    The universe instance of the fields that are stated at an arbitrary
    instance is handled as in [ModelNestedNewInd]: the blocks are universe
    closed, so τ at any instance is τ at the empty one. *)

From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelCase ModelRel.
From MetaRocq.SetModel Require Import NestedMutualDeclarations ModelNestedGenv ModelNestedContainerRealization.
From MetaRocq.SetModel Require Import ModelTelescope NestedMvpCompile NestedMvpTarget.
From MetaRocq.PCUIC Require Import PCUICInductiveRenamingFacts PCUICWeakeningEnv.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMutualSyntax NestedMvpInfer NestedMvpIContainer NestedMvpILead ModelNestedMvpCorr.
From MetaRocq.SetModel Require Import NestedMvpCtorTyping NestedMvpBodyCheck.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelGenericBlockRealization.
From MetaRocq.SetModel Require Import ModelNestedSourceTransfer ModelNestedNewInd ModelNestedEnvCons.
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCorr ModelNestedTauSource.
From MetaRocq.SetModel Require Import NestedMvpArgsMt ModelNestedTauNewInd ModelNestedTauSourceG.
Import ModelNestedTauNewIndG.ModelNestedFieldOkG.

(** * Run 71: Section [NewInd] generic in the compiled block [mt].
    A copy of Section [NewInd] of [ModelNestedTauNewInd.v] over the block
    equations and the per-key facts / per-copy realization of
    [ModelNestedTauSourceG] (instead of [mt := mvp_compile …] and the
    [copy]/[blk]/[certs]/[caps_copies] hypotheses).
    No axiom, no admitted statement. *)

Module ModelNestedTauNewIndG (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauSourceG.ModelNestedTauSourceG Z C.
Import L.
Import Tau.
Import TauCopy.
Import TauGenv.
Import TauCorr.
Import TauSource.
Import TauNewInd.
Import TauSourceG.
Set Default Goal Selector "!".

Module TauNewIndG.

Section NewIndG.
Context {orc : NestedMvpInfer.mvp_orc} {ft : NestedMvpCompile.mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf}.
Context {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) (g0 gt : genv) (caps : nat -> nat).
Context {hup : NestedMvpInfer.mvp_up_sound univs.2}.
Context {hpxs : NestedMvpIContainer.mvp_px_sound hxf}.
Let tg := mvp_target_name rest kn.
(* Run 71: the compiled block is generic, described by equations. *)
Context (mt : mutual_inductive_body)
  (mt_params : mt.(ind_params) = nested_binders_context (mvp_params md))
  (mt_npars : mt.(ind_npars) = #|md.(ind_params)|)
  (mt_univ : mt.(ind_universes) = md.(ind_universes))
  (* Run 138 (L6): the original bodies and constructors of the block are
     abstract views [bv] / [cw] of the source ones (compile instance in
     [NewIndInst]; the born block is another instance). *)
  (bv : nat -> one_inductive_body -> one_inductive_body)
  (cw : nat -> one_inductive_body -> constructor_body -> constructor_body)
  (mt_orig : forall j b, nth_error md.(ind_bodies) j = Some b -> nth_error mt.(ind_bodies) j = Some (bv j b))
  (bv_ctors : forall i b, (bv i b).(ind_ctors) = map (cw i b) b.(ind_ctors))
  (bv_indices : forall i b, List.rev (bv i b).(ind_indices) =
     map (fun d => nested_binder_decl (mvp_index_binder kn tg d)) (List.rev b.(ind_indices)))
  (bv_inf : forall i b, ind_informative (bv i b))
  (bv_sort : forall i b, (bv i b).(ind_sort) = b.(ind_sort))
  (bv_rel : forall i b, (bv i b).(ind_relevance) = b.(ind_relevance))
  (cw_assum : forall i b c, forallb is_assumption (cw i b c).(cstr_args))
  (cw_len : forall i b c, In b md.(ind_bodies) -> In c b.(ind_ctors) ->
     context_assumptions (cw i b c).(cstr_args) = context_assumptions c.(cstr_args)).
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let Σr := mk_global_env univs rest retro.
Let Σc := mk_global_env univs ((kn, InductiveDecl md) :: rest) retro.
Let gs := nested_tau_step_at g0 gt kn tg mt caps #|md.(ind_bodies)|.
Context (modeled : realized_env_model Σt gt) (hg0 : genv_ok g0) (hgt : genv_ok gt)
  (tgof : genv_target_of tg g0 gt)
  (wfr : wf Σr) (modeled0 : realized_env_model Σr g0)
  (fkn : fresh_global kn rest)
  (sht : iblock_shape mt xpredT)
  (mono : md.(ind_universes) = Monomorphic_ctx)
  (nopi : tau_nopib tg mt xpredT = true)
  (hsct : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) -> forall i b, nth_error md.(ind_bodies) i = Some b ->
     forall Bs, #|Bs| = #|md.(ind_params)| -> pars_fit gt mt (subst_instance_valuation [] v) Bs ->
     sctors_corr gt tg mt xpredT v [] caps Bs gs md [] Bs kn b.(ind_ctors) (bv i b).(ind_ctors))
  (caps0 : forall i, i < #|md.(ind_bodies)| -> caps i = 0)
  (src : mvp_source_okb md)
  (src_asm : forall b c, In b md.(ind_bodies) -> In c b.(ind_ctors) -> forallb is_assumption (List.rev c.(cstr_args)))
  (io : term -> bool) (io_hd : forall t, io t -> mvp_ihead_notkn kn t)
  (fok : mvp_fields_okb_g io kn tg md)
  (bnd : mvp_bounded_okb kn md) (idx : mvp_indices_okb kn tg md)
  (pnoc : mvp_params_noocb kn tg md) (hpa : forallb is_assumption md.(ind_params))
  (hnp : md.(ind_npars) = #|md.(ind_params)|)
  (cls : closedu_mindb md) (clt : closedu_mindb mt) (nop : no_projsb md)
  (udecl : on_udecl univs md.(ind_universes))
  (hnov : md.(ind_variance) = None).

Let ne : kn <> tg := fun e => mvp_target_name_neq rest kn (eq_sym e).
Let ftg : fresh_global tg rest := mvp_target_name_fresh rest kn.

(** Run 71: the [mt]-specific facts of [ModelNestedNewInd] / [ST], from the
    block equations. *)
Lemma declared_target_g : declared_minductive Σt tg mt.
Proof. rw /declared_minductive /lookup_env /=. now left. Qed.

Lemma decl_target_g i b : nth_error md.(ind_bodies) i = Some b ->
  declared_inductive Σt (mkInd tg i) mt (bv i b).
Proof. intros hb. split; [exact declared_target_g|exact (mt_orig i b hb)]. Qed.

Lemma ctor_target_g i b k c : nth_error b.(ind_ctors) k = Some c ->
  nth_error (bv i b).(ind_ctors) k = Some (cw i b c).
Proof. intros h. by rw bv_ctors nth_error_map h. Qed.

Lemma ctor_target_inv_g i b k c' : nth_error (bv i b).(ind_ctors) k = Some c' ->
  exists c, nth_error b.(ind_ctors) k = Some c /\ c' = cw i b c.
Proof.
  rw bv_ctors nth_error_map. destruct (nth_error (ind_ctors b) k) as [c|]; cbn; [|discriminate].
  intros e. injection e as <-. now exists c.
Qed.

Lemma params_target_g : mt.(ind_params) = md.(ind_params).
Proof. rw mt_params. exact (tau_params_context md hpa). Qed.

Lemma ptel_target_g : ptel mt = ptel md.
Proof. rw /ptel params_target_g. reflexivity. Qed.

Lemma penv_transfer_g w pv j : penv gs w md pv j ≡ penv gt w mt pv j.
Proof.
  unfold penv. rw ptel_target_g. apply ST.tenv_assumptions; [| |reflexivity]; rw /ptel forallb_rev; exact hpa.
Qed.

Lemma hv_mt v : satisfies v (global_ext_constraints (Σc, md.(ind_universes))) ->
  satisfies v (global_ext_constraints (Σt, mt.(ind_universes))).
Proof. rw mt_univ. exact id. Qed.

Lemma ctel_closed_tgt_g i b k c : nth_error md.(ind_bodies) i = Some b -> nth_error b.(ind_ctors) k = Some c ->
  closedu_ctxb (ctel (cw i b c)).
Proof.
  intros hb hk. rw /ctel closedu_ctxb_rev.
  exact (closedu_ctorb_args _ (closedu_bodyb_ctor _ k _
           (closedu_mindb_body mt i _ clt (mt_orig i b hb)) (ctor_target_g i b k c hk))).
Qed.


Lemma tau_nopi : tau_nopib tg mt xpredT = true.
Proof. exact nopi. Qed.

Let hgs : genv_ok gs := nested_tau_step_at_ok g0 gt kn tg mt caps _ hg0 hgt tau_nopi.

Lemma gs_ind_kn j u v a : j < #|md.(ind_bodies)| ->
  gs.(g_ind) (mkInd kn j) u v a =
  tau_img gt tg mt xpredT caps u v (firstn mt.(ind_npars) a) j (skipn mt.(ind_npars) a).
Proof.
  intros hj. rw /gs /nested_tau_step_at. cbn [g_ind inductive_mind inductive_ind].
  rw eqb_refl (proj2 (Nat.ltb_lt _ _) hj). reflexivity.
Qed.

Lemma gs_g0_agree : genv_agree (fun c => negb (kn == c)) gs g0.
Proof. exact (nested_tau_step_at_agree g0 gt kn tg mt caps _). Qed.

Lemma g0_gt_agree : genv_agree (fun c => negb (tg == c)) g0 gt.
Proof. destruct tgof as [_ h]. exact h. Qed.

Lemma g0_gt_const c u v : g0.(g_const) c u v ≡ gt.(g_const) c u v.
Proof. destruct tgof as [h _]. exact (h c u v). Qed.

Lemma params_tagree w : tagree gs w gt w (ptel md).
Proof.
  have hF : forall x, Forall (fun d => no_ind_occ x d.(decl_type) /\ option_default (no_ind_occ x) d.(decl_body) true) (ptel md)
    <-> Forall (fun d => no_ind_occ x d.(decl_type)) (ptel md).
  { intros x. rw !Forall_forall. split; intros h d hd; [exact (proj1 (h d hd))|split; [exact (h d hd)|]].
    move: hpa => /forallb_forall /(_ d (proj2 (in_rev _ _) hd)). by destruct d as [na [bd|] ty]. }
  have hk : Forall (fun d => no_ind_occ kn d.(decl_type)) (ptel md).
  { apply Forall_rev, Forall_forall. intros d hd. move: pnoc => /forallb_forall /(_ d hd) /andP [h _]. exact h. }
  have ht : Forall (fun d => no_ind_occ tg d.(decl_type)) (ptel md).
  { apply Forall_rev, Forall_forall. intros d hd. move: pnoc => /forallb_forall /(_ d hd) /andP [_ h]. exact h. }
  refine (tagree_trans _ _ _ _ _ _ _ (tagree_noocc gs g0 w kn _ (fun _ _ _ => eqS_refl _) gs_g0_agree (proj2 (hF kn) hk))
    (tagree_noocc g0 gt w tg _ g0_gt_const g0_gt_agree (proj2 (hF tg) ht))).
Qed.

Lemma target_npars' : mt.(ind_npars) = md.(ind_npars).
Proof. rw hnp. exact mt_npars. Qed.

Lemma pars_fit_fwd w args : pars_fit gs md w args -> pars_fit gt mt w args.
Proof.
  intros [h1 h2]. rw /pars_fit target_npars' ptel_target_g. split; [exact h1|].
  exact (tsat_agree _ _ _ _ _ _ _ _ (params_tagree w) (fun _ => eqS_refl _) h2).
Qed.

Lemma pars_fit_bwd w args : pars_fit gt mt w args -> pars_fit gs md w args.
Proof.
  rw /pars_fit target_npars' ptel_target_g. intros [h1 h2]. split; [exact h1|].
  exact (tsat_agree _ _ _ _ _ _ _ _ (tagree_sym _ _ _ _ _ (params_tagree w)) (fun _ => eqS_refl _) h2).
Qed.

Lemma ptel_closed_src : closedu_ctxb (ptel md).
Proof. rw /ptel closedu_ctxb_rev. exact (closedu_mindb_params md cls). Qed.

Lemma ptel_closed_tgt : closedu_ctxb (ptel mt).
Proof. rw /ptel closedu_ctxb_rev. exact (closedu_mindb_params mt clt). Qed.

Lemma nil_instance φ u : consistent_instance_ext (Σc, φ) md.(ind_universes) u -> u = [].
Proof. rw mono. cbn. destruct u; [reflexivity|discriminate]. Qed.

Lemma target_mono : mt.(ind_universes) = Monomorphic_ctx.
Proof. rw mt_univ. exact mono. Qed.

Lemma target_instance φ : consistent_instance_ext (Σt, φ) mt.(ind_universes) [].
Proof. rw target_mono. reflexivity. Qed.

Lemma informative_target i b : ind_informative (bv i b).
Proof. exact (bv_inf i b). Qed.

Lemma decl_target' i b : nth_error md.(ind_bodies) i = Some b ->
  declared_inductive Σt (mkInd tg i) mt (bv i b).
Proof. exact (decl_target_g i b). Qed.

(** Run 138: the source values of a body, from the constructor
    correspondence [hsct] ([tau_ind_sem_transfer_of]). *)
Lemma hsem_g φ v (hv : satisfies v (global_ext_constraints (Σt, φ))) i b (hb : nth_error md.(ind_bodies) i = Some b)
  Bs (hl : #|Bs| = #|md.(ind_params)|) (fit : pars_fit gt mt (subst_instance_valuation [] v) Bs) Is :
  Sort.is_propositional b.(ind_sort) = false -> caps i = 0 ->
  tau_img gt tg mt xpredT caps [] v Bs i Is ≡ ind_sem gs md b [] v (Bs ++ Is).
Proof.
  exact (tau_ind_sem_transfer_of univs retro rest kn tg md g0 gt caps mt mt_npars mt_univ modeled wfr sht mono φ v hv nopi hnp
    i b Bs hl fit (bv i b) (mt_orig i b hb) (hsct φ v hv i b hb Bs hl fit) (fun c hc => src_asm b c (nth_error_In _ _ hb) hc) Is).
Qed.

(** The source values at the empty instance are the τ image. *)
Lemma tau_sem_nil φ v (hv : satisfies v (global_ext_constraints (Σt, φ))) i b args :
  nth_error md.(ind_bodies) i = Some b ->
  pars_fit gt mt (subst_instance_valuation [] v) args ->
  tau_img gt tg mt xpredT caps [] v (firstn mt.(ind_npars) args) i (skipn mt.(ind_npars) args) ≡
  ind_sem gs md b [] v args.
Proof.
  intros hb hf.
  pose proof (hf1 := pars_fit_firstn _ _ _ _ hf).
  have hl := pars_fit_len _ _ _ _ hf.
  have hl1 : #|firstn mt.(ind_npars) args| = #|md.(ind_params)|.
  { rw length_firstn Nat.min_l; [exact hl|]. exact mt_npars. }
  pose proof (e := hsem_g φ v hv i b hb
    (firstn mt.(ind_npars) args) hl1 hf1 (skipn mt.(ind_npars) args)
    (source_relevant md b src (nth_error_In _ _ hb)) (caps0 i (nth_error_Some_length hb))).
  rw firstn_skipn in e. exact e.
Qed.

Lemma tau_ni_ind : forall φ ind mdecl idecl u v args, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn -> ind_informative idecl ->
  consistent_instance_ext (Σc, φ) mdecl.(ind_universes) u ->
  satisfies v (global_ext_constraints (Σc, φ)) ->
  pars_fit gs mdecl (subst_instance_valuation u v) args ->
  Box (gs.(g_ind) ind u v args ≡ ind_sem gs mdecl idecl u v args).
Proof.
  intros φ [m i] mdecl idecl u v args hd hm _ hcu hv hf.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
  have hu := nil_instance φ u hcu. subst u. rw (gs_ind_kn i _ _ _ (nth_error_Some_length hb)).
  constructor. exact (tau_sem_nil φ v hv i b args hb (pars_fit_fwd _ args hf)).
Qed.

(** Elimination of the τ image at an arbitrary instance. *)
Lemma tau_img_inv i b u v As Is x : nth_error md.(ind_bodies) i = Some b ->
  x ∈ tau_img gt tg mt xpredT caps u v As i Is ->
  ∃ x' ∈ gt.(g_ind) (mkInd tg i) u v (As ++ Is), tau_rel gt tg mt xpredT caps u v As (i, (Is, (x', x))).
Proof.
  intros hb. unfold tau_img. rw (mt_orig i b hb). intros hx.
  apply ZFincomp in hx. exact (sndS hx).
Qed.

Lemma tau_ni_sub : forall φ ind mdecl idecl u v args x, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  ind_informative idecl -> satisfies v (global_ext_constraints (Σc, φ)) ->
  x ∈ gs.(g_ind) ind u v args ->
  Box (pars_fit gs mdecl (subst_instance_valuation u v) args ∧
       x ∈ ind_sem gs mdecl idecl u v args ∧ projs_ok idecl x).
Proof.
  intros φ [m i] mdecl idecl u v args x hd hm _ hv hx.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
  rw (gs_ind_kn i _ _ _ (nth_error_Some_length hb)) in hx.
  assert (goal : pars_fit gs md (subst_instance_valuation u v) args ∧
       x ∈ ind_sem gs md b u v args ∧ projs_ok b x); [|constructor; exact goal].
  destruct (tau_img_inv i b _ _ _ _ _ hb hx) as [x' [hx' r]]. rw firstn_skipn in hx'.
  destruct (rm_sub _ _ modeled φ (mkInd tg i) mt (bv i b) u v args x' (decl_target' i b hb)
              (informative_target i b) hv hx') as [h].
  destruct h as [hf _].
  pose proof (hf' := pars_fit_bwd _ args hf).
  split; [exact hf'|split].
  - pose proof (hf0 := pars_fit_inst gt mt v u [] args hgt ptel_closed_tgt hf).
    pose proof (r0 := tau_rel_agree_c gt hgt tg mt xpredT caps tau_nopi clt u [] v _ _ r).
    pose proof (hf1 := pars_fit_firstn _ _ _ _ hf0).
    have hl := pars_fit_len _ _ _ _ hf0.
    have hl1 : #|firstn mt.(ind_npars) args| = mt.(ind_npars).
    { rw length_firstn Nat.min_l; [exact hl|reflexivity]. }
    pose proof (hi := tau_img_intro Σt gt modeled wfr eq_refl tg mt xpredT sht (declared_target_g)
      φ v hv [] (target_instance φ) caps tau_nopi _ hl1 hf1 i _ x' x eq_refl r0).
    pose proof (hs := transpS (fun X => x ∈ X) (tau_sem_nil φ v hv i b args hb hf0) hi).
    have hbc := closedu_mindb_body md i b cls hb.
    exact (transpS (fun X => x ∈ X) (ind_sem_agree _ _ _ _ _ _ _ _ args
             (closedu_ind_agree2 gs v [] u md b hgs (closedu_mindb_params md cls) hbc)) hs).
  - apply projs_ok_nil. exact (no_projsb_spec md i b nop hb).
Qed.

Lemma tau_ni_noctors : forall ind mdecl idecl u v args x, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  idecl.(ind_ctors) = [] -> x ∈ gs.(g_ind) ind u v args -> Box FalseS.
Proof.
  intros [m i] mdecl idecl u v args x hd hm he hx.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
  rw (gs_ind_kn i _ _ _ (nth_error_Some_length hb)) in hx.
  assert (goal : FalseS); [|constructor; exact goal].
  destruct (tau_img_inv i b _ _ _ _ _ hb hx) as [x' [hx' r]].
  destruct (rm_noctors _ _ modeled (mkInd tg i) mt (bv i b) u v _ x' (decl_target' i b hb)
           ltac:(by rw (bv_ctors) he) hx') as [f]. exact f.
Qed.

Lemma tau_ni_empty : forall ind mdecl idecl u v args, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn -> ~ ind_informative idecl ->
  pars_fit gs mdecl (subst_instance_valuation u v) args ->
  Box (gs.(g_ind) ind u v args ∈ interp_sort v (subst_instance_sort u idecl.(ind_sort))).
Proof.
  intros [m i] mdecl idecl u v args hd hm hni _.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
  have he := not_informative_ctors _ hni.
  have hs := source_relevant md b src (nth_error_In _ _ hb).
  have hcb := closedu_mindb_body md i b cls hb.
  rw (closedu_subst_instance_univ u _ (closedu_bodyb_sort b hcb)) (interp_sort_relevant_lvl v _ hs).
  assert (e : gs.(g_ind) (mkInd kn i) u v args ≡ ∅).
  { apply ZFext; [|exact (empty_sub _)]. intros x hx.
    destruct (tau_ni_noctors (mkInd kn i) md b u v args x hd eq_refl he hx) as [f]. destruct f. }
  constructor. exact (transpS (fun X => X ∈ 𝕍 (lvl v (ind_sort b))) (sym e) (empty_in_univ _)).
Qed.


Lemma src_assum b c : In b md.(ind_bodies) -> In c b.(ind_ctors) -> forallb is_assumption (List.rev c.(cstr_args)).
Proof. exact (src_asm b c). Qed.

Lemma ctor_len' i b c : In b md.(ind_bodies) -> In c b.(ind_ctors) ->
  #|(cw i b c).(cstr_args)| = #|c.(cstr_args)|.
Proof.
  intros hb hc. have ha := src_assum b c hb hc. rw forallb_rev in ha.
  rw -(ST.context_assumptions_forallb _ (cw_assum i b c))
     -(ST.context_assumptions_forallb _ ha).
  exact (cw_len i b c hb hc).
Qed.

Lemma gs_branch_kn j k u v pv cv : j < #|md.(ind_bodies)| ->
  gs.(g_branch) (mkInd kn j) k u v pv cv = gt.(g_branch) (mkInd tg j) k u v pv cv.
Proof. intros hj. rw /gs /nested_tau_step_at /= eqb_refl. by rw (proj2 (Nat.ltb_lt _ _) hj). Qed.

Lemma tau_ni_branch : forall ind k mdecl idecl u v pv cv, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  Box (gs.(g_branch) ind k u v pv cv ≡ branch_sem gs mdecl idecl k u v pv cv).
Proof.
  intros [m i] k mdecl idecl u v pv cv hd hm.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
  rw (gs_branch_kn i _ _ _ _ _ (nth_error_Some_length hb)).
  destruct (rm_branch _ _ modeled (mkInd tg i) k mt (bv i b) u v pv cv (decl_target' i b hb)) as [e].
  constructor. refine (trans e _).
  have hbc := closedu_mindb_body md i b cls hb.
  have hbt := closedu_mindb_body mt i (bv i b) clt (mt_orig i b hb).
  refine (trans (branch_sem_agree _ _ _ _ k _ _ [] v pv cv
            (closedu_ind_agree2 gt v u [] mt _ hgt (closedu_mindb_params mt clt) hbt)) _).
  refine (trans _ (branch_sem_agree _ _ _ _ k _ _ u v pv cv
            (closedu_ind_agree2 gs v [] u md b hgs (closedu_mindb_params md cls) hbc))).
  rw /branch_sem (bv_ctors) nth_error_map.
  destruct (nth_error (ind_ctors b) k) as [c|] eqn:hk; cbn; [|reflexivity].
  have hbi := nth_error_In _ _ hb. have hci := nth_error_In _ _ hk.
  rw /branch_bs (bv_sort i b) (cw_len i b c hbi hci) (ctor_len' i b c hbi hci).
  apply ST.map_eqS. intros j _. apply tenv_assumptions_env.
  - rw /ctel forallb_rev. exact (cw_assum i b c).
  - exact (src_assum b c hbi hci).
  - exact (eq_trans (List.length_rev _) (eq_trans (ctor_len' i b c hbi hci) (eq_sym (List.length_rev _)))).
  - intros q. exact (sym (penv_transfer_g _ pv q)).
Qed.

Lemma tau_ni_single_args : forall ind mdecl idecl (s : sort) cdecl v pv bs, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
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
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m.
  by rw (source_relevant md idecl src (nth_error_In _ _ hb)) in hp.
Qed.

Lemma tau_ni_field_prop : forall ind mdecl idecl cdecl v pv bs, declared_inductive Σc ind mdecl idecl ->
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
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m.
  exfalso. exact (hp (no_projsb_spec md i idecl nop hb)).
Qed.

(** ** Fields of a constructor read through τ *)
Section Fields.
Context (φ : universes_decl) (v : valuation) (hv : satisfies v (global_ext_constraints (Σt, φ)))
  (Bs : list ZFSet) (hl : #|Bs| = mt.(ind_npars))
  (fit : pars_fit gt mt (subst_instance_valuation [] v) Bs).
Let w := subst_instance_valuation [] v.

Lemma tau_rec_field q Et j it t : (forall i, Et (q + i) ≡ penv gt w mt Bs i) ->
  classify_ifield tg xpredT (abstract_instance mt.(ind_universes)) mt.(ind_npars) q t = ik_rec j it ->
  interp gt w Et t ≡ iblock_original gt tg j [] v Bs (map (interp gt w Et) it).
Proof.
  intros hEt cl. destruct (classify_irec_spec _ _ _ _ _ _ _ _ cl) as [et _]. rw et.
  exact (iblock_rec_interp Σt gt modeled tg mt xpredT sht φ [] (target_instance φ) v Et Bs q j it hl hEt).
Qed.

Lemma tau_rec_preimage j Is a' : a' ∈ tau_img gt tg mt xpredT caps [] v Bs j Is ->
  exS ZFSet (fun a => a ∈ iblock_original gt tg j [] v Bs Is ∧ tau_rel gt tg mt xpredT caps [] v Bs (j, (Is, (a, a')))).
Proof.
  intros ha'.
  destruct (tau_img_elim Σt gt modeled wfr eq_refl tg mt xpredT sht (declared_target_g) φ v hv []
              (target_instance φ) caps tau_nopi Bs hl j Is a' eq_refl ha') as [a r].
  exists a. split; [|exact r].
  pose proof (lp := tau_domain gt tg mt xpredT caps [] v Bs _ r). cbn in lp.
  exact (sndS (iblock_fixed_point Σt gt modeled tg mt xpredT sht (declared_target_g) φ []
                 (target_instance φ) v hv Bs Is j a hl fit eq_refl) lp).
Qed.

Lemma tau_tsmall n : forall Ts Tt ixs ixt q Es Et,
  Forall (fun d => d.(decl_body) = None) Ts -> Forall (fun d => d.(decl_body) = None) Tt ->
  (forall i, Et (q + i) ≡ penv gt w mt Bs i) ->
  sfields_corr gt tg mt xpredT v [] caps Bs gs [] kn q Ts Tt ixs ixt Es Et ->
  tsmall gt w n Tt Et -> tsmall gs w n Ts Es.
Proof.
  intros Ts. induction Ts as [|d Ts IH]; intros [|e Tt] ixs ixt q Es Et ns nt hEt corr sm; cbn in corr;
    try (destruct corr; fail).
  - constructor.
  - inversion ns as [|? ? bd ns']; subst. inversion nt as [|? ? be nt']; subst.
    destruct corr as [fc rest']. cbn in sm |- *. rw be in sm. rw bd. cbn in sm |- *. destruct sm as [s1 s2].
    destruct fc as [fc _]. unfold sfield_sem in fc.
    destruct (classify_ifield tg xpredT (abstract_instance mt.(ind_universes)) mt.(ind_npars) q e.(decl_type))
      as [j it|? ? ? ? ? ?|] eqn:cl; [|destruct fc|].
    + pose proof (eo := tau_rec_field q Et j it _ hEt cl).
      destruct (classify_irec_spec _ _ _ _ _ _ _ _ cl) as [_ sj].
      split.
      * refine (transpS (fun X => X ∈ 𝕍 n) (sym fc) _).
        exact (tau_img_small_at Σt gt modeled tg mt xpredT sht (declared_target_g) φ []
                 (target_instance φ) v hv caps tau_nopi wfr eq_refl n Bs _ j hl eq_refl fit
                 (transpS (fun X => X ∈ 𝕍 n) eo s1)).
      * intros a' ha'.
        destruct (tau_rec_preimage j _ a' (transpS (fun X => a' ∈ X) fc ha')) as [a [ha r]].
        refine (IH Tt ixs ixt (S q) _ _ ns' nt' _ (rest' a a' _) (s2 a (transpS (fun X => a ∈ X) (sym eo) ha))).
        -- intros i. exact (hEt i).
        -- unfold sfield_link. rw cl. constructor.
    + split; [exact (transpS (fun X => X ∈ 𝕍 n) (sym fc) s1)|].
      intros a' ha'. pose proof (ha := transpS (fun X => a' ∈ X) fc ha').
      refine (IH Tt ixs ixt (S q) _ _ ns' nt' _ (rest' a' a' _) (s2 a' ha)).
      * intros i. exact (hEt i).
      * unfold sfield_link. rw cl. split; [reflexivity|exact ha].
Qed.

Lemma tau_tsat_bwd : forall Ts Tt ixs ixt q Es Et bs,
  Forall (fun d => d.(decl_body) = None) Ts -> Forall (fun d => d.(decl_body) = None) Tt ->
  (forall i, Et (q + i) ≡ penv gt w mt Bs i) ->
  sfields_corr gt tg mt xpredT v [] caps Bs gs [] kn q Ts Tt ixs ixt Es Et ->
  tsat gs w Ts Es bs ->
  exS (list ZFSet) (fun values => tsat gt w Tt Et values ∧
    map (interp gs w (tenv gs w Ts Es bs)) ixs ≡ map (interp gt w (tenv gt w Tt Et values)) ixt).
Proof.
  intros Ts. induction Ts as [|d Ts IH]; intros [|e Tt] ixs ixt q Es Et bs ns nt hEt corr sat; cbn in corr;
    try (destruct corr; fail).
  - exists []. split; [constructor|exact corr].
  - inversion ns as [|? ? bd ns']; subst. inversion nt as [|? ? be nt']; subst.
    destruct corr as [fc rest']. cbn in sat. rw bd in sat. cbn in sat. destruct sat as [s1 s2].
    assert (ex : exS ZFSet (fun a => a ∈ interp gt w Et e.(decl_type) ∧ sfield_link gt tg mt xpredT v [] q Et e.(decl_type) a (hd ∅ bs))).
    { destruct fc as [fc _]. unfold sfield_sem in fc. unfold sfield_link.
      destruct (classify_ifield tg xpredT (abstract_instance mt.(ind_universes)) mt.(ind_npars) q e.(decl_type))
        as [j it|? ? ? ? ? ?|] eqn:cl; [|destruct fc|].
      - pose proof (eo := tau_rec_field q Et j it _ hEt cl).
        destruct (tau_rec_preimage j _ _ (transpS (fun X => hd ∅ bs ∈ X) fc s1)) as [a [ha r]].
        exists a. split; [exact (transpS (fun X => a ∈ X) (sym eo) ha)|constructor].
      - pose proof (ha := transpS (fun X => hd ∅ bs ∈ X) fc s1).
        exists (hd ∅ bs). split; [exact ha|split; [reflexivity|exact ha]]. }
    destruct ex as [a [ha lk]].
    destruct (IH Tt ixs ixt (S q) _ _ (tl bs) ns' nt' (fun i => hEt i) (rest' a (hd ∅ bs) lk) s2) as [values [st hi]].
    exists (a :: values). cbn. rw bd be. cbn. split; [split; [exact ha|exact st]|exact hi].
Qed.
End Fields.

Lemma tau_ni_small : forall ind mdecl idecl k cdecl v pv,
  declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  satisfies v (global_ext_constraints (Σc, mdecl.(ind_universes))) ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat gs v (ptel mdecl) junk pv ->
  Box (tsmall gs v (lvl v idecl.(ind_sort)) (ctel cdecl) (penv gs v mdecl pv)).
Proof.
  intros [m i] mdecl idecl k cdecl v pv hd hm.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b, cdecl into c.
  intros hk hv hs hl hp.
  have hbi := nth_error_In _ _ hb. have hci := nth_error_In _ _ hk.
  have hl' : #|pv| = context_assumptions mt.(ind_params) by rw params_target_g.
  have hP := ptel_closed_src. have hPt := ptel_closed_tgt.
  assert (hpt : tsat gt v (ptel mt) junk pv).
  { rw ptel_target_g.
    exact (tsat_agree _ _ _ _ _ _ _ _ (params_tagree v) (fun _ => eqS_refl _) hp). }
  pose proof (rm_small _ _ modeled (mkInd tg i) mt (bv i b) k (cw i b c) v pv (decl_target' i b hb)
              (ctor_target_g i b k c hk) (hv_mt v hv) (eq_trans (f_equal Sort.is_propositional (bv_sort i b)) hs) hl' hpt) as hX.
  rw (bv_sort i b) in hX. destruct hX as [h].
  constructor.
  have hnp' : #|pv| = #|ind_params md| by rw hl (ST.context_assumptions_forallb _ hpa).
  have hnt : #|pv| = mt.(ind_npars) by rw target_npars' hnp.
  assert (fit : pars_fit gt mt (subst_instance_valuation [] v) pv).
  { have e := pars_fit_intro gt mt (subst_instance_valuation [] v) pv [] hnt
      (tsat_vw gt v [] _ _ _ pv hgt hPt (fun _ => eqS_refl _) hpt).
    rw List.app_nil_r in e. exact e. }
  pose proof (tsmall_vw gt v [] _ _ _ _ hgt (ctel_closed_tgt_g i b k c hb hk) (penv_vw gt v [] mt pv hgt hPt) h) as hw.
  pose proof (corr := sctors_corr_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k c
    (hsct (ind_universes md) v hv i b hb pv hnp' fit) hk).
  rw (ctor_target_g i b k c hk) in corr.
  have ns := proj1 (forallb_assumption_spec _) (src_assum b c hbi hci).
  have nt := proj2 (ibs_bodies _ _ sht i _ (mt_orig i b hb)) k _ (ctor_target_g i b k c hk) eq_refl.
  pose proof (hw' := tau_tsmall _ v hv pv hnt fit _ _ _ _ _ 0 _ _ ns nt (fun _ => eqS_refl _) corr hw).
  exact (tsmall_wv gs v [] _ _ _ _ hgs (ctel_closed_src md cls i b k c hb hk)
           (fun j => sym (penv_vw gs v [] md pv hgs hP j)) hw').
Qed.

(** ** Constructor indices

    The index telescope of a body is read in the source environment; it
    does not mention the block being declared (its arity is typed before the
    block), so the source and target environments read it identically. *)
Context (inoc : forallb (fun b => forallb (fun d => no_ind_occ kn d.(decl_type)) b.(ind_indices)) md.(ind_bodies)).

Lemma gs_gt_rename_on :
  GR.genv_rename_on (fun ind => negb (kn == ind.(inductive_mind)) && negb (tg == ind.(inductive_mind)))
    (GR.rename_to kn tg) gs gt.
Proof.
  destruct tgof as [hc [_ [hi [hk hb]]]].
  split; [exact hc|].
  split; [|split]; intros [m i]; intros *;
    rw /gs /nested_tau_step_at /nested_map_inductive /GR.rename_to /=.
  - destruct (eqb_spec kn m) as [|n0]; [intros; discriminate|].
    destruct (eqb_spec tg m) as [|n1]; [intros; discriminate|]. intros _.
    destruct (eqb_spec m kn) as [e|_]; [now destruct n0|]. cbn.
    apply (hi (mkInd m i)). cbn. now destruct (eqb_spec tg m).
  - destruct (eqb_spec kn m) as [|n0]; [intros; discriminate|].
    destruct (eqb_spec tg m) as [|n1]; [intros; discriminate|]. intros _.
    destruct (eqb_spec m kn) as [e|_]; [now destruct n0|]. cbn.
    apply (hk (mkInd m i)). cbn. now destruct (eqb_spec tg m).
  - destruct (eqb_spec kn m) as [|n0]; [intros; discriminate|].
    destruct (eqb_spec tg m) as [|n1]; [intros; discriminate|]. intros _.
    destruct (eqb_spec m kn) as [e|_]; [now destruct n0|]. cbn.
    apply (hb (mkInd m i)). cbn. now destruct (eqb_spec tg m).
Qed.

Lemma tau_tsat_renamed w T γ γ' bs :
  forallb (fun d => is_assumption d && (no_ind_occ kn d.(decl_type) && no_ind_occ tg d.(decl_type))) T ->
  (forall i, γ i ≡ γ' i) ->
  tsat gs w T γ bs ↔ tsat gt w (map (fun d => nested_binder_decl (mvp_index_binder kn tg d)) T) γ' bs.
Proof.
  induction T as [|d T IH] in γ, γ', bs |- *; cbn; [intros; split; intros h; exact h|].
  intros hc e. destruct (andb_prop _ _ hc) as [hc1 hT]. destruct (andb_prop _ _ hc1) as [ha ho].
  destruct (andb_prop _ _ ho) as [ho1 ho2].
  unfold is_assumption in ha. destruct (decl_body d); [discriminate|]. cbn.
  have hi := trans (GR.interp_rename_on _ _ gs gt w γ _ gs_gt_rename_on
                     (ind_occ_ok_and _ _ _ (no_ind_occ_ok kn _ ho1) (no_ind_occ_ok tg _ ho2)))
                   (interp_ext _ _ _ _ _ e).
  have IH' := IH _ _ (tl bs) hT (scons_ext _ _ _ _ (eqS_refl (hd ∅ bs)) e).
  split; intros [h1 h2]; split.
  - exact (transpS (fun X => _ ∈ X) hi h1).
  - exact (fstS IH' h2).
  - exact (transpS (fun X => _ ∈ X) (sym hi) h1).
  - exact (sndS IH' h2).
Qed.

Lemma tau_ni_cidx : forall ind mdecl idecl k cdecl v pv bs, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  satisfies v (global_ext_constraints (Σc, mdecl.(ind_universes))) ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat gs v (ptel mdecl) junk pv ->
  tsat gs v (ctel cdecl) (penv gs v mdecl pv) bs ->
  Box (tsat gs v (List.rev idecl.(ind_indices)) (penv gs v mdecl pv) (cindices gs v mdecl cdecl pv bs)).
Proof.
  intros [m i] mdecl idecl k cdecl v pv bs hd hm.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b, cdecl into c.
  intros hk hv hl hp hbs.
  have hbi := nth_error_In _ _ hb. have hci := nth_error_In _ _ hk.
  have hl' : #|pv| = context_assumptions mt.(ind_params) by rw params_target_g.
  have hP := ptel_closed_src. have hPt := ptel_closed_tgt.
  assert (hpt : tsat gt v (ptel mt) junk pv).
  { rw ptel_target_g.
    exact (tsat_agree _ _ _ _ _ _ _ _ (params_tagree v) (fun _ => eqS_refl _) hp). }
  have hnp' : #|pv| = #|ind_params md| by rw hl (ST.context_assumptions_forallb _ hpa).
  have hnt : #|pv| = mt.(ind_npars) by rw target_npars' hnp.
  assert (fit : pars_fit gt mt (subst_instance_valuation [] v) pv).
  { have e := pars_fit_intro gt mt (subst_instance_valuation [] v) pv [] hnt
      (tsat_vw gt v [] _ _ _ pv hgt hPt (fun _ => eqS_refl _) hpt).
    rw List.app_nil_r in e. exact e. }
  have hbw := tsat_vw gs v [] _ _ _ bs hgs (ctel_closed_src md cls i b k c hb hk) (penv_vw gs v [] md pv hgs hP) hbs.
  pose proof (corr := sctors_corr_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k c
    (hsct (ind_universes md) v hv i b hb pv hnp' fit) hk).
  rw (ctor_target_g i b k c hk) in corr.
  have ns := proj1 (forallb_assumption_spec _) (src_assum b c hbi hci).
  have nt := proj2 (ibs_bodies _ _ sht i _ (mt_orig i b hb)) k _ (ctor_target_g i b k c hk) eq_refl.
  have hbct := closedu_mindb_body mt i _ clt (mt_orig i b hb).
  have hcct := closedu_bodyb_ctor _ k _ hbct (ctor_target_g i b k c hk).
  have hbcs := closedu_mindb_body md i b cls hb.
  have hccs := closedu_bodyb_ctor b k c hbcs hk.
  have hit : closedu_ctxb (List.rev (bv i b).(ind_indices)).
  { rw closedu_ctxb_rev. move: hbct => /andP [/andP [_ e] _]. exact e. }
  have his : closedu_ctxb (List.rev b.(ind_indices)).
  { rw closedu_ctxb_rev. move: hbcs => /andP [/andP [_ e] _]. exact e. }
  assert (hidx : forallb (fun d => is_assumption d && (no_ind_occ kn d.(decl_type) && no_ind_occ tg d.(decl_type)))
                   (List.rev b.(ind_indices))).
  { rw forallb_rev. apply forallb_forall. intros d hdd.
    have h1 := proj1 (forallb_forall _ _) (mvp_indices_okb_body kn tg md idx b hbi) d hdd. cbn beta in h1.
    have h2 := proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) inoc b hbi) d hdd. cbn beta in h2.
    destruct (andb_prop _ _ h1) as [ha hso]. destruct (andb_prop _ _ hso) as [hnt' _].
    by rw ha h2 hnt'. }
  assert (goal : tsat gs v (List.rev b.(ind_indices)) (penv gs v md pv) (cindices gs v md c pv bs));
    [|constructor; exact goal].
  destruct (tau_tsat_bwd _ v hv pv hnt fit _ _ _ _ 0 _ _ bs ns nt (fun _ => eqS_refl _) corr hbw) as [values [hbtw hix]].
  pose proof (hbt := tsat_wv gt v [] _ _ _ values hgt (ctel_closed_tgt_g i b k c hb hk)
                (fun j => sym (penv_vw gt v [] mt pv hgt hPt j)) hbtw).
  destruct (rm_cidx _ _ modeled (mkInd tg i) mt (bv i b) k (cw i b c) v pv values (decl_target' i b hb)
              (ctor_target_g i b k c hk) (hv_mt v hv) hl' hpt hbt) as [h].
  pose proof (hw := tsat_vw gt v [] _ _ _ _ hgt hit (penv_vw gt v [] mt pv hgt hPt) h).
  assert (hcw : cindices gt v mt (cw i b c) pv values ≡ cindices gs (subst_instance_valuation [] v) md c pv bs).
  { refine (trans (cindices_vw gt v [] mt _ pv values hgt hPt (ctel_closed_tgt_g i b k c hb hk)
              (proj2 (andb_prop _ _ hcct))) _).
    exact (sym hix). }
  pose proof (hw' := transpS (fun l => tsat _ _ _ _ l) hcw hw).
  rw (bv_indices) in hw'.
  pose proof (hs := sndS (tau_tsat_renamed (subst_instance_valuation [] v) _ _ _ _ hidx
               (penv_transfer_g _ pv)) hw').
  pose proof (hs' := tsat_wv gs v [] _ _ _ _ hgs his (fun j => sym (penv_vw gs v [] md pv hgs hP j)) hs).
  refine (transpS (fun l => tsat _ _ _ _ l) _ hs').
  symmetry. exact (cindices_vw gs v [] md c pv bs hgs hP (ctel_closed_src md cls i b k c hb hk) (proj2 (andb_prop _ _ hccs))).
Qed.

(** The induction hypotheses of the source constructor, from the fields
    related by the translation: a direct recursive field of the source has
    no domain, and the predicate carried by the related target field is the
    induction hypothesis at its value. *)
Lemma tau_rec_ih_gen v Bs (P : nat -> list ZFSet -> ZFSet -> SProp) (R : nested_pred tau_point) :
  (forall j Is a a', R (j, (Is, (a, a'))) ->
     if j <? #|md.(ind_bodies)| then P j (Bs ++ Is) a' else TrueS) ->
  forall Ts Tt ixs ixt q Es Et values values',
  Forall (fun d => d.(decl_body) = None) Ts -> Forall (fun d => d.(decl_body) = None) Tt ->
  sfields_corr gt tg mt xpredT v [] caps Bs gs [] kn q Ts Tt ixs ixt Es Et ->
  tau_fields gt tg mt xpredT [] v R q Et Tt values values' ->
  forall p dd Δd ind' u' args' s', nth_error (List.rev Ts) p = Some dd ->
  PCUICInductiveRenaming.decompose_prods dd.(decl_type) Sort.sProp = (Δd, tInd ind' u' args', s') ->
  ind'.(inductive_mind) = kn -> ind'.(inductive_ind) < #|md.(ind_bodies)| ->
  #|Δd| ≡ 0 ∧
  P ind'.(inductive_ind)
    (map (interp gs (subst_instance_valuation [] v)
       (fun i => tenv gs (subst_instance_valuation [] v) Ts Es values' (S p + i))) args')
    (tenv gs (subst_instance_valuation [] v) Ts Es values' p).
Proof.
  intros hR Ts. induction Ts as [|d Ts IH];
    intros [|e Tt] ixs ixt q Es Et values values' ns nt corr flds p dd Δd ind' u' args' s' hp hdec hm hlt;
    cbn in corr; try (destruct corr; fail).
  - destruct p; discriminate hp.
  - inversion ns as [|? ? bd ns']; subst. inversion nt as [|? ? be nt']; subst.
    destruct values as [|a values]; [destruct flds|]. destruct values' as [|a' values']; [destruct flds|].
    cbn in flds. destruct flds as [fa ftl]. destruct corr as [[fs fr] rest'].
    cbn [tenv]. rw bd. cbn [hd tl].
    cbn in hp.
    destruct (Nat.ltb_spec p #|Ts|) as [hlt'|hge].
    + rw nth_error_app1 in hp; [by rw List.length_rev|].
      assert (lk : sfield_link gt tg mt xpredT v [] q Et e.(decl_type) a a').
      { unfold sfield_link. unfold tau_field in fa. revert fa.
        destruct (classify_ifield _ _ _ _ _ _); intros fa; [constructor|constructor|].
        destruct fa as [f1 f2]. split; [exact f2|exact f1]. }
      exact (IH Tt ixs ixt (S q) _ _ values values' ns' nt' (rest' a a' lk) ftl p dd Δd ind' u' args' s' hp hdec hm hlt).
    + rw nth_error_app2 in hp; [by rw List.length_rev|]. rw List.length_rev in hp.
      have ep : p = #|Ts|.
      { destruct (p - #|Ts|) as [|[|n]] eqn:ee; [lia|discriminate hp|discriminate hp]. }
      subst p. rw Nat.sub_diag in hp. cbn in hp. injection hp as e0. subst dd.
      pose proof (h := fr Δd ind' u' args' s' hdec hm). unfold tau_field in fa.
      revert h fa.
      destruct (classify_ifield _ _ _ _ _ _) as [j it|? ? ? ? ? ?|]; intros h fa; [|destruct h|destruct h].
      destruct h as [h0 [hj ha]].
      split; [exact h0|].
      pose proof (hq := hR _ _ _ _ fa).
      pose proof (hq' := transpS (fun j' => if j' <? #|md.(ind_bodies)|
        then P j' (Bs ++ map (interp gt (subst_instance_valuation [] v) Et) it) a' else TrueS) (sym hj) hq).
      cbn beta in hq'. rw (proj2 (Nat.ltb_lt _ _) hlt) in hq'.
      have e1 := tenv_shift gs (subst_instance_valuation [] v) Ts (scons a' Es) values' 0.
      rw Nat.add_0_r in e1. cbn in e1.
      assert (e2 : forall i, tenv gs (subst_instance_valuation [] v) Ts (scons a' Es) values' (S #|Ts| + i) ≡ Es i).
      { intros i. cbn [Nat.add]. rw -Nat.add_succ_r.
        exact (tenv_shift gs (subst_instance_valuation [] v) Ts (scons a' Es) values' (S i)). }
      assert (ea : map (interp gs (subst_instance_valuation [] v)
         (fun i => tenv gs (subst_instance_valuation [] v) Ts (scons a' Es) values' (S #|Ts| + i))) args'
         ≡ Bs ++ map (interp gt (subst_instance_valuation [] v) Et) it).
      { refine (trans _ ha). apply ST.map_eqS. intros t _. exact (interp_ext _ _ _ _ _ e2). }
      exact (transpS (fun l => P _ l _) (sym ea) (transpS (fun z => P _ _ z) (sym e1) hq')).
Qed.

Lemma tau_ni_rec : forall φ mdecl u v (P : nat -> list ZFSet -> ZFSet -> SProp),
  declared_minductive Σc kn mdecl -> satisfies v (global_ext_constraints (Σc, φ)) ->
  #|u| = #|abstract_instance mdecl.(ind_universes)| -> rec_step gs kn mdecl u v P ->
  forall j a x, x ∈ gs.(g_ind) (mkInd kn j) u v a -> Box (P j a x).
Proof.
  intros φ mdecl u v P hdm hv hu hstep j a x hx.
  destruct (declared_minductive_cons_inv univs retro kn (InductiveDecl md) rest kn mdecl fkn hdm)
    as [[_ e]|[hne _]]; [|now elim hne].
  injection e as <-. rw mono in hu. destruct u; [|discriminate]. clear hu.
  destruct (Nat.ltb_spec j #|md.(ind_bodies)|) as [hj|hj]; cycle 1.
  { move: hx. rw /gs /nested_tau_step_at /= eqb_refl (proj2 (Nat.ltb_ge _ _) hj). intros hx.
    destruct (ZFinempty x hx). }
  destruct (nth_error md.(ind_bodies) j) as [b|] eqn:hb; [|apply nth_error_None in hb; lia].
  rw (gs_ind_kn j _ _ _ hj) in hx.
  assert (goal : P j a x); [|constructor; exact goal].
  destruct (tau_img_inv j b _ _ _ _ _ hb hx) as [x' [hx' r]]. rw firstn_skipn in hx'.
  destruct (rm_sub _ _ modeled φ (mkInd tg j) mt (bv j b) [] v a x' (decl_target' j b hb)
              (informative_target j b) hv hx') as [h].
  destruct h as [hf _].
  pose proof (hf1 := pars_fit_firstn _ _ _ _ hf). have hl := pars_fit_len _ _ _ _ hf.
  have hl1 : #|firstn mt.(ind_npars) a| = mt.(ind_npars).
  { rw length_firstn Nat.min_l; [exact hl|reflexivity]. }
  assert (goal2 : P j (firstn mt.(ind_npars) a ++ skipn mt.(ind_npars) a) x);
    [|rw firstn_skipn in goal2; exact goal2].
  revert r hf1 hl1. generalize (skipn mt.(ind_npars) a) as Is0. generalize (firstn mt.(ind_npars) a) as As.
  intros As Is0 r hf1 hl1.
  have hnpA : #|As| = #|ind_params md| by rw hl1 target_npars' hnp.
  set (Q := fun p : tau_point =>
    if p.1 <? #|md.(ind_bodies)| then P p.1 (As ++ p.2.1) p.2.2.2 else TrueS).
  assert (hQ : nested_le (nested_lfp (tau_operator gt tg mt xpredT caps [] v As)) Q).
  { apply (nested_lfp_ind _ (tau_operator_mono gt tg mt xpredT caps [] v As) Q).
    intros [i [Is [y y']]] step. unfold Q. cbn [fst snd].
    destruct (Nat.ltb_spec i #|md.(ind_bodies)|) as [hi|hi]; [|constructor].
    destruct (nth_error md.(ind_bodies) i) as [bi|] eqn:hbi; [|apply nth_error_None in hbi; lia].
    have hbin := nth_error_In _ _ hbi.
    unfold tau_operator in step; cbn in step. rw (mt_orig i bi hbi) in step.
    destruct step as [k step].
    match type of step with context [nth_error ?l k] => destruct (nth_error l k) as [ct|] eqn:tk end; [|destruct step].
    destruct step as [values [values' [fields [hi' [cx cy]]]]].
    destruct (ctor_target_inv_g i bi k ct tk) as [c [fk ->]].
    have hcin := nth_error_In _ _ fk.
    pose proof (corr := sctors_corr_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k c
      (hsct φ v hv i bi hbi As hnpA hf1) fk).
    rw (ctor_target_g i bi k c fk) in corr.
    have ns := proj1 (forallb_assumption_spec _) (src_assum bi c hbin hcin).
    have nt := proj2 (ibs_bodies _ _ sht i _ (mt_orig i bi hbi)) k _ (ctor_target_g i bi k c fk) eq_refl.
    pose proof (fields0 := tau_fields_mono gt tg mt xpredT [] v _
      (tau_rel gt tg mt xpredT caps [] v As) (fun p h => fstS h) _ 0 _ values values' fields).
    destruct (sfields_fwd Σt gt modeled wfr eq_refl tg mt xpredT sht (declared_target_g)
                φ v hv [] (target_instance φ) caps tau_nopi As hl1 hf1 gs [] kn _ _ _ _ 0 _ _ values values'
                ns nt corr fields0) as [[len sat] hix].
    rw (caps0 i hi) in cy. cbn in cy.
    assert (fits : ctor_fits gs (subst_instance_valuation [] v) md bi As Is k values').
    { unfold ctor_fits. rw fk. split; [|split; [exact sat|exact (trans hix hi')]].
      have ha := src_assum bi c hbin hcin. rw forallb_rev in ha.
      rw (ST.context_assumptions_forallb _ ha). rw List.length_rev in len. exact len. }
    destruct (pars_fit_bwd _ _ hf1) as [_ hps]. rw -target_npars' -hl1 firstn_all in hps.
    assert (hih : rec_ih gs kn [] v (subst_instance_valuation [] v) P c
      (tenv gs (subst_instance_valuation [] v) (ctel c) (penv gs (subst_instance_valuation [] v) md As) values')).
    { intros q dd Δd ind' u' args' s' hq hbd hdec hm.
      destruct (mvp_field_okb_g_rec io kn tg md _ Δd ind' u' args' _ s' io_hd
                  (mvp_fields_okb_g_at io kn tg md bi c dd fok hbin hcin (nth_error_In _ _ hq)) hdec hm)
        as [hlt _].
      have hq' : nth_error (List.rev (List.rev c.(cstr_args))) q = Some dd by rw rev_involutive.
      destruct (tau_rec_ih_gen v As P _ (fun _ _ _ _ h => sndS h) (List.rev c.(cstr_args)) _ _ _ 0 _ _ values values'
                  ns nt corr fields q dd Δd ind' u' args' s' hq' hdec hm hlt) as [h0 hP].
      destruct Δd as [|x0 Δd'].
      - cbn. intros e0 he hmem. exact hP.
      - assert (ff : FalseS)
          by exact (transpS (fun n => match n with 0 => FalseS | S _ => TrueS end) h0 ttS).
        destruct ff. }
    pose proof (hP := hstep i bi k c As Is values' hbi fk (eq_trans hl1 target_npars') hps fits hih).
    unfold ctor_val in hP. rw (source_relevant md bi src hbin) in hP.
    exact (transpS (fun z => P i (As ++ Is) z) (sym cy) hP). }
  pose proof (hq := hQ _ r). unfold Q in hq. cbn [fst snd] in hq. rw (proj2 (Nat.ltb_lt _ _) hj) in hq.
  exact hq.
Qed.

Lemma gs_ctor_kn j k u v a : j < #|md.(ind_bodies)| ->
  gs.(g_ctor) (mkInd kn j) k u v a = gt.(g_ctor) (mkInd tg j) k u v a.
Proof. intros hj. rw /gs /nested_tau_step_at /= eqb_refl. by rw (proj2 (Nat.ltb_lt _ _) hj). Qed.

Lemma tau_ni_ctor : forall ind k mdecl idecl u v args, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  Box (gs.(g_ctor) ind k u v args ≡ ctor_sem mdecl idecl k u v args).
Proof.
  intros [m i] k mdecl idecl u v args hd hm.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
  rw (gs_ctor_kn i _ _ _ _ (nth_error_Some_length hb)).
  destruct (rm_ctor _ _ modeled (mkInd tg i) k mt (bv i b) u v args (decl_target' i b hb)) as [e].
  constructor. refine (trans e _). rw /ctor_sem /ctor_val target_npars' (bv_sort i b). reflexivity.
Qed.

Lemma tau_ni_irr : forall ind mdecl idecl, declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  idecl.(ind_relevance) = Irrelevant -> Sort.is_propositional idecl.(ind_sort).
Proof.
  intros [m i] mdecl idecl hd hm hr.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
  rw -(bv_sort i b). exact (rm_irr _ _ modeled (mkInd tg i) mt (bv i b) (decl_target' i b hb) (eq_trans (bv_rel i b) hr)).
Qed.

Lemma tau_ni_single_ctors : forall ind mdecl idecl (s : sort) k cdecl,
  declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
  is_allowed_ind_elimination idecl.(ind_kelim) s ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> k = 0.
Proof.
  intros [m i] mdecl idecl s k cdecl hd hm hp.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
  by rw (source_relevant md b src (nth_error_In _ _ hb)) in hp.
Qed.

Lemma tau_ni_proj_rec : forall ind mdecl idecl, declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  idecl.(ind_projs) <> [] ->
  ∑ cdecl, (idecl.(ind_ctors) = [cdecl]) ×
    on_projections mdecl ind.(inductive_mind) ind.(inductive_ind) idecl idecl.(ind_indices) cdecl ×
    (Sort.is_propositional idecl.(ind_sort) -> forallb Sort.is_propositional (asorts cdecl.(cstr_args))).
Proof.
  intros [m i] mdecl idecl hd hm hp.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
  exfalso. exact (hp (no_projsb_spec md i b nop hb)).
Qed.

Lemma tau_ni_udecl : forall mdecl, declared_minductive Σc kn mdecl -> on_udecl Σc.(universes) mdecl.(ind_universes).
Proof.
  intros mdecl hdm.
  destruct (declared_minductive_cons_inv univs retro kn (InductiveDecl md) rest kn mdecl fkn hdm)
    as [[_ e]|[hne _]]; [|now elim hne].
  injection e as <-. exact udecl.
Qed.

Lemma tau_ni_idxcl (clo : mvp_closedb (declared_name Σc) md) : forall ind mdecl idecl,
  declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  tclosed (declared_name Σc) #|mdecl.(ind_params)| (List.rev idecl.(ind_indices)).
Proof.
  intros [m i] mdecl idecl hd hm.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
  exact (mvp_closedb_indices _ md i b clo hb).
Qed.

Lemma tau_ni_closed (clo : mvp_closedb (declared_name Σc) md) :
  forall ind mdecl idecl, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn -> ind_closed (declared_name Σc) mdecl idecl.
Proof.
  intros [m i] mdecl idecl hd hm.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m.
  exact (mvp_closedb_spec _ md i idecl clo hb).
Qed.

Lemma tau_ni_recarg : forall ind mdecl idecl k cdecl q dd Δd ind' u' args' s',
  declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
  PCUICInductiveRenaming.decompose_prods dd.(decl_type) Sort.sProp = (Δd, tInd ind' u' args', s') ->
  ind'.(inductive_mind) = ind.(inductive_mind) -> u' = abstract_ind_instance mdecl.
Proof.
  intros [m i] mdecl idecl k cdecl q dd Δd ind' u' args' s' hd hm.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b, cdecl into c.
  intros hk hq _ hdec hm'. cbn in hm'.
  have hbi := nth_error_In _ _ hb. have hci := nth_error_In _ _ hk.
  destruct (mvp_field_okb_g_rec io kn tg md _ Δd ind' u' args' _ s' io_hd
              (mvp_fields_okb_g_at io kn tg md b c dd fok hbi hci (nth_error_In _ _ hq)) hdec hm') as [_ [_ ->]].
  reflexivity.
Qed.

(** A nested block carries no variance ([mvp_block_okb]), so the statement
    about irrelevant levels is vacuous for it (as [ni_var_new]). *)
Lemma tau_ni_var : forall φ ind mdecl idecl vr u u' v args, declared_inductive Σc ind mdecl idecl ->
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
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> _]. rw hnov in hvr. discriminate.
Qed.

(** ** The new block's model and the environment step, through the value
    translation *)
Definition tau_new_ind_model (clo : mvp_closedb (declared_name Σc) md) : new_ind_model Σc gs kn :=
  {| ni_ind := tau_ni_ind; ni_sub := tau_ni_sub; ni_empty := tau_ni_empty; ni_noctors := tau_ni_noctors;
     ni_ctor := tau_ni_ctor; ni_branch := tau_ni_branch; ni_closed := tau_ni_closed clo;
     ni_udecl := tau_ni_udecl; ni_small := tau_ni_small; ni_single_ctors := tau_ni_single_ctors;
     ni_single_args := tau_ni_single_args; ni_irr := tau_ni_irr; ni_proj_rec := tau_ni_proj_rec;
     ni_field_prop := tau_ni_field_prop; ni_rec := tau_ni_rec; ni_recarg := tau_ni_recarg;
     ni_idxcl := tau_ni_idxcl clo; ni_cidx := tau_ni_cidx; ni_var := tau_ni_var |}.

Theorem tau_env_model_cons (clo : mvp_closedb (declared_name Σc) md) :
  realized_env_model Σc gs.
Proof.
  exact (env_model_cons_ind univs retro kn md rest g0 gs fkn modeled0 hgs gs_g0_agree (tau_new_ind_model clo)).
Qed.

End NewIndG.


(** ** Run 71: the old instance ([mt := mvp_compile rest kn tg md]) of
    Section [NewIndG]; [tau_compile_env_model_cons] restates the old
    [TauNewInd.tau_env_model_cons] from the generic one. *)
Section NewIndInst.
Context {orc : NestedMvpInfer.mvp_orc} {ft : NestedMvpCompile.mvp_ftab} {hxf : NestedMvpIContainer.mvp_hxf}.
Context {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) (g0 gt : genv) (caps : nat -> nat).
Context {hup : NestedMvpInfer.mvp_up_sound univs.2}.
Context {hpxs : NestedMvpIContainer.mvp_px_sound hxf}.
Let tg := mvp_target_name rest kn.
Let mt := mvp_compile rest kn tg md.
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let Σr := mk_global_env univs rest retro.
Let Σc := mk_global_env univs ((kn, InductiveDecl md) :: rest) retro.
Let gs := nested_tau_step_at g0 gt kn tg mt caps #|md.(ind_bodies)|.
Let o := #|mvp_originals rest kn tg md|.
Let body' i b := nested_declaration_body tg (mvp_instance md) o (mvp_params md) i (mvp_original_body rest kn tg md b).
Context (modeled : realized_env_model Σt gt) (hg0 : genv_ok g0) (hgt : genv_ok gt)
  (tgof : genv_target_of tg g0 gt)
  (wfr : wf Σr) (modeled0 : realized_env_model Σr g0)
  (fkn : fresh_global kn rest)
  (sht : iblock_shape mt xpredT)
  (mono : md.(ind_universes) = Monomorphic_ctx)
  (copy : mvp_copy_capb rest kn tg md = true)
  (keys_consistent : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
     consistent_instance_ext (mk_global_env univs rest retro, md.(ind_universes)) cmd.(ind_universes) k.1.2)
  (keys_levels : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
     LevelSet.Subset (mvp_levels md cmd) (global_levels univs))
  (blk : tau_block_okb tg mt = true)
  (certs : forall k cmd, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
    tau_icopies_certb tg mt k.1.1 cmd xpredT k.1.2 (mvp_copy_indices rest kn tg md k cmd)
      #|mvp_key_caps rest kn tg md k| k.2 (map nb_type (mvp_key_caps rest kn tg md k)) (mvp_beta_xokw (mvp_key_ue rest kn k cmd tg md) rest) (mvp_nokdb rest tg md) = true)
  (caps_copies : forall k cmd b j, In k (mvp_keys rest kn tg md) -> mvp_container rest k = Some cmd ->
    nth_error (mvp_copy_indices rest kn tg md k cmd) b = Some j -> caps j = #|mvp_key_caps rest kn tg md k|)
  (caps0 : forall i, i < #|md.(ind_bodies)| -> caps i = 0)
  (src : mvp_source_okb md) (deps : mvp_deps_capb rest kn tg md) (fok : mvp_fields_okb rest kn tg md)
  (bnd : mvp_bounded_okb kn md) (capsok : mvp_caps_okb rest kn tg md) (idx : mvp_indices_okb kn tg md)
  (pnoc : mvp_params_noocb kn tg md) (hpa : forallb is_assumption md.(ind_params))
  (hnp : md.(ind_npars) = #|md.(ind_params)|)
  (cls : closedu_mindb md) (clt : closedu_mindb mt) (nop : no_projsb md)
  (udecl : on_udecl univs md.(ind_universes))
  (hnov : md.(ind_variance) = None).

Context (inoc : forallb (fun b => forallb (fun d => no_ind_occ kn d.(decl_type)) b.(ind_indices)) md.(ind_bodies)).
Let ftg : fresh_global tg rest := mvp_target_name_fresh rest kn.

Let ctor' i b c := nested_declaration_constructor tg (mvp_instance md) o (mvp_params md) i b.(ind_sort)
  (mvp_original_constructor rest kn tg md c).

Theorem tau_compile_env_model_cons (clo : mvp_closedb (declared_name Σc) md) :
  realized_env_model Σc gs.
Proof.
  have hpars : mt.(ind_params) = nested_binders_context (mvp_params md) by reflexivity.
  have nopi : tau_nopib tg mt xpredT = true by destruct (andb_prop _ _ blk).
  pose proof (kxr := fun φ v valid => tau_compile_kx_real univs retro rest kn tg md g0 hg0 gt hgt caps tgof modeled wfr modeled0 ftg sht mono
       copy keys_consistent keys_levels φ v valid blk certs caps_copies).
  apply (tau_env_model_cons univs retro rest kn md g0 gt caps mt hpars (TauSource.tau_target_npars rest kn tg md) eq_refl body' ctor')
    with (io := mvp_iocc rest kn) (io_hd := mvp_iocc_ihead rest kn).
  all: try assumption.
  - exact (mvp_compile_original_body rest kn tg md).
  - exact (body'_ctors rest kn md).
  - exact (body'_indices rest kn md).
  - intros i b. right. discriminate.
  - intros i b. reflexivity.
  - intros i b. reflexivity.
  - exact (ctor_tgt_assum rest kn md).
  - intros i b c hb hc. exact (ST.ctor_assumptions rest kn tg md src b hb c hc i (ind_sort b)).
  - intros φ v hv i b hb Bs hl fit.
    exact (tau_sctors_corr univs retro rest kn tg md g0 gt hgt caps mt hpars
       (TauSource.tau_target_npars rest kn tg md) eq_refl (mvp_compile_original_body rest kn tg md)
       (tau_compile_mt_copy rest kn tg md) tgof modeled wfr modeled0 ftg sht mono φ v nopi
       (tau_compile_orig_okb rest kn tg md blk) (tau_compile_kx_cu rest kn tg md copy)
       (tau_compile_kx_args univs rest kn tg md copy keys_levels) (tau_compile_kx_ccl rest kn tg md copy)
       (kxr φ v hv) deps fok bnd capsok idx hpa hnp i b hb Bs hl fit).
  - intros b c hb hc. exact (mvp_depsb_assumptions _ _ _ _ _ _ _
       (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) deps b hb) c hc)).
Qed.

End NewIndInst.

End TauNewIndG.
End ModelNestedTauNewIndG.
