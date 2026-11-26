(** * Run 135 (A4): the new-block facts of the np source block

    The [new_ind_model] facts of a non-uniform source block [md] whose model
    is read through the τ relation of its compiled target [mt] (declared at
    [tg]) by [nested_tau_step_at_np]: the moved parameters [gsrc] are the
    first [ncap] fields [Cap] of every target constructor, and its first
    [ncap] indices.  The block-level per-valuation transfer facts
    ([fit_tr], [gs_tr], [corr], [fit_bwd], [gs_bwd], [idx_tr]) are
    hypotheses (they are the A5 discharge, from the np compile); the capture
    facts are hypotheses of the shape [ModelNestedTauCapNpC] proves from
    syntax.
    No axiom, no admitted statement. *)

From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SupportedNestedSpec.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelTelescope ModelFixOk ModelRealizedEnvironment.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelNestedNewInd.
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauCopy ModelNestedTauRecNp.

Module ModelNestedTauNiBlockNp (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauRecNp.ModelNestedTauRecNp Z C.
Import L.
Import Tau.
Import TauCopy.
Import TauGenv.
Import TauSource.
Import TauNewInd.
Import TauSourceNp.
Import TauNewIndNp.
Import TauSubNp.
Import TauGenvNp.
Import TauNiNp.
Import TauRecNp.
Set Default Goal Selector "!".

Module TauNiBlockNp.

Section NiBlockNp.
Context {cf : checker_flags} (univs : ContextSet.t) (retro : Retroknowledge.t)
  (rest : global_declarations) (kn tg : kername) (md md' mt : mutual_inductive_body) (g0 gt : genv)
  (caps : nat -> nat) (ncap : nat) (gsrc : context) (btof : nat -> one_inductive_body).
Let Σt := mk_global_env univs ((tg, InductiveDecl mt) :: rest) retro.
Let Σr := mk_global_env univs rest retro.
Let Σc := mk_global_env univs ((kn, InductiveDecl md) :: rest) retro.
Let gn := nested_tau_step_at_np g0 gt kn tg mt md caps.
Let wv v := subst_instance_valuation [] v.
Context (modeled : realized_env_model Σt gt) (hg0 : genv_ok g0) (hgt : genv_ok gt)
  (wfr : wf Σr) (modeled0 : realized_env_model Σr g0) (fkn : fresh_global kn rest)
  (sht : iblock_shape mt xpredT) (declared_t : declared_minductive Σt tg mt)
  (nopi : tau_nopib tg mt xpredT = true)
  (mono : md.(ind_universes) = Monomorphic_ctx) (mt_mono : mt.(ind_universes) = Monomorphic_ctx)
  (cls : closedu_mindb md) (clt : closedu_mindb mt) (nop : no_projsb md)
  (hnov : md.(ind_variance) = None) (udecl : on_udecl univs md.(ind_universes))
  (hparams : md.(ind_params) = gsrc ++ md'.(ind_params))
  (hpn : Forall (fun d => d.(decl_body) = None) (List.rev md'.(ind_params)))
  (gsrc_none : Forall (fun d => d.(decl_body) = None) (List.rev gsrc))
  (hnpt : #|md'.(ind_params)| = mt.(ind_npars)) (hgl : #|gsrc| = ncap)
  (hnp : md.(ind_npars) = mt.(ind_npars) + ncap)
  (hmtp : context_assumptions mt.(ind_params) = mt.(ind_npars))
  (hbt : forall j bj, nth_error md.(ind_bodies) j = Some bj -> nth_error mt.(ind_bodies) j = Some (btof j))
  (ci : forall j, j < #|md.(ind_bodies)| -> caps j = ncap)
  (hsort : forall j bj, nth_error md.(ind_bodies) j = Some bj -> Sort.is_propositional bj.(ind_sort) = false)
  (bt_sort : forall j bj, nth_error md.(ind_bodies) j = Some bj -> (btof j).(ind_sort) = bj.(ind_sort))
  (bt_inf : forall j bj, nth_error md.(ind_bodies) j = Some bj -> ind_informative (btof j))
  (bt_ctors : forall j bj, nth_error md.(ind_bodies) j = Some bj -> #|(btof j).(ind_ctors)| = #|bj.(ind_ctors)|)
  (sshape : forall j bj k c, nth_error md.(ind_bodies) j = Some bj -> nth_error bj.(ind_ctors) k = Some c ->
    Forall (fun d => d.(decl_body) = None) (List.rev c.(cstr_args)) /\
    context_assumptions c.(cstr_args) = #|c.(cstr_args)|)
  (hpa : forallb is_assumption (ptel md))
  (clo : mvp_closedb (declared_name Σc) md)
  (hrecarg : forall j bj k c q dd Δd ind' u' args' s', nth_error md.(ind_bodies) j = Some bj ->
    nth_error bj.(ind_ctors) k = Some c -> nth_error c.(cstr_args) q = Some dd ->
    PCUICInductiveRenaming.decompose_prods dd.(decl_type) Sort.sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) = kn -> u' = abstract_ind_instance md)
  (hrec_lt : forall j bj k c q dd Δd ind' u' args' s', nth_error md.(ind_bodies) j = Some bj ->
    nth_error bj.(ind_ctors) k = Some c -> nth_error c.(cstr_args) q = Some dd ->
    PCUICInductiveRenaming.decompose_prods dd.(decl_type) Sort.sProp = (Δd, tInd ind' u' args', s') ->
    ind'.(inductive_mind) = kn -> ind'.(inductive_ind) < #|md.(ind_bodies)|)
  (hrel : forall j bj, nth_error md.(ind_bodies) j = Some bj -> (btof j).(ind_relevance) = bj.(ind_relevance)).
Context (Cap : context) (Cap_none : Forall (fun d => d.(decl_body) = None) Cap) (Cap_length : #|Cap| = ncap)
  (Cap_fixed : forall q d, nth_error Cap q = Some d ->
    classify_ifield tg xpredT (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + 0) d.(decl_type) = ik_fixed)
  (cap_shape : forall j bj, nth_error md.(ind_bodies) j = Some bj ->
    forall k t, nth_error (btof j).(ind_ctors) k = Some t -> firstn ncap (List.rev t.(cstr_args)) = Cap)
  (bt_le : forall j bj, nth_error md.(ind_bodies) j = Some bj ->
    forall k t, nth_error (btof j).(ind_ctors) k = Some t -> ncap <= #|t.(cstr_args)|)
  (bt_shape : forall j bj, nth_error md.(ind_bodies) j = Some bj ->
    forall k t, nth_error (btof j).(ind_ctors) k = Some t -> #|Cap| <= #|t.(cstr_args)| ->
    context_assumptions t.(cstr_args) = #|t.(cstr_args)|)
  (capix_val : forall v j bj, nth_error md.(ind_bodies) j = Some bj ->
    forall Bs k t, nth_error (btof j).(ind_ctors) k = Some t -> forall gv rv, #|gv| = ncap ->
    map (interp gt (wv v) (tenv gt (wv v) (skipn ncap (List.rev t.(cstr_args))) (tenv gt (wv v) Cap (penv gt (wv v) mt Bs) gv) rv))
      (firstn ncap t.(cstr_indices)) ≡ gv).
Context
  (fit_tr : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
    forall As0, #|As0| = mt.(ind_npars) -> tsat gn (wv v) (ptel md') junk As0 -> pars_fit gt mt (wv v) As0)
  (gs_tr : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
    forall As0 Gs, #|As0| = mt.(ind_npars) -> #|Gs| = ncap ->
    tsat gn (wv v) (List.rev gsrc) (penv gn (wv v) md' As0) Gs -> tsat gt (wv v) Cap (penv gt (wv v) mt As0) Gs)
  (corr : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
    forall j bj, nth_error md.(ind_bodies) j = Some bj ->
    forall As0 Gs, #|As0| = mt.(ind_npars) -> #|Gs| = ncap ->
    pars_fit gt mt (wv v) As0 -> tsat gt (wv v) Cap (penv gt (wv v) mt As0) Gs ->
    sctors_corr_np gt tg mt xpredT v [] caps As0 gn md [] ncap As0 Gs kn Cap bj.(ind_ctors) (btof j).(ind_ctors))
  (fit_bwd : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
    forall As0, #|As0| = mt.(ind_npars) -> pars_fit gt mt (wv v) As0 -> tsat gn (wv v) (ptel md') junk As0)
  (gs_bwd : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
    forall As0 Gs, #|As0| = mt.(ind_npars) -> #|Gs| = ncap ->
    tsat gt (wv v) Cap (penv gt (wv v) mt As0) Gs -> tsat gn (wv v) (List.rev gsrc) (penv gn (wv v) md' As0) Gs).

Context
  (idx_tr : forall φ v, satisfies v (global_ext_constraints (Σt, φ)) ->
    forall j bj, nth_error md.(ind_bodies) j = Some bj ->
    forall As0 Gs Is, #|As0| = mt.(ind_npars) -> #|Gs| = ncap ->
    pars_fit gt mt (wv v) As0 -> tsat gt (wv v) Cap (penv gt (wv v) mt As0) Gs ->
    tsat gt (wv v) (List.rev (btof j).(ind_indices)) (penv gt (wv v) mt As0) (Gs ++ Is) ->
    tsat gn (wv v) (List.rev bj.(ind_indices)) (penv gn (wv v) md (As0 ++ Gs)) Is).

Lemma np_tinst φ : consistent_instance_ext (Σt, φ) mt.(ind_universes) [].
Proof. rewrite mt_mono. reflexivity. Qed.

Lemma np_nil_instance φ u : consistent_instance_ext (Σc, φ) md.(ind_universes) u -> u = [].
Proof. rewrite mono. cbn. destruct u; [reflexivity|discriminate]. Qed.

Lemma np_hv φ v : satisfies v (global_ext_constraints (Σc, φ)) -> satisfies v (global_ext_constraints (Σt, φ)).
Proof. intros h; exact h. Qed.

Lemma np_gn_ok : genv_ok gn.
Proof. exact (np_step_ok g0 gt kn tg mt md caps hg0 hgt nopi). Qed.

Lemma np_decl_target j bj : nth_error md.(ind_bodies) j = Some bj -> declared_inductive Σt (mkInd tg j) mt (btof j).
Proof. intros hb. split; [exact declared_t|exact (hbt j bj hb)]. Qed.

Lemma np_ind_kn j u v a : j < #|md.(ind_bodies)| ->
  gn.(g_ind) (mkInd kn j) u v a = tau_img gt tg mt xpredT caps u v (firstn mt.(ind_npars) a) j (skipn mt.(ind_npars) a).
Proof. intros hj. exact (np_step_ind_kn g0 gt kn tg mt md caps j u v a hj). Qed.

Lemma np_img_inv j bj u v As Is x : nth_error md.(ind_bodies) j = Some bj ->
  x ∈ tau_img gt tg mt xpredT caps u v As j Is ->
  ∃ x' ∈ gt.(g_ind) (mkInd tg j) u v (As ++ Is), tau_rel gt tg mt xpredT caps u v As (j, (Is, (x', x))).
Proof.
  intros hb. unfold tau_img. rewrite (hbt j bj hb). intros hx.
  apply ZFincomp in hx. exact (sndS hx).
Qed.

Lemma np_ni_ind : forall φ ind mdecl idecl u v args, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn -> ind_informative idecl ->
  consistent_instance_ext (Σc, φ) mdecl.(ind_universes) u ->
  satisfies v (global_ext_constraints (Σc, φ)) ->
  pars_fit gn mdecl (subst_instance_valuation u v) args ->
  Box (gn.(g_ind) ind u v args ≡ ind_sem gn mdecl idecl u v args).
Proof.
  intros φ [m i] mdecl idecl u v args hd hm _ hcu hv hf.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
  have hu := np_nil_instance φ u hcu. subst u.
  rewrite (np_ind_kn i _ _ _ (nth_error_Some_length hb)).
  constructor.
  exact (tau_sem_nil_np Σt gt modeled wfr eq_refl tg mt xpredT sht declared_t φ v (np_hv φ v hv) [] (np_tinst φ) caps nopi
    gn md md' [] ncap gsrc hparams hpn hnpt hgl hnp i b (btof i) (hbt i b hb) eq_refl (ci i (nth_error_Some_length hb))
    (hsort i b hb) (fun k c => sshape i b k c hb) kn Cap Cap_none Cap_length Cap_fixed (cap_shape i b hb)
    (capix_val v i b hb) (fit_tr φ v (np_hv φ v hv)) (gs_tr φ v (np_hv φ v hv)) (corr φ v (np_hv φ v hv) i b hb) args hf).
Qed.

Lemma np_ptel_closed_tgt : closedu_ctxb (ptel mt).
Proof. rewrite /ptel closedu_ctxb_rev. exact (closedu_mindb_params mt clt). Qed.

Lemma np_ptel_closed_src : closedu_ctxb (ptel md).
Proof. rewrite /ptel closedu_ctxb_rev. exact (closedu_mindb_params md cls). Qed.

Lemma np_hsub φ v (hv : satisfies v (global_ext_constraints (Σc, φ))) i b args :
  nth_error md.(ind_bodies) i = Some b ->
  forall x0, x0 ∈ gt.(g_ind) (mkInd tg i) [] v (firstn mt.(ind_npars) args ++ skipn mt.(ind_npars) args) ->
      pars_fit gt mt (wv v) (firstn mt.(ind_npars) args) ∧ x0 ∈ ind_sem gt mt (btof i) [] v (firstn mt.(ind_npars) args ++ skipn mt.(ind_npars) args).
Proof.
  intros hb x0 hx0. rw firstn_skipn in hx0.
  destruct (rm_sub _ _ modeled φ (mkInd tg i) mt (btof i) [] v args x0 (np_decl_target i b hb)
            (bt_inf i b hb) hv hx0) as [[hf2 [hs2 _]]].
  split; [exact (pars_fit_firstn _ _ _ _ hf2)|]. rw firstn_skipn. exact hs2.
Qed.

Lemma np_ni_sub : forall φ ind mdecl idecl u v args x, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  ind_informative idecl -> satisfies v (global_ext_constraints (Σc, φ)) ->
  x ∈ gn.(g_ind) ind u v args ->
  Box (pars_fit gn mdecl (subst_instance_valuation u v) args ∧
       x ∈ ind_sem gn mdecl idecl u v args ∧ projs_ok idecl x).
Proof.
  intros φ [m i] mdecl idecl u v args x hd hm _ hv hx.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
  rw (np_ind_kn i _ _ _ (nth_error_Some_length hb)) in hx.
  assert (goal : pars_fit gn md (subst_instance_valuation u v) args ∧
       x ∈ ind_sem gn md b u v args ∧ projs_ok b x); [|constructor; exact goal].
  destruct (np_img_inv i b _ _ _ _ _ hb hx) as [x' [hx' r]]. rw firstn_skipn in hx'.
  destruct (rm_sub _ _ modeled φ (mkInd tg i) mt (btof i) u v args x' (np_decl_target i b hb)
              (bt_inf i b hb) hv hx') as [h].
  destruct h as [hf _].
  pose proof (hf0 := pars_fit_inst gt mt v u [] args hgt np_ptel_closed_tgt hf).
  pose proof (r0 := tau_rel_agree_c gt hgt tg mt xpredT caps nopi clt u [] v _ _ r).
  pose proof (hf1 := pars_fit_firstn _ _ _ _ hf0).
  have hl := pars_fit_len _ _ _ _ hf0.
  have hl1 : #|firstn mt.(ind_npars) args| = mt.(ind_npars).
  { rw length_firstn Nat.min_l; [exact hl|reflexivity]. }
  pose proof (hi := tau_img_intro Σt gt modeled wfr eq_refl tg mt xpredT sht declared_t
    φ v hv [] (np_tinst φ) caps nopi _ hl1 hf1 i _ x' x eq_refl r0).
  have hsub := np_hsub φ v hv i b args hb.
  have e := tau_sub_np Σt gt modeled wfr eq_refl tg mt xpredT sht declared_t φ v (np_hv φ v hv) [] (np_tinst φ) caps nopi
    gn md md' [] ncap gsrc hparams hpn hnpt hgl hnp i b (btof i) (hbt i b hb) eq_refl (ci i (nth_error_Some_length hb))
    (hsort i b hb) (fun k c => sshape i b k c hb) kn Cap Cap_none Cap_length Cap_fixed (cap_shape i b hb)
    (capix_val v i b hb) (fit_tr φ v (np_hv φ v hv)) (gs_tr φ v (np_hv φ v hv)) (corr φ v (np_hv φ v hv) i b hb)
    (fit_bwd φ v (np_hv φ v hv)) (gs_bwd φ v (np_hv φ v hv)) (bt_le i b hb) (bt_shape i b hb)
    _ _ x hl1 hsub hi.
  rw firstn_skipn in e. destruct e as [ef es].
  split; [exact (pars_fit_inst gn md v [] u args np_gn_ok np_ptel_closed_src ef)|split].
  - have hbc := closedu_mindb_body md i b cls hb.
    exact (transpS (fun X => x ∈ X) (ind_sem_agree _ _ _ _ _ _ _ _ args
             (closedu_ind_agree2 gn v [] u md b np_gn_ok (closedu_mindb_params md cls) hbc)) es).
  - apply projs_ok_nil. exact (no_projsb_spec md i b nop hb).
Qed.

Lemma np_ni_noctors : forall ind mdecl idecl u v args x, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  idecl.(ind_ctors) = [] -> x ∈ gn.(g_ind) ind u v args -> Box FalseS.
Proof.
  intros [m i] mdecl idecl u v args x hd hm he hx.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
  rw (np_ind_kn i _ _ _ (nth_error_Some_length hb)) in hx.
  assert (goal : FalseS); [|constructor; exact goal].
  destruct (np_img_inv i b _ _ _ _ _ hb hx) as [x' [hx' r]].
  have hc : (btof i).(ind_ctors) = [].
  { have hl := bt_ctors i b hb. rewrite he in hl. destruct ((btof i).(ind_ctors)); [reflexivity|discriminate]. }
  destruct (rm_noctors _ _ modeled (mkInd tg i) mt (btof i) u v _ x' (np_decl_target i b hb) hc hx') as [f]. exact f.
Qed.

Lemma np_ni_empty : forall ind mdecl idecl u v args, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn -> ~ ind_informative idecl ->
  pars_fit gn mdecl (subst_instance_valuation u v) args ->
  Box (gn.(g_ind) ind u v args ∈ interp_sort v (subst_instance_sort u idecl.(ind_sort))).
Proof.
  intros [m i] mdecl idecl u v args hd hm hni _.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b.
  have he := not_informative_ctors _ hni.
  have hs := hsort i b hb.
  have hcb := closedu_mindb_body md i b cls hb.
  rw (closedu_subst_instance_univ u _ (closedu_bodyb_sort b hcb)) (interp_sort_relevant_lvl v _ hs).
  assert (e : gn.(g_ind) (mkInd kn i) u v args ≡ ∅).
  { apply ZFext; [|exact (empty_sub _)]. intros x hx.
    destruct (np_ni_noctors (mkInd kn i) md b u v args x hd eq_refl he hx) as [f]. destruct f. }
  constructor. exact (transpS (fun X => X ∈ 𝕍 (lvl v (ind_sort b))) (sym e) (empty_in_univ _)).
Qed.

Lemma np_ni_ctor : forall ind k mdecl idecl u v args, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  Box (gn.(g_ctor) ind k u v args ≡ ctor_sem mdecl idecl k u v args).
Proof.
  intros [m i] k mdecl idecl u v args hd hm.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m.
  rewrite (np_step_ctor g0 gt kn tg mt md caps i idecl k u v args hb). constructor. reflexivity.
Qed.

Lemma np_ctel_assum j bj c : nth_error md.(ind_bodies) j = Some bj -> In c bj.(ind_ctors) ->
  forallb is_assumption (ctel c).
Proof.
  intros hb hc. destruct (In_nth_error _ _ hc) as [k hk].
  destruct (sshape j bj k c hb hk) as [hf _].
  apply forallb_forall. intros d hd. rewrite /ctel in hd.
  move: (proj1 (Forall_forall _ _) hf d hd). rewrite /is_assumption. by move ->.
Qed.

Lemma np_ni_branch : forall ind k mdecl idecl u v pv cv, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  Box (gn.(g_branch) ind k u v pv cv ≡ branch_sem gn mdecl idecl k u v pv cv).
Proof.
  intros [m i] k mdecl idecl u v pv cv hd hm.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m.
  constructor. exact (np_step_branch_sem g0 gt kn tg mt md caps gn i idecl k u v pv cv hb hpa
    (fun c hc => np_ctel_assum i idecl c hb hc)).
Qed.

Lemma np_ni_single_args : forall ind mdecl idecl (s : sort) cdecl v pv bs, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
  is_allowed_ind_elimination idecl.(ind_kelim) s ->
  nth_error idecl.(ind_ctors) 0 = Some cdecl ->
  satisfies v (global_ext_constraints (Σc, mdecl.(ind_universes))) ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat gn v (ptel mdecl) junk pv ->
  #|bs| = context_assumptions cdecl.(cstr_args) ->
  tsat gn v (ctel cdecl) (penv gn v mdecl pv) bs ->
  Box (all_in (fun x => x ≡ ∅) bs).
Proof.
  intros [m i] mdecl idecl s cdecl v pv bs hd hm hp.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m.
  by rewrite (hsort i idecl hb) in hp.
Qed.

Lemma np_ni_single_ctors : forall ind mdecl idecl (s : sort) k cdecl,
  declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  Sort.is_propositional idecl.(ind_sort) -> Sort.is_propositional s = false ->
  is_allowed_ind_elimination idecl.(ind_kelim) s ->
  nth_error idecl.(ind_ctors) k = Some cdecl -> k = 0.
Proof.
  intros [m i] mdecl idecl s k cdecl hd hm hp.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m.
  by rewrite (hsort i idecl hb) in hp.
Qed.

Lemma np_ni_irr : forall ind mdecl idecl, declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  idecl.(ind_relevance) = Irrelevant -> Sort.is_propositional idecl.(ind_sort).
Proof.
  intros [m i] mdecl idecl hd hm.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m.
  intros hr. rewrite -(bt_sort i idecl hb).
  exact (rm_irr _ _ modeled (mkInd tg i) mt (btof i) (np_decl_target i idecl hb) ltac:(rewrite (hrel i idecl hb); exact hr)).
Qed.

Lemma np_ni_field_prop : forall ind mdecl idecl cdecl v pv bs, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  idecl.(ind_projs) <> [] -> nth_error idecl.(ind_ctors) 0 = Some cdecl ->
  satisfies v (global_ext_constraints (Σc, mdecl.(ind_universes))) ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat gn v (ptel mdecl) junk pv ->
  #|bs| = context_assumptions cdecl.(cstr_args) ->
  tsat gn v (ctel cdecl) (penv gn v mdecl pv) bs ->
  forall j, j < #|bs| -> Sort.is_propositional (nth j (asorts cdecl.(cstr_args)) Sort.type0) ->
  Box (nth j bs ∅ ≡ ∅).
Proof.
  intros [m i] mdecl idecl cdecl v pv bs hd hm hp.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m.
  exfalso. exact (hp (no_projsb_spec md i idecl nop hb)).
Qed.

Lemma np_ptel_split w pv : #|pv| = mt.(ind_npars) + ncap -> tsat gn w (ptel md) junk pv ->
  tsat gn w (ptel md') junk (firstn mt.(ind_npars) pv) ∧
  tsat gn w (List.rev gsrc) (penv gn w md' (firstn mt.(ind_npars) pv)) (skipn mt.(ind_npars) pv).
Proof.
  intros hl hs. rewrite /ptel hparams List.rev_app_distr in hs.
  set As0 := firstn mt.(ind_npars) pv. set Gs := skipn mt.(ind_npars) pv.
  have hA : #|As0| = mt.(ind_npars) by rewrite /As0 length_firstn; lia.
  have ea : pv = As0 ++ Gs by rewrite /As0 /Gs firstn_skipn.
  rewrite ea in hs. apply tsat_app in hs. destruct hs as [h1 h2].
  have hca : context_assumptions (List.rev md'.(ind_params)) = #|As0|.
  { rewrite (TauSctorsNp.ca_none _ hpn) List.length_rev hA hnpt. reflexivity. }
  rewrite hca skipn_app_len in h2.
  have hl' : #|As0| = #|List.rev md'.(ind_params)| by rewrite List.length_rev hnpt hA.
  rewrite (tenv_app_extra gn w _ hpn junk As0 Gs hl') in h2.
  split; [exact (tsat_app_extra gn w _ hpn junk As0 Gs hl' h1)|exact h2].
Qed.

Lemma np_ca_params : context_assumptions md.(ind_params) = mt.(ind_npars) + ncap.
Proof.
  rewrite -context_assumptions_rev (TauCapNpC.ca_assumptions _ hpa) /ptel List.length_rev hparams length_app hgl hnpt. lia.
Qed.

Lemma np_ctel_closed_src j bj k c : nth_error md.(ind_bodies) j = Some bj -> nth_error bj.(ind_ctors) k = Some c ->
  closedu_ctxb (ctel c).
Proof.
  intros hb hk. rewrite /ctel closedu_ctxb_rev.
  exact (closedu_ctorb_args c (closedu_bodyb_ctor bj k c (closedu_mindb_body md j bj cls hb) hk)).
Qed.

Lemma np_ctel_closed_tgt j bj k t : nth_error md.(ind_bodies) j = Some bj -> nth_error (btof j).(ind_ctors) k = Some t ->
  closedu_ctxb (ctel t).
Proof.
  intros hb hk. rewrite /ctel closedu_ctxb_rev.
  exact (closedu_ctorb_args t (closedu_bodyb_ctor (btof j) k t (closedu_mindb_body mt j (btof j) clt (hbt j bj hb)) hk)).
Qed.

Lemma np_ni_small : forall ind mdecl idecl k cdecl v pv,
  declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  satisfies v (global_ext_constraints (Σc, mdecl.(ind_universes))) ->
  Sort.is_propositional idecl.(ind_sort) = false ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat gn v (ptel mdecl) junk pv ->
  Box (tsmall gn v (lvl v idecl.(ind_sort)) (ctel cdecl) (penv gn v mdecl pv)).
Proof.
  intros [m i] mdecl idecl k cdecl v pv hd hm.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b, cdecl into c.
  intros hk hv hs hl hp. constructor.
  rewrite np_ca_params in hl.
  have hp' := tsat_vw gn v [] (ptel md) junk junk pv np_gn_ok np_ptel_closed_src (fun _ => eqS_refl _) hp.
  destruct (np_ptel_split (wv v) pv hl hp') as [fit gsat].
  set As := firstn mt.(ind_npars) pv in fit gsat. set Gs := skipn mt.(ind_npars) pv in gsat.
  have hA : #|As| = mt.(ind_npars) by rewrite /As length_firstn; lia.
  have hG : #|Gs| = ncap by rewrite /Gs length_skipn; lia.
  have hvt : satisfies v (global_ext_constraints (Σt, md.(ind_universes))) := hv.
  have tfit := fit_tr _ v hvt As hA fit.
  have e := sndS tfit.
  have eAs : firstn mt.(ind_npars) As = As by apply firstn_all2; lia.
  rw eAs in e.
  have hpt := tsat_wv gt v [] _ _ _ As hgt np_ptel_closed_tgt (fun _ => eqS_refl _) e.
  destruct (nth_error (btof i).(ind_ctors) k) as [t|] eqn:tk; cycle 1.
  { apply nth_error_None in tk. rewrite (bt_ctors i b hb) in tk. apply nth_error_Some_length in hk. lia. }
  have hvm : satisfies v (global_ext_constraints (Σt, mt.(ind_universes))) by rewrite mt_mono; rewrite mono in hv; exact hv.
  have hl' : #|As| = context_assumptions mt.(ind_params) by rewrite hmtp.
  destruct (rm_small _ _ modeled (mkInd tg i) mt (btof i) k t v As (np_decl_target i b hb) tk hvm
     ltac:(rewrite (bt_sort i b hb); exact hs) hl' hpt) as [h].
  rewrite (bt_sort i b hb) in h.
  have hw := tsmall_vw gt v [] _ _ _ _ hgt (np_ctel_closed_tgt i b k t hb tk) (penv_vw gt v [] mt As hgt np_ptel_closed_tgt) h.
  have hs' := tau_small_np_ctor Σt gt modeled wfr eq_refl tg mt xpredT sht declared_t _ v hvt [] (np_tinst _) caps nopi
    gn md md' [] ncap gsrc i b (btof i) (hbt i b hb) eq_refl (fun k c => sshape i b k c hb) kn Cap Cap_none Cap_length
    (cap_shape i b hb) (fit_tr _ v hvt) (gs_tr _ v hvt) (corr _ v hvt i b hb) As Gs hA hG fit gsat _ k c t hk tk hw.
  have ea : As ++ Gs = pv by rewrite /As /Gs firstn_skipn.
  rewrite ea in hs'.
  exact (tsmall_wv gn v [] _ _ _ _ np_gn_ok (np_ctel_closed_src i b k c hb hk)
    (fun j => sym (penv_vw gn v [] md pv np_gn_ok np_ptel_closed_src j)) hs').
Qed.

Lemma np_ni_rec : forall φ mdecl u v (P : nat -> list ZFSet -> ZFSet -> SProp),
  declared_minductive Σc kn mdecl -> satisfies v (global_ext_constraints (Σc, φ)) ->
  #|u| = #|abstract_instance mdecl.(ind_universes)| -> rec_step gn kn mdecl u v P ->
  forall j a x, x ∈ gn.(g_ind) (mkInd kn j) u v a -> Box (P j a x).
Proof.
  intros φ mdecl u v P hdm hv hu hstep j a x hx.
  destruct (declared_minductive_cons_inv univs retro kn (InductiveDecl md) rest kn mdecl fkn hdm)
    as [[_ e]|[hne _]]; [|now elim hne].
  injection e as <-. rewrite mono in hu. destruct u; [|discriminate]. clear hu.
  destruct (Nat.ltb_spec j #|md.(ind_bodies)|) as [hj|hj]; cycle 1.
  { move: hx. rw /gn /nested_tau_step_at_np /nested_tau_step_at /= eqb_refl (proj2 (Nat.ltb_ge _ _) hj). intros hx.
    destruct (ZFinempty x hx). }
  destruct (nth_error md.(ind_bodies) j) as [b|] eqn:hb; [|apply nth_error_None in hb; lia].
  rw (np_ind_kn j _ _ _ hj) in hx.
  assert (goal : P j a x); [|constructor; exact goal].
  destruct (np_img_inv j b _ _ _ _ _ hb hx) as [x' [hx' r]]. rw firstn_skipn in hx'.
  destruct (rm_sub _ _ modeled φ (mkInd tg j) mt (btof j) [] v a x' (np_decl_target j b hb)
              (bt_inf j b hb) hv hx') as [h].
  destruct h as [hf _].
  pose proof (hf1 := pars_fit_firstn _ _ _ _ hf). have hl := pars_fit_len _ _ _ _ hf.
  have hl1 : #|firstn mt.(ind_npars) a| = mt.(ind_npars).
  { rw length_firstn Nat.min_l; [exact hl|reflexivity]. }
  have hv' := np_hv φ v hv.
  have hq := tau_rec_np Σt gt modeled wfr eq_refl tg mt xpredT sht declared_t φ v hv' [] (np_tinst φ) caps nopi
    gn md md' [] ncap gsrc hparams hpn hnpt hgl hnp kn btof hbt (fun _ _ => eq_refl) ci hsort sshape hrec_lt
    Cap Cap_none Cap_length Cap_fixed cap_shape (capix_val v) (corr φ v hv') (fit_bwd φ v hv') (gs_bwd φ v hv')
    P hstep _ hl1 hf1 _ r.
  cbn [fst snd] in hq. rw (proj2 (Nat.ltb_lt _ _) hj) firstn_skipn in hq. exact hq.
Qed.

Lemma np_ni_cidx : forall ind mdecl idecl k cdecl v pv bs, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  satisfies v (global_ext_constraints (Σc, mdecl.(ind_universes))) ->
  #|pv| = context_assumptions mdecl.(ind_params) ->
  tsat gn v (ptel mdecl) junk pv ->
  tsat gn v (ctel cdecl) (penv gn v mdecl pv) bs ->
  Box (tsat gn v (List.rev idecl.(ind_indices)) (penv gn v mdecl pv) (cindices gn v mdecl cdecl pv bs)).
Proof.
  intros [m i] mdecl idecl k cdecl v pv bs hd hm.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m. rename idecl into b, cdecl into c.
  intros hk hv hl hp hbs. constructor.
  rewrite np_ca_params in hl.
  have hp' := tsat_vw gn v [] (ptel md) junk junk pv np_gn_ok np_ptel_closed_src (fun _ => eqS_refl _) hp.
  destruct (np_ptel_split (wv v) pv hl hp') as [fit gsat].
  set As := firstn mt.(ind_npars) pv in fit gsat. set Gs := skipn mt.(ind_npars) pv in gsat.
  have hA : #|As| = mt.(ind_npars) by rewrite /As length_firstn; lia.
  have hG : #|Gs| = ncap by rewrite /Gs length_skipn; lia.
  have ea : As ++ Gs = pv by rewrite /As /Gs firstn_skipn.
  have hvt : satisfies v (global_ext_constraints (Σt, md.(ind_universes))) := hv.
  have tfit := fit_tr _ v hvt As hA fit.
  have tgs := gs_tr _ v hvt As Gs hA hG gsat.
  have e := sndS tfit.
  have eAs : firstn mt.(ind_npars) As = As by apply firstn_all2; lia.
  rw eAs in e.
  have hpt := tsat_wv gt v [] _ _ _ As hgt np_ptel_closed_tgt (fun _ => eqS_refl _) e.
  destruct (nth_error (btof i).(ind_ctors) k) as [t|] eqn:tk; cycle 1.
  { apply nth_error_None in tk. rewrite (bt_ctors i b hb) in tk. apply nth_error_Some_length in hk. lia. }
  have hvm : satisfies v (global_ext_constraints (Σt, mt.(ind_universes))) by rewrite mt_mono; rewrite mono in hv; exact hv.
  have hl' : #|As| = context_assumptions mt.(ind_params) by rewrite hmtp.
  have hbw := tsat_vw gn v [] _ _ _ bs np_gn_ok (np_ctel_closed_src i b k c hb hk)
    (penv_vw gn v [] md pv np_gn_ok np_ptel_closed_src) hbs.
  rw -ea in hbw.
  destruct (tau_ctor_bwd_np Σt gt modeled wfr eq_refl tg mt xpredT sht declared_t _ v hvt [] (np_tinst _) caps nopi
    gn md md' [] ncap gsrc i b (btof i) (hbt i b hb) eq_refl (fun k c => sshape i b k c hb) kn Cap Cap_none Cap_length
    (cap_shape i b hb) (capix_val v i b hb) (fit_tr _ v hvt) (gs_tr _ v hvt) (corr _ v hvt i b hb) As Gs hA hG fit gsat
    k c t bs hk tk hbw) as [rv [htw hci]].
  have htv := tsat_wv gt v [] _ _ _ _ hgt (np_ctel_closed_tgt i b k t hb tk)
                (fun j => sym (penv_vw gt v [] mt As hgt np_ptel_closed_tgt j)) htw.
  destruct (rm_cidx _ _ modeled (mkInd tg i) mt (btof i) k t v As (Gs ++ rv) (np_decl_target i b hb)
              tk hvm hl' hpt htv) as [h].
  have hbct := closedu_mindb_body mt i _ clt (hbt i b hb).
  have hcct := closedu_bodyb_ctor _ k _ hbct tk.
  have hbcs := closedu_mindb_body md i b cls hb.
  have hccs := closedu_bodyb_ctor b k c hbcs hk.
  have hit : closedu_ctxb (List.rev (btof i).(ind_indices)).
  { rewrite closedu_ctxb_rev. move: hbct => /andP [/andP [_ e'] _]. exact e'. }
  have his : closedu_ctxb (List.rev b.(ind_indices)).
  { rewrite closedu_ctxb_rev. move: hbcs => /andP [/andP [_ e'] _]. exact e'. }
  have hw := tsat_vw gt v [] _ _ _ _ hgt hit (penv_vw gt v [] mt As hgt np_ptel_closed_tgt) h.
  have hcw := trans (cindices_vw gt v [] mt t As (Gs ++ rv) hgt np_ptel_closed_tgt (np_ctel_closed_tgt i b k t hb tk)
              (proj2 (andb_prop _ _ hcct))) hci.
  have hw' := transpS (fun l => tsat _ _ _ _ l) hcw hw.
  have hs := idx_tr _ v hvt i b hb As Gs _ hA hG tfit tgs hw'.
  rw ea in hs.
  have hs' := tsat_wv gn v [] _ _ _ _ np_gn_ok his (fun j => sym (penv_vw gn v [] md pv np_gn_ok np_ptel_closed_src j)) hs.
  refine (transpS (fun l => tsat _ _ _ _ l) _ hs').
  apply sym. exact (cindices_vw gn v [] md c pv bs np_gn_ok np_ptel_closed_src (np_ctel_closed_src i b k c hb hk)
    (proj2 (andb_prop _ _ hccs))).
Qed.

Lemma np_ni_proj_rec : forall ind mdecl idecl, declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  idecl.(ind_projs) <> [] ->
  ∑ cdecl, (idecl.(ind_ctors) = [cdecl]) ×
    on_projections mdecl ind.(inductive_mind) ind.(inductive_ind) idecl idecl.(ind_indices) cdecl ×
    (Sort.is_propositional idecl.(ind_sort) -> forallb Sort.is_propositional (asorts cdecl.(cstr_args))).
Proof.
  intros [m i] mdecl idecl hd hm hp.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m.
  exfalso. exact (hp (no_projsb_spec md i idecl nop hb)).
Qed.

Lemma np_ni_udecl : forall mdecl, declared_minductive Σc kn mdecl -> on_udecl Σc.(universes) mdecl.(ind_universes).
Proof.
  intros mdecl hdm.
  destruct (declared_minductive_cons_inv univs retro kn (InductiveDecl md) rest kn mdecl fkn hdm)
    as [[_ e]|[hne _]]; [|now elim hne].
  injection e as <-. exact udecl.
Qed.

Lemma np_ni_idxcl : forall ind mdecl idecl,
  declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  tclosed (declared_name Σc) #|mdecl.(ind_params)| (List.rev idecl.(ind_indices)).
Proof.
  intros [m i] mdecl idecl hd hm.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m.
  exact (mvp_closedb_indices _ md i idecl clo hb).
Qed.

Lemma np_ni_closed : forall ind mdecl idecl, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn -> ind_closed (declared_name Σc) mdecl idecl.
Proof.
  intros [m i] mdecl idecl hd hm.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m.
  exact (mvp_closedb_spec _ md i idecl clo hb).
Qed.

Lemma np_ni_recarg : forall ind mdecl idecl k cdecl q dd Δd ind' u' args' s',
  declared_inductive Σc ind mdecl idecl -> ind.(inductive_mind) = kn ->
  nth_error idecl.(ind_ctors) k = Some cdecl ->
  nth_error cdecl.(cstr_args) q = Some dd -> dd.(decl_body) = None ->
  PCUICInductiveRenaming.decompose_prods dd.(decl_type) Sort.sProp = (Δd, tInd ind' u' args', s') ->
  ind'.(inductive_mind) = ind.(inductive_mind) -> u' = abstract_ind_instance mdecl.
Proof.
  intros [m i] mdecl idecl k cdecl q dd Δd ind' u' args' s' hd hm.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> hb]. cbn in hm, hb. subst m.
  intros hk hq _ hdec hm'. cbn in hm'.
  exact (hrecarg i idecl k cdecl q dd Δd ind' u' args' s' hb hk hq hdec hm').
Qed.

Lemma np_ni_var : forall φ ind mdecl idecl vr u u' v args, declared_inductive Σc ind mdecl idecl ->
  ind.(inductive_mind) = kn ->
  mdecl.(ind_variance) = Some vr ->
  consistent_instance_ext (Σc, φ) mdecl.(ind_universes) u ->
  consistent_instance_ext (Σc, φ) mdecl.(ind_universes) u' ->
  satisfies v (global_ext_constraints (Σc, φ)) ->
  irr_agree (irrelevant_positions vr) (subst_instance_valuation u v) (subst_instance_valuation u' v) ->
  pars_fit gn mdecl (subst_instance_valuation u v) args ->
  pars_fit gn mdecl (subst_instance_valuation u' v) args ->
  Box (gn.(g_ind) ind u v args ≡ gn.(g_ind) ind u' v args).
Proof.
  intros φ ind mdecl idecl vr u u' v args hd hm hvr.
  destruct (decl_new univs retro rest kn md fkn _ _ _ hd hm) as [-> _]. rewrite hnov in hvr. discriminate.
Qed.

(** ** The new np block's model and the environment step *)
Definition np_new_ind_model : new_ind_model Σc gn kn :=
  {| ni_ind := np_ni_ind; ni_sub := np_ni_sub; ni_empty := np_ni_empty; ni_noctors := np_ni_noctors;
     ni_ctor := np_ni_ctor; ni_branch := np_ni_branch; ni_closed := np_ni_closed;
     ni_udecl := np_ni_udecl; ni_small := np_ni_small; ni_single_ctors := np_ni_single_ctors;
     ni_single_args := np_ni_single_args; ni_irr := np_ni_irr; ni_proj_rec := np_ni_proj_rec;
     ni_field_prop := np_ni_field_prop; ni_rec := np_ni_rec; ni_recarg := np_ni_recarg;
     ni_idxcl := np_ni_idxcl; ni_cidx := np_ni_cidx; ni_var := np_ni_var |}.

Theorem np_env_model_cons : realized_env_model Σc gn.
Proof.
  exact (env_model_cons_ind univs retro kn md rest g0 gn fkn modeled0 np_gn_ok
    (np_step_agree g0 gt kn tg mt md caps) np_new_ind_model).
Qed.

End NiBlockNp.
End TauNiBlockNp.
End ModelNestedTauNiBlockNp.
