(** * Run 135 (A4): the constructor-level facts of the np source block read through τ

    In the context of [ModelNestedTauSubNp] (the [SemNilNp] context with the
    backward transfers), at parameters [As] of the target and moved
    parameters [Gs] fitting the source:
    - [np_corr_at]: the field correspondence of constructor [k];
    - [tau_small_np_ctor]: smallness of a source constructor telescope from
      smallness of the target one (the [ni_small] core);
    - [tau_ctor_bwd_np]: a source constructor telescope instance gives a
      target one with values [Gs ++ rv] whose indices are [Gs] followed by
      the source indices (the [ni_cidx] core).
    No axiom, no admitted statement. *)

From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelTelescope.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelNestedNewInd.
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauCopy ModelNestedTauSmallNp.

Module ModelNestedTauNiNp (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauSmallNp.ModelNestedTauSmallNp Z C.
Import L.
Import Tau.
Import TauCopy.
Import TauSourceNp.
Import TauSmallNp.
Set Default Goal Selector "!".

Module TauNiNp.

Section NiNp.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g) {Σ0 : global_env} (wellformed : wf Σ0) (heq0 : Σ0.(universes) = Σ.(universes))
 kt mt selt (sht : iblock_shape mt selt) (declared_t : declared_minductive Σ kt mt)
 φ v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 ut (instt : consistent_instance_ext (Σ,φ) mt.(ind_universes) ut)
 (caps : nat -> nat) (nopi : tau_nopib kt mt selt = true)
 (gs : genv) (md md' : mutual_inductive_body) (us : Instance.t) (ncap : nat) (gsrc : context)
 (hparams : md.(ind_params) = gsrc ++ md'.(ind_params))
 (hpn : Forall (fun d => d.(decl_body) = None) (List.rev md'.(ind_params)))
 (gsrc_none : Forall (fun d => d.(decl_body) = None) (List.rev gsrc))
 (hnpt : #|md'.(ind_params)| = mt.(ind_npars)) (hgl : #|gsrc| = ncap)
 (hnp : md.(ind_npars) = mt.(ind_npars) + ncap)
 (i : nat) (b bt : one_inductive_body)
 (hbt : nth_error mt.(ind_bodies) i = Some bt) (si : selt i = true) (ci : caps i = ncap)
 (hsort : Sort.is_propositional b.(ind_sort) = false)
 (sshape : forall k c, nth_error b.(ind_ctors) k = Some c ->
    Forall (fun d => d.(decl_body) = None) (List.rev c.(cstr_args)) /\
    context_assumptions c.(cstr_args) = #|c.(cstr_args)|)
 (ks : kername).
Let ws := subst_instance_valuation us v.
Let wt := subst_instance_valuation ut v.
Context (Cap : context) (Cap_none : Forall (fun d => d.(decl_body) = None) Cap) (Cap_length : #|Cap| = ncap)
 (Cap_fixed : forall q d, nth_error Cap q = Some d ->
    classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + 0) d.(decl_type) = ik_fixed)
 (cap_shape : forall k t, nth_error bt.(ind_ctors) k = Some t -> firstn ncap (List.rev t.(cstr_args)) = Cap)
 (capix_val : forall Bs k t, nth_error bt.(ind_ctors) k = Some t -> forall gv rv, #|gv| = ncap ->
    map (interp g wt (tenv g wt (skipn ncap (List.rev t.(cstr_args))) (tenv g wt Cap (penv g wt mt Bs) gv) rv))
      (firstn ncap t.(cstr_indices)) ≡ gv)
 (fit_tr : forall As0, #|As0| = mt.(ind_npars) -> tsat gs ws (ptel md') junk As0 -> pars_fit g mt wt As0)
 (gs_tr : forall As0 Gs, #|As0| = mt.(ind_npars) -> #|Gs| = ncap ->
    tsat gs ws (List.rev gsrc) (penv gs ws md' As0) Gs -> tsat g wt Cap (penv g wt mt As0) Gs)
 (corr : forall As0 Gs, #|As0| = mt.(ind_npars) -> #|Gs| = ncap -> pars_fit g mt wt As0 ->
    tsat g wt Cap (penv g wt mt As0) Gs ->
    sctors_corr_np g kt mt selt v ut caps As0 gs md us ncap As0 Gs ks Cap b.(ind_ctors) bt.(ind_ctors)).

Context (fit_bwd : forall As0, #|As0| = mt.(ind_npars) -> pars_fit g mt wt As0 -> tsat gs ws (ptel md') junk As0)
 (gs_bwd : forall As0 Gs, #|As0| = mt.(ind_npars) -> #|Gs| = ncap ->
    tsat g wt Cap (penv g wt mt As0) Gs -> tsat gs ws (List.rev gsrc) (penv gs ws md' As0) Gs)
 (bt_le : forall k t, nth_error bt.(ind_ctors) k = Some t -> ncap <= #|t.(cstr_args)|)
 (bt_shape : forall k t, nth_error bt.(ind_ctors) k = Some t -> #|Cap| <= #|t.(cstr_args)| ->
    context_assumptions t.(cstr_args) = #|t.(cstr_args)|).

Section At.
Context (As Gs : list ZFSet) (hl : #|As| = mt.(ind_npars)) (hG : #|Gs| = ncap)
 (fit : tsat gs ws (ptel md') junk As) (gsat : tsat gs ws (List.rev gsrc) (penv gs ws md' As) Gs).

Lemma np_corr_at k c t : nth_error b.(ind_ctors) k = Some c -> nth_error bt.(ind_ctors) k = Some t ->
  sfields_corr g kt mt selt v ut caps As gs us ks ncap (List.rev c.(cstr_args)) (skipn ncap (List.rev t.(cstr_args)))
     c.(cstr_indices) (skipn ncap t.(cstr_indices)) (penv gs ws md (As ++ Gs)) (tenv g wt Cap (penv g wt mt As) Gs).
Proof.
  intros fk tk.
  have h := sctors_corr_np_left g kt mt selt v ut caps As gs md us ncap As Gs ks Cap _ _ k c
    (corr As Gs hl hG (fit_tr As hl fit) (gs_tr As Gs hl hG gsat)) fk.
  rewrite tk in h. exact h.
Qed.

Lemma tau_small_np_ctor n k c t : nth_error b.(ind_ctors) k = Some c -> nth_error bt.(ind_ctors) k = Some t ->
  tsmall g wt n (ctel t) (penv g wt mt As) -> tsmall gs ws n (ctel c) (penv gs ws md (As ++ Gs)).
Proof.
  intros fk tk sm.
  have nt := proj2 (ibs_bodies _ _ sht i bt hbt) k t tk si.
  unfold ctel in sm |- *. rewrite (ctel_split ncap bt Cap cap_shape k t tk) in nt sm.
  destruct (Forall_app _ _ _ nt) as [_ nr].
  exact (tau_tsmall_np Σ g modeled wellformed heq0 kt mt selt sht declared_t φ v valid ut instt caps nopi As hl
           (fit_tr As hl fit) gs us ks ncap Cap Cap_none Cap_length Gs (gs_tr As Gs hl hG gsat) n _ _ _ _ _
           (proj1 (sshape k c fk)) nr (np_corr_at k c t fk tk) sm).
Qed.

Lemma tau_ctor_bwd_np k c t bs : nth_error b.(ind_ctors) k = Some c -> nth_error bt.(ind_ctors) k = Some t ->
  tsat gs ws (ctel c) (penv gs ws md (As ++ Gs)) bs ->
  exS (list ZFSet) (fun rv => tsat g wt (ctel t) (penv g wt mt As) (Gs ++ rv) ∧
    cindices g wt mt t As (Gs ++ rv) ≡ Gs ++ cindices gs ws md c (As ++ Gs) bs).
Proof.
  intros fk tk st.
  have nt := proj2 (ibs_bodies _ _ sht i bt hbt) k t tk si.
  rewrite (ctel_split ncap bt Cap cap_shape k t tk) in nt.
  destruct (Forall_app _ _ _ nt) as [_ nr].
  destruct (tau_tsat_bwd_np Σ g modeled wellformed heq0 kt mt selt sht declared_t φ v valid ut instt caps nopi As hl
           (fit_tr As hl fit) gs us ks ncap Cap Cap_none Cap_length Gs hG (gs_tr As Gs hl hG gsat) _ _ _ _ _ bs
           (proj1 (sshape k c fk)) nr (np_corr_at k c t fk tk) st) as [rv [sv hi]].
  exists rv. split.
  - unfold ctel. rewrite (ctel_split ncap bt Cap cap_shape k t tk). exact sv.
  - exact (trans (cindices_split g mt v ut As ncap bt Cap Cap_none Cap_length cap_shape (capix_val As) k t Gs rv tk hG)
                 (fequal (fun l => Gs ++ l) (sym hi))).
Qed.
End At.
End NiNp.

End TauNiNp.
End ModelNestedTauNiNp.
