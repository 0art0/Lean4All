(* Distributed under the terms of the MIT license. *)
(** * Option (A′), layer A4 (run 135): the [ni_sub] core of the [_np]
    source realization

    An element [x] of the τ image of the compiled body at the target
    parameters [As] and the indices [Is] comes from an element [x'] of the
    target family at [As ++ Is].  If the target is sub-modeled ([hsub]: the
    target parameters fit and [x'] is in [ind_sem] of [bt]), then [Is]
    starts with the moved parameters [Gs] (at least [ncap] indices,
    [ncap_le_of_fits]), [Gs] fits the captures ([cap_fit_of_mem]), and with
    the backward parameter transfers ([fit_bwd], [gs_bwd]) the source
    arguments [As ++ Is] fit the source parameters ([pars_fit_np_join]);
    then [tau_sem_nil_np] puts [x] in [ind_sem] of the source body:
    [tau_sub_np].
    Additive: nothing existing is edited.  No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelTelescope.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelNestedNewInd
  ModelNestedTau ModelNestedTauCopy ModelNestedTauNewIndG ModelNestedTauSourceNp ModelNestedTauSctorsNp
  ModelNestedTauNewIndNp ModelNestedTauCapNp ModelNestedTauGsFitNp.

Set Default Goal Selector "!".

Module ModelNestedTauSubNp (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauGsFitNp.ModelNestedTauGsFitNp Z C.
Import L.
Import Tau.
Import TauCopy.
Import TauSourceNp.
Import TauSctorsNp.
Import TauNewIndNp.
Import TauGsFitNp.

Module TauSubNp.

(** Extending the values of a telescope of assumptions. *)
Lemma tsat_app_extra_r g w (T : context) : Forall (fun d => d.(decl_body) = None) T ->
  forall γ bs cs, #|bs| = #|T| -> tsat g w T γ bs -> tsat g w T γ (bs ++ cs).
Proof.
  induction 1 as [|d T e _ IH]; intros γ bs cs hl h; [exact ttS|].
  destruct bs as [|a bs]; [discriminate|]. cbn in h |- *. rewrite e in h |- *. cbn in h |- *.
  destruct h as [h1 h2]. split; [exact h1|]. exact (IH _ bs cs ltac:(now injection hl) h2).
Qed.

(** The source parameters from the target ones and the moved ones. *)
Lemma pars_fit_np_join gs ws (md md' : mutual_inductive_body) (gsrc : context) ncap
  (hparams : md.(ind_params) = gsrc ++ md'.(ind_params))
  (hpn : Forall (fun d => d.(decl_body) = None) (List.rev md'.(ind_params)))
  (hnp : md.(ind_npars) = #|md'.(ind_params)| + ncap) (As0 Gs Is : list ZFSet) :
  #|As0| = #|md'.(ind_params)| -> #|Gs| = ncap ->
  tsat gs ws (ptel md') junk As0 -> tsat gs ws (List.rev gsrc) (penv gs ws md' As0) Gs ->
  pars_fit gs md ws (As0 ++ Gs ++ Is).
Proof.
  intros hA hG h1 h2. split.
  - rewrite hnp !length_app hA hG. have -> : (#|ind_params md'| + ncap <=? #|ind_params md'| + (ncap + #|Is|)) = true by apply Nat.leb_le; lia.
    exact ttS.
  - rewrite hnp /ptel hparams List.rev_app_distr.
    have e : firstn (#|md'.(ind_params)| + ncap) (As0 ++ Gs ++ Is) = As0 ++ Gs.
    { rewrite app_assoc firstn_app length_app hA hG Nat.sub_diag firstn_O app_nil_r. apply firstn_all2. rewrite length_app. lia. }
    rewrite e. apply tsat_app. split.
    + refine (tsat_app_extra_r gs ws _ hpn junk As0 Gs ltac:(rewrite List.length_rev; exact hA) h1).
    + have hca : context_assumptions (List.rev md'.(ind_params)) = #|As0|.
      { rewrite (ca_none _ hpn) List.length_rev hA. reflexivity. }
      rewrite hca skipn_app_len.
      rewrite (tenv_app_extra gs ws _ hpn junk As0 Gs ltac:(rewrite List.length_rev; exact hA)). exact h2.
Qed.

(** A constructor value of the target at [iv] has at least [ncap] indices. *)
Lemma ncap_le_of_fits g w mt bt (Cap : context) ncap pv iv k bs
  (Cap_none : Forall (fun d => d.(decl_body) = None) Cap) (Cap_length : #|Cap| = ncap)
  (capix_val : forall k t, nth_error bt.(ind_ctors) k = Some t -> forall gv rv, #|gv| = ncap ->
    map (interp g w (tenv g w (skipn ncap (List.rev t.(cstr_args))) (tenv g w Cap (penv g w mt pv) gv) rv))
      (firstn ncap t.(cstr_indices)) ≡ gv)
  (sshape : forall k t, nth_error bt.(ind_ctors) k = Some t -> #|Cap| <= #|t.(cstr_args)| ->
    context_assumptions t.(cstr_args) = #|t.(cstr_args)|)
  (hle : forall k t, nth_error bt.(ind_ctors) k = Some t -> ncap <= #|t.(cstr_args)|) :
  ctor_fits g w mt bt pv iv k bs -> ncap <= #|iv|.
Proof.
  intros hfit. destruct (le_dec ncap #|iv|) as [hok|hko]; [exact hok|].
  refine (match (_ : FalseS) with end). revert hfit.
  rewrite /ctor_fits. destruct (nth_error (ind_ctors bt) k) as [t|] eqn:ht; [|intros []].
  intros [hbs [_ hidx]].
  have hl := eqS_nat_eq _ _ hbs. rewrite (sshape _ _ ht ltac:(rewrite Cap_length; exact (hle _ _ ht))) in hl.
  have hn := hle _ _ ht.
  have hgv : #|firstn ncap bs| = ncap by rewrite length_firstn hl; lia.
  have hc := capix_val _ _ ht (firstn ncap bs) (skipn ncap bs) hgv.
  have e1 := eqS_nat_eq _ _ (fequal (@List.length ZFSet) hc). rewrite length_map length_firstn hgv in e1.
  have e2 := eqS_nat_eq _ _ (fequal (@List.length ZFSet) hidx). rewrite /cindices length_map in e2.
  destruct (hko ltac:(lia)).
Qed.

Section SubNp.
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

(** The [ni_sub] core. *)
Theorem tau_sub_np As Is x : #|As| = mt.(ind_npars) ->
  (forall x', x' ∈ g.(g_ind) (mkInd kt i) ut v (As ++ Is) -> pars_fit g mt wt As ∧ x' ∈ ind_sem g mt bt ut v (As ++ Is)) ->
  x ∈ tau_img g kt mt selt caps ut v As i Is ->
  pars_fit gs md ws (As ++ Is) ∧ x ∈ ind_sem gs md b us v (As ++ Is).
Proof.
  intros hA hsub hx.
  have hx0 := hx. unfold tau_img in hx0. rw hbt in hx0. apply ZFincomp in hx0.
  destruct (sndS hx0) as [x' [hx' _]].
  destruct (hsub x' hx') as [hpf hmem].
  destruct (ind_sem_elim g mt bt ut v As Is x' hA hmem) as [k [bs [_ hf]]].
  have hle := ncap_le_of_fits g wt mt bt Cap ncap As Is k bs Cap_none Cap_length (capix_val As) bt_shape bt_le hf.
  set Gs := firstn ncap Is. set Is' := skipn ncap Is.
  have hG : #|Gs| = ncap by rewrite /Gs length_firstn; lia.
  have eI : Is = Gs ++ Is' by rewrite /Gs /Is' firstn_skipn.
  rw eI in hmem.
  have gsat := cap_fit_of_mem g mt bt ut v Cap ncap As Gs Is' x' Cap_none Cap_length hG hA cap_shape (capix_val As)
    bt_shape bt_le hmem.
  have hfit := pars_fit_np_join gs ws md md' gsrc ncap hparams hpn ltac:(rewrite hnp hnpt; reflexivity) As Gs Is'
      ltac:(rewrite hA hnpt; reflexivity) hG (fit_bwd As hA hpf) (gs_bwd As Gs hA hG gsat).
  rw -eI in hfit.
  split; [exact hfit|].
  have e := tau_sem_nil_np Σ g modeled wellformed heq0 kt mt selt sht declared_t φ v valid ut instt caps nopi
    gs md md' us ncap gsrc hparams hpn hnpt hgl hnp i b bt hbt si ci hsort sshape ks
    Cap Cap_none Cap_length Cap_fixed cap_shape capix_val fit_tr gs_tr corr (As ++ Is) hfit.
  have e1 : firstn mt.(ind_npars) (As ++ Is) = As by rewrite -hA firstn_app_len.
  have e2 : skipn mt.(ind_npars) (As ++ Is) = Is by rewrite -hA skipn_app_len.
  rw e1 e2 in e. exact (transpS (fun X => x ∈ X) e hx).
Qed.

End SubNp.
End TauSubNp.
End ModelNestedTauSubNp.
