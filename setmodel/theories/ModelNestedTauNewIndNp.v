(* Distributed under the terms of the MIT license. *)
(** * Option (A′), layer A4 (ii) core (run 134): the τ image of a source
    body with non-uniform parameters at arbitrary fitting arguments

    The [_np] twin of [tau_sem_nil] (ModelNestedTauNewIndG.v), the
    equation behind [ni_ind]: for arguments [args] fitting the parameters
    of the source block [md] (all [md.(ind_npars) = npt + ncap] of them),
    the τ image of the compiled body at the target parameters
    [firstn npt args] and the indices [skipn npt args] (the non-uniform
    parameters [Gs] followed by the source indices) is [ind_sem] of the
    source body at [args].  It is [tau_source_realization_np] at the split
    [args = As0 ++ Gs ++ Is]; the target parameter fit and [Gs_sat] are
    read off [pars_fit] of [md] through the parameter split
    [md.(ind_params) = gsrc ++ md'.(ind_params)] and two transfer
    hypotheses (the source-to-target agreement of the parameter
    telescopes, as [params_tagree] in NewIndG).

    Additive: nothing existing is edited.  No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelTelescope.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelNestedNewInd
  ModelNestedTau ModelNestedTauCopy ModelNestedTauNewIndG ModelNestedTauSourceNp ModelNestedTauSctorsNp.

Set Default Goal Selector "!".

Module ModelNestedTauNewIndNp (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauSctorsNp.ModelNestedTauSctorsNp Z C.
Import L.
Import Tau.
Import TauCopy.
Import TauSourceNp.
Import TauSctorsNp.

Module TauNewIndNp.

(** A telescope of assumptions reads only its first [#|T|] values. *)
Lemma tsat_app_extra g w (T : context) : Forall (fun d => d.(decl_body) = None) T ->
  forall γ bs cs, #|bs| = #|T| -> tsat g w T γ (bs ++ cs) -> tsat g w T γ bs.
Proof.
  induction 1 as [|d T e _ IH]; intros γ bs cs hl h; [exact ttS|].
  destruct bs as [|a bs]; [discriminate|]. cbn in h |- *. rewrite e in h |- *. cbn in h |- *.
  destruct h as [h1 h2]. split; [exact h1|]. exact (IH _ bs cs ltac:(now injection hl) h2).
Qed.

Lemma tenv_app_extra g w (T : context) : Forall (fun d => d.(decl_body) = None) T ->
  forall γ bs cs, #|bs| = #|T| -> tenv g w T γ (bs ++ cs) = tenv g w T γ bs.
Proof.
  induction 1 as [|d T e _ IH]; intros γ bs cs hl; [reflexivity|].
  destruct bs as [|a bs]; [discriminate|]. cbn. rewrite e. cbn. exact (IH _ bs cs ltac:(now injection hl)).
Qed.

Section SemNilNp.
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

Theorem tau_sem_nil_np args : pars_fit gs md ws args ->
  tau_img g kt mt selt caps ut v (firstn mt.(ind_npars) args) i (skipn mt.(ind_npars) args) ≡ ind_sem gs md b us v args.
Proof.
  intros hf. have hl := pars_fit_len _ _ _ _ hf. rewrite hnp in hl.
  destruct hf as [_ hs]. rewrite hnp /ptel hparams List.rev_app_distr in hs.
  set As0 := firstn mt.(ind_npars) args. set R := skipn mt.(ind_npars) args.
  set Gs := firstn ncap R. set Is := skipn ncap R.
  have hA : #|As0| = mt.(ind_npars) by rewrite /As0 length_firstn; lia.
  have hG : #|Gs| = ncap by rewrite /Gs /R length_firstn length_skipn; lia.
  have eargs : firstn (mt.(ind_npars) + ncap) args = As0 ++ Gs by rewrite firstn_add.
  rewrite eargs in hs. apply tsat_app in hs. destruct hs as [h1 h2].
  have hca : context_assumptions (List.rev md'.(ind_params)) = #|As0|.
  { rewrite (ca_none _ hpn) List.length_rev hA hnpt. reflexivity. }
  rewrite hca skipn_app_len in h2.
  have hl' : #|As0| = #|List.rev md'.(ind_params)| by rewrite List.length_rev hnpt hA.
  rewrite (tenv_app_extra gs ws _ hpn junk As0 Gs hl') in h2.
  have h1' := tsat_app_extra gs ws _ hpn junk As0 Gs hl' h1.
  have bfit := fit_tr As0 hA h1'.
  have gsat := gs_tr As0 Gs hA hG h2.
  have e := tau_source_realization_np Σ g modeled wellformed heq0 kt mt selt sht declared_t φ v valid ut instt caps nopi
    As0 hA bfit gs md us ncap As0 Gs ltac:(rewrite hA hnp; reflexivity) hG i b bt hbt si ci hsort sshape ks
    Cap Cap_none Cap_length Cap_fixed cap_shape (capix_val As0) gsat Is (corr As0 Gs hA hG bfit gsat).
  have eR : R = Gs ++ Is by rewrite /Gs /Is firstn_skipn.
  have ea : args = As0 ++ Gs ++ Is by rewrite -eR /As0 /R firstn_skipn.
  rewrite eR. rewrite [in ind_sem _ _ _ _ _ args]ea. exact e.
Qed.

End SemNilNp.
End TauNewIndNp.
End ModelNestedTauNewIndNp.
