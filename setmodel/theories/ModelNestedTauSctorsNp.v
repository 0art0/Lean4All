(* Distributed under the terms of the MIT license. *)
(** * Option (A′), layer A4 (i) (run 134): the constructor correspondence
    of a source body with non-uniform parameters, read off the one of the
    transformed block [md′]

    [tau_source_realization_np] (ModelNestedTauSourceNp.v) needs
    [sctors_corr_np] between the constructors of a body of the source
    block [md] (read at the parameters [As0 ++ Gs]) and those of the
    compiled body.  The compile works on [md′ = mvp_np_md md], whose
    constructors are [mvp_np_ctor gs c]: the non-uniform parameters [gs]
    become the first fields and the first result indices.  The old
    correspondence [sctors_corr] (as given by [tau_sctors_corr] for any
    source block, here [md′] at the parameters [As0]) therefore starts with
    [ncap] fixed fields on both sides; [sctors_corr_np_of_np_md] drops them
    at the values [Gs] and drops the matching leading indices.

    - [sfields_corr_prefix]: an all-fixed common prefix of fields is
      consumed at given values;
    - [sfields_corr_ixs]: equal-length leading index prefixes are dropped;
    - [penv_np_split]: the parameter environment of [md] at [As0 ++ Gs] is
      the one of [md′] at [As0] extended by [gs] at [Gs];
    - [sctors_corr_np_of]: the reduction for any constructor list;
    - [sctors_corr_np_of_np_md]: the instance at a body of [mvp_np_md md].

    Additive: nothing existing is edited.  No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICInductiveRenaming.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive ModelTelescope.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelNestedNewInd
  ModelNestedTau ModelNestedTauCopy ModelNestedTauNewIndG ModelNestedTauSourceNp.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpNonUniform.

Set Default Goal Selector "!".

Module ModelNestedTauSctorsNp (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauSourceNp.ModelNestedTauSourceNp Z C.
Import L.
Import Tau.
Import TauCopy.
Import TauSourceNp.

Module TauSctorsNp.

Section Prefix.
Context {cf : checker_flags} (g gs : genv) (kt : kername) (mt : mutual_inductive_body) (selt : nat -> bool)
  (v : valuation) (ut : Instance.t) (caps : nat -> nat) (Bs : list ZFSet) (us : Instance.t) (ks : kername).
Let wt := subst_instance_valuation ut v.
Let ws := subst_instance_valuation us v.

Lemma sfields_corr_prefix (U1 : context) : Forall (fun d => d.(decl_body) = None) U1 ->
  forall (T1 : context) q T2 U2 ixs ixt Es Et vs,
  Forall (fun d => d.(decl_body) = None) T1 -> #|T1| = #|U1| ->
  (forall q' d, nth_error U1 q' = Some d ->
     classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q' + q) d.(decl_type) = ik_fixed) ->
  #|vs| = #|U1| -> tsat g wt U1 Et vs ->
  sfields_corr g kt mt selt v ut caps Bs gs us ks q (T1 ++ T2) (U1 ++ U2) ixs ixt Es Et ->
  sfields_corr g kt mt selt v ut caps Bs gs us ks (#|U1| + q) T2 U2 ixs ixt (tenv gs ws T1 Es vs) (tenv g wt U1 Et vs).
Proof.
  induction 1 as [|d U1 body _ IH]; intros T1 q T2 U2 ixs ixt Es Et vs hT hl hfix hvs hsat h.
  - destruct T1; [|discriminate]. exact h.
  - destruct T1 as [|s T1]; [discriminate|]. destruct vs as [|a vs]; [discriminate|].
    have bs := Forall_inv hT. have hT' := Forall_inv_tail hT.
    cbn in h. destruct h as [_ h].
    cbn in hsat. rewrite body in hsat. cbn in hsat. destruct hsat as [ha hsat].
    have e0 := hfix 0 d eq_refl. cbn in e0.
    have h' := h a a ltac:(unfold sfield_link; rewrite e0; split; [reflexivity|exact ha]).
    cbn [tenv]. rewrite body bs. cbn [hd tl length].
    replace (S #|U1| + q) with (#|U1| + S q) by lia.
    apply (IH T1 (S q) T2 U2 ixs ixt (scons a Es) (scons a Et) vs hT'); [now injection hl| |now injection hvs|exact hsat|exact h'].
    intros q' d' e. rewrite Nat.add_succ_r. exact (hfix (S q') d' e).
Qed.

Lemma sfields_corr_ixs (Ts : context) : forall Tt q l1 l2 r1 r2 Es Et, #|l1| = #|r1| ->
  sfields_corr g kt mt selt v ut caps Bs gs us ks q Ts Tt (l1 ++ l2) (r1 ++ r2) Es Et ->
  sfields_corr g kt mt selt v ut caps Bs gs us ks q Ts Tt l2 r2 Es Et.
Proof.
  induction Ts as [|s Ts IH]; intros [|t Tt] q l1 l2 r1 r2 Es Et hl h; cbn in h |- *; try (destruct h; fail).
  - rewrite !map_app in h.
    have hl' : #|map (interp gs ws Es) l1| = #|map (interp g wt Et) r1| by rewrite !length_map.
    destruct (app_eqS_split _ _ _ _ hl' h) as [_ h2]. exact h2.
  - destruct h as [h1 h2]. split; [exact h1|].
    intros a a' hk. exact (IH Tt (S q) l1 l2 r1 r2 _ _ hl (h2 a a' hk)).
Qed.

End Prefix.

(** The parameter environment of the source block at [As0 ++ Gs]. *)
Lemma penv_np_split g w (md md' : mutual_inductive_body) (gsrc : context) As0 Gs :
  md.(ind_params) = gsrc ++ md'.(ind_params) ->
  Forall (fun d => d.(decl_body) = None) (List.rev md'.(ind_params)) -> #|As0| = #|md'.(ind_params)| ->
  penv g w md (As0 ++ Gs) = tenv g w (List.rev gsrc) (penv g w md' As0) Gs.
Proof.
  intros hp hn hA. unfold penv, ptel. rewrite hp List.rev_app_distr.
  rewrite (tenv_app_none g w _ hn). rewrite List.length_rev -hA firstn_app_len skipn_app_len. reflexivity.
Qed.

Section Reduce.
Context {cf : checker_flags} (g gs : genv) (kt : kername) (mt : mutual_inductive_body) (selt : nat -> bool)
  (v : valuation) (ut : Instance.t) (caps : nat -> nat) (Bs : list ZFSet) (us : Instance.t) (ks : kername)
  (md md' : mutual_inductive_body) (ncap : nat) (As0 Gs : list ZFSet) (gsrc Cap : context).
Let wt := subst_instance_valuation ut v.
Let ws := subst_instance_valuation us v.
Let Et0 := penv g wt mt Bs.
Context (hparams : md.(ind_params) = gsrc ++ md'.(ind_params))
  (hpn : Forall (fun d => d.(decl_body) = None) (List.rev md'.(ind_params))) (hAs : #|As0| = #|md'.(ind_params)|)
  (gsrc_none : Forall (fun d => d.(decl_body) = None) (List.rev gsrc)) (gsrc_length : #|gsrc| = ncap)
  (gsrc_ca : context_assumptions gsrc = ncap) (Gs_length : #|Gs| = ncap)
  (Cap_none : Forall (fun d => d.(decl_body) = None) Cap) (Cap_length : #|Cap| = ncap)
  (Cap_fixed : forall q d, nth_error Cap q = Some d ->
    classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + 0) d.(decl_type) = ik_fixed)
  (Gs_sat : tsat g wt Cap Et0 Gs).

Lemma sctors_corr_np_of (Cs Ct : list constructor_body) :
  Forall (fun t => firstn ncap (List.rev t.(cstr_args)) = Cap /\ ncap <= #|t.(cstr_indices)|) Ct ->
  sctors_corr g kt mt selt v ut caps Bs gs md' us As0 ks (map (mvp_np_ctor gsrc) Cs) Ct ->
  sctors_corr_np g kt mt selt v ut caps Bs gs md us ncap As0 Gs ks Cap Cs Ct.
Proof.
  revert Ct. induction Cs as [|c Cs IH]; intros [|t Ct] hCt h; cbn in h |- *; try (destruct h; fail); [exact ttS|].
  destruct (Forall_inv hCt) as [hcap hix]. have hCt' := Forall_inv_tail hCt.
  destruct h as [h1 h2]. split; [|exact (IH Ct hCt' h2)].
  cbn in h1. rewrite List.rev_app_distr in h1.
  rewrite -{1}(firstn_skipn ncap (List.rev t.(cstr_args))) hcap in h1.
  have hp := sfields_corr_prefix g gs kt mt selt v ut caps Bs us ks Cap Cap_none (List.rev gsrc) 0 _ _ _ _ _ _ Gs
    gsrc_none ltac:(now rewrite List.length_rev gsrc_length Cap_length) Cap_fixed
    ltac:(now rewrite Gs_length Cap_length) Gs_sat h1.
  rewrite Cap_length Nat.add_0_r in hp.
  rewrite -(penv_np_split gs ws md md' gsrc As0 Gs hparams hpn hAs) in hp.
  rewrite -{1}(firstn_skipn ncap t.(cstr_indices)) in hp.
  refine (sfields_corr_ixs g gs kt mt selt v ut caps Bs us ks _ _ _ _ _ _ _ _ _ _ hp).
  rewrite to_extended_list_k_length gsrc_ca. rewrite length_firstn. lia.
Qed.

End Reduce.

Lemma ca_none (Γ : context) : Forall (fun d => d.(decl_body) = None) Γ -> context_assumptions Γ = #|Γ|.
Proof. induction 1 as [|d Γ e _ IH]; [reflexivity|]. cbn. rewrite e. cbn. now rewrite IH. Qed.

(** The instance at a body of [md′ = mvp_np_md md]. *)
Lemma sctors_corr_np_of_np_md {cf : checker_flags} (g gs : genv) (kt : kername) (mt : mutual_inductive_body) (selt : nat -> bool)
  (v : valuation) (ut : Instance.t) (caps : nat -> nat) (Bs : list ZFSet) (us : Instance.t) (ks : kername)
  (md : mutual_inductive_body) (As0 Gs : list ZFSet) (Cap : context) (i : nat) (b : one_inductive_body) (Ct : list constructor_body) :
  mvp_np_okb md = true ->
  nth_error md.(ind_bodies) i = Some b ->
  #|As0| = #|(mvp_np_md md).(ind_params)| -> #|Gs| = mvp_np_k md ->
  Forall (fun d => d.(decl_body) = None) Cap -> #|Cap| = mvp_np_k md ->
  (forall q d, nth_error Cap q = Some d ->
    classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + 0) d.(decl_type) = ik_fixed) ->
  tsat g (subst_instance_valuation ut v) Cap (penv g (subst_instance_valuation ut v) mt Bs) Gs ->
  Forall (fun t => firstn (mvp_np_k md) (List.rev t.(cstr_args)) = Cap /\ mvp_np_k md <= #|t.(cstr_indices)|) Ct ->
  (forall b', nth_error (mvp_np_md md).(ind_bodies) i = Some b' ->
     sctors_corr g kt mt selt v ut caps Bs gs (mvp_np_md md) us As0 ks b'.(ind_ctors) Ct) ->
  sctors_corr_np g kt mt selt v ut caps Bs gs md us (mvp_np_k md) As0 Gs ks Cap b.(ind_ctors) Ct.
Proof.
  intros hok hb hA hG cn cl cf' gsat hCt hcorr.
  have hb' : nth_error (mvp_np_md md).(ind_bodies) i = Some (mvp_np_body (mvp_np_gs md) b).
  { rewrite (mvp_np_md_bodies md hok) nth_error_map hb. reflexivity. }
  have hc := hcorr _ hb'. cbn in hc.
  have hpa : forallb is_assumption md.(ind_params) by move: (proj1 (mvp_np_okb_spec md) hok) => [_ [_ h]].
  have hnone : forall Γ : context, forallb is_assumption Γ -> Forall (fun d => d.(decl_body) = None) Γ.
  { intros Γ h. apply Forall_forall. intros d hd. move: (proj1 (forallb_forall _ _) h d hd).
    rewrite /is_assumption. by case: decl_body. }
  have hsplit : md.(ind_params) = mvp_np_gs md ++ (mvp_np_md md).(ind_params).
  { rewrite (mvp_np_md_params md hok). symmetry. exact (mvp_np_params_split md). }
  have hall : Forall (fun d => d.(decl_body) = None) md.(ind_params) := hnone _ hpa.
  rewrite hsplit in hall. apply Forall_app in hall. destruct hall as [hgs hps].
  have hgl := mvp_np_gs_length md hok.
  refine (sctors_corr_np_of g gs kt mt selt v ut caps Bs us ks md (mvp_np_md md) (mvp_np_k md) As0 Gs (mvp_np_gs md) Cap
    hsplit (Forall_rev hps) hA (Forall_rev hgs) hgl _ hG cn cl cf' gsat b.(ind_ctors) Ct hCt hc).
  rewrite -hgl. exact (ca_none _ hgs).
Qed.

End TauSctorsNp.
End ModelNestedTauSctorsNp.
