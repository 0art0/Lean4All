(** * Run 135 (A4): the fields of a non-uniform source constructor read through τ

    The [Fields] section of [ModelNestedTauNewIndG] ([tau_tsmall],
    [tau_tsat_bwd]) is stated inside the large context of the uniform
    block.  Here the same two lemmas are proved in the generic context of a
    selected target block [mt] (any selection [selt], any instance [ut]),
    and composed with the capture telescope [Cap] of the non-uniform
    compilation: the target constructor telescope is [Cap ++ rest], the
    moved parameters [Gs] fill [Cap], and the source fields correspond to
    [rest] read at [tenv Cap Et0 Gs] from the field position [ncap] on.
    - [tsmall_app_none], [tsat_app_none]: a telescope [Cap ++ R] at values
      [Gs] of [Cap];
    - [tau_rec_field_g], [tau_rec_preimage_g]: the recursive fields;
    - [tau_tsmall_g], [tau_tsat_bwd_g]: the generic Fields lemmas;
    - [tau_tsmall_np], [tau_tsat_bwd_np]: past the capture telescope.
    No axiom, no admitted statement. *)

From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityDefault.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelInterp ModelTelescope ModelInductive ModelSound ModelGlobal.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelNestedNewInd.
From MetaRocq.SetModel Require Import ModelNestedTau ModelNestedTauCopy ModelNestedTauSource ModelNestedTauGenvNp.

Module ModelNestedTauSmallNp (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauGenvNp.ModelNestedTauGenvNp Z C.
Import L.
Import Tau.
Import TauCopy.
Import TauSource.
Set Default Goal Selector "!".

Module TauSmallNp.

Lemma tsmall_app_none g w n (Cap R : context) : Forall (fun d => d.(decl_body) = None) Cap ->
  forall γ Gs, tsmall g w n (Cap ++ R) γ -> tsat g w Cap γ Gs -> tsmall g w n R (tenv g w Cap γ Gs).
Proof.
  intros hn. induction hn as [|d Cap bd hn IH]; intros γ Gs sm st; [exact sm|].
  cbn in sm, st |- *. rw bd in sm. rw bd in st. rw bd. cbn in sm, st |- *.
  destruct st as [s1 s2]. destruct sm as [_ sm2]. exact (IH _ _ (sm2 _ s1) s2).
Qed.

Lemma tsat_app_none g w (Cap R : context) : Forall (fun d => d.(decl_body) = None) Cap ->
  forall γ Gs bs, #|Gs| = #|Cap| -> tsat g w Cap γ Gs -> tsat g w R (tenv g w Cap γ Gs) bs ->
  tsat g w (Cap ++ R) γ (Gs ++ bs).
Proof.
  intros hn. induction hn as [|d Cap bd hn IH]; intros γ Gs bs hl st sr.
  - destruct Gs; [exact sr|discriminate].
  - destruct Gs as [|a Gs]; [discriminate|]. cbn in hl, st, sr |- *. rw bd in st. rw bd in sr. rw bd. cbn in st, sr |- *.
    destruct st as [s1 s2]. split; [exact s1|]. exact (IH _ _ _ (eq_add_S _ _ hl) s2 sr).
Qed.

Section Fields.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g)
 {Σ0 : global_env} (wellformed : wf Σ0) (heq0 : Σ0.(universes) = Σ.(universes))
 kt mt selt (sht : iblock_shape mt selt) (declared_t : declared_minductive Σ kt mt)
 φ v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 ut (instt : consistent_instance_ext (Σ,φ) mt.(ind_universes) ut)
 (caps : nat -> nat) (nopi : tau_nopib kt mt selt = true)
 (Bs : list ZFSet) (Bs_length : #|Bs| = mt.(ind_npars))
 (Bs_fit : pars_fit g mt (subst_instance_valuation ut v) Bs)
 (gs : genv) (us : Instance.t) (ks : kername).
Let wt := subst_instance_valuation ut v.
Let ws := subst_instance_valuation us v.

Lemma tau_rec_field_g q Et j it t : (forall i, Et (q + i) ≡ penv g wt mt Bs i) ->
  classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) q t = ik_rec j it ->
  interp g wt Et t ≡ iblock_original g kt j ut v Bs (map (interp g wt Et) it).
Proof.
  intros hEt cl. destruct (classify_irec_spec _ _ _ _ _ _ _ _ cl) as [et _]. rw et.
  exact (iblock_rec_interp Σ g modeled kt mt selt sht φ ut instt v Et Bs q j it Bs_length hEt).
Qed.

Lemma tau_rec_preimage_g j Is a' : selt j = true -> a' ∈ tau_img g kt mt selt caps ut v Bs j Is ->
  exS ZFSet (fun a => a ∈ iblock_original g kt j ut v Bs Is ∧ tau_rel g kt mt selt caps ut v Bs (j, (Is, (a, a')))).
Proof.
  intros sj ha'.
  destruct (fstS (tau_img_spec Σ g modeled kt mt selt sht declared_t φ ut instt v valid caps nopi wellformed heq0
                    Bs Is j a' Bs_length sj) ha') as [a [_ r]].
  exists a. split; [|exact r].
  pose proof (lp := tau_domain g kt mt selt caps ut v Bs _ r). cbn in lp.
  exact (sndS (iblock_fixed_point Σ g modeled kt mt selt sht declared_t φ ut instt v valid Bs Is j a Bs_length Bs_fit sj) lp).
Qed.

Lemma tau_tsmall_g n : forall Ts Tt ixs ixt q Es Et,
  Forall (fun d => d.(decl_body) = None) Ts -> Forall (fun d => d.(decl_body) = None) Tt ->
  (forall i, Et (q + i) ≡ penv g wt mt Bs i) ->
  sfields_corr g kt mt selt v ut caps Bs gs us ks q Ts Tt ixs ixt Es Et ->
  tsmall g wt n Tt Et -> tsmall gs ws n Ts Es.
Proof.
  intros Ts. induction Ts as [|d Ts IH]; intros [|e Tt] ixs ixt q Es Et ns nt hEt corr sm; cbn in corr;
    try (destruct corr; fail).
  - constructor.
  - inversion ns as [|? ? bd ns']; subst. inversion nt as [|? ? be nt']; subst.
    destruct corr as [fc rest']. cbn in sm |- *. rw be in sm. rw bd. cbn in sm |- *. destruct sm as [s1 s2].
    destruct fc as [fc _]. unfold sfield_sem in fc.
    destruct (classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) q e.(decl_type))
      as [j it|? ? ? ? ? ?|] eqn:cl; [|destruct fc|].
    + pose proof (eo := tau_rec_field_g q Et j it _ hEt cl).
      destruct (classify_irec_spec _ _ _ _ _ _ _ _ cl) as [_ sj].
      split.
      * refine (transpS (fun X => X ∈ 𝕍 n) (sym fc) _).
        exact (tau_img_small_at Σ g modeled kt mt selt sht declared_t φ ut instt v valid caps nopi wellformed heq0
                 n Bs _ j Bs_length sj Bs_fit (transpS (fun X => X ∈ 𝕍 n) eo s1)).
      * intros a' ha'.
        destruct (tau_rec_preimage_g j _ a' sj (transpS (fun X => a' ∈ X) fc ha')) as [a [ha r]].
        refine (IH Tt ixs ixt (S q) _ _ ns' nt' _ (rest' a a' _) (s2 a (transpS (fun X => a ∈ X) (sym eo) ha))).
        -- intros i. exact (hEt i).
        -- unfold sfield_link. rw cl. constructor.
    + split; [exact (transpS (fun X => X ∈ 𝕍 n) (sym fc) s1)|].
      intros a' ha'. pose proof (ha := transpS (fun X => a' ∈ X) fc ha').
      refine (IH Tt ixs ixt (S q) _ _ ns' nt' _ (rest' a' a' _) (s2 a' ha)).
      * intros i. exact (hEt i).
      * unfold sfield_link. rw cl. split; [reflexivity|exact ha].
Qed.

Lemma tau_tsat_bwd_g : forall Ts Tt ixs ixt q Es Et bs,
  Forall (fun d => d.(decl_body) = None) Ts -> Forall (fun d => d.(decl_body) = None) Tt ->
  (forall i, Et (q + i) ≡ penv g wt mt Bs i) ->
  sfields_corr g kt mt selt v ut caps Bs gs us ks q Ts Tt ixs ixt Es Et ->
  tsat gs ws Ts Es bs ->
  exS (list ZFSet) (fun values => tsat g wt Tt Et values ∧
    map (interp gs ws (tenv gs ws Ts Es bs)) ixs ≡ map (interp g wt (tenv g wt Tt Et values)) ixt).
Proof.
  intros Ts. induction Ts as [|d Ts IH]; intros [|e Tt] ixs ixt q Es Et bs ns nt hEt corr sat; cbn in corr;
    try (destruct corr; fail).
  - exists []. split; [constructor|exact corr].
  - inversion ns as [|? ? bd ns']; subst. inversion nt as [|? ? be nt']; subst.
    destruct corr as [fc rest']. cbn in sat. rw bd in sat. cbn in sat. destruct sat as [s1 s2].
    assert (ex : exS ZFSet (fun a => a ∈ interp g wt Et e.(decl_type) ∧ sfield_link g kt mt selt v ut q Et e.(decl_type) a (hd ∅ bs))).
    { destruct fc as [fc _]. unfold sfield_sem in fc. unfold sfield_link.
      destruct (classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) q e.(decl_type))
        as [j it|? ? ? ? ? ?|] eqn:cl; [|destruct fc|].
      - pose proof (eo := tau_rec_field_g q Et j it _ hEt cl).
        destruct (classify_irec_spec _ _ _ _ _ _ _ _ cl) as [_ sj].
        destruct (tau_rec_preimage_g j _ _ sj (transpS (fun X => hd ∅ bs ∈ X) fc s1)) as [a [ha r]].
        exists a. split; [exact (transpS (fun X => a ∈ X) (sym eo) ha)|constructor].
      - pose proof (ha := transpS (fun X => hd ∅ bs ∈ X) fc s1).
        exists (hd ∅ bs). split; [exact ha|split; [reflexivity|exact ha]]. }
    destruct ex as [a [ha lk]].
    destruct (IH Tt ixs ixt (S q) _ _ (tl bs) ns' nt' (fun i => hEt i) (rest' a (hd ∅ bs) lk) s2) as [values [st hi]].
    exists (a :: values). cbn. rw bd be. cbn. split; [split; [exact ha|exact st]|exact hi].
Qed.

(** Past the capture telescope. *)
Context (ncap : nat) (Cap : context) (Cap_none : Forall (fun d => d.(decl_body) = None) Cap)
 (Cap_length : #|Cap| = ncap) (Gs : list ZFSet) (Gs_length : #|Gs| = ncap)
 (Gs_sat : tsat g wt Cap (penv g wt mt Bs) Gs).
Let Et0 := penv g wt mt Bs.

Lemma cap_shift i : tenv g wt Cap Et0 Gs (ncap + i) ≡ Et0 i.
Proof.
  have e := tenv_shift g wt Cap Et0 Gs i. rewrite Cap_length in e. exact e.
Qed.

Lemma tau_tsmall_np n Ts R ixs ixt Es :
  Forall (fun d => d.(decl_body) = None) Ts -> Forall (fun d => d.(decl_body) = None) R ->
  sfields_corr g kt mt selt v ut caps Bs gs us ks ncap Ts R ixs ixt Es (tenv g wt Cap Et0 Gs) ->
  tsmall g wt n (Cap ++ R) Et0 -> tsmall gs ws n Ts Es.
Proof.
  intros ns nr corr sm.
  exact (tau_tsmall_g n Ts R ixs ixt ncap Es _ ns nr cap_shift corr (tsmall_app_none g wt n Cap R Cap_none Et0 Gs sm Gs_sat)).
Qed.

Lemma tau_tsat_bwd_np Ts R ixs ixt Es bs :
  Forall (fun d => d.(decl_body) = None) Ts -> Forall (fun d => d.(decl_body) = None) R ->
  sfields_corr g kt mt selt v ut caps Bs gs us ks ncap Ts R ixs ixt Es (tenv g wt Cap Et0 Gs) ->
  tsat gs ws Ts Es bs ->
  exS (list ZFSet) (fun values => tsat g wt (Cap ++ R) Et0 (Gs ++ values) ∧
    map (interp gs ws (tenv gs ws Ts Es bs)) ixs ≡ map (interp g wt (tenv g wt R (tenv g wt Cap Et0 Gs) values)) ixt).
Proof.
  intros ns nr corr st.
  destruct (tau_tsat_bwd_g Ts R ixs ixt ncap Es _ bs ns nr cap_shift corr st) as [values [sv hi]].
  exists values. split; [|exact hi].
  exact (tsat_app_none g wt Cap R Cap_none Et0 Gs values ltac:(lia) Gs_sat sv).
Qed.
End Fields.

End TauSmallNp.
End ModelNestedTauSmallNp.
