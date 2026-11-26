(* Distributed under the terms of the MIT license. *)
(** * Option (A′), layer A4 (iii) (run 135): the τ step for a non-uniform block

    [nested_tau_step_at] reads the constructors and branches of the source
    block [kn] through those of the target [tg].  For the np compile the
    target constructors carry the moved parameters [Gs] as leading fields
    ([mt.(ind_npars) = md.(ind_npars) - ncap]), so [ctor_sem mt] and
    [ctor_sem md] differ (the encoded field list of the target starts with
    [Gs]).  [nested_tau_step_at_np] keeps the τ reading of the inductive
    types and reads the constructors and branches of [kn] from the source
    block itself, as [block_base] does: [ni_ctor] is then definitional and
    [ni_branch] holds for any interpretation, since the source telescopes
    are assumptions.
    Additive: nothing existing is edited.  No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelInterp ModelTelescope ModelInductive.
From MetaRocq.SetModel Require Import SupportedNestedSpec ModelGlobal ModelNestedNewInd ModelNestedTau ModelNestedTauCopy ModelNestedTauGenv ModelNestedTauCapNpC.

Set Default Goal Selector "!".

Module ModelNestedTauGenvNp (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTauCapNpC.ModelNestedTauCapNpC Z C.
Import L.
Import Tau.
Import TauCopy.
Import TauGenv.

Module TauGenvNp.

Definition nested_tau_step_at_np (g gt : genv) (kn tg : kername) (mt md : mutual_inductive_body) (caps : nat -> nat) : genv :=
 let s := nested_tau_step_at g gt kn tg mt caps #|md.(ind_bodies)| in
 mk_genv s.(g_const) s.(g_ind) (ctor_of g kn md) (branch_of g kn md).

Section GenvNp.
Context (g gt : genv) (kn tg : kername) (mt md : mutual_inductive_body) (caps : nat -> nat).
Let gn := nested_tau_step_at_np g gt kn tg mt md caps.

Lemma np_step_ind ind u v args :
  gn.(g_ind) ind u v args = (nested_tau_step_at g gt kn tg mt caps #|md.(ind_bodies)|).(g_ind) ind u v args.
Proof. reflexivity. Qed.

Lemma np_step_ind_kn j u v a : j < #|md.(ind_bodies)| ->
  gn.(g_ind) (mkInd kn j) u v a = tau_ind gt tg mt caps j u v a.
Proof. intros hj. rewrite /gn /nested_tau_step_at_np /nested_tau_step_at /= eqb_refl. by rewrite (proj2 (Nat.ltb_lt _ _) hj). Qed.

Lemma np_step_ok : genv_ok g -> genv_ok gt -> tau_nopib tg mt xpredT = true -> genv_ok gn.
Proof.
  intros hg hgt nopi.
  pose proof (nested_tau_step_at_ok g gt kn tg mt caps #|md.(ind_bodies)| hg hgt nopi) as hs.
  destruct hs as [hc [hi _]].
  pose proof (block_base_ok g kn md hg) as hb. destruct hb as [_ [_ [hk hbr]]].
  split; [exact hc|split; [exact hi|split; [exact hk|exact hbr]]].
Qed.

Lemma np_step_agree : genv_agree (fun c => negb (kn == c)) gn g.
Proof.
  have fr : forall c, negb (kn == c) -> (c == kn) = false.
  { intros c h. destruct (eqb_spec c kn) as [->|]; [now rewrite eqb_refl in h|reflexivity]. }
  split; [intros; reflexivity|split; [|split]]; cbn.
  - intros ind u v args h. now rewrite (fr _ h).
  - intros ind k u v args h. rewrite /ctor_of. now rewrite (fr _ h).
  - intros ind k u v pv cv h. rewrite /branch_of. now rewrite (fr _ h).
Qed.

Lemma np_step_ctor j b k u v args : nth_error md.(ind_bodies) j = Some b ->
  gn.(g_ctor) (mkInd kn j) k u v args = ctor_sem md b k u v args.
Proof. intros hb. rewrite /gn /nested_tau_step_at_np /= /ctor_of /= eqb_refl hb. reflexivity. Qed.

Lemma np_step_branch j b k u v pv cv : nth_error md.(ind_bodies) j = Some b ->
  gn.(g_branch) (mkInd kn j) k u v pv cv = branch_sem g md b k u v pv cv.
Proof. intros hb. rewrite /gn /nested_tau_step_at_np /= /branch_of /= eqb_refl hb. reflexivity. Qed.

(** A branch over assumption telescopes does not read the interpretation. *)
Lemma branch_sem_assum g1 g2 b k u v pv cv :
  forallb is_assumption (ptel md) ->
  (forall c, In c b.(ind_ctors) -> forallb is_assumption (ctel c)) ->
  branch_sem g1 md b k u v pv cv ≡ branch_sem g2 md b k u v pv cv.
Proof.
  intros hp hc. rewrite /branch_sem.
  destruct (nth_error (ind_ctors b) k) as [c|] eqn:hk; [|reflexivity].
  have hci := hc c (nth_error_In _ _ hk).
  apply map_eqS. induction (seq 0 #|cstr_args c|) as [|i l IH]; constructor; [|exact IH].
  constructor. apply tenv_assumptions_env; [exact hci|exact hci|reflexivity|].
  intros q. rewrite /penv. apply tenv_assumptions_env; [exact hp|exact hp|reflexivity|]. intros; reflexivity.
Qed.

Lemma np_step_branch_sem g' j b k u v pv cv : nth_error md.(ind_bodies) j = Some b ->
  forallb is_assumption (ptel md) ->
  (forall c, In c b.(ind_ctors) -> forallb is_assumption (ctel c)) ->
  gn.(g_branch) (mkInd kn j) k u v pv cv ≡ branch_sem g' md b k u v pv cv.
Proof. intros hb hp hc. rewrite (np_step_branch j b k u v pv cv hb). exact (branch_sem_assum _ _ b k u v pv cv hp hc). Qed.

End GenvNp.
End TauGenvNp.
End ModelNestedTauGenvNp.
