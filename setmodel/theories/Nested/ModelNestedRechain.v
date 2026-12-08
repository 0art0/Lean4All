(** * Run 104: the recomputed lift chain has the same model reading

    [interp] of [tUp _ _ A] is [interp] of [A], so [mvp_rechain] and
    [mvp_rc_arg] are transparent to the model. *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp NestedMvpIContainer NestedMvpRechain.

Module ModelNestedRechain (Import Z : IZFU).
Module Import M := ModelInterp.ModelInterp Z.

Lemma tau_interp_rechain gg vv EE c u x : interp gg vv EE (mvp_rechain c u x) ≡ interp gg vv EE x.
Proof.
  induction x; cbn [mvp_rechain]; try reflexivity.
  match goal with |- context [if mvp_noup ?b then _ else _] => destruct (mvp_noup b) end; [reflexivity|assumption].
Qed.

Lemma tau_interp_rc_arg gg vv EE Σ tg mt ui p a : interp gg vv EE (mvp_rc_arg Σ tg mt ui p a) ≡ interp gg vv EE a.
Proof.
  rw /mvp_rc_arg. destruct (mvp_noup a); [reflexivity|].
  destruct (mvp_rc_src Σ tg mt (mvp_strip_up a)) as [c|]; destruct (mvp_rc_tgt ui p) as [u|]; [apply tau_interp_rechain|reflexivity..].
Qed.

End ModelNestedRechain.

(* ---- run 211: merged from ModelNestedRechainD.v ---- *)
(** * Run 105: the model reading ignores the re-chaining under binders

    [mvp_rcd] only rewrites sort annotations of lifts, which [interp]
    ignores ([tUp _ _ A] reads as [A]). *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.PCUIC Require Import PCUICAst PCUICInduction.
From Stdlib Require Import ssreflect.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp NestedMvpIContainer NestedMvpRechain NestedMvpRechainD.

Module ModelNestedRechainD (Import Z : IZFU).
Module Import M := ModelInterp.ModelInterp Z.

Lemma tau_interp_rcd_box gg vv t : Box (forall EE, interp gg vv EE (mvp_rcd t) ≡ interp gg vv EE t).
Proof.
  induction t using term_forall_list_ind; constructor; intros EE; cbn [mvp_rcd]; try reflexivity.
  - destruct IHt1 as [IHt1], IHt2 as [IHt2]. cbn.
    destruct Sort.is_propositional.
    + apply propPi_ext; [apply IHt1|intros a _; apply IHt2].
    + apply setPi_ext; [apply IHt1|intros a _; apply IHt2].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3]. cbn.
    destruct Sort.is_propositional; [reflexivity|].
    apply lam_ext; [apply IHt1|intros a _; apply IHt3].
  - destruct IHt1 as [IHt1], IHt3 as [IHt3]. cbn.
    refine (trans (IHt3 _) _). apply interp_ext. intros [|j]; [apply IHt1|reflexivity].
  - destruct IHt3 as [IHt3], IHt4 as [IHt4]. cbn.
    destruct Sort.is_propositional; [reflexivity|].
    exact (fequal2 app (IHt3 EE) (IHt4 EE)).
  - cbn. rw map_map. apply fequal. apply map_eqS. eapply All_impl; [exact X|].
    intros a [h]. constructor. exact (h EE).
  - cbn. rw map_map. apply fequal. apply map_eqS. eapply All_impl; [exact X|].
    intros a [h]. constructor. exact (h EE).
  - destruct IHt as [IHt]. specialize (IHt EE).
    destruct (mvp_rcd t); exact IHt.
Qed.

Lemma tau_interp_rcd gg vv EE t : interp gg vv EE (mvp_rcd t) ≡ interp gg vv EE t.
Proof. destruct (tau_interp_rcd_box gg vv t) as [h]. exact (h EE). Qed.

Lemma tau_interp_rcd_arg gg vv EE Σ tg mt ui p a :
  interp gg vv EE (mvp_rcd_arg Σ tg mt ui p a) ≡ interp gg vv EE a.
Proof.
  rw /mvp_rcd_arg. refine (trans _ (tau_interp_rcd gg vv EE a)).
  rw /mvp_rc_arg. destruct (mvp_noup (mvp_rcd a)); [reflexivity|].
  destruct (mvp_rc_src Σ tg mt (mvp_strip_up (mvp_rcd a))) as [c|]; destruct (mvp_rc_tgt ui p) as [u|]; try reflexivity.
  generalize (mvp_rcd a) as x. intros x.
  induction x; cbn [mvp_rechain]; try reflexivity.
  match goal with |- context [if mvp_noup ?b then _ else _] => destruct (mvp_noup b) end; [reflexivity|assumption].
Qed.

End ModelNestedRechainD.
