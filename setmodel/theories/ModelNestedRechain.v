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
  rewrite /mvp_rc_arg. destruct (mvp_noup a); [reflexivity|].
  destruct (mvp_rc_src Σ tg mt (mvp_strip_up a)) as [c|]; destruct (mvp_rc_tgt ui p) as [u|]; [apply tau_interp_rechain|reflexivity..].
Qed.

End ModelNestedRechain.
