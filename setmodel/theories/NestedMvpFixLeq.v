(** * Run 125 (L2a, rest): the fixed-field sort of the emitted block is below
    the source sort, under a per-field decidable check.

    [mvp_fix_leqb sb Σ target X s] is the boolean whose truth gives
    [leq_sort φ (mvp_src_sw_b2 Σ target sb X s) s] for any [φ] whose
    universe steps are sound ([mvp_up_sound]).  It is the fixed-arm
    hypothesis of [mvp_copy_universes_smaller_ft] ([NestedMvpBornBodyN2])
    at the emitted sort function. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICReflect.
From MetaRocq.SetModel Require Import NestedMvpIContainer NestedMvpCompile NestedMvpTarget NestedMvpInfer NestedMvpBorn NestedMvpBornStrip NestedMvpBornStripC NestedMvpBornBeta2.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Section FixLeq.
Context {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {orc : mvp_orc}.
Context (sb : bool) (Σ : global_declarations) (target : kername).

Definition mvp_fix_leqb (X : term) (s : sort) : bool :=
  let r := mvp_ored_b2 Σ target X in
  if sb && mvp_up_occ target r then
    match mvp_up_src r with Some _ => mvp_up_chainb r s | None => true end
  else let σ := mvp_osrc_b2 Σ target X s in (σ == s) || mvp_upb σ s.

Lemma mvp_fix_leqb_chain X s : mvp_fix_leqb X s = true -> mvp_up_chain (mvp_src_sw_b2 Σ target sb X s) s.
Proof.
  rewrite /mvp_fix_leqb /mvp_src_sw_b2.
  destruct (sb && mvp_up_occ target (mvp_ored_b2 Σ target X)).
  - destruct (mvp_up_src _) as [s0|] eqn:es; [|intros _; exact (mvp_up_chain_refl _)].
    intros h. exact (mvp_up_chainb_spec _ _ _ h es).
  - move=> /orP [he|h]; [rewrite -{2}(eqb_eq _ _ he); exact (mvp_up_chain_refl _)|].
    exact (mvp_up_chain_step _ _ _ (mvp_up_chain_refl _) h).
Qed.

Lemma mvp_fix_leqb_leq {cf : checker_flags} φ (hup : mvp_up_sound φ) X s :
  mvp_fix_leqb X s = true -> leq_sort φ (mvp_src_sw_b2 Σ target sb X s) s.
Proof. intros h. exact (mvp_up_chain_leq φ hup _ _ (mvp_fix_leqb_chain X s h)). Qed.

End FixLeq.
