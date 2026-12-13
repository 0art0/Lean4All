(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets ModelBlockN.

(** * A recursive block's least fixed point as a least tuple (run 242, T2)

    [block_lfp] is taken over valuation-indexed families.  Where, at every
    valuation [w], the block operator [blockΨ] reads an invariant family
    only at [w] through a monotone [Ψ w] ([lfp_factors]), the block's fixed
    point at [w] is the [fam] least fixed point of [Ψ w]
    ([block_lfp_at]); where [Ψ w] agrees with an accessible tuple operator
    [Φ] on the coded tuples, it is [AC.T n Φ] ([block_lfp_T], from
    [AC.lfp_fam_T]), and the block's interpretation over [block_step] is
    the least tuple: the premise [block_is_lfp] of
    [ModelFixNested.hrec_nested_of_lfp] ([block_is_lfp_of_step]), with
    each fibre small ([block_lfp_small], from [AC.mu_small_C]).
    Constructing [Ψ] and [Φ] from the constructor telescopes
    ([acc_tagsum] of [acc_sigma] over [postel_n]) is not done here. *)
Module ModelBlockLfp (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelBlockN.ModelBlockN Z C.
Import L.
Set Default Goal Selector "!".

Section At.
Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body).
Context (Ψ : valuation -> fam -> fam).

Record lfp_factors : SProp := {
  lf_mono : forall w R R', fam_le R R' -> fam_le (Ψ w R) (Ψ w R');
  lf_inv : forall w w' R, vagree w w' -> fam_le (Ψ w R) (Ψ w' R);
  lf_fac : forall R w, vfam_inv R -> forall j a x, blockΨ g0 kn mdecl R w j a x ↔ Ψ w (R w) j a x }.

Context (hf : lfp_factors).

Lemma lfpv_inv : vfam_inv (fun w => lfp_fam (Ψ w)).
Proof.
  intros w w' hw j a x h R hR. apply h. intros j' a' x' hx. apply hR.
  exact (lf_inv hf w w' R hw j' a' x' hx).
Qed.

(** Run 245: the least fixed point quantifies over the families below
    which the constructors grow; the factored fixed point must be one. *)
Context (hpm : ctor_mono_below g0 kn mdecl (fun w => lfp_fam (Ψ w))).

Theorem block_lfp_at w j a x : block_lfp g0 kn mdecl w j a x ↔ lfp_fam (Ψ w) j a x.
Proof.
  assert (hcl : vfam_le (blockΨ g0 kn mdecl (fun w => lfp_fam (Ψ w))) (fun w => lfp_fam (Ψ w))).
  { intros w' j' a' x' hx. apply (lfp_closed (Ψ w') (lf_mono hf w')).
    exact (fstS (lf_fac hf _ w' lfpv_inv j' a' x') hx). }
  split.
  - intros h. apply (sndS h (fun _ => True) gclosed_true I (fun w => lfp_fam (Ψ w)) lfpv_inv).
    + intros w' j' a' x' _ hx. exact (hcl w' j' a' x' hx).
    + exact (ctor_mono_below_on_true g0 kn mdecl _ hpm).
  - intros h. split.
    + exact (lfp_wit_intro _ _ _ w (fun _ => True) I
        (ctor_mono_on_true g0 kn mdecl (ctor_mono_intro g0 kn mdecl _ lfpv_inv hcl hpm))).
    + intros G hG hw R hi hR _. apply h. intros j' a' x' hx. apply (hR w j' a' x' hw).
      exact (sndS (lf_fac hf R w hi j' a' x') hx).
Qed.

Section Tuple.
Context (w : valuation) (n : nat) (Φ : (ZFSet -> ZFSet) -> ZFSet -> ZFSet) (A : ZFSet)
  (B : ZFSet -> ZFSet -> ZFSet) (gs : ZFSet -> ZFSet -> ZFSet -> ZFSet)
  (hA : A ∈ 𝕍 n) (hmaps : AC.Maps n Φ) (hacc : AC.AccC n Φ A B gs).
Context (hag : forall X, AC.TSp n X -> forall j a x, Ψ w (AC.famT X) j a x ↔ x ∈ Φ X (AC.fcode j a)).

Theorem block_lfp_T j a x : block_lfp g0 kn mdecl w j a x ↔ x ∈ AC.T n Φ (AC.fcode j a).
Proof.
  refine (bi_trans (block_lfp_at w j a x) _).
  exact (AC.lfp_fam_T n Φ A B gs hA hmaps hacc (Ψ w) (lf_mono hf w) hag j a x).
Qed.

Lemma block_lfp_small : AC.TSp n (AC.T n Φ).
Proof. exact (AC.mu_small_C n Φ A B gs hA hmaps hacc). Qed.
End Tuple.
End At.

(** The block's interpretation over [block_step], for a block with an
    occurrence of itself, is its least tuple where the tuple's fibres lie
    in the bounds [bbnd]. *)
Theorem block_is_lfp_of_step (g : genv) kn mdecl (u : Instance.t) (v : valuation) Ψ
    (hf : lfp_factors (block_base g kn mdecl) kn mdecl Ψ)
    (hpm : ctor_mono_below (block_base g kn mdecl) kn mdecl (fun w => lfp_fam (Ψ w)))
    n Φ A B gs (hA : A ∈ 𝕍 n) (hmaps : AC.Maps n Φ) (hacc : AC.AccC n Φ A B gs)
    (hag : forall X, AC.TSp n X -> forall j a x,
       Ψ (subst_instance_valuation u v) (AC.famT X) j a x ↔ x ∈ Φ X (AC.fcode j a))
    (hocc : block_noocc kn mdecl = false)
    (hbnd : forall j a x, x ∈ AC.T n Φ (AC.fcode j a) -> x ∈ bbnd mdecl (subst_instance_valuation u v) j) :
  block_is_lfp (block_step g kn mdecl) kn u v n Φ.
Proof.
  intros j a x. cbn [block_step g_ind ind_of]. unfold ind_of. cbn [inductive_mind inductive_ind].
  rw eqb_refl hocc. unfold fib. split.
  - intros h. apply ZFincomp in h.
    exact (fstS (block_lfp_T _ _ _ _ hf hpm _ n Φ A B gs hA hmaps hacc hag j a x) (sndS h)).
  - intros h. apply ZFincomp. split; [exact (hbnd j a x h)|].
    exact (sndS (block_lfp_T _ _ _ _ hf hpm _ n Φ A B gs hA hmaps hacc hag j a x) h).
Qed.

End ModelBlockLfp.
