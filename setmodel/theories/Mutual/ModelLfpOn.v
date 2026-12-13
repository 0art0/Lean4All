(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping
  PCUICSigmaCalculus PCUICLiftSubst PCUICCtxInst.
From MetaRocq.PCUIC.Conversion Require Import PCUICUnivSubstitutionConv.
From MetaRocq.SetModel Require Import SetLogic SetTheory ModelSets
  ModelRecursive ConsistencySpec SupportedPositivity.
(** * The fixed point on a set of valuations (run 259)

    Laws of [block_lfp] on a closed set [G] of valuations where the block
    is positive ([ctor_mono_on G]); split out of [ModelRecursive]. *)

Module ModelLfpOn (Import Z : IZFU).
Include ModelRecursive.ModelRecursive Z.
Import L.

Section BlockOn.
  Context (g0 : genv) (kn : kername) (mdecl : mutual_inductive_body).
  Context (hg0 : genv_ok g0).
  Context (hnpars : mdecl.(ind_npars) = context_assumptions mdecl.(ind_params)).
  Context (hpar : forall R R' w, tagree (gV g0 kn mdecl R) w (gV g0 kn mdecl R') w (ptel mdecl)).

  Local Notation block_lfp := (block_lfp g0 kn mdecl).
  Local Notation blockΨ := (blockΨ g0 kn mdecl).
  Local Notation gV := (gV g0 kn mdecl).
  Local Notation bbnd := (bbnd mdecl).
  Local Notation ctor_mono := (ctor_mono g0 kn mdecl).
  Local Notation ctor_mono_on := (ctor_mono_on g0 kn mdecl).
  Local Notation ctor_mono_below_on := (ctor_mono_below_on g0 kn mdecl).
  Local Notation ctor_mono_on_intro := (ctor_mono_on_intro g0 kn mdecl).
  Local Notation ctor_mono_below_on_down := (ctor_mono_below_on_down g0 kn mdecl).
  Local Notation block_lfp_least_on := (block_lfp_least_on g0 kn mdecl).
  Local Notation block_lfp_below_on := (block_lfp_below_on g0 kn mdecl).
  Local Notation blockΨ_mono_below_on := (blockΨ_mono_below_on g0 kn mdecl hnpars hpar).
  Local Notation block_lfp_closed_at := (block_lfp_closed_at g0 kn mdecl hnpars hpar).
  Local Notation block_lfp_unfold_any := (block_lfp_unfold_any g0 kn mdecl hg0 hnpars hpar).
  Local Notation lfp_wit_intro := (lfp_wit_intro g0 kn mdecl).
  Local Notation gV_eq_at := (gV_eq_at g0 kn mdecl).

  Section MonoOn.
  Context (G : valuation -> Prop) (hGc : gclosed G) (hmG : ctor_mono_on G).
  Local Notation block_lfp_unfold_on := (block_lfp_unfold_on g0 kn mdecl hg0 hnpars hpar G hGc hmG).

  Lemma block_lfp_least_le_on R : vfam_inv R -> vfam_le_on G (blockΨ R) R ->
    vfam_le_on G R block_lfp -> vfam_le_on G block_lfp R.
  Proof.
    intros hi hR hl. exact (block_lfp_least_on G R hGc hi hR
      (ctor_mono_below_on_down _ _ _ hl (block_lfp_below_on G hmG))).
  Qed.

  Lemma blockΨ_mono_on R R' : vfam_le_on G R R' -> vfam_le_on G R' block_lfp ->
    vfam_le_on G (blockΨ R) (blockΨ R').
  Proof. exact (blockΨ_mono_below_on G block_lfp R R' (block_lfp_below_on G hmG)). Qed.

  Lemma block_lfp_closed_on : vfam_le_on G (blockΨ block_lfp) block_lfp.
  Proof.
    intros w j args x hw h. exact (block_lfp_closed_at w j args x (lfp_wit_intro w G hw hmG) h).
  Qed.

  Lemma fib_lfp_on w j idecl args : G w ->
    nth_error mdecl.(ind_bodies) j = Some idecl -> mdecl.(ind_npars) <= #|args| ->
    tsat (gV block_lfp) w (ptel mdecl) junk (firstn mdecl.(ind_npars) args) ->
    ind_sem_v (gV block_lfp) mdecl idecl w args ⊂ bbnd w j ->
    (forall x, x ∈ ind_sem_v (gV block_lfp) mdecl idecl w args -> projs_ok idecl x) ->
    fib (bbnd w) (block_lfp w) j args ≡ ind_sem_v (gV block_lfp) mdecl idecl w args.
  Proof.
    intros hw hj hle hp hb hpo. apply ZFext.
    - intros x hx. apply ZFincomp in hx. destruct hx as [_ hx].
      pose proof (block_lfp_unfold_on w j args x hw hx) as h.
      unfold blockΨ in h. rw hj in h. exact (fstS (sndS (sndS h))).
    - intros x hx. apply ZFincomp. split; [exact (hb x hx)|].
      apply (block_lfp_closed_on w j args x hw). unfold blockΨ. rw hj.
      split; [|split; [exact hp|split; [exact hx|exact (hpo x hx)]]].
      destruct (Nat.leb_spec mdecl.(ind_npars) #|args|); [exact ttS|lia].
  Qed.
  (** A nonempty fibre has parameters that fit (on [G]). *)
  Lemma fib_lfp_params_on w j idecl args x : G w ->
    nth_error mdecl.(ind_bodies) j = Some idecl ->
    x ∈ fib (bbnd w) (block_lfp w) j args ->
    (if mdecl.(ind_npars) <=? #|args| then TrueS else FalseS) ∧
    tsat (gV block_lfp) w (ptel mdecl) junk (firstn mdecl.(ind_npars) args) ∧
    x ∈ ind_sem_v (gV block_lfp) mdecl idecl w args ∧ projs_ok idecl x.
  Proof.
    intros hw hj hx. apply ZFincomp in hx. destruct hx as [_ hx].
    pose proof (block_lfp_unfold_on w j args x hw hx) as h.
    unfold blockΨ in h. rw hj in h. exact h.
  Qed.
  End MonoOn.

  (** A nonempty fibre has parameters that fit (at every valuation). *)
  Lemma fib_lfp_params_any w j idecl args x :
    nth_error mdecl.(ind_bodies) j = Some idecl ->
    x ∈ fib (bbnd w) (block_lfp w) j args ->
    (if mdecl.(ind_npars) <=? #|args| then TrueS else FalseS) ∧
    tsat (gV block_lfp) w (ptel mdecl) junk (firstn mdecl.(ind_npars) args) ∧
    x ∈ ind_sem_v (gV block_lfp) mdecl idecl w args ∧ projs_ok idecl x.
  Proof.
    intros hj hx. apply ZFincomp in hx. destruct hx as [_ hx].
    pose proof (block_lfp_unfold_any w j args x hx) as h.
    unfold blockΨ in h. rw hj in h. exact h.
  Qed.



  (** Positivity at every valuation gives it on every closed set. *)
  Lemma ctor_mono_on_of G : gclosed G -> ctor_mono -> ctor_mono_on G.
  Proof.
    intros hG [B hBi hBc hBm]. apply (ctor_mono_on_intro G B hG hBi).
    - intros w j args x _ h. exact (hBc w j args x h).
    - intros R R' w j idecl pv iv k bs hw hR hR' hj hpv hp hfit.
      pose (S := fun w0 j0 a0 x0 => inS (G w0) ∧ R w0 j0 a0 x0).
      pose (S' := fun w0 j0 a0 x0 => inS (G w0) ∧ R' w0 j0 a0 x0).
      assert (eS : genv_eq_at w (gV R) (gV S)).
      { apply (gV_eq_at G R S w hG hw).
        - intros w0 gw j0 a0 x0 y. split; [exact (inS_intro _ gw)|exact y].
        - intros w0 gw j0 a0 x0 y. exact (sndS y). }
      assert (eS' : genv_eq_at w (gV S') (gV R')).
      { apply (gV_eq_at G S' R' w hG hw).
        - intros w0 gw j0 a0 x0 y. exact (sndS y).
        - intros w0 gw j0 a0 x0 y. split; [exact (inS_intro _ gw)|exact y]. }
      assert (hSS : vfam_le S S').
      { intros w0 j0 a0 x0 [[gw] y]. split; [exact (inS_intro _ gw)|exact (hR w0 j0 a0 x0 gw y)]. }
      assert (hSB : vfam_le S' B).
      { intros w0 j0 a0 x0 [[gw] y]. exact (hR' w0 j0 a0 x0 gw y). }
      refine (ctor_fits_agree _ _ _ _ _ _ _ _ _ _ (ind_agree_eq_at _ _ _ _ _ eS') _).
      refine (hBm S S' w j idecl pv iv k bs hSS hSB hj hpv
        (tsat_agree _ _ _ _ _ _ _ _ (tagree_eq_at _ _ _ _ eS) (fun _ => eqS_refl _) hp) _).
      exact (ctor_fits_agree _ _ _ _ _ _ _ _ _ _ (ind_agree_eq_at _ _ _ _ _ eS) hfit).
  Qed.


End BlockOn.
End ModelLfpOn.
