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
  (** ** A block's types at two valuations that agree outside irrelevant levels

      The least fixed point of a block is taken at each valuation.  When the
      constructors' telescopes read alike at two valuations that agree
      outside a set of levels, which is what the variance check of a block
      with [Irrelevant] levels gives of its typed telescopes ([hstep], proved
      at each construction from the typing of the constructors), the fixed
      points at the two valuations hold the same values at parameters that
      fit both (TO_REVIEW note 116.4).  The valuations [Gd] are those where
      the typing is known; they lie in the positivity set [G] (run 260:
      moved here from [ModelRecursive], positivity on [G] only). *)
  Section BlockIrr.
    Context (rel : valuation -> valuation -> Prop).
    Context (rel_trans : forall w1 w2 w3, rel w1 w2 -> rel w2 w3 -> rel w1 w3).
    Context (rel_vagree : forall w w', vagree w w' -> rel w w').
    Context (Gd : valuation -> Prop).
    Context (hGd_inv : forall w w', vagree w w' -> Gd w -> Gd w').
    Context (hGd : forall w, Gd w -> G w).

    (** The fibres of a family are those at the other valuation. *)
    Definition fib_irr (R : vfam) : SProp :=
      forall w w' j args, Gd w -> Gd w' -> rel w w' ->
        tsat (gV R) w (ptel mdecl) junk (firstn mdecl.(ind_npars) args) ->
        tsat (gV R) w' (ptel mdecl) junk (firstn mdecl.(ind_npars) args) ->
        fib (bbnd w) (R w) j args ⊂ fib (bbnd w') (R w') j args.

    Context (hbnd : forall R, vfam_inv R -> vfam_le R (block_lfp) -> fib_irr R ->
      forall w j idecl args, Gd w -> nth_error mdecl.(ind_bodies) j = Some idecl ->
      mdecl.(ind_npars) <= #|args| ->
      tsat (gV R) w (ptel mdecl) junk (firstn mdecl.(ind_npars) args) ->
      ind_sem_v (gV R) mdecl idecl w args ⊂ bbnd w j).
    Context (hstep : forall R, vfam_inv R -> vfam_le R (block_lfp) -> fib_irr R ->
      forall w w' j idecl pv iv k bs, Gd w -> Gd w' -> rel w w' ->
        nth_error mdecl.(ind_bodies) j = Some idecl -> #|pv| = mdecl.(ind_npars) ->
        tsat (gV R) w (ptel mdecl) junk pv -> tsat (gV R) w' (ptel mdecl) junk pv ->
        ctor_fits (gV R) w mdecl idecl pv iv k bs ->
        ctor_fits (gV R) w' mdecl idecl pv iv k bs).

    (** The values of the fixed point that are in it, and within the bound,
        at every such valuation their parameters fit.  The bound is carried
        by the family, so that it is asked of the families below the fixed
        point whose fibres are invariant, never of the fixed point itself. *)
    Definition Rirr : vfam := fun w j args x =>
      block_lfp w j args x ∧
      (Gd w -> forall w', rel w w' -> Gd w' ->
         tsat (gV (block_lfp)) w' (ptel mdecl) junk (firstn mdecl.(ind_npars) args) ->
         block_lfp w' j args x ∧ x ∈ bbnd w' j).

    Lemma Rirr_le : vfam_le Rirr (block_lfp).
    Proof. intros w j args x h. exact (fstS h). Qed.

    Lemma Rirr_inv : vfam_inv Rirr.
    Proof.
      intros w w2 hw j args x [hL hS]. split; [exact (block_lfp_inv g0 kn mdecl w w2 hw j args x hL)|].
      intros hG w' ha hG' hfit.
      exact (hS (hGd_inv _ _ (vagree_sym' _ _ hw) hG) w'
               (rel_trans _ _ _ (rel_vagree _ _ hw) ha) hG' hfit).
    Qed.

    Lemma Rirr_fib : fib_irr Rirr.
    Proof.
      intros w w' j args hG hG' ha _ hf x hx. apply ZFincomp in hx. destruct hx as [_ [hL hS]].
      have hf' := tsat_agree _ _ _ _ _ _ _ _ (hpar Rirr (block_lfp) w') (fun _ => eqS_refl _) hf.
      destruct (hS hG w' ha hG' hf') as [hL' hb']. apply ZFincomp. split; [exact hb'|].
      split; [exact hL'|]. intros _ w'' ha'' hG'' hf''.
      exact (hS hG w'' (rel_trans _ _ _ ha ha'') hG'' hf'').
    Qed.

    Lemma Rirr_le_on : vfam_le_on G Rirr block_lfp.
    Proof. intros w j args x _ h. exact (fstS h). Qed.

    Lemma Rirr_closed : vfam_le_on G (blockΨ Rirr) Rirr.
    Proof.
      intros w j args x hw hΨ. split.
      - apply (block_lfp_closed_on w j args x hw).
        exact (blockΨ_mono_on Rirr _ Rirr_le_on (fun _ _ _ _ _ y => y) w j args x hw hΨ).
      - intros hG w' ha hG' hfit'.
        unfold blockΨ in hΨ. destruct (nth_error (ind_bodies mdecl) j) as [idecl|] eqn:hj; [|destruct hΨ].
        destruct hΨ as [hle [hp [hx hpo]]].
        apply in_ind_sem_v in hx. destruct hx as [k [bs [e hfit]]].
        have hlen : #|firstn mdecl.(ind_npars) args| = mdecl.(ind_npars).
        { rw length_firstn. destruct (Nat.leb_spec mdecl.(ind_npars) #|args|); [lia|destruct hle]. }
        have hle' : mdecl.(ind_npars) <= #|args|.
        { destruct (Nat.leb_spec mdecl.(ind_npars) #|args|); [assumption|destruct hle]. }
        have hp' := tsat_agree _ _ _ _ _ _ _ _ (hpar (block_lfp) Rirr w') (fun _ => eqS_refl _) hfit'.
        have hfit2 := hstep Rirr Rirr_inv Rirr_le Rirr_fib w w' j idecl _ _ k bs hG hG' ha hj hlen hp hp' hfit.
        split.
        + apply (block_lfp_closed_on w' j args x (hGd w' hG')).
          unfold blockΨ. rw hj.
          split; [exact hle|split; [exact hfit'|split; [|exact hpo]]].
          apply in_ind_sem_v. exists k. exists bs. split; [exact e|].
          exact (block_lfp_below_on G hmG Rirr _ w' j idecl _ _ k bs (hGd w' hG') Rirr_le_on (fun _ _ _ _ _ y => y)
                   hj hlen hp' hfit2).
        + apply (hbnd Rirr Rirr_inv Rirr_le Rirr_fib w' j idecl args hG' hj hle' hp').
          apply in_ind_sem_v. exists k. exists bs. split; [exact e|exact hfit2].
    Qed.

    (** A value of the fixed point at one valuation is one at the other, at
        parameters that fit there. *)
    Theorem block_lfp_irr w w' j args x :
      Gd w -> Gd w' -> rel w w' ->
      tsat (gV (block_lfp)) w' (ptel mdecl) junk (firstn mdecl.(ind_npars) args) ->
      block_lfp w j args x -> block_lfp w' j args x ∧ x ∈ bbnd w' j.
    Proof.
      intros hG hG' ha hf hx.
      exact (sndS (block_lfp_least_le_on Rirr Rirr_inv Rirr_closed Rirr_le_on w j args x (hGd w hG) hx) hG w' ha hG' hf).
    Qed.

    Corollary fib_lfp_irr : fib_irr (block_lfp).
    Proof.
      intros w w' j args hG hG' ha hfit hfit' x hx. apply ZFincomp in hx. destruct hx as [_ hL]. apply ZFincomp.
      destruct (block_lfp_irr w w' j args x hG hG' ha hfit' hL) as [hL' hb'].
      split; [exact hb'|exact hL'].
    Qed.
  End BlockIrr.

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
