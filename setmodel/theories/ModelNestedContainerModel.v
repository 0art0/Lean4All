(* Distributed under the terms of the MIT license. *)
(** * Run 192: the container model of a block (let-in layer, R160 §2)

    The indexed block theory ([IBlockG], ModelNestedIndexedRealization.v)
    reads a container block only through four facts, packed here as
    [container_model]: the environment is well formed, the instance has the
    abstract length, each body is its [ind_sem] (as [rm_ind]) and the
    recursor of the block holds (as [rm_rec]).

    Two instances:
    - [container_model_decl]: a declared block of a modeled environment;
    - [container_model_zeta]: the zeta image ([mvp_zeta_block]) of a declared
      block with let-in constructor fields.  The image has the same carrier
      and constructor values ([zt_carrier], [zt_ctor_val]); its recursor is
      the original one, provided no recursive field is hidden behind a let
      ([zt_recarg_ok], decided by [zt_recarg_okb], NestedMvpContainerZ.v). *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICUnivSubstitutionConv PCUICLiftSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.SafeChecker.GuardChecker Require Import PCUICFixShape PCUICStructuralGuard.
From MetaRocq.SetModel Require Import SetTheory SetLogic ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive.
From MetaRocq.SetModel Require Import NestedMvpZeta ModelRealizedEnvironment NestedFixedPoint ModelNestedBlockRealization.
From MetaRocq.SetModel Require Import ModelNestedIndexedRealization ModelNestedZetaBlock NestedMvpContainerZ.

Module ModelNestedContainerModel (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedZetaBlock.ModelNestedZetaBlock Z C.
Import L.
Set Default Goal Selector "!".

Record container_model (g : genv) (kn : kername) (md : mutual_inductive_body) (u : Instance.t) (v : valuation) : Prop := {
  cm_ok : genv_ok g;
  cm_len : iblock_inst_len md u;
  cm_ind : forall b body args, nth_error md.(ind_bodies) b = Some body -> ind_informative body ->
    pars_fit g md (subst_instance_valuation u v) args ->
    g.(g_ind) (mkInd kn b) u v args ≡ ind_sem g md body u v args;
  cm_rec : forall P : nat -> list ZFSet -> ZFSet -> SProp, rec_step g kn md u v P ->
    forall j a x, x ∈ g.(g_ind) (mkInd kn j) u v a -> P j a x }.

Lemma container_model_decl {cf : checker_flags} Σ g (modeled : realized_env_model Σ g) kn md
  (declared : declared_minductive Σ kn md) φ u (instance : consistent_instance_ext (Σ, φ) md.(ind_universes) u)
  v (valid : satisfies v (global_ext_constraints (Σ, φ))) : container_model g kn md u v.
Proof.
  split.
  - exact (rm_ok _ _ modeled).
  - exact (consistent_instance_length instance).
  - exact (iblock_decl_ind Σ g modeled kn md declared φ u instance v valid).
  - exact (iblock_decl_rec Σ g modeled kn md declared φ u instance v valid).
Qed.

(** ** The indexed block theory over a container model *)
Section CM.
Context {cf : checker_flags} (g : genv) kn md sel (shape : iblock_shape md sel) u v (cm : container_model g kn md u v).

Theorem cm_iblock_fixed_point As Is b x : #|As| = md.(ind_npars) ->
  pars_fit g md (subst_instance_valuation u v) As -> sel b = true ->
  x ∈ iblock_original g kn b u v As Is ↔ nested_lfp (iblock_operator g kn md sel u v As) (b, (Is, x)).
Proof. exact (giblock_fixed_point g kn md sel shape u v (cm_ok _ _ _ _ _ cm) (cm_len _ _ _ _ _ cm) (cm_ind _ _ _ _ _ cm) (cm_rec _ _ _ _ _ cm) As Is b x). Qed.

Theorem cm_iblock_least As Is b x : #|As| = md.(ind_npars) -> sel b = true -> x ∈ iblock_original g kn b u v As Is ->
  nested_lfp (iblock_operator g kn md sel u v As) (b, (Is, x)).
Proof. exact (giblock_least g kn md sel shape u v (cm_ok _ _ _ _ _ cm) (cm_len _ _ _ _ _ cm) (cm_rec _ _ _ _ _ cm) As Is b x). Qed.

Lemma cm_iblock_rec_interp E As q b idx : #|As| = md.(ind_npars) ->
  (forall i, E (q + i) ≡ penv g (subst_instance_valuation u v) md As i) ->
  g.(g_ind) (mkInd kn b) (abstract_instance md.(ind_universes)) (subst_instance_valuation u v)
    (map (interp g (subst_instance_valuation u v) E) (container_args md.(ind_npars) q ++ idx)) ≡
  iblock_original g kn b u v As (map (interp g (subst_instance_valuation u v) E) idx).
Proof. exact (giblock_rec_interp g kn md sel shape u v (cm_ok _ _ _ _ _ cm) (cm_len _ _ _ _ _ cm) E As q b idx). Qed.
End CM.

(** ** The zeta image of a let-in block *)

Lemma zt_smash_nth_rev Γ : forall q' dd', nth_error (smash_context [] Γ) q' = Some dd' ->
  exists q dd, nth_error Γ q = Some dd /\ dd.(decl_body) = None /\ q' = context_assumptions (firstn q Γ).
Proof.
  induction Γ as [|d Γ IH]; intros q' dd' h; [destruct q'; discriminate|].
  destruct (decl_body d) as [bd|] eqn:hd.
  - rw (mvp_smash_nil_let _ _ _ hd) in h. destruct (IH _ _ h) as [q [dd [h1 [h2 h3]]]].
    exists (S q), dd. split; [exact h1|split; [exact h2|]]. cbn. rw hd. exact h3.
  - rw (mvp_smash_nil_ass _ _ hd) in h. destruct q' as [|q'].
    + exists 0, d. split; [reflexivity|split; [exact hd|reflexivity]].
    + cbn in h. destruct (IH _ _ h) as [q [dd [h1 [h2 h3]]]].
      exists (S q), dd. split; [exact h1|split; [exact h2|]]. cbn. rw hd h3. reflexivity.
Qed.

Section ZCM.
Context (kn : kername) (md md' : mutual_inductive_body) (hz : mvp_zeta_block kn md = Some md').

(** The induction hypotheses of a constructor give those of its zeta image. *)
Lemma zt_rec_ih_rev g u v w P i b c pv bs : zt_recarg_ok kn c.(cstr_args) ->
  rec_ih g kn u v w P c (tenv g w (ctel c) (penv g w md pv) bs) ->
  rec_ih g kn u v w P (mvp_zeta_ctor kn md i b c) (tenv g w (ctel (mvp_zeta_ctor kn md i b c)) (penv g w md' pv) bs).
Proof.
  intros hzr h q' dd' Δd ind' u' args' s' hq' hbd' hdec hind e he hx.
  rw (zt_penv kn md md' hz g w pv) in he hx |- *.
  change (cstr_args (mvp_zeta_ctor kn md i b c)) with (smash_context [] (cstr_args c)) in hq'.
  destruct (zt_smash_nth_rev _ _ _ hq') as [q [dd [hq [hbd eq']]]].
  destruct (List.nth_error_split _ _ hq) as [l1 [l2 [ea hl1]]]. subst q.
  have eo : skipn (S #|l1|) (cstr_args c) = l2 by rw ea zs_skipn_mid.
  destruct (mvp_smash_nth _ #|l1| dd hq hbd) as [pre [es hpre]]. rw eo in es.
  have hq2 : nth_error (smash_context [] (cstr_args c)) #|pre| = Some (map_decl (mvp_zt 0 l2) dd).
  { rw es (@nth_error_app2 _ pre _ #|pre| (le_n _)) Nat.sub_diag. reflexivity. }
  subst q'. rw -hpre in hq' he hx |- *. rw hq2 in hq'. injection hq' as <-.
  cbn [decl_type map_decl] in hdec, he, hx |- *.
  destruct (hzr #|l1| dd hq hbd Δd ind' u' args' s' ltac:(rw eo; exact hdec) hind) as [Δ0 [args0 [s0 hdec0]]].
  destruct (mvp_decompose_zt l2 0 _ _ _ _ _ _ _ hdec0) as [Δ' [hdec' hlen]].
  rw hdec' in hdec. injection hdec as <- <- <-. rw hlen in he hx |- *.
  set (Eo := tenv g w (ctel c) (penv g w md pv) bs) in *.
  set (Ez := tenv g w (ctel (mvp_zeta_ctor kn md i b c)) (penv g w md pv) bs) in *.
  pose (B0 := tenv g w (List.rev l2) (penv g w md pv) bs).
  pose (Bz := tenv g w (List.rev (smash_context [] l2)) (penv g w md pv) bs).
  have hbdz : decl_body (map_decl (mvp_zt 0 l2) dd) = None by rw /map_decl /= hbd.
  assert (fa : forall n, Eo (S #|l1| + n) ≡ B0 n).
  { intros n. unfold Eo. rw /ctel ea. replace (S #|l1| + n) with (#|l1| + S n) by lia.
    exact (zs_tenv_mid g w l2 dd l1 _ bs (S n) hbd). }
  assert (fb : Eo #|l1| ≡ hd ∅ (skipn (context_assumptions (List.rev l2)) bs)).
  { unfold Eo. rw /ctel ea. have e0 := zs_tenv_mid g w l2 dd l1 (penv g w md pv) bs 0 hbd.
    rw Nat.add_0_r in e0. exact e0. }
  assert (fc : forall n, Ez (S #|pre| + n) ≡ Bz n).
  { intros n. unfold Ez. rw /ctel. change (cstr_args (mvp_zeta_ctor kn md i b c)) with (smash_context [] (cstr_args c)).
    rw es. replace (S #|pre| + n) with (#|pre| + S n) by lia.
    exact (zs_tenv_mid g w (smash_context [] l2) _ pre _ bs (S n) hbdz). }
  assert (fd : Ez #|pre| ≡ hd ∅ (skipn (context_assumptions (List.rev l2)) bs)).
  { unfold Ez. rw /ctel. change (cstr_args (mvp_zeta_ctor kn md i b c)) with (smash_context [] (cstr_args c)).
    rw es. have e0 := zs_tenv_mid g w (smash_context [] l2) _ pre (penv g w md pv) bs 0 hbdz.
    rw Nat.add_0_r in e0. refine (trans e0 _). cbn.
    rw !context_assumptions_rev mvp_zeta_smash_assumptions. reflexivity. }
  destruct (zs_rec_transport g g w (fun j t => mvp_zt j l2 t) (fun _ => true) Bz B0
    (fun j na sA sB A B => mvp_zt_prod l2 j na sA sB A B) (fun j s0 s1 A => mvp_zt_up l2 j s0 s1 A)
    (fun j ind0 u0 a0 => mvp_zt_ind l2 j ind0 u0 a0) (fun j T0 s1 f0 => mvp_zt_upA l2 j T0 s1 f0)
    (fun _ _ _ _ _ _ => conj eq_refl eq_refl) (fun _ _ _ _ => eq_refl) (fun _ _ a0 _ => zs_forallb_true a0)
    (fun _ _ _ _ => eq_refl)
    (fun j t Ea Eb h1 h2 h3 _ => zs_zt_shift g w l2 (penv g w md pv) bs j t Ea Eb h1 h2 h3)
    _ _ _ _ _ _ _ hdec0 eq_refl 0 (fun n => Ez (S #|pre| + n)) (fun n => Eo (S #|l1| + n)))
    as [d2 [u2 m2]].
  { split; [intros n hn; exfalso; lia|split; [exact fc|exact fa]]. }
  have he0 := transpS (fun X => e ∈ X) d2 he.
  have eqU := trans (u2 _ e) (fequal (fun f => uncn #|Δ0| (decl_type dd) f e) (trans fd (sym fb))).
  have eqM := m2 e.
  have hx0 := transpS (fun Y => _ ∈ g_ind g ind' u v Y) eqM (transpS (fun X => X ∈ g_ind g ind' u v _) eqU hx).
  have r := h #|l1| dd Δ0 ind' u' args0 s0 hq hbd hdec0 hind e he0 hx0.
  exact (transpS (fun Y => P _ Y _) (sym eqM) (transpS (fun X => P _ _ X) (sym eqU) r)).
Qed.

Lemma container_model_zeta {cf : checker_flags} Σ g (modeled : realized_env_model Σ g)
  (declared : declared_minductive Σ kn md) φ u (instance : consistent_instance_ext (Σ, φ) md.(ind_universes) u)
  v (valid : satisfies v (global_ext_constraints (Σ, φ))) (hzr : zt_block_recarg_ok kn md) :
  container_model g kn md' u v.
Proof.
  split.
  - exact (rm_ok _ _ modeled).
  - unfold iblock_inst_len. rw (zt_univs kn md md' hz). exact (consistent_instance_length instance).
  - intros b' body' args hb' inf' pf'.
    destruct (zt_body_at' kn md md' hz b' body' hb') as [body [hb hzb]].
    have inf := proj1 (zb_informative kn md b' body body' hzb) inf'.
    have pf := zt_pars_fit' kn md md' hz g _ args pf'.
    exact (trans (iblock_decl_ind Σ g modeled kn md declared φ u instance v valid b' body args hb inf pf)
                 (zb_ind_sem0 kn md md' g hz u v args b' body body' hzb)).
  - intros P step' j a x hx.
    refine (iblock_decl_rec Σ g modeled kn md declared φ u instance v valid P _ j a x hx).
    intros i b k c pv iv bs hb hc hl hpv hfit hih.
    destruct (zt_body_at kn md md' hz i b hb) as [b' [hb' hzb]].
    rw -(zt_ctor_val kn md i b b' hzb k bs).
    refine (step' i b' k (mvp_zeta_ctor kn md i b c) pv iv bs hb' _ _ _ _ _).
    + rw (zt_ctor_nth kn md i b b' hzb k) hc. reflexivity.
    + rw (zt_npars kn md md' hz). exact hl.
    + rw (zt_ptel kn md md' hz). exact hpv.
    + exact (zt_fits_fwd kn md md' hz g _ pv i b b' hzb iv k bs hfit).
    + exact (zt_rec_ih_rev g u v _ P i b c pv bs (hzr i b k c hb hc) hih).
Qed.
End ZCM.

End ModelNestedContainerModel.
