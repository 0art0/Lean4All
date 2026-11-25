(* Distributed under the terms of the MIT license. *)
(** * Run 122 (T4, link L6): the joint born copy realization, both halves

    [ModelNestedBornReal.v] (run 72) proves the forward half of
      [timg j (cs ++ Is) ≡ iblock_original g (kc k) b (uc k) v (Kf k cs) Is]
    for a family of keys, with the born link [blink]: a container-fixed
    field that is a target reference denotes the container of ANOTHER key.

    This file restates the joint layer with a RANKED link [blink_r]:
    - a born link may only point to a key of strictly smaller rank
      ([rk : K -> nat]);
    - a container-fixed field may also be a reference to a body of the
      target that is no copy of a key (an ORIGINAL body, reached through a
      container parameter): it then denotes the τ-image [timg j Is] of that
      body.  This is the case of [TauCopy.tfield_corr]; [blink] has no such
      case, so [born_blocks_corr] cannot hold for a key whose container is
      instantiated with the block being defined.

    and proves BOTH halves:
    - [born_copy_fwd_r] ([⊆]): one induction on the τ relation of the
      target, as in run 72 ([bkey_fwd_step] is reused unchanged);
    - [born_copy_bwd_r] ([⊇]): strong induction on the rank of the key,
      then induction on the least fixed point of the key's container
      ([iblock_least]).  The set theory has no ∈-induction: the rank is
      what makes the induction across keys well-founded.
    - [born_copy_realization_r]: the equality.

    Nothing here is used by a gate.  No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelNestedNewInd
  ModelNestedTau ModelNestedTauCopy ModelNestedBornTau ModelNestedBornReal.

Module ModelNestedBornRealBwd (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornReal.ModelNestedBornReal Z C.
Import L.
Import Tau.
Import TauCopy.
Import BornReal.
Set Default Goal Selector "!".

Module BornRealBwd.

(** ** One key: the backward transport of the fields *)
Section BKeyB.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g)
 kc cmd selc (shc : iblock_shape cmd selc) (declared_c : declared_minductive Σ kc cmd)
 (kt : kername) (mt : mutual_inductive_body) (selt : nat -> bool) (sht : iblock_shape mt selt)
 φ v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 uc (instc : consistent_instance_ext (Σ,φ) cmd.(ind_universes) uc)
 (ut : Instance.t) (caps : nat -> nat)
 (copies : list nat) (m : nat) (Ks Bs cs : list ZFSet)
 (caps_copies : forall b j, nth_error copies b = Some j -> caps j = m)
 (cs_length : #|cs| = m)
 (Ks_length : #|Ks| = cmd.(ind_npars)) (Ks_fit : pars_fit g cmd (subst_instance_valuation uc v) Ks)
 (frec : nat -> list ZFSet -> ZFSet -> SProp).
Let wc := subst_instance_valuation uc v.
Let wt := subst_instance_valuation ut v.
Let trel := tau_rel g kt mt selt caps ut v Bs.
Local Notation bfield_corr := (bfield_corr g kc cmd selc kt mt selt v uc ut copies m cs frec).
Local Notation bfield_link := (bfield_link g kc cmd selc kt mt selt v uc m).
Local Notation bfields_corr := (bfields_corr g kc cmd selc kt mt selt v uc ut copies m cs frec).
Local Notation bctor_corr := (bctor_corr g kc cmd selc kt mt selt v uc ut copies m Ks Bs cs frec).
Local Notation bctors_corr := (bctors_corr g kc cmd selc kt mt selt v uc ut copies m Ks Bs cs frec).
Local Notation bblocks_corr := (bblocks_corr g kc cmd selc kt mt selt v uc ut copies m Ks Bs cs frec).

Lemma bctors_corr_left Cc Ct k cc : bctors_corr Cc Ct -> nth_error Cc k = Some cc ->
 match nth_error Ct k with Some ct => bctor_corr cc ct | None => FalseS end.
Proof.
 revert Ct k. induction Cc as [|c Cc IH]; intros [|t Ct] k h e; cbn in h; try (destruct h; fail).
 - destruct k; discriminate.
 - destruct h as [h1 h2]. destruct k as [|k]; cbn in e |- *; [injection e as <-; exact h1|exact (IH Ct k h2 e)].
Qed.

(** From container fields whose recursive arguments satisfy [Pc] to target
    fields in the τ relation.  [hfrec] turns a member of a linked set into
    a τ-related target value. *)
Lemma bfields_transport_bwd (Pc : nested_pred (nat * (list ZFSet * ZFSet))) :
 (forall b Is a', Pc (b,(Is,a')) -> forall j, nth_error copies b = Some j ->
    exS ZFSet (fun a => trel (j,(cs ++ Is,(a,a'))))) ->
 (forall j Is X a', frec j Is X -> a' ∈ X -> exS ZFSet (fun a => trel (j,(Is,(a,a'))))) ->
 forall Tc Tt ic it q Ec Et values',
 Forall (fun d => d.(decl_body) = None) Tc -> Forall (fun d => d.(decl_body) = None) Tt ->
 bfields_corr q Tc Tt ic it Ec Et ->
 iblock_fields g kc cmd selc uc v Pc q Ec Tc values' ->
 exS (list ZFSet) (fun values => tau_fields g kt mt selt ut v trel (q + m) Et Tt values values' ∧
   skipn m (map (interp g wt (tenv g wt Tt Et values)) it) ≡ map (interp g wc (tenv g wc Tc Ec values')) ic).
Proof.
 intros step hfrec Tc. induction Tc as [|d Tc IH]; intros [|e Tt] ic it q Ec Et values' nc nt corr fields.
 - destruct values'; [|destruct fields]. exists []. split; [constructor|exact corr].
 - destruct corr.
 - destruct corr.
 - destruct values' as [|a' values']; [destruct fields|].
   have bd := List.Forall_inv nc. have nc' := List.Forall_inv_tail nc.
   have be := List.Forall_inv nt. have nt' := List.Forall_inv_tail nt. cbn beta in bd, be.
   destruct corr as [fc rest]. destruct fields as [ff fr].
   assert (ex : exS ZFSet (fun a => tau_field g kt mt selt ut v trel (q + m) Et e.(decl_type) a a' ∧
                                   bfield_link q Ec d.(decl_type) e.(decl_type) a a')).
   { unfold BornReal.bfield_corr, BornReal.bfield_link, iblock_field, tau_field in *. fold wc wt in ff |- *.
     destruct (classify_ifield kc selc _ _ q _) as [b ic'|na s1 s2 X b ic'|] eqn:ecl;
       destruct (classify_ifield kt selt _ _ (q + m) _) as [j it'|na' s1' s2' X' j it'|] eqn:etl; try solve [destruct fc].
     + destruct fc as [cr ei].
       refine (icopy_rel_elim copies b j _ cr (fun eb => _)).
       destruct (step b _ a' ff j eb) as [a ha]. exists a. split; [|constructor].
       exact (transpS (fun Is => trel (j,(Is,(a,a')))) (sym ei) ha).
     + destruct (hfrec j _ _ a' fc ff) as [a ha].
       exists a. split; [exact ha|split; [exact ff|constructor]].
     + exists a'. split; [split; [exact (transpS (fun X => a' ∈ X) fc ff)|reflexivity]|split; [exact ff|reflexivity]]. }
   destruct ex as [a [fa lk]].
   destruct (IH Tt ic it (S q) _ _ values' nc' nt' (rest a a' lk) fr) as [values [fr' hi']].
   exists (a :: values). cbn. rewrite bd be. cbn. split; [split; [exact fa|exact fr']|exact hi'].
Qed.

(** One backward step for this key: a container constructor whose recursive
    arguments satisfy [Pc] is the translation of a target value. *)
Lemma bkey_bwd_step (Pc : nested_pred (nat * (list ZFSet * ZFSet))) :
 (forall b Is a', Pc (b,(Is,a')) -> forall j, nth_error copies b = Some j ->
    exS ZFSet (fun a => trel (j,(cs ++ Is,(a,a'))))) ->
 (forall j Is X a', frec j Is X -> a' ∈ X -> exS ZFSet (fun a => trel (j,(Is,(a,a'))))) ->
 bblocks_corr -> forall b Is y j, iblock_operator g kc cmd selc uc v Ks Pc (b,(Is,y)) ->
 nth_error copies b = Some j -> exS ZFSet (fun x => trel (j,(cs ++ Is,(x,y)))).
Proof.
 intros hstep hfrec corr b Is y j step eb. unfold iblock_operator in step; cbn in step.
 have c := corr b j eb. revert c.
 destruct (selc b) eqn:sb; [|destruct step]. destruct (selt j) eqn:st; cbn; intro c; [|destruct c].
 destruct (nth_error cmd.(ind_bodies) b) as [bc|] eqn:fb; [|destruct step].
 destruct (nth_error mt.(ind_bodies) j) as [bt|] eqn:ft; [|destruct c].
 destruct step as [k step]. destruct (nth_error bc.(ind_ctors) k) as [cc|] eqn:fk; [|destruct step].
 destruct step as [values' [fields [hi cy]]].
 have c' := bctors_corr_left _ _ k cc c fk. revert c'.
 destruct (nth_error bt.(ind_ctors) k) as [ct|] eqn:tk; intro c'; [|destruct c'].
 destruct c' as [capfix [capfit [capidx fcorr]]].
 have nc := proj2 (ibs_bodies _ _ shc b bc fb) k cc fk sb.
 have nt := proj2 (ibs_bodies _ _ sht j bt ft) k ct tk st.
 destruct (bcopy_tele g kt mt selt v ut m Bs cs cs_length _ nt capfit) as [Tl [n1 n2]].
 destruct (bfields_transport_bwd Pc hstep hfrec _ _ _ _ 0 _ _ values' nc n2 fcorr fields) as [v2 [f2 hi2]].
 assert (ftot : tau_fields g kt mt selt ut v trel 0 (penv g wt mt Bs) (List.rev ct.(cstr_args)) (cs ++ v2) (cs ++ values')).
 { rewrite -(firstn_skipn m (List.rev ct.(cstr_args))).
   apply (tau_fields_join g kt mt selt ut v trel _ n1 _ 0 _ cs cs v2 values' (capfit trel)).
   rewrite -Tl Nat.add_0_r. exact f2. }
 exists ⟨tag k;enc (cs ++ v2)⟩.
 apply (nested_lfp_closed _ (tau_operator_mono g kt mt selt caps ut v Bs)).
 unfold tau_operator; cbn. rewrite st ft. exists k. rewrite tk. exists (cs ++ v2), (cs ++ values').
 split; [exact ftot|split; [|split; [reflexivity|]]].
 - have lv := fstS (tau_fields_length _ _ _ _ _ _ _ _ _ _ _ _ ftot).
   have e1 := capidx (cs ++ v2) lv. rewrite (bcopy_firstn m cs cs_length) in e1.
   rewrite -(firstn_skipn m (cindices g (subst_instance_valuation ut v) mt ct Bs (cs ++ v2))).
   refine (fequal2 (fun l1 l2 : list ZFSet => l1 ++ l2) e1 _).
   refine (trans _ hi). refine (trans _ hi2).
   unfold cindices, ctel. fold wt.
   rewrite (bcopy_tenv g mt v ut m Bs _ (cs ++ v2) n1 Tl) (bcopy_firstn m cs cs_length) (bcopy_skipn m cs cs_length). reflexivity.
 - rewrite (caps_copies b j eb) (bcopy_skipn m cs cs_length). exact cy.
Qed.

(** The backward half for one key, given the link elimination [hfrec]. *)
Lemma bkey_bwd :
 (forall j Is X a', frec j Is X -> a' ∈ X -> exS ZFSet (fun a => trel (j,(Is,(a,a'))))) ->
 bblocks_corr -> forall bx, nested_lfp (iblock_operator g kc cmd selc uc v Ks) bx ->
 forall j, nth_error copies bx.1 = Some j -> exS ZFSet (fun x => trel (j,(cs ++ bx.2.1,(x,bx.2.2)))).
Proof.
 intros hfrec corr.
 refine (nested_lfp_least _ (fun bx => forall j, nth_error copies bx.1 = Some j ->
   exS ZFSet (fun x => trel (j,(cs ++ bx.2.1,(x,bx.2.2))))) _).
 intros [b [Is y]] step j eb. cbn in eb |- *.
 exact (bkey_bwd_step (fun bx => forall j, nth_error copies bx.1 = Some j ->
   exS ZFSet (fun x => trel (j,(cs ++ bx.2.1,(x,bx.2.2))))) (fun b0 Is0 a' h j0 e0 => h j0 e0) hfrec corr b Is y j step eb).
Qed.
End BKeyB.

(** ** All keys at once, with ranks *)
Section JointR.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g)
 {Σ0 : global_env} (wellformed : wf Σ0) (heq0 : Σ0.(universes) = Σ.(universes))
 (kt : kername) (mt : mutual_inductive_body) (selt : nat -> bool) (sht : iblock_shape mt selt)
 (declared_t : declared_minductive Σ kt mt)
 φ v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 (ut : Instance.t) (instt : consistent_instance_ext (Σ,φ) mt.(ind_universes) ut)
 (caps : nat -> nat) (nopi : tau_nopib kt mt selt = true)
 (Bs : list ZFSet) (Bs_length : #|Bs| = mt.(ind_npars))
 (Bs_fit : pars_fit g mt (subst_instance_valuation ut v) Bs)
 (K : Set) (kc : K -> kername) (cmd : K -> mutual_inductive_body) (selc : K -> nat -> bool)
 (shc : forall k, iblock_shape (cmd k) (selc k)) (declared_c : forall k, declared_minductive Σ (kc k) (cmd k))
 (uc : K -> Instance.t) (instc : forall k, consistent_instance_ext (Σ,φ) (cmd k).(ind_universes) (uc k))
 (copies : K -> list nat) (m : K -> nat)
 (caps_copies : forall k b j, nth_error (copies k) b = Some j -> caps j = m k)
 (Kf : K -> list ZFSet -> list ZFSet) (adm : K -> list ZFSet -> SProp)
 (adm_length : forall k cs, adm k cs -> #|cs| ≡ m k)
 (Kf_length : forall k cs, adm k cs -> #|Kf k cs| ≡ (cmd k).(ind_npars))
 (Kf_fit : forall k cs, adm k cs -> pars_fit g (cmd k) (subst_instance_valuation (uc k) v) (Kf k cs))
 (rk : K -> nat).

Let trel := tau_rel g kt mt selt caps ut v Bs.
Let timg := tau_img g kt mt selt caps ut v Bs.

Lemma timg_intro j Is x y : selt j = true -> trel (j,(Is,(x,y))) -> y ∈ timg j Is.
Proof.
 intros sj r.
 apply (sndS (tau_img_spec Σ g modeled kt mt selt sht declared_t φ ut instt v valid caps nopi wellformed heq0 Bs Is j y Bs_length sj)).
 exists x. split; [|exact r].
 apply (sndS (iblock_fixed_point Σ g modeled kt mt selt sht declared_t φ ut instt v valid Bs Is j x Bs_length Bs_fit sj)).
 exact (tau_domain g kt mt selt caps ut v Bs _ r).
Qed.
Lemma timg_elim j Is y : selt j = true -> y ∈ timg j Is -> exS ZFSet (fun x => trel (j,(Is,(x,y)))).
Proof.
 intros sj h.
 destruct (fstS (tau_img_spec Σ g modeled kt mt selt sht declared_t φ ut instt v valid caps nopi wellformed heq0 Bs Is j y Bs_length sj) h)
   as [x [_ r]].
 exists x. exact r.
Qed.

(** The ranked link of a container-fixed field that is a target reference
    [j] at arguments [Is], denoting [X]: either the container of a key of
    rank below [n] whose copy is [j], or the τ-image of the body [j].
    [rk k' < n] is written [S (rk k') - n ≡ 0] to live in [SProp]. *)
Definition blink_r (n : nat) (j : nat) (Is : list ZFSet) (X : ZFSet) : SProp :=
 exS K (fun k' => exS nat (fun b' => exS (list ZFSet) (fun cs' => exS (list ZFSet) (fun Is' =>
   (S (rk k') - n ≡ 0) ∧ (icopy_rel (copies k') b' j ∧ (adm k' cs' ∧ (Is ≡ cs' ++ Is' ∧
   X ≡ iblock_original g (kc k') b' (uc k') v (Kf k' cs') Is')))))))
 ∨ ((if selt j then TrueS else FalseS) ∧ X ≡ timg j Is).

(** The ranked certificate: every key, at every admissible capture,
    corresponds block-wise to the target; its born fields point to keys of
    smaller rank or to bodies read through their τ-image. *)
Definition born_blocks_corr_r : SProp := forall k cs (h : adm k cs),
 bblocks_corr g (kc k) (cmd k) (selc k) kt mt selt v (uc k) ut (copies k) (m k) (Kf k cs) Bs cs (blink_r (rk k)).

Definition born_fwd_pred_r (p : tau_point) : SProp := forall k cs b Is, adm k cs ->
 nth_error (copies k) b = Some p.1 -> p.2.1 ≡ cs ++ Is -> p.2.2.2 ∈ iblock_original g (kc k) b (uc k) v (Kf k cs) Is.

Theorem born_copy_fwd_r : born_blocks_corr_r -> forall p, trel p -> born_fwd_pred_r p.
Proof.
 intros corr.
 apply (nested_lfp_ind _ (tau_operator_mono g kt mt selt caps ut v Bs) born_fwd_pred_r).
 intros [j [I [x y]]] step k cs b Is ad eb eI. cbn in eb, eI |- *.
 refine (bkey_fwd_step Σ g modeled (kc k) (cmd k) (selc k) (shc k) (declared_c k) kt mt selt sht φ v valid
   (uc k) (instc k) ut caps (copies k) (m k) (Kf k cs) Bs cs (caps_copies k)
   (eqS_nat _ _ (adm_length k cs ad)) (eqS_nat _ _ (Kf_length k cs ad)) (Kf_fit k cs ad) (blink_r (rk k))
   (fun p => nested_lfp (tau_operator g kt mt selt caps ut v Bs) p ∧ born_fwd_pred_r p) _ _ (corr k cs ad)
   j I x y b Is step eb eI).
 - intros j0 Is0 a a' h b0 Is1 e0 e1. exact (sndS h k cs b0 Is1 ad e0 e1).
 - intros j0 Is0 a a' X [[k' [b' [cs' [Is' [_ [cr [ad' [ei ex]]]]]]]]|[sj ex]] h.
   + refine (icopy_rel_elim (copies k') b' j0 _ cr (fun eb' => _)).
     apply (transpS (fun Y => a' ∈ Y) (sym ex)). exact (sndS h k' cs' b' Is' ad' eb' ei).
   + destruct (selt j0) eqn:sj'; [|destruct sj].
     apply (transpS (fun Y => a' ∈ Y) (sym ex)). exact (timg_intro j0 Is0 a a' sj' (fstS h)).
Qed.

(** The backward half: strong induction on the rank of the key, then
    induction on the least fixed point of its container. *)
Theorem born_copy_bwd_r : born_blocks_corr_r -> forall n k, rk k < n -> forall cs b j Is y, adm k cs ->
 nth_error (copies k) b = Some j -> y ∈ iblock_original g (kc k) b (uc k) v (Kf k cs) Is ->
 exS ZFSet (fun x => trel (j,(cs ++ Is,(x,y)))).
Proof.
 intros corr n. induction n as [|n IH]; intros k hk cs b j Is y ad eb member; [lia|].
 have c := corr k cs ad b j eb. revert c.
 destruct (selc k b) eqn:sb; [intros _|intros []].
 have lfp := iblock_least Σ g modeled (kc k) (cmd k) (selc k) (shc k) (declared_c k) φ (uc k) (instc k) v valid
   (Kf k cs) Is b y (eqS_nat _ _ (Kf_length k cs ad)) sb member.
 refine (bkey_bwd g (kc k) (cmd k) (selc k) (shc k) kt mt selt sht v (uc k) ut caps (copies k) (m k) (Kf k cs) Bs cs
   (caps_copies k) (eqS_nat _ _ (adm_length k cs ad)) (blink_r (rk k)) _ (corr k cs ad) (b,(Is,y)) lfp j eb).
 intros j0 Is0 X a' [[k' [b' [cs' [Is' [lt [cr [ad' [ei ex]]]]]]]]|[sj ex]] ha.
 - refine (icopy_rel_elim (copies k') b' j0 _ cr (fun eb' => _)).
   have lt' := eqS_nat _ _ lt.
   destruct (IH k' ltac:(lia) cs' b' j0 Is' a' ad' eb' (transpS (fun Y => a' ∈ Y) ex ha)) as [a r].
   exists a. exact (transpS (fun l => trel (j0,(l,(a,a')))) (sym ei) r).
 - destruct (selt j0) eqn:sj'; [|destruct sj].
   exact (timg_elim j0 Is0 a' sj' (transpS (fun Y => a' ∈ Y) ex ha)).
Qed.

(** Copy = container, for every key of the family. *)
Theorem born_copy_realization_r k cs b j Is : born_blocks_corr_r -> adm k cs ->
 nth_error (copies k) b = Some j -> timg j (cs ++ Is) ≡ iblock_original g (kc k) b (uc k) v (Kf k cs) Is.
Proof.
 intros corr ad eb. have c := corr k cs ad b j eb. revert c.
 destruct (selc k b) eqn:sb; [|intros []]. destruct (selt j) eqn:st; intro c; [|destruct c].
 apply ZFext; intros y member.
 - destruct (timg_elim j _ y st member) as [x r].
   exact (born_copy_fwd_r corr _ r k cs b Is ad eb (eqS_refl _)).
 - destruct (born_copy_bwd_r corr (S (rk k)) k ltac:(lia) cs b j Is y ad eb member) as [x r].
   exact (timg_intro j _ x y st r).
Qed.

End JointR.

End BornRealBwd.
End ModelNestedBornRealBwd.
