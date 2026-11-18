(* Distributed under the terms of the MIT license. *)
(** * Run 72: the joint born copy realization, forward half

    [born_copy_realization] (approved run 72) states, for ALL keys of a
    born table at once, that the τ-image of a copy is the container:
      [timg j (cs ++ Is) ≡ iblock_original g (kc k) b (uc k) v (Kf k cs) Is].

    This file proves the FORWARD half ([⊆], [born_copy_fwd]) abstractly,
    for an arbitrary key type [K] with per-key container data, by ONE
    induction on the target block's τ relation (τ on the target is
    block-level).  It generalises [TauCopy.tau_copy_fwd]: a container field
    that is FIXED for its own container but a target reference [ik_rec j it]
    (a born field pointing to the copy of ANOTHER key, e.g. Rose/Box) is
    linked by [flink]: some key [k'] with captures [cs'] has its copy [b']
    at [j], the target arguments are [cs' ++ Is'] and the container field
    denotes [iblock_original (kc k') b' (uc k') v (Kf k' cs') Is'].

    The BACKWARD half ([⊇]) is NOT proved: see the run 72 handoff block
    (it needs induction on the values of a container that is itself nested,
    e.g. [Rose] over [Box], which the realized-model record does not
    provide: [rm_rec] / [iblock_least] only cover direct recursion and the
    set theory has no ∈-induction).

    No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelNestedNewInd
  ModelNestedTau ModelNestedTauCopy ModelNestedBornTau.

Module ModelNestedBornReal (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornTau.ModelNestedBornTau Z C.
Import L.
Import Tau.
Import TauCopy.
Set Default Goal Selector "!".

Module BornReal.

(** ** One key: the field correspondence with a link for born fields *)
Section BKey.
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

(** The field correspondence; a container-fixed field that is a target
    reference is related by [frec] (instead of [TauCopy]'s
    [interp tc ≡ timg j _]). *)
Definition bfield_corr q (Ec Et : nat -> ZFSet) (tc tt : term) : SProp :=
 match classify_ifield kc selc (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) q tc,
       classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + m) tt with
 | ik_rec b ic, ik_rec j it => icopy_rel copies b j ∧ map (interp g wt Et) it ≡ cs ++ map (interp g wc Ec) ic
 | ik_fixed, ik_rec j it => frec j (map (interp g wt Et) it) (interp g wc Ec tc)
 | ik_fixed, ik_fixed => interp g wc Ec tc ≡ interp g wt Et tt
 | _, _ => FalseS
 end.
Definition bfield_link q (Ec : nat -> ZFSet) (tc tt : term) (a a' : ZFSet) : SProp :=
 match classify_ifield kc selc (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) q tc with
 | ik_fixed => (a' ∈ interp g wc Ec tc) ∧
     match classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + m) tt with
     | ik_fixed => a' ≡ a
     | _ => TrueS
     end
 | _ => TrueS
 end.
Fixpoint bfields_corr q (Tc Tt : context) (ic it : list term) (Ec Et : nat -> ZFSet) : SProp :=
 match Tc, Tt with
 | [], [] => skipn m (map (interp g wt Et) it) ≡ map (interp g wc Ec) ic
 | c :: Tc, t :: Tt => bfield_corr q Ec Et c.(decl_type) t.(decl_type) ∧
    forall a a', bfield_link q Ec c.(decl_type) t.(decl_type) a a' ->
      bfields_corr (S q) Tc Tt ic it (scons a' Ec) (scons a Et)
 | _, _ => FalseS
 end.
Definition bctor_corr (cc ct : constructor_body) : SProp :=
 (forall P vs vs', tau_fields g kt mt selt ut v P 0 (penv g wt mt Bs) (firstn m (List.rev ct.(cstr_args))) vs vs' ->
    vs' ≡ vs) ∧
 ((forall P, tau_fields g kt mt selt ut v P 0 (penv g wt mt Bs) (firstn m (List.rev ct.(cstr_args))) cs cs) ∧
 ((forall values, #|values| ≡ #|List.rev ct.(cstr_args)| ->
    firstn m (cindices g wt mt ct Bs values) ≡ firstn m values) ∧
  bfields_corr 0 (List.rev cc.(cstr_args)) (skipn m (List.rev ct.(cstr_args))) cc.(cstr_indices) ct.(cstr_indices)
    (penv g wc cmd Ks) (tenv g wt (firstn m (List.rev ct.(cstr_args))) (penv g wt mt Bs) cs))).
Fixpoint bctors_corr (Cc Ct : list constructor_body) : SProp :=
 match Cc, Ct with
 | [], [] => TrueS
 | c :: Cc, t :: Ct => bctor_corr c t ∧ bctors_corr Cc Ct
 | _, _ => FalseS
 end.
Definition bblocks_corr : SProp := forall b j, nth_error copies b = Some j ->
 if selc b && selt j then
   match nth_error cmd.(ind_bodies) b, nth_error mt.(ind_bodies) j with
   | Some bc, Some bt => bctors_corr bc.(ind_ctors) bt.(ind_ctors)
   | _, _ => FalseS
   end
 else FalseS.

Lemma bctors_corr_right Cc Ct k ct : bctors_corr Cc Ct -> nth_error Ct k = Some ct ->
 match nth_error Cc k with Some cc => bctor_corr cc ct | None => FalseS end.
Proof.
 revert Ct k. induction Cc as [|c Cc IH]; intros [|t Ct] k h e; cbn in h; try (destruct h; fail).
 - destruct k; discriminate.
 - destruct h as [h1 h2]. destruct k as [|k]; cbn in e |- *; [injection e as <-; exact h1|exact (IH Ct k h2 e)].
Qed.

Let imem (bx : nat * (list ZFSet * ZFSet)) : SProp := bx.2.2 ∈ iblock_original g kc bx.1 uc v Ks bx.2.1.

Lemma bfields_transport_fwd (Pt : nested_pred tau_point) :
 (forall j Is a a', Pt (j,(Is,(a,a'))) -> forall b Is0, nth_error copies b = Some j -> Is ≡ cs ++ Is0 -> imem (b,(Is0,a'))) ->
 (forall j Is a a' X, frec j Is X -> Pt (j,(Is,(a,a'))) -> a' ∈ X) ->
 forall Tc Tt ic it q Ec Et values values',
 Forall (fun d => d.(decl_body) = None) Tc -> Forall (fun d => d.(decl_body) = None) Tt ->
 bfields_corr q Tc Tt ic it Ec Et ->
 tau_fields g kt mt selt ut v Pt (q + m) Et Tt values values' ->
 iblock_fields g kc cmd selc uc v imem q Ec Tc values' ∧
 skipn m (map (interp g wt (tenv g wt Tt Et values)) it) ≡ map (interp g wc (tenv g wc Tc Ec values')) ic.
Proof.
 intros step hfrec Tc. induction Tc as [|d Tc IH]; intros [|e Tt] ic it q Ec Et values values' nc nt corr fields.
 - destruct values; destruct values'; cbn in fields; try (destruct fields; fail). split; [constructor|exact corr].
 - destruct corr.
 - destruct corr.
 - destruct values as [|a values]; destruct values' as [|a' values']; cbn in fields; try (destruct fields; fail).
   inversion nc as [|? ? bd nc']; subst. inversion nt as [|? ? be nt']; subst.
   cbn. rewrite bd be. cbn.
   destruct corr as [fc rest]. destruct fields as [ff fr].
   assert (fld : iblock_field g kc cmd selc uc v imem q Ec d.(decl_type) a').
   { unfold bfield_corr, iblock_field, tau_field in *. fold wc wt in ff |- *.
     destruct (classify_ifield kc selc _ _ q _) as [b ic'|na s1 s2 X b ic'|] eqn:ecl;
       destruct (classify_ifield kt selt _ _ (q + m) _) as [j it'|na' s1' s2' X' j it'|] eqn:etl; try solve [destruct fc].
     + destruct fc as [cr ei]. exact (icopy_rel_elim copies b j _ cr (fun eb => step j _ a a' ff b _ eb ei)).
     + exact (hfrec j _ a a' _ fc ff).
     + destruct ff as [ha ea]. apply (transpS (fun x => x ∈ _) (sym ea)). exact (transpS (fun X => a ∈ X) (sym fc) ha). }
   assert (lk : bfield_link q Ec d.(decl_type) e.(decl_type) a a').
   { unfold bfield_link, iblock_field, tau_field in *. fold wc in fld.
     destruct (classify_ifield kc selc _ _ q _); [constructor|constructor|].
     split; [exact fld|].
     destruct (classify_ifield kt selt _ _ (q + m) _); try constructor. exact (sndS ff). }
   destruct (IH Tt ic it (S q) _ _ values values' nc' nt' (rest a a' lk) fr) as [fr' hi'].
   split; [split; [exact fld|exact fr']|exact hi'].
Qed.

Lemma bcopy_tele (Tt : context) : Forall (fun d => d.(decl_body) = None) Tt ->
 (forall P, tau_fields g kt mt selt ut v P 0 (penv g wt mt Bs) (firstn m Tt) cs cs) ->
 (m = #|firstn m Tt|) /\ Forall (fun d => d.(decl_body) = None) (firstn m Tt) /\
 Forall (fun d => d.(decl_body) = None) (skipn m Tt).
Proof.
 intros nt capfit.
 have Tl := eqS_nat _ _ (fstS (tau_fields_length _ _ _ _ _ _ _ _ _ _ _ _ (capfit (fun _ => TrueS)))).
 rewrite cs_length in Tl. split; [exact Tl|].
 apply List.Forall_app. rewrite firstn_skipn. exact nt.
Qed.
Lemma bcopy_tenv (Tt : context) values : Forall (fun d => d.(decl_body) = None) (firstn m Tt) -> m = #|firstn m Tt| ->
 tenv g wt Tt (penv g wt mt Bs) values =
 tenv g wt (skipn m Tt) (tenv g wt (firstn m Tt) (penv g wt mt Bs) (firstn m values)) (skipn m values).
Proof.
 intros n1 Tl. have h := tenv_app_none g wt (firstn m Tt) n1 (skipn m Tt) (penv g wt mt Bs) values.
 rewrite firstn_skipn -Tl in h. exact h.
Qed.
Lemma bcopy_firstn (l : list ZFSet) : firstn m (cs ++ l) = cs.
Proof. rewrite -cs_length. apply firstn_app_len. Qed.
Lemma bcopy_skipn (l : list ZFSet) : skipn m (cs ++ l) = l.
Proof. rewrite -cs_length. apply skipn_app_len. Qed.


(** One forward step for this key: a target constructor whose recursive
    arguments satisfy [Pt] gives a member of the container. *)
Lemma bkey_fwd_step (Pt : nested_pred tau_point) :
 (forall j Is a a', Pt (j,(Is,(a,a'))) -> forall b Is0, nth_error copies b = Some j -> Is ≡ cs ++ Is0 -> imem (b,(Is0,a'))) ->
 (forall j Is a a' X, frec j Is X -> Pt (j,(Is,(a,a'))) -> a' ∈ X) ->
 bblocks_corr -> forall j I x y b Is, tau_operator g kt mt selt caps ut v Bs Pt (j,(I,(x,y))) ->
 nth_error copies b = Some j -> I ≡ cs ++ Is -> y ∈ iblock_original g kc b uc v Ks Is.
Proof.
 intros hstep hfrec corr j I x y b Is step eb eI. unfold tau_operator in step; cbn in step.
 have c := corr b j eb. revert c.
 destruct (selt j) eqn:st; [|destruct step]. destruct (selc b) eqn:sb; cbn; intro c; [|destruct c].
 destruct (nth_error mt.(ind_bodies) j) as [bt|] eqn:ft; [|destruct step].
 destruct (nth_error cmd.(ind_bodies) b) as [bc|] eqn:fb; [|destruct c].
 destruct step as [k step]. destruct (nth_error bt.(ind_ctors) k) as [ct|] eqn:tk; [|destruct step].
 destruct step as [values [values' [fields [hi [cx cy]]]]].
 have c' := bctors_corr_right _ _ k ct c tk. revert c'.
 destruct (nth_error bc.(ind_ctors) k) as [cc|] eqn:fk; intro c'; [|destruct c'].
 destruct c' as [capfix [capfit [capidx fcorr]]].
 have nc := proj2 (ibs_bodies _ _ shc b bc fb) k cc fk sb.
 have nt := proj2 (ibs_bodies _ _ sht j bt ft) k ct tk st.
 destruct (bcopy_tele _ nt capfit) as [Tl [n1 n2]].
 destruct (tau_fields_length _ _ _ _ _ _ _ _ _ _ _ _ fields) as [lv lv'].
 assert (ecap : firstn m values ≡ cs).
 { refine (trans (sym (capidx values lv)) _). refine (trans (fequal (firstn m) (trans hi eI)) _).
   rewrite bcopy_firstn. reflexivity. }
 have fields2 := fields. rewrite -(firstn_skipn m (List.rev ct.(cstr_args))) in fields2.
 destruct (tau_fields_split g kt mt selt ut v _ _ n1 _ 0 _ values values' fields2) as [f1 f2].
 rewrite -Tl in f1. rewrite -Tl Nat.add_0_r in f2.
 have f2' := transpS (fun l => tau_fields g kt mt selt ut v _ m
   (tenv g wt (firstn m (List.rev ct.(cstr_args))) (penv g wt mt Bs) l) (skipn m (List.rev ct.(cstr_args)))
   (skipn m values) (skipn m values')) ecap f2.
 destruct (bfields_transport_fwd Pt hstep hfrec _ _ _ _ 0 _ _ _ _ nc n2 fcorr f2') as [fields' hi'].
 apply (iblock_closed Σ g modeled kc cmd selc shc declared_c φ uc instc v valid Ks Ks_length Ks_fit (b,(Is,y))).
 unfold iblock_operator; cbn. rewrite sb fb. exists k. rewrite fk. exists (skipn m values').
 split; [exact fields'|split].
 - refine (trans (sym hi') _).
   apply (transpS (fun l => skipn m (map (interp g wt (tenv g wt (skipn m (List.rev ct.(cstr_args)))
      (tenv g wt (firstn m (List.rev ct.(cstr_args))) (penv g wt mt Bs) l) (skipn m values))) ct.(cstr_indices)) ≡ Is) ecap).
   rewrite -(bcopy_tenv _ values n1 Tl).
   refine (trans (fequal (skipn m) (trans hi eI)) _). rewrite bcopy_skipn. reflexivity.
 - rewrite (caps_copies b j eb) in cy. exact cy.
Qed.
End BKey.

(** ** All keys at once: the forward half of [born_copy_realization]

    A family of keys [K] (abstract here; the born table in the instance),
    each with its container [kc k]/[cmd k], universe instance [uc k], copy
    list [copies k] into the ONE target block [mt], capture count [m k] and
    container parameters [Kf k cs] at admissible captures [adm k cs].  The
    born link [blink k]: a container-fixed field that is a target reference
    is the container of some key [k'] at the copy [b'] it points to. *)
Section Joint.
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
 (Kf_fit : forall k cs, adm k cs -> pars_fit g (cmd k) (subst_instance_valuation (uc k) v) (Kf k cs)).

Let trel := tau_rel g kt mt selt caps ut v Bs.
Let timg := tau_img g kt mt selt caps ut v Bs.

Definition blink (j : nat) (Is : list ZFSet) (X : ZFSet) : SProp :=
 exS K (fun k' => exS nat (fun b' => exS (list ZFSet) (fun cs' => exS (list ZFSet) (fun Is' =>
   icopy_rel (copies k') b' j ∧ (adm k' cs' ∧ (Is ≡ cs' ++ Is' ∧
   X ≡ iblock_original g (kc k') b' (uc k') v (Kf k' cs') Is')))))).

(** The joint correspondence certificate: every key, at every admissible
    capture, corresponds block-wise to the target, born fields via [blink]. *)
Definition born_blocks_corr : SProp := forall k cs (h : adm k cs),
 bblocks_corr g (kc k) (cmd k) (selc k) kt mt selt v (uc k) ut (copies k) (m k) (Kf k cs) Bs cs blink.

Definition born_fwd_pred (p : tau_point) : SProp := forall k cs b Is, adm k cs ->
 nth_error (copies k) b = Some p.1 -> p.2.1 ≡ cs ++ Is -> p.2.2.2 ∈ iblock_original g (kc k) b (uc k) v (Kf k cs) Is.

Theorem born_copy_fwd : born_blocks_corr -> forall p, trel p -> born_fwd_pred p.
Proof.
 intros corr.
 apply (nested_lfp_ind _ (tau_operator_mono g kt mt selt caps ut v Bs) born_fwd_pred).
 intros [j [I [x y]]] step k cs b Is ad eb eI. cbn in eb, eI |- *.
 refine (bkey_fwd_step Σ g modeled (kc k) (cmd k) (selc k) (shc k) (declared_c k) kt mt selt sht φ v valid
   (uc k) (instc k) ut caps (copies k) (m k) (Kf k cs) Bs cs (caps_copies k)
   (eqS_nat _ _ (adm_length k cs ad)) (eqS_nat _ _ (Kf_length k cs ad)) (Kf_fit k cs ad) blink
   (fun p => nested_lfp (tau_operator g kt mt selt caps ut v Bs) p ∧ born_fwd_pred p) _ _ (corr k cs ad)
   j I x y b Is step eb eI).
 - intros j0 Is0 a a' h b0 Is1 e0 e1. exact (sndS h k cs b0 Is1 ad e0 e1).
 - intros j0 Is0 a a' X [k' [b' [cs' [Is' [cr [ad' [ei ex]]]]]]] h.
   refine (icopy_rel_elim (copies k') b' j0 _ cr (fun eb' => _)).
   apply (transpS (fun Y => a' ∈ Y) (sym ex)). exact (sndS h k' cs' b' Is' ad' eb' ei).
Qed.

(** The forward inclusion on τ-images: [timg j (cs ++ Is) ⊆ container]. *)
Corollary born_copy_img_fwd k cs b j Is y : born_blocks_corr -> adm k cs -> nth_error (copies k) b = Some j ->
 selt j = true -> y ∈ timg j (cs ++ Is) -> y ∈ iblock_original g (kc k) b (uc k) v (Kf k cs) Is.
Proof.
 intros corr ad eb sj member.
 destruct (fstS (tau_img_spec Σ g modeled kt mt selt sht declared_t φ ut instt v valid caps nopi wellformed heq0
   Bs (cs ++ Is) j y Bs_length sj) member) as [x [_ r]].
 exact (born_copy_fwd corr _ r k cs b Is ad eb (eqS_refl _)).
Qed.
End Joint.

End BornReal.
End ModelNestedBornReal.
