(** * The τ-realization of a copy with captures (milestone G6b, option S1)

    A copy of a container under a key with [m] captured variables has the
    captures as [m] leading fixed fields and as [m] leading result indices.
    This file proves, generically, that the τ-image ([ModelNestedTau.v]) of
    such a copy at index values [cs ++ Is] is the container body at the
    parameter values [Ks] and index values [Is], from a semantic field
    correspondence between the container constructors (read at [Ks]) and the
    copy constructors (read below the capture values [cs]):

    - a recursive field of the container corresponds to a recursive field
      into the corresponding copy, at the index values [cs ++ _];
    - a fixed field of the container corresponds either to a fixed field of
      the copy with the same denotation, or to a recursive field of the copy
      into the block (a β-field [P n] read at [P := fun _ => Tree]) whose
      τ-image family is the denotation of the container field.

    [tau_copy_fwd], [tau_copy_bwd], [tau_copy_realization].
    No axiom, no admitted statement. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.SetModel Require Import SetTheory SetLogic NestedFixedPoint ModelSets ModelPCUICLemmas ModelInterp.
From MetaRocq.SetModel Require Import ModelSound ModelGlobal ModelInductive.
From MetaRocq.SetModel Require Import ModelNestedBlockRealization ModelNestedIndexedRealization ModelNestedNewInd
  ModelNestedTau.

Module ModelNestedTauCopy (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedTau.ModelNestedTau Z C.
Import L.
Import Tau.
Set Default Goal Selector "!".

Module TauCopy.

Lemma firstn_app_len {A} (l l' : list A) : firstn #|l| (l ++ l') = l.
Proof. induction l as [|a l IH]; cbn; [reflexivity|]. now rewrite IH. Qed.
Lemma skipn_app_len {A} (l l' : list A) : skipn #|l| (l ++ l') = l'.
Proof. induction l as [|a l IH]; cbn; [reflexivity|exact IH]. Qed.

Lemma tenv_app_none g w (T1 : context) : Forall (fun d => d.(decl_body) = None) T1 ->
 forall T2 E vals, tenv g w (T1 ++ T2) E vals = tenv g w T2 (tenv g w T1 E (firstn #|T1| vals)) (skipn #|T1| vals).
Proof.
 induction 1 as [|d T1 body _ IH]; intros T2 E vals; cbn; [reflexivity|].
 rewrite body. destruct vals as [|a vals]; cbn.
 - rewrite IH. rewrite firstn_nil skipn_nil. reflexivity.
 - exact (IH _ _ _).
Qed.

Lemma tau_fields_split {cf : checker_flags} g kn md sel u v P (T1 : context) :
 Forall (fun d => d.(decl_body) = None) T1 -> forall T2 q E vals vals',
 tau_fields g kn md sel u v P q E (T1 ++ T2) vals vals' ->
 tau_fields g kn md sel u v P q E T1 (firstn #|T1| vals) (firstn #|T1| vals') ∧
 tau_fields g kn md sel u v P (#|T1| + q) (tenv g (subst_instance_valuation u v) T1 E (firstn #|T1| vals)) T2
   (skipn #|T1| vals) (skipn #|T1| vals').
Proof.
 induction 1 as [|d T1 body _ IH]; intros T2 q E vals vals' h.
 - cbn. split; [constructor|exact h].
 - destruct vals as [|a vals]; destruct vals' as [|a' vals']; cbn in h; try (destruct h; fail).
   destruct h as [hf hr]. destruct (IH T2 (S q) (scons a E) vals vals' hr) as [h1 h2].
   cbn. rewrite body. cbn. split; [split; [exact hf|exact h1]|].
   rewrite Nat.add_succ_r in h2. exact h2.
Qed.
Lemma tau_fields_join {cf : checker_flags} g kn md sel u v P (T1 : context) :
 Forall (fun d => d.(decl_body) = None) T1 -> forall T2 q E v1 v1' v2 v2',
 tau_fields g kn md sel u v P q E T1 v1 v1' ->
 tau_fields g kn md sel u v P (#|T1| + q) (tenv g (subst_instance_valuation u v) T1 E v1) T2 v2 v2' ->
 tau_fields g kn md sel u v P q E (T1 ++ T2) (v1 ++ v2) (v1' ++ v2').
Proof.
 induction 1 as [|d T1 body _ IH]; intros T2 q E v1 v1' v2 v2' h1 h2.
 - destruct v1; destruct v1'; cbn in h1; try (destruct h1; fail). exact h2.
 - destruct v1 as [|a v1]; destruct v1' as [|a' v1']; cbn in h1; try (destruct h1; fail).
   destruct h1 as [hf hr]. cbn in h2. rewrite body in h2. cbn in h2. cbn. split; [exact hf|].
   apply (IH T2 (S q) (scons a E) v1 v1' v2 v2' hr). rewrite Nat.add_succ_r. exact h2.
Qed.

(** ** The field correspondence, generic in the link of born fields
    (run 137: moved here from [ModelNestedBornReal]; [TCopy]'s [tfield_corr]
    family is its instance at the τ-image link [X ≡ timg j Is]). *)
Section BCorr.
Context {cf : checker_flags} (g : genv) (kc : kername) (cmd : mutual_inductive_body) (selc : nat -> bool)
 (kt : kername) (mt : mutual_inductive_body) (selt : nat -> bool) (v : valuation) (uc ut : Instance.t)
 (copies : list nat) (m : nat) (Ks Bs cs : list ZFSet) (frec : nat -> list ZFSet -> ZFSet -> SProp).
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

Lemma bctors_corr_left Cc Ct k cc : bctors_corr Cc Ct -> nth_error Cc k = Some cc ->
 match nth_error Ct k with Some ct => bctor_corr cc ct | None => FalseS end.
Proof.
 revert Ct k. induction Cc as [|c Cc IH]; intros [|t Ct] k h e; cbn in h; try (destruct h; fail).
 - destruct k; discriminate.
 - destruct h as [h1 h2]. destruct k as [|k]; cbn in e |- *; [injection e as <-; exact h1|exact (IH Ct k h2 e)].
Qed.
End BCorr.

Section TCopy.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g) {Σ0 : global_env} (wellformed : wf Σ0) (heq0 : Σ0.(universes) = Σ.(universes))
 kc cmd selc (shc : iblock_shape cmd selc) (declared_c : declared_minductive Σ kc cmd)
 kt mt selt (sht : iblock_shape mt selt) (declared_t : declared_minductive Σ kt mt)
 φ v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 uc (instc : consistent_instance_ext (Σ,φ) cmd.(ind_universes) uc)
 ut (instt : consistent_instance_ext (Σ,φ) mt.(ind_universes) ut)
 (caps : nat -> nat) (nopi : tau_nopib kt mt selt = true)
 (copies : list nat) (m : nat) (Ks Bs cs : list ZFSet)
 (caps_copies : forall b j, nth_error copies b = Some j -> caps j = m)
 (cs_length : #|cs| = m)
 (Ks_length : #|Ks| = cmd.(ind_npars)) (Ks_fit : pars_fit g cmd (subst_instance_valuation uc v) Ks)
 (Bs_length : #|Bs| = mt.(ind_npars)) (Bs_fit : pars_fit g mt (subst_instance_valuation ut v) Bs).
Let wc := subst_instance_valuation uc v.
Let wt := subst_instance_valuation ut v.
Let trel := tau_rel g kt mt selt caps ut v Bs.
Let timg := tau_img g kt mt selt caps ut v Bs.
Let clfp := nested_lfp (iblock_operator g kc cmd selc uc v Ks).

Lemma tau_img_intro j Is x y : selt j = true -> trel (j,(Is,(x,y))) -> y ∈ timg j Is.
Proof.
 intros sj r.
 apply (sndS (tau_img_spec Σ g modeled kt mt selt sht declared_t φ ut instt v valid caps nopi wellformed heq0 Bs Is j y Bs_length sj)).
 exists x. split; [|exact r].
 apply (sndS (iblock_fixed_point Σ g modeled kt mt selt sht declared_t φ ut instt v valid Bs Is j x Bs_length Bs_fit sj)).
 exact (tau_domain g kt mt selt caps ut v Bs _ r).
Qed.
Lemma tau_img_elim j Is y : selt j = true -> y ∈ timg j Is -> exS ZFSet (fun x => trel (j,(Is,(x,y)))).
Proof.
 intros sj h.
 destruct (fstS (tau_img_spec Σ g modeled kt mt selt sht declared_t φ ut instt v valid caps nopi wellformed heq0 Bs Is j y Bs_length sj) h)
   as [x [_ r]].
 exists x. exact r.
Qed.

(** ** The field correspondence: the generic one ([BCorr]) at the τ-image
    link (run 137). *)
Let tfrec (j : nat) (Is : list ZFSet) (X : ZFSet) : SProp := X ≡ timg j Is.
Definition tfield_corr := bfield_corr g kc cmd selc kt mt selt v uc ut copies m cs tfrec.
Definition tfield_link := bfield_link g kc cmd selc kt mt selt v uc m.
Definition tfields_corr := bfields_corr g kc cmd selc kt mt selt v uc ut copies m cs tfrec.
Definition tctor_corr := bctor_corr g kc cmd selc kt mt selt v uc ut copies m Ks Bs cs tfrec.
Definition tctors_corr := bctors_corr g kc cmd selc kt mt selt v uc ut copies m Ks Bs cs tfrec.
Definition tblocks_corr := bblocks_corr g kc cmd selc kt mt selt v uc ut copies m Ks Bs cs tfrec.
Definition tctors_corr_left := bctors_corr_left g kc cmd selc kt mt selt v uc ut copies m Ks Bs cs tfrec.
Definition tctors_corr_right := bctors_corr_right g kc cmd selc kt mt selt v uc ut copies m Ks Bs cs tfrec.

Lemma tfields_transport_fwd (Pc : nested_pred (nat * (list ZFSet * ZFSet))) (Pt : nested_pred tau_point) :
 (forall j Is a a', Pt (j,(Is,(a,a'))) -> forall b Is0, nth_error copies b = Some j -> Is ≡ cs ++ Is0 -> Pc (b,(Is0,a'))) ->
 (forall j Is a a', Pt (j,(Is,(a,a'))) -> trel (j,(Is,(a,a')))) ->
 forall Tc Tt ic it q Ec Et values values',
 Forall (fun d => d.(decl_body) = None) Tc -> Forall (fun d => d.(decl_body) = None) Tt ->
 tfields_corr q Tc Tt ic it Ec Et ->
 tau_fields g kt mt selt ut v Pt (q + m) Et Tt values values' ->
 iblock_fields g kc cmd selc uc v Pc q Ec Tc values' ∧
 skipn m (map (interp g wt (tenv g wt Tt Et values)) it) ≡ map (interp g wc (tenv g wc Tc Ec values')) ic.
Proof.
 intros step dom Tc. induction Tc as [|d Tc IH]; intros [|e Tt] ic it q Ec Et values values' nc nt corr fields.
 - destruct values; destruct values'; cbn in fields; try (destruct fields; fail). split; [constructor|exact corr].
 - destruct corr.
 - destruct corr.
 - destruct values as [|a values]; destruct values' as [|a' values']; cbn in fields; try (destruct fields; fail).
   inversion nc as [|? ? bd nc']; subst. inversion nt as [|? ? be nt']; subst.
   cbn. rewrite bd be. cbn.
   destruct corr as [fc rest]. destruct fields as [ff fr].
   assert (fld : iblock_field g kc cmd selc uc v Pc q Ec d.(decl_type) a').
   { unfold tfield_corr, bfield_corr, iblock_field, tau_field in *. fold wc wt in ff |- *.
     destruct (classify_ifield kc selc _ _ q _) as [b ic'|na s1 s2 X b ic'|] eqn:ecl;
       destruct (classify_ifield kt selt _ _ (q + m) _) as [j it'|na' s1' s2' X' j it'|] eqn:etl; try solve [destruct fc].
     + destruct fc as [cr ei]. exact (icopy_rel_elim copies b j _ cr (fun eb => step j _ a a' ff b _ eb ei)).
     + have sj := proj2 (classify_irec_spec _ _ _ _ _ _ _ _ etl).
       apply (transpS (fun X => a' ∈ X) (sym fc)). exact (tau_img_intro j _ a a' sj (dom _ _ _ _ ff)).
     + destruct ff as [ha ea]. apply (transpS (fun x => x ∈ _) (sym ea)). exact (transpS (fun X => a ∈ X) (sym fc) ha). }
   assert (lk : tfield_link q Ec d.(decl_type) e.(decl_type) a a').
   { unfold tfield_link, bfield_link, iblock_field, tau_field in *. fold wc in fld.
     destruct (classify_ifield kc selc _ _ q _); [constructor|constructor|].
     split; [exact fld|].
     destruct (classify_ifield kt selt _ _ (q + m) _); try constructor. exact (sndS ff). }
   destruct (IH Tt ic it (S q) _ _ values values' nc' nt' (rest a a' lk) fr) as [fr' hi'].
   split; [split; [exact fld|exact fr']|exact hi'].
Qed.

Lemma tfields_transport_bwd (Pc : nested_pred (nat * (list ZFSet * ZFSet))) :
 (forall b Is a', Pc (b,(Is,a')) -> forall j, nth_error copies b = Some j ->
    exS ZFSet (fun a => trel (j,(cs ++ Is,(a,a'))))) ->
 forall Tc Tt ic it q Ec Et values',
 Forall (fun d => d.(decl_body) = None) Tc -> Forall (fun d => d.(decl_body) = None) Tt ->
 tfields_corr q Tc Tt ic it Ec Et ->
 iblock_fields g kc cmd selc uc v Pc q Ec Tc values' ->
 exS (list ZFSet) (fun values => tau_fields g kt mt selt ut v trel (q + m) Et Tt values values' ∧
   skipn m (map (interp g wt (tenv g wt Tt Et values)) it) ≡ map (interp g wc (tenv g wc Tc Ec values')) ic).
Proof.
 intros step Tc. induction Tc as [|d Tc IH]; intros [|e Tt] ic it q Ec Et values' nc nt corr fields.
 - destruct values'; [|destruct fields]. exists []. split; [constructor|exact corr].
 - destruct corr.
 - destruct corr.
 - destruct values' as [|a' values']; [destruct fields|].
   inversion nc as [|? ? bd nc']; subst. inversion nt as [|? ? be nt']; subst.
   destruct corr as [fc rest]. destruct fields as [ff fr].
   assert (ex : exS ZFSet (fun a => tau_field g kt mt selt ut v trel (q + m) Et e.(decl_type) a a' ∧
                                   tfield_link q Ec d.(decl_type) e.(decl_type) a a')).
   { unfold tfield_corr, tfield_link, bfield_corr, bfield_link, iblock_field, tau_field in *. fold wc wt in ff |- *.
     destruct (classify_ifield kc selc _ _ q _) as [b ic'|na s1 s2 X b ic'|] eqn:ecl;
       destruct (classify_ifield kt selt _ _ (q + m) _) as [j it'|na' s1' s2' X' j it'|] eqn:etl; try solve [destruct fc].
     + destruct fc as [cr ei].
       refine (icopy_rel_elim copies b j _ cr (fun eb => _)).
       destruct (step b _ a' ff j eb) as [a ha]. exists a. split; [|constructor].
       exact (transpS (fun Is => trel (j,(Is,(a,a')))) (sym ei) ha).
     + have sj := proj2 (classify_irec_spec _ _ _ _ _ _ _ _ etl).
       destruct (tau_img_elim j _ a' sj (transpS (fun X => a' ∈ X) fc ff)) as [a ha].
       exists a. split; [exact ha|split; [exact ff|constructor]].
     + exists a'. split; [split; [exact (transpS (fun X => a' ∈ X) fc ff)|reflexivity]|split; [exact ff|reflexivity]]. }
   destruct ex as [a [fa lk]].
   destruct (IH Tt ic it (S q) _ _ values' nc' nt' (rest a a' lk) fr) as [values [fr' hi']].
   exists (a :: values). cbn. rewrite bd be. cbn. split; [split; [exact fa|exact fr']|exact hi'].
Qed.

(** ** The two directions *)
Lemma tcopy_tele (Tt : context) : Forall (fun d => d.(decl_body) = None) Tt ->
 (forall P, tau_fields g kt mt selt ut v P 0 (penv g wt mt Bs) (firstn m Tt) cs cs) ->
 (m = #|firstn m Tt|) /\ Forall (fun d => d.(decl_body) = None) (firstn m Tt) /\
 Forall (fun d => d.(decl_body) = None) (skipn m Tt).
Proof.
 intros nt capfit.
 have Tl := eqS_nat _ _ (fstS (tau_fields_length _ _ _ _ _ _ _ _ _ _ _ _ (capfit trel))).
 rewrite cs_length in Tl. split; [exact Tl|].
 apply List.Forall_app. rewrite firstn_skipn. exact nt.
Qed.
Lemma tcopy_tenv (Tt : context) values : Forall (fun d => d.(decl_body) = None) (firstn m Tt) -> m = #|firstn m Tt| ->
 tenv g wt Tt (penv g wt mt Bs) values =
 tenv g wt (skipn m Tt) (tenv g wt (firstn m Tt) (penv g wt mt Bs) (firstn m values)) (skipn m values).
Proof.
 intros n1 Tl. have h := tenv_app_none g wt (firstn m Tt) n1 (skipn m Tt) (penv g wt mt Bs) values.
 rewrite firstn_skipn -Tl in h. exact h.
Qed.
Lemma tcopy_firstn (l : list ZFSet) : firstn m (cs ++ l) = cs.
Proof. rewrite -cs_length. apply firstn_app_len. Qed.
Lemma tcopy_skipn (l : list ZFSet) : skipn m (cs ++ l) = l.
Proof. rewrite -cs_length. apply skipn_app_len. Qed.

Theorem tau_copy_fwd : tblocks_corr -> forall p, trel p ->
 forall b Is, nth_error copies b = Some p.1 -> p.2.1 ≡ cs ++ Is -> clfp (b,(Is,p.2.2.2)).
Proof.
 intros corr.
 apply (nested_lfp_ind _ (tau_operator_mono g kt mt selt caps ut v Bs)
   (fun p => forall b Is, nth_error copies b = Some p.1 -> p.2.1 ≡ cs ++ Is -> clfp (b,(Is,p.2.2.2)))).
 intros [j [I [x y]]] step b Is eb eI. unfold tau_operator in step; cbn in step, eb, eI |- *.
 have c := corr b j eb. revert c.
 destruct (selt j) eqn:st; [|destruct step]. destruct (selc b) eqn:sb; cbn; intro c; [|destruct c].
 destruct (nth_error mt.(ind_bodies) j) as [bt|] eqn:ft; [|destruct step].
 destruct (nth_error cmd.(ind_bodies) b) as [bc|] eqn:fb; [|destruct c].
 destruct step as [k step]. destruct (nth_error bt.(ind_ctors) k) as [ct|] eqn:tk; [|destruct step].
 destruct step as [values [values' [fields [hi [cx cy]]]]].
 have c' := tctors_corr_right _ _ k ct c tk. revert c'.
 destruct (nth_error bc.(ind_ctors) k) as [cc|] eqn:fk; intro c'; [|destruct c'].
 destruct c' as [capfix [capfit [capidx fcorr]]].
 have nc := proj2 (ibs_bodies _ _ shc b bc fb) k cc fk sb.
 have nt := proj2 (ibs_bodies _ _ sht j bt ft) k ct tk st.
 destruct (tcopy_tele _ nt capfit) as [Tl [n1 n2]].
 destruct (tau_fields_length _ _ _ _ _ _ _ _ _ _ _ _ fields) as [lv lv'].
 assert (ecap : firstn m values ≡ cs).
 { refine (trans (sym (capidx values lv)) _). refine (trans (fequal (firstn m) (trans hi eI)) _).
   rewrite tcopy_firstn. reflexivity. }
 have fields2 := fields. rewrite -(firstn_skipn m (List.rev ct.(cstr_args))) in fields2.
 destruct (tau_fields_split g kt mt selt ut v _ _ n1 _ 0 _ values values' fields2) as [f1 f2].
 rewrite -Tl in f1. rewrite -Tl Nat.add_0_r in f2.
 have f2' := transpS (fun l => tau_fields g kt mt selt ut v _ m
   (tenv g wt (firstn m (List.rev ct.(cstr_args))) (penv g wt mt Bs) l) (skipn m (List.rev ct.(cstr_args)))
   (skipn m values) (skipn m values')) ecap f2.
 destruct (tfields_transport_fwd clfp _ (fun j0 Is0 a a' h b0 Is1 e0 e1 => sndS h b0 Is1 e0 e1)
   (fun _ _ _ _ h => fstS h) _ _ _ _ 0 _ _ _ _ nc n2 fcorr f2') as [fields' hi'].
 apply (nested_lfp_closed _ (iblock_operator_mono g kc cmd selc uc v Ks)).
 unfold iblock_operator; cbn. rewrite sb fb. exists k. rewrite fk. exists (skipn m values').
 split; [exact fields'|split].
 - refine (trans (sym hi') _).
   apply (transpS (fun l => skipn m (map (interp g wt (tenv g wt (skipn m (List.rev ct.(cstr_args)))
      (tenv g wt (firstn m (List.rev ct.(cstr_args))) (penv g wt mt Bs) l) (skipn m values))) ct.(cstr_indices)) ≡ Is) ecap).
   rewrite -(tcopy_tenv _ values n1 Tl).
   refine (trans (fequal (skipn m) (trans hi eI)) _). rewrite tcopy_skipn. reflexivity.
 - rewrite (caps_copies b j eb) in cy. exact cy.
Qed.

Theorem tau_copy_bwd : tblocks_corr -> forall bx, clfp bx ->
 forall j, nth_error copies bx.1 = Some j -> exS ZFSet (fun x => trel (j,(cs ++ bx.2.1,(x,bx.2.2)))).
Proof.
 intros corr.
 refine (nested_lfp_least _ (fun bx => forall j, nth_error copies bx.1 = Some j ->
   exS ZFSet (fun x => trel (j,(cs ++ bx.2.1,(x,bx.2.2))))) _).
 intros [b [Is y]] step j eb. unfold iblock_operator in step; cbn in step, eb |- *.
 have c := corr b j eb. revert c.
 destruct (selc b) eqn:sb; [|destruct step]. destruct (selt j) eqn:st; cbn; intro c; [|destruct c].
 destruct (nth_error cmd.(ind_bodies) b) as [bc|] eqn:fb; [|destruct step].
 destruct (nth_error mt.(ind_bodies) j) as [bt|] eqn:ft; [|destruct c].
 destruct step as [k step]. destruct (nth_error bc.(ind_ctors) k) as [cc|] eqn:fk; [|destruct step].
 destruct step as [values' [fields [hi cy]]].
 have c' := tctors_corr_left _ _ k cc c fk. revert c'.
 destruct (nth_error bt.(ind_ctors) k) as [ct|] eqn:tk; intro c'; [|destruct c'].
 destruct c' as [capfix [capfit [capidx fcorr]]].
 have nc := proj2 (ibs_bodies _ _ shc b bc fb) k cc fk sb.
 have nt := proj2 (ibs_bodies _ _ sht j bt ft) k ct tk st.
 destruct (tcopy_tele _ nt capfit) as [Tl [n1 n2]].
 destruct (tfields_transport_bwd (fun bx => forall j, nth_error copies bx.1 = Some j ->
     exS ZFSet (fun x => trel (j,(cs ++ bx.2.1,(x,bx.2.2))))) (fun b0 Is0 a' h j0 e0 => h j0 e0) _ _ _ _ 0 _ _ values' nc n2 fcorr fields)
   as [v2 [f2 hi2]].
 assert (ftot : tau_fields g kt mt selt ut v trel 0 (penv g wt mt Bs) (List.rev ct.(cstr_args)) (cs ++ v2) (cs ++ values')).
 { rewrite -(firstn_skipn m (List.rev ct.(cstr_args))).
   apply (tau_fields_join g kt mt selt ut v trel _ n1 _ 0 _ cs cs v2 values' (capfit trel)).
   rewrite -Tl Nat.add_0_r. exact f2. }
 exists ⟨tag k;enc (cs ++ v2)⟩.
 apply (nested_lfp_closed _ (tau_operator_mono g kt mt selt caps ut v Bs)).
 unfold tau_operator; cbn. rewrite st ft. exists k. rewrite tk. exists (cs ++ v2), (cs ++ values').
 split; [exact ftot|split; [|split; [reflexivity|]]].
 - have lv := fstS (tau_fields_length _ _ _ _ _ _ _ _ _ _ _ _ ftot).
   have e1 := capidx (cs ++ v2) lv. rewrite tcopy_firstn in e1.
   rewrite -(firstn_skipn m (cindices g (subst_instance_valuation ut v) mt ct Bs (cs ++ v2))).
   refine (fequal2 (fun l1 l2 : list ZFSet => l1 ++ l2) e1 _).
   refine (trans _ hi). refine (trans _ hi2).
   unfold cindices, ctel. fold wt. rewrite (tcopy_tenv _ (cs ++ v2) n1 Tl) tcopy_firstn tcopy_skipn. reflexivity.
 - rewrite (caps_copies b j eb) tcopy_skipn. exact cy.
Qed.

(** The τ-image of a copy at [cs ++ Is] is the container at [Ks] and [Is]. *)
Theorem tau_copy_realization b j Is : tblocks_corr -> nth_error copies b = Some j ->
 timg j (cs ++ Is) ≡ iblock_original g kc b uc v Ks Is.
Proof.
 intros corr e. have c := corr b j e. revert c.
 destruct (selc b) eqn:sb; [|intros []]. destruct (selt j) eqn:st; intro c; [|destruct c].
 have fc := iblock_fixed_point Σ g modeled kc cmd selc shc declared_c φ uc instc v valid Ks Is b.
 apply ZFext; intros y member.
 - apply (sndS (fc y Ks_length Ks_fit sb)).
   destruct (tau_img_elim j _ y st member) as [x r].
   exact (tau_copy_fwd corr _ r b Is e (eqS_refl _)).
 - destruct (tau_copy_bwd corr _ (fstS (fc y Ks_length Ks_fit sb) member) j e) as [x r].
   exact (tau_img_intro j _ x y st r).
Qed.
End TCopy.

(** ** The source reading of an original body

    The τ-image of an original body of the compiled block is the semantics
    ([ind_sem]) of the source body in the source environment [gs], from a
    field correspondence: a recursive field of the compiled constructor
    (into an original or into a copy) corresponds to a source field whose
    denotation in [gs] is the τ-image family; a fixed field has the same
    denotation on both sides. *)
Section TSource.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g) {Σ0 : global_env} (wellformed : wf Σ0) (heq0 : Σ0.(universes) = Σ.(universes))
 kt mt selt (sht : iblock_shape mt selt) (declared_t : declared_minductive Σ kt mt)
 φ v (valid : satisfies v (global_ext_constraints (Σ,φ)))
 ut (instt : consistent_instance_ext (Σ,φ) mt.(ind_universes) ut)
 (caps : nat -> nat) (nopi : tau_nopib kt mt selt = true)
 (Bs : list ZFSet) (Bs_length : #|Bs| = mt.(ind_npars)) (Bs_fit : pars_fit g mt (subst_instance_valuation ut v) Bs)
 (gs : genv) (md : mutual_inductive_body) (us : Instance.t) (As : list ZFSet) (As_length : #|As| = md.(ind_npars))
 (i : nat) (b bt : one_inductive_body)
 (hbt : nth_error mt.(ind_bodies) i = Some bt) (si : selt i = true) (ci : caps i = 0)
 (hsort : Sort.is_propositional b.(ind_sort) = false)
 (sshape : forall k c, nth_error b.(ind_ctors) k = Some c ->
    Forall (fun d => d.(decl_body) = None) (List.rev c.(cstr_args)) /\
    context_assumptions c.(cstr_args) = #|c.(cstr_args)|).
Let ws := subst_instance_valuation us v.
Let wt := subst_instance_valuation ut v.
Let trel := tau_rel g kt mt selt caps ut v Bs.
Let timg := tau_img g kt mt selt caps ut v Bs.

Definition sfield_sem q (Es Et : nat -> ZFSet) (ts tt : term) : SProp :=
 match classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) q tt with
 | ik_rec j it => interp gs ws Es ts ≡ timg j (map (interp g wt Et) it)
 | ik_pi _ _ _ _ _ _ => FalseS
 | ik_fixed => interp gs ws Es ts ≡ interp g wt Et tt
 end.
(** A source field into the source block [ks] itself is a plain recursive
    field of the compiled constructor, with the same arguments (needed for
    the recursor of the source block). *)
Context (ks : kername).
Definition sfield_rec q (Es Et : nat -> ZFSet) (ts tt : term) : SProp :=
 forall Δ ind' u' args' s',
 PCUICInductiveRenaming.decompose_prods ts Sort.sProp = (Δ, tInd ind' u' args', s') ->
 ind'.(inductive_mind) = ks ->
 match classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) q tt with
 | ik_rec j it => #|Δ| ≡ 0 ∧ (ind'.(inductive_ind) ≡ j ∧ map (interp gs ws Es) args' ≡ Bs ++ map (interp g wt Et) it)
 | _ => FalseS
 end.
Definition sfield_corr q (Es Et : nat -> ZFSet) (ts tt : term) : SProp :=
 sfield_sem q Es Et ts tt ∧ sfield_rec q Es Et ts tt.
(** A fixed field carries the same value on both sides, and this value is
    typed by the target field (needed to type captured values). *)
Definition sfield_link q (Et : nat -> ZFSet) (tt : term) (a a' : ZFSet) : SProp :=
 match classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) q tt with
 | ik_fixed => a' ≡ a ∧ a ∈ interp g wt Et tt
 | _ => TrueS
 end.
Fixpoint sfields_corr q (Ts Tt : context) (ixs ixt : list term) (Es Et : nat -> ZFSet) : SProp :=
 match Ts, Tt with
 | [], [] => map (interp gs ws Es) ixs ≡ map (interp g wt Et) ixt
 | s :: Ts, t :: Tt => sfield_corr q Es Et s.(decl_type) t.(decl_type) ∧
    forall a a', sfield_link q Et t.(decl_type) a a' -> sfields_corr (S q) Ts Tt ixs ixt (scons a' Es) (scons a Et)
 | _, _ => FalseS
 end.
(* G7e (E4): the correspondence reads only the types of the target fields. *)
Lemma sfields_corr_types q Ts Tt Tt' ixs ixt Es Et : map decl_type Tt = map decl_type Tt' ->
  sfields_corr q Ts Tt ixs ixt Es Et -> sfields_corr q Ts Tt' ixs ixt Es Et.
Proof.
  induction Ts as [|s Ts IH] in q, Tt, Tt', Es, Et |- *; destruct Tt as [|t Tt]; destruct Tt' as [|t' Tt'];
    intros e; try discriminate; cbn [sfields_corr]; try (intros h; exact h).
  cbn in e. injection e as e1 e2. rewrite -e1. intros h. destruct h as [h1 h2]. split; [exact h1|].
  intros a a' hl. exact (IH _ _ _ _ _ e2 (h2 a a' hl)).
Qed.
Fixpoint sctors_corr (Cs Ct : list constructor_body) : SProp :=
 match Cs, Ct with
 | [], [] => TrueS
 | c :: Cs, t :: Ct =>
   sfields_corr 0 (List.rev c.(cstr_args)) (List.rev t.(cstr_args)) c.(cstr_indices) t.(cstr_indices)
     (penv gs ws md As) (penv g wt mt Bs) ∧ sctors_corr Cs Ct
 | _, _ => FalseS
 end.
Lemma sctors_corr_left Cs Ct k c : sctors_corr Cs Ct -> nth_error Cs k = Some c ->
 match nth_error Ct k with
 | Some t => sfields_corr 0 (List.rev c.(cstr_args)) (List.rev t.(cstr_args)) c.(cstr_indices) t.(cstr_indices)
     (penv gs ws md As) (penv g wt mt Bs)
 | None => FalseS end.
Proof.
 revert Ct k. induction Cs as [|c0 Cs IH]; intros [|t Ct] k h e; cbn in h; try (destruct h; fail).
 - destruct k; discriminate.
 - destruct h as [h1 h2]. destruct k as [|k]; cbn in e |- *; [injection e as <-; exact h1|exact (IH Ct k h2 e)].
Qed.
Lemma sctors_corr_right Cs Ct k t : sctors_corr Cs Ct -> nth_error Ct k = Some t ->
 match nth_error Cs k with
 | Some c => sfields_corr 0 (List.rev c.(cstr_args)) (List.rev t.(cstr_args)) c.(cstr_indices) t.(cstr_indices)
     (penv gs ws md As) (penv g wt mt Bs)
 | None => FalseS end.
Proof.
 revert Ct k. induction Cs as [|c0 Cs IH]; intros [|t0 Ct] k h e; cbn in h; try (destruct h; fail).
 - destruct k; discriminate.
 - destruct h as [h1 h2]. destruct k as [|k]; cbn in e |- *; [injection e as <-; exact h1|exact (IH Ct k h2 e)].
Qed.

Lemma sfields_fwd : forall Ts Tt ixs ixt q Es Et values values',
 Forall (fun d => d.(decl_body) = None) Ts -> Forall (fun d => d.(decl_body) = None) Tt ->
 sfields_corr q Ts Tt ixs ixt Es Et ->
 tau_fields g kt mt selt ut v trel q Et Tt values values' ->
 (#|values'| ≡ #|Ts| ∧ tsat gs ws Ts Es values') ∧
 map (interp gs ws (tenv gs ws Ts Es values')) ixs ≡ map (interp g wt (tenv g wt Tt Et values)) ixt.
Proof.
 intros Ts. induction Ts as [|d Ts IH]; intros [|e Tt] ixs ixt q Es Et values values' ns nt corr fields.
 - destruct values; destruct values'; cbn in fields; try (destruct fields; fail).
   split; [split; [reflexivity|constructor]|exact corr].
 - destruct corr.
 - destruct corr.
 - destruct values as [|a values]; destruct values' as [|a' values']; cbn in fields; try (destruct fields; fail).
   inversion ns as [|? ? bd ns']; subst. inversion nt as [|? ? be nt']; subst.
   cbn. rewrite bd be. cbn.
   destruct corr as [[fc _] rest]. destruct fields as [ff fr].
   assert (lk : sfield_link q Et e.(decl_type) a a').
   { unfold sfield_link, tau_field in *. fold wt in ff |- *.
     destruct (classify_ifield kt selt _ _ q _); try constructor; [exact (sndS ff)|exact (fstS ff)]. }
   destruct (IH Tt ixs ixt (S q) _ _ values values' ns' nt' (rest a a' lk) fr) as [[len' fr'] hi'].
   split; [split; [exact (fequal S len')|split; [|exact fr']]|exact hi'].
   unfold sfield_sem, tau_field in *. fold ws wt in ff |- *.
   destruct (classify_ifield kt selt _ _ q _) as [j it'|na' s1' s2' X' j it'|] eqn:etl; try solve [destruct fc].
   + have sj := proj2 (classify_irec_spec _ _ _ _ _ _ _ _ etl).
     apply (transpS (fun X => a' ∈ X) (sym fc)).
     exact (tau_img_intro Σ g modeled wellformed heq0 kt mt selt sht declared_t φ v valid ut instt caps nopi Bs Bs_length Bs_fit
              j _ a a' sj ff).
   + destruct ff as [ha ea]. apply (transpS (fun x => x ∈ _) (sym ea)). exact (transpS (fun X => a ∈ X) (sym fc) ha).
Qed.

Lemma sfields_bwd : forall Ts Tt ixs ixt q Es Et values',
 Forall (fun d => d.(decl_body) = None) Ts -> Forall (fun d => d.(decl_body) = None) Tt ->
 sfields_corr q Ts Tt ixs ixt Es Et ->
 #|values'| ≡ #|Ts| -> tsat gs ws Ts Es values' ->
 exS (list ZFSet) (fun values => tau_fields g kt mt selt ut v trel q Et Tt values values' ∧
   map (interp gs ws (tenv gs ws Ts Es values')) ixs ≡ map (interp g wt (tenv g wt Tt Et values)) ixt).
Proof.
 intros Ts. induction Ts as [|d Ts IH]; intros [|e Tt] ixs ixt q Es Et values' ns nt corr len sat.
 - destruct values' as [|a' values']; [|discriminate (eqS_nat _ _ len)]. exists []. split; [constructor|exact corr].
 - destruct corr.
 - destruct corr.
 - destruct values' as [|a' values']; [discriminate (eqS_nat _ _ len)|].
   inversion ns as [|? ? bd ns']; subst. inversion nt as [|? ? be nt']; subst.
   destruct corr as [[fc _] rest]. cbn in sat. rewrite bd in sat. cbn in sat. destruct sat as [ff fr].
   assert (ex : exS ZFSet (fun a => tau_field g kt mt selt ut v trel q Et e.(decl_type) a a' ∧
                                   sfield_link q Et e.(decl_type) a a')).
   { unfold sfield_sem, sfield_link, tau_field in *. fold ws wt in ff |- *.
     destruct (classify_ifield kt selt _ _ q _) as [j it'|na' s1' s2' X' j it'|] eqn:etl; try solve [destruct fc].
     + have sj := proj2 (classify_irec_spec _ _ _ _ _ _ _ _ etl).
       destruct (tau_img_elim Σ g modeled wellformed heq0 kt mt selt sht declared_t φ v valid ut instt caps nopi Bs Bs_length
                   j _ a' sj (transpS (fun X => a' ∈ X) fc ff)) as [a ha].
       exists a. split; [exact ha|constructor].
     + exists a'. split; [split; [exact (transpS (fun X => a' ∈ X) fc ff)|reflexivity]|split; [reflexivity|exact (transpS (fun X => a' ∈ X) fc ff)]]. }
   destruct ex as [a [fa lk]].
   assert (len' : #|values'| ≡ #|Ts|) by exact (fequal Nat.pred len).
   destruct (IH Tt ixs ixt (S q) _ _ values' ns' nt' (rest a a' lk) len' fr) as [values [fr' hi']].
   exists (a :: values). cbn. rewrite bd be. cbn. split; [split; [exact fa|exact fr']|exact hi'].
Qed.

Theorem tau_source_realization Is : sctors_corr b.(ind_ctors) bt.(ind_ctors) ->
 timg i Is ≡ ind_sem gs md b us v (As ++ Is).
Proof.
 intros corr. apply ZFext; intros y member.
 - destruct (tau_img_elim Σ g modeled wellformed heq0 kt mt selt sht declared_t φ v valid ut instt caps nopi Bs Bs_length
               i _ y si member) as [x r].
   have step := nested_lfp_unfold _ (tau_operator_mono g kt mt selt caps ut v Bs) _ r.
   unfold tau_operator in step; cbn in step. rewrite si hbt in step.
   destruct step as [k step]. destruct (nth_error bt.(ind_ctors) k) as [ct|] eqn:tk; [|destruct step].
   destruct step as [values [values' [fields [hi [cx cy]]]]].
   have c' := sctors_corr_right _ _ k ct corr tk. revert c'.
   destruct (nth_error b.(ind_ctors) k) as [c|] eqn:fk; intro c'; [|destruct c'].
   destruct (sshape k c fk) as [ns ass].
   have nt := proj2 (ibs_bodies _ _ sht i bt hbt) k ct tk si.
   destruct (sfields_fwd _ _ _ _ 0 _ _ values values' ns nt c' fields) as [[len sat] hix].
   rewrite ci in cy. cbn in cy.
   assert (fits : ctor_fits gs ws md b As Is k values').
   { unfold ctor_fits. rewrite fk. split; [|split; [exact sat|exact (trans hix hi)]].
     rewrite ass. rewrite List.length_rev in len. exact len. }
   have hin := ind_sem_intro gs md b k us v As Is values' As_length fits.
   unfold ctor_sem, ctor_val in hin. rewrite hsort -As_length skipn_app_len in hin.
   exact (transpS (fun z => z ∈ _) (sym cy) hin).
 - destruct (ind_sem_elim gs md b us v As Is y As_length member) as [k [bs [hy fits]]].
   unfold ctor_fits in fits. destruct (nth_error b.(ind_ctors) k) as [c|] eqn:fk; [|destruct fits].
   destruct fits as [len [sat hix]].
   have c' := sctors_corr_left _ _ k c corr fk. revert c'.
   destruct (nth_error bt.(ind_ctors) k) as [ct|] eqn:tk; intro c'; [|destruct c'].
   destruct (sshape k c fk) as [ns ass].
   have nt := proj2 (ibs_bodies _ _ sht i bt hbt) k ct tk si.
   rewrite ass -(List.length_rev c.(cstr_args)) in len.
   destruct (sfields_bwd _ _ _ _ 0 _ _ bs ns nt c' len sat) as [values [fields hi2]].
   apply (tau_img_intro Σ g modeled wellformed heq0 kt mt selt sht declared_t φ v valid ut instt caps nopi Bs Bs_length Bs_fit
            i _ ⟨tag k;enc values⟩ y si).
   apply (nested_lfp_closed _ (tau_operator_mono g kt mt selt caps ut v Bs)).
   unfold tau_operator; cbn. rewrite si hbt. exists k. rewrite tk. exists values, bs.
   split; [exact fields|split; [exact (trans (sym hi2) hix)|split; [reflexivity|]]].
   rewrite ci. cbn. unfold ctor_val in hy. rewrite hsort in hy. exact hy.
Qed.
End TSource.
End TauCopy.
End ModelNestedTauCopy.
