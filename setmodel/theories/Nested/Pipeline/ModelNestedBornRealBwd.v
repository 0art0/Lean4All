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

(** A side condition carried along aligned container/target fields:
    [R q tc tt a'] at every position (run 139, for the self links). *)
Fixpoint bfields_R (R : nat -> term -> term -> ZFSet -> SProp) (q : nat) (Tc Tt : context) (vs : list ZFSet) : SProp :=
 match Tc, Tt, vs with
 | d :: Tc, e :: Tt, a :: vs => R q d.(decl_type) e.(decl_type) a ∧ bfields_R R (S q) Tc Tt vs
 | _, _, _ => TrueS
 end.
Lemma bfields_R_true q Tc Tt vs : bfields_R (fun _ _ _ _ => TrueS) q Tc Tt vs.
Proof.
 revert q Tt vs. induction Tc as [|d Tc IH]; intros q [|e Tt] [|a vs]; cbn; try exact ttS.
 split; [exact ttS|exact (IH _ _ _)].
Qed.
Lemma bfields_R_intro R Tc : forall Tt vs q,
 (forall q' d e a, nth_error Tc q' = Some d -> nth_error Tt q' = Some e -> nth_error vs q' = Some a ->
    R (q + q') d.(decl_type) e.(decl_type) a) -> bfields_R R q Tc Tt vs.
Proof.
 induction Tc as [|d Tc IH]; intros [|e Tt] [|a vs] q h; cbn; try exact ttS.
 split; [have h0 := h 0 d e a eq_refl eq_refl eq_refl; rw Nat.add_0_r in h0; exact h0|].
 apply IH. intros q' d' e' a' f1 f2 f3. have h1 := h (S q') d' e' a' f1 f2 f3. rw -plus_n_Sm in h1. exact h1.
Qed.

(** The environment-aware side condition (run 236, G3): [R q Ec tc tt a]
    also sees the container environment [Ec] of the field, extended along
    the fields as [iblock_fields] does, so that [R] can speak of the
    interpreted field type (e.g. the indices of a born link, [jlinks]). *)
Fixpoint bfields_RE (R : nat -> (nat -> ZFSet) -> term -> term -> ZFSet -> SProp) (q : nat) (Tc Tt : context)
 (Ec : nat -> ZFSet) (vs : list ZFSet) : SProp :=
 match Tc, Tt, vs with
 | d :: Tc, e :: Tt, a :: vs => R q Ec d.(decl_type) e.(decl_type) a ∧ bfields_RE R (S q) Tc Tt (scons a Ec) vs
 | _, _, _ => TrueS
 end.
Lemma bfields_RE_of_R R Tc : forall Tt Ec vs q, bfields_R R q Tc Tt vs -> bfields_RE (fun q _ => R q) q Tc Tt Ec vs.
Proof.
 induction Tc as [|d Tc IH]; intros [|e Tt] Ec [|a vs] q h; cbn in h |- *; try exact ttS.
 destruct h as [h0 h1]. split; [exact h0|exact (IH _ _ _ _ h1)].
Qed.

(** ** One key: the backward transport of the fields *)
Section BKeyB.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g)
 (kc : kername) (cmd : mutual_inductive_body) (selc : nat -> bool) (shc : iblock_shape cmd selc)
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
Local Abbreviation bfield_corr := (TauCopy.bfield_corr g kc cmd selc kt mt selt v uc ut copies m cs frec).
Local Abbreviation bfield_link := (TauCopy.bfield_link g kc cmd selc kt mt selt v uc m).
Local Abbreviation bfields_corr := (TauCopy.bfields_corr g kc cmd selc kt mt selt v uc ut copies m cs frec).
Local Abbreviation bctor_corr := (TauCopy.bctor_corr g kc cmd selc kt mt selt v uc ut copies m Ks Bs cs frec).
Local Abbreviation bctors_corr := (TauCopy.bctors_corr g kc cmd selc kt mt selt v uc ut copies m Ks Bs cs frec).
Local Abbreviation bblocks_corr := (TauCopy.bblocks_corr g kc cmd selc kt mt selt v uc ut copies m Ks Bs cs frec).

Local Abbreviation bctors_corr_left := (TauCopy.bctors_corr_left g kc cmd selc kt mt selt v uc ut copies m Ks Bs cs frec).

(** From container fields whose recursive arguments satisfy [Pc] to target
    fields in the τ relation.  [hfrec] turns a member of a linked set into
    a τ-related target value.  Both may use the side condition [R] carried
    along the fields ([bfields_R]). *)
Lemma bfields_transport_bwd_RE (Pc : nested_pred (nat * (list ZFSet * ZFSet))) (R : nat -> (nat -> ZFSet) -> term -> term -> ZFSet -> SProp) :
 (forall q Ec tc tt b ic Is a',
    classify_ifield kc selc (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) q tc = ik_rec b ic ->
    R q Ec tc tt a' -> Pc (b,(Is,a')) -> forall j, nth_error copies b = Some j ->
    exS ZFSet (fun a => trel (j,(cs ++ Is,(a,a'))))) ->
 (forall q Ec tc tt j it Is X a',
    classify_ifield kc selc (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) q tc = ik_fixed ->
    classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + m) tt = ik_rec j it ->
    R q Ec tc tt a' -> frec j Is X -> a' ∈ X -> exS ZFSet (fun a => trel (j,(Is,(a,a'))))) ->
 forall Tc Tt ic it q Ec Et values',
 Forall (fun d => d.(decl_body) = None) Tc -> Forall (fun d => d.(decl_body) = None) Tt ->
 bfields_corr q Tc Tt ic it Ec Et ->
 iblock_fields g kc cmd selc uc v Pc q Ec Tc values' -> bfields_RE R q Tc Tt Ec values' ->
 exS (list ZFSet) (fun values => tau_fields g kt mt selt ut v trel (q + m) Et Tt values values' ∧
   skipn m (map (interp g wt (tenv g wt Tt Et values)) it) ≡ map (interp g wc (tenv g wc Tc Ec values')) ic).
Proof.
 intros step hfrec Tc. induction Tc as [|d Tc IH]; intros [|e Tt] ic it q Ec Et values' nc nt corr fields walk.
 - destruct values'; [|destruct fields]. exists []. split; [constructor|exact corr].
 - destruct corr.
 - destruct corr.
 - destruct values' as [|a' values']; [destruct fields|].
   have bd := List.Forall_inv nc. have nc' := List.Forall_inv_tail nc.
   have be := List.Forall_inv nt. have nt' := List.Forall_inv_tail nt. cbn beta in bd, be.
   destruct corr as [fc rest]. destruct fields as [ff fr]. destruct walk as [rw0 rwr].
   assert (ex : exS ZFSet (fun a => tau_field g kt mt selt ut v trel (q + m) Et e.(decl_type) a a' ∧
                                   bfield_link q Ec d.(decl_type) e.(decl_type) a a')).
   { unfold TauCopy.bfield_corr, TauCopy.bfield_link, iblock_field, tau_field in *. fold wc wt in ff |- *.
     destruct (classify_ifield kc selc _ _ q _) as [b ic'|na s1 s2 X b ic'|] eqn:ecl;
       destruct (classify_ifield kt selt _ _ (q + m) _) as [j it'|na' s1' s2' X' j it'|] eqn:etl; try solve [destruct fc].
     + destruct fc as [cr ei].
       refine (icopy_rel_elim copies b j _ cr (fun eb => _)).
       destruct (step q _ _ _ b ic' _ a' ecl rw0 ff j eb) as [a ha]. exists a. split; [|constructor].
       exact (transpS (fun Is => trel (j,(Is,(a,a')))) (sym ei) ha).
     + destruct (hfrec q _ _ _ j it' _ _ a' ecl etl rw0 fc ff) as [a ha].
       exists a. split; [exact ha|split; [exact ff|constructor]].
     + exists a'. split; [split; [exact (transpS (fun X => a' ∈ X) fc ff)|reflexivity]|split; [exact ff|reflexivity]]. }
   destruct ex as [a [fa lk]].
   destruct (IH Tt ic it (S q) _ _ values' nc' nt' (rest a a' lk) fr rwr) as [values [fr' hi']].
   exists (a :: values). cbn. rw bd be. cbn. split; [split; [exact fa|exact fr']|exact hi'].
Qed.

Lemma bfields_transport_bwd_R (Pc : nested_pred (nat * (list ZFSet * ZFSet))) (R : nat -> term -> term -> ZFSet -> SProp) :
 (forall q tc tt b ic Is a',
    classify_ifield kc selc (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) q tc = ik_rec b ic ->
    R q tc tt a' -> Pc (b,(Is,a')) -> forall j, nth_error copies b = Some j ->
    exS ZFSet (fun a => trel (j,(cs ++ Is,(a,a'))))) ->
 (forall q tc tt j it Is X a',
    classify_ifield kc selc (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) q tc = ik_fixed ->
    classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + m) tt = ik_rec j it ->
    R q tc tt a' -> frec j Is X -> a' ∈ X -> exS ZFSet (fun a => trel (j,(Is,(a,a'))))) ->
 forall Tc Tt ic it q Ec Et values',
 Forall (fun d => d.(decl_body) = None) Tc -> Forall (fun d => d.(decl_body) = None) Tt ->
 bfields_corr q Tc Tt ic it Ec Et ->
 iblock_fields g kc cmd selc uc v Pc q Ec Tc values' -> bfields_R R q Tc Tt values' ->
 exS (list ZFSet) (fun values => tau_fields g kt mt selt ut v trel (q + m) Et Tt values values' ∧
   skipn m (map (interp g wt (tenv g wt Tt Et values)) it) ≡ map (interp g wc (tenv g wc Tc Ec values')) ic).
Proof.
 intros step hfrec Tc Tt ic it q Ec Et values' nc nt corr fields walk.
 exact (bfields_transport_bwd_RE Pc (fun q _ => R q) (fun q _ tc tt b ic Is a' => step q tc tt b ic Is a')
   (fun q _ tc tt j it Is X a' => hfrec q tc tt j it Is X a') Tc Tt ic it q Ec Et values' nc nt corr fields
   (bfields_RE_of_R R Tc Tt Ec values' q walk)).
Qed.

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
 intros step hfrec Tc Tt ic it q Ec Et values' nc nt corr fields.
 exact (bfields_transport_bwd_R Pc (fun _ _ _ _ => TrueS) (fun _ _ _ b _ Is a' _ _ h => step b Is a' h)
   (fun _ _ _ j _ Is X a' _ _ _ => hfrec j Is X a') Tc Tt ic it q Ec Et values' nc nt corr fields (bfields_R_true _ _ _ _)).
Qed.

(** One backward step for this key: a container constructor whose recursive
    arguments satisfy [Pc] is the translation of a target value. *)
Lemma bkey_bwd_step_RE (Pc : nested_pred (nat * (list ZFSet * ZFSet))) (R : nat -> (nat -> ZFSet) -> term -> term -> ZFSet -> SProp) :
 (forall q Ec tc tt b ic Is a',
    classify_ifield kc selc (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) q tc = ik_rec b ic ->
    R q Ec tc tt a' -> Pc (b,(Is,a')) -> forall j, nth_error copies b = Some j ->
    exS ZFSet (fun a => trel (j,(cs ++ Is,(a,a'))))) ->
 (forall q Ec tc tt j it Is X a',
    classify_ifield kc selc (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) q tc = ik_fixed ->
    classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + m) tt = ik_rec j it ->
    R q Ec tc tt a' -> frec j Is X -> a' ∈ X -> exS ZFSet (fun a => trel (j,(Is,(a,a'))))) ->
 bblocks_corr -> forall b Is y j,
 (forall bc bt k cc ct values', nth_error cmd.(ind_bodies) b = Some bc -> nth_error mt.(ind_bodies) j = Some bt ->
    nth_error bc.(ind_ctors) k = Some cc -> nth_error bt.(ind_ctors) k = Some ct ->
    iblock_fields g kc cmd selc uc v Pc 0 (penv g wc cmd Ks) (List.rev cc.(cstr_args)) values' ->
    y ≡ ⟨tag k;enc values'⟩ -> bfields_RE R 0 (List.rev cc.(cstr_args)) (skipn m (List.rev ct.(cstr_args))) (penv g wc cmd Ks) values') ->
 iblock_operator g kc cmd selc uc v Ks Pc (b,(Is,y)) ->
 nth_error copies b = Some j -> exS ZFSet (fun x => trel (j,(cs ++ Is,(x,y)))).
Proof.
 intros hstep hfrec corr b Is y j walk step eb. unfold iblock_operator in step; cbn in step.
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
 destruct (bfields_transport_bwd_RE Pc R hstep hfrec _ _ _ _ 0 _ _ values' nc n2 fcorr fields
   (walk bc bt k cc ct values' eq_refl eq_refl fk tk fields cy)) as [v2 [f2 hi2]].
 assert (ftot : tau_fields g kt mt selt ut v trel 0 (penv g wt mt Bs) (List.rev ct.(cstr_args)) (cs ++ v2) (cs ++ values')).
 { rw -(firstn_skipn m (List.rev ct.(cstr_args))).
   apply (tau_fields_join g kt mt selt ut v trel _ n1 _ 0 _ cs cs v2 values' (capfit trel)).
   rw -Tl Nat.add_0_r. exact f2. }
 exists ⟨tag k;enc (cs ++ v2)⟩.
 apply (nested_lfp_closed _ (tau_operator_mono g kt mt selt caps ut v Bs)).
 unfold tau_operator; cbn. rw st ft. exists k. rw tk. exists (cs ++ v2), (cs ++ values').
 split; [exact ftot|split; [|split; [reflexivity|]]].
 - have lv := fstS (tau_fields_length _ _ _ _ _ _ _ _ _ _ _ _ ftot).
   have e1 := capidx (cs ++ v2) lv. rw (bcopy_firstn m cs cs_length) in e1.
   rw -(firstn_skipn m (cindices g (subst_instance_valuation ut v) mt ct Bs (cs ++ v2))).
   refine (fequal2 (fun l1 l2 : list ZFSet => l1 ++ l2) e1 _).
   refine (trans _ hi). refine (trans _ hi2).
   unfold cindices, ctel. fold wt.
   rw (bcopy_tenv g mt v ut m Bs _ (cs ++ v2) n1 Tl) (bcopy_firstn m cs cs_length) (bcopy_skipn m cs cs_length). reflexivity.
 - rw (caps_copies b j eb) (bcopy_skipn m cs cs_length). exact cy.
Qed.

Lemma bkey_bwd_step_R (Pc : nested_pred (nat * (list ZFSet * ZFSet))) (R : nat -> term -> term -> ZFSet -> SProp) :
 (forall q tc tt b ic Is a',
    classify_ifield kc selc (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) q tc = ik_rec b ic ->
    R q tc tt a' -> Pc (b,(Is,a')) -> forall j, nth_error copies b = Some j ->
    exS ZFSet (fun a => trel (j,(cs ++ Is,(a,a'))))) ->
 (forall q tc tt j it Is X a',
    classify_ifield kc selc (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) q tc = ik_fixed ->
    classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + m) tt = ik_rec j it ->
    R q tc tt a' -> frec j Is X -> a' ∈ X -> exS ZFSet (fun a => trel (j,(Is,(a,a'))))) ->
 bblocks_corr -> forall b Is y j,
 (forall bc bt k cc ct values', nth_error cmd.(ind_bodies) b = Some bc -> nth_error mt.(ind_bodies) j = Some bt ->
    nth_error bc.(ind_ctors) k = Some cc -> nth_error bt.(ind_ctors) k = Some ct ->
    iblock_fields g kc cmd selc uc v Pc 0 (penv g wc cmd Ks) (List.rev cc.(cstr_args)) values' ->
    y ≡ ⟨tag k;enc values'⟩ -> bfields_R R 0 (List.rev cc.(cstr_args)) (skipn m (List.rev ct.(cstr_args))) values') ->
 iblock_operator g kc cmd selc uc v Ks Pc (b,(Is,y)) ->
 nth_error copies b = Some j -> exS ZFSet (fun x => trel (j,(cs ++ Is,(x,y)))).
Proof.
 intros hstep hfrec corr b Is y j walk.
 exact (bkey_bwd_step_RE Pc (fun q _ => R q) (fun q _ tc tt b ic Is a' => hstep q tc tt b ic Is a')
   (fun q _ tc tt j it Is X a' => hfrec q tc tt j it Is X a') corr b Is y j
   (fun bc bt k cc ct values' f1 f2 f3 f4 f5 f6 =>
      bfields_RE_of_R R _ _ _ _ 0 (walk bc bt k cc ct values' f1 f2 f3 f4 f5 f6))).
Qed.

Lemma bkey_bwd_step (Pc : nested_pred (nat * (list ZFSet * ZFSet))) :
 (forall b Is a', Pc (b,(Is,a')) -> forall j, nth_error copies b = Some j ->
    exS ZFSet (fun a => trel (j,(cs ++ Is,(a,a'))))) ->
 (forall j Is X a', frec j Is X -> a' ∈ X -> exS ZFSet (fun a => trel (j,(Is,(a,a'))))) ->
 bblocks_corr -> forall b Is y j, iblock_operator g kc cmd selc uc v Ks Pc (b,(Is,y)) ->
 nth_error copies b = Some j -> exS ZFSet (fun x => trel (j,(cs ++ Is,(x,y)))).
Proof.
 intros hstep hfrec corr b Is y j.
 exact (bkey_bwd_step_R Pc (fun _ _ _ _ => TrueS) (fun _ _ _ b _ Is a' _ _ h => hstep b Is a' h)
   (fun _ _ _ j _ Is X a' _ _ _ => hfrec j Is X a') corr b Is y j (fun _ _ _ _ _ _ _ _ _ _ _ _ => bfields_R_true _ _ _ _)).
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
(** ** Run 139: induction on the values of a container (rm_rec), position-wise

    [iblock_least] reads [rm_rec] at FIXED parameters.  A self link of a key
    (a field of its container that is a non-uniform occurrence of the
    container itself) needs the joint induction across parameters: the
    hypothesis of [rec_ih] at every field whose type is an occurrence of
    the block. *)
Section SelfIH.
Context {cf : checker_flags} (Σ : global_env) (g : genv) (modeled : realized_env_model Σ g)
 kn md sel (shape : iblock_shape md sel) (declared : declared_minductive Σ kn md)
 φ u (instance : consistent_instance_ext (Σ,φ) md.(ind_universes) u)
 v (valid : satisfies v (global_ext_constraints (Σ,φ))).
Let n := md.(ind_npars).
Let w := subst_instance_valuation u v.
Let ui : Instance.t := abstract_instance md.(ind_universes).

Lemma iblock_fields_nth P T : Forall (fun d => d.(decl_body) = None) T -> forall q E values q' d a,
 iblock_fields g kn md sel u v P q E T values -> nth_error T q' = Some d -> nth_error values q' = Some a ->
 iblock_field g kn md sel u v P (q + q') (tenv g w (firstn q' T) E (firstn q' values)) d.(decl_type) a.
Proof.
 induction 1 as [|d0 T body _ IH]; intros q E values q' d a h found value; [destruct q'; discriminate|].
 destruct values as [|a0 values]; [destruct q'; discriminate|]. destruct h as [h rest].
 destruct q' as [|q']; cbn in found, value.
 - injection found as <-. injection value as <-. rw Nat.add_0_r. exact h.
 - have h' := IH (S q) (scons a0 E) values q' d a rest found value. rw -plus_n_Sm. cbn. rw body. exact h'.
Qed.

Lemma iblock_fit_member pv j idecl k cd iv values q' d a : #|pv| = n -> sel j = true ->
 nth_error md.(ind_bodies) j = Some idecl -> nth_error idecl.(ind_ctors) k = Some cd ->
 ctor_fits g w md idecl pv iv k values ->
 nth_error (List.rev cd.(cstr_args)) q' = Some d -> nth_error values q' = Some a ->
 a ∈ interp g w (tenv g w (firstn q' (List.rev cd.(cstr_args))) (penv g w md pv) (firstn q' values)) d.(decl_type).
Proof.
 intros length sj bfound cfound fits found value.
 destruct (iblock_lookup md sel shape j idecl k cd sj bfound cfound) as [_ nd].
 destruct (fstS (iblock_fits Σ g modeled kn md sel shape φ u instance v pv j idecl k cd values iv length sj bfound cfound) fits)
   as [fields _].
 have f := iblock_fields_nth _ _ nd 0 _ values q' d a fields found value. cbn [Nat.add] in f.
 assert (bound : q' < #|List.rev cd.(cstr_args)|) by (apply nth_error_Some; rw found; discriminate).
 assert (shiftEq : forall i, tenv g w (firstn q' (List.rev cd.(cstr_args))) (penv g w md pv) (firstn q' values) (q' + i) ≡ penv g w md pv i).
 { intro i. replace (q' + i) with (#|firstn q' (List.rev cd.(cstr_args))| + i) by (rw length_firstn; lia).
   exact (tenv_shift g w _ _ _ i). }
 exact (sndS (iblock_field_interp Σ g modeled kn md sel shape φ u instance v _ pv q' d.(decl_type) a length shiftEq) f).
Qed.

Lemma iblock_rec_ih_at (P : nat -> list ZFSet -> ZFSet -> SProp) pv cd values :
 Forall (fun d => d.(decl_body) = None) (List.rev cd.(cstr_args)) ->
 rec_ih g kn u v w P cd (tenv g w (ctel cd) (penv g w md pv) values) ->
 forall q' d a ind args', nth_error (List.rev cd.(cstr_args)) q' = Some d -> nth_error values q' = Some a ->
 d.(decl_type) = tInd ind ui args' -> inductive_mind ind = kn ->
 a ∈ interp g w (tenv g w (firstn q' (List.rev cd.(cstr_args))) (penv g w md pv) (firstn q' values)) d.(decl_type) ->
 exS (list ZFSet) (fun A => P (inductive_ind ind) A a).
Proof.
 intros nd ih q' d a ind args' found value dtype mind field.
 assert (bound : q' < #|List.rev cd.(cstr_args)|) by (apply nth_error_Some; rw found; discriminate).
 move: ih. set T := List.rev cd.(cstr_args) in found nd bound field *. move=> ih.
 set (pos := #|T| - S q').
 assert (lookup : nth_error cd.(cstr_args) pos = Some d).
 { have e := nth_error_rev T q' bound. unfold T in e at 2. rw List.rev_involutive in e.
   rw -e. exact found. }
 assert (dbody : d.(decl_body) = None) by exact (proj1 (Forall_forall _ _) nd d (nth_error_In _ _ found)).
 pose (E := tenv g w (ctel cd) (penv g w md pv) values).
 set (Eq := tenv g w (firstn q' T) (penv g w md pv) (firstn q' values)) in *.
 assert (value_eq : E pos ≡ a) by exact (tenv_assumptions_nth g w T nd (penv g w md pv) values q' a value bound).
 set (F := fun i => E (S pos + i)).
 assert (envE : forall i, F i ≡ Eq i).
 { intro i. unfold F. replace (S pos + i) with (#|T| - q' + i) by (unfold pos; lia).
   exact (tenv_prefix g w T nd _ values q' ltac:(lia) i). }
 have ihv := ih pos d [] ind ui args' sProp lookup dbody ltac:(rw dtype; reflexivity) mind ∅ empty_in_oneS.
 cbn [uncn tenvn List.length] in ihv. fold F in ihv.
 exists (map (interp g w F) args'). apply (transpS (fun y => P _ _ y) value_eq). apply ihv.
 rw dtype in field. cbn [interp] in field.
 have e1 := map_pointwise _ _ args' (fun t => interp_ext g w t F Eq envE).
 apply (transpS (fun l => E pos ∈ g.(g_ind) ind u v l) (sym e1)).
 apply (transpS (fun y => y ∈ _) (sym value_eq)).
 exact (transpS (fun X => a ∈ X) (abstract_ind_stable g ind _ u v _ (rm_ok _ _ modeled) (consistent_instance_length instance)) field).
Qed.
End SelfIH.

(** ** Run 139 (D138-1): the self-link check of a key

    A container-fixed field of a copy of [k] that is a target reference to
    a copy of [k] itself must be, syntactically, an occurrence
    [tInd (mkInd (kc k) b0) ui args'] of the container, [b0] the body whose
    copy is referenced; the copy positions of [k] have no duplicate. *)
Fixpoint born_nodupb (l : list nat) : bool :=
 match l with [] => true | x :: l => negb (existsb (Nat.eqb x) l) && born_nodupb l end.
Lemma born_nodupb_nth l : born_nodupb l = true -> forall b0 b1 j, nth_error l b0 = Some j -> nth_error l b1 = Some j -> b0 = b1.
Proof.
 induction l as [|x l IH]; intros h b0 b1 j e0 e1; [destruct b0; discriminate|].
 cbn in h. apply andb_prop in h as [hx hl].
 have notin : forall b, nth_error l b <> Some x.
 { intros b e. have i := nth_error_In _ _ e. move: hx. rw (proj2 (existsb_exists _ _)); [|discriminate].
   exists x. split; [exact i|apply Nat.eqb_refl]. }
 destruct b0 as [|b0], b1 as [|b1]; cbn in e0, e1; try reflexivity.
 - injection e0 as <-. destruct (notin _ e1).
 - injection e1 as <-. destruct (notin _ e0).
 - f_equal. exact (IH hl b0 b1 j e0 e1).
Qed.

Section GSelf.
Context (kt : kername) (mt : mutual_inductive_body) (selt : nat -> bool)
 (K : Set) (kc : K -> kername) (cmd : K -> mutual_inductive_body) (selc : K -> nat -> bool)
 (copies : K -> list nat) (m : K -> nat).

Definition born_gself_fieldb k (q : nat) (tc tt : term) : bool :=
 match classify_ifield (kc k) (selc k) (abstract_instance (cmd k).(ind_universes)) (cmd k).(ind_npars) q tc,
       classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + m k) tt with
 | ik_fixed, ik_rec j _ =>
   if existsb (Nat.eqb j) (copies k) then
   match tc with
   | tInd ind u' _ => (inductive_mind ind == kc k) && (u' == abstract_instance (cmd k).(ind_universes)) &&
                      (nth_error (copies k) (inductive_ind ind) == Some j)
   | _ => false
   end else true
 | _, _ => true
 end.
Fixpoint born_gself_fieldsb k q (Tc Tt : context) : bool :=
 match Tc, Tt with
 | d :: Tc, e :: Tt => born_gself_fieldb k q d.(decl_type) e.(decl_type) && born_gself_fieldsb k (S q) Tc Tt
 | _, _ => true
 end.
Definition born_gselfb k : bool :=
 born_nodupb (copies k) &&
 forallb (fun b => match nth_error (cmd k).(ind_bodies) b, nth_error (copies k) b with
   | Some bc, Some jt =>
     match nth_error mt.(ind_bodies) jt with
     | Some bt => forallb (fun kk => match nth_error bc.(ind_ctors) kk, nth_error bt.(ind_ctors) kk with
         | Some cc, Some ct => born_gself_fieldsb k 0 (List.rev cc.(cstr_args)) (skipn (m k) (List.rev ct.(cstr_args)))
         | _, _ => true
         end) (seq 0 #|bc.(ind_ctors)|)
     | None => true
     end
   | _, _ => true
   end) (seq 0 #|(cmd k).(ind_bodies)|).

Lemma born_gself_fieldsb_nth k Tc : forall Tt q0 q d e, born_gself_fieldsb k q0 Tc Tt = true ->
 nth_error Tc q = Some d -> nth_error Tt q = Some e -> born_gself_fieldb k (q0 + q) d.(decl_type) e.(decl_type) = true.
Proof.
 induction Tc as [|d0 Tc IH]; intros [|e0 Tt] q0 q d e h f1 f2; try (destruct q; discriminate).
 cbn in h. apply andb_prop in h as [h0 hr]. destruct q as [|q]; cbn in f1, f2.
 - injection f1 as <-. injection f2 as <-. rw Nat.add_0_r. exact h0.
 - rw -plus_n_Sm. exact (IH Tt (S q0) q d e hr f1 f2).
Qed.

Lemma born_gselfb_nodup k : born_gselfb k = true -> forall b0 b1 j,
 nth_error (copies k) b0 = Some j -> nth_error (copies k) b1 = Some j -> b0 = b1.
Proof. intro h. apply andb_prop in h as [h _]. exact (born_nodupb_nth _ h). Qed.

Lemma born_gselfb_spec k : born_gselfb k = true ->
 forall b bc jt bt kk cc ct q d e j it,
 nth_error (cmd k).(ind_bodies) b = Some bc -> nth_error (copies k) b = Some jt -> nth_error mt.(ind_bodies) jt = Some bt ->
 nth_error bc.(ind_ctors) kk = Some cc -> nth_error bt.(ind_ctors) kk = Some ct ->
 nth_error (List.rev cc.(cstr_args)) q = Some d -> nth_error (skipn (m k) (List.rev ct.(cstr_args))) q = Some e ->
 classify_ifield (kc k) (selc k) (abstract_instance (cmd k).(ind_universes)) (cmd k).(ind_npars) q d.(decl_type) = ik_fixed ->
 classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + m k) e.(decl_type) = ik_rec j it ->
 forall b0, nth_error (copies k) b0 = Some j ->
 exists ind args', d.(decl_type) = tInd ind (abstract_instance (cmd k).(ind_universes)) args' /\
   inductive_mind ind = kc k /\ nth_error (copies k) (inductive_ind ind) = Some j.
Proof.
 intros h b bc jt bt kk cc ct q d e j it fb fc ft fk fkt fd fe c1 c2 b0 ej.
 have hin : existsb (Nat.eqb j) (copies k) = true.
 { apply existsb_exists. exists j. split; [exact (nth_error_In _ _ ej)|exact (Nat.eqb_refl j)]. }
 apply andb_prop in h as [_ h].
 assert (lb : b < #|(cmd k).(ind_bodies)|) by (apply nth_error_Some; rw fb; discriminate).
 have hb := proj1 (forallb_forall _ _) h b (proj2 (in_seq _ _ _) (conj (Nat.le_0_l _) lb)).
 rw fb fc ft in hb.
 assert (lk : kk < #|bc.(ind_ctors)|) by (apply nth_error_Some; rw fk; discriminate).
 have hk := proj1 (forallb_forall _ _) hb kk (proj2 (in_seq _ _ _) (conj (Nat.le_0_l _) lk)).
 rw fk fkt in hk.
 have hf := born_gself_fieldsb_nth k _ _ 0 q d e hk fd fe. cbn [Nat.add] in hf.
 move: hf. rw /born_gself_fieldb c1 c2 hin.
 destruct (decl_type d) eqn:dt; try discriminate.
 move/andb_prop => [/andb_prop [e1 e2] e3].
 exists ind, args. split; [f_equal; exact (eqb_eq _ _ e2)|split; [exact (eqb_eq _ _ e1)|exact (eqb_eq _ _ e3)]].
Qed.
End GSelf.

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
 (shc : forall k, iblock_shape (cmd k) (selc k))
 (uc : K -> Instance.t) (instc : forall k, consistent_instance_ext (Σ,φ) (cmd k).(ind_universes) (uc k))
 (cm_c : forall k, container_model g (kc k) (cmd k) (uc k) v)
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
    [j] at arguments [Is], denoting [X], in a copy of the key [k0]: either
    the container of a key of rank below [n] whose copy is [j], or the
    τ-image of the body [j], or (run 139, D138-1) a SELF link: the
    container of [k0] itself at other captures, provided [k0] passes the
    syntactic self-link check [born_gselfb].
    [rk k' < n] is written [S (rk k') - n ≡ 0] to live in [SProp]. *)
Definition blink_r (k0 : K) (n : nat) (j : nat) (Is : list ZFSet) (X : ZFSet) : SProp :=
 exS K (fun k' => exS nat (fun b' => exS (list ZFSet) (fun cs' => exS (list ZFSet) (fun Is' =>
   (S (rk k') - n ≡ 0) ∧ (icopy_rel (copies k') b' j ∧ (adm k' cs' ∧ (Is ≡ cs' ++ Is' ∧
   X ≡ iblock_original g (kc k') b' (uc k') v (Kf k' cs') Is')))))))
 ∨ (((if selt j then TrueS else FalseS) ∧ X ≡ timg j Is)
 ∨ ((if born_gselfb kt mt selt K kc cmd selc copies m k0 then TrueS else FalseS) ∧
    exS nat (fun b' => exS (list ZFSet) (fun cs' => exS (list ZFSet) (fun Is' =>
    icopy_rel (copies k0) b' j ∧ (adm k0 cs' ∧ (Is ≡ cs' ++ Is' ∧
    X ≡ iblock_original g (kc k0) b' (uc k0) v (Kf k0 cs') Is'))))))).

(** The ranked certificate: every key, at every admissible capture,
    corresponds block-wise to the target; its born fields point to keys of
    smaller rank or to bodies read through their τ-image. *)
Definition born_blocks_corr_r : SProp := forall k cs (h : adm k cs),
 TauCopy.bblocks_corr g (kc k) (cmd k) (selc k) kt mt selt v (uc k) ut (copies k) (m k) (Kf k cs) Bs cs (blink_r k (rk k)).

Definition born_fwd_pred_r (p : tau_point) : SProp := forall k cs b Is, adm k cs ->
 nth_error (copies k) b = Some p.1 -> p.2.1 ≡ cs ++ Is -> p.2.2.2 ∈ iblock_original g (kc k) b (uc k) v (Kf k cs) Is.

Theorem born_copy_fwd_r : born_blocks_corr_r -> forall p, trel p -> born_fwd_pred_r p.
Proof.
 intros corr.
 apply (nested_lfp_ind _ (tau_operator_mono g kt mt selt caps ut v Bs) born_fwd_pred_r).
 intros [j [I [x y]]] step k cs b Is ad eb eI. cbn in eb, eI |- *.
 refine (bkey_fwd_step g (kc k) (cmd k) (selc k) (shc k) kt mt selt sht v
   (uc k) (cm_c k) ut caps (copies k) (m k) (Kf k cs) Bs cs (caps_copies k)
   (eqS_nat _ _ (adm_length k cs ad)) (eqS_nat _ _ (Kf_length k cs ad)) (Kf_fit k cs ad) (blink_r k (rk k))
   (fun p => nested_lfp (tau_operator g kt mt selt caps ut v Bs) p ∧ born_fwd_pred_r p) _ _ (corr k cs ad)
   j I x y b Is step eb eI).
 - intros j0 Is0 a a' h b0 Is1 e0 e1. exact (sndS h k cs b0 Is1 ad e0 e1).
 - intros j0 Is0 a a' X [[k' [b' [cs' [Is' [_ [cr [ad' [ei ex]]]]]]]]|[[sj ex]|[_ [b' [cs' [Is' [cr [ad' [ei ex]]]]]]]]] h.
   + refine (icopy_rel_elim (copies k') b' j0 _ cr (fun eb' => _)).
     apply (transpS (fun Y => a' ∈ Y) (sym ex)). exact (sndS h k' cs' b' Is' ad' eb' ei).
   + destruct (selt j0) eqn:sj'; [|destruct sj].
     apply (transpS (fun Y => a' ∈ Y) (sym ex)). exact (timg_intro j0 Is0 a a' sj' (fstS h)).
   + refine (icopy_rel_elim (copies k) b' j0 _ cr (fun eb' => _)).
     apply (transpS (fun Y => a' ∈ Y) (sym ex)). exact (sndS h k cs' b' Is' ad' eb' ei).
Qed.

(** The backward half (run 139): strong induction on the rank of the key,
    then the induction on the values of its container ACROSS parameters
    ([rm_rec]), so that a self link (the container at other captures) has
    its induction hypothesis.  The predicate does not depend on the
    parameters read by [rm_rec]. *)
Definition born_bwd_pred (k : K) (b : nat) (A : list ZFSet) (x : ZFSet) : SProp :=
 forall cs Is j, adm k cs -> x ∈ iblock_original g (kc k) b (uc k) v (Kf k cs) Is ->
 nth_error (copies k) b = Some j -> exS ZFSet (fun a => trel (j,(cs ++ Is,(a,x)))).

Definition born_bwd_side (k : K) (q : nat) (tc tt : term) (a' : ZFSet) : SProp :=
 (forall b0 ic, classify_ifield (kc k) (selc k) (abstract_instance (cmd k).(ind_universes)) (cmd k).(ind_npars) q tc = ik_rec b0 ic ->
    born_bwd_pred k b0 [] a') ∧
 ((if born_gselfb kt mt selt K kc cmd selc copies m k then TrueS else FalseS) -> forall j0 it,
    classify_ifield (kc k) (selc k) (abstract_instance (cmd k).(ind_universes)) (cmd k).(ind_npars) q tc = ik_fixed ->
    classify_ifield kt selt (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + m k) tt = ik_rec j0 it ->
    forall b0, nth_error (copies k) b0 = Some j0 -> born_bwd_pred k b0 [] a').

Theorem born_copy_bwd_r : born_blocks_corr_r -> forall n k, rk k < n -> forall cs b j Is y, adm k cs ->
 nth_error (copies k) b = Some j -> y ∈ iblock_original g (kc k) b (uc k) v (Kf k cs) Is ->
 exS ZFSet (fun x => trel (j,(cs ++ Is,(x,y)))).
Proof.
 intros corr n. induction n as [|n IH]; intros k hk cs b j Is y ad eb member; [lia|].
 assert (step : rec_step g (kc k) (cmd k) (uc k) v (born_bwd_pred k)).
 { intros jb idecl kk cd pv iv bs bfound cfound count tpv fits ih cs0 Is0 jt ad0 mem0 eb0.
   have c := corr k cs0 ad0 jb jt eb0. revert c.
   destruct (selc k jb) eqn:sb; [intros _|intros []].
   destruct (iblock_lookup (cmd k) (selc k) (shc k) jb idecl kk cd sb bfound cfound) as [informative nd].
   have lfp := cm_iblock_least g (kc k) (cmd k) (selc k) (shc k) (uc k) v (cm_c k)
     (Kf k cs0) Is0 jb _ (eqS_nat _ _ (Kf_length k cs0 ad0)) sb mem0.
   have un := nested_lfp_unfold _ (iblock_operator_mono g (kc k) (cmd k) (selc k) (uc k) v (Kf k cs0)) _ lfp.
   refine (bkey_bwd_step_R g (kc k) (cmd k) (selc k) (shc k) kt mt selt sht v (uc k) ut caps (copies k) (m k) (Kf k cs0) Bs cs0
     (caps_copies k) (eqS_nat _ _ (adm_length k cs0 ad0)) (blink_r k (rk k))
     (nested_lfp (iblock_operator g (kc k) (cmd k) (selc k) (uc k) v (Kf k cs0))) (born_bwd_side k) _ _ (corr k cs0 ad0)
     jb Is0 _ jt _ un eb0).
   - intros q tc tt b0 ic Is1 a' cl [r1 _] lf jt1 eb1.
     have mem := nested_lfp_least _ _ (cm_iblock_closed g (kc k) (cmd k) (selc k) (shc k) (uc k) v (cm_c k)
       (Kf k cs0) (eqS_nat _ _ (Kf_length k cs0 ad0)) (Kf_fit k cs0 ad0)) _ lf.
     exact (r1 b0 ic cl cs0 Is1 jt1 ad0 mem eb1).
   - intros q tc tt j0 it Is1 X a' cl0 ct0 [_ r2] fr ha.
     destruct fr as [[k' [b' [cs' [Is' [lt [cr [ad' [ei ex]]]]]]]]|[[sj ex]|[gs [b' [cs' [Is' [cr [ad' [ei ex]]]]]]]]].
     + refine (icopy_rel_elim (copies k') b' j0 _ cr (fun eb' => _)).
       have lt' := eqS_nat _ _ lt.
       destruct (IH k' ltac:(lia) cs' b' j0 Is' a' ad' eb' (transpS (fun Y => a' ∈ Y) ex ha)) as [a r].
       exists a. exact (transpS (fun l => trel (j0,(l,(a,a')))) (sym ei) r).
     + destruct (selt j0) eqn:sj'; [|destruct sj].
       exact (timg_elim j0 Is1 a' sj' (transpS (fun Y => a' ∈ Y) ex ha)).
     + refine (icopy_rel_elim (copies k) b' j0 _ cr (fun eb' => _)).
       destruct (r2 gs j0 it cl0 ct0 b' eb' cs' Is' j0 ad' (transpS (fun Y => a' ∈ Y) ex ha) eb') as [a r].
       exists a. exact (transpS (fun l => trel (j0,(l,(a,a')))) (sym ei) r).
   - intros bc bt k2 cc ct values2 fb ft fk tk fields cy.
     rw bfound in fb. injection fb as <-.
     unfold ctor_val in cy. rw informative in cy.
     destruct (pair_inj _ _ _ _ cy) as [et ee].
     have ek := eqS_nat _ _ (tag_inj _ _ et). subst k2.
     rw cfound in fk. injection fk as <-.
     destruct (fstS (iblock_fits Σ g modeled (kc k) (cmd k) (selc k) (shc k) φ (uc k) (instc k) v pv jb idecl kk cd bs iv
       count sb bfound cfound) fits) as [fpv _].
     have l1 := iblock_fields_length _ _ _ _ _ _ _ _ _ _ _ fpv.
     have l2 := iblock_fields_length _ _ _ _ _ _ _ _ _ _ _ fields.
     have ebs := tau_enc_inj _ _ (trans l1 (sym l2)) ee.
     apply (transpS (fun l => bfields_R (born_bwd_side k) 0 _ _ l) ebs).
     apply bfields_R_intro. intros q' d e a fd fe fa. cbn [Nat.add].
     have mem := iblock_fit_member Σ g modeled (kc k) (cmd k) (selc k) (shc k) φ (uc k) (instc k) v pv jb idecl kk cd iv bs q' d a
       count sb bfound cfound fits fd fa.
     split.
     + intros b0 ic cl.
       destruct (classify_irec_spec _ _ _ _ _ _ _ _ cl) as [dtype _].
       destruct (iblock_rec_ih_at Σ g modeled (kc k) (cmd k) φ (uc k) (instc k) v (born_bwd_pred k) pv cd bs nd ih q' d a
         (mkInd (kc k) b0) _ fd fa dtype eq_refl mem) as [A h]. exact h.
     + intros gs j0 it cl0 ct0 b0 eb1.
       revert gs. destruct (born_gselfb kt mt selt K kc cmd selc copies m k) eqn:gb; [intros _|intros []].
       destruct (born_gselfb_spec kt mt selt K kc cmd selc copies m k gb jb idecl jt bt kk cd ct q' d e j0 it
         bfound eb0 ft cfound tk fd fe cl0 ct0 b0 eb1) as [ind [args' [dtype [mind ecp]]]].
       have eb2 := born_gselfb_nodup kt mt selt K kc cmd selc copies m k gb _ _ _ ecp eb1. subst b0.
       destruct (iblock_rec_ih_at Σ g modeled (kc k) (cmd k) φ (uc k) (instc k) v (born_bwd_pred k) pv cd bs nd ih q' d a
         ind args' fd fa dtype mind mem) as [A h]. exact h. }
 have h := cm_rec _ _ _ _ _ (cm_c k) (born_bwd_pred k) step b (Kf k cs ++ Is) y member.
 exact (h cs Is j ad member eb).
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
