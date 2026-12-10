(* Distributed under the terms of the MIT license. *)
(** * Run 106 (item 1): the typing side of the rechains

    [NestedMvpRechain] ([mvp_rechain], [mvp_rc_arg]) and [NestedMvpRechainD]
    ([mvp_rcd], [mvp_rcd_arg]) only change sort annotations of lifts; their
    model lemmas say the model reading is unchanged.  This file gives the
    typing side, under a sound universe oracle ([mvp_up_sound]) and with the
    existing rules only:

    - typing: the top chain built by [mvp_rechain c u] is typed at
      [tSort u] as soon as its core is typed at [tSort c] and the oracle
      accepts [c ≤ u] ([mvp_rechain_typing], via [type_Up]); for
      [mvp_rc_arg] this is the parameter's declared type
      ([mvp_rc_arg_typing]);
    - canonical form: that chain is convertible to the single lift
      [tUp c u core] ([mvp_rechain_conv_core], via [conv_up_refl],
      [conv_Trans]);
    - convertible to the original: two decidable checks
      ([mvp_rechain_eqb], [mvp_rcd_eqb], and their [_arg] versions) compare
      every changed sort with the old one two-sided through the oracle
      ([mvp_eqsb]); when they pass, the original and the rechained term are
      [eq_term] up to the constraints ([mvp_rc_arg_eq_term],
      [mvp_rcd_eq_term], [mvp_rcd_arg_eq_term]), so two typings at one
      type give [convSpec0] ([mvp_rcd_arg_conv], by
      [PCUICAlphaCase.alpha_convSpec0_closed]).

    The typing of the [mvp_rcd] result itself (lifts changed under binders)
    is not derived from the original's: it is what the checker establishes
    when it re-checks the rechained argument.  No new hypothesis, not wired. *)
From Stdlib Require Import ssreflect ssrbool.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICTyping PCUICCumulativitySpec
  PCUICEquality PCUICGuardSpecification PCUICClosedTyp PCUICWfUniverses.
From MetaRocq.PCUIC Require PCUICAlphaCase.
From MetaRocq.SetModel Require Import NestedMvpIContainer NestedMvpInfer NestedMvpConvZ NestedMvpRechainD.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpRechainD.NestedMvpRechain.
Set Default Goal Selector "!".

(** ** Decidable checks (untrusted transformations, checked sorts) *)
Section Checks.
Context {orc : mvp_orc}.

(** Every lift of the top chain against the sorts [mvp_rechain c u] puts
    there. *)
Fixpoint mvp_rechain_eqb (c u : sort) (t : term) : bool :=
  match t with
  | tUp s s' b =>
    if mvp_noup b then mvp_eqsb s c && mvp_eqsb s' u
    else mvp_eqsb s u && mvp_eqsb s' u && mvp_rechain_eqb c u b
  | _ => true
  end.

Definition mvp_rc_arg_eqb (Σ : global_declarations) (tg : kername) (mt : mutual_inductive_body)
  (ui : Instance.t) (p : context_decl) (a : term) : bool :=
  if mvp_noup a then true else
  match mvp_rc_src Σ tg mt (mvp_strip_up a), mvp_rc_tgt ui p with
  | Some c, Some u => mvp_rechain_eqb c u a
  | _, _ => true
  end.

(** Every inner target [mvp_rcd] resets, against the outer source. *)
Fixpoint mvp_rcd_eqb (t : term) : bool :=
  match t with
  | tProd _ _ _ A B => mvp_rcd_eqb A && mvp_rcd_eqb B
  | tLambda _ _ _ A B u => mvp_rcd_eqb A && mvp_rcd_eqb B && mvp_rcd_eqb u
  | tLetIn _ _ b B u T => mvp_rcd_eqb b && mvp_rcd_eqb B && mvp_rcd_eqb u && mvp_rcd_eqb T
  | tApp _ _ _ A B f a => mvp_rcd_eqb A && mvp_rcd_eqb B && mvp_rcd_eqb f && mvp_rcd_eqb a
  | tInd _ _ args => forallb mvp_rcd_eqb args
  | tConstruct _ _ _ args => forallb mvp_rcd_eqb args
  | tUp s _ A => mvp_rcd_eqb A && match A with tUp _ t' _ => mvp_eqsb t' s | _ => true end
  | _ => true
  end.

Definition mvp_rcd_arg_eqb (Σ : global_declarations) (tg : kername) (mt : mutual_inductive_body)
  (ui : Instance.t) (p : context_decl) (a : term) : bool :=
  mvp_rcd_eqb a && mvp_rc_arg_eqb Σ tg mt ui p (mvp_rcd a).

End Checks.

(** ** Shape facts on [mvp_rcd] *)

Lemma mvp_rcd_up c t' A0 : ∑ X, mvp_rcd (tUp c t' A0) = tUp c t' X.
Proof.
  cbn [mvp_rcd]. destruct (mvp_rcd A0); try (eexists; reflexivity).
Qed.

Section Sound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.
Context (Σ : global_env_ext) (wfΣ : wf Σ)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u)
  {hup : mvp_up_sound (global_constraints Σ.1)}.

Abbreviation eqt napp := (eq_term_upto_univ_napp empty_global_env (eq_universe Σ) (eq_sort Σ) napp).

Let es s s' (h : mvp_eqsb s s') : eq_sort Σ s s'.
Proof.
  move: h. rw /mvp_eqsb. move=> /orP [e|/andP [h1 h2]].
  - apply eqb_eq in e. subst s'. reflexivity.
  - apply leq_sort_antisym; [exact (mvp_up_sound_ext Σ hup _ _ h1)|exact (mvp_up_sound_ext Σ hup _ _ h2)].
Qed.

Lemma eqt_refl napp t : eqt napp t t.
Proof. apply eq_term_upto_univ_refl; tc. Qed.

(** *** Typing of the top chain *)

Lemma mvp_rechain_typing c u Γ t :
  mvp_noup t = false -> Σ ;;; Γ |- mvp_strip_up t : tSort c ->
  mvp_upb c u -> wf_sort Σ u ->
  Σ ;;; Γ |- mvp_rechain c u t : tSort u.
Proof.
  intros hn hb hcu wu. induction t; try discriminate. rename t into A, IHt into IHA. cbn [mvp_rechain].
  cbn [mvp_strip_up] in hb. destruct (mvp_noup A) eqn:e.
  - rw (mvp_strip_up_noup _ e) in hb. exact (type_Up _ _ _ _ _ hb wu (mvp_up_sound_ext Σ hup _ _ hcu)).
  - exact (type_Up _ _ _ _ _ (IHA eq_refl hb) wu ltac:(reflexivity)).
Qed.

(** The rechained chain is the single lift of its core. *)
Lemma mvp_rechain_conv_core c u Γ t :
  wf_local Σ Γ -> mvp_noup t = false -> Σ ;;; Γ |- mvp_strip_up t : tSort c ->
  mvp_upb c u -> wf_sort Σ u ->
  convSpec0 typing Σ Γ (mvp_rechain c u t) (tUp c u (mvp_strip_up t)) (tSort u).
Proof.
  intros hw hn hb hcu wu. induction t; try discriminate. rename t into A, IHt into IHA. cbn [mvp_rechain].
  cbn [mvp_strip_up] in hb |- *. destruct (mvp_noup A) eqn:e.
  - rw (mvp_strip_up_noup _ e) in hb |- *.
    exact (conv_Refl typing Σ Γ _ _ (type_Up _ _ _ _ _ hb wu (mvp_up_sound_ext Σ hup _ _ hcu))).
  - have hR := mvp_rechain_typing c u Γ A e hb hcu wu.
    refine (conv_Trans typing Σ Γ _ _ _ _ (wf_local_closed_context hw) _ (IHA eq_refl hb)).
    exact (conv_up_refl typing Σ Γ _ u u hR wu ltac:(reflexivity)).
Qed.

(** At the parameter's declared type, for [mvp_rc_arg]. *)
Lemma mvp_rc_arg_typing Γ D tg mt ui p a c u :
  mvp_noup a = false -> mvp_rc_src D tg mt (mvp_strip_up a) = Some c -> mvp_rc_tgt ui p = Some u ->
  Σ ;;; Γ |- mvp_strip_up a : tSort c -> mvp_upb c u -> wf_sort Σ u ->
  Σ ;;; Γ |- mvp_rc_arg D tg mt ui p a : subst_instance ui p.(decl_type).
Proof.
  intros hn hs ht hb hcu wu. rw /mvp_rc_arg hn hs ht.
  move: ht. rw /mvp_rc_tgt. destruct (subst_instance ui (decl_type p)); try discriminate.
  move=> [->]. exact (mvp_rechain_typing c u Γ a hn hb hcu wu).
Qed.

(** *** Equal to the original up to the constraints *)

Lemma mvp_rechain_eq_term c u t napp : mvp_rechain_eqb c u t -> eqt napp t (mvp_rechain c u t).
Proof.
  induction t in napp |- *; cbn [mvp_rechain_eqb mvp_rechain]; intros h; try apply eqt_refl.
  rename t into A, IHt into IHA.
  destruct (mvp_noup A).
  - move/andP: h => [h1 h2]. constructor; [exact (es _ _ h1)|exact (es _ _ h2)|apply eqt_refl].
  - move/andP: h => [/andP [h1 h2] h3]. constructor; [exact (es _ _ h1)|exact (es _ _ h2)|exact (IHA _ h3)].
Qed.

Lemma mvp_rc_arg_eq_term D tg mt ui p a napp : mvp_rc_arg_eqb D tg mt ui p a -> eqt napp a (mvp_rc_arg D tg mt ui p a).
Proof.
  rw /mvp_rc_arg_eqb /mvp_rc_arg. destruct (mvp_noup a); [intros _; apply eqt_refl|].
  destruct (mvp_rc_src D tg mt (mvp_strip_up a)) as [c|]; destruct (mvp_rc_tgt ui p) as [u|];
    [apply mvp_rechain_eq_term|intros _; apply eqt_refl..].
Qed.

Lemma eqt_inv_up napp s s' A t t' B : eqt napp (tUp s s' A) (tUp t t' B) -> eqt 0 A B.
Proof. intros h. now depelim h. Qed.

Ltac tac_rcd_list :=
  match goal with
  | |- eq_term_upto_univ_napp _ _ _ ?napp (tInd ?i ?u ?l) _ =>
      have hr := eqt_refl napp (tInd i u l)
  | |- eq_term_upto_univ_napp _ _ _ ?napp (tConstruct ?i ?k ?u ?l) _ =>
      have hr := eqt_refl napp (tConstruct i k u l)
  end.

Lemma mvp_rcd_eq_term t napp : mvp_rcd_eqb t -> eqt napp t (mvp_rcd t).
Proof.
  induction t in napp |- * using term_forall_list_ind; cbn [mvp_rcd_eqb mvp_rcd]; intros h; try apply eqt_refl.
  - move/andP: h => [h1 h2]. constructor; try reflexivity; auto.
  - move/andP: h => [/andP [h1 h2] h3]. constructor; try reflexivity; auto.
  - move/andP: h => [/andP [/andP [h1 h2] h3] h4]. constructor; try reflexivity; auto.
  - move/andP: h => [/andP [/andP [h1 h2] h3] h4]. constructor; try reflexivity; auto.
  - tac_rcd_list. depelim hr. constructor; [assumption|]. apply All2_map_right.
    apply forallb_All in h. eapply All_All2; [exact (All_mix X h)|]. cbn. intros x [hx hx']. exact (hx 0 hx').
  - tac_rcd_list. depelim hr. constructor; [assumption|]. apply All2_map_right.
    apply forallb_All in h. eapply All_All2; [exact (All_mix X h)|]. cbn. intros x [hx hx']. exact (hx 0 hx').
  - move/andP: h => [h1 h2]. have ih := IHt 0 h1. rename t into A.
    destruct (mvp_rcd A) eqn:e; try (constructor; try reflexivity; exact ih).
    destruct A; try (cbn [mvp_rcd] in e; discriminate).
    match goal with |- context [tUp _ _ (tUp ?c0 ?t0 ?A0)] =>
      destruct (mvp_rcd_up c0 t0 A0) as [X eX] end.
    rw eX in e. injection e as -> -> ->.
    have ih' := eqt_inv_up _ _ _ _ _ _ _ ih.
    constructor; try reflexivity. constructor; [reflexivity|exact (es _ _ h2)|exact ih'].
Qed.

Lemma mvp_rcd_arg_eq_term D tg mt ui p a napp :
  mvp_rcd_arg_eqb D tg mt ui p a -> eqt napp a (mvp_rcd_arg D tg mt ui p a).
Proof.
  rw /mvp_rcd_arg_eqb /mvp_rcd_arg. move/andP=> [h1 h2].
  have e1 := mvp_rcd_eq_term a napp h1. have e2 := mvp_rc_arg_eq_term D tg mt ui p (mvp_rcd a) napp h2.
  eapply eq_term_upto_univ_trans; [tc..|exact e1|exact e2].
Qed.

(** *** Convertible to the original *)

(** Both typed at one type: the original and the rechained argument are
    convertible ([alpha_convSpec0_closed], whose comparison of sorts is
    [eq_sort] under the constraints of [Σ]). *)
Lemma mvp_rcd_arg_conv Γ D tg mt ui p a A :
  mvp_rcd_arg_eqb D tg mt ui p a ->
  Σ ;;; Γ |- a : A -> Σ ;;; Γ |- mvp_rcd_arg D tg mt ui p a : A ->
  convSpec0 typing Σ Γ a (mvp_rcd_arg D tg mt ui p a) A.
Proof.
  intros h ha hb. exact (PCUICAlphaCase.alpha_convSpec0_closed (wfΣ := wfΣ) ha hb (mvp_rcd_arg_eq_term D tg mt ui p a 0 h)).
Qed.

Lemma mvp_rc_arg_conv Γ D tg mt ui p a A :
  mvp_rc_arg_eqb D tg mt ui p a ->
  Σ ;;; Γ |- a : A -> Σ ;;; Γ |- mvp_rc_arg D tg mt ui p a : A ->
  convSpec0 typing Σ Γ a (mvp_rc_arg D tg mt ui p a) A.
Proof.
  intros h ha hb. exact (PCUICAlphaCase.alpha_convSpec0_closed (wfΣ := wfΣ) ha hb (mvp_rc_arg_eq_term D tg mt ui p a 0 h)).
Qed.

(** A term of the original type has the rechained type ([type_Conv]). *)
Lemma mvp_rcd_arg_retype Γ D tg mt ui p a s :
  mvp_rcd_arg_eqb D tg mt ui p a ->
  Σ ;;; Γ |- a : tSort s -> Σ ;;; Γ |- mvp_rcd_arg D tg mt ui p a : tSort s ->
  forall t, Σ ;;; Γ |- t : a -> Σ ;;; Γ |- t : mvp_rcd_arg D tg mt ui p a.
Proof.
  intros h ha hb t ht. exact (type_Conv _ _ _ _ _ _ ht hb (mvp_rcd_arg_conv Γ D tg mt ui p a _ h ha hb)).
Qed.



End Sound.
