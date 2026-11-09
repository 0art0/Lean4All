(* Distributed under the terms of the MIT license. *)
(** * Transport of [ctx_inst] over assumption telescopes (milestone G5, phase 4b)

    [ctx_inst_transport]: a map [F] on terms indexed by the de Bruijn depth
    inside the telescope, which sends derivations to derivations (at depth 0)
    and commutes with the single substitutions [subst_telescope] performs,
    transports a [ctx_inst] over an assumption telescope.  Used to move the
    index instances checked in the container ([mvp_inst_check_sound]) to the
    compiled target (universe instance, parameter substitution, renaming,
    weakening).  [ctx_inst_join] glues a parameter part and an index part. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst PCUICTyping PCUICCtxInst PCUICContextSubst.
Set Default Goal Selector "!".

(** [Δ'] is [Δ] mapped by [F] at the telescope depth, both made of assumptions. *)
Definition tele_mapped (F : nat -> term -> term) (Δ Δ' : context) : Prop :=
  #|Δ| = #|Δ'| /\ forall i d d', nth_error Δ i = Some d -> nth_error Δ' i = Some d' ->
    d.(decl_body) = None /\ d'.(decl_body) = None /\ d'.(decl_type) = F i d.(decl_type).

Lemma tele_mapped_subst F t Δ Δ' :
  (forall n T, F n (subst [t] n T) = subst [F 0 t] n (F (S n) T)) ->
  tele_mapped (fun i => F (S i)) Δ Δ' ->
  tele_mapped F (subst_telescope [t] 0 Δ) (subst_telescope [F 0 t] 0 Δ').
Proof.
  intros hc [hl h]. split; [by rw !subst_telescope_length|].
  intros i d d' hd hd'. rw /subst_telescope !nth_error_mapi in hd hd'.
  destruct (nth_error Δ i) as [e|] eqn:he; [|discriminate].
  destruct (nth_error Δ' i) as [e'|] eqn:he'; [|discriminate].
  injection hd as <-. injection hd' as <-. destruct (h i e e' he he') as (b & b' & ty).
  cbn. rw b b' ty Nat.add_0_r hc. now split.
Qed.

Theorem ctx_inst_transport (P Q : context -> term -> term -> Type) Γ Γ' (F : nat -> term -> term)
  (hty : forall t T, P Γ t T -> Q Γ' (F 0 t) (F 0 T))
  (hc : forall t n T, F n (subst [t] n T) = subst [F 0 t] n (F (S n) T)) :
  forall ts Δ Δ', tele_mapped F Δ Δ' -> ctx_inst P Γ ts Δ -> ctx_inst Q Γ' (map (F 0) ts) Δ'.
Proof.
  intros ts Δ Δ' hm ci. induction ci in F, hty, hc, Δ', hm |- *.
  - destruct Δ'; [constructor|]. destruct hm as [hl _]. discriminate.
  - destruct Δ' as [|d' Δ']; [destruct hm as [hl _]; discriminate|].
    destruct (proj2 hm 0 _ d' eq_refl eq_refl) as (_ & hb' & ety). cbn in ety.
    destruct d' as [na' [b'|] T' s']; cbn in hb', ety; [discriminate|]. subst T'.
    cbn. econstructor 2; [apply hty; eassumption|].
    apply (IHci F hty hc). apply tele_mapped_subst; [exact (hc i)|].
    destruct hm as [hl h]. split; [cbn in hl; lia|].
    intros j e e' he he'. exact (h (S j) e e' he he').
  - destruct Δ' as [|d' Δ']; [destruct hm as [hl _]; discriminate|].
    destruct (proj2 hm 0 _ d' eq_refl eq_refl) as (hb & _). discriminate.
Qed.

(** Same telescope shape for a plain [map_decl]. *)
Lemma tele_mapped_mapi (F : nat -> term -> term) Δ :
  (forall d, In d Δ -> d.(decl_body) = None) ->
  tele_mapped F Δ (mapi (fun i d => map_decl (F i) d) Δ).
Proof.
  intros ha. split; [by rw mapi_length|]. intros i d d' hd hd'.
  rw nth_error_mapi hd in hd'. injection hd' as <-.
  have hb := ha d (nth_error_In _ _ hd). cbn. rw hb. now split.
Qed.

(** ** Gluing a parameter part and an index part *)

Lemma context_assumptions_all (Δ : context) : (forall d, In d Δ -> d.(decl_body) = None) -> context_assumptions Δ = #|Δ|.
Proof.
  induction Δ as [|[na [b|] T s] Δ IH]; cbn; intros ha; [reflexivity| |].
  - discriminate (ha _ (or_introl eq_refl)).
  - f_equal. apply IH. intros d hd. exact (ha d (or_intror hd)).
Qed.

Lemma subst_telescope_assumptions s k (Δ : context) : (forall d, In d Δ -> d.(decl_body) = None) ->
  forall d, In d (subst_telescope s k Δ) -> d.(decl_body) = None.
Proof.
  intros ha d hd. rw /subst_telescope in hd.
  apply In_nth_error in hd as [j hj]. rw nth_error_mapi in hj.
  destruct (nth_error Δ j) as [e|] eqn:he; [|discriminate]. injection hj as <-.
  cbn. rw (ha e (nth_error_In _ _ he)). reflexivity.
Qed.

Lemma ctx_inst_join {cf : checker_flags} P Γ ts ts' Δ Δ' :
  ctx_inst P Γ ts Δ -> ctx_inst P Γ ts' (subst_telescope (List.rev ts) 0 Δ') ->
  (forall d, In d Δ -> d.(decl_body) = None) ->
  ctx_inst P Γ (ts ++ ts') (Δ ++ Δ').
Proof.
  intros ci. induction ci in ts', Δ' |- *; cbn; intros ci' ha.
  - by rw subst_telescope_empty in ci'.
  - constructor; [assumption|]. rw subst_telescope_app. apply IHci.
    + have ha' := subst_telescope_assumptions [i] 0 Δ (fun d hd => ha d (or_intror hd)).
      have hl : #|inst| = #|Δ|.
      { rw (ctx_inst_length ci) (context_assumptions_all _ ha') subst_telescope_length. reflexivity. }
      rw subst_app_telescope List.length_rev !Nat.add_0_r in ci'. rw ?subst_telescope_length ?Nat.add_0_r -hl. exact ci'.
    + exact (subst_telescope_assumptions [i] 0 Δ (fun d hd => ha d (or_intror hd))).
  - discriminate (ha _ (or_introl eq_refl)).
Qed.

Lemma assumption_context_rev_In (Δ : context) : assumption_context Δ ->
  forall d, In d (List.rev Δ) -> d.(decl_body) = None.
Proof.
  intros ha d hd. apply In_rev in hd. induction ha as [|na s t Δ ha IH]; [destruct hd|].
  destruct hd as [<-|hd]; [reflexivity|exact (IH hd)].
Qed.
