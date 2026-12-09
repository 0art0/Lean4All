(* Distributed under the terms of the MIT license. *)
(* run 212: libraries required by the merged modules below *)
Require Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool MetaRocq.Utils.utils MetaRocq.Common.config.
Require MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment.
Require MetaRocq.Common.EnvironmentTyping MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils.
Require MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICCumulativitySpec MetaRocq.PCUIC.PCUICGuardSpecification.
Require MetaRocq.PCUIC.PCUICWfUniverses MetaRocq.SetModel.Nested.NestedMvpInfer.
(** * Run 92 (D91-1): sort-tracked lift chains for the born β step

    The born route meets β redexes [tApp na sA sB A B (λ na' sA' sB' A' B' b) a]
    whose lambda annotations differ from the node's:
    - the node domain is [A'] or a lift [tUp s s' A'] of it, with any sort;
    - the node codomain [B] differs from [B'] by lifted inner domains
      ([Π x : ↑D. C] for [Π x : D. C']) and by universe annotations that the
      universe oracle proves equal.

    This file proves, without [DeepNormalizationIn] or the type-constructor
    injectivity hypothesis:
    - (a) [mvp_ctx_retype]: a judgement in [Γ ,, vass na' sA' A'] moves to
      [Γ ,, vass na sA A] once [tRel 0 : lift0 1 A'] holds there;
    - a sort-tracked chain [mvp_sch] (conversion at the tracked sort, raise,
      lower, resort by [eq_sort]) with its transport lemma [mvp_sch_type];
    - (b) [mvp_sch_prod]: a chain under a binder gives a chain between the
      products (the codomain congruence, generalising [cod_raise]);
    - (c) the decidable check [mvp_lrel] and its soundness [mvp_lrel_sound],
      using the oracle through [mvp_up_sound] only;
    - the β step [mvp_nbeta2] and [mvp_nbeta2_sound]. *)
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICTyping PCUICCumulativitySpec
  PCUICGuardSpecification PCUICWfUniverses PCUICSubslet PCUICSubstitution PCUICConversionBoundary
  PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From MetaRocq.PCUIC Require PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require PCUICArityRaise PCUICProductChains.
From MetaRocq.SetModel Require Import NestedMvpInfer.
Set Default Goal Selector "!".

(** ** Sort facts *)

Lemma mvp_leq_antisym φ s s' : leq_sort φ s s' -> leq_sort φ s' s -> eq_sort φ s s'.
Proof.
  destruct s, s'; cbn; try done. intros h1 h2. by apply eq_universe_leq_universe.
Qed.

Lemma mvp_eq_leq φ s s' : eq_sort φ s s' -> leq_sort φ s s'.
Proof.
  destruct s, s'; cbn; try done. intros h. by apply eq_universe_leq_universe in h as [].
Qed.

Lemma mvp_eq_sym φ s s' : eq_sort φ s s' -> eq_sort φ s' s.
Proof.
  intros h. apply mvp_leq_antisym; [apply (mvp_eq_leq φ s' s)|apply mvp_eq_leq]; try exact h.
  destruct s, s'; cbn in *; try done. by symmetry.
Qed.

Lemma mvp_sop_idem φ s1 s2 :
  eq_sort φ (Sort.sort_of_product s1 (Sort.sort_of_product s1 s2)) (Sort.sort_of_product s1 s2).
Proof.
  apply mvp_leq_antisym; [|apply leq_sort_product].
  destruct s1 as [| |u1], s2 as [| |u2]; cbn; try done; try reflexivity.
  intros v hv. rw !val_sup. lia.
Qed.

Lemma mvp_sop_eq_cod φ s1 s2 s2' :
  eq_sort φ s2 s2' -> eq_sort φ (Sort.sort_of_product s1 s2) (Sort.sort_of_product s1 s2').
Proof.
  intros h. apply mvp_leq_antisym; apply leq_sort_product_mon; try reflexivity.
  - by apply mvp_eq_leq.
  - by apply mvp_eq_leq, mvp_eq_sym.
Qed.

Lemma mvp_sop_eq_dom φ s1 s1' s2 :
  eq_sort φ s1 s1' -> eq_sort φ (Sort.sort_of_product s1 s2) (Sort.sort_of_product s1' s2).
Proof.
  intros h. apply mvp_leq_antisym; apply sort_of_product_mono_dom.
  - by apply mvp_eq_leq.
  - by apply mvp_eq_leq, mvp_eq_sym.
Qed.

Lemma mvp_super_eq φ s s' : eq_sort φ s s' -> eq_sort φ (Sort.super s) (Sort.super s').
Proof.
  intros h. apply mvp_leq_antisym; apply leq_sort_super.
  - by apply mvp_eq_leq.
  - by apply mvp_eq_leq, mvp_eq_sym.
Qed.

(** ** The oracle-backed sort comparison *)

Definition mvp_seqb {orc : mvp_orc} (s s' : sort) : bool :=
  (s == s') || (mvp_upb s s' && mvp_upb s' s).

Lemma mvp_seqb_sound {orc : mvp_orc} {ϕ} {hs : mvp_up_sound ϕ} s s' :
  mvp_seqb s s' -> eq_sort ϕ s s'.
Proof.
  rw /mvp_seqb. move/orP => [h|/andP [h1 h2]].
  - apply eqb_eq in h. subst s'. destruct s; cbn; try done; reflexivity.
  - apply mvp_leq_antisym; by apply mvp_up_sound_prf.
Qed.

(** ** Decidable checks *)

Section Checks.
Context {orc : mvp_orc}.

(** [mvp_bdom A A']: the node domain [A] is the lambda domain [A'] under
    zero or more lifts. *)
Fixpoint mvp_bdom (A A' : term) : bool :=
  (A == A') || match A with tUp _ _ A0 => mvp_bdom A0 A' | _ => false end.

(** [mvp_lrel sX X sY Y]: [X] (typed at [sX]) reaches [Y] (typed at [sY]) by
    a sort-tracked chain.  Structural on [Y]. *)
Fixpoint mvp_lrel (sX : sort) (X : term) (sY : sort) (Y : term) {struct Y} : bool :=
  ((X == Y) && mvp_seqb sX sY) ||
  match Y with
  | tUp a b Y0 => mvp_lrel sX X a Y0 && mvp_seqb b sY
  | tSort u' =>
    match X with
    | tSort u => mvp_seqb u u' && mvp_seqb sX (Sort.super u') && mvp_seqb (Sort.super u') sY
    | _ => false
    end
  | tProd nY t1 t2 D B2 =>
    match X with
    | tProd na s1 s2 A B =>
      (binder_relevance na == binder_relevance nY) &&
      mvp_seqb sX (Sort.sort_of_product s1 s2) &&
      mvp_seqb (Sort.sort_of_product t1 t2) sY &&
      mvp_lrel s2 B t2 B2 &&
      (((D == A) && mvp_seqb s1 t1) ||
       match D with
       | tUp a b A0 => (A0 == A) && (a == s1) && (b == t1)
       | _ => false
       end)
    | _ => false
    end
  | _ => false
  end.

Definition mvp_nbeta2 (t : term) : option term :=
  match t with
  | tApp na sA sB A B (tLambda na' sA' sB' A' B' b) a =>
    if mvp_bdom A A' && mvp_lrel sB' B' sB B then Some (b {0 := a}) else None
  | _ => None
  end.
End Checks.

(** ** Soundness *)

Section Sound.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ).

Local Abbreviation φ := (global_ext_constraints Σ).

Lemma mvp_wfs {Γ t s} : Σ ;;; Γ |- t : tSort s -> wf_sort Σ s.
Proof. intros h. exact (PCUICWfUniverses.typing_wf_sort (positivity_stable := pst) (gcc := gcc) wfΣ h). Qed.

(** (a) context retyping *)
Lemma mvp_ctx_retype {Γ na sA A na' sA' A' t T} :
  wf_local Σ (Γ ,, vass na sA A) ->
  Σ ;;; Γ ,, vass na sA A |- tRel 0 : lift0 1 A' ->
  Σ ;;; Γ ,, vass na' sA' A' |- t : T ->
  Σ ;;; Γ ,, vass na sA A |- t : T.
Proof.
  intros hw h0 ht.
  have hl := weakening_typing (gcc := gcc) (Σ := Σ) (wfΣ := wfΣ) (Γ := Γ) (Γ' := [vass na' sA' A']) (Γ'' := [vass na sA A]) hw ht.
  change (Σ ;;; (Γ ,, vass na sA A) ,, vass na' sA' (lift0 1 A') |- lift 1 1 t : lift 1 1 T) in hl.
  have := substitution0 (positivity_stable := pst) (gcc := gcc) (Σ := Σ) (wfΣ := wfΣ) hl h0.
  intros h. rw !PCUICArityRaise.rel0_lift_subst in h. exact h.
Qed.

Lemma mvp_weaken1 {Γ d t T} :
  wf_local Σ (Γ ,, d) -> Σ ;;; Γ |- t : T -> Σ ;;; Γ ,, d |- lift0 1 t : lift0 1 T.
Proof.
  intros hw ht.
  exact (weakening_typing (gcc := gcc) (Σ := Σ) (wfΣ := wfΣ) (Γ := Γ) (Γ' := []) (Γ'' := [d]) hw ht).
Qed.

Lemma mvp_bdom_sound {A A'} : mvp_bdom A A' ->
  forall Δ x s, Σ ;;; Δ |- x : lift0 1 A -> Σ ;;; Δ |- lift0 1 A : tSort s ->
  Σ ;;; Δ |- x : lift0 1 A'.
Proof.
  intros h; revert h; induction A; intros h Δ x s0 hu hA; cbn [mvp_bdom] in h;
    (destruct (_ == A') eqn:e; [apply eqb_eq in e; subst A'; exact hu|cbn in h]); try discriminate.
  cbn in hu, hA |- *.
  destruct (inversion_tUp hA) as [h0 [w l]].
  lazymatch goal with IH : is_true (mvp_bdom _ A') -> _ |- _ =>
    exact (IH h Δ x _ (type_Lower _ _ _ _ _ _ hu h0 w l) h0) end.
Qed.

(** sort-tracked chains *)
Inductive mvp_sch (Γ : context) : sort -> term -> sort -> term -> Type :=
| sch_nil s X : mvp_sch Γ s X s X
| sch_conv s X Y s2 Z :
    convSpec0 typing Σ Γ X Y (tSort s) -> mvp_sch Γ s Y s2 Z -> mvp_sch Γ s X s2 Z
| sch_raise s s' X s2 Z :
    Σ ;;; Γ |- X : tSort s -> wf_sort Σ s' -> leq_sort φ s s' ->
    mvp_sch Γ s' (tUp s s' X) s2 Z -> mvp_sch Γ s X s2 Z
| sch_lower s s' X s2 Z :
    Σ ;;; Γ |- X : tSort s -> wf_sort Σ s' -> leq_sort φ s s' ->
    mvp_sch Γ s X s2 Z -> mvp_sch Γ s' (tUp s s' X) s2 Z
| sch_resort s s' X s2 Z :
    eq_sort φ s s' -> wf_sort Σ s' -> mvp_sch Γ s' X s2 Z -> mvp_sch Γ s X s2 Z.

Lemma mvp_resort_ty {Γ X s s'} :
  Σ ;;; Γ |- X : tSort s -> eq_sort φ s s' -> wf_sort Σ s' -> Σ ;;; Γ |- X : tSort s'.
Proof.
  intros h e w.
  have hw := typing_wf_local h.
  have ws : wf_sort Σ s.
  { apply (mvp_wfs h). }
  refine (type_Conv _ _ _ _ _ _ h (type_Sort _ _ _ hw w) _).
  exact (conv_Sort typing Σ Γ s s' hw ws w e).
Qed.

Lemma mvp_sch_type {Γ s X s2 Z} : mvp_sch Γ s X s2 Z -> Σ ;;; Γ |- X : tSort s ->
  (Σ ;;; Γ |- Z : tSort s2) × (forall t, Σ ;;; Γ |- t : X -> Σ ;;; Γ |- t : Z).
Proof.
  induction 1 as [s X|s X Y s2 Z c ch IH|s s' X s2 Z hX w l ch IH|s s' X s2 Z hX w l ch IH
    |s s' X s2 Z e w ch IH]; intros h.
  - split; [exact h|done].
  - destruct (conv_typing wfΣ _ _ _ _ c) as [_ hY].
    destruct (IH hY) as [hZ tr]. split; [exact hZ|].
    intros t ht. exact (tr _ (type_Conv _ _ _ _ _ _ ht hY c)).
  - destruct (IH (type_Up _ _ _ _ _ hX w l)) as [hZ tr]. split; [exact hZ|].
    intros t ht. exact (tr _ (type_Raise _ _ _ _ _ _ ht hX w l)).
  - destruct (IH hX) as [hZ tr]. split; [exact hZ|].
    intros t ht. exact (tr _ (type_Lower _ _ _ _ _ _ ht hX w l)).
  - exact (IH (mvp_resort_ty h e w)).
Qed.

Lemma mvp_sch_trans {Γ s X s2 Y s3 Z} :
  mvp_sch Γ s X s2 Y -> mvp_sch Γ s2 Y s3 Z -> mvp_sch Γ s X s3 Z.
Proof.
  induction 1 as [?|? ? ? ? ? c ch IH|? ? ? ? ? hX w l ch IH|? ? ? ? ? hX w l ch IH
    |? ? ? ? ? e w ch IH]; intros h.
  - exact h.
  - exact (sch_conv _ _ _ _ _ _ c (IH h)).
  - exact (sch_raise _ _ _ _ _ _ hX w l (IH h)).
  - exact (sch_lower _ _ _ _ _ _ hX w l (IH h)).
  - exact (sch_resort _ _ _ _ _ _ e w (IH h)).
Qed.

Import PCUICProductChains.

(** (b) the codomain congruence *)
Lemma mvp_sch_prod {Γ na sA A s B s2 B'} :
  lift_typing typing Σ Γ (j_vass_s na A sA) ->
  mvp_sch (Γ ,, vass na sA A) s B s2 B' ->
  Σ ;;; Γ ,, vass na sA A |- B : tSort s ->
  mvp_sch Γ (Sort.sort_of_product sA s) (tProd na sA s A B)
    (Sort.sort_of_product sA s2) (tProd na sA s2 A B').
Proof.
  intros hA.
  have wA : wf_sort Σ sA := mvp_wfs (vass_s_sorted hA).
  pose proof (conv_Refl typing Σ Γ _ _ (vass_s_sorted hA)) as rA.
  induction 1 as [s X|s X Y s2 Z c ch IH|s s' X s2 Z hX w l ch IH|s s' X s2 Z hX w l ch IH
    |s s' X s2 Z e w ch IH]; intros h.
  - exact (sch_nil _ _ _).
  - destruct (conv_typing wfΣ _ _ _ _ c) as [_ hY].
    have ws := mvp_wfs h.
    refine (sch_conv _ _ _ _ _ _ _ (IH hY)).
    refine (conv_Prod typing Σ Γ na na A A X Y sA sA s s _ _ wA _ ws hA rA c); try reflexivity.
  - set (S' := Sort.sort_of_product sA s').
    have hX1 := type_Up _ _ _ _ _ hX w l.
    have hP0 := type_Prod _ _ _ _ _ _ _ hA hX.
    have hP1 := type_Prod _ _ _ _ _ _ _ hA hX1.
    have wS : wf_sort Σ S' := mvp_wfs hP1.
    have l0 : leq_sort φ (Sort.sort_of_product sA s) S'.
    { apply leq_sort_product_mon; [reflexivity|exact l]. }
    have l1 : leq_sort φ s' S' by apply leq_sort_product.
    have wSS : wf_sort Σ (Sort.sort_of_product sA S') := wf_sort_product wA wS.
    have eS : eq_sort φ (Sort.sort_of_product sA S') S' := mvp_sop_idem _ _ _.
    refine (sch_raise _ _ _ _ _ _ hP0 wS l0 _).
    refine (sch_conv _ _ _ _ _ _ (conv_up_Prod typing Σ Γ na A X sA s S' hA hX wS l0) _).
    refine (sch_resort _ _ _ _ _ _ (mvp_eq_sym _ _ _ eS) wSS _).
    assert (c2 : convSpec0 typing Σ Γ (tProd na sA S' A (tUp s S' X))
              (tProd na sA S' A (tUp s' S' (tUp s s' X))) (tSort (Sort.sort_of_product sA S'))).
    { refine (conv_Prod typing Σ Γ na na A A _ _ sA sA S' S' _ _ wA _ wS hA rA _); try reflexivity.
      exact (conv_Sym _ _ _ _ _ _ (conv_up_up typing Σ _ X s s' S' hX w wS l l1)). }
    refine (sch_conv _ _ _ _ _ _ c2 _).
    refine (sch_resort _ _ _ _ _ _ eS wS _).
    refine (sch_conv _ _ _ _ _ _ (conv_Sym _ _ _ _ _ _
      (conv_up_Prod typing Σ Γ na A (tUp s s' X) sA s' S' hA hX1 wS _)) _); [reflexivity|].
    refine (sch_lower _ _ _ _ _ _ hP1 wS _ (IH hX1)). reflexivity.
  - (* from [Π A (tUp s s' X)] at [sA * s'] down to [Π A X] at [sA * s] *)
    set (S' := Sort.sort_of_product sA s').
    have hX1 := type_Up _ _ _ _ _ hX w l.
    have hP0 := type_Prod _ _ _ _ _ _ _ hA hX.
    have hP1 := type_Prod _ _ _ _ _ _ _ hA hX1.
    have wS : wf_sort Σ S' := mvp_wfs hP1.
    have l0 : leq_sort φ (Sort.sort_of_product sA s) S'.
    { apply leq_sort_product_mon; [reflexivity|exact l]. }
    have l1 : leq_sort φ s' S' by apply leq_sort_product.
    have wSS : wf_sort Σ (Sort.sort_of_product sA S') := wf_sort_product wA wS.
    have eS : eq_sort φ (Sort.sort_of_product sA S') S' := mvp_sop_idem _ _ _.
    refine (sch_raise _ _ _ _ _ _ hP1 wS ltac:(reflexivity) _).
    refine (sch_conv _ _ _ _ _ _
      (conv_up_Prod typing Σ Γ na A (tUp s s' X) sA s' S' hA hX1 wS ltac:(reflexivity)) _).
    refine (sch_resort _ _ _ _ _ _ (mvp_eq_sym _ _ _ eS) wSS _).
    assert (c2 : convSpec0 typing Σ Γ (tProd na sA S' A (tUp s' S' (tUp s s' X)))
              (tProd na sA S' A (tUp s S' X)) (tSort (Sort.sort_of_product sA S'))).
    { refine (conv_Prod typing Σ Γ na na A A _ _ sA sA S' S' _ _ wA _ wS hA rA _); try reflexivity.
      exact (conv_up_up typing Σ _ X s s' S' hX w wS l l1). }
    refine (sch_conv _ _ _ _ _ _ c2 _).
    refine (sch_resort _ _ _ _ _ _ eS wS _).
    refine (sch_conv _ _ _ _ _ _ (conv_Sym _ _ _ _ _ _
      (conv_up_Prod typing Σ Γ na A X sA s S' hA hX wS l0)) _).
    exact (sch_lower _ _ _ _ _ _ hP0 wS l0 (IH hX)).
  - have ws := mvp_wfs h.
    have h' := mvp_resort_ty h e w.
    refine (sch_conv _ _ _ _ _ _
      (conv_Prod typing Σ Γ na na A A X X sA sA s s' _ _ wA e w hA rA (conv_Refl _ _ _ _ _ h)) _);
      try reflexivity.
    refine (sch_resort _ _ _ _ _ _ (mvp_sop_eq_cod _ _ _ _ e) (wf_sort_product wA w) (IH h')).
Qed.

(** (c) soundness of [mvp_lrel] *)
Context {orc : mvp_orc} {hs : mvp_up_sound φ}.

Lemma mvp_sch_resort_end {Γ s X s2 s3 Z} :
  mvp_sch Γ s X s2 Z -> eq_sort φ s2 s3 -> wf_sort Σ s3 -> mvp_sch Γ s X s3 Z.
Proof.
  intros ch e w. refine (mvp_sch_trans ch (sch_resort _ _ _ _ _ _ e w (sch_nil _ _ _))).
Qed.

Lemma mvp_lrel_sound Y : forall Γ sX X sY,
  mvp_lrel sX X sY Y ->
  Σ ;;; Γ |- X : tSort sX -> Σ ;;; Γ |- Y : tSort sY ->
  mvp_sch Γ sX X sY Y.
Proof.
  revert Y. fix IH 1. intros Y Γ sX X sY hl hX hY.
  have wY := mvp_wfs hY.
  destruct Y as [| | |u'|a b Y0|nY t1 t2 D B2| | | | | | | | | | | | | | ];
    cbn [mvp_lrel] in hl;
    (destruct ((X == _) && mvp_seqb sX sY) eqn:e0;
      [apply andb_prop in e0 as [e1 e2]; apply eqb_eq in e1; subst X;
       exact (sch_resort _ _ _ _ _ _ (mvp_seqb_sound _ _ e2) wY (sch_nil _ _ _))|cbn in hl]);
    try discriminate.
  - (* tSort *)
    destruct X as [| | |u| | | | | | | | | | | | | | | | ]; try discriminate.
    move/andP: hl => [/andP [e1 e2] e3].
    apply mvp_seqb_sound in e1, e2, e3.
    have hw := typing_wf_local hX.
    have wu' : wf_sort Σ u' := conv_boundary_Sort_wf hY.
    have wu : wf_sort Σ u := conv_boundary_Sort_wf hX.
    refine (sch_resort _ _ _ _ _ _ e2 (wf_sort_super wu') _).
    refine (sch_conv _ _ _ _ _ _ (conv_Sort typing Σ Γ u u' hw wu wu' e1) _).
    exact (sch_resort _ _ _ _ _ _ e3 wY (sch_nil _ _ _)).
  - (* tUp *)
    move/andP: hl => [hl e]. apply mvp_seqb_sound in e.
    destruct (inversion_tUp hY) as [h0 [w l]].
    refine (mvp_sch_trans (IH Y0 _ _ _ _ hl hX h0) _).
    exact (sch_raise _ _ _ _ _ _ h0 w l (sch_resort _ _ _ _ _ _ e wY (sch_nil _ _ _))).
  - (* tProd *)
    destruct X as [| | | | |nX s1 s2 A B| | | | | | | | | | | | | | ]; try discriminate.
    move/andP: hl => [/andP [/andP [/andP [er e1] e2] hB] hD]. apply eqb_eq in er.
    apply mvp_seqb_sound in e1, e2.
    destruct (PCUICAlphaAdmissible.inversion_tProd hX) as [hA hBX].
    destruct (PCUICAlphaAdmissible.inversion_tProd hY) as [hD' hBY].
    have wsop := mvp_wfs (type_Prod _ _ _ _ _ _ _ hA hBX).
    refine (sch_resort _ _ _ _ _ _ e1 wsop _).
    have wD := mvp_wfs (vass_s_sorted hD').
    have ws2 := mvp_wfs hBX.
    have hwY := vass_s_wf hD'.
    destruct ((D == A) && mvp_seqb s1 t1) eqn:eD0; cbn in hD.
    + apply andb_prop in eD0 as [eD et]. apply eqb_eq in eD. subst D. apply mvp_seqb_sound in et.
      have hBX' : Σ ;;; Γ ,, vass nY t1 A |- B : tSort s2.
      { refine (mvp_ctx_retype hwY _ hBX). exact (type_Rel _ _ 0 _ hwY eq_refl). }
      refine (sch_conv _ _ _ _ _ _ (conv_Prod typing Σ Γ nX nY A A B B s1 t1 s2 s2 er et wD
        ltac:(reflexivity) ws2 hA (conv_Refl _ _ _ _ _ (vass_s_sorted hA))
        (conv_Refl _ _ _ _ _ hBX)) _).
      refine (sch_resort _ _ _ _ _ _ (mvp_sop_eq_dom _ _ _ _ et) (wf_sort_product wD ws2) _).
      refine (mvp_sch_resort_end _ e2 wY).
      exact (mvp_sch_prod hD' (IH B2 _ _ _ _ hB hBX' hBY) hBX').
    + destruct D as [| | | |a b A0| | | | | | | | | | | | | | | ]; try discriminate.
      move/andP: hD => [/andP [eA ea] eb]. apply eqb_eq in eA, ea, eb. subst A0 a b.
      destruct (inversion_tUp (vass_s_sorted hD')) as [_ [w1' l1]].
      have hBX' : Σ ;;; Γ ,, vass nY t1 (tUp s1 t1 A) |- B : tSort s2.
      { refine (mvp_ctx_retype hwY _ hBX).
        have h0 := type_Rel _ _ 0 _ hwY eq_refl. cbn in h0.
        have hAl := mvp_weaken1 hwY (vass_s_sorted hA). cbn in hAl.
        exact (type_Lower _ _ _ _ _ _ h0 hAl w1' l1). }
      have hrel : relevance_of_sort t1 = binder_relevance nX.
      { rw (vass_s_rel hD'). symmetry. exact er. }
      have hjX := vass_s_intro (vass_s_sorted hD') hrel.
      have hwX := vass_s_wf hjX.
      have hBX1 : Σ ;;; Γ ,, vass nX t1 (tUp s1 t1 A) |- B : tSort s2.
      { refine (mvp_ctx_retype hwX _ hBX'). exact (type_Rel _ _ 0 _ hwX eq_refl). }
      have wsop' : wf_sort Σ (Sort.sort_of_product t1 s2) := wf_sort_product wD ws2.
      refine (sch_raise _ _ _ _ _ _ (type_Prod _ _ _ _ _ _ _ hA hBX) wsop'
        (sort_of_product_mono_dom _ _ _ _ l1) _).
      refine (sch_conv _ _ _ _ _ _ (conv_Sym _ _ _ _ _ _
        (conv_up_dom typing Σ Γ nX A B s1 t1 s2 hA hBX hBX1 wD wsop' l1)) _).
      refine (sch_conv _ _ _ _ _ _ (conv_Prod typing Σ Γ nX nY _ _ B B t1 t1 s2 s2 er
        ltac:(reflexivity) wD ltac:(reflexivity) ws2 hjX (conv_Refl _ _ _ _ _ (vass_s_sorted hD'))
        (conv_Refl _ _ _ _ _ hBX1)) _).
      refine (mvp_sch_resort_end _ e2 wY).
      exact (mvp_sch_prod hD' (IH B2 _ _ _ _ hB hBX' hBY) hBX').
Qed.


(** the β step *)
Lemma mvp_nbeta2_sound Γ t t' Ty :
  Σ ;;; Γ |- t : Ty -> mvp_nbeta2 t = Some t' -> convSpec0 typing Σ Γ t t' Ty.
Proof.
  destruct t as [| | | | | | | |na sA sB A B f a| | | | | | | | | | | ]; cbn [mvp_nbeta2]; try discriminate.
  destruct f as [| | | | | |na' sA' sB' A' B' b| | | | | | | | | | | | | ]; try discriminate.
  intros ht.
  lazymatch goal with |- (if ?c then _ else _) = _ -> _ => destruct c eqn:hc; [|discriminate] end.
  intros [= <-].
  move/andP: hc => [hd hl].
  destruct (PCUICAlphaAdmissible.inversion_tApp ht) as [hj [hB [hf ha]]].
  destruct (PCUICAlphaAdmissible.inversion_tLambda hf) as [_ [hB' hb]].
  have hw := vass_s_wf hj.
  have h0 : Σ ;;; Γ ,, vass na sA A |- tRel 0 : lift0 1 A'.
  { refine (mvp_bdom_sound hd _ _ sA (type_Rel _ _ 0 _ hw eq_refl) _).
    exact (mvp_weaken1 hw (vass_s_sorted hj)). }
  have hB'' := mvp_ctx_retype hw h0 hB'.
  have hb' := mvp_ctx_retype hw h0 hb.
  have ch := mvp_lrel_sound B _ _ _ _ hl hB'' hB.
  have hb2 := snd (mvp_sch_type ch hB'') _ hb'.
  refine (PCUICAlphaAdmissible.conv_retarget _ ht).
  exact (conv_beta typing Σ Γ na A b a B sA sB na' A' B' sA' sB' hj hB hb2 ha hf).
Qed.

End Sound.

(* ---- run 212: merged from NestedMvpCapSort.v ---- *)
Module NestedMvpCapSort.
(** * Run 117 (T2 / D116-2): the sort of a capture binder, up to the oracle

    [mvp_cap_binder_wb] (NestedMvpTarget.v) accepted a capture binder
    [x : B] with recorded sort [s'] only when the application-aware
    inference returns literally [tSort s'].  For a template container at
    one of its own levels, e.g. [def@{l l} (Up Sort.t) (Up term)], the
    inference returns the literal [Type{0, BasicAst.191, l}] while the
    binder is annotated [Type{l}]: the two sorts are equal under the
    constraints, and not syntactically.

    [mvp_cap_sort_cvb lk L B s'] is the conversion-aware comparison: the
    inference returns some [tSort s], and [s], [s'] are equal for the
    oracle ([mvp_seqb]: syntactic equality, or the two inequalities
    answered by the oracle), both sorts having their levels in [L]
    ([mvp_levels_wb]; the inferred sort is tested too, so that soundness
    needs no well-formedness of the environment).

    Decidable restriction (documented in NESTED_MODEL_HANDOFF.md, run 117):
    only the sort is compared up to the oracle; the binder type itself is
    still inferred by the strict application-aware inference.

    [mvp_cap_sort_cvb_sound]: the binder type has the recorded sort
    (the inferred typing, [conv_Sort] and [type_Conv]; existing rules
    only, universe facts from the oracle [mvp_upb] alone). *)
Import Stdlib.ssr.ssreflect Stdlib.ssr.ssrbool.
Import MetaRocq.Utils.utils.
Import MetaRocq.Common.config MetaRocq.Common.BasicAst MetaRocq.Common.Universes MetaRocq.Common.Environment MetaRocq.Common.EnvironmentTyping.
Import MetaRocq.PCUIC.PCUICAst MetaRocq.PCUIC.utils.PCUICAstUtils MetaRocq.PCUIC.PCUICTyping MetaRocq.PCUIC.PCUICCumulativitySpec MetaRocq.PCUIC.PCUICGuardSpecification MetaRocq.PCUIC.PCUICWfUniverses.
Import MetaRocq.SetModel.Nested.NestedMvpInfer.
Set Default Goal Selector "!".

Section CapSort.
Context (lk : kername -> option global_decl) {orc : mvp_orc}.

Definition mvp_cap_sort_cvb (L : LevelSet.t) (B : term) (s' : Sort.t) : bool :=
  match mvp_infer_app lk mvp_poly_inst [] B with
  | Some (tSort s) =>
    if mvp_seqb s s' then if mvp_levels_wb L (tSort s) then mvp_levels_wb L (tSort s') else false else false
  | _ => false
  end.

Lemma mvp_cap_sort_cvb_inv L B s' : mvp_cap_sort_cvb L B s' ->
  ∑ s, (mvp_infer_app lk mvp_poly_inst [] B = Some (tSort s)) × (mvp_seqb s s' = true) ×
       (mvp_levels_wb L (tSort s) = true) × (mvp_levels_wb L (tSort s') = true).
Proof.
  rw /mvp_cap_sort_cvb. destruct (mvp_infer_app lk mvp_poly_inst [] B) as [T|]; [|discriminate].
  destruct T; try discriminate.
  destruct (mvp_seqb _ s') eqn:e; [|discriminate].
  destruct (mvp_levels_wb L (tSort _)) eqn:e'; [|discriminate].
  intros h. eexists. repeat split; [exact e|exact e'|exact h].
Qed.

(** The literal comparison is an instance. *)
Lemma mvp_cap_sort_cvb_of_app L B s' :
  mvp_check_app lk mvp_poly_inst [] B (tSort s') -> mvp_levels_wb L (tSort s') -> mvp_cap_sort_cvb L B s'.
Proof.
  rw /mvp_check_app /mvp_cap_sort_cvb. destruct (mvp_infer_app lk mvp_poly_inst [] B) as [T|]; [|discriminate].
  intros e. apply eqb_eq in e. subst T. intros h. rw /mvp_seqb eqb_refl. cbn [orb]. rw h. reflexivity.
Qed.

Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}.

Theorem mvp_cap_sort_cvb_sound (Σ : global_env_ext)
  (hlk : forall k, lk k = lookup_env Σ.1 k) {hup : mvp_up_sound (global_constraints Σ.1)} L B s' :
  LevelSet.Subset L (global_ext_levels Σ) -> mvp_levels_wb L B ->
  mvp_cap_sort_cvb L B s' -> Σ ;;; [] |- B : tSort s'.
Proof.
  intros hL hB h. destruct (mvp_cap_sort_cvb_inv _ _ _ h) as [s [hi [he [hs hs']]]].
  have hwB : wf_universes Σ B := mvp_levels_wb_wf (cf := cf) Σ L B hL hB.
  have tB : Σ ;;; [] |- B : tSort s
    := mvp_infer_app_sound lk mvp_poly_inst (gc := gc) Σ hlk (mvp_poly_inst_sound Σ) (hup := hup) B [] _ hi localenv_nil hwB.
  have w : wf_sort Σ s.
  { have h' := mvp_levels_wb_wf (cf := cf) Σ L _ hL hs. cbn in h'. now apply/wf_sort_reflect. }
  have w' : wf_sort Σ s'.
  { have h' := mvp_levels_wb_wf (cf := cf) Σ L _ hL hs'. cbn in h'. now apply/wf_sort_reflect. }
  have hsd := mvp_up_sound_ext Σ hup.
  refine (type_Conv _ _ _ _ _ _ tB (type_Sort _ _ _ localenv_nil w') _).
  exact (conv_Sort typing Σ [] s s' localenv_nil w w' (mvp_seqb_sound (hs := hsd) s s' he)).
Qed.
End CapSort.
End NestedMvpCapSort.
