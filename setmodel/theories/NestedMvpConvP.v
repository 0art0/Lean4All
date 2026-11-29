(* Distributed under the terms of the MIT license. *)
(** * Run 80 (D79-1): product congruence with conversion in binder domains

    [mvp_pcv dcv T Γ s B] relates two products [tProd na s1 s2 A C] and
    [tProd na' s1 s2 A' C'] with the same relevance and sorts, compared at
    [s = sort_of_product s1 s2]: the domains are equal, related by the inner
    oracle [dcv] (e.g. a delta step, [mvp_cv_cong]) or again by [mvp_pcv];
    the codomains likewise, under the binder of the left side.  This is the
    rule [conv_Prod], so the oracle is sound in the typed-conversion form
    [mvp_cv_conv_sound] whenever [dcv] is ([mvp_pcv_conv_sound]), not only in
    the weak form [mvp_cv_sound].

    [mvp_cv_pc decls] is [mvp_cv_cong decls] (head delta on both sides,
    congruence on inductives and applications) closed under that product
    congruence: it accepts [Π (Γ : context). X] against
    [Π (Γ : list (context_decl ..)). X], which [mvp_cv_d2] refuses (run 78,
    constructor [type_Case] of [typing]).  Structural, no fuel. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment EnvironmentTyping.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec PCUICWfUniverses
  PCUICGuardSpecification PCUICClosedTyp.
From MetaRocq.SetModel Require Import NestedMvpInfer NestedMvpConv.
Set Default Goal Selector "!".

Section ConvP.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.
Context (dcv : context -> Sort.t -> term -> term -> bool).

Fixpoint mvp_pcv (T : term) (Γ : context) (s : Sort.t) (B : term) {struct T} : bool :=
  match T, B with
  | tProd na s1 s2 A C, tProd na' s1' s2' A' C' =>
    let Γ' := Γ ,, vass na s1 A in
    (binder_relevance na == binder_relevance na') && (s1 == s1') && (s2 == s2') &&
    (s == Sort.sort_of_product s1 s2) && (relevance_of_sort s1 == binder_relevance na) &&
    mvp_check_app lk oki Γ A (tSort s1) &&
    (if A == A' then true else if dcv Γ s1 A A' then true else mvp_pcv A Γ s1 A') &&
    (if C == C' then mvp_check_app lk oki Γ' C (tSort s2)
     else if dcv Γ' s2 C C' then true else mvp_pcv C Γ' s2 C')
  | _, _ => false
  end.

Definition mvp_cv_p (Γ : context) (s : Sort.t) (T B : term) : bool := mvp_pcv T Γ s B.
End ConvP.

(** The congruence oracle closed under products. *)
Definition mvp_cv_pc (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}
  (decls : global_declarations) (Γ : context) (s : Sort.t) (T B : term) : bool :=
  if mvp_cv_cong lk oki decls Γ s T B then true else mvp_pcv lk oki (mvp_cv_cong lk oki decls) T Γ s B.

Section Sound.
Context (lk : kername -> option global_decl) (oki : universes_decl -> Instance.t -> bool) {orc : mvp_orc}.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : GuardCheckerCorrect}.
Context (Σ : global_env_ext) (wfΣ : wf Σ)
  (hlk : forall k, lk k = lookup_env Σ.1 k)
  (hoki : forall ud u, oki ud u -> forallb (wf_universeb Σ) u -> consistent_instance_ext Σ ud u)
  {hup : mvp_up_sound (global_constraints Σ.1)}.

Lemma mvp_pcv_conv_sound dcv (hd : mvp_cv_conv_sound Σ dcv) T : forall Γ s B,
  mvp_pcv lk oki dcv T Γ s B -> wf_local Σ Γ -> wf_universes Σ T -> wf_universes Σ B ->
  convSpec0 typing Σ Γ T B (tSort s).
Proof.
  induction T as [| | | | |na s1 s2 A IHA C IHC| | | | | | | | | | | | |]; intros Γ s0 B; cbn; try discriminate.
  destruct B as [| | | | |na' s1' s2' A' C'| | | | | | | | | | | | |]; try discriminate.
  cbv zeta.
  move=> /andP [/andP [/andP [/andP [/andP [/andP [/andP [en es1] es2] es] er] hcA] hA] hC] hw hu hu'.
  apply eqb_eq in en. apply eqb_eq in es1. apply eqb_eq in es2. apply eqb_eq in es. apply eqb_eq in er.
  subst s1' s2' s0.
  move/and4P: hu => [hus1 hus2 huA huC]. move/and4P: hu' => [_ _ huA' huC'].
  have tA : Σ ;;; Γ |- A : tSort s1 := mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) Γ A _ hcA hw huA.
  have lA : lift_typing typing Σ Γ (j_vass_s na A s1).
  { split; [exact tt|]. exists s1. split; [exact tA|]. constructor. split; [reflexivity|exact er]. }
  have hw' : wf_local Σ (Γ ,, vass na s1 A) by (apply All_local_env_snoc; [exact hw|exact lA]).
  have cA : convSpec0 typing Σ Γ A A' (tSort s1).
  { destruct (A == A') eqn:e.
    - apply eqb_eq in e. subst A'. exact (conv_Refl typing Σ Γ _ _ tA).
    - destruct (dcv Γ s1 A A') eqn:hdc.
      + destruct (hd Γ s1 A A' hdc hw huA huA') as [e'|c]; [|exact c].
        subst A'. rewrite eqb_refl in e. discriminate.
      + exact (IHA Γ s1 A' hA hw huA huA'). }
  have cC : convSpec0 typing Σ (Γ ,, vass na s1 A) C C' (tSort s2).
  { destruct (C == C') eqn:e.
    - apply eqb_eq in e. subst C'.
      exact (conv_Refl typing Σ _ _ _ (mvp_check_app_sound lk oki Σ hlk hoki (hup := hup) _ C _ hC hw' huC)).
    - destruct (dcv (Γ ,, vass na s1 A) s2 C C') eqn:hdc.
      + destruct (hd _ s2 C C' hdc hw' huC huC') as [e'|c]; [|exact c].
        subst C'. rewrite eqb_refl in e. discriminate.
      + exact (IHC _ s2 C' hC hw' huC huC'). }
  refine (conv_Prod typing Σ Γ na na' A A' C C' s1 s1 s2 s2 _ _ _ _ _ lA cA cC).
  - exact en.
  - reflexivity.
  - now apply/wf_sort_reflect.
  - reflexivity.
  - now apply/wf_sort_reflect.
Qed.

Lemma mvp_cv_p_conv_sound dcv (hd : mvp_cv_conv_sound Σ dcv) : mvp_cv_conv_sound Σ (mvp_cv_p lk oki dcv).
Proof.
  intros Γ s T B h hw hu hu'. right. exact (mvp_pcv_conv_sound dcv hd T Γ s B h hw hu hu').
Qed.

Theorem mvp_cv_pc_conv_sound decls : mvp_cv_conv_sound Σ (mvp_cv_pc lk oki decls).
Proof.
  pose proof (@mvp_cv_cong_conv_sound lk oki orc cf gc pc pst gcc Σ wfΣ hlk hoki hup decls) as hc.
  intros Γ s T B. rewrite /mvp_cv_pc. destruct (mvp_cv_cong lk oki decls Γ s T B) eqn:h.
  - intros _. exact (hc Γ s T B h).
  - intros h'. exact (mvp_cv_p_conv_sound _ hc Γ s T B h').
Qed.

Corollary mvp_cv_pc_sound decls : mvp_cv_sound Σ (mvp_cv_pc lk oki decls).
Proof. exact (mvp_cv_sound_of_conv Σ wfΣ _ (mvp_cv_pc_conv_sound decls)). Qed.
End Sound.
