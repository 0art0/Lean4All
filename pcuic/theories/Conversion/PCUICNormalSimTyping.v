(* Distributed under the terms of the MIT license. *)
(** Typing facts used by the simulation between related closures.

   The simulation keeps the typing of the term that steps. From it, and from
   uniqueness of types with Property 1, it reads the facts that the closure
   relation does not store: a term that has a product type has no type
   without a product weak-head normal form, and an argument is typed at the
   domain of any product type of its function. *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICSigmaCalculus PCUICInstDef PCUICTyping PCUICCumulativitySpec
  PCUICInstTyp PCUICConvStatements PCUICCumulTypingCore PCUICTypeJoin
  PCUICValidityFull PCUICSubstitution.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormal
  PCUICNormalReduction PCUICNormalDet PCUICNormalInjectivity PCUICNormalComplete
  PCUICDeepTypeJoin PCUICValueShape PCUICNormalInst PCUICNormalClosure.

From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Open Scope sigma_scope.

(** The principal sort of a product. *)
Lemma inversion_Prod_principal {cf : checker_flags} {Σ : global_env_ext} {Γ na A B T} :
  typing Σ Γ (tProd na A B) T ->
  ∑ s1 s2, typing Σ Γ A (tSort s1) × typing Σ (Γ ,, vass na A) B (tSort s2) ×
    typing Σ Γ (tProd na A B) (tSort (Sort.sort_of_product s1 s2)).
Proof.
  intro H. depind H.
  - clear X IHtyping. exists s1, s2. pose proof l as l'.
    destruct l' as (_ & s & hA & es & _). cbn in hA, es. subst s.
    exact (hA, (H, type_Prod _ _ _ _ _ _ _ l H)).
  - eauto.
Qed.

Section SimTyping.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {norm : DeepNormalizationIn Σ}.
Context (hInj : DeepTypeCtorInjStatement Σ).
Context (gaps : CumulTypingStatement Σ).
Context (htel : ind_telescope_let_free Σ).

Local Abbreviation spec Γ t u A := (cumulSpec0 typing Σ Γ Conv t u A).

Let hTest := @irrelevant_case_test_consistent cf Σ wfΣ.
Let hAgree : DeepTypeAgree Σ := deep_type_agree hTest hInj gaps htel.

(** The head of a typed spine is typed. *)
Lemma typing_mkApps_head {Γ l} : forall {h T}, typing Σ Γ (mkApps h l) T -> ∑ A, typing Σ Γ h A.
Proof using wfΣ.
  induction l as [|a l IH]; intros h T ht; [now exists T|].
  destruct (IH _ _ ht) as [A hA].
  destruct (inversion_App hA) as (na & D & C & hf & _). now eexists.
Qed.

(** If one type of a term reduces to a product, so does any other, with
    convertible domains and codomains. *)
Lemma product_type_unique {Γ T A B na D C} :
  typing Σ Γ T A -> typing Σ Γ T B -> whred Σ Γ A (tProd na D C) ->
  ∑ na' D' C', whred Σ Γ B (tProd na' D' C') × eq_binder_annot na na' ×
    (∑ s, spec Γ D D' (tSort s)) × (∑ s, spec (Γ ,, vass na D) C C' (tSort s)).
Proof using wfΣ norm hInj gaps htel.
  intros hA hB r.
  destruct (hAgree Γ T T A B A hA hB (cumul_Refl typing Σ Γ Conv T A hA)) as [S c].
  destruct (conv_agree_deep hInj gaps c) as (X' & Y' & rX & wX & rY & wY & ag).
  pose proof (deep_whnf_unique_det rX wX r (dn_whnf_prod Σ Γ na D C)) as ->.
  destruct (deep_product_agreement_left ag) as (na' & D' & C' & [[[-> ena] hD] hC]).
  exists na', D', C'. exact (rY, (ena, (hD, hC))).
Qed.

(** What the simulation knows of the term that steps: it has a type with no
    product weak-head normal form. *)
Definition rigid_at (Γ : context) (T : term) : Type :=
  ∑ A s, typing Σ Γ T A × typing Σ Γ A (tSort s) × (Sort.is_prop s = false) ×
    (forall na D C, whred Σ Γ A (tProd na D C) -> False).

Lemma rigid_typing {Γ T} : rigid_at Γ T -> ∑ A, typing Σ Γ T A.
Proof using Type. intros (A & s & hA & _). now exists A. Qed.

Lemma rigid_not_product {Γ T B na D C} :
  rigid_at Γ T -> typing Σ Γ T B -> whred Σ Γ B (tProd na D C) -> False.
Proof using wfΣ norm hInj gaps htel.
  intros (A & s & hA & _ & _ & hn) hB r.
  destruct (product_type_unique hB hA r) as (na' & D' & C' & r' & _).
  exact (hn _ _ _ r').
Qed.

(** The argument of a typed application is typed at the domain of any
    product type of the function. *)
Lemma app_arg_typing {Γ f a T G na D C} :
  typing Σ Γ (tApp f a) T -> typing Σ Γ f G -> whred Σ Γ G (tProd na D C) ->
  typing Σ Γ a D.
Proof using wfΣ norm hInj gaps htel.
  intros hT hG r.
  destruct (inversion_App hT) as (na0 & D0 & C0 & hf & ha & _).
  destruct (product_type_unique hG hf r) as (na' & D' & C' & r' & _ & [s hD] & _).
  pose proof (whred_tProd r') as e. injection e as -> -> ->.
  destruct (cumulSpec0_typing_of_boundary Σ wfΣ gaps _ _ _ _ _ hD) as [hDs _].
  eapply type_Cumul; [exact ha|exact hDs|].
  eapply cumulSpec0_change_pb. exact (cumul_Sym typing Σ Γ Conv _ _ _ hD).
Qed.

(** Applying a proof gives a proof. *)
Lemma proof_app {Γ p a T} :
  proof_at Σ Γ p -> typing Σ Γ (tApp p a) T -> proof_at Σ Γ (tApp p a).
Proof using wfΣ norm hInj gaps htel.
  intros (P & hp & hP) hT.
  destruct (inversion_App hT) as (na & D & C & hf & ha & _).
  destruct (validity_sort_full hf) as [s0 hΠ].
  destruct (hAgree Γ p p P _ P hp hf (cumul_Refl typing Σ Γ Conv p P hp)) as [S c].
  pose proof (deep_proof_agree hTest hInj gaps htel Γ _ _ S c hP s0 hΠ) as e0.
  destruct s0; try discriminate e0.
  destruct (inversion_Prod_principal hΠ) as (s1 & s2 & hD & hC & hΠ').
  pose proof (deep_proof_agree hTest hInj gaps htel Γ _ _ _
    (cumul_Refl typing Σ Γ Conv _ _ hΠ) hΠ _ hΠ') as e2.
  assert (s2 = sProp) as -> by (destruct s2, s1; try discriminate e2; reflexivity).
  exists (C {0 := a}). split.
  - exact (type_App Σ Γ p na D C sProp a hΠ hf ha).
  - exact (substitution0 hC ha).
Qed.

Lemma proof_mkApps {Γ l} : forall {p T},
  proof_at Σ Γ p -> typing Σ Γ (mkApps p l) T -> proof_at Σ Γ (mkApps p l).
Proof using wfΣ norm hInj gaps htel.
  induction l as [|a l IH]; intros p T hp hT; [exact hp|].
  cbn in hT |- *. destruct (typing_mkApps_head hT) as [A hA].
  exact (IH _ _ (proof_app hp hA) hT).
Qed.

(** The term that steps is not a proof. *)
Lemma rigid_not_proof {Γ T} : rigid_at Γ T -> proof_at Σ Γ T -> False.
Proof using wfΣ norm hInj gaps htel.
  intros (A & s & hA & hs & p & _) (P & hp & hP).
  destruct (hAgree Γ T T P A P hp hA (cumul_Refl typing Σ Γ Conv T P hp)) as [S c].
  pose proof (deep_proof_agree hTest hInj gaps htel Γ _ _ S c hP s hs) as e.
  rw p in e. discriminate e.
Qed.

End SimTyping.
