(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICEquality PCUICConvCheck PCUICNormal PCUICNormalSound.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

(** Type-constructor injectivity for the active normalization presentation.
    This is the same four-way agreement as the legacy interface, with the
    new weak-head predicates and the let-aware generic spine. It assumes no
    endpoint-typing theorem, raw-step soundness, or comparison completeness.
    In particular, component sortings are not added to its conclusion.
    Legacy consumers retain their own interface in PCUICInjectivity. *)
(** A conversion between types together with BOTH endpoints' typings at the
    sort it is indexed by. The agreement below is stated with it, and every
    layer of the development is downstream of this file, so it lives here
    rather than with the bounded endpoint typing that consumes its algebra. *)
Definition sconv_pb {cf : checker_flags} (Σ : global_env_ext) (Γ : context)
    (pb : conv_pb) (A B : term) (s : sort) : Type :=
  (Σ ;;; Γ |- A : tSort s) × (Σ ;;; Γ |- B : tSort s)
  × cumulSpec0 typing Σ Γ pb A B (tSort s).

Definition sconv {cf : checker_flags} (Σ : global_env_ext) (Γ : context)
    (A B : term) (s : sort) : Type := sconv_pb Σ Γ Conv A B s.

Definition sconv_left {cf : checker_flags} {Σ : global_env_ext} {Γ pb A B s}
  (h : sconv_pb Σ Γ pb A B s) : Σ ;;; Γ |- A : tSort s := h.1.
Definition sconv_right {cf : checker_flags} {Σ : global_env_ext} {Γ pb A B s}
  (h : sconv_pb Σ Γ pb A B s) : Σ ;;; Γ |- B : tSort s := h.2.1.
Definition sconv_conv {cf : checker_flags} {Σ : global_env_ext} {Γ pb A B s}
  (h : sconv_pb Σ Γ pb A B s) : cumulSpec0 typing Σ Γ pb A B (tSort s) := h.2.2.

Inductive deep_type_ctor_agree {cf : checker_flags} (Σ : global_env_ext)
    (Γ : context) (pb : conv_pb) : term -> term -> Type :=
| dtca_Sort s s' :
    wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ pb s s' ->
    deep_type_ctor_agree Σ Γ pb (tSort s) (tSort s')
(* The product's components come SORTED: each conversion carries its two
   endpoints, typed at the sort it is indexed by. Without that the
   conclusion is unusable by a proof that runs inside endpoint typing,
   since [type_Cumul], [cumul_Cumul] and reindexing all want the target
   typed at the conversion's own sort, and inverting the two products
   types the components at THEIRS. This is a strengthening of the
   assumption, recorded in TO_REVIEW.md; it is the form the semantics
   gives, the components of a logical relation at a product coming
   typed. *)
| dtca_Prod na na' A A' B B' sA sB :
    eq_binder_annot na na' ->
    sconv Σ Γ A A' sA ->
    sconv_pb Σ (Γ ,, vass na A) pb B B' sB ->
    deep_type_ctor_agree Σ Γ pb (tProd na A B) (tProd na' A' B')
| dtca_Ind i u u' args args' s mdecl idecl :
    declared_inductive Σ i mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    conv_spine (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A) (typing Σ) Γ
      (idecl.(ind_type)@[u]) args args' (tSort s) ->
    deep_type_ctor_agree Σ Γ pb (mkApps (tInd i u) args) (mkApps (tInd i u') args')
(* And so does the neutral case, for the same reason. *)
| dtca_ne A B s :
    whne Σ Γ A -> whne Σ Γ B -> sconv Σ Γ A B s ->
    deep_type_ctor_agree Σ Γ pb A B.
Derive Signature for deep_type_ctor_agree.

Definition DeepTypeCtorInjStatement {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ pb A B s s' S,
    whnf Σ Γ A -> whnf Σ Γ B ->
    typing Σ Γ A (tSort s) -> typing Σ Γ B (tSort s') ->
    cumulSpec0 typing Σ Γ pb A B (tSort S) -> deep_type_ctor_agree Σ Γ pb A B.

Lemma deep_whne_not_product {cf : checker_flags} Σ Γ na A B :
  whne Σ Γ (tProd na A B) -> False.
Proof.
  unfold whne. intro h. depelim h.
  all: match goal with H : _ = mkApps _ _ |- _ =>
    destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
  end.
Qed.

Lemma deep_whne_not_sort {cf : checker_flags} Σ Γ s :
  whne Σ Γ (tSort s) -> False.
Proof.
  unfold whne. intro h. depelim h.
  all: match goal with H : _ = mkApps _ _ |- _ =>
    destruct (mkApps_nisApp (eq_sym H) eq_refl) as [ehead _]; discriminate ehead
  end.
Qed.

Lemma deep_product_agreement {cf : checker_flags} {Σ Γ pb na na' A A' B B'} :
  deep_type_ctor_agree Σ Γ pb (tProd na A B) (tProd na' A' B') ->
  eq_binder_annot na na' *
    (∑ sA, cumulSpec0 typing Σ Γ Conv A A' (tSort sA)) *
    (∑ sB, cumulSpec0 typing Σ (Γ ,, vass na A) pb B B' (tSort sB)).
Proof.
  intro h. dependent destruction h.
  - split; [split; [assumption|eexists; exact (sconv_conv s)]
           |eexists; exact (sconv_conv s0)].
  - destruct (mkApps_nisApp (eq_sym H) eq_refl) as [e _]. discriminate e.
  - exfalso. now eapply deep_whne_not_product.
Qed.

Lemma deep_sort_agreement {cf : checker_flags} {Σ Γ pb s s'} :
  deep_type_ctor_agree Σ Γ pb (tSort s) (tSort s') -> compare_sort Σ pb s s'.
Proof.
  intro h. dependent destruction h.
  - assumption.
  - destruct (mkApps_nisApp (eq_sym H) eq_refl) as [e _]. discriminate e.
  - exfalso. now eapply deep_whne_not_sort.
Qed.

Lemma deep_product_agreement_left {cf : checker_flags} {Σ Γ pb na A B Y} :
  deep_type_ctor_agree Σ Γ pb (tProd na A B) Y ->
  ∑ na' A' B', (Y = tProd na' A' B') * eq_binder_annot na na' *
    (∑ sA, cumulSpec0 typing Σ Γ Conv A A' (tSort sA)) *
    (∑ sB, cumulSpec0 typing Σ (Γ ,, vass na A) pb B B' (tSort sB)).
Proof.
  intro h. dependent destruction h.
  - do 3 eexists.
    split; [split; [split; [reflexivity|assumption]
                   |eexists; exact (sconv_conv s)]
           |eexists; exact (sconv_conv s0)].
  - destruct (mkApps_nisApp (eq_sym H) eq_refl) as [e _]. discriminate e.
  - exfalso. now eapply deep_whne_not_product.
Qed.

Lemma deep_product_red {cf : checker_flags} Σ Γ na A B T :
  whred Σ Γ (tProd na A B) T -> T = tProd na A B.
Proof.
  unfold whred. intro h. depelim h.
  - reflexivity.
  - match goal with r : normal_derivation _ (nj_step _ (tProd _ _ _) _) |- _ =>
      depelim r
    end.
Qed.

Section CertifiedInjectivity.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hInj : DeepTypeCtorInjStatement Σ).

Lemma certified_type_agreement Γ pb X Y s
    (hX : type_whnf_certificate Σ Γ X s) (hY : type_whnf_certificate Σ Γ Y s) :
  cumulSpec0 typing Σ Γ pb X Y (tSort s) ->
  deep_type_ctor_agree Σ Γ pb hX.π1 hY.π1.
Proof.
  intro hc. apply (hInj Γ pb _ _ s s s).
  - exact hX.π2.1.1.2.
  - exact hY.π2.1.1.2.
  - exact hX.π2.1.2.
  - exact hY.π2.1.2.
  - now apply type_whnf_certificate_comparison.
Qed.

Lemma certified_product_injectivity Γ pb X Y s
    (hX : type_whnf_certificate Σ Γ X s) (hY : type_whnf_certificate Σ Γ Y s)
    na na' A A' B B' :
  hX.π1 = tProd na A B -> hY.π1 = tProd na' A' B' ->
  cumulSpec0 typing Σ Γ pb X Y (tSort s) ->
  eq_binder_annot na na' *
    (∑ sA, cumulSpec0 typing Σ Γ Conv A A' (tSort sA)) *
    (∑ sB, cumulSpec0 typing Σ (Γ ,, vass na A) pb B B' (tSort sB)).
Proof.
  intros eX eY hc. pose proof (certified_type_agreement _ _ _ _ _ hX hY hc) as h.
  rw eX eY in h. now apply deep_product_agreement.
Qed.

Lemma certified_sort_injectivity Γ pb X Y s
    (hX : type_whnf_certificate Σ Γ X s) (hY : type_whnf_certificate Σ Γ Y s)
    u v :
  hX.π1 = tSort u -> hY.π1 = tSort v ->
  cumulSpec0 typing Σ Γ pb X Y (tSort s) -> compare_sort Σ pb u v.
Proof.
  intros eX eY hc. pose proof (certified_type_agreement _ _ _ _ _ hX hY hc) as h.
  rw eX eY in h. exact (deep_sort_agreement h).
Qed.
End CertifiedInjectivity.

(** Normalization produces both certificates, and their reducts remain
    cumulatively related at the comparison's original sort. This operation
    assumes normalization only; injectivity is used by consumers above. *)
Definition normalize_type_comparison {cf : checker_flags} {Σ : global_env_ext}
    {wfΣ : wf Σ} {norm : DeepNormalizationIn Σ} Γ pb A B s
    (hA : typing Σ Γ A (tSort s)) (hB : typing Σ Γ B (tSort s))
    (hc : cumulSpec0 typing Σ Γ pb A B (tSort s)) :
    ∑ rA : type_whnf_certificate Σ Γ A s,
    ∑ rB : type_whnf_certificate Σ Γ B s,
      cumulSpec0 typing Σ Γ pb rA.π1 rB.π1 (tSort s).
Proof.
  exists (normalize_type_with_certificate Γ A s hA),
    (normalize_type_with_certificate Γ B s hB).
  now apply type_whnf_certificate_comparison.
Defined.
