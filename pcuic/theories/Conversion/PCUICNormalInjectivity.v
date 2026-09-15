(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICEquality PCUICInjectivity PCUICNormal PCUICNormalSound.
Local Open Scope type_scope.
Set Default Goal Selector "!".

(** Apply the existing type-constructor injectivity assumption to certified
    reducts from the NEW normalization relation. Products and sorts are
    normal in both presentations, so these clauses do not need a translation
    of the new irrelevant-case neutrals to the legacy ones. No raw reduction
    soundness, comparison soundness, or specification boundary gap is used.
    These are single-comparison clauses, not injectivity along whole paths. *)
Section CertifiedInjectivity.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hInj : TypeCtorInjStatement Σ).

Lemma certified_product_injectivity Γ pb X Y s
    (hX : type_whnf_certificate Σ Γ X s) (hY : type_whnf_certificate Σ Γ Y s)
    na na' A A' B B' :
  hX.π1 = tProd na A B -> hY.π1 = tProd na' A' B' ->
  cumulSpec0 typing Σ Γ pb X Y (tSort s) ->
  eq_binder_annot na na' *
    (∑ sA, cumulSpec0 typing Σ Γ Conv A A' (tSort sA)) *
    (∑ sB, cumulSpec0 typing Σ (Γ ,, vass na A) pb B B' (tSort sB)).
Proof.
  intros eX eY hc.
  pose proof (type_whnf_certificate_comparison Σ Γ pb X Y s hX hY hc) as hc'.
  destruct hX as [X' [[[rX wX] tX] cX]], hY as [Y' [[[rY wY] tY] cY]].
  cbn in *. subst X' Y'.
  destruct (inj_tProd hInj tX tY hc') as [he [hA hB]].
  exact ((he, hA), hB).
Qed.

Lemma certified_sort_injectivity Γ pb X Y s
    (hX : type_whnf_certificate Σ Γ X s) (hY : type_whnf_certificate Σ Γ Y s)
    u v :
  hX.π1 = tSort u -> hY.π1 = tSort v ->
  cumulSpec0 typing Σ Γ pb X Y (tSort s) -> compare_sort Σ pb u v.
Proof.
  intros eX eY hc.
  pose proof (type_whnf_certificate_comparison Σ Γ pb X Y s hX hY hc) as hc'.
  destruct hX as [X' [[[rX wX] tX] cX]], hY as [Y' [[[rY wY] tY] cY]].
  cbn in *. subst X' Y'.
  exact (inj_tSort hInj tX tY hc').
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
