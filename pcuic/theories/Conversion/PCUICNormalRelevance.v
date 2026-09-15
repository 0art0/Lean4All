(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICTyping
  PCUICCumulativitySpec PCUICWeakeningTyp PCUICSortRelevance
  PCUICNormalInjectivity PCUICNormal.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Section SortSeparation.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
  (hInj : DeepTypeCtorInjStatement Σ).

(** If a universe were irrelevant, then in the context [X : Sort s],
    proof irrelevance would identify [X] with [X -> X]. Both are types
    inhabiting [Sort s]. Active constructor injectivity separates their
    neutral and product heads. This proof uses no normalization,
    reduction determinism, or relevance-exclusivity premise. *)
Theorem deep_no_sort_at_sProp : @no_sort_at_sProp cf Σ.
Proof.
  intros Γ s hs.
  set (nx := {| binder_name := nAnon; binder_relevance := Irrelevant |}).
  set (na := {| binder_name := nAnon; binder_relevance := relevance_of_sort s |}).
  assert (wfX : wf_local Σ (Γ ,, vass nx (tSort s))).
  { constructor; [exact (typing_wf_local hs)|].
    exact (tt, existT _ sProp (hs, conj I eq_refl)). }
  assert (hX : typing Σ (Γ ,, vass nx (tSort s)) (tRel 0) (tSort s)).
  { exact (type_Rel Σ _ 0 (vass nx (tSort s)) wfX eq_refl). }
  assert (hj : lift_typing typing Σ (Γ ,, vass nx (tSort s))
      (j_vass_s na (tRel 0) s)).
  { exact (tt, existT _ s (hX, conj eq_refl eq_refl)). }
  assert (wfXX : wf_local Σ ((Γ ,, vass nx (tSort s)) ,, vass na (tRel 0))).
  { constructor; [exact wfX|].
    exact (tt, existT _ s (hX, conj I eq_refl)). }
  assert (hX' : typing Σ ((Γ ,, vass nx (tSort s)) ,, vass na (tRel 0))
      (tRel 1) (tSort s)).
  { exact (weakening Σ _ [vass na (tRel 0)] _ _ wfΣ wfXX hX). }
  assert (hP : typing Σ (Γ ,, vass nx (tSort s))
      (tProd na (tRel 0) (tRel 1)) (tSort s)).
  { pose proof (type_Prod Σ _ na _ _ s s hj hX') as h.
    now rewrite sort_of_product_idem in h. }
  assert (hs' : typing Σ (Γ ,, vass nx (tSort s)) (tSort s) (tSort sProp)).
  { exact (weakening Σ _ [vass nx (tSort s)] _ _ wfΣ wfX hs). }
  assert (hc : cumulSpec0 typing Σ (Γ ,, vass nx (tSort s)) Conv
      (tProd na (tRel 0) (tRel 1)) (tRel 0) (tSort s)).
  { apply cumul_PI; [exact hP|exact hX|]. exists sProp. exact (hs', eq_refl). }
  pose proof (hInj _ Conv _ _ s s s (dn_whnf_prod Σ _ _ _ _)
    (dn_whnf_ne Σ _ _ (dn_whne_rel Σ (Γ ,, vass nx (tSort s)) 0 eq_refl)) hP hX hc) as ag.
  destruct (deep_product_agreement_left ag)
    as [na' [A' [B' [[[e _] _] _]]]]. discriminate e.
Qed.

Corollary deep_sort_not_irrelevant Γ s :
  is_irrelevant typing Σ Γ (tSort s) -> False.
Proof. exact (sort_not_irrelevant_of_no_sort_at_sProp deep_no_sort_at_sProp Γ s). Qed.
End SortSeparation.

(** This is universe separation, not the full [relevance_exclusive]
    statement: the latter compares arbitrary types assigned to the same
    term. In particular, no uniqueness of the sorting relevance of an
    arbitrary type is claimed here. The active reduction theorems avoid
    this premise by reading relevance from declarations. *)
