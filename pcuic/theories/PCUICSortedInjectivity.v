(* Distributed under the terms of the MIT license. *)
(** Property 1 with its component conversions SORTED.

    [PCUICInjectivity.TypeCtorInjStatement] returns, for two products, an
    [eq_binder_annot], a domain conversion at some sort [s1] and a codomain
    conversion at some sort [s2], and nothing that types the components at
    those sorts. Every consumer needs that typing: [type_Cumul],
    [cumul_Cumul], reindexing a conversion at another sort and composing two
    conversions all take the target's typing at the conversion's own sort.
    Inverting the two products types the components at THEIR own sorts, which
    are not [s1] and [s2], and relating the two needs endpoint typing applied
    to a conversion injectivity produced, which is not a sub-derivation of
    anything and so is out of reach of the bounded endpoint typing of
    PCUICBoundedEndpoint.v. That is the whole reason this file exists.

    So the sorted form is assumed instead, as [SortedTypeCtorInjStatement].
    Three things about its status.

    It is a genuine strengthening of the assumption, and it is recorded in
    TO_REVIEW.md for review: under endpoint typing the two forms are
    equivalent, exactly as [PCUICTypeJoin.sort_coherence_of_type_agreement]
    makes sort coherence and type agreement equivalent, so it must not be
    counted as a weaker or independently established hypothesis.

    It is the form the semantics gives. The components of a logical relation
    at a product come with their typings; it is the passage through a bare
    [cumulSpec0] conclusion that forgets them.

    It is not assumed on top of the old form: [type_ctor_inj_of_sorted]
    recovers [TypeCtorInjStatement] from it by forgetting the decorations, so
    consumers of the old statement keep working and the development has ONE
    injectivity assumption, not two.

    Two of the four cases are repeated verbatim, and two are strengthened.
    The inductive case needs nothing: [conv_spine] already carries each
    product's sorting along the declared arity, so the parameter and index
    comparisons it returns are usable as they stand. Neither does the sort
    case, whose conclusion is a [compare_sort] and carries no conversion at
    all. The product case is the one this file is for, and the NEUTRAL case
    is strengthened in the same way, asking the two sides to be typed at the
    conversion's own sort rather than at sorts of their own. *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICEquality PCUICCumulSize
  PCUICValidity PCUICWfUniverses PCUICClosedTyp PCUICSortRelevance
  PCUICTypeJoin PCUICInjectivity PCUICBoundedEndpoint.
From MetaRocq.PCUIC.Conversion Require Import PCUICConvCheck PCUICWeakHead
  PCUICNormalInjectivity.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

(* ========================================================================== *)
(** * The sorted agreement                                                    *)
(* ========================================================================== *)

Inductive sorted_type_ctor_agree {cf : checker_flags} (Σ : global_env_ext)
    (Γ : context) (pb : conv_pb) : term -> term -> Type :=

(** Unchanged: the conclusion is a comparison of sorts, with no conversion to
    decorate. *)
| stca_Sort : forall s s',
    wf_sort Σ s -> wf_sort Σ s' -> compare_sort Σ pb s s' ->
    sorted_type_ctor_agree Σ Γ pb (tSort s) (tSort s')

(** The case the file is for: the domain comparison is a sorted conversion,
    and so is the codomain's, in the codomain's own context and at the
    ambient direction. *)
| stca_Prod : forall na na' a a' b b' s1 s2,
    eq_binder_annot na na' ->
    sconv Σ Γ a a' s1 ->
    sconv_pb Σ (Γ ,, vass na a) pb b b' s2 ->
    sorted_type_ctor_agree Σ Γ pb (tProd na a b) (tProd na' a' b')

(** Unchanged: [conv_spine] carries the sorting of each product of the
    declared arity, so each argument comparison is already at a domain that
    the spine types. *)
| stca_Ind : forall i u u' args args' s mdecl idecl,
    declared_inductive Σ i mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    conv_spine (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A) (typing Σ) Γ
      (idecl.(ind_type)@[u]) args args' (tSort s) ->
    sorted_type_ctor_agree Σ Γ pb (mkApps (tInd i u) args)
      (mkApps (tInd i u') args')

(** Two neutrals, and this case is strengthened as well: the two sides are
    typed at ONE sort, the conversion's own. The caller's premises do not give
    that, typing the two sides at sorts of their own, so this asks for
    something in the same way the product case does. *)
| stca_ne : forall A B s,
    whne Σ Γ A -> whne Σ Γ B -> sconv Σ Γ A B s ->
    sorted_type_ctor_agree Σ Γ pb A B.
Derive Signature for sorted_type_ctor_agree.

Definition SortedTypeCtorInjStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
  forall Γ pb T T' s s' S,
    whnf Σ Γ T -> whnf Σ Γ T' ->
    Σ ;;; Γ |- T : tSort s ->
    Σ ;;; Γ |- T' : tSort s' ->
    Σ ;;; Γ ⊢ T ≤S[pb] T' : tSort S ->
    sorted_type_ctor_agree Σ Γ pb T T'.

(** Forgetting the decorations. This is what keeps the development at one
    injectivity assumption: everything that took [TypeCtorInjStatement]
    still does, and is fed by this. *)
Lemma type_ctor_agree_of_sorted {cf} {Σ : global_env_ext} {Γ pb T T'} :
  sorted_type_ctor_agree Σ Γ pb T T' -> type_ctor_agree Σ Γ pb T T'.
Proof.
  destruct 1 as [s s' ws ws' cs
                |na na' a a' b b' s1 s2 ea ha hb
                |i u u' args args' s mdecl idecl hd cu cu' cmp sp
                |A B s hne hne' hc].
  - exact (tca_Sort _ _ ws ws' cs).
  - exact (tca_Prod _ _ _ _ _ _ _ _ ea (sconv_conv ha) hb.2.2).
  - exact (tca_Ind _ _ _ _ _ _ _ _ hd cu cu' cmp sp).
  - exact (tca_ne _ _ _ hne hne' (sconv_conv hc)).
Qed.

Lemma type_ctor_inj_of_sorted {cf} {Σ : global_env_ext} :
  SortedTypeCtorInjStatement Σ -> TypeCtorInjStatement Σ.
Proof.
  intros h Γ pb T T' s s' S wT wT' hT hT' c.
  exact (type_ctor_agree_of_sorted (h Γ pb T T' s s' S wT wT' hT hT' c)).
Qed.

(** The development's single injectivity hypothesis is
    [DeepTypeCtorInjStatement], whose product and neutral cases are now
    sorted. This translates it to the weak-head presentation, exactly as
    [type_ctor_inj_of_deep] translates it to the legacy statement by also
    forgetting the decorations: the two presentations of weak-head normality
    and neutrality translate, and the sorted payloads carry over untouched. *)
Lemma sorted_type_ctor_inj_of_deep {cf} {Σ : global_env_ext} :
  DeepTypeCtorInjStatement Σ -> SortedTypeCtorInjStatement Σ.
Proof.
  intros h Γ pb T T' s s' S wT wT' hT hT' c.
  destruct (h Γ pb T T' s s' S (whnf_to_deep wT) (whnf_to_deep wT') hT hT' c)
    as [s0 s0' ws ws' cs|na na' A A' B B' sA sB er cA cB
       |i u u' args args' s0 mdecl idecl d cu cu' eu sp|A B s0 wA wB c'].
  - now constructor.
  - econstructor; [exact er|exact cA|exact cB].
  - econstructor; eassumption.
  - eapply stca_ne; [exact (deep_to_whne wA)|exact (deep_to_whne wB)|exact c'].
Qed.

(* ========================================================================== *)
(** * Injectivity, sorted                                                     *)
(*                                                                            *)
(*  The same three shapes as PCUICInjectivity.v, read off a SORTED            *)
(*  conversion, which is the form PCUICBoundedEndpoint.v's walk carries. The   *)
(*  discriminations are the same; only the payload differs.                   *)
(* ========================================================================== *)

Section SortedInjectivity.
Context {cf : checker_flags} {Σ : global_env_ext}.
Context (hInj : SortedTypeCtorInjStatement Σ).

Lemma sorted_agree_of_sconv_pb {Γ pb T T' s s' S} :
  whnf Σ Γ T -> whnf Σ Γ T' ->
  Σ ;;; Γ |- T : tSort s -> Σ ;;; Γ |- T' : tSort s' ->
  cumulSpec0 typing Σ Γ pb T T' (tSort S) ->
  sorted_type_ctor_agree Σ Γ pb T T'.
Proof using hInj.
  intros wT wT' hT hT' c. exact (hInj Γ pb T T' s s' S wT wT' hT hT' c).
Qed.

(** Injectivity of [tProd], with both components sorted. The two products are
    typed at sorts of the caller's choosing; only the conversion's own sort
    is existential, and now it comes with the typings that make it usable. *)
Lemma sinj_tProd {Γ pb na na' a a' b b' s s' S} :
  Σ ;;; Γ |- tProd na a b : tSort s ->
  Σ ;;; Γ |- tProd na' a' b' : tSort s' ->
  cumulSpec0 typing Σ Γ pb (tProd na a b) (tProd na' a' b') (tSort S) ->
  eq_binder_annot na na'
  × (∑ s1, sconv Σ Γ a a' s1)
  × (∑ s2, sconv_pb Σ (Γ ,, vass na a) pb b b' s2).
Proof using hInj.
  intros h1 h2 hc.
  pose proof (ag := sorted_agree_of_sconv_pb (whnf_tProd Σ Γ na a b)
                      (whnf_tProd Σ Γ na' a' b') h1 h2 hc).
  (* [depelim] discharges the sort case by itself; the inductive case needs
     [mkApps] no-confusion and the neutral one the shape of [whne]. *)
  depelim ag.
  1:{ exact (e, ((s1; s0), (s2; s3))). }
  1:{ exfalso. exact (tProd_not_mkApps_tInd H). }
  exfalso. exact (whne_tProd_False w).
Qed.

Lemma sinj_tSort {Γ pb s0 s1 s s' S} :
  Σ ;;; Γ |- tSort s0 : tSort s ->
  Σ ;;; Γ |- tSort s1 : tSort s' ->
  cumulSpec0 typing Σ Γ pb (tSort s0) (tSort s1) (tSort S) ->
  compare_sort Σ pb s0 s1.
Proof using hInj.
  intros h1 h2 hc.
  exact (inj_tSort (type_ctor_inj_of_sorted hInj) h1 h2 hc).
Qed.

Lemma sinj_tInd {Γ pb i i' u u' args args' s s' S} :
  Σ ;;; Γ |- mkApps (tInd i u) args : tSort s ->
  Σ ;;; Γ |- mkApps (tInd i' u') args' : tSort s' ->
  cumulSpec0 typing Σ Γ pb (mkApps (tInd i u) args) (mkApps (tInd i' u') args')
    (tSort S) ->
  (i = i')
  × cmp_universe_instance (compare_universe Σ Conv) u u'
  × (∑ mdecl idecl s0,
       declared_inductive Σ i mdecl idecl
       × conv_spine (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A)
           (typing Σ) Γ (idecl.(ind_type)@[u]) args args' (tSort s0)).
Proof using hInj.
  intros h1 h2 hc.
  exact (inj_tInd (type_ctor_inj_of_sorted hInj) h1 h2 hc).
Qed.

(** The two shapes the telescope walk has to tell apart: a rigid conclusion
    is not a product. Both are no-confusion, so the undecorated statement
    serves and nothing is lost by going through it. *)
Lemma sno_conf_ind_prod {Γ pb i u args na a b s s' S} :
  Σ ;;; Γ |- mkApps (tInd i u) args : tSort s ->
  Σ ;;; Γ |- tProd na a b : tSort s' ->
  cumulSpec0 typing Σ Γ pb (mkApps (tInd i u) args) (tProd na a b) (tSort S) ->
  False.
Proof using hInj.
  intros h1 h2 hc.
  pose proof (ag := sorted_agree_of_sconv_pb (whnf_tInd Σ Γ i u args)
                      (whnf_tProd Σ Γ na a b) h1 h2 hc).
  depelim ag.
  all: match goal with
       | H : mkApps (tInd _ _) _ = tProd _ _ _ |- _ =>
           exact (tProd_not_mkApps_tInd (eq_sym H))
       | H : tProd _ _ _ = mkApps (tInd _ _) _ |- _ =>
           exact (tProd_not_mkApps_tInd H)
       | H : whne _ _ (tProd _ _ _) |- _ => exact (whne_tProd_False H)
       end.
Qed.

Lemma sno_conf_sort_prod {Γ pb s0 na a b s s' S} :
  Σ ;;; Γ |- tSort s0 : tSort s ->
  Σ ;;; Γ |- tProd na a b : tSort s' ->
  cumulSpec0 typing Σ Γ pb (tSort s0) (tProd na a b) (tSort S) ->
  False.
Proof using hInj.
  intros h1 h2 hc.
  pose proof (ag := sorted_agree_of_sconv_pb (whnf_tSort Σ Γ s0)
                      (whnf_tProd Σ Γ na a b) h1 h2 hc).
  depelim ag.
  all: match goal with
       | H : tSort _ = tProd _ _ _ |- _ => discriminate H
       | H : tProd _ _ _ = tSort _ |- _ => discriminate H
       | H : tSort _ = mkApps (tInd _ _) _ |- _ =>
           exact (tSort_not_mkApps_tInd H)
       | H : whne _ _ (tProd _ _ _) |- _ => exact (whne_tProd_False H)
       end.
Qed.

End SortedInjectivity.
