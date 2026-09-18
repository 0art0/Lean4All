(* Distributed under the terms of the MIT license. *)
(** Structural facts about deep comparison consumed by the reduction and
   inversion files: re-indexing of conversions along type agreement, the
   inversions of argument spines, and the shapes of neutral derivations.
   Completeness of the comparator itself is no longer proved here: it is
   read off the binary normalization assumption together with uniqueness of
   normal forms ([PCUICNormalDet]). Longer notes:
   [proof-commentary.md#pcuicnormalcomplete]. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICEquality PCUICGlobalEnv PCUICContextConversionTyp
  PCUICCumulTypingCore PCUICConvStatements PCUICConvCheck
  PCUICValidity PCUICValidityFull PCUICWeakeningTyp
  PCUICWeakHead
  PCUICNormal PCUICNormalSound PCUICNormalHeadSound PCUICNormalReduction
  PCUICNormalInjectivity PCUICNormalFormEquality.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

(** [DeepTypeAgree] reconciles the independent sorts of normalization
   witnesses and a conversion. The product case needs this reindexing; the
   proof case also uses it to compare proposition types. [PCUICTypeJoin]
   reduces type agreement to spine obligations. *)
Definition DeepTypeAgree {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ t u A B C,
    typing Σ Γ t A -> typing Σ Γ u B ->
    cumulSpec0 typing Σ Γ Conv t u C ->
    ∑ S, cumulSpec0 typing Σ Γ Conv A B (tSort S).

(** The re-indexing the reduction phases consume, read off it. *)
Definition DeepTypeSortAlign {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ t u s s',
    typing Σ Γ t (tSort s) ->
    cumulSpec0 typing Σ Γ Conv t u (tSort s') ->
    cumulSpec0 typing Σ Γ Conv t u (tSort s).

Section Align.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (gaps : CumulTypingStatement Σ).

(** Uniqueness of types, read as a re-indexing principle: a conversion holds
    at any type its LEFT side inhabits. *)
Lemma deep_conv_align (hAg : DeepTypeAgree Σ) {Γ t u A C} :
  typing Σ Γ t A -> cumulSpec0 typing Σ Γ Conv t u C ->
  cumulSpec0 typing Σ Γ Conv t u A.
Proof using wfΣ gaps.
  intros hA hconv.
  destruct (cumulSpec0_typing_of_boundary Σ wfΣ gaps Γ Conv t u C hconv) as [htC _].
  destruct (hAg Γ t t A C C hA htC (cumul_Refl typing Σ Γ Conv t C htC))
    as [S hS].
  destruct (cumulSpec0_typing_of_boundary Σ wfΣ gaps Γ Conv A C (tSort S) hS) as [hAS _].
  exact (cumul_Cumul typing Σ Γ Conv t u C A S hconv hAS
           (cumul_Sym typing Σ Γ Conv A C (tSort S) hS)).
Qed.

Lemma deep_type_sort_align_of_agree (hAg : DeepTypeAgree Σ) :
  DeepTypeSortAlign Σ.
Proof using wfΣ gaps.
  intros Γ t u s s' hts hconv. exact (deep_conv_align hAg hts hconv).
Qed.
End Align.

(* ========================================================================== *)

Section Spine.
Context {cf : checker_flags} {Σ : global_env_ext}.

Local Abbreviation convR :=
  (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A).

(** An empty spine has the empty normal form, whatever lets and steps the
    derivation took on the way. *)
Definition spine_nil_property (j : normalization_judgment) : Type :=
  match j with
  | nj_spine _ _ args ns _ => args = [] -> ns = nfNil
  | _ => unit
  end.

Lemma normal_derivation_spine_nil {j} (h : normal_derivation Σ j) :
  spine_nil_property j.
Proof.
  induction h; cbn [spine_nil_property] in *; try exact tt;
    try (intro e; discriminate e); auto.
Qed.

Lemma spine_nil_form {Γ T ns T1} :
  normal_derivation Σ (nj_spine Γ T [] ns T1) -> ns = nfNil.
Proof. intro h. exact (normal_derivation_spine_nil h eq_refl). Qed.

(** A non-empty spine consumes its head argument, again whatever lets and
    steps the derivation took first. *)
Definition spine_cons_property (j : normalization_judgment) : Type :=
  match j with
  | nj_spine Γ _ args ns T1 =>
      forall a args0, args = a :: args0 ->
        ∑ n ns0 na A nA s0 B nB s2, (ns = nfCons (nfArg na.(binder_relevance) nA nB n) ns0)
          × normal_derivation Σ (nj_normal Γ a n A nA s0)
          × normal_derivation Σ (nj_type (Γ ,, vass na A) B nB s2)
          × normal_derivation Σ (nj_spine Γ (B {0 := a}) args0 ns0 T1)
  | _ => unit
  end.

Lemma normal_derivation_spine_cons {j} (h : normal_derivation Σ j) :
  spine_cons_property j.
Proof.
  induction h; cbn [spine_cons_property] in *; try exact tt.
  1:{ intros a0 args0 e. discriminate e. }
  1:{ intros a0 args0 e. noconf e.
      do 9 eexists. split; [reflexivity|split; [|split]; eassumption]. }
  (* the let and step rules pass the argument list and the normal form on *)
  all: assumption.
Qed.

Lemma spine_cons_inv {Γ T a args ns T1} :
  normal_derivation Σ (nj_spine Γ T (a :: args) ns T1) ->
  ∑ n ns0 na A nA s0 B nB s2, (ns = nfCons (nfArg na.(binder_relevance) nA nB n) ns0)
    × normal_derivation Σ (nj_normal Γ a n A nA s0)
    × normal_derivation Σ (nj_type (Γ ,, vass na A) B nB s2)
    × normal_derivation Σ (nj_spine Γ (B {0 := a}) args ns0 T1).
Proof. intro h. exact (normal_derivation_spine_cons h a args eq_refl). Qed.

(** The same two inversions on the comparison, stripping its own lets. *)
Lemma conv_spine_nil_inv {Γ T args' T'} :
  conv_spine convR (typing Σ) Γ T [] args' T' -> args' = [].
Proof.
  intro h. pose proof (e := conv_spine_length h). cbn in e.
  now destruct args'.
Qed.

Lemma conv_spine_cons_inv {Γ T a args a' args' T'} :
  conv_spine convR (typing Σ) Γ T (a :: args) (a' :: args') T' ->
  ∑ A B, convR Γ a a' A × conv_spine convR (typing Σ) Γ B args args' T'.
Proof.
  intro h. depind h.
  - exists A, (B {0 := a}). split; assumption.
  - exact IHh.
Qed.

(** The spine comparison, by induction on the argument list.  The only thing
    it needs beyond the two inversions is completeness at the TERM layer, for
    the arguments themselves. *)
End Spine.

(* ========================================================================== *)
(** * The applied-inductive shape                                             *)
(* ========================================================================== *)

Section IndShape.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** An applied inductive has a canonical head, so it is not neutral.  The
    companion of [deep_whne_not_sort] and [deep_whne_not_product], which
    cannot be proved the same way because the subject IS an application. *)
Lemma deep_whne_not_ind {Γ i u args} :
  whne Σ Γ (mkApps (tInd i u) args) -> False.
Proof using Type.
  intro h. pose proof (e := deep_whne_not_whnf_former h).
  rw (value_head_mkApps (f := tInd i u) eq_refl) in e. discriminate e.
Qed.

End IndShape.

(* ========================================================================== *)
(** * The term layer                                                          *)
(* ========================================================================== *)

(** Whether a term is a PROOF is a property of its type, and the normal form
    records the proposition rather than the proof.  So peeling the proof case
    off needs irrelevance to be stable under conversion, which the sorting of
    the two types does not say by itself. *)
Definition DeepProofAgree {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ A B S,
    cumulSpec0 typing Σ Γ Conv A B (tSort S) ->
    typing Σ Γ A (tSort sProp) ->
    forall s', typing Σ Γ B (tSort s') -> Sort.is_prop s' = true.

(** Two structural facts about the relation that the weak head layer's case
    analysis runs on: which rule each side used is decided by the shape of
    its TYPE, and for that the type has to be known weak head normal and the
    neutral subjects known neutral. *)
Section NormalShape.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Every neutral derivation carries neutrality of its subject.  Two of the
    nine rules do not have it as a premise, and for those it is rebuilt from
    the data they do carry. *)
Definition neutral_whne_property (j : normalization_judgment) : Type :=
  match j with
  | nj_neutral Γ t _ _ _ => normal_derivation Σ (nj_whne Γ t)
  | _ => unit
  end.

Lemma normal_derivation_neutral_whne {j} (h : normal_derivation Σ j) :
  neutral_whne_property j.
Proof using wfΣ.
  induction h; cbn [neutral_whne_property] in *; try exact tt; try assumption.
  2:{ eapply dn_whne_case_empty; try eassumption.
      exact (normal_derivation_source_typing _ h4). }
  eapply dn_whne_case_irrel; eassumption.
Qed.

(** A type in weak head normal form really is one. *)
Definition type_whnf_property (j : normalization_judgment) : Type :=
  match j with
  | nj_type_whnf Γ A _ _ => whnf Σ Γ A
  | _ => unit
  end.

Lemma normal_derivation_type_whnf {j} (h : normal_derivation Σ j) :
  type_whnf_property j.
Proof using wfΣ.
  induction h; cbn [type_whnf_property] in *; try exact tt.
  - apply dn_whnf_sort.
  - apply dn_whnf_prod.
  - apply dn_whnf_ind.
  - now apply dn_whnf_ne.
Qed.
End NormalShape.
