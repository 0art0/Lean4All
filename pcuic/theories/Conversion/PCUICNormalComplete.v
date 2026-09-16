(* Distributed under the terms of the MIT license. *)
(** * Completeness of the deep comparison, for types and for terms at once

    A normal form determines its subject up to conversion.  The statement
    splits in two, [DeepTypeComparisonComplete] for types and
    [DeepNormalComplete] for terms, and the two are GENUINELY MUTUAL: the
    type layer needs the term layer for the arguments of an applied
    inductive and for a neutral type, and the term layer needs the type
    layer to compare two proofs, whose normal forms record their
    propositions, and to compare two terms at a sort, which are types.  So
    neither can be proved first and handed to the other.

    [normal_derivation_complete] is the one induction over
    [normal_derivation] that proves both.  Its motive covers five of the
    fifteen judgment forms, the two type judgments, the two term judgments
    and [nj_spine], and says at each that the normal form is determined,
    with the right-hand sorting and the conversion's type left free.  The
    cases split as follows.

    - The two REDUCTION phases, [dn_type_red] and [dn_normal_red], are free:
      the rules carry the conversion between a subject and its weak head
      reduct as a decoration, so the two reducts are convertible as soon as
      the two subjects are, and no reduction sequence is ever looked at.
      That is what keeps [dn_iota_irrel], whose premises mention comparison
      of normal forms, out of the way.
    - The SORT and PRODUCT shapes read their components off
      [DeepTypeCtorInjStatement]; the product's two codomains live under
      different binders, and moving one under the other is
      [PCUICNormal.deep_type_ctx].
    - The APPLIED INDUCTIVE shape is the head, the universe instance and the
      argument spine, the last by the [nj_spine] projection of the motive,
      which leaves the three telescopes involved unrelated.
    - A term whose type is a SORT is a type, by [deep_normal_whnf_type], so
      the three canonical type shapes are proved once and used twice.
    - FUNCTION ETA is structural: among the eight weak head rules for terms
      only [dn_normal_fun] carries a product type, [dn_normal_neutral] being
      excluded there by its own eta side condition.  The two eta expanded
      bodies are convertible because the two functions are, weakened by one
      binder and applied to [tRel 0].
    - PROOFS are peeled off by [DeepProofAgree], irrelevance being stable
      under conversion.

    Two residues are left, and both are about the SPECIFICATION rather than
    about normalization:

    - [DeepNeutralComplete], the inversion principle for a conversion
      between two neutrals.  This is (O8) in deep clothing.
    - [DeepNormalCompleteInd], no-confusion for the canonical forms of an
      applied inductive type, where a constructor application, a record eta
      expansion, a cofixpoint application and a neutral all meet.

    Nothing here is admitted.

    ** Why the statement is proved at three independent sorts

    [DeepTypeCtorInjStatement] already sorts its two subjects independently
    and concludes from a conversion at a third sort, and it has to: the
    product shape's domains are normalized at sorts the agreement knows
    nothing about.  So the induction below quantifies the right-hand sort
    and the conversion's sort separately from the left-hand one, and
    [DeepTypeComparisonComplete], which fixes all three, is the instance.
    At the term layer the conversion's type is left free for the same
    reason. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICCumulativitySpec PCUICEquality PCUICGlobalEnv PCUICContextConversionTyp
  PCUICCumulTyping PCUICOpenStatements PCUICAlgoConv
  PCUICValidity PCUICValidityFull PCUICWeakeningTyp
  PCUICNormalLegacy
  PCUICNormal PCUICNormalSound PCUICNormalHeadSound PCUICNormalReduction
  PCUICNormalInjectivity PCUICNormalFormEquality.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".

(* ========================================================================== *)
(** * The two shapes that are not discharged here                             *)
(* ========================================================================== *)

(** The applied-inductive shape. [dtca_Ind] gives equality of the inductive,
    a universe-instance comparison and a [conv_spine] on the arguments; the
    comparator asks for the same three, with the spine compared through
    [nj_spine]. Relating the two is a mutual induction over the spine
    judgments, which this file does not carry out. *)
(** Completeness at the TERM layer, which the argument spine of an applied
    inductive needs: the arguments are arbitrary terms, so comparing their
    normal forms is not a statement about types at all. The two subjects are
    normalized at their own types and the conversion is at a third, for the
    same reason the type-level statement leaves its three sorts free. *)
Definition DeepNormalComplete {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ t u n m A nA B nB s s' C,
    deep_normal Σ Γ t n A nA s -> deep_normal Σ Γ u m B nB s' ->
    cumulSpec0 typing Σ Γ Conv t u C ->
    normal_form_eqb Σ n m = true.

Definition DeepTypeCompleteInd {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ i u args B nA nB s s' S,
    deep_type_whnf Σ Γ (mkApps (tInd i u) args) nA s ->
    deep_type_whnf Σ Γ B nB s' -> whnf Σ Γ B ->
    cumulSpec0 typing Σ Γ Conv (mkApps (tInd i u) args) B (tSort S) ->
    normal_form_eqb Σ nA nB = true.

(** The neutral shape. [dtca_ne] gives only that both sides are neutral and
    convertible; descending into the spine needs an inversion principle for a
    conversion between neutrals. *)
Definition DeepTypeCompleteNe {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ A B nA nB s s' S,
    deep_type_whnf Σ Γ A nA s -> deep_type_whnf Σ Γ B nB s' ->
    whne Σ Γ A -> whnf Σ Γ B ->
    cumulSpec0 typing Σ Γ Conv A B (tSort S) ->
    normal_form_eqb Σ nA nB = true.

(** The SORTING LEVELS have to be brought together, and nothing in the deep
    layer does that.  Three of them meet in the product shape: the left
    domain is normalized at one sort, the right domain at another, and
    [dtca_Prod] relates them at a third, which is why
    [DeepTypeCtorInjStatement] itself already sorts its two subjects
    independently.  Composing the reduction decorations then needs a
    conversion to be re-indexed to a type the left side inhabits.

    What supplies that is UNIQUENESS OF TYPES: two convertible terms have
    convertible types.  It is a statement about the SPECIFICATION, not about
    normalization, which is why it travels separately; and it is the standard
    principality theorem rather than anything specific to this development.
    The term layer needs it in a second place as well, to compare two PROOFS,
    whose normal forms record their propositions.

    It is REDUCED, in PCUICTypeJoin.v, to one fact about ARGUMENT SPINES at
    the two eliminations.  A conversion already types both its sides at its
    own index, so what is left is the one-term statement, that any two types
    of one term are related; and the induction on the term closes fourteen of
    the sixteen shapes, [tCase] and [tProj] excepted.  Those two read their
    conclusion type off the SCRUTINEE's type, so two derivations may read
    different spines off two types of one scrutinee, and [case_type_join] and
    [proj_type_join] are exactly the passage from a relation between those two
    types to one between the conclusion types.  Both are stated at ONE
    conversion at a sort, which is the form Property 1 consumes, so no chain
    reasoning is left in either.  Both are PROVED there, from Property 1 and
    the standing let-free restriction on declared arities, so this statement
    is [PCUICTypeJoin.deep_type_agree_closed]: it costs the development's
    global residues, Property 1 and that restriction, and nothing else.

    It also carries the whole of the RELEVANCE layer's last assumption.
    PCUICRelevanceUnique.v proves [relevance_exclusive] of
    Conversion/PCUICNormalLegacy.v and [RelSortUniqueStatement] of
    Conversion/PCUICOpenStatements.v from this statement together with the
    injectivity of the type constructors, so neither of those is independent
    of it. *)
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
Context (gaps : cumul_typing_gaps Σ).

(** Uniqueness of types, read as a re-indexing principle: a conversion holds
    at any type its LEFT side inhabits. *)
Lemma deep_conv_align (hAg : DeepTypeAgree Σ) {Γ t u A C} :
  typing Σ Γ t A -> cumulSpec0 typing Σ Γ Conv t u C ->
  cumulSpec0 typing Σ Γ Conv t u A.
Proof using wfΣ gaps.
  intros hA hconv.
  destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv t u C hconv) as [htC _].
  destruct (hAg Γ t t A C C hA htC (cumul_Refl typing Σ Γ Conv t C htC))
    as [S hS].
  destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv A C (tSort S) hS) as [hAS _].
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

Local Notation convR :=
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
        ∑ n ns0 A nA s0 B, (ns = nfCons n ns0)
          × normal_derivation Σ (nj_normal Γ a n A nA s0)
          × normal_derivation Σ (nj_spine Γ B args0 ns0 T1)
  | _ => unit
  end.

Lemma normal_derivation_spine_cons {j} (h : normal_derivation Σ j) :
  spine_cons_property j.
Proof.
  induction h; cbn [spine_cons_property] in *; try exact tt.
  1:{ intros a0 args0 e. discriminate e. }
  1:{ intros a0 args0 e. noconf e.
      do 6 eexists. split; [reflexivity|split; eassumption]. }
  (* the let and step rules pass the argument list and the normal form on *)
  all: assumption.
Qed.

Lemma spine_cons_inv {Γ T a args ns T1} :
  normal_derivation Σ (nj_spine Γ T (a :: args) ns T1) ->
  ∑ n ns0 A nA s0 B, (ns = nfCons n ns0)
    × normal_derivation Σ (nj_normal Γ a n A nA s0)
    × normal_derivation Σ (nj_spine Γ B args ns0 T1).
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
Lemma spine_complete (hNorm : DeepNormalComplete Σ) :
  forall args Γ T T' Tc args' ns ns' T1 T2 s,
    normal_derivation Σ (nj_spine Γ T args ns T1) ->
    normal_derivation Σ (nj_spine Γ T' args' ns' T2) ->
    conv_spine convR (typing Σ) Γ Tc args args' (tSort s) ->
    normal_form_eqb Σ ns ns' = true.
Proof.
  induction args as [|a args ih];
    intros Γ T T' Tc args' ns ns' T1 T2 s hL hR hc.
  - rewrite (conv_spine_nil_inv hc) in hR.
    rewrite (spine_nil_form hL) (spine_nil_form hR). reflexivity.
  - destruct args' as [|a' args'].
    { exfalso. pose proof (e := conv_spine_length hc). cbn in e. discriminate e. }
    destruct (conv_spine_cons_inv hc) as (A & B & hr & hc').
    destruct (spine_cons_inv hL) as (n & ns0 & AL & nAL & sL & BL & -> & hnL & hsL).
    destruct (spine_cons_inv hR) as (m & ns1 & AR & nAR & sR & BR & -> & hnR & hsR).
    cbn. apply andb_true_iff. split.
    + exact (hNorm Γ a a' n m AL nAL AR nAR sL sR A hnL hnR hr).
    + exact (ih Γ BL BR B args' ns0 ns1 T1 T2 s hsL hsR hc').
Qed.
End Spine.

(* ========================================================================== *)
(** * The applied-inductive shape                                             *)
(* ========================================================================== *)

Section IndShape.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hInj : DeepTypeCtorInjStatement Σ).

(** An applied inductive has a canonical head, so it is not neutral.  The
    companion of [deep_whne_not_sort] and [deep_whne_not_product], which
    cannot be proved the same way because the subject IS an application. *)
Lemma deep_whne_not_ind {Γ i u args} :
  whne Σ Γ (mkApps (tInd i u) args) -> False.
Proof using Type.
  intro h. pose proof (e := deep_whne_not_whnf_former h).
  rewrite (value_head_mkApps (f := tInd i u) eq_refl) in e. discriminate e.
Qed.

(** The head, the universe instance and the argument spine, in that order.
    The head is settled by the agreement; the instance by
    [normal_instance_eqb_spec], the comparator reading universes modulo the
    ambient constraints exactly as [compare_universe] at [Conv] does; and
    the spine by [spine_complete]. *)
Theorem deep_type_complete_ind_of_normal (hNorm : DeepNormalComplete Σ) :
  DeepTypeCompleteInd Σ.
Proof using wfΣ hInj.
  Local Ltac bad :=
    solve [ exfalso;
            first
              [ solve [now eapply deep_whne_not_sort]
              | solve [now eapply deep_whne_not_ind]
              | match goal with
                | H : _ = _ |- _ =>
                    solve [ destruct (mkApps_nisApp H eq_refl) as [eh _];
                            discriminate eh
                          | destruct (mkApps_nisApp (eq_sym H) eq_refl) as [eh _];
                            discriminate eh ]
                end ] ].
  intros Γ i u args B nA nB s s' S hA hB wB hconv.
  pose proof (hAS := normal_derivation_type_sorting Σ _ hA). cbn in hAS.
  pose proof (hBS := normal_derivation_type_sorting Σ _ hB). cbn in hBS.
  assert (wA : whnf Σ Γ (mkApps (tInd i u) args)) by apply dn_whnf_ind.
  pose proof (ag := hInj Γ Conv (mkApps (tInd i u) args) B s s' S wA wB
                      hAS hBS hconv).
  depelim ag; try bad.
  (* dtca_Ind *)
  unfold deep_type_whnf in hA, hB.
  depelim hA; try bad. depelim hB; try bad.
  cbn.
  (* the three subject equations identify the inductive, the instance and
     the argument list on each side *)
  destruct (mkApps_eq_inj H eq_refl eq_refl) as [e1 e2]. noconf e1. subst args0.
  destruct (mkApps_eq_inj H0 eq_refl eq_refl) as [e3 e4]. noconf e3. subst args1.
  destruct (mkApps_eq_inj H1 eq_refl eq_refl) as [e5 e6]. noconf e5. subst args2.
  repeat (apply andb_true_iff; split).
  - apply eqb_refl.
  - apply normal_instance_eqb_spec. exact c1.
  - eapply spine_complete; [exact hNorm|exact hA|exact hB|exact c2].
Qed.
End IndShape.

(* ========================================================================== *)
(** * The neutral shape                                                       *)
(*                                                                            *)
(*  A neutral TYPE is a neutral TERM, inhabiting a sort.  So this shape does   *)
(*  not need a comparison principle of its own: it reduces to completeness at  *)
(*  the term layer, the same statement the argument spine already needs.  The  *)
(*  two side conditions of [dn_normal_neutral], which exclude function eta     *)
(*  and record eta, are vacuous here because the type in question is a SORT.   *)
(* ========================================================================== *)

Section NeShape.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hInj : DeepTypeCtorInjStatement Σ).

(** A neutral type, read as a normalized term at its own sort.  Both
    reductions are reflexive: the subject is already weak head normal and so
    is the sort it inhabits. *)
Lemma deep_type_neutral_normal {Γ A nA s} :
  typing Σ Γ A (tSort s) -> whnf Σ Γ A ->
  normal_derivation Σ (nj_neutral Γ A nA (tSort s) (Sort.super s)) ->
  deep_normal Σ Γ A nA (tSort s) (nfSort s) (Sort.super s).
Proof using wfΣ.
  intros hAS wA hne.
  assert (hws : wf_sort Σ s).
  { destruct (validity_sort_full hAS) as [S0 hS0]. exact (inversion_Sort_wf hS0). }
  assert (hsort : typing Σ Γ (tSort s) (tSort (Sort.super s)))
    by (apply type_Sort; [exact (typing_wf_local hAS)|exact hws]).
  eapply dn_normal_red.
  - eapply dn_red_type;
      [exact hsort|apply dn_red_refl|apply dn_whnf_sort|now apply cumul_Refl].
  - eapply dn_red_term;
      [exact hsort|exact hAS|apply dn_red_refl|exact wA|now apply cumul_Refl].
  - eapply dn_normal_neutral; [now apply dn_type_sort|exact I| |exact hne].
    intros i u args mdecl idecl e _.
    destruct (mkApps_nisApp (eq_sym e) eq_refl) as [eh _]. discriminate eh.
  - (* the sort of a sort is never [sProp] by construction *)
    now destruct s.
Qed.

Theorem deep_type_complete_ne_of_normal (hNorm : DeepNormalComplete Σ) :
  DeepTypeCompleteNe Σ.
Proof using wfΣ hInj.
  Local Ltac bad' :=
    solve [ exfalso;
            first [ solve [now eapply deep_whne_not_sort]
                  | solve [now eapply deep_whne_not_product]
                  | solve [now eapply deep_whne_not_ind] ] ].
  intros Γ A B nA nB s s' S hA hB wA wB hconv.
  pose proof (hAS := normal_derivation_type_sorting Σ _ hA). cbn in hAS.
  pose proof (hBS := normal_derivation_type_sorting Σ _ hB). cbn in hBS.
  pose proof (ag := hInj Γ Conv A B s s' S (dn_whnf_ne Σ Γ A wA) wB
                      hAS hBS hconv).
  (* the left side is neutral, so the agreement can only be [dtca_ne], which
     reports the right side neutral too *)
  assert (wneB : whne Σ Γ B) by (depelim ag; try bad'; assumption).
  unfold deep_type_whnf in hA, hB.
  depelim hA; try bad'. depelim hB; try bad'.
  exact (hNorm Γ A B nA nB (tSort s) (nfSort s) (tSort s') (nfSort s')
           (Sort.super s) (Sort.super s') (tSort S)
           (deep_type_neutral_normal t (dn_whnf_ne Σ Γ A wA) hA2)
           (deep_type_neutral_normal t0 wB hB2) hconv).
Qed.
End NeShape.

(* ========================================================================== *)
(** * The term layer: its reduction phase                                     *)
(* ========================================================================== *)

(** Completeness at the term layer, restricted to WEAK HEAD NORMAL subjects
    at RELEVANT types.  The proofs are peeled off first, and the reduction
    phases after that, so what is left is a comparison of two canonical or
    neutral terms. *)
Definition DeepNormalCompleteWhnf {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ t u n m A nA B nB s s' C,
    deep_normal_whnf Σ Γ t n A nA s -> deep_normal_whnf Σ Γ u m B nB s' ->
    cumulSpec0 typing Σ Γ Conv t u C ->
    normal_form_eqb Σ n m = true.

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

Section NormalRed.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (gaps : cumul_typing_gaps Σ).
Context (hAg : DeepTypeAgree Σ).
Context (hProof : DeepProofAgree Σ).
Context (hType : DeepTypeComparisonComplete Σ).

(** NOTE ON MUTUALITY.  [hType] is a hypothesis here and
    [DeepNormalComplete] is a hypothesis of the type layer, and the two are
    genuinely mutual: the type layer needs the term layer for the arguments
    of an applied inductive and for neutral types, and the term layer needs
    the type layer to compare two PROOFS, whose normal forms record their
    propositions, and to compare two terms at a SORT, which are types.  So
    the two cannot be composed by a client as they stand.  What closes the
    circle is [normal_derivation_complete] below, ONE induction over
    [normal_derivation] whose motive covers the two type judgments, the two
    term judgments and [nj_spine] at once, and which assumes neither of the
    two statements.  This theorem is kept as the standalone account of why
    the reduction phase of the term layer is free, which is the part of that
    induction that is easiest to read on its own.

    The reduction phase of the term layer, exactly as
    [PCUICNormal.deep_type_comparison_complete_of_whnf] is for types:
    [dn_red_term] carries the conversion between a term and its weak head
    reduct as a decoration, and [dn_red_type] does the same for its type, so
    the two reducts are convertible as soon as the two subjects are.  The
    re-indexing is [DeepTypeAgree], and the proof case is peeled off first
    because it takes no reduction at all. *)
Theorem deep_normal_complete_of_whnf (hW : DeepNormalCompleteWhnf Σ) :
  DeepNormalComplete Σ.
Proof using wfΣ gaps hAg hProof hType.
  intros Γ t u n m A nA B nB s s' C hL hR hconv.
  unfold deep_normal in hL, hR.
  depelim hL; depelim hR.

  (* both sides are PROOFS: the normal forms are the two propositions, and
     uniqueness of types is what relates them *)
  1:{ destruct (hAg Γ t u A B C t1 t2 hconv) as [S hAB].
      pose proof (hAp := deep_type_typing Σ Γ A nA0 sProp hL).
      cbn. exact (hType Γ A B nA0 nA sProp hL hR
                    (deep_conv_align gaps hAg hAp hAB)). }

  (* one side is a proof and the other is not: impossible, because
     irrelevance is stable under conversion *)
  1:{ exfalso.
      pose proof (huA' := normal_derivation_source_typing _ hR2). cbn in huA'.
      destruct (normal_derivation_source_typing _ hR1) as [hBs hBA'].
      cbn in hBs, hBA'.
      destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv B A' (tSort s') hBA')
        as [_ hA's].
      destruct (hAg Γ t u A A' C t1 huA' hconv) as [S hAB].
      pose proof (hAp := deep_type_typing Σ Γ A nA0 sProp hL).
      pose proof (hp := hProof Γ A A' S hAB hAp s' hA's).
      congruence. }
  1:{ exfalso.
      pose proof (htA' := normal_derivation_source_typing _ hL2). cbn in htA'.
      destruct (normal_derivation_source_typing _ hL1) as [hAs hAA'].
      cbn in hAs, hAA'.
      destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv A A' (tSort s) hAA')
        as [_ hA's].
      destruct (hAg Γ t u A' B C htA' t1 hconv) as [S hAB].
      pose proof (hBp := deep_type_typing Σ Γ B nA0 sProp hR).
      pose proof (hp := hProof Γ B A' S
                          (cumul_Sym typing Σ Γ Conv A' B (tSort S) hAB) hBp s hA's).
      congruence. }

  (* both sides reduce: the four decorations compose, once they are all
     re-indexed at the left reduct's type *)
  depelim hL2. depelim hR2.
  pose proof (hcl := PCUICClosedTyp.typing_closed_context t1).
  pose proof (hconvA' := deep_conv_align gaps hAg t2 hconv).
  destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv t u A' hconvA') as [_ huA'].
  pose proof (cu := deep_conv_align gaps hAg huA' c0).
  eapply hW; [exact hL3|exact hR3|].
  eapply cumul_Trans; [exact hcl| |].
  - exact (cumul_Sym typing Σ Γ Conv t t' A' c).
  - eapply cumul_Trans; [exact hcl|exact hconvA'|exact cu].
Qed.
End NormalRed.


(* ========================================================================== *)
(** * What the merged induction leaves open                                   *)
(* ========================================================================== *)

(** Two NEUTRAL terms.  Their normal forms record the head, the eliminator
    arguments and, for a case, the predicate together with its context and
    the branches, so comparing them needs an inversion principle for a
    conversion between neutrals: that two convertible neutrals have the same
    head and pairwise convertible eliminator arguments.  A neutral has no
    canonical form to read those components off, so nothing in the deep
    layer manufactures this; it is (O8) in deep clothing. *)
Definition DeepNeutralComplete {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ t u n m A B s s' C,
    normal_derivation Σ (nj_neutral Γ t n A s) ->
    normal_derivation Σ (nj_neutral Γ u m B s') ->
    cumulSpec0 typing Σ Γ Conv t u C ->
    normal_form_eqb Σ n m = true.

(** Two terms in weak head normal form at an APPLIED INDUCTIVE type.  Four
    rules apply there: a constructor application, a record eta expansion, a
    cofixpoint application and a neutral.  Separating them is no-confusion
    for the canonical forms of an inductive type, which is a property of the
    SPECIFICATION rather than of normalization, exactly as
    [DeepTypeCtorInjStatement] is for the canonical forms of a sort. *)
Definition DeepNormalCompleteInd {cf : checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ t u n m i v params nI s B nB s' C,
    normal_derivation Σ (nj_normal_whnf Γ t n (mkApps (tInd i v) params) nI s) ->
    normal_derivation Σ (nj_normal_whnf Γ u m B nB s') ->
    cumulSpec0 typing Σ Γ Conv t u C ->
    normal_form_eqb Σ n m = true.

(* ========================================================================== *)
(** * Terms whose type is a sort                                              *)
(* ========================================================================== *)

Section AtSort.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** A normalized TERM whose type is a sort is a normalized TYPE, with the
    same normal form.  Three of the eight weak head rules are excluded by
    the shape of the type they carry and one by its own eta side condition;
    the neutral rule needs its subject's neutrality rebuilt and its sorting
    brought to [Sort.super].

    This is what lets the term layer's three canonical shapes reuse the type
    layer's case analysis instead of repeating it. *)
Lemma deep_normal_whnf_type {Γ t n S nS U} :
  normal_derivation Σ (nj_normal_whnf Γ t n (tSort S) nS U) ->
  deep_type_whnf Σ Γ t n S.
Proof using wfΣ.
  intro h. depelim h.
  (* a constructor application, a record eta expansion and a cofixpoint
     application all carry an applied inductive as their type, never a sort *)
  all: try (exfalso;
    match goal with
    | H : tSort _ = mkApps _ _ |- _ =>
        destruct (mkApps_nisApp (eq_sym H) eq_refl) as [eh _]; discriminate eh
    end).
  - now apply dn_type_sort.
  - eapply dn_type_prod; eassumption.
  - eapply dn_type_ind; eassumption.
  - (* the neutral rule: its subject's neutrality is rebuilt, and its sorting
       is brought to [Sort.super] by a reflexive type change *)
    assert (hts : typing Σ Γ t (tSort S))
      by exact (normal_derivation_source_typing _ h2).
    assert (hSU : typing Σ Γ (tSort S) (tSort U))
      by exact (normal_derivation_type_sorting Σ _ h1).
    assert (hwS : wf_sort Σ S) by exact (inversion_Sort_wf hSU).
    assert (hsup : typing Σ Γ (tSort S) (tSort (Sort.super S)))
      by (apply type_Sort; [exact (typing_wf_local hts)|exact hwS]).
    eapply dn_type_neutral.
    + exact hts.
    + exact (normal_derivation_neutral_whne h2).
    + eapply dn_neutral_conv; [exact h2|exact hsup|now apply cumul_Refl].
Qed.

End AtSort.

(* ========================================================================== *)
(** * The induction                                                           *)
(* ========================================================================== *)

Section Complete.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (gaps : cumul_typing_gaps Σ).
Context (hInj : DeepTypeCtorInjStatement Σ).
(** Uniqueness of types.  The re-indexing the reduction phases consume is
    read off it. *)
Context (hAg : DeepTypeAgree Σ).
Let hAlign : DeepTypeSortAlign Σ := deep_type_sort_align_of_agree gaps hAg.
(** Irrelevance is stable under conversion, which is what peels the proof
    case off the term layer. *)
Context (hProof : DeepProofAgree Σ).
(** The two residues. *)
Context (hNeutral : DeepNeutralComplete Σ).
Context (hIndT : DeepNormalCompleteInd Σ).

Local Notation convR :=
  (fun Δ t v A => cumulSpec0 typing Σ Δ Conv t v A).

(** The comparator's sort test is [eq_sort] modulo the ambient constraints,
    which is what [compare_sort] at [Conv] is. *)
Lemma normal_sort_eqb_of_compare {s s'} :
  compare_sort Σ Conv s s' -> normal_sort_eqb Σ s s' = true.
Proof using Type. intro h. now apply normal_sort_eqb_spec. Qed.

(** The context move the product shape needs: the two codomains live under
    DIFFERENT binders, and [dtca_Prod] relates the domains and the binder
    annotations, which is exactly what makes the two contexts cumulative.
    This is the raw [cumul_ctx] behind [PCUICAlgoConvCtx.conv_ctx_vass],
    stated here because this file is below that one. *)
Lemma cumul_ctx_vass_conv {Γ} {na na' : aname} {A A' s} :
  wf_local Σ Γ -> eq_binder_annot na na' ->
  cumulSpec0 typing Σ Γ Conv A A' (tSort s) -> Σ ;;; Γ |- A' : tSort s ->
  cumul_ctx Σ (Γ ,, vass na A) (Γ ,, vass na' A').
Proof using Type.
  intros w hna hcum hA'.
  constructor; [now apply cumul_ctx_pb_refl|].
  eapply all_decls_alpha_vass; [exact hna|].
  split; [eapply cumulSpec0_change_pb; exact hcum|exact hA'].
Qed.

(** The right-hand side of a comparison whose LEFT side is a term at a sort
    is a term at a sort too, so it is a normalized TYPE and the type layer's
    case analysis applies to it unchanged.  This is what lets the three
    canonical shapes of the term layer reuse the type layer's proofs instead
    of repeating them. *)
Lemma normal_whnf_at_sort_right {Γ t u m S U B nB s' C} :
  typing Σ Γ t (tSort S) -> typing Σ Γ (tSort S) (tSort U) ->
  normal_derivation Σ (nj_normal_whnf Γ u m B nB s') ->
  cumulSpec0 typing Σ Γ Conv t u C ->
  ∑ S1, deep_type_whnf Σ Γ u m S1.
Proof using wfΣ hAg hInj.
  intros ht htS hR hconv.
  pose proof (hu := normal_derivation_source_typing _ hR). cbn in hu.
  destruct (hAg Γ t u (tSort S) B C ht hu hconv) as [SS hAB].
  pose proof (hbnd := deep_normal_whnf_boundary Σ Γ u m B nB s' hR).
  pose proof (hBw := normal_derivation_type_whnf hbnd).
  pose proof (hBS := normal_derivation_type_sorting Σ _ hbnd). cbn in hBS.
  pose proof (ag := hInj Γ Conv (tSort S) B U s' SS
                      (dn_whnf_sort Σ Γ S) hBw htS hBS hAB).
  depelim ag.
  1:{ exists s'0. exact (deep_normal_whnf_type hR). }
  1:{ exfalso. destruct (mkApps_nisApp (eq_sym H) eq_refl) as [eh _].
      discriminate eh. }
  1:{ exfalso. now eapply deep_whne_not_sort. }
Qed.

(** The motive.  At the two TYPE judgments the normal form is determined by
    the type up to conversion; at the two TERM judgments and at [nj_spine] it
    is determined by the term, with the right-hand sorting and the
    conversion's type left free.  Outside those five it says nothing: the
    neutral layer and the three auxiliary judgments it reaches are the
    residue. *)
Definition complete_property (j : normalization_judgment) : Type :=
  match j with
  | nj_type Γ A nA _ =>
      forall B nB s' S, deep_type Σ Γ B nB s' ->
        cumulSpec0 typing Σ Γ Conv A B (tSort S) ->
        normal_form_eqb Σ nA nB = true
  | nj_type_whnf Γ A nA _ =>
      forall B nB s' S, deep_type_whnf Σ Γ B nB s' ->
        whnf Σ Γ A -> whnf Σ Γ B ->
        cumulSpec0 typing Σ Γ Conv A B (tSort S) ->
        normal_form_eqb Σ nA nB = true
  | nj_normal Γ t n _ _ _ =>
      forall u m B nB s' C, deep_normal Σ Γ u m B nB s' ->
        cumulSpec0 typing Σ Γ Conv t u C ->
        normal_form_eqb Σ n m = true
  | nj_normal_whnf Γ t n _ _ _ =>
      forall u m B nB s' C, deep_normal_whnf Σ Γ u m B nB s' ->
        cumulSpec0 typing Σ Γ Conv t u C ->
        normal_form_eqb Σ n m = true
  | nj_spine Γ _ args ns _ =>
      forall T' args' ns' T2 Tc Te,
        normal_derivation Σ (nj_spine Γ T' args' ns' T2) ->
        conv_spine convR (typing Σ) Γ Tc args args' Te ->
        normal_form_eqb Σ ns ns' = true
  | _ => unit
  end.

Lemma normal_derivation_complete {j} (h : normal_derivation Σ j) :
  complete_property j.
Proof using wfΣ gaps hInj hAg hProof hNeutral hIndT.
  (* The shapes that cannot meet: a sort is not a product, neither is an
     applied inductive, and none of the three is neutral. *)
  Local Ltac bad :=
    solve [ exfalso;
            first
              [ solve [now eapply deep_whne_not_sort]
              | solve [now eapply deep_whne_not_product]
              | solve [now eapply deep_whne_not_ind]
              | match goal with
                | H : _ = _ |- _ =>
                    solve [ destruct (mkApps_nisApp H eq_refl) as [eh _];
                            discriminate eh
                          | destruct (mkApps_nisApp (eq_sym H) eq_refl) as [eh _];
                            discriminate eh ]
                end ] ].
  (* The same three refutations without the search through the equations,
     for the goals where only a canonical type is claimed neutral. *)
  Local Ltac badne :=
    exfalso;
    first [ now eapply deep_whne_not_sort
          | now eapply deep_whne_not_product
          | now eapply deep_whne_not_ind ].
  induction h; cbn [complete_property] in *; try exact tt.

  (* --- dn_type_red: the reduction phase.  Both sides carry a conversion to
         their own weak head reduct as a decoration, so the two reducts are
         convertible as soon as the two sources are; the three sorts are
         brought to one by [hAlign].  Neither reduction sequence is looked
         at, which is what keeps [dn_iota_irrel] out of the way. ---------- *)
  1:{ intros B nB s' S hB hconv.
      destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv A B (tSort S) hconv)
        as [hAS hBS].
      unfold deep_type in hB. depelim hB.
      depelim h1. depelim hB1.
      eapply IHh2; [exact hB2|exact h1_2|exact hB1_2|].
      eapply cumul_Trans; [exact (PCUICClosedTyp.typing_closed_context hAS)| |].
      - exact (cumul_Sym typing Σ Γ Conv A A' (tSort S)
                 (hAlign Γ A A' S s hAS c)).
      - eapply cumul_Trans;
          [exact (PCUICClosedTyp.typing_closed_context hAS)|exact hconv|].
        exact (hAlign Γ B A'0 S s' hBS c0). }

  (* --- dn_type_sort: the agreement hands over [compare_sort Sigma Conv],
         which is exactly what the comparator's sort test is. ------------- *)
  1:{ intros B nB s' S0 hB wA wB hconv.
      pose proof (hBS := normal_derivation_type_sorting Σ _ hB). cbn in hBS.
      pose proof (ag := hInj Γ Conv (tSort s) B S s' S0 wA wB t hBS hconv).
      depelim ag; try bad.
      unfold deep_type_whnf in hB. depelim hB; try bad.
      cbn. exact (normal_sort_eqb_of_compare c). }

  (* --- dn_type_prod: the agreement hands over a conversion of the domains
         and one of the codomains under the LEFT binder, so the right
         codomain's derivation is moved under that binder by
         [deep_type_ctx], the two contexts being cumulative because the
         domains are convertible and the binder annotations agree. -------- *)
  1:{ intros B0 nB0 s'0 S0 hB0 wA wB0 hconv.
      pose proof (hB0S := normal_derivation_type_sorting Σ _ hB0). cbn in hB0S.
      pose proof (ag := hInj Γ Conv (tProd na A B) B0 S s'0 S0 wA wB0 t hB0S hconv).
      depelim ag; try bad.
      unfold deep_type_whnf in hB0. depelim hB0; try bad.
      destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv A A' (tSort sA) c)
        as [hAsA hA'sA].
      pose proof (wfext := typing_wf_local (normal_derivation_type_sorting Σ _ h2)).
      pose proof (hcc := cumul_ctx_vass_conv (typing_wf_local t) e c hA'sA).
      assert (hbb : ctx_bodies_eq (Γ ,, vass na A) (Γ ,, vass na' A'))
        by (apply ctx_bodies_eq_snoc; [apply ctx_bodies_eq_refl|reflexivity]).
      cbn. repeat (apply andb_true_iff; split).
      - unfold eq_binder_annot in e. rewrite e. apply eqb_refl.
      - eapply IHh1; [eassumption|exact c].
      - eapply IHh2; [|exact c0].
        eapply deep_type_ctx; [exact hcc|exact wfext|exact hbb|eassumption]. }

  (* --- dn_type_ind: the head, the universe instance and the argument
         spine, the last one by the spine projection of this same motive. - *)
  1:{ intros B nB s' S0 hB wA wB hconv.
      pose proof (hBS := normal_derivation_type_sorting Σ _ hB). cbn in hBS.
      pose proof (ag := hInj Γ Conv (mkApps (tInd i u) args) B S s' S0 wA wB
                          t hBS hconv).
      depelim ag; try bad.
      unfold deep_type_whnf in hB. depelim hB; try bad.
      cbn.
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [e1 e2]. noconf e1. subst args0.
      destruct (mkApps_eq_inj H0 eq_refl eq_refl) as [e3 e4]. noconf e3. subst args1.
      repeat (apply andb_true_iff; split).
      - apply eqb_refl.
      - apply normal_instance_eqb_spec. exact c1.
      - eapply IHh; [eassumption|exact c2]. }

  (* --- dn_type_neutral: a neutral TYPE is a neutral TERM at a sort, so
         this shape is the neutral residue directly. ---------------------- *)
  1:{ intros B nB s' S0 hB wA wB hconv.
      pose proof (hBS := normal_derivation_type_sorting Σ _ hB). cbn in hBS.
      pose proof (ag := hInj Γ Conv A B s s' S0 wA wB t hBS hconv).
      assert (wneB : whne Σ Γ B) by (depelim ag; try bad; assumption).
      unfold deep_type_whnf in hB. depelim hB; try bad.
      eapply hNeutral; [exact h2|eassumption|exact hconv]. }

  (* --- dn_normal_irrel: both sides are PROOFS, and their normal forms are
         the two PROPOSITIONS, compared by the type projection of this same
         motive.  A proof cannot be convertible to a non-proof, which is
         what [hProof] says. ---------------------------------------------- *)
  1:{ intros u m B nB s' C hR hconv. unfold deep_normal in hR. depelim hR.
      1:{ destruct (hAg Γ t u A B C t0 t2 hconv) as [SS hAB].
          cbn. eapply IHh; [eassumption|exact hAB]. }
      exfalso.
      pose proof (huA' := normal_derivation_source_typing _ hR2). cbn in huA'.
      destruct (normal_derivation_source_typing _ hR1) as [hBs hBA'].
      cbn in hBs, hBA'.
      destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv B A' (tSort s') hBA')
        as [_ hA's].
      destruct (hAg Γ t u A A' C t0 huA' hconv) as [SS hAB].
      pose proof (hAp := deep_type_typing Σ Γ A nA sProp h).
      pose proof (hp := hProof Γ A A' SS hAB hAp s' hA's).
      congruence. }

  (* --- dn_normal_red: the reduction phase of the term layer.  The four
         decorations compose, once they are all re-indexed at the left
         reduct's type. -------------------------------------------------- *)
  1:{ intros u m B nB s' C hR hconv. unfold deep_normal in hR. depelim hR.
      1:{ exfalso.
          pose proof (htA' := normal_derivation_source_typing _ h2). cbn in htA'.
          destruct (normal_derivation_source_typing _ h1) as [hAs hAA'].
          cbn in hAs, hAA'.
          destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv A A' (tSort s) hAA')
            as [_ hA's].
          destruct (hAg Γ t u A' B C htA' t1 hconv) as [SS hAB].
          pose proof (hBp := deep_type_typing Σ Γ B nA0 sProp hR).
          pose proof (hp := hProof Γ B A' SS
                              (cumul_Sym typing Σ Γ Conv A' B (tSort SS) hAB)
                              hBp s hA's).
          congruence. }
      depelim h2. depelim hR2.
      pose proof (hcl := PCUICClosedTyp.typing_closed_context t1).
      pose proof (hconvA' := deep_conv_align gaps hAg t2 hconv).
      destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv t u A' hconvA') as [_ huA'].
      pose proof (cu := deep_conv_align gaps hAg huA' c0).
      eapply IHh3; [eassumption|].
      eapply cumul_Trans; [exact hcl| |].
      - exact (cumul_Sym typing Σ Γ Conv t t' A' c).
      - eapply cumul_Trans; [exact hcl|exact hconvA'|exact cu]. }

  (* --- dn_normal_sort, dn_normal_prod, dn_normal_ind: the subject is a
         TYPE, so the right-hand side is one too and the type layer's three
         canonical cases apply to it unchanged. --------------------------- *)
  1:{ intros u m B nB s' C hR hconv.
      destruct (normal_whnf_at_sort_right t t0 hR hconv) as [S1 hRT].
      pose proof (hRS := normal_derivation_type_sorting Σ _ hRT). cbn in hRS.
      pose proof (ag := hInj Γ Conv (tSort s) u S S1 S
                          (dn_whnf_sort Σ Γ s) (normal_derivation_type_whnf hRT)
                          t hRS (deep_conv_align gaps hAg t hconv)).
      depelim ag; try bad.
      unfold deep_type_whnf in hRT. depelim hRT; try bad.
      cbn. exact (normal_sort_eqb_of_compare c). }

  1:{ intros u m B0 nB0 s' C hR hconv.
      destruct (normal_whnf_at_sort_right t t0 hR hconv) as [S1 hRT].
      pose proof (hRS := normal_derivation_type_sorting Σ _ hRT). cbn in hRS.
      pose proof (ag := hInj Γ Conv (tProd na A B) u S S1 S
                          (dn_whnf_prod Σ Γ na A B)
                          (normal_derivation_type_whnf hRT)
                          t hRS (deep_conv_align gaps hAg t hconv)).
      depelim ag; try bad.
      unfold deep_type_whnf in hRT. depelim hRT; try bad.
      destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv A A' (tSort sA) c)
        as [hAsA hA'sA].
      pose proof (wfext := typing_wf_local (normal_derivation_type_sorting Σ _ h2)).
      pose proof (hcc := cumul_ctx_vass_conv (typing_wf_local t) e c hA'sA).
      assert (hbb : ctx_bodies_eq (Γ ,, vass na A) (Γ ,, vass na' A'))
        by (apply ctx_bodies_eq_snoc; [apply ctx_bodies_eq_refl|reflexivity]).
      cbn. repeat (apply andb_true_iff; split).
      - unfold eq_binder_annot in e. rewrite e. apply eqb_refl.
      - eapply IHh1; [eassumption|exact c].
      - eapply IHh2; [|exact c0].
        eapply deep_type_ctx; [exact hcc|exact wfext|exact hbb|eassumption]. }

  (* --- dn_normal_fun: FUNCTION ETA.  The right-hand side's type is a
         product too, and among the eight weak head rules only this one
         carries a product, [dn_normal_neutral] being excluded by its own
         eta side condition.  The two eta expanded bodies are convertible
         because the two functions are, weakened by one binder and applied
         to [tRel 0]. ----------------------------------------------------- *)
  1:{ intros u m B0 nB0 s' C hR hconv.
      pose proof (hu := normal_derivation_source_typing _ hR). cbn in hu.
      destruct (hAg Γ f u (tProd na A B) B0 C t hu hconv) as [SS hAB].
      pose proof (hbnd := deep_normal_whnf_boundary Σ Γ u m B0 nB0 s' hR).
      pose proof (hB0w := normal_derivation_type_whnf hbnd).
      pose proof (hB0S := normal_derivation_type_sorting Σ _ hbnd). cbn in hB0S.
      pose proof (ag := hInj Γ Conv (tProd na A B) B0 S s' SS
                          (dn_whnf_prod Σ Γ na A B) hB0w t0 hB0S hAB).
      depelim ag.
      2:{ bad. }
      2:{ bad. }
      unfold deep_normal_whnf in hR. depelim hR.
      2:{ bad. }
      2:{ bad. }
      2:{ bad. }
      2:{ destruct y. }
      destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv A A' (tSort sA) c)
        as [hAsA hA'sA].
      pose proof (wfext := typing_wf_local (normal_derivation_type_sorting Σ _ h2)).
      pose proof (hcc := cumul_ctx_vass_conv (typing_wf_local t) e c hA'sA).
      assert (hbb : ctx_bodies_eq (Γ ,, vass na A) (Γ ,, vass na0 A'))
        by (apply ctx_bodies_eq_snoc; [apply ctx_bodies_eq_refl|reflexivity]).
      assert (hconvP : cumulSpec0 typing Σ Γ Conv f u (tProd na A B))
        by exact (deep_conv_align gaps hAg t hconv).
      assert (hw : cumulSpec0 typing Σ (Γ ,, vass na A) Conv
                     (lift0 1 f) (lift0 1 u) (tProd na (lift0 1 A) (lift 1 1 B)))
        by exact (PCUICWeakeningTyp.weakening_cumulSpec0_0 (Γ' := [vass na A])
                    wfext (PCUICClosedTyp.typing_closed_context t0) hconvP).
      assert (htP : typing Σ (Γ ,, vass na A)
                      (tProd na (lift0 1 A) (lift 1 1 B)) (tSort S))
        by exact (PCUICWeakeningTyp.weakening Σ Γ [vass na A]
                    (tProd na A B) (tSort S) wfΣ wfext t0).
      assert (hr0 : typing Σ (Γ ,, vass na A) (tRel 0) (lift0 1 A))
        by exact (@type_Rel cf Σ (Γ ,, vass na A) 0 (vass na A) wfext eq_refl).
      assert (heta : cumulSpec0 typing Σ (Γ ,, vass na A) Conv
                       (tApp (lift0 1 f) (tRel 0)) (tApp (lift0 1 u) (tRel 0))
                       ((lift 1 1 B) {0 := tRel 0}))
        by (eapply cumul_App; [exact htP|exact hw|now apply cumul_Refl]).
      cbn. repeat (apply andb_true_iff; split).
      - unfold eq_binder_annot in e. rewrite e. apply eqb_refl.
      - eapply IHh1; [eassumption|exact c].
      - eapply IHh2; [|exact c0].
        eapply deep_type_ctx; [exact hcc|exact wfext|exact hbb|eassumption].
      - eapply IHh3; [|exact heta].
        exact (normal_derivation_ctx hR3 (Γ ,, vass na A) hcc wfext hbb). }

  (* --- dn_normal_ind ----------------------------------------------------- *)
  1:{ intros u0 m B nB s' C hR hconv.
      destruct (normal_whnf_at_sort_right t t0 hR hconv) as [S1 hRT].
      pose proof (hRS := normal_derivation_type_sorting Σ _ hRT). cbn in hRS.
      pose proof (ag := hInj Γ Conv (mkApps (tInd i u) args) u0 S S1 S
                          (dn_whnf_ind Σ Γ i u args)
                          (normal_derivation_type_whnf hRT)
                          t hRS (deep_conv_align gaps hAg t hconv)).
      depelim ag; try bad.
      unfold deep_type_whnf in hRT. depelim hRT; try bad.
      cbn.
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [e1 e2]. noconf e1. subst args0.
      destruct (mkApps_eq_inj H0 eq_refl eq_refl) as [e3 e4]. noconf e3. subst args1.
      repeat (apply andb_true_iff; split).
      - apply eqb_refl.
      - apply normal_instance_eqb_spec. exact c1.
      - eapply IHh; [eassumption|exact c2]. }

  (* --- dn_normal_construct, dn_normal_record, dn_normal_cofix: canonical
         forms of an APPLIED INDUCTIVE type, which is the second residue. - *)
  1:{ intros u0 m B nB s' C hR hconv.
      eapply hIndT; [|exact hR|exact hconv].
      eapply dn_normal_construct; eassumption. }
  1:{ intros u0 m B nB s' C hR hconv.
      eapply hIndT; [|exact hR|exact hconv].
      eapply dn_normal_record; eassumption. }
  1:{ intros u0 m B nB s' C hR hconv.
      eapply hIndT; [|exact hR|exact hconv].
      eapply dn_normal_cofix; eassumption. }

  (* --- dn_normal_neutral: which residue applies is decided by the shape of
         the TYPE.  A product is excluded by the rule's own eta side
         condition; an applied inductive is the canonical residue; a sort
         and a neutral type are both the neutral residue. ----------------- *)
  1:{ intros u m B nB s' C hR hconv. depelim h1.
      (* the type is a sort *)
      1:{ destruct (normal_whnf_at_sort_right
                      (normal_derivation_source_typing _ h2) t0 hR hconv)
            as [S1 hRT].
          pose proof (hRS := normal_derivation_type_sorting Σ _ hRT). cbn in hRS.
          pose proof (wnt := normal_derivation_neutral_whne h2).
          pose proof (ag := hInj Γ Conv t u s0 S1 s0
                              (dn_whnf_ne Σ Γ t wnt)
                              (normal_derivation_type_whnf hRT)
                              (normal_derivation_source_typing _ h2) hRS
                              (deep_conv_align gaps hAg
                                 (normal_derivation_source_typing _ h2) hconv)).
          assert (wneu : whne Σ Γ u) by (depelim ag; try bad; assumption).
          unfold deep_type_whnf in hRT. depelim hRT; try bad.
          eapply hNeutral; [exact h2|eassumption|exact hconv]. }
      (* the type is a product: excluded by the eta side condition *)
      1:{ destruct y. }
      (* the type is an applied inductive *)
      1:{ eapply hIndT; [|exact hR|exact hconv].
          eapply dn_normal_neutral; [|exact y|exact e|exact h2].
          eapply dn_type_ind; eassumption. }
      (* the type is neutral, so the right-hand side's type is too, and only
         the neutral rule carries a neutral type *)
      pose proof (hu := normal_derivation_source_typing _ hR). cbn in hu.
      destruct (hAg Γ t u A B C
                  (normal_derivation_source_typing _ h2) hu hconv) as [SS hAB].
      pose proof (hbnd := deep_normal_whnf_boundary Σ Γ u m B nB s' hR).
      pose proof (hBw := normal_derivation_type_whnf hbnd).
      pose proof (hBS := normal_derivation_type_sorting Σ _ hbnd). cbn in hBS.
      pose proof (agT := hInj Γ Conv A B s s' SS
                          (dn_whnf_ne Σ Γ A h1_1) hBw t0 hBS hAB).
      assert (wneB : whne Σ Γ B) by (depelim agT; try bad; assumption).
      unfold deep_normal_whnf in hR. depelim hR.
      1:{ badne. }
      1:{ badne. }
      1:{ badne. }
      1:{ badne. }
      1:{ badne. }
      1:{ badne. }
      1:{ badne. }
      eapply hNeutral; [exact h2|exact hR2|exact hconv]. }

  (* --- the spine judgments.  The comparison follows the ARGUMENT LIST and
         leaves the three telescopes involved unrelated; the lets and the
         steps on either side are stripped by the two inversions. --------- *)
  1:{ intros T' args' ns' T2 Tc Te hR hc.
      rewrite (conv_spine_nil_inv hc) in hR.
      rewrite (spine_nil_form hR). reflexivity. }
  1:{ intros T0 args' ns' T2 Tc Te hR hc.
      destruct args' as [|a' args'].
      { exfalso. pose proof (el := conv_spine_length hc). cbn in el.
        discriminate el. }
      destruct (conv_spine_cons_inv hc) as (A0 & B0 & hr & hc').
      destruct (spine_cons_inv hR) as (m & ns1 & AR & nAR & sR & BR & -> & hnR & hsR).
      cbn. apply andb_true_iff. split.
      - eapply IHh1; [exact hnR|exact hr].
      - eapply IHh2; [exact hsR|exact hc']. }
  1:{ intros T0 args' ns' T2 Tc Te hR hc. eapply IHh; eassumption. }
  1:{ intros T0 args' ns' T2 Tc Te hR hc. eapply IHh2; eassumption. }

  (* Three placeholders of no consequence, left unconstrained by the
     refutations above. *)
  Unshelve. all: revgoals. all: assumption.
Qed.

(** The two statements the clients meet.  The [nj_type] projection already
    covers the reduction phase, so the whnf restriction is not needed here;
    [PCUICNormal.deep_type_comparison_complete_of_whnf] remains the standalone
    account of why that phase is free. *)
Theorem deep_type_comparison_complete_of_shapes : DeepTypeComparisonComplete Σ.
Proof using wfΣ gaps hInj hAg hProof hNeutral hIndT.
  intros Γ A B nA nB s hA hB hconv.
  exact (normal_derivation_complete hA B nB s s hB hconv).
Qed.

Theorem deep_type_comparison_complete_whnf_of_shapes :
  DeepTypeComparisonCompleteWhnf Σ.
Proof using wfΣ gaps hInj hAg hProof hNeutral hIndT.
  intros Γ A B nA nB s hA hB wA wB hconv.
  exact (normal_derivation_complete hA B nB s s hB wA wB hconv).
Qed.

(** And the term layer, which the same induction now settles. *)
Theorem deep_normal_complete_of_shapes : DeepNormalComplete Σ.
Proof using wfΣ gaps hInj hAg hProof hNeutral hIndT.
  intros Γ t u n m A nA B nB s s' C hL hR hconv.
  exact (normal_derivation_complete hL u m B nB s' C hR hconv).
Qed.

End Complete.
