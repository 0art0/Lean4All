(* Distributed under the terms of the MIT license. *)
(** * (O5) Symmetry of the algorithmic conversion at [Conv].

    Two statements, [ConvCheckSymStatement] and [ConvNeSymStatement] of
    PCUICAlgoConv.v, and the difference between them is the point of design
    note section 7: at the two CHECKING layers the type is given, so symmetry
    holds at the same type; at the two NEUTRAL layers the type is INFERRED and
    mentions the left-hand side, so swapping the sides substitutes the right
    one into it and the statement can only be existential.

    ** Why the residual comparison is algorithmic

    logrel-mltt's [sym~↑] (Definition/Conversion/Symmetry.agda) returns the
    DECLARATIVE [Γ ⊢ A ≡ B] between the two inferred types, and pays for that
    in [app-cong]: the head's symmetric comparison then infers a type only
    declaratively equal to [Π F ▹ G], so recovering a product out of it needs
    [Π≡A] of Definition/Typed/Consequences/Equality.agda and then
    [injectivity].  Symmetry.agda imports both.

    Here the residual is the ALGORITHMIC comparison, so [cn_App] cases on
    [tProd na A B ≤A[Conv] C : tSort s] with [conv_check_tProd_inv], which
    hands over the shape of [C] and the comparisons of its domain and codomain
    in one step.  This is the same move that made (O4) free of Pi injectivity.
    Its price is weak head normalisation of the type of a variable, paid by
    [red_typed_to_whnf] of Conversion/PCUICWhnfProgress.v. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality
     PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICClosedTyp
     PCUICWfUniverses PCUICCumulTyping PCUICValidityFull PCUICSN PCUICNormal
     PCUICSortRelevance
     PCUICAlgoConv PCUICAlgoConvProps PCUICAlgoConvCtx PCUICWhnfProgress
     PCUICNoBlock PCUICAlgoConvRename PCUICAlgoConvSymFix.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Symmetry.
Context {cf : checker_flags} {no : normalizing_flags}
        {Σ : global_env_ext} {wfΣ : wf Σ} {normΣ : NormalizationIn Σ}
        {hrel : relevance_exclusive Σ}.

(** (O1) at [whred1], which is what [red_typed_to_whnf] consumes. *)
Context (hSR : whred1_subject_reduction (Σ := Σ)).

(** What a well typed BLOCKED term is.  [whnf_or_step] leaves that third
    outcome open because it is typing free; the blocked shapes are either ill
    typed or genuine redexes whose side conditions the syntax cannot check.

    This used to be assumed as [hNoBlock], "a well typed term is never
    blocked".  That statement is REFUTABLE, and the refutation is machine
    checked in Conversion/PCUICNoBlock.v: [whblocked] is purely syntactic and
    carries no premise saying the term does not step, so it holds at genuine
    iota, projection and cofix redexes, and [hNoBlock] would say that no well
    typed such redex exists.  What is assumed instead is the five named
    residues that file parks, from which it PROVES [whnf_of] below. *)
Context (hProd : no_type_former_at_prod Σ)
        (hInd : no_junk_at_ind Σ)
        (hCase : case_ctor_fires Σ)
        (hProj : proj_ctor_fires Σ)
        (hFix : fix_fires Σ).

(** The validity lemma's own residue, bundled in PCUICCumulTyping.v.  Every
    client of [cumulSpec0_typing] has to supply it. *)
Context (gaps : cumul_typing_gaps Σ).

(** (O3), at the two checking layers. *)
Context (hO3A : forall Γ pb t u A,
            Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A).


(** A sort is never itself of an irrelevant sort; isolated in
    Conversion/PCUICSortRelevance.v.  It rules out [cd_PI] as the reason two
    TYPES are related, which the product inversion below reports as a third
    case. *)
Context (hSort : @no_sort_at_sProp cf Σ).

(** Validity, in the form [cn_Rel] needs: the inferred type of a variable is
    itself a type, so the checking layer can be reflexive at it.  Three of the
    five global-head cases of validity are proved on this branch, so what is
    assumed here is only the residue, [validity_gaps] of PCUICValidityFull.v,
    which is three statements about INDUCTIVE DECLARATIONS and nothing about
    conversion or reduction. *)
Context (vg : validity_gaps Σ).

Definition hValid {Γ t T} : Σ ;;; Γ |- t : T -> ∑ s, Σ ;;; Γ |- T : tSort s
  := validity_sort_of_gaps vg.

(** The one case Conversion/PCUICAlgoConvRename.v parks; it reaches here
    through the weakening lemma [cn_Fix_sym] rests on. *)
Context (hIotaIrrelRen : whred1_rename_iota_irrel Σ).

(** (O4), proved in Conversion/PCUICAlgoConvType.v. *)
Context (hO4 : forall Γ pb t u A B s,
            Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ |- B : tSort s ->
            Σ ;;; Γ ⊢ A ≤A[Cumul] B : tSort s -> Σ ;;; Γ ⊢ t ≤A[pb] u : B).

(** The residual comparisons at the two inference rules whose inferred type is
    a SUBSTITUTION.  Both are instances of congruence of substitution for the
    algorithmic relation, which this branch does not have; see TO_REVIEW.md
    section 36.  [cn_App] infers [B {0 := a}] and its swap infers
    [B' {0 := a'}]; [cn_Proj] infers a [subst0] over the scrutinee and the
    parameters, and its swap over the other scrutinee and the other
    parameters. *)
Context (hAppTy : forall Γ na A B na' A' B' a a' S,
            Σ ;;; Γ ⊢ tProd na A B ≤A[Conv] tProd na' A' B' : tSort S ->
            Σ ;;; Γ ⊢ a ≤A[Conv] a' : A ->
            ∑ s', Σ ;;; Γ ⊢ B {0 := a} ≤A[Conv] B' {0 := a'} : tSort s').

Context (hProjTy : forall Γ (i : inductive) univ univ' args args'
            (pd : projection_body) c c' T S,
            Σ ;;; Γ ⊢ c ~W[Conv] c' ▹ T ->
            Σ ;;; Γ ⊢ mkApps (tInd i univ) args
                 ≤A[Conv] mkApps (tInd i univ') args' : tSort S ->
            ∑ s', Σ ;;; Γ ⊢ subst0 (c :: List.rev args) pd.(proj_type)@[univ]
                       ≤A[Conv] subst0 (c' :: List.rev args') pd.(proj_type)@[univ']
                       : tSort s').

(** The residual at [cd_eta_record]: its projection comparisons are indexed by
    a type mentioning the LEFT term, so the swap has to move each of them from
    [subst0 (t :: ...)] to [subst0 (u :: ...)].  Same missing lemma again. *)
Context (hEtaRecordSym : forall Γ (i : inductive) univ args (nargs k : nat)
            (pd : projection_body) t u,
            Σ ;;; Γ ⊢ tProj (mkProjection i nargs k) u
                 ≤A[Conv] tProj (mkProjection i nargs k) t
                 : subst0 (t :: List.rev args) pd.(proj_type)@[univ] ->
            Σ ;;; Γ ⊢ tProj (mkProjection i nargs k) u
                 ≤A[Conv] tProj (mkProjection i nargs k) t
                 : subst0 (u :: List.rev args) pd.(proj_type)@[univ]).

(** Two inference rules whose swap is parked whole, each stated as exactly the
    motive at that head former.  What each is waiting for, precisely:

    - [cn_Const] infers [decl.(cst_type)@[u]] and its swap infers
      [decl.(cst_type)@[u']], so the residual is a UNIVERSE INSTANCE congruence
      for the ALGORITHMIC relation.  Typing/PCUICUnivInstanceCongr.v has it for
      the specification only, and lifting it means building a [cc_red], hence
      normalising [cst_type@[u]].

    - [cn_Case] needs its scrutinee's inferred spine identified with the
      RIGHT-hand predicate's parameters and indices.  The mirror premises added
      to that rule supply everything else; this last constraint is between the
      inversion's output and [cumul_predicate]'s components, and is the point
      flagged in TO_REVIEW.md section 36.

    [cn_Fix] and [cn_CoFix] used to be parked here in the same way, and that
    was a mistake: stating them at the motive on the bare derivation discards
    the induction hypothesis, so discharging them at that type proves symmetry
    from symmetry.  They are now closed inside the induction, by [cn_Fix_sym]
    and [cn_CoFix_sym] of Conversion/PCUICAlgoConvSymFix.v, which take the
    rule's premises plus a [fix_swap_data] built from the rule's own
    [cumul_mfixpoint] and from [IHcm], and assume no symmetry. *)
Context (hConstSym : forall Γ pb c u u' A,
            Σ ;;; Γ ⊢ tConst c u ~N[pb] tConst c u' ▹ A ->
            ∑ B s, (Σ ;;; Γ ⊢ tConst c u' ~N[Conv] tConst c u ▹ B)
                   × (Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s))
        (hCaseSym : forall Γ pb ci p p' c c' brs brs' A,
            Σ ;;; Γ ⊢ tCase ci p c brs ~N[pb] tCase ci p' c' brs' ▹ A ->
            ∑ B s, (Σ ;;; Γ ⊢ tCase ci p' c' brs' ~N[Conv] tCase ci p c brs ▹ B)
                   × (Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s)).

(* ========================================================================== *)
(** * Normalisation, and reflexivity of the checking layer                    *)
(* ========================================================================== *)

(** A weak head normal form does not step, so a typed reduction out of one is
    the reflexive sequence. *)
Lemma red_typed_whnf_refl {Γ T t u} :
  whnf Σ Γ t -> red_typed typing Σ Γ T t u -> t = u.
Proof using wfΣ hrel.
  intros w h. depelim h; [reflexivity|].
  exfalso. eapply (whnf_whred1 (hrel := hrel)); eassumption.
Qed.

(** The weak head normal form of a well typed term, as the [red_typed]
    sequence [cc_red] and [cnw_red] consume. *)
Lemma whnf_of {Γ A t} :
  Σ ;;; Γ |- t : A -> ∑ u, red_typed typing Σ Γ A t u × whnf Σ Γ u.
Proof using wfΣ normΣ hSR hProd hInd hCase hProj hFix.
  exact (red_typed_to_whnf_whnf hProd hInd hCase hProj hFix hSR).
Qed.

(** Reflexivity of the checking layer at a TYPE.  This is what [cn_Rel] and
    [cn_Const] need, their inferred type being unchanged by the swap, and it
    is the whole cost of making the residual comparison algorithmic. *)
Lemma algo_refl {Γ A s} :
  Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ ⊢ A ≤A[Conv] A : tSort s.
Proof using wfΣ normΣ hSR hProd hInd hCase hProj hFix.
  intro h.
  destruct (whnf_of h) as (B & r & wB).
  eapply cc_red.
  - apply type_Sort; [exact (typing_wf_local h)|].
    exact (typing_wf_sort wfΣ h).
  - apply red_typed_refl. apply type_Sort;
      [exact (typing_wf_local h)|exact (typing_wf_sort wfΣ h)].
  - apply whnf_tSort.
  - exact r.
  - exact wB.
  - exact r.
  - exact wB.
  - apply cd_Refl. exact (red_typed_target _ _ _ _ _ _ r).
Qed.

(** Reflexivity of the checking layer at an arbitrary well typed term, which
    (O8) needs wherever the specification uses [cumul_Refl].  The type is
    normalised first, then the term is retyped along that reduction and
    normalised in turn, and [cd_Refl] closes it: both sides are the same term,
    so they have the same weak head normal form. *)
Lemma algo_refl_term (hO2 : @Whred1CumulSpecStatement cf) {Γ t A s} :
  Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ |- t : A ->
  Σ ;;; Γ ⊢ t ≤A[Conv] t : A.
Proof using wfΣ normΣ hSR hProd hInd hCase hProj hFix.
  intros hA ht.
  destruct (whnf_of hA) as (B & rA & wB).
  assert (htB : Σ ;;; Γ |- t : B)
    by (eapply (retype_along_red hO2); [exact rA|exact ht]).
  destruct (whnf_of htB) as (t' & rt & wt).
  eapply cc_red;
    [exact hA|exact rA|exact wB|exact rt|exact wt|exact rt|exact wt|].
  apply cd_Refl. exact (red_typed_target _ _ _ _ _ _ rt).
Qed.

(** Both sides of a type comparison are types at the index. *)
Lemma conv_check_typed {Γ pb A B S} :
  Σ ;;; Γ ⊢ A ≤A[pb] B : tSort S ->
  (Σ ;;; Γ |- A : tSort S) × (Σ ;;; Γ |- B : tSort S).
Proof using wfΣ gaps hO3A.
  intro h.
  exact (cumulSpec0_typing Σ wfΣ gaps Γ pb A B (tSort S) (hO3A _ _ _ _ _ h)).
Qed.


(** Reading a [cc_red] whose type index is a sort: the type does not reduce,
    so only the two term reductions are left.  Same shape as
    [conv_check_tProd_inv] of PCUICAlgoConvProps.v. *)
Lemma cc_red_inv {Γ pb t u S} :
  Σ ;;; Γ ⊢ t ≤A[pb] u : tSort S ->
  ∑ t' u', (red_typed typing Σ Γ (tSort S) t t') × whnf Σ Γ t'
         × (red_typed typing Σ Γ (tSort S) u u') × whnf Σ Γ u'
         × (Σ ;;; Γ ⊢ t' ≤D[pb] u' : tSort S).
Proof using Type.
  intro h. depelim h. apply red_typed_tSort in r as ->.
  eexists _, _. repeat split; eassumption.
Qed.

(** The converse: two weak head normal forms compared at a sort are compared
    at the checking layer, with all three reductions reflexive. *)
Lemma cc_red_whnf {Γ pb t u S} :
  Σ ;;; Γ |- t : tSort S -> Σ ;;; Γ |- u : tSort S ->
  whnf Σ Γ t -> whnf Σ Γ u ->
  Σ ;;; Γ ⊢ t ≤D[pb] u : tSort S ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : tSort S.
Proof using wfΣ.
  intros ht hu wt wu h.
  assert (ws : wf_sort Σ S) by exact (typing_wf_sort wfΣ ht).
  assert (hS : Σ ;;; Γ |- tSort S : tSort (Sort.super S))
    by (apply type_Sort; [exact (typing_wf_local ht)|exact ws]).
  eapply cc_red;
    [exact hS|apply red_typed_refl; exact hS|apply whnf_tSort
    |apply red_typed_refl; exact ht|exact wt
    |apply red_typed_refl; exact hu|exact wu|exact h].
Qed.


(** The inferred type of a [~W] comparison is weak head normal, by
    construction ([cnw_red] carries it). *)
Lemma conv_ne_whnf_type_whnf {Γ pb t u A} :
  Σ ;;; Γ ⊢ t ~W[pb] u ▹ A -> whnf Σ Γ A.
Proof using Type. intro h; now depelim h. Qed.

(** The checking-layer inversion at an applied inductive type, the companion
    of [conv_check_tProd_inv] that [cn_Proj] needs. *)
Lemma conv_check_mkApps_tInd_inv {Γ pb i univ args u S} :
  Σ ;;; Γ ⊢ mkApps (tInd i univ) args ≤A[pb] u : tSort S ->
  ∑ u', (red_typed typing Σ Γ (tSort S) u u') × whnf Σ Γ u'
        × ((u' = mkApps (tInd i univ) args)
           + (∑ univ' args' typs mdecl idecl,
                (u' = mkApps (tInd i univ') args')
                × declared_inductive Σ i mdecl idecl
                × cmp_universe_instance (compare_universe Σ Conv) univ univ'
                × All3 (fun t u A => Σ ;;; Γ ⊢ t ≤A[Conv] u : A) args args' typs)
           + is_irrelevant typing Σ Γ (tSort S)).
Proof using wfΣ hrel.
  intro h. apply cc_red_inv in h as (t' & u' & rt & wt & ru & wu & hd).
  assert (e : mkApps (tInd i univ) args = t')
    by (eapply red_typed_whnf_refl; [apply whnf_tInd|exact rt]).
  subst t'.
  exists u'. repeat split; [exact ru|exact wu|].
  exact (conv_whnf_mkApps_tInd_inv hd).
Qed.

Lemma All3_swap {A B C} {R : A -> B -> C -> Type} {l l' l''} :
  All3 (fun x y z => R y x z) l l' l'' -> All3 R l' l l''.
Proof using Type. induction 1; now constructor. Qed.

Lemma All3_len {A B C} {R : A -> B -> C -> Type} {l l' l''} :
  All3 R l l' l'' -> #|l| = #|l'|.
Proof using Type. induction 1; cbn; congruence. Qed.

(* ========================================================================== *)
(** * (O5), over the four judgements at once                                  *)
(* ========================================================================== *)

Lemma conv_sym_all Γ pb :
  (forall t u A, Σ ;;; Γ ⊢ t ≤A[pb] u : A -> pb = Conv ->
     Σ ;;; Γ ⊢ u ≤A[Conv] t : A) ×
  (forall t u A, Σ ;;; Γ ⊢ t ≤D[pb] u : A -> pb = Conv ->
     Σ ;;; Γ ⊢ u ≤D[Conv] t : A) ×
  (forall t u A, Σ ;;; Γ ⊢ t ~N[pb] u ▹ A ->
     ∑ B s, (Σ ;;; Γ ⊢ u ~N[Conv] t ▹ B) × (Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s)) ×
  (forall t u A, Σ ;;; Γ ⊢ t ~W[pb] u ▹ A ->
     ∑ B s, (Σ ;;; Γ ⊢ u ~W[Conv] t ▹ B) × (Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s)).
Proof using wfΣ normΣ hrel hSR hProd hInd hCase hProj hFix gaps hO3A hSort vg hO4 hAppTy hProjTy
      hEtaRecordSym hConstSym hCaseSym hIotaIrrelRen.
  revert Γ pb.
  apply (conv_mutrect cf typing Σ
    (fun Γ pb t u A _ => pb = Conv -> Σ ;;; Γ ⊢ u ≤A[Conv] t : A)
    (fun Γ pb t u A _ => pb = Conv -> Σ ;;; Γ ⊢ u ≤D[Conv] t : A)
    (fun Γ pb t u A _ => ∑ B s,
        (Σ ;;; Γ ⊢ u ~N[Conv] t ▹ B) × (Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s))
    (fun Γ pb t u A _ => ∑ B s,
        (Σ ;;; Γ ⊢ u ~W[Conv] t ▹ B) × (Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s))).

  (* --- cc_red: swap the two term reductions ---------------------------- *)
  - intros Γ pb t u A B t' u' s hA rA wB rt wt ru wu hd IH e. subst pb.
    eapply cc_red;
      [exact hA|exact rA|exact wB|exact ru|exact wu|exact rt|exact wt
      |exact (IH eq_refl)].

  (* --- cd_Refl: the two sides are the same term ------------------------ *)
  - intros Γ pb t A ht e. now apply cd_Refl.

  (* --- cd_ne: the inferred type is existential, so the swap is free ---- *)
  - intros Γ pb t u A M ht hu hneA hnt hnu c IH e.
    destruct IH as (N & s & hne & _).
    eapply cd_ne; [exact hu|exact ht|exact hneA|exact hnu|exact hnt|exact hne].

  (* --- cd_ne_type: likewise.  logrel-mltt needs [U≡A-whnf] here, because
         its [ne] pins the inferred type to the conclusion type. ---------- *)
  - intros Γ pb t u s M ht hu hnt hnu c IH e.
    destruct IH as (N & s0 & hne & _).
    eapply cd_ne_type; [exact hu|exact ht|exact hnu|exact hnt|exact hne].

  (* --- cd_ne_ind: likewise; logrel-mltt needs [ℕ≡A] ------------------- *)
  - intros Γ pb t u i univ args M ht hu hnt hnu c IH e.
    destruct IH as (N & s0 & hne & _).
    eapply cd_ne_ind; [exact hu|exact ht|exact hnu|exact hnt|exact hne].

  (* --- cd_PI ---------------------------------------------------------- *)
  - intros Γ pb t u A ht hu hi e. eapply cd_PI; [exact hu|exact ht|exact hi].

  (* --- cd_eta_fun: the binder does not move, so the body premise stays in
         the same context and the induction hypothesis is used as is ------ *)
  - intros Γ pb na t u A B hj ht hu wt wu c IH e. subst pb.
    eapply cd_eta_fun;
      [exact hj|exact hu|exact ht|exact wu|exact wt|exact (IH eq_refl)].

  (* --- cd_eta_record: each projection comparison has to move from the type
         indexed by [t] to the one indexed by [u] ------------------------- *)
  - intros Γ pb t u p mdecl idecl cdecl pdecl univ args hd ind nargs hlen
      ht hu wt wu a IHa e. subst pb.
    eapply cd_eta_record;
      [exact hd|exact hlen|exact hu|exact ht|exact wu|exact wt|].
    eapply Alli_all_impl; [exact IHa|]. intros i x r X.
    eapply hEtaRecordSym. exact (X eq_refl).

  (* --- cd_Sort: the universe bound recomposes through [compare_sort_super] *)
  - intros Γ pb s s' S wfΓ ws ws' wS cs cS e. subst pb.
    eapply cd_Sort; [exact wfΓ|exact ws'|exact ws|exact wS|now symmetry|].
    etransitivity; [exact (compare_sort_super Σ Conv s s' cs)|exact cS].

  (* --- cd_Prod: the mirror premise supplies the swapped domain judgement,
         and (O12) moves the codomain to the other binder ----------------- *)
  - intros Γ pb na na' a a' b b' s1 s2 S hna hj hj' wP wS cS ca IHa cb IHb e.
    subst pb.
    eapply cd_Prod;
      [now symmetry|exact hj'|exact hj|exact wP|exact wS|exact cS
      |exact (IHa eq_refl)|].
    eapply conv_ctx_vass.
    + exact (typing_wf_local (unlift_TypUniv hj)).
    + exact hna.
    + exact (lift_sorting_forget_univ hj').
    + exact (unlift_TypUniv hj).
    + apply cumul_Sym. exact (hO3A _ _ _ _ _ ca).
    + exact (IHb eq_refl).

  (* --- cd_Ind --------------------------------------------------------- *)
  - intros Γ pb i u u' s args args' typs mdecl idecl wfΓ hdecl hc hc' hu al IHal
      ht ht' e. subst pb.
    eapply cd_Ind; [exact wfΓ|exact hdecl|exact hc'|exact hc| | |exact ht'|exact ht].
    + now symmetry.
    + apply All3_swap. eapply All3_all_impl; [exact IHal|].
      intros x y z r X. exact (X eq_refl).

  (* --- cd_Construct --------------------------------------------------- *)
  - intros Γ pb i k u u' A args args' typs mdecl idecl cdecl wfΓ hdecl hc hc' hu
      al IHal ht ht' e. subst pb.
    eapply cd_Construct;
      [exact wfΓ|exact hdecl|exact hc'|exact hc| | |exact ht'|exact ht].
    + now symmetry.
    + apply All3_swap. eapply All3_all_impl; [exact IHal|].
      intros x y z r X. exact (X eq_refl).

  (* --- cn_Rel: the two sides are the same variable and the inferred type
         does not move, so the residual is reflexivity at that type ------- *)
  - intros Γ pb n A ht.
    destruct (hValid ht) as [s hAs].
    exists A, s. split; [now apply cn_Rel|exact (algo_refl hAs)].

  (* --- cn_Const, parked ----------------------------------------------- *)
  - intros Γ pb c decl u u' wfΓ hdecl hcu hcu' hcmp.
    eapply (hConstSym _ pb). eapply cn_Const; eassumption.

  (* --- cn_App --------------------------------------------------------- *)
  - intros Γ pb t t' a a' na A B s hprod ht IHt ha IHa hne hne'.
    destruct IHt as (C & s0 & hheadsym & hAC).
    assert (wC : whnf Σ Γ C) by exact (conv_ne_whnf_type_whnf hheadsym).
    destruct (conv_check_tProd_inv hAC) as (C' & rC & wC' & disj).
    assert (eC : C = C') by (eapply red_typed_whnf_refl; [exact wC|exact rC]).
    subst C'.
    destruct disj as [[eq|(na1 & A1 & B1 & s1 & s2 & eq & ean & cA & cB & _)]|hirr].
    + (* the head's swapped comparison infers the very same product *)
      subst C.
      destruct (hAppTy _ _ _ _ _ _ _ _ _ _ hAC ha) as [s' hres].
      exists (B {0 := a'}), s'. split; [|exact hres].
      eapply cn_App;
        [exact hprod|exact hheadsym|exact (IHa eq_refl)|exact hne'|exact hne].
    + (* it infers a convertible product; retype the argument along its
         domain comparison, which is what (O4) is for *)
      subst C.
      destruct (hAppTy _ _ _ _ _ _ _ _ _ _ hAC ha) as [s' hres].
      exists (B1 {0 := a'}), s'. split; [|exact hres].
      eapply cn_App.
      * exact (conv_check_typed hAC).2.
      * exact hheadsym.
      * eapply hO4; [exact (IHa eq_refl)| |].
        -- exact (conv_check_typed cA).2.
        -- now apply conv_check_conv_cumul.
      * exact hne'.
      * exact hne.
    + exfalso. eapply sort_not_irrelevant_of_no_sort_at_sProp; eassumption.

  (* --- cn_Case, parked ------------------------------------------------ *)
  - intros Γ pb ci p p' pty ps c c' brs brs' typs indices indices' mdecl idecl
      predctx ptm predctx' ptm' hdecl hret hside hbrty hret' hside' hbrty'
      hp IHp hc IHc hbrs IHbrs.
    eapply (hCaseSym _ pb). eapply cn_Case; eassumption.

  (* --- cn_Proj -------------------------------------------------------- *)
  - intros Γ pb p c c' u mdecl idecl cdecl pdecl args hdecl hlen hc IHc.
    destruct IHc as (C & s0 & hheadsym & hAC).
    assert (wC : whnf Σ Γ C) by exact (conv_ne_whnf_type_whnf hheadsym).
    destruct (conv_check_mkApps_tInd_inv hAC) as (C' & rC & wC' & disj).
    assert (eC : C = C') by (eapply red_typed_whnf_refl; [exact wC|exact rC]).
    subst C'.
    destruct disj as [[eq|(u1 & args1 & typs1 & mdecl1 & idecl1 & eq & _ & _ & al)]|hirr].
    + subst C.
      destruct (hProjTy _ _ u u args args pdecl c c' _ _ hc hAC)
        as [s' hres].
      eexists _, s'. split; [|exact hres].
      eapply cn_Proj; [exact hdecl|exact hlen|exact hheadsym].
    + subst C.
      destruct (hProjTy _ _ u u1 args args1 pdecl c c' _ _ hc hAC)
        as [s' hres].
      eexists _, s'. split; [|exact hres].
      eapply cn_Proj; [exact hdecl| |exact hheadsym].
      rewrite <- (All3_len al). exact hlen.
    + exfalso. eapply sort_not_irrelevant_of_no_sort_at_sProp; eassumption.

  (* --- cn_Fix: closed inside the induction, so that [IHcm] is what
         supplies the backward halves of [fix_swap_data] ------------------ *)
  - intros Γ pb mfix mfix' idx decl hnth wfΓ hg hg' hty hbod hty' hbod'
      hwf hwf' hcm IHcm.
    eapply (cn_Fix_sym gaps hO3A hIotaIrrelRen hO4);
      [exact hnth|exact wfΓ|exact hg|exact hg'|exact hty|exact hbod
      |exact hty'|exact hbod'|exact hwf|exact hwf'|].
    (* [existT_all] takes four arguments, the witness, its lifting, the
       payload and ITS lifting; the lifting carries both the raw comparison
       and the induction hypothesis, which is the swapped one. *)
    eapply All2_all_impl; [exact IHcm|].
    intros d d' r X. destruct X as [sx _ praw plift].
    destruct plift as [hdt IHdt hrest IHrest].
    destruct IHrest as [hdb IHdb hr _].
    exists sx. split; [exact hdt|].
    split; [exact (IHdt eq_refl)|].
    split; [exact (IHdb eq_refl)|exact hr].

  (* --- cn_CoFix: the same, [fix_swap_data] being shared ----------------- *)
  - intros Γ pb mfix mfix' idx decl hnth wfΓ hg hg' hty hbod hty' hbod'
      hwf hwf' hcm IHcm.
    eapply (cn_CoFix_sym gaps hO3A hIotaIrrelRen hO4);
      [exact hnth|exact wfΓ|exact hg|exact hg'|exact hty|exact hbod
      |exact hty'|exact hbod'|exact hwf|exact hwf'|].
    eapply All2_all_impl; [exact IHcm|].
    intros d d' r X. destruct X as [sx _ praw plift].
    destruct plift as [hdt IHdt hrest IHrest].
    destruct IHrest as [hdb IHdb hr _].
    exists sx. split; [exact hdt|].
    split; [exact (IHdt eq_refl)|].
    split; [exact (IHdb eq_refl)|exact hr].

  (* --- cnw_red: normalise the swapped inferred type, and read the residual
         off the comparison the induction hypothesis already produced ----- *)
  - intros Γ pb t u A B s c IH hA rA wB.
    destruct IH as (C & s0 & hne & hAC).
    assert (hC : Σ ;;; Γ |- C : tSort s0) by exact (conv_check_typed hAC).2.
    destruct (whnf_of hC) as (D & rD & wD).
    exists D, s0. split.
    + eapply cnw_red; [exact hne|exact hC|exact rD|exact wD].
    + (* [B] and [D] are the weak head normal forms of the two sides of [hAC],
         so the comparison it already contains is the one wanted *)
      destruct (cc_red_inv hAC) as (A1 & C1 & rA1 & wA1 & rC1 & wC1 & hd).
      assert (eB : B = A1)
        by exact (red_typed_whnf_unique hrel rA wB rA1 wA1).
      assert (eD : D = C1)
        by exact (red_typed_whnf_unique hrel rD wD rC1 wC1).
      subst B D.
      eapply cc_red_whnf; [| |exact wA1|exact wC1|exact hd].
      * exact (red_typed_target _ _ _ _ _ _ rA1).
      * exact (red_typed_target _ _ _ _ _ _ rC1).
Qed.

(** (O5) at the two statement types of PCUICAlgoConv.v, for this [Σ]. *)
Theorem conv_check_sym {Γ t u A} :
  Σ ;;; Γ ⊢ t ≤A[Conv] u : A -> Σ ;;; Γ ⊢ u ≤A[Conv] t : A.
Proof using wfΣ normΣ hrel hSR hProd hInd hCase hProj hFix gaps hO3A hSort vg hO4 hAppTy hProjTy
      hEtaRecordSym hConstSym hCaseSym hIotaIrrelRen.
  intro h. exact ((conv_sym_all Γ Conv).1 t u A h eq_refl).
Qed.

Theorem conv_ne_sym {Γ t u A} :
  Σ ;;; Γ ⊢ t ~N[Conv] u ▹ A ->
  ∑ B s, (Σ ;;; Γ ⊢ u ~N[Conv] t ▹ B) × (Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s).
Proof using wfΣ normΣ hrel hSR hProd hInd hCase hProj hFix gaps hO3A hSort vg hO4 hAppTy hProjTy
      hEtaRecordSym hConstSym hCaseSym hIotaIrrelRen.
  exact ((conv_sym_all Γ Conv).2.2.1 t u A).
Qed.

End Symmetry.
