(* Distributed under the terms of the MIT license. *)
(** * [NeutralAtProdStatement], PROVED: two neutrals at a PRODUCT type.

    [NeutralAtProdStatement] of Conversion/PCUICOpenStatements.v is the
    fourth shape of the neutral injection: at a product type the algorithm has
    no neutral rule, only [cd_eta_fun], so two neutrals of function type have
    to be eta expanded and the two applications compared at the codomain.

    This file comes BEFORE Conversion/PCUICAlgoConvComplete.v, which applies
    [neutral_at_prod] below.  Nothing here depends on that file.

    The obvious measure, "the number of products in a normal form of the
    type", is not expressible on this branch: there is no confluence here, so
    no canonical normal form to count in.  The measure used instead is the one
    section 0 of Conversion/PCUICAlgoConvComplete.v writes down for
    [AlgoReflStatement], taken on the TYPE rather than on the term: the
    lexicographic pair

        (the ordinal height of [Acc (cored Σ Γ) A],  size A).

    It is well founded from [normΣ : NormalizationIn Σ] alone, with no
    confluence and no canonical normal form:

      - reducing the type strictly decreases the first component, since a
        [whred1] step is a [red1] step ([whred1_red1]) hence a [cored] step;
      - passing to a strict subterm leaves the first component no larger,
        since [red1] is a congruence, so a reduction out of the subterm lifts
        to a reduction out of the whole of the same length, and it strictly
        decreases the size;
      - moving under a binder is harmless for the same congruence reason
        ([prod_red_r]).

    ** How the two components are expressed in Rocq

    An ordinal height of an [Acc] is not available, and a lexicographic
    product of [cored] with [lt] cannot express "the height did not grow"
    either, since two [Acc] proofs are not comparable.  What IS expressible is
    the same thing through a CONGRUENCE MAP.  The recursion carries

      - a base context [Γ] and a base term [T] with [Acc (cored Σ Γ) T],
      - a map [g : term -> term] which takes every [red1] of the current
        context [Δ] to a [red1] of [Γ] ([g] is always a nest of [tProd]s
        around its argument), together with [g A = T].

    Then "the height did not grow" is the SYNTACTIC equation [g A' = T], and
    "the height dropped" is [cored Σ Γ (g A') T], which [cored_map] gets from
    the congruence property of [g].  The induction is therefore an [Acc]
    induction on [T] with a strong [nat] induction on [size A] nested inside
    it: the subterm step keeps [T] fixed and shrinks the size, the reduction
    step moves [T] down and lets the size do anything.  That is exactly the
    lexicographic pair, with the first component represented by the term [T]
    it is the height of.

    ** Why the recursion is generalised over a RENAMING

    The eta step compares the two applications at the codomain, and [cn_App]
    asks for the argument [tRel 0] to be compared with itself at the DOMAIN of
    the head's inferred product, IN THE CONTEXT EXTENDED BY THE NEW BINDER.
    That is reflexivity at a variable, [refl_at_tRel] of
    Conversion/PCUICAlgoConvComplete.v, and that lemma could not be used here
    even if this file came later: it is proved there FROM
    [NeutralAtProdStatement], which is the statement being proved.

    So the domain has to be one of the recursion's own states, and as a state
    it is the domain of the type's weak head normal form, a strict subterm, in
    the BASE context, where the measure lives; what is wanted is that type
    LIFTED over the new binder.  The two are the same state along a renaming,
    and that is why every state of the recursion carries one: a base context
    with the type and the measure, and a renaming into the context the
    comparison is asked in.  Two renamings are built as the recursion
    descends, [ren_change_vass] of Conversion/PCUICAlgoConvRename.v for the
    codomain and [ren_change_shift1] below for the domain, and the recursion
    is started at [ren_id].

    Two further consequences.  The whole shape analysis happens in the BASE
    context and is transported ([red_typed_rename], [whnf_rename],
    [whne_rename]), which costs nothing since those exist.  And the domain of
    the head's INFERRED product need not be the domain of the type's own
    normal form, so the comparison the recursion returns is moved from one to
    the other by (O4), which is what [conv_check_tProd_inv] hands over.

    ** What it costs

    Nothing that is not already a named statement of this development, and in
    particular NOT reflexivity:

      - [hShape], [WhnfTypeShapeStatement], which is derived below from
        [hArityReach] and [hProdChain] rather than assumed;
      - [hSort], [no_sort_at_sProp] of Conversion/PCUICSortRelevance.v, to
        kill the irrelevance branch of [conv_check_tProd_inv];
      - [hO3A], (O3) at the checking layer, to read a typing off the domain
        comparison; it too is derived below rather than assumed;
      - [hO4], (O4), proved in Conversion/PCUICAlgoConvType.v;
      - (O14) at the ALGORITHMIC layer, [NeTypeEqAlgoStatement] below.  (O14)
        as stated in PCUICAlgoConv.v lands in the DECLARATIVE [≤S], and
        [conv_check_tProd_inv] reads the ALGORITHMIC [≤A]; the two do not
        compose without (O8), which is the theorem this is a case of.  The
        algorithmic form is derived from the declarative one plus [hO8Ty],
        (O8) restricted to types, in [ne_type_eq_algo_of] below, so it is not
        a new species of debt.

    In particular [AlgoReflStatement] is NOT among them, which is what makes
    [refl_at_prod_neutral] a genuine discharge of the branch of reflexivity
    that section 0 of PCUICAlgoConvComplete.v lists at a product type with a
    neutral subject, and not a circle.

    Nothing here is [admit]ted and no new axiom is declared. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality
     PCUICSize PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICClosedTyp
     PCUICGlobalEnv PCUICValidity
     PCUICWfUniverses PCUICSN PCUICNormal
     PCUICAlgoConv PCUICAlgoConvProps PCUICWhnfProgress PCUICTypeShape
     PCUICWhnfTypeShape PCUICAlgoConvRename PCUICCumulTyping PCUICAlgoConvType
     PCUICRecordEta
     PCUICNoBlock
     PCUICSigmaCalculus PCUICWeakeningTyp PCUICSortRelevance
     PCUICValidityFull PCUICAlgoConvSound
     PCUICOpenStatements PCUICSoundnessOf
     PCUICValidityProj PCUICWhredSR
     PCUICIndSpine.
From MetaRocq.PCUIC Require Import PCUICOpenStatementsCore.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Strong induction on a natural number, into [Type].  The inner induction of
    the recursion below; [lt_wf_rect] of the standard library is the same
    thing, written out here so that nothing has to be imported for it. *)
Lemma nat_strong_rect (P : nat -> Type) :
  (forall n, (forall m, m < n -> P m) -> P n) -> forall n, P n.
Proof.
  intros H.
  assert (aux : forall n m, m <= n -> P m).
  { induction n as [|n IH]; intros m hm.
    - apply H. intros k hk. exfalso. lia.
    - apply H. intros k hk. apply IH. lia. }
  intro n. exact (aux n n (Nat.le_refl n)).
Qed.

(** Three facts about reading a list one element longer.  Written out rather
    than assembled from [nth_error_app_ge] and [nth_error_app_lt] so that no
    side condition arrives in an order that depends on the rewrite. *)
Lemma nth_error_snoc_eq {A} (l : list A) (x : A) :
  nth_error (l ++ [x]) #|l| = Some x.
Proof. induction l as [|y l ih]; [reflexivity|exact ih]. Qed.

Lemma nth_error_snoc_gt {A} (l : list A) (x : A) n :
  #|l| < n -> nth_error (l ++ [x]) n = None.
Proof.
  revert n. induction l as [|y l ih]; intros n h.
  - destruct n as [|n]; [cbn in h; lia|now destruct n].
  - destruct n as [|n]; [cbn in h; lia|]. apply ih. cbn in h. lia.
Qed.

Lemma nth_error_snoc_lt {A} (l : list A) (x : A) n y :
  nth_error l n = Some y -> nth_error (l ++ [x]) n = Some y.
Proof.
  revert n. induction l as [|z l ih]; intros n h.
  - destruct n; discriminate.
  - destruct n as [|n]; [exact h|]. now apply ih.
Qed.

Section EtaNeutral.
Context {cf : checker_flags} {no : normalizing_flags}
        {Σ : global_env_ext} {wfΣ : wf Σ} {normΣ : NormalizationIn Σ}
        {hrel : relevance_exclusive Σ}.

(** (O2). *)
Context (hO2 : @Whred1CumulSpecStatement cf).

(** The twelve obligations [cumulSpec0_typing] of PCUICCumulTyping.v rests
    on, and (O2)'s three gaps other than validity. *)
Context (gaps : cumul_typing_gaps Σ).

(** (O2)'s three gaps other than validity, each documented where it is
    defined in Conversion/PCUICAlgoConvSound.v. *)
Context (hBeta : beta_obligation Σ)
        (hRelIdx : relevance_indices_independent Σ)
        (hIotaIdx : iota_irrel_indices_independent Σ).

(** (O1) at [whred1] is NOT assumed: Conversion/PCUICWhredSR.v proves it
    from exactly the four hypotheses just above, so it is derived. *)
Let hSR : whred1_subject_reduction (Σ := Σ) :=
  @whred1_sr_from_named_debt cf Σ wfΣ gaps hBeta hRelIdx hIotaIdx.

(** The five progress residues of Conversion/PCUICNoBlock.v, which is what
    weak head normalisation costs.  [WhnfOfStatement] is not assumed: it is
    the conclusion of [red_typed_to_whnf_whnf] there. *)
Context (hProd : no_type_former_at_prod Σ)
        (hInd : no_junk_at_ind Σ)
        (hCase : case_ctor_fires Σ)
        (hProj : proj_ctor_fires Σ)
        (hFix : fix_fires Σ).

(** Weak head normalisation, as [cc_red] consumes it: [WhnfOfStatement] of
    Conversion/PCUICOpenStatements.v, PROVED. *)
Let hWhnfOf : WhnfOfStatement Σ :=
  fun Γ A t => @red_typed_to_whnf_whnf cf no Σ wfΣ normΣ
                 hProd hInd hCase hProj hFix hSR Γ A t.

(** What VALIDITY costs, and the only validity hypothesis of this section.
    PCUICValidityFull.v runs the validity induction with [isType] as its
    predicate, filling all five global head cases, so validity is no longer a
    source of debt: what is left is [telescope_chain_app], one application step
    down a telescope over a rigid codomain, which is injectivity of [tProd] for
    the typed conversion.  Conversion/PCUICTypeShape.v and PCUICConstructSpine.v
    park the same fact at other codomains.  [validity_global] follows in the
    line just after. *)
Context (hinj : @ChainTypeConstructorsInj_env cf)
        (hlet : @LetInSortInv_env cf).

(** What validity costs, [PCUICIndSpine.telescope_chain_app_env], is now
    DERIVED from the two above rather than assumed: section 120 of
    TO_REVIEW.md.  It is kept under its old name so that everything below
    reads as it did. *)
Let vg : @telescope_chain_app_env cf :=
  @telescope_chain_app_env_of_inj cf hinj hlet.

(** Validity's global-head residue, from which [validity_sort] of
    PCUICValidity.v gives a sorting of any type that types something. *)
Let gv : validity_global Σ := @validity_global_of_telescope_chain cf Σ wfΣ vg.

(** [ValidSortStatement] of Conversion/PCUICOpenStatements.v, PROVED. *)
Let hValid : ValidSortStatement Σ.
Proof.
  intros Γ t T ht.
  destruct (validity_sort (wfΣ := wfΣ) gv ht) as (s & hs & _).
  exact (s; hs).
Defined.

(** A sort is never of type [sProp]; [no_sort_at_sProp] of
    Conversion/PCUICSortRelevance.v.  It is what kills the proof irrelevance
    branch of [conv_check_tProd_inv], exactly as it does at [cn_App] of (O5). *)
Context (hSort : @no_sort_at_sProp cf Σ).

(** [WhnfTypeShapeStatement] is derived below, once [hArityReach] is in
    scope.  See the note there. *)

(** (O14) at the ALGORITHMIC layer: two types of the same neutral term are
    comparable, algorithmically.  [NeTypeEqStatement] of PCUICAlgoConv.v is
    this statement with [≤S] in place of [≤A]; [ne_type_eq_algo_of] below
    derives this one from that one and [hO8Ty], (O8) at types. *)
Definition NeTypeEqAlgoStatement : Type :=
  forall Γ t A B,
    whne Σ Γ t -> Σ ;;; Γ |- t : A -> Σ ;;; Γ |- t : B ->
    ∑ s, Σ ;;; Γ ⊢ A ≤A[Cumul] B : tSort s.

Definition ne_type_eq_algo_of
  (hNeTypeEq : @NeTypeEqStatement cf)
  (hO8Ty : forall Γ pb A B s,
      wf_local Σ Γ -> Σ ;;; Γ ⊢ A ≤S[pb] B : tSort s ->
      Σ ;;; Γ ⊢ A ≤A[pb] B : tSort s) : NeTypeEqAlgoStatement.
Proof.
  intros Γ t A B w hA hB.
  destruct (hNeTypeEq Σ Γ t A B wfΣ w hA hB) as (s & h).
  exists s. exact (hO8Ty Γ Cumul A B s (typing_wf_local hA) h).
Defined.

Context (hNeTypeEqA : NeTypeEqAlgoStatement).

(** (O4), type conversion for the checking layer.  It is what moves the
    reflexivity of the argument [tRel 0] from the domain of the type's own
    weak head normal form, where the recursion produces it, to the domain of
    the HEAD'S INFERRED product, where [cn_App] wants it.

    PROVED, as [conv_type_conv] of Conversion/PCUICAlgoConvType.v, so what
    this section takes is that theorem's own hypotheses.  Three of them it
    already has, [wfΣ], [hrel] and [hSort], and [gaps] is declared above with
    the four that (O1) is derived from; the rest are below, and every one of
    them is a statement the development already assumes elsewhere. *)

(** The relevance of the sort a type is typed at does not depend on which
    sorting derivation is used. *)
Context (hRelUniq : RelSortUniqueStatement Σ).

(** Both "a constructor spine is not a type" and "a bare cofixpoint is not a
    type" reduce to [arity_reach_not_sort] of PCUICRecordEta.v, section 4, and
    that is DERIVED in section 5 there from Property 1 and its reduction half
    alone: BOTH inputs to [arity_reach_not_sort_of] come out of the head view,
    the product one by [ind_arity_upto_tProd_inv_of_inj] and the sort one by
    [ind_arity_upto_not_sort_of_inj].  Section 121 of TO_REVIEW.md records the
    wiring; [hArityReach] keeps the old name for the derived fact. *)
Context (hRed : ChainReductionComplete Σ).

Let hArityReach : @arity_reach_not_sort cf Σ :=
  @arity_reach_not_sort_of_inj cf Σ wfΣ hrel (hinj Σ wfΣ) hRed.

(** [NoCtorAtSortStatement] of Conversion/PCUICOpenStatements.v, PROVED. *)
Let hConstr : NoCtorAtSortStatement Σ :=
  @no_constructor_at_sort_from_reach cf Σ wfΣ hArityReach.

(** [CoFixTyStatement] of Conversion/PCUICOpenStatements.v, PROVED. *)
Let hCoFixTy : CoFixTyStatement Σ :=
  @no_cofix_at_sort_from_reach cf Σ hArityReach.

(** The four shapes of a weak head normal TYPE, derived here rather than
    assumed.  [whnf_type_shape] of Conversion/PCUICWhnfTypeShape.v proves it
    from three narrower statements, two of which reduce to
    [arity_reach_not_sort], which this section already assumes.  So the only
    thing left to assume for it is the LAMBDA residue,
    [no_prod_chain_to_sort]: no chain of [Cumul] steps takes a product to a
    sort.  That residue is genuinely open and genuinely smaller than the
    statement it serves. *)
Context (hProdChain : @no_prod_chain_to_sort cf Σ).

Let hShape : @WhnfTypeShapeStatement cf Σ :=
  @whnf_type_shape_of_reach cf Σ wfΣ hArityReach
    (@no_lambda_at_sort_from cf Σ hProdChain).

(** (O3) at the two checking layers is PROVED, as [algo_impl_spec_check_of]
    and [algo_impl_spec_whnf_of] of Conversion/PCUICSoundnessOf.v, which read
    the first two projections off [algo_impl_spec_all] of
    Conversion/PCUICAlgoConvSound.v.  What follows is those two definitions'
    own hypotheses, so that this file can apply them instead of restating
    their conclusions.  Every one of them is a statement the development
    already assumes somewhere else. *)

(** (O10)'s two telescope facts, [ctor_param_telescope] and
    [record_proj_telescope] of PCUICRecordEta.v, and its third half,
    [record_eta_ctor_spine] of Conversion/PCUICAlgoConvSound.v. *)
Context (hCtorParams : @ctor_param_telescope cf Σ)
        (hRecordProj : @record_proj_telescope cf Σ)
        (hCtorSpine : record_eta_ctor_spine Σ).

(** (O14) of Conversion/PCUICAlgoConv.v, in the consequence form [cd_ne]
    consumes: the type at which a NEUTRAL comparison holds may be replaced by
    any type of its left side.  It is the only thing (O3) needs beyond (O2)
    and (O10). *)
Context (hO14 : @ConvTypeIndependenceStatement cf).

(** [AlgoImpliesSpecCheckStatement] of Conversion/PCUICOpenStatements.v,
    PROVED here rather than assumed. *)
Let hO3A : AlgoImpliesSpecCheckStatement Σ :=
  @algo_impl_spec_check_of cf Σ wfΣ hinj hlet hBeta hRelIdx hIotaIdx hCtorParams hRecordProj hCtorSpine hO14.

(** [AlgoImpliesSpecWhnfStatement] of Conversion/PCUICOpenStatements.v,
    PROVED here rather than assumed. *)
Let hO3D : AlgoImpliesSpecWhnfStatement Σ :=
  @algo_impl_spec_whnf_of cf Σ wfΣ hinj hlet hBeta hRelIdx hIotaIdx hCtorParams hRecordProj hCtorSpine hO14.

(** The [cd_Construct] re-indexing of (O4). *)
Context (hConstructReindex : ConstructReindexStatement Σ).

(** The [cd_CoFix] re-indexing of (O4). *)
Context (hCoFixReindex : CoFixReindexStatement Σ).

(** The [cd_eta_record] residue of (O4). *)
Context (hProjIndices : ProjIndicesStatement Σ).

(** [AlgoTypeConversionAtStatement] of Conversion/PCUICOpenStatements.v, at
    this [Σ]. *)
Let hO4 : AlgoTypeConversionAtStatement Σ :=
  fun Γ pb t u A B s d hB hT =>
    @conv_type_conv cf Σ wfΣ hrel gaps hSort hRelUniq
      hinj hlet hRed
      hBeta hRelIdx hIotaIdx hCtorParams hRecordProj hCtorSpine hO14
      hConstructReindex hCoFixReindex hProjIndices
      Γ pb t u A B s d hB hT.

(* ========================================================================== *)
(** * 0. Two renamings the recursion builds                                   *)
(*                                                                            *)
(*  The recursion is generalised over a RENAMING of its base context, and     *)
(*  that is what lets reflexivity at the argument [tRel 0] be one of its own   *)
(*  states rather than a hypothesis.  The state is the type in the base       *)
(*  context, where the measure lives; the comparison is asked in a renamed    *)
(*  context.  Two renamings are built as the recursion descends:              *)
(*                                                                            *)
(*    - under a binder on BOTH sides, [ren_change_vass] of                    *)
(*      Conversion/PCUICAlgoConvRename.v, for the CODOMAIN;                   *)
(*    - one binder further on the TARGET only, [ren_change_shift1] below, for *)
(*      the DOMAIN, whose type stays in the base context while the comparison *)
(*      is wanted under the new binder.                                       *)
(* ========================================================================== *)

(** Composing a type equation of [urenaming] with the one step weakening. *)
Lemma rename_shift_step {ρ : nat -> nat} {i k : nat} {x y : term} :
  rename (ρ ∘ rshiftk (S i)) x = rename (rshiftk (S k)) y ->
  rename ((fun j => S (ρ j)) ∘ rshiftk (S i)) x = rename (rshiftk (S (S k))) y.
Proof using Type.
  intro e.
  transitivity (rename S (rename (ρ ∘ rshiftk (S i)) x)).
  - rewrite rename_compose. apply rename_ext. intro j. reflexivity.
  - rewrite e, rename_compose. apply rename_ext. intro j. reflexivity.
Qed.

Lemma ren_change_shift1 {Δ Ξ ρ na T} :
  ren_change (Σ := Σ) Δ Ξ ρ ->
  wf_local Σ (Ξ ,, vass na T) ->
  ren_change (Σ := Σ) Δ (Ξ ,, vass na T) (fun i => S (ρ i)).
Proof using Type.
  intros h w. destruct h as [hr hb]. split.
  - split; [exact w|].
    intros i decl hP e.
    destruct (hr.2 i decl hP e) as (decl' & e' & ean & hty & hbod).
    exists decl'. split; [exact e'|]. split; [exact ean|]. split.
    + exact (rename_shift_step hty).
    + destruct (decl_body decl) as [b|]; [|exact I].
      cbn in hbod |- *.
      destruct (decl_body decl') as [b'|]; cbn in hbod |- *; [|discriminate].
      f_equal. injection hbod as hbod. exact (rename_shift_step hbod).
  - intro i. exact (hb i).
Qed.

(** The identity renaming, which starts the recursion. *)
Lemma ren_change_id {Δ} : wf_local Σ Δ -> ren_change (Σ := Σ) Δ Δ ren_id.
Proof using Type.
  intro w. split.
  - split; [exact w|].
    intros i decl hP e. exists decl. split; [exact e|].
    split; [reflexivity|]. split.
    + apply rename_ext. intro j. reflexivity.
    + destruct (decl_body decl) as [b|]; [|exact I]. cbn.
      f_equal; try (apply rename_ext; intro j; reflexivity).
  - intro i. reflexivity.
Qed.

(** A renaming commutes with an application spine. *)
Lemma rename_mkApps_spine (f : nat -> nat) (t : term) (l : list term) :
  rename f (mkApps t l) = mkApps (rename f t) (map (rename f) l).
Proof using Type.
  revert t. induction l as [|a l ih]; intro t; [reflexivity|].
  cbn. exact (ih (tApp t a)).
Qed.

(** The renaming the DOMAIN recursion uses, read as a lift. *)
Lemma rename_shift1 {ρ : nat -> nat} {x : term} :
  rename (fun i => S (ρ i)) x = lift0 1 (rename ρ x).
Proof using Type.
  rewrite lift_rename. rewrite rename_compose.
  apply rename_ext. intro j. unfold lift_renaming. reflexivity.
Qed.


(* ========================================================================== *)
(** * 1. The two components of the measure                                    *)
(* ========================================================================== *)

(** [cored] is built by EXTENDING a sequence at its far end, so prepending a
    step is an induction and not a constructor. *)
Lemma cored_prepend {Γ t v u} :
  red1 Σ Γ t v -> cored Σ Γ u v -> cored Σ Γ u t.
Proof using Type.
  intros r h. revert t r. induction h as [x y r'|x y z h ih r']; intros t r.
  - eapply cored_trans; [|exact r']. econstructor. exact r.
  - eapply cored_trans; [|exact r']. exact (ih t r).
Qed.

(** A typed reduction sequence either stands still or is a [cored] step. *)
Lemma red_typed_cored {Γ T t u} :
  red_typed typing Σ Γ T t u -> (u = t) + cored Σ Γ u t.
Proof using Type.
  induction 1 as [t ht|t v u ht r _ ih].
  - now left.
  - right. destruct ih as [->|hc].
    + now constructor; apply whred1_red1.
    + exact (cored_prepend (whred1_red1 r) hc).
Qed.

(** A congruence map transports [cored].  This is the whole of "passing to a
    subterm, or under a binder, does not raise the height". *)
Lemma cored_map {Γ Δ} {g : term -> term} :
  (forall x y, red1 Σ Δ x y -> red1 Σ Γ (g x) (g y)) ->
  forall x y, cored Σ Δ y x -> cored Σ Γ (g y) (g x).
Proof using Type.
  intros hg x y h. induction h as [a b r|a b c h ih r].
  - now constructor; apply hg.
  - eapply cored_trans; [exact ih|now apply hg].
Qed.

(* ========================================================================== *)
(** * 2. Typing read off the judgements                                       *)
(* ========================================================================== *)

(** A typed reduction sequence at a sort is a [Conv] comparison.  The same
    induction as [red_typed_cumulSpec0] of Conversion/PCUICAlgoConvProps.v,
    which states it at [Cumul]; the [Conv] orientation is what [cumul_Sym]
    consumes to run the retyping BACKWARDS along the reduction. *)
Lemma red_typed_cumulSpec0_conv {Γ s A B} :
  red_typed typing Σ Γ (tSort s) A B -> Σ ;;; Γ ⊢ A ≤S[Conv] B : tSort s.
Proof using wfΣ hO2.
  induction 1 as [t ht|t v u ht r _ ih].
  - now apply cumul_Refl.
  - eapply cumul_Trans; [| |exact ih].
    + exact (wf_local_closed_context (typing_wf_local ht)).
    + eapply cumul_Sym, cumul_Sym. exact (hO2 Σ wfΣ Γ t v (tSort s) ht r).
Qed.

(** Both sides of a comparison AT A SORT are types at that sort.  Free: the
    type index of a [cc_red] does not reduce when it is a sort, and the two
    [red_typed] sequences carry a typing of their source. *)
Lemma conv_check_sort_sides {Γ pb A B S} :
  Σ ;;; Γ ⊢ A ≤A[pb] B : tSort S ->
  (Σ ;;; Γ |- A : tSort S) × (Σ ;;; Γ |- B : tSort S).
Proof using Type.
  intro h. depelim h.
  apply red_typed_tSort in r as ->.
  split; [exact (red_typed_source _ _ _ _ _ _ r0)
         |exact (red_typed_source _ _ _ _ _ _ r1)].
Qed.

(** The left subject of a CHECKING comparison is typed at the index.  One
    [cc_red], then the retyping backwards along the type's reduction. *)
Lemma conv_check_subject_typed {Γ pb t u A} :
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ |- t : A.
Proof using wfΣ hO2.
  intro h. depelim h.
  eapply type_Cumul.
  - exact (red_typed_source _ _ _ _ _ _ r0).
  - exact t0.
  - apply cumul_Sym. exact (red_typed_cumulSpec0_conv r).
Qed.

(** The left subject of a NEUTRAL comparison is typed at the type the
    comparison infers.  This is what (O14) has to be applied to, and it is not
    available anywhere on this branch; the seven rules of [conv_ne] each carry
    exactly the premises of the matching rule of [typing], which is what makes
    the induction go through with nothing new.  [cn_App], [cn_Case] and
    [cn_Proj] read their head's typing off the [~W] premise, and the
    [red_typed] sequence inside that premise is what the retyping moves it
    along. *)
Lemma conv_ne_subject_typed :
  forall Γ pb t u M, Σ ;;; Γ ⊢ t ~N[pb] u ▹ M -> Σ ;;; Γ |- t : M.
Proof using wfΣ hO2.
  fix aux 6. intros Γ pb t u M h. destruct h as
    [ n A ht
    | c decl ui ui' wfΓ hd hci hci' hcmp
    | f f' a a' na A B s hprod hhead harg hnef hnef'
    | ci p p' pty ps c c' brs brs' typs indices indices' mdecl idecl
      predctx ptm predctx' ptm'
      hdecl hret hside hbrty hret' hside' hbrty' hp hc1 hc2 hbrs
    | p c c' ui mdecl idecl cdecl pdecl args hdecl hlen hc
    | mfix mfix' idx decl hnth wfΓ hg hg' hty hbod hty' hbod' hwfx hwfx' hcv
    | mfix mfix' idx decl hnth wfΓ hg hg' hty hbod hty' hbod' hwfx hwfx' hcv ].
  - (* cn_Rel: the rule's own typing premise *) exact ht.
  - (* cn_Const *) now eapply type_Const.
  - (* cn_App *)
    depelim hhead.
    eapply type_App; [exact hprod| |exact (conv_check_subject_typed harg)].
    eapply (retype_along_red hO2); [eassumption|].
    match goal with
    | hc : @conv_ne _ _ _ _ _ _ _ _ |- _ => exact (aux _ _ _ _ _ hc)
    end.
  - (* cn_Case *)
    depelim hc1.
    eapply type_Case; [exact hdecl|exact hret| |exact hside|exact hbrty].
    eapply (retype_along_red hO2); [eassumption|].
    match goal with
    | hc : @conv_ne _ _ _ _ _ _ _ _ |- _ => exact (aux _ _ _ _ _ hc)
    end.
  - (* cn_Proj *)
    depelim hc.
    eapply type_Proj; [exact hdecl| |exact hlen].
    eapply (retype_along_red hO2); [eassumption|].
    match goal with
    | hc : @conv_ne _ _ _ _ _ _ _ _ |- _ => exact (aux _ _ _ _ _ hc)
    end.
  - (* cn_Fix *)
    eapply type_Fix; [exact wfΓ|exact hg|exact hnth|exact hty|exact hbod|exact hwfx].
  - (* cn_CoFix *)
    eapply type_CoFix; [exact wfΓ|exact hg|exact hnth|exact hty|exact hbod|exact hwfx].
Qed.

Lemma conv_ne_whnf_subject_typed {Γ pb t u M} :
  Σ ;;; Γ ⊢ t ~W[pb] u ▹ M -> Σ ;;; Γ |- t : M.
Proof using wfΣ hO2.
  intro h. depelim h.
  eapply (retype_along_red hO2); [eassumption|].
  eapply conv_ne_subject_typed; eassumption.
Qed.

(* ========================================================================== *)
(** * 3. Neutrality of an application whose argument is neutral               *)
(* ========================================================================== *)

(** [whne_tApp] is blocked when the head is a FIXPOINT application: such an
    application can be a redex, and the rule refuses it.  With a NEUTRAL
    argument it is not a redex either way, and the four stuck-fixpoint rules
    say so: the new argument either lands past the recursive position, which
    keeps [whne_tFix_short] or [whne_tFix_undef], or lands ON it, and then it
    is itself neutral, which is [whne_tFix_stuck]. *)
Lemma whne_tApp_ne {Γ f a} : whne Σ Γ f -> whne Σ Γ a -> whne Σ Γ (tApp f a).
Proof using Type.
  intros hf ha.
  assert (spine : forall mfix idx args,
             tApp (mkApps (tFix mfix idx) args) a
             = mkApps (tFix mfix idx) (args ++ [a])).
  { intros mfix idx args. now rewrite mkApps_app. }
  destruct hf as [ i e | i e | id | nn l | c ui decl hd hb | c ui hno
                 | f' a' hf' e | mfix idx args e | mfix idx args narg fn e1 e2
                 | mfix idx args narg fn a0 e1 e2 hne0
                 | mfix idx args narg fn a0 Targ e1 e2 hnf0 hty hirr
                 | ci p c brs hc | p c hc ].
  - apply whne_tApp; [now apply whne_tRel|reflexivity].
  - apply whne_tApp; [now apply whne_tRel_free|reflexivity].
  - apply whne_tApp; [apply whne_tVar|reflexivity].
  - apply whne_tApp; [apply whne_tEvar|reflexivity].
  - apply whne_tApp; [now eapply whne_tConst|reflexivity].
  - apply whne_tApp; [now eapply whne_tConst_free|reflexivity].
  - apply whne_tApp; [now apply whne_tApp|].
    unfold isFixApp. rewrite head_tapp. exact e.
  - rewrite spine. now eapply whne_tFix_undef.
  - rewrite spine.
    destruct (Nat.eq_dec narg #|args|) as [->|hnarg].
    + eapply whne_tFix_stuck; [exact e1|apply nth_error_snoc_eq|exact ha].
    + eapply whne_tFix_short; [exact e1|].
      apply nth_error_snoc_gt.
      apply nth_error_None in e2. lia.
  - rewrite spine.
    eapply whne_tFix_stuck;
      [exact e1|now apply nth_error_snoc_lt|exact hne0].
  - rewrite spine.
    eapply whne_tFix_irrel;
      [exact e1|now apply nth_error_snoc_lt|exact hnf0|exact hty|exact hirr].
  - apply whne_tApp; [now apply whne_tCase|reflexivity].
  - apply whne_tApp; [now apply whne_tProj|reflexivity].
Qed.

(** Neutrality, and weak head normality, under one weakening. *)
Lemma whne_lift1 {Γ na A t} :
  wf_local Σ (Γ ,, vass na A) -> whne Σ Γ t -> whne Σ (Γ ,, vass na A) (lift0 1 t).
Proof using wfΣ.
  intros wf h.
  assert (wΓ : wf_local Σ Γ) by (depelim wf; assumption).
  rewrite lift_rename.
  eapply (whne_rename (Γ := Γ ,,, []) (Δ := Γ ,,, [vass na A] ,,, lift_context 1 0 []));
    [|exact h].
  exact (weakening_ren_change (Γ := Γ) (Γ' := [vass na A]) (Δ := []) wΓ wf).
Qed.

(* ========================================================================== *)
(** * 4. The recursion                                                        *)
(* ========================================================================== *)

(** Two neutrals with a neutral comparison are comparable at ANY well typed
    type, by recursion on the type.  It is the statement of
    [neutral_conv_check] in PCUICAlgoConvComplete.v, which that file derives
    from [hProdNe]; here it is proved outright.

    [Γ], [T] and [g] are the measure: [T] stands for the first component of
    the pair, [size A] for the second, and [g] is what makes "the first
    component did not grow" the equation [g A = T].  [Δ] is the context the
    measure lives in and [A] the type it is taken on; [Ξ] and [ρ] are the
    context the comparison is actually asked in and the renaming that takes
    the first to the second, which is what puts reflexivity at the argument
    [tRel 0] inside the recursion rather than beside it.  The recursion is
    entered at [Ξ = Δ] and [ρ = ren_id]. *)
Theorem neutral_conv_check_rec :
  forall (Γ : context) (T : term), Acc (cored Σ Γ) T ->
  forall (n : nat) (Δ : context) (g : term -> term),
    (forall x y, red1 Σ Δ x y -> red1 Σ Γ (g x) (g y)) ->
    forall (A : term) sA, Σ ;;; Δ |- A : tSort sA ->
    g A = T -> size A <= n ->
    forall (Ξ : context) (ρ : nat -> nat), ren_change (Σ := Σ) Δ Ξ ρ ->
    forall pb t u M,
      whne Σ Ξ t -> whne Σ Ξ u ->
      Σ ;;; Ξ |- t : rename ρ A -> Σ ;;; Ξ |- u : rename ρ A ->
      Σ ;;; Ξ ⊢ t ~W[Conv] u ▹ M ->
      Σ ;;; Ξ ⊢ t ≤A[pb] u : rename ρ A.
Proof using wfΣ hrel hO2 hWhnfOf hValid hO3A hO4 hSort hShape hNeTypeEqA.
  intros Γ T hacc.
  induction hacc as [T _ IHacc].
  intro n. induction n as [n IHn] using nat_strong_rect.
  intros Δ g hg A sA hA hgA hsize Ξ ρ hren pb t u M wt wu ht hu hne.
  (* the type, normalised in the BASE context and transported *)
  assert (hAr : Σ ;;; Ξ |- rename ρ A : tSort sA) by exact (ty_ren hren hA).
  destruct (hWhnfOf _ _ _ hA) as (B & rA & wB).
  assert (hB : Σ ;;; Δ |- B : tSort sA) by exact (red_typed_target _ _ _ _ _ _ rA).
  pose proof (rAr := red_typed_rename hren rA).
  assert (wBr : whnf Σ Ξ (rename ρ B)) by exact (whnf_rename hren wB).
  assert (htB : Σ ;;; Ξ |- t : rename ρ B)
    by exact (retype_along_red hO2 rAr _ ht).
  assert (huB : Σ ;;; Ξ |- u : rename ρ B)
    by exact (retype_along_red hO2 rAr _ hu).
  assert (hBr : Σ ;;; Ξ |- rename ρ B : tSort sA) by exact (ty_ren hren hB).
  assert (wfΞ : wf_local Σ Ξ) by exact (typing_wf_local ht).
  assert (hgoal : Σ ;;; Ξ ⊢ t ≤D[pb] u : rename ρ B).
  { destruct (hShape _ _ _ wB hB) as [[(s0 & ->)|(na & A1 & B1 & ->)]
                                     |[(i & univ & args & ->)|wneB]].
    - (* a SORT: [cd_ne_type] *)
      eapply cd_ne_type; [exact htB|exact huB|exact wt|exact wu|exact hne].
    - (* a PRODUCT: ETA, the case this file is for *)
      assert (eP : rename ρ (tProd na A1 B1)
                   = tProd na (rename ρ A1) (rename (shiftn 1 ρ) B1))
        by reflexivity.
      rewrite eP in htB, huB, hBr |- *.
      pose proof (hj := inversion_Prod_binder hBr na (rename ρ A1)
                          (rename (shiftn 1 ρ) B1) eq_refl).
      assert (wfΞ' : wf_local Σ (Ξ ,, vass na (rename ρ A1)))
        by exact (localenv_cons_abs wfΞ hj).
      (* the two components of the product, sorted in the BASE context *)
      destruct (inversion_Prod_binder hB na A1 B1 eq_refl) as (_ & s1 & hA1 & _).
      destruct (inversion_Prod_codom hB) as (s2 & hB1).
      (* the two congruence maps, and the two size drops *)
      assert (hga : forall x y, red1 Σ Δ x y ->
                                red1 Σ Γ (g (tProd na x B1)) (g (tProd na y B1)))
        by (intros x y r; apply hg; now apply prod_red_l).
      assert (hgb : forall x y, red1 Σ (Δ ,, vass na A1) x y ->
                                red1 Σ Γ (g (tProd na A1 x)) (g (tProd na A1 y)))
        by (intros x y r; apply hg; now apply prod_red_r).
      assert (hszA1 : size A1 < size (tProd na A1 B1)) by (cbn; lia).
      assert (hszB1 : size B1 < size (tProd na A1 B1)) by (cbn; lia).
      (* the eta expansions and their typings *)
      assert (hPw : Σ ;;; Ξ ,, vass na (rename ρ A1)
                      |- tProd na (lift0 1 (rename ρ A1))
                           (lift 1 1 (rename (shiftn 1 ρ) B1)) : tSort sA)
        by exact (weakening Σ Ξ [vass na (rename ρ A1)] _ _ wfΣ wfΞ' hBr).
      assert (hrel0 : Σ ;;; Ξ ,, vass na (rename ρ A1)
                        |- tRel 0 : lift0 1 (rename ρ A1))
        by exact (type_Rel Σ _ 0 (vass na (rename ρ A1)) wfΞ' eq_refl).
      assert (wrel0 : whne Σ (Ξ ,, vass na (rename ρ A1)) (tRel 0))
        by (apply whne_tRel; reflexivity).
      assert (happt : Σ ;;; Ξ ,, vass na (rename ρ A1)
                        |- tApp (lift0 1 t) (tRel 0) : rename (shiftn 1 ρ) B1).
      { pose proof (h := type_App Σ (Ξ ,, vass na (rename ρ A1)) (lift0 1 t) na
                           (lift0 1 (rename ρ A1))
                           (lift 1 1 (rename (shiftn 1 ρ) B1)) sA (tRel 0) hPw
                           (weakening Σ Ξ [vass na (rename ρ A1)] _ _ wfΣ wfΞ' htB)
                           hrel0).
        rewrite subst_rel0_lift_id in h. exact h. }
      assert (happu : Σ ;;; Ξ ,, vass na (rename ρ A1)
                        |- tApp (lift0 1 u) (tRel 0) : rename (shiftn 1 ρ) B1).
      { pose proof (h := type_App Σ (Ξ ,, vass na (rename ρ A1)) (lift0 1 u) na
                           (lift0 1 (rename ρ A1))
                           (lift 1 1 (rename (shiftn 1 ρ) B1)) sA (tRel 0) hPw
                           (weakening Σ Ξ [vass na (rename ρ A1)] _ _ wfΣ wfΞ' huB)
                           hrel0).
        rewrite subst_rel0_lift_id in h. exact h. }
      (* REFLEXIVITY AT THE VARIABLE, by the recursion at the DOMAIN.  The
         renaming is what makes this a state of the recursion: the state's type
         is [A1] in the BASE context, and the comparison is wanted at
         [lift0 1 (rename ρ A1)] under the new binder, which is that type
         along the renaming [S ∘ ρ]. *)
      destruct (hValid _ _ _ hrel0) as (sV & hV).
      destruct (hWhnfOf _ _ _ hV) as (V & rV & wV).
      pose proof (hneV := cnw_red typing Σ (Ξ ,, vass na (rename ρ A1)) Conv
                            (tRel 0) (tRel 0) _ V sV
                            (cn_Rel typing Σ (Ξ ,, vass na (rename ρ A1)) Conv 0
                               (lift0 1 (rename ρ A1)) hrel0) hV rV wV).
      assert (e1 : rename (fun i => S (ρ i)) A1 = lift0 1 (rename ρ A1))
        by apply rename_shift1.
      assert (hdomrefl : Σ ;;; Ξ ,, vass na (rename ρ A1)
                           ⊢ tRel 0 ≤A[Conv] tRel 0 : lift0 1 (rename ρ A1)).
      { rewrite <- e1. rewrite <- e1 in hrel0.
        destruct (red_typed_cored rA) as [eAB|hcored].
        - refine (IHn (size A1) _ Δ (fun x => g (tProd na x B1)) hga A1 s1 hA1
                    _ (Nat.le_refl _)
                    _ (fun i => S (ρ i)) (ren_change_shift1 hren wfΞ')
                    Conv (tRel 0) (tRel 0) V wrel0 wrel0 hrel0 hrel0 hneV).
          + rewrite eAB in hszA1. lia.
          + cbn. rewrite <- hgA. now rewrite eAB.
        - refine (IHacc (g (tProd na A1 B1)) _ (size A1) Δ
                    (fun x => g (tProd na x B1)) hga A1 s1 hA1
                    eq_refl (Nat.le_refl _)
                    _ (fun i => S (ρ i)) (ren_change_shift1 hren wfΞ')
                    Conv (tRel 0) (tRel 0) V wrel0 wrel0 hrel0 hrel0 hneV).
          rewrite <- hgA. exact (cored_map hg _ _ hcored). }
      (* the head's inferred type is a PRODUCT, and its domain takes [tRel 0] *)
      assert (htM : Σ ;;; Ξ |- t : M) by exact (conv_ne_whnf_subject_typed hne).
      assert (wM : whnf Σ Ξ M) by (depelim hne; assumption).
      destruct (hNeTypeEqA _ _ _ _ wt htB htM) as (sBM & hBM).
      destruct (conv_check_tProd_inv hBM) as (M' & rM & wM' & disj).
      assert (eM : M' = M) by exact (red_typed_at_whnf (hrel := hrel) wM rM).
      subst M'.
      assert (hMprod : ∑ na' A' B',
                 (M = tProd na' A' B')
                 × (Σ ;;; Ξ ,, vass na (rename ρ A1) |- tRel 0 : lift0 1 A')
                 × (Σ ;;; Ξ ,, vass na (rename ρ A1)
                      ⊢ tRel 0 ≤A[Conv] tRel 0 : lift0 1 A')).
      { destruct disj as [[eq|(na' & A' & B' & s1' & s2' & eq & ean & cA & cB & _)]
                         |hirr].
        - exists na, (rename ρ A1), (rename (shiftn 1 ρ) B1).
          split; [exact eq|split; [exact hrel0|exact hdomrefl]].
        - exists na', A', B'. split; [exact eq|].
          pose proof (cAw := weakening_conv_check_0
                               (Γ' := [vass na (rename ρ A1)]) wfΞ' cA).
          destruct (conv_check_sort_sides cAw) as (hA1w & hA'w).
          split.
          + eapply type_Cumul; [exact hrel0|exact hA'w|].
            eapply cumul_Sym, cumul_Sym, hO3A. exact cAw.
          + eapply hO4; [exact hdomrefl|exact hA'w|].
            exact (conv_implies_cumul _ _ _ _ _ cAw).
        - exfalso. eapply sort_not_irrelevant_of_no_sort_at_sProp;
            [exact hSort|exact hirr]. }
      destruct hMprod as (na' & A' & B' & -> & hrel0' & harg).
      (* the neutral comparison, weakened, at that product *)
      pose proof (hnew := weakening_conv_ne_whnf_0
                            (Γ' := [vass na (rename ρ A1)]) wfΞ' hne).
      destruct (conv_ne_whnf_type_typed hne) as (sM & hMs).
      assert (hMw : Σ ;;; Ξ ,, vass na (rename ρ A1)
                      |- tProd na' (lift0 1 A') (lift 1 1 B') : tSort sM)
        by exact (weakening Σ Ξ [vass na (rename ρ A1)] _ _ wfΣ wfΞ' hMs).
      (* the two applications are neutral *)
      assert (wappt : whne Σ (Ξ ,, vass na (rename ρ A1))
                        (tApp (lift0 1 t) (tRel 0)))
        by (apply whne_tApp_ne; [now apply whne_lift1|exact wrel0]).
      assert (wappu : whne Σ (Ξ ,, vass na (rename ρ A1))
                        (tApp (lift0 1 u) (tRel 0)))
        by (apply whne_tApp_ne; [now apply whne_lift1|exact wrel0]).
      (* [cn_App] *)
      pose proof (hnapp := cn_App typing Σ (Ξ ,, vass na (rename ρ A1)) Conv
                             (lift0 1 t) (lift0 1 u) (tRel 0) (tRel 0)
                             na' (lift0 1 A') (lift 1 1 B') sM hMw hnew
                             harg wappt wappu).
      assert (happM : Σ ;;; Ξ ,, vass na (rename ρ A1)
                        |- tApp (lift0 1 t) (tRel 0) : (lift 1 1 B') {0 := tRel 0})
        by exact (type_App Σ (Ξ ,, vass na (rename ρ A1)) (lift0 1 t) na'
                    (lift0 1 A') (lift 1 1 B') sM (tRel 0) hMw
                    (weakening Σ Ξ [vass na (rename ρ A1)] _ _ wfΣ wfΞ' htM)
                    hrel0').
      destruct (hValid _ _ _ happM) as (sR & hR).
      destruct (hWhnfOf _ _ _ hR) as (R & rR & wR).
      pose proof (hnwapp := cnw_red typing Σ (Ξ ,, vass na (rename ρ A1)) Conv
                              _ _ _ _ _ hnapp hR rR wR).
      (* RECURSE at the codomain, in the extended context *)
      assert (heta : Σ ;;; Ξ ,, vass na (rename ρ A1)
                       ⊢ tApp (lift0 1 t) (tRel 0)
                       ≤A[Conv] tApp (lift0 1 u) (tRel 0)
                       : rename (shiftn 1 ρ) B1).
      { destruct (red_typed_cored rA) as [eAB|hcored].
        - refine (IHn (size B1) _ (Δ ,, vass na A1) _ hgb B1 s2 hB1 _
                    (Nat.le_refl _) _ (shiftn 1 ρ) (ren_change_vass hren wfΞ')
                    Conv _ _ R wappt wappu happt happu hnwapp).
          + rewrite eAB in hszB1. lia.
          + rewrite <- hgA. now rewrite eAB.
        - refine (IHacc (g (tProd na A1 B1)) _ (size B1) (Δ ,, vass na A1) _ hgb
                    B1 s2 hB1 eq_refl (Nat.le_refl _)
                    _ (shiftn 1 ρ) (ren_change_vass hren wfΞ')
                    Conv _ _ R wappt wappu happt happu hnwapp).
          rewrite <- hgA. exact (cored_map hg _ _ hcored). }
      eapply cd_eta_fun;
        [exact hj|exact htB|exact huB|now apply whnf_ne|now apply whnf_ne
        |exact heta].
    - (* an applied INDUCTIVE: [cd_ne_ind] *)
      assert (eI : rename ρ (mkApps (tInd i univ) args)
                   = mkApps (tInd i univ) (map (rename ρ) args))
        by (rewrite rename_mkApps_spine; reflexivity).
      rewrite eI in htB, huB |- *.
      eapply cd_ne_ind; [exact htB|exact huB|exact wt|exact wu|exact hne].
    - (* a NEUTRAL type: [cd_ne] *)
      eapply cd_ne;
        [exact htB|exact huB|exact (whne_rename hren wneB)|exact wt|exact wu
        |exact hne]. }
  eapply cc_red;
    [exact hAr|exact rAr|exact wBr
    |apply red_typed_refl; exact htB|now apply whnf_ne
    |apply red_typed_refl; exact huB|now apply whnf_ne|exact hgoal].
Qed.

(* ========================================================================== *)
(** * 5. What the recursion gives                                             *)
(* ========================================================================== *)

(** The statement of [neutral_conv_check] of
    Conversion/PCUICAlgoConvComplete.v, proved here without [hProdNe]. *)
Theorem neutral_conv_check_proved {Γ pb t u A M} :
  whne Σ Γ t -> whne Σ Γ u ->
  Σ ;;; Γ |- t : A -> Σ ;;; Γ |- u : A ->
  Σ ;;; Γ ⊢ t ~W[Conv] u ▹ M ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A.
Proof using wfΣ normΣ hrel hO2 hWhnfOf hValid hO3A hO4 hSort hShape hNeTypeEqA.
  intros wt wu ht hu hne.
  destruct (hValid _ _ _ ht) as (s & hA).
  assert (hid : ren_change (Σ := Σ) Γ Γ ren_id)
    by exact (ren_change_id (typing_wf_local ht)).
  assert (e : rename ren_id A = A) by apply rename_ren_id.
  pose proof (X := neutral_conv_check_rec Γ A (normΣ Γ A (iswelltyped hA))
                     (size A) Γ (fun x => x) (fun x y r => r) A s hA eq_refl
                     (Nat.le_refl _) Γ ren_id hid pb t u M wt wu).
  rewrite e in X. exact (X ht hu hne).
Qed.

(** A weak head normal form does not step, so a CHECKING comparison whose type
    and whose two subjects are already weak head normal forms is a comparison
    at the WHNF layer.  The same reading of [cc_red] as [algo_refl_whnf] of
    PCUICAlgoConvComplete.v. *)
Lemma conv_check_whnf_layer {Γ pb t u A} :
  whnf Σ Γ A -> whnf Σ Γ t -> whnf Σ Γ u ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ ⊢ t ≤D[pb] u : A.
Proof using wfΣ hrel.
  intros wA wt wu h. depelim h.
  rewrite (red_typed_at_whnf (hrel := hrel) wA r) in r0, r1, c.
  rewrite (red_typed_at_whnf (hrel := hrel) wt r0) in c.
  rewrite (red_typed_at_whnf (hrel := hrel) wu r1) in c.
  exact c.
Qed.

(** [NeutralAtProdStatement] of Conversion/PCUICOpenStatements.v, PROVED.
    Conversion/PCUICAlgoConvComplete.v takes this theorem as its [hProdNe]. *)
Theorem neutral_at_prod : @NeutralAtProdStatement cf Σ.
Proof using wfΣ normΣ hrel hO2 hWhnfOf hValid hO3A hO4 hSort hShape hNeTypeEqA.
  intros Γ pb t u na A0 B0 M wt wu ht hu hne.
  apply conv_check_whnf_layer;
    [apply whnf_tProd|now apply whnf_ne|now apply whnf_ne|].
  exact (neutral_conv_check_proved wt wu ht hu hne).
Qed.

(** The reflexivity corollary: [refl_at_prod_neutral] of
    PCUICAlgoConvComplete.v, which that file derives from
    [NeutralAtProdStatement].  This is the branch of [AlgoReflStatement] that
    section 0 of that file lists as the residue at a product type with a
    NEUTRAL subject, and since nothing above assumes reflexivity, in any form,
    the discharge is not a circle.  It is not the whole of that branch: a weak
    head normal form of function type can also be an applied inductive, an
    applied constructor or an applied cofixpoint with a spine short of its
    declared arity, and the note at [refl_at_prod_neutral] in
    PCUICAlgoConvComplete.v says why those belong to the [cumul_Ind] goal
    instead. *)
Corollary refl_at_prod_neutral_proved {Γ t na A0 B0 M} :
  whne Σ Γ t -> Σ ;;; Γ |- t : tProd na A0 B0 ->
  Σ ;;; Γ ⊢ t ~W[Conv] t ▹ M ->
  Σ ;;; Γ ⊢ t ≤D[Conv] t : tProd na A0 B0.
Proof using wfΣ normΣ hrel hO2 hWhnfOf hValid hO3A hO4 hSort hShape hNeTypeEqA.
  intros w ht h. exact (neutral_at_prod Γ Conv t t na A0 B0 M w w ht ht h).
Qed.

End EtaNeutral.
