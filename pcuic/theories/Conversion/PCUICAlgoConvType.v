(* Distributed under the terms of the MIT license. *)
(** * (O4) Type conversion is admissible for the algorithmic system.

    The statement is [AlgoTypeConversionStatement] of PCUICAlgoConv.v: a
    comparison at [A] is a comparison at any [B] the algorithmic system itself
    puts above [A].  It is what makes leaving [cumul_Cumul] out of the
    algorithmic rules legitimate; see design note, section 6.

    ** The shape of the proof, and why it is not logrel-mltt's

    logrel-mltt proves the same thing in Definition/Conversion/Conversion.agda,
    as [convConv↑Term] and [convConv↓Term], from a DECLARATIVE type equality
    [Γ ⊢ A ≡ B].  Every case there has to recover the shape of [B] from that
    equality, which is what [Definition/Typed/Consequences/Equality.agda] is
    for ([ℕ≡A], [U≡A-whnf], [ne≡A], [Π≡A]), and the [η-eq] case additionally
    needs [injectivity] to split [Π F ▹ G ≡ Π F′ ▹ G′].

    Here the hypothesis is the ALGORITHMIC comparison [A ≤A[Cumul] B : tSort S],
    which is already syntax directed: casing on it hands over the shape of both
    sides AND the comparisons of their components.  So none of
    [Consequences/Equality.agda] is needed, and neither is Pi injectivity: what
    [injectivity] extracts there, [cd_Prod] simply carries here.  That is the
    payoff of stating (O4) over the algorithmic relation rather than the
    declarative one.

    ** What is assumed

    Five things, all of them named and none of them new:

    - (O14), from which (O3) follows, and (O3) is what turns a type comparison
      into the [cumulSpec0] derivation [type_Cumul] consumes.  Retyping the
      typing premises of a rule is most of the work in most cases.
    - (O2), which (O3) also needs.
    - [no_sort_at_sProp] of Conversion/PCUICSortRelevance.v: a sort is never
      itself of an irrelevant sort.  Without it [cd_PI] could be the reason two
      TYPES are related, and then the relation between them carries nothing.
    - [no_constructor_at_sort]: a constructor spine is not a type.  Same role,
      for [cd_Construct] read as a comparison of two types.
    - [sort_relevance_unique]: the relevance of the sort a term inhabits does
      not depend on which typing derivation is used.  This is what moves
      [cd_PI]'s [is_irrelevant] from the old type index to the new one.
    - [hProjIndices], the [cd_eta_record] residue: for the two spines and the
      two universe instances that [cd_Ind] actually relates, the projection
      types substituted over them compare.  This is (O15) of
      Conversion/PCUICAlgoConvSubst.v followed by (O8) at a sort, and it
      mentions no projection comparison.

      It REPLACES [hProjTypes], which was refuted in
      Conversion/PCUICSubstAudit.v and whose call site here discarded the
      induction hypothesis; see TO_REVIEW.md sections 51 and 58.  The
      [cd_eta_record] case is now closed inside the induction, from [IHa] and
      [alli_proj_types_move].

    plus (O12) and the uniqueness of weak head normal forms, both proved. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality
     PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICClosedTyp
     PCUICWfUniverses PCUICCumulTyping PCUICNormal PCUICSortRelevance
     PCUICGlobalEnv PCUICAlgoConv PCUICAlgoConvProps PCUICAlgoConvCtx
     PCUICSubstAudit.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma All3_length {A B C} {P : A -> B -> C -> Type} {l l' l''} :
  All3 P l l' l'' -> #|l| = #|l'|.
Proof. induction 1; cbn; congruence. Qed.

Section TypeConversion.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
        {hrel : relevance_exclusive Σ}.

(** The two facts that say a SORT and a CONSTRUCTOR SPINE cannot both be the
    type index of a comparison of two types.  Each rules out one rule of
    [conv_whnf] as an explanation of [A ≤D[Cumul] B : tSort S]. *)
(** The obligations [PCUICCumulTyping.cumulSpec0_typing] rests on: it is what
    turns a [cumulSpec0] derivation into typings of its two sides, which is
    where every retyping step below starts. *)
Context (gaps : cumul_typing_gaps Σ).

Context (hSort : @no_sort_at_sProp cf Σ)
        (hConstr : forall Γ i k u args S,
            Σ ;;; Γ |- mkApps (tConstruct i k u) args : tSort S -> False)
        (hRelUniq : forall Γ A s s',
            Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ |- A : tSort s' ->
            isSortRel s Irrelevant -> isSortRel s' Irrelevant).

(** The COFIXPOINT analogue of [hConstr]: a bare cofixpoint is not a type.
    It rules out [cd_CoFix] as an explanation of a comparison whose type index
    is a sort, exactly as [hConstr] rules out [cd_Construct].

    NOT a new global assumption: PCUICRecordEta.v derives it from
    [arity_reach_not_sort], the single residue [hConstr] already reduces to,
    and Conversion/PCUICConvAssembly.v supplies both from that one hypothesis.
    It is a [Context] here only because the derivation lives in a file that
    depends on this one.  The argument is short: only [type_CoFix] and
    [type_Cumul] can conclude at a bare [tCoFix], so the type is [dtype decl]
    up to a chain of sort-indexed conversions, and [wf_cofixpoint] forces
    [dtype decl] to be a telescope over an applied inductive, which is
    [arity_reach].

    Refutation attempted and failed, as it must: a witness would be a
    cofixpoint whose type is a sort, and [wf_cofixpoint] pins that type's
    conclusion to a coinductive spine. *)
Context (hCoFixTy : forall Γ mfix idx S,
            Σ ;;; Γ |- tCoFix mfix idx : tSort S -> False).

(** (O3), which is where the [cumulSpec0] derivations come from, at the two
    checking layers.  Both are projections of [algo_impl_spec_all]. *)
Context (hO3A : forall Γ pb t u A,
            Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A)
        (hO3D : forall Γ pb t u A,
            Σ ;;; Γ ⊢ t ≤D[pb] u : A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A).

(** The [cd_CoFix] residue of (O4), and it is TRANSITIVITY of the type
    comparison, restricted to the one place the rule needs it.

    [cd_CoFix] carries its own re-indexing, [dtype decl ≤A[Cumul] A], the way
    [cd_Sort] carries [compare_sort Σ Cumul (Sort.super s') S]; see the design
    note at that rule.  (O4) has to rebuild the rule at [B], so it has to
    compose that premise with the type comparison [A ≤D[Cumul] B] it is given.
    At [cd_Sort] and [cd_Prod] the same step is [etransitivity] on
    [compare_sort] and costs nothing.  Here the re-indexing is a full
    conversion, so composing it IS transitivity of the algorithmic relation at
    a sort index.

    That statement is proved, at the whnf layer, as [conv_whnf_trans] of
    Conversion/PCUICAlgoConvTrans.v.  It cannot be imported here:
    PCUICAlgoConvTrans.v goes through Conversion/PCUICAlgoConvComplete.v,
    which needs (O4), so importing it would close a cycle.  So it is parked,
    in the shape the case meets, and every variable it quantifies over occurs
    in one of its premises.

    Refutation attempted: the pattern that killed [hProjTypes], a variable
    universally quantified but occurring only in the conclusion, does not
    occur.  The only candidate is [S], and it occurs in the last premise; the
    conclusion is at [tSort S] rather than at an existential sort precisely so
    that the typing of [B] the case needs is the one the last premise already
    gives, through [conv_whnf_type_typed]. *)
(** The [cd_Construct] residue of (O4), and it is the SAME statement as
    [hCoFixReindex] just below, at the other rule that carries its own
    re-indexing.

    [cd_Construct] used to conclude at a type read off its two typing
    premises, so (O4) moved it with [ty_retype] and cost nothing.  It now
    walks its spine against [type_of_constructor] with [conv_spine], which
    ends at a type [T] the telescope computes rather than at the conclusion
    type; pinning the conclusion to [T] would make the rule incomplete for the
    reason recorded at [cd_Ind] in Conversion/PCUICAlgoConv.v, so the rule
    carries [T ≤A[Cumul] A] instead, exactly as [cd_CoFix] carries
    [dtype decl ≤A[Cumul] A].  (O4) then has to compose that premise with the
    type comparison it is given, and composing two conversions IS transitivity
    of the algorithmic relation at a sort index.

    Same status as [hCoFixReindex]: proved at the whnf layer as
    [conv_whnf_trans] of Conversion/PCUICAlgoConvTrans.v, which cannot be
    imported here without closing a cycle through
    Conversion/PCUICAlgoConvComplete.v.

    Refutation attempted, the pattern being a variable quantified in the
    conclusion only.  There is none: [T] occurs in the second premise, [A] in
    all three, [s] in the first two, [B] and [S] in the third, and the
    conclusion is stated at [tSort S] rather than at an existential sort so
    that the typing of [B] the case needs is the one the last premise already
    supplies through [conv_whnf_type_typed]. *)
Context (hConstructReindex : forall Γ T A B s S,
            Σ ;;; Γ |- A : tSort s ->
            Σ ;;; Γ ⊢ T ≤A[Cumul] A : tSort s ->
            Σ ;;; Γ ⊢ A ≤D[Cumul] B : tSort S ->
            Σ ;;; Γ ⊢ T ≤A[Cumul] B : tSort S).

Context (hCoFixReindex : forall Γ mfix idx decl A B s S,
            nth_error mfix idx = Some decl ->
            wf_cofixpoint Σ mfix ->
            Σ ;;; Γ |- A : tSort s ->
            Σ ;;; Γ ⊢ decl.(dtype) ≤A[Cumul] A : tSort s ->
            Σ ;;; Γ ⊢ A ≤D[Cumul] B : tSort S ->
            Σ ;;; Γ ⊢ decl.(dtype) ≤A[Cumul] B : tSort S).

(** The [cd_eta_record] residue, and it is a comparison of two TYPE INDICES
    and nothing about projections.

    This slot used to hold [hProjTypes], which moved a projection comparison
    from [subst0 (t :: rev args) pd.(proj_type)@[univ]] to the same with
    [args'] and [univ'] with NOTHING relating the two spines or the two
    instances.  That statement is REFUTED, by [proj_types_refutes] of
    Conversion/PCUICSubstAudit.v: with [pd.(proj_type)] chosen as a de Bruijn
    index reading past the head of the substitution, the conclusion compares a
    term that is not closed in its own context, which [cc_red]'s typing
    premise contradicts through [subject_closed].  Worse, its call site here
    applied it to the RAW [Alli] premise and dropped [IHa], so discharging it
    would have proved nothing.  See TO_REVIEW.md sections 51 and 58.

    What is assumed instead is the residue that is left once the case is
    closed from [IHa] by [alli_proj_types_move] of that file: for the two
    spines and the two instances that [cd_Ind] ACTUALLY relates, the projection
    types substituted over them compare.  Every piece of the conclusion is now
    tied to a premise: [args] to [args'] by the [All3], [univ] to [univ'] by
    [cmp_universe_instance], the projection bodies to the declaration, and [t]
    by its typing.  So the [subject_closed] test that killed [hProjTypes] does
    not apply.

    This is (O15), [SubstListCongruenceStatement] of
    Conversion/PCUICAlgoConvSubst.v, followed by (O8) restricted to types, at
    the substitution [t :: List.rev args] over the projection context, whose
    [subslet] is what [declared_projection] and the spine typing supply.  It is
    stated here in the shape the case meets rather than derived, because the
    passage from the spine typing to that [subslet] is the parameter subslet
    of PCUICIndSpine.v, which TO_REVIEW.md section 58 repairs separately. *)
Context (hProjIndices : forall Γ (i : inductive) mdecl idecl univ univ'
            args args' s S t,
            declared_inductive Σ i mdecl idecl ->
            consistent_instance_ext Σ mdecl.(ind_universes) univ ->
            consistent_instance_ext Σ mdecl.(ind_universes) univ' ->
            cmp_universe_instance (compare_universe Σ Conv) univ univ' ->
            conv_spine (fun Δ x y C => Σ ;;; Δ ⊢ x ≤A[Conv] y : C) (typing Σ)
              Γ (idecl.(ind_type)@[univ]) args args' (tSort s) ->
            Σ ;;; Γ |- mkApps (tInd i univ) args : tSort S ->
            Σ ;;; Γ |- mkApps (tInd i univ') args' : tSort S ->
            Σ ;;; Γ |- t : mkApps (tInd i univ) args ->
            Alli (fun _ pd => ∑ S',
                    Σ ;;; Γ ⊢ subst0 (t :: List.rev args) pd.(proj_type)@[univ]
                         ≤A[Cumul] subst0 (t :: List.rev args') pd.(proj_type)@[univ']
                         : tSort S')
                 0 idecl.(ind_projs)).

(* ========================================================================== *)
(** * Retyping along a type comparison                                        *)
(* ========================================================================== *)

Lemma conv_whnf_type_typed {Γ A B S} :
  Σ ;;; Γ ⊢ A ≤D[Cumul] B : tSort S ->
  (Σ ;;; Γ |- A : tSort S) × (Σ ;;; Γ |- B : tSort S).
Proof using wfΣ gaps hO3D.
  intro h.
  exact (cumulSpec0_typing Σ wfΣ gaps Γ Cumul A B (tSort S) (hO3D _ _ _ _ _ h)).
Qed.

(** The workhorse: a term of the old type is a term of the new one. *)
Lemma ty_retype {Γ w A B S} :
  Σ ;;; Γ |- w : A -> Σ ;;; Γ ⊢ A ≤D[Cumul] B : tSort S -> Σ ;;; Γ |- w : B.
Proof using wfΣ gaps hO3D.
  intros hw h.
  eapply type_Cumul; [exact hw| |exact (hO3D _ _ _ _ _ h)].
  exact (conv_whnf_type_typed h).2.
Qed.

(** And the same for proof irrelevance of the type index. *)
Lemma irrel_retype {Γ A B S} :
  is_irrelevant typing Σ Γ A ->
  Σ ;;; Γ ⊢ A ≤D[Cumul] B : tSort S -> is_irrelevant typing Σ Γ B.
Proof using wfΣ gaps hO3D hRelUniq.
  intros [sA [hA hrA]] h.
  destruct (conv_whnf_type_typed h) as [hAS hBS].
  exists S. split; [exact hBS|]. exact (hRelUniq Γ A sA S hA hAS hrA).
Qed.

(* ========================================================================== *)
(** * The five ways two TYPES can be related                                  *)
(*                                                                            *)
(*  Casing on the algorithmic type comparison once, so the main induction      *)
(*  does not repeat the eleven-way [depelim] in every case.  Six of the        *)
(*  eleven rules of [conv_whnf] cannot explain a comparison whose type index   *)
(*  is a sort, and each falls to a syntactic clash except [cd_PI], which needs *)
(*  [no_sort_at_sProp], and [cd_Construct], which needs [hConstr].             *)
(* ========================================================================== *)

Lemma conv_whnf_type_shape {Γ A B S} :
  Σ ;;; Γ ⊢ A ≤D[Cumul] B : tSort S ->
    (B = A)
  + (whne Σ Γ A × whne Σ Γ B)
  + (∑ s s', (A = tSort s) × (B = tSort s')
       × wf_sort Σ s' × compare_sort Σ Cumul s s')
  + (∑ na na' a a' b b' s1 s2,
       (A = tProd na a b) × (B = tProd na' a' b')
       × eq_binder_annot na na'
       × lift_typing typing Σ Γ (j_vass na' a')
       × (Σ ;;; Γ |- a : tSort s1)
       × (Σ ;;; Γ ⊢ a ≤A[Conv] a' : tSort s1)
       × (Σ ;;; Γ ,, vass na a ⊢ b ≤A[Cumul] b' : tSort s2))
  + (∑ i u u' args args',
       (A = mkApps (tInd i u) args) × (B = mkApps (tInd i u') args')
       × (#|args| = #|args'|)
       (* [cd_Ind]'s own data, kept rather than forgotten: it is what ties the
          two spines and the two instances to each other, and [cd_eta_record]
          needs exactly that to move its projection comparisons.  Reading only
          the length here is what left [hProjTypes] with nothing to hold on
          to; see TO_REVIEW.md section 58. *)
       × (∑ mdecl idecl s,
            declared_inductive Σ i mdecl idecl
            × consistent_instance_ext Σ mdecl.(ind_universes) u
            × consistent_instance_ext Σ mdecl.(ind_universes) u'
            × cmp_universe_instance (compare_universe Σ Conv) u u'
            × conv_spine (fun Δ x y C => Σ ;;; Δ ⊢ x ≤A[Conv] y : C) (typing Σ)
                Γ (idecl.(ind_type)@[u]) args args' (tSort s)
            × wf_sort Σ s × wf_sort Σ S × compare_sort Σ Cumul s S
            × (Σ ;;; Γ |- mkApps (tInd i u) args : tSort S)
            × (Σ ;;; Γ |- mkApps (tInd i u') args' : tSort S))).
Proof using wfΣ hSort hConstr hCoFixTy hO3A.
  intro h. depelim h.
  - (* cd_ne: the type index would have to be neutral, and it is a sort *)
    exfalso. eapply whne_tSort_False; eassumption.
  - (* cd_ne_type: both subjects are neutral, which is the second case *)
    do 3 left; right. split; eassumption.
  - (* cd_ne_ind: its conclusion type is an inductive spine, not a sort *)
    exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
  - (* cd_PI: a sort is never of an irrelevant sort *)
    exfalso. eapply sort_not_irrelevant_of_no_sort_at_sProp; eassumption.
  (* [cd_eta_fun] is discharged by [depelim] itself: its conclusion type is a
     product where the goal has a sort. *)
  - (* cd_eta_record: its conclusion type is an inductive spine *)
    exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
  - (* cd_Sort *) do 2 left; right. eexists _, _. split; [reflexivity|].
    split; [reflexivity|]. split; assumption.
  - (* cd_Prod *)
    left; right. eexists _, _, _, _, _, _, _, _.
    split; [reflexivity|]. split; [reflexivity|]. split; [assumption|].
    split; [exact (lift_sorting_forget_univ l0)|].
    split; [exact (unlift_TypUniv l)|]. split; eassumption.
  - (* cd_Ind *) right. eexists _, _, _, _, _.
    split; [reflexivity|]. split; [reflexivity|].
    split; [now eapply conv_spine_length|].
    eexists _, _, _.
    do 9 (split; [eassumption|]). eassumption.
  - (* cd_Construct: a constructor spine is not a type *)
    exfalso. eapply hConstr; eassumption.
  - (* cd_CoFix: a cofixpoint is not a type either.  The rule does not carry a
       typing of its subject, so it is built here out of the premises
       [type_CoFix] asks for and the rule's own re-indexing premise. *)
    exfalso. eapply (hCoFixTy Γ mfix idx S).
    eapply (cd_CoFix_typed hO3A); eassumption.
Qed.


(* ========================================================================== *)
(** * (O4), over the four judgements at once                                  *)
(*                                                                            *)
(*  The neutral layers get the trivial motive: they INFER their type, so       *)
(*  there is nothing there for type conversion to move.                        *)
(* ========================================================================== *)

Lemma conv_type_conv_all Γ pb :
  (forall t u A, Σ ;;; Γ ⊢ t ≤A[pb] u : A ->
     forall B S, Σ ;;; Γ ⊢ A ≤A[Cumul] B : tSort S -> Σ ;;; Γ ⊢ t ≤A[pb] u : B) ×
  (forall t u A, Σ ;;; Γ ⊢ t ≤D[pb] u : A ->
     forall B S, Σ ;;; Γ ⊢ A ≤D[Cumul] B : tSort S -> Σ ;;; Γ ⊢ t ≤D[pb] u : B) ×
  (forall t u A, Σ ;;; Γ ⊢ t ~N[pb] u ▹ A -> unit) ×
  (forall t u A, Σ ;;; Γ ⊢ t ~W[pb] u ▹ A -> unit).
Proof using wfΣ gaps hrel hSort hConstr hCoFixTy hCoFixReindex hConstructReindex hRelUniq
            hO3A hO3D hProjIndices.
  revert Γ pb.
  apply (conv_mutrect cf typing Σ
    (fun Γ pb t u A _ => forall B S,
        Σ ;;; Γ ⊢ A ≤A[Cumul] B : tSort S -> Σ ;;; Γ ⊢ t ≤A[pb] u : B)
    (fun Γ pb t u A _ => forall B S,
        Σ ;;; Γ ⊢ A ≤D[Cumul] B : tSort S -> Σ ;;; Γ ⊢ t ≤D[pb] u : B)
    (fun Γ pb t u A _ => unit)
    (fun Γ pb t u A _ => unit)).

  (* --- cc_red --------------------------------------------------------- *)
  - intros Γ pb t u A A1 t' u' s0 hA rA wA1 rt wt ru wu hd IH B S hT.
    depelim hT.
    match goal with r : red_typed _ _ _ _ (tSort S) _ |- _ =>
      apply red_typed_tSort in r as -> end.
    match goal with
      r2 : red_typed _ _ _ (tSort S) A ?A2, w2 : whnf _ _ ?A2 |- _ =>
      assert (eA : A1 = A2) by exact (red_typed_whnf_unique hrel rA wA1 r2 w2)
    end.
    subst A1.
    eapply cc_red.
    + exact (red_typed_source _ _ _ _ _ _ ltac:(eassumption)).
    + eassumption.
    + eassumption.
    + eapply red_typed_retype; [|exact rt].
      intros z hz. eapply ty_retype; eassumption.
    + exact wt.
    + eapply red_typed_retype; [|exact ru].
      intros z hz. eapply ty_retype; eassumption.
    + exact wu.
    + eapply IH. eassumption.

  (* --- cd_ne ---------------------------------------------------------- *)
  - intros Γ pb t u A M ht hu hneA hnt hnu c IH B S hT.
    assert (hneB : whne Σ Γ B).
    { destruct (conv_whnf_type_shape hT)
        as [[[[e|[hA hB]]|[s [s' [e1 [e2 _]]]]]
             |[na [na' [a [a' [b [b' [s1 [s2 [e1 _]]]]]]]]]]
            |[i [u0 [u1 [args [args' [e1 _]]]]]]].
      - now subst B.
      - exact hB.
      - exfalso. subst A. eapply whne_tSort_False; eassumption.
      - exfalso. subst A. eapply whne_tProd_False; eassumption.
      - exfalso. subst A. eapply whne_tInd_False; eassumption. }
    eapply cd_ne;
      [exact (ty_retype ht hT)|exact (ty_retype hu hT)|exact hneB
      |exact hnt|exact hnu|exact c].

  (* --- cd_ne_type ----------------------------------------------------- *)
  - intros Γ pb t u s M ht hu hnt hnu c IH B S hT.
    destruct (conv_whnf_type_shape hT)
      as [[[[e|[hA _]]|[s3 [s' [e1 [e2 _]]]]]
           |[na [na' [a [a' [b [b' [s1 [s2 [e1 _]]]]]]]]]]
          |[i [u0 [u1 [args [args' [e1 _]]]]]]].
    + subst B. eapply cd_ne_type; eassumption.
    + exfalso. eapply whne_tSort_False; eassumption.
    + subst B. eapply cd_ne_type;
        [exact (ty_retype ht hT)|exact (ty_retype hu hT)|exact hnt|exact hnu|exact c].
    + discriminate e1.
    + exfalso. symmetry in e1. now apply mkApps_tSort_inv in e1 as [_ [=]].

  (* --- cd_ne_ind ------------------------------------------------------ *)
  - intros Γ pb t u i univ args M ht hu hnt hnu c IH B S hT.
    destruct (conv_whnf_type_shape hT)
      as [[[[e|[hA _]]|[s3 [s' [e1 _]]]]
           |[na [na' [a [a' [b [b' [s1 [s2 [e1 _]]]]]]]]]]
          |[i0 [u0 [u1 [args0 [args' [e1 [e2 _]]]]]]]].
    + subst B. eapply cd_ne_ind; eassumption.
    + exfalso. eapply whne_tInd_False; eassumption.
    + exfalso. now apply mkApps_tSort_inv in e1 as [_ [=]].
    + exfalso. now apply mkApps_tProd_inv in e1 as [_ [=]].
    + destruct (mkApps_eq_inj (eq_sym e1) eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst args0. subst B. eapply cd_ne_ind;
        [exact (ty_retype ht hT)|exact (ty_retype hu hT)|exact hnt|exact hnu|exact c].

  (* --- cd_PI ---------------------------------------------------------- *)
  - intros Γ pb t u A ht hu hi B S hT.
    eapply cd_PI;
      [exact (ty_retype ht hT)|exact (ty_retype hu hT)|exact (irrel_retype hi hT)].

  (* --- cd_eta_fun ----------------------------------------------------- *)
  - intros Γ pb na t u A B0 hj ht hu wt wu c IH B S hT.
    destruct (conv_whnf_type_shape hT)
      as [[[[e|[hA _]]|[s3 [s' [e1 _]]]]
           |[na1 [na' [a [a' [b [b' [s1 [s2 [e1 [e2 [ea [hj' [hty [cd cb]]]]]]]]]]]]]]]
          |[i0 [u0 [u1 [args0 [args' [e1 _]]]]]]].
    + subst B. eapply cd_eta_fun; eassumption.
    + exfalso. eapply whne_tProd_False; eassumption.
    + discriminate e1.
    + noconf e1. subst B.
      eapply cd_eta_fun.
      * exact hj'.
      * exact (ty_retype ht hT).
      * exact (ty_retype hu hT).
      * exact wt.
      * exact wu.
      * eapply conv_ctx_vass.
        -- exact (typing_wf_local hty).
        -- exact ea.
        -- exact hj'.
        -- exact hty.
        -- apply cumul_Sym. exact (hO3A _ _ _ _ _ cd).
        -- eapply IH. exact cb.
    + exfalso. symmetry in e1. now apply mkApps_tProd_inv in e1 as [_ [=]].

  (* --- cd_eta_record -------------------------------------------------- *)
  - intros Γ pb t u p mdecl idecl cdecl pdecl univ args hd ind nargs hlen
      ht hu wt wu a IHa B S hT.
    destruct (conv_whnf_type_shape hT)
      as [[[[e|[hA _]]|[s3 [s' [e1 _]]]]
           |[na1 [na' [a0 [a' [b [b' [s1 [s2 [e1 _]]]]]]]]]]
          |[i0 [u0 [u1 [args0 [args' [e1 [e2 [elen hind]]]]]]]]].
    + subst B. eapply cd_eta_record; eassumption.
    + exfalso. eapply whne_tInd_False; eassumption.
    + exfalso. now apply mkApps_tSort_inv in e1 as [_ [=]].
    + exfalso. now apply mkApps_tProd_inv in e1 as [_ [=]].
    + destruct (mkApps_eq_inj (eq_sym e1) eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst args0. subst B.
      destruct hind as (mdecl1 & idecl1 & sind & hdi & hc0 & hc1 & hcmp & hal
                        & wsind & wS1 & cS1 & hty0 & hty1).
      (* the inductive [cd_Ind] declares is the one the projection declares *)
      assert (hdp : declared_inductive Σ ind mdecl idecl) by exact hd.p1.p1.
      assert (eids : mdecl1 = mdecl /\ idecl1 = idecl).
      { pose proof (hdig := hdi).
        unshelve eapply declared_inductive_to_gen in hdp; tea.
        unshelve eapply declared_inductive_to_gen in hdig; tea.
        exact (declared_inductive_inj hdp hdig). }
      destruct eids as [em ei]. subst mdecl1 idecl1.
      eapply cd_eta_record; [exact hd| | | | | |].
      * unfold nargs in hlen |- *. congruence.
      * exact (ty_retype ht hT).
      * exact (ty_retype hu hT).
      * exact wt.
      * exact wu.
      (* The case closed from ITS OWN induction hypothesis, by
         [alli_proj_types_move] of Conversion/PCUICSubstAudit.v: [IHa] moves
         each projection comparison along a comparison of the two type
         indices, and [hProjIndices] supplies that comparison from the data
         [cd_Ind] carries.  The refuted [hProjTypes] used to be applied to the
         raw premise [a] here, with [IHa] dropped. *)
      * eapply alli_proj_types_move;
          [eapply Alli_all_impl; [exact IHa|]; intros n x r X; exact X|].
        exact (hProjIndices Γ _ mdecl idecl univ u1 args args' sind S t
                 hdi hc0 hc1 hcmp hal hty0 hty1 ht).

  (* --- cd_Sort -------------------------------------------------------- *)
  - intros Γ pb s s' S0 wfΓ ws ws' wS cs cS B S hT.
    destruct (conv_whnf_type_shape hT)
      as [[[[e|[hA _]]|[s3 [s4 [e1 [e2 [wf4 c4]]]]]]
           |[na1 [na' [a0 [a' [b [b' [s1 [s2 [e1 _]]]]]]]]]]
          |[i0 [u0 [u1 [args0 [args' [e1 _]]]]]]].
    + subst B. eapply cd_Sort; eassumption.
    + exfalso. eapply whne_tSort_False; eassumption.
    + noconf e1. subst B. eapply cd_Sort; try eassumption.
      etransitivity; eassumption.
    + discriminate e1.
    + exfalso. symmetry in e1. now apply mkApps_tSort_inv in e1 as [_ [=]].

  (* --- cd_Prod -------------------------------------------------------- *)
  - intros Γ pb na na' a a' b b' s1 s2 S0 hna hj hj' wP wS cS ca IHa cb IHb B S hT.
    destruct (conv_whnf_type_shape hT)
      as [[[[e|[hA _]]|[s3 [s4 [e1 [e2 [wf4 c4]]]]]]
           |[na1 [na2 [a0 [a2 [b0 [b2 [s5 [s6 [e1 _]]]]]]]]]]
          |[i0 [u0 [u1 [args0 [args' [e1 _]]]]]]].
    + subst B. eapply cd_Prod; eassumption.
    + exfalso. eapply whne_tSort_False; eassumption.
    + noconf e1. subst B. eapply cd_Prod; try eassumption.
      etransitivity; eassumption.
    + discriminate e1.
    + exfalso. symmetry in e1. now apply mkApps_tSort_inv in e1 as [_ [=]].

  (* --- cd_Ind --------------------------------------------------------- *)
  - intros Γ pb i u u' s S0 args args' mdecl idecl wfΓ hdecl hc hc' hu sp IHsp
      ws wS0 cS0 ht ht' B S hT.
    destruct (conv_whnf_type_shape hT)
      as [[[[e|[hA _]]|[s3 [s4 [e1 [e2 [wf4 c4]]]]]]
           |[na1 [na2 [a0 [a2 [b0 [b2 [s5 [s6 [e1 _]]]]]]]]]]
          |[i0 [u0 [u1 [args0 [args'0 [e1 _]]]]]]].
    + subst B. eapply cd_Ind with (s := s); eassumption.
    + exfalso. eapply whne_tSort_False; eassumption.
    + (* the universe bound composes, exactly as at [cd_Sort] and [cd_Prod] *)
      noconf e1. subst B. eapply cd_Ind with (s := s).
      * exact wfΓ.
      * exact hdecl.
      * exact hc.
      * exact hc'.
      * exact hu.
      * exact sp.
      * exact ws.
      * exact wf4.
      * etransitivity; eassumption.
      * exact (ty_retype ht hT).
      * exact (ty_retype ht' hT).
    + discriminate e1.
    + exfalso. symmetry in e1. now apply mkApps_tSort_inv in e1 as [_ [=]].

  (* --- cd_Construct.  As at [cd_CoFix] below, the one premise that has to
         move is the re-indexing, and moving it is [hConstructReindex]. ---- *)
  - intros Γ pb i k u u' A T s args args' mdecl idecl cdecl wfΓ hdecl hc hc' hu
      sp IHsp hA hre IHre ht ht' B S hT.
    eapply cd_Construct with (T := T) (s := S).
    + exact wfΓ.
    + exact hdecl.
    + exact hc.
    + exact hc'.
    + exact hu.
    + exact sp.
    + exact (conv_whnf_type_typed hT).2.
    + exact (hConstructReindex Γ T A B s S hA hre hT).
    + exact (ty_retype ht hT).
    + exact (ty_retype ht' hT).

  (* --- cd_CoFix ------------------------------------------------------- *)
  (* The one premise that has to move is the re-indexing, and moving it is
     [hCoFixReindex]; everything else the rule asks for is at [Γ] and is
     untouched by a change of the conclusion type. *)
  - intros Γ pb mfix mfix' idx decl A s0 hnth wfΓ hg hg' ht hb ht' hb' hwf hwf'
      hcm IHcm hAs hre IHre B S hT.
    eapply cd_CoFix.
    + exact hnth.
    + exact wfΓ.
    + exact hg.
    + exact hg'.
    + exact ht.
    + exact hb.
    + exact ht'.
    + exact hb'.
    + exact hwf.
    + exact hwf'.
    + exact hcm.
    + exact (conv_whnf_type_typed hT).2.
    + exact (hCoFixReindex Γ mfix idx decl A B s0 S hnth hwf hAs hre hT).

  (* --- the four neutral layers, and [cnw_red] ------------------------- *)
  - intros. exact tt.
  - intros. exact tt.
  - intros. exact tt.
  - intros. exact tt.
  - intros. exact tt.
  - intros. exact tt.
  - intros. exact tt.
  - intros. exact tt.
Qed.

(** (O4) at the statement type of [PCUICAlgoConv.AlgoTypeConversionStatement],
    for this [Σ]. *)
Theorem conv_type_conv {Γ pb t u A B s} :
  Σ ;;; Γ ⊢ t ≤A[pb] u : A ->
  Σ ;;; Γ |- B : tSort s ->
  Σ ;;; Γ ⊢ A ≤A[Cumul] B : tSort s ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : B.
Proof using wfΣ gaps hrel hSort hConstr hCoFixTy hCoFixReindex hConstructReindex hRelUniq
            hO3A hO3D hProjIndices.
  intros d _ hT. exact ((conv_type_conv_all Γ pb).1 t u A d B s hT).
Qed.

End TypeConversion.

(* ========================================================================== *)
(** * (O4) at the type of [PCUICAlgoConv.AlgoTypeConversionStatement]          *)
(*                                                                            *)
(*  The section's hypotheses, taken uniformly in [Σ].  Nothing here is new:    *)
(*  the first is the relevance exclusivity Conversion/PCUICNormal.v already    *)
(*  isolates, the second and third are the two "this shape is not a type"      *)
(*  facts, the fourth is uniqueness of the relevance of a term's sort, the     *)
(*  fifth and sixth are (O3) at its two checking layers, and the last is the   *)
(*  index comparison the [cd_eta_record] case is left with once it is closed   *)
(*  from its own induction hypothesis.  [gaps] is the eight obligations        *)
(*  [PCUICCumulTyping.cumulSpec0_typing] rests on, taken uniformly in [Σ] in   *)
(*  the same way.                                                             *)
(* ========================================================================== *)

Theorem algo_type_conversion {cf : checker_flags}
  (hrel : forall Σ : global_env_ext, wf Σ -> relevance_exclusive Σ)
  (gaps : forall Σ : global_env_ext, wf Σ -> cumul_typing_gaps Σ)
  (hSort : forall Σ : global_env_ext, wf Σ -> @no_sort_at_sProp cf Σ)
  (hConstr : forall (Σ : global_env_ext) Γ i k u args S, wf Σ ->
      Σ ;;; Γ |- mkApps (tConstruct i k u) args : tSort S -> False)
  (hCoFixTy : forall (Σ : global_env_ext) Γ mfix idx S, wf Σ ->
      Σ ;;; Γ |- tCoFix mfix idx : tSort S -> False)
  (hCoFixReindex : forall (Σ : global_env_ext) Γ mfix idx decl A B s S, wf Σ ->
      nth_error mfix idx = Some decl ->
      wf_cofixpoint Σ mfix ->
      Σ ;;; Γ |- A : tSort s ->
      Σ ;;; Γ ⊢ decl.(dtype) ≤A[Cumul] A : tSort s ->
      Σ ;;; Γ ⊢ A ≤D[Cumul] B : tSort S ->
      Σ ;;; Γ ⊢ decl.(dtype) ≤A[Cumul] B : tSort S)
  (hRelUniq : forall (Σ : global_env_ext) Γ A s s', wf Σ ->
      Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ |- A : tSort s' ->
      isSortRel s Irrelevant -> isSortRel s' Irrelevant)
  (hO3A : forall (Σ : global_env_ext) Γ pb t u A, wf Σ ->
      Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A)
  (hO3D : forall (Σ : global_env_ext) Γ pb t u A, wf Σ ->
      Σ ;;; Γ ⊢ t ≤D[pb] u : A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A)
  (hConstructReindex : forall (Σ : global_env_ext) Γ T A B s S, wf Σ ->
      Σ ;;; Γ |- A : tSort s ->
      Σ ;;; Γ ⊢ T ≤A[Cumul] A : tSort s ->
      Σ ;;; Γ ⊢ A ≤D[Cumul] B : tSort S ->
      Σ ;;; Γ ⊢ T ≤A[Cumul] B : tSort S)
  (hProjIndices : forall (Σ : global_env_ext) Γ (i : inductive) mdecl idecl
      univ univ' args args' s S t, wf Σ ->
      declared_inductive Σ i mdecl idecl ->
      consistent_instance_ext Σ mdecl.(ind_universes) univ ->
      consistent_instance_ext Σ mdecl.(ind_universes) univ' ->
      cmp_universe_instance (compare_universe Σ Conv) univ univ' ->
      conv_spine (fun Δ x y C => Σ ;;; Δ ⊢ x ≤A[Conv] y : C) (typing Σ)
        Γ (idecl.(ind_type)@[univ]) args args' (tSort s) ->
      Σ ;;; Γ |- mkApps (tInd i univ) args : tSort S ->
      Σ ;;; Γ |- mkApps (tInd i univ') args' : tSort S ->
      Σ ;;; Γ |- t : mkApps (tInd i univ) args ->
      Alli (fun _ pd => ∑ S',
              Σ ;;; Γ ⊢ subst0 (t :: List.rev args) pd.(proj_type)@[univ]
                   ≤A[Cumul] subst0 (t :: List.rev args') pd.(proj_type)@[univ']
                   : tSort S')
           0 idecl.(ind_projs)) :
  @AlgoTypeConversionStatement cf.
Proof.
  intros Σ Γ pb t u A B s wfΣ d hB hT.
  exact (@conv_type_conv cf Σ wfΣ (hrel Σ wfΣ) (gaps Σ wfΣ) (hSort Σ wfΣ)
           (fun Γ' i k u' args S' => hConstr Σ Γ' i k u' args S' wfΣ)
           (fun Γ' A' s1 s2 => hRelUniq Σ Γ' A' s1 s2 wfΣ)
           (fun Γ' mfix idx S' => hCoFixTy Σ Γ' mfix idx S' wfΣ)
           (fun Γ' pb' t' u' A' => hO3A Σ Γ' pb' t' u' A' wfΣ)
           (fun Γ' pb' t' u' A' => hO3D Σ Γ' pb' t' u' A' wfΣ)
           (fun Γ' T' A' B' s1 S' => hConstructReindex Σ Γ' T' A' B' s1 S' wfΣ)
           (fun Γ' mfix idx decl A' B' s1 S' =>
              hCoFixReindex Σ Γ' mfix idx decl A' B' s1 S' wfΣ)
           (fun Γ' i mdecl idecl univ univ' args args' s1 S' t' =>
              hProjIndices Σ Γ' i mdecl idecl univ univ' args args' s1 S' t'
                wfΣ)
           Γ pb t u A B s d hB hT).
Qed.

