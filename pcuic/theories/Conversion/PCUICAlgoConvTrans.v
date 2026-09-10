(* Distributed under the terms of the MIT license. *)
(** * Transitivity of the algorithmic conversion at the whnf layer.

    [ConvWhnfTransStatement] of Conversion/PCUICAlgoConvComplete.v.  Section 4
    of that file reduces transitivity of the whole checking layer to this one
    statement: [cc_red] is the only rule of the checking layer, so two
    composable derivations reduce the SAME type and the SAME middle term to
    weak head normal form, and [whnf_unique] makes those normal forms equal.
    No confluence and no normalisation enter the argument; see TO_REVIEW.md
    section 63.

    ** The shape of the proof

    One mutual induction over [conv_mutrect], on the LEFT derivation, casing
    on the right one.  The same shape as (O4) in
    Conversion/PCUICAlgoConvType.v and (O5) in Conversion/PCUICAlgoConvSym.v,
    and it has to run over all four judgements at once because [cd_ne],
    [cd_ne_type] and [cd_ne_ind] bottom out in the neutral layer.

    The motive at the two NEUTRAL layers is worth stating explicitly: the
    composite infers the LEFT derivation's type, unchanged.  That is what
    makes [cn_Rel], [cn_Const], [cn_Proj] and [cnw_red] go through with no
    residue at all, since each of them reads its inferred type off the left
    subject alone: [cn_Proj] infers [subst0 (c :: List.rev args) ...] where
    [c] is the LEFT scrutinee, [cn_Case] infers [mkApps ptm (indices ++ [c])]
    off the LEFT predicate, and the induction hypothesis at the head delivers
    exactly those.  An existential motive would not do: [cn_App] needs the
    composite head comparison to infer a PRODUCT before it can rebuild.

    ** What dispatches the eleven [conv_whnf] rules against each other

    Two things, and not the type index alone.  The type index kills most
    pairs: at a sort only [cd_Sort], [cd_Prod], [cd_Ind] and [cd_ne_type]
    apply, at a product only [cd_eta_fun], at an applied inductive only
    [cd_ne_ind] and [cd_eta_record].  The MIDDLE TERM kills the rest: it is
    the right subject of the left derivation and the left subject of the right
    one, and [cd_ne], [cd_ne_type] and [cd_ne_ind] demand that it be neutral
    while [cd_Sort], [cd_Prod], [cd_Ind] and [cd_Construct] make it a sort, a
    product, an inductive spine and a constructor spine respectively.  A
    neutral is none of those ([whne_not_whnf_former]), so those pairs collapse.
    [cd_Construct] is the one rule the type index does NOT dispatch, since it
    concludes at whatever type its premises give it; see below.

    [cd_PI] is the one rule left that applies at any type and to any subject,
    and it collapses on its own: if either side is [cd_PI] the answer is
    [cd_PI], both endpoints being typed at the same irrelevant type.  There
    used to be a second such rule, [cd_Refl], answered by the other side; it
    was removed for destroying syntax-directedness, so that pair of cases is
    gone and this proof is shorter by one rule against everything.

    ** The overlap [cd_Construct] creates

    [cd_Construct] concludes at an ARBITRARY type index, read off its two
    typing premises, and NOT at an applied inductive, which is what its own
    comment in PCUICAlgoConv.v says it is for.  That is not a defect that can
    be repaired by restricting the index: a PARTIALLY applied constructor is a
    weak head normal form of PRODUCT type, so "the type index of [cd_Construct]
    is an applied inductive" is refutable outright, and TO_REVIEW.md section 64
    decides that partially applied spines are reached through [cd_eta_fun]
    rather than by changing the rule.  The price is paid here: [cd_Construct]
    overlaps [cd_eta_fun] at a product type and [cd_eta_record] at a record
    type, in both orders, and those four pairs are what [hConstructMid] below
    covers.

    Nothing in this file is [admit]ted.  What is not proved is a named
    hypothesis of the section, each one tied to the data of the rule pair it
    serves. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICEquality
     PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICClosedTyp
     PCUICWfUniverses PCUICCumulTyping PCUICNormal PCUICSortRelevance
     PCUICGlobalEnv PCUICAlgoConv PCUICAlgoConvProps PCUICAlgoConvCtx
     PCUICAlgoConvComplete.

Set Default Goal Selector "!".
Local Open Scope type_scope.

(* ========================================================================== *)
(** * List combinators the induction needs                                    *)
(*                                                                            *)
(*  [conv_mutrect] hands a nested [All3] or [Alli] premise its induction       *)
(*  hypotheses as a parametricity lifting; [All3_all_impl] and [Alli_all_impl] *)
(*  of PCUICAlgoConv.v turn that into a plain structure, and these two chain   *)
(*  it against the right derivation's own structure.                           *)
(* ========================================================================== *)

Lemma All3_chain {Q R : term -> term -> term -> Type} {l1 l2 typs} :
  All3 (fun x y t => forall z, Q y z t -> R x z t) l1 l2 typs ->
  forall l3, All3 Q l2 l3 typs -> All3 R l1 l3 typs.
Proof.
  induction 1; intros l3 h2; depelim h2; constructor; auto.
Qed.

Lemma All2_chain {A B C} {Q : B -> C -> Type} {R : A -> C -> Type} {l1 l2} :
  All2 (fun x y => forall z, Q y z -> R x z) l1 l2 ->
  forall l3, All2 Q l2 l3 -> All2 R l1 l3.
Proof.
  induction 1; intros l3 h2; depelim h2; constructor; auto.
Qed.

Lemma Alli_chain {A} {Q R : nat -> A -> Type} {n l} :
  Alli (fun i x => Q i x -> R i x) n l -> Alli Q n l -> Alli R n l.
Proof.
  induction 1; intro h; depelim h; constructor; auto.
Qed.

Section Transitivity.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
        {hrel : relevance_exclusive Σ}.

(** The obligations [PCUICCumulTyping.cumulSpec0_typing] rests on.  NOT new:
    (O4) takes the same record, and it is what turns a whnf-layer comparison
    into typings of its two sides. *)
Context (gaps : cumul_typing_gaps Σ).

(** (O3) at the whnf layer, a projection of [algo_impl_spec_all].  Same input
    as (O4)'s [hO3D], and used for the same thing. *)
Context (hO3D : forall Γ pb t u A,
            Σ ;;; Γ ⊢ t ≤D[pb] u : A -> Σ ;;; Γ ⊢ t ≤S[pb] u : A).


(* ========================================================================== *)
(** * The residues, each tied to the rule pair it serves                      *)
(*                                                                            *)
(*  Every hypothesis below quantifies only over data that occurs in one of     *)
(*  its premises.  The pattern TO_REVIEW.md sections 47, 56 and 58 record,     *)
(*  a variable universally quantified but occurring in the conclusion alone,   *)
(*  does not occur here, and each comment says which refutation was tried.     *)
(* ========================================================================== *)

(** [cd_Prod] against [cd_Prod].  The two derivations agree on the type index
    [tSort S] and on the middle product, and nothing else: the left one takes
    its domain comparison at [tSort s1] and its codomain comparison in
    [Γ ,, vass na a] at [tSort s2], the right one at its own [tSort s1'] and
    in [Γ ,, vass na' a'] at [tSort s2'].  Composing them therefore needs
    (O12), [ContextConversionStatement] of PCUICAlgoConv.v, to move the right
    codomain comparison to the left binder, and a re-indexing of both
    comparisons at the left derivation's sorts.

    That re-indexing is NOT the general principle "a comparison can be taken
    at any type index", which is REFUTABLE: with [pb = Cumul],
    [tSort Type0 ≤A[Cumul] tSort Type1 : tSort Type2] holds by [cd_Sort],
    whose bound is [Sort.super Type1 ≤ Type2], while the same comparison at
    [tSort Type1] would need [Sort.super Type1 ≤ Type1], and no other rule
    produces it ([cd_PI] needs [tSort Type1] irrelevant, [cd_ne_type] needs
    [tSort Type0] neutral; the removed [cd_Refl] would have needed the two
    sorts equal).  What is
    true, and what this hypothesis asserts, is the re-indexing along the sorts
    the OTHER derivation's own premises make the middle product's domain and
    codomain inhabit; that is why the statement is over the two derivations
    rather than over one comparison and a free sort. *)
Context (hProdTrans : forall Γ pb na na' na'' a a' a'' b b' b'' S,
            Σ ;;; Γ ⊢ tProd na a b ≤D[pb] tProd na' a' b' : tSort S ->
            Σ ;;; Γ ⊢ tProd na' a' b' ≤D[pb] tProd na'' a'' b'' : tSort S ->
            Σ ;;; Γ ⊢ tProd na a b ≤D[pb] tProd na'' a'' b'' : tSort S).

(** [cd_Ind] against [cd_Ind], and [cd_Construct] against [cd_Construct].

    This is the successor of [hArgsAlign], and the change is worth recording.
    [hArgsAlign] said that the second derivation's [All3] of argument
    comparisons could be re-read at the FIRST's list of argument types, and it
    had to be assumed because those two lists, [typs] and [typs'], were free:
    no premise of either rule tied them to the inductive's telescope.  The
    spine is now a [conv_spine] walking the head's own type, so there is no
    free list left to align, and the question the two statements below ask is
    a different and sharper one: the two spines are read against
    [idecl.(ind_type)@[u]] and [idecl.(ind_type)@[u']], and the second one
    substitutes [args'] where the first substitutes [args], so their
    intermediate domains differ by exactly the conversions the two derivations
    themselves establish.  Re-reading the second at the first's types is
    therefore stability of [conv_spine] under conversion of the type it walks,
    which is (O4) for the spine plus injectivity of [tProd]; neither is
    available here, since Conversion/PCUICAlgoConvType.v depends on this file
    through Conversion/PCUICAlgoConvComplete.v.

    So [hArgsAlign] did NOT become provable.  It became better tied, and its
    successors say what is actually missing instead of hiding it behind a free
    list of types.

    Both take the per-argument induction hypotheses as DATA, in the
    [conv_spine_all] shape the induction produces, so neither assumes
    transitivity of the argument comparisons: those compose by themselves.

    Refutation tried, the pattern being a variable quantified universally and
    occurring only in the conclusion.  There is none: every variable of either
    statement occurs in a premise, and the conclusion is at the FIRST spine's
    end type rather than at a fresh one, which is the whole content.  The
    earlier refutation attempt recorded for [hArgsAlign], a [Cumul] mismatch
    of two sort indices, still does not apply, for the same reason: every
    comparison here is at [Conv], both rules comparing their instances and
    their arguments at [Conv] because inductive cumulativity is ruled out
    (TO_REVIEW.md section 50). *)
Context (hIndSpineTrans : forall Γ (i : inductive) mdecl idecl u u' u''
            args args' args'' s s'
            (sp : conv_spine (fun Δ x y C => Σ ;;; Δ ⊢ x ≤A[Conv] y : C)
                    (typing Σ) Γ (idecl.(ind_type)@[u]) args args' (tSort s)),
            declared_inductive Σ i mdecl idecl ->
            cmp_universe_instance (compare_universe Σ Conv) u u' ->
            cmp_universe_instance (compare_universe Σ Conv) u' u'' ->
            conv_spine_all _
              (fun Δ x y C (_ : Σ ;;; Δ ⊢ x ≤A[Conv] y : C) => forall z,
                 Σ ;;; Δ ⊢ y ≤A[Conv] z : C -> Σ ;;; Δ ⊢ x ≤A[Conv] z : C)
              (typing Σ) (fun _ _ _ _ => unit)
              Γ (idecl.(ind_type)@[u]) args args' (tSort s) sp ->
            conv_spine (fun Δ x y C => Σ ;;; Δ ⊢ x ≤A[Conv] y : C) (typing Σ)
              Γ (idecl.(ind_type)@[u']) args' args'' (tSort s') ->
            conv_spine (fun Δ x y C => Σ ;;; Δ ⊢ x ≤A[Conv] y : C) (typing Σ)
              Γ (idecl.(ind_type)@[u]) args args'' (tSort s)).

Context (hCtorSpineTrans : forall Γ (i : inductive) k mdecl idecl cdecl
            u u' u'' args args' args'' T T'
            (sp : conv_spine (fun Δ x y C => Σ ;;; Δ ⊢ x ≤A[Conv] y : C)
                    (typing Σ) Γ (type_of_constructor mdecl cdecl (i, k) u)
                    args args' T),
            declared_constructor Σ (i, k) mdecl idecl cdecl ->
            cmp_universe_instance (compare_universe Σ Conv) u u' ->
            cmp_universe_instance (compare_universe Σ Conv) u' u'' ->
            conv_spine_all _
              (fun Δ x y C (_ : Σ ;;; Δ ⊢ x ≤A[Conv] y : C) => forall z,
                 Σ ;;; Δ ⊢ y ≤A[Conv] z : C -> Σ ;;; Δ ⊢ x ≤A[Conv] z : C)
              (typing Σ) (fun _ _ _ _ => unit)
              Γ (type_of_constructor mdecl cdecl (i, k) u) args args' T sp ->
            conv_spine (fun Δ x y C => Σ ;;; Δ ⊢ x ≤A[Conv] y : C) (typing Σ)
              Γ (type_of_constructor mdecl cdecl (i, k) u') args' args'' T' ->
            conv_spine (fun Δ x y C => Σ ;;; Δ ⊢ x ≤A[Conv] y : C) (typing Σ)
              Γ (type_of_constructor mdecl cdecl (i, k) u) args args'' T).

(** The four pairs [cd_Construct]'s unrestricted type index creates:
    [cd_eta_fun] against [cd_Construct] and [cd_eta_record] against
    [cd_Construct], in both orders.  In all four the MIDDLE term is a
    constructor spine, at a product type or at a record type, and the
    composite has to be built by the eta rule, whose premises the constructor
    rule does not carry: at a product it needs the two eta expansions
    compared, at a record it needs the projections compared.

    This is transitivity restricted to a constructor spine in the middle.  It
    does NOT entail the theorem, which needs every other pair as well, and it
    is not assumed anywhere else in this file.  The alternative repair,
    restricting [cd_Construct]'s type index to an applied inductive, is
    REFUTED: a partially applied constructor such as [@cons nat] is a weak
    head normal form of product type, so [cd_Construct] at a [tProd] index has
    both its typing premises and the restricted rule would lose those
    comparisons.  TO_REVIEW.md section 64 decides that partially applied
    spines are reached through [cd_eta_fun] instead, which is exactly why this
    overlap exists. *)
Context (hConstructMid : forall Γ pb t v A i k univ args,
            Σ ;;; Γ ⊢ t ≤D[pb] mkApps (tConstruct i k univ) args : A ->
            Σ ;;; Γ ⊢ mkApps (tConstruct i k univ) args ≤D[pb] v : A ->
            Σ ;;; Γ ⊢ t ≤D[pb] v : A).

(** The same four pairs for [cd_CoFix], and for the same reason: that rule too
    concludes at an ARBITRARY type index, read off its two re-indexing
    premises, so it overlaps [cd_eta_fun] at a product type and
    [cd_eta_record] at a record type, in both orders.  The middle term is a
    bare cofixpoint, and the composite has to be built by the eta rule, whose
    premises [cd_CoFix] does not carry.

    Restricting the index is not an option here either, and less so than at
    [cd_Construct]: [cumul_CoFix] in the specification concludes at
    [dtype decl], which is an arbitrary type, and pinning the algorithmic rule
    to it is what refutes (O4); see the design note at [cd_CoFix].

    This is transitivity restricted to a bare cofixpoint in the middle.  It
    does NOT entail the theorem, and it is not assumed anywhere else in this
    file.  [cd_CoFix] against [cd_CoFix] does NOT use it: that pair composes
    by [cumul_mfixpoint_compose] and the LEFT rule's own re-indexing premise,
    with no residue.

    Refutation attempted: every variable occurs in a premise, and the middle
    term is pinned to a [tCoFix], so this is not transitivity in disguise. *)
Context (hCoFixMid : forall Γ pb t v A mfix idx,
            Σ ;;; Γ ⊢ t ≤D[pb] tCoFix mfix idx : A ->
            Σ ;;; Γ ⊢ tCoFix mfix idx ≤D[pb] v : A ->
            Σ ;;; Γ ⊢ t ≤D[pb] v : A).

(** [cd_eta_record] on the LEFT, against anything.  Its [Alli] premise
    compares the projections of [t] and [u] at the type index
    [subst0 (t :: List.rev args) ...], which mentions the LEFT term, so the
    induction hypotheses it carries can only consume a comparison of the
    projections of [u] with those of [v] AT THAT SAME INDEX.  This hypothesis
    supplies it, from the two derivations and the typing of [t].

    Two things it is not.  It is not the refuted [hProjTypes] of TO_REVIEW.md
    sections 51 and 58: the projection body is not free here, it is tied to
    the environment by [declared_projection], so the de Bruijn index reading
    past the head of the substitution that killed that statement does not
    exist ([on_projection] places the body in the projection context).  And it
    is not transitivity: it asserts nothing about [t], whose projections are
    then related to [v]'s by the rule's own induction hypotheses. *)
Context (hEtaProjsMove : forall Γ pb t u v p mdecl idecl cdecl pdecl univ args,
            declared_projection Σ p mdecl idecl cdecl pdecl ->
            #|args| = ind_npars mdecl ->
            Σ ;;; Γ |- t : mkApps (tInd (proj_ind p) univ) args ->
            Σ ;;; Γ ⊢ t ≤D[pb] u : mkApps (tInd (proj_ind p) univ) args ->
            Σ ;;; Γ ⊢ u ≤D[pb] v : mkApps (tInd (proj_ind p) univ) args ->
            Alli (fun n pd =>
                    Σ ;;; Γ ⊢ tProj (mkProjection (proj_ind p) (ind_npars mdecl) n) u
                         ≤A[Conv] tProj (mkProjection (proj_ind p) (ind_npars mdecl) n) v
                         : subst0 (t :: List.rev args) (proj_type pd)@[univ])
                 0 (ind_projs idecl)).

(** [cd_ne_ind] against [cd_eta_record]: two neutrals compared at a record
    type, then an eta expansion.  The composite can only be [cd_eta_record],
    since [v] need not be neutral, so it needs the projections of [t] compared
    with those of [v]; and the LEFT derivation's only premise is the neutral
    comparison [t ~W u], whose induction hypothesis lives at the neutral layer
    and says nothing about projections.  So there is no induction hypothesis
    to discard here, which is what separates this from the [hCaseSym] mistake
    of TO_REVIEW.md sections 56 and 58.

    The refutation tried is a scoping one, as at [hEtaProjsMove]: choose a
    projection body reading past the head of the substitution.  It does not
    apply, for the same reason, [declared_projection] being a premise. *)
Context (hNeEtaRecord : forall Γ pb t u v i univ args M,
            whne Σ Γ t -> whne Σ Γ u ->
            Σ ;;; Γ ⊢ t ~W[Conv] u ▹ M ->
            Σ ;;; Γ |- t : mkApps (tInd i univ) args ->
            Σ ;;; Γ |- u : mkApps (tInd i univ) args ->
            Σ ;;; Γ ⊢ u ≤D[pb] v : mkApps (tInd i univ) args ->
            Σ ;;; Γ ⊢ t ≤D[pb] v : mkApps (tInd i univ) args).

(** [cn_App] against [cn_App].  The induction hypothesis at the head delivers
    the composite head comparison at the LEFT product [tProd na A B], so the
    rule can be rebuilt as soon as the right derivation's argument comparison,
    which is taken at ITS domain [A1], is read at [A].  Both products are
    inferred types of the same middle head [t'], which is what ties [A] to
    [A1]: PCUIC's subtyping is INVARIANT in the domain of a product, so two
    types of one neutral that are both products have convertible domains, and
    that is (O14), [NeTypeEqStatement] of PCUICAlgoConv.v, in the form this
    rule meets it.

    The refutation tried is the [Cumul] one recorded at [hProdTrans]: it does
    not apply, both comparisons being at [Conv] ([cn_App] compares its
    arguments at [Conv] and nothing else), and the free-variable pattern of
    TO_REVIEW.md section 58 does not occur, [A] and [A1] both being pinned by
    the two head premises. *)
Context (hAppArg : forall Γ t t' t'' a' a'' na A B na1 A1 B1,
            Σ ;;; Γ ⊢ t ~W[Conv] t' ▹ tProd na A B ->
            Σ ;;; Γ ⊢ t' ~W[Conv] t'' ▹ tProd na1 A1 B1 ->
            Σ ;;; Γ ⊢ a' ≤A[Conv] a'' : A1 ->
            Σ ;;; Γ ⊢ a' ≤A[Conv] a'' : A).

(** [cn_Case] against [cn_Case].  The rule carries seven typing premises at
    two predicates, a [cumul_predicate], a [cumul_branches] and TWO scrutinee
    comparisons, the forward one and the mirror one that TO_REVIEW.md section
    58 added.  Composing two of them needs the predicate's return comparison
    moved between [Γ ,,, inst_case_predicate_context p] and the primed
    context, each branch body moved between its two branch contexts, and the
    mirror scrutinee premise rebuilt in the composite orientation, which is
    the one direction the induction hypotheses do not run in: the left
    derivation's mirror premise composes on the WRONG side.  That is the same
    obstruction (O5) meets at this rule, where it is [cn_Case_sym] of
    Conversion/PCUICSymAudit.v plus [hCaseTy] and [hCaseCtx].

    Parked over the two DERIVATIONS, so that every piece of the conclusion is
    tied to the rule's own data, and with the right-hand side left as an
    arbitrary [v] so that no shape has to be guessed at the call site.

    ** Why this one is NOT replaceable by alignments, unlike [hMfixSortAlign]
       and [hMfixBodyAlign]

    The attempt was made and it fails.  The rule has eleven premises, and the
    composite needs all eleven, with the third predicate [p''] and the third
    branch list [brs''] read off the right derivation.  Seven of them cost
    nothing new:

    - [declared_inductive] is the left derivation's, the right one's being the
      same declaration by [decl_ind_inj];
    - the three typing premises at [p] and [brs] are the left derivation's,
      taken verbatim, which is why the composite is built at the LEFT sort
      [ps];
    - [cumul_predicate] and [cumul_branches] are composed by [IHp] and
      [IHbrs], which do carry the right hypotheses per element, after three
      ALIGNMENTS of exactly the species this section already parks: the
      [hArgsAlign] move between the two lists of parameter types, the move of
      the return comparison from [Γ ,,, inst_case_predicate_context p'] at
      [tSort ps'] to [Γ ,,, inst_case_predicate_context p] at [tSort ps], and
      the move of each branch body between the two branch contexts;
    - the FORWARD scrutinee premise needs no alignment at all, the motive at
      the [~W] layer accepting an arbitrary [pb'] and an arbitrary inferred
      type on the right: [IHc], of type
      [forall v pb' B, Σ ;;; Γ ⊢ c' ~W[pb'] v ▹ B ->
       Σ ;;; Γ ⊢ c ~W[Conv] v ▹ mkApps (tInd ci p.(puinst)) (p.(pparams) ++ indices)],
      consumes the right derivation's forward premise verbatim.

    Four do not, and the last of them is what makes this hypothesis different
    in kind from [hMfixSortAlign] and [hMfixBodyAlign].

    The three typing premises at [p''] and [brs''] are the right derivation's,
    and the right derivation states them at ITS sort [ps'], while the
    composite, built at [ps], wants them at [ps].  Nothing forces [ps = ps']:
    the conclusion [mkApps ptm (indices ++ [c])] does not mention the sort, so
    the two derivations pick it independently, and building at [ps'] instead
    only moves the same problem to the LEFT triple.  Re-indexing a TYPING at
    another sort of the same term is not a re-indexing of a comparison; it is
    uniqueness of types, which this branch does not have.

    The fourth is the MIRROR scrutinee premise, the one TO_REVIEW.md section
    58 added, and it is not an alignment of anything.  The composite must
    supply [Σ ;;; Γ ⊢ c'' ~↓[Conv] c ▹ mkApps (tInd ci p''.(puinst))
      (p''.(pparams) ++ indices'')].  In hand are the RIGHT derivation's
    mirror premise, which relates [c''] to [c'] at exactly that type, and the
    LEFT derivation's mirror premise, which relates [c'] to [c].  Composing
    them means composing on the LEFT of [c'], and the induction runs the other
    way: [IHc2] has type
    [forall v pb' B, Σ ;;; Γ ⊢ c ~W[pb'] v ▹ B ->
     Σ ;;; Γ ⊢ c' ~W[Conv] v ▹ mkApps (tInd ci p'.(puinst)) (p'.(pparams) ++ indices')],
    so it extends [c'] past [c] on the RIGHT and says nothing about [c''], and
    no induction hypothesis is attached to the right derivation's premises at
    all, [conv_mutrect] running on the left derivation alone.

    So closing that premise is composing two [~↓] derivations neither of which
    is a subderivation of the left one, which is the theorem itself and not a
    re-indexing.  Stating it would be transitivity at the [~↓] layer under
    another name, and trading this one hypothesis for that plus five others
    would be a worse bargain, not a better one.  It is therefore left as it
    is, with the account above of which premises it is really carrying. *)
Context (hCaseTrans : forall Γ pb pb' ci p p' c c' brs brs' v T T',
            Σ ;;; Γ ⊢ tCase ci p c brs ~N[pb] tCase ci p' c' brs' ▹ T ->
            Σ ;;; Γ ⊢ tCase ci p' c' brs' ~N[pb'] v ▹ T' ->
            Σ ;;; Γ ⊢ tCase ci p c brs ~N[Conv] v ▹ T).

(** [cn_Fix] and [cn_CoFix], which share [cumul_mfixpoint].  The two clauses
    of that combinator are compared at data the LEFT mutual block owns, so two
    composable premises do NOT meet: the [dtype] clause of the left one is at
    a sort [s] chosen by its own existential and the right one at some other
    sort [s'], and the [dbody] clause of the left one lives in
    [Γ ,,, fix_context mfix] at [lift0 #|fix_context mfix| d.(dtype)] while the
    right one lives in [Γ ,,, fix_context mfix'] at the primed type.

    That mismatch, and nothing else, is what the two hypotheses below assert.
    Composing the definitions themselves is NOT assumed: it is done by the
    induction hypotheses [cn_Fix] and [cn_CoFix] already carry for their
    [cumul_mfixpoint] premise, read off the [All2_all] / [sigT_all] /
    [prod_all] parametricity shape by the [mfix_data] tactic and consumed by
    [cumul_mfixpoint_compose] below.  This replaces the earlier [hMfixTrans],
    which was transitivity of [cumul_mfixpoint] restricted to one rule and
    discarded exactly those induction hypotheses. *)

(** The [dtype] alignment.  The right derivation's comparison of the two
    types is read at the sort the LEFT derivation's own existential picked.
    Stated over the two comparisons, so [Γ], [B], [C] and [s] are all pinned
    by a premise and only [A] and [s'] are not, each of them occurring in a
    premise alone.

    The refutation tried is the [Cumul] one recorded at [hProdTrans], a
    comparison of two sorts whose bound holds at one index and fails at
    another.  It does not apply: both [cumul_mfixpoint] clauses are at [Conv],
    where [cd_Sort] forces the two sorts equal and the index only has to bound
    their successor, and the first premise already types [B] at [tSort s].
    The free-variable pattern of TO_REVIEW.md section 58 does not occur, [s]
    being pinned by the first premise rather than universally quantified. *)
Context (hMfixSortAlign : forall Γ A B C s s',
            Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s ->
            Σ ;;; Γ ⊢ B ≤A[Conv] C : tSort s' ->
            Σ ;;; Γ ⊢ B ≤A[Conv] C : tSort s).

(** The [dbody] alignment: the right derivation's body comparison is read in
    the LEFT fixpoint context at the LEFT type.  Both moves are the ones
    Conversion/PCUICAlgoConvSymFix.v performs in the other direction, in
    [conv_check_move_body]: the context move is (O12), fed with the
    [cumul_ctx] that [cumul_ctx_fix_context] builds out of the WHOLE
    [cumul_mfixpoint] premise, and the type move is (O4) at the weakened
    [dtype] comparison, both fixpoint contexts having the same length.  The
    first premise is that whole premise, and it is what makes the context move
    stateable at all: one pair of declarations does not relate the two
    contexts.

    The refutation tried is again the [Cumul] one of [hProdTrans].  It does
    not apply, every comparison here being at [Conv].  Every variable of the
    conclusion occurs in a premise: [Γ], [mfix], [d] and [d'] in the third,
    [d''] in the fourth; [mfix'] and [s] occur in premises alone. *)
Context (hMfixBodyAlign : forall Γ mfix mfix' d d' d'' s,
            cumul_mfixpoint (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A) Γ mfix mfix' ->
            Σ ;;; Γ ⊢ d.(dtype) ≤A[Conv] d'.(dtype) : tSort s ->
            Σ ;;; Γ ,,, fix_context mfix ⊢ d.(dbody) ≤A[Conv] d'.(dbody)
              : lift0 #|fix_context mfix| d.(dtype) ->
            Σ ;;; Γ ,,, fix_context mfix' ⊢ d'.(dbody) ≤A[Conv] d''.(dbody)
              : lift0 #|fix_context mfix'| d'.(dtype) ->
            Σ ;;; Γ ,,, fix_context mfix ⊢ d'.(dbody) ≤A[Conv] d''.(dbody)
              : lift0 #|fix_context mfix| d.(dtype)).

(* ========================================================================== *)
(** * Reading the two derivations                                             *)
(* ========================================================================== *)

(** Both sides of a whnf-layer comparison are typed at the index.  This is
    [conv_whnf_type_typed] of (O4), unrestricted in [pb] and in the index. *)
Lemma conv_whnf_typed {Γ pb t u A} :
  Σ ;;; Γ ⊢ t ≤D[pb] u : A -> (Σ ;;; Γ |- t : A) × (Σ ;;; Γ |- u : A).
Proof using wfΣ gaps hO3D.
  intro h.
  exact (cumulSpec0_typing Σ wfΣ gaps Γ pb t u A (hO3D _ _ _ _ _ h)).
Qed.

(** [cc_red] read off, so that the [cc_red] case does not have to [depelim]
    the right derivation and guess at the names it generates. *)
Lemma cc_red_data {Γ pb u v A} :
  Σ ;;; Γ ⊢ u ≤A[pb] v : A ->
  ∑ B u' v' s,
    (Σ ;;; Γ |- A : tSort s) × (red_typed typing Σ Γ (tSort s) A B) × whnf Σ Γ B
    × (red_typed typing Σ Γ B u u') × whnf Σ Γ u'
    × (red_typed typing Σ Γ B v v') × whnf Σ Γ v'
    × (Σ ;;; Γ ⊢ u' ≤D[pb] v' : B).
Proof using Type.
  intro h.
  destruct h as [t0 u0 A0 B t0' u0' s hA hAB wB ht wt hu wu hd].
  exists B, t0', u0', s. repeat split; assumption.
Qed.

(** [cn_App], [cn_Proj] and [cnw_red] read off, with the premises the rebuilt
    rule needs.  PCUICAlgoConvProps.v has the first two without the [whne]
    premises and without the head's typing, which is what the composite rule
    asks for. *)
Lemma conv_ne_tApp_data {Γ pb t a v A} :
  Σ ;;; Γ ⊢ tApp t a ~N[pb] v ▹ A ->
  ∑ t' a' na A0 B s,
    (v = tApp t' a') × (A = B {0 := a})
    × (Σ ;;; Γ |- tProd na A0 B : tSort s)
    × (Σ ;;; Γ ⊢ t ~W[Conv] t' ▹ tProd na A0 B)
    × (Σ ;;; Γ ⊢ a ≤A[Conv] a' : A0)
    × whne Σ Γ (tApp t a) × whne Σ Γ (tApp t' a').
Proof using Type.
  intro h; depelim h.
  eexists _, _, _, _, _, _.
  split; [reflexivity|]. split; [reflexivity|]. split; [eassumption|].
  split; [eassumption|]. split; [eassumption|]. split; eassumption.
Qed.

Lemma conv_ne_tProj_data {Γ pb p c v A} :
  Σ ;;; Γ ⊢ tProj p c ~N[pb] v ▹ A ->
  ∑ c' univ args mdecl idecl cdecl pdecl,
    (v = tProj p c')
    × declared_projection Σ p mdecl idecl cdecl pdecl
    × (#|args| = ind_npars mdecl)
    × (Σ ;;; Γ ⊢ c ~W[Conv] c' ▹ mkApps (tInd (proj_ind p) univ) args)
    × (A = subst0 (c :: List.rev args) (proj_type pdecl)@[univ]).
Proof using Type.
  intro h; depelim h.
  eexists _, _, _, _, _, _, _.
  split; [reflexivity|]. split; [eassumption|]. split; [eassumption|].
  split; [eassumption|]. reflexivity.
Qed.

Lemma conv_ne_whnf_data {Γ pb u v B} :
  Σ ;;; Γ ⊢ u ~W[pb] v ▹ B -> ∑ A, Σ ;;; Γ ⊢ u ~N[Conv] v ▹ A.
Proof using Type. intro h; depelim h. now eexists. Qed.


(** Two declarations of the same name are the same declaration.  The [_inj]
    lemmas of PCUICGlobalEnv.v are stated on the [_gen] form, so each of these
    passes through [declared_..._to_gen]. *)
Lemma decl_const_inj {c decl1 decl2} :
  declared_constant Σ c decl1 -> declared_constant Σ c decl2 -> decl1 = decl2.
Proof using wfΣ.
  intros h1 h2.
  unshelve eapply declared_constant_to_gen in h1; tea.
  unshelve eapply declared_constant_to_gen in h2; tea.
  exact (declared_constant_inj _ _ h1 h2).
Qed.

Lemma decl_ind_inj {i m1 d1 m2 d2} :
  declared_inductive Σ i m1 d1 -> declared_inductive Σ i m2 d2 ->
  (m1 = m2) /\ (d1 = d2).
Proof using wfΣ.
  intros h1 h2.
  unshelve eapply declared_inductive_to_gen in h1; tea.
  unshelve eapply declared_inductive_to_gen in h2; tea.
  destruct (declared_inductive_inj h1 h2) as [e1 e2].
  split; congruence.
Qed.

Lemma decl_ctor_inj {ik m1 d1 c1 m2 d2 c2} :
  declared_constructor Σ ik m1 d1 c1 -> declared_constructor Σ ik m2 d2 c2 ->
  (m1 = m2) /\ (d1 = d2) /\ (c1 = c2).
Proof using wfΣ.
  intros h1 h2.
  unshelve eapply declared_constructor_to_gen in h1; tea.
  unshelve eapply declared_constructor_to_gen in h2; tea.
  destruct (declared_constructor_inj h1 h2) as (e1 & e2 & e3).
  repeat split; congruence.
Qed.

(** The clashes that dispatch the eleven rules against each other: a neutral
    is not a sort, a product, an inductive spine or a constructor spine, and
    the [mkApps] equations [depelim] leaves behind are impossible. *)
Ltac trans_clash :=
  exfalso;
  first
    [ eapply whne_tSort_False; eassumption
    | eapply whne_tProd_False; eassumption
    | eapply whne_tInd_False; eassumption
    | eapply whne_tConstruct_False; eassumption
    | eapply (whne_tCoFix_False (args := [])); eassumption
    | match goal with
      | H : mkApps _ _ = tSort _ |- _ => apply mkApps_tSort_inv in H as [_ [=]]
      | H : tSort _ = mkApps _ _ |- _ =>
          symmetry in H; apply mkApps_tSort_inv in H as [_ [=]]
      | H : mkApps _ _ = tProd _ _ _ |- _ => apply mkApps_tProd_inv in H as [_ [=]]
      | H : tProd _ _ _ = mkApps _ _ |- _ =>
          symmetry in H; apply mkApps_tProd_inv in H as [_ [=]]
      | H : mkApps _ _ = tCoFix _ _ |- _ => apply mkApps_tCoFix_inv in H as [_ [=]]
      | H : tCoFix _ _ = mkApps _ _ |- _ =>
          symmetry in H; apply mkApps_tCoFix_inv in H as [_ [=]]
      | H : mkApps _ _ = mkApps _ _ |- _ =>
          destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd _]; discriminate hhd
      end ].

(** [depelim] leaves the two spines of two composable [cd_Ind], [cd_ne_ind] or
    [cd_eta_record] derivations as an equation between [mkApps] applications
    rather than unifying them, [mkApps] being a recursive function.  This
    reads the equation. *)
Ltac trans_mkapps_eq :=
  match goal with
  | H : mkApps (tInd _ _) _ = mkApps (tInd _ _) _ |- _ =>
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl];
      noconf hhd; subst; try clear H
  | H : mkApps (tConstruct _ _ _) _ = mkApps (tConstruct _ _ _) _ |- _ =>
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl];
      noconf hhd; subst; try clear H
  end.


Lemma conv_ne_tConst_data {Γ pb c u v A} :
  Σ ;;; Γ ⊢ tConst c u ~N[pb] v ▹ A ->
  ∑ decl u',
    (v = tConst c u') × declared_constant Σ c decl
    × consistent_instance_ext Σ (cst_universes decl) u'
    × cmp_universe_instance (compare_universe Σ Conv) u u'.
Proof using Type.
  intro h; depelim h. eexists _, _.
  split; [reflexivity|]. split; [eassumption|]. split; eassumption.
Qed.

(** The two spines of [cd_Ind] and [cd_Construct] compose directly out of the
    two statements above: they already take the induction hypotheses as data,
    so nothing is left to do here.  [All3_compose], which used to sit at this
    point and combined [All3_chain] with [hArgsAlign], is gone with the
    [All3]. *)

(** The [cumul_mfixpoint] premise of [cn_Fix] and [cn_CoFix] composed.

    [mfix_trans_data] is what the two cases of the mutual induction actually
    have in hand: for each paired definition the rule's own two comparisons,
    AND the two induction hypotheses attached to them, which is the
    composition power the earlier [hMfixTrans] threw away.  Taking it as data
    is what keeps [cumul_mfixpoint_compose] free of any transitivity
    assumption; the shape is the one [fix_swap_data] of
    Conversion/PCUICAlgoConvSymFix.v takes for the symmetric problem. *)
Definition mfix_trans_data Γ mfix mfix' :=
  All2 (fun d d' =>
      ∑ s, (Σ ;;; Γ ⊢ d.(dtype) ≤A[Conv] d'.(dtype) : tSort s)
         × (forall w, Σ ;;; Γ ⊢ d'.(dtype) ≤A[Conv] w : tSort s ->
                      Σ ;;; Γ ⊢ d.(dtype) ≤A[Conv] w : tSort s)
         × (Σ ;;; Γ ,,, fix_context mfix ⊢ d.(dbody) ≤A[Conv] d'.(dbody)
              : lift0 #|fix_context mfix| d.(dtype))
         × (forall w, Σ ;;; Γ ,,, fix_context mfix ⊢ d'.(dbody) ≤A[Conv] w
                        : lift0 #|fix_context mfix| d.(dtype) ->
                      Σ ;;; Γ ,,, fix_context mfix ⊢ d.(dbody) ≤A[Conv] w
                        : lift0 #|fix_context mfix| d.(dtype))
         × (d.(rarg) = d'.(rarg))
         × eq_binder_annot d.(dname) d'.(dname)) mfix mfix'.

(** [mfix_trans_data] read off the induction hypothesis [conv_mutrect] hands
    the [cumul_mfixpoint] premise.  That hypothesis arrives in the unary
    PARAMETRICITY shape, [All2_all] over the premise with the per-element
    payload lifted through [sigT_all] and [prod_all], and not the [All2_dep]
    shape [cumul_mfixpoint_impl] consumes; the NOTE at [conv_mutrect] in
    Conversion/PCUICAlgoConv.v records that mismatch.  [All2_all_impl] of that
    file is the adapter that fits, and one destructuring of the nesting then
    exposes, per definition, the rule's own two comparisons together with the
    two induction hypotheses attached to them.  The [cn_Fix] case of
    Conversion/PCUICAlgoConvSound.v reads the same hypothesis the same way. *)
Ltac mfix_data IH :=
  unfold mfix_trans_data;
  (eapply All2_all_impl; [exact IH|]);
  intros ? ? ? Xpar;
  destruct Xpar as [sPar ? ? Xprod];
  destruct Xprod as [hTyPar ihTyPar ? ihRest];
  destruct ihRest as [hBodPar ihBodPar hEqPar ?];
  exact (existT _ sPar (hTyPar, (ihTyPar, (hBodPar, (ihBodPar, hEqPar))))).

(** The whole content of the two cases.  Nothing here assumes transitivity:
    the definitions are composed by the induction hypotheses carried in
    [mfix_trans_data], and the two alignments are the only residues. *)
Lemma cumul_mfixpoint_compose {Γ mfix mfix' mfix''} :
  cumul_mfixpoint (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A) Γ mfix mfix' ->
  mfix_trans_data Γ mfix mfix' ->
  cumul_mfixpoint (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A) Γ mfix' mfix'' ->
  cumul_mfixpoint (fun Δ t u A => Σ ;;; Δ ⊢ t ≤A[Conv] u : A) Γ mfix mfix''.
Proof using hMfixSortAlign hMfixBodyAlign.
  intros hcm hdata hcm'.
  eapply All2_chain; [|exact hcm'].
  eapply All2_impl; [exact hdata|].
  intros d d' (s & hty & ihty & hbod & ihbod & hrarg & hna) d''
         (s' & hty' & hbod' & hrarg' & hna').
  exists s. split; [|split].
  - apply ihty.
    exact (hMfixSortAlign Γ d.(dtype) d'.(dtype) d''.(dtype) s s' hty hty').
  - apply ihbod.
    exact (hMfixBodyAlign Γ mfix mfix' d d' d'' s hcm hty hbod hbod').
  - split; [now transitivity d'.(rarg)|].
    unfold eq_binder_annot in *. now transitivity d'.(dname).(binder_relevance).
Qed.

(* ========================================================================== *)
(** * Transitivity, over the four judgements at once                          *)
(* ========================================================================== *)

Lemma conv_trans_all Γ pb :
  (forall t u A, Σ ;;; Γ ⊢ t ≤A[pb] u : A ->
     forall v, Σ ;;; Γ ⊢ u ≤A[pb] v : A -> Σ ;;; Γ ⊢ t ≤A[pb] v : A) ×
  (forall t u A, Σ ;;; Γ ⊢ t ≤D[pb] u : A ->
     forall v, whnf Σ Γ v -> Σ ;;; Γ ⊢ u ≤D[pb] v : A -> Σ ;;; Γ ⊢ t ≤D[pb] v : A) ×
  (forall t u A, Σ ;;; Γ ⊢ t ~N[pb] u ▹ A ->
     forall v pb' B, Σ ;;; Γ ⊢ u ~N[pb'] v ▹ B -> Σ ;;; Γ ⊢ t ~N[Conv] v ▹ A) ×
  (forall t u A, Σ ;;; Γ ⊢ t ~W[pb] u ▹ A ->
     forall v pb' B, Σ ;;; Γ ⊢ u ~W[pb'] v ▹ B -> Σ ;;; Γ ⊢ t ~W[Conv] v ▹ A).
Proof using wfΣ hrel gaps hO3D hProdTrans hIndSpineTrans hCtorSpineTrans hConstructMid hCoFixMid
      hEtaProjsMove hNeEtaRecord hAppArg hCaseTrans hMfixSortAlign
      hMfixBodyAlign.
  revert Γ pb.
  apply (conv_mutrect cf typing Σ
    (fun Γ pb t u A _ => forall v,
        Σ ;;; Γ ⊢ u ≤A[pb] v : A -> Σ ;;; Γ ⊢ t ≤A[pb] v : A)
    (fun Γ pb t u A _ => forall v, whnf Σ Γ v ->
        Σ ;;; Γ ⊢ u ≤D[pb] v : A -> Σ ;;; Γ ⊢ t ≤D[pb] v : A)
    (fun Γ pb t u A _ => forall v pb' B,
        Σ ;;; Γ ⊢ u ~N[pb'] v ▹ B -> Σ ;;; Γ ⊢ t ~N[Conv] v ▹ A)
    (fun Γ pb t u A _ => forall v pb' B,
        Σ ;;; Γ ⊢ u ~W[pb'] v ▹ B -> Σ ;;; Γ ⊢ t ~W[Conv] v ▹ A)).

  (* --- cc_red: the two derivations reduce the same type and the same middle
         term, and [whnf_unique] pins both normal forms ------------------- *)
  - intros Γ pb t u A B tn un s hA rA wB rt wt ru wu hd IH v h2.
    destruct (cc_red_data h2)
      as (B2 & un2 & vn & s2 & hA2 & rA2 & wB2 & ru2 & wu2 & rv & wv & hd2).
    assert (eB : B = B2) by exact (red_typed_whnf_unique hrel rA wB rA2 wB2).
    subst B2.
    assert (eu : un = un2) by exact (red_typed_whnf_unique hrel ru wu ru2 wu2).
    subst un2.
    eapply cc_red; [exact hA|exact rA|exact wB|exact rt|exact wt|exact rv|exact wv|].
    exact (IH _ wv hd2).

  (* --- cd_ne: the type is neutral, so only [cd_PI] and [cd_ne] survive on
         the right ------------------------------------------------------ *)
  - intros Γ pb t u A M ht hu hneA hnt hnu c IH v wv h2.
    depelim h2.
    all: try trans_clash.
    all: try trans_mkapps_eq.
    all: try (eapply cd_PI; [exact ht|eassumption|eassumption]).
    all: try (eapply cd_ne; [exact ht|exact hu|exact hneA|exact hnt|exact hnu|exact c]).
    eapply cd_ne; [exact ht|eassumption|exact hneA|exact hnt|eassumption|].
    eapply IH; eassumption.

  (* --- cd_ne_type: at a sort with a neutral middle term, only [cd_ne_type] *)
  - intros Γ pb t u s M ht hu hnt hnu c IH v wv h2.
    depelim h2.
    all: try trans_clash.
    all: try trans_mkapps_eq.
    all: try (eapply cd_PI; [exact ht|eassumption|eassumption]).
    all: try (eapply cd_ne_type; [exact ht|exact hu|exact hnt|exact hnu|exact c]).
    eapply cd_ne_type; [exact ht|eassumption|exact hnt|eassumption|].
    eapply IH; eassumption.

  (* --- cd_ne_ind: at an applied inductive with a neutral middle term,
         [cd_ne_ind] and, at a RECORD type, [cd_eta_record] -------------- *)
  - intros Γ pb t u i univ args M ht hu hnt hnu c IH v wv h2.
    pose proof (h2c := h2).
    depelim h2.
    all: try trans_clash.
    all: try trans_mkapps_eq.
    all: try (eapply cd_PI; [exact ht|eassumption|eassumption]).
    all: try (eapply cd_ne_ind; [exact ht|exact hu|exact hnt|exact hnu|exact c]).
    all: try ((eapply cd_ne_ind; [exact ht|eassumption|exact hnt|eassumption|]);
              (eapply IH; eassumption)).
    eapply hNeEtaRecord; [exact hnt|exact hnu|exact c|exact ht|exact hu|exact h2c].

  (* --- cd_PI: both endpoints are typed at the same irrelevant type ----- *)
  - intros Γ pb t u A ht hu hi v wv h2.
    eapply cd_PI; [exact ht| |exact hi].
    exact (conv_whnf_typed h2).2.

  (* --- cd_eta_fun: at a product only [cd_eta_fun] and, by the overlap
         [cd_Construct]'s free type index creates, a constructor spine --- *)
  - intros Γ pb na t u A B hj ht hu wt wu c IH v wv h2.
    pose proof (h2c := h2).
    assert (h1c : Σ ;;; Γ ⊢ t ≤D[pb] u : tProd na A B)
      by (eapply cd_eta_fun; [exact hj|exact ht|exact hu|exact wt|exact wu|exact c]).
    depelim h2.
    all: try trans_clash.
    all: try trans_mkapps_eq.
    all: try (eapply cd_PI; [exact ht|eassumption|eassumption]).
    all: try exact h1c.
    all: try ((eapply cd_eta_fun; [exact hj|exact ht|eassumption|exact wt|exact wv|]);
              (eapply IH; eassumption)).
    (* the two overlaps the free type indices of [cd_Construct] and
       [cd_CoFix] create, a constructor spine and a bare cofixpoint in the
       middle at a PRODUCT type *)
    all: first [ (eapply hConstructMid; [exact h1c|exact h2c])
               | (eapply hCoFixMid; [exact h1c|exact h2c]) ].

  (* --- cd_eta_record: the projections of [t] and [u] are compared at the
         index [subst0 (t :: ...)], and that is the index the induction
         hypotheses consume, so no case analysis on the right derivation is
         needed at all -------------------------------------------------- *)
  - intros Γ pb t u p mdecl idecl cdecl pdecl univ args hd ind nargs hlen
      ht hu wt wu a IHa v wv h2.
    assert (h1c : Σ ;;; Γ ⊢ t ≤D[pb] u : mkApps (tInd ind univ) args)
      by (eapply cd_eta_record;
          [exact hd|exact hlen|exact ht|exact hu|exact wt|exact wu|exact a]).
    assert (hv : Σ ;;; Γ |- v : mkApps (tInd ind univ) args)
      by exact (conv_whnf_typed h2).2.
    eapply cd_eta_record; [exact hd|exact hlen|exact ht|exact hv|exact wt|exact wv|].
    eapply Alli_chain;
      [|exact (hEtaProjsMove Γ pb t u v p mdecl idecl cdecl pdecl univ args
                 hd hlen ht h1c h2)].
    eapply Alli_all_impl; [exact IHa|].
    intros n x r H. exact (H _).

  (* --- cd_Sort: the bound is the right derivation's own, and the sort
         comparison composes by [compare_sort_trans] --------------------- *)
  - intros Γ pb s s' S wfΓ ws ws' wS cs cS v wv h2.
    assert (h1c : Σ ;;; Γ ⊢ tSort s ≤D[pb] tSort s' : tSort S)
      by (eapply cd_Sort; [exact wfΓ|exact ws|exact ws'|exact wS|exact cs|exact cS]).
    assert (hts : Σ ;;; Γ |- tSort s : tSort S) by exact (conv_whnf_typed h1c).1.
    depelim h2.
    all: try trans_clash.
    all: try trans_mkapps_eq.
    all: try (eapply cd_PI; [exact hts|eassumption|eassumption]).
    all: try exact h1c.
    eapply cd_Sort; [exact wfΓ|exact ws|eassumption|exact wS| |eassumption].
    etransitivity; [exact cs|eassumption].

  (* --- cd_Prod: at a sort with a product middle term, only [cd_Prod] --- *)
  - intros Γ pb na na' a a' b b' s1 s2 S hna hj hj' wP wS cS ca IHa cb IHb v wv h2.
    pose proof (h2c := h2).
    assert (h1c : Σ ;;; Γ ⊢ tProd na a b ≤D[pb] tProd na' a' b' : tSort S)
      by (eapply cd_Prod;
          [exact hna|exact hj|exact hj'|exact wP|exact wS|exact cS|exact ca|exact cb]).
    assert (htp : Σ ;;; Γ |- tProd na a b : tSort S) by exact (conv_whnf_typed h1c).1.
    depelim h2.
    all: try trans_clash.
    all: try trans_mkapps_eq.
    all: try (eapply cd_PI; [exact htp|eassumption|eassumption]).
    all: try exact h1c.
    eapply hProdTrans; [exact h1c|exact h2c].

  (* --- cd_Ind -------------------------------------------------------- *)
  - intros Γ pb i u u' s S args args' mdecl idecl wfΓ hdecl hc hc' hcmp sp IHsp
      ws wS cS ht ht' v wv h2.
    assert (h1c : Σ ;;; Γ ⊢ mkApps (tInd i u) args ≤D[pb] mkApps (tInd i u') args'
                       : tSort S)
      by (eapply cd_Ind;
          [exact wfΓ|exact hdecl|exact hc|exact hc'|exact hcmp|exact sp
          |exact ws|exact wS|exact cS|exact ht|exact ht']).
    depelim h2.
    all: try trans_clash.
    all: try trans_mkapps_eq.
    all: try (eapply cd_PI; [exact ht|eassumption|eassumption]).
    all: try exact h1c.
    all: try (match goal with
              | H : declared_inductive _ _ ?m _ |- _ =>
                  tryif constr_eq m mdecl then fail
                  else destruct (decl_ind_inj H hdecl) as [-> ->]
              end).
    eapply cd_Ind with (s := s);
      [exact wfΓ|exact hdecl|exact hc|eassumption
      |(etransitivity; [exact hcmp|eassumption])
      |(eapply hIndSpineTrans;
         [exact hdecl|exact hcmp|eassumption
         |exact (conv_spine_all_dep_impl IHsp (fun _ _ _ _ _ X => X))
         |eassumption])
      |exact ws|eassumption|eassumption|exact ht|eassumption].

  (* --- cd_Construct: the same, plus the overlap with the two eta rules
         that its unrestricted type index creates ------------------------ *)
  - intros Γ pb i k u u' A T s args args' mdecl idecl cdecl wfΓ hdecl hc hc' hcmp
      sp IHsp hA hre IHre ht ht' v wv h2.
    pose proof (h2c := h2).
    assert (h1c : Σ ;;; Γ ⊢ mkApps (tConstruct i k u) args
                       ≤D[pb] mkApps (tConstruct i k u') args' : A)
      by (eapply cd_Construct;
          [exact wfΓ|exact hdecl|exact hc|exact hc'|exact hcmp|exact sp
          |exact hA|exact hre|exact ht|exact ht']).
    depelim h2.
    all: try trans_clash.
    all: try trans_mkapps_eq.
    all: try (eapply cd_PI; [exact ht|eassumption|eassumption]).
    all: try exact h1c.
    all: try (match goal with
              | H : declared_constructor _ _ ?m _ _ |- _ =>
                  tryif constr_eq m mdecl then fail
                  else destruct (decl_ctor_inj H hdecl) as (-> & -> & ->)
              end).
    all: try (eapply cd_Construct with (T := T) (s := s);
                [exact wfΓ|exact hdecl|exact hc|eassumption
                |(etransitivity; [exact hcmp|eassumption])
                |(eapply hCtorSpineTrans;
                   [exact hdecl|exact hcmp|eassumption
                   |exact (conv_spine_all_dep_impl IHsp (fun _ _ _ _ _ X => X))
                   |eassumption])
                |exact hA|exact hre|exact ht|eassumption]).
    all: first [ (eapply hConstructMid; [exact h1c|exact h2c])
               | (eapply hCoFixMid; [exact h1c|exact h2c]) ].

  (* --- cd_CoFix: against itself the definitions compose by
         [cumul_mfixpoint_compose] and the conclusion keeps the LEFT rule's
         own re-indexing premise, so that pair has NO residue.  What is left
         is the overlap with the two eta rules, [hCoFixMid]. --------------- *)
  - intros Γ pb mfix mfix' idx decl A s0 hnth wfΓ hg hg' hty hbod hty' hbod'
      hwf hwf' hcm IHcm hAs hre IHre v wv h2.
    pose proof (h2c := h2).
    assert (h1c : Σ ;;; Γ ⊢ tCoFix mfix idx ≤D[pb] tCoFix mfix' idx : A)
      by (eapply cd_CoFix;
          [exact hnth|exact wfΓ|exact hg|exact hg'|exact hty|exact hbod
          |exact hty'|exact hbod'|exact hwf|exact hwf'|exact hcm|exact hAs
          |exact hre]).
    assert (htc : Σ ;;; Γ |- tCoFix mfix idx : A)
      by exact (conv_whnf_typed h1c).1.
    assert (hdata : mfix_trans_data Γ mfix mfix') by mfix_data IHcm.
    depelim h2.
    all: try trans_clash.
    all: try trans_mkapps_eq.
    all: try (eapply cd_PI; [exact htc|eassumption|eassumption]).
    all: try exact h1c.
    all: try ((eapply cd_CoFix;
                 [exact hnth|exact wfΓ|exact hg|eassumption|exact hty|exact hbod
                 |eassumption|eassumption|exact hwf|eassumption| |exact hAs
                 |exact hre]);
              (eapply cumul_mfixpoint_compose;
                 [exact hcm|exact hdata|eassumption])).
    all: eapply hCoFixMid; [exact h1c|exact h2c].

  (* --- cn_Rel: the two sides are the same variable and the inferred type
         is the left derivation's own typing premise --------------------- *)
  - intros Γ pb n A ht v pb' B h2.
    destruct (conv_ne_tRel_inv h2) as [ev _]. subst v.
    now apply cn_Rel.

  (* --- cn_Const: the declaration is the same one, and the two instance
         comparisons compose --------------------------------------------- *)
  - intros Γ pb c decl u u' wfΓ hdecl hcu hcu' hcmp v pb' B h2.
    destruct (conv_ne_tConst_data h2) as (decl2 & u2 & ev & hdecl2 & hcu2 & hcmp2).
    subst v.
    pose proof (ed := decl_const_inj hdecl2 hdecl). subst decl2.
    eapply cn_Const; [exact wfΓ|exact hdecl|exact hcu|exact hcu2|].
    etransitivity; [exact hcmp|exact hcmp2].

  (* --- cn_App: the head's induction hypothesis delivers the composite at
         the LEFT product, so the only residue is the argument's index --- *)
  - intros Γ pb t t' a a' na A B s hprod hhead IHhead harg IHarg hne hne' v pb' B0 h2.
    destruct (conv_ne_tApp_data h2)
      as (t'' & a'' & na1 & A1 & B1 & s1 & ev & eB & hprod1 & hhead2 & harg2 & hnea
          & hneb).
    subst v.
    assert (hhead3 : Σ ;;; Γ ⊢ t ~W[Conv] t'' ▹ tProd na A B)
      by exact (IHhead _ _ _ hhead2).
    assert (harg3 : Σ ;;; Γ ⊢ a ≤A[Conv] a'' : A)
      by (apply IHarg;
          exact (hAppArg Γ t t' t'' a' a'' na A B na1 A1 B1 hhead hhead2 harg2)).
    eapply cn_App; [exact hprod|exact hhead3|exact harg3|exact hne|exact hneb].

  (* --- cn_Case: parked; see [hCaseTrans] ------------------------------- *)
  - intros Γ pb ci p p' pty ps c c' brs brs' typs indices indices' mdecl idecl
      predctx ptm predctx' ptm' hdecl hret hside hbrty hret' hside' hbrty'
      hp IHp hc IHc hc2 IHc2 hbrs IHbrs v pb' B h2.
    eapply (hCaseTrans Γ Conv pb'); [|exact h2].
    eapply cn_Case;
      [exact hdecl|exact hret|exact hside|exact hbrty|exact hret'|exact hside'
      |exact hbrty'|exact hp|exact hc|exact hc2|exact hbrs].

  (* --- cn_Proj: the inferred type is read off the LEFT scrutinee and the
         left declaration, both of which the composite keeps -------------- *)
  - intros Γ pb p c c' u mdecl idecl cdecl pdecl args hdecl hlen hc IHc v pb' B h2.
    destruct (conv_ne_tProj_data h2)
      as (c'' & univ2 & args2 & mdecl2 & idecl2 & cdecl2 & pdecl2 & ev & hd2 & hlen2
          & hc2 & eB).
    subst v.
    eapply cn_Proj; [exact hdecl|exact hlen|exact (IHc _ _ _ hc2)].

  (* --- cn_Fix: the definitions are composed by [IHcm], the two residues
         being the alignments [hMfixSortAlign] and [hMfixBodyAlign] ------- *)
  - intros Γ pb mfix mfix' idx decl hnth wfΓ hg hg' hty hbod hty' hbod' hwf hwf'
      hcm IHcm v pb' B h2.
    assert (hdata : mfix_trans_data Γ mfix mfix') by mfix_data IHcm.
    depelim h2.
    eapply cn_Fix;
      [exact hnth|exact wfΓ|exact hg|eassumption|exact hty|exact hbod
      |eassumption|eassumption|exact hwf|eassumption|].
    eapply cumul_mfixpoint_compose; [exact hcm|exact hdata|eassumption].

  (* --- cn_CoFix: the same ---------------------------------------------- *)
  - intros Γ pb mfix mfix' idx decl hnth wfΓ hg hg' hty hbod hty' hbod' hwf hwf'
      hcm IHcm v pb' B h2.
    assert (hdata : mfix_trans_data Γ mfix mfix') by mfix_data IHcm.
    depelim h2.
    eapply cn_CoFix;
      [exact hnth|exact wfΓ|exact hg|eassumption|exact hty|exact hbod
      |eassumption|eassumption|exact hwf|eassumption|].
    eapply cumul_mfixpoint_compose; [exact hcm|exact hdata|eassumption].

  (* --- cnw_red: the inferred type does not move, so the reduction of the
         left derivation is reused verbatim ------------------------------ *)
  - intros Γ pb t u A B s hne IH hA rA wB v pb' B0 h2.
    destruct (conv_ne_whnf_data h2) as (A2 & hne2).
    eapply cnw_red; [exact (IH _ _ _ hne2)|exact hA|exact rA|exact wB].
Qed.

(* ========================================================================== *)
(** * The statement (O8) consumes                                             *)
(* ========================================================================== *)

(** [ConvWhnfTransStatement] of Conversion/PCUICAlgoConvComplete.v, which
    [conv_check_trans] and [complete_Trans] take as their input. *)
Theorem conv_whnf_trans : @ConvWhnfTransStatement cf Σ.
Proof using wfΣ hrel gaps hO3D hProdTrans hIndSpineTrans hCtorSpineTrans hConstructMid hCoFixMid
      hEtaProjsMove hNeEtaRecord hAppArg hCaseTrans hMfixSortAlign
      hMfixBodyAlign.
  intros Γ pb t u v A wA wt wu wv h1 h2.
  exact ((conv_trans_all Γ pb).2.1 t u A h1 v wv h2).
Qed.

(** And transitivity of the CHECKING layer, which is [conv_check_trans]
    instantiated at it.  Stated here so that the file's own output is the
    thing (O8) uses rather than a statement type. *)
Theorem conv_check_trans_direct {Γ pb t u v A} :
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ ⊢ u ≤A[pb] v : A ->
  Σ ;;; Γ ⊢ t ≤A[pb] v : A.
Proof using wfΣ hrel gaps hO3D hProdTrans hIndSpineTrans hCtorSpineTrans hConstructMid hCoFixMid
      hEtaProjsMove hNeEtaRecord hAppArg hCaseTrans hMfixSortAlign
      hMfixBodyAlign.
  intros h1 h2. exact ((conv_trans_all Γ pb).1 t u A h1 v h2).
Qed.

(* ========================================================================== *)
(** * What transitivity at the whnf layer still costs                        *)
(*                                                                            *)
(*  Rule pair by rule pair, and the two standard inputs apart ([gaps] and     *)
(*  (O3) at the whnf layer, both of which (O4) already takes).                *)
(*                                                                            *)
(*  CLOSED, with nothing new:                                                 *)
(*                                                                            *)
(*   - [cc_red] against [cc_red], the whole checking layer.  Two applications *)
(*     of [red_typed_whnf_unique], one for the type and one for the middle    *)
(*     term; no confluence and no normalisation.                              *)
(*   - [cd_PI] against everything, on either side.                            *)
(*   - [cd_ne], [cd_ne_type], [cd_ne_ind] against themselves, by the neutral  *)
(*     layer's own induction hypothesis.                                      *)
(*   - [cd_eta_fun] against itself: the type index pins the binder, the       *)
(*     domain and the codomain, so the two body premises are literally in the *)
(*     same context at the same type and the induction hypothesis composes    *)
(*     them.                                                                  *)
(*   - [cd_eta_record] against ANYTHING, modulo [hEtaProjsMove]: the case      *)
(*     needs no analysis of the right derivation at all, because the rule's    *)
(*     [Alli] premise is indexed by the LEFT term.                            *)
(*   - [cd_Sort] against itself, by [compare_sort_trans]; the universe bound  *)
(*     of the composite is the right derivation's own.                        *)
(*   - [cn_Rel], [cn_Const], [cn_Proj] and [cnw_red], because the composite    *)
(*     infers the left derivation's type and each of those rules reads that    *)
(*     type off its left subject.  [cn_Const] additionally needs              *)
(*     [declared_constant] to be injective and the two instance comparisons    *)
(*     to compose.                                                            *)
(*   - [cd_Ind] and [cd_Construct] against themselves, modulo                 *)
(*     [hIndSpineTrans] and [hCtorSpineTrans]: the argument comparisons are    *)
(*     composed by their OWN induction hypotheses, and the only residue is     *)
(*     re-reading the second spine against the first's telescope.  These two   *)
(*     replace [hArgsAlign], which did not become provable; see the comment    *)
(*     on them for what changed and what did not.                             *)
(*   - [cn_App], modulo [hAppArg]: likewise, the head is composed by its own   *)
(*     induction hypothesis and the only residue is the argument's type index. *)
(*                                                                            *)
(*  OPEN, and each one a named hypothesis above:                              *)
(*                                                                            *)
(*   - [cd_Prod] against itself ([hProdTrans]): (O12) plus a sort             *)
(*     re-indexing.                                                           *)
(*   - the four [cd_Construct] overlaps at a product and at a record type      *)
(*     ([hConstructMid]).                                                     *)
(*   - [cd_ne_ind] against [cd_eta_record] ([hNeEtaRecord]).                   *)
(*   - [cn_Case] against itself ([hCaseTrans]).                               *)
(*   - [cn_Fix] and [cn_CoFix], at [cumul_mfixpoint]: the two ALIGNMENTS       *)
(*     [hMfixSortAlign] and [hMfixBodyAlign], the composition itself being     *)
(*     done by the rule's own induction hypotheses in                          *)
(*     [cumul_mfixpoint_compose].                                              *)
(*                                                                            *)
(*  [hCaseTrans] is now the ONLY hypothesis of this file that discards the     *)
(*  induction hypotheses its rule carries.  The comment on it records the      *)
(*  attempt to demote it the same way and says exactly which of the eleven     *)
(*  premises of [cn_Case] resist: the three typing premises at the third       *)
(*  predicate, which sit at the RIGHT derivation's sort, and the mirror        *)
(*  scrutinee premise, which is transitivity at the [~down] layer and not a    *)
(*  re-indexing of anything.                                                   *)
(*  None of the nine entails the theorem, and none of them is assumed by      *)
(*  (O4) or (O5) in the other direction: (O4) takes [hProjIndices], (O5)       *)
(*  takes [hProjTy], [hConstSym], [hCaseTy] and [hCaseCtx], and none of those  *)
(*  is transitivity.                                                          *)
(* ========================================================================== *)

End Transitivity.
