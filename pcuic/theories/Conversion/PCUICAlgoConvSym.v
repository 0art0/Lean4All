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
     PCUICWfUniverses PCUICCumulTyping PCUICValidityProj PCUICValidityFull
     PCUICSN PCUICNormal
     PCUICSortRelevance
     PCUICAlgoConv PCUICAlgoConvProps PCUICAlgoConvCtx PCUICWhnfProgress
     PCUICNoBlock PCUICAlgoConvRename PCUICAlgoConvSymFix PCUICSubstAudit
     PCUICSymAudit.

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

(** (O4), proved in Conversion/PCUICAlgoConvType.v. *)
Context (hO4 : forall Γ pb t u A B s,
            Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ |- B : tSort s ->
            Σ ;;; Γ ⊢ A ≤A[Cumul] B : tSort s -> Σ ;;; Γ ⊢ t ≤A[pb] u : B).

(** The [cd_CoFix] residue of (O5), and it is the SAME transitivity that
    [hCoFixReindex] of Conversion/PCUICAlgoConvType.v is, composed on the
    other side.

    [cd_CoFix] concludes at an arbitrary [A] and carries its own re-indexing,
    [dtype decl ≤A[Cumul] A], where [decl] is the declaration at [idx] in the
    LEFT mfixpoint.  Swapping the two sides makes the left mfixpoint [mfix']
    and the declaration [d'], so the swapped rule wants
    [dtype d' ≤A[Cumul] A], and what the induction supplies is the backward
    comparison [dtype d' ≤A[Conv] dtype decl] carried by [cumul_mfixpoint].
    Composing the two is transitivity, at two different sort indices.

    Nothing else in the rule has to move: every other premise is carried
    twice, once at [mfix] and once at [mfix'], and [cumul_mfixpoint] is
    swapped by [cumul_mfixpoint_swap] of Conversion/PCUICAlgoConvSymFix.v,
    which [cn_CoFix] already uses.

    Refutation attempted: every variable occurs in a premise, [d'] and [sx]
    included, and the conclusion is at the rule's own [tSort s] rather than at
    an existential sort, so there is no variable free to vary in the
    conclusion alone.  The pattern that refuted [hProjTypes] does not apply. *)
Context (hCoFixSymReindex : forall Γ mfix mfix' idx decl d' A s sx,
            nth_error mfix idx = Some decl ->
            nth_error mfix' idx = Some d' ->
            wf_cofixpoint Σ mfix -> wf_cofixpoint Σ mfix' ->
            Σ ;;; Γ ⊢ d'.(dtype) ≤A[Conv] decl.(dtype) : tSort sx ->
            Σ ;;; Γ ⊢ decl.(dtype) ≤A[Cumul] A : tSort s ->
            Σ ;;; Γ ⊢ d'.(dtype) ≤A[Cumul] A : tSort s).

(** (O8) restricted to TYPES, [hO8Ty] of Conversion/PCUICAlgoConvSubst.v: a
    specification-level comparison of two types, at a sort, is algorithmic.
    It is a NEW hypothesis of (O5), and deliberately so: it is what turns the
    parked [hAppTy] into a proved lemma, and it is the price
    Conversion/PCUICAlgoConvSubst.v already records for every algorithmic
    congruence. *)
Context (hO8Ty : forall Γ pb A B s,
            wf_local Σ Γ -> Σ ;;; Γ ⊢ A ≤S[pb] B : tSort s ->
            Σ ;;; Γ ⊢ A ≤A[pb] B : tSort s).

(** The residual comparison at [cn_App], which infers [B {0 := a}] while its
    swap infers [B' {0 := a'}].

    This is NOT an open statement, and it used to be parked here as [hAppTy]:
    [app_ty_derivable] of Conversion/PCUICSubstAudit.v PROVES it, from the
    validity residue, (O3), [hO8Ty] and [no_sort_at_sProp].  It is the one of
    the four substitution residues that KEEPS the relation between the two
    substituted terms, its product premise carrying the codomain comparison,
    which is exactly why it goes through. *)
Definition hAppTy : @AppTyStatement cf Σ :=
  @app_ty_derivable cf Σ wfΣ hrel gaps hO3A hO8Ty hSort.

(** The residual at [cn_Proj], which infers a [subst0] over the scrutinee and
    the parameters while its swap infers one over the other scrutinee and the
    other parameters.

    This slot used to hold a statement whose PROJECTION BODY was universally
    quantified and occurred in the conclusion alone.  That statement is
    REFUTED, by [proj_ty_refutes] of Conversion/PCUICSubstAudit.v: choosing
    [pd.(proj_type)] to be a de Bruijn index past the head of the substitution
    makes the conclusion compare a term that is not closed in its own context,
    which [cc_red]'s typing premise contradicts through [subject_closed].  Its
    two premises are jointly satisfiable at [cn_Proj]
    ([proj_ty_refutes_from_data]), so the refutation is not vacuous.  See
    TO_REVIEW.md sections 51 and 58.

    The call site was never the problem: [IHc] supplies the type comparison
    and nothing is dropped.  The defect is in the statement, and the repair is
    to TIE the projection body to the environment, which is the only piece the
    old statement left free.  With [declared_projection] as a premise the
    projection type is no longer the auditor's to choose: [on_projection]
    places it in the projection context, so it is closed there, and the
    de Bruijn index the refutation needs does not exist.

    What is left is [ProjTySafeStatement] of Conversion/PCUICSubstAudit.v, and
    [proj_ty_safe_of_O15] shows THAT is (O15) of
    Conversion/PCUICAlgoConvSubst.v followed by [hO8Ty] and nothing else.  Two
    things separate the two statements, and both are already recorded rather
    than new: the passage from the two spine comparisons to the two
    [subslet]s, which is [projection_subslet] of PCUICValidityProj.v over
    [vg_ind_params]; and the two universe instances, which
    [ProjTySafeStatement] deliberately keeps equal and whose general case is
    Typing/PCUICUnivInstanceCongr.v, the second of the two gaps the (O15) note
    lists. *)
Context (hProjTy : forall Γ (i : inductive) mdecl idecl cdecl pdecl
            (pr : projection) univ univ' args args' c c' T S,
            declared_projection Σ pr mdecl idecl cdecl pdecl ->
            pr.(proj_ind) = i ->
            #|args| = mdecl.(ind_npars) ->
            #|args'| = mdecl.(ind_npars) ->
            Σ ;;; Γ ⊢ c ~W[Conv] c' ▹ T ->
            Σ ;;; Γ ⊢ mkApps (tInd i univ) args
                 ≤A[Conv] mkApps (tInd i univ') args' : tSort S ->
            ∑ s', Σ ;;; Γ ⊢ subst0 (c :: List.rev args) pdecl.(proj_type)@[univ]
                       ≤A[Conv] subst0 (c' :: List.rev args') pdecl.(proj_type)@[univ']
                       : tSort s').

(** The residual at [cd_eta_record]: its projection comparisons are indexed by
    a type mentioning the LEFT term, so the swap has to move each of them from
    [subst0 (t :: ...)] to [subst0 (u :: ...)].

    [hEtaRecordSym] used to be parked here.  It is not refuted, but it is not
    usable as stated either: its two type indices differ by the head of a
    substitution, [t] against [u], and nothing in its premises relates the two;
    the missing link is smuggled in semantically rather than carried.
    [eta_record_sym_usable] of Conversion/PCUICSubstAudit.v is the form that
    carries it, as a comparison of [t] with [u] at the record type, and it is
    PROVED, from (O3), [hO8Ty] and (O4).  So nothing is parked here any more.

    Both of its premises are free at the call site:

    - the comparison of [t] with [u] is [cd_eta_record] itself, rebuilt from
      the case's own hypotheses and lifted to the checking layer by
      [eta_record_conv_check], the record type being a type by validity;
    - the typing of the projection type under the record binder is
      [proj_type_under_record_binder] of PCUICValidityProj.v, which is
      [validity_Proj] stopped one substitution short and rests on the two
      fields of [validity_gaps] this section already assumes as [vg]. *)

(** One inference rule whose swap is parked whole, stated as exactly the motive
    at that head former.  [cn_Const] infers [decl.(cst_type)@[u]] and its swap
    infers [decl.(cst_type)@[u']], so the residual is a UNIVERSE INSTANCE
    congruence for the ALGORITHMIC relation.  Typing/PCUICUnivInstanceCongr.v
    has it for the specification only, and lifting it means building a
    [cc_red], hence normalising [cst_type@[u]].

    Parking it at the motive is sound HERE and nowhere else on this list:
    [cn_Const] has no conversion premise, so its case binds no induction
    hypothesis and none is discarded.  [cn_Const_swap] of
    Conversion/PCUICSymAudit.v proves the [~N] half unconditionally, and
    [hConstSym] is proved EQUIVALENT there to [const_univ_congr], a statement
    mentioning no symmetry; so the real debt at this rule is completeness of
    the checking layer, not symmetry.  See TO_REVIEW.md section 56.

    [cn_Fix], [cn_CoFix] and [cn_Case] used to be parked here in the same way,
    and that was a mistake: stating them at the motive on the bare derivation
    discards the induction hypothesis, so discharging them at that type proves
    symmetry from symmetry.  They are now closed inside the induction, by
    [cn_Fix_sym] and [cn_CoFix_sym] of Conversion/PCUICAlgoConvSymFix.v and by
    [cn_Case_sym] of Conversion/PCUICSymAudit.v, none of which assumes any
    symmetry. *)
Context (hConstSym : forall Γ pb c u u' A,
            Σ ;;; Γ ⊢ tConst c u ~N[pb] tConst c u' ▹ A ->
            ∑ B s, (Σ ;;; Γ ⊢ tConst c u' ~N[Conv] tConst c u ▹ B)
                   × (Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s)).

(** The two residues of the [cn_Case] case, both stated over a [cn_Case]
    DERIVATION so that every piece of the conclusion is tied to the rule's own
    data, and neither mentioning symmetry.

    [hCaseSym] used to be parked here, at the motive, and that is circular:
    [hCaseSym_entails_predicate_swap], [hCaseSym_entails_branches_swap] and
    [hCaseSym_entails_scrutinee_swap] of Conversion/PCUICSymAudit.v derive the
    three swapped sub-comparisons from it and a [cn_Case] derivation alone,
    while the call site bound [IHp], [IHc] and [IHbrs] and dropped all three.
    See TO_REVIEW.md sections 56 and 58.

    What is left once the case is closed from those three induction hypotheses
    by [cn_Case_sym] is:

    - [hCaseTy], the comparison of the two INFERRED types, which is the same
      kind of residual as at [cn_App] and [cn_Proj]: the inferred type mentions
      the left predicate, the indices and the scrutinee, and the swap infers
      the primed one;
    - [hCaseCtx], the two context moves, which are congruence of
      [inst_case_context] under the predicate's own parameter and instance
      comparisons, transported to the relation (O12) consumes.  Both are
      structural and neither is about symmetry. *)
Context (hCaseTy : forall Γ pb ci p p' c c' brs brs' (indices indices' : list term)
            mdecl idecl,
            Σ ;;; Γ ⊢ tCase ci p c brs ~N[pb] tCase ci p' c' brs'
                 ▹ mkApps (it_mkLambda_or_LetIn
                             (case_predicate_context ci.(ci_ind) mdecl idecl p)
                             p.(preturn))
                          (indices ++ [c]) ->
            ∑ s, Σ ;;; Γ
                   ⊢ mkApps (it_mkLambda_or_LetIn
                               (case_predicate_context ci.(ci_ind) mdecl idecl p)
                               p.(preturn))
                            (indices ++ [c])
                   ≤A[Conv] mkApps (it_mkLambda_or_LetIn
                               (case_predicate_context ci.(ci_ind) mdecl idecl p')
                               p'.(preturn))
                            (indices' ++ [c'])
                   : tSort s).

Context (hCaseCtx : forall Γ pb ci p p' c c' brs brs' (typs indices : list term)
            mdecl idecl,
            Σ ;;; Γ ⊢ tCase ci p c brs ~N[pb] tCase ci p' c' brs'
                 ▹ mkApps (it_mkLambda_or_LetIn
                             (case_predicate_context ci.(ci_ind) mdecl idecl p)
                             p.(preturn))
                          (indices ++ [c]) ->
            @ctx_change cf Σ (Γ ,,, inst_case_predicate_context p')
                             (Γ ,,, inst_case_predicate_context p)
            × All3 (fun br br' (_ : term) =>
                      @ctx_change cf Σ (Γ ,,, inst_case_branch_context p' br')
                                       (Γ ,,, inst_case_branch_context p br))
                   brs brs' typs).

(** Reflexivity of the checking layer.  This is [AlgoReflStatement] of
    Conversion/PCUICAlgoConvComplete.v, restated here because that file comes
    LATER in the build; the restating goes the other way too, that file taking
    [whnf_of] of this one as its [hWhnfOf] for the mirror reason.

    It is a hypothesis and not a lemma because [conv_whnf] has no reflexivity
    RULE any more: [cd_Refl] was removed, being a rule that applies at every
    type and every head and so destroying syntax-directedness, and reflexivity
    became a theorem resting on normalisation.  The recursion it stands for,
    its measure and the per-branch account of what that recursion costs are at
    [AlgoReflStatement] in Conversion/PCUICAlgoConvComplete.v; this file does
    not repeat them.

    Refutation attempted: every variable occurs in the premise
    [Σ ;;; Γ |- t : A], so the pattern that refuted [hProjTy] just below, a
    variable universally quantified that occurs only in the conclusion, does
    not apply here.  The statement is [cumul_Refl] of [cumulSpec0] read
    algorithmically, and it is a theorem of the reference (logrel-mltt's
    [reflConv↑]). *)
(** ** Swapping the spine of [cd_Ind] and of [cd_Construct]

    These two are NEW, and they are the price of tying the spine's argument
    types to the head's telescope.  The premise they replace was
    [All3 ... typs], swapped in one line by [All3_swap]; that line was free
    only because both sides of the old rule shared a list of argument types
    that no premise related to the declaration.  Fixing that is the whole
    point of the change, and reading a spine backwards is not a syntactic
    operation any more:

      - [cs_cons] substitutes the LEFT argument into the codomain, so the
        swapped spine walks the telescope substituted with [args'] instead of
        with [args], and every intermediate domain moves;
      - the head type itself moves, from [idecl.(ind_type)@[u]] to
        [idecl.(ind_type)@[u']].

    Both moves are conversions, so what is really needed is stability of
    [conv_spine] under conversion of the type it is read against, which is
    (O4) for the spine plus injectivity of [tProd].  Neither can be used here:
    Conversion/PCUICAlgoConvType.v, where (O4) lives, depends on this file.
    This is the same obstruction the NEUTRAL layers meet, which is why (O5) is
    stated existentially there; see the design note in
    Conversion/PCUICAlgoConv.v, section 7.

    Both are given the per-argument swapped comparisons as DATA, in the
    [conv_spine_all] shape the induction actually produces, exactly as
    [fix_swap_data] and [case_swap_data] take theirs.  So neither of them
    assumes symmetry: they assume only that a spine whose arguments are known
    to compare both ways can be read backwards.

    Refutation attempted.  The shape refuted seven times in this development
    is a variable quantified universally and occurring only in the conclusion.
    There is none here: both conclusions are EXISTENTIAL in the type the
    swapped spine ends at, and every universally quantified variable occurs in
    a premise.  A first draft asked for the swapped spine to end at the SAME
    type, and that is refutable outright, since the end type of a spine is
    computed from the head's type and the arguments substituted into it, so it
    differs as soon as the telescope is dependent. *)
Context (hIndSpineSwap : forall Γ (i : inductive) mdecl idecl u u' args args' s S
            (sp : conv_spine (fun Δ t v A => Σ ;;; Δ ⊢ t ≤A[Conv] v : A)
                    (typing Σ) Γ (idecl.(ind_type)@[u]) args args' (tSort s)),
            declared_inductive Σ i mdecl idecl ->
            consistent_instance_ext Σ mdecl.(ind_universes) u ->
            consistent_instance_ext Σ mdecl.(ind_universes) u' ->
            cmp_universe_instance (compare_universe Σ Conv) u u' ->
            conv_spine_all _ (fun Δ t v A (_ : Σ ;;; Δ ⊢ t ≤A[Conv] v : A) =>
                                Σ ;;; Δ ⊢ v ≤A[Conv] t : A)
              (typing Σ) (fun _ _ _ _ => unit)
              Γ (idecl.(ind_type)@[u]) args args' (tSort s) sp ->
            wf_sort Σ s -> wf_sort Σ S -> compare_sort Σ Cumul s S ->
            ∑ s', (conv_spine (fun Δ t v A => Σ ;;; Δ ⊢ t ≤A[Conv] v : A)
                     (typing Σ) Γ (idecl.(ind_type)@[u']) args' args (tSort s'))
                  × wf_sort Σ s' × compare_sort Σ Cumul s' S).

Context (hCtorSpineSwap : forall Γ (i : inductive) k mdecl idecl cdecl u u'
            args args' T A s
            (sp : conv_spine (fun Δ t v A0 => Σ ;;; Δ ⊢ t ≤A[Conv] v : A0)
                    (typing Σ) Γ (type_of_constructor mdecl cdecl (i, k) u)
                    args args' T),
            declared_constructor Σ (i, k) mdecl idecl cdecl ->
            consistent_instance_ext Σ mdecl.(ind_universes) u ->
            consistent_instance_ext Σ mdecl.(ind_universes) u' ->
            cmp_universe_instance (compare_universe Σ Conv) u u' ->
            conv_spine_all _ (fun Δ t v A0 (_ : Σ ;;; Δ ⊢ t ≤A[Conv] v : A0) =>
                                Σ ;;; Δ ⊢ v ≤A[Conv] t : A0)
              (typing Σ) (fun _ _ _ _ => unit)
              Γ (type_of_constructor mdecl cdecl (i, k) u) args args' T sp ->
            Σ ;;; Γ |- A : tSort s ->
            Σ ;;; Γ ⊢ T ≤A[Cumul] A : tSort s ->
            ∑ T', (conv_spine (fun Δ t v A0 => Σ ;;; Δ ⊢ t ≤A[Conv] v : A0)
                     (typing Σ) Γ (type_of_constructor mdecl cdecl (i, k) u')
                     args' args T')
                  × (Σ ;;; Γ ⊢ T' ≤A[Cumul] A : tSort s)).

Context (hRefl : forall Γ t A, Σ ;;; Γ |- t : A -> Σ ;;; Γ ⊢ t ≤A[Conv] t : A).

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
    is the whole cost of making the residual comparison algorithmic.

    A CORROLARY of [hRefl] now, and no longer a normalise-and-close-by-
    [cd_Refl] one-liner: it is [hRefl] at the term [A] and the type [tSort s],
    the [tSort s] premise being what says the term in question is a type.  The
    normalisation the old proof did by hand is inside the recursion [hRefl]
    stands for. *)
Lemma algo_refl {Γ A s} :
  Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ ⊢ A ≤A[Conv] A : tSort s.
Proof using hRefl.
  intro h. exact (hRefl _ _ _ h).
Qed.

(** Reflexivity of the checking layer at an arbitrary well typed term, which
    (O8) needs wherever the specification uses [cumul_Refl].  Also a corollary
    of [hRefl], and it is [hRefl] itself: the sort premise and [hO2], which the
    old proof used to retype [t] along the type's own reduction, are no longer
    consumed here.  They are kept in the statement so that the callers of this
    lemma need not change; [hO2] is marked as unused by the [Proof using]
    annotation rather than dropped from the signature, since removing an
    argument would be a change to a lemma this repair is not entitled to
    make. *)
Lemma algo_refl_term (hO2 : @Whred1CumulSpecStatement cf) {Γ t A s} :
  Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ |- t : A ->
  Σ ;;; Γ ⊢ t ≤A[Conv] t : A.
Proof using hRefl.
  intros hA ht. exact (hRefl _ _ _ ht).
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
           + (∑ univ' args' mdecl idecl s,
                (u' = mkApps (tInd i univ') args')
                × declared_inductive Σ i mdecl idecl
                × cmp_universe_instance (compare_universe Σ Conv) univ univ'
                × conv_spine (fun Δ t v A => Σ ;;; Δ ⊢ t ≤A[Conv] v : A)
                    (typing Σ) Γ (idecl.(ind_type)@[univ]) args args' (tSort s))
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
Proof using wfΣ normΣ hrel hRefl hSR hProd hInd hCase hProj hFix gaps hO3A hSort vg hO4 hCoFixSymReindex
      hO8Ty hProjTy hConstSym hCaseTy hCaseCtx hIndSpineSwap hCtorSpineSwap.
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
    (* the record type is a type, by validity *)
    destruct (hValid ht) as [srec hrec].
    (* the premise [eta_record_sym_usable] adds is FREE here: it is
       [cd_eta_record] rebuilt from this case's own hypotheses *)
    assert (htu : Σ ;;; Γ ⊢ t ≤A[Conv] u : mkApps (tInd ind univ) args)
      by exact (eta_record_conv_check hd hlen hrec ht hu wt wu a).
    (* each projection body sits at its own index of [ind_projs], which is
       what identifies it with the declared one *)
    assert (hnth : Alli (fun i pd => nth_error idecl.(ind_projs) i = Some pd)
                     0 idecl.(ind_projs))
      by (apply forall_nth_error_Alli; intros i x e'; exact e').
    eapply cd_eta_record;
      [exact hd|exact hlen|exact hu|exact ht|exact wu|exact wt|].
    eapply Alli_impl_Alli;
      [exact (Alli_all_impl IHa (fun i x r X => X eq_refl))|].
    eapply Alli_impl; [exact hnth|]. intros i x hx hpr.
    (* the projection at index [i] is declared, so its type is a type under
       the record binder *)
    assert (hdi : declared_projection Σ (mkProjection ind nargs i)
                    mdecl idecl cdecl x)
      by (split; [exact (proj1 hd)|split; [exact hx|reflexivity]]).
    destruct (proj_type_under_record_binder (vg_proj_type vg) (vg_ind_params vg)
                hdi ht hlen) as [sx hX].
    exact (eta_record_sym_usable gaps hO3A hO8Ty hO4 hX htu hpr).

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

  (* --- cd_Ind.  The spine is swapped by [hIndSpineSwap], fed the
         per-argument swapped comparisons the induction produces. ---------- *)
  - intros Γ pb i u u' s S args args' mdecl idecl wfΓ hdecl hc hc' hu sp IHsp
      ws wS cS ht ht' e. subst pb.
    assert (hu' : cmp_universe_instance (compare_universe Σ Conv) u' u)
      by now symmetry.
    destruct (hIndSpineSwap Γ i mdecl idecl u u' args args' s S sp hdecl hc hc'
                hu (conv_spine_all_dep_impl IHsp (fun _ _ _ _ _ X => X eq_refl)) ws wS cS)
      as (s' & sp' & ws' & cS').
    eapply cd_Ind with (s := s') (S := S);
      [exact wfΓ|exact hdecl|exact hc'|exact hc|exact hu'|exact sp'
      |exact ws'|exact wS|exact cS'|exact ht'|exact ht].

  (* --- cd_Construct --------------------------------------------------- *)
  - intros Γ pb i k u u' A T s args args' mdecl idecl cdecl wfΓ hdecl hc hc' hu
      sp IHsp hA hre IHre ht ht' e. subst pb.
    assert (hu' : cmp_universe_instance (compare_universe Σ Conv) u' u)
      by now symmetry.
    destruct (hCtorSpineSwap Γ i k mdecl idecl cdecl u u' args args' T A s sp
                hdecl hc hc' hu (conv_spine_all_dep_impl IHsp (fun _ _ _ _ _ X => X eq_refl)) hA hre)
      as (T' & sp' & hre').
    eapply cd_Construct with (T := T') (s := s);
      [exact wfΓ|exact hdecl|exact hc'|exact hc|exact hu'|exact sp'
      |exact hA|exact hre'|exact ht'|exact ht].

  (* --- cd_CoFix: the swap of [cn_CoFix], at a fixed type.  The
         [cumul_mfixpoint] premise is swapped by exactly the machinery that
         file built for [cn_CoFix]; what is new is the re-indexing premise,
         which has to be moved from [decl] to [d']. -------------------------- *)
  - intros Γ pb mfix mfix' idx decl A s0 hnth wfΓ hg hg' hty hbod hty' hbod'
      hwf hwf' hcm IHcm hAs hre IHre e. subst pb.
    assert (hdata : @fix_swap_data cf Σ Γ mfix mfix').
    { eapply All2_all_impl; [exact IHcm|].
      intros d d' r X. destruct X as [sx _ praw plift].
      destruct plift as [hdt IHdt hrest IHrest].
      destruct IHrest as [hdb IHdb hr _].
      exists sx. split; [exact hdt|].
      split; [exact (IHdt eq_refl)|].
      split; [exact (IHdb eq_refl)|exact hr]. }
    destruct (All2_nth_error_Some _ _ hdata hnth)
      as (d' & hnth' & (sx & hfw & hbw & _)).
    assert (wfx' : wf_local Σ (Γ ,,, fix_context mfix'))
      by exact (wf_local_fix_context_of_body hnth' hbod').
    eapply cd_CoFix;
      [exact hnth'|exact wfΓ|exact hg'|exact hg|exact hty'|exact hbod'
      |exact hty|exact hbod|exact hwf'|exact hwf| | |].
    + eapply (cumul_mfixpoint_swap gaps hO3A hO4);
        [exact wfΓ|exact wfx'|exact hdata].
    + exact hAs.
    + exact (hCoFixSymReindex Γ mfix mfix' idx decl d' A s0 sx
               hnth hnth' hwf hwf' hbw hre).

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

  (* --- cn_Case: closed inside the induction, so that [IHp] and [IHbrs] are
         what supply the backward halves of [case_swap_data].  The scrutinee
         half is the rule's own MIRROR premise [hc2], which is why that premise
         had to be added; see the head of Conversion/PCUICAlgoConv.v at
         [cn_Case]. --------------------------------------------------------- *)
  - intros Γ pb ci p p' pty ps c c' brs brs' typs indices indices' mdecl idecl
      predctx ptm predctx' ptm' hdecl hret hside hbrty hret' hside' hbrty'
      hp IHp hc IHc hc2 IHc2 hbrs IHbrs.
    (* the derivation itself, for the two residues to be read off *)
    assert (hder : Σ ;;; Γ ⊢ tCase ci p c brs ~N[pb] tCase ci p' c' brs'
                        ▹ mkApps ptm (indices ++ [c]))
      by (eapply cn_Case; eassumption).
    destruct (hCaseCtx Γ pb ci p p' c c' brs brs' typs indices
                mdecl idecl hder) as [hpctxsw hbrctxsw].
    (* [case_swap_data], field by field *)
    assert (hdata : @case_swap_data cf Σ Γ ci p p' c c' brs brs' pty typs ps indices').
    { destruct IHp as [hpars IHpars hrest IHrest].
      destruct IHrest as [huniv _ hrest2 IHrest2].
      destruct IHrest2 as [hpctxeq _ hret2 IHret2].
      refine (_, (IHret2 eq_refl, (_, (hpctxsw, hc2)))).
      - (* the parameters, the other way round *)
        apply All3_swap. eapply All3_all_impl; [exact IHpars|].
        intros x y z r X. exact (X eq_refl).
      - (* the branch bodies, the other way round, with the context moves *)
        apply All3_mix; [|exact hbrctxsw].
        eapply All3_all_impl; [exact IHbrs|].
        intros br br' ty r X. destruct X as [_ _ hbod IHbod].
        exact (IHbod eq_refl). }
    exact (cn_Case_sym hdecl hret hside hbrty hret' hside' hbrty' hp hbrs hc
             hdata (hCaseTy Γ pb ci p p' c c' brs brs' indices indices'
                      mdecl idecl hder)).

  (* --- cn_Proj -------------------------------------------------------- *)
  - intros Γ pb p c c' u mdecl idecl cdecl pdecl args hdecl hlen hc IHc.
    destruct IHc as (C & s0 & hheadsym & hAC).
    assert (wC : whnf Σ Γ C) by exact (conv_ne_whnf_type_whnf hheadsym).
    destruct (conv_check_mkApps_tInd_inv hAC) as (C' & rC & wC' & disj).
    assert (eC : C = C') by (eapply red_typed_whnf_refl; [exact wC|exact rC]).
    subst C'.
    destruct disj as [[eq|(u1 & args1 & mdecl1 & idecl1 & s1 & eq & _ & _ & al)]|hirr].
    + subst C.
      destruct (hProjTy _ _ mdecl idecl cdecl pdecl p u u args args c c' _ _
                  hdecl eq_refl hlen hlen hc hAC)
        as [s' hres].
      eexists _, s'. split; [|exact hres].
      eapply cn_Proj; [exact hdecl|exact hlen|exact hheadsym].
    + subst C.
      assert (hlen1 : #|args1| = ind_npars mdecl)
        by (rewrite <- (conv_spine_length al); exact hlen).
      destruct (hProjTy _ _ mdecl idecl cdecl pdecl p u u1 args args1 c c' _ _
                  hdecl eq_refl hlen hlen1 hc hAC)
        as [s' hres].
      eexists _, s'. split; [|exact hres].
      eapply cn_Proj; [exact hdecl|exact hlen1|exact hheadsym].
    + exfalso. eapply sort_not_irrelevant_of_no_sort_at_sProp; eassumption.

  (* --- cn_Fix: closed inside the induction, so that [IHcm] is what
         supplies the backward halves of [fix_swap_data] ------------------ *)
  - intros Γ pb mfix mfix' idx decl hnth wfΓ hg hg' hty hbod hty' hbod'
      hwf hwf' hcm IHcm.
    eapply (cn_Fix_sym gaps hO3A hO4);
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
    eapply (cn_CoFix_sym gaps hO3A hO4);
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
Proof using wfΣ normΣ hrel hRefl hSR hProd hInd hCase hProj hFix gaps hO3A hSort vg hO4 hCoFixSymReindex
      hO8Ty hProjTy hConstSym hCaseTy hCaseCtx hIndSpineSwap hCtorSpineSwap.
  intro h. exact ((conv_sym_all Γ Conv).1 t u A h eq_refl).
Qed.

Theorem conv_ne_sym {Γ t u A} :
  Σ ;;; Γ ⊢ t ~N[Conv] u ▹ A ->
  ∑ B s, (Σ ;;; Γ ⊢ u ~N[Conv] t ▹ B) × (Σ ;;; Γ ⊢ A ≤A[Conv] B : tSort s).
Proof using wfΣ normΣ hrel hRefl hSR hProd hInd hCase hProj hFix gaps hO3A hSort vg hO4 hCoFixSymReindex
      hO8Ty hProjTy hConstSym hCaseTy hCaseCtx hIndSpineSwap hCtorSpineSwap.
  exact ((conv_sym_all Γ Conv).2.2.1 t u A).
Qed.

End Symmetry.
