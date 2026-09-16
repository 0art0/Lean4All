(* Distributed under the terms of the MIT license. *)
(** * Injectivity and no-confusion of the TYPE constructors, as an assumption

    This file states, for the typed conversion of this branch, the analogue of

      Meven Lennon-Bertrand, "What Does It Take to Certify a Conversion
      Checker?", FSCD 2025, LIPIcs vol. 337, article 27,
      doi:10.4230/LIPIcs.FSCD.2025.27, extended version arXiv:2502.15500,

    Property 1, "Injectivity and no-confusion of type constructors", which that
    paper singles out as the property that carries the whole certification: it
    is what preservation, classification of normal forms and progress rest on,
    and it is not provable by induction, since it implies equational
    consistency.  Its statement there reads:

      Assume [T] and [T'] are convertible types in weak-head normal form, i.e.
      we have that [isTy T], [isTy T'], and [Γ ⊢ T ≅ T'].  Then one of the
      following holds:
        - [T = N = T'] or [T = U = T'];
        - [T = Πx:A.B], [T' = Πx:A'.B'], with [Γ ⊢ A' ≅ A] and
          [Γ, x:A' ⊢ B ≅ B'];
        - [T], [T'] are both neutral, and [Γ ⊢ T ≅ T' : U].
      Any other case is thus impossible (no-confusion).

    Nothing here is proved about the assumption itself: [TypeCtorInjStatement]
    is a [Definition] of a [Type], in the style of every other open statement of
    this development, and the file declares no axiom and admits nothing.  What
    IS proved is what the assumption buys and that the branch's standard
    refutation does not touch it.

    ** 1. What changes in this setting, and why

    Six things differ from the reference, and each of them is forced.

    *** The judgement is typed AND oriented

    [Γ ⊢ T ≅ T'] becomes [Σ ;;; Γ ⊢ T ≤S[pb] T' : tSort S], one instance of
    [cumulSpec0].  So "convertible types" is "related at a SORT index", and
    the comparison direction [pb] is carried through the conclusion: sorts are
    compared by [compare_sort Σ pb], a product's CODOMAIN at [pb] and its
    DOMAIN at [Conv], exactly as [cumul_Prod] of PCUICCumulativitySpec.v does.
    The reference has no cumulativity, so it can state the domain half as
    [Γ ⊢ A' ≅ A]; here the orientation of the domain half is immaterial, [Conv]
    being symmetric through [cumul_Sym], and it is written left to right to
    match the rule it inverts.

    *** [isTy] becomes [whnf] plus a sorting

    There is no [isTy] predicate on this branch.  Its role is played by [whnf]
    of Conversion/PCUICNormalLegacy.v together with a typing at a sort, and the fact
    that those two together leave exactly the four shapes below is
    [WhnfTypeShapeStatement] of Conversion/PCUICOpenStatements.v, proved in
    Conversion/PCUICWhnfTypeShape.v from [arity_reach_not_sort] and
    [no_prod_chain_to_sort].  Section 5 below shows that this file's
    assumption SUBSUMES it: [whnf_type_shape_of_inj] derives it, by reading the
    assumption at [T' := T] with [cumul_Refl] for the conversion.  So the four
    whnf shapes that are not types (a lambda, a constructor spine, a cofixpoint
    spine, a primitive) do not have to be excluded here a second time.

    *** [N] and [U] become a SORT and a general APPLIED INDUCTIVE

    This is the generalisation the title of this file's task names, and it is
    the only case where the reference's statement genuinely loses information
    when transported.  There [N] is the one inductive type of the theory: it has
    no parameters, no indices and no universe instance, so the case reads
    [T = N = T'], a SYNTACTIC equality.  Here an inductive type occurs applied,
    as [mkApps (tInd i u) args], and the two sides agree on the inductive NAME
    [i] only.  What relates the rest:

    - the universe instances, positionwise at [Conv] by
      [cmp_universe_instance (compare_universe Σ Conv)], NOT through the
      declaration's variance.  Inductive cumulativity is deliberately absent
      from [cumul_Ind], Lean's type theory (which this development targets)
      having no cumulative inductives, so [pb] is inert in this case;
    - the argument spines, by [conv_spine] of Conversion/PCUICAlgoConv.v walked
      against the DECLARED ARITY [idecl.(ind_type)@[u]].  A bare [All2] at a
      free list of types would leave each argument's type unconstrained, which
      is the defect the note at [cd_Ind] records: computed from the arity, the
      argument types are pinned by construction, and the spine ends at the
      arity's own sort.

    The universe case [T = U = T'] disappears as a separate case: a sort IS one
    of PCUIC's type formers, and with a lattice of sorts the two sides may be
    syntactically different sorts related by [compare_sort Σ pb].

    *** The neutral case is at [Conv], not at [pb]

    The reference's third case concludes [Γ ⊢ T ≅ T' : U].  Here it concludes
    [Σ ;;; Γ ⊢ T ≤S[Conv] T' : tSort S], at [Conv] even when [pb] is [Cumul].
    That is a real strengthening and it is the right one: no rule of
    [cumulSpec0] introduces cumulativity slack between two NEUTRAL types.
    Slack is created by [cumul_Sort] and propagated by [cumul_Prod]'s codomain
    and by [cumul_Cumul]; a neutral is neither a sort nor a product, so
    subtyping between neutral types degenerates to conversion.  This mirrors
    [cd_ne_type] of Conversion/PCUICAlgoConv.v, whose premise is at [Conv]
    while its conclusion is at [pb].

    *** Why the index is a SORT, and not an arbitrary type

    At an arbitrary type index the statement would be FALSE, and the rule that
    refutes it is [cumul_PI]: proof irrelevance relates ANY two terms of an
    irrelevant type, so a sort and a product would be related at an irrelevant
    index with no shape agreement whatsoever.  At a SORT index the rule cannot
    fire, and precisely because of [sort_not_irrelevant] of
    Conversion/PCUICSortRelevance.v: [is_irrelevant] of [tSort S] asks the sort
    that [tSort S] itself inhabits to be [Sort.sProp], and no [Sort.super] is
    [Sort.sProp].  So the sort index is not a convenience, it is what keeps the
    statement true, and this file's statement is stated at it for the same
    reason every [cstep] of Conversion/PCUICSortRelevance.v is.

    *** The two sides are typed SEPARATELY

    Both sides carry their own sorting, [Σ ;;; Γ |- T : tSort s] and
    [Σ ;;; Γ |- T' : tSort s'], at possibly different sorts and both different
    from the index [S] of the comparison.  This is not redundancy with the
    conversion premise: [cumul_Ind] and [cumul_Construct] pin the conclusion
    type by typing the LEFT side only, so the right side's sorting is not a
    consequence of the conversion, and assuming it is what makes the statement
    applicable to both sides symmetrically.  Requiring it makes this a WEAKER
    assumption, which is the direction to err in.

    ** 2. Why the refutation this branch runs against every new hypothesis
       does not apply

    The standing refutation on this branch (section 2 of PCUICPiInjectivity.v,
    section 4 of Conversion/PCUICSortRelevance.v) is the BETA REDEX: a
    hypothesis that quantifies over the source of a conversion universally is
    refuted by taking that source to be [tApp (tLambda na A t) a], which
    [cumul_beta] connects to an arbitrary contractum while the hypothesis'
    conclusion asks the source to have a rigid shape.  It has no purchase here,
    and [beta_redex_not_whnf] of section 6 below is the machine-checked reason:
    both sides are required to be [whnf], and a beta redex is not one, its head
    being a [tLambda] under an application.  This is the same constraint that
    separates [Conversion/PCUICTypeShape.ind_arity_upto_tProd_inv] from the
    refuted [PCUICIndSpine.arity_spine_chain_app].

    ** 3. What this file does NOT state

    Only Property 1.  The reference's Corollary 2 (preservation), Corollary 3
    (types classify normal forms), Property 4 (injectivity and no-confusion at
    [N], which it observes is DIRECTLY provable from the eliminator's
    computation rule and so is not an assumption at all) and Properties 5, 7, 9
    (the neutral injectivities) are not transported here.  Property 11 (deep
    normalisation) is PCUICSN.v on this branch.

    Neither is the CHAIN form of injectivity: [chain_tProd_inj] and
    [chain_rigid_not_tProd] of PCUICTelescopeChain.v relate the two ends of a
    sequence of conversion steps whose INTERMEDIATE terms are arbitrary, and
    Property 1 says nothing about a step between two terms that are not normal.
    Both chain statements are in any case already proved, in
    Conversion/PCUICChainProdInj.v.  What this assumption gives of them
    directly is their ONE-STEP instances, and those are proved below:
    [inj_tProd] of section 4 is [chain_tProd_inj] at one step, and
    [no_conf_sort_ind] and [no_conf_prod_ind] of section 5 are
    [chain_rigid_not_tProd] at one step, the two [rigid_concl] shapes being
    exactly a sort and an applied inductive.

    ** 4. Crossing the gap to a chain, once, in section 7

    Section 7 does cross it, for one named statement:
    [no_prod_chain_to_sort_of_inj] PROVES [no_prod_chain_to_sort] of
    Conversion/PCUICWhnfTypeShape.v, the LAMBDA residue of
    [WhnfTypeShapeStatement] and the one thing that file says the shape
    statement costs beyond what is already assumed.  With it comes
    [no_lambda_at_sort].

    What the crossing needs is exactly weak head normalisation, and it is
    isolated in [conv_whnf_agree]: reduce both sides of a conversion to weak
    head normal form, compose the three conversions (which is [cumul_Trans]
    alone, all three being at the SAME sort index, so no [Chain] appears), and
    read Property 1 at the two normal forms.  The inputs beyond Property 1 are
    [WhnfOfStatement] (not a gap: [red_typed_to_whnf_whnf] of
    Conversion/PCUICNoBlock.v proves it), (O2)
    [Whred1CumulSpecAtStatement], [SpecTypedStatement] (which is
    [cumulSpec0_typing] of PCUICCumulTyping.v) and [relevance_exclusive],
    which is what makes [whred1] deterministic and the normal form unique.

    The induction is then one invariant, "the weak head normal form of this
    term is a product", carried across each step of the [lam_type] chain by
    the NO-CONFUSION half of Property 1 and failing at the endpoint because a
    sort is already normal and is not a product.  The reason this works where
    the general chain statements do not is that [lam_type] has a RIGID shape
    at its base, and the invariant is about normal forms rather than about the
    chain's terms themselves.

    ** 5. And the other residue, in section 8

    Section 8 does the same for [arity_reach_not_sort] of PCUICRecordEta.v,
    the residue the CONSTRUCTOR SPINE, the bare cofixpoint and the cofixpoint
    spine all reduce to, and which five files assume.  There the invariant has
    to be recursive: [arity_reach] has a step that goes under a binder
    ([ar_app], instantiating a head product), and "the weak head normal form
    is not a sort" is simply false across it, [tProd na A (tSort s)] being a
    counterexample.  [arity_norm] is that invariant, "the weak head normal
    form is an applied inductive, or a product every instance of whose
    codomain is again one", which is classification of normal forms for the
    one class of types this family produces.

    The invariant is parameterised by the codomain, [tele_norm P], because the
    same argument is needed at a SORT codomain in section 8b, where it gives
    the last shape of [no_junk_at_ind].

    It costs one input beyond section 7's: the substitution congruence for the
    specification conversion at a sort index, [cumulSpec0_subst0_sort] of
    Conversion/PCUICAlgoConvSubst.v, which moves [tca_Prod]'s codomain
    comparison under the instantiation.  That is why section 8 takes
    [cumul_typing_gaps] where section 7 takes the weaker
    [SpecTypedStatement]: the same record discharges both, through
    [cumulSpec0_typing].

    What it does NOT use is [telescope_chain_app].  The route the tree already
    had, [arity_reach_not_sort_of_telescope], goes through it and through
    [ind_arity_upto_not_sort], because [ind_arity_upto] relates a term to a
    SYNTACTIC telescope through a [Chain] and so needs injectivity of [tProd]
    ALONG a chain to survive [ar_app].  [arity_norm] relates nothing to
    anything syntactic and no chain appears in it, so one-step injectivity,
    which is Property 1 itself, is enough.

    ** 6. And validity's residue, in section 9

    Section 9 proves [PCUICIndSpine.telescope_chain_app], which is validity's
    residue: (G5), (G2a), [IndParamsStatement] and the eight files that used
    to assume [ValidityProjStatement] all converge on it.  The tree reaches it
    already, through PCUICTelescopeChain.v and Conversion/PCUICChainProdInj.v,
    and the point of doing it again is what drops out: (O8) at a sort index,
    (O3) at both checking layers, [no_sort_at_sProp] and [letin_sort_inv] are
    none of them used.  What is left is Property 1, (O2), [WhnfOfStatement]
    (which is not a gap), [cumul_typing_gaps] and [relevance_exclusive].

    The route matters.  [chain_tProd_inj], which the existing one goes
    through, concludes a chain in the EXTENDED context [Γ ,, vass na0 A0];
    accumulating it means moving each step's codomain relation out of that
    step's own [Γ ,, vass nk Ak], and the two domains are related by a CHAIN,
    so no single context conversion makes the move; section 13 makes it one
    declaration at a time instead and proves [chain_tProd_inj] too.
    [telescope_chain_app]'s own conclusion is a chain in [Γ], to
    [B {0 := a}], so the accumulation can be done ALREADY SUBSTITUTED: each
    step's codomain relation is substituted in the very context it lives in,
    at the argument retyped along that step's own domain comparison, by the
    same [cumulSpec0_subst0_sort] section 8 uses.  No context ever moves.
    That is [chain_prod_inst], and it is the whole of the conversion content;
    [telescope_walk] beside it mentions no conversion at all.

    ** 7. Where it stops, in section 10

    Section 10 is about (O8) at types, [SpecImpliesAlgoTypeStatement], and it
    does NOT prove it.  What it proves is that Property 1 is exactly the head
    DISPATCH of the [conv_whnf] step that statement reduces to, and it closes
    the one branch that needs nothing else: [sort_chain_leq_of_inj] proves
    [sort_chain_leq], which Conversion/PCUICWhnfTypeShape.v calls the whole of
    what [cd_Sort] costs, and [cd_Sort_of_inj] closes that branch outright.

    The other three branches each need one further thing, and they are the
    three properties the reference lists BESIDE Property 1: a termination
    measure at [cd_Prod] (deep normalisation, its Property 11, stronger than
    the [Acc (cored Σ Γ)] of PCUICSN.v and not constructible from it without
    the position order of upstream's safechecker), (O8) for TERMS at
    [cd_Ind]'s argument spine (so the restriction to types is not
    self-contained), and completeness of neutral comparison at [cd_ne_type]
    (its Property 7).  The comment at section 10 spells each out.

    ** 8. The cleanup pass, section 11

    Sections 7 to 10 each ran the same argument by hand: propagate a weak head
    normal SHAPE along a chain of [Cumul] steps, using the no-confusion half
    of Property 1 at each step.  The induction itself is now made ONCE, beside
    [conv_agree_of], as [chain_propagate] and [chain_propagate_back]; five
    arguments in this file are instances of it, and each supplies only its own
    closure lemma, "Property 1 moves this invariant across an agreement".
    Section 11 supplies the payload-free instance, by reading the four shapes
    off a term's head as a VALUE ([shape_of]) so that agreement composes by
    transitivity of equality; [chain_shape] is then three lines, and four
    further statements fall out of it and of section 8:

    - [no_type_former_at_prod] of Conversion/PCUICNoBlock.v, one of that
      file's five progress residues;
    - the PAIR [ind_arity_upto_not_sort] and [ind_arity_upto_tProd_inv] of
      Conversion/PCUICTypeShape.v, so the route that file takes to (O4)'s
      [hConstr] is closed as well as the [arity_reach] one section 8a takes.
      The first is at once from section 8, [ind_arity_upto] landing inside
      [arity_reach]; the second does not follow that way and comes from
      SECTION 9 instead, being [telescope_chain_app] at the inductive
      codomain;
    - [no_sort_at_sProp] of Conversion/PCUICSortRelevance.v, the [hSort] of
      five files, where again it is the INJECTIVITY half that does the work:
      the chain accumulates a [compare_sort Σ Cumul] out of [Sort.super s],
      and no [sType] is below [Sort.sProp];
    - [no_junk_at_ind] of Conversion/PCUICNoBlock.v, once REPAIRED.  That
      statement as written is FALSE, its guard reading the HEAD of the subject
      and so holding of a beta redex; section 11d says why, and proves the
      repair, [no_junk_at_whnf_ind], from the four shapes, three of them there
      and the fourth in section 8b.

    ** 9. The third member of the telescope family, section 12

    [PCUICConstructSpine.ind_telescope_chain_ind] is what
    [telescope_chain_app] and [ind_arity_upto_tProd_inv] are at the INDUCTIVE
    codomain, and it is the one of the three that does NOT go through section
    9: it is not about instantiating a product but about reading the two ends
    of a chain, so it is [chain_propagate] at an invariant that carries a
    payload.  The assumption count comes from [chain_shape], the inductive's
    NAME from [tca_Ind] which shares it between the two sides by construction,
    and the argument list's LENGTH from [conv_spine_length].  Nothing there
    asks the two universe INSTANCES to agree, and nothing could: [cumul_Ind]
    compares them positionwise at [Conv] and does not make them equal, which
    is exactly the restriction that statement records.

    ** 10. The last two of the family, section 13

    [chain_rigid_not_tProd] and [chain_tProd_inj] of PCUICTelescopeChain.v are
    what that file reduces [telescope_chain_app] to, and
    Conversion/PCUICChainProdInj.v proves them from (O8) at a sort index, (O3)
    at both checking layers, [no_sort_at_sProp] and [cumul_typing_gaps].
    Section 13 proves them from Property 1, so like section 9 they cost
    neither (O8) nor (O3), and [no_sort_at_sProp] is itself section 11c.

    The first is two lines of [chain_shape].  The second is the one section 9
    named as not reachable from here, and the obstruction it named was real
    but not final: the move between the extended contexts cannot be made in
    ONE jump, since the two domains are related by a chain rather than by a
    single conversion.  Between CONSECUTIVE steps they ARE related by a single
    conversion, [tca_Prod]'s own, which is exactly what
    [Typing/PCUICContextConversionTyp.context_cumulativity_cumulSpec0] asks
    for.  So the induction carries the FUNCTION that moves a judgement back to
    the fixed context and extends it by one context conversion per step: a
    chain of contexts walked one declaration at a time, the same move [Chain]
    makes on types and for the same reason.

    ** 11. The relevance certificate of an applied inductive, section 15

    [ind_relevance_certificate] of Conversion/PCUICNormalLegacy.v: an applied
    inductive whose DECLARATION announces [Relevant] is a relevant type.  It
    is what is left over by the weak head rules reading relevance off the
    declaration, as Conversion/PCUICNormal.v does, while [red1]'s
    [red_iota_rel] and [cumul_fix] still ask for the semantic certificate.

    [is_relevant] wants a SORTING, and the sort a derivation happens to end at
    is not syntactically the declared one.  What relates the two is the CHAIN
    that PCUICIndSpine.v's arity walk computes and
    [ind_app_arity_spine_chain_from_telescope] keeps:
    replaying the spine over the declared arity lands at a telescope over the
    DECLARED sort, chain-connected to the type the derivation is at.  A
    telescope with an assumption left weak head reduces to a PRODUCT, and
    [chain_shape] of section 11 says a chain preserves the head shape, so a
    telescope chain-connected to a SORT has none; with only lets left it
    reduces to the declared sort itself, a sort being closed and so untouched
    by the substitutions.  Validity supplies the one sorting the walk starts
    from, so this is Property 1 plus validity and nothing else.

    ** 12. The relevance certificate of a fixpoint, section 16

    [fix_relevance_certificate] of Conversion/PCUICNormalLegacy.v is the
    converse reading, from the semantic certificate [cumul_fix] carries to the
    operational selector [wh_fix] asks for, and it does NOT come out of
    Property 1 alone.  The rule's [Targ] is any type the recursive argument
    was assigned, and the selector reads the inductive off the fixpoint's
    declared telescope, so the two agree only once the relevance of a type is
    known to be independent of which type the argument was given.  That is
    [relevance_exclusive], which the development already carries for
    completeness, and which is the one place this file takes something that is
    not Property 1.

    What section 15 buys is the other half.  The argument's DECLARED type is
    an applied inductive, [fix_arg_ind_type] of PCUICConstructSpine.v saying
    which one, and section 15 sorts it at the sort its declaration announces;
    so an [Irrelevant] declaration would make the argument inhabit an
    irrelevant type as well as the relevant one the rule gave it, and
    [relevance_exclusive] closes the case.  At the certificate's only
    consumer, Conversion/PCUICAlgoConvComplete.v, [relevance_exclusive] is
    already assumed, so this costs that layer nothing new.

    ** 13. The recursive argument of a fixpoint, sections 17 and 18

    [fix_arg_ind_type] of PCUICConstructSpine.v, which the previous section
    took as a hypothesis, is [wf_fixpoint] read through the spine.  The guard
    condition does not look at the application at all: [check_one_fix] walks
    the fixpoint's DECLARED type, smashes the telescope it finds, and reads
    the recursive argument's inductive off position [rarg] of that smashed
    context.  What has to be shown is that the argument the application
    actually supplies sits at the same place.

    The walk is the same arity walk as section 11, at a [tFix] head instead of
    a [tInd] one, so section 17 first repeats PCUICIndSpine.v's [ind_app_type]
    as [fix_app_type]: only [type_Fix], [type_App] and [type_Cumul] conclude
    at a subject of that shape.  Its conclusion is a fixpoint's body type,
    which is not rigid, so [telescope_chain_app] had to be weakened to ask for
    a rigid conclusion OR a telescope with an assumption left; the fixpoint
    side supplies the second disjunct, since it is still walking.

    The spine is then cut where the guard condition cut the telescope.
    Counting says the outer segment holds exactly [rarg + 1] assumptions, so
    [arity_spine_subslet] turns the walk over it into a substitution, and
    [smash_context_acc] identifies its head with the declaration at position
    [rarg] of the smashed whole.  That declaration is an assumption, so the
    substitution's head is the typing of the supplied argument, at the very
    inductive [check_one_fix] named.

    Section 18 then restates the two certificates with everything derivable
    discharged: validity, which PCUICValidityFull.v proves on this branch, and
    [fix_arg_ind_type] itself, whose [telescope_chain_app] premise is section
    9's theorem.  What is left in their types is the global residues, and
    [relevance_exclusive] for the fixpoint certificate alone. *)

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICEquality PCUICCumulativitySpec PCUICTyping
     PCUICGlobalEnv PCUICClosedTyp PCUICContextConversionTyp.
(** [PCUICNormal] first: both it and [PCUICNormalLegacy] define [whnf],
    [whne] and [whred1], and this file is about the LEGACY ones. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal.
From MetaRocq.PCUIC Require Import
     PCUICNormalLegacy PCUICAlgoConv PCUICAlgoConvProps
     PCUICOpenStatements PCUICTypeShape PCUICWhnfTypeShape PCUICCumulTyping
     PCUICRecordEta PCUICAlgoConvSubst PCUICValidity PCUICValidityCase
     PCUICIndSpine PCUICSortRelevance PCUICValidityProj PCUICValidityFull
     PCUICWfUniverses PCUICNoBlock PCUICConstructSpine PCUICTelescopeChain
     PCUICWeakeningEnvTyp PCUICSigmaCalculus.

From Stdlib Require Import ssreflect ssrbool Lia.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

(* ========================================================================== *)
(** * 1. The four ways two weak head normal TYPES may agree                   *)
(*                                                                            *)
(*  One constructor per shape of [WhnfTypeShapeStatement], carrying in each    *)
(*  case what the corresponding rule of [cumulSpec0] carries.  Reading the     *)
(*  four constructors as the possible conclusions IS the no-confusion half:    *)
(*  there is no constructor relating two different shapes.                     *)
(* ========================================================================== *)

Inductive type_ctor_agree {cf : checker_flags} (Σ : global_env_ext)
    (Γ : context) (pb : conv_pb) : term -> term -> Type :=

(** Two sorts, related by [compare_sort] at the comparison direction.  This is
    [cumul_Sort]'s premise set, and it subsumes the reference's [T = U = T']:
    PCUIC has a lattice of sorts where the reference has one universe per
    level, so the two sides need not be syntactically equal. *)
| tca_Sort : forall s s',
    wf_sort Σ s -> wf_sort Σ s' ->
    compare_sort Σ pb s s' ->
    type_ctor_agree Σ Γ pb (tSort s) (tSort s')

(** Two products.  Domains at [Conv] and codomains at [pb], in the codomain's
    own context, which is [cumul_Prod] read backwards.  The binder annotations
    agree, which the reference does not have to say, its binders being
    anonymous de Bruijn. *)
| tca_Prod : forall na na' a a' b b' s1 s2,
    eq_binder_annot na na' ->
    Σ ;;; Γ ⊢ a ≤S[Conv] a' : tSort s1 ->
    Σ ;;; Γ ,, vass na a ⊢ b ≤S[pb] b' : tSort s2 ->
    type_ctor_agree Σ Γ pb (tProd na a b) (tProd na' a' b')

(** Two applications of the SAME inductive.  This is the case the reference
    states as [T = N = T'], generalised to an inductive with parameters,
    indices and a universe instance: the name [i] is shared, the instances are
    compared positionwise at [Conv] as in [cumul_Ind], and the two argument
    spines are walked together against the declared arity, so that each
    argument is compared at the type the arity gives it. *)
| tca_Ind : forall i u u' args args' s mdecl idecl,
    declared_inductive Σ i mdecl idecl ->
    consistent_instance_ext Σ mdecl.(ind_universes) u ->
    consistent_instance_ext Σ mdecl.(ind_universes) u' ->
    cmp_universe_instance (compare_universe Σ Conv) u u' ->
    conv_spine (fun Δ t v A => Σ ;;; Δ ⊢ t ≤S[Conv] v : A) (typing Σ) Γ
      (idecl.(ind_type)@[u]) args args' (tSort s) ->
    type_ctor_agree Σ Γ pb (mkApps (tInd i u) args) (mkApps (tInd i u') args')

(** Two neutrals, related at [Conv] whatever [pb] is: see the header on why
    cumulativity between neutral types degenerates to conversion.  The sort
    index of that comparison is existential, as it is in [cd_ne_type]. *)
| tca_ne : forall T T' S,
    whne Σ Γ T -> whne Σ Γ T' ->
    Σ ;;; Γ ⊢ T ≤S[Conv] T' : tSort S ->
    type_ctor_agree Σ Γ pb T T'.

Arguments tca_Sort {cf Σ Γ pb}.
Arguments tca_Prod {cf Σ Γ pb}.
Arguments tca_Ind {cf Σ Γ pb}.
Arguments tca_ne {cf Σ Γ pb}.

(* ========================================================================== *)
(** * 2. The assumption                                                       *)
(* ========================================================================== *)

(** Property 1 of the reference, in the vocabulary of this branch.

    Every variable of the conclusion is pinned by a premise, [T] and [T'] by
    their sortings and by the conversion, [pb] and [S] by the conversion.  The
    statement is NOT refutable by the beta redex of this branch's standing
    refutation ([beta_redex_not_whnf], section 6), and it is stated at a SORT
    index so that [cumul_PI] cannot fire (header, section 1). *)
Definition TypeCtorInjStatement {cf : checker_flags}
    (Σ : global_env_ext) : Type :=
  forall Γ pb T T' s s' S,
    whnf Σ Γ T -> whnf Σ Γ T' ->
    Σ ;;; Γ |- T : tSort s ->
    Σ ;;; Γ |- T' : tSort s' ->
    Σ ;;; Γ ⊢ T ≤S[pb] T' : tSort S ->
    type_ctor_agree Σ Γ pb T T'.

(* ========================================================================== *)
(** * 3. Inverting the agreement                                              *)
(*                                                                            *)
(*  One lemma, from which every no-confusion and every injectivity fact below  *)
(*  is a discrimination on the two shape equations.  Stated with the two sides *)
(*  left as variables, so that it needs no dependent elimination.              *)
(* ========================================================================== *)

Section Inversion.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma type_ctor_agree_inv {Γ pb T T'} (h : type_ctor_agree Σ Γ pb T T') :
  ((∑ s s', (T = tSort s) × (T' = tSort s') × compare_sort Σ pb s s')
   + (∑ na na' a a' b b',
        (T = tProd na a b) × (T' = tProd na' a' b') × eq_binder_annot na na'
        × (∑ s1, Σ ;;; Γ ⊢ a ≤S[Conv] a' : tSort s1)
        × (∑ s2, Σ ;;; Γ ,, vass na a ⊢ b ≤S[pb] b' : tSort s2)))
  + ((∑ i u u' args args',
        (T = mkApps (tInd i u) args) × (T' = mkApps (tInd i u') args')
        × cmp_universe_instance (compare_universe Σ Conv) u u'
        × (∑ mdecl idecl s,
             declared_inductive Σ i mdecl idecl
             × conv_spine (fun Δ t v A => Σ ;;; Δ ⊢ t ≤S[Conv] v : A) (typing Σ)
                 Γ (idecl.(ind_type)@[u]) args args' (tSort s)))
     + (whne Σ Γ T × whne Σ Γ T'
        × (∑ S, Σ ;;; Γ ⊢ T ≤S[Conv] T' : tSort S))).
Proof using Type.
  destruct h as [s s' ws ws' cs
                |na na' a a' b b' s1 s2 ea ha hb
                |i u u' args args' s mdecl idecl hd cu cu' cmp sp
                |T0 T0' S hne hne' hc].
  - left. left. exists s, s'. split; [reflexivity|]. split; [reflexivity|].
    exact cs.
  - left. right. exists na, na', a, a', b, b'.
    split; [reflexivity|]. split; [reflexivity|]. split; [exact ea|].
    split; [exists s1; exact ha|]. exists s2. exact hb.
  - right. left. exists i, u, u', args, args'.
    split; [reflexivity|]. split; [reflexivity|]. split; [exact cmp|].
    exists mdecl, idecl, s. split; [exact hd|]. exact sp.
  - right. right. split; [exact hne|]. split; [exact hne'|].
    exists S. exact hc.
Qed.

(** The LEFT shape alone, which is the form [WhnfTypeShapeStatement] takes. *)
Lemma type_ctor_agree_shape {Γ pb T T'} :
  type_ctor_agree Σ Γ pb T T' ->
  ((∑ s0, T = tSort s0) + (∑ na A0 B0, T = tProd na A0 B0))
  + ((∑ i univ args, T = mkApps (tInd i univ) args) + whne Σ Γ T).
Proof using Type.
  destruct 1 as [s s' ? ? ?|na na' a a' b b' s1 s2 ? ? ?
                |i u u' args args' s mdecl idecl ? ? ? ? ?|T0 T0' S hne ? ?].
  - left. left. exists s. reflexivity.
  - left. right. exists na, a, b. reflexivity.
  - right. left. exists i, u, args. reflexivity.
  - right. right. exact hne.
Qed.

(** The two syntactic discriminations the shape equations need, beyond
    [discriminate]: an applied inductive is an application as soon as its spine
    is non-empty, so the equations against it go through [mkApps_nisApp]. *)
Lemma tSort_not_mkApps_tInd {s i u args} :
  tSort s = mkApps (tInd i u) args -> False.
Proof using Type.
  intro e. destruct (mkApps_nisApp (eq_sym e) eq_refl) as [e' _]. discriminate e'.
Qed.

Lemma tProd_not_mkApps_tInd {na a b i u args} :
  tProd na a b = mkApps (tInd i u) args -> False.
Proof using Type.
  intro e. destruct (mkApps_nisApp (eq_sym e) eq_refl) as [e' _]. discriminate e'.
Qed.

End Inversion.

(* ========================================================================== *)
(** * 4. Injectivity                                                          *)
(*                                                                            *)
(*  The positive half of the property: when the two sides DO have the same     *)
(*  head, the components are related.                                          *)
(* ========================================================================== *)

Section Injectivity.
Context {cf : checker_flags} {Σ : global_env_ext}.
Context (hInj : TypeCtorInjStatement Σ).

(** Injectivity of [tProd], on the domain and on the codomain.  This is the
    reference's second case, and the ONE-STEP instance of [chain_tProd_inj] of
    PCUICTelescopeChain.v. *)
Lemma inj_tProd {Γ pb na na' a a' b b' s s' S} :
  Σ ;;; Γ |- tProd na a b : tSort s ->
  Σ ;;; Γ |- tProd na' a' b' : tSort s' ->
  Σ ;;; Γ ⊢ tProd na a b ≤S[pb] tProd na' a' b' : tSort S ->
  eq_binder_annot na na'
  × (∑ s1, Σ ;;; Γ ⊢ a ≤S[Conv] a' : tSort s1)
  × (∑ s2, Σ ;;; Γ ,, vass na a ⊢ b ≤S[pb] b' : tSort s2).
Proof using hInj.
  intros h1 h2 hc.
  destruct (type_ctor_agree_inv
              (hInj Γ pb _ _ s s' S (whnf_tProd Σ Γ na a b)
                    (whnf_tProd Σ Γ na' a' b') h1 h2 hc))
    as [[H|H]|[H|H]].
  - destruct H as [s0 [s1 [e _]]]. discriminate e.
  - destruct H as [na0 [na0' [a0 [a0' [b0 [b0' [e [e' [ea [hd hcod]]]]]]]]]].
    noconf e. noconf e'. split; [exact ea|]. split; [exact hd|]. exact hcod.
  - destruct H as [i [u [u' [args [args' [e _]]]]]].
    exfalso. exact (tProd_not_mkApps_tInd e).
  - destruct H as [hne _]. exfalso. exact (whne_tProd_False hne).
Qed.

(** Injectivity at a sort: the reference's first case at [U], here with the
    sorts only related and not equal, cumulativity being present. *)
Lemma inj_tSort {Γ pb s0 s1 s s' S} :
  Σ ;;; Γ |- tSort s0 : tSort s ->
  Σ ;;; Γ |- tSort s1 : tSort s' ->
  Σ ;;; Γ ⊢ tSort s0 ≤S[pb] tSort s1 : tSort S ->
  compare_sort Σ pb s0 s1.
Proof using hInj.
  intros h1 h2 hc.
  destruct (type_ctor_agree_inv
              (hInj Γ pb _ _ s s' S (whnf_tSort Σ Γ s0) (whnf_tSort Σ Γ s1)
                    h1 h2 hc))
    as [[H|H]|[H|H]].
  - destruct H as [s2 [s3 [e [e' cs]]]]. noconf e. noconf e'. exact cs.
  - destruct H as [na [na' [a [a' [b [b' [e _]]]]]]]. discriminate e.
  - destruct H as [i [u [u' [args [args' [e _]]]]]].
    exfalso. exact (tSort_not_mkApps_tInd e).
  - destruct H as [hne _]. exfalso. exact (whne_tSort_False hne).
Qed.

(** Injectivity at an applied inductive: the generalisation of the reference's
    [T = N = T'] to an inductive with parameters, indices and a universe
    instance.  The inductive NAME is shared; what replaces syntactic equality
    of the rest is the positionwise comparison of the instances and the spine
    walked against the declared arity. *)
Lemma inj_tInd {Γ pb i i' u u' args args' s s' S} :
  Σ ;;; Γ |- mkApps (tInd i u) args : tSort s ->
  Σ ;;; Γ |- mkApps (tInd i' u') args' : tSort s' ->
  Σ ;;; Γ ⊢ mkApps (tInd i u) args ≤S[pb] mkApps (tInd i' u') args' : tSort S ->
  (i = i')
  × cmp_universe_instance (compare_universe Σ Conv) u u'
  × (∑ mdecl idecl s0,
       declared_inductive Σ i mdecl idecl
       × conv_spine (fun Δ t v A => Σ ;;; Δ ⊢ t ≤S[Conv] v : A) (typing Σ)
           Γ (idecl.(ind_type)@[u]) args args' (tSort s0)).
Proof using hInj.
  intros h1 h2 hc.
  destruct (type_ctor_agree_inv
              (hInj Γ pb _ _ s s' S (whnf_tInd Σ Γ i u args)
                    (whnf_tInd Σ Γ i' u' args') h1 h2 hc))
    as [[H|H]|[H|H]].
  - destruct H as [s2 [s3 [e _]]]. exfalso. exact (tSort_not_mkApps_tInd (eq_sym e)).
  - destruct H as [na [na' [a [a' [b [b' [e _]]]]]]].
    exfalso. exact (tProd_not_mkApps_tInd (eq_sym e)).
  - destruct H as [j [v [v' [l [l' [e [e' [cmp rest]]]]]]]].
    destruct (mkApps_eq_inj (eq_sym e) eq_refl eq_refl) as [ej el].
    destruct (mkApps_eq_inj (eq_sym e') eq_refl eq_refl) as [ej' el'].
    noconf ej. noconf ej'. subst l l'.
    split; [reflexivity|]. split; [exact cmp|]. exact rest.
  - destruct H as [hne _]. exfalso. exact (whne_tInd_False hne).
Qed.

End Injectivity.

(* ========================================================================== *)
(** * 5. No-confusion, and what it subsumes                                   *)
(* ========================================================================== *)

Section NoConfusion.
Context {cf : checker_flags} {Σ : global_env_ext}.
Context (hInj : TypeCtorInjStatement Σ).

(** The no-confusion half in one statement: two convertible weak head normal
    types have the SAME shape, among the four that a type may have.  Every
    individual "an [X] is not a [Y]" below is a discrimination on this. *)
Lemma conv_type_same_head {Γ pb T T' s s' S} :
  whnf Σ Γ T -> whnf Σ Γ T' ->
  Σ ;;; Γ |- T : tSort s ->
  Σ ;;; Γ |- T' : tSort s' ->
  Σ ;;; Γ ⊢ T ≤S[pb] T' : tSort S ->
  ((∑ s0 s1, (T = tSort s0) × (T' = tSort s1))
   + (∑ na na' a a' b b', (T = tProd na a b) × (T' = tProd na' a' b')))
  + ((∑ i u u' args args',
        (T = mkApps (tInd i u) args) × (T' = mkApps (tInd i u') args'))
     + (whne Σ Γ T × whne Σ Γ T')).
Proof using hInj.
  intros w w' h1 h2 hc.
  destruct (type_ctor_agree_inv (hInj Γ pb T T' s s' S w w' h1 h2 hc))
    as [[H|H]|[H|H]].
  - destruct H as [s0 [s1 [e [e' _]]]]. left. left. exists s0, s1. now split.
  - destruct H as [na [na' [a [a' [b [b' [e [e' _]]]]]]]].
    left. right. exists na, na', a, a', b, b'. now split.
  - destruct H as [i [u [u' [args [args' [e [e' _]]]]]]].
    right. left. exists i, u, u', args, args'. now split.
  - destruct H as [hne [hne' _]]. right. right. now split.
Qed.

(** A sort is not a product. *)
Lemma no_conf_sort_prod {Γ pb s0 na a b s s' S} :
  Σ ;;; Γ |- tSort s0 : tSort s ->
  Σ ;;; Γ |- tProd na a b : tSort s' ->
  Σ ;;; Γ ⊢ tSort s0 ≤S[pb] tProd na a b : tSort S -> False.
Proof using hInj.
  intros h1 h2 hc.
  destruct (conv_type_same_head (whnf_tSort Σ Γ s0) (whnf_tProd Σ Γ na a b)
              h1 h2 hc) as [[H|H]|[H|H]].
  - destruct H as [s1 [s2 [_ e]]]. discriminate e.
  - destruct H as [na0 [na0' [a0 [a0' [b0 [b0' [e _]]]]]]]. discriminate e.
  - destruct H as [i [u [u' [args [args' [e _]]]]]].
    exact (tSort_not_mkApps_tInd e).
  - destruct H as [hne _]. exact (whne_tSort_False hne).
Qed.

(** A sort is not an applied inductive. *)
Lemma no_conf_sort_ind {Γ pb s0 i u args s s' S} :
  Σ ;;; Γ |- tSort s0 : tSort s ->
  Σ ;;; Γ |- mkApps (tInd i u) args : tSort s' ->
  Σ ;;; Γ ⊢ tSort s0 ≤S[pb] mkApps (tInd i u) args : tSort S -> False.
Proof using hInj.
  intros h1 h2 hc.
  destruct (conv_type_same_head (whnf_tSort Σ Γ s0) (whnf_tInd Σ Γ i u args)
              h1 h2 hc) as [[H|H]|[H|H]].
  - destruct H as [s1 [s2 [_ e]]]. exact (tSort_not_mkApps_tInd (eq_sym e)).
  - destruct H as [na0 [na0' [a0 [a0' [b0 [b0' [e _]]]]]]]. discriminate e.
  - destruct H as [j [v [v' [l [l' [e _]]]]]]. exact (tSort_not_mkApps_tInd e).
  - destruct H as [hne _]. exact (whne_tSort_False hne).
Qed.

(** A product is not an applied inductive.  With [no_conf_sort_ind] this is
    [chain_rigid_not_tProd] of PCUICTelescopeChain.v read at one step, the two
    [rigid_concl] shapes being exactly a sort and an applied inductive. *)
Lemma no_conf_prod_ind {Γ pb na a b i u args s s' S} :
  Σ ;;; Γ |- tProd na a b : tSort s ->
  Σ ;;; Γ |- mkApps (tInd i u) args : tSort s' ->
  Σ ;;; Γ ⊢ tProd na a b ≤S[pb] mkApps (tInd i u) args : tSort S -> False.
Proof using hInj.
  intros h1 h2 hc.
  destruct (conv_type_same_head (whnf_tProd Σ Γ na a b) (whnf_tInd Σ Γ i u args)
              h1 h2 hc) as [[H|H]|[H|H]].
  - destruct H as [s1 [s2 [e _]]]. discriminate e.
  - destruct H as [na0 [na0' [a0 [a0' [b0 [b0' [_ e]]]]]]].
    exact (tProd_not_mkApps_tInd (eq_sym e)).
  - destruct H as [j [v [v' [l [l' [e _]]]]]]. exact (tProd_not_mkApps_tInd e).
  - destruct H as [hne _]. exact (whne_tProd_False hne).
Qed.

(** A type with a canonical head is not convertible to a NEUTRAL one.  This is
    the half of no-confusion that the reference's Corollary 3, classification
    of normal forms, is proved from. *)
Lemma no_conf_sort_ne {Γ pb s0 T' s s' S} :
  whne Σ Γ T' ->
  Σ ;;; Γ |- tSort s0 : tSort s ->
  Σ ;;; Γ |- T' : tSort s' ->
  Σ ;;; Γ ⊢ tSort s0 ≤S[pb] T' : tSort S -> False.
Proof using hInj.
  intros hne h1 h2 hc.
  destruct (conv_type_same_head (whnf_tSort Σ Γ s0) (whnf_ne Σ Γ T' hne)
              h1 h2 hc) as [[H|H]|[H|H]].
  - destruct H as [s1 [s2 [_ e]]]. subst T'. exact (whne_tSort_False hne).
  - destruct H as [na0 [na0' [a0 [a0' [b0 [b0' [e _]]]]]]]. discriminate e.
  - destruct H as [j [v [v' [l [l' [e _]]]]]]. exact (tSort_not_mkApps_tInd e).
  - destruct H as [hne0 _]. exact (whne_tSort_False hne0).
Qed.

Lemma no_conf_prod_ne {Γ pb na a b T' s s' S} :
  whne Σ Γ T' ->
  Σ ;;; Γ |- tProd na a b : tSort s ->
  Σ ;;; Γ |- T' : tSort s' ->
  Σ ;;; Γ ⊢ tProd na a b ≤S[pb] T' : tSort S -> False.
Proof using hInj.
  intros hne h1 h2 hc.
  destruct (conv_type_same_head (whnf_tProd Σ Γ na a b) (whnf_ne Σ Γ T' hne)
              h1 h2 hc) as [[H|H]|[H|H]].
  - destruct H as [s1 [s2 [e _]]]. discriminate e.
  - destruct H as [na0 [na0' [a0 [a0' [b0 [b0' [_ e]]]]]]].
    subst T'. exact (whne_tProd_False hne).
  - destruct H as [j [v [v' [l [l' [e _]]]]]]. exact (tProd_not_mkApps_tInd e).
  - destruct H as [hne0 _]. exact (whne_tProd_False hne0).
Qed.

Lemma no_conf_ind_ne {Γ pb i u args T' s s' S} :
  whne Σ Γ T' ->
  Σ ;;; Γ |- mkApps (tInd i u) args : tSort s ->
  Σ ;;; Γ |- T' : tSort s' ->
  Σ ;;; Γ ⊢ mkApps (tInd i u) args ≤S[pb] T' : tSort S -> False.
Proof using hInj.
  intros hne h1 h2 hc.
  destruct (conv_type_same_head (whnf_tInd Σ Γ i u args) (whnf_ne Σ Γ T' hne)
              h1 h2 hc) as [[H|H]|[H|H]].
  - destruct H as [s1 [s2 [e _]]]. exact (tSort_not_mkApps_tInd (eq_sym e)).
  - destruct H as [na0 [na0' [a0 [a0' [b0 [b0' [e _]]]]]]].
    exact (tProd_not_mkApps_tInd (eq_sym e)).
  - destruct H as [j [v [v' [l [l' [_ e]]]]]]. subst T'.
    exact (whne_tInd_False hne).
  - destruct H as [hne0 _]. exact (whne_tInd_False hne0).
Qed.

(** ** What the assumption subsumes

    [WhnfTypeShapeStatement] of Conversion/PCUICOpenStatements.v, which
    Conversion/PCUICWhnfTypeShape.v derives from [arity_reach_not_sort] and
    [no_prod_chain_to_sort], is the REFLEXIVE instance of this assumption: read
    it at [T' := T] with [cumul_Refl] supplying the conversion, and the four
    constructors of [type_ctor_agree] give the four shapes directly.

    So a consumer that assumes Property 1 does not have to assume the shape
    statement as well, and the two residues the shape statement reduces to are
    subsumed by it, not additional to it. *)
Theorem whnf_type_shape_of_inj : WhnfTypeShapeStatement Σ.
Proof using hInj.
  intros Γ A s w hA.
  exact (type_ctor_agree_shape
           (hInj Γ Conv A A s s s w w hA hA
                 (@cumul_Refl _ typing Σ Γ Conv A (tSort s) hA))).
Qed.

End NoConfusion.

(* ========================================================================== *)
(** * 6. The standing refutation of this branch does not apply                *)
(*                                                                            *)
(*  Every hypothesis added on this branch is run against the beta redex of     *)
(*  section 2 of PCUICPiInjectivity.v, which refutes any statement whose       *)
(*  source is universally quantified: [cumul_beta] connects an arbitrary redex *)
(*  to an arbitrary contractum, so the source cannot be assumed rigid.  Here   *)
(*  the source is required to be a weak head normal form, and a redex is not   *)
(*  one.  The head of [tApp (tLambda na A t) a] is the lambda, and a normal    *)
(*  form whose head is a lambda IS that lambda ([whnf_tLambda_inv]), which an  *)
(*  application is not.                                                        *)
(* ========================================================================== *)

Section NotRefutable.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma beta_redex_not_whnf {Γ na A t a} :
  whnf Σ Γ (tApp (tLambda na A t) a) -> False.
Proof using Type.
  intro w.
  pose proof (e := whnf_tLambda_inv (na := na) (A := A) (b := t) w eq_refl).
  discriminate e.
Qed.

End NotRefutable.

(* ========================================================================== *)
(** * 7. Discharging [no_prod_chain_to_sort]                                  *)
(*                                                                            *)
(*  [no_prod_chain_to_sort] of Conversion/PCUICWhnfTypeShape.v is the LAMBDA   *)
(*  residue of [WhnfTypeShapeStatement]: a lambda's type is a product up to a  *)
(*  chain of [Conv] steps ([lam_type]), and what has to be refuted is that    *)
(*  such a chain reaches a SORT.  That file calls it the one thing the shape   *)
(*  statement costs which is not already assumed.                              *)
(*                                                                            *)
(*  Property 1 does not give it outright, and the reason is the one the        *)
(*  header's last paragraph names: the chain's INTERMEDIATE terms are          *)
(*  arbitrary, while the assumption speaks only of two terms that are already  *)
(*  weak head normal.  What closes the gap is weak head normalisation and      *)
(*  (O2), and nothing else:                                                    *)
(*                                                                            *)
(*  - [WhnfOfStatement], which is NOT a gap of this development: it is         *)
(*    [red_typed_to_whnf_whnf] of Conversion/PCUICNoBlock.v;                   *)
(*  - [Whred1CumulSpecAtStatement], (O2), that a strategy step is a            *)
(*    conversion;                                                             *)
(*  - [SpecTypedStatement], that the two sides of a conversion are typed at    *)
(*    its index, which is [cumulSpec0_typing] of PCUICCumulTyping.v;           *)
(*  - [relevance_exclusive], which is what makes [whred1] deterministic and so *)
(*    the weak head normal form unique.                                        *)
(*                                                                            *)
(*  The argument is then one induction with one invariant: the weak head       *)
(*  normal form of every term on the chain is a PRODUCT.  Property 1 is what   *)
(*  carries the invariant across a step, by its no-confusion half, and the     *)
(*  endpoint fails it because a sort is already normal and is not a product.   *)
(* ========================================================================== *)

Section ProdNotSort.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hTest : IrrelevantCaseTestConsistent Σ).
Context (hInj : TypeCtorInjStatement Σ).
Context (hO2 : Whred1CumulSpecAtStatement Σ).
Context (hWhnf : WhnfOfStatement Σ).
Context (hTyped : SpecTypedStatement Σ).

(** (O2) iterated along a whole [red_typed] sequence.  The same three lines as
    [red_typed_spec] of Conversion/PCUICAlgoConvSound.v, over (O2) taken as a
    hypothesis rather than over the four hypotheses that file proves it from. *)
Lemma red_typed_conv {Γ A t u} :
  red_typed typing Σ Γ A t u -> Σ ;;; Γ ⊢ t ≤S[Conv] u : A.
Proof using wfΣ hO2.
  induction 1 as [t ht|t v w ht r _ ih].
  - now apply cumul_Refl.
  - eapply cumul_Trans; [exact (typing_closed_context ht)| |exact ih].
    exact (hO2 Γ t v A ht r).
Qed.

Lemma red_typed_end {Γ A t u} :
  red_typed typing Σ Γ A t u -> Σ ;;; Γ |- u : A.
Proof using Type. induction 1; assumption. Qed.

(** Property 1 for types that are NOT already normal: reduce both sides first
    and read the assumption at the two normal forms.  The three conversions
    compose at the SAME index [tSort s], so [cumul_Trans] suffices and no
    [Chain] is needed; that is what makes this step cheap where the chain
    statements of PCUICTelescopeChain.v are not. *)
Lemma conv_whnf_agree {Γ pb X Y s X' Y'} :
  Σ ;;; Γ |- X : tSort s -> Σ ;;; Γ |- Y : tSort s ->
  Σ ;;; Γ ⊢ X ≤S[pb] Y : tSort s ->
  red_typed typing Σ Γ (tSort s) X X' -> whnf Σ Γ X' ->
  red_typed typing Σ Γ (tSort s) Y Y' -> whnf Σ Γ Y' ->
  type_ctor_agree Σ Γ pb X' Y'.
Proof using wfΣ hO2 hInj.
  intros hX hY hc rX wX rY wY.
  pose proof (cX := red_typed_conv rX).
  pose proof (cY := red_typed_conv rY).
  pose proof (cl := typing_closed_context hX).
  assert (c1 : Σ ;;; Γ ⊢ X' ≤S[pb] X : tSort s)
    by (eapply cumul_Sym; exact cX).
  assert (c2 : Σ ;;; Γ ⊢ Y ≤S[pb] Y' : tSort s)
    by (eapply cumul_Sym; eapply cumul_Sym; exact cY).
  refine (hInj Γ pb X' Y' s s s wX wY (red_typed_end rX) (red_typed_end rY) _).
  eapply cumul_Trans; [exact cl|exact c1|].
  eapply cumul_Trans; [exact cl|exact hc|exact c2].
Qed.

(** The invariant.  Carried as a [whred] and not as a [red_typed], because the
    sort at which a [lam_type] step is taken changes from step to step while
    the reduction sequence does not depend on it at all. *)
Definition whred_prod (Γ : context) (T : term) : Type :=
  ∑ na A B, whred (Σ := Σ) Γ T (tProd na A B).

Lemma lam_type_whred_prod {Γ T} : lam_type Σ Γ T -> whred_prod Γ T.
Proof using wfΣ hTest hInj hO2 hWhnf hTyped.
  induction 1 as [na A B|A B s h ih hc].
  - exists na, A, B. exact (whred_refl Γ (tProd na A B)).
  - destruct ih as [na0 [A0 [B0 rA]]].
    destruct (hTyped Γ Conv A B (tSort s) hc) as [hA hB].
    destruct (hWhnf Γ (tSort s) A hA) as [A' [rA' wA']].
    destruct (hWhnf Γ (tSort s) B hB) as [B' [rB' wB']].
    (* the normal form of [A] is the product the induction hypothesis names *)
    pose proof (e := whnf_unique (wfΣ := wfΣ) (hTest := hTest)
                       (red_typed_whred rA') wA' rA (whnf_tProd Σ Γ na0 A0 B0)).
    subst A'.
    (* and no-confusion moves that shape across the step *)
    destruct (type_ctor_agree_inv (conv_whnf_agree hA hB hc rA' wA' rB' wB'))
      as [[H|H]|[H|H]].
    + destruct H as [s1 [s2 [e1 _]]]. discriminate e1.
    + destruct H as [n1 [n2 [a1 [a2 [b1 [b2 [_ [e2 _]]]]]]]].
      subst B'. exists n2, a2, b2. exact (red_typed_whred rB').
    + destruct H as [i [u [u' [args [args' [e1 _]]]]]].
      exfalso. exact (tProd_not_mkApps_tInd e1).
    + destruct H as [hne _]. exfalso. exact (whne_tProd_False hne).
Qed.

(** So the endpoint cannot be a sort: a sort is already normal, and weak head
    normal forms are unique. *)
Theorem no_prod_chain_to_sort_of_inj : no_prod_chain_to_sort (Σ := Σ).
Proof using wfΣ hTest hInj hO2 hWhnf hTyped.
  intros Γ S h.
  destruct (lam_type_whred_prod h) as [na [A [B r]]].
  pose proof (e := whnf_unique (wfΣ := wfΣ) (hTest := hTest)
                     (whred_refl Γ (tSort S)) (whnf_tSort Σ Γ S)
                     r (whnf_tProd Σ Γ na A B)).
  discriminate e.
Qed.

(** And with it the statement it was the residue of. *)
Corollary no_lambda_at_sort_of_inj : no_lambda_at_sort (Σ := Σ).
Proof using wfΣ hTest hInj hO2 hWhnf hTyped.
  exact (no_lambda_at_sort_from no_prod_chain_to_sort_of_inj).
Qed.

End ProdNotSort.

(* ========================================================================== *)
(** * 8. Discharging [arity_reach_not_sort]                                   *)
(*                                                                            *)
(*  [arity_reach_not_sort] of PCUICRecordEta.v is the OTHER residue of         *)
(*  [WhnfTypeShapeStatement], and the larger one: a constructor spine, a bare  *)
(*  cofixpoint and a cofixpoint spine all reduce to it, so five files assume   *)
(*  it.  [arity_reach] is the closure of "a telescope over an inductive        *)
(*  spine" under the two moves the typing rules make, converting at a sort     *)
(*  ([ar_step]) and instantiating a head product ([ar_app]), and the residue   *)
(*  says such a term is never a sort.                                          *)
(*                                                                            *)
(*  ** Why the invariant of section 7 does not work here                       *)
(*                                                                            *)
(*  There the invariant was "the weak head normal form of this term is a       *)
(*  product", and it survived every step because a [lam_type] chain has no     *)
(*  step that looks under a binder.  [ar_app] does: from [tProd na A B] it     *)
(*  moves to [B {0 := a}], and "the weak head normal form is not a sort" is    *)
(*  simply FALSE across it, [tProd na A (tSort s)] being a counterexample.     *)
(*  The invariant has to say something about the product's CODOMAIN, and so    *)
(*  has to be recursive.                                                       *)
(*                                                                            *)
(*  ** The invariant                                                           *)
(*                                                                            *)
(*  [tele_norm P Σ Γ T]: the weak head normal form of [T] satisfies [P], or it *)
(*  is a product every instance of whose codomain is again [tele_norm P].      *)
(*  This is "types classify normal forms" for the classes of types these       *)
(*  families produce, stated as an inductive rather than as a recursive        *)
(*  function because the recursion is on the derivation and not on the term.   *)
(*                                                                            *)
(*  It is PARAMETERISED by the codomain because two instances are needed, and  *)
(*  they are the two [rigid_concl] shapes: [ind_concl] here, for               *)
(*  [arity_reach_not_sort], and [sort_concl] in section 8b, for the last shape *)
(*  of [no_junk_at_ind].  All the generic argument asks of [P] is three        *)
(*  things: that it is a weak head normal form, that it survives a             *)
(*  substitution, and that Property 1 carries it across an agreement.          *)
(*                                                                            *)
(*  It is NOT [ind_arity_upto] of Conversion/PCUICTypeShape.v: that one        *)
(*  relates [T] to a SYNTACTIC telescope through a [Chain], which is why it    *)
(*  needs [ind_arity_upto_tProd_inv], injectivity of [tProd] along a chain,    *)
(*  to survive [ar_app].  Here nothing is related to anything syntactic and    *)
(*  no chain appears, so no chain injectivity is needed; what replaces it is   *)
(*  one-step injectivity, which is Property 1 itself.                          *)
(*                                                                            *)
(*  ** What it costs                                                           *)
(*                                                                            *)
(*  Beyond Property 1, section 7's inputs plus ONE more: the substitution      *)
(*  congruence for the specification conversion at a sort index, which moves   *)
(*  the codomain comparison of [tca_Prod] under the instantiation.  That is    *)
(*  [cumulSpec0_subst0_sort] of Conversion/PCUICAlgoConvSubst.v, PROVED there, *)
(*  and it is why this section takes [cumul_typing_gaps] where section 7 takes *)
(*  the weaker [SpecTypedStatement]: the same record discharges both, through  *)
(*  [cumulSpec0_typing].                                                       *)
(*                                                                            *)
(*  In particular [telescope_chain_app] is NOT used.  The route the tree       *)
(*  already had, [arity_reach_not_sort_of_telescope], goes through it and      *)
(*  through [ind_arity_upto_not_sort]; this one goes through neither.          *)
(* ========================================================================== *)

(** The invariant, parameterised by the CODOMAIN the telescope ends at.  Two
    instances are used, and they are the two [rigid_concl] shapes: a telescope
    over an applied INDUCTIVE (section 8a, for [arity_reach_not_sort]) and a
    telescope over a SORT (section 8b, for the last instance of
    [no_junk_at_ind]).  Everything between the definition and the two
    instantiations is the same argument, so it is made once. *)
Definition ind_concl (C : term) : Type := ∑ i u l, C = mkApps (tInd i u) l.
Definition sort_concl (C : term) : Type := ∑ s, C = tSort s.

Inductive tele_norm {cf : checker_flags} (P : term -> Type)
    (Σ : global_env_ext) (Γ : context) : term -> Type :=
| tn_base T C : whred (Σ := Σ) Γ T C -> P C -> tele_norm P Σ Γ T
| tn_prod T na A B :
    whred (Σ := Σ) Γ T (tProd na A B) ->
    (forall a, Σ ;;; Γ |- a : A -> tele_norm P Σ Γ (B {0 := a})) ->
    tele_norm P Σ Γ T.

(** Property 1 at the two weak head normal forms of a conversion, packaged so
    that both sides' reduction sequences come out with it.  Section 7's
    [conv_whnf_agree] does the work; this only supplies its inputs.  Every
    section from here on uses it. *)
Section ConvAgree.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hInj : TypeCtorInjStatement Σ).
Context (hO2 : Whred1CumulSpecAtStatement Σ).
Context (hWhnf : WhnfOfStatement Σ).
Context (gaps : cumul_typing_gaps Σ).

Lemma conv_agree_of {Γ pb X Y s} :
  Σ ;;; Γ ⊢ X ≤S[pb] Y : tSort s ->
  ∑ X' Y', (whred (Σ := Σ) Γ X X') × whnf Σ Γ X'
         × (whred (Σ := Σ) Γ Y Y') × whnf Σ Γ Y'
         × type_ctor_agree Σ Γ pb X' Y'.
Proof using wfΣ gaps hInj hO2 hWhnf.
  intro hc.
  destruct (cumulSpec0_typing Σ wfΣ gaps Γ pb X Y (tSort s) hc) as [hX hY].
  destruct (hWhnf Γ (tSort s) X hX) as [X' [rX wX]].
  destruct (hWhnf Γ (tSort s) Y hY) as [Y' [rY wY]].
  exists X', Y'.
  split; [exact (red_typed_whred rX)|]. split; [exact wX|].
  split; [exact (red_typed_whred rY)|]. split; [exact wY|].
  exact (conv_whnf_agree hInj hO2 hX hY hc rX wX rY wY).
Qed.

End ConvAgree.

(** ** Propagating an invariant along a chain

    Five arguments in this file are the same induction: walk a [Chain] of
    [Conv] steps, and at each step read Property 1 at the two weak head
    normal forms and move an invariant across the agreement.  What differs
    between them is only what the invariant CARRIES, and that is where the
    content is: the shape alone (section 11), the shape plus a [compare_sort]
    bound (11c), plus the inductive's name and its spine's length (12), plus a
    domain chain and a context move (13), plus an instantiated codomain chain
    (section 9).

    So the induction is made once, in the two directions the clients use.
    [chain_propagate] carries an invariant that refers to the chain's SOURCE
    forward to its target; [chain_propagate_back] carries one that refers to
    its TARGET back to the source.  Each client then proves one closure lemma,
    "Property 1 moves this invariant across an agreement", and that lemma is
    the whole of what it has to say. *)

Section ChainPropagate.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hTest : IrrelevantCaseTestConsistent Σ).
Context (hInj : TypeCtorInjStatement Σ).
Context (hO2 : Whred1CumulSpecAtStatement Σ).
Context (hWhnf : WhnfOfStatement Σ).
Context (gaps : cumul_typing_gaps Σ).

Lemma chain_propagate {Γ} (I : term -> Type)
  (hI : forall X Y, type_ctor_agree Σ Γ Conv X Y -> I X -> I Y)
  {X T} (ch : Chain Σ Γ X T) :
  forall X', whred (Σ := Σ) Γ X X' -> whnf Σ Γ X' -> I X' ->
  ∑ T', (whred (Σ := Σ) Γ T T') × whnf Σ Γ T' × I T'.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  induction ch as [X|X Z T st ch IH]; intros X' rX wX iX.
  - exists X'. split; [exact rX|]. split; [exact wX|exact iX].
  - destruct st as [ss hc].
    destruct (conv_agree_of hInj hO2 hWhnf gaps hc)
      as [X'' [Z' [rX'' [wX'' [rZ [wZ ag]]]]]].
    pose proof (e := whnf_unique (wfΣ := wfΣ) (hTest := hTest) rX'' wX'' rX wX).
    subst X''.
    exact (IH Z' rZ wZ (hI X' Z' ag iX)).
Qed.

Lemma chain_propagate_back {Γ} (I : term -> Type)
  (hI : forall X Y, type_ctor_agree Σ Γ Conv X Y -> I Y -> I X)
  {X T} (ch : Chain Σ Γ X T) :
  forall T', whred (Σ := Σ) Γ T T' -> whnf Σ Γ T' -> I T' ->
  ∑ X', (whred (Σ := Σ) Γ X X') × whnf Σ Γ X' × I X'.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  induction ch as [X|X Z T st ch IH]; intros T' rT wT iT.
  - exists T'. split; [exact rT|]. split; [exact wT|exact iT].
  - destruct (IH T' rT wT iT) as [Z' [rZ [wZ iZ]]].
    destruct st as [ss hc].
    destruct (conv_agree_of hInj hO2 hWhnf gaps hc)
      as [X' [Z'' [rX [wX [rZ' [wZ' ag]]]]]].
    pose proof (e := whnf_unique (wfΣ := wfΣ) (hTest := hTest) rZ' wZ' rZ wZ).
    subst Z''.
    exists X'. split; [exact rX|]. split; [exact wX|].
    exact (hI X' Z' ag iZ).
Qed.

End ChainPropagate.

(** ** The two codomains, and the three facts the generic argument needs of
    one: that it is a weak head normal form, that it survives a substitution,
    and that Property 1 carries it from one side of an agreement to the
    other. *)
Section Concl.
Context {cf : checker_flags} {Σ : global_env_ext}.

Lemma ind_concl_intro i u l : ind_concl (mkApps (tInd i u) l).
Proof using Type. exists i, u, l. reflexivity. Qed.

Lemma sort_concl_intro s : sort_concl (tSort s).
Proof using Type. exists s. reflexivity. Qed.

Lemma ind_concl_whnf Γ C : ind_concl C -> whnf Σ Γ C.
Proof using Type. intros [i [u [l ->]]]. exact (whnf_tInd Σ Γ i u l). Qed.

Lemma sort_concl_whnf Γ C : sort_concl C -> whnf Σ Γ C.
Proof using Type. intros [s ->]. exact (whnf_tSort Σ Γ s). Qed.

Lemma ind_concl_subst l k C : ind_concl C -> ind_concl (subst l k C).
Proof using Type.
  intros [i [u [args ->]]]. exists i, u, (map (subst l k) args).
  rewrite subst_mkApps. reflexivity.
Qed.

Lemma sort_concl_subst l k C : sort_concl C -> sort_concl (subst l k C).
Proof using Type. intros [s ->]. exists s. reflexivity. Qed.

Lemma ind_concl_agree Γ pb X Y :
  type_ctor_agree Σ Γ pb X Y -> ind_concl X -> ind_concl Y.
Proof using Type.
  intros ag [i [u [l e]]]. subst X.
  destruct (type_ctor_agree_inv ag) as [[H|H]|[H|H]].
  - destruct H as [s1 [s2 [e1 _]]].
    exfalso. exact (tSort_not_mkApps_tInd (eq_sym e1)).
  - destruct H as [n1 [n2 [a1 [a2 [b1 [b2 [e1 _]]]]]]].
    exfalso. exact (tProd_not_mkApps_tInd (eq_sym e1)).
  - destruct H as [j [v [v' [ll [ll' [_ [e2 _]]]]]]]. exists j, v', ll'. exact e2.
  - destruct H as [hne _]. exfalso. exact (whne_tInd_False hne).
Qed.

Lemma sort_concl_agree Γ pb X Y :
  type_ctor_agree Σ Γ pb X Y -> sort_concl X -> sort_concl Y.
Proof using Type.
  intros ag [s e]. subst X.
  destruct (type_ctor_agree_inv ag) as [[H|H]|[H|H]].
  - destruct H as [s1 [s2 [_ [e2 _]]]]. exists s2. exact e2.
  - destruct H as [n1 [n2 [a1 [a2 [b1 [b2 [e1 _]]]]]]]. discriminate e1.
  - destruct H as [j [v [v' [ll [ll' [e1 _]]]]]].
    exfalso. exact (tSort_not_mkApps_tInd e1).
  - destruct H as [hne _]. exfalso. exact (whne_tSort_False hne).
Qed.

End Concl.

(** ** The generic argument, once *)
Section TeleNorm.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hTest : IrrelevantCaseTestConsistent Σ).
Context (hInj : TypeCtorInjStatement Σ).
Context (hO2 : Whred1CumulSpecAtStatement Σ).
Context (hWhnf : WhnfOfStatement Σ).
Context (gaps : cumul_typing_gaps Σ).
Context {P : term -> Type}.
Context (hPwhnf : forall Γ C, P C -> whnf Σ Γ C).
Context (hPsubst : forall l k C, P C -> P (subst l k C)).
Context (hPagree : forall Γ pb X Y, type_ctor_agree Σ Γ pb X Y -> P X -> P Y).

(** Inversion with the subject left a variable, as in section 3. *)
Lemma tele_norm_inv {Γ T} (h : tele_norm P Σ Γ T) :
  (∑ C, whred (Σ := Σ) Γ T C × P C)
  + (∑ na A B, whred (Σ := Σ) Γ T (tProd na A B)
               × (forall a, Σ ;;; Γ |- a : A -> tele_norm P Σ Γ (B {0 := a}))).
Proof using Type.
  destruct h as [T0 C r hP|T0 na A B r f].
  - left. exists C. split; [exact r|exact hP].
  - right. exists na, A, B. split; [exact r|exact f].
Qed.

(** Prefixing a strategy step: the weak head normal form does not move. *)
Lemma tele_norm_step {Γ T V} :
  Σ ;;; Γ |- T ⇝w V -> tele_norm P Σ Γ V -> tele_norm P Σ Γ T.
Proof using Type.
  intros st h. destruct h as [T0 C r hP|T0 na A B r f].
  - eapply tn_base; [econstructor; eassumption|exact hP].
  - eapply tn_prod; [econstructor; eassumption|exact f].
Qed.

(** The base: a telescope over such a codomain.  The induction is on the
    LENGTH of the telescope, not on the telescope itself, because a [tLetIn]
    binder zeta-reduces into a telescope that is substituted and so is not a
    sub-list of the original one.  It is also where the codomain has to
    survive a substitution. *)
Lemma tele_norm_telescope_n {Γ} (n : nat) :
  forall Δ C, #|Δ| <= n -> P C -> tele_norm P Σ Γ (it_mkProd_or_LetIn Δ C).
Proof using hPsubst.
  induction n as [|n IH]; intros Δ C hn hP.
  - destruct Δ as [|d Δ']; [|cbn in hn; lia].
    cbn. eapply tn_base; [exact (whred_refl Γ _)|exact hP].
  - destruct Δ as [|d Δ' _] using rev_ind.
    + cbn. eapply tn_base; [exact (whred_refl Γ _)|exact hP].
    + rewrite it_mkProd_or_LetIn_app. rewrite length_app in hn. cbn in hn.
      destruct d as [dna [db|] dty]; cbn.
      * (* a let binder: one zeta step into a shorter telescope *)
        eapply tele_norm_step; [apply wh_zeta|].
        rewrite /subst1 subst_it_mkProd_or_LetIn.
        apply IH; [rewrite subst_context_length; lia|exact (hPsubst _ _ _ hP)].
      * (* an assumption: already a product, and its codomain is shorter *)
        eapply tn_prod; [exact (whred_refl Γ _)|].
        intros a ha.
        rewrite /subst1 subst_it_mkProd_or_LetIn.
        apply IH; [rewrite subst_context_length; lia|exact (hPsubst _ _ _ hP)].
Qed.

Lemma tele_norm_telescope {Γ Δ C} :
  P C -> tele_norm P Σ Γ (it_mkProd_or_LetIn Δ C).
Proof using hPsubst.
  intro hP. exact (tele_norm_telescope_n #|Δ| Δ C (le_n _) hP).
Qed.

(** A subject that is ALREADY normal is one of the two shapes on the nose. *)
Lemma tele_norm_whnf {Γ T} :
  tele_norm P Σ Γ T -> whnf Σ Γ T -> P T + (∑ na A B, T = tProd na A B).
Proof using wfΣ hTest hPwhnf.
  intros h w. destruct (tele_norm_inv h) as [[C [r hP]]|[na [A [B [r _]]]]].
  - left. rewrite (whnf_unique (wfΣ := wfΣ) (hTest := hTest)
                     (whred_refl Γ T) w r (hPwhnf Γ C hP)). exact hP.
  - right. exists na, A, B.
    exact (whnf_unique (wfΣ := wfΣ) (hTest := hTest)
             (whred_refl Γ T) w r (whnf_tProd Σ Γ na A B)).
Qed.

(** The invariant is stable under conversion.  This is where Property 1 is
    used, once per shape, and where the substitution congruence moves the
    codomain comparison under the instantiation. *)
Lemma tele_norm_conv {Γ X} (h : tele_norm P Σ Γ X) :
  forall pb Y s, Σ ;;; Γ ⊢ X ≤S[pb] Y : tSort s -> tele_norm P Σ Γ Y.
Proof using wfΣ gaps hInj hO2 hWhnf hPwhnf hPagree hTest.
  induction h as [X C r hP|X na A B r f IHf]; intros pb Y s hc;
    destruct (conv_agree_of hInj hO2 hWhnf gaps hc)
      as [X' [Y' [rX [wX [rY [wY ag]]]]]].
  - (* the normal form of [X] is the codomain, so [Y]'s is one too *)
    pose proof (e := whnf_unique (wfΣ := wfΣ) (hTest := hTest)
                       rX wX r (hPwhnf Γ C hP)).
    subst X'. eapply tn_base; [exact rY|exact (hPagree Γ pb C Y' ag hP)].
  - (* the normal form of [X] is a product, so [Y]'s is one too, and its
       codomain is the old one substituted *)
    pose proof (e := whnf_unique (wfΣ := wfΣ) (hTest := hTest)
                       rX wX r (whnf_tProd Σ Γ na A B)).
    subst X'.
    destruct (type_ctor_agree_inv ag) as [[H|H]|[H|H]].
    + destruct H as [s1 [s2 [e1 _]]]. discriminate e1.
    + destruct H as [n1 [n2 [a1 [a2 [b1 [b2
                    [e1 [e2 [_ [[sd hd] [sc hcod]]]]]]]]]]].
      noconf e1. subst Y'.
      eapply tn_prod; [exact rY|].
      intros a ha.
      destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv A a2 (tSort sd) hd)
        as [hA _].
      assert (haA : Σ ;;; Γ |- a : A).
      { eapply type_Cumul; [exact ha|exact hA|]. apply cumul_Sym. exact hd. }
      refine (IHf a haA _ _ _ _).
      refine (cumulSpec0_subst0_sort gaps hcod _).
      apply cumul_Refl. exact haA.
    + destruct H as [j [v [v' [ll [ll' [e1 _]]]]]].
      exfalso. exact (tProd_not_mkApps_tInd e1).
    + destruct H as [hne _]. exfalso. exact (whne_tProd_False hne).
Qed.

End TeleNorm.

(** ** 8a. The instance at an inductive codomain: [arity_reach_not_sort] *)
Section CtorSpineNotSort.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hTest : IrrelevantCaseTestConsistent Σ).
Context (hInj : TypeCtorInjStatement Σ).
Context (hO2 : Whred1CumulSpecAtStatement Σ).
Context (hWhnf : WhnfOfStatement Σ).
Context (gaps : cumul_typing_gaps Σ).

(** A sort is already normal and is neither of the two shapes. *)
Lemma arity_norm_not_sort {Γ S} : tele_norm ind_concl Σ Γ (tSort S) -> False.
Proof using wfΣ hTest.
  intro h.
  destruct (tele_norm_whnf (wfΣ := wfΣ) hTest ind_concl_whnf h
              (whnf_tSort Σ Γ S)) as [[i [u [l e]]]|[na [A [B e]]]].
  - exact (tSort_not_mkApps_tInd e).
  - discriminate e.
Qed.

(** The three constructors of [arity_reach], one by one. *)
Lemma arity_reach_tele_norm {Γ T} :
  @arity_reach cf Σ Γ T -> tele_norm ind_concl Σ Γ T.
Proof using wfΣ gaps hInj hO2 hWhnf hTest.
  induction 1 as [Δ ind u l|X Y c IH st|na A B a s hprodty ha c IH].
  - exact (tele_norm_telescope ind_concl_subst (ind_concl_intro ind u l)).
  - destruct st as [ss st].
    exact (tele_norm_conv (wfΣ := wfΣ) hTest hInj hO2 hWhnf gaps
             ind_concl_whnf ind_concl_agree IH Conv Y ss st).
  - destruct (tele_norm_inv IH)
      as [[C [r [i [uu [ll e]]]]]|[n1 [A1 [B1 [r f]]]]].
    + exfalso. subst C.
      exact (tProd_not_mkApps_tInd
               (whnf_unique (wfΣ := wfΣ) (hTest := hTest)
                  (whred_refl Γ (tProd na A B)) (whnf_tProd Σ Γ na A B)
                  r (whnf_tInd Σ Γ i uu ll))).
    + pose proof (e := whnf_unique (wfΣ := wfΣ) (hTest := hTest)
                         (whred_refl Γ (tProd na A B)) (whnf_tProd Σ Γ na A B)
                         r (whnf_tProd Σ Γ n1 A1 B1)).
      noconf e. exact (f a ha).
Qed.

Theorem arity_reach_not_sort_of_inj : @arity_reach_not_sort cf Σ.
Proof using wfΣ gaps hInj hO2 hWhnf hTest.
  intros Γ S c. exact (arity_norm_not_sort (arity_reach_tele_norm c)).
Qed.

(** The three consumers the tree already derives from it. *)
Corollary no_ctor_spine_type_at_sort_of_inj : @no_ctor_spine_type_at_sort cf Σ.
Proof using wfΣ gaps hInj hO2 hWhnf hTest.
  exact (no_ctor_spine_type_at_sort_from_reach arity_reach_not_sort_of_inj).
Qed.

Corollary no_constructor_at_sort_of_inj :
  forall Γ i k u args S,
    Σ ;;; Γ |- mkApps (tConstruct i k u) args : tSort S -> False.
Proof using wfΣ gaps hInj hO2 hWhnf hTest.
  exact (no_constructor_at_sort_from_reach arity_reach_not_sort_of_inj).
Qed.

Corollary no_cofix_at_sort_of_inj :
  forall Γ mfix idx S, Σ ;;; Γ |- tCoFix mfix idx : tSort S -> False.
Proof using wfΣ gaps hInj hO2 hWhnf hTest.
  exact (no_cofix_at_sort_from_reach arity_reach_not_sort_of_inj).
Qed.

End CtorSpineNotSort.

(** ** 8b. The instance at a SORT codomain

    The same argument at the other [rigid_concl] shape, and what it buys is the
    fourth and last shape [Conversion/PCUICNoBlock.v] applies [no_junk_at_ind]
    to: an applied INDUCTIVE does not inhabit an inductive type.  (See section
    11d for the other three, and for why that statement as written is false.)

    The type of an applied inductive is generated from the declared arity by
    the two moves [type_App] and [type_Cumul] make, which is
    [ind_spine_type], the [ctor_spine_type] of Conversion/PCUICTypeShape.v at
    the other head.  [PCUICIndSpine.ind_type_arity] says the declared arity
    instantiated is a telescope over a SORT, so [tele_norm sort_concl] is the
    invariant, and a term whose weak head normal form is a sort or a product
    is not an applied inductive. *)

Lemma mkApps_tInd_eq_tApp {i u args t a} :
  mkApps (tInd i u) args = tApp t a ->
  ∑ args', (args = args' ++ [a]) × (t = mkApps (tInd i u) args').
Proof.
  induction args using rev_ind.
  - cbn. intros e. discriminate e.
  - intros e. rewrite mkApps_app in e. cbn in e. noconf e.
    exists args. split; reflexivity.
Qed.

(** Every rule but [type_Ind], [type_App] and [type_Cumul] falls to this, for
    the same reason [ctor_clash] of Conversion/PCUICTypeShape.v works: the
    subject is a former that is neither an application nor a [tInd], and
    [mkApps_nisApp] forces the spine to be empty. *)
Ltac ind_clash :=
  match goal with
  | e : _ = mkApps (tInd _ _) _ |- _ =>
      exfalso;
      let e' := fresh in
      destruct (mkApps_nisApp (eq_sym e) eq_refl) as [e' _]; discriminate e'
  end.

Inductive ind_spine_type {cf : checker_flags} (Σ : global_env_ext)
    (Γ : context) : term -> Type :=
| ist_decl ind u mdecl idecl :
    declared_inductive Σ ind mdecl idecl ->
    ind_spine_type Σ Γ (idecl.(ind_type)@[u])
| ist_app na A B a s :
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    ind_spine_type Σ Γ (tProd na A B) -> ind_spine_type Σ Γ (B {0 := a})
| ist_conv A B s :
    ind_spine_type Σ Γ A ->
    @cumulSpec0 _ typing Σ Γ Conv A B (tSort s) ->
    ind_spine_type Σ Γ B.

Lemma typing_ind_spine_type {cf : checker_flags} {Σ : global_env_ext} {Γ t T}
  (H : Σ ;;; Γ |- t : T) :
  forall i u args, t = mkApps (tInd i u) args -> ind_spine_type Σ Γ T.
Proof.
  induction H; intros i0 u0 sp Heq; try ind_clash.
  - (* type_App: the spine loses its last argument, and [ist_app] puts it back *)
    destruct (mkApps_tInd_eq_tApp (eq_sym Heq)) as [sp' [_ e]].
    eapply ist_app; [eassumption|eassumption|].
    exact (IHtyping2 i0 u0 sp' e).
  - (* type_Ind: the base case, verbatim *)
    eapply ist_decl; eassumption.
  - (* type_Cumul *)
    eapply ist_conv; [exact (IHtyping1 i0 u0 sp Heq)|eassumption].
Qed.

Section IndSpineNotInd.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hTest : IrrelevantCaseTestConsistent Σ).
Context (hInj : TypeCtorInjStatement Σ).
Context (hO2 : Whred1CumulSpecAtStatement Σ).
Context (hWhnf : WhnfOfStatement Σ).
Context (gaps : cumul_typing_gaps Σ).

(** The three constructors of [ind_spine_type], one by one, exactly as
    [arity_reach_tele_norm] does for [arity_reach]. *)
Lemma ind_spine_type_tele_norm {Γ T} :
  ind_spine_type Σ Γ T -> tele_norm sort_concl Σ Γ T.
Proof using wfΣ gaps hInj hO2 hWhnf hTest.
  induction 1 as [ind u mdecl idecl decli|na A B a s hprodty ha c IH
                 |A B s c IH hc].
  - rewrite (ind_type_arity (wfΣ := wfΣ) (u := u) decli).
    exact (tele_norm_telescope sort_concl_subst (sort_concl_intro _)).
  - destruct (tele_norm_inv IH) as [[C [r [ss e]]]|[n1 [A1 [B1 [r f]]]]].
    + exfalso. subst C.
      pose proof (e := whnf_unique (wfΣ := wfΣ) (hTest := hTest)
                         (whred_refl Γ (tProd na A B)) (whnf_tProd Σ Γ na A B)
                         r (whnf_tSort Σ Γ ss)).
      discriminate e.
    + pose proof (e := whnf_unique (wfΣ := wfΣ) (hTest := hTest)
                         (whred_refl Γ (tProd na A B)) (whnf_tProd Σ Γ na A B)
                         r (whnf_tProd Σ Γ n1 A1 B1)).
      noconf e. exact (f a ha).
  - exact (tele_norm_conv (wfΣ := wfΣ) hTest hInj hO2 hWhnf gaps
             sort_concl_whnf sort_concl_agree IH Conv B s hc).
Qed.

Lemma sort_norm_not_ind {Γ i u args} :
  tele_norm sort_concl Σ Γ (mkApps (tInd i u) args) -> False.
Proof using wfΣ hTest.
  intro h.
  destruct (tele_norm_whnf (wfΣ := wfΣ) hTest sort_concl_whnf h
              (whnf_tInd Σ Γ i u args)) as [[ss e]|[na [A [B e]]]].
  - exact (tSort_not_mkApps_tInd (eq_sym e)).
  - exact (tProd_not_mkApps_tInd (eq_sym e)).
Qed.

Theorem no_tInd_at_ind {Γ i u args ind' u' args'} :
  Σ ;;; Γ |- mkApps (tInd i u) args : mkApps (tInd ind' u') args' -> False.
Proof using wfΣ gaps hInj hO2 hWhnf hTest.
  intro h.
  exact (sort_norm_not_ind
           (ind_spine_type_tele_norm
              (typing_ind_spine_type h i u args eq_refl))).
Qed.

End IndSpineNotInd.

(* ========================================================================== *)
(** * 9. Discharging [telescope_chain_app]                                    *)
(*                                                                            *)
(*  [PCUICIndSpine.telescope_chain_app] is validity's residue: (G5), (G2a)     *)
(*  and [IndParamsStatement] all converge on it.  The tree reaches it two ways *)
(*  already, and both go through CHAINS: PCUICTelescopeChain.v reduces it to   *)
(*  [chain_tProd_inj], [chain_rigid_not_tProd] and [letin_sort_inv], and       *)
(*  Conversion/PCUICChainProdInj.v proves the first two, from (O8) at a sort   *)
(*  index, (O3) at both checking layers, [no_sort_at_sProp] and                *)
(*  [cumul_typing_gaps].                                                       *)
(*                                                                            *)
(*  This section reaches it from Property 1 instead, and the point is what     *)
(*  drops out: (O8), (O3) at both layers and [no_sort_at_sProp] are not used.  *)
(*                                                                            *)
(*  ** Why [chain_tProd_inj] is not the way in from here                       *)
(*                                                                            *)
(*  [chain_tProd_inj] concludes [Chain Σ (Γ ,, vass na0 A0) D0 B], a chain in  *)
(*  the EXTENDED context.  Accumulating it along the chain means moving each   *)
(*  step's codomain relation, which [tca_Prod] delivers in that step's own     *)
(*  [Γ ,, vass nk Ak], into the fixed [Γ ,, vass na0 A0]; and the two domains  *)
(*  are related by a CHAIN, not by a single conversion, so no one context      *)
(*  conversion makes the move.  Section 13 makes it one declaration at a time  *)
(*  instead and so proves [chain_tProd_inj] after all; it is still not the way *)
(*  in here, because the accumulation below needs no context move at all.      *)
(*                                                                            *)
(*  [telescope_chain_app] does not need the extended context: its conclusion   *)
(*  is a chain to [B {0 := a}], in [Γ].  So the accumulation is done ALREADY   *)
(*  SUBSTITUTED, and each step's codomain relation is substituted in the very  *)
(*  context it lives in, by [cumulSpec0_subst0_sort] at the argument [a]       *)
(*  retyped at that step's own domain.  No context ever has to move.  That is  *)
(*  [chain_prod_inst] below, and it is the whole of the conversion content.    *)
(*                                                                            *)
(*  ** The two halves                                                          *)
(*                                                                            *)
(*  [telescope_walk] is the other half and mentions no conversion: it walks    *)
(*  the telescope's leading [tLetIn] binders by zeta, which is the same        *)
(*  induction on the LENGTH as [arity_norm_telescope] of section 8, and        *)
(*  produces the [arity_spine] and the weak head reduction sequence together.  *)
(*  [whnf_unique] then identifies the product it stops at with the one         *)
(*  [chain_prod_inst] produces, and the two halves meet.                       *)
(*                                                                            *)
(*  [letin_sort_inv] is NOT needed.  [arity_spine_def] does carry the let's    *)
(*  body typed at a sort in the extended context, which is what that           *)
(*  statement provides and what inversion of [type_LetIn] does not; but for a  *)
(*  TELESCOPE the sort can be read off the body's own SHAPE instead, which is  *)
(*  [telescope_sorted], and the walk's right branch carries the one hypothesis *)
(*  that makes it apply.  See the note above [telescope_sorted].                *)
(* ========================================================================== *)

Section TelescopeSorted.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** ** The fragment of [letin_sort_inv] the walk actually needs

    [arity_spine_def] carries the let's body typed at a SORT in the extended
    context, and [type_LetIn] only gives it typed at SOMETHING.  Closing that
    gap for an arbitrary body is [letin_sort_inv], which
    PCUICTelescopeChain.v proves as [letin_sort_inv_of] by substitution
    congruence, a file this one does not import.

    For a TELESCOPE the gap does not have to be closed, because the body's
    sort can be read off its own SHAPE instead of off its type.  A telescope
    with at least one assumption re-derives its own [type_Prod] at the
    outermost assumption, and every [tLetIn] above it is re-typed by
    [type_LetIn] at the sort the induction hands back, plus one [cumul_zeta]
    step to turn [tLetIn na b A (tSort s)] into [tSort s].  The induction
    bottoms out at the outermost assumption and so never reaches the
    codomain, which is why the hypothesis "at least one assumption" is exactly
    what makes it go through and why the empty telescope, where the codomain
    could be an applied inductive, is vacuous.

    So [letin_sort_inv] is not a hypothesis of this section.  The walk's right
    branch, the only one that builds an [arity_spine], carries
    [context_assumptions Δ <> 0] for this to be applied to, and the left
    branch, where the telescope stops at its rigid codomain, needs nothing. *)

Lemma typing_tLetIn_body {Γ' t T} (H : Σ ;;; Γ' |- t : T) :
  forall na b A D, t = tLetIn na b A D ->
  ∑ A', Σ ;;; Γ' ,, vdef na b A |- D : A'.
Proof using wfΣ.
  induction H; intros na0 b0 A0 D0 elet; try discriminate elet.
  - noconf elet. eexists. eassumption.
  - exact (IHtyping1 wfΣ na0 b0 A0 D0 elet).
Qed.

Lemma telescope_sorted (n : nat) :
  forall Γ' Δ C T, #|Δ| <= n -> context_assumptions Δ <> 0 ->
  Σ ;;; Γ' |- it_mkProd_or_LetIn Δ C : T ->
  ∑ s', Σ ;;; Γ' |- it_mkProd_or_LetIn Δ C : tSort s'.
Proof using wfΣ.
  induction n as [|n IH]; intros Γ' Δ C T hn hass hty.
  - destruct Δ as [|d Δ']; [cbn in hass; lia|cbn in hn; lia].
  - destruct Δ as [|d Δ' _] using rev_ind.
    + cbn in hass. lia.
    + rewrite it_mkProd_or_LetIn_app in hty |- *.
      rewrite length_app in hn. cbn in hn.
      rewrite context_assumptions_app in hass. cbn in hass.
      destruct d as [dna [db|] dty]; cbn in hass, hty |- *.
      * (* a let binder: re-type the body by the induction, then zeta *)
        destruct (typing_tLetIn_body hty dna db dty
                    (it_mkProd_or_LetIn Δ' C) eq_refl) as [A'' hbody].
        assert (hn' : #|Δ'| <= n) by lia.
        assert (hass' : context_assumptions Δ' <> 0) by lia.
        destruct (IH (Γ' ,, vdef dna db dty) Δ' C A'' hn' hass' hbody)
          as [sb hB].
        pose proof (jd := inversion_LetIn_decl hty).
        pose proof (wfG := typing_wf_local hty).
        pose proof (wfGd := typing_wf_local hB).
        pose proof (wsb := typing_wf_sort wfΣ hB).
        exists sb.
        eapply type_Cumul.
        -- exact (type_LetIn _ _ _ _ _ _ _ jd hB).
        -- exact (type_Sort _ _ _ wfG wsb).
        -- exact (cumul_zeta typing Σ Γ' Conv dna dty (tSort sb) db
                    (tSort (Sort.super sb)) (Sort.super (Sort.super sb)) jd
                    (type_Sort _ _ _ wfGd wsb)
                    (type_Sort _ _ _ wfGd (wf_sort_super wsb))).
      * (* an assumption: [type_Prod] gives its own premises back *)
        destruct (prod_type_chain
                    (typing_prod_type hty dna dty
                       (it_mkProd_or_LetIn Δ' C) eq_refl))
          as [s1 [s2 [hjA [hB _]]]].
        exists (Sort.sort_of_product s1 s2).
        exact (type_Prod _ _ _ _ _ _ _ hjA hB).
Qed.

End TelescopeSorted.

Section TelescopeChain.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hTest : IrrelevantCaseTestConsistent Σ).
Context (hInj : TypeCtorInjStatement Σ).
Context (hO2 : Whred1CumulSpecAtStatement Σ).
Context (hWhnf : WhnfOfStatement Σ).
Context (gaps : cumul_typing_gaps Σ).

(** ** The telescope walk

    Zeta down the leading let binders until a product appears or the rigid
    codomain does, carrying the [arity_spine] and the reduction together.  The
    induction is on the LENGTH of the telescope, for the reason given at
    [arity_norm_telescope_n]: a let binder zeta-reduces into a telescope that
    is substituted and so is not a sub-list of the original. *)
Lemma telescope_walk {Γ} (n : nat) :
  forall Δ C s0, #|Δ| <= n ->
  (rigid_concl C + (context_assumptions Δ <> 0)) ->
  Σ ;;; Γ |- it_mkProd_or_LetIn Δ C : tSort s0 ->
  (∑ C', whred (Σ := Σ) Γ (it_mkProd_or_LetIn Δ C) C' × rigid_concl C')
  + (∑ nb Ab Bb,
       (context_assumptions Δ <> 0)
       × whred (Σ := Σ) Γ (it_mkProd_or_LetIn Δ C) (tProd nb Ab Bb)
       × (forall a, Σ ;;; Γ |- a : Ab ->
            arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ C) [a] (Bb {0 := a}))).
Proof using wfΣ hO2 gaps.
  induction n as [|n IH]; intros Δ C s0 hn hrig hty.
  - destruct Δ as [|d Δ']; [|cbn in hn; lia].
    destruct hrig as [hrig|hass]; [|cbn in hass; exact (match hass eq_refl with end)].
    left. exists C. split; [exact (whred_refl Γ C)|exact hrig].
  - destruct Δ as [|d Δ' _] using rev_ind.
    + destruct hrig as [hrig|hass];
        [|cbn in hass; exact (match hass eq_refl with end)].
      left. exists C. split; [exact (whred_refl Γ C)|exact hrig].
    + rewrite it_mkProd_or_LetIn_app in hty |- *.
      rewrite length_app in hn. cbn in hn.
      destruct d as [dna [db|] dty]; cbn in hty |- *.
      * (* a let binder: one zeta step into a shorter telescope *)
        set (B := it_mkProd_or_LetIn Δ' C) in *.
        pose proof (jd := inversion_LetIn_decl hty).
        pose proof (st := @wh_zeta _ Σ Γ dna db dty B).
        pose proof (hred := hO2 Γ (tLetIn dna db dty B) (B {0 := db})
                              (tSort s0) hty st).
        pose proof (hty' := snd (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ hred)).
        assert (er : B {0 := db}
                   = it_mkProd_or_LetIn (subst_context [db] 0 Δ')
                       (subst [db] (#|Δ'| + 0) C)).
        { rewrite /B /subst1 subst_it_mkProd_or_LetIn. reflexivity. }
        rewrite er in hty'.
        assert (hrig' : rigid_concl (subst [db] (#|Δ'| + 0) C)
                        + (context_assumptions (subst_context [db] 0 Δ') <> 0)).
        { destruct hrig as [hr|hass];
            [left; exact (rigid_concl_subst hr)|right].
          rewrite context_assumptions_subst_context.
          rewrite context_assumptions_app in hass. cbn in hass. lia. }
        destruct (IH (subst_context [db] 0 Δ') (subst [db] (#|Δ'| + 0) C) s0
                    ltac:(rewrite subst_context_length; lia)
                    hrig' hty')
          as [[C' [rC hC']]|[nb [Ab [Bb [hass [rB hsp]]]]]].
        -- left. exists C'. split; [|exact hC'].
           econstructor; [exact st|]. rewrite er. exact rC.
        -- rewrite context_assumptions_subst_context in hass.
           destruct (typing_tLetIn_body hty dna db dty B eq_refl) as [A'' hbody].
           destruct (telescope_sorted (wfΣ := wfΣ) #|Δ'|
                       (Γ ,, vdef dna db dty) Δ' C A''
                       (le_n _) hass hbody) as [sb hB].
           right. exists nb, Ab, Bb. split.
           ++ rewrite context_assumptions_app. cbn. lia.
           ++ split.
              ** econstructor; [exact st|]. rewrite er. exact rB.
              ** intros a ha. eapply arity_spine_def; [exact jd|exact hB|].
                 rewrite er. exact (hsp a ha).
      * (* an assumption: the telescope is already a product *)
        right. exists dna, dty, (it_mkProd_or_LetIn Δ' C). split.
        -- rewrite context_assumptions_app. cbn. lia.
        -- split; [exact (whred_refl Γ _)|].
           intros a ha.
           eapply arity_spine_ass; [exact hty|exact ha|].
           exact (arity_spine_nil _ _).
Qed.

(** ** The conversion half

    A chain ending at a product starts at a term whose weak head normal form
    is a product, and the argument's instantiation of the two codomains is
    chain-connected.  Everything is carried ALREADY SUBSTITUTED, which is what
    keeps every relation in the context it was produced in. *)
(** The invariant, and the one instance of the propagation that runs BACKWARD:
    it refers to the chain's TARGET, the product the chain ends at, and is
    carried back to its source. *)
Definition prod_inst_inv (Γ : context) (a B W : term) : Type :=
  ∑ nx Ax Bx,
    (W = tProd nx Ax Bx)
    × (Σ ;;; Γ |- a : Ax)
    × Chain Σ Γ (Bx {0 := a}) (B {0 := a}).

(** The closure lemma, and the whole of what this instance has to say.  The
    argument is retyped along the step's own DOMAIN comparison, and the step's
    codomain relation is substituted at it in the very context it was produced
    in, which is why no context ever moves. *)
Lemma prod_inst_agree {Γ a B P Q} :
  type_ctor_agree Σ Γ Conv P Q ->
  prod_inst_inv Γ a B Q -> prod_inst_inv Γ a B P.
Proof using wfΣ gaps.
  intros ag [ny [Ay [By [eQ [hay chy]]]]].
  destruct (type_ctor_agree_inv ag) as [[H|H]|[H|H]].
  - destruct H as [s1 [s2 [_ [e2 _]]]]. rewrite e2 in eQ. discriminate eQ.
  - destruct H as [n1 [n2 [a1 [a2 [b1 [b2
                  [e1 [e2 [_ [[sd hd] [sc hcod]]]]]]]]]]].
    rewrite e2 in eQ. noconf eQ.
    destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv a1 Ay (tSort sd) hd)
      as [ha1ty _].
    assert (haX : Σ ;;; Γ |- a : a1).
    { eapply type_Cumul; [exact hay|exact ha1ty|]. apply cumul_Sym. exact hd. }
    exists n1, a1, b1. split; [exact e1|]. split; [exact haX|].
    eapply chain_cons; [|exact chy]. exists sc.
    refine (cumulSpec0_subst0_sort gaps hcod _).
    apply cumul_Refl. exact haX.
  - destruct H as [j [v [v' [ll [ll' [_ [e2 _]]]]]]].
    exfalso. rewrite e2 in eQ. exact (tProd_not_mkApps_tInd (eq_sym eQ)).
  - destruct H as [_ [hne _]]. exfalso. rewrite eQ in hne.
    exact (whne_tProd_False hne).
Qed.

Lemma chain_prod_inst {Γ na A B s a}
  (hprod : Σ ;;; Γ |- tProd na A B : tSort s) (ha : Σ ;;; Γ |- a : A) :
  forall X (ch : Chain Σ Γ X (tProd na A B)),
  ∑ nx Ax Bx,
    whred (Σ := Σ) Γ X (tProd nx Ax Bx)
    × (Σ ;;; Γ |- a : Ax)
    × Chain Σ Γ (Bx {0 := a}) (B {0 := a}).
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  intros X ch.
  assert (i0 : prod_inst_inv Γ a B (tProd na A B)).
  { exists na, A, B. split; [reflexivity|]. split; [exact ha|].
    exact (chain_nil _ _ _). }
  destruct (chain_propagate_back (wfΣ := wfΣ) hTest hInj hO2 hWhnf gaps
              (prod_inst_inv Γ a B) (fun P Q ag i => prod_inst_agree ag i) ch
              (tProd na A B) (whred_refl Γ _) (whnf_tProd Σ Γ na A B) i0)
    as [X' [rX [wX [nx [Ax [Bx [eX [hax chx]]]]]]]].
  subst X'. exists nx, Ax, Bx.
  split; [exact rX|]. split; [exact hax|exact chx].
Qed.

(** The two halves meet at the product the telescope stops at. *)
Theorem telescope_chain_app_of_inj : telescope_chain_app Σ.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  intros Γ Δ C na A B s a hrig ch hprod ha.
  destruct (chain_left_typed (Σ := Σ) gaps hprod ch) as [s0 hT].
  destruct (chain_prod_inst hprod ha _ ch) as [nx [Ax [Bx [rX [hax chx]]]]].
  destruct (telescope_walk #|Δ| Δ C s0 (le_n _) hrig hT)
    as [[C' [rC hC']]|[nb [Ab [Bb [_ [rB hsp]]]]]].
  - (* the telescope stops at its rigid codomain, which is not a product *)
    exfalso. destruct hC' as [[ps eC]|[ind [u [l eC]]]]; subst C'.
    + pose proof (e := whnf_unique (wfΣ := wfΣ) (hTest := hTest)
                         rC (whnf_tSort Σ Γ ps) rX (whnf_tProd Σ Γ nx Ax Bx)).
      discriminate e.
    + pose proof (e := whnf_unique (wfΣ := wfΣ) (hTest := hTest)
                         rC (whnf_tInd Σ Γ ind u l) rX (whnf_tProd Σ Γ nx Ax Bx)).
      exact (tProd_not_mkApps_tInd (eq_sym e)).
  - pose proof (e := whnf_unique (wfΣ := wfΣ) (hTest := hTest)
                       rB (whnf_tProd Σ Γ nb Ab Bb)
                       rX (whnf_tProd Σ Γ nx Ax Bx)).
    noconf e.
    exists (Bx {0 := a}). split; [exact (hsp a hax)|exact chx].
Qed.

End TelescopeChain.

(** ** And validity's residue

    [PCUICValidityFull.ind_params_of_telescope_chain] derives
    [IndParamsStatement], validity's residue, from the ENVIRONMENT-quantified
    form of the statement.  Taking the six inputs environment-quantified gives
    it, and with it (G5), (G2a) and the parameter subslet of
    [cd_eta_record]. *)

Section TelescopeChainEnv.
Context {cf : checker_flags}.
Context (hTest : forall Σ : global_env_ext, wf Σ -> IrrelevantCaseTestConsistent Σ).
Context (hInj : forall Σ : global_env_ext, wf Σ -> TypeCtorInjStatement Σ).
Context (hO2 : forall Σ : global_env_ext, wf Σ -> Whred1CumulSpecAtStatement Σ).
Context (hWhnf : forall Σ : global_env_ext, wf Σ -> WhnfOfStatement Σ).
Context (gaps : forall Σ : global_env_ext, wf Σ -> cumul_typing_gaps Σ).

Theorem telescope_chain_app_env_of_inj : @telescope_chain_app_env cf.
Proof using hTest hInj hO2 hWhnf gaps.
  intros Σ wfΣ.
  exact (telescope_chain_app_of_inj (wfΣ := wfΣ) (hTest Σ wfΣ) (hInj Σ wfΣ)
           (hO2 Σ wfΣ) (hWhnf Σ wfΣ) (gaps Σ wfΣ)).
Qed.

Corollary ind_params_of_inj {Σ : global_env_ext} {wfΣ : wf Σ} :
  @IndParamsStatement cf Σ.
Proof using hTest hInj hO2 hWhnf gaps.
  exact (ind_params_of_telescope_chain (wfΣ := wfΣ)
           telescope_chain_app_env_of_inj).
Qed.

End TelescopeChainEnv.

(* ========================================================================== *)
(** * 10. Towards (O8) at types: what Property 1 closes, and what it does not *)
(*                                                                            *)
(*  [SpecImpliesAlgoTypeStatement] of Conversion/PCUICOpenStatements.v is (O8) *)
(*  restricted to two TYPES compared at a sort:                                *)
(*                                                                            *)
(*    forall Γ pb A B s, wf_local Σ Γ ->                                       *)
(*      Σ ;;; Γ ⊢ A ≤S[pb] B : tSort s -> Σ ;;; Γ ⊢ A ≤A[pb] B : tSort s       *)
(*                                                                            *)
(*  Every algorithmic derivation is a [cc_red], so the proof reduces the type  *)
(*  and both sides to weak head normal form and then has to produce a          *)
(*  [conv_whnf] comparison of the two normal forms.  Property 1 is EXACTLY the *)
(*  head dispatch of that step: it says which of the four rules applies, and   *)
(*  it rules out the other twenty-odd.  What it does not supply is what each   *)
(*  of the four branches then needs, and those are three different things,     *)
(*  each named as its own property in the reference.                           *)
(*                                                                            *)
(*  - [tca_Sort], the [cd_Sort] branch, is CLOSED here.  Beyond the shape it   *)
(*    needs only the re-indexing bound [compare_sort Σ Conv (Sort.super s') S]*)
(*    and that is [sort_chain_leq] of Conversion/PCUICWhnfTypeShape.v, which   *)
(*    that file calls the whole of what [cd_Sort] costs.  Section 10a proves   *)
(*    it from Property 1, by the same chain propagation as sections 7 and 9,   *)
(*    and section 10b closes the branch.                                       *)
(*                                                                            *)
(*  - [tca_Prod], the [cd_Prod] branch, needs the statement AT THE COMPONENTS, *)
(*    and the recursion is not structural: the domains and the codomain are    *)
(*    subterms of the NORMAL FORMS, not of the subjects.  The MEASURE for it   *)
(*    is not missing.  The note on [AlgoReflStatement] in                      *)
(*    Conversion/PCUICOpenStatements.v already gives it, for the same          *)
(*    recursion: the lexicographic pair                                        *)
(*                                                                            *)
(*        (the ordinal height of [Acc (cored Σ Γ) t],  size t)                 *)
(*                                                                            *)
(*    which works because normalising takes at least one [whred1] step, hence  *)
(*    a [red1] step, hence strictly decreases the first component, while       *)
(*    passing to a strict subterm leaves it no larger ([red1] is a congruence, *)
(*    so a reduction out of the subterm lifts to one out of the whole of the   *)
(*    same length) and strictly decreases the second.  So what this branch     *)
(*    needs is not a measure but the recursion built over it, which is the     *)
(*    same recursion [AlgoReflStatement] stands for and which that note says   *)
(*    is blocked on INVERSION OF TYPING at a weak head normal form, not on     *)
(*    termination.                                                             *)
(*                                                                            *)
(*    An earlier draft of this comment said the measure could not be built     *)
(*    from [Acc (cored Σ Γ)] and that the position order of upstream's         *)
(*    safechecker was needed.  That was wrong, and the note above is why.      *)
(*                                                                            *)
(*  - [tca_Ind], the [cd_Ind] branch, needs (O8) for TERMS, so the restriction *)
(*    to types is NOT self-contained.  [cd_Ind] compares the two argument      *)
(*    spines by [conv_spine] at the checking layer, against the declared arity *)
(*    [idecl.(ind_type)@[u]], and the arity's successive domains are arbitrary *)
(*    types, not sorts.  [tca_Ind] delivers those comparisons at the           *)
(*    specification, so closing the branch is (O8) at each of them.            *)
(*                                                                            *)
(*  - [tca_ne], the [cd_ne_type] branch, needs COMPLETENESS OF NEUTRAL         *)
(*    COMPARISON: the rule asks for [Σ ;;; Γ ⊢ t ~↓[Conv] u ▹ M], and what is  *)
(*    available is [Σ ;;; Γ ⊢ t ≤S[Conv] u : tSort S].  That is Property 7 of  *)
(*    the reference (Property 9 at positive types), which that paper proves    *)
(*    separately from Property 1 and observes is the one its logical relation  *)
(*    does not give directly at negative types.                                *)
(*                                                                            *)
(*  So (O8) at types is not reachable from Property 1 alone, and the three     *)
(*  things missing are exactly the three the reference names beside it.  What  *)
(*  Property 1 does contribute is the dispatch and the whole of the sort       *)
(*  branch, and that is what this section proves.                              *)
(* ========================================================================== *)

Section SortChain.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hTest : IrrelevantCaseTestConsistent Σ).
Context (hInj : TypeCtorInjStatement Σ).
Context (hO2 : Whred1CumulSpecAtStatement Σ).
Context (hWhnf : WhnfOfStatement Σ).
Context (gaps : cumul_typing_gaps Σ).

(** ** 10a. [sort_chain_leq]

    A chain out of a sort stays at a sort, and the bound accumulates.  Same
    propagation as [lam_type_whred_prod] of section 7 and [chain_prod_inst] of
    section 9: the no-confusion half of Property 1 carries the shape across
    each step, and here the INJECTIVITY half carries the order relation along
    with it, which is why the conclusion is a bound and not merely a shape. *)
Lemma sort_chain_whnf {Γ s0 T} (ch : sort_chain Σ Γ s0 T) :
  ∑ sx, whred (Σ := Σ) Γ T (tSort sx) × compare_sort Σ Conv s0 sx.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  induction ch as [|A B s ch IH hc].
  - exists s0. split; [exact (whred_refl Γ _)|reflexivity].
  - destruct IH as [sa [rA cs]].
    destruct (conv_agree_of hInj hO2 hWhnf gaps hc)
      as [A' [B' [rA' [wA [rB [wB ag]]]]]].
    pose proof (e := whnf_unique (wfΣ := wfΣ) (hTest := hTest)
                       rA' wA rA (whnf_tSort Σ Γ sa)).
    subst A'.
    destruct (type_ctor_agree_inv ag) as [[H|H]|[H|H]].
    + destruct H as [s1 [s2 [e1 [e2 cs2]]]]. noconf e1. subst B'.
      exists s2. split; [exact rB|]. etransitivity; [exact cs|exact cs2].
    + destruct H as [n1 [n2 [a1 [a2 [b1 [b2 [e1 _]]]]]]]. discriminate e1.
    + destruct H as [j [v [v' [ll [ll' [e1 _]]]]]].
      exfalso. exact (tSort_not_mkApps_tInd e1).
    + destruct H as [hne _]. exfalso. exact (whne_tSort_False hne).
Qed.

Theorem sort_chain_leq_of_inj : @sort_chain_leq cf Σ.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  intros Γ s0 S ch.
  destruct (sort_chain_whnf ch) as [sx [r cs]].
  pose proof (e := whnf_unique (wfΣ := wfΣ) (hTest := hTest)
                     r (whnf_tSort Σ Γ sx)
                     (whred_refl Γ (tSort S)) (whnf_tSort Σ Γ S)).
  noconf e. exact cs.
Qed.

(** ** 10b. The [cd_Sort] branch of (O8) at types, closed

    Two weak head normal TYPES that are both sorts are related by the
    algorithmic rule outright: the comparison of the two sorts is Property 1's
    injectivity half, and the re-indexing bound the rule carries is
    [sort_chain_leq_of_inj] read at the sorting of each side, through
    [typing_sort_type] of Conversion/PCUICWhnfTypeShape.v. *)
Theorem cd_Sort_of_inj {Γ pb s0 s1 S} :
  Σ ;;; Γ |- tSort s0 : tSort S ->
  Σ ;;; Γ |- tSort s1 : tSort S ->
  Σ ;;; Γ ⊢ tSort s0 ≤S[pb] tSort s1 : tSort S ->
  Σ ;;; Γ ⊢ tSort s0 ≤D[pb] tSort s1 : tSort S.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  intros h0 h1 hc.
  apply cd_Sort.
  - exact (typing_wf_local h0).
  - exact (typing_sort_wf h0 s0 eq_refl).
  - exact (typing_sort_wf h1 s1 eq_refl).
  - exact (typing_wf_sort wfΣ h0).
  - apply (inj_tSort hInj h0 h1 (S := S)). eapply cumulSpec0_change_pb. exact hc.
  - exact (sort_chain_leq_of_inj Γ (Sort.super s1) S
             (typing_sort_type h1 s1 eq_refl)).
Qed.

End SortChain.

(* ========================================================================== *)
(** * 11. A cleanup pass: the shape of a chain, and what it closes            *)
(*                                                                            *)
(*  The induction that walks a chain is [chain_propagate], made once beside    *)
(*  [conv_agree_of].  What this section adds is the PAYLOAD-FREE instance of   *)
(*  it, and the vocabulary that makes the instance trivial: [shape_of] reads   *)
(*  the four shapes off a term's head as a VALUE, so that agreement composes   *)
(*  by transitivity of equality rather than by a sixteen case analysis.        *)
(*                                                                            *)
(*  [shape_of] reads the four shapes off a term's head as a VALUE, so that     *)
(*  agreement composes by transitivity of equality instead of by a sixteen     *)
(*  case analysis, and [chain_shape] is then three lines.  Three statements    *)
(*  the development parks fall out of it and of section 8.                     *)
(* ========================================================================== *)

Inductive tyshape := shSort | shProd | shInd | shNe.

Definition shape_of (t : term) : tyshape :=
  match head t with
  | tSort _ => shSort
  | tProd _ _ _ => shProd
  | tInd _ _ => shInd
  | _ => shNe
  end.

Section Cleanup.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hTest : IrrelevantCaseTestConsistent Σ).
Context (hInj : TypeCtorInjStatement Σ).
Context (hO2 : Whred1CumulSpecAtStatement Σ).
Context (hWhnf : WhnfOfStatement Σ).
Context (gaps : cumul_typing_gaps Σ).

Lemma shape_of_mkApps_tInd i u l : shape_of (mkApps (tInd i u) l) = shInd.
Proof using Type.
  unfold shape_of.
  rewrite (value_head_mkApps (f := tInd i u) (args := l) eq_refl). reflexivity.
Qed.

Lemma shape_of_whne {Γ t} : whne Σ Γ t -> shape_of t = shNe.
Proof using Type.
  intro h. pose proof (e := whne_not_whnf_former h). unfold shape_of.
  destruct (head t); cbn in e; try discriminate e; reflexivity.
Qed.

(** Property 1's no-confusion half, as one equation. *)
Lemma agree_shape {Γ pb X Y} :
  type_ctor_agree Σ Γ pb X Y -> shape_of X = shape_of Y.
Proof using Type.
  destruct 1 as [s s' ? ? ?|na na' a a' b b' s1 s2 ? ? ?
                |i u u' args args' s md id ? ? ? ? ?|T T' S hne hne' ?].
  - reflexivity.
  - reflexivity.
  - rewrite !shape_of_mkApps_tInd. reflexivity.
  - rewrite (shape_of_whne hne) (shape_of_whne hne'). reflexivity.
Qed.

(** And along a whole chain.  This is sections 7, 9 and 10's propagation with
    the payload forgotten: what those carry besides the shape is what makes
    each of them a separate argument. *)
Lemma chain_shape {Γ X Y} (ch : Chain Σ Γ X Y) :
  forall X' Y', whred (Σ := Σ) Γ X X' -> whnf Σ Γ X' ->
                whred (Σ := Σ) Γ Y Y' -> whnf Σ Γ Y' ->
  shape_of X' = shape_of Y'.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  intros X' Y' rX wX rY wY.
  destruct (chain_propagate (wfΣ := wfΣ) hTest hInj hO2 hWhnf gaps
              (fun W => shape_of X' = shape_of W)
              (fun A B ag e => eq_trans e (agree_shape ag)) ch X' rX wX eq_refl)
    as [Y'' [rY'' [wY'' e]]].
  rewrite (whnf_unique (wfΣ := wfΣ) (hTest := hTest) rY'' wY'' rY wY) in e.
  exact e.
Qed.

(** ** 11a. A sort and a product are not functions

    [no_type_former_at_prod] of Conversion/PCUICNoBlock.v, one of that file's
    five progress residues.  Both shapes have a SORT for a type up to a chain,
    [sort_typing_chain] for the first and [prod_type_chain] for the second, and
    a chain out of a sort does not reach a product. *)
Lemma sort_chain_Chain {Γ s0 T} : sort_chain Σ Γ s0 T -> Chain Σ Γ (tSort s0) T.
Proof using Type.
  induction 1 as [|A B s ch IH hc]; [apply chain_nil|].
  eapply chain_snoc; [exact IH|]. exists s. exact hc.
Qed.

Theorem no_type_former_at_prod_of_inj : @no_type_former_at_prod cf Σ.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  intros Γ t na A B htf h. destruct t; try discriminate htf.
  - pose proof (e := chain_shape (sort_typing_chain h _ eq_refl) _ _
                       (whred_refl Γ _) (whnf_tSort Σ Γ _)
                       (whred_refl Γ _) (whnf_tProd Σ Γ na A B)).
    discriminate e.
  - destruct (prod_type_chain (typing_prod_type h _ _ _ eq_refl))
      as [s1 [s2 [_ [_ sc]]]].
    pose proof (e := chain_shape (sort_chain_Chain sc) _ _
                       (whred_refl Γ _) (whnf_tSort Σ Γ _)
                       (whred_refl Γ _) (whnf_tProd Σ Γ na A B)).
    discriminate e.
Qed.

(** ** 11b. [ind_arity_upto_not_sort]

    The pair [ind_arity_upto_not_sort] and [ind_arity_upto_tProd_inv] of
    Conversion/PCUICTypeShape.v is what PCUICRecordEta.v replaced by the single
    [arity_reach_not_sort].  Section 8 proves the replacement, and the first of
    the pair follows from it at once: [ind_arity_upto] lands in [arity_reach]
    with no hypothesis at all, since each step of its chain is an [ar_step].

    The second of the pair does NOT follow that way, and it is worth saying
    why, because the asymmetry is the whole reason PCUICRecordEta.v made the
    replacement: [ind_arity_upto] relates its subject to a SYNTACTIC telescope
    through a chain, while [arity_reach] is the closure of the same telescopes
    under one more move, so the inclusion runs one way only and a conclusion
    phrased as an [ind_arity_upto] cannot be read off an [arity_reach].

    It follows from SECTION 9 instead, and at once.  Getting from a chain that
    ends at a product to a chain that ends at the product instantiated is
    exactly [telescope_chain_app], read at the inductive [rigid_concl]; and
    that the type the spine lands at is again a telescope over the SAME
    inductive is [PCUICIndSpine.arity_spine_ind_concl].  PCUICRecordEta.v
    already assembles the two, as [ind_arity_upto_tProd_inv_of_telescope], so
    nothing is left to do but supply section 9's theorem. *)
Lemma arity_reach_chain {Γ X T} :
  @arity_reach cf Σ Γ X -> Chain Σ Γ X T -> @arity_reach cf Σ Γ T.
Proof using Type.
  intros hX ch. induction ch as [X|X Y Z st ch IH] in hX |- *; [exact hX|].
  apply IH. destruct st as [s hc]. eapply ar_step; [exact hX|]. exists s. exact hc.
Qed.

Theorem ind_arity_upto_not_sort_of_inj : @ind_arity_upto_not_sort cf Σ.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  intros Γ S [Δ [ind [u [l ch]]]].
  exact (arity_reach_not_sort_of_inj hTest hInj hO2 hWhnf gaps Γ S
           (arity_reach_chain (ar_arity Γ Δ ind u l) ch)).
Qed.

Theorem ind_arity_upto_tProd_inv_of_inj : @ind_arity_upto_tProd_inv cf Σ.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  exact (ind_arity_upto_tProd_inv_of_telescope (wfΣ := wfΣ)
           (telescope_chain_app_of_inj (wfΣ := wfΣ) hTest hInj hO2 hWhnf gaps)).
Qed.

(** With the pair, the route Conversion/PCUICTypeShape.v takes to (O4)'s
    [hConstr] is closed as well, and not only the [arity_reach] route section
    8a takes.  The two agree, as they must. *)
Corollary no_ctor_spine_type_at_sort_of_pair : @no_ctor_spine_type_at_sort cf Σ.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  exact (no_ctor_spine_type_at_sort_from ind_arity_upto_not_sort_of_inj
           ind_arity_upto_tProd_inv_of_inj).
Qed.

(** ** 11c. [no_sort_at_sProp]

    A sort never inhabits [Sort.sProp], which is [sort_not_irrelevant] of
    Conversion/PCUICSortRelevance.v and the [hSort] of five files.  Here the
    INJECTIVITY half of Property 1 is what does the work, as in section 10a:
    the chain from [tSort (Sort.super s)] to [tSort Sort.sProp] that
    [sort_typing_chain] reads off the derivation accumulates a
    [compare_sort Σ Conv], and [Sort.super s] is a [sType], which is below no
    [sProp]. *)
(** The closure lemma: a sort stays a sort and the bound composes.  This is
    all this instance has to say; the walk itself is [chain_propagate]. *)
Lemma sort_bound_agree {Γ s0 A B} :
  type_ctor_agree Σ Γ Conv A B ->
  (∑ sa, (A = tSort sa) × compare_sort Σ Conv s0 sa) ->
  (∑ sb, (B = tSort sb) × compare_sort Σ Conv s0 sb).
Proof using Type.
  intros ag [sa [ea cs]]. subst A.
  destruct (type_ctor_agree_inv ag) as [[H|H]|[H|H]].
  - destruct H as [s1 [s2 [e1 [e2 cs2]]]]. noconf e1.
    exists s2. split; [exact e2|]. etransitivity; [exact cs|exact cs2].
  - destruct H as [n1 [n2 [a1 [a2 [b1 [b2 [e1 _]]]]]]]. discriminate e1.
  - destruct H as [j [v [v' [ll [ll' [e1 _]]]]]].
    exfalso. exact (tSort_not_mkApps_tInd e1).
  - destruct H as [hne _]. exfalso. exact (whne_tSort_False hne).
Qed.

Lemma Chain_sort_leq {Γ X T} (ch : Chain Σ Γ X T) :
  forall sx, whred (Σ := Σ) Γ X (tSort sx) ->
  ∑ sy, whred (Σ := Σ) Γ T (tSort sy) × compare_sort Σ Conv sx sy.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  intros sx rX.
  assert (i0 : ∑ sw, (tSort sx = tSort sw) × compare_sort Σ Conv sx sw).
  { exists sx. split; [reflexivity|reflexivity]. }
  destruct (chain_propagate (wfΣ := wfΣ) hTest hInj hO2 hWhnf gaps
              (fun W => ∑ sw, (W = tSort sw) × compare_sort Σ Conv sx sw)
              (fun A B ag i => sort_bound_agree ag i) ch
              (tSort sx) rX (whnf_tSort Σ Γ sx) i0)
    as [T' [rT [wT [sy [eT cs]]]]].
  subst T'. exists sy. split; [exact rT|exact cs].
Qed.

Theorem no_sort_at_sProp_of_inj : @no_sort_at_sProp cf Σ.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  intros Γ s h.
  destruct (Chain_sort_leq (sort_typing_chain h s eq_refl)
              (Sort.super s) (whred_refl Γ _)) as [sy [r cs]].
  pose proof (e := whnf_unique (wfΣ := wfΣ) (hTest := hTest)
                     r (whnf_tSort Σ Γ sy)
                     (whred_refl Γ (tSort Sort.sProp))
                     (whnf_tSort Σ Γ Sort.sProp)).
  noconf e. destruct s; cbn in cs; exact cs.
Qed.

(** ** 11d. [no_junk_at_ind], and a caution about how it is stated

    [no_junk_at_ind] of Conversion/PCUICNoBlock.v is the other ill typed shape
    residue, and AS STATED IT IS FALSE.  Its guard is [ind_junk t], which reads
    the HEAD of [t], so it holds of [tApp (tLambda na A b) a]; and a beta redex
    at an inductive type is perfectly well typed in any environment that
    declares an inductive.  The statement is therefore refutable, by the same
    redex that refutes [PCUICIndSpine.arity_spine_chain_app] in
    PCUICPiInjectivity.v.

    The REPAIR is one premise, [whnf Σ Γ t], and section 6's
    [beta_redex_not_whnf] is exactly why it is the right one.  Nothing is lost:
    Conversion/PCUICNoBlock.v applies the statement at four shapes only, and it
    proves a lemma for each ([ind_junk_tSort], [ind_junk_tProd],
    [ind_junk_tLambda] at a BARE lambda, [ind_junk_tInd]); all four are weak
    head normal forms.

    All four are proved: the first three here, and the fourth, an applied
    INDUCTIVE at an inductive type, as [no_tInd_at_ind] of section 8b.  That
    one is section 8's argument at the other codomain, which is why section 8's
    invariant is parameterised: [tele_norm sort_concl] rather than a copy.
    With the four, the repaired statement [no_junk_at_whnf_ind] is proved
    outright below. *)

Lemma no_tSort_at_ind {Γ s ind u args} :
  Σ ;;; Γ |- tSort s : mkApps (tInd ind u) args -> False.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  intro h.
  pose proof (e := chain_shape (sort_typing_chain h _ eq_refl) _ _
                     (whred_refl Γ _) (whnf_tSort Σ Γ _)
                     (whred_refl Γ _) (whnf_tInd Σ Γ ind u args)).
  rewrite shape_of_mkApps_tInd in e. discriminate e.
Qed.

Lemma no_tProd_at_ind {Γ na A B ind u args} :
  Σ ;;; Γ |- tProd na A B : mkApps (tInd ind u) args -> False.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  intro h.
  destruct (prod_type_chain (typing_prod_type h _ _ _ eq_refl))
    as [s1 [s2 [_ [_ sc]]]].
  pose proof (e := chain_shape (sort_chain_Chain sc) _ _
                     (whred_refl Γ _) (whnf_tSort Σ Γ _)
                     (whred_refl Γ _) (whnf_tInd Σ Γ ind u args)).
  rewrite shape_of_mkApps_tInd in e. discriminate e.
Qed.

Lemma no_tLambda_at_ind {Γ na A b ind u args} :
  Σ ;;; Γ |- tLambda na A b : mkApps (tInd ind u) args -> False.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  intro h.
  destruct (lam_type_whred_prod hTest hInj hO2 hWhnf
              (cumulSpec0_typing Σ wfΣ gaps)
              (typing_lam_type h na A b eq_refl))
    as [n1 [A1 [B1 r]]].
  exact (tProd_not_mkApps_tInd
           (whnf_unique (wfΣ := wfΣ) (hTest := hTest)
              r (whnf_tProd Σ Γ n1 A1 B1)
              (whred_refl Γ _) (whnf_tInd Σ Γ ind u args))).
Qed.

(** The fourth shape is [no_tInd_at_ind] of section 8b, and with it the
    REPAIRED statement is proved outright.  A weak head normal form whose head
    is one of the four IS one of the four: the neutral case is excluded because
    all four heads are [whnf_former]s, and the constructor spine, cofixpoint
    spine and primitive cases by their own heads. *)
Lemma whnf_ind_junk_shape {Γ t} :
  whnf Σ Γ t -> ind_junk t = true ->
  ((∑ s, t = tSort s) + (∑ na A B, t = tProd na A B))
  + ((∑ na A b, t = tLambda na A b) + (∑ i u l, t = mkApps (tInd i u) l)).
Proof using Type.
  intros w hj. unfold ind_junk in hj.
  destruct w as [t hn|s|na A B|na A b|i u args|i k u args|mfix idx args].
  - exfalso. pose proof (e := whne_not_whnf_former hn).
    destruct (head t); cbn in hj, e; solve [discriminate hj|discriminate e].
  - left. left. exists s. reflexivity.
  - left. right. exists na, A, B. reflexivity.
  - right. left. exists na, A, b. reflexivity.
  - right. right. exists i, u, args. reflexivity.
  - exfalso.
    rewrite (value_head_mkApps (f := tConstruct i k u) (args := args) eq_refl)
      in hj. discriminate hj.
  - exfalso.
    rewrite (value_head_mkApps (f := tCoFix mfix idx) (args := args) eq_refl)
      in hj. discriminate hj.
Qed.

(** [no_junk_at_ind] of Conversion/PCUICNoBlock.v with the one premise that
    repairs it. *)
Definition no_junk_at_whnf_ind : Type :=
  forall Γ t ind u args,
    whnf Σ Γ t -> ind_junk t = true ->
    Σ ;;; Γ |- t : mkApps (tInd ind u) args -> False.

Theorem no_junk_at_whnf_ind_of_inj : no_junk_at_whnf_ind.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  intros Γ t ind u args w hj h.
  destruct (whnf_ind_junk_shape w hj)
    as [[[s e]|[na [A [B e]]]]|[[na [A [b e]]]|[i [v [l e]]]]]; subst t.
  - exact (no_tSort_at_ind h).
  - exact (no_tProd_at_ind h).
  - exact (no_tLambda_at_ind h).
  - exact (no_tInd_at_ind (wfΣ := wfΣ) hTest hInj hO2 hWhnf gaps h).
Qed.

(** And the form the five consumers actually take. *)
Corollary sort_not_irrelevant_of_inj :
  forall (Γ : context) s, is_irrelevant typing Σ Γ (tSort s) -> False.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  exact (sort_not_irrelevant_of_no_sort_at_sProp no_sort_at_sProp_of_inj).
Qed.

End Cleanup.

(* ========================================================================== *)
(** * 12. [ind_telescope_chain_ind]: injectivity of an applied inductive      *)
(*                                                                            *)
(*  [PCUICConstructSpine.ind_telescope_chain_ind] is the third member of the   *)
(*  family [telescope_chain_app] and [ind_arity_upto_tProd_inv] belong to,     *)
(*  read at the INDUCTIVE codomain and asking for three things of a chain from *)
(*  a telescope over an inductive spine to an inductive spine: that the        *)
(*  telescope is exhausted of assumptions, that the two inductives agree, and  *)
(*  that the two argument lists have the same length.                          *)
(*                                                                            *)
(*  Unlike the other two this one does not go through [telescope_chain_app]:   *)
(*  it is not about instantiating a product but about reading the two ends of  *)
(*  a chain, so it is [chain_propagate] at an invariant that carries one.      *)
(*  The three answers come from three different places:                        *)
(*                                                                            *)
(*  - the assumption count from [chain_shape]: a telescope with an assumption  *)
(*    has a PRODUCT for a weak head normal form, and the chain's other end is  *)
(*    an inductive spine, so the shapes would disagree;                        *)
(*  - the inductive's NAME from [tca_Ind], which shares it between the two     *)
(*    sides by construction, so propagating it along the chain is one          *)
(*    [etransitivity];                                                         *)
(*  - the LENGTH from [conv_spine_length], the spines of [tca_Ind] being       *)
(*    walked together against the declared arity.                              *)
(*                                                                            *)
(*  Nothing here asks for the two universe INSTANCES to agree, and nothing     *)
(*  could: [cumul_Ind] compares them positionwise at [Conv] and does not make  *)
(*  them equal.  That is exactly the restriction the statement records.        *)
(* ========================================================================== *)

Section IndChainInj.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hTest : IrrelevantCaseTestConsistent Σ).
Context (hInj : TypeCtorInjStatement Σ).
Context (hO2 : Whred1CumulSpecAtStatement Σ).
Context (hWhnf : WhnfOfStatement Σ).
Context (gaps : cumul_typing_gaps Σ).

(** The weak head normal form of a telescope over an inductive spine, with the
    assumption count deciding which of the two shapes it is.  No typing and no
    conversion: this is the syntactic half, and it is the same induction on the
    LENGTH as [tele_norm_telescope_n] and [telescope_walk]. *)
Lemma ind_telescope_whnf {Γ} (n : nat) :
  forall Δ ind u l, #|Δ| <= n ->
  ((context_assumptions Δ = 0)
   × ∑ l', whred (Σ := Σ) Γ (it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l))
                           (mkApps (tInd ind u) l')
           × (#|l'| = #|l|))
  + ((context_assumptions Δ <> 0)
     × ∑ na A B, whred (Σ := Σ) Γ (it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l))
                                 (tProd na A B)).
Proof using Type.
  induction n as [|n IH]; intros Δ ind u l hn.
  - destruct Δ as [|d Δ']; [|cbn in hn; lia].
    left. split; [reflexivity|]. exists l. split; [exact (whred_refl Γ _)|reflexivity].
  - destruct Δ as [|d Δ' _] using rev_ind.
    + left. split; [reflexivity|].
      exists l. split; [exact (whred_refl Γ _)|reflexivity].
    + rewrite it_mkProd_or_LetIn_app. rewrite length_app in hn. cbn in hn.
      rewrite context_assumptions_app. cbn.
      destruct d as [dna [db|] dty]; cbn.
      * (* a let binder: one zeta step, and the spine is substituted *)
        assert (er : (it_mkProd_or_LetIn Δ' (mkApps (tInd ind u) l)) {0 := db}
                   = it_mkProd_or_LetIn (subst_context [db] 0 Δ')
                       (mkApps (tInd ind u)
                          (map (subst [db] (#|Δ'| + 0)) l))).
        { rewrite /subst1 subst_it_mkProd_or_LetIn subst_mkApps. reflexivity. }
        assert (hn' : #|subst_context [db] 0 Δ'| <= n)
          by (rewrite subst_context_length; lia).
        destruct (IH (subst_context [db] 0 Δ') ind u
                    (map (subst [db] (#|Δ'| + 0)) l) hn')
          as [[hass [l'' [r hlen]]]|[hass [na [A [B r]]]]].
        -- left. rewrite context_assumptions_subst_context in hass.
           split; [lia|]. exists l''. split.
           ++ econstructor; [apply wh_zeta|]. rewrite er. exact r.
           ++ rewrite hlen length_map. reflexivity.
        -- right. rewrite context_assumptions_subst_context in hass.
           split; [lia|]. exists na, A, B.
           econstructor; [apply wh_zeta|]. rewrite er. exact r.
      * (* an assumption: already a product *)
        right. split; [lia|].
        exists dna, dty, (it_mkProd_or_LetIn Δ' (mkApps (tInd ind u) l)).
        exact (whred_refl Γ _).
Qed.

(** The propagation, with the name and the length carried along.  This is
    [chain_propagate] at an invariant that carries one. *)
(** The closure lemma: an applied inductive stays one, with the SAME name and
    the same number of arguments.  The name is [tca_Ind]'s by construction and
    the length is [conv_spine_length]; this is all this instance has to say. *)
Lemma ind_spine_agree {Γ i n A B} :
  type_ctor_agree Σ Γ Conv A B ->
  (∑ v ll, (A = mkApps (tInd i v) ll) × (#|ll| = n)) ->
  (∑ v' ll', (B = mkApps (tInd i v') ll') × (#|ll'| = n)).
Proof using Type.
  intros ag [v [ll [ea hn]]]. subst A.
  destruct (type_ctor_agree_inv ag) as [[H|H]|[H|H]].
  - destruct H as [s1 [s2 [e1 _]]].
    exfalso. exact (tSort_not_mkApps_tInd (eq_sym e1)).
  - destruct H as [n1 [n2 [a1 [a2 [b1 [b2 [e1 _]]]]]]].
    exfalso. exact (tProd_not_mkApps_tInd (eq_sym e1)).
  - destruct H as [j [w [w' [mm [mm' [e1 [e2 [_ [md [id [sa [_ sp]]]]]]]]]]]].
    destruct (mkApps_eq_inj (eq_sym e1) eq_refl eq_refl) as [ej emm].
    noconf ej. subst mm.
    exists w', mm'. split; [exact e2|].
    rewrite <- (conv_spine_length sp). exact hn.
  - destruct H as [hne _]. exfalso. exact (whne_tInd_False hne).
Qed.

Lemma Chain_ind_inj {Γ X T} (ch : Chain Σ Γ X T) :
  forall i v ll, whred (Σ := Σ) Γ X (mkApps (tInd i v) ll) ->
  ∑ v' ll', whred (Σ := Σ) Γ T (mkApps (tInd i v') ll') × (#|ll'| = #|ll|).
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  intros i v ll rX.
  assert (i0 : ∑ w ww,
             (mkApps (tInd i v) ll = mkApps (tInd i w) ww) × (#|ww| = #|ll|)).
  { exists v, ll. split; [reflexivity|reflexivity]. }
  destruct (chain_propagate (wfΣ := wfΣ) hTest hInj hO2 hWhnf gaps
              (fun W => ∑ w ww, (W = mkApps (tInd i w) ww) × (#|ww| = #|ll|))
              (fun A B ag j => ind_spine_agree ag j) ch
              (mkApps (tInd i v) ll) rX (whnf_tInd Σ Γ i v ll) i0)
    as [T' [rT [wT [v' [ll' [eT hlen]]]]]].
  subst T'. exists v', ll'. split; [exact rT|exact hlen].
Qed.

Theorem ind_telescope_chain_ind_of_inj : @ind_telescope_chain_ind cf Σ.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  intros Γ Δ ind u l ind' u' l' ch.
  destruct (ind_telescope_whnf (Γ := Γ) #|Δ| Δ ind u l (le_n _))
    as [[hass [ll [r hlen]]]|[hass [na [A [B r]]]]].
  - destruct (Chain_ind_inj ch ind u ll r) as [v' [ll' [rT hlen']]].
    pose proof (e := whnf_unique (wfΣ := wfΣ) (hTest := hTest)
                       rT (whnf_tInd Σ Γ ind v' ll')
                       (whred_refl Γ _) (whnf_tInd Σ Γ ind' u' l')).
    destruct (mkApps_eq_inj e eq_refl eq_refl) as [ej ell].
    noconf ej. subst ll'.
    split; [exact hass|]. split; [reflexivity|]. rewrite <- hlen, <- hlen'.
    reflexivity.
  - (* a telescope with an assumption is a product, and the chain says it is
       an inductive application *)
    exfalso.
    pose proof (e := chain_shape hTest hInj hO2 hWhnf gaps ch _ _
                       r (whnf_tProd Σ Γ na A B)
                       (whred_refl Γ _) (whnf_tInd Σ Γ ind' u' l')).
    rewrite shape_of_mkApps_tInd in e. discriminate e.
Qed.

End IndChainInj.

(* ========================================================================== *)
(** * 13. [chain_rigid_not_tProd] and [chain_tProd_inj]                       *)
(*                                                                            *)
(*  The two facts PCUICTelescopeChain.v reduces [telescope_chain_app] to, and  *)
(*  which Conversion/PCUICChainProdInj.v proves from (O8) at a sort index,     *)
(*  (O3) at both checking layers, [no_sort_at_sProp] and [cumul_typing_gaps].  *)
(*  Here they come from Property 1 instead, so like section 9 they cost        *)
(*  neither (O8) nor (O3), and [no_sort_at_sProp] is itself section 11c.       *)
(*                                                                            *)
(*  The first is two lines of [chain_shape].  The second is the one section 9  *)
(*  said was not the way in, and the obstruction it named is real: the         *)
(*  conclusion is a chain in the EXTENDED context [Γ ,, vass na0 A0], while    *)
(*  [tca_Prod] delivers each step's codomain relation in that step's OWN       *)
(*  [Γ ,, vass nk Ak], so the relations have to be moved.                      *)
(*                                                                            *)
(*  What makes the move possible is that it never has to be made in one jump.  *)
(*  Between two CONSECUTIVE steps the domains are related by a SINGLE          *)
(*  conversion, [tca_Prod]'s own, and that is exactly what                     *)
(*  [Typing/PCUICContextConversionTyp.context_cumulativity_cumulSpec0] asks    *)
(*  for.  So the induction carries, as part of its invariant, the FUNCTION     *)
(*  that moves a judgement from the current context back to [Γ ,, vass na0 A0],*)
(*  and extends it by one context conversion at each step.  A chain of         *)
(*  contexts is walked one declaration at a time, which is the same move       *)
(*  [Chain] itself makes on types and for the same reason.                     *)
(* ========================================================================== *)

Section ChainProdInj.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hTest : IrrelevantCaseTestConsistent Σ).
Context (hInj : TypeCtorInjStatement Σ).
Context (hO2 : Whred1CumulSpecAtStatement Σ).
Context (hWhnf : WhnfOfStatement Σ).
Context (gaps : cumul_typing_gaps Σ).

Theorem chain_rigid_not_tProd_of_inj : @chain_rigid_not_tProd cf Σ.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  intros Γ C na A B hrig ch.
  destruct hrig as [[ps eC]|[ind [u [l eC]]]]; subst C.
  - pose proof (e := chain_shape hTest hInj hO2 hWhnf gaps ch _ _
                       (whred_refl Γ _) (whnf_tSort Σ Γ ps)
                       (whred_refl Γ _) (whnf_tProd Σ Γ na A B)).
    discriminate e.
  - pose proof (e := chain_shape hTest hInj hO2 hWhnf gaps ch _ _
                       (whred_refl Γ _) (whnf_tInd Σ Γ ind u l)
                       (whred_refl Γ _) (whnf_tProd Σ Γ na A B)).
    rewrite shape_of_mkApps_tInd in e. discriminate e.
Qed.

(** One declaration of context cumulativity, built from one conversion. *)
Lemma cumul_ctx_vass {Γ na na' A A' s} :
  wf_local Σ Γ ->
  eq_binder_annot na na' ->
  Σ ;;; Γ ⊢ A ≤S[Conv] A' : tSort s ->
  Σ ;;; Γ |- A' : tSort s ->
  cumul_ctx Σ (Γ ,, vass na A) (Γ ,, vass na' A').
Proof using Type.
  intros w e h ht. constructor; [exact (cumul_ctx_pb_refl w)|].
  eapply all_decls_alpha_vass; [exact e|].
  split; [eapply cumulSpec0_change_pb; exact h|exact ht].
Qed.

(** The invariant.  Its three components are the weak head normal product the
    subject has arrived at, the chain its DOMAIN has travelled back to [A0] and
    the chain its CODOMAIN has travelled from [D0]; the fourth is the function
    that moves a judgement from the current extended context back to the fixed
    one, and it is the one that makes the whole thing work. *)
Definition prod_chain_inv (Γ : context) (na0 : aname) (A0 D0 W : term) : Type :=
  ∑ nx Ax Bx,
    (W = tProd nx Ax Bx)
    × Chain Σ Γ Ax A0
    × (forall pb t u U,
         @cumulSpec0 cf typing Σ (Γ ,, vass nx Ax) pb t u U ->
         @cumulSpec0 cf typing Σ (Γ ,, vass na0 A0) pb t u U)
    × Chain Σ (Γ ,, vass na0 A0) D0 Bx.

(** The closure lemma, and the whole of what this instance has to say.  The
    domain travels one step further back, the codomain step is moved into the
    fixed context by the function the invariant carries, and that function is
    extended by ONE context conversion, which is all [tca_Prod]'s own domain
    comparison affords. *)
Lemma prod_chain_agree {Γ na0 A0 D0 A B} :
  type_ctor_agree Σ Γ Conv A B ->
  prod_chain_inv Γ na0 A0 D0 A -> prod_chain_inv Γ na0 A0 D0 B.
Proof using wfΣ gaps.
  intros ag [nx [Ax [Bx [eA [chA [move chB]]]]]]. subst A.
  destruct (type_ctor_agree_inv ag) as [[H|H]|[H|H]].
  - destruct H as [s1 [s2 [e1 _]]]. discriminate e1.
  - destruct H as [n1 [n2 [a1 [a2 [b1 [b2
                  [e1 [e2 [ea [[sd hd] [sc hcod]]]]]]]]]]].
    noconf e1.
    (* the two typings the context move needs *)
    destruct (cumulSpec0_typing Σ wfΣ gaps Γ Conv Ax a2 (tSort sd) hd)
      as [_ ha2].
    pose proof (wfΓ := typing_wf_local ha2).
    pose proof (wfx := typing_wf_local
                  (fst (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ hcod))).
    assert (hcum : Σ ;;; Γ ⊢ Ax ≤S[Conv] a2 : tSort sd)
      by (apply cumul_Sym; apply cumul_Sym; exact hd).
    exists n2, a2, b2. split; [exact e2|]. split.
    + eapply chain_cons; [|exact chA]. exists sd. apply cumul_Sym. exact hd.
    + split.
      * intros pb t u U h.
        exact (move pb t u U
                 (context_cumulativity_cumulSpec0
                    (cumul_ctx_vass wfΓ ea hcum ha2) wfx h)).
      * eapply chain_snoc; [exact chB|]. exists sc. exact (move _ _ _ _ hcod).
  - destruct H as [j [v [v' [ll [ll' [e1 _]]]]]].
    exfalso. exact (tProd_not_mkApps_tInd e1).
  - destruct H as [hne _]. exfalso. exact (whne_tProd_False hne).
Qed.

Theorem chain_tProd_inj_of_inj : @chain_tProd_inj cf Σ.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  intros Γ na0 A0 D0 na A B s0 s h0 h ch.
  assert (i0 : prod_chain_inv Γ na0 A0 D0 (tProd na0 A0 D0)).
  { exists na0, A0, D0. split; [reflexivity|].
    split; [exact (chain_nil Σ Γ A0)|].
    split; [exact (fun _ _ _ _ x => x)
           |exact (chain_nil Σ (Γ ,, vass na0 A0) D0)]. }
  destruct (chain_propagate (wfΣ := wfΣ) hTest hInj hO2 hWhnf gaps
              (prod_chain_inv Γ na0 A0 D0)
              (fun P Q ag i => prod_chain_agree ag i) ch
              (tProd na0 A0 D0) (whred_refl Γ _)
              (whnf_tProd Σ Γ na0 A0 D0) i0)
    as [T' [rT [wT [ny [Ay [By [eT [chA [_ chB]]]]]]]]].
  subst T'.
  pose proof (e := whnf_unique (wfΣ := wfΣ) (hTest := hTest)
                     rT (whnf_tProd Σ Γ ny Ay By)
                     (whred_refl Γ _) (whnf_tProd Σ Γ na A B)).
  noconf e. exact (chA, chB).
Qed.

End ChainProdInj.

(* ========================================================================== *)
(** * 15. The relevance certificate of an applied inductive                   *)
(*                                                                            *)
(*  [ind_relevance_certificate] of Conversion/PCUICNormalLegacy.v: an applied  *)
(*  inductive whose DECLARATION announces [Relevant] is a relevant type.       *)
(*                                                                            *)
(*  The weak-head rules read relevance off the declaration, as                 *)
(*  Conversion/PCUICNormal.v does, so nothing carries the semantic certificate *)
(*  any more; [red1]'s [red_iota_rel] and [cumul_fix] still want it, and this  *)
(*  is what produces it.                                                       *)
(*                                                                            *)
(*  The whole difficulty is that [is_relevant] wants a SORTING, and the sort a *)
(*  derivation happens to end at is not syntactically the one the declaration  *)
(*  announces.  What relates them is the CHAIN that                            *)
(*  [PCUICIndSpine.ind_app_arity_spine_chain_from_telescope] carries: replaying *)
(*  the spine over the declared arity lands at a telescope over the declared   *)
(*  sort, chain-connected to the type the derivation is at.  A telescope with  *)
(*  an assumption weak-head reduces to a PRODUCT, and a chain preserves the    *)
(*  head shape, so a telescope chain-connected to a SORT has no assumptions    *)
(*  left; with only lets it reduces to the declared sort itself, a sort being  *)
(*  closed and so untouched by the substitutions.                              *)
(* ========================================================================== *)

Section IndRelevance.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hTest : IrrelevantCaseTestConsistent Σ).
Context (hInj : TypeCtorInjStatement Σ).
Context (hO2 : Whred1CumulSpecAtStatement Σ).
Context (hWhnf : WhnfOfStatement Σ).
Context (gaps : cumul_typing_gaps Σ).

(** Validity is a theorem ([PCUICValidityFull.validity_global_of]). *)
Local Definition gv : validity_global Σ := validity_global_of (wfΣ := wfΣ).


(** A telescope over a sort with NO assumptions reduces to that sort: every
    binder is a let, and a sort is closed, so the substitutions do nothing. *)
Lemma whred_telescope_no_assumptions {Γ} (n : nat) :
  forall Δ ps, #|Δ| <= n -> context_assumptions Δ = 0 ->
  whred (Σ := Σ) Γ (it_mkProd_or_LetIn Δ (tSort ps)) (tSort ps).
Proof using Type.
  induction n as [|n IH]; intros Δ ps hn hass.
  - destruct Δ as [|d Δ']; [apply whred_refl|cbn in hn; lia].
  - destruct Δ as [|d Δ' _] using rev_ind.
    + apply whred_refl.
    + rewrite it_mkProd_or_LetIn_app.
      rewrite length_app in hn. cbn in hn.
      rewrite context_assumptions_app in hass. cbn in hass.
      destruct d as [dna [db|] dty].
      2:{ cbn in hass. lia. }
      cbn.
      eapply whred_step; [apply wh_zeta|].
      rewrite /subst1 subst_it_mkProd_or_LetIn. cbn.
      refine (IH (subst_context [db] 0 Δ') ps _ _).
      * len.
      * rewrite context_assumptions_subst_context. cbn in hass. lia.
Qed.

(** With an assumption left, the same walk reaches a PRODUCT instead. *)
Lemma whred_telescope_assumption {Γ} (n : nat) :
  forall Δ ps, #|Δ| <= n -> context_assumptions Δ <> 0 ->
  ∑ nb Ab Bb, whred (Σ := Σ) Γ (it_mkProd_or_LetIn Δ (tSort ps)) (tProd nb Ab Bb).
Proof using Type.
  induction n as [|n IH]; intros Δ ps hn hass.
  - destruct Δ as [|d Δ']; [cbn in hass; lia|cbn in hn; lia].
  - destruct Δ as [|d Δ' _] using rev_ind.
    + cbn in hass. lia.
    + rewrite it_mkProd_or_LetIn_app.
      rewrite length_app in hn. cbn in hn.
      rewrite context_assumptions_app in hass. cbn in hass.
      destruct d as [dna [db|] dty]; cbn.
      2:{ exists dna, dty, (it_mkProd_or_LetIn Δ' (tSort ps)).
          apply whred_refl. }
      cbn in hass.
      destruct (IH (subst_context [db] 0 Δ') ps ltac:(len; lia)
                  ltac:(rewrite context_assumptions_subst_context; lia))
        as (nb & Ab & Bb & r).
      exists nb, Ab, Bb.
      eapply whred_step; [apply wh_zeta|].
      rewrite /subst1 subst_it_mkProd_or_LetIn. cbn. exact r.
Qed.

(** Retyping a term along a weak head reduction of its TYPE, which is (O2) at
    every step plus the boundary the reduction's own decoration would carry. *)
Lemma retype_along_whred {Γ s A B w} :
  Σ ;;; Γ |- A : tSort s -> whred (Σ := Σ) Γ A B ->
  Σ ;;; Γ |- w : A -> Σ ;;; Γ |- w : B.
Proof using wfΣ hO2 gaps.
  intros hA r. revert s hA. induction r as [A|A A' B st r ih];
    intros s hA hw; [exact hw|].
  pose proof (hc := hO2 Γ A A' (tSort s) hA st).
  pose proof (hA' := snd (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ hc)).
  refine (ih s hA' _).
  eapply type_Cumul; [exact hw|exact hA'|exact hc].
Qed.

(** An applied inductive that IS a type is a type at the sort its declaration
    announces. *)
Theorem ind_app_at_declared_sort {Γ ind u args mdecl idecl s} :
  declared_inductive Σ ind mdecl idecl ->
  Σ ;;; Γ |- mkApps (tInd ind u) args : tSort s ->
  Σ ;;; Γ |- mkApps (tInd ind u) args : tSort (idecl.(ind_sort)@[u]).
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  intros decli hs.
  pose proof (hiat := typing_ind_app_type hs ind u args eq_refl).
  destruct (ind_app_arity_spine_chain_from_telescope
              (Σ := Σ) (telescope_chain_app_of_inj hTest hInj hO2 hWhnf gaps)
              Γ ind u args (tSort s) mdecl idecl decli hiat) as (T' & sp & ch).
  pose proof (harity := ind_type_arity (Σ := Σ) (u := u) decli).
  pose proof sp as sp'. rewrite harity in sp'.
  destruct (arity_spine_sort (Σ := Σ) _ sp') as [Δ' eT']. subst T'.
  destruct (ind_app_type_args (Σ := Σ) decli hiat) as [cu _].
  pose proof (hX := type_arity_spine (Σ := Σ)
                      (type_Ind Σ Γ ind u mdecl idecl (typing_wf_local hs) decli cu)
                      sp).
  destruct (Nat.eq_dec (context_assumptions Δ') 0) as [h0|hne].
  (* a leftover assumption would make the telescope reduce to a PRODUCT, and
     a chain preserves the head shape, so it cannot end at a sort *)
  2:{ exfalso.
      destruct (whred_telescope_assumption (Γ := Γ) #|Δ'| Δ'
                  ((ind_sort idecl)@[u]) (le_n _) hne) as (nb & Ab & Bb & r).
      pose proof (e := chain_shape hTest hInj hO2 hWhnf gaps ch _ _
                         r (whnf_tProd Σ Γ nb Ab Bb)
                         (whred_refl Γ (tSort s)) (whnf_tSort Σ Γ s)).
      cbn in e. discriminate e. }
  (* with only lets left it reduces to the declared sort itself *)
  pose proof (r := whred_telescope_no_assumptions (Γ := Γ) #|Δ'| Δ'
                     ((ind_sort idecl)@[u]) (le_n _) h0).
  destruct (validity_mod gv hX) as (_ & sT & hT & _). cbn in hT.
  exact (retype_along_whred hT r hX).
Qed.

(** The lookup form of a declaration's relevance, as
    Conversion/PCUICNormalCaseRelevance.v states it; repeated here because
    that file is not upstream of this one. *)
Lemma inductive_relevance_of_declared {ind mdecl idecl} :
  declared_inductive Σ ind mdecl idecl ->
  inductive_relevance Σ ind = Some idecl.(ind_relevance).
Proof using wfΣ.
  intro hd. unfold inductive_relevance.
  rewrite (declared_inductive_lookup_gen
             (declared_inductive_to_gen (wfΣ := wfΣ) hd)). reflexivity.
Qed.

Theorem ind_relevance_certificate_of_inj : ind_relevance_certificate Σ.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  intros Γ ind u args w hw hlook.
  destruct (validity_mod gv hw) as (_ & s & hs & _). cbn in hs.
  pose proof (hiat := typing_ind_app_type hs ind u args eq_refl).
  destruct (ind_app_type_declared (Σ := Σ) hiat) as (mdecl & idecl & decli).
  pose proof (hlook' := inductive_relevance_of_declared decli).
  rewrite hlook in hlook'. noconf hlook'.
  exists ((ind_sort idecl)@[u]). split.
  - exact (ind_app_at_declared_sort decli hs).
  - apply relevance_subst. rewrite H.
    exact (ind_relevance_compat (on_declared_inductive decli).2).
Qed.

End IndRelevance.

(* ========================================================================== *)
(** * 16. The relevance certificate of a fixpoint                             *)
(*                                                                            *)
(*  [fix_relevance_certificate] of Conversion/PCUICNormalLegacy.v: from the    *)
(*  SEMANTIC certificate the declarative [cumul_fix] carries to the            *)
(*  OPERATIONAL selector [wh_fix] asks for.  It is the converse of section 15, *)
(*  and unlike it, it does not come out of Property 1 alone.                   *)
(*                                                                            *)
(*  The rule's [Targ] is ANY type the recursive argument was assigned, while   *)
(*  the selector reads the inductive off the fixpoint's declared telescope, so *)
(*  the two agree only once the relevance of a type is known to be independent *)
(*  of which type the argument was given.  That is [relevance_exclusive], the  *)
(*  statement the development already carries for completeness.  What section  *)
(*  15 buys is the other half: the argument's DECLARED type is an applied      *)
(*  inductive, and it is a type at the sort its declaration announces, so if   *)
(*  the declaration said [Irrelevant] the argument would inhabit an irrelevant *)
(*  type as well as a relevant one.  The theorem is proved in section 18,      *)
(*  after section 17 supplies [fix_arg_ind_type]; this section keeps the two   *)
(*  lemmas it uses.                                                           *)
(* ========================================================================== *)

Section FixRelevance.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hTest : IrrelevantCaseTestConsistent Σ).
Context (hInj : TypeCtorInjStatement Σ).
Context (hO2 : Whred1CumulSpecAtStatement Σ).
Context (hWhnf : WhnfOfStatement Σ).
Context (gaps : cumul_typing_gaps Σ).

(** Splitting a list at a position, as [nth_error] reports it. *)
Lemma nth_error_split_at {A} {l : list A} {n a} :
  nth_error l n = Some a -> ∑ l1 l2, (l = l1 ++ a :: l2) × #|l1| = n.
Proof using Type.
  induction l as [|x l ih] in n |- *; intro h; [now destruct n|].
  destruct n as [|n]; cbn in h.
  - noconf h. exists [], l. split; reflexivity.
  - destruct (ih n h) as (l1 & l2 & -> & <-).
    exists (x :: l1), l2. split; reflexivity.
Qed.

(** The head of a well typed spine is well typed: [type_App] types its
    function, and the spine is that one step iterated. *)
Lemma typing_mkApps_fn {Γ g l T} :
  Σ ;;; Γ |- mkApps g l : T -> ∑ T', Σ ;;; Γ |- g : T'.
Proof using wfΣ.
  revert g T. induction l as [|a l ih]; intros g T h; [now exists T|].
  cbn in h. destruct (ih _ _ h) as [T' h'].
  destruct (inversion_App h') as (na & A & B & hf & _).
  now exists (tProd na A B).
Qed.


End FixRelevance.

(* ========================================================================== *)
(** * 17. The recursive argument of a fixpoint has an inductive type          *)
(*                                                                            *)
(*  [fix_arg_ind_type] of PCUICConstructSpine.v, which sections 15 and 16 both *)
(*  rest on.  It is [wf_fixpoint] read through the spine: the guard condition  *)
(*  computes the recursive argument's inductive from the DECLARED telescope,   *)
(*  by [check_one_fix], and the spine has to be walked down that telescope to  *)
(*  the same position to see that the argument the application supplies is     *)
(*  typed there.                                                              *)
(* ========================================================================== *)

(** ** d. The typings a fixpoint spine can have

    The analogue of [PCUICIndSpine.ind_app_type] at a [tFix] head: only
    [type_Fix] (with an empty spine), [type_App] (peeling the last argument
    off) and [type_Cumul] conclude at a subject of that shape. *)
Lemma mkApps_tFix_eq_tApp {mfix idx args t a} :
  mkApps (tFix mfix idx) args = tApp t a ->
  ∑ args', (args = args' ++ [a]) × (t = mkApps (tFix mfix idx) args').
Proof.
  induction args using rev_ind.
  - cbn. intros e. discriminate e.
  - intros e. rewrite mkApps_app in e. cbn in e. noconf e.
    exists args. split; reflexivity.
Qed.

Ltac fix_clash :=
  match goal with
  | e : _ = mkApps (tFix _ _) _ |- _ =>
      exfalso;
      let e' := fresh in
      destruct (mkApps_nisApp (eq_sym e) eq_refl) as [e' _]; discriminate e'
  end.

Inductive fix_app_type {cf : checker_flags} (Σ : global_env_ext)
    (mfix : mfixpoint term) (idx : nat) (Γ : context)
  : list term -> term -> Type :=
| fxt_decl decl :
    nth_error mfix idx = Some decl ->
    wf_fixpoint Σ mfix ->
    fix_app_type Σ mfix idx Γ [] decl.(dtype)
| fxt_app args na A B s a :
    fix_app_type Σ mfix idx Γ args (tProd na A B) ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    fix_app_type Σ mfix idx Γ (args ++ [a]) (B {0 := a})
| fxt_cumul args A B s :
    fix_app_type Σ mfix idx Γ args A ->
    Σ ;;; Γ |- B : tSort s ->
    @cumulSpec0 _ typing Σ Γ Conv A B (tSort s) ->
    fix_app_type Σ mfix idx Γ args B.

Lemma typing_fix_app_type {cf : checker_flags} {Σ : global_env_ext} {Γ t T}
  (H : Σ ;;; Γ |- t : T) :
  forall mfix idx args, t = mkApps (tFix mfix idx) args ->
  fix_app_type Σ mfix idx Γ args T.
Proof.
  induction H; intros mfix0 idx0 sp Heq; try fix_clash.
  - (* type_App *)
    destruct (mkApps_tFix_eq_tApp (eq_sym Heq)) as [sp' [-> e]].
    exact (fxt_app Σ mfix0 idx0 Γ sp' na A B s u
             (IHtyping2 mfix0 idx0 sp' e) H H1).
  - (* type_Fix *)
    cbn in Heq.
    destruct (mkApps_nisApp (eq_sym Heq) eq_refl) as [e' ->].
    noconf e'. eapply fxt_decl; eassumption.
  - (* type_Cumul *)
    eapply fxt_cumul;
      [exact (IHtyping1 mfix0 idx0 sp Heq)|eassumption|eassumption].
Qed.

Section FixArg.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hTest : IrrelevantCaseTestConsistent Σ).
Context (hInj : TypeCtorInjStatement Σ).
Context (hO2 : Whred1CumulSpecAtStatement Σ).
Context (hWhnf : WhnfOfStatement Σ).
Context (gaps : cumul_typing_gaps Σ).

(** [telescope_chain_app] is section 9's theorem, and validity
    [PCUICValidityFull]'s. *)
Local Definition hsp : telescope_chain_app Σ :=
  telescope_chain_app_of_inj hTest hInj hO2 hWhnf gaps.
Local Definition gvF : validity_global Σ := validity_global_of (wfΣ := wfΣ).

(** ** a. Smashing a telescope, split at an outer segment

    [smash_context] folds from the INNERMOST entry outwards, so splitting the
    telescope splits the fold, and [PCUICSigmaCalculus.smash_context_acc] says
    the accumulator survives as a PREFIX.  Together they say that the outer
    segment's own smashing is a SUFFIX of the whole one, which is what lets a
    position counted from the outside be read off the segment alone. *)
Lemma smash_context_app_ctx G Δ1 Δ2 :
  smash_context G (Δ1 ++ Δ2) = smash_context (smash_context G Δ1) Δ2.
Proof using Type.
  induction Δ1 as [|d Δ1 ih] in G |- *; cbn; [reflexivity|].
  destruct d as [na [b|] ty]; cbn; now rewrite ih.
Qed.

Lemma smash_context_outer_suffix G Δ :
  ∑ X, smash_context G Δ = X ++ smash_context [] Δ.
Proof using Type.
  rewrite (smash_context_acc Δ G). now eexists.
Qed.

(** A telescope splits at any position counted in ASSUMPTIONS from the
    outside, the outer segment holding exactly that many plus one. *)
Lemma context_split_assumptions (Δ : context) n :
  n < context_assumptions Δ ->
  ∑ Δin Δout, (Δ = Δin ++ Δout) × (context_assumptions Δout = S n).
Proof using Type.
  revert n. induction Δ as [|d Δ ih] using rev_ind; intros n hn.
  - cbn in hn. lia.
  - rewrite context_assumptions_app in hn. cbn in hn.
    destruct d as [na [b|] ty]; cbn in hn.
    + (* a let: it holds no assumption, so the position is inside [Δ] *)
      rewrite Nat.add_0_r in hn.
      destruct (ih n hn) as (Δin & Δout & -> & hass).
      exists Δin, (Δout ++ [vdef na b ty]).
      rewrite app_assoc. split; [reflexivity|].
      rewrite context_assumptions_app /=. lia.
    + destruct n as [|n].
      * exists Δ, [vass na ty]. split; [reflexivity|reflexivity].
      * assert (hn' : n < context_assumptions Δ) by lia.
        destruct (ih n hn') as (Δin & Δout & -> & hass).
        exists Δin, (Δout ++ [vass na ty]).
        rewrite app_assoc. split; [reflexivity|].
        rewrite context_assumptions_app /=. lia.
Qed.

(** ** b. A spine that stops strictly inside the telescope

    No hypothesis on the codomain is needed, unlike [arity_spine_concl_pred]
    and [arity_spine_ind_concl]: a spine shorter than the telescope's
    assumptions never reaches the codomain at all, so the codomain cannot
    turn into a binder and let the spine continue past it. *)
Lemma arity_spine_count_lt {Γ} Δ {C args T0} :
  #|args| < context_assumptions Δ ->
  arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ C) args T0 ->
  ∑ Δ' C', (T0 = it_mkProd_or_LetIn Δ' C')
           × (context_assumptions Δ' + #|args| = context_assumptions Δ)%nat.
Proof using Type.
  revert C args T0.
  induction Δ using PCUICInduction.ctx_length_rev_ind;
    intros C args T0 hlt sp.
  - cbn in hlt. lia.
  - rename Γ0 into Δ. rename X into IH.
    rewrite it_mkProd_or_LetIn_app in sp.
    rewrite context_assumptions_app in hlt.
    destruct d as [na [b|] ty]; cbn in sp, hlt |- *.
    + depelim sp.
      1:{ exists (Δ ++ [vdef na b ty]), C.
          rewrite it_mkProd_or_LetIn_app /=. split; [reflexivity|].
          rewrite context_assumptions_app /=. lia. }
      rewrite /subst1 subst_it_mkProd_or_LetIn in sp.
      assert (h1 : #|subst_context [b] 0 Δ| <= #|Δ|)
        by (rewrite subst_context_length; lia).
      assert (h2 : #|args| < context_assumptions (subst_context [b] 0 Δ))
        by (rewrite context_assumptions_subst_context; lia).
      destruct (IH (subst_context [b] 0 Δ) h1 _ _ _ h2 sp)
        as (Δ' & C' & -> & hass).
      exists Δ', C'. split; [reflexivity|].
      rewrite context_assumptions_app /=.
      rewrite context_assumptions_subst_context in hass. lia.
    + depelim sp.
      1:{ exists (Δ ++ [vass na ty]), C.
          rewrite it_mkProd_or_LetIn_app /=. split; [reflexivity|].
          rewrite context_assumptions_app /=. lia. }
      rewrite /subst1 subst_it_mkProd_or_LetIn in sp.
      assert (h1 : #|subst_context [hd] 0 Δ| <= #|Δ|)
        by (rewrite subst_context_length; lia).
      assert (h2 : #|tl| < context_assumptions (subst_context [hd] 0 Δ))
        by (rewrite context_assumptions_subst_context; cbn in hlt; lia).
      destruct (IH (subst_context [hd] 0 Δ) h1 _ _ _ h2 sp)
        as (Δ' & C' & -> & hass).
      exists Δ', C'. split; [reflexivity|].
      rewrite context_assumptions_app /=.
      rewrite context_assumptions_subst_context in hass. cbn. lia.
Qed.

(** ** c. The declared telescope of a fixpoint

    [decompose_prod_assum] strips binders into an accumulator, so what it
    returns rebuilds the type it was given. *)
Lemma decompose_prod_assum_mk G t :
  it_mkProd_or_LetIn (decompose_prod_assum G t).1 (decompose_prod_assum G t).2
  = it_mkProd_or_LetIn G t.
Proof using Type.
  induction t in G |- *; cbn; try reflexivity.
  - exact (IHt2 (G ,, vass na t1)).
  - exact (IHt3 (G ,, vdef na t1 t2)).
Qed.

(** The declaration and the guard condition, read off the family. *)
Lemma fix_app_type_decl {Γ mfix idx args T} :
  fix_app_type Σ mfix idx Γ args T ->
  ∑ decl, (nth_error mfix idx = Some decl) × wf_fixpoint Σ mfix.
Proof using Type.
  induction 1 as [decl hnth hwf|args na A B s a h ih _ _|args A B s h ih _ _].
  - exists decl. split; assumption.
  - exact ih.
  - exact ih.
Qed.

(** ** e. The spine, replayed over the declared telescope

    The same walk as [PCUICIndSpine.ind_app_arity_spine_chain_from_telescope],
    with the codomain premise of [telescope_chain_app] taken in its second
    form: the fixpoint's declared type ends at nothing in particular, but the
    walk stops strictly inside its telescope, so the telescope always still
    has an assumption to consume. *)
Lemma fix_app_arity_spine {Γ mfix idx args T decl} :
  nth_error mfix idx = Some decl ->
  #|args| <= context_assumptions (decompose_prod_assum [] decl.(dtype)).1 ->
  fix_app_type Σ mfix idx Γ args T ->
  ∑ T0, arity_spine (Σ := Σ) Γ decl.(dtype) args T0 × Chain Σ Γ T0 T.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  intros hnth hlen hfx.
  pose proof (harity := decompose_prod_assum_mk [] decl.(dtype)).
  cbn in harity.
  set (ctx := (decompose_prod_assum [] decl.(dtype)).1) in *.
  set (concl := (decompose_prod_assum [] decl.(dtype)).2) in *.
  revert hlen.
  induction hfx as [decl' hnth' hwf|args na A B s a hfx ih hprod ha
                   |args A B s hfx ih hB hc]; intro hlen.
  2:{ (* one more argument: the telescope still has an assumption to consume,
         which is the second form of [telescope_chain_app]'s premise *)
      rewrite length_app in hlen. cbn in hlen.
      destruct (ih ltac:(lia)) as [T0 [sp ch]].
      pose proof sp as sp'. rewrite <- harity in sp'.
      assert (hlt : #|args| < context_assumptions ctx) by lia.
      destruct (arity_spine_count_lt ctx hlt sp') as (Δ' & C' & e0 & hass).
      subst T0.
      assert (hne : context_assumptions Δ' <> 0) by lia.
      destruct (hsp Γ Δ' C' na A B s a (inr hne) ch hprod ha) as [T1 [sp1 ch1]].
      exists T1. split; [exact (arity_spine_snoc sp sp1)|exact ch1]. }
  1:{ rewrite hnth in hnth'. noconf hnth'.
      exists (dtype decl). split; [constructor|constructor]. }
  destruct (ih hlen) as [T0 [sp ch]].
  exists T0. split; [exact sp|].
  eapply chain_snoc; [exact ch|]. exists s. exact hc.
Qed.

(** ** f. What the guard condition computed

    [wf_fixpoint] asks [check_one_fix] to succeed on every definition of the
    block, and [check_one_fix] and [fix_recursive_inductive] read the SAME
    binder of the same telescope, the first reporting the mutual block's name
    and the second the inductive itself. *)
Lemma map_option_out_all {A} {l : list (option A)} {l'} :
  map_option_out l = Some l' ->
  forall i x, nth_error l i = Some x -> ∑ y, x = Some y.
Proof using Type.
  induction l as [|o l ih] in l' |- *; cbn; intros e i x hi.
  - now destruct i.
  - destruct o as [y0|]; [|discriminate e].
    destruct (map_option_out l) as [l0|] eqn:e0; [|discriminate e].
    destruct i as [|i]; cbn in hi.
    + noconf hi. now exists y0.
    + exact (ih l0 eq_refl i x hi).
Qed.

Lemma wf_fixpoint_check_one {mfix idx decl} :
  wf_fixpoint Σ mfix -> nth_error mfix idx = Some decl ->
  ∑ mind, check_one_fix decl = Some mind.
Proof using cf Σ wfΣ.
  unfold wf_fixpoint, wf_fixpoint_gen.
  move/andP => [] _ hw. intro hnth.
  destruct (map_option_out (map check_one_fix mfix)) as [l|] eqn:e;
    [|discriminate hw].
  refine (map_option_out_all e idx (check_one_fix decl) _).
  rewrite nth_error_map hnth //.
Qed.

Lemma fix_recursive_inductive_of_check {mfix idx decl mind} :
  nth_error mfix idx = Some decl -> check_one_fix decl = Some mind ->
  ∑ ind u l argd,
    (fix_recursive_inductive mfix idx = Some ind)
    × (nth_error
         (List.rev (smash_context [] (decompose_prod_assum [] decl.(dtype)).1))
         decl.(rarg) = Some argd)
    × (decl_type argd = mkApps (tInd ind u) l).
Proof using Type.
  intros hnth hchk.
  unfold fix_recursive_inductive. rewrite hnth.
  unfold check_one_fix in hchk.
  destruct decl as [dna ty bo rarg]; cbn in hchk |- *.
  destruct (decompose_prod_assum [] ty) as [ctx concl] eqn:edp; cbn.
  destruct (nth_error (List.rev (smash_context [] ctx)) rarg) as [argd|] eqn:enth;
    [|discriminate hchk].
  destruct (decompose_app (decl_type argd)) as [hd l] eqn:eda.
  destruct hd; cbn in hchk |- *; try discriminate hchk.
  exists ind, ui, l, argd. split; [reflexivity|]. split; [reflexivity|].
  rewrite (decompose_app_inv eda) //.
Qed.

(** ** g. The statement

    The spine is replayed over the declared telescope, cut at the recursive
    argument's position, and read off as a substitution for the SMASHED outer
    segment, which is where [check_one_fix] looked. *)
Theorem fix_arg_ind_type_of_inj : fix_arg_ind_type (Σ := Σ).
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  intros Γ mfix idx args a narg fn A hu hlen ht.
  assert (eapp : tApp (mkApps (tFix mfix idx) args) a
                 = mkApps (tFix mfix idx) (args ++ [a]))
    by (rewrite mkApps_app; reflexivity).
  rewrite eapp in ht.
  pose proof (hfx := typing_fix_app_type ht mfix idx (args ++ [a]) eq_refl).
  destruct (fix_app_type_decl hfx) as (decl & hnth & hwf).
  (* [narg] is the declared recursive argument *)
  assert (enarg : narg = decl.(rarg)).
  { unfold unfold_fix in hu. rewrite hnth in hu. now noconf hu. }
  (* the guard condition's inductive, at the binder it looked at *)
  destruct (wf_fixpoint_check_one hwf hnth) as [mind hchk].
  destruct (fix_recursive_inductive_of_check hnth hchk)
    as (ind & u0 & l0 & argd & hrec & enth & etyp).
  set (ctx := (decompose_prod_assum [] decl.(dtype)).1) in *.
  assert (hrargcnt : decl.(rarg) < context_assumptions ctx).
  { pose proof (hl := nth_error_Some_length enth). len in hl. cbn in hl. lia. }
  assert (hlen' : #|args ++ [a]| <= context_assumptions ctx)
    by (rewrite length_app /=; lia).
  destruct (fix_app_arity_spine hnth hlen' hfx) as [T0 [sp _]].
  (* cut the telescope at that position: the outer segment holds exactly the
     arguments the spine supplies *)
  destruct (context_split_assumptions ctx decl.(rarg) hrargcnt)
    as (Δin & Δout & ectx & hassout).
  pose proof (harity := decompose_prod_assum_mk [] decl.(dtype)). cbn in harity.
  rewrite <- harity in sp.
  assert (ectx' : (decompose_prod_assum [] (dtype decl)).1 = Δin ++ Δout)
    by exact ectx.
  rewrite ectx' it_mkProd_or_LetIn_app in sp.
  assert (hlenout : #|args ++ [a]| = context_assumptions Δout)
    by (rewrite length_app /=; lia).
  pose proof (hsub := arity_spine_subslet Δout hlenout sp).
  rewrite List.rev_app_distr /= in hsub.
  destruct (smash_context [] Δout) as [|d0 rest] eqn:esm.
  1:{ exfalso. pose proof (hl := smash_context_length [] Δout).
      rewrite esm in hl. cbn in hl. lia. }
  assert (hlrest : #|rest| = decl.(rarg)).
  { pose proof (hl := smash_context_length [] Δout). rewrite esm in hl.
    cbn in hl. lia. }
  (* the binder the spine consumed last IS the one the guard condition read *)
  assert (ed0 : d0 = argd).
  { destruct (smash_context_outer_suffix (smash_context [] Δin) Δout) as [Y eY].
    rewrite esm in eY.
    assert (esmctx : smash_context [] ctx = Y ++ (d0 :: rest)).
    { unfold ctx. rewrite ectx' smash_context_app_ctx. exact eY. }
    rewrite esmctx List.rev_app_distr in enth.
    assert (hlt2 : decl.(rarg) < #|List.rev (d0 :: rest)|)
      by (len; cbn; lia).
    rewrite (nth_error_app1 _ _ hlt2) in enth.
    assert (e : nth_error (List.rev (d0 :: rest)) decl.(rarg) = Some d0).
    { cbn. rewrite nth_error_app2; [len; lia|].
      replace (decl.(rarg) - #|List.rev rest|) with 0 by (len; lia).
      reflexivity. }
    rewrite enth in e. now noconf e. }
  subst d0.
  (* that binder is an assumption, so the substitution's head types [a] *)
  assert (hb : decl_body argd = None).
  { refine (nth_error_smash_context Δout [] _ 0 argd _).
    - intros n d hn. now destruct n.
    - rewrite esm //. }
  depelim hsub.
  2:{ discriminate hb. }
  cbn in etyp. rewrite etyp in t0. rewrite subst_mkApps /= in t0.
  (* the declaration, from the type the argument was found at *)
  destruct (validity_mod gvF t0) as (_ & sI & hI & _). cbn in hI.
  destruct (ind_app_type_declared (Σ := Σ)
              (typing_ind_app_type hI ind u0 _ eq_refl))
    as (mdecl & idecl & decli).
  exists ind, u0, (map (subst0 (List.rev args)) l0), mdecl, idecl.
  split; [exact decli|]. split; [exact hrec|exact t0].
Qed.

End FixArg.

(* ========================================================================== *)
(** * 18. The certificates, with their derivable hypotheses discharged        *)
(*                                                                            *)
(*  The fixpoint certificate needs [fix_arg_ind_type], which is section 17, so *)
(*  it is proved here rather than in section 16, which keeps only the two list *)
(*  lemmas it uses.  Validity, [fix_arg_ind_type] and [telescope_chain_app]    *)
(*  are all applied as theorems, so the theorems below cost the global         *)
(*  residues of the enclosing section and, for the fixpoint certificate alone, *)
(*  [relevance_exclusive], which PCUICTypeJoin.v proves as                     *)
(*  [relevance_exclusive_closed].                                              *)
(* ========================================================================== *)

Section RelevanceCertificates.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hTest : IrrelevantCaseTestConsistent Σ).
Context (hInj : TypeCtorInjStatement Σ).
Context (hO2 : Whred1CumulSpecAtStatement Σ).
Context (hWhnf : WhnfOfStatement Σ).
Context (gaps : cumul_typing_gaps Σ).

Local Definition gvΣ : validity_global Σ := validity_global_of (wfΣ := wfΣ).

(** [fix_relevance_certificate] of the same file.  [relevance_exclusive] is
    intrinsic to it: the statement reads a semantic relevance and answers with
    an operational one, and only the exclusivity of the two relevances ties
    the two readings together. *)
Theorem fix_relevance_certificate_closed (hrel : relevance_exclusive Σ) :
  fix_relevance_certificate Σ.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  intros Γ mfix idx args narg fn arg Targ T hT hu hnth hargT hrelT.
  (* cut the spine at the recursive argument and drop what comes after it *)
  destruct (nth_error_split_at hnth) as (l1 & l2 & -> & hl1).
  replace (l1 ++ arg :: l2) with ((l1 ++ [arg]) ++ l2) in hT
    by (rewrite <- app_assoc; reflexivity).
  rewrite (mkApps_app (tFix mfix idx) (l1 ++ [arg]) l2) in hT.
  destruct (typing_mkApps_fn hT) as [A hA].
  rewrite (mkApps_app (tFix mfix idx) l1 [arg]) in hA. cbn in hA.
  (* the declared inductive of the recursive argument *)
  destruct (fix_arg_ind_type_of_inj hTest hInj hO2 hWhnf gaps
              Γ mfix idx l1 arg narg fn A hu hl1 hA)
    as (ind & ui & sp & mdecl & idecl & decli & hrec & ha).
  unfold fix_relevance. rewrite hrec.
  rewrite (inductive_relevance_of_declared decli).
  destruct (ind_relevance idecl) eqn:eir; [reflexivity|].
  (* an irrelevant declaration would make the argument inhabit an irrelevant
     type as well as the relevant [Targ] the rule gave it *)
  exfalso.
  destruct (validity_mod gvΣ ha) as (_ & s & hs & _). cbn in hs.
  pose proof (hsort := ind_app_at_declared_sort
                         hTest hInj hO2 hWhnf gaps decli hs).
  refine (hrel Γ arg Targ (mkApps (tInd ind ui) sp) hargT ha hrelT _).
  exists ((ind_sort idecl)@[ui]). split; [exact hsort|].
  apply relevance_subst. rewrite <- eir.
  exact (ind_relevance_compat (on_declared_inductive decli).2).
Qed.

(** [fix_relevance_defined] of Conversion/PCUICNoBlock.v, the leaf of typed
    progress that says the selector is defined on a well typed fixpoint
    application.  It does not need [relevance_exclusive]. *)
Theorem fix_relevance_defined_closed : fix_relevance_defined Σ.
Proof using wfΣ hTest hInj hO2 hWhnf gaps.
  exact (fix_relevance_defined_from
           (fix_arg_ind_type_of_inj hTest hInj hO2 hWhnf gaps)).
Qed.

End RelevanceCertificates.
