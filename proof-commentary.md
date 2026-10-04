# Archived proof commentary: active normalization and shared metatheory

Long design explanations and proof-development notes moved out of Rocq comments
on 2026-09-17. The source keeps short explanations of purpose, hypotheses, and
proof invariants. This archive preserves the original wording and formulas from
commit `73ab08c6`; expand an entry to read it.

**Historical material, not a current list of assumptions.** Some entries describe
abandoned definitions, refer to old numbered review sections, or call a result
open that a later module proves. In particular, older discussions of inductive
spines, universe comparison, and irrelevant-case reduction may describe rules
that have since changed. Original line numbers identify the extracted comments
in that commit, not the current files. For the actual assumptions, read the
current definitions and theorem signatures, including their section parameters;
`Print Assumptions` alone does not show those parameters.

The [other commentary archive](proof-commentary-legacy.md) covers the remaining modules.
[Development notes](DEVELOPMENT-NOTES.md) record moved statements, and
[deep normalization](deep-normalization.md) gives the normalization overview.

## Modules

- [PCUICCumulativitySpec](#pcuiccumulativityspec)
- [PCUICTyping](#pcuictyping)
- [PCUICCumulSize](#pcuiccumulsize)
- [PCUICWeakeningEnvTyp](#pcuicweakeningenvtyp)
- [PCUICOnFreeVarsSpec](#pcuiconfreevarsspec)
- [PCUICRenameConv](#pcuicrenameconv)
- [PCUICInstConv](#pcuicinstconv)
- [PCUICWeakeningConv](#pcuicweakeningconv)
- [PCUICRenameTyp](#pcuicrenametyp)
- [PCUICWeakeningTyp](#pcuicweakeningtyp)
- [PCUICSubslet](#pcuicsubslet)
- [PCUICInstTyp](#pcuicinsttyp)
- [PCUICSubstitution](#pcuicsubstitution)
- [PCUICContextConversionTyp](#pcuiccontextconversiontyp)
- [PCUICSubstCongr](#pcuicsubstcongr)
- [PCUICValidity](#pcuicvalidity)
- [PCUICSortRelevance](#pcuicsortrelevance)
- [PCUICTypeShape](#pcuictypeshape)
- [PCUICNormalForms](#pcuicnormalforms)
- [PCUICNormal](#pcuicnormal)
- [PCUICNormalRename](#pcuicnormalrename)
- [PCUICNormalDet](#pcuicnormaldet)
- [PCUICBranchSpine](#pcuicbranchspine)
- [PCUICCaseDiscriminator](#pcuiccasediscriminator)
- [PCUICNormalComplete](#pcuicnormalcomplete)
- [PCUICNormalCaseConsistency](#pcuicnormalcaseconsistency)
- [PCUICChainProdInj](#pcuicchainprodinj)
- [PCUICAlgoConv](#pcuicalgoconv)
- [PCUICAlgoConvReduction](#pcuicalgoconvreduction)
- [PCUICAlgoConvTrans](#pcuicalgoconvtrans)
- [PCUICUnivSubstitutionConv](#pcuicunivsubstitutionconv)
- [PCUICUnivSubstitutionTyp](#pcuicunivsubstitutiontyp)
- [PCUICAbstractInstance](#pcuicabstractinstance)
- [PCUICRecordEta](#pcuicrecordeta)
- [PCUICOpenStatementsCore](#pcuicopenstatementscore)
- [PCUICIotaTyping](#pcuiciotatyping)
- [PCUICCongrRight](#pcuiccongrright)
- [PCUICCasePredicate](#pcuiccasepredicate)
- [PCUICValidityCase](#pcuicvaliditycase)
- [PCUICValidityCtor](#pcuicvalidityctor)
- [PCUICValidityDecl](#pcuicvaliditydecl)
- [PCUICIndSpine](#pcuicindspine)
- [PCUICValidityProj](#pcuicvalidityproj)
- [PCUICProjTypeValid](#pcuicprojtypevalid)
- [PCUICValidityFull](#pcuicvalidityfull)
- [PCUICPiInjectivity](#pcuicpiinjectivity)
- [PCUICUnivInstanceCongr](#pcuicunivinstancecongr)
- [PCUICConstructSpine](#pcuicconstructspine)
- [PCUICInjectivity](#pcuicinjectivity)
- [PCUICRelevanceUnique](#pcuicrelevanceunique)
- [PCUICTypeJoin](#pcuictypejoin)
- [PCUICCumulTyping](#pcuiccumultyping)
- [PCUICTelescopeChain](#pcuictelescopechain)
- [PCUICAlgoConvCompleteness](#pcuicalgoconvcompleteness)
- [PCUICDeepTypeJoin](#pcuicdeeptypejoin)
- [PCUICAlgoConvInversion](#pcuicalgoconvinversion)

## PCUICCumulativitySpec

[Current source](pcuic/theories/PCUICCumulativitySpec.v)

<details>
<summary>Original line 125: [bctx] stores the uninstantiated branch context; indices refer to the instantiated [ctx]</summary>

```text
(** [bctx] is the context stored in the generated branches, and must be the
    *uninstantiated* constructor branch context: [on_free_vars] and [wf_branch]
    require every [bcontext] to be closed under the parameters.  [ctx] is the
    context the de Bruijn indices refer to, which is the instantiated one.  The
    two have the same length, so the index arithmetic is the same for both.

    [ctx_args] is the suffix of [ctx] that is still to be projected, so the
    declaration being treated sits at position [#|ctx| - S #|ctx_args|] of
    [ctx], and that is the index its branch body returns: an index in the
    *unsmashed* context, which is what a branch of a [tCase] on [ctx] binds.

    A let-declaration gets no projection of its own.  It is not a component of
    the scrutinee: its value is determined by the assumptions around it, and
    [expand_lets] has already replaced it in the branch body [iota_red]
    substitutes into.  So the list holds exactly one entry per assumption, its
    [i]-th entry projecting the [i]-th entry of [smash_context [] ctx_args],
    and its length is [context_assumptions ctx_args]
    ([make_projections_length]).

    That is also why the return predicate substitutes into
    [expand_lets ctx_args (decl_type d)] and not into [decl_type d] itself: the
    type of the declaration lives in [ctx_args], [expand_lets] moves it to
    [smash_context [] ctx_args], and [proj_list] is precisely a substitution
    for that smashed context.  On a let-free [ctx_args], [expand_lets] is the
    identity. *)
```

</details>

<details>
<summary>Original line 158: Lift the ambient result type under [pcontext] to obtain a constant motive at the correct binder depth.</summary>

```text
(* The result is a term of the ambient context, but it is placed as
         [preturn], which map_predicate_shift traverses under #|pcontext|
         binders, so it must be lifted.  This also makes the motive constant,
         which is what a projection encoded as a match needs: its result type
         must not depend on the scrutinee.  Without the lift no commutation
         lemma for rename or inst is statable at all, since proj_list then
         occurs at two binder depths. *)
```

</details>

<details>
<summary>Original line 434: Close conversion under a change of type, matching [type_Cumul].</summary>

```text
(* type conversion: the judgement must be closed under conversion of the type,
   exactly as typing is via type_Cumul.  Without it cumulSpec0 is not stable
   under type_Cumul, and any induction over typing whose motive is a cumulSpec0
   statement at a fixed type index gets stuck there.  Cf. [conv] of
   https://github.com/CoqHott/logrel-mltt Definition/Typed.agda:
     conv : Γ ⊢ t ≡ u ∷ A ^ r -> Γ ⊢ A ≡ B ^ r -> Γ ⊢ t ≡ u ∷ B ^ r *)
```

</details>

<details>
<summary>Original line 453: Compare instances pointwise at [Conv]; inductive cumulativity is excluded</summary>

```text
(* Inductive cumulativity is deliberately NOT available: the instances are
       compared POSITIONWISE at [Conv], exactly as in [cumul_Const], and not
       through the declaration's variance.  Lean, whose type theory this
       development targets, has no cumulative inductives, so the feature is
       out of scope.  Comparing through the variance would also be UNSOUND
       here: [A] is pinned by typing the left side only, while a
       variance-related [u'] gives the right side a different type.  [u']
       still needs its own consistency, for the reason recorded at
       [cumul_Const]: [cmp_universe_instance] does not syntactically give
       declaredness of its levels.

       There is NO ARGUMENT SPINE, and the rule mirrors [type_Ind] exactly.  A
       spine would serve ONLY to carry inductive cumulativity, where the
       declaration's variance relates [mkApps (tInd i u) args] to
       [mkApps (tInd i u') args'] directly, at once, so that the rule has to
       see the whole application.  With the variance ruled out a spine is not
       merely idle but harmful: the list [typs] is tied to the inductive's
       telescope by no premise at all, and the type [A] of the conclusion has
       to be supplied by a typing premise on the left-hand side, which leaves
       the right-hand side untypeable without inversion onto an inductive
       spine.  Argument comparisons are spelled by iterated [cumul_App]
       instead, which threads the domain and codomain of each [tProd] and so
       pins every intermediate type by construction. *)
```

</details>

<details>
<summary>Original line 484: As for [cumul_Ind], require pointwise instance equality and consistency of both instances</summary>

```text
(* As in [cumul_Ind], the instances are compared positionwise at [Conv]
       rather than through the declaration's variance.  [u'] still needs its
       own consistency: [cmp_universe_instance] does not syntactically give
       declaredness of its levels, and [consistent_instance]'s first conjunct
       is exactly that syntactic check, so without this premise the right-hand
       side could be untypeable at any type.

       There is NO ARGUMENT SPINE here either, for the same reason as at
       [cumul_Ind]: one would carry inductive cumulativity and nothing else.
       The rule mirrors [type_Construct], concluding at
       [type_of_constructor mdecl cdecl (i, k) u], which is a CLOSED form, so
       the right-hand side is typed by [type_Construct] at [u'] followed by
       [type_Cumul] with no inversion anywhere.  Arguments are compared by
       iterated [cumul_App]. *)
```

</details>

<details>
<summary>Original line 536: Sorting the codomain supplies the product sort needed to type the right-hand lambda at the left-hand product type.</summary>

```text
(* The CODOMAIN is sorted.  This goes BEYOND mirroring [type_Lambda],
       which does not sort its codomain, and that is a deliberate departure:
       without it the right half of this case in
       [PCUICCumulTyping.cumulSpec0_typing] cannot retype [tLambda na' ty' t']
       at [tProd na ty codom], the sort of that product being exactly what is
       missing, and [cumul_Lambda_right] of PCUICValidity.v takes precisely
       this premise.  The price is paid in Typing/PCUICUnivInstanceCongr.v,
       which has to rebuild this rule out of [type_Lambda]'s premises and
       therefore needs validity.  What is bought is a SMALLER specification,
       hence an easier specification-implies-algorithm direction. *)
```

</details>

<details>
<summary>Original line 585: The right predicate&#x27;s side conditions and branch typings let the presupposition proof rebuild [type_Case] on tha…</summary>

```text
(* The FOUR MIRROR premises, at the RIGHT-hand predicate [p'].  They go
       beyond mirroring [type_Case], and they are exactly the four
       [cn_Case] of Conversion/PCUICAlgoConv.v already carries, for the
       reason its design note gives: without them the primed side is never
       typed, so the right half of case 13 in
       [PCUICCumulTyping.cumulSpec0_typing] has to transport
       [case_side_conditions] and [case_branch_typing] from [p] to [p'] along
       the predicate conversion, which is most of (G8).  With them that half
       is [type_Case] at [p'] plus the retyping of [c'] at the [p'] spine and
       one [type_Cumul], and (G8) shrinks to those two.  The SCRUTINEE mirror
       is deliberately NOT here: it would be subject reduction at the
       scrutinee for (O2), whose [wh_case] case builds this rule, and that is
       a fact (O2) does not need today. *)
```

</details>

<details>
<summary>Original line 611: Sorting the instantiated projection type supports substitution congruence and the final [type_Cumul] on the righ…</summary>

```text
(* The CONCLUSION TYPE is sorted.  Like [cumul_Lambda]'s and
       [cumul_LetIn]'s codomain premises this goes beyond mirroring
       [type_Proj], which does not sort the projection's instantiated type,
       and for the same reason: the right half of this case in
       [PCUICCumulTyping.cumulSpec0_typing] retypes [tProj p c'] along a
       substitution congruence, and both [type_Cumul]'s second premise and
       the congruence (G5) want that sort.  The premise is free at every
       construction site except the ones that already carry validity, where it
       is free too. *)
```

</details>

<details>
<summary>Original line 668: Sorting the codomain supplies the product sort required by [type_App] to type the beta redex.</summary>

```text
(* The CODOMAIN is sorted.  This is what [type_App] needs to retype the
       redex, in the shape [Σ ;;; Γ |- tProd na A B : tSort _], and it is the
       only thing the presupposition proof of PCUICCumulTyping.v was using
       validity for on this side.  There is no [type_*] rule that produces a
       redex, so nothing has to rebuild this rule out of a typing derivation
       and the premise is free at every construction site.  The CONGRUENCES
       cannot be enriched the same way, since a [type_*] rule does have to
       rebuild them. *)
```

</details>

<details>
<summary>Original line 724: Require singleton elimination into every sort: [make_projections] matches on the scrutinee at each constructor f…</summary>

```text
(* SINGLETON ELIMINATION, and the rule is UNSOUND without it.  The
       right-hand side projects the constructor's arguments out of the
       scrutinee with [make_projections], each projection a [tCase] at
       [Irrelevant] whose motive is the projected argument's own type, and
       [type_Case] types such a projection only under
       [case_side_conditions], which carries
       [is_allowed_elimination idecl.(ind_kelim)] at that motive's sort.
       [is_irrelevant] above is about the SCRUTINEE's type, so it pins
       [idecl]'s own sort and says nothing about its constructor's argument
       types; an inductive in [sSProp] with one constructor taking an argument
       in [sType] has [ind_kelim = IntoSProp], a case on it into an [sSProp]
       motive type checks, and that argument's projection cannot be typed at
       all.

       Stated as "every sort is allowed" rather than as
       [ind_kelim = IntoAny] so that it is usable where it is needed, which is
       at one motive sort at a time.  For an inductive in [sSProp] the two are
       the same condition: [check_ind_sorts] asks
       [allowed_eliminations_subset ind_kelim (elim_sort_prop_ind ...)], and
       [elim_sort_prop_ind] is [IntoAny] exactly when the inductive is empty
       or is a SINGLETON whose constructor's arguments are all propositional.
       That is also exactly when projecting a proof's fields is sound. *)
```

</details>

<details>
<summary>Original line 756: The reduction guard compares the return and branch types at [Conv], independently of the conclusion&#x27;s comparison…</summary>

```text
(* At [Conv], not at the [pb] of the conclusion.  This rule is a REDUCTION
       rule: it says the match reduces to its single branch, and the premise
       is the side condition that the return type and the branch type agree,
       not a place where cumulativity is being used.  Carried at [pb] it
       would not line up with [PCUICReduction.red_iota_irrel], which carries
       it at [Conv], and closing the right half of this rule's validity would
       then need that mismatch as a standing assumption. *)
```

</details>

<details>
<summary>Original line 765: Emit one projection per assumption, including in contexts with lets</summary>

```text
(* One projection per *assumption* of the branch context, and no let-free
       restriction: its length is [context_assumptions br.(bcontext)]
       ([make_projections_case_branch_length]), which is exactly the number of
       terms [iota_red 0] consumes.

       The [List.rev] is the argument order.  [make_projections] emits the
       projections in context order, the innermost (most recently bound)
       assumption first, which is the order the return predicates substitute
       them in; [iota_red] reverses the list it is given, so what it must be
       given is the constructor-application order, outermost argument first,
       exactly as [cumul_iota_rel] hands it [args].  Without the [List.rev] the
       branch body would receive its arguments backwards. *)
```

</details>

<details>
<summary>Original line 787: Unfold only when the structural argument&#x27;s type is relevant; the result type of the fixpoint application does no…</summary>

```text
(* Only unfold a fixpoint whose STRUCTURAL ARGUMENT has a relevant type.
       [T], the type of the fixpoint application itself, is the WRONG type to
       ask relevance of: what decides whether the recursive call may fire is
       the argument being matched on, exactly as [cumul_iota_rel] asks it of
       the scrutinee.  Asking it of [T] would also make the rule undecidable
       in practice, [T] not being determined by the redex, and it is the
       premise that would block (O2). *)
```

</details>

<details>
<summary>Original line 877: [cumulSpec0_ind_all] supplies each direct recursive premise with its induction hypothesis and pairs them under n…</summary>

```text
(* ------------------------------------------------------------------------- *)
(* Induction principles for the *typed* [cumulSpec0].                          *)
(*                                                                            *)
(*   [cumulSpec0_ind_all]  (non-dependent motive)        ** RECOMMENDED **     *)
(*   [convSpec0_ind_all]   (Conv-specialised, derived from the former)         *)
(*   [cumulSpec0_rect]     (fully dependent motive)                            *)
(*                                                                            *)
(* [Local Unset Elimination Schemes.] is in force above, so [cumulSpec0] has   *)
(* no generated eliminator at all -- [destruct] still works (it builds the     *)
(* case analysis on the fly), which is all the proofs below need.             *)
(*                                                                            *)
(* NB.  [Scheme All for cumulSpec0.] is *not* what is wanted here: it would    *)
(* demand predicates on [checker_flags], [global_env_ext], [context],          *)
(* [conv_pb] and a lifting of the [typing] parameter; it is the unary          *)
(* parametricity translation, not an induction principle.  Same reason         *)
(* [All3_dep] rather than [All3_all] is used for the nested premises.          *)
(* ------------------------------------------------------------------------- *)

(* ========================================================================= *)
(* [cumulSpec0_ind_all] -- NON-DEPENDENT motive.  ** RECOMMENDED **           *)
(*                                                                            *)
(*  Motive:  P : context -> conv_pb -> term -> term -> term -> Type            *)
(*                                                                            *)
(*  Conventions (the same as [typing_ind_env], PCUICTyping.v):                 *)
(*   - each *direct* recursive premise is handed over twice: the derivation    *)
(*     and its induction hypothesis;                                           *)
(*   - each *nested* recursive premise is handed over once, at the conjoined   *)
(*     relation [fun Δ t u A => cumulSpec0 .. Δ Conv t u A × P Δ Conv t u A],  *)
(*     using the very same combinators [All3] / [cumul_predicate] /            *)
(*     [cumul_branches] / [cumul_mfixpoint].  (This is [Prop_conj typing P Σ]  *)
(*     from PCUICTyping.v transposed to the 4-ary relation.)  Keeping the      *)
(*     pair together matters for [cumul_mfixpoint], whose element is a Σ-type: *)
(*     the sort [s] must be shared by the derivation and the IH.               *)
(*   - hypotheses are in DECLARATION ORDER, which is the order [destruct]      *)
(*     produces the goals in.                                                  *)
(*   - non-recursive side conditions are passed through verbatim.              *)
(* ========================================================================= *)
```

</details>

<details>
<summary>Original line 1406: Specialize [cumulSpec0_ind_all] to [Conv] throughout, including universe side conditions.</summary>

```text
(* ========================================================================= *)
(* [convSpec0_ind_all] -- the Conv-specialised principle.                     *)
(*                                                                            *)
(* Worth having?  Marginally, but it is cheap: every recursive premise of      *)
(* every constructor is either at [Conv] or at the *same* [pb] as its          *)
(* conclusion (Trans pb/pb, Sym Conv, Ind/Construct Conv, App pb+Conv, Lambda  *)
(* Conv, Prod Conv+pb, LetIn Conv, Case Conv, Proj Conv, Fix/CoFix Conv,       *)
(* iota_irrel pb, eta_fun Conv, eta_record Conv), so a [Conv]-rooted           *)
(* derivation is at [Conv] throughout.  The gain over just using [cumulSpec0_ind_all]     *)
(* pb-ignoring motive is that the *side conditions* specialise too:            *)
(* [compare_sort Σ Conv], [compare_universe Σ Conv], ... instead of the       *)
(* [pb]-generic ones.  It is derived from the above by instantiating the motive *)
(*    fun Γ pb t u A => (pb = Conv -> P Γ t u A).                              *)
(* ========================================================================= *)
```

</details>

<details>
<summary>Original line 1865: The fully dependent eliminator applies its motive to each constructor application</summary>

```text
(* ========================================================================= *)
(* [cumulSpec0_rect] -- FULLY DEPENDENT motive.                               *)
(*                                                                            *)
(*   P : forall Γ pb t u A, cumulSpec0 typing Σ Γ pb t u A -> Type             *)
(*                                                                            *)
(*  Trick that keeps this manageable: the motive is applied to the constructor *)
(*  application, which determines all five of [Γ pb t u A], so every           *)
(*  conclusion is written [P _ _ _ _ _ (<ctor> ...)].  No index expression is  *)
(*  ever repeated, and that repetition is what makes such a principle rot.     *)
(*                                                                            *)
(*  RECOMMENDATION: use [cumulSpec0_ind_all] unless you genuinely need to      *)
(*  compute over the derivation.  It costs you [All3_dep] /                    *)
(*  [cumul_predicate_dep] / [cumul_branches_dep] / [cumul_mfixpoint_dep] in    *)
(*  every statement, and projections ([.1], [.π1]) instead of pattern          *)
(*  matching in the nested premises.  For "cumulSpec0 ... -> X" goals -- what  *)
(*  this development wants -- the non-dependent motive above is enough.        *)
(* ========================================================================= *)
```

</details>

<details>
<summary>Original line 2405: Register the eliminators for [induction]</summary>

```text
(* The three principles are registered, so that plain [induction H] on a
   [cumulSpec0] hypothesis resolves to [cumulSpec0_ind] properly rather than
   through the by-name eliminator lookup deprecated in Rocq 9.2 (which warns
   "Found unregistered eliminator ... Use \"Register Scheme\" with it instead"
   at every call site).  Registration does not disturb [induction] /
   [destruct]: both produce the same 29 goals with the same hypotheses.
   Note that [induction H using (cumulSpec0_ind_all typing Σ P)] does NOT work
   ("Cannot recognize an induction scheme"), exactly as for [typing_ind_env];
   use [revert ...; apply (cumulSpec0_ind_all typing Σ P)] instead. *)
```

</details>

## PCUICTyping

[Current source](pcuic/theories/PCUICTyping.v)

<details>
<summary>Original line 144: Require a sort for the instantiated projection type</summary>

```text
(* PARANOID, exactly as [type_App] carries [tProd na A B : tSort s].  The
       conclusion type is read off the declaration and substituted with the
       scrutinee and the reversed parameter spine, and no other premise types
       it.  Carrying it makes VALIDITY a theorem of this branch outright: it
       was the ONE case of [PCUICValidityFull.validity_global_of] that was not
       proved, and the fact it was parked behind, [IndParamsStatement] and so
       [telescope_chain_app_env], was the last assumption every file of
       Conversion/ carried.  What saturating the rule does and does not buy:
       the parked fact is admissible, so the relation is unchanged in the
       metatheory, but on this branch the debt moves from "validity is
       conditional" to "the rule carries what a checker can compute". *)
```

</details>

<details>
<summary>Original line 588: This induction principle supplies hypotheses for global declarations, local contexts, and application spines</summary>

```text
(** *** An induction principle ensuring the Σ declarations enjoy the same properties.
    Also theads the well-formedness of the local context and the induction principle for it,
    and gives the right induction hypothesis on typing judgments in application spines,
    fix and cofix blocks. This general version allows to get the induction hypothesis on
    any subderivation of the head of applications.

    The specialized version `typing_ind_env` below is the one used in general, with
    no special case for applications.
 *)
```

</details>

## PCUICCumulSize

[Current source](pcuic/theories/PCUICCumulSize.v)

<details>
<summary>Original line 1: Simultaneous induction on typing and typed conversion</summary>

```text
(** * A size measure that descends into [cumulSpec0], and the combined
      simultaneous induction principle for [typing] / [cumulSpec0].

    This sits alongside [PCUICTyping]'s own [typing_size], which it does not
    replace: [typing_size] ignores the [cumulSpec0] argument of [type_Cumul],
    and every result in the repo that depends on its exact values keeps using
    it.  [typing_size'] below is the variant that does descend, and is only
    used by the principles proved here.

    ** Maintenance note: adding a [cumulSpec0] constructor.

    The design costs exactly one branch in [cumulSpec0_size] and one
    hypothesis in [typing_cumulSpec0_ind] per constructor, and no
    restructuring:
      - one [match] branch, [S] of the [Nat.max] of the measures of all its
        recursive premises -- [cumul_Cumul] has three (two [cumulSpec0], one
        [typing]) and needs nothing beyond nesting one more [mx];
      - one hypothesis, listing every recursive premise twice (derivation +
        motive) and every nested premise once at the conjoined relation;
      - one more [eapply C_n] in the [destruct] branch list.
    The [conj_step] tactic is driven by the *shape* of the premise, not by its
    position, so a constructor built only from premise forms that already occur
    elsewhere ([typing], [cumulSpec0], [lift_typing], [All_local_env], ...)
    needs no new helper: the [lift_typing] premises of [cumul_Lambda],
    [cumul_LetIn] and [cumul_η_fun] are absorbed by [lt_conj], which
    [cumul_Prod] also uses.  Note that
    [match goal] backtracks over hypotheses, so several premises of the same
    shape in one constructor (e.g. [cumul_Cumul]'s two [cumulSpec0] premises,
    at [pb] and at [Conv]) are disambiguated by unification of [apply], not
    by the order of the [first] alternatives.  A new premise form is the only
    thing that costs a new [*_conj] helper plus a new [conj_step] alternative.

    ** Writing a motive for [typing_cumulSpec0_ind].

    A motive that swaps the global environment, as environment weakening's
    [fun Δ t T => forall Σ', wf Σ' -> extends Σ.1 Σ' -> (Σ', Σ.2) ;;; Δ |- t : T]
    does, must ascribe the pair the type [global_env_ext] explicitly, either by
    writing [((Σ', Σ.2) : global_env_ext)] or by declaring the abbreviation that
    names it at that type.  Without the ascription the pair elaborates as a bare
    [prod], the [global_ext_constraints] coercion
    ([global_env_ext >-> UnivConstraintSet.t], [EnvironmentTyping.v:243]) never
    fires, and the failure surfaces far from its cause: three unrelated-looking
    type errors, on the universe side conditions rather than on the pair. *)
```

</details>

<details>
<summary>Original line 578: Eliminate paired derivations and induction hypotheses under nested premise combinators</summary>

```text
(* ========================================================================= *)
(** ** Motive-generic "un-conjoining" helpers.

    Mirror image of the [*_conj] family above, one lemma per [*_conj].
    [typing_cumulSpec0_ind] hands every nested premise over at the *conjoined*
    relation, e.g.
    [All_local_env (lift_typing1 (fun Delta t T => typing Sigma Delta t T x Ptyping Delta t T))],
    and every client then has to push that premise back down to whatever
    relation its own goal is stated at.  Written by hand that costs some 200
    lines per client (see [PCUICWeakeningEnvTyp]'s [*_wk] family, which is
    exactly the environment-weakening instance of what follows), so the
    recursion is done once here with the target relation left as a parameter.

    Where the premise is itself indexed by a global environment
    ([case_side_conditions], [case_branch_typing], [primitive_typing_hyps],
    [is_relevant], [is_irrelevant]) the *target* environment is a parameter
    too, since a client such as environment weakening lands in a different
    one.  The parts of those premises that are not about the two relations
    ([consistent_instance_ext] in [case_side_conditions], [wf_universe] in
    [primitive_typing_hyps], the universe instance comparison in
    [cumul_predicate]) cannot be transported generically, so each is taken as
    an extra hypothesis rather than being assumed to hold on the nose.

    Argument convention: every helper takes [Σ] and exactly one of the two
    motives, [Ptyping] for the ten typing-side helpers and [Pcumul] for the
    five conversion-side ones (this is what the per-lemma [Proof using] buys).
    Both are then determined by the premise, so [eapply lt_conj_impl] and
    friends leave no uninferable placeholder behind; the [*_conj] family above
    takes all of [Σ Ptyping Pcumul n Xt Xc] uniformly instead, because there
    [conj_step] supplies [Xt] and [Xc] and they pin the motives down.

    [cumul_mfixpoint_conj_impl] goes through [all2_mfix_conj_impl] for the same
    reason [cumul_mfixpoint_conj] goes through [all2_mfix_conj]: the element
    predicate mentions [fix_context mfix], the very list the [All2] ranges
    over, so the induction only goes through once that context has been
    abstracted into a separate parameter.  Clients should reuse
    [all2_mfix_conj_impl] rather than rediscover this.

    This family serves clients whose target relation is UNIFORM IN THE CONTEXT
    (environment weakening).  A client that also moves the context and the
    terms (renaming, instantiation, substitution) wants [ConjMapHelpers]
    below instead; the two are independent and a client may use both.        *)
(* ========================================================================= *)
```

</details>

<details>
<summary>Original line 815: Transport paired derivations and induction hypotheses to a target context and mapped terms</summary>

```text
(* ========================================================================= *)
(** ** Motive-generic "un-conjoining" helpers, second family: the target moves.

    The [*_conj_impl] family above takes an implication

      [forall Delta t T, Sigma ;;; Delta |- t : T -> Ptyping Delta t T -> Q Delta t T]

    quantified over an ARBITRARY [Delta], whose conclusion keeps the premise's
    own context and terms.  That is right for a client whose target relation is
    uniform in the context, environment weakening being the example, and it is
    useless for one whose target relation is not.  Renaming is the counterexample
    that motivated this second family: its [Q] can be discharged only at the one
    [Gamma] it holds a [renaming] out of, and its conclusion has to land in a
    RENAMED context on RENAMED terms.  Instantiating [*_conj_impl] there forces
    [Q := Ptyping], which makes the helper the identity.

    The implication here is therefore

      [forall t T, Sigma ;;; Gamma |- t : T -> Ptyping Gamma t T -> Q Delta (h t) (h T)]

    with [Gamma] FIXED at the premise's own context, [Delta] the corresponding
    target context and [h] the term map at that context.  The task's suggested
    [Q (g Gamma) (h t) (h T)] is this with [g Gamma] named [Delta] outright: no
    client ever needs [g] as a function, since it always already holds the one
    target context it is mapping into, and taking it as a function would only
    force every instance to name a context map that has to be defined anyway.
    [rename f], [inst sigma] and [subst s k] are all instances of [h], and
    [Delta] is the client's own target context in each.

    ** What this family covers, and what it deliberately does not

    Covered, i.e. every premise form whose sub-derivations live at the
    premise's own [Gamma]: [lift_typing1], [All (on_def_type ...)], [ctx_inst]
    (the context is fixed; it is the TELESCOPE that moves, which is why the
    three telescope equations below are parameters), [is_relevant],
    [is_irrelevant], [primitive_typing_hyps], and [All3] of [cumulSpec0].
    Seven of the fifteen.

    NOT covered, by decision rather than by omission: the eight forms whose
    sub-derivations live under a context EXTENSION ([All_local_env] on
    [Gamma ,,, Xi], [All (on_def_body ...)], [case_side_conditions] and
    [case_branch_typing] as wholes, [cumul_predicate], [cumul_branches],
    [all2_mfix], [cumul_mfixpoint]).  For those the helper would have to be
    handed, per extension, the client's transport into the extended target
    context, plus the client's own commutation lemma identifying the mapped
    extension ([rename_fix_context], [inst_case_branch_context_rename], ...).
    Both are client data that no combinator can manufacture, and writing them
    as hypotheses makes the helper's statement longer than the client code it
    would replace: [PCUICRenameTyp]'s [cumul_branches_rename] is 41 lines, of
    which 8 are the [All3] recursion this family could do and 33 are the
    per-branch [renaming] and the [inst_case_branch_context_rename] rewrite
    that it could not.  What those eight forms actually want is not a different
    implication shape but an abstract substitution algebra (a representation
    type [R], [tm : R -> term -> term], [up : nat -> R -> R], a transport
    relation and its commutation lemmas), which is a much larger piece of
    infrastructure than this file.

    Argument convention matches [*_conj_impl]: [Sigma] plus exactly one motive.
    The [forall s, h (tSort s) = tSort s] side condition is what
    [lift_typing_map] needs and what keeps a sort index fixed under [h]; every
    intended instance discharges it with [fun _ => eq_refl].                  *)
(* ========================================================================= *)
```

</details>

<details>
<summary>Original line 996: Simultaneous induction supplies hypotheses across [type_Cumul] and the typing premises of conversion</summary>

```text
(* ========================================================================= *)
(** ** The combined, constructor-shaped induction principle.

    One hypothesis per [typing] constructor (15) and one per [cumulSpec0]
    constructor (29).  Conventions, matching [typing_ind_env] and
    [cumulSpec0_ind_all]:
      - every *direct* recursive premise is handed over twice (derivation +
        induction hypothesis);
      - every *nested* premise is handed over once at the conjoined relation
        ([TP] for typing, [cumulP pb] for conversion), reusing the very same
        combinators ([All_local_env], [lift_typing1], [on_def_*], [ctx_inst],
        [All3], [cumul_predicate], [cumul_branches], [cumul_mfixpoint]);
      - non-recursive side conditions are passed through verbatim.
    The new content w.r.t. the existing principles is:
      - [X_Cumul] receives [Pcumul Γ Conv A B (tSort s)];
      - every [cumulSpec0] hypothesis that stores a [typing] derivation also
        receives the corresponding [Ptyping] fact.
    One premise is handed over that no constructor carries: the four fixpoint
    cases ([type_Fix], [type_CoFix], [cumul_Fix], [cumul_CoFix]) receive
    [wflP (Γ ,,, fix_context mfix)], the conjoined-relation analogue of the
    [PΓ Σ (Γ ,,, types)] that [typing_ind_env] hands over in its two fixpoint
    cases, and [cumul_Fix] / [cumul_CoFix] receive it for [mfix'] as well.
    It comes from the same place there and here, [typing_wf_local] of an
    [on_def_body] derivation; see [fix_wfl_conj].  Without it a client whose
    target relation is not uniform in the context has to rebuild it by hand,
    and cannot use upstream's [All_mfix_wf] to do so if weakening is
    downstream of what it is proving (renaming's case: that reconstruction
    was 82 lines).                                                            *)
(* ========================================================================= *)

(** The [let]-bound arguments of [type_Case] / [cumul_Case] / [cumul_iota_*] /
    [cumul_η_record] make the index arguments of a size differ *syntactically*
    between the goal (where the [let] has been expanded) and the derivation
    (where it has not).  [lia] compares atoms syntactically, so the local
    definitions have to be unfolded first. *)
```

</details>

## PCUICWeakeningEnvTyp

[Current source](pcuic/theories/Typing/PCUICWeakeningEnvTyp.v)

<details>
<summary>Original line 2: Environment weakening for typing and typed conversion, proved simultaneously because [type_Cumul] stores a conve…</summary>

```text
(** * Environment weakening, on the fully typed conversion fork.

    Stage 0 port of upstream Typing/PCUICWeakeningEnvTyp.v, plus the pieces
    that had to wait for [PCUICCumulSize]: [weakening_env] itself, together
    with [weakening_env_cumulSpec0], [weaken_env_prop_typing] and the
    [on_declared_*] / [weaken_wf_local] family built on them.  The
    [type_Cumul] case has to transport the stored [cumulSpec0] derivation, so
    that half of the file runs the simultaneous principle
    [typing_cumulSpec0_ind] of [PCUICCumulSize] rather than [typing_ind_env]. *)
```

</details>

## PCUICOnFreeVarsSpec

[Current source](pcuic/theories/Conversion/PCUICOnFreeVarsSpec.v)

<details>
<summary>Original line 38: The lift in each projection&#x27;s motive absorbs the predicate-context binders, so the projection accumulator stays …</summary>

```text
(** ** [make_projections] *)

(** [make_projections] rebuilds, for every *assumption* [d] of [ctx_args], a
    [tCase] whose *return predicate* is
    [lift0 #|pcontext| (subst0 proj_list (expand_lets ctx_args (decl_type d)))].
    That slot is traversed under [#|pcontext|] binders, so it is checked under
    [shiftnP #|pcontext| P]; the explicit [lift0] absorbs exactly that shift,
    since [on_free_vars (shiftnP k P) (lift0 k t)] follows from
    [on_free_vars P t].  The accumulator [proj_list] therefore only ever has to
    be [on_free_vars]-good for [P] itself, and the induction runs at a fixed
    predicate.

    Without that [lift0] the substituted term would sit directly in the
    predicate slot, so [proj_list] would have to be good for [P] and for every
    iterated [shiftnP #|pcontext|] of it; since
    [on_free_vars P t -> on_free_vars (shiftnP k P) t] is not valid for an
    arbitrary [P], that would force a [down_closedP] side condition and a chain
    of weakening steps. *)

(** Every term of a [ctx_inst] instance has a type. *)
```

</details>

<details>
<summary>Original line 68: Closedness is required of the stored [bctx]; [ctx] supplies the branch-body indices</summary>

```text
(** The hypothesis on the entries is just [on_free_vars_ctx P ctx_args]:
    the type of the [i]-th declaration is open [#|ctx_args| - S i] binders
    deeper than [P], which is what [on_free_vars_ctx] says, and
    [on_free_vars_expand_lets_k] turns that into openness of
    [expand_lets ctx_args] at [shiftnP (context_assumptions ctx_args) P], the
    depth at which [proj_list] is substituted.

    Note which of the two contexts each hypothesis is about.  [bctx] is the one
    stored in the [bcontext] slot of the generated branches, so it is the one
    [on_free_vars] tests with [test_context_k .. #|pparams|]; that is why the
    closedness hypothesis is on [bctx] and not on [ctx].  [ctx] contributes
    only its length: the body of each generated branch is
    [tRel (#|ctx| - S #|ctx_args|)], which must be in scope for
    [shiftnP #|bctx| P], hence the [#|bctx| = #|ctx|] hypothesis, and
    [#|ctx_args| <= #|ctx|] keeps that index below [#|ctx|] uniformly along the
    recursion (it holds at the call site, where [ctx_args = ctx]). *)
```

</details>

<details>
<summary>Original line 327: Prove openness generically in the typing relation, assuming openness of typed terms, contexts, and declaration data</summary>

```text
(** ** the openness theorem *)

(** The generic workhorse.  [cumulSpec0] is parameterised by [typing]; the
    only metatheory this proof needs about it is packaged as the explicit
    premises below, all of which are instances of lemmas about the real
    [typing] found in [PCUICClosedTyp] / [PCUICClosed]:

    - [Hty]        : [subject_is_open_term] + [type_is_open_term]
                     (themselves [subject_closed] / [type_closed]);
    - [Hcstty]     : [declared_constant_closed_type];
    - [Hcstbody]   : [declared_constant_closed_body];
    - [Hprojty]    : [declared_projection_closed_type];
    - [Hwfl]       : [wf_local_closed_context];
    - [Hindpctx]   : [closed_ind_predicate_context] (+ [declared_minductive_closed]
                     and [declared_minductive_ind_npars] to phrase it at
                     [ind_npars] rather than [context_assumptions ind_params]);
    - [Hcstrbctx]  : [closed_cstr_branch_context_npars].

    Stating them as premises (rather than [Axiom]s) keeps every case that does
    NOT depend on them genuinely checked; they are all discharged, with no
    extra assumption, in [cumulSpec0_is_open] below. *)
```

</details>

## PCUICRenameConv

[Current source](pcuic/theories/Conversion/PCUICRenameConv.v)

<details>
<summary>Original line 2: Syntactic renaming lemmas for contexts, case data, and generated projections</summary>

```text
(* Port of upstream Conversion/PCUICRenameConv.v, restricted to its syntactic
   half (upstream lines 1 to 925).  Dropped: red1_rename, red_rename,
   conv_renameP and cumul_renameP, which rest on the reduction theory this
   branch does not have; the typed conversion analogue is a separate stage.
   Added at the end: the four lemmas that Conversion/PCUICOnFreeVarsConv.v
   cannot carry, because they depend on urenaming_context and
   rename_inst_case_context, and the analysis of make_projections. *)
```

</details>

<details>
<summary>Original line 1018: Renaming commutes with the expanded field types used by [make_projections]</summary>

```text
(** ** Renaming and [make_projections]

    [make_projections] (PCUICCumulativitySpec) builds, for each *assumption* [d]
    of [ctx_args], a [tCase] whose return predicate is
    [lift0 #|pcontext| (subst0 proj_list (expand_lets ctx_args (decl_type d)))],
    with [proj_list] the projections already built for the tail of [ctx_args],
    and whose single branch is [mk_branch bctx (tRel (#|ctx| - S #|ctx_args|))].

    The [lift0 #|pcontext|] is what makes the commutation lemma below
    statable at all.  Without it, [proj_list] occurs at two different binder
    depths, once as the tail of the list being built, in the ambient scope, and
    once inside [preturn], which [rename] traverses under
    [shiftn #|p.(pcontext)| f]; the discrepancy grows by another [#|pcontext|]
    at each level of the recursion, and the same applies to [c], to [pparams]
    and to the [ctx_args] entries.  No pair of renamings [r0], [r1] can then
    make the image of [make_projections] under [rename S] equal to the
    [make_projections] of the renamed arguments, already at
    [#|ctx_args| = 2].  [on_free_vars] escapes this because a predicate can be
    re-run at [shiftnP #|pcontext| P] (that is what the [down_closedP]
    hypothesis of [on_free_vars_make_projections] buys); an equation has no
    such escape hatch.  With the lift, [rename (shiftn k f)] commutes with
    [lift0 k] ([rename_shiftnk]), so every occurrence of [proj_list], of [c]
    and of [pparams], at every depth, is renamed by the
    same [f].  The lemma holds with no side condition beyond the two
    length constraints, and [ctx_args] is renamed by [rename_context], which
    is exactly the pointwise renaming the entries need: [rename_context_alt]
    renames the [i]-th declaration by [shiftn (#|ctx_args| - S i) f], the
    number of declarations of [ctx_args] below it. *)

(** Renaming commutes with [expand_lets], which is what the return predicate of
    each generated projection substitutes into. *)
```

</details>

## PCUICInstConv

[Current source](pcuic/theories/Conversion/PCUICInstConv.v)

<details>
<summary>Original line 2: Syntactic instantiation lemmas for contexts, telescopes, and expanded lets</summary>

```text
(** Purely syntactic part of upstream Conversion/PCUICInstConv.v, ported to the
    Rocq4Lean-spec-only branch.

    Left out on purpose:
    - [red1_inst], which needs the reduction theory deleted on this branch;
    - [inst_conv], [inst_cumul], [inst_conv_decls], [inst_cumul_decls] and the
      [inv_on_free_vars_decl] tactic that only serves them, which need
      cumulativity;
    - [typed_inst], [inst_wf_local], [wf_local_app_inst], which need typing;
    - [well_subst_Up], [well_subst_Up'], [well_subst_app], [well_subst_app_up]:
      these go through weakening for typing and are deferred to a later step;
    - [map_array_model_set_value] / [_set_default] / [_set_type], whose
      [set_array_*] setters live in PCUICReduction and which are only used by
      [red1_inst].

    Added here, with no upstream counterpart: [inst_mkProd_or_LetIn],
    [inst_it_mkProd_or_LetIn], [inst_expand_lets].

    Naming note: upstream calls the context-append lemma [inst_app_context]
    (not [inst_context_app]) and the singleton-substitution lemma
    [subst10_inst] (not [inst_subst10]); both names are kept as upstream. *)
```

</details>

<details>
<summary>Original line 1089: The lift in each projection&#x27;s motive commutes with instantiation under [pcontext]</summary>

```text
(** ** Instantiation and [make_projections]

    The counterpart of [PCUICRenameConv.rename_make_projections], and it holds
    for the same reason.  [make_projections] lifts the motive of each generated
    projection by [lift0 #|pcontext|], and [inst (up k f)] commutes with
    [lift0 k] ([inst_lift]), so the projection list, the scrutinee and the
    parameters are all instantiated by the same [f] at every depth of the
    recursion.  That lift is what makes the statement expressible at all, just
    as on the renaming side: without it the projection list would occur at two
    different binder depths, growing by another [#|pcontext|] at each level.

    [ctx_args] is instantiated by [inst_context], which is the pointwise
    instantiation its entries need: the [i]-th declaration is instantiated by
    [⇑^(#|ctx_args| - S i) f], the number of declarations of [ctx_args] below
    it. *)
```

</details>

## PCUICWeakeningConv

[Current source](pcuic/theories/Conversion/PCUICWeakeningConv.v)

<details>
<summary>Original line 2: Syntactic context weakening as a renaming</summary>

```text
(** * Weakening of the local context: the syntactic layer.

    Port of upstream [Conversion/PCUICWeakeningConv.v] to the fully typed
    conversion fork.  Everything upstream states here about *reduction* and
    about the *untyped* cumulativity relation ([weakening_red],
    [weakening_cumul], [weakening_conv]) is gone: this branch has no untyped
    relation to weaken.  What survives is the part that is pure syntax, and it
    survives unchanged, because weakening is nothing but a particular renaming:

      [weakening_renaming] : the map [lift_renaming #|Γ''| #|Γ'|] is a valid
      [urenaming] from [Γ ,,, Γ'] to [Γ ,,, Γ'' ,,, lift_context #|Γ''| 0 Γ'].

    The typed counterparts (weakening for [typing] and for [cumulSpec0]) are in
    [Typing/PCUICWeakeningTyp.v], since both go through
    [Typing/PCUICRenameTyp.v]. *)
```

</details>

## PCUICRenameTyp

[Current source](pcuic/theories/Typing/PCUICRenameTyp.v)

<details>
<summary>Original line 2: Simultaneous renaming of typing and typed conversion via [typing_cumulSpec0_ind]</summary>

```text
(** * Renaming for typing and for typed conversion, simultaneously.

    Port of upstream [Typing/PCUICRenameTyp.v] to the fully typed conversion
    fork.  Because [cumulSpec0] here stores [typing] derivations and carries a
    type index, renaming for typing and renaming for conversion have to be
    proved at the same time, over [PCUICCumulSize]'s [typing_cumulSpec0_ind].
    The main result is [typing_cumulSpec0_rename]; the convenient corollaries
    [typing_rename_P], [cumulSpec0_rename] and [typing_rename] are at the end.

    ** What is taken on trust

    Nothing.  All 43 constructor cases are proved and every result in the file
    is closed by [Qed].  The [cumul_iota_irrel] case is the one that is long
    enough to be worth reading on its own, so it is kept as a separate lemma,
    [cumul_iota_irrel_rename], rather than inlined in the induction.

    ** Why [is_closed_context Γ] appears on the conversion side

    The conversion motive carries [is_closed_context Γ] because several rules
    need [PCUICOnFreeVarsSpec.cumulSpec0_is_open] on their own premises (for
    instance [cumul_iota_rel] needs the branch contexts to be closed under the
    parameters before [rename_iota_red] applies, and [cumul_Lambda] needs the
    domain open before it can extend the context).  Openness is thus a theorem
    invoked at each such rule, never a hypothesis threaded through the
    induction: a sub-derivation's type index is not a function of the
    conclusion's, so threading is not even statable here.

    ** What had to be ported or newly proved

    The purely syntactic commutation lemmas that this fork's
    [Conversion/PCUICRenameConv.v] does already have are used as they are.  The
    first section below ports the ones upstream keeps in *this* file (they need
    [wf Σ] and a [declared_*] hypothesis: [rename_case_branch_type],
    [rename_wf_fixpoint], [rename_prim_type], ...) and adds two families that
    exist nowhere:

    - [case_predicate_context_eq] / [case_branch_context_eq], saying that the
      contexts [type_Case] speaks of ([case_predicate_context],
      [case_branch_context]) are *equal*, not merely alpha-equal, to the ones
      [cumul_predicate] / [cumul_branches] speak of ([inst_case_predicate_context],
      [inst_case_branch_context]).  Upstream only has the alpha version
      ([PCUICAlpha.inst_case_predicate_context_eq]) and then transports
      [wf_local] along alpha, which needs [typing_alpha], a theorem downstream
      of renaming.  Equality holds outright: both contexts take their binder
      names from [pcontext]/[bcontext] and their types from the declaration,
      which [conv_pctx] / the branch alpha-equation say are the same.

    The well-formedness of the renamed fixpoint context, on the other hand,
    does not have to be rebuilt here.  [typing_cumulSpec0_ind] hands
    [All_local_env (lift_typing1 ...) (Γ ,,, fix_context mfix)] over in its
    four fixpoint cases, exactly as [typing_ind_env] hands [PΓ Σ (Γ ,,, types)]
    over in its two, so [wfl_ren] applies to it directly.  (Upstream's
    [All_mfix_wf] could not have replaced it: it goes through weakening, which
    in this development is a consequence of renaming.) *)
```

</details>

<details>
<summary>Original line 760: Rename the case side conditions, commute renaming with [make_projections] and [iota_red], then transport the typ…</summary>

```text
(** ** The [cumul_iota_irrel] case, split off as its own lemma

    This is the [cumul_iota_irrel] case of the induction below, with the two
    motives already plugged in.  It is kept out of line only because it is
    long: the case has to push a renaming through the [tCase] bookkeeping, as
    [cumul_iota_rel] does, *and* through the projection list the rule's reduct
    is applied to.

    It follows [cumul_iota_rel] step by step.  The [tCase] side conditions go
    through [csc_rename] and [cbt_rename], the openness facts the syntactic
    lemmas ask for come from [case_open_facts_typing], and the reduct is
    handled by [Conversion/PCUICRenameConv]'s [rename_make_projections_ctx],
    which commutes [rename] with the generated projections, followed by
    [rename_iota_red] for the [iota_red 0] around them.  The one extra step
    over [cumul_iota_rel] is the last premise, a conversion stated in the
    branch context [cbty.1]: its induction hypothesis is applied at the
    renaming of that context, which [wfl_ren] and [urenaming_context] supply,
    exactly as the predicate context is handled in the other [tCase] rules. *)
```

</details>

## PCUICWeakeningTyp

[Current source](pcuic/theories/Typing/PCUICWeakeningTyp.v)

<details>
<summary>Original line 2: Context weakening for typing and typed conversion, derived from renaming</summary>

```text
(** * Weakening of the local context, for typing and for typed conversion.

    Port of upstream [Typing/PCUICWeakeningTyp.v].  Everything here is a
    corollary of [Typing/PCUICRenameTyp.v] and of the single syntactic fact
    [Conversion/PCUICWeakeningConv.weakening_renaming].

    Two things are specific to this fork.

    - [weakening_cumulSpec0] has no upstream analogue: upstream weakens the
      *untyped* cumulativity relation, which this branch does not have.  It is
      the exact conversion companion of [weakening_typing] and comes out of
      [cumulSpec0_rename] the same way.

    - [cumulSpec0_wf_local].  [renaming] carries [wf_local] of the *target*
      context, so weakening a conversion derivation living in [Γ ,,, Γ']
      requires [wf_local Σ (Γ ,,, Γ')], which the statement of
      [weakening_cumulSpec0] does not assume.  It does not have to: the
      judgement itself supplies it.  Every rule of [cumulSpec0] carries, in the
      context of its conclusion, either [All_local_env (lift_typing1 (typing
      Σ)) Γ], or a [typing] / [lift_typing] premise, or a [cumulSpec0] premise
      whose induction hypothesis gives it.  This is the same observation the
      header of [PCUICCumulTyping.v] records when it explains why [wf_local Σ
      Γ] is not among the hypotheses of [cumulSpec0_typing]; here it is turned
      into a lemma. *)
```

</details>

## PCUICSubslet

[Current source](pcuic/theories/PCUICSubslet.v)

<details>
<summary>Original line 15: Typed substitution lists and their context operations</summary>

```text
(** * The substitution-list layer of PCUICSubstitution.

    This is the part of upstream [PCUICSubstitution.v] that does not depend on
    the typing substitution theorem (nor on [type_inst]), and does not depend on
    reduction or on the untyped cumulativity relation.  It is self-contained and
    can be compiled before instantiation for typing lands.

    Also gathered here are the purely substitution-list lemmas that upstream
    happens to state in [PCUICSpine.v] ([subslet_app], [subslet_skipn],
    [untyped_subslet_skipn], [untyped_subslet_eq_subst],
    [subslet_eq_context_alpha]) and in [PCUICArities.v] ([subslet_app_closed],
    [subslet_app_inv]), since they belong to this layer.
*)
```

</details>

## PCUICInstTyp

[Current source](pcuic/theories/Typing/PCUICInstTyp.v)

<details>
<summary>Original line 2: Simultaneous instantiation of typing and typed conversion</summary>

```text
(** * Instantiation for typing and for typed conversion, simultaneously.

    Port of upstream [Typing/PCUICInstTyp.v] to the fully typed conversion
    fork.  It stands to [Conversion/PCUICInstConv.v] exactly as
    [Typing/PCUICRenameTyp.v] stands to [Conversion/PCUICRenameConv.v], and it
    is deliberately written in that file's shape: same two motives, same
    per-extension transport lemmas, same use of [typing_cumulSpec0_ind].  The
    duplication between the two is a decision, not an oversight; removing it
    would mean an abstract substitution algebra, which we chose not to build.

    ** What is taken on trust

    Nothing.  All 43 constructor cases are proved and every result in the file
    is closed by [Qed].  As in [PCUICRenameTyp.v], the [cumul_iota_irrel] case
    is kept out of line, as [cumul_iota_irrel_inst], because of its length.

    ** Why [well_subst] and not [closed_subst]

    The hypothesis carried through the induction is [Σ ;;; Δ ⊢ σ : Γ]
    ([well_subst]), not [closed_subst].  A typed conversion rule stores
    [typing] derivations, so its [cumul_rel] / [cumul_Lambda] / ... cases need
    [Σ ;;; Δ |- σ x : _], which [closed_subst] does not supply.  Upstream can
    afford [closed_subst] for [inst_cumulSpec] only because its cumulativity
    relation is untyped.

    ** Why [is_closed_context Γ] appears on the conversion side

    Same reason as in [PCUICRenameTyp.v]: several rules need
    [PCUICOnFreeVarsSpec.cumulSpec0_is_open] on their own premises.  Openness
    is a theorem invoked at each such rule, never a hypothesis threaded through
    the induction.

    ** One change to a shared definition: [usubst] now preserves types

    [Syntax/PCUICInstDef.usubst] gained a fourth conjunct in the left disjunct
    of its let-case, [rename (rshiftk (S x')) decl'.(decl_type) =
    decl.(decl_type).[/^(S x) o_s sigma]], written there in sigma-calculus form.
    It is forced by [cumul_rel], whose conclusion carries the type index
    [lift0 (S i) decl.(decl_type)]: when the substitution sends the let-bound
    variable [i] to a variable [x'] of the target context, the instantiated
    derivation has to be a [cumul_rel] at [x'], whose type index is
    [lift0 (S x') decl'.(decl_type)], and nothing else in the judgement can
    move it to the required one.  [urenaming] already carries exactly this
    equation, for every variable rather than only for let-bound ones, which is
    why the renaming development never met the problem.

    The equation cannot be hoisted out of the disjunct: a substitution list may
    send a let-bound variable to a term that happens to be a [tRel] whose
    declared type is only *convertible* to the substituted one, and there
    [subslet_usubst] takes the right disjunct, where the conclusion is closed
    by [cumul_Refl] instead.  The five places that build a [usubst]
    ([usubst_ext], [usubst_Up], [usubst_Up'], [subs_usubst], [subslet_usubst])
    prove the new conjunct by the same script that already proved the
    [decl_body] one next to it.

    ** The four deferred [well_subst] lemmas

    [Conversion/PCUICInstConv.v] deferred [well_subst_Up], [well_subst_Up'],
    [well_subst_app] and [well_subst_app_up] because they route through
    weakening for typing, which on this branch is a *consequence* of renaming
    and so lives downstream of [PCUICInstConv.v].  They are proved here, at the
    head of the file, from [Typing/PCUICWeakeningTyp.weakening_rename_typing];
    the proofs are upstream's verbatim.  [wf_local_app_inst] follows them, and
    was deferred for the same reason. *)
```

</details>

<details>
<summary>Original line 536: Instantiate the case side conditions, then commute instantiation with [make_projections] and [iota_red]</summary>

```text
(** ** The [cumul_iota_irrel] case, split off as its own lemma

    The exact analogue of [PCUICRenameTyp.cumul_iota_irrel_rename], kept out of
    line for the same reason, its length, and proved by the same route as the
    [cumul_iota_rel] case just above: [csc_inst] and [cbt_inst] for the [tCase]
    side conditions, [case_open_facts_typing] for the openness facts the
    syntactic lemmas ask for, and, for the reduct,
    [Conversion/PCUICInstConv]'s [inst_make_projections_ctx] followed by
    [inst_iota_red].

    [inst_make_projections] is the one lemma this case needs that upstream
    does not have.  It is statable only because the motive of
    [make_projections] carries a [lift0 #|pcontext|]; with that lift in
    place it holds exactly as its renaming twin does, since [inst (up k σ)]
    commutes with [lift0 k] ([inst_lift]), so the projection list, the
    scrutinee and the parameters are instantiated by the same [σ] at every
    depth of the recursion. *)
```

</details>

## PCUICSubstitution

[Current source](pcuic/theories/PCUICSubstitution.v)

<details>
<summary>Original line 2: Substitution for typing and typed conversion, derived from instantiation using [subslet_well_subst]</summary>

```text
(** * Substitution for typing and for typed conversion.

    The remaining half of upstream [PCUICSubstitution.v]: the part that follows
    from [type_inst].  Its substitution-list layer already lives in
    [PCUICSubslet.v], and [subslet_well_subst] there is the bridge, so
    everything below is a corollary of [Typing/PCUICInstTyp.v].

    Differences from upstream, all of them consequences of this fork's shape:

    - Upstream's [substitution_prop] is an [env_prop], because upstream's
      [type_inst] is one.  Here [type_inst] is proved for a fixed [Σ] over
      [typing_cumulSpec0_ind], so [substitution_prop] is a plain lemma and
      [substitution_wf_local] has to be proved separately rather than read off
      the [env_prop]'s local-context component; [inst_wf_local] below does that
      work, from [wf_local_app_inst_P].

    - [substitution_cumulSpec0] is the conversion companion of [substitution].
      Upstream has [substitution_wt_cumul_pb] instead, which substitutes into
      the *untyped* cumulativity relation this branch does not have. *)
```

</details>

## PCUICContextConversionTyp

[Current source](pcuic/theories/Typing/PCUICContextConversionTyp.v)

<details>
<summary>Original line 2: Simultaneous context conversion for typing and typed conversion</summary>

```text
(** * Context conversion for typing and for typed conversion, simultaneously.

    Port of upstream [Typing/PCUICContextConversionTyp.v] to the fully typed
    conversion fork.  It is deliberately written in the shape of
    [Typing/PCUICRenameTyp.v] and [Typing/PCUICInstTyp.v]: same two motives,
    same per-extension transport lemmas, same single pass through
    [PCUICCumulSize.typing_cumulSpec0_ind].  The duplication between the three
    is a decision, not an oversight; removing it would mean an abstract
    framework over renaming, instantiation and context conversion, which has
    been declined on the grounds that the sigma calculus already serves that
    purpose.

    ** What is taken on trust

    Nothing.  Unlike its two predecessors this file has no parked rule:
    [cumul_iota_irrel] is proved here like every other rule.  The reason is
    that this client keeps the terms fixed and moves only the context, so the
    [make_projections] encoding in that rule's conclusion is literally the same
    term on both sides and needs no commutation lemma.  What blocked renaming
    and instantiation there was [rename_make_projections] / its [inst]
    counterpart; there is no context-conversion analogue to prove.

    ** One change to the statement: the context relation carries typing

    The hypothesis is not [cumul_pb_context (cumulSpec0 typing) Cumul Σ Γ' Γ]
    but [cumul_pb_context cumul_typed Cumul Σ Γ' Γ], where

      [cumul_typed Σ Γ pb t u A := (Σ ;;; Γ ⊢ t ≤s[pb] u : A) × (Σ ;;; Γ |- u : A)].

    That is, each declaration of the relation carries, besides the conversion
    of the two declared types, the typing of the RIGHT-HAND one at the very
    sort the conversion is indexed by.  The [type_Rel] case forces it and
    nothing weaker will do.  Spelled out: [type_Rel] at [Γ'] types [tRel n] at
    [lift0 (S n) decl'.(decl_type)], the goal is at [lift0 (S n)
    decl.(decl_type)], and the step between them is [type_Cumul], whose second
    premise is [Σ ;;; Γ' |- lift0 (S n) decl.(decl_type) : tSort s] with [s]
    the sort of the conversion stored in the context relation.  The well
    formedness of [Γ] does supply a typing of [decl.(decl_type)], but at the
    sort [wf_local] happens to record, and re-indexing a typing from one sort
    to another is uniqueness of sorts, which this branch does not have.
    Getting that premise out of the conversion alone is exactly
    [PCUICCumulTyping.Cumulativity_implies_typing], which is what this file
    exists to help prove; assuming it here would be circular.  The same
    obstruction reappears in [cumul_rel], and the same decoration answers it.

    The decoration costs the clients nothing.  Every context relation built in
    this development is built either from a well-formed context, where
    [wf_local] supplies both components ([cumul_ctx_pb_refl] below), or from a
    conversion whose typing side is already in hand, which is the situation of
    all four right halves of [PCUICCumulTyping.v] that name context
    conversion: their induction hypothesis types both sides of every premise.

    ** One hypothesis dropped: [is_closed_context Γ]

    [PCUICRenameTyp.v] and [PCUICInstTyp.v] carry [is_closed_context Γ] on the
    conversion motive because several of their rules invoke
    [PCUICOnFreeVarsSpec.cumulSpec0_is_open] to see that a binder type is open
    before pushing it onto the context.  Here the target context is given
    well formed and every extension of it is built from a [typing] derivation,
    so openness is never needed: [is_closed_context Γ'], where a rule wants it
    ([cumul_Trans]), comes from [wf_local Σ Γ'] through
    [wf_local_closed_context].  The hypothesis is therefore not part of the
    statement.

    ** Which family of [PCUICCumulSize] helpers fits

    [ConjMapHelpers], not [ConjImplHelpers].  [ConjImplHelpers] takes its
    implication at an ARBITRARY context, [forall Delta t T, ... -> Q Delta t T],
    and the motive here can only be discharged at the ONE [Gamma] the caller
    holds a context relation out of, exactly as for renaming.  So the
    [*_conj_impl] family is unusable, and the [*_conj_map] family, whose
    implication fixes [Gamma] and lands in a separate target context [Delta],
    is the one that fits, with the term map [h] taken to be the identity.
    The two families split on whether the TARGET RELATION is uniform in the
    context: [ConjImplHelpers] fits a client whose conclusion holds at every
    context at once (environment weakening), while a client that keeps the
    terms fixed but moves the context is on the [ConjMapHelpers] side.

    Neither family is used in the end.  At the identity map the
    [*_conj_map] statements return [map h l], [judgment_map h j],
    [map_decl h d], none of which is convertible to its argument, so every
    call site would have to undo the identity map by rewriting first.  Each
    transport below is therefore written out, which costs two to five lines
    apiece and reads better.  That is a fact about identity instances of the
    combinators, not about which family fits: a client that moved the terms
    as well as the context would want [ConjMapHelpers] here. *)
```

</details>

<details>
<summary>Original line 106: Decorate context conversion with right-hand typing witnesses so it can transport typing premises declaration by …</summary>

```text
(* ========================================================================= *)
(** * The context relation                                                   *)
(* ========================================================================= *)

(** The four-place conversion the context relation is instantiated at: a typed
    conversion together with the typing of its right-hand side.  See the
    header for why the typing is there. *)
```

</details>

<details>
<summary>Original line 207: The typing and conversion motives keep terms fixed, so neither needs a context-closedness invariant.</summary>

```text
(** The two motives.  Neither carries [is_closed_context]; see the header. *)
```

</details>

<details>
<summary>Original line 775: The projection terms stay fixed under context conversion</summary>

```text
(* C21. cumul_iota_irrel.  Unlike its renaming and instantiation twins this
     case is PROVED, not parked: the terms do not move, so the
     [make_projections] encoding in the conclusion is the same term on both
     sides and no commutation lemma is needed.  The only work is the branch
     context of the 0-th branch, which [case_branch_typing] supplies at index
     0 through [All2i_nth_error]. *)
```

</details>

## PCUICSubstCongr

[Current source](pcuic/theories/Typing/PCUICSubstCongr.v)

<details>
<summary>Original line 2: Substitution congruence for typed conversion</summary>

```text
(** * Typed conversion is a congruence for substitution

    (G4) of [PCUICCumulTyping.cumul_typing_gaps], [ConvSubst0Statement] of
    PCUICOpenStatementsCore.v: substituting two CONVERTIBLE terms into the
    same type gives convertible types.

    ** The proof is three rules, not an induction

    The obvious reading of (G4) is that it is the CONGRUENCE matching the
    STABILITY that Typing/PCUICInstTyp.v proves, and that it therefore wants
    its own induction over the typing derivation of the subject, one
    [cumulSpec0] congruence per typing rule, the way
    Typing/PCUICUnivInstanceCongr.v runs the universe instance congruence.
    That reading is wrong, and expensively so: of the three designs for such
    an induction, two are refuted by [type_LetIn] and the third stops at
    [type_Case].

    At ONE hole the congruence is a consequence of three rules the relation
    already has.  Write the substitution as a beta redex.  [cumul_beta] gives

        Γ ⊢ tApp (tLambda na A B) a ≤s[Conv] B{0 := a} : (tSort s){0 := a}

    at [a := u] and at [a := u'], the type index being [tSort s] on the nose
    since a sort has no variables to substitute; and [cumul_App], applied to
    [cumul_Refl] on the common head [tLambda na A B] and to the hypothesis
    [Γ ⊢ u ≤s[Conv] u' : A], relates the two redexes at that same [tSort s].
    Three [cumul_Trans] steps join them.  Nothing here is specific to the type
    being a sort: what is specific is that the hole is the LAST variable, so
    that the substitution IS a beta redex.

    ** The two typing premises

    [cumul_beta] mirrors [type_App] and so asks for its argument to be typed,
    once at [u] and once at [u'].  Hence the two premises [Σ ;;; Γ |- u : A]
    and [Σ ;;; Γ |- u' : A] that [ConvSubst0Statement] carries and that a
    reading of (G4) as a pure congruence would not have predicted.  They are
    free at both call sites, which are both inside an induction that has just
    produced them: [PCUICCumulTyping.cumulSpec0_typing] at case 9
    ([cumul_App], right) has them as the two halves of the argument's
    induction hypothesis, and [PCUICWhredSR.whred1_sr] at [wh_fix_arg] has the
    subject's typing and the induction hypothesis at the reduct.

    ** (G5) is here too

    [ConvSubstProjStatement] (G5) is the same congruence with the hole under
    the parameter spine rather than at the end.  It is not a corollary of (G4)
    as it stands, but it is one substitution later: [subst_app_simpl] peels
    the scrutinee off the front of the list and leaves (G4) at
    [subst (List.rev args) 1 pdecl.(proj_type)@[u]].  The second half of this
    file does that, and takes the one thing (G4) cannot supply itself, the
    typing of that term under the record binder, from
    [PCUICValidityProj.proj_type_under_record_binder].  The result rests on
    [IndParamsStatement] and nothing else. *)
```

</details>

<details>
<summary>Original line 141: Substitute the parameters first, leaving the record value as the final hole</summary>

```text
(* ========================================================================== *)
(** * (G5), the same congruence under the parameter spine                     *)
(* ========================================================================== *)

(** [ConvSubstProjStatement] substitutes [c :: List.rev args] against
    [c' :: List.rev args] into the projection's stored type, so the hole is
    under the parameter spine rather than at the end and (G4) does not apply
    to it as it stands.  It applies one step later.  [subst_app_simpl] peels
    the scrutinee off the front of the list:

      subst0 (a :: List.rev args) pty = (subst (List.rev args) 1 pty){0 := a}

    for either [a], so what is left is (G4) at
    [B := subst (List.rev args) 1 pty], the projection's type with the
    parameters in and the record value still to come.  Typing THAT in the
    context extended by the record binder is the one thing (G4) cannot supply
    itself, and it is already proved:
    [PCUICValidityProj.proj_type_under_record_binder], which is
    [validity_Proj] stopped one substitution short.  It rests on
    [ProjTypeStatement], PROVED as [PCUICProjTypeValid.projection_type_valid]
    and applied here, and on [IndParamsStatement], the parameter subslet,
    which is the hypothesis below and the same residue
    [PCUICValidityFull.validity_proj_of_ind_params] rests on.  So (G5) costs
    the development no NEW open statement.

    The statement returns its own sort rather than taking one.  The sort comes
    from [proj_type_under_record_binder] and is the same for both sides by
    construction, which is what a consumer's [type_Cumul] step wants; taking
    the sort of a given typing of the LEFT substituted type instead would ask
    for uniqueness of types to reconcile the two, which this branch does not
    have. *)
```

</details>

<details>
<summary>Original line 191: Use separate source and target contexts for each substitution, related by typed context conversion</summary>

```text
(* ========================================================================== *)
(** * The congruence at MANY holes                                            *)
(*                                                                            *)
(*  (G4) above is the congruence at ONE hole, and it is three rules because   *)
(*  that hole is the last variable and so the substitution is a beta redex. At*)
(*  many holes at once neither that dodge nor (G5)'s applies, and what is     *)
(*  needed is a substitution congruence at many holes.  Who asks for it:      *)
(*  (G2a), which has to move a [subslet] from the constructor's own parameters*)
(*  and universe instance to the case's, and those agree only up to           *)
(*  conversion.                                                               *)
(*                                                                            *)
(*  ** The design, and why it is TWO target contexts                           *)
(*                                                                            *)
(*  Under a binder the two sides want different extensions, [Δ ,, vass na      *)
(*  A.[σ]] and [Δ' ,, vass na A.[σ']], and a rule states its premises in one   *)
(*  of them.  Threading a single target context forces [σ'] to be a            *)
(*  [well_subst] into the LEFT extension, and [well_subst] contains [usubst],  *)
(*  whose let-preservation clause then demands [b.[σ] = b.[σ']] at a [vdef].   *)
(*  Two substitutions that disagree on a let cannot both be [usubst]s into one *)
(*  extension, in either direction.  Sections 125 and 126 record the two       *)
(*  designs that died on that.                                                *)
(*                                                                            *)
(*  With TWO target contexts each substitution is a [well_subst] into its own, *)
(*  which is what [well_subst_Up'] already builds, and the [vdef] obstruction  *)
(*  is gone.  What is then needed instead is a relation between the two        *)
(*  targets, and [cumul_ctx] is it: every rule states its premises at the      *)
(*  UNPRIMED context, so a premise established at [Δ'] by ordinary             *)
(*  substitution moves to [Δ] by [context_cumulativity_typing].  That is the   *)
(*  same move Typing/PCUICUnivInstanceCongr.v makes with [ctx_conv_ui], and    *)
(*  this section is that file with a term substitution in place of a universe  *)
(*  one.                                                                       *)
(*                                                                            *)
(*  ** And why TWO SOURCE contexts                                            *)
(*                                                                            *)
(*  The record also carries two SOURCES, related by [cumul_ctx], for the dual  *)
(*  reason.  A consumer that substitutes into a declared context at two       *)
(*  different parameter lists or universe instances, which is what the        *)
(*  BRANCH context of a case is, has two contexts whose let-bound bodies are  *)
(*  merely CONVERTIBLE.  No single substitution is then a [usubst] for both:   *)
(*  [Syntax/PCUICInstDef.usubst]'s let-preservation clause demands an          *)
(*  EQUALITY, either the substitution sends the variable to a [tRel] at a let *)
(*  with the same body or to that body expanded, and two convertible but      *)
(*  unequal bodies satisfy neither.  So each substitution keeps its own source*)
(*  and [cs_src] relates the two, exactly as [cs_cc] relates the targets;     *)
(*  every premise stated at the unprimed source moves to the primed one by    *)
(*  [context_cumulativity_typing].                                            *)
(*                                                                            *)
(* ========================================================================== *)
```

</details>

<details>
<summary>Original line 1150: Transport substitution relations between convertible assumption contexts</summary>

```text
(* ------------------------------------------------------------------------ *)
(** ** Transport along a conversion of the CONTEXT                            *)
(*                                                                            *)
(*  The chain composes steps that walk the SAME declared telescope at         *)
(*  different universe instances, so the two [conv_subslet]s it wants to      *)
(*  compose sit over two different, but convertible, contexts.  This moves    *)
(*  one to the other.                                                         *)
(*                                                                            *)
(*  It is restricted to ASSUMPTION contexts, and that is not a defect of the  *)
(*  proof: at a [vdef] the substitution's entry IS the let's body, so two     *)
(*  contexts whose bodies merely convert do not share a substitution at all   *)
(*  and no transport at a fixed [s] can exist. Consumers retain an explicit   *)
(*  assumption-context premise. The generic [conv_spine] now traverses lets; *)
(*  extending this transport to them requires changing the substitution's   *)
(*  definition entries as well.                                             *)
(* ------------------------------------------------------------------------ *)

(** Weakening a conversion by a context on the LEFT.  The one in
    Typing/PCUICWeakeningTyp.v inserts the new context in the middle and lifts
    what is under it; here everything under it is closed, so both lifts are the
    identity and the statement is the plain one. *)
```

</details>

<details>
<summary>Original line 1562: Extend related substitutions by two convertible contexts</summary>

```text
(* ------------------------------------------------------------------------ *)
(** ** Extending the record by TWO different contexts                        *)
(*                                                                          *)
(*  [conv_subst_Up] and [conv_subst_app] add the SAME declaration to both    *)
(*  sources, which is all an induction over a TERM needs: the term is the    *)
(*  same on both sides, so its binders are.  A consumer that relates two     *)
(*  instantiations of one declared context has two DIFFERENT declarations at *)
(*  each step, related by a conversion, and needs these versions.  Nothing   *)
(*  changes at index zero: both substitutions send the variable to [tRel 0]  *)
(*  and the type is read off the UNPRIMED declaration, so                    *)
(*  [conv_subst_Up_gen] applies unchanged.                                  *)
(* ------------------------------------------------------------------------ *)

(** The two readings of a [conv_ctx_rel] as a [cumul_ctx].  The relation is
    stated at the unprimed prefix, which is the left one, so one direction is
    immediate and the other is [context_cumulativity_cumulSpec0]. *)
```

</details>

## PCUICValidity

[Current source](pcuic/theories/PCUICValidity.v)

<details>
<summary>Original line 3: Validity reduced to the cases whose result types come from global declarations</summary>

```text
(** * Validity, as far as this branch reaches.

    Upstream [PCUICValidity.v] proves

      [Theorem validity {Σ} {wfΣ : wf Σ} {Γ t T} : Σ ;;; Γ |- t : T -> isType Σ Γ T]

    by [typing_ind_env].  Five of its sixteen cases rest on files this branch
    deleted along with the untyped conversion relation ([PCUICArities],
    [PCUICSpine], [PCUICInductives], and behind them [PCUICConversion],
    [PCUICConfluence], [Typing/PCUICUnivSubstitutionTyp], ...).  Those five are
    exactly the cases whose conclusion type is read off a global declaration:
    [type_Const], [type_Ind], [type_Construct], [type_Case] and [type_Proj].

    This file proves the other ten cases unconditionally, and states the
    residue as one sub-statement of validity itself,

      [validity_global Σ := forall Γ t T,
         Σ ;;; Γ |- t : T -> head_global t -> isType Σ Γ T]

    ([head_global] holding exactly of [tConst], [tInd], [tConstruct], [tCase],
    [tProj], [tPrim]), so that

      [validity_mod : validity_global Σ -> Σ ;;; Γ |- t : T -> isType Σ Γ T]

    is a theorem about one environment, not a family of them.  The hypothesis
    is not vacuous: it is implied by validity, and it is proved outright here
    for any environment that declares nothing, which gives the unconditional

      [validity_no_decls : declarations Σ.1 = [] ->
                           Σ ;;; Γ |- t : T -> isType Σ Γ T].

    Nothing here is admitted and this file declares no axiom; through weakening
    and substitution it inherits the usual [guard_checking] axioms.

    The two clients named in [PCUICCumulTyping.v], the right halves of
    [cumul_Lambda] and [cumul_LetIn], are closed at the end of the file from
    [validity_mod] and nothing else. *)
```

</details>

<details>
<summary>Original line 215: [PCUICRecordEta.validity_proj_of_telescopes] supplies projection-result sorting from the constructor and project…</summary>

```text
(** PROVED, as [PCUICRecordEta.validity_proj_of_telescopes], from the two
    telescope facts about a record constructor's type that (O10) already
    assumes and from validity, which is a theorem: a projection's instantiated
    type is one entry of that telescope, and the walk down it sorts every
    entry.  Nothing in the development assumes this statement, which is what
    avoids the circle through [IndParamsStatement].  [PCUICValidityFull] keeps
    a second route to it, [validity_proj_of_ind_params], from the parameter
    subslet.

    The one case that carries an INDUCTION HYPOTHESIS, the fourth premise:
    [isType] of the scrutinee's type.  [typing_ind_env]'s [tProj] case hands
    exactly that over, at exactly this instance, so an induction whose predicate
    is plain [isType] can supply it and the case needs no appeal to validity at
    large.  That is the whole of why this file can stop threading
    [validity_global] through its own statement. *)
```

</details>

<details>
<summary>Original line 290: Constant validity; assembled in [PCUICValidityFull].</summary>

```text
(* Const, PROVED downstream *)
```

</details>

<details>
<summary>Original line 294: Inductive validity; assembled in [PCUICValidityFull].</summary>

```text
(* Ind, PROVED downstream *)
```

</details>

<details>
<summary>Original line 298: Constructor validity; assembled in [PCUICValidityFull].</summary>

```text
(* Construct, PROVED downstream *)
```

</details>

## PCUICSortRelevance

[Current source](pcuic/theories/Conversion/PCUICSortRelevance.v)

<details>
<summary>Original line 1: Sort relevance and conversion chains between types</summary>

```text
(** * Sorts are never irrelevant: what is provable, and where it stops.

    Target:
      [sort_not_irrelevant : is_irrelevant typing Sigma Gamma (tSort s) -> False]

    Not proved here. The active presentation now proves it directly in
    [PCUICNormalRelevance.deep_sort_not_irrelevant], from [wf Σ] and
    [DeepTypeCtorInjStatement Σ] alone. In a context [X : Sort s], an
    irrelevant [Sort s] would identify the neutral type [X] with [X -> X],
    contradicting constructor injectivity. This route needs no normalization
    or relevance-exclusivity hypothesis.

    The earlier legacy proof is in PCUICInjectivity.v as
    [sort_not_irrelevant_of_inj] over [no_sort_at_sProp_of_inj], from the
    injectivity of the type constructors, which is Property 1 of Meven
    Lennon-Bertrand's "What Does It Take to Certify a Conversion Checker?"
    (FSCD 2025): a chain out of a sort stays at a sort and accumulates a
    [compare_sort Sigma Conv], and no [Sort.super] is below [Sort.sSProp].
    That legacy route uses the INJECTIVITY half of the assumption, where most of its
    other consequences use only the no-confusion half.

    What is proved here:

    - section 2: the goal is exactly
        [Sigma ;;; Gamma |- tSort s : tSort Sort.sSProp -> False];
    - section 3: [cumulSpec0_sorts_inv], a full inversion of a conversion
      between two sorts at a sort type index.  Exactly five rules survive,
      [cumul_Refl] and [cumul_Sort] (which settle the relevance outright),
      [cumul_Trans], [cumul_Sym], [cumul_Cumul] and [cumul_PI], and the last
      of these is the goal itself;
    - section 4: [type_sort_at_beta_redex], which refutes the reading of the
      goal as a chain of conversions between sorts: the type of a sort in a
      [type_Cumul] chain need not be a sort at all;
    - section 5: the eta rules and the case-shaped rules are excluded at a
      sort type index by the shape of their index alone;
    - section 7: [sort_typing_chain], which reduces the goal to one statement
      about the meta-level transitive closure of one-step conversions,
      [chain_sorts_statement], and [sort_not_irrelevant_from_chain]. *)
```

</details>

<details>
<summary>Original line 178: Typing a sort can pass through non-sort intermediate types via [type_Cumul]</summary>

```text
(* ------------------------------------------------------------------ *)
(** ** 4. A derivation of [tSort s : T] is NOT a chain of sorts.

    The natural reading of the goal is: a derivation of
    [Sigma ;;; Gamma |- tSort s : tSort Sort.sSProp] is [type_Sort] followed by
    [type_Cumul] steps, so it suffices to show that no chain of conversions
    carries [tSort (Sort.super s)] down to [tSort Sort.sSProp].

    That reading is wrong.  The intermediate types of a [type_Cumul] chain
    need not be sorts: [cumul_beta] read backwards puts a beta-redex there,
    and the redex is well typed at the same sort.  The lemma below builds one.
    Consequently any induction whose invariant is "the type is a sort" breaks
    at the first [type_Cumul] step, and the invariant has to be a property of
    arbitrary terms convertible to a sort. *)
(* ------------------------------------------------------------------ *)
```

</details>

<details>
<summary>Original line 242: At a sort index, the outermost function-eta, record-eta, and case rules are excluded by syntax</summary>

```text
(* ------------------------------------------------------------------ *)
(** ** 5. The rules with no untyped counterpart, at a sort type index.

    [cumul_η_fun] concludes at [tProd na A B], [cumul_η_record] at
    [mkApps (tInd ind univ) args], and [cumul_Case], [cumul_iota_rel],
    [cumul_iota_irrel] at [mkApps ptm (indices ++ [c])].  None of those is a
    sort, so all five are excluded by the type index alone, with no
    metatheory.  [cumul_PI] is the only one left, and by section 3 it fires at
    a sort index exactly when [sort_not_irrelevant] fails. *)
(* ------------------------------------------------------------------ *)
```

</details>

<details>
<summary>Original line 259: A conditional sort-irrelevance proof using principality and sort-conversion relevance</summary>

```text
(* ------------------------------------------------------------------ *)
(** ** 6. A first conditional theorem, superseded by section 7.

    Two obligations, stated for sorts only, are enough.  Neither is proved
    here.

    [principal_sort] is uniqueness of types restricted to sort subjects.  Its
    [type_Cumul] case has to compose a conversion at type index [tSort s0]
    with one at [tSort s], and [cumulSpec0] has no rule composing conversions
    at different type indices.

    [sort_conv_relevance] says that a conversion between two sorts equates
    their relevance.  Its [cumul_Trans] case has an intermediate term about
    which nothing is known, and which by section 4 need not be a sort; its
    [cumul_PI] case is [sort_not_irrelevant] itself at an arbitrary type.

    Section 7 replaces both by one hypothesis, and proves the reduction. *)
(* ------------------------------------------------------------------ *)
```

</details>

<details>
<summary>Original line 301: [Chain] composes [Conv] steps between types, each at its own sort index</summary>

```text
(* ------------------------------------------------------------------ *)
(** ** 7. The right reduction: typing to a conversion CHAIN.

    The obstacle to every index-sensitive induction is that [cumulSpec0]
    composes only at a fixed type index: [cumul_Trans] needs its three
    judgements at the same index, while [cumul_Cumul] and [type_Cumul] change
    it, and there is no rule moving a judgement from one index to an unrelated
    one.  Taking the transitive closure at the meta level removes that
    entirely: a chain is a list of one-step [Conv] conversions with
    unrelated type indices, so appending is free.  The indices are unrelated
    but not arbitrary: each is a SORT, see [cstep] below.

    With that, the reduction of the goal is a three-line induction on the
    typing derivation, and the whole remaining content of
    [sort_not_irrelevant] is the single statement [chain_sorts_statement]
    below.  Note the chain built by [sort_typing_chain] is forward and at
    [Conv] throughout, so the hypothesis is as weak as it can reasonably be
    made; a proof of it would presumably still want to induct over the
    symmetric closure, since [cumul_Sym] turns a step around. *)
(* ------------------------------------------------------------------ *)

(** One [Conv] conversion step BETWEEN TYPES: the index is a SORT.

    Pinning the index to a sort, rather than taking [∑ T, ...] at an arbitrary
    one, costs nothing: every construction site in the development supplies a
    sort, each coming from a [type_Cumul] or a [cumul_Cumul] whose conversion
    premise is stated at [tSort s] because its two sides are TYPES.  It makes
    every statement phrased over [Chain] weaker, which is the trade
    PCUICRecordEta.v makes locally with its own [sort_cstep].  What it buys,
    concretely: at a sort index [cumul_η_fun] and [cumul_η_record] cannot fire
    at the TOP of a step, their conclusion indices being a [tProd] and an
    applied inductive.  What it does NOT buy is the same exclusion one level
    down, since [cumul_Cumul] concludes at a sort from a sub-derivation at an
    arbitrary index; that is why sections 7 and 8 below still speak of chains
    rather than of single steps. *)
```

</details>

<details>
<summary>Original line 440: A sort index excludes eta rules at the outermost step, but [cumul_Cumul] can expose an arbitrary index underneath</summary>

```text
(* ------------------------------------------------------------------ *)
(** ** 8. Where [chain_sorts_statement] itself stands.

    Analysing one step out of a sort, [Sigma ;;; Gamma |- tSort a <=s X : T],
    the rules that can fire are [cumul_Trans], [cumul_Sym], [cumul_Refl],
    [cumul_Cumul], [cumul_Sort], [cumul_PI], [cumul_η_fun] and
    [cumul_η_record].  All congruences and all reduction rules are excluded by
    the shape of their left-hand side, as in section 3.

    The eta rules are excluded AT THE TOP of a step and only there.  [cstep]
    pins [T] to be a sort, and their conclusion indices are a [tProd] and an
    applied inductive, so neither fires; PCUICPiInjectivity.v runs the same
    argument for a product left-hand side, as
    [cumulSpec0_tProd_left_inv_sort].  But [cumul_Cumul] concludes at a sort
    from a sub-derivation at an ARBITRARY index, tied to the sort only by a
    further conversion, so one level down the index is merely
    CHAIN-CONNECTED to a sort and both eta rules are back: [cumul_η_fun]
    fires as soon as [Chain Sigma Gamma (tSort b) (tProd na A B)] is
    inhabited.

    So closing [chain_sorts_statement] needs, besides the confluence-flavoured
    analysis of the reduction rules (a chain can pass through a beta, zeta,
    rel, delta or proj redex that contracts to a sort), the no-confusion facts
    that a sort chain-converts neither to a product nor to an inductive.  Those
    are instances of the same chain statement: by [sort_typing_chain],
    [Sigma ;;; Gamma |- tSort a : tProd na A B] gives
    [Chain Sigma Gamma (tSort (Sort.super a)) (tProd na A B)].

    That places [sort_not_irrelevant] at the same level as injectivity of type
    constructors rather than below it, and that is where it is settled:
    [chain_sorts_statement] is PROVED in PCUICRelevanceUnique.v as
    [chain_sorts_of_inj], from [PCUICInjectivity.TypeCtorInjStatement] and
    nothing else, through [sort_chain_leq_of_inj].  The analysis above says
    why nothing weaker will do. *)
```

</details>

## PCUICTypeShape

[Current source](pcuic/theories/Conversion/PCUICTypeShape.v)

<details>
<summary>Original line 2: Typing-shape reductions for constructor spines, cofixpoints, and sort relevance</summary>

```text
(** * Two statements about PCUIC TYPING that Conversion/PCUICAlgoConvType.v assumes.

    Both are hypotheses of the section of Conversion/PCUICAlgoConvType.v that
    proves (O4), and neither mentions the algorithmic conversion relation:

      [hConstr : forall Γ i k u args S,
         Σ ;;; Γ |- mkApps (tConstruct i k u) args : tSort S -> False]

      [hRelUniq : forall Γ A s s',
         Σ ;;; Γ |- A : tSort s -> Σ ;;; Γ |- A : tSort s' ->
         isSortRel s Irrelevant -> isSortRel s' Irrelevant]

    Neither is proved here.  [hConstr] is now PROVED, in PCUICInjectivity.v
    as [no_constructor_at_sort_of_inj], from the injectivity of the type
    constructors, which is Property 1 of Meven Lennon-Bertrand's "What Does
    It Take to Certify a Conversion Checker?" (FSCD 2025).  [hRelUniq] is
    not.

    What is proved here is the part of each that is pure
    bookkeeping over the typing derivation, so that what is left is a
    statement about [cumulSpec0] alone, in the same vocabulary as sections 7
    and 8 of Conversion/PCUICSortRelevance.v.

    ** 1. A constructor spine is not a type

    Only three typing rules can conclude at a subject of the form
    [mkApps (tConstruct i k u) args]: [type_Construct] (with [args = []]),
    [type_App] (peeling the last argument off the spine) and [type_Cumul].
    Section 2 below reads that off the derivation once and for all: it defines
    [ctor_spine_type Σ Γ], the smallest family of terms containing every
    [type_of_constructor mdecl cdecl (ind,i) u] of a declared constructor and
    closed under the two moves those two remaining rules make (instantiating a
    product, and one [Conv] step at a sort index), and proves

      [typing_ctor_spine_type : Σ ;;; Γ |- mkApps (tConstruct i k u) args : T ->
                                ctor_spine_type Σ Γ T]

    unconditionally.  The residue is then the single hypothesis

      [ctor_spine_type Σ Γ (tSort S) -> False],

    which mentions no typing derivation of a constructor spine any more, only
    constructor declarations and the conversion relation.

    Section 3 goes one step further and identifies what that residue is about.
    [type_of_constructor] is proved, from [on_declared_constructor] and
    nothing else, to have the shape [it_mkProd_or_LetIn Δ (mkApps (tInd i u) l)]
    ([ind_arity]), and that shape is proved to be neither a sort nor damaged by
    instantiating a head [tProd].  What it is NOT is stable under [cumulSpec0],
    since [cumul_beta] read backwards puts a beta redex on the other side, so
    the invariant has to be [ind_arity] up to a conversion chain
    ([ind_arity_upto], over the [Chain] of Conversion/PCUICSortRelevance.v).
    The residue then splits into the two statements that the chain changes
    neither answer, [ind_arity_upto_not_sort] and [ind_arity_upto_tProd_inv],
    whose empty-chain instances are the two proved above.  The second is a form
    of injectivity of [tProd], which is where section 8 of
    Conversion/PCUICSortRelevance.v already places [sort_not_irrelevant].

    ** 2. Uniqueness of the relevance of the sort a term inhabits

    This one does not reduce as far.  Written out, it says that two typing
    derivations of the same subject [A] cannot disagree on whether the sort
    they give it is [Sort.sSProp].  Two ingredients are isolated in section 4:

    - [sort_types_join], principality for sort types, up to the meta-level
      conversion chains of Conversion/PCUICSortRelevance.v: two sorts of the
      same subject have a common chain ancestor.  This is the part the
      [type_Cumul] chains alone do not give, and it is proved here only for
      the subjects whose typing rule determines its own conclusion type,
      [tSort] and [tRel].
    - [chain_sorts_unique], which is [chain_sorts_statement] of
      Conversion/PCUICSortRelevance.v with the source of the chain allowed to
      be an arbitrary term rather than a sort.  It is a strengthening of an
      already isolated hypothesis, not a new one:
      [chain_sorts_unique_statement] below derives [chain_sorts_statement],
      hence [no_sort_at_sProp], from it.

    Nothing here is admitted and this file declares no axiom. *)
```

</details>

<details>
<summary>Original line 282: Track inductive-telescope shape up to [Chain]</summary>

```text
(** The invariant that carries up the closure of section 2 cannot be
    [ind_arity] itself: [ct_conv] takes a type to anything [Conv]-related to
    it, and [cumul_beta] read backwards through [cumul_Sym] puts a beta redex
    there, which is not syntactically a telescope over an inductive spine.
    (This is the same observation as section 4 of
    Conversion/PCUICSortRelevance.v, in a different place.)  So the invariant
    has to be [ind_arity] up to conversion, and the chains of that file are
    exactly the right closure: they compose at unrelated type indices, which
    is what [ct_conv] needs. *)
```

</details>

<details>
<summary>Original line 300: The remaining shape facts assert that a chain from an inductive telescope cannot reach a sort and preserves prod…</summary>

```text
(** With that, the residue of section 2 comes down to two no-confusion facts
    about the conversion relation.  Both are the statement that a chain out of
    a telescope over an inductive spine cannot change the answer to a question
    that is already settled syntactically: their empty-chain instances are
    [ind_arity_not_tSort] and [ind_arity_tProd_inv], proved above.  The second
    is a form of injectivity of [tProd], which is where section 8 of
    Conversion/PCUICSortRelevance.v already puts [sort_not_irrelevant].

    Neither is proved here, and both are PROVED in PCUICInjectivity.v, as
    [ind_arity_upto_not_sort_of_inj] and [ind_arity_upto_tProd_inv_of_inj]:
    the first at once from [arity_reach_not_sort], since [ind_arity_upto]
    lands inside [arity_reach], and the second from [telescope_chain_app],
    which is the same fact at the inductive codomain.  Both rest on the
    injectivity of the type constructors, which is Property 1 of Meven
    Lennon-Bertrand's "What Does It Take to Certify a Conversion Checker?"
    (FSCD 2025). *)
```

</details>

<details>
<summary>Original line 436: A bare cofixpoint&#x27;s typing uses only [type_CoFix] and [type_Cumul]</summary>

```text
(* ========================================================================== *)
(** * 4bis. A bare cofixpoint is not a type either                            *)
(*                                                                            *)
(*  The cofixpoint counterpart of section 2, and it is strictly easier: a      *)
(*  bare [tCoFix] is not an application, so [type_App] cannot produce one and  *)
(*  the only rules left are [type_CoFix] and [type_Cumul].  So there is no     *)
(*  product instantiation to invert, and the whole of the residue is the       *)
(*  [ind_arity] shape of the cofixpoint's own type, which [wf_cofixpoint]      *)
(*  pins syntactically.                                                       *)
(*                                                                            *)
(*  This is what discharges [hCoFixTy] of Conversion/PCUICAlgoConvType.v,      *)
(*  which [cd_CoFix] creates; PCUICRecordEta.v does the last step, since the   *)
(*  closure the two typing rules generate is its [arity_reach].               *)
(* ========================================================================== *)
```

</details>

<details>
<summary>Original line 505: Types of a bare cofixpoint arise from its declared type followed by conversion steps; there is no application case.</summary>

```text
(** The closure of the cofixpoint types under the two moves the typing rules
    make on a bare [tCoFix].  There are only two: [type_CoFix] itself and
    [type_Cumul].  Compare [ctor_spine_type] of section 2, which needs a third
    for [type_App]; a bare cofixpoint is not an application, so that rule
    cannot conclude at one. *)
```

</details>

<details>
<summary>Original line 537: [no_constructor_at_sort_from] and [sort_relevance_unique_from] expose the shape assumptions used by legacy conve…</summary>

```text
(* ========================================================================== *)
(** * 5. What is left                                                         *)
(*                                                                            *)
(*  [no_constructor_at_sort_from] and [sort_relevance_unique_from] have        *)
(*  exactly the types of [hConstr] and [hRelUniq] of                          *)
(*  Conversion/PCUICAlgoConvType.v, so plugging them in replaces those two     *)
(*  hypotheses by, respectively,                                              *)
(*                                                                            *)
(*   - [no_ctor_spine_type_at_sort], or the pair                              *)
(*     [ind_arity_upto_not_sort] and [ind_arity_upto_tProd_inv] that implies   *)
(*     it, both no-confusion statements about [cumulSpec0] chains;            *)
(*   - [sort_types_join] and [chain_sorts_unique], the second of which also    *)
(*     discharges [hSort], the third hypothesis of that section, through       *)
(*     [chain_sorts_unique_statement] and                                      *)
(*     [PCUICSortRelevance.sort_not_irrelevant_from_chain].                    *)
(*                                                                            *)
(*  Nothing in the list is a statement about the algorithmic conversion        *)
(*  relation, and nothing in it is new: each is an instance of the confluence  *)
(*  and injectivity facts that section 8 of Conversion/PCUICSortRelevance.v    *)
(*  identifies as this branch's missing layer.                                *)
(*                                                                            *)
(*  Both are settled in PCUICRelevanceUnique.v.  [chain_sorts_unique] is       *)
(*  [chain_sorts_unique_of_inj], from injectivity of the type constructors     *)
(*  alone: reversing one chain and composing gives a chain between the two     *)
(*  sorts.  [sort_types_join] is [sort_types_join_of_agree], from uniqueness   *)
(*  of types, which is what the two lemmas above cannot supply at a general    *)
(*  subject.  [hRelUniq] follows as [rel_sort_unique_of_agree].               *)
(* ========================================================================== *)
```

</details>

## PCUICNormalForms

[Current source](pcuic/theories/Conversion/PCUICNormalForms.v)

<details>
<summary>Original line 7: Deep comparison syntax retains proposition types, binder relevance, and the types tested by irrelevant cases</summary>

```text
(** Deep normal forms are comparison syntax, not object-language terms.
    In particular, [nfProof A] erases a proof but retains its normalized
    proposition. Binders retain relevance, not their names. Cases retain the
    normalized branch types and, for irrelevant singleton elimination, both
    types inspected by the reduction rule. This follows section 4.1 of
    Felicissimo et al., "Consolidating Equality in a Proof Irrelevant Universe",
    https://inria.hal.science/hal-05688985v1/document.

    [nfNil]/[nfCons] encode spines, contexts, and lists of branches/definitions.
    As in the paper, the normalization judgment carves the normal forms out
    of this larger syntax. Using one inductive gives structural recursion on
    every component, including components under lists. *)
```

</details>

## PCUICNormal

[Current source](pcuic/theories/Conversion/PCUICNormal.v)

<details>
<summary>Original line 11: Mutual weak-head reduction and deep normalization</summary>

```text
(** Weak-head reduction and deep normalization, mutually.

    Reference: Felicissimo et al., "Consolidating Equality in a Proof
    Irrelevant Universe", section 4.1 and Figure 4:
    https://inria.hal.science/hal-05688985v1/document.

    An irrelevant singleton match inspects the deep normal forms of its
    return type and its unique branch type. Equal forms enable reduction;
    unequal forms make the match neutral. Neither rule inspects or normalizes
    the proof scrutinee. Ordinary case congruence and cofix unfolding are
    restricted to relevant scrutinees, so they cannot compete with this test.

    The negative premise is a boolean comparison of finite syntax, never a
    negation of this mutually defined judgment or an oracle for conversion.
    Universe atoms are compared modulo the environment's constraints.

    As in the artifact's [NKind], type normalization ([nj_type], [nj_type_whnf])
    is distinct from term normalization ([nj_normal], [nj_normal_whnf]). The
    latter carries both the term normal form and the expected type normal
    form, with their sort. [normal_derivation_boundary] recovers the type
    normalization derivation from any term normalization derivation.

    This file supplies the new presentation and local decision machinery.
    PCUICAlgoConv uses it for algorithmic conversion; the PCUICAlgoConv*
    modules begin its conditional soundness and completeness proofs. The
    previous metatheory is explicitly over PCUICNormalLegacy.
    PCUICNormalReduction proves active raw-step determinism from environment
    well-formedness, and weak-head uniqueness under local deep-test consistency.
    Uniqueness of deep comparison forms is proved in PCUICNormalDet,
    injective-renaming stability in PCUICNormalRename, and soundness and
    completeness of the deep comparison in PCUICAlgoConvInversion.
    Disequality of deep forms is NOT preserved by an arbitrary
    variable-identifying renaming. *)
```

</details>

## PCUICNormalRename

[Current source](pcuic/theories/Conversion/PCUICNormalRename.v)

<details>
<summary>Original line 2: Renaming of deep forms and normalization derivations</summary>

```text
(** * Renaming normal forms and normalization derivations

    A normalization derivation of a term in [Γ] yields one for the term
    renamed into [Δ], along an injective renaming that preserves which
    variables are local definitions, and its normal form is the renamed
    normal form.  Normal forms record variables as de Bruijn indices, so
    renaming them shifts under the binders the derivation rules introduce:
    product codomains and lambda bodies, the entries of a context, predicate
    return types, branch types and bodies, the tests of an irrelevant match,
    and fixpoint bodies.  An injective renaming preserves the comparison
    [normal_form_eqb], which is what makes the tests of irrelevant matches
    stable. *)
```

</details>

## PCUICNormalDet

[Current source](pcuic/theories/Conversion/PCUICNormalDet.v)

<details>
<summary>Original line 2: Uniqueness of normal forms, by induction on derivations</summary>

```text
(** Uniqueness of the normal forms of deep normalization, by one induction
   over derivations: the normal forms and sorts of a subject are unique up
   to the comparators, the inferred types of neutrals and the ends of spines
   are joinable by weak head reduction, weak head normal forms do not step
   and weak head reducts are unique. The type-directed neutral judgment
   makes this possible: a neutral's type is read off the context, a match
   compares the normal form of its scrutinee's inferred type with the one
   its syntax assigns, spines record the domain and codomain normal forms
   of every binder, and sort side conditions are comparator tests.
   Consistency of the irrelevant-match test is a corollary with no
   hypothesis ([irrelevant_case_test_consistent]). *)
```

</details>

## PCUICBranchSpine

[Current source](pcuic/theories/Conversion/PCUICBranchSpine.v)

<details>
<summary>Original line 2: The branch type&#x27;s arguments instantiate the predicate context as a [spine_subst]</summary>

```text
(** * The branch type's spine

    The type of a branch is the case predicate applied to the constructor's
    indices and to the constructor applied to the branch's own variables:
    [case_branch_type] writes [mkApps (lift0 #|cstr_args| ptm) args].  This
    file proves that [args] instantiates the case predicate context, lifted
    into the branch context, as a [spine_subst].  It is upstream's
    [PCUICInductiveInversion.wf_case_branch_type], restated over the typed
    conversion for let-free parameter, index and argument telescopes.

    The proof builds the case side conditions of a LIFTED predicate inside the
    branch context, whose parameters are the case's lifted and whose indices
    are the constructor's, and then applies the proved
    [PCUICCasePredicate.case_predicate_spine_subst].  The parameters and the
    constructor's indices instantiate the inductive's telescope because the
    declaration types the indices in [arities ,,, params ,,, cstr_args], and
    the branch context supplies a substitution for that context: its own
    variables, the lifted parameters and the inductive bodies.  The
    constructor applied to the branch variables is typed by running its
    declared type down the same substitution. *)
```

</details>

## PCUICCaseDiscriminator

[Current source](pcuic/theories/Conversion/PCUICCaseDiscriminator.v)

<details>
<summary>Original line 2: Build a discriminating match from an arbitrary irrelevant singleton scrutinee</summary>

```text
(** * A match on any irrelevant singleton scrutinee, as a discriminator

    The deep type test of an irrelevant singleton match separates its two
    compared types only up to the normal forms that one derivation of each
    chose.  Uniqueness of those normal forms is proved by contradiction with a
    SECOND match on the same scrutinee: its return type is a constant product
    over the type in question, its branch a constant function, so that
    unequal normal forms make it neutral while the declarative iota rule
    equates it to its branch.  Constructor injectivity then forbids a neutral
    type convertible to a sort.  This file builds that match for an arbitrary
    irrelevant singleton match, in place of a distinguished [ProofUnit]
    declaration.

    The two compared types of the new match are the case predicate applied to
    its arguments, and the branch type, both telescopes of lambdas over a
    constant body.  [beta_const_telescope] turns a spine substitution for such
    a telescope into the typing, the weak head reduction and the typed
    conversion to the body; the spines are
    [PCUICCasePredicate.case_predicate_spine_subst] and
    [PCUICBranchSpine.branch_type_spine_subst]. *)
```

</details>

## PCUICNormalComplete

[Current source](pcuic/theories/Conversion/PCUICNormalComplete.v)

<details>
<summary>Original line 2: Structural facts about deep comparison consumed by the reduction and inversion files</summary>

```text
(** Structural facts about deep comparison consumed by the reduction and
   inversion files: re-indexing of conversions along type agreement, the
   inversions of argument spines, and the shapes of neutral derivations.
   Completeness of the comparator itself is no longer proved here: it is
   read off the binary normalization assumption together with uniqueness of
   normal forms ([PCUICNormalDet]). *)
```

</details>

<details>
<summary>Original line 116: [DeepTypeAgree] reconciles the independent sorts of normalization witnesses and a conversion</summary>

```text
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
    the standing let-free restriction on declared arities.  The induction
    itself takes four chain statements; [PCUICTypeJoin.deep_type_agree_closed]
    instantiates them from the legacy weak head presentation, and
    [PCUICDeepTypeJoin.deep_type_agree] from deep normalization and
    [DeepTypeCtorInjStatement], which is the form the coincidence
    uses.

    It also carries the whole of the RELEVANCE layer's last assumption.
    PCUICRelevanceUnique.v proves [relevance_exclusive] of
    Conversion/PCUICNormalLegacy.v and [RelSortUniqueStatement] of
    Conversion/PCUICOpenStatements.v from this statement together with the
    injectivity of the type constructors, so neither of those is independent
    of it. *)
```

</details>

<details>
<summary>Original line 492: Reduction decorations transfer conversion to the weak-head reducts; [DeepTypeAgree] reindexes it</summary>

```text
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
```

</details>

## PCUICNormalCaseConsistency

[Current source](pcuic/theories/Conversion/PCUICNormalCaseConsistency.v)

<details>
<summary>Original line 12: Use a constant-motive match on [ProofUnit] to separate conflicting deep forms by constructor injectivity</summary>

```text
(** Constructor injectivity rules out unequal deep normal forms of the same
    type in an environment containing the ordinary [ProofUnit] declaration.
    The proof uses a constant-motive case as a type-level discriminator.
    It does not assume normalization or local test consistency.

    These are partial results towards [IrrelevantCaseTestConsistent]. The
    final lemmas still restrict the compared left types (or indices) to be
    identical. General index transport and removal of the distinguished
    singleton declaration remain open. *)
```

</details>

## PCUICChainProdInj

[Current source](pcuic/theories/Conversion/PCUICChainProdInj.v)

<details>
<summary>Original line 2: Derive product injectivity along [Chain] from algorithmic completeness for types and algorithmic soundness</summary>

```text
(** * [chain_tProd_inj]: injectivity of [tProd] along a conversion chain

    [PCUICTelescopeChain.chain_tProd_inj] is one of the three facts that
    [telescope_chain_app] reduces to, and through it validity's residue
    [IndParamsStatement].  This file proves it, from the algorithmic layer.

    ** The route, and why it is available

    Every [cstep] carries a SORT index, so (O8) restricted to two TYPES
    compared at a sort, [SpecImpliesAlgoTypeStatement], applies to a chain
    step; the algorithmic relation is syntax directed, so its own injectivity
    of [tProd] is free, and Conversion/PCUICAlgoConvProps.v proves it under no
    hypothesis at all; and (O3) brings the result back to the specification.
    The route is available only because [ValidityProjStatement] is a theorem:
    while it was a hypothesis, (O8) rested on it and so on
    [IndParamsStatement], and the route was circular.

    ** What it costs

    Nothing new.  [gaps], [no_sort_at_sProp] and [relevance_exclusive] are in
    the root set; (O3) at the two layers is DISCHARGED, by
    [algo_impl_spec_check_of] and [algo_impl_spec_whnf_of] of
    Conversion/PCUICSoundnessOf.v, and is taken here by name only because this
    file sits beside that one rather than under it; and
    [SpecImpliesAlgoTypeStatement] is already assumed by
    Conversion/PCUICAlgoConvSubst.v and Conversion/PCUICAlgoConvSym.v.  So the
    first of the three facts [telescope_chain_app] reduces to is closed; the
    other two, [chain_rigid_not_tProd] below and [letin_sort_inv] in
    PCUICTelescopeChain.v, are proved as well.

    ** The invariant, and why it is "reduces to a product" and not "is one"

    The obvious induction carries "the current term IS a [tProd]" along the
    chain.  It does not work: one step relates [X] to [Y], and what the
    inversion gives is that Y's weak head NORMAL FORM is a product, while the
    next step starts at [Y].  Moving the chain from [Y] to its normal form
    would need a step prepended, and the chain would grow rather than shrink.

    So the invariant is that the current term WEAK HEAD REDUCES to a product,
    which is exactly what the inversion produces and what the next step's
    inversion consumes: [cc_red], the only rule of the checking layer, reduces
    both sides to weak head normal form itself, and [whnf_unique] identifies
    the normal form it chose with the one the invariant carries.  The chain is
    then traversed as it stands.

    ** The two conclusions are CHAINS

    Each step relates its domains at a sort of its own and [cumul_Trans]
    composes only at a fixed index, so what accumulates is a [Chain] and not a
    conversion.  The domains are related at [Conv], so the domain chain can be
    accumulated in EITHER direction; it is built in the direction the consumer
    wants, from the outer product's domain to the telescope's, since what that
    consumer does is retype the argument.  The codomains live in the context
    extended by the CURRENT domain, so composing them moves one context
    conversion per step, which is what the domain relation at that step is
    for.

    ** Without [gaps], on decorated paths

    [step_prod] uses [gaps] twice, and both times it asks for a typing the
    ALGORITHMIC layer already carries, so both uses go away and the decorated
    form [typed_product_path_injectivity_of] needs no endpoint typing.

    The first use types the right domain at the sort the two domains are
    compared at.  That comparison is AT A SORT, and a sort does not reduce, so
    [cc_red]'s own witnesses are already at the sort it names and nothing has
    to be retyped backwards along the type's reduction:
    [conv_check_at_sort_typed] of Conversion/PCUICConvCheckProps.v reads both
    sides off, and costs nothing, not even (O2).  At the CODOMAIN comparison
    the same lemma supplies the typing the undecorated proof never had to ask
    for, the right codomain at the codomain sort, which is exactly the
    decoration of the step being built.

    The second use types the whole right product, through (O3) at the whnf
    layer.  The typed reduction that produced that product carries it:
    [red_typed_check] records a typing at every intermediate term including
    the endpoint.  So (O3) at the whnf layer is not needed on this route.

    Hence the decoration of the paths this file BUILDS is free, and the chain
    it consumes need not be decorated: [chain_tProd_inj_sorted_of] takes a bare
    chain between two sorted products and returns decorated paths.  Recovering
    a decoration from a path after the fact is the operation that costs
    endpoint typing, and nothing here does that. *)
```

</details>

<details>
<summary>Original line 103: The constructor&#x27;s declared telescope ends in an applied inductive</summary>

```text
(** The constructor's declared telescope, spelled out.  [type_of_constructor]
    is a telescope over an applied inductive (section 2 of
    PCUICConstructSpine.v) and validity sorts it, so the telescope is a well
    formed context over any well formed [Γ]. *)
```

</details>

<details>
<summary>Original line 309: Checking soundness is taken by its named interface to avoid importing the downstream assembly and its dependencies.</summary>

```text
(** (O3) at the checking layer, PROVED as
    [Conversion/PCUICSoundnessOf.algo_impl_spec_check_of]; taken by name here
    because that file is downstream of the (O2) gaps and this one needs only
    the statement. *)
```

</details>

<details>
<summary>Original line 456: Propagate rigid head shapes along a chain to exclude conversion to a product</summary>

```text
(* ========================================================================== *)
(** * The second fact: no rigid codomain chain-converts to a product          *)
(*                                                                            *)
(*  The same argument as [chain_tProd_inj], read at the other two heads, and   *)
(*  simpler: no relations are accumulated, only the SHAPE is propagated, so    *)
(*  (O3) is not used at all.                                                   *)
(*                                                                            *)
(*  One ingredient had to be generalised first, and it is why this looked      *)
(*  harder than it is: [conv_whnf_tSort_inv] of                                *)
(*  Conversion/PCUICAlgoConvProps.v pins a sort on BOTH sides, so it    *)
(*  PRESUPPOSES what the propagation needs.  Its right-hand side is left open  *)
(*  below, by the same [depelim], and then a sort behaves exactly as a product *)
(*  does.  The applied-inductive case needed nothing:                          *)
(*  [conv_whnf_mkApps_tInd_inv] already quantifies its right-hand side.        *)
(* ========================================================================== *)

(** [conv_whnf_tSort_inv] of Conversion/PCUICAlgoConvProps.v pins a sort on
    BOTH sides, so it presupposes what the propagation below needs.  This is
    the same case analysis with the right-hand side left open. *)
```

</details>

<details>
<summary>Original line 578: Inductive chains preserve the head and spine length</summary>

```text
(* ========================================================================== *)
(** * The same at an applied inductive                                        *)
(*                                                                            *)
(*  [conv_whnf_mkApps_tInd_inv] already quantifies its right-hand side, so     *)
(*  this needs less work than the sort case did.  What accumulates along the   *)
(*  chain is the HEAD and the LENGTH of the spine, which is exactly what       *)
(*  [PCUICConstructSpine.ind_telescope_chain_ind] asks for; the universe       *)
(*  instances are deliberately not asked for there, [cumul_Ind] comparing them *)
(*  positionwise rather than fixing them, and the spines relate at the         *)
(*  inductive's type AT THAT STEP's instance, so they do not compose without   *)
(*  moving the type.                                                          *)
(* ========================================================================== *)

(* ========================================================================== *)
(** * The ENTRIES of two related spines                                       *)
(*                                                                            *)
(*  What a step gives is a [conv_spine], whose entries are compared at the     *)
(*  successive domains of the inductive's type AT THAT STEP's instance.  Two   *)
(*  consecutive steps therefore compare their entries at DIFFERENT types, and  *)
(*  [cumul_Trans] composes only at a fixed index.  The answer is the one       *)
(*  [Chain] gives for types: a chain, here at arbitrary indices, since the     *)
(*  entries are TERMS and their types are not sorts.                          *)
(* ========================================================================== *)
```

</details>

<details>
<summary>Original line 931: Convert a spine comparison into related substitutions over an assumption telescope</summary>

```text
(* ========================================================================== *)
(** * From a [conv_spine] to a [conv_subslet]                                 *)
(*                                                                            *)
(*  One step of a chain hands back a [conv_spine] over the inductive's         *)
(*  declared type, and a [conv_spine]'s entries are compared at exactly the    *)
(*  types a [conv_subslet] prescribes: the successive domains of the           *)
(*  telescope, under the entries already consumed.  So the two are the same    *)
(*  data, and this section converts one into the other.                        *)
(*                                                                            *)
(*  There is ONE thing to repair.  A [conv_spine] types its PRIMED entries at  *)
(*  the UNPRIMED types: its recursion substitutes the LEFT entry, so the       *)
(*  primed side never gets a type of its own, while [conv_subslet] asks for    *)
(*  [a' : subst0 s' T].  Each primed entry is therefore retyped by             *)
(*  [type_Cumul] along [typing_subst_congr_list] on the declaration's type,    *)
(*  with the [conv_subslet] built so far as the induction's invariant.  That   *)
(*  is the same move [conv_subst_Up'] makes under a binder, and it is why the  *)
(*  accumulator is carried rather than the telescope being peeled from the     *)
(*  inside.                                                                    *)
(*                                                                            *)
(*  The theorem below remains restricted to assumption contexts: its result  *)
(*  substitution consists only of the supplied arguments. The generic spine *)
(*  now traverses lets, but a generalization of this theorem would also have  *)
(*  to insert their bodies into both resulting substitutions.                *)
(* ========================================================================== *)

(** Splitting a substitution of a context, the context analogue of
    [subst_app_simpl].  Upstream it is [PCUICSpine.subst_app_context_gen],
    and that file is not on this branch. *)
```

</details>

<details>
<summary>Original line 1161: Accumulate [conv_subslet] relations along an inductive chain, transporting between universe instances</summary>

```text
(* ========================================================================== *)
(** * [chain_ind_gen], with the entries as a [conv_subslet]                   *)
(*                                                                            *)
(*  The assembly.  One step of the chain gives a [conv_spine] over the        *)
(*  inductive's declared type ([step_ind_spine], which is [step_ind] with the *)
(*  spine kept instead of collapsed to a [TChain]); a [conv_spine] gives a    *)
(*  [conv_subslet] ([conv_spine_conv_subslet]); and two consecutive           *)
(*  [conv_subslet]s over the telescope at two instances compose               *)
(*  ([conv_subslet_trans_ui]).  The induction over the chain is then only     *)
(*  bookkeeping, and the degenerate step, where the whnf does not move, is    *)
(*  the reason the conclusion is a disjunction rather than a bare relation:   *)
(*  a chain of length zero relates a spine to ITSELF, and nothing in the      *)
(*  hypotheses types that spine, so the reflexive [conv_subslet] is not       *)
(*  available.  A caller that has it collapses the disjunction at once.       *)
(* ========================================================================== *)
```

</details>

<details>
<summary>Original line 2092: Extend the telescope relation by the [inds] substitution to cover the declaration&#x27;s full context</summary>

```text
(** The relation over the DECLARATION's own context.  Section 156's index
    entries are the declared [cstr_indices], which live over
    [arities_context ,,, ind_params ,,, cstr_args]; [conv_subslet2_app] glues the
    [inds] block under the telescope relation, and
    [PCUICUnivSubstitutionConv.subst_instance_app_ctx] puts the instance back
    outside.  With this, [typing_subst_congr_list2] applies to anything the
    declaration types in its own context. *)
```

</details>

<details>
<summary>Original line 2383: Relate the predicate&#x27;s index context at two parameter lists and universe instances</summary>

```text
(* ========================================================================== *)
(** * The PREDICATE context                                                    *)
(*                                                                            *)
(*  The predicate context is [ind_predicate_context] instantiated at the        *)
(*  case's parameters and instance, exactly as the branch context is            *)
(*  [cstr_branch_context] instantiated at them, so the constructor side above   *)
(*  replays for it.  It replays MORE CHEAPLY: the inductive's telescope is      *)
(*  typed in the declaration's environment with NO arities context and no       *)
(*  [inds] substitution, which is precisely what the hypothesis every consumer  *)
(*  here already carries says, so the split at the parameters is                *)
(*  [subst_instance_app_ctx] and needs neither closedness nor                   *)
(*  [ctor_telescope_split].                                                     *)
(* ========================================================================== *)

(** The INDEX part of the predicate context, at two parameter lists and two
    instances, is a [conv_ctx_rel].  This is the constructor's chain above, at
    the INDUCTIVE's telescope instead, and the parameter
    relation is an argument so that the two instantiations a consumer needs, the
    one that moves both and the one that moves only the instance, are the same
    lemma. *)
```

</details>

<details>
<summary>Original line 3115: The constructor spine consumes every assumption, leaving a let-only telescope</summary>

```text
(** ** Where the constructor's spine ends, and at which sort

    Section 169's missing input, assembled.  The spine of a constructor
    application consumes every assumption of the constructor's telescope, so
    what is left of the telescope at the end of the walk is let-only, and a
    let-only telescope over a sorted body is sorted at the SAME sort
    ([it_mkProd_or_LetIn_sort_letonly]).  The body is the inductive applied to
    the residual spine, sorted at [(ind_sort idecl)@[u]] by [ctor_concl_sorted],
    and the sort does not move along the walk.  So the type the constructor's
    arity spine ends at is sorted at the inductive's own sort, which is the sort
    the [cumul_Ind] congruence of the scrutinee's entry is built at. *)
```

</details>

<details>
<summary>Original line 3222: Compare the constructor applications at the constructor&#x27;s and the case&#x27;s parameters and instance</summary>

```text
(** ** The constructor application's entry

    Section 156's other entry: the scrutinee against the constructor
    application [case_branch_type] writes, which is the same constructor at the
    CASE's parameters and instance.  [cumul_Construct] compares the two heads and
    [conv_arity_spine_of_conv_subslet] walks the parameters down the
    constructor's own telescope, the ARGUMENT block being untouched and so
    carried by the trailing block of that lemma. *)
```

</details>

<details>
<summary>Original line 3317: Reindex the constructor-application comparison at the ambient scrutinee type</summary>

```text
(** ** The scrutinee's entry, at the AMBIENT type

    Section 169's finish line.  [construct_app_conv_pars] relates the two
    constructor applications at [T], the type its arity spine ends at, and the
    entry of the predicate context needs them related at the type the ambient
    judgement gives the scrutinee.  Only [cumul_Cumul] moves the type index, and
    it asks for a conversion of the two TYPES at one sort.  That sort is the
    inductive's own: [T] is sorted there by [ctor_spine_end_sorted],
    [cumul_of_whred] collapses the reduction from [T] to its weak head normal
    form at that same sort because a reduction's steps are all at the subject's
    one type, and the normal form is compared to the ambient type by
    [cumul_Ind] and the spine congruence, which live at
    [ind_type idecl @[u]], that is at [tSort ((ind_sort idecl)@[u])] once the
    telescope is walked down. *)
```

</details>

<details>
<summary>Original line 3392: [case_predicate_spine_subst] instantiates the predicate context with the case indices and scrutinee</summary>

```text
(** ** The predicate spine

    The second component of [branch_spine_subst_stmt].  The predicate's own
    spine, the case's indices followed by the scrutinee, instantiates the
    predicate context: that is [PCUICCasePredicate.case_predicate_spine_subst],
    which is DISCHARGED on this branch, and its premises are exactly the
    [case_side_conditions] and the scrutinee's typing that the statement
    carries.  With it the applied predicate is sorted at the predicate's own
    sort, by the same [arity_spine] that sorts any applied telescope. *)
```

</details>

<details>
<summary>Original line 3492: Use uniqueness of [context_subst] to identify the substitution returned by branch-context transport with the cal…</summary>

```text
(** ** The branch relation's left list IS the constructor spine's

    Section 175's first plumbing step.  [branch_ctx_conv_subslet2] builds its
    left list from the SPINE of the constructor application, split at the
    parameters, but returned it only as the left-hand side of a relation, where
    nothing ties it to the substitution [construct_ind_spine_conv] hands its own
    caller.  It now returns the [context_subst] as well, and
    [PCUICContextSubst.context_subst_fun] closes the gap: a context is
    instantiated by a given spine in ONE way, so the two substitutions are the
    same, and the relation over the declared telescope can be restated at the
    caller's own. *)
```

</details>

<details>
<summary>Original line 3540: Split the relation over the full inductive telescope at the parameters</summary>

```text
(** ** Route A: the constructor's index spine against the case's

    Section 175's second plumbing step.  [construct_ind_spine_conv] relates the
    two spines over the WHOLE of the inductive's telescope, parameters and
    indices at once; what the predicate context asks for is the index block
    alone, at the two telescopes the two parameter spines instantiate.
    [conv_subslet_app_inv] cuts the relation there, and the cut is exactly the
    two-context relation, because once the parameters are substituted the left
    side uses the constructor's and the right the case's.  The rest is the
    arithmetic of [firstn] and [skipn] against a reversed append. *)
```

</details>

## PCUICAlgoConv

[Current source](pcuic/theories/Conversion/PCUICAlgoConv.v)

<details>
<summary>Original line 9: Conversion uses ordinary weak-head comparison, with deep normalization for irrelevant-case type tests</summary>

```text
(** Algorithmic conversion. Ordinary checking reduces only to weak
    head normal form. Deep normalization is used by [PCUICNormal.whred1] and
    [blocked_irrelevant_case] solely for the type tests of irrelevant matches.
    A blocked proof match compares predicates and branches; its scrutinees
    are related by proof irrelevance, never by the neutral comparison.

    The legacy development remains in [PCUICAlgoConv]. Only its generic
    spine/list machinery is reused here. No legacy reduction or conversion
    derivation is embedded in these judgments.

    Neutral embedding checks the inferred type against the expected type
    algorithmically. It does not assume principality or unrestricted
    independence from the type at which conversion is checked. *)
```

</details>

## PCUICAlgoConvReduction

[Current source](pcuic/theories/Conversion/PCUICAlgoConvReduction.v)

<details>
<summary>Original line 17: Irrelevant-iota transport at the match&#x27;s own typing data</summary>

```text
(** The irrelevant iota residue, read at the match's own typing: the
    predicate's side conditions and return type at the typing's index spine
    [ind2] are available where the rule is consumed.  It follows from
    [iota_irrel_indices_independent], which drops them, and it is what
    uniqueness of types proves (Conversion/PCUICDeepTypeJoin.v). *)
```

</details>

## PCUICAlgoConvTrans

[Current source](pcuic/theories/Conversion/PCUICAlgoConvTrans.v)

<details>
<summary>Original line 2: Reduce symmetry and transitivity of checking to their weak-head counterparts</summary>

```text
(** * Transitivity and symmetry of the CHECKING layer

    Two of the five things Conversion/PCUICAlgoConvComplete.v lists as
    still open for completeness, "general reflexivity, symmetry, transitivity,
    type transport and congruence".  Neither is proved outright here.  What is
    proved is that both reduce to the WHNF layer, which is where the content
    is: at the checking layer they need no confluence and no normalisation.

    The two residues are named, [WhnfTrans] and [WhnfSym].  They
    are the readings of what the legacy development calls the
    transitivity alignment statements and (O5).

    ** Why it is cheap, and where the legacy argument has to be adapted

    In the legacy development the argument is short: [cc_red] is the ONLY rule
    of the checking layer, so two composable
    derivations reduce the same type and the same middle term to weak head
    normal form, and uniqueness of weak head normal forms makes those equal.

    The layer has TWO rules, [hcc_red] and [hcc_irrel], so the argument
    splits into four cases rather than one.  The three involving [hcc_irrel]
    are the new work and they are not quite free: [hcc_irrel] concludes at [A]
    and needs both subjects typed AT [A], while [hcc_red] only exhibits them
    typed at the weak head normal form [B] of [A].  [check_typed] below
    closes that gap, by retyping along the conversion that
    [ReductionSound] reads off the type's own reduction.  So proof
    irrelevance costs one use of reduction soundness, and nothing else.

    ** What it rests on

    - [IrrelevantCaseTestConsistent], through [deep_whnf_unique] of
      Conversion/PCUICNormalReduction.v.  This is the hypothesis the
      counterexample files are about, and it is used here for exactly one
      thing: that the type and the middle term have at most one weak head
      normal form.
    - [ReductionSound], which Conversion/PCUICAlgoConvSound.v
      proves from [HeadSound].
    - [WhnfTrans], transitivity at the whnf layer, which is the residue
      and is not proved here.

    Symmetry costs none of the three: see the note at [conv_check_sym].

    Nothing is admitted and this file declares no axiom. *)
```

</details>

## PCUICUnivSubstitutionConv

[Current source](pcuic/theories/Conversion/PCUICUnivSubstitutionConv.v)

<details>
<summary>Original line 2: Universe substitution for syntax and universe constraints</summary>

```text
(** * Universe-instance substitution: the syntactic and universe-theoretic half.

    This is the part of upstream [Conversion/PCUICUnivSubstitutionConv.v] that
    survives on the fully typed conversion fork.  Upstream that file is mostly
    about [red1], [eq_term], [leq_term] and [cumul], none of which exists here,
    so what is kept is exactly the material that is independent of any
    conversion relation:

      - the universe algebra of [subst_instance] on levels, universes, sorts
        and constraint sets, up to [consistent_ext_trans] and
        [consistent_instance_valid_constraints];
      - the [SubstUnivPreserved] instances for [eq_universe], [leq_universe],
        [eq_sort] and [leq_sort];
      - the commutation of [subst_instance] with every syntactic operation the
        typing rules mention (lifting, substitution, [fix_context], the case
        contexts, [case_branch_type], [iota_red], [make_projections], ...).

    Ten lemmas of upstream's file are not repeated here because
    [PCUICWfUniverses.v] already carries them verbatim ([subset_levels],
    [monomorphic_level_notin_AUContext], [monomorphic_level_notin_levels_of_udecl],
    [not_var_global_levels], [in_var_global_ext], [In_subst_instance],
    [levels_zero], [subset_singleton], [udecl_prop_in_var_poly] and
    [LevelIn_subst_instance]); that file is imported instead. *)
```

</details>

## PCUICUnivSubstitutionTyp

[Current source](pcuic/theories/Typing/PCUICUnivSubstitutionTyp.v)

<details>
<summary>Original line 2: Simultaneous universe substitution for typing and typed conversion</summary>

```text
(** * Universe-instance substitution for typing and for typed conversion.

    Port of upstream [Typing/PCUICUnivSubstitutionTyp.v] to the fully typed
    conversion fork.  It stands to [Conversion/PCUICUnivSubstitutionConv.v]
    exactly as [Typing/PCUICInstTyp.v] stands to
    [Conversion/PCUICInstConv.v], and is written in that file's shape: two
    motives, a handful of per-premise transport lemmas, one simultaneous
    induction through [typing_cumulSpec0_ind].

    ** What is taken on trust

    Nothing.  All 44 constructor cases are proved and every result in the file
    is closed by [Qed].  As in [PCUICRenameTyp.v] and [PCUICInstTyp.v], the
    [cumul_iota_irrel] case is kept out of line, as
    [cumul_iota_irrel_subst_instance], because of its length.

    ** The hypothesis is [wf_ext_wk], not [wf]

    The section assumes [wf_ext_wk Σ], i.e. [wf Σ.1] together with
    [on_udecl_prop Σ.1 Σ.2], exactly as upstream's [typing_subst_instance]
    does, and unlike the renaming, instantiation and context-conversion
    developments, which need only [wf Σ].  [on_udecl_prop] is not decoration:
    [consistent_ext_trans] (the lemma behind the [type_Const], [type_Ind],
    [type_Construct] and [cumul_Const] cases) and
    [consistent_instance_valid_constraints] (behind [cumul_Sort]) both need to
    know that every level of [Σ.2] is either a variable or declared in
    [Σ.1], which is precisely what [on_udecl_prop] says and what [wf Σ], a
    statement about [Σ.1] alone, does not.  [wf_ext_wk_wf] recovers [wf Σ]
    from it, and [PCUICWeakeningEnv.weaken_lookup_on_global_env'] supplies it
    at a declaration's own universes, which is how the corollaries
    [typing_subst_instance_decl] and friends are stated.

    ** [ConjMapHelpers] fits only in part

    [PCUICCumulSize]'s [ConjMapHelpers] family is the right one here, as it
    was for instantiation: this client moves the context and the terms
    together.  But five of its seven members ([lt_conj_map],
    [all_on_def_type_conj_map], [is_relevant_conj_map],
    [is_irrelevant_conj_map], [prim_hyps_conj_map]) carry the side condition
    [forall s, h (tSort s) = tSort s].  For [is_relevant_conj_map],
    [is_irrelevant_conj_map] and [prim_hyps_conj_map] it is what keeps fixed a
    sort the premise actually stores; for [lt_conj_map] and
    [all_on_def_type_conj_map] it is inherited from
    [EnvironmentTyping.lift_typing_map], which asks for it whether or not the
    judgement has a [j_univ].  Either way a universe substitution falsifies it
    ([h (tSort s) = tSort s@[u]]), so those five cannot be instantiated at all,
    and the file uses [EnvironmentTyping.lift_typing_mapu] and three short
    by-hand transports instead.  The two members with no sort side condition,
    [ctx_inst_conj_map] and [all3_cumul_conj_map], are used as they stand.
    This is a property of the client, not a defect of the family: a helper
    that also moved the sort would need a second map [hu : sort -> sort] and
    the equation [h (tSort s) = tSort (hu s)], which is a different family
    again. *)
```

</details>

## PCUICAbstractInstance

[Current source](pcuic/theories/PCUICAbstractInstance.v)

<details>
<summary>Original line 3: The abstract instance of a declaration is consistent and acts as the identity on syntax typed in the declaration…</summary>

```text
(** * The abstract instance of a declaration.

    Two facts about the ABSTRACT INSTANCE of a universe declaration, in the
    environment that declaration's own universes make:

    - it is a CONSISTENT instance of that declaration
      ([consistent_instance_ext_abstract_instance]);
    - it acts as the IDENTITY on anything typed there
      ([typed_subst_abstract_instance], [subst_instance_id]).

    Both are upstream lemmas of the [SubstIdentity] section of
    [Conversion/PCUICUnivSubstitutionConv.v].  That file exists on this branch
    but stops just short of them: it keeps [subst_instance_id_mdecl],
    [declared_inductive_wf_ext_wk] and [declared_inductive_wf_global_ext] and
    ends there.  The material is repeated here rather than added there: it is
    upstream's, verbatim, with six local repairs, all of them caused by changes
    this branch made elsewhere:

    - [AUContext.levels] and [AUContext.repr] are not unfolded by [simpl]
      here, so three [rewrite (mapi_unfold Level.lvar)] steps need the
      projections unfolded by hand first (in
      [consistent_instance_ext_abstract_instance] twice, in [subst_abs_level]
      once);
    - [valid_constraints] on this branch does not carry the
      [if check_univs then ... else True] guard, so the [destruct check_univs]
      that opens the last step of [consistent_instance_ext_abstract_instance]
      upstream is not needed; the branch kept is the one upstream proves
      anyway, so the statement is if anything stronger here;
    - two [rewrite [subst_instance_universe _ _]...] steps, in
      [consistent_instance_ext_subst_abs] and
      [consistent_instance_ext_subst_abs_inds], do not find their pattern and
      are replaced by [change] plus [f_equal].

    Nothing is admitted and this file declares no axiom; through
    [subst_abstract_instance_id], which is an induction on the typing
    judgement, it inherits the branch's usual [guard_checking] axioms. *)
```

</details>

## PCUICRecordEta

[Current source](pcuic/theories/PCUICRecordEta.v)

<details>
<summary>Original line 2: Typing of record eta expansions from constructor and projection telescopes</summary>

```text
(** * Record eta as a TYPING fact, and the shape of a constructor spine.

    Two independent items.  Sections 1 to 3 are about (O10) of
    Conversion/PCUICAlgoConv.v, section 4 about (O4); they share nothing but
    this file.

    ** (O10)'s [record_eta_typing]

    [Conversion/PCUICAlgoConvSound.v] proves the open statement (O10),
    [EtaRecordPairwiseStatement], modulo two hypotheses.  This file closes as
    much of the second of them,

      [record_eta_typing Σ := forall Γ p mdecl idecl cdecl pdecl univ args w,
         declared_projection Σ p mdecl idecl cdecl pdecl ->
         #|args| = mdecl.(ind_npars) ->
         Σ ;;; Γ |- w : mkApps (tInd p.(proj_ind) univ) args ->
         Σ ;;; Γ |- mkApps (tConstruct p.(proj_ind) 0 univ)
               (args ++ mapi (fun i _ => tProj (mkProjection p.(proj_ind)
                                                  mdecl.(ind_npars) i) w)
                         idecl.(ind_projs))
           : mkApps (tInd p.(proj_ind) univ) args],

    as this branch allows, and states the rest as two [Context] hypotheses.
    The statement is imported verbatim from [Conversion/PCUICAlgoConvSound.v]
    and discharged as [record_eta_typing_of], so it plugs straight into
    [record_eta_spine].

    ** What the proof needs, and how it is split

    The term whose typing is asked for is one application spine, so the proof
    is: type the head, type every argument, and walk down the head's type.
    Section 1 sets up that walk.  [prod_telescope Γ T l tys U] is the purely
    structural relation "the type [T], applied to the arguments [l], arrives
    at [U], and the domain each argument is consumed at is the corresponding
    entry of [tys]".  It has three constructors, and only [tProd] consumes an
    argument: a [tLetIn] is zeta-unfolded without consuming one, which is
    what makes the relation match [it_mkProd_or_LetIn] over a parameter
    context that has let-ins.  This is upstream's [typing_spine] of
    PCUICSpine.v with two differences: the argument typings are pulled OUT of
    the relation into a separate [All2], which is what lets the projection
    half below be proved here rather than assumed, and the cumulativity step
    is dropped, which makes [U] a function of [T] and [l] (see the note on
    [hRecordProjTelescope]).  The zeta-unfolding constructor carries the two
    typing premises that [cumul_zeta] asks for, since a [tLetIn] type is
    passed through by [type_Cumul] and there is no inversion for typing on
    this branch to recover them from.

    [type_mkApps_telescope] is then [type_App] iterated, and it is proved
    here.  Its one non-structural ingredient is the "paranoid" premise of
    [type_App], the sorting of the product being eliminated, which comes from
    validity; validity is conditional on this branch, so [validity_global] is
    a section hypothesis exactly as it is in (O2) of
    [Conversion/PCUICAlgoConvSound.v].

    Section 2 proves the projection half of the argument list outright: the
    [i]th argument after the parameters is [tProj (mkProjection ind npars i) w],
    the [i]th declared projection of [idecl] is [pd], and [type_Proj] types
    the former at [subst0 (w :: List.rev args) pd.(proj_type)@[univ]], which
    is the [i]th entry of the expected telescope.  Nothing is assumed for
    this: [declared_projection] at index [i] follows from
    [declared_projection] at [p] and [nth_error idecl.(ind_projs) i], and the
    premise [#|args| = ind_npars mdecl] is the one [type_Proj] itself wants.

    Section 3 assembles.  The head is typed by [type_Construct], whose
    [declared_constructor] premise is the first component of
    [declared_projection] and whose [consistent_instance_ext] premise comes
    from [ind_spine_inversion], the companion hypothesis of (O10).

    ** What is left

    Two hypotheses, both about the shape of the record constructor's type,
    and neither mentioning the eta-expanded term:

    - [hCtorParamTelescope]: the parameters [args] walk
      [type_of_constructor mdecl cdecl (ind, 0) univ] down to some [T], and
      each of them is typed at the domain it is consumed at.  Upstream this
      is the parameter half of the constructor's arity spine, reached through
      [PCUICArities.v] and [PCUICSpine.v]; its typing half is what
      [PCUICInductives.isType_mkApps_Ind_inv] gives, in the same form
      [PCUICValidityProj.v] assumes as [hIndParams].

    - [hRecordProjTelescope]: what is left of the constructor's type after
      the parameters is exactly the telescope of the projection types, and it
      ends at the record type [mkApps (tInd ind univ) args].  This is the
      content of the [on_projections] invariant of a record declaration, and
      upstream it is [PCUICInductives.declared_projections], an [Alli]
      induction over [ind_projs] rebuilding the single constructor's argument
      context one projection at a time; every step of it goes through
      [PCUICSpine.v].  It is also the only place [ind_indices idecl = []] and
      [#|ind_projs| = context_assumptions (cstr_args cdecl)] would be used.

    [hRecordProjTelescope] quantifies over the [T] the parameters arrive at,
    rather than taking it from [hCtorParamTelescope]'s existential.  That is
    not a strengthening: [prod_telescope] has no cumulativity step, so at
    every step the head of the type decides which constructor applies, and
    [T] is determined by the constructor type and [args].

    ** (O4)'s [hConstr], separately

    Section 4 has nothing to do with the above; it is the other half of this
    file.  Conversion/PCUICTypeShape.v reduces [hConstr] of
    Conversion/PCUICAlgoConvType.v ("a constructor spine is not a type") to
    [no_ctor_spine_type_at_sort], and that to the PAIR
    [ind_arity_upto_not_sort] and [ind_arity_upto_tProd_inv].  Section 4
    replaces the pair by ONE hypothesis, [arity_reach_not_sort], and proves
    that the pair implies it, so nothing is strengthened.

    The observation is that the second of the two is only needed because
    [ind_arity_upto] closes a telescope over an inductive spine under
    conversion CHAINS and nothing else, so the [type_App] move of a
    constructor spine has to be performed from outside, by taking apart a
    [tProd] a chain happened to end at: that is an injectivity statement, and
    it is where the difficulty of [ind_arity_upto_tProd_inv] comes from.
    Putting that move inside the closure instead removes it.
    [arity_reach Γ T] is the closure of the telescopes over an inductive spine
    under exactly the two moves the rules make, conversion and instantiation
    of a head product, and the three constructors of [ctor_spine_type] map one
    to one onto its three constructors, so
    [ctor_spine_type_arity_reach] is a three-line induction.

    Two further points, both of which only weaken the assumption:

    - the conversion step of [arity_reach] keeps the SORT type index that
      [ct_conv] carries, where [cstep] of Conversion/PCUICSortRelevance.v
      allows an arbitrary one.  Both sides of a step are therefore types;

    - the base case is the bare SHAPE [it_mkProd_or_LetIn Δ (mkApps (tInd ind u) l)],
      with no declaration attached, exactly as [ind_arity] has it.  This is
      the one place where the family is larger than [ctor_spine_type] itself,
      and it is what makes the residue a statement about syntax and
      conversion rather than about typing.

    [arity_reach_not_sort] is PROVED, in PCUICInjectivity.v as
    [arity_reach_not_sort_of_inj], from the injectivity of the type
    constructors, Property 1 of Meven Lennon-Bertrand's "What Does It Take
    to Certify a Conversion Checker?" (FSCD 2025).  It stays a
    hypothesis here because that file is downstream of this one.

    What that proof needs is an inversion of [cumulSpec0] at a right-hand
    side [tSort S], against which [cumul_Sym], [cumul_Trans] and every
    reduction rule whose contractum may be a sort can fire.  The injectivity
    assumption IS that inversion, restricted to two weak head NORMAL forms,
    and the restriction is what makes it assumable: a redex is not a normal
    form, so those rules cannot fire.  What section 4 buys is what makes the
    proof short: one statement instead of two, without the injectivity of
    [tProd].

    Nothing here is admitted and this file declares no axiom. *)
```

</details>

<details>
<summary>Original line 172: [prod_telescope] records argument domains and the residual type</summary>

```text
(* ========================================================================== *)
(** * 1. Walking down the type of an application spine                        *)
(* ========================================================================== *)

(** [prod_telescope Γ T l tys U]: applying a term of type [T] to the arguments
    [l] lands at type [U], and [tys] lists, in order, the domain each argument
    of [l] has to be typed at.  Only [tProd] consumes an argument; a [tLetIn]
    is unfolded and consumes none, so the relation follows an
    [it_mkProd_or_LetIn] over a context with let-ins.

    The argument typings are deliberately NOT part of the relation: they are
    supplied separately, as an [All2] against [tys], by
    [type_mkApps_telescope].  That is what lets section 2 prove the
    projection half of the spine while section 3 only assumes its shape. *)
```

</details>

<details>
<summary>Original line 217: The parameter telescope consumes record parameters at their declared types</summary>

```text
(** The two facts about the shape of the record constructor's type that this
    file does NOT prove, each as a NAMED statement so that a client can refer
    to it, in the style of [record_eta_typing] of
    Conversion/PCUICAlgoConvSound.v.  They are taken as section hypotheses
    below under the names [hCtorParamTelescope] and [hRecordProjTelescope],
    which is how the header comment refers to them.  They cannot be stated
    before the section because [prod_telescope] is a section-local inductive
    and so does not fix its [Σ] once it is discharged.

    [ctor_param_telescope]: the parameters [args] walk the constructor's type
    down to some [T], each typed at the domain it is consumed at.  Upstream
    this is the parameter part of the constructor's arity spine
    (PCUICArities.v, PCUICSpine.v), whose typing half is
    [PCUICInductives.isType_mkApps_Ind_inv]; PCUICValidityProj.v assumes the
    latter in its own form, as [hIndParams]. *)
```

</details>

<details>
<summary>Original line 267: Recover each projection type&#x27;s sort from the corresponding constructor-telescope domain using validity and produ…</summary>

```text
(** This section does NOT take [PCUICValidity.ValidityProjStatement], the sort
    of a PROJECTION's instantiated type from the scrutinee's typing, even
    though [type_Proj] carries the typing of its conclusion type and this file
    BUILDS projection typings rather than transporting them.  The reason is
    that the sort is ALREADY IN THE TELESCOPE: a projection's
    instantiated type is the DOMAIN of the product the record constructor's
    type presents at that step, that product is sorted by validity, which is a
    theorem of this branch, and [PCUICValidity.inversion_Prod_dom] reads the
    domain's sort off it.  So the walk down the telescope produces the sorts it
    needs as it goes, and [type_Proj] applies without anything being assumed.
    So (G6) leaves the census altogether: the same walk PROVES
    [ValidityProjStatement] below. *)
```

</details>

<details>
<summary>Original line 282: Apply a function along a telescope, supplying each argument&#x27;s typing once its domain is known to be sorted</summary>

```text
(** [type_App] and [type_Cumul] iterated along a [prod_telescope].

    The argument hypothesis is CONDITIONAL: each argument has to be typable at
    its entry of the telescope ONCE that entry is known to be sorted.  That is
    what the walk can offer, and offering it is the point.  At an assumption
    step the head is typed at [tProd na A B], validity sorts that product, and
    [inversion_Prod_dom] reads off the sort of [A]; so the walk hands the sort
    to the caller rather than asking for the typing outright.  A caller whose
    arguments are typed unconditionally weakens its [All2] and loses nothing.

    The sorts are returned as well.  They are what makes
    [validity_proj_of_telescopes] below possible: a projection's instantiated
    type is one of these entries. *)
```

</details>

<details>
<summary>Original line 375: Inductive-spine inversion supplies the universe-instance consistency needed to type the record constructor</summary>

```text
(* ========================================================================== *)
(** * 3. Record eta for typing                                                *)
(* ========================================================================== *)

(** Spine inversion at an inductive application.  This is the OTHER hypothesis
    (O10) is parked on in Conversion/PCUICAlgoConvSound.v; PCUICIndSpine.v
    proves it from validity, and Conversion/PCUICConvAssembly.v supplies it
    here.  Only its [consistent_instance_ext] half is used, for the
    [type_Construct] premise of the same name. *)
```

</details>

<details>
<summary>Original line 386: The constructor-parameter and record-projection telescope hypotheses.</summary>

```text
(** The two named statements above, taken as hypotheses.  The names are the
    ones the header comment of this file uses. *)
```

</details>

<details>
<summary>Original line 435: A projection&#x27;s instantiated type is the corresponding entry of the record&#x27;s projection telescope</summary>

```text
(** [PCUICValidity.ValidityProjStatement], (G6), PROVED.  It was the last
    thing eight files of Conversion/ assumed about projections, and it is one
    entry of the same walk: the projection [p] points at [pdecl] by its own
    [nth_error], so the type [type_Proj] concludes at is the entry of the
    projection telescope at that index, and the walk has just sorted every
    entry.  Nothing here is new debt: it runs on the two telescope facts this
    file already takes and on validity, which is a theorem.

    Proving it this way is what avoids a circle: the other route to
    [ValidityProjStatement] goes through [IndParamsStatement], which is
    [telescope_chain_app], whose only cheap discharge is (O8), which assumes
    [ValidityProjStatement]. *)
```

</details>

<details>
<summary>Original line 569: Specialize [telescope_chain_app] to an inductive codomain</summary>

```text
(** The replacement is not a strengthening: [arity_reach] lands inside
    [ind_arity_upto] as soon as [ind_arity_upto_tProd_inv] is available, so
    the pair of hypotheses of Conversion/PCUICTypeShape.v implies the single
    one above. *)
(** [ind_arity_upto_tProd_inv] is PCUICIndSpine's [telescope_chain_app] at an
    inductive codomain, and now that [ct_app], [ar_app] and [cs_app] carry the
    argument's typing the two really are the same statement: the [a] is no
    longer arbitrary, which is the only thing that separated them.

    [telescope_chain_app] gives a spine step and a chain to [B {0 := a}];
    [arity_spine_ind_concl] says that running a spine down a telescope over an
    inductive application lands at a telescope over the SAME inductive
    application, which is exactly what [ind_arity_upto] asks for.  So this
    assumption is not one: it is a consequence of one the development already
    makes. *)
```

</details>

## PCUICOpenStatementsCore

[Current source](pcuic/theories/PCUICOpenStatementsCore.v)

<details>
<summary>Original line 12: Named retyping obligations shared by the typing and conversion layers</summary>

```text
(* ========================================================================== *)
(** * The open statements the TYPING layer needs                              *)
(*                                                                            *)
(*  This is the upstream half of the census.  Conversion/PCUICOpenStatements.v *)
(*  holds the statements of the algorithmic layer and requires this file, so   *)
(*  the two together are the whole inventory and neither restates the other.   *)
(*                                                                            *)
(*  The split is forced by build order and nothing else: PCUICCumulTyping.v    *)
(*  and PCUICWhredSR.v need these statements, and the algorithmic statements   *)
(*  file sits far downstream of them, since it mentions the four judgements.   *)
(*  Putting these nine here is what lets every consumer NAME the obligation    *)
(*  it depends on instead of writing it out again, which is what              *)
(*  PCUICWhredSR.v and PCUICIotaTyping.v were each doing by hand.              *)
(*                                                                            *)
(*  (G1), validity, needs no statement here: it already has a name,            *)
(*  [validity_global] of PCUICValidity.v, and is itself open modulo its own    *)
(*  residue at the five global heads.                                         *)
(*                                                                            *)
(*  All nine are REDUCTIONS in the sense of the census: each is strictly       *)
(*  smaller than the theorem it serves, being that one rule's right-hand side  *)
(*  retyped under exactly that rule's own premises, rather than the theorem    *)
(*  restricted to a case.                                                     *)
(* ========================================================================== *)

(** (G2a) to (G2e).  The five right halves whose right-hand side is a reduct
    of the left-hand side, one field each.

    One field of subject reduction for a step of [red1] would cover all
    five, and would be far more than any of them needs: [red1] also has
    beta, zeta, delta, eta and every congruence, and none of those arises
    here.  Each field below asks only that THIS rule's right-hand side has
    the type its left-hand side has, under exactly this rule's own premises,
    so what is missing is visible per rule rather than hidden behind one
    theorem.
    Note also that no conversion step is involved in any of them: the type
    index is literally the same on both sides, so [cumul_Cumul] is of no use
    and the content is entirely the retyping. *)

(** (G2a) Iota.  The branch body, substituted, has the type the whole case
    has.  [case_branch_typing] types [br.(bbody)] at [(case_branch_type ...).2]
    in the branch context, so this is a substitution and spine obligation,
    not an inversion one. *)
```

</details>

<details>
<summary>Original line 127: One-hole substitution congruence, proved by [PCUICSubstCongr.conv_subst0_statement] using beta conversion on bot…</summary>

```text
(** (G4) Typed conversion is a congruence for substitution, at one hole.
    This is the rule [cumulSpec0] does not have and that [cumul_Cumul]
    cannot manufacture; it is the whole of what case 9 ([cumul_App], right)
    is missing, the rest of that half being [type_App], [substitution0] and
    [PCUICValidity.inversion_Prod_codom]. *)
(** PROVED, in Typing/PCUICSubstCongr.v: [conv_subst0_statement].  The hole
    is the LAST variable, so the substitution is a beta redex, and the
    statement follows from [cumul_beta] at [u] and at [u'], [cumul_App] on
    the common head [tLambda na A B], and [cumul_Trans].  The two TYPING
    premises are what [cumul_beta] asks for, mirroring [type_App]; both call
    sites sit inside an induction that has just produced them.  It is kept
    here, named, because the census reads this file. *)
```

</details>

<details>
<summary>Original line 147: Substitution congruence for a projection type when its scrutinee changes</summary>

```text
(** (G5) The same congruence in the shape case 14 ([cumul_Proj], right)
    needs it: the projection's type is substituted with the scrutinee and
    the reversed parameter spine, and only the scrutinee moves.  It is a
    separate statement from (G4) because the hole is under the spine rather
    than at the end. *)
(** REDUCED, in Typing/PCUICSubstCongr.v, to [IndParamsStatement] alone, by
    [conv_subst_proj_of_ind_params]: [subst_app_simpl] peels the scrutinee off
    the front of the list, which leaves (G4) at the projection's type with the
    parameters in, and typing THAT under the record binder is
    [PCUICValidityProj.proj_type_under_record_binder].  So (G5) costs no open
    statement of its own: it rests on the parameter subslet, which is what
    [PCUICValidityFull.validity_proj_of_ind_params] rests on too.

    Three changes to the shape, all forced by that proof and all free at the
    two call sites, which are the [cumul_Proj] cases of
    [PCUICCumulTyping.cumulSpec0_typing] and [PCUICWhredSR.whred1_sr].  The
    type is the DECLARATION's [proj_type], not an arbitrary [pty], since only
    the declaration's own type is typed under the record binder.  The RIGHT
    scrutinee is typed, which is what (G4) asks for.  And the sort is RETURNED
    rather than taken: it is the one [proj_type_under_record_binder] produces,
    the same for both sides by construction, where reconciling it with the
    sort of a given typing of the left substituted type would need uniqueness
    of types.  The consumer's [type_Cumul] step takes the returned sort. *)
```

</details>

<details>
<summary>Original line 183: Retype the right case using its mirrored predicate and branch premises</summary>

```text
(** (G8) Case 13 ([cumul_Case], right), again with exactly the rule's
    premises.  Retyping [tCase ci p' c' brs'] asks for the whole of
    [case_side_conditions] and [case_branch_typing] transported from [p] to
    [p'] along the predicate conversion, and the two instantiated case
    contexts are built by substituting the two parameter lists into the same
    declaration context, so relating them declaration by declaration (which
    is what [context_cumulativity_typing] would then consume) is a
    substitution/spine lemma.

    [cumul_Case] carries the four MIRROR premises at [p'], so its right half
    types [tCase ci p' c' brs'] by [type_Case] at the motive built from [p'].
    Two things are left, and they are all this statement asks for: the
    SCRUTINEE retyped from [p]'s parameter spine to [p']'s, and the passage
    from the [p'] motive to the type the rule concludes at, which is the type
    level congruence for [tCase], with its sort.  The transports of
    [case_side_conditions] and [case_branch_typing] from [p] to [p'] along the
    predicate conversion are NOT part of it. *)
```

</details>

## PCUICIotaTyping

[Current source](pcuic/theories/PCUICIotaTyping.v)

<details>
<summary>Original line 2: Typing of relevant iota, irrelevant iota, and projection reducts</summary>

```text
(** * Retyping the right-hand side of the three constructor-facing rules.

    Three rules of [cumulSpec0] say that a reduction rule's right-hand side
    has the type its left-hand side has, for the three rules whose left-hand
    side has a CONSTRUCTOR at its head:

      [IotaRhsStatement]       (G2a),  rule 20, [cumul_iota_rel];
      [IotaIrrelRhsStatement]  (G2a'), rule 21, [cumul_iota_irrel];
      [ProjRhsStatement]       (G2e),  rule 26, [cumul_proj].

    This file PROVES all three, down to what is genuinely about the
    CONSTRUCTOR SPINE, which is upstream's [PCUICInductiveInversion.Construct_Ind_ind_eq]
    and the [PCUICSpine.v] machinery around it: neither file is in
    [pcuic/_RocqProject.in] on this branch, both being written against the
    untyped conversion this branch deletes.  Each such residue is a [Context]
    hypothesis of the section below, in the style of
    [Conversion/PCUICAlgoConvType.v]; nothing is [admit]ted and no [Axiom],
    [Parameter] or [Hypothesis] is declared.  Those three spine hypotheses
    are what [PCUICCumulTyping.cumul_typing_gaps] carries, as
    [gaps_branch_spine], [gaps_iota_irrel_spine] and [gaps_proj_arg]: the
    record carries the SPINE facts, not the three statements above, so the
    development pays for them once and the three proofs here are reachable.

    What IS proved here, and what each lemma therefore contributes:

    - the substitution layer of iota.  [case_branch_typing] types
      [br.(bbody)] at [(case_branch_type ...).2] in the BRANCH context, while
      [iota_red] substitutes [List.rev (skipn npar args)] into
      [expand_lets (inst_case_branch_context p br) br.(bbody)].  Relating the
      two is [PCUICContextSubst.context_subst_subst_expand_lets] (the
      [expand_lets] form of a [context_subst]) composed with
      [PCUICRenameTyp.case_branch_context_eq] (the branch context of
      [case_branch_typing] and the one [iota_red] expands lets in are EQUAL,
      not merely alpha-equal, once the rule's [eq_context_upto_names] premise
      is used) and [PCUICSubstitution.substitution].  The [context_subst]
      itself is not assumed either: it is [PCUICContextSubst.mk_ctx_subst],
      whose defining property needs only the arity equation the rule carries.

    - the sort at which the conclusion type has to be compared.  It is not
      assumed, and it is not reached through validity either: the premises of
      [gaps_iota_rhs] are exactly those of [type_Case], so the PREDICATE's own
      sort is in hand, and [branch_spine_subst_stmt] sorts the conclusion type
      at it as one of its outputs.  Nothing weaker can work: the sort a
      conversion is stated at is rigid, so a conversion built at the
      predicate's sort cannot be moved to whatever sort validity happens to
      produce.

    - the inversion of [tProj], for (G2e): only [type_Proj] and
      [type_Cumul] can conclude at a [tProj] subject, so the declaration, the
      scrutinee's inductive type and a cumulativity from the projection's own
      type to the ambient one are read off the derivation by a plain
      induction.  That is the half of the rule that is not about the spine,
      and it is proved here as [inversion_Proj].

    - the inversion of [tCase], for (G2a'), in the same shape;
      and the arity of the projection list [make_projections] emits, which is
      [context_assumptions] of the branch context and so is exactly what
      [expand_lets] of that context leaves to be filled.

    What is left over is stated at the point of use, one named [Definition]
    per field so that a client can refer to it:

    - [branch_spine_subst_stmt]: which subslet the constructor's arguments
      form for the branch context, and that the branch type, so substituted,
      converts to the case's own type;
    - [proj_arg_typing_stmt]: which type the projected argument of a
      constructor application has;
    - [iota_irrel_rhs_stmt]: that the generated projections are well typed,
      plus two components that are artefacts of how (G2a') was
      extracted from [cumul_iota_irrel] rather than of the rule (see the
      comment on that definition).  *)
```

</details>

<details>
<summary>Original line 90: Constructor arguments must instantiate the case&#x27;s branch context, and the substituted branch type must convert t…</summary>

```text
(* ========================================================================== *)
(** * 1. Iota, at the case's own type                                         *)
(* ========================================================================== *)

(** ** What is missing: the constructor spine.

    The premises of [cumul_iota_rel] type the scrutinee
    [mkApps (tConstruct ci.(ci_ind) c ui) args] at
    [mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)] and fix
    its length, [#|args| = ci.(ci_npar) + context_assumptions br.(bcontext)].
    Upstream reads off that typing, through
    [PCUICInductiveInversion.Construct_Ind_ind_eq], that

      - [firstn ci.(ci_npar) args] are the parameters [p.(pparams)],
      - [skipn ci.(ci_npar) args] instantiate the branch context, forming a
        [PCUICSpine.spine_subst] over it,
      - [indices] are the constructor's own indices under that substitution,
      - [ui] and [p.(puinst)] are related by the inductive's cumulativity.

    The [context_subst] half of the second item is proved below without any
    hypothesis (it is [mk_ctx_subst], and only the arity equation is needed
    for it), so what is assumed here is the [subslet] half, and the effect of
    the first, third and fourth items on the branch's TYPE.  The latter is
    stated as a conversion rather than an equation because the fourth item is
    genuinely not an equation: [(case_branch_type ...).2] mentions
    [tConstruct ci.(ci_ind) c p.(puinst)] where the goal has
    [tConstruct ci.(ci_ind) c ui], and the two instances are only related up
    to the constructor's universe cumulativity.

    The SORT the conversion is compared at is FIXED by the statement rather
    than taken as an argument.  Quantifying over it, with a bare sorting of the
    case's type as a premise so that the caller could supply the one validity
    gives it, makes the statement UNPROVABLE: only [cumul_Cumul] moves a
    [cumulSpec0]'s type index and it demands a conversion between the two
    indices, so a conversion built at the predicate's own sort cannot be moved
    to an arbitrary sort at which the case's type happens to be typed, and such
    a statement quantified over
    every such sort.  The premise is therefore the PREDICATE's, [p.(preturn)]
    sorted under the predicate context together with the case's side conditions,
    which is exactly what [type_Case] carries and what the consumer below has in
    hand; [ptm] is pinned to the predicate's own lambda telescope for the same
    reason.  The sorting of the case's type becomes an OUTPUT, since a prover
    that has the predicate context as a telescope has it anyway
    ([PCUICValidityCase.validity_Case] builds it that way), and the consumer
    stops appealing to validity for something the case's premises already give.
 *)
```

</details>

<details>
<summary>Original line 258: Identify the projected constructor argument&#x27;s type with the declared projection type instantiated by the scrutin…</summary>

```text
(** ** What is missing: the type of one argument of a constructor spine.

    This is the whole content of [cumul_proj]'s right-hand side that is not
    the inversion above.  Upstream it is the composition of

      - [PCUICInductiveInversion.Construct_Ind_ind_eq], which reads off the
        typing of [mkApps (tConstruct ind 0 u') args] at
        [mkApps (tInd ind u) args'] that the first [ind_npars mdecl] of [args]
        are the parameters [args'] and that the rest form a [spine_subst] over
        the constructor's argument context;
      - [PCUICInductiveInversion.declared_projection_type] and
        [PCUICInductiveInversion.projection_subslet], which identify
        [pdecl.(proj_type)], instantiated by the scrutinee and the reversed
        parameter spine, with the type the [proj_arg]-th argument has under
        that [spine_subst].

    Neither file is on this branch.  This is a statement about a CONSTRUCTOR
    spine; the [ind_spine_inversion] being proved in [PCUICIndSpine.v] inverts
    a typing at an INDUCTIVE application, which is one ingredient of the first
    item above but not the whole of it, so the two are connected elsewhere. *)
```

</details>

<details>
<summary>Original line 350: Typing obligations for irrelevant iota: generated projections must instantiate the branch context, and the subst…</summary>

```text
(** ** What is missing.

    Three things, and the first of them is a defect of the FIELD rather than
    of the rule.

    (i) is not among them.  As a CONCLUSION of the field,
    [declared_inductive Σ ci.(ci_ind) mdecl idecl] was a defect of the field
    rather than of the rule: [cumul_iota_irrel] carries it and the field did
    not, so the field had to produce it.  Inverting the typing of the
    left-hand side gives [type_Case]'s premises back, but for the [mdecl'] and
    [idecl'] THAT derivation used, and nothing identified those with the
    field's own (the two occur in the field only inside [ptm] and [cbty], and
    the type index of a typing pins neither, since [type_Cumul] can change
    it).  It is a PREMISE now, and free at both call sites: case 21 of
    [PCUICCumulTyping.cumulSpec0_typing] has it as [cumul_iota_irrel]'s own
    premise and [PCUICWhredSR.whred1_sr] has it as [type_Case]'s.  With it,
    [declared_inductive_inj] identifies the two pairs and everything
    [case_branch_typing] supplies for the 0-th branch follows.

    (ii) [Σ ;;; Γ ,,, cbty.1 |- lift0 #|cbty.1| (mkApps ptm (indices ++ [c])) : tSort s].
    The rule's conversion premise is stated at [tSort s], while validity would
    give the case's type at a sort of its own, and [type_Cumul] needs the two
    to be the SAME sort.  This is exactly the left half of [cumulSpec0_typing]
    applied to that conversion premise, so at the point where
    [gaps_iota_irrel_rhs] is used it is an induction hypothesis; the caller may
    well be able to discharge it there.

    (iii) [subslet Σ Γ (mk_ctx_subst cbty.1 (get_proj c)) cbty.1], the real
    content of the rule: the generated projections are well typed, each at the
    type of the branch argument it projects.  That is the content of the
    encoding of projections by [make_projections], and it is where the
    irrelevance premise is spent: each projection is a [tCase] at
    [Irrelevant], typed by [type_Case] with a constant motive.  Nothing on
    this branch types it.

    ** What (iii) needs, now that the rule carries its elimination premise

    [cumul_iota_irrel] and [whred1]'s [wh_iota_irrel] carry
    [forall s', is_allowed_elimination idecl.(ind_kelim) s'], the singleton
    elimination condition, and so does this statement.  With it the projections
    are not obviously untypeable, but the proof still does not go through, and
    what stops it is worth naming, because it is not the elimination
    condition.

    [type_Case] on a generated projection
    [tCase ci_br (mk_predicate _ _ pcontext Tsubst) c [mk_branch bctx (tRel _)]]
    asks for three things beyond what the premises give.

    - [is_allowed_elimination idecl.(ind_kelim) ps'] at the motive's sort.
      This is the new premise, applied at [ps'].  DONE.

    - [case_branch_typing]'s [All2i ... 0 idecl.(ind_ctors) brs] forces
      [#|idecl.(ind_ctors)| = 1], since the generated case has exactly ONE
      branch.  The premises give only [nth_error idecl.(ind_ctors) 0 = Some
      cdecl].

    - [case_side_conditions]'s [elim_relevance : isSortRel ps' ci_br.(ci_relevance)]
      with [ci_br.(ci_relevance) = Irrelevant] forces [ps' = sSProp]: the
      PROJECTED FIELD's type must itself be propositional.

    Both of the last two follow from [ind_kelim = IntoAny] through the
    declaration invariants: [check_ind_sorts] asks
    [allowed_eliminations_subset ind_kelim (elim_sort_prop_ind ind_finite cdecls)],
    and [elim_sort_prop_ind] is [IntoAny] only for [[]] or for a single
    [cdecls] entry all of whose sorts are [Sort.is_sprop].  But that branch of
    [check_ind_sorts] is guarded by [Sort.to_family idecl.(ind_sort) = fSProp],
    and getting THAT from the rule's [is_irrelevant] premise is the problem:
    [is_irrelevant] says the sort of [mkApps (tInd ci.(ci_ind) p.(puinst))
    (p.(pparams) ++ indices)] is irrelevant, and reading [idecl.(ind_sort)]
    off that is inversion of a typing at an applied inductive, which is
    [PCUICIndSpine.telescope_chain_app], the fact the whole projection cluster
    waits on.

    So (iii) is: the declaration invariants, plus the same inversion.  That is
    not a statement one should suspect of being false, and it is not
    independent of the rest of the branch's debt either. *)
```

</details>

## PCUICCongrRight

[Current source](pcuic/theories/PCUICCongrRight.v)

<details>
<summary>Original line 2: Typing the right side of congruence</summary>

```text
(** * The right-hand side of a congruence rule.

    [PCUICCumulTyping.cumulSpec0_typing] is proved under a record of named
    gaps, [cumul_typing_gaps].  ONE of its fields asks that the RIGHT-hand
    term of a congruence rule is well typed at the rule's own type index,
    under exactly that rule's premises: [gaps_Case_right] ([cumul_Case]).

    This file takes that statement verbatim and proves it from named
    hypotheses that are strictly smaller than the field.

    ** 1. What is proved outright: the spine of an application.

    Sections 1 to 4 rebuild, over the typed conversion of this branch, the
    fragment of upstream's [PCUICSpine.v] that an inversion onto an
    application spine needs:
    [typing_spine], [type_mkApps] and [inversion_mkApps].  Upstream's
    [typing_spine] carries [isType] premises, which are exactly what validity
    supplies; here the two typing witnesses that [type_App] and [type_Cumul]
    demand on this branch are carried in the relation instead, and they are
    produced by the inversion, so no appeal to validity is made anywhere in
    this file.  Concretely:

      [typing_spine Σ Γ T args U]   T applied to args lands in U
      [type_mkApps]                 and then [mkApps f args : U] if [f : T]
      [typing_spine_inv]            every [mkApps f args : U] arises so
      [ind_head_spine]              with [T = idecl.(ind_type)@[u]] when the
                                    head is a declared [tInd]
      [construct_head_spine]        with [T = type_of_constructor ...] when
                                    the head is a declared [tConstruct]

    The last two invert a typing whose SUBJECT is an inductive or a
    constructor spine onto the head's own arity; they are this branch's only
    inversion of that shape.

    ** 2. [cumul_Ind] and [cumul_Construct] need nothing from this file.

    Neither rule compares an argument spine, so both right-hand sides are
    bare heads and close outright.  Section 5 says why, and why the looser
    rules that compare instances through the declaration's variance are
    refutable.

    ** 3. What is left for [cumul_Case].

    Much more, and this file does not pretend otherwise.  [tCase] is not an
    application, so none of the spine machinery applies to it, and the
    reduction here is only the DECOMPOSITION of the goal along the shape of
    its own proof: [type_Case] at [p'], [c'], [brs'], then one [type_Cumul]
    step onto the type built from [p].  The hypotheses of section 6 are the
    premises that decomposition leaves: four transports, one per premise of
    [type_Case], each of them a premise of [cumul_predicate] /
    [cumul_branches] read as a typing statement; the type-level congruence
    for [tCase]; and the typing of the LEFT-hand scrutinee, which the field
    does not carry but the case of [cumulSpec0_typing] that uses it does.
    Validity enters through [PCUICValidityFull.validity_global_of], a theorem,
    and supplies the sort of the [type_Cumul] step,
    which is why the congruence hypothesis takes that sort as an argument
    instead of producing one.  None of the transports is implied by anything
    on this branch.  The value of the section is that it names them
    separately and shows the assembly is otherwise complete; it is not a
    reduction to known metatheory.

    Nothing here is admitted and this file declares no [Axiom], [Parameter]
    or [Hypothesis]: every residue is a [Context] of a section, so it shows
    in the statement of the lemma that uses it. *)
```

</details>

<details>
<summary>Original line 81: [typing_spine] applies a type to an argument list, retaining the sorting witnesses required by [type_App] and [t…</summary>

```text
(* ========================================================================== *)
(** * 1. Spines                                                               *)
(* ========================================================================== *)

(** [typing_spine Σ Γ T args U]: the type [T], applied to [args], lands in
    [U].  Upstream's relation of the same name, with two differences forced
    by this branch.

    - The [isType] premises of upstream's constructors are replaced by the
      typing witnesses that [type_App] and [type_Cumul] literally ask for
      here: [Σ ;;; Γ |- tProd na A B : tSort s] (the "paranoid" premise of
      [type_App]) and [Σ ;;; Γ |- T' : tSort s].  Upstream recovers those
      from validity; here they are carried, and the inversion below produces
      them from the derivation it inverts, so this file never needs validity.

    - The cumulativity step is a constructor of its own, [tsp_cumul], rather
      than a side condition of the other two.  A [tsp_cumul] chain with an
      empty argument list is exactly what a run of [type_Cumul] steps
      contributes to an inversion, and keeping it separate is what makes
      [typing_spine_chain_front] and [typing_spine_chain_end] below one-line
      inductions. *)
```

</details>

<details>
<summary>Original line 335: Bare inductive and constructor congruences use pointwise universe equality and need no argument-spine transport</summary>

```text
(* ========================================================================== *)
(** * 5. [cumul_Ind] and [cumul_Construct] need no spine transport           *)
(*                                                                            *)
(*  Neither rule compares an argument spine, so their right-hand sides are    *)
(*  bare heads that [type_Ind] and [type_Construct] type outright, followed   *)
(*  by one [type_Cumul] step over the universe-instance congruence.  Cases    *)
(*  5 and 6 of [PCUICCumulTyping.cumulSpec0_typing] close there with          *)
(*  nothing assumed, so there is no spine to transport from one universe      *)
(*  instance to another and this section holds no hypothesis.                 *)
(*                                                                            *)
(*  The looser rules that compare the instances through the declaration's     *)
(*  variance are REFUTABLE: for an environment declaring a cumulative         *)
(*  inductive, the variance relates [u] and [u'] by [True] at an              *)
(*  irrelevant position, the two sides of the rule then need not live in      *)
(*  the same type, and the right-hand side is not typeable at the rule's      *)
(*  own type index.  Comparing the instances positionwise at [Conv], as       *)
(*  both rules now do, avoids it, at the price of ruling inductive            *)
(*  cumulativity out of the specification.                                    *)
(* ========================================================================== *)

(* ========================================================================== *)
(** * 6. [gaps_Case_right]                                                    *)
(* ========================================================================== *)
```

</details>

<details>
<summary>Original line 381: Rebuild [type_Case] at the right predicate, then convert its result type to the left predicate&#x27;s result</summary>

```text
(** ** What is missing, stated exactly.

    Unlike section 4 this is NOT a reduction to a smaller piece of
    metatheory.  [tCase] is not an application, so nothing above applies to
    it, and the only structure available is the shape of the proof the field
    would have: [type_Case] at [p'], [c'], [brs'], concluding at the type
    built from [p'], followed by one [type_Cumul] step onto the type built
    from [p].  The hypotheses below are the premises that decomposition
    leaves, one per premise of [type_Case] plus the conversion of the two
    case types.  Splitting the field this way says which premise needs what,
    and guarantees the assembly itself is complete; it does not make any of
    them follow from anything on this branch.

    Two of the hypotheses deserve a note.

    [case_right_scrut_left] asks for the typing of the LEFT-hand scrutinee.
    That is not a premise of [cumul_Case] and so not a premise of the field
    either, which is why it appears here; but it is the left half of the
    induction hypothesis for the rule's own scrutinee premise, so the case of
    [cumulSpec0_typing] that consumes the field does have it.  The field is
    in that respect stated more strongly than its only client needs.  With it
    the LEFT-hand [tCase] can be typed by [type_Case], and then

    validity, which is a theorem ([PCUICValidityFull.validity_global_of]),
    gives the sort at which the
    [type_Cumul] step happens.  Validity is confined to that one step, which
    is why [case_right_cumul] is the type-level congruence for [tCase] and
    nothing else.

    The four transports are each a premise of [cumul_predicate] or
    [cumul_branches] read as a typing statement, and each needs the same two
    things: the typing of the right-hand side of a conversion, and the
    relation between the two instantiated case contexts
    [case_predicate_context ... p] and [case_predicate_context ... p'], which
    differ by the parameter substitution and the universe instance and which
    [context_cumulativity_typing] would consume once they are related
    declaration by declaration.

    [case_right_scrut] is stated with the SAME [indices] as the left-hand
    side.  That is deliberate: [cumul_Case] carries no conversion for the
    indices, and the conclusion type of the field is built over [indices], so
    a transport that changed them could not feed [type_Case] here.  What
    moves in the scrutinee's type is the instance and the parameters, both of
    which [cumul_predicate] relates. *)

(** Validity is a THEOREM here ([PCUICValidityFull.validity_global_of]), since
    [type_Proj] carries the typing of its conclusion type. *)
```

</details>

## PCUICCasePredicate

[Current source](pcuic/theories/PCUICCasePredicate.v)

<details>
<summary>Original line 3: Convert the declaration&#x27;s parameter-and-index [ctx_inst] into a substitution for the case predicate context</summary>

```text
(** * The case predicate spine.

    [PCUICValidityCase.v] proves validity for [type_Case] modulo exactly one
    named hypothesis, [case_predicate_spine_subst].  This file discharges it:
    the lemma of section 8 has that type on the nose, so it plugs straight in
    and nothing is left assumed.

    The hypothesis is the passage from the [ctx_inst] premise of [type_Case],

      [ctx_inst (typing Σ) Γ (p.(pparams) ++ indices)
         (List.rev (subst_instance p.(puinst)
                      (ind_params mdecl ,,, ind_indices idecl)))]

    which instantiates the parameter-and-index context of the DECLARATION, to
    a [spine_subst] for the CASE PREDICATE context

      [predctx = case_predicate_context ci.(ci_ind) mdecl idecl p].

    Upstream that is [ctx_inst_spine_subst], [spine_subst_smash],
    [spine_subst_smash_app_inv] and [arity_spine_case_predicate], spread over
    [PCUICSpine.v] and [PCUICInductives.v], neither of which is in
    [pcuic/_RocqProject.in] on this branch.  The route taken here is shorter
    than upstream's, because [PCUICValidityCase.v] already turns a
    [spine_subst] on the UNSMASHED predicate context into the arity spine it
    needs: no [smash_context] detour is required, and the only smashed context
    that appears is the one [ind_predicate_context] itself mentions.

    The four steps, and where they live:

    1. [predctx] is [inst_case_context] of [ind_predicate_context] up to
       binder names.  [Typing/PCUICRenameTyp.case_predicate_context_eq] gives
       the equality with [inst_case_predicate_context p], and the [conv_pctx]
       field of [case_side_conditions] gives the alpha step from there.
       Section 5 says that [ctx_inst], [context_subst] and [to_extended_list]
       ignore binder names, so the alpha difference costs nothing;
       [subslet] is already covered by [PCUICSubslet.subslet_eq_context_alpha]
       and the two [wf_local] fields of [spine_subst] are read off the
       [wf_pctx] field directly, so no [wf_local] alpha transport (which would
       need [typing_alpha], i.e. a theorem downstream of renaming) is used.

    2. That context is the [as] binder on top of
       [subst_context (List.rev pparams) 0 (expand_lets_ctx params indices)@[u]]
       (section 7).

    3. The [ctx_inst] splits into a parameter half and an index half
       ([ctx_inst_app_split], section 4).  The parameter half is used only for
       the substitution it produces, never for its typing content, so the
       [wf_local] of the parameter context is never needed.  Pushing that
       substitution through [expand_lets_ctx] is
       [PCUICSigmaCalculus.subst_context_map_subst_expand_lets] composed with
       [PCUICContextSubst.context_subst_subst_extended_subst].  The index half
       then yields the [spine_subst] for the index context, by the port of
       [PCUICSpine.ctx_inst_spine_subst] in section 4.

    4. The [as] binder is an assumption whose type, once the parameter and
       index substitutions are applied, is exactly the type of the scrutinee
       (section 6): its [to_extended_list] spine over
       [smash_context [] params ,,, expand_lets_ctx params indices] becomes
       [pparams ++ indices].  So the scrutinee extends the index spine to a
       spine for the whole predicate context.

    Sections 1 to 4 are generic and would belong in [PCUICSpine.v] and
    [PCUICContexts.v]; they are repeated here because those files are not in
    the build.  Nothing in this file is admitted, it declares no axiom, and it
    assumes no [Context] hypothesis: the only axioms it inherits are the
    branch's usual [guard_checking] ones. *)
```

</details>

<details>
<summary>Original line 202: Telescope and [ctx_inst] lemmas needed for the predicate-spine construction, using typed substitution.</summary>

```text
(* ========================================================================== *)
(** * 3. Telescopes                                                           *)
(* ========================================================================== *)

(** All of section 3 and 4 is upstream's [PCUICSpine.v], repeated verbatim
    (only the [Proof using] annotations change): that file is not in
    [pcuic/_RocqProject.in] on this branch because its later half is written
    against the untyped conversion, but the [ctx_inst] fragment reproduced here
    depends on nothing beyond [PCUICSubstitution.v]. *)
```

</details>

## PCUICValidityCase

[Current source](pcuic/theories/PCUICValidityCase.v)

<details>
<summary>Original line 3: Validity of case result types</summary>

```text
(** * Validity for [type_Case].

    [PCUICValidity.v] proves validity for ten of the sixteen typing rules and
    parks the other five behind [validity_global].  This file closes one of
    them, [type_Case], as far as this branch reaches.

    Upstream reads the conclusion type [mkApps ptm (indices ++ [c])] off
    [PCUICSpine.v]: [ptm = it_mkLambda_or_LetIn predctx p.(preturn)] is a
    telescope, [indices ++ [c]] instantiate it, and a [typing_spine] turns the
    telescope and its arguments into the type of the application.  That file is
    present in the tree but not in [pcuic/_RocqProject.in] and does not
    compile here: it is written against the untyped conversion relation this
    branch deletes.

    So the spine fragment is restated from scratch below, over the typed
    conversion, in the only shape [type_Case] needs: the codomain of the
    telescope is a SORT, [tSort ps], so no cumulativity step is ever needed at
    the end of the spine and the whole [typing_spine] / [ws_cumul_pb] tower
    collapses to a four-lemma chain,

      [type_it_mkProd_or_LetIn_sort]   telescopes of a sort are types
      [type_it_mkLambda_or_LetIn]      lambda-telescopes inhabit them
      [arity_spine] + [type_arity_spine]  applying a telescope
      [arity_spine_it_mkProd_or_LetIn_sort]  a [spine_subst] IS such a spine

    all of them proved here, none of them assumed.

    What is NOT proved here is the inductive-specific step, and it is stated as
    the single hypothesis [case_predicate_spine_subst] at the end: that the
    [ctx_inst] premise of [type_Case] (parameters and indices instantiate the
    parameter-and-index context of the declaration) plus the typing of the
    scrutinee yield a [spine_subst] for the CASE PREDICATE context.  That step
    is where [expand_lets], [smash_context] and the [on_declared_inductive]
    invariants live; upstream spends [PCUICSpine.v] and [PCUICInductives.v] on
    it.  See the comment on the hypothesis for exactly what it says. *)
```

</details>

<details>
<summary>Original line 225: The bridge from declaration-side [ctx_inst] to the case predicate&#x27;s [spine_subst]</summary>

```text
(** ** What is missing, stated exactly.

    Everything above is proved.  The one step that is not is the passage from
    the [ctx_inst] premise of [type_Case] to a [spine_subst] for the case
    PREDICATE context, and it is assumed here and nowhere else.

    [case_side_conditions] supplies

      [ctx_inst (typing Σ) Γ (p.(pparams) ++ indices)
         (List.rev (subst_instance p.(puinst)
                      (ind_params mdecl ,,, ind_indices idecl)))]

    that is: the parameters and the indices instantiate the parameter and
    index context of the DECLARATION.  What the conclusion type of
    [type_Case] is a telescope over is instead

      [predctx = case_predicate_context ci.(ci_ind) mdecl idecl p]
              = [inddecl :: inst_case_context p.(pparams) p.(puinst)
                              (expand_lets_ctx (ind_params mdecl)
                                               (ind_indices idecl))]

    up to binder names, where [inddecl] is the [as] binder, typed at
    [mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)] once the
    index substitution is applied.  Getting from the first to the second means
    splitting the [ctx_inst] into its parameter and index halves, pushing the
    parameter substitution through [expand_lets_ctx], and recognising the
    [to_extended_list] spine in [ind_predicate_context] as exactly
    [p.(pparams) ++ indices].  That is [ctx_inst_spine_subst],
    [spine_subst_smash], [spine_subst_smash_app_inv] and
    [arity_spine_case_predicate] upstream, spread over [PCUICSpine.v] and
    [PCUICInductives.v], and it rests on the [on_declared_inductive]
    invariants; none of those files is in [pcuic/_RocqProject.in] on this
    branch.

    The hypothesis is strictly weaker than the goal it is used for: it says
    nothing about [p.(preturn)], about the branches, or about the sort [ps],
    and it produces a substitution, not a typing of the case expression's
    type.  It is not the [ind_spine_inversion] of
    [Conversion/PCUICAlgoConvSound.v]: that one goes the other way, inverting
    a typing at an inductive application, and is not implied by this. *)
(** [REDUCTION].  The statement, named so that PCUICValidityFull.v can take
    the same one rather than restate it.  It stays in this file because it
    is phrased over this file's local [spine_subst], which is why it is not
    in Conversion/PCUICOpenStatements.v.  Consumed by PCUICValidityCase
    (case_predicate_spine_subst) and PCUICValidityFull (hCaseSpine). *)
```

</details>

## PCUICValidityCtor

[Current source](pcuic/theories/PCUICValidityCtor.v)

<details>
<summary>Original line 2: Validity of constructor types</summary>

```text
(** * The [type_Construct] case of validity.

    [PCUICValidity.v] parks five of the sixteen typing rules behind the
    hypothesis [validity_global], exactly the rules whose conclusion type is
    read off a global declaration.  This file closes one of them,

      [validity_Construct : wf_local Σ Γ ->
                            declared_constructor Σ (ind, i) mdecl idecl cdecl ->
                            consistent_instance_ext Σ (ind_universes mdecl) u ->
                            isType Σ Γ (type_of_constructor mdecl cdecl (ind, i) u)].

    Upstream this is the [type_Construct] case of [PCUICValidity.validity], and
    the corollary [PCUICInductiveInversion.declared_constructor_valid_ty].  The
    argument is the same one, and it needs nothing from the deleted files:

    - [on_declared_constructor] gives [on_constructor], whose [on_ctype] types
      [cstr_type cdecl] in [arities_context (ind_bodies mdecl)] and in the
      environment [(Σ.1, ind_universes mdecl)];
    - [typing_subst_instance_decl] of [Typing/PCUICUnivSubstitutionTyp.v] moves
      that to [Σ] at the instance [u] (upstream packages this as
      [PCUICContexts.instantiate_minductive], a file not on this branch, so it
      is reproved here as [instantiate_minductive]);
    - [substitution] of [PCUICSubstitution.v] then substitutes the inductive
      definitions for the arities context, which is exactly what
      [type_of_constructor] does, along a [subslet] for [inds];
    - [weaken_ctx] of [Typing/PCUICWeakeningTyp.v] moves the result from the
      empty context to [Γ].

    The [subslet] for [inds] is upstream's [PCUICArities.subslet_inds], another
    file not on this branch.  It is reproved here (section 1) in a slightly
    different way: upstream reads the typing of each [tInd] off
    [on_declared_minductive], whereas [type_Ind] gives it directly from the
    declaration, so no inductive-goodness data is needed at all.

    This file has to sit after [Typing/PCUICUnivSubstitutionTyp.v] in the build
    order, which is well after [PCUICValidity.v]; the parent statement is
    assembled elsewhere.

    Nothing here is admitted and this file declares no axiom. *)
```

</details>

## PCUICValidityDecl

[Current source](pcuic/theories/PCUICValidityDecl.v)

<details>
<summary>Original line 3: Validity of constant and inductive types</summary>

```text
(** * Validity for the two declaration-headed rules whose type is an arity.

    [PCUICValidity.v] proves ten of the sixteen cases of validity and parks
    five behind the hypothesis [validity_global].  Those five are the rules
    whose conclusion type is read off a global declaration.  Two of them,
    [type_Const] and [type_Ind], need nothing beyond universe substitution:
    the type they conclude is already known to be a type, in the empty
    context and under the declaration's own universe context, by the
    well-formedness of the global environment.  All that is missing is to
    move it along the instance [u] and into the ambient context [Γ].

    That is why this file sits after [Typing/PCUICUnivSubstitutionTyp.v]
    rather than next to [PCUICValidity.v]: [typing_subst_instance_decl] is
    the whole content of both proofs, and it is not available where
    [PCUICValidity.v] is compiled.  The remaining three rules ([type_Construct],
    [type_Case], [type_Proj]) are not here; their types are built by
    instantiating a telescope, which needs machinery this branch has not
    rebuilt.

    Nothing here is admitted and this file assumes nothing of its own: both
    lemmas are closed outright.  The argument for [validity_Const] is the one
    already spelled out in [PCUICCumulTyping.declared_constant_type_typing],
    which this file cannot import (it comes later in the build) but does
    reproduce. *)
```

</details>

## PCUICIndSpine

[Current source](pcuic/theories/PCUICIndSpine.v)

<details>
<summary>Original line 3: Inversion of typing at an applied inductive</summary>

```text
(** * Inversion of a typing at an applied inductive type.

    Two statements assumed elsewhere in the development are proved here:

    - [ind_spine_inversion], assumed as [hIndSpine] in
      Conversion/PCUICAlgoConvSound.v: the instance of a well typed
      [mkApps (tInd ind u) args] is consistent and each of its arguments is
      well typed.  It is PROVED, from validity and nothing else.

    - [ind_params_subslet], assumed as [hIndParams] in PCUICValidityProj.v:
      when the arguments are exactly the parameters they form, reversed, a
      substitution for the smashed parameter context.  It is proved from
      validity and ONE further hypothesis, [ind_app_arity_spine], stated in
      section 4 and discussed there.

    Both are stated verbatim as their assumption sites state them, so they
    plug straight in.  Upstream both come out of
    [PCUICInductives.isType_mkApps_Ind_inv], which rests on [PCUICSpine.v] and
    [PCUICArities.v]; neither file is in pcuic/_RocqProject.in on this branch.

    ** The four sections

    1. The types an inductive spine can have.  Only [type_Ind], [type_App] and
       [type_Cumul] can conclude at a subject of the form
       [mkApps (tInd ind u) args], and [typing_ind_app_type] reads that off a
       derivation once and for all, into the family [ind_app_type].  This is
       the device of section 2 of Conversion/PCUICTypeShape.v, for a head
       [tInd] instead of a head [tConstruct], and keeping the spine.  Nothing
       is assumed.

    2. [ind_spine_inversion], read off that family.  Validity is what turns
       the typing of a term into a typing of its type; it is parked behind
       [validity_global] on this branch, so it is an explicit argument.

    3. [arity_spine_subslet]: applying [args] to a telescope
       [it_mkProd_or_LetIn Delta B], with as many arguments as [Delta] has
       assumptions, makes [List.rev args] a substitution for
       [smash_context [] Delta].  Upstream this is
       [PCUICSpine.ctx_inst_spine_subst] followed by
       [PCUICSpine.spine_subst_smash]; here it is one induction on the
       telescope.  Nothing about inductives enters and nothing is assumed.
       [arity_spine] is the relation of PCUICValidityCase.v.

    4. [ind_params_subslet], assembled from 1, 3 and the [on_declared_inductive]
       invariants, plus the single hypothesis [ind_app_arity_spine]: that the
       [type_Cumul] steps of section 1 can be pushed out of the spine.  That
       hypothesis is not the residue either: section 4c proves it from
       [telescope_chain_app], which speaks of ONE application step, by
       carrying the [type_Cumul] steps in a conversion chain.  So the residue
       of the whole file is [telescope_chain_app], and it is injectivity of
       [tProd] for the typed conversion, the gap section 3 of
       Conversion/PCUICTypeShape.v parks as [ind_arity_upto_tProd_inv].

       That residue is PROVED, in PCUICInjectivity.v as
       [telescope_chain_app_of_inj], from the injectivity of the TYPE
       CONSTRUCTORS, which is the same gap read at every head at once rather
       than at [tProd] alone (Property 1 of Meven Lennon-Bertrand, FSCD
       2025).  It stays a hypothesis here because that file is downstream.

       The looser shape [arity_spine_chain_app] of section 4b, with an
       arbitrary source term, is REFUTABLE, by PCUICPiInjectivity.v: such a
       source may be a beta redex, and [arity_spine] cannot start at a redex.
       It is kept only as the subject of that refutation and nothing is proved
       from it.  [telescope_chain_app] avoids the refutation by restricting
       the source to a telescope over a RIGID codomain, a sort or an applied
       inductive, which is what the two clients (this file, and
       PCUICConstructSpine.v for a constructor's type) actually supply.

    Nothing is admitted and this file declares no axiom; through typing it
    inherits the branch's usual [guard_checking] axioms. *)
```

</details>

<details>
<summary>Original line 91: Inductive-spine typings arise from [type_Ind], application, and conversion</summary>

```text
(* ========================================================================== *)
(** * 1. The types an inductive spine can have                                *)
(*                                                                            *)
(*  The same device as section 2 of Conversion/PCUICTypeShape.v, for a head    *)
(*  [tInd] instead of a head [tConstruct], and keeping track of the spine.     *)
(*  Only three typing rules can conclude at a subject of the form              *)
(*  [mkApps (tInd ind u) args]: [type_Ind] (with [args = []]), [type_App]      *)
(*  (peeling the last argument off the spine) and [type_Cumul].                *)
(* ========================================================================== *)

(** The syntax needed to case on such a derivation. *)
```

</details>

<details>
<summary>Original line 207: Apply validity to the scrutinee type, then invert the resulting typing of the inductive application to recover i…</summary>

```text
(** [ind_spine_inversion] of Conversion/PCUICAlgoConvSound.v, verbatim (the
    definition there is exactly this [forall], so this plugs straight into
    [hIndSpine] as [ind_spine_inversion gv]).

    The only thing it needs beyond section 1 is validity, to turn the typing
    of [w] into a typing of its type; validity is parked behind
    [validity_global] on this branch, so it is taken as an argument here
    rather than assumed. *)
```

</details>

<details>
<summary>Original line 229: Build a substitution for a smashed telescope from its arity spine, proceeding from the outermost binder</summary>

```text
(* ========================================================================== *)
(** * 3. From a spine over a telescope to a substitution for its smashing     *)
(*                                                                            *)
(*  Upstream this is [PCUICSpine.ctx_inst_spine_subst] followed by             *)
(*  [PCUICSpine.spine_subst_smash].  Neither the intermediate [spine_subst]    *)
(*  nor the [context_subst] it carries is needed for the statement wanted      *)
(*  here, so the two are collapsed into a single induction on the telescope,   *)
(*  from the OUTERMOST binder in (the last entry of the context list).  The    *)
(*  three steps are:                                                          *)
(*                                                                            *)
(*    a definition, [smash_context_app_def]: the binder disappears from the    *)
(*    smashing, and the spine steps over it by [arity_spine_def] (zeta);       *)
(*                                                                            *)
(*    an assumption, [smash_context_app_ass]: the binder survives as the       *)
(*    outermost entry of the smashing, and [arity_spine_ass] supplies exactly  *)
(*    the typing of the argument that [subslet] wants there;                   *)
(*                                                                            *)
(*    the empty telescope, where the length premise forces the spine to be     *)
(*    exhausted as well.                                                       *)
(*                                                                            *)
(*  [arity_spine] is the relation of PCUICValidityCase.v.                      *)
(* ========================================================================== *)
```

</details>

<details>
<summary>Original line 303: Turn an inductive application&#x27;s typing spine into the declaration&#x27;s arity spine</summary>

```text
(* ========================================================================== *)
(** * 4. [ind_params_subslet]                                                 *)
(* ========================================================================== *)

(** What is NOT proved here, and the only thing that is not.

    Section 1 turns the typing of an inductive application into the family
    [ind_app_type]: a base [type_Ind], a [type_App] step per argument, and
    [type_Cumul] steps interleaved anywhere.  Section 3 consumes an
    [arity_spine], which is the same data with the [type_Cumul] steps GONE:
    each argument is typed at the domain the declaration prescribes, and the
    only conversion left is the zeta step of [arity_spine_def], which is what
    a let-in of the telescope needs.

    Moving from the first to the second is exactly the inversion of the
    [type_Cumul] steps, upstream's [typing_spine] inversion
    ([PCUICSpine.typing_spine_strengthen], and the [ws_cumul_pb_Prod_r_inv]
    it calls): a conversion out of a telescope over a sort into a [tProd]
    must expose the same binder, up to conversion on its domain.  That is
    injectivity of [tProd] for the typed conversion, the same gap section 3
    of Conversion/PCUICTypeShape.v parks as [ind_arity_upto_tProd_inv];
    upstream reaches it through confluence of the untyped reduction, and none
    of the files that establish it survives on this branch.

    It is taken as a hypothesis here, as [ind_app_arity_spine], and section 4b
    reduces it further, to one application step.  Note that it says nothing
    about parameters, lengths or smashed contexts: those are section 3 and the
    assembly below.  It also does not mention the type the spine ends at,
    since no use of it does. *)
```

</details>

<details>
<summary>Original line 338: Refuted interface, retained for [PCUICPiInjectivity.arity_spine_chain_app_absurd]</summary>

```text
(* ========================================================================== *)
(** * 4b. What that hypothesis reduces to                                     *)
(*                                                                            *)
(*  [ind_app_arity_spine] is not left as the residue: all of it except one     *)
(*  local statement about the conversion relation is proved below.  The        *)
(*  invariant that carries the [type_Cumul] steps of section 1 is the same     *)
(*  device as [ind_arity_upto] in Conversion/PCUICTypeShape.v: not a syntactic *)
(*  shape, which [cumul_beta] read backwards would destroy, but that shape up  *)
(*  to the conversion chains [Chain] of Conversion/PCUICSortRelevance.v, which *)
(*  compose at unrelated type indices, exactly as [iat_cumul] needs.           *)
(* ========================================================================== *)

(** REFUTED.  DO NOT ASSUME THIS AGAIN, AND DO NOT PROVE ANYTHING FROM IT.

    [PCUICPiInjectivity.arity_spine_chain_app_absurd] refutes it outright, for
    every global environment and with no hypothesis at all: the source [T0] is
    universally quantified, so it may be a BETA REDEX whose contractum is the
    product, and [arity_spine] cannot start at a redex, none of its three
    constructors having an application as its subject, while a one-step
    conversion chain reaches the product by [cumul_beta].

    It is kept only because that refutation has to name something.  What this
    file assumes instead is [telescope_chain_app] of section 4c, whose source
    is a telescope over a RIGID codomain and so is never a redex. *)
```

</details>

<details>
<summary>Original line 369: Rigid codomains are sorts or applied inductives</summary>

```text
(* ========================================================================== *)
(** * 4c. The repaired hypothesis: one application step down a telescope      *)
(*                                                                            *)
(*  The source of the chain is not an arbitrary term but the type the spine    *)
(*  has ARRIVED at, and every spine in this development starts at a telescope  *)
(*  whose codomain is one of exactly two shapes: the sort a declared           *)
(*  inductive's arity ends at (this file), and the applied inductive a         *)
(*  constructor's type ends at (PCUICConstructSpine.v).  Both are stable       *)
(*  under the substitutions the spine performs, so the shape is an invariant   *)
(*  of the induction rather than an accident of its base case, and neither is  *)
(*  an application whose head is a [tLambda], which is what the refutation of  *)
(*  section 4b exploits.                                                       *)
(*                                                                            *)
(*  So the two clients share ONE hypothesis, parameterised by that codomain.   *)
(*  Its conclusion does not have to preserve the shape: [arity_spine_rigid]    *)
(*  below recovers it from the spine itself, at every step.                    *)
(* ========================================================================== *)

(** The codomains a telescope may have here: a sort, or an applied inductive.
    Both are rigid in the sense that matters, namely that a telescope over one
    of them is a [tProd], a [tLetIn], a [tInd] or an application headed by a
    [tInd], and never a redex. *)
```

</details>

<details>
<summary>Original line 400: Apply an argument directly to a rigid telescope that is chain-related to a product, preserving a chain to the ap…</summary>

```text
(** The one thing missing, in one application step: a type reached by the
    spine so far is chain-connected to the product [type_App] used, and the
    argument has to be applicable to that type directly, landing chain-
    connected to where [type_App] lands.  For a [tProd] on the nose this is
    [arity_spine_ass] and an empty chain; for a [tLetIn] it is
    [arity_spine_def] (zeta) followed by the same; in general it is
    injectivity of [tProd] for the typed conversion, which is what upstream
    gets from confluence of the untyped reduction
    ([PCUICSpine.typing_spine_strengthen] and [ws_cumul_pb_Prod_r_inv]) and
    what section 3 of Conversion/PCUICTypeShape.v parks as
    [ind_arity_upto_tProd_inv].  It mentions no constructor, no declaration,
    and no spine of length more than one; the codomain is the only thing it
    knows about the inductives at all.

    Its two degenerate instances, [Δ] empty at either codomain, are the two
    no-confusion facts "a sort does not chain-convert to a product" and "an
    applied inductive does not chain-convert to a product"; its one-binder
    instances are injectivity of [tProd] on both components, at either
    codomain.  Sections 4 and 4b of PCUICPiInjectivity.v check all of that, so
    that the restriction is known not to be a sideways trade, and
    [telescope_source_not_beta_redex] there checks that the refutation of
    [arity_spine_chain_app] does not reach this statement. *)
(** The codomain premise is a DISJUNCTION, because the fixpoint client of
    section 16 of PCUICInjectivity.v walks a telescope whose conclusion it
    knows nothing about: what it knows instead is that the walk stops strictly
    inside the telescope, the recursive argument being one of its assumptions.
    Only the base case of the walk, where the telescope is exhausted, looks at
    the codomain at all, and there the second disjunct is impossible. *)
```

</details>

<details>
<summary>Original line 703: Isolate the sorting of the scrutinee&#x27;s type needed by parameter-spine inversion</summary>

```text
(** [hIndParams] of PCUICValidityProj.v, verbatim (so this plugs straight in
    as [ind_params_subslet gv hsp]).  Upstream calls it
    [PCUICInductives.isType_mkApps_Ind_inv], phrased there over [isType] of
    the inductive application rather than over a typing at it.

    Beyond the hypothesis just described, the only thing used is validity,
    to get from the typing of [c] to a typing of its type; it is parked
    behind [validity_global] on this branch, so it is an argument here. *)
(** Everything [validity_global] is used for below, and no more: the type of
    the subject has a sort.  It is separated out because the packaging matters
    for circularity.  [validity_global] is what PCUICValidityFull.v is PROVING
    when it reaches the [type_Proj] case, so a proof of [IndParamsStatement]
    that asks for validity outright cannot be used there.  This one asks only
    for the sort of [c]'s type, and [c] is a STRICT SUBTERM of the [tProj]
    whose case needs it, so an induction proving validity has it from its own
    induction hypothesis.  The circularity is in the packaging, not in the
    argument. *)
```

</details>

## PCUICValidityProj

[Current source](pcuic/theories/PCUICValidityProj.v)

<details>
<summary>Original line 3: Validity of instantiated projection types</summary>

```text
(** * Validity at [type_Proj].

    [PCUICValidity.v] parks five of the sixteen typing rules behind
    [validity_global], the rules whose conclusion type is read off a global
    declaration.  This file closes one of them, [type_Proj]:

      [isType Σ Γ (subst0 (c :: List.rev args) pdecl.(proj_type)@[u])]

    from the premises of the rule.  Upstream gets it from [PCUICInductives.v]
    ([declared_projection_type], [isType_mkApps_Ind_inv],
    [projection_subslet]), a file this branch does not have and whose
    dependencies ([PCUICArities.v], [PCUICSpine.v]) do not compile here.

    ** What is proved and what is assumed

    The argument has three layers, and only the innermost one needs the
    machinery this branch lost.

    1. The stored [pdecl.(proj_type)] is a type in the ABSTRACT instance, in
       the context [projection_context_gen] of the smashed parameters extended
       by the record value.  This is exactly the content of the [on_projections]
       / [on_proj_type] invariant of a record declaration, and reaching it from
       that invariant is the long induction [PCUICInductives.declared_projections],
       which rests on the spine machinery.  It is assumed here, verbatim in
       upstream's shape, as [hProjType].

    2. The arguments of the record type are, reversed, a substitution for the
       smashed parameter context at the instance [u], and [u] is consistent.
       This is upstream's [isType_mkApps_Ind_inv], the inversion of a typing at
       an applied inductive type, which goes through the arity spine of the
       inductive's type.  It is assumed here as [hIndParams], and it mentions
       no projection: it is a statement about an arbitrary inductive.  Note
       that upstream's version takes [isType Σ Γ (mkApps (tInd ind u) args)] as
       a premise, which at the [type_Proj] case of validity is supplied by
       validity's own induction hypothesis on [c]; since the statement below
       takes only the typing of [c], the assumption is phrased over that typing
       instead.

       Upstream's [projection_subslet], which extends that parameter
       substitution by the scrutinee into a substitution for the whole
       projection context, is NOT assumed: it is proved here under the same
       name, from the observation that a smashed context has no let-in, so its
       [to_extended_list] is the reversed sequence of de Bruijn indices and
       substituting [List.rev args] into it returns [args].  This is the only
       place the premise [#|args| = ind_npars mdecl] of [type_Proj] is used.

    3. Everything that turns 1 and 2 into the conclusion: instantiating the
       universes of the declaration, transporting the context along that
       instantiation, weakening to [Γ], and substituting.  That layer is
       PROVED here, from [typing_subst_instance_decl], [weaken_ctx] and
       [isType_subst].

    So the residue is the two [Context] hypotheses [hProjType] and
    [hIndParams].  Nothing is admitted and this file declares no axiom; through
    weakening and substitution it inherits the usual [guard_checking]
    axioms. *)
```

</details>

<details>
<summary>Original line 168: Sorting of a stored projection type under the smashed parameters and record binder</summary>

```text
(** ** The two assumed ingredients.

    Both are statements of [PCUICInductives.v], which is not in this build. *)

(** [PCUICInductives.declared_projection_type].  The stored projection type is
    a type in the abstract instance, in the context of the smashed parameters
    extended by the record value.  Upstream proves it by
    [declared_projections], an [Alli] induction over [ind_projs] that rebuilds
    the argument context of the single constructor one projection at a time;
    every step there goes through [PCUICSpine.v].

    It is not a gap: PCUICProjTypeValid.v PROVES it, unconditionally, as
    [projection_type_valid].  It cannot be discharged here, since that file
    reuses [projection_context_gen] and so has to sit after this one;
    PCUICValidityFull.v applies [projection_type_valid] directly. *)
(** [DISCHARGED].  PROVED as [projection_type_valid] of
    PCUICProjTypeValid.v, which cannot be imported here.  Named so that
    PCUICValidityFull.v takes the same statement rather than restate it; it
    stays in this file because it is phrased over [projection_context_gen]
    just above.  Consumed by PCUICValidityProj (hProjType) and
    PCUICValidityFull (hProjType). *)
```

</details>

<details>
<summary>Original line 209: Inductive-spine inversion supplies instance consistency and a substitution for the smashed parameter context</summary>

```text
(** [PCUICInductives.isType_mkApps_Ind_inv], the inversion of a typing at an
    applied inductive type, in the one form this proof uses: the instance is
    consistent, and when the arguments are exactly the parameters they form,
    reversed, a substitution for the smashed parameter context.  Upstream
    reaches it through the arity spine of the inductive's type, hence
    [PCUICArities.v] and [PCUICSpine.v].  Note that upstream's version takes
    [isType Σ Γ (mkApps (tInd ind u) args)] as a premise, which at the
    [type_Proj] case of validity is supplied by validity's own induction
    hypothesis on the scrutinee; since the statement below takes only the
    typing of the scrutinee, the assumption is phrased over that typing
    instead.

    Nothing about projections is assumed here.  The step from this parameter
    substitution to a substitution for the whole [projection_context], which is
    where the record value and [#|args| = ind_npars mdecl] come in, is
    [projection_subslet] below, and it is proved. *)
```

</details>

## PCUICProjTypeValid

[Current source](pcuic/theories/PCUICProjTypeValid.v)

<details>
<summary>Original line 3: Sort stored projection types under the abstract record binder</summary>

```text
(** * The stored type of a projection is a type.

    [PCUICValidityProj.v] reduces validity at [type_Proj] to two facts and
    proves everything above them.  This file closes the first of the two,
    [hProjType], which is upstream's [PCUICInductives.declared_projection_type]:

      [isType (Σ.1, ind_universes mdecl)
              (projection_context_gen p.(proj_ind) mdecl idecl) pdecl.(proj_type)]

    Upstream proves it by [PCUICInductives.declared_projections], a strong
    induction on the projection index that rebuilds the argument context of the
    record's single constructor one projection at a time.  That file, and the
    files it rests on ([PCUICSpine.v], [PCUICArities.v], [PCUICContexts.v]),
    are not in this branch's build: they belong to the untyped conversion
    stack this branch replaces.  Everything they contribute that this argument
    actually needs is reproved here, from the typed system:

    - sections 1 and 2, the syntax of [smash_context] and [extended_subst],
      and the well formedness of a smashed context;
    - section 3, the [subslet] for [extended_subst] and the [spine_subst] that
      exhibits a smashed context as an instance of the context it smashes;
    - section 4, what the abstract instance of the declaration gives;
    - section 5, the context the stored type lives in;
    - sections 6 to 9, the argument context, the syntax of the stored shape,
      and the induction itself.

    ** What it rests on

    Nothing beyond the branch, in the end.  The argument needs two facts about
    the ABSTRACT INSTANCE of a declaration, that it is a consistent instance of
    the declaration's own universe context and that it acts as the identity on
    anything typed there.  Both are upstream lemmas of the [SubstIdentity]
    section of [Conversion/PCUICUnivSubstitutionConv.v], which this branch
    trimmed just short of them; PCUICAbstractInstance.v repeats that section
    and PROVES both, so [projection_type_valid] below is unconditional.

    Nothing is admitted and this file declares no axiom; through typing it
    inherits the branch's usual [guard_checking] axioms. *)
```

</details>

<details>
<summary>Original line 670: The projection context consists of smashed parameters and a record binder at the abstract instance</summary>

```text
(* ========================================================================== *)
(** * 5. The context a projection type is stored in is well formed            *)
(*                                                                            *)
(*  [projection_context_gen] of PCUICValidityProj.v: the smashed parameters,  *)
(*  extended by a value of the record type at the abstract instance.  Only the*)
(*  second entry has content, and it is [type_Ind] followed by the spine of   *)
(*  the parameters, which [spine_subst_smash_inv] of section 3 supplies.      *)
(* ========================================================================== *)
```

</details>

<details>
<summary>Original line 999: At each projection index, retain both sorting of the stored type and its identification with the corresponding s…</summary>

```text
(** What the induction proves at one projection index: the stored type is a
    type, and it comes from a specific smashed constructor argument, in the
    two interchangeable shapes of section 7. *)
```

</details>

## PCUICValidityFull

[Current source](pcuic/theories/PCUICValidityFull.v)

<details>
<summary>Original line 2: Assemble validity from the global-head cases and [validity_mod]</summary>

```text
(** * Validity, in full: assembling the five global-head cases.

    PCUICValidity.v proves ten of the sixteen cases of [typing_ind_env]
    outright and parks the other five, exactly the rules whose conclusion type
    is read off a global declaration, behind the single statement
    [validity_global].  This file discharges [validity_global] from the five
    cases proved separately, and so turns [validity_mod] into validity proper.

    The induction is the one [no_global_head_no_decls] already uses: on the
    typing derivation, with [head_global t] as a side condition, so that every
    rule with a non-global head former is refuted by [discriminate] and only
    the five, plus [type_Cumul], survive.  [type_Cumul] does not recurse: its
    conclusion type is typed at a sort by its own premise. *)
```

</details>

<details>
<summary>Original line 34: Use the declaration and case-spine validity lemmas</summary>

```text
(** The five cases, each stated exactly as the corresponding typing rule
    concludes.  They are proved in PCUICValidityDecl.v, PCUICValidityCtor.v,
    PCUICValidityProj.v and PCUICValidityCase.v. *)

(* [type_Const] and [type_Ind] are PROVED in PCUICValidityDecl.v, and
   [type_Construct] in PCUICValidityCtor.v, so none of the three is a
   hypothesis here. *)

(** [type_Case] is reduced in PCUICValidityCase.v to one fact, the passage
    from the rule's [ctx_inst] premise to a [spine_subst] for the case
    predicate context, and that fact is PROVED, as
    [PCUICCasePredicate.case_predicate_spine_subst].  So it is applied here
    rather than assumed.

    [type_Proj] is reduced in PCUICValidityProj.v to two facts.  One of them,
    [ProjTypeStatement], is PROVED as [PCUICProjTypeValid.projection_type_valid]
    and is likewise applied.  The other travels on.

    There is no [hIndParams] hypothesis: [type_Proj] carries the typing of its
    conclusion type, so its case below is [has_sort_isType] and the induction
    needs nothing threaded through it.  [IndParamsStatement], and so
    [telescope_chain_app_env], is not validity's residue. *)
```

</details>

<details>
<summary>Original line 63: Case validity from the predicate-spine substitution.</summary>

```text
(* type_Case, PROVED *)
```

</details>

<details>
<summary>Original line 152: Constructing a new projection typing still requires sorting its result type</summary>

```text
(* ========================================================================== *)
(** * What is left, and where                                                 *)
(*                                                                            *)
(*  Validity is a THEOREM above, so nothing in the development takes it as a   *)
(*  hypothesis any more.  What a client can still need is the PROJECTION case  *)
(*  on its own: [type_Proj] carries the typing of its conclusion type, so a    *)
(*  file that BUILDS a projection typing rather than transporting one has to   *)
(*  produce that typing.  [ValidityProjStatement] is exactly that, and it is    *)
(*  PROVED, as [PCUICRecordEta.validity_proj_of_telescopes], from the two       *)
(*  telescope facts (O10) already assumes, so nothing in the development        *)
(*  assumes it.  The two bridges below are a SECOND route to it, through the    *)
(*  parameter subslet [IndParamsStatement] and in turn the one application      *)
(*  step down a telescope over a rigid codomain, [telescope_chain_app]; they    *)
(*  are kept because they show how the statement relates to validity's own      *)
(*  residue, not because anyone needs them.                                     *)
(* ========================================================================== *)
```

</details>

## PCUICPiInjectivity

[Current source](pcuic/theories/PCUICPiInjectivity.v)

<details>
<summary>Original line 2: Product-conversion inversion and the limits of syntactic chain invariants</summary>

```text
(** * Injectivity of [tProd] for the typed conversion: a refutation, a repair,
      and an inversion.

    Two named open facts of this branch,
    [PCUICIndSpine.arity_spine_chain_app] and
    [Conversion/PCUICTypeShape.ind_arity_upto_tProd_inv], look like the same
    statement in two disguises.  They are not: the first of them is false.

    - [PCUICIndSpine.arity_spine_chain_app] is FALSE.  Section 2 refutes it
      outright, for EVERY global environment and with no hypothesis at all
      ([arity_spine_chain_app_absurd]).  Its source term [T0] is universally
      quantified, so it may be a beta redex whose contractum is the product;
      [arity_spine] cannot start at a redex, since none of its three
      constructors has an application as its subject, while a one-step
      conversion chain reaches the product by [cumul_beta].  Section 4 of
      Conversion/PCUICSortRelevance.v already built exactly this redex, for a
      sort instead of a product.

    - [Conversion/PCUICTypeShape.ind_arity_upto_tProd_inv] is NOT refutable
      that way, and the difference is the whole point: there the source of the
      chain is constrained to be a telescope over an inductive spine, so it is
      never a redex.  The constraint on the source is the whole difference
      between the two.

    - Section 3 repairs the first.  [arity_chain_app] is
      [arity_spine_chain_app] with [T0] restricted to an ARITY,
      [it_mkProd_or_LetIn Δ (tSort ps)], which is what every use of it in
      PCUICIndSpine.v actually supplies, and [ind_app_arity_spine_from_arity]
      proves [PCUICIndSpine.ind_app_arity_spine] from it, by the same
      three-case induction as PCUICIndSpine.v's with "the spine has arrived at
      an arity" added to the invariant and discharged at the base by
      [ind_arity_eq].  So
      [PCUICIndSpine.ind_params_subslet] rests on a hypothesis that is not
      refutable by the redex above.

      The hypothesis the two clients share is
      [PCUICIndSpine.telescope_chain_app], which is this one with the
      codomain of the telescope left open between the two RIGID shapes that
      occur, a sort (this file, PCUICIndSpine.v) and an applied inductive
      (PCUICConstructSpine.v).  [arity_chain_app_from_telescope] derives
      [arity_chain_app] from it, so everything section 4 establishes about the
      latter holds of the statement actually assumed.

    - Section 4 shows the repair did not trade the difficulty away.  Its
      EMPTY-CHAIN instance is proved outright ([arity_chain_app_refl], and
      [telescope_chain_app_refl] for the shared statement), so what is assumed
      concerns chains of length at least one; and the hypothesis implies both
      halves of what it stands for, that a sort does not chain-convert to a
      product (at an empty telescope) and injectivity of [tProd] on domains
      and codomains (at a one-binder telescope).  The shared statement has the
      same two halves at the other codomain, [telescope_chain_app_ind_not_prod]
      (an applied inductive does not chain-convert to a product either) and
      [telescope_chain_app_ind_tProd_inv].  And the refutation of section 2 is
      run against it and does not go through
      ([telescope_source_not_beta_redex]): a source of the shared statement is
      never a beta redex, since with binders it is not an application and
      without them its function part has a [tInd] under it, not a [tLambda].

    - Sections 5 to 8 are the induction analysis.  [cumulSpec0_tProd_left_inv]
      (section 6) inverts a one-step conversion whose LEFT-hand side is a
      [tProd]: exactly eight of the twenty-nine rules survive, and three of
      the eight ([cumul_PI], [cumul_η_fun], [cumul_η_record]) are refuted by
      three no-confusion facts about what a product may inhabit (section 5).
      [cumulSpec0_tProd_left_inv_sort], next to it, is the same inversion at a
      SORT index, which is what every [cstep] carries: there the two eta rules
      are excluded by the index alone and only [cumul_PI] needs a hypothesis,
      namely [sort_not_irrelevant].  It closes nothing, because [cumul_Cumul]
      leaves the sort index one level down, and the lemma says so;
      each of which section 7 reduces to a statement about a conversion chain
      out of a SORT, by the [prod_typing_chain] analogue of
      [PCUICSortRelevance.sort_typing_chain]; the third of the three is a
      strengthening of [sort_not_irrelevant], not an independent statement.
      What is left is [cumul_Refl] and [cumul_Prod] (which settle the
      question), [cumul_Cumul] and [cumul_Trans] (which only reshuffle, the
      first for free thanks to [Chain] and the second under a size-indexed
      induction) and [cumul_Sym].  Section 8 shows [cumul_Sym] is not
      bookkeeping: the invariant "is syntactically a [tProd]" is FALSE on
      both sides of a single step, and the two orientations imply each other
      through [cumul_Sym], so no choice of direction avoids it.

    - PCUICTelescopeChain.v takes the analysis one step further, on the other
      side: it PROVES [PCUICIndSpine.telescope_chain_app] from three facts
      about the conversion relation alone, [chain_tProd_inj] (injectivity of
      [tProd] along a chain, which is what section 6 inverts one step of),
      [chain_rigid_not_tProd] (sections 5 and 7 at both rigid codomains at
      once) and [letin_sort_inv].  So the telescope, the [arity_spine] and the
      declarations are out of validity's residue, and what is left of it is
      exactly what this file analyses.

    - PCUICInjectivity.v closes that.  It states the injectivity of the TYPE
      CONSTRUCTORS, which is Property 1 of Meven Lennon-Bertrand's "What Does
      It Take to Certify a Conversion Checker?" (FSCD 2025), and proves from
      it [PCUICIndSpine.telescope_chain_app], [chain_tProd_inj] and
      [chain_rigid_not_tProd], so validity's residue is closed and this
      file's subject with it.  The analysis below is what says WHY the
      assumption has to be shaped the way it is: sections 5 to 8 are the
      one-step inversion Property 1 packages, and section 2's beta redex is
      exactly what the [whnf] premises of that statement exclude
      ([beta_redex_not_whnf] there).  Section 8's observation that the
      invariant "is syntactically a [tProd]" is false on both sides of a
      single step is why the assumption is stated over weak head NORMAL forms
      rather than over the subjects.

    Nothing is admitted and this file declares no axiom.  Everything not
    proved is an explicit [Definition] of a statement, used as a hypothesis
    where it is needed. *)
```

</details>

<details>
<summary>Original line 176: A well-typed beta redex with a closed product body converts to that product at a sort</summary>

```text
(** The device of the whole file: a well typed beta redex whose contractum is
    a product.  The lambda's body is the closed product above, so it does not
    mention the bound variable and the substitution does nothing.  This is
    section 4 of Conversion/PCUICSortRelevance.v with a product in place of the
    sort, and it says that the LEFT-hand side of a one-step conversion into a
    [tProd] need not be a [tProd], nor have any head former in particular. *)
(** The index of the step is a SORT, which is what [cstep] of
    Conversion/PCUICSortRelevance.v asks for: [cumul_beta] concludes at
    [B {0 := a}], and the [B] supplied here is a sort. *)
```

</details>

<details>
<summary>Original line 245: Restrict application transport to a telescope over a sort, the shape reached from a declared inductive arity</summary>

```text
(* ========================================================================== *)
(** * 3. The repair: the same hypothesis, with the source restricted           *)
(*                                                                            *)
(*  Every use of [arity_spine_chain_app] in PCUICIndSpine.v applies it to a    *)
(*  [T0] that the spine has already arrived at, starting from the ARITY of a   *)
(*  declared inductive, [it_mkProd_or_LetIn (params ,,, indices) (tSort _)].   *)
(*  Restricting [T0] to that shape and asking the conclusion to preserve it is *)
(*  exactly what the induction needs, and it is not refutable by section 2,    *)
(*  since a telescope over a sort is never an application.                     *)
(*                                                                            *)
(*  PCUICIndSpine.v assumes [PCUICIndSpine.telescope_chain_app], the same      *)
(*  restriction with the codomain of the telescope left open between the two   *)
(*  RIGID shapes that occur, a sort here and an applied inductive in           *)
(*  PCUICConstructSpine.v, so that the two clients share one hypothesis.       *)
(*  [arity_chain_app] below is its sort reading, in the shape-preserving form, *)
(*  and [arity_chain_app_from_telescope] derives it, which is what carries     *)
(*  section 4's analysis over to the statement actually assumed.               *)
(* ========================================================================== *)
```

</details>

<details>
<summary>Original line 277: Specialize [telescope_chain_app] to a sort codomain, then recover the result shape from [arity_spine_sort].</summary>

```text
(** The shared hypothesis implies this one: instantiate its codomain at the
    sort, and read the shape of the type the spine lands at back off the spine
    itself, which is [PCUICIndSpine.arity_spine_sort].  So nothing section 4
    says about [arity_chain_app] is lost by assuming
    [PCUICIndSpine.telescope_chain_app] instead. *)
```

</details>

<details>
<summary>Original line 427: Analyze the shared telescope statement at both rigid codomains</summary>

```text
(* ========================================================================== *)
(** * 4b. The same, for the statement the two clients share                   *)
(*                                                                            *)
(*  [PCUICIndSpine.telescope_chain_app] is [arity_chain_app] with the          *)
(*  codomain of the telescope left open between the two rigid shapes, so       *)
(*  everything section 4 says of the latter holds of it through               *)
(*  [arity_chain_app_from_telescope].  Two things have to be checked of the    *)
(*  shared statement itself: that its empty-chain instance is proved rather    *)
(*  than assumed (so that what is assumed concerns chains of length at least   *)
(*  one, at EITHER codomain), and what its new instances contain.  There is    *)
(*  exactly one new instance, the empty telescope at an applied inductive, and *)
(*  it is a no-confusion fact of the same weight as the one at a sort: an      *)
(*  applied inductive does not chain-convert to a product.                     *)
(*                                                                            *)
(*  The beta-redex refutation of section 2 does not reach the shared statement *)
(*  either: its source [it_mkProd_or_LetIn Δ C] is a [tProd] or a [tLetIn]     *)
(*  when [Δ] is not empty, and otherwise a sort or an application whose HEAD   *)
(*  is a [tInd], and [cumul_beta] needs a head [tLambda].                      *)
(* ========================================================================== *)
```

</details>

<details>
<summary>Original line 522: A one-binder telescope at an inductive codomain exposes product injectivity on both components, preserving the c…</summary>

```text
(** The one-binder telescope at an applied inductive: injectivity of [tProd] on
    both components again, in the form PCUICConstructSpine.v needs it, where
    what survives instantiation is the constructor's own conclusion rather
    than a sort.  With [telescope_chain_app_ind_not_prod] this is the whole of
    what the inductive codomain adds to section 4's analysis. *)
```

</details>

<details>
<summary>Original line 544: The beta-redex counterexample cannot instantiate this source: a rigid telescope is a binder or has an inductive …</summary>

```text
(** Section 2's refutation, run against the shared statement, and it does not
    go through.  The counterexample there feeds the chain a BETA REDEX,
    [tApp (tLambda na A t) a], which is what [cumul_beta] needs on its left.
    A source of [telescope_chain_app] that is an application at all has a
    [tInd] under its function part, never a [tLambda]; and with a non-empty
    telescope it is not an application in the first place.  So no instance of
    the shared statement is refutable that way. *)
```

</details>

<details>
<summary>Original line 567: No-confusion premises exclude proof irrelevance and the two eta rules when inverting product conversion</summary>

```text
(* ========================================================================== *)
(** * 5. What a product may inhabit: three no-confusion statements            *)
(*                                                                            *)
(*  These are the three premises that exclude [cumul_PI], [cumul_η_fun] and    *)
(*  [cumul_η_record] from the inversion of section 6.  All three say the same  *)
(*  thing in three shapes: the type of a product is a sort.  Section 7         *)
(*  reduces each of them to a statement about conversion CHAINS out of a sort, *)
(*  which is the vocabulary of sections 7 and 8 of                            *)
(*  Conversion/PCUICSortRelevance.v.                                          *)
(* ========================================================================== *)
```

</details>

<details>
<summary>Original line 590: Invert conversion with a product on the left</summary>

```text
(* ========================================================================== *)
(** * 6. One conversion step OUT OF a product                                 *)
(*                                                                            *)
(*  The analogue, for a [tProd] left-hand side, of [cumulSpec0_sorts_inv]      *)
(*  (section 3 of Conversion/PCUICSortRelevance.v).  Of the twenty-nine rules  *)
(*  of [cumulSpec0], twenty-one are excluded by the shape of their left-hand   *)
(*  side alone, with no metatheory: the eleven congruence and universe rules   *)
(*  other than [cumul_Prod] ([cumul_Ind], [cumul_Construct], [cumul_Sort],     *)
(*  [cumul_Const], [cumul_App], [cumul_Lambda], [cumul_LetIn], [cumul_Case],   *)
(*  [cumul_Proj], [cumul_Fix], [cumul_CoFix]) and the ten reduction rules.     *)
(*  Three more, [cumul_PI], [cumul_η_fun] and [cumul_η_record], have an        *)
(*  unconstrained left-hand side and are excluded by the three hypotheses of   *)
(*  section 5.  What survives is [cumul_Refl] and [cumul_Prod] (which settle   *)
(*  the question), [cumul_Trans] and [cumul_Cumul] (which only reshuffle) and  *)
(*  [cumul_Sym].                                                               *)
(* ========================================================================== *)
```

</details>

<details>
<summary>Original line 660: At a sort index, outermost function and record eta rules are excluded by their conclusion types</summary>

```text
(** The same inversion at a SORT index, which is what every [cstep] of
    Conversion/PCUICSortRelevance.v carries and therefore what every step of
    every [Chain] in this development is.  TWO of the three hypotheses of
    section 5 disappear, and not by being proved: [cumul_η_fun] concludes at a
    [tProd] index and [cumul_η_record] at an applied inductive, so at a sort
    index neither rule can fire at all.  The first clash [depelim] sees by
    itself; the second takes one syntactic step, since [mkApps] is not a
    constructor application.  Nothing has to be said about what a product may
    INHABIT in order to exclude either, which is what [tProd_not_at_prod] and
    [tProd_not_at_ind] were for.  [cumul_PI] survives, and what it then asks
    for is [sort_not_irrelevant] at the step's own index, an already named
    statement (section 2 of Conversion/PCUICSortRelevance.v) rather than a new
    one about products.

    What this does NOT do is confine an INDUCTION to sort indices, and that is
    why it does not close anything.  The [cumul_Cumul] case hands back a
    sub-derivation at an arbitrary index [A0], tied to the sort only by a
    further conversion, so one level down the index is merely CHAIN-CONNECTED
    to a sort and both eta rules are back.  That is exactly why section 7
    states its three no-confusion facts over chains out of a sort rather than
    over sorts, and why the sort index buys nothing there.  The gain is
    confined to the outermost step. *)
```

</details>

<details>
<summary>Original line 716: Collect a product&#x27;s typing conversions into a chain starting at its declared sort</summary>

```text
(* ========================================================================== *)
(** * 7. The three no-confusion facts, reduced to chains out of a sort        *)
(*                                                                            *)
(*  [prod_typing_chain] is [PCUICSortRelevance.sort_typing_chain] for a        *)
(*  product subject: the same three-line induction over the typing derivation, *)
(*  where [type_Prod] is the base case and [type_Cumul] is one [chain_snoc].   *)
(*  With it, each of the three hypotheses of section 5 becomes a statement     *)
(*  about a conversion chain whose SOURCE is a sort, which is exactly the      *)
(*  no-confusion layer section 8 of Conversion/PCUICSortRelevance.v names, and *)
(*  the third of them is a strengthening of [sort_not_irrelevant] itself, not  *)
(*  an independent statement: [sort_not_irrelevant_of_chain] derives it.      *)
(* ========================================================================== *)
```

</details>

<details>
<summary>Original line 786: Syntactic product shape is not preserved along conversion: beta gives a non-product convertible to a product, an…</summary>

```text
(* ========================================================================== *)
(** * 8. Where the induction breaks                                           *)
(*                                                                            *)
(*  Section 6 leaves five rules.  [cumul_Refl] and [cumul_Prod] settle the     *)
(*  question outright; [cumul_Cumul] only changes the type index, and the      *)
(*  [Chain] of Conversion/PCUICSortRelevance.v was introduced precisely so     *)
(*  that this is free; [cumul_Trans] splits into two sub-derivations at the    *)
(*  same index, both smaller, so a size-indexed induction                      *)
(*  (PCUICCumulSize.v) handles it as long as the invariant is preserved.       *)
(*                                                                            *)
(*  That leaves [cumul_Sym], and the two theorems below say it is not a        *)
(*  bookkeeping problem: the invariant "is syntactically a [tProd]" is FALSE   *)
(*  on both sides of a single conversion step.                                 *)
(*                                                                            *)
(*  - [step_into_tProd_absurd]: the left-hand side of a step INTO a product    *)
(*    need not be a product.  The witness is the beta redex of section 2, at   *)
(*    [Conv].                                                                  *)
(*  - [step_out_of_tProd_absurd]: nor need the right-hand side of a step OUT   *)
(*    OF a product be one.  The witness is the same redex, reached backwards   *)
(*    through [cumul_Sym].                                                     *)
(*                                                                            *)
(*  So no orientation of the statement escapes: [cumulSpec0] is symmetric at   *)
(*  [Conv] by [cumul_Sym], and every reduction rule read backwards through it  *)
(*  puts a redex where a product was.  The invariant that could work is not    *)
(*  "is a [tProd]" but "weak-head reduces to a [tProd]", which is stable under *)
(*  the reduction rules in both directions.  Carrying THAT through             *)
(*  [cumul_App], [cumul_Case] and [cumul_Proj] needs the same statement for    *)
(*  every other head former at the same time, since the head of an eliminator  *)
(*  is decided by its scrutinee: that simultaneous statement is the branch's   *)
(*  (O8), and it is what upstream obtains from confluence of the untyped       *)
(*  reduction and logrel-mltt from its logical relation.  This is the same     *)
(*  conclusion section 8 of Conversion/PCUICSortRelevance.v reaches for sorts. *)
(* ========================================================================== *)
```

</details>

## PCUICUnivInstanceCongr

[Current source](pcuic/theories/Typing/PCUICUnivInstanceCongr.v)

<details>
<summary>Original line 2: Equal universe instances give convertible instances of a typed term</summary>

```text
(** * The typed universe-instance congruence.

    If two universe instances are equal, substituting one or the other into a
    well typed term gives two convertible terms:

      [(Σ.1, univs) ;;; Γ@[u] ⊢ t@[u] ≤s[Conv] t@[u'] : A@[u]]

    whenever [Σ ;;; Γ |- t : A] and [cmp_universe_instance (eq_universe _) u u'].

    This is what [cumul_Const]'s right half needs in [PCUICCumulTyping.v], and
    it is the reason [type_Prim] had to go: [cumulSpec0] has no [cumul_Prim],
    so a primitive array, whose universe [subst_instance] does move, had no
    congruence to appeal to.  With that rule commented out every typing rule
    has its counterpart in [cumulSpec0] and this is an ordinary induction.

    ** The one structural difficulty

    A congruence relates [t@[u]] to [t@[u']] IN THE CONTEXT [Γ@[u]].  Several
    rules of [cumulSpec0] ([cumul_Fix], [cumul_CoFix], and the branch premises
    of [cumul_Case]) carry typing premises for the RIGHT-hand side, which is
    [u']-substituted, and those premises must hold in the LEFT context
    [Γ@[u]].  [typing_subst_instance] gives them in [Γ@[u']] instead.

    The bridge is context conversion: [Γ@[u]] and [Γ@[u']] are convertible
    contexts, by this very congruence applied to each declaration's type, and
    [context_cumulativity_typing] then moves a typing from one to the other.
    That is not circular: the declarations of [Γ] come from the [wf_local]
    premise, so their congruences are induction hypotheses, available as the
    [Ptyping] component of [All_local_env (lift_typing1 TP) Γ].
    [ctx_conv_ui] below is that construction. *)
```

</details>

<details>
<summary>Original line 102: Validity supplies the codomain sorts carried by [cumul_Lambda] and [cumul_LetIn] but absent from their typing rules</summary>

```text
(** VALIDITY, and the only thing it is used for: the two cases whose
    [cumulSpec0] counterpart is sort-pinned where the typing rule is not.
    [cumul_Lambda] and [cumul_LetIn] carry the sort of the codomain, which
    [type_Lambda] and [type_LetIn] do not, so this file has to supply it and
    only validity can.  The trade is that [PCUICCumulTyping.cumulSpec0_typing]
    does not need validity at those two cases, and needs it at [cumul_Const]
    instead, through this file.

    It costs no hypothesis: validity is a THEOREM,
    [PCUICValidityFull.validity_global_of], since [type_Proj] carries the
    typing of its conclusion type.  That matters here rather than elsewhere
    because [typing_univ_instance_congr_decl] below instantiates this section
    at a DECLARATION's own universes rather than at the ambient ones, and an
    ASSUMED validity at one universe context says nothing about validity at
    another. *)
```

</details>

<details>
<summary>Original line 307: Relate the two instantiated contexts declaration by declaration</summary>

```text
(* ------------------------------------------------------------------------ *)
(** ** The two substituted contexts are convertible                          *)
(*                                                                           *)
(*  See the header: several rules carry typing premises for the [u']-side in  *)
(*  the [u]-context, and this is the bridge.  The induction is over the       *)
(*  [wf_local] premise, so each declaration's congruence is an induction      *)
(*  hypothesis of the main induction, not a circular appeal to it.            *)
(* ------------------------------------------------------------------------ *)
```

</details>

## PCUICConstructSpine

[Current source](pcuic/theories/PCUICConstructSpine.v)

<details>
<summary>Original line 2: Inversion of constructor applications at inductive types</summary>

```text
(** * The constructor spine: upstream's [Construct_Ind_ind_eq].

    When a constructor application is well typed at an applied inductive
    type, its own inductive IS that inductive, and its spine has exactly as
    many arguments as the parameters and the constructor arguments of the
    declaration have assumptions, forming (reversed) a substitution for the
    smashing of the constructor's telescope.

    Upstream this is [PCUICInductiveInversion.Construct_Ind_ind_eq], resting
    on [PCUICSpine.v] and [PCUICInductives.v]; none of those files is in
    [pcuic/_RocqProject.in] on this branch, all being written against the
    untyped conversion this branch deletes.

    ** The shape of the argument

    The device is the one PCUICIndSpine.v uses for a head [tInd] and
    Conversion/PCUICTypeShape.v uses for a head [tConstruct] without a spine:
    only [type_Construct], [type_App] and [type_Cumul] can conclude at a
    subject of the form [mkApps (tConstruct ind k u) args], so a derivation is
    read off once and for all into the family [construct_app_type] (section 1).

    Section 2 computes the shape of [type_of_constructor]: it is a telescope of
    the parameters and the constructor's arguments over the inductive itself
    applied to the parameters and the constructor's indices.  Only [cstr_eq] of
    [on_constructor] and [onNpars] of [on_inductive] are used.  This sharpens
    Conversion/PCUICTypeShape.[ind_arity_type_of_constructor], which records
    only that the shape is SOME telescope over SOME inductive application.

    Section 3 runs a spine down such a telescope, and says where it lands: at a
    telescope over the same inductive, with the spines counted.

    Section 4 replays the family of section 1 as an [arity_spine] over the
    constructor's declared type, exactly as PCUICIndSpine.v does for an
    inductive, and with the SAME hypothesis it uses,
    [PCUICIndSpine.telescope_chain_app], which speaks of one application step
    down a telescope over a RIGID codomain, and is injectivity of [tProd] for
    the typed conversion.  The codomain here is the applied inductive a
    constructor's type ends at, not the sort an arity ends at, which is why
    that hypothesis leaves the codomain open between the two shapes; sections 2
    and 3 are what put the source of every chain into that shape.  The
    [type_Cumul] steps are not discarded, they are carried in a conversion
    chain, because the target type is where the inductive has to be recognised.

    The looser shape [PCUICIndSpine.arity_spine_chain_app], which leaves the
    source of the chain an arbitrary term, is REFUTABLE
    ([PCUICPiInjectivity.arity_spine_chain_app_absurd]): an arbitrary term may
    be a beta redex, and [arity_spine] cannot start at a redex.  A telescope
    over an applied inductive cannot: with binders it is a [tProd] or a
    [tLetIn], and without them an application whose head is a [tInd].  That is
    why [telescope_chain_app] is what is assumed here, and why one hypothesis
    serves both clients rather than two.

    Section 5 is where the type index of the derivation finally has to be
    recognised, and it is the one genuinely missing ingredient: [type_Cumul]
    can change the type, so the derivation lands at
    [mkApps (tInd ind' u') args'] only CHAIN-connected to the constructor's own
    conclusion.  Injectivity of applied inductive types for the typed
    conversion is what identifies the two, and it is stated as the named
    hypothesis [ind_telescope_chain_ind] with the comment there.  Its
    empty-chain instance is proved, as [ind_telescope_chain_ind_nil], so that
    the statement is known not to be malformed.

    Section 6 assembles [construct_ind_ind_eq], the central fact, and section 7
    discharges from it the three redex obligations of
    Conversion/PCUICNoBlock.v, each stated VERBATIM as that file states it:
    [case_ctor_fires], [proj_ctor_fires] and (from two further hypotheses that
    are not about the spine) [fix_fires].

    Section 8 records what separates the two remaining clients of the fact,
    [branch_spine_subst_stmt] and [proj_arg_typing_stmt] of PCUICIotaTyping.v,
    from what is proved here.  Neither is discharged.

    Nothing here is admitted and this file declares no axiom. *)
```

</details>

<details>
<summary>Original line 327: Replay the constructor application&#x27;s typing over its declared telescope</summary>

```text
(* ========================================================================== *)
(** * 3. Running a spine down a telescope over an inductive application       *)
(*                                                                            *)
(*  The counting half of the argument, and the only place where the LENGTH of *)
(*  the spine is produced.  Nothing about constructors enters: [Δ] is an      *)
(*  arbitrary telescope and the conclusion an arbitrary inductive             *)
(*  application.  The induction is the one of                                 *)
(*  [PCUICIndSpine.arity_spine_subslet], from the outermost binder in.        *)
(* ========================================================================== *)

(** [mkApps_tInd_not_tProd], [mkApps_tInd_not_tLetIn] and
    [arity_spine_ind_concl] moved to PCUICIndSpine.v, where they sit beside
    [arity_spine_nonbinder] that they use and are reachable by the files that
    need them upstream of this one. *)

(* ========================================================================== *)
(** * 4. Replaying the derivation over the constructor's declared type        *)
(*                                                                            *)
(*  Exactly [PCUICIndSpine.ind_app_arity_spine_from_telescope], for a head    *)
(*  [tConstruct], and with two differences forced by the use made of it here: *)
(*  the declaration reached by the base case is returned (it is not an input, *)
(*  since nothing but the derivation knows which constructor is declared), and*)
(*  the conversion chain to the type the derivation actually ends at is KEPT, *)
(*  because that type is where the inductive has to be recognised.            *)
(*                                                                            *)
(*  The hypothesis is [PCUICIndSpine.telescope_chain_app], the same one       *)
(*  PCUICIndSpine.v assumes, at the OTHER of its two rigid codomains.  The    *)
(*  chains here do not start at an arity: [type_of_constructor] is a telescope*)
(*  over an APPLIED INDUCTIVE (section 2), not over a sort, so the sort-only  *)
(*  restriction [PCUICPiInjectivity.arity_chain_app] does not serve this file.*)
(*  It is the same statement at [C := mkApps (tInd ind u) l] that does, and   *)
(*  that is why the restriction is stated once, with the codomain open between*)
(*  the two shapes, rather than twice.                                        *)
(*                                                                            *)
(*  The shape the hypothesis wants is not carried through the induction as an *)
(*  invariant: it is recovered at each application step from the spine itself,*)
(*  by section 2 for the source and section 3 for where the spine has arrived.*)
(*  That is what makes the source of every chain a telescope over an applied  *)
(*  inductive, hence never a beta redex, which is what refutes the            *)
(*  unrestricted [PCUICIndSpine.arity_spine_chain_app].                       *)
(*                                                                            *)
(*  That the restriction is not a sideways trade is checked in section 4b of  *)
(*  PCUICPiInjectivity.v, for the codomain this file supplies as well as for  *)
(*  the sort: [telescope_chain_app_refl] proves the EMPTY-CHAIN instance, so  *)
(*  what is assumed concerns chains of length at least one, and the two       *)
(*  degenerate telescopes show what it still contains here,                   *)
(*  [telescope_chain_app_ind_not_prod] (an applied inductive does not         *)
(*  chain-convert to a product) and [telescope_chain_app_ind_tProd_inv]       *)
(*  (injectivity of [tProd] on domain and codomain, the codomain half landing *)
(*  at the constructor's own conclusion instead of at a sort).                *)
(* ========================================================================== *)
```

</details>

<details>
<summary>Original line 411: Identify the inductive head and spine length at the endpoint of a chain from a constructor telescope</summary>

```text
(* ========================================================================== *)
(** * 5. The one thing that is missing                                        *)
(*                                                                            *)
(*  [type_Cumul] can change the type index, so the derivation of section 1    *)
(*  reaches the ambient type [mkApps (tInd ind' u') args'] only up to the     *)
(*  typed conversion.  What sections 3 and 4 produce is the constructor's own *)
(*  conclusion, [mkApps (tInd ind u) l] under whatever is left of the         *)
(*  telescope, and the two are related only by a conversion CHAIN (the [Chain]*)
(*  of Conversion/PCUICSortRelevance.v, which composes at unrelated type      *)
(*  indices, exactly as [cat_cumul] needs).  Identifying them is injectivity  *)
(*  of applied inductive types for the typed conversion.                      *)
(*                                                                            *)
(*  It is stated here as a hypothesis.  It is PROVED, in                      *)
(*  Conversion/PCUICChainProdInj.v as [ind_telescope_chain_ind_of], by the    *)
(*  same argument as [chain_tProd_inj] and on the same hypotheses minus (O3),  *)
(*  which the shape propagation does not need.                                 *)
(*  And again in PCUICInjectivity.v as [ind_telescope_chain_ind_of_inj],      *)
(*  from the injectivity of the type constructors (Property 1 of Meven        *)
(*  Lennon-Bertrand, FSCD 2025), where it costs neither (O8) nor (O3): the    *)
(*  name comes from [tca_Ind], which shares it between the two sides by       *)
(*  construction, and the length from [conv_spine_length].                    *)
(*  It is the inductive analogue of the injectivity of [tProd] that           *)
(*  Conversion/PCUICTypeShape.v parks as [ind_arity_upto_tProd_inv] and       *)
(*  PCUICIndSpine.v parks as [telescope_chain_app].  Upstream both come out of *)
(*  confluence of the untyped reduction, and none of the files that establish  *)
(*  it survives on this branch, which is why the route here goes through the   *)
(*  algorithmic relation instead.                                             *)
(*                                                                            *)
(*  Three things are asked of the chain, and none of them is an equality of   *)
(*  universe instances, which the rule [cumul_Ind] does NOT give: that the    *)
(*  telescope left over is exhausted of assumptions (its let-ins may zeta     *)
(*  away), that the two inductives are the same, and that the two spines have *)
(*  the same length.                                                          *)
(* ========================================================================== *)
```

</details>

<details>
<summary>Original line 477: Read an arity spine as [ctx_inst] over the unsmashed telescope</summary>

```text
(* ========================================================================== *)
(** * 5b. The spine as a [ctx_inst], with the let-ins still in place          *)
(*                                                                            *)
(*  [arity_spine_subslet] of PCUICIndSpine.v reads the spine as a [subslet]   *)
(*  for the SMASHED telescope, which is what counting needs and what the      *)
(*  redex obligations of section 7 use.  What the two obligations of          *)
(*  PCUICIotaTyping.v need instead is the telescope UNsmashed: their          *)
(*  substitution is [mk_ctx_subst] over a branch context that still has its   *)
(*  let-ins, and a [subslet] over a smashed context has lost them.            *)
(*                                                                            *)
(*  The unsmashed reading is a [ctx_inst] over [List.rev] of the telescope,   *)
(*  by the same induction, from the outermost binder in: an assumption is a   *)
(*  [ctx_inst_ass] and carries the argument's typing, a definition is a       *)
(*  [ctx_inst_def] and carries nothing, which is exactly the asymmetry        *)
(*  between [arity_spine_ass] and [arity_spine_def].  PCUICCasePredicate.v    *)
(*  then turns it into the [context_subst] and the [subslet] over the         *)
(*  telescope itself ([ctx_inst_context_subst], [ctx_inst_subslet]).          *)
(* ========================================================================== *)
```

</details>

<details>
<summary>Original line 749: Constructor-spine inversion uses application transport through rigid telescopes and injectivity of applied induc…</summary>

```text
(** ** The central fact.

    Upstream's [PCUICInductiveInversion.Construct_Ind_ind_eq].  The two
    hypotheses are the two injectivity statements of the typed conversion,
    neither of them about constructors: [telescope_chain_app] of
    PCUICIndSpine.v (one application step down a telescope over a rigid
    codomain, injectivity of [tProd]) and [ind_telescope_chain_ind] of
    section 5 (injectivity of applied inductive types).  Nothing else is assumed; in particular validity is not needed,
    the subject being typed at the inductive application already. *)
```

</details>

<details>
<summary>Original line 821: Case typing supplies the scrutinee and branch data; constructor-spine inversion identifies the inductive and arg…</summary>

```text
(** ** Iota.

    Of the four premises of [wh_iota], the typing of the scrutinee and the
    branch are read off [inversion_Case]; the constructor's inductive and the
    arity of its spine are section 6; the relevance is the dichotomy above. *)
```

</details>

<details>
<summary>Original line 908: Read the structural argument&#x27;s declared inductive type through the fixpoint spine</summary>

```text
(** ** The fixpoint.

    This one is NOT the constructor spine fact and is not derived from it: by
    the time the structural argument is known to be a constructor application,
    [isConstruct_app] is immediate and nothing about the spine is asked.  What
    it needs is that the structural argument of a well typed fixpoint spine
    has an INDUCTIVE type, and that a value of an inductive type which is not
    neutral is a constructor application.  Both are stated as hypotheses.

    The first is [wf_fixpoint] read through the spine, and needs injectivity
    of [tProd]; note that it does not mention [whnf], so it says nothing about
    reduction.  It reports the DECLARED inductive as well, because the rules
    select relevance operationally: [fix_relevance] reads the inductive of the
    recursive argument off the fixpoint's telescope, and what makes the
    selector agree with the argument's type is that the two inductives are the
    same one.  Both come out of [wf_fixpoint] read through the spine.

    It is a THEOREM, [fix_arg_ind_type_of_inj] in section 17 of
    PCUICInjectivity.v, from [telescope_chain_app] and validity: the
    spine is replayed over the declared telescope, cut at the recursive
    argument's position, and read off as a substitution for the SMASHED outer
    segment, which is where [check_one_fix] looked.  It stays a hypothesis
    here because PCUICInjectivity.v depends on this file; section 18 there
    gives the versions with it discharged. *)
```

</details>

<details>
<summary>Original line 1002: Constructor-spine inversion supplies the declaration and argument count</summary>

```text
(* ========================================================================== *)
(** * 8. What the two obligations of PCUICIotaTyping.v still need             *)
(*                                                                            *)
(*  [branch_spine_subst_stmt] and [proj_arg_typing_stmt] are the other two    *)
(*  clients of this fact, and neither is discharged here.  What separates them*)
(*  from section 6 is recorded, since it is not the spine.                    *)
(*                                                                            *)
(*  [branch_spine_subst_stmt] wants a [subslet] for the BRANCH context, which *)
(*  is [subst_context (List.rev p.(pparams)) 0] of                            *)
(*  [expand_lets_ctx (ind_params mdecl) (cstr_args cdecl)] up to the [inds]   *)
(*  substitution, binder names and the universe instance.  Section 6 produces *)
(*  a [subslet] for [smash_context [] Δ], with [Δ] the whole telescope,       *)
(*  parameters included.  Three steps are missing, none of them about which   *)
(*  constructor is declared:                                                  *)
(*                                                                            *)
(*   - splitting the substitution at the parameters, which is upstream's      *)
(*     [PCUICSpine.spine_subst_smash_app_inv], and identifying the parameter  *)
(*     half with [p.(pparams)] (section 5's hypothesis gives the LENGTH of the*)
(*     type's spine, not its entries);                                        *)
(*   - commuting [smash_context] past that split, upstream's                  *)
(*     [smash_context_subst] and [expand_lets_smash_context];                 *)
(*   - UNsmashing: the statement's substitution is [mk_ctx_subst] over the    *)
(*     branch context, so the let-ins the smashing dropped have to be put back.*)
(*     This one is DONE: section 5b reads the spine as a [ctx_inst] over      *)
(*     [List.rev] of the telescope, [cs_ctx_inst] carries it, and             *)
(*     PCUICCasePredicate.[ctx_inst_context_subst] and [ctx_inst_subslet]     *)
(*     turn it into the [context_subst] and the [subslet] the statement asks  *)
(*     for.                                                                   *)
(*                                                                            *)
(*  Of the other two, only the IDENTIFICATION was open, and                   *)
(*  [Conversion/PCUICChainProdInj.ind_telescope_chain_ind_entries] gives the  *)
(*  entries and the universe instances, not merely the lengths.               *)
(*  [smash_context_subst] is in Syntax/PCUICClosed.v,                         *)
(*  [expand_lets_smash_context] and [smash_context_app] in                    *)
(*  PCUICProjTypeValid.v, and [subslet_app_inv] and [subslet_app] in          *)
(*  PCUICSubslet.v.                                                           *)
(*                                                                            *)
(*  WHAT BLOCKS IT NOW, precisely.  The entries arrive as CONVERSIONS,        *)
(*  necessarily: a well typed constructor application reaches its ambient type*)
(*  through [type_Cumul] steps, so its own parameters are only CONVERTIBLE to *)
(*  [p.(pparams)] and its instance only comparable to [p.(puinst)], never     *)
(*  equal.  That is the substitution congruence at many holes, and that       *)
(*  congruence is proved, [Typing/PCUICSubstCongr.typing_subst_congr], at no  *)
(*  open assumption.                                                          *)
(*                                                                            *)
(*  It is not enough, and the reason is the SHAPE of what injectivity gives.  *)
(*  [ind_telescope_chain_ind_entries] returns [All2 (TChain Γ)] on the        *)
(*  entries: a CHAIN of conversions per entry, each step at its own type      *)
(*  index, because [Chain] composes steps that [cumul_Trans] cannot, its      *)
(*  index being fixed.  [typing_subst_congr] asks for the opposite: its       *)
(*  [conv_subst] record wants, per variable, ONE conversion at the type the   *)
(*  telescope prescribes, [((lift0 (S x)) (decl_type decl)).[σ]].  Collapsing  *)
(*  a chain into one conversion at a prescribed type is uniqueness of types,  *)
(*  which this branch does not have and which is not in view.                 *)
(*                                                                            *)
(*  WHAT WOULD REMOVE IT, and it is not uniqueness of types.  Each SINGLE     *)
(*  step of the chain gives more than a [TChain] step: [step_ind] obtains a   *)
(*  [conv_spine], whose entries are compared at the successive domains of     *)
(*  [idecl.(ind_type)@[u]] under the preceding entries, which is exactly the  *)
(*  type [conv_subst] prescribes.  So one step already builds a [conv_subst]  *)
(*  from the declared telescope at that step's instance.  What the chain      *)
(*  loses is only the COMPOSITION, and the composition can be done at the     *)
(*  declared telescope instead of at an abstract pair of types: at step [k]   *)
(*  the comparison happens at [ind_type@[u_k]] under [args_k], and that type  *)
(*  converts to [ind_type@[u_0]] under [args_0] by                            *)
(*  [Typing/PCUICUnivInstanceCongr.typing_univ_instance_congr] (the instances *)
(*  are related, [cmp_universe_instance] at [Conv] being transitive) followed *)
(*  by [typing_subst_congr] on the induction hypothesis.  One [cumul_Cumul]   *)
(*  moves the step to the reference type and one [cumul_Trans] composes it.   *)
(*  No injectivity of [tProd] is needed for this, because the two heads are   *)
(*  the SAME declared telescope and their products are exposed syntactically. *)
(*                                                                            *)
(*  So the next thing to build is a strengthening of [chain_ind_gen] whose    *)
(*  output is a [conv_subst] over the declared parameter-and-indices          *)
(*  telescope rather than an [All2 (TChain Γ)], with that record as the       *)
(*  induction's invariant.  Everything it needs now exists.                   *)
(*                                                                            *)
(*  [proj_arg_typing_stmt] is further away still.  Reading the type of one    *)
(*  entry off the [subslet] of section 6 is [subslet_nth_error]; what that    *)
(*  gives is the argument's type under the PRECEDING ARGUMENTS, whereas       *)
(*  [pdecl.(proj_type)] is, by [on_projection], that same type under the      *)
(*  PRECEDING PROJECTIONS of the scrutinee.  Upstream bridges the two with    *)
(*  [PCUICInductiveInversion.projection_subslet], which needs the projections *)
(*  of a constructor application to convert to its arguments, that is exactly *)
(*  rule [cumul_proj], the rule whose right-hand side [proj_arg_typing_stmt]  *)
(*  is being asked to retype.  Upstream that is not a circle because the      *)
(*  conversion there is untyped and subject reduction is proved after it; on  *)
(*  this branch the two are the same statement, so the bridge has to come from*)
(*  somewhere else, presumably the eta rule for records that                  *)
(*  PCUICRecordEta.v already carries.                                         *)
(* ========================================================================== *)
```

</details>

## PCUICInjectivity

[Current source](pcuic/theories/PCUICInjectivity.v)

<details>
<summary>Original line 2: Constructor injectivity and no-confusion for weak-head normal types, following Lennon-Bertrand&#x27;s Property 1</summary>

```text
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
    that [tSort S] itself inhabits to be [Sort.sSProp], and no [Sort.super] is
    [Sort.sSProp].  So the sort index is not a convenience, it is what keeps the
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
      and no [sType] is below [Sort.sSProp];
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
```

</details>

<details>
<summary>Original line 475: Neutral types are related at [Conv] for either comparison mode</summary>

```text
(** Two neutrals, related at [Conv] whatever [pb] is: see the header on why
    cumulativity between neutral types degenerates to conversion.  The sort
    index of that comparison is existential, as it is in [cd_ne_type]. *)
```

</details>

<details>
<summary>Original line 488: Constructor injectivity applies to sorted weak-head normal endpoints</summary>

```text
(* ========================================================================== *)
(** * 2. The assumption                                                       *)
(* ========================================================================== *)

(** Property 1 of the reference, in the vocabulary of this branch.

    Every variable of the conclusion is pinned by a premise, [T] and [T'] by
    their sortings and by the conversion, [pb] and [S] by the conversion.  The
    statement is NOT refutable by the beta redex of this branch's standing
    refutation ([beta_redex_not_whnf], section 6), and it is stated at a SORT
    index so that [cumul_PI] cannot fire (header, section 1). *)
```

</details>

<details>
<summary>Original line 825: A beta redex is not weak-head normal, so it cannot satisfy the endpoint hypotheses of constructor injectivity.</summary>

```text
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
```

</details>

<details>
<summary>Original line 851: Propagate the invariant that the current type normalizes to a product</summary>

```text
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
(*    [red_typed_to_whnf_whnf] of Conversion/PCUICNoBlock.v;            *)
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
```

</details>

<details>
<summary>Original line 979: Application steps can expose a codomain, so product shape alone is insufficient</summary>

```text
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
```

</details>

<details>
<summary>Original line 1054: Normalize both sides of a conversion and return their reduction sequences together with constructor agreement.</summary>

```text
(** Property 1 at the two weak head normal forms of a conversion, packaged so
    that both sides' reduction sequences come out with it.  Section 7's
    [conv_whnf_agree] does the work; this only supplies its inputs.  Every
    section from here on uses it. *)
```

</details>

<details>
<summary>Original line 1083: Propagate invariants across conversion chains by applying constructor injectivity to each pair of weak-head norm…</summary>

```text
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
```

</details>

<details>
<summary>Original line 1213: Invert typing while retaining an equation for the subject&#x27;s shape.</summary>

```text
(** Inversion with the subject left a variable, as in section 3. *)
```

</details>

<details>
<summary>Original line 1383: For an inductive application&#x27;s type, use [tele_norm sort_concl]: its declared arity ends in a sort</summary>

```text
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
```

</details>

<details>
<summary>Original line 1501: Derive [telescope_chain_app] directly from constructor injectivity</summary>

```text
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
```

</details>

<details>
<summary>Original line 1553: A telescope with an assumption can reconstruct its own sort from that product and retype preceding lets</summary>

```text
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
```

</details>

<details>
<summary>Original line 1830: Constructor injectivity determines which weak-head comparison rule applies to convertible types</summary>

```text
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
(*    Conversion/PCUICOpenStatements.v already gives it, for the same   *)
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
```

</details>

<details>
<summary>Original line 1905: Propagate sort shape and its universe comparison along the normalized chain</summary>

```text
(** ** 10a. [sort_chain_leq]

    A chain out of a sort stays at a sort, and the bound accumulates.  Same
    propagation as [lam_type_whred_prod] of section 7 and [chain_prod_inst] of
    section 9: the no-confusion half of Property 1 carries the shape across
    each step, and here the INJECTIVITY half carries the order relation along
    with it, which is why the conclusion is a bound and not merely a shape. *)
```

</details>

<details>
<summary>Original line 1968: [shape_of] records the four normal type heads</summary>

```text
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
```

</details>

<details>
<summary>Original line 2069: Embed [ind_arity_upto] into [arity_reach] to exclude sort endpoints</summary>

```text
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
```

</details>

<details>
<summary>Original line 2111: Derive constructor-spine exclusion from the two [ind_arity_upto] properties, providing the alternative interface…</summary>

```text
(** With the pair, the route Conversion/PCUICTypeShape.v takes to (O4)'s
    [hConstr] is closed as well, and not only the [arity_reach] route section
    8a takes.  The two agree, as they must. *)
```

</details>

<details>
<summary>Original line 2120: A sort-typing chain starts at [Sort.super s]</summary>

```text
(** ** 11c. [no_sort_at_sProp]

    A sort never inhabits [Sort.sSProp], which is [sort_not_irrelevant] of
    Conversion/PCUICSortRelevance.v and the [hSort] of five files.  Here the
    INJECTIVITY half of Property 1 is what does the work, as in section 10a:
    the chain from [tSort (Sort.super s)] to [tSort Sort.sSProp] that
    [sort_typing_chain] reads off the derivation accumulates a
    [compare_sort Σ Conv], and [Sort.super s] is a [sType], which is below no
    [sSProp]. *)
```

</details>

<details>
<summary>Original line 2173: Require weak-head normality when excluding junk at inductive types</summary>

```text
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
```

</details>

<details>
<summary>Original line 2233: Weak-head normality turns the head-based [ind_junk] predicate into four concrete term shapes</summary>

```text
(** The fourth shape is [no_tInd_at_ind] of section 8b, and with it the
    REPAIRED statement is proved outright.  A weak head normal form whose head
    is one of the four IS one of the four: the neutral case is excluded because
    all four heads are [whnf_former]s, and the constructor spine, cofixpoint
    spine and primitive cases by their own heads. *)
```

</details>

<details>
<summary>Original line 2286: Propagate an inductive head and spine length along a chain</summary>

```text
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
```

</details>

<details>
<summary>Original line 2434: For product-chain injectivity, track a codomain chain together with transport to the current binder context</summary>

```text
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
```

</details>

<details>
<summary>Original line 2568: Recover semantic relevance from an inductive declaration</summary>

```text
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
```

</details>

<details>
<summary>Original line 2728: Connect semantic relevance of a recursive argument to the fixpoint&#x27;s declared selector</summary>

```text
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
```

</details>

<details>
<summary>Original line 2861: Instantiate the proved telescope application and validity theorems.</summary>

```text
(** [telescope_chain_app] is section 9's theorem, and validity
    [PCUICValidityFull]'s. *)
```

</details>

<details>
<summary>Original line 3159: Assemble relevance certificates using the proved telescope and fixpoint-argument facts</summary>

```text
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
```

</details>

## PCUICRelevanceUnique

[Current source](pcuic/theories/PCUICRelevanceUnique.v)

<details>
<summary>Original line 2: Derive relevance uniqueness from type agreement and constructor injectivity</summary>

```text
(** * [relevance_exclusive], from uniqueness of types and Property 1

    [Conversion/PCUICNormalLegacy.relevance_exclusive] says that a term does
    not have both a relevant and an irrelevant type.  It is the last statement
    of the relevance layer that the branch assumes outright, and the header of
    the file that states it calls it half of relevance uniqueness.

    It is not independent.  This file proves it from two things the
    development already names:

    - UNIQUENESS OF TYPES, [Conversion/PCUICNormalComplete.DeepTypeAgree]: two
      convertible terms have convertible types.  That file assumes it for deep
      comparison completeness and calls it the standard principality theorem.
      Read at [t = u = a] and the reflexive conversion, it says that any two
      types of one term are convertible AT A SORT.

    - PROPERTY 1, [PCUICInjectivity.TypeCtorInjStatement], through
      [sort_chain_leq_of_inj]: a conversion chain out of a sort ends at a sort
      and accumulates a [compare_sort], and [compare_sort] preserves relevance.

    The two meet as follows.  Uniqueness of types turns [a : T] and [a : T']
    into one sort [S] at which both [T] and [T'] are typed, by
    [cumulSpec0_typing].  What is then needed is that the relevance of the
    sort a TYPE inhabits does not depend on the derivation, which is
    [RelSortUniqueStatement] of Conversion/PCUICOpenStatements.v, and that is
    the same two inputs again: uniqueness of types joins the two sortings of
    one type into a chain between the two sorts, and Property 1 reads the
    relevance off that chain.

    So this file also closes [RelSortUniqueStatement] itself, which
    Conversion/PCUICAlgoConvType.v assumes as [hRelUniq], and
    [Conversion/PCUICSortRelevance.chain_sorts_statement] together with
    [Conversion/PCUICTypeShape.chain_sorts_unique], neither of which needs
    uniqueness of types: they are Property 1 alone. *)
```

</details>

<details>
<summary>Original line 108: Convert a chain between sorts into a universe comparison, then use [compare_sort_relevance] to recover equality …</summary>

```text
(** [chain_sorts_statement] of Conversion/PCUICSortRelevance.v, which section 8
    of that file leaves open: a chain between two sorts preserves relevance.
    [sort_chain_leq_of_inj] turns the chain into a [compare_sort], and
    [compare_sort_relevance] reads the relevance off it. *)
```

</details>

<details>
<summary>Original line 197: Supply the fixpoint relevance certificate&#x27;s remaining relevance-uniqueness input from type agreement.</summary>

```text
(* ========================================================================== *)
(** * 4. The fixpoint relevance certificate, with its last input discharged   *)
(*                                                                            *)
(*  Section 18 of PCUICInjectivity.v left [fix_relevance_certificate]         *)
(*  resting on [relevance_exclusive] alone, beyond the global residues.  That *)
(*  input is uniqueness of types, which PCUICTypeJoin.v proves.               *)
(* ========================================================================== *)
```

</details>

## PCUICTypeJoin

[Current source](pcuic/theories/PCUICTypeJoin.v)

<details>
<summary>Original line 2: Uniqueness of types through conversion chains</summary>

```text
(** * Uniqueness of types

    [Conversion/PCUICNormalComplete.DeepTypeAgree], the statement that two
    convertible terms have convertible types, which that file calls the
    standard principality theorem and assumes for deep comparison
    completeness.

    It splits in two.  A conversion already types both its sides at its own
    index, by [PCUICCumulTyping.cumulSpec0_typing], so all that is left is the
    ONE-TERM statement: any two types of one term are related.  That is
    [type_join] below, stated over [Chain], the reflexive transitive closure
    of one [cumulSpec0] step at a sort index, because a typing derivation
    produces its type through a SEQUENCE of [type_Cumul] steps and each of
    them is at a sort of its own. *)
```

</details>

<details>
<summary>Original line 330: Case and projection result types depend on the scrutinee&#x27;s inductive spine</summary>

```text
(** The two eliminations whose conclusion type is built from the SCRUTINEE's
    type, so that two derivations may read different argument spines off it.

    Each takes the two scrutinee types related by ONE conversion at a sort,
    which is the form Property 1 consumes; section 3 below produces it from the
    chain the induction hands over.  So no chain reasoning is left in either:
    what is open is Property 1's [conv_spine] output carried under the
    predicate's telescope, respectively under the projection's substitution. *)
```

</details>

<details>
<summary>Original line 369: Separate the chain and inductive-injectivity interfaces so type agreement can use either weak-head presentation</summary>

```text
(** The four facts about CHAINS and at applied inductives that the induction
    of section 7 consumes.  Each is a consequence of Property 1 together with
    weak head normalization; they are stated separately so that the induction
    serves both weak head presentations.  The legacy instances are proved
    below from [TypeCtorInjStatement]; the deep ones are in
    Conversion/PCUICDeepTypeJoin.v. *)

(** Property 1 at two applied inductives. *)
```

</details>

<details>
<summary>Original line 399: Collapse an inductive-type chain by normalizing each node to the same inductive head</summary>

```text
(* ========================================================================== *)
(** * 3. Collapsing a chain between two applied inductives                    *)
(*                                                                            *)
(*  The two statements of section 2 take a CHAIN, because that is what the    *)
(*  induction hands them, and Property 1 consumes a single conversion.  In     *)
(*  general a chain does not collapse: its steps are at different sorts, and   *)
(*  re-indexing them is uniqueness of types again.  At an applied INDUCTIVE    *)
(*  it does, and without circularity: every node of such a chain weak head     *)
(*  reduces to an applied inductive of the same declaration, and the sorts an  *)
(*  applied inductive inhabits are all chain-related to the one its            *)
(*  declaration announces, which is section 15 of PCUICInjectivity.v with the  *)
(*  chain kept rather than projected.                                          *)
(* ========================================================================== *)
```

</details>

<details>
<summary>Original line 908: Induct on the subject term and invert both typings</summary>

```text
(* ========================================================================== *)
(** * 7. The induction                                                        *)
(*                                                                            *)
(*  On the TERM.  Each shape determines the rule that concluded at it, so the *)
(*  two derivations differ only in the premises they chose, and section 1     *)
(*  reads those off.  Seven shapes leave no choice at all; the binder shapes  *)
(*  lift the induction hypothesis through a congruence; [tApp] cuts the two   *)
(*  products with [chain_tProd_inj] and substitutes; and the two eliminations *)
(*  are sections 5 and 6.                                                     *)
(* ========================================================================== *)
```

</details>

<details>
<summary>Original line 1056: Collapse a general chain by reindexing its steps at a common sort</summary>

```text
(* ========================================================================== *)
(** * 8. Collapsing a chain, and [DeepTypeAgree]                              *)
(*                                                                            *)
(*  A chain is not a conversion: its steps are at different sort indices and  *)
(*  [cumul_Trans] composes only at a fixed one.  What re-indexes them is      *)
(*  [type_join], section 7's theorem, read at an intermediate node of the     *)
(*  chain, together with Property 1: two sorts of one type are chain-related, *)
(*  and a chain between sorts is a [compare_sort].                            *)
(* ========================================================================== *)
```

</details>

## PCUICCumulTyping

[Current source](pcuic/theories/PCUICCumulTyping.v)

<details>
<summary>Original line 20: Presupposition of typed conversion: both subjects inhabit the comparison&#x27;s type</summary>

```text
(** * First milestone: the typed conversion relation implies typing.

    [cumulSpec0] is the *typed* conversion judgement
    [Σ ;;; Γ ⊢ t ≤s[pb] u : A].  Every one of its 29 rules is supposed to
    mirror the premises of the corresponding [type_*] rule, so that both
    sides of a derivation are typeable at [A].  This file proves as much of
    that as the metatheory available on this branch allows.

    ** Shape of the proof.

    Both legacy problem tags express conversion. Everything is derived from
    a single generalised workhorse [cumulSpec0_typing], quantified over [pb],
    and the two exported corollaries are [Qed] instances of it.

    ** Added hypothesis: [wf Σ].  (documented decision)

    The statement is FALSE without it.  Witness: [cumul_delta] concludes
    [Σ ;;; Γ ⊢ tConst c u ≤s[pb] body@[u] : decl.(cst_type)@[u]] from
    [typing Σ Γ (tConst c u) (decl.(cst_type)@[u])] and
    [decl.(cst_body) = Some body].  [type_Const] never inspects [cst_body],
    so in an ill-formed [Σ] declaring, say, [c : Prop := tRel 0], the left
    side is typeable while [body@[u] = tRel 0] is not typeable at
    [decl.(cst_type)@[u]] in the empty context.  The same applies to every
    rule that reads a global declaration ([cumul_Ind], [cumul_Construct],
    [cumul_Case], the [iota] rules, [cumul_proj], [cumul_η_record]).
    [wf Σ] is therefore added to the workhorse and, minimally, to the two
    corollaries.  Exactly one case consumes it, case 25 ([cumul_delta]),
    which is the case that makes it necessary.

    [wf_local Σ Γ] is deliberately NOT added: it is never needed.  Every rule
    either carries [All_local_env (lift_typing1 (typing Σ)) Γ] as a premise
    or carries a [typing] premise in [Γ], from which [typing_wf_local] gives
    it.

    ** Honesty.

    No [Axiom]/[Parameter]/[Hypothesis] is introduced, and there is no
    [admit]: the workhorse ends with [Qed].  What the available metatheory
    cannot discharge is collected in the record [cumul_typing_gaps] below, one
    field per missing fact, each with a comment naming it and the halves it
    closes, and [cumulSpec0_typing] takes one such record as an argument.  So
    the file's debt is in its statement rather than inside its proof, and
    every client inherits it visibly.  [Print Assumptions cumulSpec0_typing]
    lists only [guard_checking] and [guard_checking_correct], the two
    parameters MetaRocq itself declares.  The table at the end of the file
    says which field closes which half.

    ** Why [cumul_Cumul] closes none of the halves that consume a field.

    [cumul_Cumul] closes the *conversion* judgement under conversion of its
    type index, which makes it the obvious candidate for those halves.  It
    closes none of them, and the reason is structural rather than accidental:
    every one of them is a *typing* goal, and the only typing rule that can
    change the type of a typing goal is [type_Cumul], whose premises are
    (i) [Σ ;;; Γ |- B : tSort s], which is exactly the validity statement that
    does not exist on this branch, and (ii) a type-level [cumulSpec0]
    derivation which, in each case, is a congruence ([B{0:=u'} ≤s B{0:=u}],
    [tProd na' a' b' ≤s tProd na a b], [cst_type@[u'] ≤s cst_type@[u]], ...)
    that no rule of [cumulSpec0] provides and that itself needs the missing
    metatheory to be built.  [cumul_Cumul] would be decisive if the goals were
    conversions; they are not.

    ** Why the specification carries the premises it does.

    Four premise choices of [cumulSpec0] exist only because the rule is false
    or unusable without them.  They are recorded here so that they are not
    taken for redundant and removed.

    - [cumul_Ind] and [cumul_Construct] compare their two universe instances
      POSITIONWISE at [Conv], by
      [cmp_universe_instance (compare_universe Σ Conv) u u'] and exactly as
      [cumul_Const] does, rather than through the declaration's variance.
      Comparing through the variance makes both right-hand halves FALSE.  For
      a fully applied constructor ([cstr_arity + ind_npars <= #|args|])
      [global_variance_gen] answers [AllIrrelevant], and [cmp_opt_variance] on
      [AllIrrelevant] is [fun l l' => #|l| = #|l'|], so [u'] may be an
      arbitrary instance of the right length with levels outside
      [global_ext_levels Σ], while [type_Construct] demands
      [consistent_instance_ext Σ mdecl.(ind_universes) u'], whose first
      conjunct [forallb (fun l => LevelSet.subset (Universe.levels l) lvs) u']
      is a syntactic declaredness check independent of [check_univs] and of
      any valuation; so [mkApps (tConstruct i k u') args'] is then not
      typeable at any type.  [global_variance_gen] likewise answers
      [Variance var] for a sufficiently applied cumulative inductive, and
      [cmp_universe_variance] relates [u] and [u'] by [True] at every
      [Variance.Irrelevant] position of [var].  Adding the
      [consistent_instance_ext ... u'] premise makes [u']'s levels declared
      but does not put the two sides in one type: section 5 of
      [PCUICCongrRight.v] exhibits a cumulative inductive for which both
      halves are still false.  Comparing at [Conv] rules inductive
      cumulativity out of the specification, which is sound for this
      development: it targets Lean's type theory, and inductive cumulativity
      is a Rocq-only feature.  [cd_Ind] and [cd_Construct] compare their
      instances the same way, so the two relations still coincide.  (Untyped
      MetaCoq never noticed the problem: there [eq_term] is not required to
      preserve typeability.)

    - [cumul_Ind], [cumul_Construct] and [cumul_Const] nevertheless keep
      [consistent_instance_ext ... u'] as a premise, exactly as [type_Ind],
      [type_Construct] and [type_Const] have it.  A pointwise [eq_universe]
      comparison of the two instances does not give it syntactically.  It is
      plausibly recoverable SEMANTICALLY, a level outside
      [global_ext_levels Σ] being unconstrained by [global_ext_constraints Σ]
      and so not provably equal to a declared one, but only through a
      valuation-perturbation argument resting on [wf_global_uctx_invariants]
      and [wf_consistent] (PCUICGlobalEnv.v) plus the [val] lemmas of
      Universes.v.  That is a piece of universe metatheory, not a rewriting
      step, so the premise is carried instead.

    - [cumul_iota_irrel] concludes with [iota_red 0 p (get_proj c) br] and not
      [iota_red ci.(ci_npar) ...], because [get_proj c] is the branch's
      arguments alone, with no parameters in front to skip.
      [iota_red npar p args br] substitutes [List.rev (skipn npar args)] into
      [expand_lets (inst_case_branch_context p br) br.(bbody)], which needs
      exactly [context_assumptions br.(bcontext)] terms, and
      [make_projections] emits one projection per ASSUMPTION of the branch
      context, in the order [iota_red] consumes them, so at [0] the two
      arities agree for every branch context, let-ins included
      ([make_projections_case_branch_length]).  At [ci.(ci_npar)] they do not:
      [get_proj c] has length [#|cbty.1| = #|br.(bcontext)|].
      ([cumul_iota_rel] is in the other situation and carries the premise
      [#|args| = ci_npar + context_assumptions br.(bcontext)] for it.)
      Relatedly, [make_projections] takes the UNINSTANTIATED
      [cstr_branch_context ci mdecl cdecl] separately and uses [cbty.1] only
      for the de Bruijn arithmetic: [on_free_vars] and [wf_branch] require a
      [bcontext] to be closed under the parameters, so the instantiated
      context cannot be what is stored in the [bcontext] slot of the branches
      it generates.

    - [cumul_Lambda] and [cumul_LetIn] carry SORT-PINNED binder judgements,
      [j_vass_s na ty s] and [Judge (Some t) ty (Some s) (Some
      na.(binder_relevance))], with the same [s] as their conversion premise
      [ty ≤s[Conv] ty' : tSort s]; [cumul_Prod] does the same with
      [j_vass_s na a s1].  That is what keeps uniqueness of sorts out of cases
      10, 11 and 12: the right-hand binder judgement is then derivable from
      [eq_binder_annot na na'] and the induction hypothesis (see case 11).
      The unpinned [j_vass na ty] / [j_vdef na t ty] pin no sort and would
      force an appeal to uniqueness at no gain.  The left halves pay one
      [lift_sorting_forget_univ] for the pinning.

    - [cumul_Lambda] and [cumul_LetIn] also carry the CODOMAIN's sort,
      [typing Σ (Γ ,, vass na ty) codom (tSort s2)] and its [vdef] analogue;
      [cumul_Proj] carries the sort of its own conclusion type; and
      [cumul_beta] and [cumul_zeta] carry the sort of the body's type. These
      five premises are the only ones in [cumulSpec0] that do NOT mirror the
      corresponding [type_*] rule: [type_Lambda], [type_LetIn], [type_Proj] and
      the two reduction rules do not sort those types.  They are there so that
      this file does not have to read them off validity. What each one costs
      falls at the rule's construction sites: for [cumul_beta] and [cumul_zeta]
      the cost is nil.  For the three congruences the cost falls on
      Typing/PCUICUnivInstanceCongr.v, which rebuilds every rule of
      [cumulSpec0] from the corresponding typing derivation and so has only
      the typing rule's premises to work from; that file takes validity's
      residue as a hypothesis for exactly those three cases.  [cumul_Proj]
      costs one more thing: the two places that build it from an ALGORITHMIC
      derivation, both in Conversion/PCUICAlgoConvSound.v, have to produce
      the sort, which they do from validity and the scrutinee's typing. *)

(* ------------------------------------------------------------------------ *)
(** ** Two small universe lemmas, used only by the [cumul_Sort] case.        *)
(* ------------------------------------------------------------------------ *)
```

</details>

<details>
<summary>Original line 340: Reduct typing uses the constructor-spine fields through [PCUICIotaTyping]</summary>

```text
(** There is no validity field.  Validity is a theorem
      ([PCUICValidityFull.validity_global_of]), because [type_Proj] carries
      the typing of its conclusion type; and no case of [cumulSpec0_typing]
      reads it in any case, the five rules that would need a sort
      ([cumul_beta], [cumul_zeta], [cumul_Lambda], [cumul_LetIn],
      [cumul_Proj]) carrying it themselves.  The record has NINE fields. *)

  (** (G2a) to (G2e).  The five right halves whose right-hand side is a reduct
      of the left-hand side, one field each, plus (G2a') for iota at an
      irrelevant type.  Cases 19 to 23 and 26.

      THREE of the six are not asked for as the [PCUICOpenStatementsCore.v]
      statement any more.  PCUICIotaTyping.v PROVES (G2a), (G2a') and (G2e)
      from three facts about a CONSTRUCTOR SPINE, and those three are what
      this record now carries: [iota_rhs_typing], [iota_irrel_rhs_typing] and
      [proj_rhs_typing] are applied in the three cases below.  Before, the
      development paid twice, once for the Core statement here and once for
      the spine fact in PCUICIotaTyping.v, and the three proofs connecting
      them were reachable from nothing. *)
```

</details>

<details>
<summary>Original line 366: Projection substitution congruence can be supplied by [conv_subst_proj_of_ind_params]</summary>

```text
(** (G5), the substitution congruence for typed conversion under the
      parameter spine, which is what case 14 ([cumul_Proj], right) needs.
      It is NOT an independent gap any more:
      [Typing/PCUICSubstCongr.conv_subst_proj_of_ind_params] proves it from
      [IndParamsStatement] alone, the parameter subslet that validity's
      projection case rests on too, so a client that has that subslet has this
      field for free and no client has to prove (G5) on its own.  The field
      stays because the record is what [cumulSpec0_typing] takes, and taking
      the statement lets a client supply it by other means.

      (G4), the same congruence at ONE hole for case 9 ([cumul_App], right),
      is NOT a field: it is a theorem, [conv_subst0_statement] of
      Typing/PCUICSubstCongr.v, applied directly in case 9 below, and it is
      also what the (G5) proof runs on. *)
```

</details>

<details>
<summary>Original line 516: Type the right constant at its own universe instance, then use universe-instance congruence and [type_Cumul] to …</summary>

```text
(* A [type_Cumul] step down from [decl.(cst_type)@[ui']] to
         [decl.(cst_type)@[ui]].  Its second premise
         [Σ ;;; Γ |- decl.(cst_type)@[ui] : tSort s] is
         [declared_constant_type_typing] above, i.e. universe substitution
         composed with the two weakenings, exactly as in case 25.  Its third
         is the single conversion
           [Σ ;;; Γ ⊢ decl.(cst_type)@[ui'] ≤s[Cumul] decl.(cst_type)@[ui] : tSort s],
         an instance of the typed universe-instance congruence
           [(Σ.1, univs) ;;; Γ |- t : T -> cmp_universe_instance (eq_universe Σ) ui ui' ->
            Σ ;;; Γ@[ui] ⊢ t@[ui] ≤s[Conv] t@[ui'] : T@[ui]],
         which [Typing/PCUICUnivInstanceCongr.v] proves by induction over the
         typing derivation, one congruence rule of [cumulSpec0] per typing
         rule: [type_Rel] and any [subst_instance]-fixed subject by
         [cumul_Refl], [type_Sort] by [cumul_Sort], [type_Prod] /
         [type_Lambda] / [type_LetIn] / [type_App] / [type_Case] / [type_Proj]
         / [type_Fix] / [type_CoFix] by their congruences, [type_Const] by
         [cumul_Const] itself, [type_Ind] and [type_Construct] by [cumul_Ind]
         and [cumul_Construct] at [napp = 0].  The induction covers the whole
         of typing only because [type_Prim] is commented out (PCUICTyping.v):
         [cumulSpec0] has no [cumul_Prim] rule, while [subst_instance] does
         move a primitive array's universe. *)
```

</details>

<details>
<summary>Original line 563: The right application has type [B{0:=u&#x27;}]</summary>

```text
(* [type_App] applied to [hProd], [ht'] and [hu'] gives
         [tApp t' u' : B{0:=u'}], but the goal is at [B{0:=u}], so two things
         are needed: (i) the substitution congruence for typed conversion
         [Γ ⊢ u =s u' : A -> Γ ⊢ B{0:=u'} ≤s[Cumul] B{0:=u} : tSort s], of
         which [cumulSpec0] has no rule and which [cumul_Cumul] cannot
         manufacture, and (ii) substitution for typing to give
         [Σ ;;; Γ |- B{0:=u} : tSort s] for the [type_Cumul] step.  The
         paranoid premise [hProd] that closes the left half helps with
         neither.  BOTH are on the branch now, so this half is CLOSED: (i) is
         [conv_subst0_statement] of Typing/PCUICSubstCongr.v, which reads the
         substitution as a beta redex and takes the two typings [hu] and
         [hu'] the argument's induction hypothesis has just produced, and for
         (ii) [inversion_Prod_codom] (PCUICValidity.v) sorts [B] in the
         extended context without any appeal to validity while
         [substitution0] brings that sort down to [B{0:=u}]. *)
```

</details>

<details>
<summary>Original line 595: Transport the body and codomain sorting to the right binder context, type the lambda there, then convert its pro…</summary>

```text
(* NO VALIDITY, because the rule itself now carries
         [hcod : Σ ;;; Γ ,, vass na ty |- codom : tSort s2], and [cumul_Prod]
         DOES supply the [tProd] congruence once the codomain has a sort.
         With [hcod] in hand the half closes: the right-hand binder judgement
         [lift_typing typing Σ Γ (j_vass_s na' ty' s)] comes from [hty'] and
         [hna] as in case 11; the context relation
         [Γ ,, vass na' ty' ≤s Γ ,, vass na ty], built from
         [cumul_ctx_pb_refl] on [Γ] and one [vass] step whose conversion is
         [cumul_Sym] of the [ty] premise and whose typing decoration is [hty],
         moves both [ht'] and [hcod] into [Γ ,, vass na' ty']; then
         [type_Lambda] gives [tLambda na' ty' t' : tProd na' ty' codom],
         [type_Prod hj hcod] gives
         [tProd na ty codom : tSort (sort_of_product s s2)], and [cumul_Prod]
         with [cumul_Refl hcod'] gives the congruence
         [tProd na' ty' codom ≤s[Cumul] tProd na ty codom] at that sort, so
         [type_Cumul] applies.  [PCUICValidity.cumul_Lambda_right] is the half
         itself, stated there with exactly these premises.  [hcod] is a
         premise of the rule, which is what keeps validity out of this
         case. *)
```

</details>

<details>
<summary>Original line 623: Build the right binder judgment from its domain typing and binder relevance</summary>

```text
(* Two ingredients: the right-hand binder judgement, which is derivable
         here, and context conversion for typing, which
         [Typing/PCUICContextConversionTyp.v] provides.
         [hj] pins the sort [s1] and the conversion premise is at [tSort s1],
         so [ha'] IS [Σ ;;; Γ |- a' : tSort s1] on the nose and
         [hna : eq_binder_annot na na'] transports
         [isSortRel s1 na.(binder_relevance)] from [hj] to [na'], which gives
         [lift_typing typing Σ Γ (j_vass_s na' a' s1)].  The context relation
         [Σ ⊢ Γ ,, vass na' a' ≤s Γ ,, vass na a] is then built from
         reflexivity on [Γ] and one [vass] step whose conversion is
         [cumul_Sym hcv] and whose typing decoration (see the header of
         [PCUICContextConversionTyp.v]) is [ha]; it moves [hb'] from
         [Γ ,, vass na a] to [Γ ,, vass na' a'], where [type_Prod] applies.
         No validity, no principality, no congruence. *)
```

</details>

<details>
<summary>Original line 663: Use the supplied codomain sorting and [typing_wf_sort] to retype the right let</summary>

```text
(* No congruence is missing: [cumul_LetIn] serves, at its own [tLetIn]
         type index, and [cumul_zeta] re-indexes that conversion down to
         [tSort s2].  Two ingredients are needed and the rule now supplies
         both:
           - [hcod : Σ ;;; Γ ,, vdef na t ty |- codom : tSort s2], which is a
             premise of the rule; the conversion premise on the bodies does
             not type [codom], so without it validity would be needed;
           - [wf_sort Σ s2], to type [tSort s2] and so to run the two
             [cumul_zeta] steps and the final [type_Cumul].  It comes from
             [typing_wf_sort] applied to [hcod], which is the
             "typing implies well-formed universes" theorem; a validity
             theorem stating [isType] would not have supplied it, and this
             branch's PCUICWfUniverses.v has the metatheory.
         With those two the half closes:
         [t' : ty'] and the sort-pinned
         [Judge (Some t') ty' (Some s) (Some na'.(binder_relevance))] by
         [type_Cumul] along [ty ≤s[Cumul] ty'], the context relation
         [Γ ,, vdef na' t' ty' ≤s Γ ,, vdef na t ty] from [cumul_ctx_pb_refl]
         and one [vdef] step (its body conversion is [cumul_Sym] of the [t]
         premise re-indexed to [ty'] by [cumul_Cumul], its decorations are
         [Σ ;;; Γ |- t : ty'] and [hty]), [type_LetIn] on the primed
         declaration, and [type_Cumul] against the [cumul_LetIn] congruence
         re-indexed by [cumul_zeta].  Neither needs validity, [hcod] being a
         premise of the rule.
         [PCUICValidity.cumul_LetIn_right] is the half itself, stated there
         with exactly these premises. *)
```

</details>

<details>
<summary>Original line 699: The mirrored right predicate and branch premises rebuild the case</summary>

```text
(* The rule carries the four MIRROR premises at [p'], so [type_Case]
         types [tCase ci p' c' brs'] outright, at the motive built from [p']
         and the [p'] index list.  What is left is the passage from THAT type
         to the one the rule concludes at, which is the type level congruence
         for [tCase]; that, and its sort, is all (G8) asks for.  The
         transports of [case_side_conditions] and [case_branch_typing] from
         [p] to [p'] along [hp] are not part of it.  What (G8) supplies is the
         scrutinee retyped at the [p'] spine, which the rule does NOT carry
         because that premise would cost (O2) subject reduction at a case
         scrutinee. *)
```

</details>

<details>
<summary>Original line 959: Export the two comparison-mode instances of [cumulSpec0_typing]</summary>

```text
(* ------------------------------------------------------------------------ *)
(** ** The two exported milestones.

   Both are honest [Qed] derivations from the workhorse above; they carry
   [wf Σ], whose necessity is argued in the header comment. *)
(* ------------------------------------------------------------------------ *)

(* first milestone *)
```

</details>

<details>
<summary>Original line 985: The historical rule-by-rule dependency table is in [proof-commentary.md]</summary>

```text
(* ------------------------------------------------------------------------ *)
(** ** Which field closes which half (29 rules x 2 halves = 58 obligations).

   All 58 are closed, with no [admit] and with [cumulSpec0_typing] ending in
   [Qed].  A half marked [(Gn)] below is closed, and closed honestly, but its
   proof consumes field [Gn] of [cumul_typing_gaps], which is an argument of
   the lemma; every other half is proved from the branch's own metatheory
   alone:

     (G1) validity, now only through Typing/PCUICUnivInstanceCongr.v, at the
          three declaration cases 5, 6 and 8.  Cases 10, 12, 14, 17 and 18
          carry the sort of the relevant type in the rule instead, so no case
          reads validity directly
     (G2a)  iota: the substituted branch body has the case's type.  PROVED,
            in PCUICIotaTyping.v, from the constructor spine fact
            [branch_spine_subst_stmt], which is what the record carries
     (G2a') the same at an irrelevant type.  PROVED there too, from
            [iota_irrel_rhs_stmt]
     (G2b)  fix unfolding
     (G2c)  cofix unfolding under a case
     (G2d)  cofix unfolding under a projection
     (G2e)  projection: the argument has the projection's type.  PROVED there
            too, from [proj_arg_typing_stmt]
     (G4) substitution congruence for typed conversion, one hole
     (G5) the same congruence for a projection's type
     (G8) case 13 ([cumul_Case], right), likewise

   There is no field for [cumul_Ind] or [cumul_Construct]: neither carries an
   argument spine, so their right-hand sides are bare heads and the two halves
   close like case 8's.

     #   rule                left        right
     1   cumul_Trans         closed      closed
     2   cumul_Sym           closed      closed
     3   cumul_Refl          closed      closed
     4   cumul_Cumul         closed      closed
     5   cumul_Ind           closed      closed (the rule is BARE: no spine,
                                         so the right side is type_Ind at u'
                                         plus type_Cumul along the typed
                                         universe-instance congruence, exactly
                                         as at case 8)
     6   cumul_Construct     closed      closed (the same, with
                                         type_of_constructor; the derivation
                                         that sorts it is validity_Construct
                                         at the abstract instance)
     7   cumul_Sort          closed      closed
     8   cumul_Const         closed      closed (universe substitution and the
                                         typed universe-instance congruence)
     9   cumul_App           closed      (G4)   type_App at B{0:=u'}, then
                                         type_Cumul along the substitution
                                         congruence; inversion_Prod_codom and
                                         substitution0 supply the rest, so
                                         (G4) is the whole of what is missing
    10   cumul_Lambda        closed      closed (PCUICValidity.
                                         cumul_Lambda_right; the rule carries
                                         the codomain's sort, so this is
                                         context conversion and cumul_Prod)
    11   cumul_Prod          closed      closed (context conversion)
    12   cumul_LetIn         closed      closed (PCUICValidity.
                                         cumul_LetIn_right; the rule carries
                                         the codomain's sort and the wf_sort
                                         the cumul_zeta re-indexing wants
                                         comes from typing_wf_sort on it)
    13   cumul_Case          closed      (G8)   the two instantiated case
                                         contexts have to be related
                                         declaration by declaration, which is
                                         a substitution/spine lemma, and the
                                         conclusion type is built from p, so
                                         validity is wanted too
    14   cumul_Proj          closed      (G5)   the sort the two projection
                                         types are compared at is a premise of
                                         the rule, so (G5) is now the whole of
                                         what is missing.  Cases 5, 6 and 8
                                         are the only ones left that touch
                                         validity, and they touch it through
                                         the typed universe-instance
                                         congruence
    15   cumul_Fix           closed      closed
    16   cumul_CoFix         closed      closed
    17   cumul_beta          closed      closed (substitution0)
    18   cumul_zeta          closed      closed (substitution_let)
    19   cumul_rel           closed      closed (local weakening)
    20   cumul_iota_rel      closed      (G2a), PROVED from the spine fact:
                                         the substituted branch body,
                                         at the case's own type
    21   cumul_iota_irrel    closed      (G2a'), PROVED from the spine fact:
                                         the redex step; the arities
                                         agree, iota_red being taken at 0
    22   cumul_fix           closed      (G2b)  red_fix
    23   cumul_cofix_case    closed      (G2c)  red_cofix_case
    24   cumul_cofix_proj    closed      (G2d)  red_cofix_proj
    25   cumul_delta         closed      closed (universe substitution with
                                         the two weakenings)
    26   cumul_proj          closed      (G2e), PROVED from the spine fact:
                                         red_proj, which is all of it:
                                         the rule's premises are red_proj's
                                         verbatim
    27   cumul_PI            closed      closed
    28   cumul_η_fun         closed      closed
    29   cumul_η_record      closed      closed
*)
```

</details>

## PCUICTelescopeChain

[Current source](pcuic/theories/PCUICTelescopeChain.v)

<details>
<summary>Original line 2: Reduce [telescope_chain_app] to product injectivity along chains, rigid-head no-confusion, and sorting under lets</summary>

```text
(** * [telescope_chain_app] reduced to the conversion relation alone

    [PCUICIndSpine.telescope_chain_app] is validity's residue:
    [PCUICValidityFull.ind_params_of_telescope_chain] derives
    [IndParamsStatement] from it, and (G5) and (G2a) converge on it.  Its
    statement mentions a TELESCOPE, an [arity_spine] and a [rigid_concl], none
    of which
    is about conversion; what is actually open inside it is smaller and is
    about nothing else.  This file separates the two.

    ** The three facts left

    - [chain_rigid_not_tProd]: a sort, or an applied inductive, does not
      chain-convert to a product.  This is [chain_sort_not_prod] and
      [chain_sort_not_ind] of section 7 of PCUICPiInjectivity.v read at the
      two [rigid_concl] shapes at once.  PROVED, in
      Conversion/PCUICChainProdInj.v, by the same argument as
      [chain_tProd_inj] and on strictly fewer hypotheses: no relations are
      accumulated, only the shape, so (O3) is not used.
    - [chain_tProd_inj]: injectivity of [tProd] along a conversion chain, on
      the domain and on the codomain.  This is what section 6 of
      PCUICPiInjectivity.v inverts one step of, and section 8 of that file
      says where the induction breaks.  PROVED, in
      Conversion/PCUICChainProdInj.v, by the route the next paragraph
      describes, and at no new open statement: what it costs beyond the root
      set is (O8) restricted to two TYPES compared at a sort, which
      Conversion/PCUICAlgoConvSubst.v and Conversion/PCUICAlgoConvSym.v
      already assume.
    - [letin_sort_inv]: a [tLetIn] typed at a SORT has its body typed at a
      sort in the extended context.  This is the one fact the [tLetIn] binder
      of a telescope needs and the one PCUICRecordEta.v's [pt_letin] carries
      its premises for.  It is no-confusion of the same kind: [type_LetIn]
      concludes at [tLetIn na b B A], so a sorting of the [tLetIn] only
      chain-connects to the body's type.  The DECLARATION's judgement, by
      contrast, IS invertible, and [PCUICValidity.inversion_LetIn_decl]
      inverts it.  PROVED below as [letin_sort_inv_of], from [wf Σ] ALONE:
      the sort chain of the [tLetIn] is moved to the zeta-reduct by
      [cumul_zeta], weakened under the let binder, and closed by the
      let-expansion conversion [let_unfold_conv], which is an instance of
      substitution congruence ([typing_subst_congr]).  It used to take
      [cumul_typing_gaps] as well, to retype the body along that chain.  It
      no longer does: the chain is read off the derivation by
      [letin_type_cumul_path] as a DECORATED path, each step carrying the
      typing of its target that [type_Cumul] already supplies, and the three
      steps the proof appends are sorted by hand
      ([PCUICValidity.type_LetIn_sort] for the [tLetIn] itself,
      [substitution_let] and weakening for the expanded source).  So this is
      no longer one of the facts [telescope_chain_app] is conditional on.

    None of the three mentions a telescope, a spine, a declaration or an
    [arity_spine].  Everything else [telescope_chain_app] asks for is
    discharged below: the typings the two [arity_spine] binder constructors
    carry, the retyping of the argument at the domain the telescope actually
    presents, the substitution of the codomain relation, and the [tLetIn]
    step, which is [cumul_zeta] read backwards.

    ** What this does and does not settle

    It does not prove [telescope_chain_app]; it says what proving it costs.

    [telescope_chain_app] is PROVED, in PCUICInjectivity.v as
    [telescope_chain_app_of_inj], from the injectivity of the type
    constructors, Property 1 of Meven Lennon-Bertrand's "What Does It Take
    to Certify a Conversion Checker?" (FSCD 2025), and by a route that
    uses NONE of the three facts above: not [chain_tProd_inj], not
    [chain_rigid_not_tProd], not [letin_sort_inv].  It accumulates the chain
    ALREADY SUBSTITUTED, so no relation ever has to move between contexts,
    and the let binders of a telescope are sorted from their own SHAPE rather
    than from [letin_sort_inv].  The first two of the three are proved there
    as well, and also without (O8) and without (O3); the third is proved in
    this file.

    The other route, through (O8) at a sort index and (O3), is the one
    Conversion/PCUICChainProdInj.v takes.

    ** The decorated walk

    [telescope_chain_app_sorted_of] is the same walk on DECORATED paths, and
    it takes no endpoint typing at all.  What [cumul_typing_gaps] was for, in
    both this file and the statement, is discovering that the TARGET of a
    chain step is a type, which is what [type_Cumul] wants when a term is
    transported along the step.  A path that carries those sortings needs
    nothing discovered, and one read off a typing derivation carries them for
    free.  So the decorated theorem's premises are rigid-head no-confusion
    and [TypedProductPathInjectivity], the decorated form of
    [chain_tProd_inj], and nothing else; the telescope's own sorting becomes
    a premise, since the decoration covers targets only, and every caller has
    it.  [telescope_chain_app_of_sorted] recovers the undecorated statement
    from it at the price of decorating the incoming chain, which is the same
    [cumul_typing_gaps] the undecorated proof paid, and there is no converse.

    This matters because the alternative route to the constructor spine, and
    with it to (G2a), runs through deep normalization, and soundness must not
    rest on a normalization argument.  What is still conditional on the
    decorated route is the decorated injectivity alone. *)
```

</details>

## PCUICAlgoConvCompleteness

[Current source](pcuic/theories/Conversion/PCUICAlgoConvCompleteness.v)

<details>
<summary>Original line 2: Completeness of conversion by recursion following normalization and type-directed comparison</summary>

```text
(** * Completeness of the algorithmic conversion

    [CompleteStatement]: a declarative conversion [cumulSpec0] is an
    algorithmic one, [conv_check].  Together with the soundness of
    PCUICAlgoConvSound.v it is the coincidence of the two relations.

    ** The route, after Lennon-Bertrand

    The proof follows "What Does It Take to Certify a Conversion Checker?"
    (FSCD 2025).  There, completeness is not an induction on the declarative
    derivation, whose rules [cumul_Sym], [cumul_Trans] and [cumul_Cumul] have
    no algorithmic counterpart.  It is a recursion that follows the
    algorithm: reduce the type and both terms to weak head normal form,
    dispatch on the shape of the type, and recurse on components that are
    declaratively convertible because the declarative relation is INVERTIBLE
    at weak head normal forms.  Three inversion properties of the
    specification carry that:

    - Property 1, injectivity and no-confusion of the type constructors:
      [PCUICNormalInjectivity.DeepTypeCtorInjStatement];
    - Property 4, the same at the canonical inhabitants of an inductive type:
      [CanonicalNeutralStatement], [ConstructorInjStatement] and
      [CoFixInjStatement] below;
    - Property 7, inversion of a conversion between two neutrals into a
      spine of declarative comparisons: [NeutralInversionStatement], over the
      declarative neutral relation [decl_ne].

    The recursion terminates because it follows a DEEP NORMALIZATION
    derivation, Property 11, which is [PCUICNormal.DeepNormalizationIn]: every
    component the algorithm compares, including the types it compares
    inferred types against, has its own sub-derivation there.

    ** Where each property is restricted

    Property 7 and Property 4 are stated only where the algorithm consults
    them: at a relevant weak head normal type that is neither a product nor a
    record.  At a product the algorithm eta expands, at a record it compares
    projections, and at an irrelevant type it accepts; there the inversions
    are false (two distinct variables of a record type with no fields, or of
    a proposition, are convertible) and are not needed.

    ** Standing restrictions on declarations

    A [conv_spine] crosses a let binder with a comparison of the let and its
    zeta reduct, which the recursion cannot supply for a telescope that no
    derivation normalizes.  So the telescopes the whnf rules walk are
    let-free: inductive arities ([PCUICTypeJoin.ind_telescope_let_free]),
    constructor argument contexts ([ctor_args_let_free]) and the types of
    cofixpoints ([CoFixTypesPiStatement]).  Lean's kernel checks the first two
    syntactically as telescopes of products, and Lean has no cofixpoints.

    ** Status

    [complete] proves [CompleteStatement] with no admitted step.
    Its hypotheses are the section contexts of [Cases]: the normalization
    assumption, the typing gaps, the three inversion properties and the
    uniqueness of types ([DeepTypeAgree], [DeepProofAgree]) above, the
    let-free restrictions and the two record telescope facts shared with
    soundness.  [CaseContextsConvStatement], the movement of the predicate
    and branch contexts of a match along a predicate conversion, is proved
    in section [Cases] as [case_contexts_conv], from the substitution and
    universe instance congruences of Typing/PCUICSubstCongr.v and
    Conversion/PCUICChainProdInj.v.  The inversion properties 4 and 7 are
    proved from binary deep normalization in PCUICAlgoConvInversion.v,
    uniqueness of types in PCUICDeepTypeJoin.v, and the former states
    [coincidence], both directions, without any of them. *)
```

</details>

## PCUICDeepTypeJoin

[Current source](pcuic/theories/Conversion/PCUICDeepTypeJoin.v)

<details>
<summary>Original line 2: Derive type agreement using active deep normalization</summary>

```text
(** * Uniqueness of types from deep normalization

    [PCUICTypeJoin.deep_type_agree_of] proves [DeepTypeAgree], uniqueness of
    types, from four facts about conversion chains and applied inductives:
    [chain_sort_compare], [chain_tProd_inj], [ind_chain_collapse_stmt] and
    [ind_type_inj].  PCUICTypeJoin.v proves them from the legacy weak head
    presentation.  This file proves them from the active one: deep
    normalization ([DeepNormalizationIn]) reduces every node of a chain to a
    weak head normal form, [deep_whnf_unique] makes that form unique, and
    Property 1 ([DeepTypeCtorInjStatement]) carries a shape invariant across
    each step.  [deep_proof_agree] then follows from uniqueness of types and
    injectivity of sorts. *)
```

</details>

## PCUICAlgoConvInversion

[Current source](pcuic/theories/Conversion/PCUICAlgoConvInversion.v)

<details>
<summary>Original line 2: Derive canonical and neutral inversion from binary deep normalization and uniqueness of normal forms</summary>

```text
(** * The inversion properties 4 and 7 from binary deep normalization

    [PCUICAlgoConvCompleteness.complete] takes the inversion
    properties of Lennon-Bertrand (FSCD 2025) as hypotheses: Property 7,
    [NeutralInversionStatement], and Property 4, [CanonicalNeutralStatement],
    [ConstructorInjStatement] and [CoFixInjStatement].  This file proves the
    four of them from [PCUICNormal.DeepNormalizationIn] and the uniqueness
    of normal forms ([PCUICNormalDet]), together with soundness and
    completeness of the deep comparison of types and the move of the weak
    head judgments along a conversion of the context, and states the
    coincidence of the algorithm with the declarative conversion.

    ** The route, after the POPL artifact

    The artifact behind "Consolidating Equality in a Proof Irrelevant
    Universe" derives these inversions from two facts: a declarative
    conversion normalizes both sides to the SAME normal form (its [DeclToDn],
    here the binary field [deep_conv_normalization_in]), and two derivations
    with equal normal forms have declaratively related subjects (its
    [toConv], here [normal_derivation_to_conv]).  The second is an induction
    over the left derivation, inverting the right one at each normal form.
    The right derivation lives in any context the left one is below
    ([ctx_move]); the conclusion is a conversion in the left context, at the
    left derivation's own type and sort, re-indexed by the unary field and
    uniqueness ([sorts_agree]).  Term judgments take the conversion of the
    two expected types as an input, which their type clause supplies to the
    consumers; spines relate the two argument lists along the left telescope
    only ([spine_rel]), the recorded domain normal forms standing in for
    injectivity of products; neutrals conclude [decl_ne] when the right
    neutral is known neutral in the left context, which the consumers know.
    No injectivity of type constructors and no uniqueness of types is used.

    The inversion properties then read the normal forms: at a rigid relevant
    type a weak head normal term is neutral exactly when its normal form is,
    and a constructor or cofixpoint application has a normal form with the
    same head.  A normalization of a type as a term at a sort is one of it
    as a type with the same normal form ([deep_normal_sort_type]), which
    turns the binary field into completeness of the type comparison
    ([deep_type_comparison_complete]); with soundness it decides the test of
    an irrelevant match on both sides of a context move, so the weak head
    judgments move ([weak_head_move]), which completeness takes as a
    parameter. *)
```

</details>
