(* Distributed under the terms of the MIT license. *)
(** LEGACY PRESENTATION. The metatheory below concerns the former strategy,
    which treats every case on a neutral scrutinee as neutral and restricts
    irrelevant iota to constructor scrutinees. It does not establish properties
    of the corrected mutual presentation in PCUICNormal.v. Kept explicitly
    separate while that presentation's metatheory is developed. In particular,
    arbitrary-renaming stability below does not carry over to deep-normal-form
    disequality tests. *)
(** * Weak head normal forms and a DETERMINISTIC weak head reduction.

    Upstream's [PCUICNormal.v] and [safechecker/PCUICSafeReduce.v] are not on
    this branch.  This file is the part of them the typed conversion needs.

    ** Why a strategy rather than confluence

    The algorithmic conversion of [Conversion/PCUICAlgoConv.v] reduces the type
    and both terms to weak head normal form before comparing them ([cc_red]).
    For that to determine anything, a term must have at most ONE weak head
    normal form.  There are two ways to get that:

    - confluence of [red1], which on this branch means local confluence plus
      Newman's lemma over the normalization assumption of [PCUICSN.v], i.e. a
      critical-pair analysis over all thirty rules of [red1];
    - fixing a strategy, so that reduction is deterministic and uniqueness is
      immediate.  This is what [logrel-mltt] does and what this file does.

    [whred1] is a SUB-RELATION of [red1]: everything it does is a legitimate
    reduction ([whred1_red1]), it never reduces under a binder, and from any
    term at most one step is possible ([whred1_det]).  A [whnf] does not step
    at all ([whnf_whred1]), so a term has at most one weak head normal form.

    ** How [whred1] restricts [red_iota_irrel]

    [red_iota_irrel], the rule that computes a match whose SCRUTINEE has an
    irrelevant type, IS a strategy step here, in a restricted form:
    [wh_iota_irrel] fires only on a CONSTRUCTOR spine.

    The rule cannot be taken verbatim: [red_iota_irrel] applies to an
    arbitrary scrutinee, so as stated it overlaps with the [wh_case]
    congruence and with [wh_cofix_case], and no deterministic relation can
    contain it.  Nor can it be dropped, and that is worth spelling out,
    because the tempting argument for dropping it is WRONG.  The argument says
    that proof irrelevance is not a reduction in the operational sense, the
    algorithmic conversion handling it at the comparison layer in [cd_PI].
    But [cd_PI] asks that the type OF THE COMPARISON be irrelevant, whereas
    [cumul_iota_irrel] asks that the type of the SCRUTINEE be irrelevant and
    says nothing about the type of the match.  Where the scrutinee is
    irrelevant and the [tCase] itself is RELEVANT, [cd_PI] does not apply at
    all and the match genuinely has to compute: it projects the fields of the
    single constructor out of the scrutinee, which is sound precisely because
    a proposition has one constructor, so no case analysis is performed.
    Without the rule, a well typed [tCase] on a constructor spine of
    irrelevant type would be neither reducible ([wh_iota] asks for a RELEVANT
    scrutinee type) nor a normal form.

    So the restriction is about determinism only, and it is the least one that
    buys it.  Firing at a constructor spine is disjoint from [wh_case] because
    a constructor spine does not step, from [wh_cofix_case] by the head, and
    from [wh_iota] by the operational selector, which is [Some Relevant] there
    and not here.  Restricting instead to a
    scrutinee in weak head normal form would NOT do: a neutral scrutinee of
    irrelevant type makes the match itself neutral by [whne_tCase], and the
    rule would then apply to a normal form.

    The rule does NOT ask that the [tCase]'s own type be relevant.  It is
    sound without it, [red_iota_irrel] carrying no such premise, and it must
    not ask for it: what the rule is here for is that a well typed match on a
    constructor spine of irrelevant type always steps, whatever the relevance
    of the match.

    [wh_proj] needs no companion: unlike [wh_iota] it carries no relevance
    premise, so a well typed projection on a constructor spine fires whether
    the record's type is relevant or not, and there is no unclassified shape
    at [tProj].

    ** How determinism is arranged

    Every redex rule requires its head to be a VALUE, and every congruence rule
    requires its head to STEP.  Since a value never steps, the two are
    disjoint and no rule needs a negative side condition, with one exception:
    [whne_tApp] excludes a fix-headed function, because a fix application is
    covered by [whne_tFixApp] alone.  Without that exclusion a fix awaiting its
    last argument would be neutral while the application that supplies a
    constructor for that argument reduces. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICCumulativitySpec PCUICTyping
     PCUICReduction PCUICGlobalEnv PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".

Implicit Types (cf : checker_flags).

(** [PCUICWcbvEval.v], where these two live upstream, is not in this build. *)
Definition isFix (t : term) :=
  match t with tFix _ _ => true | _ => false end.

Definition isFixApp (t : term) := isFix (head t).

(* ========================================================================== *)
(** * Neutral and normal terms                                                *)
(* ========================================================================== *)

Section Normal.
Context {cf : checker_flags} (Σ : global_env_ext).

(** A NEUTRAL term: one whose evaluation is blocked on a variable, an opaque
    constant, or a stuck fixpoint.  Indexed by the local context, because
    whether a [tRel] is blocked depends on whether it has a body there. *)
Inductive whne (Γ : context) : term -> Type :=
| whne_tRel i :
    option_map decl_body (nth_error Γ i) = Some None -> whne Γ (tRel i)
| whne_tConst c u decl :
    declared_constant Σ c decl -> decl.(cst_body) = None -> whne Γ (tConst c u)
| whne_tApp f a :
    whne Γ f -> isFixApp f = false -> whne Γ (tApp f a)

(** A stuck fixpoint, in the four ways it can be stuck: no unfolding, too few
    arguments, a recursive argument that is itself neutral, or an IRRELEVANT
    recursive declaration.  The fourth reads its relevance where
    [PCUICNormal.dn_whne_fix_irrel] reads it, off the inductive of the
    recursive argument in the fixpoint's declared telescope, so it is a
    function of [mfix] and [idx] alone.  It needs no normal form premise on
    the argument: [wh_fix] and [wh_fix_arg] both select on the SAME selector
    at [Some Relevant], so neither fires here whatever the argument does. *)
| whne_tFix_undef mfix idx args :
    unfold_fix mfix idx = None -> whne Γ (mkApps (tFix mfix idx) args)
| whne_tFix_short mfix idx args narg fn :
    unfold_fix mfix idx = Some (narg, fn) ->
    nth_error args narg = None ->
    whne Γ (mkApps (tFix mfix idx) args)
| whne_tFix_stuck mfix idx args narg fn a :
    unfold_fix mfix idx = Some (narg, fn) ->
    nth_error args narg = Some a -> whne Γ a ->
    whne Γ (mkApps (tFix mfix idx) args)
| whne_tFix_irrel mfix idx args narg fn a :
    unfold_fix mfix idx = Some (narg, fn) ->
    nth_error args narg = Some a ->
    fix_relevance Σ mfix idx = Some Irrelevant ->
    whne Γ (mkApps (tFix mfix idx) args)

(** A match is blocked on its scrutinee only when it is RELEVANT; the
    irrelevant ones are covered by the two rules below, which mirror
    [PCUICNormal.dn_whne_case_irrel] and [dn_whne_case_empty]. *)
| whne_tCase ci p c brs T :
    typing Σ Γ c T ->
    inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
    whne Γ c -> whne Γ (tCase ci p c brs)

(** An irrelevant singleton match whose deep test REJECTS: it does not fire,
    and no congruence applies to it, so it is stuck.  Note that the scrutinee
    need not be neutral; what blocks the match is the failed comparison of the
    two types, not the shape of the proof. *)
| whne_tCase_irrel ci p c brs (d : irrelevant_case_data Σ Γ ci p c brs) nl nr :
    deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort) ->
    deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort) ->
    normal_form_eqb Σ nl nr = false ->
    whne Γ (tCase ci p c brs)

(** An irrelevant match on an EMPTY inductive: there is no branch to project
    out of, so [wh_iota_irrel] has no reduct to offer and the match is
    stuck. *)
| whne_tCase_empty ci p c mdecl idecl indices :
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    idecl.(ind_ctors) = [] ->
    typing Σ Γ c (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    inductive_relevance Σ ci.(ci_ind) = Some Irrelevant ->
    whne Γ (tCase ci p c [])
| whne_tProj p c : whne Γ c -> whne Γ (tProj p c)

(** A WEAK HEAD NORMAL FORM: a neutral term, or a value, i.e. a term whose head
    former is a canonical one.  A [tCoFix] application is a value: it is only
    unfolded when a [tCase] or a [tProj] demands it, and those are the
    [wh_cofix_*] rules, not a step of the cofix itself. *)
with whnf (Γ : context) : term -> Type :=
| whnf_ne t : whne Γ t -> whnf Γ t
| whnf_tSort s : whnf Γ (tSort s)
| whnf_tProd na A B : whnf Γ (tProd na A B)
| whnf_tLambda na A t : whnf Γ (tLambda na A t)
| whnf_tInd i u args : whnf Γ (mkApps (tInd i u) args)
| whnf_tConstruct i k u args : whnf Γ (mkApps (tConstruct i k u) args)
| whnf_tCoFix mfix idx args : whnf Γ (mkApps (tCoFix mfix idx) args).

Derive Signature for whne.
Derive Signature for whnf.

Scheme whne_rect' := Induction for whne Sort Type
  with whnf_rect' := Induction for whnf Sort Type.
Combined Scheme whne_whnf_mutrect from whne_rect', whnf_rect'.

End Normal.

(** Uniqueness of the relevance of a term: it cannot have both a relevant and
    an irrelevant type.  It is a hypothesis wherever it is needed, since the
    files that need it are upstream of the one that proves it.

    PROVED, in PCUICRelevanceUnique.v as [relevance_exclusive_of_agree], from
    UNIQUENESS OF TYPES ([PCUICNormalComplete.DeepTypeAgree], which the deep
    layer already assumes for comparison completeness) and from the
    injectivity of the type constructors.  Uniqueness of types puts the two
    types at one sort, and injectivity says the relevance of the sort a type
    inhabits does not depend on the derivation.  So this is not an
    independent assumption, and since uniqueness of types is itself proved,
    in PCUICTypeJoin.v, it is [relevance_exclusive_closed] there: the global
    residues, Property 1 and the let-free restriction on declared arities.

    Determinism, the no step theorem and weak head uniqueness do NOT use it:
    the rules select on [inductive_relevance] and [fix_relevance], which
    are functions of the case info and of the fixpoint's declaration, so the
    rules that could overlap are separated by a syntactic disjointness rather
    than by a semantic one.  What still uses it is COMPLETENESS, which has to
    read the operational selector off the semantic certificate the
    declarative rules carry, and that is the direction relevance uniqueness is
    genuinely needed in. *)
Definition relevance_exclusive `{checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ a T T', typing Σ Γ a T -> typing Σ Γ a T' ->
    is_relevant typing Σ Γ T -> is_irrelevant typing Σ Γ T' -> False.

(** The SEMANTIC reading of the operational selector: an applied inductive
    whose declaration announces [Relevant] is a relevant type.  The rules of
    this file now read relevance where PCUICNormal.v reads it, off the
    declaration, so this is the one statement that has to turn that reading
    back into the [is_relevant] certificate.

    It is needed in exactly one place, [whred1_red1], because [red1]'s
    [red_iota_rel] asks for the certificate and a raw strategy step has
    nothing but its own premises to hand.  Every other consumer of [wh_iota]
    is working inside a typing derivation and gets the certificate from the
    typed parameter and index spine of [type_Case], through
    [PCUICNormalCaseRelevance.case_inductive_relevance], at the indices IT
    chose rather than at the ones the rule chose.  Carrying the certificate in
    the rule instead was what forced [relevance_indices_independent] on (O2).

    This says nothing about reduction: it says that the sort of an applied
    inductive has the relevance its declaration announces.

    PROVED, in PCUICInjectivity.v as [ind_relevance_certificate_of_inj], from
    the injectivity of the type constructors and validity, and from nothing
    else; section 11 of that file's header explains the route. *)
Definition ind_relevance_certificate `{checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ ind u args w,
    typing Σ Γ w (mkApps (tInd ind u) args) ->
    inductive_relevance Σ ind = Some Relevant ->
    is_relevant typing Σ Γ (mkApps (tInd ind u) args).

(** The converse reading, at the FIXPOINT: from the semantic certificate the
    declarative [cumul_fix] carries to the operational selector [wh_fix] now
    asks for.  This direction is the harder one, and it is where the
    coincidence of the two presentations really costs something: the rule's
    [Targ] is any type the recursive argument was assigned, while the selector
    reads the inductive off the fixpoint's DECLARED telescope, so the two
    agree only once the relevance of a type is known to be independent of
    which type the argument was given.  That independence is the relevance
    uniqueness this branch parks; [relevance_exclusive] is half of it.

    PROVED, in PCUICInjectivity.v as [fix_relevance_certificate_closed], from
    [relevance_exclusive] and the file's global residues: the
    argument's declared type is an applied inductive and is a type at the sort
    its declaration announces, so an irrelevant declaration would make the
    argument inhabit an irrelevant type as well as the relevant one the rule
    gave it.  The dependence on [relevance_exclusive] is not an artefact: it
    is what the statement says.  [fix_arg_ind_type], which the argument
    needs, is itself proved there, in section 17. *)
Definition fix_relevance_certificate `{checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ mfix idx args narg fn arg Targ T,
    typing Σ Γ (mkApps (tFix mfix idx) args) T ->
    unfold_fix mfix idx = Some (narg, fn) ->
    nth_error args narg = Some arg ->
    typing Σ Γ arg Targ -> is_relevant typing Σ Γ Targ ->
    fix_relevance Σ mfix idx = Some Relevant.

(* ========================================================================== *)
(** * The deterministic weak head reduction                                   *)
(*                                                                            *)
(*  A sub-relation of [red1].  The redex rules are exactly [red1]'s, minus     *)
(*  [red_iota_irrel] (see the header) and minus every congruence that would    *)
(*  reduce under a binder or inside a fixpoint's definitions.  The three       *)
(*  congruences that remain walk the spine of an elimination.                  *)
(* ========================================================================== *)

Reserved Notation " Σ ;;; Γ |- t ⇝w u " (at level 50, Γ, t, u at next level).

Inductive whred1 `{checker_flags} (Σ : global_env_ext) (Γ : context)
  : term -> term -> Type :=

(* --- redexes whose head is a value -------------------------------------- *)

| wh_beta na A b a :
    Σ ;;; Γ |- tApp (tLambda na A b) a ⇝w b {0 := a}

| wh_zeta na b B t :
    Σ ;;; Γ |- tLetIn na b B t ⇝w t {0 := b}

| wh_rel i body :
    option_map decl_body (nth_error Γ i) = Some (Some body) ->
    Σ ;;; Γ |- tRel i ⇝w lift0 (S i) body

| wh_delta c decl body u :
    declared_constant Σ c decl -> decl.(cst_body) = Some body ->
    Σ ;;; Γ |- tConst c u ⇝w subst_instance u body

(* The typing premise is PINNED to the inductive application the predicate
   determines, exactly as [cumul_iota_rel] pins it, and not taken at a type
   [T] of the rule's own choosing.  Nothing is lost: in a well typed [tCase]
   the scrutinee HAS this type, by [type_Case].

   Relevance is read the way [PCUICNormal.dn_iota] reads it, off the
   inductive's declaration, so it is a function of [ci] alone.  That is what
   keeps this rule disjoint from [wh_iota_irrel], which does not constrain the
   scrutinee's shape.  The semantic certificate
   [cumul_iota_rel] wants is NOT carried here: it is rebuilt where the rule is
   consumed, from the typed parameter and index spine of [type_Case], by
   [PCUICNormalCaseRelevance.case_inductive_relevance].  Carrying it here
   instead was what forced [relevance_indices_independent] on (O2), since the
   rule pinned it at the indices IT chose and [cumul_iota_rel] wants it at the
   ones the typing derivation chose. *)
| wh_iota ci c u args p brs br indices :
    typing Σ Γ (mkApps (tConstruct ci.(ci_ind) c u) args)
           (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
    nth_error brs c = Some br ->
    #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
    Σ ;;; Γ |- tCase ci p (mkApps (tConstruct ci.(ci_ind) c u) args) brs
           ⇝w iota_red ci.(ci_npar) p args br

(* SINGLETON ELIMINATION at an irrelevant scrutinee, in the shape
   [PCUICNormal.dn_iota_irrel] gives it: all the side conditions the rule used
   to carry as separate premises are the fields of [irrelevant_case_data], and
   the guard is the DEEP NORMAL FORM test rather than a declarative conversion
   between the return type and the branch type.

   Two things change with it, and both are deliberate.  The scrutinee is no
   longer required to be a CONSTRUCTOR SPINE: the reduct projects out of [c]
   whatever [c] is, which is what makes the rule the operational test of the
   POPL 27 artifact rather than an iota step.  And the guard is decidable,
   where the conversion premise it replaces was not.  See deep-normalization.md
   and Conversion/PCUICNormalBridge.v, which measured this as the difference
   between the two presentations. *)
| wh_iota_irrel ci p c brs (d : irrelevant_case_data Σ Γ ci p c brs) nl nr :
    deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort) ->
    deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort) ->
    normal_form_eqb Σ nl nr = true ->
    Σ ;;; Γ |- tCase ci p c brs ⇝w ic_reduct d

| wh_cofix_case ci p mfix idx args narg fn brs T :
    typing Σ Γ (mkApps (tCoFix mfix idx) args) T ->
    inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
    unfold_cofix mfix idx = Some (narg, fn) ->
    Σ ;;; Γ |- tCase ci p (mkApps (tCoFix mfix idx) args) brs
           ⇝w tCase ci p (mkApps fn args) brs

| wh_cofix_proj p mfix idx args narg fn :
    unfold_cofix mfix idx = Some (narg, fn) ->
    Σ ;;; Γ |- tProj p (mkApps (tCoFix mfix idx) args) ⇝w tProj p (mkApps fn args)

| wh_proj p args u arg :
    nth_error args (p.(proj_npars) + p.(proj_arg)) = Some arg ->
    Σ ;;; Γ |- tProj p (mkApps (tConstruct p.(proj_ind) 0 u) args) ⇝w arg

(** The fixpoint fires at the SMALLEST spine that can fire it, the one whose
    last argument is the recursive one.  Stated at a larger spine the rule
    would overlap with [wh_app], since [mkApps f (args ++ [a])] is
    [tApp (mkApps f args) a]. *)
| wh_fix mfix idx args a narg fn Targ :
    unfold_fix mfix idx = Some (narg, fn) ->
    #|args| = narg ->
    (* The OPERATIONAL selector, as in [PCUICNormal.dn_fix]: the relevance of
       the inductive of the recursive argument in the DECLARED telescope.  It
       is what makes this rule disjoint from [whne_tFix_irrel], and unlike the
       certificate below it does not depend on which type the argument was
       assigned. *)
    fix_relevance Σ mfix idx = Some Relevant ->
    isConstruct_app a = true ->
    (* the structural argument is the last one, and its type is what has to be
       relevant, as in [cumul_fix] *)
    typing Σ Γ a Targ ->
    is_relevant typing Σ Γ Targ ->
    Σ ;;; Γ |- tApp (mkApps (tFix mfix idx) args) a ⇝w mkApps fn (args ++ [a])

(* --- congruences, on the spine of an elimination ------------------------- *)

(** Reducing the recursive argument of a fixpoint that is waiting for it.  This
    is the one step that is not leftmost, and it is what makes the strategy
    complete for fixpoints: [red_fix] demands [is_constructor narg args]
    syntactically, so the recursive argument has to be exposed first. *)
| wh_fix_arg mfix idx args a a' narg fn Targ :
    unfold_fix mfix idx = Some (narg, fn) ->
    #|args| = narg ->
    typing Σ Γ a Targ ->
    fix_relevance Σ mfix idx = Some Relevant ->
    Σ ;;; Γ |- a ⇝w a' ->
    Σ ;;; Γ |- tApp (mkApps (tFix mfix idx) args) a
           ⇝w tApp (mkApps (tFix mfix idx) args) a'

| wh_app f f' a :
    Σ ;;; Γ |- f ⇝w f' -> Σ ;;; Γ |- tApp f a ⇝w tApp f' a

(** The scrutinee congruence is likewise restricted to a RELEVANT match.  At
    an irrelevant one the match itself either fires by [wh_iota_irrel] or is
    neutral by [whne_tCase_irrel], whatever the scrutinee does; walking into
    the scrutinee there would reintroduce the overlap. *)
| wh_case ci p c c' brs T :
    typing Σ Γ c T ->
    inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
    Σ ;;; Γ |- c ⇝w c' -> Σ ;;; Γ |- tCase ci p c brs ⇝w tCase ci p c' brs

| wh_proj_c p c c' :
    Σ ;;; Γ |- c ⇝w c' -> Σ ;;; Γ |- tProj p c ⇝w tProj p c'

where " Σ ;;; Γ |- t ⇝w u " := (whred1 Σ Γ t u).

Derive Signature for whred1.

(* ========================================================================== *)
(** * Soundness: every strategy step is a reduction step                      *)
(* ========================================================================== *)

Section Sound.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** [wh_iota_irrel] now guards on the DEEP TEST, while [red_iota_irrel] still
    guards on a declarative conversion between the two types.  Mapping one
    onto the other is exactly [PCUICNormal.DeepTypeComparisonSound], the
    soundness half of the equi-normalization bridge; it is an open statement,
    so it is a hypothesis here.  Every other rule embeds unconditionally, as
    it did before. *)
Context (hDeepSound : DeepTypeComparisonSound Σ).

(** [wh_iota] does not carry the [is_relevant] certificate [red_iota_rel] asks
    for, so it is rebuilt here from the operational selector. *)
Context (hIndRel : ind_relevance_certificate Σ).

(** [red1]'s congruence for an application reduces the head, so a step inside
    the last argument of a spine has to be rebuilt as [app_red_r]. *)
Lemma whred1_red1 {Γ t v} : Σ ;;; Γ |- t ⇝w v -> red1 Σ Γ t v.
Proof using hDeepSound hIndRel.
  induction 1.
  - (* wh_beta *) apply red_beta.
  - (* wh_zeta *) apply red_zeta.
  - (* wh_rel *) now apply red_rel.
  - (* wh_delta *) now eapply red_delta.
  - (* wh_iota: the certificate comes from the selector *)
    eapply red_iota_rel; tea. now eapply hIndRel.
  - (* wh_iota_irrel.  The data supplies every premise of [red_iota_irrel]
       with [params] instantiated to [p.(pparams)]; the conversion premise is
       what the deep test buys through [hDeepSound]. *)
    eapply (red_iota_irrel _ _ ci d.(ic_mdecl) d.(ic_idecl) d.(ic_cdecl)
              p.(pparams) d.(ic_indices) c p brs d.(ic_branch) d.(ic_sort)).
    + exact d.(ic_scrutinee).
    + exact d.(ic_irrelevant).
    + rewrite d.(ic_one_constructor). reflexivity.
    + exact (f_equal (fun bs => nth_error bs 0) d.(ic_one_branch)).
    + exact (hDeepSound _ _ _ _ _ _ d0 d1 e).
  - (* wh_cofix_case *) now eapply red_cofix_case.
  - (* wh_cofix_proj *) now eapply red_cofix_proj.
  - (* wh_proj *) now eapply red_proj.
  - (* wh_fix *)
    assert (espine : tApp (mkApps (tFix mfix idx) args) a
                     = mkApps (tFix mfix idx) (args ++ [a]))
      by (rewrite mkApps_app //).
    rewrite espine.
    assert (hn : narg = #|args|) by (symmetry; assumption).
    assert (hnth : nth_error (args ++ [a]) narg = Some a)
      by (rewrite nth_error_app2; [lia|]; rewrite hn Nat.sub_diag //).
    eapply red_fix; tea.
    unfold is_constructor. rewrite hnth //.
  - (* wh_fix_arg *) now apply app_red_r.
  - (* wh_app *) now apply app_red_l.
  - (* wh_case *) now apply case_red_discr.
  - (* wh_proj_c *) now apply proj_red.
Qed.

End Sound.

(* ========================================================================== *)
(** * Values do not step                                                      *)
(*                                                                            *)
(*  Every redex rule of [whred1] requires a value in head position, so these   *)
(*  are what make the redex rules and the congruences disjoint.  They are      *)
(*  stated on a spine, and proved by induction on it from the right, since     *)
(*  [mkApps f (args ++ [a])] is [tApp (mkApps f args) a] and the congruence     *)
(*  rules are stated on [tApp].                                                *)
(* ========================================================================== *)

Section NoStep.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** Inversion of a step at an application: the head is a lambda, or a fixpoint
    waiting for its last argument, or the head itself steps. *)
Lemma whred1_tApp_inv {Γ f a v} :
  Σ ;;; Γ |- tApp f a ⇝w v ->
  (∑ na A b, f = tLambda na A b)
  + (∑ mfix idx args narg fn,
       (f = mkApps (tFix mfix idx) args)
       × (unfold_fix mfix idx = Some (narg, fn)) × (#|args| = narg))
  + (∑ f', Σ ;;; Γ |- f ⇝w f').
Proof using Type.
  intro h. depelim h.
  - left; left. now do 3 eexists.
  - left; right. now do 5 eexists.
  - left; right. now do 5 eexists.
  - right. now eexists.
Qed.

(** The head former of a term that steps is never a canonical one.  Proved once,
    by induction on the derivation, and every "this spine does not step" fact
    below is an instance: [head] is stable under application
    ([head_mkApps]), which is exactly what the congruence cases need. *)
Definition value_former (t : term) : bool :=
  match t with
  | tConstruct _ _ _ | tCoFix _ _ | tInd _ _
  | tSort _ | tProd _ _ _ => true
  | _ => false
  end.

Definition value_head (t : term) : bool := value_former (head t).

Lemma whred1_not_value_head {Γ t v} : Σ ;;; Γ |- t ⇝w v -> value_head t = false.
Proof using Type.
  induction 1; unfold value_head in *;
    rewrite ?head_tapp ?head_mkApps //=.
Qed.

Lemma value_head_mkApps {f args} : ~~ isApp f -> head (mkApps f args) = f.
Proof using Type.
  intro hf. rewrite head_mkApps /head /decompose_app atom_decompose_app //.
Qed.

Lemma whred1_mkApps_nostep {Γ f args v} :
  ~~ isApp f -> value_former f = true ->
  Σ ;;; Γ |- mkApps f args ⇝w v -> False.
Proof using Type.
  intros hf hv h.
  pose proof (e := whred1_not_value_head h).
  unfold value_head in e. rewrite (value_head_mkApps hf) in e.
  congruence.
Qed.

(** The four canonical heads the strategy has to rule out. *)
Lemma whred1_tConstruct {Γ i k u args v} :
  Σ ;;; Γ |- mkApps (tConstruct i k u) args ⇝w v -> False.
Proof using Type.
  exact (whred1_mkApps_nostep (f := tConstruct i k u) (args := args) eq_refl eq_refl).
Qed.

Lemma whred1_tCoFix {Γ mfix idx args v} :
  Σ ;;; Γ |- mkApps (tCoFix mfix idx) args ⇝w v -> False.
Proof using Type.
  exact (whred1_mkApps_nostep (f := tCoFix mfix idx) (args := args) eq_refl eq_refl).
Qed.

Lemma whred1_tInd {Γ i u args v} :
  Σ ;;; Γ |- mkApps (tInd i u) args ⇝w v -> False.
Proof using Type.
  exact (whred1_mkApps_nostep (f := tInd i u) (args := args) eq_refl eq_refl).
Qed.

Lemma whred1_tSort {Γ s v} : Σ ;;; Γ |- tSort s ⇝w v -> False.
Proof using Type.
  exact (whred1_mkApps_nostep (f := tSort s) (args := []) eq_refl eq_refl).
Qed.

Lemma whred1_tProd {Γ na A B v} : Σ ;;; Γ |- tProd na A B ⇝w v -> False.
Proof using Type.
  exact (whred1_mkApps_nostep (f := tProd na A B) (args := []) eq_refl eq_refl).
Qed.

(** [tPrim] is not a value in head position, not being a weak head normal form
    at all; it simply matches no rule. *)
Lemma whred1_tPrim {Γ p v} : Σ ;;; Γ |- tPrim p ⇝w v -> False.
Proof using Type. intro h. depelim h. Qed.

(** A bare lambda and a bare fixpoint do not step either; unlike the above they
    are not values in head position, they simply match no rule. *)
Lemma whred1_tLambda {Γ na A b v} : Σ ;;; Γ |- tLambda na A b ⇝w v -> False.
Proof using Type. intro h. depelim h. Qed.

Lemma whred1_tFix_bare {Γ mfix idx v} : Σ ;;; Γ |- tFix mfix idx ⇝w v -> False.
Proof using Type. intro h. depelim h. Qed.

(** A fixpoint that has not yet been given its recursive argument is stuck. *)
Lemma whred1_tFix_short {Γ mfix idx args narg fn v} :
  unfold_fix mfix idx = Some (narg, fn) -> #|args| <= narg ->
  Σ ;;; Γ |- mkApps (tFix mfix idx) args ⇝w v -> False.
Proof using Type.
  intros hu. revert v. induction args using rev_ind; intros v hlen h.
  - cbn in h. exact (whred1_tFix_bare h).
  - rewrite length_app /= in hlen.
    rewrite mkApps_app /= in h.
    destruct (whred1_tApp_inv h)
      as [[(na & A & bd & e)|(mfix2 & idx2 & args2 & narg2 & fn2 & e & hu2 & hlen2)]|(f' & hf')].
    + exfalso. pose proof (e' := f_equal head e).
      rewrite (value_head_mkApps (f := tFix mfix idx) eq_refl) in e'.
      cbn in e'. discriminate e'.
    + destruct (mkApps_eq_inj e eq_refl eq_refl) as [hhd htl].
      noconf hhd. rewrite hu in hu2. noconf hu2. subst args2. lia.
    + eapply IHargs; [|exact hf']. lia.
Qed.

End NoStep.

(* ========================================================================== *)
(** * Determinism                                                             *)
(*                                                                            *)
(*  From any term at most one step is possible.  This is the whole point of    *)
(*  the strategy: it replaces confluence of [red1], and it is what makes the   *)
(*  weak head normal form of a term unique.                                    *)
(* ========================================================================== *)

(** [wf Σ] is needed only for [wh_delta]: [declared_constant] is membership in
    the declaration list, so two declarations for the same name coincide only
    because a well formed environment has no duplicate names.

    Nothing else is needed, and in particular not [relevance_exclusive]:
    [wh_iota] and [wh_iota_irrel] are separated by the OPERATIONAL selector
    [inductive_relevance], a function of the case info alone that needs no
    typing argument, rather than by the relevance of the scrutinee's TYPE.
    This is the same trade
    [PCUICNormalReduction.normal_derivation_step_deterministic] makes. *)
Section Determinism.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma whred1_det {Γ t v v'} :
  Σ ;;; Γ |- t ⇝w v -> Σ ;;; Γ |- t ⇝w v' -> v = v'.
Proof using wfΣ.
  intro h. revert v'. induction h; intros v' h'.

  - (* wh_beta *)
    depelim h'.
    + reflexivity.
    + (* wh_fix: the head would be both a lambda and a fixpoint spine *)
      exfalso. pose proof (e' := f_equal head H).
      rewrite (value_head_mkApps (f := tFix _ _) eq_refl) in e'.
      cbn in e'. discriminate e'.
    + (* wh_fix_arg: same clash *)
      exfalso. pose proof (e' := f_equal head H).
      rewrite (value_head_mkApps (f := tFix _ _) eq_refl) in e'.
      cbn in e'. discriminate e'.
    + exfalso. eapply whred1_tLambda; eassumption.

  - (* wh_zeta *) now depelim h'.
  - (* wh_rel *) depelim h'. congruence.
  - (* wh_delta *)
    depelim h'.
    unshelve eapply declared_constant_to_gen in d, d0; tea.
    pose proof (declared_constant_inj _ _ d d0). subst decl0. congruence.

  - (* wh_iota *)
    depelim h'.
    + (* another iota: the spine, hence the branch, is determined *)
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst args0. congruence.
    + (* wh_iota_irrel on the same match: the two selectors disagree *)
      exfalso. pose proof (ic_relevance d). congruence.
    + (* cofix in a case: the scrutinee cannot be both *)
      exfalso. pose proof (e' := f_equal head H).
      rewrite !(value_head_mkApps (f := tConstruct _ _ _) eq_refl) in e'.
      rewrite (value_head_mkApps (f := tCoFix _ _) eq_refl) in e'. discriminate e'.
    + (* the scrutinee steps *) exfalso. eapply whred1_tConstruct; eassumption.

  - (* wh_iota_irrel.  Every competing rule is a RELEVANT match, so the
       selector settles all three; against another [wh_iota_irrel] the reduct
       is a function of the case syntax alone, whatever typing data and
       normalization witnesses the two derivations carry. *)
    depelim h'.
    + exfalso. pose proof (ic_relevance d). congruence.
    + apply irrelevant_case_reduct_unique.
    + exfalso. pose proof (ic_relevance d). congruence.
    + exfalso. pose proof (ic_relevance d). congruence.

  - (* wh_cofix_case *)
    depelim h'.
    + exfalso. pose proof (e' := f_equal head H).
      rewrite (value_head_mkApps (f := tConstruct _ _ _) eq_refl) in e'.
      rewrite (value_head_mkApps (f := tCoFix _ _) eq_refl) in e'. discriminate e'.
    + exfalso. pose proof (ic_relevance d). congruence.
    + (* another cofix step at the same spine *)
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst. congruence.
    + exfalso. eapply whred1_tCoFix; eassumption.

  - (* wh_cofix_proj *)
    depelim h'.
    + (* another cofix step at the same spine *)
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst. congruence.
    + exfalso. pose proof (e' := f_equal head H).
      rewrite (value_head_mkApps (f := tCoFix _ _) eq_refl) in e'.
      rewrite (value_head_mkApps (f := tConstruct _ _ _) eq_refl) in e'. discriminate e'.
    + exfalso. eapply whred1_tCoFix; eassumption.

  - (* wh_proj *)
    depelim h'.
    + exfalso. pose proof (e' := f_equal head H).
      rewrite (value_head_mkApps (f := tConstruct _ _ _) eq_refl) in e'.
      rewrite (value_head_mkApps (f := tCoFix _ _) eq_refl) in e'. discriminate e'.
    + (* another projection at the same spine *)
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst. congruence.
    + exfalso. eapply whred1_tConstruct; eassumption.

  - (* wh_fix *)
    depelim h'.
    + (* beta: impossible, see the [wh_beta] case *)
      exfalso. pose proof (e' := f_equal head H).
      rewrite (value_head_mkApps (f := tFix _ _) eq_refl) in e'.
      cbn in e'. discriminate e'.
    + (* another fix step at the same spine *)
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst args0. congruence.
    + (* the recursive argument steps, but it is a constructor *)
      exfalso.
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst args0.
      match goal with hc : isConstruct_app _ = true |- _ =>
        unfold isConstruct_app in hc;
        destruct (decompose_app a) as [hd tl] eqn:eda; cbn in hc;
        destruct hd; try discriminate hc end.
      pose proof (ha := decompose_app_inv eda). subst a.
      eapply whred1_tConstruct; eassumption.
    + (* the head steps, but a fixpoint waiting for its argument does not *)
      exfalso. eapply whred1_tFix_short; [eassumption| |eassumption]. lia.

  - (* wh_fix_arg *)
    depelim h'.
    + exfalso. pose proof (e' := f_equal head H).
      rewrite (value_head_mkApps (f := tFix _ _) eq_refl) in e'.
      cbn in e'. discriminate e'.
    + exfalso.
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst args0.
      match goal with hc : isConstruct_app _ = true |- _ =>
        unfold isConstruct_app in hc;
        destruct (decompose_app a) as [hd tl] eqn:eda; cbn in hc;
        destruct hd; try discriminate hc end.
      pose proof (ha := decompose_app_inv eda). subst a.
      eapply whred1_tConstruct; eassumption.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst args0. f_equal. now apply IHh.
    + exfalso. eapply whred1_tFix_short; [eassumption| |eassumption]. lia.

  - (* wh_app *)
    depelim h'.
    + exfalso. eapply whred1_tLambda; eassumption.
    + exfalso. eapply whred1_tFix_short; [eassumption| |eassumption]. lia.
    + exfalso. eapply whred1_tFix_short; [eassumption| |eassumption]. lia.
    + f_equal. now apply IHh.

  - (* wh_case: the match is relevant, so [wh_iota_irrel] cannot fire on it *)
    depelim h'.
    + exfalso. eapply whred1_tConstruct; eassumption.
    + exfalso. pose proof (ic_relevance d). congruence.
    + exfalso. eapply whred1_tCoFix; eassumption.
    + f_equal. now apply IHh.

  - (* wh_proj_c *)
    depelim h'.
    + exfalso. eapply whred1_tCoFix; eassumption.
    + exfalso. eapply whred1_tConstruct; eassumption.
    + f_equal. now apply IHh.
Qed.

End Determinism.

(* ========================================================================== *)
(** * A weak head normal form does not step                                   *)
(*                                                                            *)
(*  With [whred1_det] this is what makes the weak head normal form of a term   *)
(*  unique, which is the property [cc_red] needs and the reason this file      *)
(*  exists.                                                                    *)
(* ========================================================================== *)

Section NoStepWhnf.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** [IrrelevantCaseTestConsistent] (PCUICNormal.v) is what separates
    [whne_tCase_irrel] from [wh_iota_irrel].  The two fire on the SAME match
    and differ only in the outcome of the deep test, so they are disjoint
    exactly when repeated tests of one match agree, whatever typing data and
    normalization witnesses each side happens to carry.  This is the same
    premise [PCUICNormalReduction.normal_derivation_nostep] takes, for the
    same reason. *)
Context {hTest : IrrelevantCaseTestConsistent Σ}.

(** A neutral term has no canonical head former.  Same shape as
    [whred1_not_value_head], and it is what rules out a constructor or a cofix
    spine as the scrutinee of a neutral [tCase] or [tProj]. *)
Lemma whne_not_value_head {Γ t} : whne Σ Γ t -> value_former (head t) = false.
Proof using Type.
  induction 1; try (rewrite ?head_tapp //=).
  all: rewrite (value_head_mkApps (f := tFix _ _) eq_refl) //.
Qed.

Lemma whne_mkApps_value {Γ f args} :
  ~~ isApp f -> value_former f = true -> whne Σ Γ (mkApps f args) -> False.
Proof using Type.
  intros hf hv h.
  pose proof (e := whne_not_value_head h).
  rewrite (value_head_mkApps hf) in e. congruence.
Qed.

Lemma whne_tConstruct_False {Γ i k u args} :
  whne Σ Γ (mkApps (tConstruct i k u) args) -> False.
Proof using Type.
  exact (whne_mkApps_value (f := tConstruct i k u) (args := args) eq_refl eq_refl).
Qed.

Lemma whne_tCoFix_False {Γ mfix idx args} :
  whne Σ Γ (mkApps (tCoFix mfix idx) args) -> False.
Proof using Type.
  exact (whne_mkApps_value (f := tCoFix mfix idx) (args := args) eq_refl eq_refl).
Qed.

Lemma whne_not_isConstruct_app {Γ a} : whne Σ Γ a -> isConstruct_app a = false.
Proof using Type.
  intro h. pose proof (e := whne_not_value_head h).
  unfold isConstruct_app, head in *.
  destruct (decompose_app a).1; cbn in *; congruence.
Qed.

(** A fixpoint with no unfolding is stuck at any spine. *)
Lemma whred1_tFix_undef {Γ mfix idx args v} :
  unfold_fix mfix idx = None ->
  Σ ;;; Γ |- mkApps (tFix mfix idx) args ⇝w v -> False.
Proof using Type.
  intro hu. revert v. induction args using rev_ind; intros v h.
  - cbn in h. exact (whred1_tFix_bare h).
  - rewrite mkApps_app /= in h. depelim h.
    + pose proof (e' := f_equal head H).
      rewrite (value_head_mkApps (f := tFix _ _) eq_refl) in e'.
      cbn in e'. discriminate e'.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. congruence.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. congruence.
    + now eapply IHargs.
Qed.

(** A fixpoint whose recursive declaration is IRRELEVANT is stuck at any
    spine, and for a purely operational reason: [wh_fix] and [wh_fix_arg] both
    select on [fix_relevance] at [Some Relevant], so neither applies, whatever
    the arguments look like.  This is why [whne_tFix_irrel] needs no normal
    form premise on the recursive argument, and why the no step theorem below
    does not need [relevance_exclusive]. *)
Lemma whred1_tFix_irrel {Γ mfix idx args v} :
  fix_relevance Σ mfix idx = Some Irrelevant ->
  Σ ;;; Γ |- mkApps (tFix mfix idx) args ⇝w v -> False.
Proof using Type.
  intro hfr. revert v. induction args using rev_ind; intros v h.
  - cbn in h. exact (whred1_tFix_bare h).
  - rewrite mkApps_app /= in h. depelim h.
    + pose proof (e' := f_equal head H).
      rewrite (value_head_mkApps (f := tFix _ _) eq_refl) in e'.
      cbn in e'. discriminate e'.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. congruence.
    + destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. congruence.
    + now eapply IHargs.
Qed.

(** A fixpoint whose recursive argument is present but stuck is itself stuck.
    The two hypotheses on that argument are what the [whne_tFix_stuck] case of
    the induction below supplies from its own induction hypothesis. *)
Lemma whred1_tFix_stuck {Γ mfix idx narg fn a} :
  unfold_fix mfix idx = Some (narg, fn) ->
  (forall w, Σ ;;; Γ |- a ⇝w w -> False) ->
  (* [wh_fix] cannot fire at this argument.  A NEUTRAL argument closes this
     because it is not constructor headed; an argument of IRRELEVANT type
     closes it because relevance and irrelevance are exclusive. *)
  (forall Targ, typing Σ Γ a Targ -> is_relevant typing Σ Γ Targ ->
     isConstruct_app a = true -> False) ->
  forall args v, nth_error args narg = Some a ->
  Σ ;;; Γ |- mkApps (tFix mfix idx) args ⇝w v -> False.
Proof using Type.
  intros hu hns hnc args. induction args using rev_ind; intros v hnth h.
  - now rewrite nth_error_nil in hnth.
  - rewrite mkApps_app /= in h.
    (* where the recursive argument sits in [args ++ [x]] *)
    destruct (Nat.lt_total narg #|args|) as [hlt|[heq|hgt]].
    + (* strictly inside [args]: the head is already stuck, by induction *)
      rewrite nth_error_app1 in hnth; [assumption|].
      depelim h.
      * pose proof (e' := f_equal head H).
        rewrite (value_head_mkApps (f := tFix _ _) eq_refl) in e'.
        cbn in e'. discriminate e'.
      * destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
        noconf hhd. subst args0.
        match goal with hu2 : unfold_fix _ _ = Some _ |- _ =>
          rewrite hu in hu2; noconf hu2 end. lia.
      * destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
        noconf hhd. subst args0.
        match goal with hu2 : unfold_fix _ _ = Some _ |- _ =>
          rewrite hu in hu2; noconf hu2 end. lia.
      * now eapply IHargs.
    + (* it is the last argument: the fixpoint would fire here *)
      subst narg. rewrite nth_error_app2 in hnth; [lia|].
      rewrite Nat.sub_diag /= in hnth. noconf hnth.
      depelim h.
      * pose proof (e' := f_equal head H).
        rewrite (value_head_mkApps (f := tFix _ _) eq_refl) in e'.
        cbn in e'. discriminate e'.
      * destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
        noconf hhd. subst args0.
        match goal with
        | ht : typing Σ Γ ?y _, hr : is_relevant _ _ Γ _,
          hc : isConstruct_app ?y = true |- _ => exact (hnc _ ht hr hc)
        end.
      * destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
        noconf hhd. subst args0. now eapply hns.
      * eapply whred1_tFix_short; [exact hu| |eassumption]. lia.
    + (* beyond the spine: there is no such argument *)
      exfalso. rewrite nth_error_app2 in hnth; [lia|].
      destruct (narg - #|args|) as [|k] eqn:ek; [lia|].
      cbn in hnth. destruct k; cbn in hnth; discriminate.
Qed.

(** Three small inversions.  Each is a [depelim] whose fixpoint cases are
    discharged by the head clash, which is why they are worth stating once. *)
Ltac whne_fix_head_clash :=
  exfalso;
  match goal with
  | H : mkApps (tFix _ _) _ = _ |- _ =>
      pose proof (f_equal head H) as e';
      rewrite (value_head_mkApps (f := tFix _ _) eq_refl) in e';
      cbn in e'; discriminate e'
  | H : _ = mkApps (tFix _ _) _ |- _ =>
      pose proof (f_equal head (eq_sym H)) as e';
      rewrite (value_head_mkApps (f := tFix _ _) eq_refl) in e';
      cbn in e'; discriminate e'
  end.

Lemma whne_tConst_instance {Γ c u u'} :
  whne Σ Γ (tConst c u) -> whne Σ Γ (tConst c u').
Proof using Type.
  intro h. depelim h.
  1: eapply whne_tConst; eassumption.
  all: whne_fix_head_clash.
Qed.

(** Only a RELEVANT match is blocked on its scrutinee.  The two irrelevant
    rules say nothing about [c], so the hypothesis is not incidental: without
    it the statement is false. *)
Lemma whne_tCase_inv {Γ ci p c brs} :
  inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
  whne Σ Γ (tCase ci p c brs) -> whne Σ Γ c.
Proof using Type.
  intros hr h. depelim h; try whne_fix_head_clash.
  - assumption.
  - exfalso. pose proof (ic_relevance d). congruence.
  - exfalso. congruence.
Qed.

Lemma whne_tProj_inv {Γ p c} : whne Σ Γ (tProj p c) -> whne Σ Γ c.
Proof using Type.
  intro h. depelim h; try whne_fix_head_clash; assumption.
Qed.

Lemma whne_tFix_bare {Γ mfix idx} : whne Σ Γ (tFix mfix idx).
Proof using Type.
  destruct (unfold_fix mfix idx) as [[narg fn]|] eqn:hu.
  - eapply (whne_tFix_short _ _ _ _ [] narg fn); [exact hu|].
    now rewrite nth_error_nil.
  - eapply (whne_tFix_undef _ _ _ _ []). exact hu.
Qed.

(** A lambda is not neutral.  Only the three fixpoint constructors survive
    [depelim], and each of them puts a [tFix] in head position. *)
Lemma whne_tLambda_False {Γ na A b} : whne Σ Γ (tLambda na A b) -> False.
Proof using Type.
  intro h. depelim h.
  all: pose proof (e' := f_equal head H);
       rewrite (value_head_mkApps (f := tFix _ _) eq_refl) in e';
       cbn in e'; discriminate e'.
Qed.

(** The head formers a weak head normal form can have, [value_former] plus
    [tLambda].  A lambda is a normal form but it is not a value in head
    position: [tApp (tLambda ..) a] steps, which is why [value_former], the
    predicate behind "does not step", leaves it out. *)
Definition whnf_former (t : term) : bool :=
  match t with
  | tSort _ | tProd _ _ _ | tLambda _ _ _
  | tInd _ _ | tConstruct _ _ _ | tCoFix _ _ => true
  | _ => false
  end.

Lemma whne_not_whnf_former {Γ t} : whne Σ Γ t -> whnf_former (head t) = false.
Proof using Type.
  induction 1; try (rewrite ?head_tapp //=).
  all: rewrite (value_head_mkApps (f := tFix _ _) eq_refl) //.
Qed.

Lemma whne_tInd_False {Γ i u args} :
  whne Σ Γ (mkApps (tInd i u) args) -> False.
Proof using Type.
  exact (whne_mkApps_value (f := tInd i u) (args := args) eq_refl eq_refl).
Qed.

(** The canonical heads that are not spines: a sort, a product and a primitive
    are not neutral either. *)
Lemma whne_tSort_False {Γ s} : whne Σ Γ (tSort s) -> False.
Proof using Type.
  intro h. pose proof (e := whne_not_whnf_former h). cbn in e. discriminate e.
Qed.

Lemma whne_tProd_False {Γ na A B} : whne Σ Γ (tProd na A B) -> False.
Proof using Type.
  intro h. pose proof (e := whne_not_whnf_former h). cbn in e. discriminate e.
Qed.

(** The converse, and the shape the progress proof reads off a normal form:
    a normal form whose head is not canonical is neutral. *)
Lemma whnf_whne {Γ t} : whnf Σ Γ t -> whnf_former (head t) = false -> whne Σ Γ t.
Proof using Type.
  destruct 1 as [t hn|s|na A B|na A b|i u args|i k u args|mfix idx args];
    intro hv; [assumption|..].
  all: exfalso; revert hv.
  1-3: cbn; congruence.
  1: rewrite (value_head_mkApps (f := tInd _ _) eq_refl) //.
  1: rewrite (value_head_mkApps (f := tConstruct _ _ _) eq_refl) //.
  rewrite (value_head_mkApps (f := tCoFix _ _) eq_refl) //.
Qed.

(** A normal form with a lambda head IS a lambda: an application whose head is
    a lambda is a beta redex, hence not normal. *)
Lemma whnf_tLambda_inv {Γ f na A b} :
  whnf Σ Γ f -> head f = tLambda na A b -> f = tLambda na A b.
Proof using Type.
  intros h e. destruct h as [t hn|s|na' A' B'|na' A' b'|i u args|i k u args|mfix idx args].
  - exfalso. pose proof (e' := whne_not_whnf_former hn).
    rewrite e in e'. discriminate e'.
  - cbn in e; discriminate e.
  - cbn in e; discriminate e.
  - cbn in e. congruence.
  - rewrite (value_head_mkApps (f := tInd _ _) eq_refl) in e. discriminate e.
  - rewrite (value_head_mkApps (f := tConstruct _ _ _) eq_refl) in e. discriminate e.
  - rewrite (value_head_mkApps (f := tCoFix _ _) eq_refl) in e. discriminate e.
Qed.

(** The two halves are one mutual induction: the fourth stuck-fixpoint case
    of [whne] carries a [whnf] premise, and what it needs of that argument is
    exactly that a normal form does not step. *)
Lemma whne_whnf_whred1 Γ :
  (forall t, whne Σ Γ t -> forall v, Σ ;;; Γ |- t ⇝w v -> False)
  × (forall t, whnf Σ Γ t -> forall v, Σ ;;; Γ |- t ⇝w v -> False).
Proof using wfΣ hTest.
  apply (whne_whnf_mutrect Σ Γ
    (fun t _ => forall v, Σ ;;; Γ |- t ⇝w v -> False)
    (fun t _ => forall v, Σ ;;; Γ |- t ⇝w v -> False)); cbn.

  - (* whne_tRel: the variable has no body *)
    intros i e v h. depelim h. rewrite e in e0. discriminate e0.
  - (* whne_tConst: the constant has no body *)
    intros c u decl d e v h. depelim h.
    unshelve eapply declared_constant_to_gen in d, d0; tea.
    pose proof (declared_constant_inj _ _ d d0). subst decl0. congruence.

  - (* whne_tApp: the head is neutral and not a fixpoint spine *)
    intros f a hn IH e v h. depelim h.
    + (* beta: a lambda is not neutral *) exfalso. now eapply whne_tLambda_False.
    + exfalso. unfold isFixApp in e.
      rewrite (value_head_mkApps (f := tFix _ _) eq_refl) in e. discriminate e.
    + exfalso. unfold isFixApp in e.
      rewrite (value_head_mkApps (f := tFix _ _) eq_refl) in e. discriminate e.
    + now eapply IH.

  - (* whne_tFix_undef *) intros mfix idx args hu v h.
    now eapply whred1_tFix_undef.
  - (* whne_tFix_short *) intros mfix idx args narg fn hu hn v h.
    eapply whred1_tFix_short; [exact hu| |exact h]. now apply nth_error_None.
  - (* whne_tFix_stuck: the argument is neutral, hence not constructor headed *)
    intros mfix idx args narg fn a hu hn hna IH v h.
    eapply whred1_tFix_stuck; [exact hu|exact IH| |exact hn|exact h].
    intros Targ _ _ hc.
    pose proof (e := whne_not_isConstruct_app hna). congruence.
  - (* whne_tFix_irrel: the recursive declaration is irrelevant, so neither
       [wh_fix] nor [wh_fix_arg] selects this fixpoint at all *)
    intros mfix idx args narg fn a hu hn hfr v h.
    exact (whred1_tFix_irrel hfr h).

  - (* whne_tCase, at a RELEVANT match.  The scrutinee is neutral, so neither
       iota nor cofix unfolding fires, and [wh_iota_irrel] is excluded by the
       relevance selector rather than by the shape of the scrutinee. *)
    intros ci p c brs T ht hr hn IH v h. depelim h.
    + exfalso. now eapply whne_tConstruct_False.
    + exfalso. pose proof (ic_relevance d). congruence.
    + exfalso. now eapply whne_tCoFix_False.
    + now eapply IH.

  - (* whne_tCase_irrel: the deep test REJECTED here.  The only rule that
       applies to an irrelevant match is [wh_iota_irrel], and it needs the
       test to ACCEPT; consistency of the test is exactly what says the two
       outcomes cannot both be reached, with whatever data each side carries. *)
    intros ci p c brs d nl nr hl hr he v h. depelim h.
    all: exfalso.
    2: { pose proof (hTest _ _ _ _ _ d d0 nl nr _ _ hl hr d1 d2) as eq.
         rewrite he e in eq. discriminate eq. }
    all: pose proof (ic_relevance d); congruence.

  - (* whne_tCase_empty: an irrelevant match on an empty inductive.  Again
       only [wh_iota_irrel] applies, and its [ic_one_branch] says the branch
       list is a singleton, which the empty one is not. *)
    intros ci p c mdecl idecl indices hd hc ht hirr v h. depelim h.
    all: exfalso.
    2: { pose proof (ic_one_branch d) as h1. discriminate h1. }
    all: congruence.

  - (* whne_tProj *)
    intros p c hn IH v h. depelim h.
    + exfalso. now eapply whne_tCoFix_False.
    + exfalso. now eapply whne_tConstruct_False.
    + now eapply IH.

  (* --- the [whnf] half ------------------------------------------------- *)
  - intros t hn IH v h. now eapply IH.
  - intros s v h. exact (whred1_tSort h).
  - intros na A B v h. exact (whred1_tProd h).
  - intros na A t v h. exact (whred1_tLambda h).
  - intros i u args v h. exact (whred1_tInd h).
  - intros i k u args v h. exact (whred1_tConstruct h).
  - intros mfix idx args v h. exact (whred1_tCoFix h).
Qed.

Lemma whne_whred1 {Γ t v} : whne Σ Γ t -> Σ ;;; Γ |- t ⇝w v -> False.
Proof using wfΣ hTest. intro hn. exact (fst (whne_whnf_whred1 Γ) t hn v). Qed.

(** The theorem this file is for: a weak head normal form does not step, so with
    [whred1_det] a term has at most one weak head normal form. *)
Lemma whnf_whred1 {Γ t v} : whnf Σ Γ t -> Σ ;;; Γ |- t ⇝w v -> False.
Proof using wfΣ hTest. intro hf. exact (snd (whne_whnf_whred1 Γ) t hf v). Qed.

End NoStepWhnf.

(* ========================================================================== *)
(** * A term has at most one weak head normal form                            *)
(*                                                                            *)
(*  The theorem this file exists for.  It is what [cd_ne] of (O4) needs, and  *)
(*  it replaces confluence of [red1] there.                                   *)
(* ========================================================================== *)

Section Unique.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
        {hTest : IrrelevantCaseTestConsistent Σ}.

Inductive whred (Γ : context) : term -> term -> Type :=
| whred_refl t : whred Γ t t
| whred_step t v u : Σ ;;; Γ |- t ⇝w v -> whred Γ v u -> whred Γ t u.

Lemma whnf_unique {Γ t u v} :
  whred Γ t u -> whnf Σ Γ u -> whred Γ t v -> whnf Σ Γ v -> u = v.
Proof using wfΣ hTest.
  intros h. revert v. induction h as [t|t w u r _ ih]; intros v hu h' hv.
  - (* [t] is already normal, so the other sequence is empty too *)
    depelim h'; [reflexivity|].
    exfalso. exact (whnf_whred1 (hTest := hTest) hu w).
  - depelim h'.
    + exfalso. exact (whnf_whred1 (hTest := hTest) hv r).
    + (* both sequences take a step, and the step is the same one *)
      pose proof (e := whred1_det r w0). subst.
      exact (ih _ hu h' hv).
Qed.

End Unique.

(* ========================================================================== *)
(** * Moving a normal form, and a strategy step, to another context           *)
(*                                                                            *)
(*  Weak head reduction is context sensitive in exactly one place, [wh_rel],   *)
(*  which unfolds the body stored at a variable, and [whne_tRel] is blocked    *)
(*  in exactly one place, when there is no such body.  So the condition a      *)
(*  context change has to satisfy is that it store the SAME BODIES; the types  *)
(*  may move, which is what the conversion clients need.                        *)
(* ========================================================================== *)

(** [ctx_bodies_eq] and its three lemmas live in Conversion/PCUICNormal.v,
    since the deep relation reads bodies at [dn_rel] and [dn_whne_rel] for
    exactly the same reason and its own context-change theorem needs them. *)

Section ContextChange.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** [wh_iota_irrel] and [whne_tCase_irrel] guard on two [deep_type]
    derivations under the branch context, so moving them is exactly what
    [context_cumulativity_typing] is for the typing premises of the other
    rules.  [PCUICNormal.deep_type_ctx] is that move, and it is PROVED, so
    nothing is assumed here. *)

(** The two go together, because the fourth stuck-fixpoint case of [whne]
    carries a [whnf] premise.  They need the decorated relation, because that
    case also carries a typing derivation. *)
Lemma whne_whnf_ctx {Γ Δ} :
  cumul_ctx Σ Δ Γ -> wf_local Σ Δ -> ctx_bodies_eq Δ Γ ->
  (forall t, whne Σ Γ t -> whne Σ Δ t) × (forall t, whnf Σ Γ t -> whnf Σ Δ t).
Proof using wfΣ.
  intros hc hw hb.
  apply (whne_whnf_mutrect Σ Γ (fun t _ => whne Σ Δ t) (fun t _ => whnf Σ Δ t));
    cbn.
  - intros i e. apply whne_tRel. now rewrite (hb i).
  - intros c u decl d e. now eapply whne_tConst.
  - intros f a _ IH e. now apply whne_tApp.
  - intros mfix idx args hu. now eapply whne_tFix_undef.
  - intros mfix idx args narg fn hu hn. now eapply whne_tFix_short.
  - intros mfix idx args narg fn a hu hn _ IH. now eapply whne_tFix_stuck.
  - (* the selector is a function of the fixpoint's declaration alone, so the
       context move does not touch it *)
    intros mfix idx args narg fn a hu hn hfr. now eapply whne_tFix_irrel.
  - (* only the scrutinee's typing moves *)
    intros ci p c brs T ht hr _ IH.
    eapply whne_tCase; [|exact hr|exact IH].
    exact (context_cumulativity_typing hc hw ht).
  - (* whne_tCase_irrel: move the case data, then the two deep witnesses.
       Every projection the rule reads is unchanged by the move, so the
       boolean compared is literally the same one, by computation. *)
    intros ci p c brs d nl nr hl hr he.
    pose proof (context_cumulativity_wf_local hc hw d.(ic_context_wf)) as W.
    eapply (whne_tCase_irrel _ _ _ _ _ _ (irrelevant_case_data_ctx hc hw d) nl nr).
    + exact (deep_type_ctx (snd W) (fst W) (ctx_bodies_eq_app hb) hl).
    + exact (deep_type_ctx (snd W) (fst W) (ctx_bodies_eq_app hb) hr).
    + exact he.
  - (* whne_tCase_empty: only the scrutinee's typing has to move *)
    intros ci p c mdecl idecl indices hd hce ht hirr.
    eapply whne_tCase_empty; tea.
    exact (context_cumulativity_typing hc hw ht).
  - intros p c _ IH. now apply whne_tProj.
  - intros t _ IH. now apply whnf_ne.
  - intros s. apply whnf_tSort.
  - intros na A B. apply whnf_tProd.
  - intros na A t. apply whnf_tLambda.
  - intros i u args. apply whnf_tInd.
  - intros i k u args. apply whnf_tConstruct.
  - intros mfix idx args. apply whnf_tCoFix.
Qed.

Lemma whne_ctx {Γ Δ t} :
  cumul_ctx Σ Δ Γ -> wf_local Σ Δ -> ctx_bodies_eq Δ Γ ->
  whne Σ Γ t -> whne Σ Δ t.
Proof using wfΣ. intros hc hw hb. exact (fst (whne_whnf_ctx hc hw hb) t). Qed.

Lemma whnf_ctx {Γ Δ t} :
  cumul_ctx Σ Δ Γ -> wf_local Σ Δ -> ctx_bodies_eq Δ Γ ->
  whnf Σ Γ t -> whnf Σ Δ t.
Proof using wfΣ. intros hc hw hb. exact (snd (whne_whnf_ctx hc hw hb) t). Qed.

(** The strategy itself.  Beyond the bodies this needs the decorated context
    relation, because [wh_iota] and [wh_fix] carry typing premises and
    [context_cumulativity_typing] is what moves those. *)
Lemma whred1_ctx {Γ Δ t v} :
  cumul_ctx Σ Δ Γ -> wf_local Σ Δ -> ctx_bodies_eq Δ Γ ->
  Σ ;;; Γ |- t ⇝w v -> Σ ;;; Δ |- t ⇝w v.
Proof using wfΣ.
  intros hc hw hb h. induction h.
  - apply wh_beta.
  - apply wh_zeta.
  - apply wh_rel. now rewrite (hb i).
  - now eapply wh_delta.
  - (* only the scrutinee's typing moves: the relevance is read off the
       declaration and so is context independent *)
    eapply wh_iota; tea.
    match goal with ht : typing Σ Γ _ _ |- _ =>
      exact (context_cumulativity_typing hc hw ht) end.
  - (* wh_iota_irrel: move the case data, then the two deep witnesses.  The
       reduct is a function of the declarations and the case syntax alone, so
       it is unchanged by the move, by computation. *)
    pose proof (context_cumulativity_wf_local hc hw d.(ic_context_wf)) as W.
    eapply (wh_iota_irrel _ _ _ _ _ _ (irrelevant_case_data_ctx hc hw d) nl nr).
    + exact (deep_type_ctx (snd W) (fst W) (ctx_bodies_eq_app hb) d0).
    + exact (deep_type_ctx (snd W) (fst W) (ctx_bodies_eq_app hb) d1).
    + eassumption.
  - eapply wh_cofix_case; tea.
    match goal with ht : typing Σ Γ _ _ |- _ =>
      exact (context_cumulativity_typing hc hw ht) end.
  - now eapply wh_cofix_proj.
  - now eapply wh_proj.
  - eapply wh_fix; tea.
    + match goal with ht : typing Σ Γ _ _ |- _ =>
        exact (context_cumulativity_typing hc hw ht) end.
    + match goal with hi : is_relevant _ _ Γ _ |- _ =>
        destruct hi as (s & hs & hr) end.
      exists s. split; [|exact hr].
      exact (context_cumulativity_typing hc hw hs).
  - eapply wh_fix_arg; tea.
    match goal with ht : typing Σ Γ ?x _, hs : whred1 _ Γ ?x _ |- _ =>
      exact (context_cumulativity_typing hc hw ht) end.
  - now apply wh_app.
  - eapply wh_case; tea.
    match goal with ht : typing Σ Γ _ _ |- _ =>
      exact (context_cumulativity_typing hc hw ht) end.
  - now apply wh_proj_c.
Qed.

End ContextChange.
