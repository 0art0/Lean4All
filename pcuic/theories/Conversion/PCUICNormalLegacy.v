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
    from [wh_iota] by [relevance_exclusive].  Restricting instead to a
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
| whne_tRel_free i :
    nth_error Γ i = None -> whne Γ (tRel i)
| whne_tVar id : whne Γ (tVar id)
| whne_tEvar n l : whne Γ (tEvar n l)
| whne_tConst c u decl :
    declared_constant Σ c decl -> decl.(cst_body) = None -> whne Γ (tConst c u)
(** Stated as "no declaration at all", rather than "[lookup_env] returns
    [None]", so that it also covers a name bound to an inductive, and so that
    the [wh_delta] case of [whne_whred1] closes by applying it. *)
| whne_tConst_free c u :
    (forall decl, declared_constant Σ c decl -> False) -> whne Γ (tConst c u)
| whne_tApp f a :
    whne Γ f -> isFixApp f = false -> whne Γ (tApp f a)

(** A stuck fixpoint, in the four ways it can be stuck: no unfolding, too few
    arguments, a recursive argument that is itself neutral, or a recursive
    argument that is a normal form of IRRELEVANT type.  The fourth is what
    makes [whne] and [whnf] mutual.  [wh_fix] asks its structural argument to
    have a RELEVANT type, so such a fixpoint does not fire however canonical
    that argument is; it is therefore a normal form, and the algorithmic
    conversion has to be able to reach it. *)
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
| whne_tFix_irrel mfix idx args narg fn a Targ :
    unfold_fix mfix idx = Some (narg, fn) ->
    nth_error args narg = Some a ->
    (* normal, so [wh_fix_arg] does not fire either *)
    whnf Γ a ->
    typing Σ Γ a Targ -> is_irrelevant typing Σ Γ Targ ->
    whne Γ (mkApps (tFix mfix idx) args)

| whne_tCase ci p c brs : whne Γ c -> whne Γ (tCase ci p c brs)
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
| whnf_tCoFix mfix idx args : whnf Γ (mkApps (tCoFix mfix idx) args)
| whnf_tPrim p : whnf Γ (tPrim p).

Derive Signature for whne.
Derive Signature for whnf.

Scheme whne_rect' := Induction for whne Sort Type
  with whnf_rect' := Induction for whnf Sort Type.
Combined Scheme whne_whnf_mutrect from whne_rect', whnf_rect'.

End Normal.

(** Uniqueness of the relevance of a term: it cannot have both a relevant and
    an irrelevant type.  [Conversion/PCUICSortRelevance.v] isolates it and it
    is not available on this branch, so it is a hypothesis wherever it is
    needed.  Determinism needs it to separate [wh_iota] from [wh_iota_irrel],
    which fire at the same constructor spine and differ only in the relevance
    of the scrutinee's type. *)
Definition relevance_exclusive `{checker_flags} (Σ : global_env_ext) : Type :=
  forall Γ a T T', typing Σ Γ a T -> typing Σ Γ a T' ->
    is_relevant typing Σ Γ T -> is_irrelevant typing Σ Γ T' -> False.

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

(* The typing and relevance premises are PINNED to the inductive application
   the predicate determines, exactly as [cumul_iota_rel] pins them, and not
   taken at a type [T] of the rule's own choosing.  With a free [T] the two
   rules speak of different types of the same term, and mapping this step onto
   [cumul_iota_rel] in (O2) would need uniqueness of types to bridge them; unlike
   [cumul_fix], the premise cannot be moved instead, since the type in question
   is the one the rule concludes at.  Nothing is lost: in a well typed [tCase]
   the scrutinee HAS this type, by [type_Case]. *)
| wh_iota ci c u args p brs br indices :
    typing Σ Γ (mkApps (tConstruct ci.(ci_ind) c u) args)
           (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    is_relevant typing Σ Γ
           (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    nth_error brs c = Some br ->
    #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
    Σ ;;; Γ |- tCase ci p (mkApps (tConstruct ci.(ci_ind) c u) args) brs
           ⇝w iota_red ci.(ci_npar) p args br

(** Proof irrelevance at a match, the restricted form of
    [PCUICReduction.red_iota_irrel] the header explains: it fires only on a
    CONSTRUCTOR spine, which is the shape that otherwise neither steps nor is
    a normal form.  Everything else is [red_iota_irrel] verbatim, with the
    parameters PINNED to [p.(pparams)] exactly as [wh_iota] pins them, so that
    the typing and irrelevance premises speak of the type the predicate
    determines.

    Two premises are here that [red_iota_irrel] does not have.
    [declared_inductive] makes [mdecl] and [idecl], hence the projections on
    the right-hand side, a FUNCTION of the subject, which is what determinism
    needs and what a non-deterministic relation can do without.  The
    [wf_local] is what [whred1_ctx] needs in order to move the branch-type
    premise below to another context; every well typed instance of the rule
    has it, from [case_branch_typing]. *)
| wh_iota_irrel ci mdecl idecl cdecl indices ind k u args p brs br s :
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    (* SINGLETON ELIMINATION, as in [cumul_iota_irrel]: the reduct projects the
       constructor's arguments out of the scrutinee, and [type_Case] can only
       type those projections when the inductive admits large elimination.
       Section 132 of TO_REVIEW.md.  It is a fact about the DECLARATION, so it
       transports for free, and no construction site of this rule has to
       produce it: the two that exist rebuild the rule from an instance of it
       and pass it on. *)
    (forall s', is_allowed_elimination idecl.(ind_kelim) s') ->
    typing Σ Γ (mkApps (tConstruct ind k u) args)
           (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    is_irrelevant typing Σ Γ
           (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    nth_error (idecl.(ind_ctors)) 0 = Some cdecl ->
    nth_error brs 0 = Some br ->
    let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
    wf_local Σ (Γ ,,, cbty.1) ->
    Σ ;;; Γ ,,, cbty.1 |- lift0 #|cbty.1|
        (mkApps ptm (indices ++ [mkApps (tConstruct ind k u) args]))
      =s cbty.2 : tSort s ->
    let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
    let get_proj x := List.rev (make_projections ci_br x p.(pparams) p.(puinst)
                        p.(pcontext)
                        (cstr_branch_context ci.(ci_ind) mdecl cdecl)
                        cbty.1 cbty.1) in
    Σ ;;; Γ |- tCase ci p (mkApps (tConstruct ind k u) args) brs
           ⇝w iota_red 0 p (get_proj (mkApps (tConstruct ind k u) args)) br

| wh_cofix_case ci p mfix idx args narg fn brs :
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
| wh_fix_arg mfix idx args a a' narg fn :
    unfold_fix mfix idx = Some (narg, fn) ->
    #|args| = narg ->
    Σ ;;; Γ |- a ⇝w a' ->
    Σ ;;; Γ |- tApp (mkApps (tFix mfix idx) args) a
           ⇝w tApp (mkApps (tFix mfix idx) args) a'

| wh_app f f' a :
    Σ ;;; Γ |- f ⇝w f' -> Σ ;;; Γ |- tApp f a ⇝w tApp f' a

| wh_case ci p c c' brs :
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

(** [red1]'s congruence for an application reduces the head, so a step inside
    the last argument of a spine has to be rebuilt as [app_red_r]. *)
Lemma whred1_red1 {Γ t v} : Σ ;;; Γ |- t ⇝w v -> red1 Σ Γ t v.
Proof using Type.
  induction 1.
  - (* wh_beta *) apply red_beta.
  - (* wh_zeta *) apply red_zeta.
  - (* wh_rel *) now apply red_rel.
  - (* wh_delta *) now eapply red_delta.
  - (* wh_iota *) now eapply red_iota_rel.
  - (* wh_iota_irrel: the rule's own premises are [red_iota_irrel]'s, with
       [params] instantiated to [p.(pparams)] *)
    now eapply red_iota_irrel.
  - (* wh_cofix_case *) now eapply red_cofix_case.
  - (* wh_cofix_proj *) now eapply red_cofix_proj.
  - (* wh_proj *) now eapply red_proj.
  - (* wh_fix *)
    assert (e2 : tApp (mkApps (tFix mfix idx) args) a
                 = mkApps (tFix mfix idx) (args ++ [a]))
      by (rewrite mkApps_app //).
    rewrite e2.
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
  | tSort _ | tProd _ _ _ | tPrim _ => true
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

Lemma whred1_tPrim {Γ p v} : Σ ;;; Γ |- tPrim p ⇝w v -> False.
Proof using Type.
  exact (whred1_mkApps_nostep (f := tPrim p) (args := []) eq_refl eq_refl).
Qed.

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
    [relevance_exclusive] is needed only to separate [wh_iota] from
    [wh_iota_irrel]: both fire at a constructor spine, and what tells them
    apart is that one asks the scrutinee's type to be relevant and the other
    asks it to be irrelevant. *)
Section Determinism.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
        {hrel : relevance_exclusive Σ}.

Lemma whred1_det {Γ t v v'} :
  Σ ;;; Γ |- t ⇝w v -> Σ ;;; Γ |- t ⇝w v' -> v = v'.
Proof using wfΣ hrel.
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
    + (* wh_iota_irrel at the same spine: the scrutinee's type would be both
         relevant and irrelevant *)
      exfalso.
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst args0.
      match goal with
      | ht : typing Σ Γ ?x _, ht' : typing Σ Γ ?x _,
        hr : is_relevant _ _ Γ _, hi : is_irrelevant _ _ Γ _ |- _ =>
          exact (hrel _ _ _ _ ht ht' hr hi)
      end.
    + (* cofix in a case: the scrutinee cannot be both *)
      exfalso. pose proof (e' := f_equal head H).
      rewrite !(value_head_mkApps (f := tConstruct _ _ _) eq_refl) in e'.
      rewrite (value_head_mkApps (f := tCoFix _ _) eq_refl) in e'. discriminate e'.
    + (* the scrutinee steps *) exfalso. eapply whred1_tConstruct; eassumption.

  - (* wh_iota_irrel *)
    depelim h'.
    + (* wh_iota at the same spine: relevance and irrelevance again *)
      exfalso.
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst args0.
      match goal with
      | ht : typing Σ Γ ?x _, ht' : typing Σ Γ ?x _,
        hr : is_relevant _ _ Γ _, hi : is_irrelevant _ _ Γ _ |- _ =>
          exact (hrel _ _ _ _ ht ht' hr hi)
      end.
    + (* another wh_iota_irrel: [declared_inductive] identifies the two
         declarations, and with them the constructor, the branch and the
         projections on the right *)
      unshelve eapply declared_inductive_to_gen in d, d0; tea.
      destruct (declared_inductive_inj d d0) as [-> ->].
      rewrite e in e1. noconf e1.
      rewrite e0 in e2. noconf e2.
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst args0.
      reflexivity.
    + (* cofix in a case *)
      exfalso. pose proof (e' := f_equal head H).
      rewrite (value_head_mkApps (f := tConstruct _ _ _) eq_refl) in e'.
      rewrite (value_head_mkApps (f := tCoFix _ _) eq_refl) in e'. discriminate e'.
    + (* the scrutinee steps *) exfalso. eapply whred1_tConstruct; eassumption.

  - (* wh_cofix_case *)
    depelim h'.
    + exfalso. pose proof (e' := f_equal head H).
      rewrite (value_head_mkApps (f := tConstruct _ _ _) eq_refl) in e'.
      rewrite (value_head_mkApps (f := tCoFix _ _) eq_refl) in e'. discriminate e'.
    + (* wh_iota_irrel: the same head clash *)
      exfalso. pose proof (e' := f_equal head H).
      rewrite (value_head_mkApps (f := tConstruct _ _ _) eq_refl) in e'.
      rewrite (value_head_mkApps (f := tCoFix _ _) eq_refl) in e'. discriminate e'.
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

  - (* wh_case *)
    depelim h'.
    + exfalso. eapply whred1_tConstruct; eassumption.
    + (* wh_iota_irrel: the scrutinee is a constructor spine, which does not
         step *)
      exfalso. eapply whred1_tConstruct; eassumption.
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
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
        {hrel : relevance_exclusive Σ}.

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
  1: now apply whne_tConst_free.
  all: whne_fix_head_clash.
Qed.

Lemma whne_tCase_inv {Γ ci p c brs} :
  whne Σ Γ (tCase ci p c brs) -> whne Σ Γ c.
Proof using Type.
  intro h. depelim h; try whne_fix_head_clash; assumption.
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
  | tInd _ _ | tConstruct _ _ _ | tCoFix _ _ | tPrim _ => true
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
  destruct 1 as [t hn|s|na A B|na A b|i u args|i k u args|mfix idx args|p];
    intro hv; [assumption|..].
  all: exfalso; revert hv.
  1-3: cbn; congruence.
  1: rewrite (value_head_mkApps (f := tInd _ _) eq_refl) //.
  1: rewrite (value_head_mkApps (f := tConstruct _ _ _) eq_refl) //.
  1: rewrite (value_head_mkApps (f := tCoFix _ _) eq_refl) //.
  cbn; congruence.
Qed.

(** A normal form with a lambda head IS a lambda: an application whose head is
    a lambda is a beta redex, hence not normal. *)
Lemma whnf_tLambda_inv {Γ f na A b} :
  whnf Σ Γ f -> head f = tLambda na A b -> f = tLambda na A b.
Proof using Type.
  intros h e. destruct h as [t hn|s|na' A' B'|na' A' b'|i u args|i k u args|mfix idx args|p].
  - exfalso. pose proof (e' := whne_not_whnf_former hn).
    rewrite e in e'. discriminate e'.
  - cbn in e; discriminate e.
  - cbn in e; discriminate e.
  - cbn in e. congruence.
  - rewrite (value_head_mkApps (f := tInd _ _) eq_refl) in e. discriminate e.
  - rewrite (value_head_mkApps (f := tConstruct _ _ _) eq_refl) in e. discriminate e.
  - rewrite (value_head_mkApps (f := tCoFix _ _) eq_refl) in e. discriminate e.
  - cbn in e; discriminate e.
Qed.

(** The two halves are one mutual induction: the fourth stuck-fixpoint case
    of [whne] carries a [whnf] premise, and what it needs of that argument is
    exactly that a normal form does not step. *)
Lemma whne_whnf_whred1 Γ :
  (forall t, whne Σ Γ t -> forall v, Σ ;;; Γ |- t ⇝w v -> False)
  × (forall t, whnf Σ Γ t -> forall v, Σ ;;; Γ |- t ⇝w v -> False).
Proof using wfΣ hrel.
  apply (whne_whnf_mutrect Σ Γ
    (fun t _ => forall v, Σ ;;; Γ |- t ⇝w v -> False)
    (fun t _ => forall v, Σ ;;; Γ |- t ⇝w v -> False)); cbn.

  - (* whne_tRel: the variable has no body *)
    intros i e v h. depelim h. rewrite e in e0. discriminate e0.
  - (* whne_tRel_free *)
    intros i e v h. depelim h. rewrite e in e0. cbn in e0. discriminate e0.
  - (* whne_tVar *) intros id v h. depelim h.
  - (* whne_tEvar *) intros n l v h. depelim h.
  - (* whne_tConst: the constant has no body *)
    intros c u decl d e v h. depelim h.
    unshelve eapply declared_constant_to_gen in d, d0; tea.
    pose proof (declared_constant_inj _ _ d d0). subst decl0. congruence.
  - (* whne_tConst_free *) intros c u f v h. depelim h. now eapply f.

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
  - (* whne_tFix_irrel: the argument is normal and of irrelevant type *)
    intros mfix idx args narg fn a Targ hu hn hwa IH ht hirr v h.
    eapply whred1_tFix_stuck; [exact hu|exact IH| |exact hn|exact h].
    intros Targ' ht' hr' _. exact (hrel _ _ _ _ ht' ht hr' hirr).

  - (* whne_tCase *)
    intros ci p c brs hn IH v h. depelim h.
    + exfalso. now eapply whne_tConstruct_False.
    + (* wh_iota_irrel: its scrutinee is a constructor spine, which is not
         neutral *)
      exfalso. now eapply whne_tConstruct_False.
    + exfalso. now eapply whne_tCoFix_False.
    + now eapply IH.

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
  - intros p v h. exact (whred1_tPrim h).
Qed.

Lemma whne_whred1 {Γ t v} : whne Σ Γ t -> Σ ;;; Γ |- t ⇝w v -> False.
Proof using wfΣ hrel. intro hn. exact (fst (whne_whnf_whred1 Γ) t hn v). Qed.

(** The theorem this file is for: a weak head normal form does not step, so with
    [whred1_det] a term has at most one weak head normal form. *)
Lemma whnf_whred1 {Γ t v} : whnf Σ Γ t -> Σ ;;; Γ |- t ⇝w v -> False.
Proof using wfΣ hrel. intro hf. exact (snd (whne_whnf_whred1 Γ) t hf v). Qed.

End NoStepWhnf.

(* ========================================================================== *)
(** * A term has at most one weak head normal form                            *)
(*                                                                            *)
(*  The theorem this file exists for.  It is what [cd_ne] of (O4) needs, and  *)
(*  it replaces confluence of [red1] there.                                   *)
(* ========================================================================== *)

Section Unique.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}
        {hrel : relevance_exclusive Σ}.

Inductive whred (Γ : context) : term -> term -> Type :=
| whred_refl t : whred Γ t t
| whred_step t v u : Σ ;;; Γ |- t ⇝w v -> whred Γ v u -> whred Γ t u.

Lemma whnf_unique {Γ t u v} :
  whred Γ t u -> whnf Σ Γ u -> whred Γ t v -> whnf Σ Γ v -> u = v.
Proof using wfΣ hrel.
  intros h. revert v. induction h as [t|t w u r _ ih]; intros v hu h' hv.
  - (* [t] is already normal, so the other sequence is empty too *)
    depelim h'; [reflexivity|].
    exfalso. exact (whnf_whred1 (hrel := hrel) hu w).
  - depelim h'.
    + exfalso. exact (whnf_whred1 (hrel := hrel) hv r).
    + (* both sequences take a step, and the step is the same one *)
      pose proof (e := whred1_det (hrel := hrel) r w0). subst.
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

Definition ctx_bodies_eq (Δ Γ : context) : Prop :=
  forall i, option_map decl_body (nth_error Δ i)
            = option_map decl_body (nth_error Γ i).

Lemma ctx_bodies_eq_refl {Γ} : ctx_bodies_eq Γ Γ.
Proof. intro i; reflexivity. Qed.

Lemma ctx_bodies_eq_snoc {Δ Γ d d'} :
  ctx_bodies_eq Δ Γ -> decl_body d = decl_body d' ->
  ctx_bodies_eq (Δ ,, d) (Γ ,, d').
Proof.
  intros h e [|i]; cbn; [now rewrite e|exact (h i)].
Qed.

Lemma ctx_bodies_eq_app {Δ Γ Ξ} :
  ctx_bodies_eq Δ Γ -> ctx_bodies_eq (Δ ,,, Ξ) (Γ ,,, Ξ).
Proof.
  intro h. induction Ξ as [|d Ξ ih]; [exact h|].
  now apply ctx_bodies_eq_snoc.
Qed.

Section ContextChange.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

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
  - intros i e. apply whne_tRel_free.
    pose proof (e' := hb i). rewrite e in e'. cbn in e'.
    now destruct (nth_error Δ i).
  - intros id. apply whne_tVar.
  - intros n l. apply whne_tEvar.
  - intros c u decl d e. now eapply whne_tConst.
  - intros c u f. now apply whne_tConst_free.
  - intros f a _ IH e. now apply whne_tApp.
  - intros mfix idx args hu. now eapply whne_tFix_undef.
  - intros mfix idx args narg fn hu hn. now eapply whne_tFix_short.
  - intros mfix idx args narg fn a hu hn _ IH. now eapply whne_tFix_stuck.
  - intros mfix idx args narg fn a Targ hu hn _ IH ht hirr.
    eapply whne_tFix_irrel; [exact hu|exact hn|exact IH| |].
    + exact (context_cumulativity_typing hc hw ht).
    + destruct hirr as (s & hs & hr). exists s. split; [|exact hr].
      exact (context_cumulativity_typing hc hw hs).
  - intros ci p c brs _ IH. now apply whne_tCase.
  - intros p c _ IH. now apply whne_tProj.
  - intros t _ IH. now apply whnf_ne.
  - intros s. apply whnf_tSort.
  - intros na A B. apply whnf_tProd.
  - intros na A t. apply whnf_tLambda.
  - intros i u args. apply whnf_tInd.
  - intros i k u args. apply whnf_tConstruct.
  - intros mfix idx args. apply whnf_tCoFix.
  - intros p. apply whnf_tPrim.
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
  - eapply wh_iota; tea.
    + match goal with ht : typing Σ Γ _ _ |- _ =>
        exact (context_cumulativity_typing hc hw ht) end.
    + match goal with hi : is_relevant _ _ Γ _ |- _ =>
        destruct hi as (s & hs & hr) end.
      exists s. split; [|exact hr].
      exact (context_cumulativity_typing hc hw hs).
  - (* wh_iota_irrel.  Beyond the typing and the irrelevance, the branch-type
       premise lives under the branch context, so it moves by
       [context_cumulativity_cumulSpec0] against the EXTENDED relation, which
       [context_cumulativity_wf_local] builds out of the rule's own
       [wf_local] premise. *)
    destruct (context_cumulativity_wf_local hc hw a) as [w' h'].
    eapply wh_iota_irrel; tea.
    + exact (context_cumulativity_typing hc hw t).
    + destruct i0 as (s' & hs & hr). exists s'. split; [|exact hr].
      exact (context_cumulativity_typing hc hw hs).
    + (* the [wf_local] premise is [w'], which [tea] has already used *)
      exact (context_cumulativity_cumulSpec0 h' w' c).
  - now eapply wh_cofix_case.
  - now eapply wh_cofix_proj.
  - now eapply wh_proj.
  - eapply wh_fix; tea.
    + match goal with ht : typing Σ Γ _ _ |- _ =>
        exact (context_cumulativity_typing hc hw ht) end.
    + match goal with hi : is_relevant _ _ Γ _ |- _ =>
        destruct hi as (s & hs & hr) end.
      exists s. split; [|exact hr].
      exact (context_cumulativity_typing hc hw hs).
  - now eapply wh_fix_arg.
  - now apply wh_app.
  - now apply wh_case.
  - now apply wh_proj_c.
Qed.

End ContextChange.
