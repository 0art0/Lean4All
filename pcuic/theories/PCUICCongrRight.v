(* Distributed under the terms of the MIT license. *)
(** * The right-hand side of the three spine congruences.

    [PCUICCumulTyping.cumulSpec0_typing] is proved under a record of named
    gaps, [cumul_typing_gaps].  ONE of its fields asks that the RIGHT-hand
    term of a congruence rule is well typed at the rule's own type index,
    under exactly that rule's premises: [gaps_Case_right] ([cumul_Case]).

    There used to be three.  [gaps_Ind_right] and [gaps_Construct_right] are
    gone, and not because this file proved them: [cumul_Ind] and
    [cumul_Construct] no longer compare an argument spine, so their
    right-hand sides are bare heads and both halves close outright.  Section
    5 records what was withdrawn.

    This file takes the remaining statement verbatim and proves it from named
    hypotheses that are strictly smaller than the field.

    ** 1. What is proved outright: the spine of an application.

    Sections 1 to 4 rebuild, over the typed conversion of this branch, the
    fragment of upstream's [PCUICSpine.v] that the first two fields need:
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

    The last two are the inversion "onto the inductive spine" that the
    comments on (G6) and (G7) in [PCUICCumulTyping.v] name as missing.  They
    are the reason the two fields reduce to a statement about spines alone,
    with no typing derivation left in it.

    ** 2. [cumul_Ind] and [cumul_Construct]: nothing is left.

    Both fields used to be FALSE, for an environment declaring a cumulative
    inductive, and the reduction this file used to perform was faithful enough
    that the counterexample showed up verbatim in the hypothesis it reduced
    to.  That defect was first closed at the source, by comparing the
    instances POSITIONWISE at [Conv] rather than through the declaration's
    variance.  The spine itself has since been removed from both rules, for
    the same reason: it existed only to carry inductive cumulativity.  With no
    spine there is no transport to perform, so section 5's two hypotheses are
    withdrawn along with the fields they served.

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
    Validity enters through [PCUICValidity.validity_global], already a field
    of [cumul_typing_gaps], and supplies the sort of the [type_Cumul] step,
    which is why the congruence hypothesis takes that sort as an argument
    instead of producing one.  None of the transports is implied by anything
    on this branch.  The value of the section is that it names them
    separately and shows the assembly is otherwise complete; it is not a
    reduction to known metatheory.

    Nothing here is admitted and this file declares no [Axiom], [Parameter]
    or [Hypothesis]: every residue is a [Context] of a section, so it shows
    in the statement of the lemma that uses it. *)

From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICEquality PCUICCumulativitySpec
     PCUICTyping PCUICGlobalEnv PCUICValidity.

From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

Set Default Goal Selector "!".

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
Inductive typing_spine {cf : checker_flags} (Σ : global_env_ext) (Γ : context)
  : term -> list term -> term -> Type :=
| tsp_nil T : typing_spine Σ Γ T [] T
| tsp_cumul T T' s args U :
    Σ ;;; Γ |- T' : tSort s ->
    cumulSpec0 typing Σ Γ Cumul T T' (tSort s) ->
    typing_spine Σ Γ T' args U ->
    typing_spine Σ Γ T args U
| tsp_cons na A B s hd tl U :
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- hd : A ->
    typing_spine Σ Γ (B {0 := hd}) tl U ->
    typing_spine Σ Γ (tProd na A B) (hd :: tl) U.

Derive Signature for typing_spine.

(** Upstream's [type_mkApps]: a spine is exactly what it takes to type an
    application.  [tsp_cumul] is [type_Cumul] and [tsp_cons] is [type_App],
    so the proof is the identity on constructors. *)
Lemma type_mkApps {cf : checker_flags} {Σ : global_env_ext} {Γ f T args U} :
  Σ ;;; Γ |- f : T ->
  typing_spine Σ Γ T args U ->
  Σ ;;; Γ |- mkApps f args : U.
Proof.
  intros hf sp. revert f hf.
  induction sp as [ T
                  | T T' s args U hT' hcum sp ih
                  | na A B s hd tl U hprod hhd sp ih ];
    intros f hf.
  - exact hf.
  - exact (ih f (type_Cumul Σ Γ f T T' s hf hT' hcum)).
  - exact (ih (tApp f hd) (type_App Σ Γ f na A B s hd hprod hf hhd)).
Qed.

(** Appending a cumulativity step at the END of a spine. *)
Lemma typing_spine_cumul_end {cf : checker_flags} {Σ : global_env_ext}
  {Γ S args A B s} :
  typing_spine Σ Γ S args A ->
  Σ ;;; Γ |- B : tSort s ->
  cumulSpec0 typing Σ Γ Cumul A B (tSort s) ->
  typing_spine Σ Γ S args B.
Proof.
  intros sp. induction sp as [ T
                             | T T' s' args U hT' hcum sp ih
                             | na A' B' s' hd tl U hprod hhd sp ih ];
    intros hB hc.
  - exact (tsp_cumul _ _ _ _ _ _ _ hB hc (tsp_nil _ _ _)).
  - exact (tsp_cumul _ _ _ _ _ _ _ hT' hcum (ih hB hc)).
  - exact (tsp_cons _ _ _ _ _ _ _ _ _ hprod hhd (ih hB hc)).
Qed.

(** Appending one argument at the END of a spine whose codomain is a
    product. *)
Lemma typing_spine_app {cf : checker_flags} {Σ : global_env_ext} {Γ S args T} :
  typing_spine Σ Γ S args T ->
  forall na A B s a,
    T = tProd na A B ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    typing_spine Σ Γ S (args ++ [a]) (B {0 := a}).
Proof.
  intros sp. induction sp as [ T
                             | T T' s' args U hT' hcum sp ih
                             | na' A' B' s' hd tl U hprod hhd sp ih ];
    intros na A B s a e hprod' ha.
  - subst T. exact (tsp_cons _ _ _ _ _ _ _ _ _ hprod' ha (tsp_nil _ _ _)).
  - exact (tsp_cumul _ _ _ _ _ _ _ hT' hcum (ih _ _ _ _ _ e hprod' ha)).
  - exact (tsp_cons _ _ _ _ _ _ _ _ _ hprod hhd (ih _ _ _ _ _ e hprod' ha)).
Qed.

(** A spine with no arguments is a chain of [type_Cumul] steps.  Composing
    such a chain in front of, and behind, an arbitrary spine.  The empty
    argument list is passed as an equation so that the inductions do not have
    to eliminate a non-variable index. *)
Lemma typing_spine_chain_front {cf : checker_flags} {Σ : global_env_ext}
  {Γ A l S} :
  typing_spine Σ Γ A l S ->
  l = [] ->
  forall args T, typing_spine Σ Γ S args T -> typing_spine Σ Γ A args T.
Proof.
  intros ch. induction ch as [ T
                             | T T' s args U hT' hcum ch ih
                             | na A' B s hd tl U hprod hhd ch ih ];
    intros e args' U' sp.
  - exact sp.
  - exact (tsp_cumul _ _ _ _ _ _ _ hT' hcum (ih e args' U' sp)).
  - discriminate e.
Qed.

Lemma typing_spine_chain_end {cf : checker_flags} {Σ : global_env_ext}
  {Γ A l T} :
  typing_spine Σ Γ A l T ->
  l = [] ->
  forall S args, typing_spine Σ Γ S args A -> typing_spine Σ Γ S args T.
Proof.
  intros ch. induction ch as [ T
                             | T T' s args U hT' hcum ch ih
                             | na A' B s hd tl U hprod hhd ch ih ];
    intros e S args' sp.
  - exact sp.
  - exact (ih e S args' (typing_spine_cumul_end sp hT' hcum)).
  - discriminate e.
Qed.

(* ========================================================================== *)
(** * 2. Inverting an application                                             *)
(* ========================================================================== *)

(** Only [type_App] and [type_Cumul] can conclude at a subject [tApp t a];
    every other rule has a former that is not an application.  The [tsp_cumul]
    chain at the end collects the [type_Cumul] steps. *)
Lemma inversion_App {cf : checker_flags} {Σ : global_env_ext} {Γ tm T}
  (H : Σ ;;; Γ |- tm : T) :
  forall t a, tm = tApp t a ->
  ∑ na A B s,
    (Σ ;;; Γ |- tProd na A B : tSort s) ×
    (Σ ;;; Γ |- t : tProd na A B) ×
    (Σ ;;; Γ |- a : A) ×
    typing_spine Σ Γ (B {0 := a}) [] T.
Proof.
  induction H; intros hd0 arg0 heq; try discriminate heq.
  - (* type_App *)
    noconf heq.
    do 4 eexists.
    refine (_, (_, (_, tsp_nil _ _ _))); eassumption.
  - (* type_Cumul *)
    destruct (IHtyping1 hd0 arg0 heq) as (na & A' & B' & s' & hprod & ht & ha & ch).
    exists na, A', B', s'.
    refine (hprod, (ht, (ha, _))).
    eapply typing_spine_cumul_end; [ exact ch | eassumption | eassumption ].
Qed.

(** Upstream's [inversion_mkApps]. *)
Lemma typing_spine_inv {cf : checker_flags} {Σ : global_env_ext} {Γ f args T} :
  Σ ;;; Γ |- mkApps f args : T ->
  ∑ S, (Σ ;;; Γ |- f : S) × typing_spine Σ Γ S args T.
Proof.
  revert T. induction args as [|a args ih] using rev_ind; intros T h.
  - exists T. exact (h, tsp_nil _ _ _).
  - rewrite mkApps_app in h. cbn in h.
    destruct (inversion_App h _ _ eq_refl)
      as (na & A & B & s & hprod & ht & ha & ch).
    destruct (ih _ ht) as [S [hf sp]].
    exists S. refine (hf, _).
    refine (typing_spine_chain_end ch eq_refl S (args ++ [a]) _).
    exact (typing_spine_app sp na A B s a eq_refl hprod ha).
Qed.

(* ========================================================================== *)
(** * 3. Inverting the two global heads                                       *)
(* ========================================================================== *)

Lemma inversion_Ind {cf : checker_flags} {Σ : global_env_ext} {Γ tm T}
  (H : Σ ;;; Γ |- tm : T) :
  forall i u, tm = tInd i u ->
  ∑ mdecl idecl,
    declared_inductive Σ i mdecl idecl ×
    consistent_instance_ext Σ mdecl.(ind_universes) u ×
    typing_spine Σ Γ (idecl.(ind_type)@[u]) [] T.
Proof.
  induction H; intros ind0 inst0 heq; try discriminate heq.
  - (* type_Ind *)
    noconf heq. do 2 eexists.
    refine (_, (_, tsp_nil _ _ _)); eassumption.
  - (* type_Cumul *)
    destruct (IHtyping1 ind0 inst0 heq) as (mdecl & idecl & isdecl & cu & ch).
    exists mdecl, idecl.
    refine (isdecl, (cu, _)).
    eapply typing_spine_cumul_end; [ exact ch | eassumption | eassumption ].
Qed.

Lemma inversion_Construct {cf : checker_flags} {Σ : global_env_ext} {Γ tm T}
  (H : Σ ;;; Γ |- tm : T) :
  forall i k u, tm = tConstruct i k u ->
  ∑ mdecl idecl cdecl,
    declared_constructor Σ (i, k) mdecl idecl cdecl ×
    consistent_instance_ext Σ mdecl.(ind_universes) u ×
    typing_spine Σ Γ (type_of_constructor mdecl cdecl (i, k) u) [] T.
Proof.
  induction H; intros ind0 idx0 inst0 heq; try discriminate heq.
  - (* type_Construct *)
    noconf heq. do 3 eexists.
    refine (_, (_, tsp_nil _ _ _)); eassumption.
  - (* type_Cumul *)
    destruct (IHtyping1 ind0 idx0 inst0 heq)
      as (mdecl & idecl & cdecl & isdecl & cu & ch).
    exists mdecl, idecl, cdecl.
    refine (isdecl, (cu, _)).
    eapply typing_spine_cumul_end; [ exact ch | eassumption | eassumption ].
Qed.

(* ========================================================================== *)
(** * 4. The spine of a declared head                                         *)
(* ========================================================================== *)

Section HeadSpine.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Inversion of a typing whose SUBJECT is an inductive spine, onto the
    inductive's own arity.  This is the "inversion of the left-hand typing
    onto the inductive spine" that the comment on (G6) in
    [PCUICCumulTyping.v] names.  Note that the declaration is an input: the
    inversion produces one of its own and the two are identified by
    [declared_inductive_inj], which is why [wf Σ] is needed here and nowhere
    else in sections 1 to 3. *)
Lemma ind_head_spine {Γ i u mdecl idecl args A} :
  declared_inductive Σ i mdecl idecl ->
  Σ ;;; Γ |- mkApps (tInd i u) args : A ->
  typing_spine Σ Γ (idecl.(ind_type)@[u]) args A.
Proof using wfΣ.
  intros isdecl h.
  destruct (typing_spine_inv h) as [S [hind sp]].
  destruct (inversion_Ind hind i u eq_refl) as (mdecl' & idecl' & isdecl' & _ & ch).
  unshelve eapply declared_inductive_to_gen in isdecl, isdecl'; tea.
  destruct (declared_inductive_inj isdecl isdecl') as [-> ->].
  exact (typing_spine_chain_front ch eq_refl args A sp).
Qed.

(** The same for a constructor spine, onto [type_of_constructor]. *)
Lemma construct_head_spine {Γ i k u mdecl idecl cdecl args A} :
  declared_constructor Σ (i, k) mdecl idecl cdecl ->
  Σ ;;; Γ |- mkApps (tConstruct i k u) args : A ->
  typing_spine Σ Γ (type_of_constructor mdecl cdecl (i, k) u) args A.
Proof using wfΣ.
  intros isdecl h.
  destruct (typing_spine_inv h) as [S [hctor sp]].
  destruct (inversion_Construct hctor i k u eq_refl)
    as (mdecl' & idecl' & cdecl' & isdecl' & _ & ch).
  unshelve eapply declared_constructor_to_gen in isdecl, isdecl'; tea.
  destruct (declared_constructor_inj isdecl isdecl') as [-> [-> ->]].
  exact (typing_spine_chain_front ch eq_refl args A sp).
Qed.

End HeadSpine.

(* ========================================================================== *)
(** * 5. WITHDRAWN: [gaps_Ind_right] and [gaps_Construct_right] are GONE      *)
(*                                                                            *)
(*  This section reduced those two fields of [cumul_typing_gaps] to two       *)
(*  hypotheses about transporting a spine from one universe instance to       *)
(*  another, [ind_spine_instance] and [construct_spine_instance].  Both        *)
(*  fields have since been DELETED from the record, and not because they were *)
(*  proved: [cumul_Ind] and [cumul_Construct] no longer compare an argument    *)
(*  spine at all, so their right-hand sides are bare heads that [type_Ind] and *)
(*  [type_Construct] type outright, followed by one [type_Cumul] step over the *)
(*  universe-instance congruence.  Cases 5 and 6 of                            *)
(*  [PCUICCumulTyping.cumulSpec0_typing] close there, with nothing assumed.    *)
(*                                                                            *)
(*  So the reduction had no client left, and its two hypotheses are removed    *)
(*  with it.  Sections 1 to 4 stay: [typing_spine], [type_mkApps],             *)
(*  [typing_spine_inv], [ind_head_spine] and [construct_head_spine] are proved *)
(*  outright and are the branch's only inversion onto an application spine.    *)
(* ========================================================================== *)

(* ========================================================================== *)
(** * 6. [gaps_Case_right]                                                    *)
(* ========================================================================== *)

Section CaseCongruence.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The seven premises of [cumul_Case], packaged so that the five hypotheses
    below can each be stated with exactly them and no more. *)
Definition case_right_premises Γ ci p p' pty ps c c' brs brs' typs indices
  mdecl idecl : Type :=
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ×
  (Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps) ×
  case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl indices predctx ×
  case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl ptm brs ×
  cumul_predicate (fun Δ x y z => cumulSpec0 typing Σ Δ Conv x y z)
    (compare_universe Σ Conv) Γ p p' pty ps ×
  cumulSpec0 typing Σ Γ Conv c c'
    (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ×
  cumul_branches (fun Δ x y z => cumulSpec0 typing Σ Δ Conv x y z)
    Γ p brs brs' typs.

(** ** What is missing, stated exactly.

    Unlike sections 4 and 5 this is NOT a reduction to a smaller piece of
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

    [gaps_validity] (that is [PCUICValidity.validity_global], already a field
    of [cumul_typing_gaps], so no new debt) gives the sort at which the
    [type_Cumul] step happens.  This is the appeal to validity that the
    record's comment on (G8) predicts, and isolating it is the point of
    splitting [case_right_cumul] off: that hypothesis is now the type-level
    congruence for [tCase] and nothing else.

    The four transports are each a premise of [cumul_predicate] or
    [cumul_branches] read as a typing statement, and each needs the same two
    things case 13 of [PCUICCumulTyping.v] is described as needing: the
    typing of the right-hand side of a conversion, and the relation between
    the two instantiated case contexts [case_predicate_context ... p] and
    [case_predicate_context ... p'], which differ by the parameter
    substitution and the universe instance and which
    [context_cumulativity_typing] would consume once they are related
    declaration by declaration.

    [case_right_scrut] is stated with the SAME [indices] as the left-hand
    side.  That is deliberate: [cumul_Case] carries no conversion for the
    indices, and the conclusion type of the field is built over [indices], so
    a transport that changed them could not feed [type_Case] here.  What
    moves in the scrutinee's type is the instance and the parameters, both of
    which [cumul_predicate] relates. *)

Context (hvalidity : validity_global Σ).

Definition CaseRightScrutLeftStatement : Type :=
  forall Γ ci p p' pty ps c c' brs brs' typs indices mdecl idecl,
  case_right_premises Γ ci p p' pty ps c c' brs brs' typs indices mdecl idecl ->
  Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst))
                        (p.(pparams) ++ indices).

Definition CaseRightPreturnStatement : Type :=
  forall Γ ci p p' pty ps c c' brs brs' typs indices mdecl idecl,
  case_right_premises Γ ci p p' pty ps c c' brs brs' typs indices mdecl idecl ->
  Σ ;;; Γ ,,, case_predicate_context ci.(ci_ind) mdecl idecl p'
    |- p'.(preturn) : tSort ps.

Definition CaseRightScrutStatement : Type :=
  forall Γ ci p p' pty ps c c' brs brs' typs indices mdecl idecl,
  case_right_premises Γ ci p p' pty ps c c' brs brs' typs indices mdecl idecl ->
  Σ ;;; Γ |- c' : mkApps (tInd ci.(ci_ind) p'.(puinst))
                         (p'.(pparams) ++ indices).

Definition CaseRightSideStatement : Type :=
  forall Γ ci p p' pty ps c c' brs brs' typs indices mdecl idecl,
  case_right_premises Γ ci p p' pty ps c c' brs brs' typs indices mdecl idecl ->
  case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p' ps mdecl idecl indices
    (case_predicate_context ci.(ci_ind) mdecl idecl p').

Definition CaseRightBranchesStatement : Type :=
  forall Γ ci p p' pty ps c c' brs brs' typs indices mdecl idecl,
  case_right_premises Γ ci p p' pty ps c c' brs brs' typs indices mdecl idecl ->
  case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p' ps mdecl idecl
    (it_mkLambda_or_LetIn (case_predicate_context ci.(ci_ind) mdecl idecl p')
                          p'.(preturn))
    brs'.

Definition CaseRightCumulStatement : Type :=
  forall Γ ci p p' pty ps c c' brs brs' typs indices mdecl idecl,
  case_right_premises Γ ci p p' pty ps c c' brs brs' typs indices mdecl idecl ->
  forall s,
    (Σ ;;; Γ |- mkApps (it_mkLambda_or_LetIn
                          (case_predicate_context ci.(ci_ind) mdecl idecl p)
                          p.(preturn))
                       (indices ++ [c]) : tSort s) ->
    cumulSpec0 typing Σ Γ Cumul
      (mkApps (it_mkLambda_or_LetIn
                 (case_predicate_context ci.(ci_ind) mdecl idecl p')
                 p'.(preturn))
              (indices ++ [c']))
      (mkApps (it_mkLambda_or_LetIn
                 (case_predicate_context ci.(ci_ind) mdecl idecl p)
                 p.(preturn))
              (indices ++ [c]))
      (tSort s).

Context (case_right_scrut_left : CaseRightScrutLeftStatement).

Context (case_right_preturn : CaseRightPreturnStatement).

Context (case_right_scrut : CaseRightScrutStatement).

Context (case_right_side : CaseRightSideStatement).

Context (case_right_branches : CaseRightBranchesStatement).

(** The type-level congruence for [tCase]: the two case types are related at
    whatever sort the left one lives in.  The sort is an argument rather than
    an existential precisely so that this hypothesis says nothing about
    validity: the sort is the one validity has already produced. *)
Context (case_right_cumul : CaseRightCumulStatement).

(** ** (G8), verbatim. *)
Lemma cumul_Case_right :
  forall Γ ci p p' pty ps c c' brs brs' typs indices mdecl idecl,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
    case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
      typing Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
      typing Σ Γ ci p ps mdecl idecl ptm brs ->
    cumul_predicate (fun Δ x y z => cumulSpec0 typing Σ Δ Conv x y z)
      (compare_universe Σ Conv) Γ p p' pty ps ->
    cumulSpec0 typing Σ Γ Conv c c'
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    cumul_branches (fun Δ x y z => cumulSpec0 typing Σ Δ Conv x y z)
      Γ p brs brs' typs ->
    Σ ;;; Γ |- tCase ci p' c' brs' : mkApps ptm (indices ++ [c]).
Proof using wfΣ hvalidity case_right_scrut_left case_right_preturn
            case_right_scrut case_right_side case_right_branches
            case_right_cumul.
  intros Γ ci p p' pty ps c c' brs brs' typs indices mdecl idecl predctx ptm.
  intros isdecl hret hside hbrs hpred hc hbrs'.
  pose (prem := (isdecl, (hret, (hside, (hbrs, (hpred, (hc, hbrs'))))))
        : case_right_premises Γ ci p p' pty ps c c' brs brs' typs indices
            mdecl idecl).
  (* the LEFT-hand case expression, typed by [type_Case] from the rule's own
     premises together with the typing of its scrutinee *)
  pose proof (type_Case Σ Γ ci p c brs indices ps mdecl idecl isdecl hret
                (case_right_scrut_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ prem)
                hside hbrs) as hleft.
  (* validity turns it into the sort the [type_Cumul] step needs *)
  destruct (validity_mod hvalidity hleft) as (_ & s & hsort & _). cbn in hsort.
  eapply (type_Cumul Σ Γ _ _ _ s);
    [ | exact hsort
      | exact (case_right_cumul _ _ _ _ _ _ _ _ _ _ _ _ _ _ prem s hsort) ].
  exact (type_Case Σ Γ ci p' c' brs' indices ps mdecl idecl
           isdecl
           (case_right_preturn _ _ _ _ _ _ _ _ _ _ _ _ _ _ prem)
           (case_right_scrut _ _ _ _ _ _ _ _ _ _ _ _ _ _ prem)
           (case_right_side _ _ _ _ _ _ _ _ _ _ _ _ _ _ prem)
           (case_right_branches _ _ _ _ _ _ _ _ _ _ _ _ _ _ prem)).
Qed.

End CaseCongruence.
