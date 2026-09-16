(* Distributed under the terms of the MIT license. *)
(** * What typing contributes to progress: the blocked shapes.

    Conversion/PCUICWhnfProgress.v proves progress for the deterministic weak
    head strategy with NO typing, so its conclusion has a third outcome
    besides "is a weak head normal form" and "steps": [whblocked], an
    eliminator sitting on a value it cannot consume.  This file is the typing
    side of that theorem.

    ** [NoBlockStatement] is REFUTABLE and must not be assumed

    The statement

      [forall Γ t A, Σ ;;; Γ |- t : A -> whblocked Γ t -> False]

    is FALSE, and section 7 derives [False] from it at any environment with an
    inductive type with a constructor.  [whblocked] is a purely
    syntactic classification with no premise saying that the term does not
    step, and its [whb_case], [whb_proj] and [whb_fix] leaves therefore hold
    at GENUINE REDEXES.  [tCase ci p (mkApps (tConstruct ind k u) args) brs] is
    blocked by [whb_case] whatever its typing, since a constructor application
    is a weak head normal form and is not neutral.  So the statement says that
    no well typed iota redex exists, which is what
    [no_block_refutes_iota] (and [no_block_refutes_proj],
    [no_block_refutes_cofix]) exhibits: the refutation needs no counter-model,
    only the two classification lemmas of Conversion/PCUICNormalLegacy.v.

    What is true, and what a use of that statement actually needs, is that a
    well typed blocked term STEPS, or is a normal form after all.  That is
    [whblocked_typed] below, and [red_typed_to_whnf_whnf] is [whnf_of] itself:
    iterating the strategy from a well typed term reaches a weak head normal
    form, the blocked outcome having been consumed by the extra step rather
    than contradicted.  Conversion/PCUICAlgoConvSym.v takes the five residues
    of this file and gets [whnf_of] proved.

    ** An irrelevant scrutinee

    "A well typed blocked term steps" needs a strategy step at a match on a
    constructor application of IRRELEVANT type: [wh_iota] fires only at a
    scrutinee whose type is RELEVANT, and such a [tCase] is not a weak head
    normal form either.  The step is [wh_iota_irrel], the
    restriction of [PCUICReduction.red_iota_irrel] to a constructor spine,
    because such a match genuinely has to compute.  It is not
    subsumed by putting proof irrelevance at the comparison layer in
    [cd_PI]: [cd_PI] asks the type of the COMPARISON to be
    irrelevant and [cumul_iota_irrel] asks the type of the SCRUTINEE to be,
    and the match itself may well be relevant.  See the header of
    Conversion/PCUICNormalLegacy.v.

    At the [tProj] the question does not arise: [wh_proj] carries no relevance
    premise, so a well typed projection on a constructor spine fires whatever
    the record's relevance.

    At the FIXPOINT there is a shape that does not step and IS
    classified: [wh_fix] asks for a relevant structural argument, and
    [whne_tFix_irrel] makes a fixpoint whose structural argument is a normal
    form of irrelevant type neutral.  So the conclusion of [whblocked_typed]
    is "steps, or is one of those stuck fixpoints", [irrel_block] being that
    shape, closed under the same four congruences as [whblocked]; and
    [irrel_block_whnf] collapses it into [whnf], which is what the
    normalisation loop wants.

    ** What is proved and what is parked

    Proved outright, with no hypothesis beyond [wf Σ]:

    - the [tPrim] cases everywhere: [type_Prim] is COMMENTED OUT in
      PCUICTyping.v on this branch, so no rule concludes at a [tPrim] subject
      and [no_typing_tPrim] closes them;
    - the [tCoFix] scrutinee of a [tCase] and of a [tProj]: [wh_cofix_case]
      and [wh_cofix_proj] fire, their only side condition being that the
      cofixpoint unfolds, which inversion of [type_CoFix] gives;
    - all four congruence leaves of [whblocked], by inversion of typing at the
      surrounding eliminator;
    - the plumbing: inversion of [type_App], the spine of an applied head, and
      inversion of [type_CoFix], each in the retyping-function style of
      PCUICIotaTyping.v.

    Parked, as named [Context] hypotheses of the main section, in the style of
    Conversion/PCUICAlgoConvType.v:

    - [no_type_former_at_prod] and [no_junk_at_ind]: the ill typed shapes.
      Both are inversion of the TYPED conversion, which is the branch's
      standing gap (see the parked [ind_arity_upto_not_sort] and
      [ind_arity_upto_tProd_inv] of Conversion/PCUICTypeShape.v).  The first
      says a sort and a product are not functions, and is used at those two
      shapes only; the second says a sort, a product, a lambda and an
      inductive application are not elements of an inductive type, and is
      used at those four.

      Both are now settled in PCUICInjectivity.v, over the injectivity of the
      type constructors (Property 1 of Meven Lennon-Bertrand, FSCD 2025).
      The first is PROVED, as [no_type_former_at_prod_of_inj].  The second is
      FALSE as stated: [ind_junk] reads the HEAD of its subject, so it holds
      of [tApp (tLambda na A b) a], and a beta redex is well typed at an
      inductive type in any environment that declares one.  What is proved
      there is the REPAIR, [no_junk_at_whnf_ind], which adds the premise
      [whnf Sigma Gamma t]; nothing is lost, since the four shapes this file
      applies the statement at are all weak head normal forms.
    - [case_ctor_fires], [proj_ctor_fires], [fix_fires]: the redex leaves.
      These are the canonicity-flavoured residue the header of
      Conversion/PCUICWhnfProgress.v announces.  [case_ctor_fires] and
      [proj_ctor_fires] carry the side conditions of [wh_iota], of
      [wh_iota_irrel] and of [wh_proj], which upstream come out of
      [PCUICInductiveInversion.Construct_Ind_ind_eq] (the constructor's
      inductive is the eliminated one and its spine has the arity of the
      branch context); [fix_fires] additionally needs that the structural
      argument of a well typed fixpoint has an inductive type, which is
      [wf_fixpoint] plus injectivity of [tProd].  Only [fix_fires] carries the
      irrelevant escape, which is what makes it TRUE as stated; the other two
      need none.

    Nothing is admitted and this file declares no axiom. *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICCumulativitySpec
     PCUICReduction PCUICGlobalEnv PCUICSN PCUICIotaTyping.
(** [PCUICNormal] first: both it and [PCUICNormalLegacy] define [whnf],
    [whne] and [whred1], and this file is about the LEGACY ones. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal.
From MetaRocq.PCUIC Require Import
     PCUICNormalLegacy PCUICAlgoConv PCUICWhnfProgress
     PCUICOpenStatements.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

(* ========================================================================== *)
(** * 1. Inversion of typing at the shapes the blocked leaves produce         *)
(* ========================================================================== *)

Section Inversion.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** Inversion of [tApp], in the retyping-function style of
    [PCUICIotaTyping.inversion_Proj]: only [type_App] and [type_Cumul]
    conclude at a [tApp] subject, and the passage to the ambient type is
    returned as a function rather than as a [cumulSpec0] derivation, which is
    what makes the induction go through with no reflexivity lemma for the
    typed conversion. *)
Lemma inversion_App {Γ f a T} :
  Σ ;;; Γ |- tApp f a : T ->
  ∑ na A B, (Σ ;;; Γ |- f : tProd na A B) × (Σ ;;; Γ |- a : A)
            × (forall t, Σ ;;; Γ |- t : B {0 := a} -> Σ ;;; Γ |- t : T).
Proof using wfΣ.
  intro H. depind H.
  - eexists _, _, _. refine (_, (_, _)); try eassumption.
    intros t' ht'. exact ht'.
  - specialize (IHtyping1 wfΣ).
    destruct IHtyping1 as (na & A' & B' & hf & ha & hret).
    eexists _, _, _. refine (hf, (ha, _)).
    intros t' ht'. eapply type_Cumul; [exact (hret _ ht')|..]; eassumption.
Qed.

(** The head of a spine typed at a product is itself typed at a product.  One
    [inversion_App] per argument. *)
Lemma typing_mkApps_head_prod {Γ h l na A B} :
  Σ ;;; Γ |- mkApps h l : tProd na A B ->
  ∑ na' A' B', Σ ;;; Γ |- h : tProd na' A' B'.
Proof using wfΣ.
  revert na A B. induction l using rev_ind; intros na A B hT.
  - cbn in hT. now eexists _, _, _.
  - rewrite mkApps_app /= in hT.
    destruct (inversion_App hT) as (na' & A' & B' & hf & _ & _).
    now eapply IHl.
Qed.

(** No rule concludes at a [tPrim] subject: [type_Prim] is commented out in
    PCUICTyping.v on this branch, so a primitive is never well typed and every
    blocked leaf that exhibits one closes here. *)
Lemma no_typing_tPrim {Γ p T} : Σ ;;; Γ |- tPrim p : T -> False.
Proof using wfΣ.
  intro H. depind H. now apply (IHtyping1 wfΣ).
Qed.

(** Inversion of [tCoFix]: only [type_CoFix] and [type_Cumul] conclude at it,
    and [type_CoFix] carries exactly the premise [unfold_cofix] needs. *)
Lemma inversion_CoFix {Γ mfix idx T} :
  Σ ;;; Γ |- tCoFix mfix idx : T -> ∑ d, nth_error mfix idx = Some d.
Proof using wfΣ.
  intro H. depind H.
  - now eexists.
  - now apply (IHtyping1 wfΣ).
Qed.

(** What [wh_cofix_case] and [wh_cofix_proj] ask of a cofixpoint spine: it
    unfolds.  The spine is peeled with [typing_mkApps_head_prod], so this is
    the only place where the argument of the eliminator has to be typed at
    all. *)
Lemma cofix_spine_unfold {Γ mfix idx args T} :
  Σ ;;; Γ |- mkApps (tCoFix mfix idx) args : T ->
  ∑ narg fn, unfold_cofix mfix idx = Some (narg, fn).
Proof using wfΣ.
  intro h.
  assert (hc : ∑ T', Σ ;;; Γ |- tCoFix mfix idx : T').
  { clear -h wfΣ. revert T h. induction args using rev_ind; intros T h.
    - cbn in h. now eexists.
    - rewrite mkApps_app /= in h.
      destruct (inversion_App h) as (na & A & B & hf & _ & _).
      now eapply IHargs. }
  destruct hc as [T' hc]. destruct (inversion_CoFix hc) as [d hd].
  unfold unfold_cofix. rewrite hd. now eexists _, _.
Qed.

End Inversion.

(* ========================================================================== *)
(** * 2. The shape of a weak head normal form that is not neutral             *)
(* ========================================================================== *)

(** The seven value shapes.  A normal form that is not neutral is one of
    them, by the same case analysis as [PCUICNormalLegacy.whnf_whne]. *)
Inductive value_shape : term -> Type :=
| vs_sort s : value_shape (tSort s)
| vs_prod na A B : value_shape (tProd na A B)
| vs_lambda na A b : value_shape (tLambda na A b)
| vs_ind ind u args : value_shape (mkApps (tInd ind u) args)
| vs_construct ind k u args : value_shape (mkApps (tConstruct ind k u) args)
| vs_cofix mfix idx args : value_shape (mkApps (tCoFix mfix idx) args)
| vs_prim p : value_shape (tPrim p).

Lemma whnf_value_shape {cf : checker_flags} {Σ : global_env_ext} {Γ t} :
  whnf Σ Γ t -> (whne Σ Γ t -> False) -> value_shape t.
Proof.
  intros h hn.
  destruct h as [t hne|s|na A B|na A b|i u args|i k u args|mfix idx args].
  - exfalso. exact (hn hne).
  - apply vs_sort.
  - apply vs_prod.
  - apply vs_lambda.
  - apply vs_ind.
  - apply vs_construct.
  - apply vs_cofix.
Qed.

(* ========================================================================== *)
(** * 3. The blocked shapes that carry no step                                *)
(* ========================================================================== *)

(** The ONE leaf that a well typed blocked term can still be: a fixpoint whose
    recursive DECLARATION is irrelevant.  [wh_fix] and [wh_fix_arg] both
    select at [Some Relevant], so neither fires; and unlike the [tCase] and
    the [tProj] leaves this one is already classified, by [whne_tFix_irrel],
    which selects at [Some Irrelevant].  Nothing about the argument enters:
    the selector reads the fixpoint's declared telescope.

    There is no [tCase] or [tProj] leaf: a well typed [tCase] on a constructor
    spine steps whatever the relevance of the scrutinee's type, by [wh_iota]
    or by [wh_iota_irrel], and at a [tProj] the question does not arise,
    [wh_proj] carrying no relevance premise at all.  See the header of
    Conversion/PCUICNormalLegacy.v.

    Closed under the four congruences of [whblocked], so that the theorem can
    be proved by a plain induction on [whblocked]. *)
Inductive irrel_block {cf : checker_flags} (Σ : global_env_ext) (Γ : context)
  : term -> Type :=
| ib_fix mfix idx args a narg fn :
    unfold_fix mfix idx = Some (narg, fn) -> #|args| = narg ->
    fix_relevance Σ mfix idx = Some Irrelevant ->
    irrel_block Σ Γ (tApp (mkApps (tFix mfix idx) args) a)

| ib_app f a : irrel_block Σ Γ f -> irrel_block Σ Γ (tApp f a)
(** As in [whb_case_c], the congruence walks into the scrutinee only at a
    RELEVANT match: at an irrelevant one the match itself is what is stuck,
    and the scrutinee is not looked at. *)
| ib_case_c ci p c brs T :
    typing Σ Γ c T ->
    inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
    irrel_block Σ Γ c -> irrel_block Σ Γ (tCase ci p c brs)
| ib_proj_c pr c : irrel_block Σ Γ c -> irrel_block Σ Γ (tProj pr c)
(** An IRRELEVANT match whose deep test rejects.  [whb_case_irrel] reports
    every irrelevant match as blocked, because progress has no typing to
    decide it with; with a typing derivation the match either fires or is
    stuck exactly here, which is [whne_tCase_irrel]. *)
| ib_case_irrel ci p c brs (d : irrelevant_case_data Σ Γ ci p c brs) nl nr :
    deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort) ->
    deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort) ->
    normal_form_eqb Σ nl nr = false ->
    irrel_block Σ Γ (tCase ci p c brs)

(** The two premises [whb_fix_arg] carries are kept here as well: without them
    the spine [args ++ [a]] is not known to have its structural argument in
    last position, which is what makes the whole application neutral. *)
| ib_fix_arg mfix idx args a narg fn :
    unfold_fix mfix idx = Some (narg, fn) -> #|args| = narg ->
    irrel_block Σ Γ a -> irrel_block Σ Γ (tApp (mkApps (tFix mfix idx) args) a).

(** The fixpoint leaf of [irrel_block] is covered by [whne]: it is
    [whne_tFix_irrel], at the spine that ends with the structural argument. *)
Lemma ib_fix_whne {cf : checker_flags} {Σ : global_env_ext}
      {Γ mfix idx args a narg fn} :
  unfold_fix mfix idx = Some (narg, fn) -> #|args| = narg ->
  fix_relevance Σ mfix idx = Some Irrelevant ->
  whne Σ Γ (tApp (mkApps (tFix mfix idx) args) a).
Proof.
  intros hu hlen hfr.
  rewrite mkApps_snoc.
  eapply whne_tFix_irrel; [exact hu| |exact hfr].
  rewrite nth_error_app2; [lia|]. rewrite hlen Nat.sub_diag //.
Qed.

(** ** [irrel_block] collapses into [whne]

    Every leaf and every congruence of [irrel_block] is now a shape
    Conversion/PCUICNormalLegacy.v classifies, so the third outcome of
    [whblocked_typed] below is not a third outcome at all.  The induction is
    strengthened over a SPINE of further arguments, because the [ib_app] case
    hands back a neutral term that may be a fixpoint spine, and
    [whne_tApp] excludes those: what carries such a term over one more
    argument is the fixpoint constructor it came from, at the longer spine. *)

Lemma mkApps_snoc_app (g : term) (args : list term) (a : term) (l : list term) :
  mkApps (tApp (mkApps g args) a) l = mkApps g ((args ++ [a]) ++ l).
Proof. rewrite mkApps_app -mkApps_snoc //. Qed.

Lemma nth_error_snoc_app {A} (args : list A) (a : A) (l : list A) {narg} :
  #|args| = narg -> nth_error ((args ++ [a]) ++ l) narg = Some a.
Proof.
  intro hlen.
  rewrite nth_error_app1; [rewrite length_app /=; lia|].
  rewrite nth_error_app2; [lia|]. rewrite hlen Nat.sub_diag //.
Qed.

Section Collapse.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** A neutral term whose head is not a fixpoint stays neutral under further
    arguments, by [whne_tApp] once per argument. *)
Lemma whne_mkApps_nonfix {Γ t} l :
  whne Σ Γ t -> isFixApp t = false -> whne Σ Γ (mkApps t l).
Proof using Type.
  revert t. induction l as [|x l ih]; intros t h hf; [exact h|].
  cbn. apply ih.
  - now apply whne_tApp.
  - unfold isFixApp in *. rewrite head_tapp //.
Qed.

Lemma isFixApp_tCase ci p c brs : isFixApp (tCase ci p c brs) = false.
Proof using Type. reflexivity. Qed.

Lemma isFixApp_tProj pr c : isFixApp (tProj pr c) = false.
Proof using Type. reflexivity. Qed.

Lemma irrel_block_whne {Γ t} : irrel_block Σ Γ t -> forall l, whne Σ Γ (mkApps t l).
Proof using Type.
  induction 1 as [mfix idx args a narg fn hu hlen hfr
                 |f a _ ih|ci p c brs T ht hrel _ ih|pr c _ ih
                 |ci p c brs d nl nr hl hr hne
                 |mfix idx args a narg fn hu hlen _ ih]; intro l.
  - rewrite mkApps_snoc_app.
    eapply whne_tFix_irrel; [exact hu| |exact hfr].
    now apply nth_error_snoc_app.
  - exact (ih (a :: l)).
  - apply whne_mkApps_nonfix; [|apply isFixApp_tCase].
    eapply whne_tCase; [exact ht|exact hrel|exact (ih [])].
  - apply whne_mkApps_nonfix; [|apply isFixApp_tProj].
    apply whne_tProj. exact (ih []).
  - apply whne_mkApps_nonfix; [|apply isFixApp_tCase].
    exact (whne_tCase_irrel _ _ _ _ _ _ d nl nr hl hr hne).
  - rewrite mkApps_snoc_app.
    eapply whne_tFix_stuck; [exact hu| |exact (ih [])].
    now apply nth_error_snoc_app.
Qed.

Corollary irrel_block_whnf {Γ t} : irrel_block Σ Γ t -> whnf Σ Γ t.
Proof using Type. intro h. apply whnf_ne. exact (irrel_block_whne h []). Qed.

End Collapse.

(* ========================================================================== *)
(** * 4. The five residues                                                    *)
(* ========================================================================== *)

(** ** The two ill typed shapes.

    Both are inversion of the typed conversion, the standing gap of this
    branch.  Neither is about the blocked terms: they say which terms inhabit
    a product and which inhabit an inductive application. *)

(** The head formers that are not functions.  ([tPrim] is not here: it is not
    well typed at all on this branch, so [no_typing_tPrim] closes it.) *)
Definition type_former (t : term) : bool :=
  match t with tSort _ | tProd _ _ _ => true | _ => false end.

(** A sort and a product are not functions.  Only the two instances
    [t = tSort s] and [t = tProd na' A' B'] are used. *)
Definition no_type_former_at_prod {cf} (Σ : global_env_ext) : Type :=
  forall Γ t na A B,
    type_former t = true -> Σ ;;; Γ |- t : tProd na A B -> False.

(** The head formers that do not inhabit an inductive type. *)
Definition ind_junk (t : term) : bool :=
  match head t with
  | tSort _ | tProd _ _ _ | tLambda _ _ _ | tInd _ _ => true
  | _ => false
  end.

(** A sort, a product, a lambda and an inductive application are not elements
    of an inductive type.  The first three are upstream's
    [invert_cumul_sort_ind] and [invert_cumul_prod_ind]; the fourth is those
    two again, through the arity of [ind_type]. *)
Definition no_junk_at_ind {cf} (Σ : global_env_ext) : Type :=
  forall Γ t ind u args,
    ind_junk t = true ->
    Σ ;;; Γ |- t : mkApps (tInd ind u) args -> False.

(** ** The three redex shapes.

    A constructor at the eliminee of a [tCase] or a [tProj], and a value at
    the structural argument of a fixpoint.  These are the canonicity-flavoured
    residue: the term IS a redex, and what is missing is the side conditions
    that let it fire.  Each is stated with the irrelevant escape of section 3,
    so that each is true as it stands. *)

(** Iota.  Missing: that the constructor is one of the eliminated inductive's
    (so that [nth_error brs k] is a branch) and that its spine has the arity
    the branch context expects, both from upstream's [Construct_Ind_ind_eq];
    and the dichotomy relevant/irrelevant on the scrutinee's type, which is
    validity plus the fact that a sort is one or the other.

    No irrelevant escape: whichever side of the dichotomy the scrutinee's type
    falls on, the match steps, by [wh_iota] or by [wh_iota_irrel].  On the
    irrelevant side the side conditions are different ones, the single
    constructor of the eliminated inductive and the branch-type conversion
    [wh_iota_irrel] carries, but they are of the same kind: what an inversion
    of the [tCase]'s typing supplies. *)
Definition case_ctor_fires {cf} (Σ : global_env_ext) : Type :=
  forall Γ ci p ind k u args brs A,
    Σ ;;; Γ |- tCase ci p (mkApps (tConstruct ind k u) args) brs : A ->
    ∑ v, Σ ;;; Γ |- tCase ci p (mkApps (tConstruct ind k u) args) brs ⇝w v.

(** Projection.  Missing: the same, plus that the constructor of a record is
    the zeroth one and that the projected argument is present in the spine.
    No escape either, and here not even a dichotomy is involved: [wh_proj],
    unlike [wh_iota], carries no relevance premise. *)
Definition proj_ctor_fires {cf} (Σ : global_env_ext) : Type :=
  forall Γ pr ind k u args A,
    Σ ;;; Γ |- tProj pr (mkApps (tConstruct ind k u) args) : A ->
    ∑ v, Σ ;;; Γ |- tProj pr (mkApps (tConstruct ind k u) args) ⇝w v.

(** The fixpoint.  Missing: that the structural argument of a well typed
    fixpoint spine has an INDUCTIVE type, which is [wf_fixpoint] read through
    the spine and needs injectivity of [tProd]; with that, section 2 leaves
    only a constructor application, which is [isConstruct_app], and the
    relevance premise of [wh_fix] is again the dichotomy on its type. *)
Definition fix_fires {cf} (Σ : global_env_ext) : Type :=
  forall Γ mfix idx args a narg fn A,
    unfold_fix mfix idx = Some (narg, fn) -> #|args| = narg ->
    whnf Σ Γ a -> (whne Σ Γ a -> False) ->
    Σ ;;; Γ |- tApp (mkApps (tFix mfix idx) args) a : A ->
    (∑ v, Σ ;;; Γ |- tApp (mkApps (tFix mfix idx) args) a ⇝w v)
    + (fix_relevance Σ mfix idx = Some Irrelevant).

(** The selector is DEFINED on a well typed fixpoint application: the
    recursive argument's declared type is an applied inductive, which is
    [wf_fixpoint] read through the spine, so [fix_relevance] is not [None].
    This is what refutes [whb_fix_norel], the leaf progress reports when it
    cannot tell.  It is the same content as [fix_arg_ind_type], read at the
    DECLARED inductive rather than at a type the argument happens to have.

    PROVED, as [fix_relevance_defined_closed] in section 18 of
    PCUICInjectivity.v, from the injectivity of the type constructors and the
    global residues that file carries. *)
Definition fix_relevance_defined {cf} (Σ : global_env_ext) : Type :=
  forall Γ mfix idx args a narg fn A,
    unfold_fix mfix idx = Some (narg, fn) -> #|args| = narg ->
    Σ ;;; Γ |- tApp (mkApps (tFix mfix idx) args) a : A ->
    fix_relevance Σ mfix idx <> None.

(** The irrelevant match.  Missing: that a well typed match on an IRRELEVANT
    inductive is a singleton elimination, so that its typing derivation
    assembles into an [irrelevant_case_data]; with that, the deep test decides
    it, by [PCUICNormal.decide_irrelevant_case].  This is the same kind of
    residue as [case_ctor_fires]: what an inversion of the [tCase]'s typing
    plus the singleton condition on an [SProp] inductive supply.  It is stated
    with the data existential rather than as a [whne], so that the blocked
    outcome stays the syntactic [irrel_block]. *)
Definition case_irrel_fires {cf} (Σ : global_env_ext) : Type :=
  forall Γ ci p c brs A,
    inductive_relevance Σ ci.(ci_ind) <> Some Relevant ->
    Σ ;;; Γ |- tCase ci p c brs : A ->
    (∑ v, Σ ;;; Γ |- tCase ci p c brs ⇝w v)
    + (∑ (d : irrelevant_case_data Σ Γ ci p c brs) nl nr,
         deep_type Σ (ic_context d) (ic_left d) nl d.(ic_sort)
         × deep_type Σ (ic_context d) (ic_right d) nr d.(ic_sort)
         × (normal_form_eqb Σ nl nr = false)).

(* ========================================================================== *)
(** * 5. A well typed blocked term steps                                      *)
(* ========================================================================== *)

Section NoBlock.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Context (hProd : no_type_former_at_prod Σ)
        (hInd : no_junk_at_ind Σ)
        (hCase : case_ctor_fires Σ)
        (hCaseIrrel : case_irrel_fires Σ)
        (hProj : proj_ctor_fires Σ)
        (hFix : fix_fires Σ) (hFixRel : fix_relevance_defined Σ).

(** The four shapes [no_junk_at_ind] is applied to. *)
Lemma ind_junk_tSort s : ind_junk (tSort s) = true.
Proof using Type. reflexivity. Qed.

Lemma ind_junk_tProd na A B : ind_junk (tProd na A B) = true.
Proof using Type. reflexivity. Qed.

Lemma ind_junk_tLambda na A b : ind_junk (tLambda na A b) = true.
Proof using Type. reflexivity. Qed.

Lemma ind_junk_tInd ind u args : ind_junk (mkApps (tInd ind u) args) = true.
Proof using Type.
  unfold ind_junk. rewrite (value_head_mkApps (f := tInd ind u) eq_refl) //.
Qed.

(** [whb_app]: the function is a spine whose head is a sort, a product or a
    primitive, and [type_App] wants it at a product. *)
Lemma no_blocked_app {Γ f a A} :
  Σ ;;; Γ |- tApp f a : A -> app_stuck f = true -> False.
Proof using wfΣ hProd.
  intros ht hs.
  destruct (inversion_App ht) as (na & A' & B' & hf & _ & _).
  rewrite -(head_arguments f) in hf.
  destruct (typing_mkApps_head_prod hf) as (na' & A'' & B'' & hh).
  unfold app_stuck in hs.
  destruct (head f) eqn:hd; cbn in hs; try discriminate hs.
  - eapply hProd; [|exact hh]. reflexivity.
  - eapply hProd; [|exact hh]. reflexivity.
  - exact (no_typing_tPrim hh).
Qed.

(** The eliminee of a well typed [tCase] or [tProj] is typed at an inductive
    application; this is the case analysis the two share. *)
Lemma elim_scrutinee {Γ c ind u args} :
  Σ ;;; Γ |- c : mkApps (tInd ind u) args ->
  whnf Σ Γ c -> (whne Σ Γ c -> False) ->
  (∑ ind' k ui sp, c = mkApps (tConstruct ind' k ui) sp)
  + (∑ mfix idx sp narg fn,
       (c = mkApps (tCoFix mfix idx) sp)
       × (unfold_cofix mfix idx = Some (narg, fn))).
Proof using wfΣ hInd.
  intros hc hw hn.
  destruct (whnf_value_shape hw hn) as
    [s|na A B|na A b|ind' u' sp|ind' k u' sp|mfix idx sp|p].
  - exfalso. eapply hInd; [apply ind_junk_tSort|exact hc].
  - exfalso. eapply hInd; [apply ind_junk_tProd|exact hc].
  - exfalso. eapply hInd; [apply ind_junk_tLambda|exact hc].
  - exfalso. eapply hInd; [apply ind_junk_tInd|exact hc].
  - left. now eexists _, _, _, _.
  - right. destruct (cofix_spine_unfold hc) as (narg & fn & hu).
    now eexists _, _, _, _, _.
  - exfalso. exact (no_typing_tPrim hc).
Qed.

(** The theorem.  A well typed blocked term steps, unless it is one of the
    irrelevant eliminations of section 3. *)
Theorem whblocked_typed {Γ t} (hb : whblocked (Σ := Σ) Γ t) :
  forall A, Σ ;;; Γ |- t : A ->
  (∑ v, Σ ;;; Γ |- t ⇝w v) + irrel_block Σ Γ t.
Proof using wfΣ hProd hInd hCase hCaseIrrel hProj hFix hFixRel.
  induction hb as [f a hs|ci p c brs hrel hw hn|ci p c brs hirr|pr c hw hn
                  |mfix idx args a narg fn hu hlen hw hn
                  |mfix idx args a narg fn hu hlen hnone
                  |f a hb ih|ci p c brs hrel hb ih|pr c hb ih
                  |mfix idx args a narg fn hu hlen hb ih];
    intros A ht.

  - (* whb_app: ill typed *)
    exfalso. exact (no_blocked_app ht hs).

  - (* whb_case *)
    destruct (inversion_Case ht)
      as (indices & ps & mdecl & idecl & isdecl & hret & hc & hside & hbrs & _).
    destruct (elim_scrutinee hc hw hn)
      as [(ind' & k & ui & sp & ->)|(mf & i & sp & narg & fn & -> & hu)].
    + destruct (hCase _ _ _ _ _ _ _ _ _ ht) as [v hv].
      left. now exists v.
    + left. eexists. now eapply wh_cofix_case.

  - (* whb_case_irrel: the typed decision progress could not make *)
    destruct (hCaseIrrel _ _ _ _ _ _ hirr ht)
      as [[v hv]|(d & nl & nr & hl & hr & hne)].
    + left. now exists v.
    + right. now eapply ib_case_irrel.

  - (* whb_proj *)
    destruct (inversion_Proj ht)
      as (u & mdecl & idecl & cdecl & pdecl & args & hdecl & hc & hlen & _).
    destruct (elim_scrutinee hc hw hn)
      as [(ind' & k & ui & sp & ->)|(mf & i & sp & narg & fn & -> & hu)].
    + destruct (hProj _ _ _ _ _ _ _ ht) as [v hv].
      left. now exists v.
    + left. eexists. now eapply wh_cofix_proj.

  - (* whb_fix *)
    destruct (hFix _ _ _ _ _ _ _ _ hu hlen hw hn ht) as [[v hv]|hfr].
    + left. now exists v.
    + right. now eapply ib_fix.

  - (* whb_fix_norel: the selector is defined on a well typed fixpoint
       application, so this leaf of progress does not occur *)
    exfalso. exact (hFixRel _ _ _ _ _ _ _ _ hu hlen ht hnone).

  - (* whb_app_c *)
    destruct (inversion_App ht) as (na & A' & B' & hf & _ & _).
    destruct (ih _ hf) as [[v hv]|hi].
    + left. eexists. now apply wh_app.
    + right. now apply ib_app.

  - (* whb_case_c *)
    destruct (inversion_Case ht)
      as (indices & ps & mdecl & idecl & isdecl & hret & hc & hside & hbrs & _).
    destruct (ih _ hc) as [[v hv]|hi].
    + left. eexists. eapply wh_case; [exact hc|eassumption|exact hv].
    + right. eapply ib_case_c; [exact hc|eassumption|exact hi].

  - (* whb_proj_c *)
    destruct (inversion_Proj ht)
      as (u & mdecl & idecl & cdecl & pdecl & args & hdecl & hc & hlenp & _).
    destruct (ih _ hc) as [[v hv]|hi].
    + left. eexists. now apply wh_proj_c.
    + right. now apply ib_proj_c.

  - (* whb_fix_arg: which of the three applies is decided by the selector,
       exactly as in [whnf_or_step].  At [Some Irrelevant] the whole spine is
       already classified, whatever the argument does. *)
    destruct (fix_relevance Σ mfix idx) as [[]|] eqn:hfr.
    + destruct (inversion_App ht) as (na & A' & B' & _ & ha & _).
      destruct (ih _ ha) as [[v hv]|hi].
      * left. eexists. eapply wh_fix_arg; eassumption.
      * right. now eapply ib_fix_arg.
    + right. now eapply ib_fix.
    + exfalso. exact (hFixRel _ _ _ _ _ _ _ _ hu hlen ht hfr).
Qed.

End NoBlock.

(* ========================================================================== *)
(** * 6. [whnf_of], proved                                                    *)
(*                                                                            *)
(*  The blocked outcome of the strategy is not empty, so the normalisation     *)
(*  loop consumes it: the extra step given by [whblocked_typed] is fed back    *)
(*  into the accessibility recursion, exactly as a strategy step is, and the   *)
(*  one blocked shape that does not step is a normal form after all, by        *)
(*  [irrel_block_whnf].  So the conclusion is [whnf] and nothing else, which   *)
(*  is what [whnf_of] asks for.                                                *)
(* ========================================================================== *)

Section Normalize.
Context {cf : checker_flags} {no : normalizing_flags}
        {Σ : global_env_ext} {wfΣ : wf Σ} {normΣ : NormalizationIn Σ}.

Context (hProd : no_type_former_at_prod Σ)
        (hInd : no_junk_at_ind Σ)
        (hCase : case_ctor_fires Σ)
        (hCaseIrrel : case_irrel_fires Σ)
        (hProj : proj_ctor_fires Σ)
        (hFix : fix_fires Σ) (hFixRel : fix_relevance_defined Σ).

(** (O1) at [whred1], as Conversion/PCUICWhnfProgress.v states it. *)
Context (hSR : whred1_subject_reduction (Σ := Σ)).

(** Termination reads the strategy through [red1], and [wh_iota_irrel] maps
    onto [red_iota_irrel] only through the deep comparison bridge. *)
Context (hDeepSound : DeepTypeComparisonSound Σ).
(** [wh_iota] reads relevance off the declaration, so mapping a strategy step
    into [red1] rebuilds the certificate [red_iota_rel] wants. *)
Context (hIndRel : ind_relevance_certificate Σ).

Lemma red_typed_normalize_whnf {Γ A t} :
  Acc (whred1_flip (Σ := Σ) Γ) t ->
  Σ ;;; Γ |- t : A ->
  ∑ u, red_typed typing Σ Γ A t u × whnf Σ Γ u.
Proof using wfΣ hProd hInd hCase hCaseIrrel hProj hFix hFixRel hSR.
  intro acc. revert A. induction acc as [t _ ih]. intros A ht.
  destruct (whnf_or_step (wfΣ := wfΣ) Γ t A ht) as [[hw|[v hv]]|hb].
  - exists t. now split; [constructor|].
  - destruct (ih v (sq hv) A (hSR _ _ _ _ ht hv)) as (u & hu & hnu).
    exists u. split; [|exact hnu]. econstructor; eassumption.
  - destruct (whblocked_typed hProd hInd hCase hCaseIrrel hProj hFix hFixRel hb _ ht)
      as [[v hv]|hi].
    + destruct (ih v (sq hv) A (hSR _ _ _ _ ht hv)) as (u & hu & hnu).
      exists u. split; [|exact hnu]. econstructor; eassumption.
    + exists t. split; [now constructor|exact (irrel_block_whnf hi)].
Qed.

(** The statement Conversion/PCUICAlgoConvSym.v calls [whnf_of], verbatim.
    Deriving it from [NoBlockStatement] instead is not an option: that
    statement is refutable, see section 7. *)
Theorem red_typed_to_whnf_whnf {Γ A t} :
  Σ ;;; Γ |- t : A ->
  ∑ u, red_typed typing Σ Γ A t u × whnf Σ Γ u.
Proof using wfΣ normΣ hProd hInd hCase hCaseIrrel hProj hFix hFixRel hSR
  hDeepSound hIndRel.
  intro ht. eapply red_typed_normalize_whnf; [|exact ht].
  apply (whred1_wf hDeepSound hIndRel). econstructor; eassumption.
Qed.

End Normalize.

(* ========================================================================== *)
(** * 7. [NoBlockStatement] refutes the redexes                               *)
(*                                                                            *)
(*  Nothing above is used here.  These three are the reason the conclusion of  *)
(*  section 5 is not [False]: [NoBlockStatement] makes every well typed iota   *)
(*  redex, projection redex and cofixpoint elimination disappear, so it        *)
(*  cannot be proved for any environment that has an inductive type with a     *)
(*  constructor.                                                               *)
(* ========================================================================== *)

Section Refutation.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Context (hNoBlock : NoBlockStatement Σ).

(** A value in eliminee position is a normal form and is not neutral, which is
    all [whb_case] and [whb_proj] ask for. *)
Lemma value_not_whne {Γ f args} :
  whnf_former f = true -> ~~ isApp f -> whne Σ Γ (mkApps f args) -> False.
Proof using Type.
  intros hv hf h.
  pose proof (e := whne_not_whnf_former h).
  rewrite (value_head_mkApps hf) in e. congruence.
Qed.

Theorem no_block_refutes_iota Γ ci p ind k u args brs A :
  Σ ;;; Γ |- tCase ci p (mkApps (tConstruct ind k u) args) brs : A -> False.
Proof using wfΣ hNoBlock.
  intro ht. eapply hNoBlock; [exact ht|].
  destruct (inductive_relevance Σ ci.(ci_ind)) as [r|] eqn:hr.
  1: destruct r.
  2,3: apply whb_case_irrel; rewrite hr; discriminate.
  apply whb_case; [exact hr|apply whnf_tConstruct|].
  now apply (value_not_whne (f := tConstruct ind k u)).
Qed.

Theorem no_block_refutes_proj Γ pr ind k u args A :
  Σ ;;; Γ |- tProj pr (mkApps (tConstruct ind k u) args) : A -> False.
Proof using wfΣ hNoBlock.
  intro ht. eapply hNoBlock; [exact ht|].
  apply whb_proj; [apply whnf_tConstruct|].
  now apply (value_not_whne (f := tConstruct ind k u)).
Qed.

Theorem no_block_refutes_cofix Γ ci p mfix idx args brs A :
  Σ ;;; Γ |- tCase ci p (mkApps (tCoFix mfix idx) args) brs : A -> False.
Proof using wfΣ hNoBlock.
  intro ht. eapply hNoBlock; [exact ht|].
  destruct (inductive_relevance Σ ci.(ci_ind)) as [r|] eqn:hr.
  1: destruct r.
  2,3: apply whb_case_irrel; rewrite hr; discriminate.
  apply whb_case; [exact hr|apply whnf_tCoFix|].
  now apply (value_not_whne (f := tCoFix mfix idx)).
Qed.

End Refutation.
