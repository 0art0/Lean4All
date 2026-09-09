(* Distributed under the terms of the MIT license. *)
(** * What typing contributes to progress: the blocked shapes.

    Conversion/PCUICWhnfProgress.v proves progress for the deterministic weak
    head strategy with NO typing, so its conclusion has a third outcome
    besides "is a weak head normal form" and "steps": [whblocked], an
    eliminator sitting on a value it cannot consume.  This file is the typing
    side of that theorem.

    ** The statement assumed as [hNoBlock] is FALSE

    Conversion/PCUICAlgoConvSym.v assumes

      [forall Γ t A, Σ ;;; Γ |- t : A -> whblocked Γ t -> False].

    That cannot be proved, because it is not true: [whblocked] is a purely
    syntactic classification with no premise saying that the term does not
    step, and its [whb_case], [whb_proj] and [whb_fix] leaves therefore hold
    at GENUINE REDEXES.  [tCase ci p (mkApps (tConstruct ind k u) args) brs] is
    blocked by [whb_case] whatever its typing, since a constructor application
    is a weak head normal form and is not neutral.  So the assumption says that
    no well typed iota redex exists.  That is proved below, from the
    assumption alone, as [no_block_refutes_iota] (and [no_block_refutes_proj],
    [no_block_refutes_cofix]): it needs no counter-model, only the two
    classification lemmas of Conversion/PCUICNormal.v.

    What is true, and what every use of [hNoBlock] actually needs, is that a
    well typed blocked term STEPS.  That is [whblocked_typed] below, and
    [red_typed_to_whnf_irrel] is the repaired form of [whnf_of]: iterating the
    strategy from a well typed term reaches a weak head normal form, the
    blocked outcome having been consumed by the extra step rather than
    contradicted.

    ** The second correction: an irrelevant scrutinee

    "A well typed blocked term steps" is itself false in one place, and the
    place is already visible in Conversion/PCUICNormal.v.  [wh_iota] fires only
    at a scrutinee whose type is RELEVANT: [red1]'s [red_iota_irrel] is
    deliberately not in [whred1], the irrelevant case being handled by
    [cumul_iota_irrel] in the conversion rather than by a step.  A well typed
    [tCase] on a constructor application of irrelevant type therefore does not
    step, and it is not a weak head normal form either, because [whne] has no
    constructor for it.  At the FIXPOINT the same situation was already
    recognised and repaired: [whne_tFix_irrel] makes a fixpoint whose
    structural argument is a normal form of irrelevant type neutral.  The
    missing constructors are the [tCase] and [tProj] analogues.

    So the conclusion of [whblocked_typed] is "steps, or is one of those
    irrelevant eliminations", [irrel_block] being that shape, closed under the
    same four congruences as [whblocked].  If [whne] gains the two missing
    constructors, [irrel_block] collapses into [whnf] and [whblocked_typed]
    becomes "steps or is a weak head normal form", which is what the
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
    - [case_ctor_fires], [proj_ctor_fires], [fix_fires]: the redex leaves.
      These are the canonicity-flavoured residue the header of
      Conversion/PCUICWhnfProgress.v announces.  [case_ctor_fires] and
      [proj_ctor_fires] carry the side conditions of [wh_iota] and [wh_proj],
      which upstream come out of [PCUICInductiveInversion.Construct_Ind_ind_eq]
      (the constructor's inductive is the eliminated one and its spine has the
      arity of the branch context); [fix_fires] additionally needs that the
      structural argument of a well typed fixpoint has an inductive type,
      which is [wf_fixpoint] plus injectivity of [tProd].  Each is stated with
      the irrelevant escape, so that each is TRUE as stated.

    Nothing is admitted and this file declares no axiom. *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICCumulativitySpec
     PCUICReduction PCUICGlobalEnv PCUICSN PCUICIotaTyping
     PCUICNormal PCUICAlgoConv PCUICWhnfProgress.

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
    them, by the same case analysis as [PCUICNormal.whnf_whne]. *)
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
  destruct h as [t hne|s|na A B|na A b|i u args|i k u args|mfix idx args|p].
  - exfalso. exact (hn hne).
  - apply vs_sort.
  - apply vs_prod.
  - apply vs_lambda.
  - apply vs_ind.
  - apply vs_construct.
  - apply vs_cofix.
  - apply vs_prim.
Qed.

(* ========================================================================== *)
(** * 3. The blocked shapes that carry no step                                *)
(* ========================================================================== *)

(** A [tCase] or a [tProj] on a constructor application of IRRELEVANT type.
    The strategy has no rule for it, [wh_iota] asking for relevance and
    [red_iota_irrel] not being part of [whred1]; and [whne] has no constructor
    for it either, so it is not a weak head normal form.  [whne_tFix_irrel] is
    the analogous shape at the fixpoint, already repaired there, and is kept
    here only because [whblocked] still exhibits it as [whb_fix].

    Closed under the four congruences of [whblocked], so that the theorem can
    be proved by a plain induction on [whblocked]. *)
Inductive irrel_block {cf : checker_flags} (Σ : global_env_ext) (Γ : context)
  : term -> Type :=
| ib_case ci p c brs T :
    Σ ;;; Γ |- c : T -> is_irrelevant typing Σ Γ T ->
    irrel_block Σ Γ (tCase ci p c brs)
| ib_proj pr c T :
    Σ ;;; Γ |- c : T -> is_irrelevant typing Σ Γ T ->
    irrel_block Σ Γ (tProj pr c)
(** The premises of [whne_tFix_irrel] are kept, so that [ib_fix_whne] below
    can say that this leaf, unlike the other two, IS a weak head normal
    form. *)
| ib_fix mfix idx args a narg fn T :
    unfold_fix mfix idx = Some (narg, fn) -> #|args| = narg -> whnf Σ Γ a ->
    Σ ;;; Γ |- a : T -> is_irrelevant typing Σ Γ T ->
    irrel_block Σ Γ (tApp (mkApps (tFix mfix idx) args) a)

| ib_app f a : irrel_block Σ Γ f -> irrel_block Σ Γ (tApp f a)
| ib_case_c ci p c brs : irrel_block Σ Γ c -> irrel_block Σ Γ (tCase ci p c brs)
| ib_proj_c pr c : irrel_block Σ Γ c -> irrel_block Σ Γ (tProj pr c)
| ib_fix_arg mfix idx args a :
    irrel_block Σ Γ a -> irrel_block Σ Γ (tApp (mkApps (tFix mfix idx) args) a).

(** The fixpoint leaf of [irrel_block] is already covered by [whne]: it is
    [whne_tFix_irrel], at the spine that ends with the structural argument.
    So of the three leaves only the [tCase] and the [tProj] ones are shapes
    Conversion/PCUICNormal.v does not classify. *)
Lemma ib_fix_whne {cf : checker_flags} {Σ : global_env_ext}
      {Γ mfix idx args a narg fn T} :
  unfold_fix mfix idx = Some (narg, fn) -> #|args| = narg -> whnf Σ Γ a ->
  Σ ;;; Γ |- a : T -> is_irrelevant typing Σ Γ T ->
  whne Σ Γ (tApp (mkApps (tFix mfix idx) args) a).
Proof.
  intros hu hlen hw ht hi.
  rewrite mkApps_snoc.
  eapply whne_tFix_irrel; [exact hu| |exact hw|exact ht|exact hi].
  rewrite nth_error_app2; [lia|]. rewrite hlen Nat.sub_diag //.
Qed.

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
    validity plus the fact that a sort is one or the other. *)
Definition case_ctor_fires {cf} (Σ : global_env_ext) : Type :=
  forall Γ ci p ind k u args brs A,
    Σ ;;; Γ |- tCase ci p (mkApps (tConstruct ind k u) args) brs : A ->
    (∑ v, Σ ;;; Γ |- tCase ci p (mkApps (tConstruct ind k u) args) brs ⇝w v)
    + (∑ T, (Σ ;;; Γ |- mkApps (tConstruct ind k u) args : T)
            × is_irrelevant typing Σ Γ T).

(** Projection.  Missing: the same, plus that the constructor of a record is
    the zeroth one and that the projected argument is present in the spine. *)
Definition proj_ctor_fires {cf} (Σ : global_env_ext) : Type :=
  forall Γ pr ind k u args A,
    Σ ;;; Γ |- tProj pr (mkApps (tConstruct ind k u) args) : A ->
    (∑ v, Σ ;;; Γ |- tProj pr (mkApps (tConstruct ind k u) args) ⇝w v)
    + (∑ T, (Σ ;;; Γ |- mkApps (tConstruct ind k u) args : T)
            × is_irrelevant typing Σ Γ T).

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
    + (∑ T, (Σ ;;; Γ |- a : T) × is_irrelevant typing Σ Γ T).

(* ========================================================================== *)
(** * 5. A well typed blocked term steps                                      *)
(* ========================================================================== *)

Section NoBlock.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Context (hProd : no_type_former_at_prod Σ)
        (hInd : no_junk_at_ind Σ)
        (hCase : case_ctor_fires Σ)
        (hProj : proj_ctor_fires Σ)
        (hFix : fix_fires Σ).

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
Proof using wfΣ hProd hInd hCase hProj hFix.
  induction hb as [f a hs|ci p c brs hw hn|pr c hw hn
                  |mfix idx args a narg fn hu hlen hw hn
                  |f a hb ih|ci p c brs hb ih|pr c hb ih
                  |mfix idx args a narg fn hu hlen hb ih];
    intros A ht.

  - (* whb_app: ill typed *)
    exfalso. exact (no_blocked_app ht hs).

  - (* whb_case *)
    destruct (inversion_Case ht)
      as (indices & ps & mdecl & idecl & isdecl & hret & hc & hside & hbrs & _).
    destruct (elim_scrutinee hc hw hn)
      as [(ind' & k & ui & sp & ->)|(mf & i & sp & narg & fn & -> & hu)].
    + destruct (hCase _ _ _ _ _ _ _ _ _ ht) as [[v hv]|(T & hcT & hirr)].
      * left. now exists v.
      * right. now econstructor.
    + left. eexists. now eapply wh_cofix_case.

  - (* whb_proj *)
    destruct (inversion_Proj ht)
      as (u & mdecl & idecl & cdecl & pdecl & args & hdecl & hc & hlen & _).
    destruct (elim_scrutinee hc hw hn)
      as [(ind' & k & ui & sp & ->)|(mf & i & sp & narg & fn & -> & hu)].
    + destruct (hProj _ _ _ _ _ _ _ ht) as [[v hv]|(T & hcT & hirr)].
      * left. now exists v.
      * right. now econstructor.
    + left. eexists. now eapply wh_cofix_proj.

  - (* whb_fix *)
    destruct (hFix _ _ _ _ _ _ _ _ hu hlen hw hn ht) as [[v hv]|(T & haT & hirr)].
    + left. now exists v.
    + right. now eapply ib_fix.

  - (* whb_app_c *)
    destruct (inversion_App ht) as (na & A' & B' & hf & _ & _).
    destruct (ih _ hf) as [[v hv]|hi].
    + left. eexists. now apply wh_app.
    + right. now apply ib_app.

  - (* whb_case_c *)
    destruct (inversion_Case ht)
      as (indices & ps & mdecl & idecl & isdecl & hret & hc & hside & hbrs & _).
    destruct (ih _ hc) as [[v hv]|hi].
    + left. eexists. now apply wh_case.
    + right. now apply ib_case_c.

  - (* whb_proj_c *)
    destruct (inversion_Proj ht)
      as (u & mdecl & idecl & cdecl & pdecl & args & hdecl & hc & hlenp & _).
    destruct (ih _ hc) as [[v hv]|hi].
    + left. eexists. now apply wh_proj_c.
    + right. now apply ib_proj_c.

  - (* whb_fix_arg *)
    destruct (inversion_App ht) as (na & A' & B' & _ & ha & _).
    destruct (ih _ ha) as [[v hv]|hi].
    + left. eexists. eapply wh_fix_arg; eassumption.
    + right. now apply ib_fix_arg.
Qed.

End NoBlock.

(* ========================================================================== *)
(** * 6. The repaired [whnf_of]                                               *)
(*                                                                            *)
(*  Conversion/PCUICAlgoConvSym.v builds the weak head normal form of a well   *)
(*  typed term by running [red_typed_to_whnf] and killing the blocked outcome  *)
(*  with [hNoBlock].  Since that outcome is not empty, the loop has to consume *)
(*  it instead: the extra step given by [whblocked_typed] is fed back into the *)
(*  accessibility recursion, exactly as a strategy step is.                    *)
(* ========================================================================== *)

Section Normalize.
Context {cf : checker_flags} {no : normalizing_flags}
        {Σ : global_env_ext} {wfΣ : wf Σ} {normΣ : NormalizationIn Σ}.

Context (hProd : no_type_former_at_prod Σ)
        (hInd : no_junk_at_ind Σ)
        (hCase : case_ctor_fires Σ)
        (hProj : proj_ctor_fires Σ)
        (hFix : fix_fires Σ).

(** (O1) at [whred1], as Conversion/PCUICWhnfProgress.v states it. *)
Context (hSR : whred1_subject_reduction (Σ := Σ)).

Lemma red_typed_normalize_irrel {Γ A t} :
  Acc (whred1_flip (Σ := Σ) Γ) t ->
  Σ ;;; Γ |- t : A ->
  ∑ u, red_typed typing Σ Γ A t u × (whnf Σ Γ u + irrel_block Σ Γ u).
Proof using wfΣ hProd hInd hCase hProj hFix hSR.
  intro acc. revert A. induction acc as [t _ ih]. intros A ht.
  destruct (whnf_or_step (wfΣ := wfΣ) Γ t) as [[hw|[v hv]]|hb].
  - exists t. split; [now constructor|now left].
  - destruct (ih v (sq hv) A (hSR _ _ _ _ ht hv)) as (u & hu & hnu).
    exists u. split; [|exact hnu]. econstructor; eassumption.
  - destruct (whblocked_typed hProd hInd hCase hProj hFix hb _ ht)
      as [[v hv]|hi].
    + destruct (ih v (sq hv) A (hSR _ _ _ _ ht hv)) as (u & hu & hnu).
      exists u. split; [|exact hnu]. econstructor; eassumption.
    + exists t. split; [now constructor|now right].
Qed.

(** The statement Conversion/PCUICAlgoConvSym.v calls [whnf_of], with the
    blocked outcome replaced by the irrelevant eliminations rather than by
    [False].  With the two missing [whne] constructors it becomes [whnf_of]
    itself. *)
Theorem red_typed_to_whnf_irrel {Γ A t} :
  Σ ;;; Γ |- t : A ->
  ∑ u, red_typed typing Σ Γ A t u × (whnf Σ Γ u + irrel_block Σ Γ u).
Proof using wfΣ normΣ hProd hInd hCase hProj hFix hSR.
  intro ht. eapply red_typed_normalize_irrel; [|exact ht].
  apply whred1_wf. econstructor; eassumption.
Qed.

End Normalize.

(* ========================================================================== *)
(** * 7. [hNoBlock] as assumed refutes the redexes                            *)
(*                                                                            *)
(*  Nothing above is used here.  These three are the reason the conclusion of  *)
(*  section 5 is not [False]: the assumption of Conversion/PCUICAlgoConvSym.v  *)
(*  makes every well typed iota redex, projection redex and cofixpoint         *)
(*  elimination disappear, so it cannot be proved for any environment that     *)
(*  has an inductive type with a constructor.                                  *)
(* ========================================================================== *)

Section Refutation.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Context (hNoBlock : forall Γ t A,
            Σ ;;; Γ |- t : A -> whblocked (Σ := Σ) Γ t -> False).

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
  apply whb_case; [apply whnf_tConstruct|].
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
  apply whb_case; [apply whnf_tCoFix|].
  now apply (value_not_whne (f := tCoFix mfix idx)).
Qed.

End Refutation.
