(* Distributed under the terms of the MIT license. *)
(* Formerly Conversion/PCUICNoBlock.v. *)
(** Typing at the shapes a stuck elimination can take: inversion lemmas for
   applications and cofixpoints, the value shapes of a non-neutral weak head
   normal form, and the named side conditions under which an elimination of
   a well typed term fires. The progress theorem these once fed, and its
   refutation of blanket blocking, were removed with the legacy weak-head
   strategy. Longer notes: [proof-commentary-legacy.md#pcuicnoblock]. *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICCumulativitySpec
     PCUICReduction PCUICGlobalEnv PCUICIotaTyping.
(** [PCUICNormal] first: both it and [PCUICWeakHead] define [whnf],
    [whne] and [whred1], and this file is about the LEGACY ones. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal.
From MetaRocq.PCUIC Require Import
     PCUICWeakHead PCUICConvCheck PCUICConvStatements.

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
  - rw mkApps_app /= in hT.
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
    - rw mkApps_app /= in h.
      destruct (inversion_App h) as (na & A & B & hf & _ & _).
      now eapply IHargs. }
  destruct hc as [T' hc]. destruct (inversion_CoFix hc) as [d hd].
  unfold unfold_cofix. rw hd. now eexists _, _.
Qed.

End Inversion.

(* ========================================================================== *)
(** * 2. The shape of a weak head normal form that is not neutral             *)
(* ========================================================================== *)

(** The seven value shapes.  A normal form that is not neutral is one of
    them, by the same case analysis as [PCUICWeakHead.whnf_whne]. *)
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

(** Constructor-case progress requires identifying the constructor with the
   eliminated inductive and matching its argument spine to the selected
   branch. The statement packages the resulting reduction step. *)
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

(** Fixpoint progress needs the recursive argument's inductive type and the
   declaration's relevance selector. Shape exclusion then identifies a
   relevant value as a constructor application. *)
Definition fix_fires {cf} (Σ : global_env_ext) : Type :=
  forall Γ mfix idx args a narg fn A,
    unfold_fix mfix idx = Some (narg, fn) -> #|args| = narg ->
    whnf Σ Γ a -> (whne Σ Γ a -> False) ->
    Σ ;;; Γ |- tApp (mkApps (tFix mfix idx) args) a : A ->
    (∑ v, Σ ;;; Γ |- tApp (mkApps (tFix mfix idx) args) a ⇝w v)
    + (fix_relevance Σ mfix idx = Some Irrelevant).

(** A well-typed fixpoint's recursive-argument selector is defined.
   [PCUICInjectivity.fix_relevance_defined_closed] derives this from the
   declared inductive shape and its section dependencies. *)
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
(** * 5. Typing of the eliminee                                               *)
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
  unfold ind_junk. rw (value_head_mkApps (f := tInd ind u) eq_refl) //.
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

End NoBlock.

