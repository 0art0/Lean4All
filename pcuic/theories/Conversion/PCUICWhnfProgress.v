(* Distributed under the terms of the MIT license. *)
(** * Termination and progress for the weak head strategy.

    Conversion/PCUICNormalLegacy.v gives the deterministic weak head reduction
    [whred1] and shows that a term has at most ONE weak head normal form.  This
    file is the other half of what a reduction machine needs: that the strategy
    TERMINATES, and that it stops only where it should.

    ** Termination

    [whred1_wf]: on a well typed term the strategy is well founded.  It is the
    normalization assumption of [PCUICSN.v] transported along
    [whred1_red1], since every strategy step is a reduction step.  No typing
    beyond [welltyped] is used.

    ** Progress, and what typing has to contribute

    [whnf_or_step]: every term is a weak head normal form, or steps, or is
    BLOCKED in one of four ways, all of them an eliminator applied to a value
    it cannot consume.  The theorem is proved with no typing at all, so it says
    exactly what typing still has to rule out, namely the four leaves of
    [whblocked]:

    - [whb_app], a [tSort], [tProd] or [tPrim] in function position.  Ill
      typed, and classification rules it out.
    - [whb_case] and [whb_proj], an eliminee that is a weak head normal form
      but not neutral.  This splits in two.  When the eliminee is a [tLambda],
      a sort, a product, an inductive or a primitive it is ill typed, and
      classification rules it out.  When it is a CONSTRUCTOR application the
      term really is a redex, and what is missing is not classification but the
      side conditions of [wh_iota] and [wh_proj]: a typing derivation and, for
      [wh_iota], relevance of the scrutinee's type.
    - [whb_fix], the same at the recursive argument of a fixpoint waiting for
      it.

    So the residue is one canonicity statement plus the relevance premises of
    [wh_iota] and of [cumul_fix], each of which asks relevance of the type of
    the term being matched on. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICTyping PCUICReduction PCUICGlobalEnv
     PCUICInduction PCUICSN PCUICIotaTyping.
(** [PCUICNormal] first and [PCUICNormalLegacy] second: both define [whnf],
    [whne] and [whred1], and this file is about the LEGACY ones. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal.
From MetaRocq.PCUIC Require Import PCUICNormalLegacy PCUICAlgoConv.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".

Implicit Types (cf : checker_flags).

(* ========================================================================== *)
(** * Termination                                                             *)
(* ========================================================================== *)

Section Termination.
Context {cf : checker_flags} {no : normalizing_flags}
        {Σ : global_env_ext} {normΣ : NormalizationIn Σ}.

(** The strategy, flipped and squashed, so that [Acc] applies to it. *)
Definition whred1_flip (Γ : context) (v u : term) : Prop := ∥ Σ ;;; Γ |- u ⇝w v ∥.

(** [whred1_red1] is conditional in two ways, and termination inherits both
    because it is read off [cored], which is built from [red1].
    [wh_iota_irrel] guards on the deep test where [red_iota_irrel] guards on a
    declarative conversion, and [DeepTypeComparisonSound] maps one onto the
    other; and [wh_iota] reads relevance off the declaration where
    [red_iota_rel] wants the semantic certificate, which is
    [ind_relevance_certificate]. *)
Lemma whred1_cored {Γ t v} :
  DeepTypeComparisonSound Σ -> ind_relevance_certificate Σ ->
  Σ ;;; Γ |- t ⇝w v -> cored Σ Γ v t.
Proof using Type.
  intros hs hr h. constructor. now eapply (whred1_red1 hs hr).
Qed.

(** On a well typed term the strategy has no infinite run. *)
Lemma whred1_wf {Γ t} :
  DeepTypeComparisonSound Σ -> ind_relevance_certificate Σ ->
  welltyped Σ Γ t -> Acc (whred1_flip Γ) t.
Proof using normΣ.
  intros hs hr.
  intro hw. pose proof (normalization_in Γ t hw) as a.
  clear hw. revert a. induction 1 as [t _ ih].
  constructor. intros v [hv]. apply ih. now apply whred1_cored.
Qed.

End Termination.

(* ========================================================================== *)
(** * Progress                                                                *)
(* ========================================================================== *)

Section Progress.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The heads that cannot appear in function position in a well typed term. *)
Definition app_stuck (t : term) : bool :=
  match head t with
  | tSort _ | tProd _ _ _ | tPrim _ => true
  | _ => false
  end.

(** Where the strategy stops without having reached a weak head normal form.
    Every leaf is an eliminator applied to a value it cannot consume. *)
Inductive whblocked (Γ : context) : term -> Type :=
| whb_app f a :
    app_stuck f = true -> whblocked Γ (tApp f a)
| whb_case ci p c brs :
    inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
    whnf Σ Γ c -> (whne Σ Γ c -> False) -> whblocked Γ (tCase ci p c brs)

(** An IRRELEVANT match, which this theorem cannot decide.  Whether it fires
    turns on the deep comparison of the return type with the branch type, and
    building those two types needs the case's typing derivation, which
    progress deliberately does without.  So the untyped machine reports the
    match as blocked and a typed client decides it; see
    [PCUICNormal.decide_irrelevant_case], which does exactly that from an
    [irrelevant_case_data]. *)
| whb_case_irrel ci p c brs :
    inductive_relevance Σ ci.(ci_ind) <> Some Relevant ->
    whblocked Γ (tCase ci p c brs)
| whb_proj p c :
    whnf Σ Γ c -> (whne Σ Γ c -> False) -> whblocked Γ (tProj p c)
| whb_fix mfix idx args a narg fn :
    unfold_fix mfix idx = Some (narg, fn) -> #|args| = narg ->
    whnf Σ Γ a -> (whne Σ Γ a -> False) ->
    whblocked Γ (tApp (mkApps (tFix mfix idx) args) a)

(** A fixpoint whose selector returns NO relevance at all, because the
    recursive argument's declared type is not an applied inductive.  Neither
    [wh_fix] nor [wh_fix_arg] fires, since both select at [Some Relevant], and
    [whne_tFix_irrel] does not classify it either, since it selects at
    [Some Irrelevant].  [wf_fixpoint] excludes the shape on a well typed term,
    which is what PCUICNoBlock.v shows; the untyped machine reports it as
    blocked, exactly as it does for an irrelevant match. *)
| whb_fix_norel mfix idx args a narg fn :
    unfold_fix mfix idx = Some (narg, fn) -> #|args| = narg ->
    fix_relevance Σ mfix idx = None ->
    whblocked Γ (tApp (mkApps (tFix mfix idx) args) a)

(* the same, one eliminator further out *)
| whb_app_c f a : whblocked Γ f -> whblocked Γ (tApp f a)
| whb_case_c ci p c brs :
    inductive_relevance Σ ci.(ci_ind) = Some Relevant ->
    whblocked Γ c -> whblocked Γ (tCase ci p c brs)
| whb_proj_c p c : whblocked Γ c -> whblocked Γ (tProj p c)
| whb_fix_arg mfix idx args a narg fn :
    unfold_fix mfix idx = Some (narg, fn) -> #|args| = narg ->
    whblocked Γ a ->
    whblocked Γ (tApp (mkApps (tFix mfix idx) args) a).

(** [mkApps] on the right, which the congruence rules of [whred1] and the
    fixpoint cases of [whne] need in the opposite orientation from
    [mkApps_app]. *)
Lemma mkApps_snoc (g : term) (l : list term) (x : term) :
  tApp (mkApps g l) x = mkApps g (l ++ [x]).
Proof using Type. rewrite mkApps_app //. Qed.

(** Inverting a neutral fixpoint spine into the three ways it can be stuck. *)
Lemma whne_tFix_inv {Γ mfix idx args} :
  whne Σ Γ (mkApps (tFix mfix idx) args) ->
  (unfold_fix mfix idx = None)
  + (∑ narg fn, (unfold_fix mfix idx = Some (narg, fn))
                × (nth_error args narg = None))
  + (∑ narg fn a, (unfold_fix mfix idx = Some (narg, fn))
                  × (nth_error args narg = Some a) × whne Σ Γ a)
  + (∑ narg fn a, (unfold_fix mfix idx = Some (narg, fn))
                  × (nth_error args narg = Some a)
                  × (fix_relevance Σ mfix idx = Some Irrelevant)).
Proof using Type.
  intro h.
  (* the head of the subject is a [tFix], which every non-fixpoint case of
     [whne] contradicts *)
  assert (hd : forall u, mkApps (tFix mfix idx) args = u -> head u = tFix mfix idx).
  { intros u <-. exact (value_head_mkApps (f := tFix mfix idx) eq_refl). }
  depelim h.
  1-2,8-11: exfalso; specialize (hd _ H); cbn in hd; discriminate hd.
  - (* whne_tApp: [isFixApp] excludes exactly this *)
    exfalso. specialize (hd _ H). rewrite head_tapp in hd.
    unfold isFixApp in e. rewrite hd in e. discriminate e.
  - destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
    noconf hhd. subst. now left; left; left.
  - destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
    noconf hhd. subst. left; left; right. now do 2 eexists.
  - destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
    noconf hhd. subst. left; right. now do 3 eexists.
  - destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
    noconf hhd. subst. right. now do 3 eexists.
Qed.

(** ** Progress

    Every term is a weak head normal form, or steps, or is blocked.  Proved
    with no typing: what typing has to contribute is exactly the elimination of
    the four leaves of [whblocked]. *)

(** The application case, factored out: the function is already known to be a
    weak head normal form, and everything turns on its head former. *)
Lemma whnf_app_progress Γ f a :
  whnf Σ Γ f ->
  whnf Σ Γ (tApp f a) + (∑ v, Σ ;;; Γ |- tApp f a ⇝w v) + whblocked Γ (tApp f a)
  + (∑ mfix idx args narg fn,
       (f = mkApps (tFix mfix idx) args)
       × (unfold_fix mfix idx = Some (narg, fn)) × (#|args| = narg)).
Proof using Type.
  intro hf.
  destruct (whnf_former (head f)) eqn:hv.
  2:{ (* the function is neutral *)
      pose proof (hne := whnf_whne hf hv).
      destruct (head f) eqn:hh; cbn in hv; try discriminate hv.
      (* every neutral head but [tFix] closes the same way; [reflexivity]
         rather than [//] so that the [tFix] goal is left standing *)
      all: try (left; left; left; apply whnf_ne, whne_tApp;
                [exact hne|unfold isFixApp; rewrite hh; reflexivity]).
      (* the head is a [tFix]: read off which of the three stuck shapes *)
      rewrite -(head_arguments f) hh in hne |- *.
      destruct (whne_tFix_inv hne)
        as [[[hu|(narg & fn & hu & hn)]|(narg & fn & b & hu & hn & hb)]
           |(narg & fn & b & hu & hn & hfr)].
      - left; left; left. rewrite mkApps_snoc.
        apply whnf_ne. now eapply whne_tFix_undef.
      - (* not enough arguments yet: either this one completes the spine, or
           the fixpoint is still short *)
        destruct (Nat.eq_dec #|arguments f| narg) as [heq|hne'].
        + right. now do 5 eexists.
        + left; left; left. rewrite mkApps_snoc.
          apply whnf_ne. eapply whne_tFix_short; [exact hu|].
          apply nth_error_None. apply nth_error_None in hn.
          rewrite length_app /=. lia.
      - left; left; left. rewrite mkApps_snoc.
        apply whnf_ne. eapply whne_tFix_stuck; [exact hu| |exact hb].
        rewrite nth_error_app1 //. now eapply nth_error_Some_length.
      - (* the recursive declaration is irrelevant; the selector does not
           look at the spine, so the extra argument does not disturb it *)
        left; left; left. rewrite mkApps_snoc.
        apply whnf_ne. eapply (whne_tFix_irrel _ _ _ _ _ narg fn b);
          [exact hu| |exact hfr].
        rewrite nth_error_app1; [now eapply nth_error_Some_length|exact hn]. }
  (* the function is a value in head position *)
  destruct (head f) eqn:hh; cbn in hv; try discriminate hv.
  - (* a sort and a product: nothing can be applied to them *)
    left; right. apply whb_app. unfold app_stuck. rewrite hh //.
  - left; right. apply whb_app. unfold app_stuck. rewrite hh //.
  - (* a lambda: beta *)
    pose proof (e := whnf_tLambda_inv hf hh). subst f.
    left; left; right. eexists. apply wh_beta.
  - (* an inductive, a constructor or a cofix spine: still a value *)
    left; left; left. rewrite -(head_arguments f) hh mkApps_snoc. apply whnf_tInd.
  - left; left; left. rewrite -(head_arguments f) hh mkApps_snoc. apply whnf_tConstruct.
  - left; left; left. rewrite -(head_arguments f) hh mkApps_snoc. apply whnf_tCoFix.
Qed.

(** The eliminee of a [tCase] or a [tProj] is either neutral, in which case the
    elimination is neutral, or it is a value, in which case the strategy either
    consumes it or is blocked. *)
Lemma whnf_elim_progress Γ c :
  whnf Σ Γ c -> whne Σ Γ c + ((whne Σ Γ c -> False) × whnf Σ Γ c).
Proof using Type.
  intro h. destruct (whnf_former (head c)) eqn:hv.
  - right. split; [|exact h].
    intro hn. pose proof (e := whne_not_whnf_former hn). congruence.
  - left. now eapply whnf_whne.
Qed.

(** ** The five shapes only an ill typed term has

    Neither [whne] nor [whnf] classifies them, so they are ruled out here
    instead.  Each is a one line inversion of typing, in the retyping-function
    style of PCUICIotaTyping.v: only the rule itself and [type_Cumul] conclude
    at the subject. *)
Lemma no_typing_tPrim {Γ p T} : Σ ;;; Γ |- tPrim p : T -> False.
Proof using wfΣ. intro H. depind H. now apply (IHtyping1 wfΣ). Qed.

Lemma no_typing_tVar {Γ i T} : Σ ;;; Γ |- tVar i : T -> False.
Proof using wfΣ. intro H. depind H. now apply (IHtyping1 wfΣ). Qed.

Lemma no_typing_tEvar {Γ n l T} : Σ ;;; Γ |- tEvar n l : T -> False.
Proof using wfΣ. intro H. depind H. now apply (IHtyping1 wfΣ). Qed.

Lemma progress_inversion_Rel {Γ n T} :
  Σ ;;; Γ |- tRel n : T -> ∑ decl, nth_error Γ n = Some decl.
Proof using wfΣ.
  intro H. depind H.
  - now eexists.
  - now apply (IHtyping1 wfΣ).
Qed.

Lemma progress_inversion_Const {Γ c u T} :
  Σ ;;; Γ |- tConst c u : T -> ∑ decl, declared_constant Σ c decl.
Proof using wfΣ.
  intro H. depind H.
  - now eexists.
  - now apply (IHtyping1 wfΣ).
Qed.

Lemma progress_inversion_App {Γ f a T} :
  Σ ;;; Γ |- tApp f a : T ->
  ∑ na A B, (Σ ;;; Γ |- f : tProd na A B) × (Σ ;;; Γ |- a : A).
Proof using wfΣ.
  intro H. depind H.
  - eexists _, _, _. split; eassumption.
  - now apply (IHtyping1 wfΣ).
Qed.

(** Progress, on a WELL TYPED term.  The typing derivation is what rules out
    the five shapes only an ill typed term has: a free variable, a [tVar], a
    [tEvar], an undeclared constant and a [tPrim].  An untyped statement would
    need [whne] and [whnf] to classify those five as well, which PCUICNormal.v
    does not do and which the two presentations therefore cannot share.  The
    typing costs nothing: the theorem's clients all hold one, and the three
    congruences of [whred1] carry a typing certificate for the subterm they
    step in, which only a typed progress can supply. *)
Theorem whnf_or_step Γ t :
  forall A, Σ ;;; Γ |- t : A ->
  whnf Σ Γ t + (∑ v, Σ ;;; Γ |- t ⇝w v) + whblocked Γ t.
Proof using wfΣ.
  induction t using term_forall_list_ind; intros A ht.

  - (* tRel: the variable IS in the context, by [inversion_Rel] *)
    destruct (progress_inversion_Rel ht) as [decl hn].
    destruct (decl_body decl) as [b|] eqn:hb.
    + left; right. eexists. eapply wh_rel. rewrite hn /= hb //.
    + left; left. apply whnf_ne, whne_tRel. rewrite hn /= hb //.
  - (* tVar *) exfalso. exact (no_typing_tVar ht).
  - (* tEvar *) exfalso. exact (no_typing_tEvar ht).
  - (* tSort *) left; left. apply whnf_tSort.
  - (* tProd *) left; left. apply whnf_tProd.
  - (* tLambda *) left; left. apply whnf_tLambda.
  - (* tLetIn: zeta always fires *) left; right. eexists. apply wh_zeta.

  - (* tApp *)
    destruct (progress_inversion_App ht) as (na & A' & B' & hf & ha).
    destruct (IHt1 _ hf) as [[hfn|[f' hs]]|hb].
    2:{ left; right. eexists. now apply wh_app. }
    2:{ right. now apply whb_app_c. }
    destruct (whnf_app_progress Γ t1 t2 hfn)
      as [[[hw|hs]|hb]|(mfix & idx & args & narg & fn & -> & hu & hlen)].
    + left; left. exact hw.
    + left; right. exact hs.
    + right. exact hb.
    + (* the fixpoint is waiting for exactly this argument *)
      destruct (IHt2 _ ha) as [[haw|[a' has]]|hab].
      * destruct (whnf_elim_progress Γ t2 haw) as [hane|[hanot _]].
        { left; left. rewrite mkApps_snoc. apply whnf_ne.
          eapply whne_tFix_stuck; [exact hu| |exact hane].
          rewrite nth_error_app2; [lia|]. rewrite hlen Nat.sub_diag //. }
        { right. now eapply whb_fix. }
      * (* the argument steps, so which rule applies is decided by the
           selector: [wh_fix_arg] at [Some Relevant], and at [Some Irrelevant]
           the whole spine is neutral however the argument behaves *)
        destruct (fix_relevance Σ mfix idx) as [[]|] eqn:hfr.
        { left; right. eexists. eapply wh_fix_arg; tea. }
        { left; left. rewrite mkApps_snoc. apply whnf_ne.
          eapply whne_tFix_irrel; [exact hu| |exact hfr].
          rewrite nth_error_app2; [lia|]. rewrite hlen Nat.sub_diag //. }
        { right. now eapply whb_fix_norel. }
      * right. now eapply whb_fix_arg.

  - (* tConst: the constant IS declared, by [inversion_Const] *)
    destruct (progress_inversion_Const ht) as [decl hd].
    destruct (cst_body decl) as [b|] eqn:hb.
    + left; right. eexists. eapply wh_delta; [exact hd|exact hb].
    + left; left. apply whnf_ne. eapply whne_tConst; [exact hd|exact hb].

  - (* tInd *) left; left. eapply (whnf_tInd _ _ _ _ []).
  - (* tConstruct *) left; left. eapply (whnf_tConstruct _ _ _ _ _ []).

  - (* tCase.  At an irrelevant match none of the congruences apply, and
       deciding whether [wh_iota_irrel] fires needs the typing derivation. *)
    destruct (inversion_Case ht)
      as (indices & ps & mdecl & idecl & isdecl & hret & hc & hside & hbrs & _).
    match goal with |- context [tCase ?c _ _ _] =>
      destruct (inductive_relevance Σ c.(ci_ind)) as [[]|] eqn:hr end.
    2,3: right; apply whb_case_irrel; rewrite hr; discriminate.
    destruct (IHt _ hc) as [[hcw|[c' hcs]]|hcb].
    2:{ left; right. eexists. eapply wh_case; [exact hc|exact hr|exact hcs]. }
    2:{ right. now eapply whb_case_c. }
    destruct (whnf_elim_progress Γ t hcw) as [hne|[hnot _]].
    + left; left. apply whnf_ne. eapply whne_tCase; [exact hc|exact hr|exact hne].
    + right. now eapply whb_case.

  - (* tProj *)
    destruct (inversion_Proj ht)
      as (u & mdecl & idecl & cdecl & pdecl & args & hdecl & hc & _).
    destruct (IHt _ hc) as [[hcw|[c' hcs]]|hcb].
    2:{ left; right. eexists. now apply wh_proj_c. }
    2:{ right. now apply whb_proj_c. }
    destruct (whnf_elim_progress Γ t hcw) as [hne|[hnot _]].
    + left; left. apply whnf_ne. now apply whne_tProj.
    + right. now apply whb_proj.

  - (* tFix: a bare fixpoint is stuck at either of the two spine shapes *)
    left; left. apply whnf_ne.
    match goal with |- whne _ _ (tFix ?m ?i) =>
      destruct (unfold_fix m i) as [[narg fn]|] eqn:hu end.
    + eapply (whne_tFix_short _ _ _ _ [] narg fn); [exact hu|].
      now rewrite nth_error_nil.
    + eapply (whne_tFix_undef _ _ _ _ []). exact hu.
  - (* tCoFix *) left; left. eapply (whnf_tCoFix _ _ _ _ []).
  - (* tPrim *) exfalso. exact (no_typing_tPrim ht).
Qed.

End Progress.

(* ========================================================================== *)
(** * The machine terminates                                                  *)
(*                                                                            *)
(*  Termination and progress together: iterating the strategy from a well      *)
(*  typed term reaches, in finitely many steps, a term that is a weak head     *)
(*  normal form or is blocked.  With [whnf_unique] that endpoint is the        *)
(*  unique weak head normal form whenever it is one.                           *)
(* ========================================================================== *)

(** There is no untyped normalizer: such a recursion runs on the accessibility
    witness alone, and progress wants a typing derivation at every term it
    passes through.  What the algorithmic conversion consumes is the TYPED
    sequence below, which threads the derivation by subject reduction. *)

(* ========================================================================== *)
(** * Normalizing while carrying the typing derivation                        *)
(*                                                                            *)
(*  [whred_whnf_or_blocked] above produces a bare [whred] sequence, which is   *)
(*  all progress and termination can give on their own.  What the algorithmic  *)
(*  conversion consumes is a [red_typed] sequence, since [cc_red] and          *)
(*  [cnw_red] want a typing derivation at every term they pass through.  The   *)
(*  only thing needed to upgrade one to the other is subject reduction for a   *)
(*  SINGLE strategy step, which is (O1) restricted to [whred1].               *)
(*                                                                            *)
(*  This is what symmetry at the neutral layers (O5) needs, and what           *)
(*  completeness (O8) needs to build a [cc_red] at all: both have to exhibit   *)
(*  the weak head normal form of a type that is only known to be well typed.   *)
(* ========================================================================== *)

Section NormalizeTyped.
Context {cf : checker_flags} {no : normalizing_flags}
        {Σ : global_env_ext} {wfΣ : wf Σ} {normΣ : NormalizationIn Σ}.

(** (O1) at [whred1], and at a FIXED type: the step does not change the type
    index, so this is the shape [red_typed] wants. *)
Definition whred1_subject_reduction : Type :=
  forall Γ t v A, Σ ;;; Γ |- t : A -> Σ ;;; Γ |- t ⇝w v -> Σ ;;; Γ |- v : A.

(** Recursion on the accessibility witness, exactly as [whred_normalize], with
    the typing derivation threaded through by [hSR]. *)
Lemma red_typed_normalize (hSR : whred1_subject_reduction) {Γ A t} :
  Acc (whred1_flip (Σ := Σ) Γ) t ->
  Σ ;;; Γ |- t : A ->
  ∑ u, red_typed typing Σ Γ A t u × (whnf Σ Γ u + whblocked (Σ := Σ) Γ u).
Proof using wfΣ.
  intro acc. revert A. induction acc as [t _ ih]. intros A ht.
  destruct (whnf_or_step (wfΣ := wfΣ) Γ t A ht) as [[hw|[v hv]]|hb].
  - exists t. split; [now constructor|now left].
  - destruct (ih v (sq hv) A (hSR _ _ _ _ ht hv)) as (u & hu & hnu).
    exists u. split; [|exact hnu]. econstructor; eassumption.
  - exists t. split; [now constructor|now right].
Qed.

Theorem red_typed_to_whnf (hSR : whred1_subject_reduction)
    (hs : DeepTypeComparisonSound Σ) (hr : ind_relevance_certificate Σ)
    {Γ A t} :
  Σ ;;; Γ |- t : A ->
  ∑ u, red_typed typing Σ Γ A t u × (whnf Σ Γ u + whblocked (Σ := Σ) Γ u).
Proof using wfΣ normΣ.
  intro ht. eapply red_typed_normalize; [exact hSR| |exact ht].
  apply (whred1_wf hs hr). econstructor; eassumption.
Qed.

End NormalizeTyped.

