(* Distributed under the terms of the MIT license. *)
(* Formerly Conversion/PCUICAlgoConvProps.v. *)

(** * Structural properties of the algorithmic conversion of PCUICConvCheck.v

    The statements are the ones left open in [PCUICConvCheck.v]'s
    [OpenStatements] section, in the order the completeness proof will want
    them.  Each section below either proves the statement or records, at the
    exact rule where the induction breaks, what is missing. *)

From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICOnOne PCUICAstUtils PCUICEquality
     PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICClosedTyp
     PCUICWfUniverses PCUICCumulTypingCore PCUICSigmaCalculus.
(** [PCUICNormal] first: both it and [PCUICWeakHead] define [whnf],
    [whne] and [whred1], and this file is about the LEGACY ones. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal.
From MetaRocq.PCUIC Require Import PCUICWeakHead PCUICConvCheck.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags) (Σ : global_env_ext).

(* ========================================================================== *)
(** * (O6)  [Conv] is contained in [Cumul]                                    *)
(*                                                                            *)
(*  Proved, as a strictly more general statement: a derivation at [pb] is a    *)
(*  derivation at every [pb'] above it, [pb_le] below.  The generalisation is  *)
(*  what makes the induction go through at [cd_Prod] and [cc_red], whose       *)
(*  recursive premise sits at the conclusion's own [pb].                       *)
(* ========================================================================== *)

Section ConvImpliesCumul.
  Context {cf : checker_flags} {Σ : global_env_ext}.

  (** [pb_le pb pb'] says [pb'] is at least as permissive as [pb]. *)
  Definition pb_le (pb pb' : conv_pb) : Prop :=
    match pb with Conv => True | Cumul => pb' = Cumul end.

  Lemma pb_le_refl pb : pb_le pb pb.
  Proof using Type. now destruct pb. Qed.

  Lemma compare_sort_pb_le {pb pb' s s'} :
    pb_le pb pb' -> compare_sort Σ pb s s' -> compare_sort Σ pb' s s'.
  Proof using Type.
    destruct pb; cbn.
    - intros _ h. now apply compare_sort_subrel.
    - now intros ->.
  Qed.

  (* Not used by the judgements: [cd_Ind] and [cd_Construct] compare their
     instances at [Conv] whatever [pb] is, since inductive cumulativity is
     ruled out.  Kept because it is the generic statement for
     [cmp_global_instance], which PCUICEquality still exports. *)
  Lemma cmp_global_instance_pb_le {pb pb' gr napp u u'} :
    pb_le pb pb' ->
    cmp_global_instance Σ (compare_universe Σ) pb gr napp u u' ->
    cmp_global_instance Σ (compare_universe Σ) pb' gr napp u u'.
  Proof using Type.
    destruct pb; cbn.
    - intros _. eapply cmp_global_instance_impl_same_napp; [reflexivity|].
      intros x y. apply compare_universe_subrel.
    - now intros ->.
  Qed.

  (** The comparison mode is inert at the two neutral layers, so their mutual
     clauses need no condition on it. Longer notes:
     [proof-commentary-legacy.md#pcuicalgoconvprops]. *)
  Lemma conv_pb_le_all Γ pb :
    (forall t u A, Σ ;;; Γ ⊢ t ≤A[pb] u : A ->
       forall pb', pb_le pb pb' -> Σ ;;; Γ ⊢ t ≤A[pb'] u : A) ×
    (forall t u A, Σ ;;; Γ ⊢ t ≤D[pb] u : A ->
       forall pb', pb_le pb pb' -> Σ ;;; Γ ⊢ t ≤D[pb'] u : A) ×
    (forall t u A, Σ ;;; Γ ⊢ t ~N[pb] u ▹ A ->
       forall pb', Σ ;;; Γ ⊢ t ~N[pb'] u ▹ A) ×
    (forall t u A, Σ ;;; Γ ⊢ t ~W[pb] u ▹ A ->
       forall pb', Σ ;;; Γ ⊢ t ~W[pb'] u ▹ A).
  Proof using Type.
    apply (conv_mutrect cf typing Σ
      (fun Γ pb t u A _ => forall pb', pb_le pb pb' -> @check_conv cf typing Σ Γ pb' t u A)
      (fun Γ pb t u A _ => forall pb', pb_le pb pb' -> @check_whnf cf typing Σ Γ pb' t u A)
      (fun Γ pb t u A _ => forall pb', @check_ne cf typing Σ Γ pb' t u A)
      (fun Γ pb t u A _ => forall pb', @check_ne_whnf cf typing Σ Γ pb' t u A));
      cbn; intros.
    - (* cc_red *) eapply cc_red; eauto.
    - (* cd_ne *) eapply cd_ne; eauto.
    - (* cd_ne_type *) now eapply cd_ne_type.
    - (* cd_ne_ind *) now eapply cd_ne_ind.
    - (* cd_PI *) now eapply cd_PI.
    - (* cd_eta_fun *) now eapply cd_eta_fun.
    - (* cd_eta_record *) eapply cd_eta_record; eassumption.
    - (* cd_Sort *) eapply cd_Sort; eauto using compare_sort_pb_le.
    - (* cd_Prod *) eapply cd_Prod; eauto.
    - (* cd_Ind.  The universe premise is at [Conv] whatever [pb] is, since
         inductive cumulativity is ruled out, so there is nothing to weaken. *)
      now eapply cd_Ind.
    - (* cd_Construct.  Same. *)
      now eapply cd_Construct.
    - (* cd_CoFix.  Both body comparison and type re-indexing use [Conv],
         so there is nothing to weaken. *)
      now eapply cd_CoFix.
    - (* cn_Rel *) now eapply cn_Rel.
    - (* cn_Const *) now eapply cn_Const.
    - (* cn_App *) eapply cn_App; eauto.
    - (* cn_Case *) eapply cn_Case; eauto.
    - (* cn_Proj *) eapply cn_Proj; eauto.
    - (* cn_Fix *) now eapply cn_Fix.
    - (* cn_CoFix *) now eapply cn_CoFix.
    - (* cnw_red *) eapply cnw_red; eauto.
  Qed.

  (** (O6) itself. *)
  Lemma conv_check_conv_cumul Γ t u A :
    Σ ;;; Γ ⊢ t ≤A[Conv] u : A -> Σ ;;; Γ ⊢ t ≤A[Cumul] u : A.
  Proof using Type. intro h. exact ((conv_pb_le_all Γ Conv).1 _ _ _ h Cumul I). Qed.

  Lemma conv_whnf_conv_cumul Γ t u A :
    Σ ;;; Γ ⊢ t ≤D[Conv] u : A -> Σ ;;; Γ ⊢ t ≤D[Cumul] u : A.
  Proof using Type. intro h. exact ((conv_pb_le_all Γ Conv).2.1 _ _ _ h Cumul I). Qed.

End ConvImpliesCumul.

(** The left subject of [cd_CoFix] is typed at the rule's CONCLUSION type.
    [type_CoFix] gives it at [dtype decl] out of the rule's own guard, arity
    and body premises, and the rule's re-indexing premise moves it to [A] by
    [type_Cumul]; that is what the premise is there for.  The (O3) hypothesis
    is what turns the algorithmic re-indexing into the declarative comparison
    [type_Cumul] consumes.  It is passed as an argument rather than assumed,
    this file having no hypotheses of its own. *)
Lemma cd_CoFix_typed {cf} {Σ : global_env_ext} {Γ mfix idx decl A s} :
  (forall Γ' pb t u T, Σ ;;; Γ' ⊢ t ≤A[pb] u : T -> Σ ;;; Γ' ⊢ t ≤S[pb] u : T) ->
  wf_local Σ Γ ->
  cofix_guard Σ Γ mfix ->
  nth_error mfix idx = Some decl ->
  All (on_def_type (lift_typing1 (typing Σ)) Γ) mfix ->
  All (on_def_body (lift_typing1 (typing Σ)) (fix_context mfix) Γ) mfix ->
  wf_cofixpoint Σ mfix ->
  Σ ;;; Γ |- A : tSort s ->
  Σ ;;; Γ ⊢ decl.(dtype) ≤A[Conv] A : tSort s ->
  Σ ;;; Γ |- tCoFix mfix idx : A.
Proof.
  intros hO3 wfΓ hg hnth ht hb hwf hA hre.
  eapply type_Cumul; [|exact hA|exact (hO3 _ _ _ _ _ hre)].
  eapply type_CoFix; eassumption.
Qed.

(** (O6) at the statement type of [PCUICConvCheck.ConvImpliesCumulStatement]. *)
Lemma conv_implies_cumul {cf} : @ConvImpliesCumulStatement cf.
Proof. intros Σ Γ t u A. apply conv_check_conv_cumul. Qed.

(* Absorb a reduction prefix after reindexing it from the original type to
   its weak-head form. Reduction soundness supplies that type conversion; all
   intermediate term typings are already stored in the sequences. *)

Derive Signature for red_typed_check.
Derive Signature for check_conv.
Derive Signature for check_whnf.
Derive Signature for check_ne.
Derive Signature for check_ne_whnf.

Section RedAbsorption.
  Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

  (** Re-indexing a typed reduction sequence along a retyping function. *)
  Lemma red_typed_retype {Γ A B t u} :
    (forall w, Σ ;;; Γ |- w : A -> Σ ;;; Γ |- w : B) ->
    red_typed_check typing Σ Γ A t u -> red_typed_check typing Σ Γ B t u.
  Proof using Type.
    intros f h. induction h as [t ht|t v u ht r _ ih].
    - constructor. now apply f.
    - econstructor; [now apply f|eassumption|exact ih].
  Qed.

  (** (O2) iterated: a typed reduction sequence at a sort is a declarative
      cumulativity.  [cumul_Trans]'s [is_closed_context] side condition comes
      from the typing witness the sequence carries at each step. *)
  Lemma red_typed_cumulSpec0_at (hO2 : Whred1CumulSpecAtStatement Σ) {Γ s A B} :
    red_typed_check typing Σ Γ (tSort s) A B ->
    Σ ;;; Γ ⊢ A ≤S[Conv] B : tSort s.
  Proof using wfΣ.
    induction 1 as [t ht|t v u ht r _ ih].
    - now apply cumul_Refl.
    - eapply cumul_Trans; [|  |exact ih].
      + exact (wf_local_closed_context (typing_wf_local ht)).
      + eapply cumul_Sym, cumul_Sym. exact (hO2 Γ t v (tSort s) ht r).
  Qed.

  Lemma red_typed_cumulSpec0 (hO2 : @Whred1CumulSpecStatement cf) {Γ s A B} :
    red_typed_check typing Σ Γ (tSort s) A B ->
    Σ ;;; Γ ⊢ A ≤S[Conv] B : tSort s.
  Proof using wfΣ. exact (red_typed_cumulSpec0_at (hO2 Σ wfΣ)). Qed.

  (** The same at [Conv], which is what a retyping run BACKWARDS along the
      reduction consumes through [cumul_Sym]. *)
  Lemma red_typed_cumulSpec0_conv (hO2 : Whred1CumulSpecAtStatement Σ) {Γ s A B} :
    red_typed_check typing Σ Γ (tSort s) A B ->
    Σ ;;; Γ ⊢ A ≤S[Conv] B : tSort s.
  Proof using wfΣ.
    induction 1 as [t ht|t v u ht r _ ih].
    - now apply cumul_Refl.
    - eapply cumul_Trans; [| |exact ih].
      + exact (wf_local_closed_context (typing_wf_local ht)).
      + eapply cumul_Sym, cumul_Sym. exact (hO2 Γ t v (tSort s) ht r).
  Qed.

  (** Retyping along the type reduction of a [cc_red]. *)
  Lemma retype_along_red_at (hO2 : Whred1CumulSpecAtStatement Σ) {Γ s A B} :
    red_typed_check typing Σ Γ (tSort s) A B ->
    forall w, Σ ;;; Γ |- w : A -> Σ ;;; Γ |- w : B.
  Proof using wfΣ.
    intros r w hw.
    eapply type_Cumul; [exact hw| |].
    - exact (red_typed_target _ _ _ _ _ _ r).
    - exact (red_typed_cumulSpec0_at hO2 r).
  Qed.

  Lemma retype_along_red (hO2 : @Whred1CumulSpecStatement cf) {Γ s A B} :
    red_typed_check typing Σ Γ (tSort s) A B ->
    forall w, Σ ;;; Γ |- w : A -> Σ ;;; Γ |- w : B.
  Proof using wfΣ. exact (retype_along_red_at (hO2 Σ wfΣ)). Qed.

  (** Reduction soundness recovers the left subject's typing at the compared
      or inferred type. Projection soundness also uses these lemmas. *)

  (** One [cc_red], then the retyping backwards along the type's reduction. *)
  Lemma conv_check_subject_typed (hO2 : Whred1CumulSpecAtStatement Σ)
    {Γ pb t u A} :
    Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ |- t : A.
  Proof using wfΣ.
    intro h. depelim h.
    eapply type_Cumul.
    - exact (red_typed_source _ _ _ _ _ _ r0).
    - eassumption.
    - apply cumul_Sym. exact (red_typed_cumulSpec0_conv hO2 r).
  Qed.

  (** The RIGHT subject, at the same price.  [cc_red] reduces both subjects
      from the same reduced type and carries a typing for each, so the mirror
      of the proof above reads the right one off [r1] where that one reads the
      left off [r0].  This is what a client needs when it takes an algorithmic
      spine back to the specification and wants the entries' typings without
      the boundary theorem: the entries are compared at the declared
      telescope's types, which are not sorts, so [conv_check_at_sort_typed]
      does not apply and (O2) is the price. *)
  Lemma conv_check_subject_typed_right (hO2 : Whred1CumulSpecAtStatement Σ)
    {Γ pb t u A} :
    Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ |- u : A.
  Proof using wfΣ.
    intro h. depelim h.
    eapply type_Cumul.
    - exact (red_typed_source _ _ _ _ _ _ r1).
    - eassumption.
    - apply cumul_Sym. exact (red_typed_cumulSpec0_conv hO2 r).
  Qed.

  (** The left subject of a NEUTRAL comparison is typed at the type the
      comparison infers.  This is what (O14) has to be applied to.  The seven
      rules of [check_ne] each carry exactly the premises of the matching rule
      of [typing], which is what makes the induction go through with nothing
      new: [cn_App], [cn_Case] and [cn_Proj] read their head's typing off the
      [~W] premise, and the [red_typed_check] sequence inside that premise is what
      the retyping moves it along. *)
  Lemma conv_ne_subject_typed (hO2 : Whred1CumulSpecAtStatement Σ) :
    forall Γ pb t u M, Σ ;;; Γ ⊢ t ~N[pb] u ▹ M -> Σ ;;; Γ |- t : M.
  Proof using wfΣ.
    fix aux 6. intros Γ pb t u M h. destruct h as
      [ n A ht
      | c decl ui ui' wfΓ hd hci hci' hcmp
      | f f' a a' na A B s hprod hhead harg hnef hnef'
      | ci p p' pty ps c c' brs brs' typs indices indices' mdecl idecl
        predctx ptm predctx' ptm'
        hdecl hrel hret hside hbrty hret' hside' hbrty' hp hc1 hc2 hbrs
      | p c c' ui mdecl idecl cdecl pdecl args sp hdecl hlen hsp hc
      | mfix mfix' idx decl hnth wfΓ hg hg' hty hbod hty' hbod' hwfx hwfx' hcv
      | mfix mfix' idx decl hnth wfΓ hg hg' hty hbod hty' hbod' hwfx hwfx' hcv ].
    - (* cn_Rel: the rule's own typing premise *) exact ht.
    - (* cn_Const *) now eapply type_Const.
    - (* cn_App *)
      depelim hhead.
      eapply type_App;
        [exact hprod| |exact (conv_check_subject_typed hO2 harg)].
      eapply (retype_along_red_at hO2); [eassumption|].
      match goal with
      | hc : @check_ne _ _ _ _ _ _ _ _ |- _ => exact (aux _ _ _ _ _ hc)
      end.
    - (* cn_Case *)
      depelim hc1.
      eapply type_Case; [exact hdecl|exact hret| |exact hside|exact hbrty].
      eapply (retype_along_red_at hO2); [eassumption|].
      match goal with
      | hc : @check_ne _ _ _ _ _ _ _ _ |- _ => exact (aux _ _ _ _ _ hc)
      end.
    - (* cn_Proj *)
      depelim hc.
      eapply type_Proj; [exact hdecl| |exact hlen|exact hsp].
      eapply (retype_along_red_at hO2); [eassumption|].
      match goal with
      | hc : @check_ne _ _ _ _ _ _ _ _ |- _ => exact (aux _ _ _ _ _ hc)
      end.
    - (* cn_Fix *)
      eapply type_Fix; [exact wfΓ|exact hg|exact hnth|exact hty|exact hbod|exact hwfx].
    - (* cn_CoFix *)
      eapply type_CoFix; [exact wfΓ|exact hg|exact hnth|exact hty|exact hbod|exact hwfx].
  Qed.

  Lemma conv_ne_whnf_subject_typed (hO2 : Whred1CumulSpecAtStatement Σ)
    {Γ pb t u M} :
    Σ ;;; Γ ⊢ t ~W[pb] u ▹ M -> Σ ;;; Γ |- t : M.
  Proof using wfΣ.
    intro h. depelim h.
    eapply (retype_along_red_at hO2); [eassumption|].
    eapply conv_ne_subject_typed; eassumption.
  Qed.

  (** ** A [red_typed_check] sequence to a weak head normal form is unique

    This is what the strategy was for, and it is what [cd_ne] of (O4) needs.
    [red_typed_check] forgets its typing witnesses onto a [whred] sequence, and
    [whnf_unique] (Conversion/PCUICWeakHead.v) then pins the endpoint. *)

Lemma red_typed_whred {Γ A t u} : red_typed_check typing Σ Γ A t u -> whred (Σ := Σ) Γ t u.
Proof using Type.
  induction 1 as [t _|t v u _ r _ ih]; [constructor|].
  now econstructor.
Qed.

Lemma red_typed_whnf_unique {Γ A B t u v} :
  IrrelevantCaseTestConsistent Σ ->
  red_typed_check typing Σ Γ A t u -> whnf Σ Γ u ->
  red_typed_check typing Σ Γ B t v -> whnf Σ Γ v ->
  u = v.
Proof using wfΣ.
  intros hTest h1 hu h2 hv.
  exact (whnf_unique (hTest := hTest) (red_typed_whred h1) hu
           (red_typed_whred h2) hv).
Qed.

(** The two forms [cc_red] hands over: the weak head normal form of the TYPE,
    and the weak head normal form of a TERM at it, are each determined. *)
Lemma conv_check_whnf_type_unique {Γ pb pb' t u t' u' A} :
  IrrelevantCaseTestConsistent Σ ->
  Σ ;;; Γ ⊢ t ≤A[pb] u : A -> Σ ;;; Γ ⊢ t' ≤A[pb'] u' : A ->
  ∑ B, (∑ s, red_typed_check typing Σ Γ (tSort s) A B) × whnf Σ Γ B
       × (forall C, (∑ s, red_typed_check typing Σ Γ (tSort s) A C) -> whnf Σ Γ C -> C = B).
Proof using wfΣ.
  intros hTest h _. destruct h as [t0 u0 A0 B t0' u0' s hA hAB wB _ _ _ _ _].
  exists B. repeat split.
  - now exists s.
  - exact wB.
  - intros C [s' hC] wC.
    eapply (red_typed_whnf_unique hTest); eassumption.
Qed.

(** (O13), on the left. *)
  Lemma conv_check_red_l (hO2 : @Whred1CumulSpecStatement cf) {Γ pb t v u A} :
    red_typed_check typing Σ Γ A t v ->
    Σ ;;; Γ ⊢ v ≤A[pb] u : A ->
    Σ ;;; Γ ⊢ t ≤A[pb] u : A.
  Proof using wfΣ.
    intros hred h. destruct h as [v u A B v' u' s hA hAB wB hv wv hu wu hd].
    eapply cc_red with (B := B) (t' := v') (u' := u') (s := s); try eassumption.
    eapply red_typed_trans; [|exact hv].
    eapply red_typed_retype; [|exact hred].
    now eapply retype_along_red.
  Qed.

  (** (O13), on the right; same proof mirrored. *)
  Lemma conv_check_red_r (hO2 : @Whred1CumulSpecStatement cf) {Γ pb t u v A} :
    red_typed_check typing Σ Γ A u v ->
    Σ ;;; Γ ⊢ t ≤A[pb] v : A ->
    Σ ;;; Γ ⊢ t ≤A[pb] u : A.
  Proof using wfΣ.
    intros hred h. destruct h as [t v A B t' v' s hA hAB wB ht wt hv wv hd].
    eapply cc_red with (B := B) (t' := t') (u' := v') (s := s); try eassumption.
    eapply red_typed_trans; [|exact hv].
    eapply red_typed_retype; [|exact hred].
    now eapply retype_along_red.
  Qed.

End RedAbsorption.

(** A weak-head normal form cannot reduce to a different term. *)
Lemma red_typed_at_whnf {cf : checker_flags} {Σ : global_env_ext}
  {wfΣ : wf Σ}
  {hTest : IrrelevantCaseTestConsistent Σ} {Γ A t v} :
  whnf Σ Γ t -> red_typed_check typing Σ Γ A t v -> v = t.
Proof.
  intros wt r. depelim r; [reflexivity|].
  exfalso. exact (whnf_whred1 (hTest := hTest) wt w).
Qed.

(** Substituting the fresh variable cancels lifting past that binder. *)
Lemma subst_rel0_lift_id (M : term) : (lift 1 1 M) {0 := tRel 0} = M.
Proof.
  unfold subst1.
  change 1 with (S 0) at 2.
  rewrite (subst_reli_lift_id 0 0 M (le_n 0)).
  apply lift0_id.
Qed.


(** Recover the binder judgment of a typed product. Keep this outside sections
    so induction can generalize the environment without extra hypotheses. *)
Lemma inversion_Prod_binder {cf : checker_flags} {Σ : global_env_ext} {Γ x T}
  (H : Σ ;;; Γ |- x : T) :
  forall na A0 B0, x = tProd na A0 B0 -> lift_typing typing Σ Γ (j_vass na A0).
Proof.
  induction H; intros nax Ax Bx hprodeq; try discriminate.
  - noconf hprodeq. eapply lift_sorting_forget_univ. eassumption.
  - now eapply IHtyping1.
Qed.

(** (O13) at the statement type of [PCUICConvCheck.ConvCheckRedLStatement],
    conditionally on (O2). *)
Lemma conv_check_red_l_statement {cf} :
  @Whred1CumulSpecStatement cf -> @ConvCheckRedLStatement cf.
Proof.
  intros hO2 Σ Γ pb t v u A wfΣ hred h.
  exact (@conv_check_red_l cf Σ wfΣ hO2 Γ pb t v u A hred h).
Qed.

(* ========================================================================== *)
(** * Inversion lemmas used by the analysis of (O4), (O5) and (O12)           *)
(* ========================================================================== *)

Lemma mkApps_tSort_inv f args S : mkApps f args = tSort S -> (args = []) * (f = tSort S).
Proof.
  induction args using rev_ind; [now split|].
  rewrite mkApps_app. cbn. discriminate.
Qed.

Lemma mkApps_tProd_inv f args na A B :
  mkApps f args = tProd na A B -> (args = []) * (f = tProd na A B).
Proof.
  induction args using rev_ind; [now split|].
  rewrite mkApps_app. cbn. discriminate.
Qed.

Lemma mkApps_tCoFix_inv f args mfix idx :
  mkApps f args = tCoFix mfix idx -> (args = []) * (f = tCoFix mfix idx).
Proof.
  induction args using rev_ind; [now split|].
  rewrite mkApps_app. cbn. discriminate.
Qed.

Section Inversions.
  Context {cf : checker_flags} {Σ : global_env_ext}.

  (** Sorts are weak head normal and do not step; [whred1_tSort] is
      Conversion/PCUICWeakHead.v's, and replaces the ad hoc [red1] argument that
      stood here before the strategy existed. *)
  Lemma red_typed_tSort {Γ T s t} : red_typed_check typing Σ Γ T (tSort s) t -> t = tSort s.
  Proof using Type.
    intro h; depelim h; [reflexivity|].
    exfalso. eapply whred1_tSort; eassumption.
  Qed.

  (** BOTH subjects of a comparison AT A SORT are typed at that very sort, and
      this costs nothing at all: no (O2), unlike [conv_check_subject_typed]
      above, and no endpoint typing.  The reason is the one the previous lemma
      states.  [cc_red] reduces the type before it reduces the subjects, and
      carries the typing of each subject at the REDUCED type; when the type is
      a sort that reduction is the identity, so the carried witnesses are
      already at the sort the comparison names, and no retyping backwards along
      the type's reduction is needed.

      This is what lets a client decorate the paths it BUILDS out of an
      algorithmic comparison, rather than recovering the decoration afterwards
      from the specification's boundary theorem. *)
  Lemma conv_check_at_sort_typed {Γ pb t u s} :
    Σ ;;; Γ ⊢ t ≤A[pb] u : tSort s ->
    (Σ ;;; Γ |- t : tSort s) × (Σ ;;; Γ |- u : tSort s).
  Proof using Type.
    intro h. depelim h.
    apply red_typed_tSort in r as ->.
    split.
    - exact (red_typed_source _ _ _ _ _ _ r0).
    - exact (red_typed_source _ _ _ _ _ _ r1).
  Qed.

  (** No neutral comparison has a sort on the left: [check_ne] has no rule
      whose subject is a [tSort]. *)
  Lemma conv_ne_tSort {Γ pb s u A} : Σ ;;; Γ ⊢ tSort s ~N[pb] u ▹ A -> False.
  Proof using Type. intro h; depelim h. Qed.

  Lemma conv_ne_whnf_tSort {Γ pb s u A} : Σ ;;; Γ ⊢ tSort s ~W[pb] u ▹ A -> False.
  Proof using Type. intro h; depelim h. eapply conv_ne_tSort; eassumption. Qed.

  (** At a sort type only two rules apply: [cd_Sort], which carries a universe
      bound rather than a syntactically pinned type index, and [cd_PI] (the
      type is irrelevant).  The [s = s'] disjunct of the conclusion is
      therefore never produced; it is kept so that this lemma's clients need
      not change. *)
  Lemma conv_whnf_tSort_inv {Γ pb s s' S} :
    Σ ;;; Γ ⊢ tSort s ≤D[pb] tSort s' : tSort S ->
    ((compare_sort Σ Conv s s' × compare_sort Σ Conv (Sort.super s') S)
       + (s = s'))
    + is_irrelevant typing Σ Γ (tSort S).
  Proof using Type.
    intro h; depelim h.
    - (* cd_ne: its type must be neutral, and a sort is not *)
      exfalso. eapply whne_tSort_False; eassumption.
    - (* cd_ne_type: no neutral comparison has a sort on the left *)
      exfalso. eapply conv_ne_whnf_tSort; eassumption.
    - (* cd_ne_ind: its type is an applied inductive, not a sort *)
      exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
    - (* cd_PI *) now right.
    - (* cd_eta_record *)
      exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
    - (* cd_Sort *) left; left; now split.
    - (* cd_Ind *)
      exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
    - (* cd_Construct *)
      exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
  Qed.

  (* ---------------------------------------------------------------------- *)
  (** ** Injectivity of Pi                                                    *)
  (*                                                                          *)
  (*  The obstruction that (O4) has left at [cd_eta_fun].  In the DECLARATIVE  *)
  (*  relation this is the theorem [logrel-mltt] gets from the logical         *)
  (*  relation.  In the ALGORITHMIC relation it is inversion, because that     *)
  (*  relation is syntax directed: at a whnf a product can only be compared    *)
  (*  by [cd_Prod] or under proof irrelevance.  That is the                    *)
  (*  point of having an algorithmic relation at all.                          *)
  (* ---------------------------------------------------------------------- *)

  (** A product is weak head normal and does not step. *)
  Lemma red_typed_tProd {Γ T na A B t} :
    red_typed_check typing Σ Γ T (tProd na A B) t -> t = tProd na A B.
  Proof using Type.
    intro h; depelim h; [reflexivity|].
    exfalso. eapply whred1_tProd; eassumption.
  Qed.

  (** No neutral comparison has a product on the left. *)
  Lemma conv_ne_tProd {Γ pb na A B u T} :
    Σ ;;; Γ ⊢ tProd na A B ~N[pb] u ▹ T -> False.
  Proof using Type. intro h; depelim h. Qed.

  Lemma conv_ne_whnf_tProd {Γ pb na A B u T} :
    Σ ;;; Γ ⊢ tProd na A B ~W[pb] u ▹ T -> False.
  Proof using Type. intro h; depelim h. eapply conv_ne_tProd; eassumption. Qed.

  (** At the whnf layer: a product compared to a whnf at a sort type is
      compared to a product, and the two domains and the two codomains are
      compared. *)
  Lemma conv_whnf_tProd_inv {Γ pb na A B u S} :
    Σ ;;; Γ ⊢ tProd na A B ≤D[pb] u : tSort S ->
    (u = tProd na A B)
    + (∑ na' A' B' s1 s2,
         (u = tProd na' A' B')
         × eq_binder_annot na na'
         × (Σ ;;; Γ ⊢ A ≤A[Conv] A' : tSort s1)
         × (Σ ;;; Γ ,, vass na A ⊢ B ≤A[pb] B' : tSort s2)
         × compare_sort Σ Conv (Sort.sort_of_product s1 s2) S)
    + is_irrelevant typing Σ Γ (tSort S).
  Proof using Type.
    intro h; depelim h.
    - (* cd_ne: its type must be neutral, and a sort is not *)
      exfalso. eapply whne_tSort_False; eassumption.
    - (* cd_ne_type: no neutral comparison has a product on the left *)
      exfalso. eapply conv_ne_whnf_tProd; eassumption.
    - (* cd_ne_ind: its type is an applied inductive, not a sort *)
      exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
    - (* cd_PI *) now right.
    (* [cd_eta_fun] and [cd_Sort] are discharged by [depelim] itself: the
       first has a product type where the goal has a sort, the second a sort
       subject where the goal has a product. *)
    - (* cd_eta_record: its type is an applied inductive *)
      exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
    - (* cd_Prod *)
      left; right. eexists _, _, _, _, _.
      split; [reflexivity|]. split; [eassumption|]. split; [eassumption|].
      split; eassumption.
    - (* cd_Ind: its subject is an applied inductive, not a product *)
      exfalso. symmetry in H. now apply mkApps_tProd_inv in H as [_ [=]].
    - (* cd_Construct: likewise *)
      exfalso. symmetry in H. now apply mkApps_tProd_inv in H as [_ [=]].
  Qed.

  (** The same at the checking layer, which is the form (O4) needs: a term
      compared with a product REDUCES to a product.  The type index does not
      move, since sorts do not step, and neither does the product on the left. *)
  Lemma conv_check_tProd_inv {Γ pb na A B u S} :
    Σ ;;; Γ ⊢ tProd na A B ≤A[pb] u : tSort S ->
    ∑ u', (red_typed_check typing Σ Γ (tSort S) u u') × whnf Σ Γ u'
          × ((u' = tProd na A B)
             + (∑ na' A' B' s1 s2,
                  (u' = tProd na' A' B')
                  × eq_binder_annot na na'
                  × (Σ ;;; Γ ⊢ A ≤A[Conv] A' : tSort s1)
                  × (Σ ;;; Γ ,, vass na A ⊢ B ≤A[pb] B' : tSort s2)
                  × compare_sort Σ Conv (Sort.sort_of_product s1 s2) S)
             + is_irrelevant typing Σ Γ (tSort S)).
  Proof using Type.
    intro h. depelim h.
    apply red_typed_tSort in r as ->.
    apply red_typed_tProd in r0 as ->.
    exists u'. repeat split; [exact r1|exact w1|].
    exact (conv_whnf_tProd_inv c).
  Qed.

  (* ---------------------------------------------------------------------- *)
  (** ** Injectivity of applied inductive types                               *)
  (*                                                                          *)
  (*  The same argument at [cd_Ind], which (O4) needs at [cd_eta_record],      *)
  (*  [cd_Ind] and [cd_Construct] exactly as it needs injectivity of Pi at     *)
  (*  [cd_eta_fun].                                                            *)
  (* ---------------------------------------------------------------------- *)

  (** An inductive spine is never neutral: walking down [cn_App] reaches the
      bare [tInd], which matches no rule of [check_ne]. *)
  Lemma conv_ne_mkApps_tInd {Γ pb i univ args u T} :
    Σ ;;; Γ ⊢ mkApps (tInd i univ) args ~N[pb] u ▹ T -> False.
  Proof using Type.
    revert pb u T. induction args using rev_ind; intros pb u T h.
    - cbn in h. depelim h.
    - rewrite mkApps_app in h. cbn in h. depelim h.
      match goal with
      | c : @check_ne_whnf _ _ _ _ _ _ _ _ |- _ => depelim c
      end.
      now eapply IHargs.
  Qed.

  Lemma conv_ne_whnf_mkApps_tInd {Γ pb i univ args u T} :
    Σ ;;; Γ ⊢ mkApps (tInd i univ) args ~W[pb] u ▹ T -> False.
  Proof using Type.
    intro h; depelim h. eapply conv_ne_mkApps_tInd; eassumption.
  Qed.

  Lemma conv_whnf_mkApps_tInd_inv {Γ pb i univ args u S} :
    Σ ;;; Γ ⊢ mkApps (tInd i univ) args ≤D[pb] u : tSort S ->
    (u = mkApps (tInd i univ) args)
    + (∑ univ' args' mdecl idecl s,
         (u = mkApps (tInd i univ') args')
         × declared_inductive Σ i mdecl idecl
         × consistent_instance_ext Σ (ind_universes mdecl) univ
         × consistent_instance_ext Σ (ind_universes mdecl) univ'
         × cmp_universe_instance (compare_universe Σ Conv) univ univ'
         × conv_spine (fun Δ t v A => Σ ;;; Δ ⊢ t ≤A[Conv] v : A) (typing Σ) Γ
             (idecl.(ind_type)@[univ]) args args' (tSort s))
    + is_irrelevant typing Σ Γ (tSort S).
  Proof using Type.
    intro h; depelim h.
    - (* cd_ne: its type must be neutral, and a sort is not *)
      exfalso. eapply whne_tSort_False; eassumption.
    - (* cd_ne_type: no neutral comparison has an inductive spine on the
         left *)
      exfalso. eapply conv_ne_whnf_mkApps_tInd; eassumption.
    - (* cd_ne_ind: its type is an applied inductive, not a sort *)
      exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
    - (* cd_PI *) now right.
    - (* cd_eta_record: its type is an applied inductive, not a sort *)
      exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
    - (* cd_Sort: its subject is a bare sort *)
      exfalso. now apply mkApps_tSort_inv in H as [_ [=]].
    - (* cd_Prod: its subject is a product *)
      exfalso. now apply mkApps_tProd_inv in H as [_ [=]].
    - (* cd_Ind *)
      destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      noconf hhd. subst. left; right. now do 5 eexists.
    - (* cd_Construct: a constructor spine, not an inductive one *)
      exfalso. destruct (mkApps_eq_inj H eq_refl eq_refl) as [hhd htl].
      discriminate hhd.
    - (* cd_CoFix: its subject is a bare cofixpoint, not an inductive spine *)
      exfalso. now apply mkApps_tCoFix_inv in H as [_ [=]].
  Qed.

  (* Neutral comparison preserves neutrality. This supports type conversion
     at [cd_ne]; case comparisons additionally use reduction soundness to
     recover the scrutinee typing needed by their neutrality witness. *)
  Lemma conv_ne_neutral {wfΣ : wf Σ} (hO2 : Whred1CumulSpecAtStatement Σ)
    {Γ pb t u T} :
    Σ ;;; Γ ⊢ t ~N[pb] u ▹ T -> whne Σ Γ t -> whne Σ Γ u.
  Proof using Type.
    revert Γ pb t u T.
    fix aux 6. intros Γ pb t u T h hn. destruct h.
    - (* cn_Rel: the two sides are the same variable *) exact hn.
    - (* cn_Const: the [whne] case does not mention the instance *)
      now eapply whne_tConst_instance.
    - (* cn_App: recorded on the rule *) assumption.
    - (* cn_Case.  The rule carries TWO scrutinee premises, the forward one and
         its mirror at [p'], so the one to read is picked by the subject the
         goal asks about rather than by [match goal]'s search order.  Both
         sides carry the same [ci], so the rule's relevance selector serves
         the conclusion and the inversion alike. *)
      match goal with
      | hr : inductive_relevance _ _ = Some Relevant,
        hcl : @check_ne_whnf _ _ _ _ _ ?y _ _,
        hcr : @check_ne_whnf _ _ _ _ _ _ ?y _
        |- whne _ _ (tCase _ _ ?y _) =>
          eapply whne_tCase;
          [exact (conv_ne_whnf_subject_typed (wfΣ := wfΣ) hO2 hcl)
          |exact hr
          |depelim hcr;
           eapply aux; [eassumption|now eapply (whne_tCase_inv hr)]]
      end.
    - (* cn_Proj *)
      match goal with
      | hc : @check_ne_whnf _ _ _ _ _ _ _ _ |- _ => depelim hc
      end.
      apply whne_tProj. eapply aux; [eassumption|now eapply whne_tProj_inv].
    - (* cn_Fix: a bare fixpoint is always stuck *) apply whne_tFix_bare.
    - (* cn_CoFix: a cofixpoint is a value, so the hypothesis is impossible *)
      exfalso. eapply (whne_mkApps_value (f := tCoFix _ _) (args := []));
        [reflexivity|reflexivity|exact hn].
  Qed.

  Lemma conv_ne_whnf_neutral {wfΣ : wf Σ} (hO2 : Whred1CumulSpecAtStatement Σ)
    {Γ pb t u T} :
    Σ ;;; Γ ⊢ t ~W[pb] u ▹ T -> whne Σ Γ t -> whne Σ Γ u.
  Proof using Type.
    intros h hn. depelim h. eapply conv_ne_neutral; eassumption.
  Qed.

  Lemma conv_whnf_neutral_type_inv {Γ pb A C S} :
    whne Σ Γ A ->
    Σ ;;; Γ ⊢ A ≤D[pb] C : tSort S ->
    (C = A) + whne Σ Γ C + is_irrelevant typing Σ Γ (tSort S).
  Proof using Type.
    intros hn h.
    (* the value cases are excluded because a neutral has no canonical head *)
    pose proof (hv := whne_not_whnf_former hn).
    depelim h.
    - (* cd_ne: its type must be neutral, and a sort is not *)
      exfalso. eapply whne_tSort_False; eassumption.
    - (* cd_ne_type: the rule carries neutrality of both subjects *)
      left; right; eassumption.
    - (* cd_ne_ind: its type is an applied inductive, not a sort *)
      exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
    - (* cd_PI *) now right.
    - (* cd_eta_record: its type is an applied inductive, not a sort *)
      exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
    - (* cd_Sort *) exfalso. cbn in hv. discriminate hv.
    - (* cd_Prod *) exfalso. cbn in hv. discriminate hv.
    - (* cd_Ind *)
      exfalso. rewrite (value_head_mkApps (f := tInd _ _) eq_refl) in hv.
      discriminate hv.
    - (* cd_Construct *)
      exfalso. rewrite (value_head_mkApps (f := tConstruct _ _ _) eq_refl) in hv.
      discriminate hv.
    - (* cd_CoFix: a bare cofixpoint is a value, not a neutral *)
      exfalso. cbn in hv. discriminate hv.
  Qed.

  (** At a SORT type, a comparison of two neutral terms can only come from
      [cd_ne_type] or from proof irrelevance: nothing else at a sort type takes
      two neutral subjects.  [cd_ne_type] leaves its inferred type existential,
      which is the [M] below, so this is the case analysis (O4) performs at a
      sort.  Pinning that inferred type to the conclusion type instead BLOCKS
      (O4) here: moving the conclusion from [tSort s] to a strictly larger
      [tSort s'] means reapplying the rule, which then wants the comparison to
      be at [tSort s'] already. *)
  Lemma conv_whnf_neutral_at_sort_inv {Γ pb t u S} :
    whne Σ Γ t -> whne Σ Γ u ->
    Σ ;;; Γ ⊢ t ≤D[pb] u : tSort S ->
    (t = u) + (∑ M, Σ ;;; Γ ⊢ t ~W[Conv] u ▹ M)
    + is_irrelevant typing Σ Γ (tSort S).
  Proof using Type.
    intros hnt hnu h.
    pose proof (hv := whne_not_whnf_former hnt).
    depelim h.
    - (* cd_ne: its type must be neutral, and a sort is not *)
      exfalso. eapply whne_tSort_False; eassumption.
    - (* cd_ne_type: the comparison, at its own inferred type *)
      left; right. eexists; eassumption.
    - (* cd_ne_ind: its type is an applied inductive, not a sort *)
      exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
    - (* cd_PI *) now right.
    - (* cd_eta_record: its type is an applied inductive *)
      exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
    - (* cd_Sort: a sort is not neutral *)
      exfalso. cbn in hv. discriminate hv.
    - (* cd_Prod: a product is not neutral *)
      exfalso. cbn in hv. discriminate hv.
    - (* cd_Ind *)
      exfalso. rewrite (value_head_mkApps (f := tInd _ _) eq_refl) in hv.
      discriminate hv.
    - (* cd_Construct *)
      exfalso. rewrite (value_head_mkApps (f := tConstruct _ _ _) eq_refl) in hv.
      discriminate hv.
    - (* cd_CoFix: a bare cofixpoint is a value, not a neutral *)
      exfalso. cbn in hv. discriminate hv.
  Qed.

  (** The same at an applied inductive type, which is where [cd_ne_ind] sits.
      One more rule survives here than at a sort: at a RECORD type
      [cd_eta_record] applies to any two terms, neutral or not, so it is an
      escape that the sort case does not have.  For a non-record inductive the
      situation is exactly the sort one. *)
  Lemma conv_whnf_neutral_at_ind_inv {Γ pb t u i univ args} :
    whne Σ Γ t -> whne Σ Γ u ->
    Σ ;;; Γ ⊢ t ≤D[pb] u : mkApps (tInd i univ) args ->
    (t = u)
    + (∑ M, Σ ;;; Γ ⊢ t ~W[Conv] u ▹ M)
    + is_irrelevant typing Σ Γ (mkApps (tInd i univ) args)
    + (∑ p mdecl idecl cdecl pdecl,
         declared_projection Σ p mdecl idecl cdecl pdecl).
  Proof using Type.
    intros hnt hnu h.
    pose proof (hv := whne_not_whnf_former hnt).
    depelim h.
    - (* cd_ne: its type must be neutral, and an inductive spine is not *)
      exfalso. eapply whne_tInd_False; eassumption.
    - (* cd_ne_type: its type is a sort, not an inductive spine *)
      exfalso. now apply mkApps_tSort_inv in H as [_ [=]].
    - (* cd_ne_ind: the comparison, at its own inferred type *)
      left; left; right. eexists; eassumption.
    - (* cd_PI *) left; now right.
    - (* cd_eta_fun: its type is a product, not an inductive spine *)
      exfalso. now apply mkApps_tProd_inv in H as [_ [=]].
    - (* cd_eta_record: the escape, and it is only at a RECORD type *)
      right. do 5 eexists. eassumption.
    - (* cd_Sort: a sort is not neutral *)
      exfalso. cbn in hv. discriminate hv.
    - (* cd_Prod: a product is not neutral *)
      exfalso. cbn in hv. discriminate hv.
    - (* cd_Ind *)
      exfalso. rewrite (value_head_mkApps (f := tInd _ _) eq_refl) in hv.
      discriminate hv.
    - (* cd_Construct *)
      exfalso. rewrite (value_head_mkApps (f := tConstruct _ _ _) eq_refl) in hv.
      discriminate hv.
    - (* cd_CoFix: a bare cofixpoint is a value, not a neutral *)
      exfalso. cbn in hv. discriminate hv.
  Qed.

  (** The same at the checking layer, which is the form (O4) meets. *)
  Lemma conv_check_neutral_type_inv {Γ pb A C S} :
    wf Σ -> IrrelevantCaseTestConsistent Σ ->
    whne Σ Γ A ->
    Σ ;;; Γ ⊢ A ≤A[pb] C : tSort S ->
    ∑ C', (red_typed_check typing Σ Γ (tSort S) C C') × whnf Σ Γ C'
          × ((C' = A) + whne Σ Γ C' + is_irrelevant typing Σ Γ (tSort S)).
  Proof using Type.
    intros wfΣ hTest hn h. depelim h.
    apply red_typed_tSort in r as ->.
    assert (e : t' = A).
    { depelim r0; [reflexivity|].
      exfalso.
      match goal with hw : PCUICWeakHead.whred1 Σ _ _ _ |- _ =>
        exact (whne_whred1 (wfΣ := wfΣ) (hTest := hTest) hn hw)
      end. }
    subst t'.
    exists u'. repeat split; [exact r1|exact w1|].
    exact (conv_whnf_neutral_type_inv hn c).
  Qed.

  (** The same at the checking layer: neither the type nor the two sorts
      reduce, so [cc_red] is transparent here. *)
  Lemma conv_check_tSort_inv {Γ pb s s' S} :
    Σ ;;; Γ ⊢ tSort s ≤A[pb] tSort s' : tSort S ->
    ((compare_sort Σ Conv s s' × compare_sort Σ Conv (Sort.super s') S)
       + (s = s'))
    + is_irrelevant typing Σ Γ (tSort S).
  Proof using Type.
    intro h. depelim h.
    apply red_typed_tSort in r as ->.
    apply red_typed_tSort in r0 as ->.
    apply red_typed_tSort in r1 as ->.
    exact (conv_whnf_tSort_inv c).
  Qed.

  (** Every [check_conv] derivation exhibits a weak head normal form of its
      type and of its left-hand term; this is just [cc_red] read off. *)
  Lemma conv_check_whnf_l {Γ pb t u A} :
    Σ ;;; Γ ⊢ t ≤A[pb] u : A ->
    ∑ s B t', ((red_typed_check typing Σ Γ (tSort s) A B) × whnf Σ Γ B ×
               (red_typed_check typing Σ Γ B t t') × whnf Σ Γ t').
  Proof using Type.
    intro h. destruct h as [t u A B t' u' s hA hAB wB ht wt hu wu hd].
    exists s, B, t'. now repeat split.
  Qed.

  (** [cn_Rel] takes its inferred type from a TYPING premise, so the type is
      whatever typing assigns and moves with it under context conversion.
      This is what unblocks (O12); see the section on (O12) below. *)
  Lemma conv_ne_tRel_inv {Γ pb n u A} :
    Σ ;;; Γ ⊢ tRel n ~N[pb] u ▹ A ->
    (u = tRel n) × typing Σ Γ (tRel n) A.
  Proof using Type. intro h; depelim h. now split. Qed.

  (** [cn_App] and [cn_Proj] infer a type that mentions the LEFT-hand side:
      [B {0 := a}] and [subst0 (c :: List.rev args) ...].  These two lemmas
      are the formal content of the prediction that symmetry at the neutral
      layers cannot be stated at a fixed type: swapping the two sides
      substitutes [a'] for [a], resp. [c'] for [c], in the inferred type. *)
  Lemma conv_ne_tApp_inv {Γ pb t a u A} :
    Σ ;;; Γ ⊢ tApp t a ~N[pb] u ▹ A ->
    ∑ t' a' na A0 B,
      ((u = tApp t' a') × (A = B {0 := a})
       × (Σ ;;; Γ ⊢ t ~W[Conv] t' ▹ tProd na A0 B)
       × (Σ ;;; Γ ⊢ a ≤A[Conv] a' : A0)).
  Proof using Type.
    intro h; depelim h. exists t', a', na, A0, B. now repeat split.
  Qed.

  Lemma conv_ne_tProj_inv {Γ pb p c u A} :
    Σ ;;; Γ ⊢ tProj p c ~N[pb] u ▹ A ->
    ∑ c' univ pdecl args,
      ((u = tProj p c')
       × (A = subst0 (c :: List.rev args) pdecl.(proj_type)@[univ])).
  Proof using Type.
    intro h; depelim h. exists c', u0, pdecl, args. now split.
  Qed.

End Inversions.

(* Shape inversions used by algorithmic type conversion: products and
   inductive types expose component comparisons, while neutral expected types
   remain neutral. Function eta additionally transports its body comparison
   across the domain context. *)

Section TypeConversionSortCase.
  Context {cf : checker_flags} {Σ : global_env_ext}.

  (** The sort case of (O4), discharged.  Moving the type index of a sort
      comparison along a [Conv] comparison of the two type indices is now
      just transitivity of [compare_sort]. *)
  (** Moving a typing from [tSort S] to a larger [tSort S']. *)
  Lemma retype_at_tSort {Γ t S S'} :
    wf_sort Σ S -> wf_sort Σ S' -> compare_sort Σ Conv S S' ->
    Σ ;;; Γ |- t : tSort S -> Σ ;;; Γ |- t : tSort S'.
  Proof using Type.
    intros wS wS' hSS' ht.
    eapply type_Cumul with (s := Sort.super S').
    - eassumption.
    - eapply type_Sort; [now eapply typing_wf_local|assumption].
    - apply cumul_Sort;
        [now eapply typing_wf_local|assumption|assumption|assumption].
  Qed.

  (** The sort case of (O4), discharged.  [cd_PI] is the one rule that needs a
      hypothesis: whether a sort can be irrelevant at all is
      [sort_not_irrelevant], which PCUICSortRelevance.v places at the level of
      injectivity of type constructors, so it is not available here and is
      taken as an assumption rather than smuggled in. *)
  Lemma conv_whnf_tSort_conv {Γ pb s s' S S'} :
    wf_sort Σ S -> wf_sort Σ S' ->
    Σ ;;; Γ ⊢ tSort s ≤D[pb] tSort s' : tSort S ->
    compare_sort Σ Conv S S' ->
    (is_irrelevant typing Σ Γ (tSort S) -> is_irrelevant typing Σ Γ (tSort S')) ->
    Σ ;;; Γ ⊢ tSort s ≤D[pb] tSort s' : tSort S'.
  Proof using Type.
    intros wS wS' h hSS' hirr.
    depelim h.
    - (* cd_ne: its type must be neutral, and a sort is not *)
      exfalso. eapply whne_tSort_False; eassumption.
    - (* cd_ne_type: no neutral comparison has a sort on the left *)
      exfalso. eapply conv_ne_whnf_tSort; eassumption.
    - (* cd_ne_ind: its type is an applied inductive, not a sort *)
      exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
    - (* cd_PI *)
      eapply cd_PI; [eapply (retype_at_tSort wS wS' hSS'); eassumption|eapply (retype_at_tSort wS wS' hSS'); eassumption|].
      now apply hirr.
    - (* cd_eta_record *)
      exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
    - (* cd_Sort *) eapply cd_Sort; tea. etransitivity; eassumption.
    - (* cd_Ind *)
      exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
    - (* cd_Construct *)
      exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
  Qed.

End TypeConversionSortCase.

(* Sort symmetry transports the semantic universe bound. Neutral symmetry
   allows the inferred type to change because application, projection, and
   case result types depend on the left subject. *)

Section SymmetrySortCase.
  Context {cf : checker_flags} {Σ : global_env_ext}.

  (** The sort case of (O5), discharged: the repaired [cd_Sort] is symmetric
      at [Conv]. *)
  Lemma conv_whnf_tSort_sym {Γ s s' S} :
    Σ ;;; Γ ⊢ tSort s ≤D[Conv] tSort s' : tSort S ->
    Σ ;;; Γ ⊢ tSort s' ≤D[Conv] tSort s : tSort S.
  Proof using Type.
    intro h. depelim h.
    - (* cd_ne: its type must be neutral, and a sort is not *)
      exfalso. eapply whne_tSort_False; eassumption.
    - (* cd_ne_type: no neutral comparison has a sort on the left *)
      exfalso. eapply conv_ne_whnf_tSort; eassumption.
    - (* cd_ne_ind: its type is an applied inductive, not a sort *)
      exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
    - (* cd_PI *) now eapply cd_PI.
    - (* cd_eta_record *)
      exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
    - (* cd_Sort *)
      eapply cd_Sort; tea.
      + now symmetry.
      + (* [eq_sort s s'] gives [leq_sort (super s) (super s')], and the
           bound for [s'] then transports to [s]. *)
        etransitivity; [|eassumption].
        now apply compare_sort_super.
    - (* cd_Ind *)
      exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
    - (* cd_Construct *)
      exfalso. symmetry in H. now apply mkApps_tSort_inv in H as [_ [=]].
  Qed.

End SymmetrySortCase.

(* Context transport preserves stored bodies to keep variable reduction
   unchanged. Its decorated context relation moves typing premises; neutral
   type uniqueness supplies the type-independence consequence below. *)
Lemma ne_type_eq_implies_type_independence {cf : checker_flags} :
  (forall Σ : global_env_ext, wf Σ -> CumulTypingStatement Σ) ->
  @NeTypeEqStatement cf -> @ConvTypeIndependenceStatement cf.
Proof.
  intros gaps hne Σ Γ t u M A wfΣ wt hconv hA.
  destruct (cumulSpec0_typing_of_boundary Σ wfΣ (gaps Σ wfΣ) Γ Conv t u M hconv) as [htM _].
  destruct (hne Σ Γ t M A wfΣ wt htM hA) as [s hs].
  destruct (cumulSpec0_typing_of_boundary Σ wfΣ (gaps Σ wfΣ) Γ Conv M A (tSort s) hs)
    as [_ hAs].
  eapply cumul_Cumul; eassumption.
Qed.
