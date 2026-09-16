(* Distributed under the terms of the MIT license. *)

(** * Structural properties of the algorithmic conversion of PCUICAlgoConv.v

    The statements are the ones left open in [PCUICAlgoConv.v]'s
    [OpenStatements] section, in the order the completeness proof will want
    them.  Each section below either proves the statement or records, at the
    exact rule where the induction breaks, what is missing. *)

From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICOnOne PCUICAstUtils PCUICEquality
     PCUICLiftSubst PCUICUnivSubst PCUICCases PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction PCUICClosedTyp
     PCUICWfUniverses PCUICCumulTyping PCUICSigmaCalculus.
(** [PCUICNormal] first: both it and [PCUICNormalLegacy] define [whnf],
    [whne] and [whred1], and this file is about the LEGACY ones. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal.
From MetaRocq.PCUIC Require Import PCUICNormalLegacy PCUICAlgoConv.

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

  (** The mutual statement.  At the two neutral layers [pb] is inert (design
      note, section 5), so no side condition is needed there at all. *)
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
      (fun Γ pb t u A _ => forall pb', pb_le pb pb' -> @conv_check cf typing Σ Γ pb' t u A)
      (fun Γ pb t u A _ => forall pb', pb_le pb pb' -> @conv_whnf cf typing Σ Γ pb' t u A)
      (fun Γ pb t u A _ => forall pb', @conv_ne cf typing Σ Γ pb' t u A)
      (fun Γ pb t u A _ => forall pb', @conv_ne_whnf cf typing Σ Γ pb' t u A));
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

(** (O6) at the statement type of [PCUICAlgoConv.ConvImpliesCumulStatement]. *)
Lemma conv_implies_cumul {cf} : @ConvImpliesCumulStatement cf.
Proof. intros Σ Γ t u A. apply conv_check_conv_cumul. Qed.

(* ========================================================================== *)
(** * (O13)  Absorbing a reduction prefix into a [conv_check] derivation      *)
(*                                                                            *)
(*  Proved, CONDITIONALLY ON (O2).  The residual is exactly one thing and it   *)
(*  is not subject reduction: [cc_red] reduces the type [A] to a whnf [B] and  *)
(*  runs the two term reductions at the index [B], while the prefix to be      *)
(*  absorbed is indexed at [A].  Re-indexing a [red_typed] from [A] to [B] is  *)
(*  [type_Cumul] at each of its typing witnesses, whose conversion premise is  *)
(*  [Σ ;;; Γ ⊢ A ≤s[Conv] B : tSort s].  That is (O2) iterated along the      *)
(*  type reduction, and nothing else: the typing of [B] at [tSort s] and the   *)
(*  typing of every intermediate term are already carried by the two           *)
(*  [red_typed] sequences.  Subject reduction is neither sufficient nor needed *)
(*  here, since what has to move is the TYPE of a fixed term, not the term.    *)
(* ========================================================================== *)

Section RedAbsorption.
  Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

  (** Re-indexing a typed reduction sequence along a retyping function. *)
  Lemma red_typed_retype {Γ A B t u} :
    (forall w, Σ ;;; Γ |- w : A -> Σ ;;; Γ |- w : B) ->
    red_typed typing Σ Γ A t u -> red_typed typing Σ Γ B t u.
  Proof using Type.
    intros f h. induction h as [t ht|t v u ht r _ ih].
    - constructor. now apply f.
    - econstructor; [now apply f|eassumption|exact ih].
  Qed.

  (** (O2) iterated: a typed reduction sequence at a sort is a declarative
      cumulativity.  [cumul_Trans]'s [is_closed_context] side condition comes
      from the typing witness the sequence carries at each step. *)
  Lemma red_typed_cumulSpec0_at (hO2 : Whred1CumulSpecAtStatement Σ) {Γ s A B} :
    red_typed typing Σ Γ (tSort s) A B ->
    Σ ;;; Γ ⊢ A ≤S[Conv] B : tSort s.
  Proof using wfΣ.
    induction 1 as [t ht|t v u ht r _ ih].
    - now apply cumul_Refl.
    - eapply cumul_Trans; [|  |exact ih].
      + exact (wf_local_closed_context (typing_wf_local ht)).
      + eapply cumul_Sym, cumul_Sym. exact (hO2 Γ t v (tSort s) ht r).
  Qed.

  Lemma red_typed_cumulSpec0 (hO2 : @Whred1CumulSpecStatement cf) {Γ s A B} :
    red_typed typing Σ Γ (tSort s) A B ->
    Σ ;;; Γ ⊢ A ≤S[Conv] B : tSort s.
  Proof using wfΣ. exact (red_typed_cumulSpec0_at (hO2 Σ wfΣ)). Qed.

  (** The same at [Conv], which is what a retyping run BACKWARDS along the
      reduction consumes through [cumul_Sym]. *)
  Lemma red_typed_cumulSpec0_conv (hO2 : Whred1CumulSpecAtStatement Σ) {Γ s A B} :
    red_typed typing Σ Γ (tSort s) A B ->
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
    red_typed typing Σ Γ (tSort s) A B ->
    forall w, Σ ;;; Γ |- w : A -> Σ ;;; Γ |- w : B.
  Proof using wfΣ.
    intros r w hw.
    eapply type_Cumul; [exact hw| |].
    - exact (red_typed_target _ _ _ _ _ _ r).
    - exact (red_typed_cumulSpec0_at hO2 r).
  Qed.

  Lemma retype_along_red (hO2 : @Whred1CumulSpecStatement cf) {Γ s A B} :
    red_typed typing Σ Γ (tSort s) A B ->
    forall w, Σ ;;; Γ |- w : A -> Σ ;;; Γ |- w : B.
  Proof using wfΣ. exact (retype_along_red_at (hO2 Σ wfΣ)). Qed.

  (** ** Typing read off the judgements

    The left subject of a comparison is typed at the type the comparison
    carries or infers.  They live here rather than in
    Conversion/PCUICAlgoConvEta.v because Conversion/PCUICAlgoConvSound.v needs
    them too, at [cn_Proj], and that file is upstream of the eta one.  They are
    stated at the AT-form of (O2), which is all their proofs use and which a
    file that has proved (O2) for its own environment can supply. *)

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

  (** The left subject of a NEUTRAL comparison is typed at the type the
      comparison infers.  This is what (O14) has to be applied to.  The seven
      rules of [conv_ne] each carry exactly the premises of the matching rule
      of [typing], which is what makes the induction go through with nothing
      new: [cn_App], [cn_Case] and [cn_Proj] read their head's typing off the
      [~W] premise, and the [red_typed] sequence inside that premise is what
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
      | hc : @conv_ne _ _ _ _ _ _ _ _ |- _ => exact (aux _ _ _ _ _ hc)
      end.
    - (* cn_Case *)
      depelim hc1.
      eapply type_Case; [exact hdecl|exact hret| |exact hside|exact hbrty].
      eapply (retype_along_red_at hO2); [eassumption|].
      match goal with
      | hc : @conv_ne _ _ _ _ _ _ _ _ |- _ => exact (aux _ _ _ _ _ hc)
      end.
    - (* cn_Proj *)
      depelim hc.
      eapply type_Proj; [exact hdecl| |exact hlen|exact hsp].
      eapply (retype_along_red_at hO2); [eassumption|].
      match goal with
      | hc : @conv_ne _ _ _ _ _ _ _ _ |- _ => exact (aux _ _ _ _ _ hc)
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

  (** ** A [red_typed] sequence to a weak head normal form is unique

    This is what the strategy was for, and it is what [cd_ne] of (O4) needs.
    [red_typed] forgets its typing witnesses onto a [whred] sequence, and
    [whnf_unique] (Conversion/PCUICNormalLegacy.v) then pins the endpoint. *)

Lemma red_typed_whred {Γ A t u} : red_typed typing Σ Γ A t u -> whred (Σ := Σ) Γ t u.
Proof using Type.
  induction 1 as [t _|t v u _ r _ ih]; [constructor|].
  now econstructor.
Qed.

Lemma red_typed_whnf_unique {Γ A B t u v} :
  IrrelevantCaseTestConsistent Σ ->
  red_typed typing Σ Γ A t u -> whnf Σ Γ u ->
  red_typed typing Σ Γ B t v -> whnf Σ Γ v ->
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
  ∑ B, (∑ s, red_typed typing Σ Γ (tSort s) A B) × whnf Σ Γ B
       × (forall C, (∑ s, red_typed typing Σ Γ (tSort s) A C) -> whnf Σ Γ C -> C = B).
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
    red_typed typing Σ Γ A t v ->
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
    red_typed typing Σ Γ A u v ->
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

(** A weak head normal form is the endpoint of its own [red_typed] sequence.
    [red_typed_tSort] and [red_typed_tProd] above are this at two particular
    normal forms.

    It sits here, rather than in one of the files that use it, because BOTH
    Conversion/PCUICAlgoConvComplete.v and Conversion/PCUICAlgoConvEta.v need
    it and neither may require the other: Eta proves the [hProdNe] that
    Complete consumes, so the [Require] edge runs from Complete to Eta. *)
Lemma red_typed_at_whnf {cf : checker_flags} {Σ : global_env_ext}
  {wfΣ : wf Σ}
  {hTest : IrrelevantCaseTestConsistent Σ} {Γ A t v} :
  whnf Σ Γ t -> red_typed typing Σ Γ A t v -> v = t.
Proof.
  intros wt r. depelim r; [reflexivity|].
  exfalso. exact (whnf_whred1 (hTest := hTest) wt w).
Qed.

(** The syntactic identity eta expansion turns on: applying a term lifted over
    one binder to [tRel 0] undoes the lift.  [subst_rel0_lift_id] of
    PCUICSpine.v is the same statement, but that file is not in this build;
    the proof here is the sigma calculus lemma [subst_reli_lift_id] of
    PCUICSigmaCalculus.v at [i = n = 0], followed by [lift0_id].

    Here for the same reason as [red_typed_at_whnf] just above:
    Conversion/PCUICAlgoConvEta.v needs it and comes before
    Conversion/PCUICAlgoConvComplete.v. *)
Lemma subst_rel0_lift_id (M : term) : (lift 1 1 M) {0 := tRel 0} = M.
Proof.
  unfold subst1.
  change 1 with (S 0) at 2.
  rewrite (subst_reli_lift_id 0 0 M (le_n 0)).
  apply lift0_id.
Qed.


(** The binder judgement of a well typed product, in the shape [cd_eta_fun]
    asks for.  The same three line induction as [inversion_Prod_codom] of
    PCUICValidity.v, at the OTHER premise of [type_Prod]: only [type_Prod] and
    [type_Cumul] can conclude at a product subject.

    OUTSIDE any section on purpose.  [induction] on a typing derivation
    generalises [Σ], and a section hypothesis that mentions [Σ] would be
    dragged into the proof term by the tactic.

    Here rather than in Conversion/PCUICAlgoConvComplete.v for the same reason
    as the two lemmas above: Conversion/PCUICAlgoConvEta.v needs it and comes
    before that file. *)
Lemma inversion_Prod_binder {cf : checker_flags} {Σ : global_env_ext} {Γ x T}
  (H : Σ ;;; Γ |- x : T) :
  forall na A0 B0, x = tProd na A0 B0 -> lift_typing typing Σ Γ (j_vass na A0).
Proof.
  induction H; intros nax Ax Bx hprodeq; try discriminate.
  - noconf hprodeq. eapply lift_sorting_forget_univ. eassumption.
  - now eapply IHtyping1.
Qed.

(** (O13) at the statement type of [PCUICAlgoConv.ConvCheckRedLStatement],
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

Derive Signature for red_typed.
Derive Signature for conv_check.
Derive Signature for conv_whnf.
Derive Signature for conv_ne.
Derive Signature for conv_ne_whnf.

Section Inversions.
  Context {cf : checker_flags} {Σ : global_env_ext}.

  (** Sorts are weak head normal and do not step; [whred1_tSort] is
      Conversion/PCUICNormalLegacy.v's, and replaces the ad hoc [red1] argument that
      stood here before the strategy existed. *)
  Lemma red_typed_tSort {Γ T s t} : red_typed typing Σ Γ T (tSort s) t -> t = tSort s.
  Proof using Type.
    intro h; depelim h; [reflexivity|].
    exfalso. eapply whred1_tSort; eassumption.
  Qed.

  (** No neutral comparison has a sort on the left: [conv_ne] has no rule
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
    red_typed typing Σ Γ T (tProd na A B) t -> t = tProd na A B.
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
    ∑ u', (red_typed typing Σ Γ (tSort S) u u') × whnf Σ Γ u'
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
      bare [tInd], which matches no rule of [conv_ne]. *)
  Lemma conv_ne_mkApps_tInd {Γ pb i univ args u T} :
    Σ ;;; Γ ⊢ mkApps (tInd i univ) args ~N[pb] u ▹ T -> False.
  Proof using Type.
    revert pb u T. induction args using rev_ind; intros pb u T h.
    - cbn in h. depelim h.
    - rewrite mkApps_app in h. cbn in h. depelim h.
      match goal with
      | c : @conv_ne_whnf _ _ _ _ _ _ _ _ |- _ => depelim c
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

  (* ---------------------------------------------------------------------- *)
  (** ** A weak head normal form convertible to a neutral type is neutral     *)
  (*                                                                          *)
  (*  This is what (O4) needs at [cd_ne], and with [cd_ne] in its [ne-ins]     *)
  (*  shape it is all it needs: to move the conclusion of [cd_ne] from [A] to  *)
  (*  a convertible [C] one re-types both sides at [C], which is [type_Cumul]  *)
  (*  over (O3), and exhibits [whne Σ Γ C], which is this lemma.  The inferred *)
  (*  type of the comparison is untouched, because [ne-ins] does not relate it *)
  (*  to the conclusion type at all.  What [cd_ne] asks of (O3) in exchange is *)
  (*  principality of the inferred type of a neutral, which is (O14).          *)
  (* ---------------------------------------------------------------------- *)

  (** [conv_ne] PRESERVES neutrality.  Not "relates neutrals": [cn_Fix]
      compares two bare fixpoints, which are neutral, but [cn_CoFix] compares
      two cofixpoints, which are values, so the right statement is the
      implication and the cofixpoint case is discharged by the hypothesis
      being impossible.

      This is what O4 needs at [cd_ne], and it is what the two [whne] premises
      of [cn_App] were added for. *)
  (** [whne_tCase] now records a typing of the scrutinee, as
      [PCUICNormal.dn_whne_case] does, so the RIGHT scrutinee has to be typed
      here; [cn_Case]'s mirrored premise [c' ~W c] infers a type for it, and
      turning that into a typing is [conv_ne_whnf_subject_typed], which is
      where (O2) enters.  Nothing else in this proof needs it. *)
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
        hcl : @conv_ne_whnf _ _ _ _ _ ?y _ _,
        hcr : @conv_ne_whnf _ _ _ _ _ _ ?y _
        |- whne _ _ (tCase _ _ ?y _) =>
          eapply whne_tCase;
          [exact (conv_ne_whnf_subject_typed (wfΣ := wfΣ) hO2 hcl)
          |exact hr
          |depelim hcr;
           eapply aux; [eassumption|now eapply (whne_tCase_inv hr)]]
      end.
    - (* cn_Proj *)
      match goal with
      | hc : @conv_ne_whnf _ _ _ _ _ _ _ _ |- _ => depelim hc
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
    ∑ C', (red_typed typing Σ Γ (tSort S) C C') × whnf Σ Γ C'
          × ((C' = A) + whne Σ Γ C' + is_irrelevant typing Σ Γ (tSort S)).
  Proof using Type.
    intros wfΣ hTest hn h. depelim h.
    apply red_typed_tSort in r as ->.
    assert (e : t' = A).
    { depelim r0; [reflexivity|].
      exfalso.
      match goal with hw : PCUICNormalLegacy.whred1 Σ _ _ _ |- _ =>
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

  (** Every [conv_check] derivation exhibits a weak head normal form of its
      type and of its left-hand term; this is just [cc_red] read off. *)
  Lemma conv_check_whnf_l {Γ pb t u A} :
    Σ ;;; Γ ⊢ t ≤A[pb] u : A ->
    ∑ s B t', ((red_typed typing Σ Γ (tSort s) A B) × whnf Σ Γ B ×
               (red_typed typing Σ Γ B t t') × whnf Σ Γ t').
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

(* ========================================================================== *)
(** * (O4)  Admissibility of type conversion: the ingredients                 *)
(*                                                                            *)
(*  (O4) itself is PROVED in Conversion/PCUICAlgoConvType.v, as                *)
(*  [algo_type_conversion].  What this file contributes are the inversion      *)
(*  lemmas that proof consumes, rule by rule.                                  *)
(*                                                                            *)
(*    - [cd_eta_fun]: a whnf convertible to [tProd na A B] must itself be a    *)
(*      product with convertible domain and codomain, i.e. INJECTIVITY OF Pi.  *)
(*      [conv_whnf_tProd_inv] and [conv_check_tProd_inv] below.  In the        *)
(*      declarative relation this is what logrel-mltt gets from the logical    *)
(*      relation (Definition/Typed/Consequences/Injectivity.agda); in the      *)
(*      ALGORITHMIC relation it is inversion, because that relation is syntax  *)
(*      directed.  That is the point of having one.                            *)
(*    - [cd_eta_record], [cd_Ind], [cd_Construct]: the same for applied        *)
(*      inductive types, [conv_whnf_mkApps_tInd_inv] below.                    *)
(*    - [cd_ne], [cd_ne_type]: the conclusion type has to move to a            *)
(*      convertible one.  In logrel-mltt's [ne-ins] shape that is re-typing    *)
(*      both sides by [type_Cumul] over (O3) and exhibiting neutrality of the  *)
(*      new type, which is [conv_whnf_neutral_type_inv] below; the inferred    *)
(*      type of the comparison is untouched.  What the rule asks of (O3) in    *)
(*      exchange is (O14), principality of the inferred type of a neutral.     *)
(*    - [cd_PI], [cd_Ind], [cd_Construct], [cd_eta_*]: their typing premises   *)
(*      have to be re-typed at the new type index by [type_Cumul], whose       *)
(*      conversion premise is DECLARATIVE, so (O3) is needed to turn the       *)
(*      algorithmic hypothesis [A ≤A[Conv] B] into a [cumulSpec0] one.        *)
(*                                                                            *)
(*  The sort case is [conv_whnf_tSort_conv] below, and it is also the          *)
(*  evidence that [cd_Sort]'s universe bound does what it was put there for:   *)
(*  written with the type index syntactically pinned to                        *)
(*  [tSort (Sort.super s')], that rule REFUTES (O4), since [compare_sort] is   *)
(*  a SEMANTIC comparison ([eq_sort] is                                        *)
(*  [forall v, satisfies v φ -> val v u = val v u']) and two sorts could       *)
(*  then be [Conv]-comparable at one type index and at no other.               *)
(*                                                                            *)
(*  Beyond these, [cd_eta_fun] needs (O12) to move its body premise from       *)
(*  [Γ ,, vass na A] to [Γ ,, vass na' A'].                                    *)
(* ========================================================================== *)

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

(* ========================================================================== *)
(** * (O5)  Symmetry: the sort case, and two shapes that do not work          *)
(*                                                                            *)
(*  (O5) proper is Conversion/PCUICAlgoConvSym.v.  Two shapes of the           *)
(*  statement are ruled out, and both are worth keeping on record.             *)
(*                                                                            *)
(*  (a) A [cd_Sort] whose type index is syntactically pinned forces the two    *)
(*      [Sort.super]s to be syntactically equal, so it has no symmetry at all. *)
(*      With the universe bound [compare_sort Σ Conv (Sort.super s') S] in    *)
(*      its place, symmetry at [Conv] recovers the bound for [s] from the      *)
(*      bound for [s'] by [leq_sort_super] and transitivity;                   *)
(*      [conv_whnf_tSort_sym] below is that argument, discharged.              *)
(*                                                                            *)
(*  (b) A same-type statement at the NEUTRAL layers is not even well formed:   *)
(*      [cn_App], [cn_Proj] and [cn_Case] infer a type mentioning the LEFT     *)
(*      hand side, [cn_App] concluding at [B {0 := a}].  So the existential    *)
(*      shape of [ConvNeSymStatement] is not a defect.  Its residual           *)
(*      comparison of the two inferred types is the ALGORITHMIC [≤A], which    *)
(*      commits it to exhibiting a weak head normal form of the type of a      *)
(*      variable even at [cn_Rel], where the two types coincide; why that is   *)
(*      paid rather than using the declarative [≤S], as logrel-mltt's [sym~↑]  *)
(*      does, is at (O5) in PCUICAlgoConv.v.                                   *)
(*                                                                            *)
(*  What (O5) needs beyond the sort case is the checking layer:                *)
(*  [cd_eta_fun] and [cd_eta_record] compare under a binder and at a           *)
(*  projection, and swapping their two sides needs the mirror typing premises  *)
(*  to be available on the other side, which for [cd_Prod] is what its second  *)
(*  [lift_typing] premise is there for.  [cd_ne] needs the neutral half,       *)
(*  hence the existential, hence (O4) to bring the two inferred types          *)
(*  together.  So (O5) is downstream of (O4) and not independently blocked.    *)
(* ========================================================================== *)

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

(* ========================================================================== *)
(** * (O12)  Stability under context conversion: what it costs                *)
(*                                                                            *)
(*  PROVED in Conversion/PCUICAlgoConvCtx.v.  Two of the three hypotheses      *)
(*  [ContextConversionStatement] carries are forced, and a third shape of the  *)
(*  neutral layers is RULED OUT.                                               *)
(*                                                                            *)
(*  1. The typing premises.  Every rule carries typing derivations, and        *)
(*     moving those to the second context is                                   *)
(*     [PCUICContextConversionTyp.context_cumulativity_typing], which takes    *)
(*     the DECORATED relation [cumul_ctx_pb] at [cumul_typed], i.e. a          *)
(*     [cumulSpec0] conversion plus a typing of the right-hand side.  A        *)
(*     relation carrying only [conv_check] derivations is not strong enough to *)
(*     feed it; turning a [conv_check] into a [cumulSpec0] is (O3).            *)
(*                                                                            *)
(*  2. The reduction premises.  [cc_red] and [cnw_red] carry [red_typed]       *)
(*     sequences, and weak head reduction is context sensitive through         *)
(*     [wh_rel], which unfolds the BODY stored at a variable.  Under a context *)
(*     relation whose [vdef] declarations have merely convertible bodies, a    *)
(*     step at one context is not a step at the other, and realigning the two  *)
(*     sequences is confluence.  So the relation must preserve [decl_body] on  *)
(*     the nose, which is [ctx_bodies_eq].  That costs the intended client     *)
(*     nothing: symmetry at [cd_Prod] extends by a [vass].                     *)
(*                                                                            *)
(*  3. Reading [cn_Rel]'s inferred type off the context, as                    *)
(*     [lift0 (S n) decl.(decl_type)], is RULED OUT.  The inferred type would  *)
(*     then move with the context, and [conv_ne] has no rule that converts an  *)
(*     inferred type, so the neutral half could only be stated existentially,  *)
(*     exactly as (O5) is, and [cn_App] would again need a whnf convertible    *)
(*     to [tProd na A B] to be a product, i.e. injectivity of Pi.  The rule    *)
(*     takes a typing premise instead, as logrel-mltt's [var-refl] does, and   *)
(*     a typing premise is closed under conversion of its type by              *)
(*     [type_Cumul], so the [cn_Rel] case closes by                            *)
(*     [context_cumulativity_typing] alone; [conv_ne_tRel_inv] above is that   *)
(*     premise read back off the rule.  What the choice costs is (O14).        *)
(* ========================================================================== *)

(* ========================================================================== *)
(** * (O14) from the neutral type uniqueness principle                        *)
(*                                                                            *)
(*  [cn_Rel] takes its inferred type from a typing premise rather than off     *)
(*  the context, and the price of that choice is the obligation below.  It is  *)
(*  the same obligation logrel-mltt pays: its [ne-ins] case of soundness       *)
(*  converts the type of the neutral comparison to the type of the conclusion  *)
(*  by [neTypeEq], a lemma about TYPING rather than about the algorithmic      *)
(*  conversion.  The reasons for the choice are at (O14) in PCUICAlgoConv.v.   *)
(* ========================================================================== *)

(*  The [cumul_typing_gaps] hypothesis is what [PCUICCumulTyping.v] makes      *)
(*  explicit: [cumulSpec0_typing] holds for a well-formed environment modulo   *)
(*  the obligations that branch cannot discharge, and the statement being      *)
(*  proved here quantifies over every environment, so the hypothesis does too. *)
Lemma ne_type_eq_implies_type_independence {cf : checker_flags} :
  (forall Σ : global_env_ext, wf Σ -> cumul_typing_gaps Σ) ->
  @NeTypeEqStatement cf -> @ConvTypeIndependenceStatement cf.
Proof.
  intros gaps hne Σ Γ t u M A wfΣ wt hconv hA.
  destruct (cumulSpec0_typing Σ wfΣ (gaps Σ wfΣ) Γ Conv t u M hconv) as [htM _].
  destruct (hne Σ Γ t M A wfΣ wt htM hA) as [s hs].
  destruct (cumulSpec0_typing Σ wfΣ (gaps Σ wfΣ) Γ Conv M A (tSort s) hs)
    as [_ hAs].
  eapply cumul_Cumul; eassumption.
Qed.
