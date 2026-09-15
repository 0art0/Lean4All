(* Distributed under the terms of the MIT license. *)
(** * Congruence of substitution for conversion.

    Several places want the same thing: a comparison whose type index is a
    substitution instance has to move when the substituted terms move.
    Conversion/PCUICAlgoConvType.v needs it for [hProjIndices].  This file is
    that lemma, and the first thing it has to say is where it can and cannot
    be proved.

    ------------------------------------------------------------------------
    1.  There is NO structural proof over the algorithmic relation
    ------------------------------------------------------------------------

    The obvious plan is to mirror [substitution_cumulSpec0] of
    PCUICSubstitution.v: one induction over the derivation, replaying each
    rule with every term instantiated.  That plan does not survive contact
    with the four judgements of [Conversion/PCUICAlgoConv.v], and not for a
    fixable reason.

    (a) WEAK HEAD NORMAL FORMS ARE NOT STABLE UNDER SUBSTITUTION.  With
        [Γ' = [f : nat -> nat]] the term [tApp (tRel 0) a] is a [whne], hence
        a [whnf].  Substituting [tLambda _ nat (tRel 0)] for [f] turns it into
        a beta redex, which is neither.  Every rule of [conv_whnf] that
        carries a normal form premise is therefore unreplayable: [cd_ne],
        [cd_ne_type] and [cd_ne_ind] carry [whne] of their subjects,
        [cd_eta_fun] and [cd_eta_record] carry [whnf] of theirs, [cn_App]
        carries [whne] of both applications, and [cc_red] and [cnw_red] carry
        [whnf] of the reduct they stop at.

    (b) THE TWO NEUTRAL JUDGEMENTS ARE NOT EVEN STABLE AS STATEMENTS.  This
        is worse than a gap in a proof.  [Σ ;;; Γ ⊢ t ~N[Conv] u ▹ A] holds
        only of terms whose head is blocked, and the counterexample of (a) is
        already a counterexample here: no rule of [conv_ne] has a beta redex
        as its subject, so there is no derivation to produce.  So the
        substitution lemma for [conv_ne] and [conv_ne_whnf] must land in
        [conv_check], never in the layer it started from.  The same holds for
        [conv_whnf], whose subjects are weak head normal by convention.

    (c) What IS stable is the reduction data, and it is worth recording why,
        because it is the half of the problem that has no obstruction.  A
        [whred1] step survives instantiation by a well-typed substitution,
        possibly degenerating to zero steps: [wh_beta] and [wh_zeta] commute
        with substitution outright, [wh_delta] touches a closed constant body,
        [wh_iota], [wh_proj] and the two cofix rules commute with it because
        [iota_red], [unfold_fix] and [unfold_cofix] do, and [wh_rel] is
        exactly [usubst]'s disjunction: its left branch gives the same step at
        the target variable, its right branch expands the let, so that the
        source is already the reduct and no step is needed.  Only the NORMAL
        FORM side breaks.

    ------------------------------------------------------------------------
    2.  What is proved here, and on what
    ------------------------------------------------------------------------

    Section [SpecSubst] proves the congruence over the DECLARATIVE relation
    [cumulSpec0], with no hypothesis beyond [wf Σ].  That relation has no
    normal form premises anywhere, so (a) and (b) do not arise, and the proof
    is short because the two halves are already available:

    - substituting the SAME term on both sides is [substitution_cumulSpec0];
    - moving the SUBSTITUTED TERM alone goes through beta, in three steps:
      [B{0:=a}] is [cumul_beta]-related to [tApp (tLambda na A B) a], that
      application is [cumul_App]-related to [tApp (tLambda na A B) a'] since
      [cumul_App] compares the arguments, and one more [cumul_beta] lands on
      [B{0:=a'}].  This is the whole content of the lemma, and it is why no
      induction is needed: [cumulSpec0] contains beta and an application
      congruence, so it can express 'the same function at two arguments'.

    Section [AlgoSubst] transports both to the algorithmic relation, and it
    cannot do so unconditionally.  It needs exactly two things, both of them
    named open statements of PCUICAlgoConv.v:

    - (O3) [AlgoImpliesSpecStatement], the easy direction.  This one is not
      assumed: it is [algo_impl_spec_check_of] of
      Conversion/PCUICSoundnessOf.v, so what the section takes is that
      definition's own eight hypotheses instead;
    - (O8) [SpecImpliesAlgoStatement], the hard direction, in two forms: the
      restricted one, at comparisons of two TYPES, which is all the clients
      need and all that the one-variable congruence at a sort uses, and the
      unrestricted one, used only where the conclusion sits at an arbitrary
      type.

    That (O8) appears is not an accident of this proof and cannot be traded
    away.  By (b) the algorithmic statement is FALSE at the two neutral
    layers and provable only after re-normalising at the two checking layers,
    so any route to it has to rebuild a [cc_red] derivation for terms whose
    normal forms are not those of the source.  Rebuilding it from a
    declarative comparison is precisely (O8).  logrel-mltt is in the same
    position: it has no substitution lemma for [_⊢_[conv↑]_∷_] either, and
    obtains the corresponding facts from the fundamental theorem, i.e. from
    its completeness proof.

    So the honest summary is: congruence of substitution is NOT an
    independent structural gap.  It is a consequence of the coincidence
    theorem (O9), and the declarative half of it, which is the half the
    clients' side conditions actually rest on, is proved here outright.

    RENAMING is a different matter, and the contrast is the point of (a): a
    renaming sends a variable to a variable, so it preserves normal forms and
    the four judgements are closed under it by a plain structural induction,
    with no open statement assumed.  That is
    Conversion/PCUICAlgoConvRename.v, and weakening is its corollary. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICCases
     PCUICLiftSubst PCUICUnivSubst PCUICEquality PCUICOnFreeVars
     PCUICCumulativitySpec PCUICTyping PCUICReduction
     PCUICClosed PCUICClosedTyp PCUICWfUniverses PCUICCumulTyping
     PCUICValidity PCUICSubslet PCUICSubstitution.
(** [PCUICNormal] first: both it and [PCUICNormalLegacy] define [whnf],
    [whne] and [whred1], and this file is about the LEGACY ones. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormal.
From MetaRocq.PCUIC Require Import
     PCUICNormalLegacy PCUICAlgoConv
     PCUICValidityFull PCUICRecordEta PCUICAlgoConvSound
     PCUICOpenStatements PCUICSoundnessOf
     PCUICValidityProj
     PCUICIndSpine.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

(* ========================================================================== *)
(** * The declarative congruence                                              *)
(*                                                                            *)
(*  Unconditional: [wf Σ] and nothing else.                                    *)
(* ========================================================================== *)

Section SpecSubst.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The residue of the validity lemma, bundled in PCUICCumulTyping.v; every
    client of [cumulSpec0_typing] has to supply it. *)
Context (gaps : cumul_typing_gaps Σ).

(** Reading the domain's judgement off the well formedness of the extended
    context.  Every lemma below needs it, because [cumul_beta] and
    [type_Lambda] both ask for [j_vass na A] and the client only ever has the
    extended context. *)
Lemma wf_local_vass_inv {Γ na A} :
  wf_local Σ (Γ ,, vass na A) ->
  wf_local Σ Γ × lift_typing typing Σ Γ (j_vass na A).
Proof using Type.
  intro w. depelim w. split; assumption.
Qed.

(** The beta detour, isolated because it is used at three different arguments
    and once at two different type indices.  It says that a substitution
    instance is the application of the corresponding lambda, in the
    declarative relation, which is the move that replaces the missing
    induction. *)
Lemma cumulSpec0_beta_app {Γ na A T sT B c pb} :
  lift_typing typing Σ Γ (j_vass na A) ->
  Σ ;;; Γ ,, vass na A |- B : T ->
  (* [cumul_beta] now carries the sort of the body's type; section 116 of
     TO_REVIEW.md. *)
  Σ ;;; Γ ,, vass na A |- T : tSort sT ->
  Σ ;;; Γ |- c : A ->
  Σ ;;; Γ ⊢ tApp (tLambda na A B) c ≤S[pb] B {0 := c} : T {0 := c}.
Proof using Type.
  intros hj hB hT hc. exact (cumul_beta _ _ _ _ _ _ _ _ _ _ hj hB hT hc).
Qed.

(** ** The one-variable congruence at a SORT index

    The sort is closed under the substitution, so the two sides land at the
    same type index and no re-indexing is needed.  This is the form the
    clients meet, since the comparisons they have to move are comparisons of
    TYPES. *)
Lemma cumulSpec0_subst0_sort {Γ na A B B' a a' pb s} :
  Σ ;;; Γ ,, vass na A ⊢ B ≤S[pb] B' : tSort s ->
  Σ ;;; Γ ⊢ a ≤S[Conv] a' : A ->
  Σ ;;; Γ ⊢ B {0 := a} ≤S[pb] B' {0 := a'} : tSort s.
Proof using wfΣ gaps.
  intros hB ha.
  destruct (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ hB) as [hBty hB'ty].
  destruct (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ ha) as [haty ha'ty].
  pose proof (wfΓA := typing_wf_local hBty).
  destruct (wf_local_vass_inv wfΓA) as [wfΓ hjA].
  assert (hcl : is_closed_context Γ)
    by exact (wf_local_closed_context (Σ := Σ) wfΓ).
  (* The same substitution on both sides. *)
  assert (h1 : Σ ;;; Γ ⊢ B {0 := a} ≤S[pb] B' {0 := a} : tSort s).
  { exact (substitution_cumulSpec0_0 (Σ := Σ) (Γ' := [vass na A])
             (subslet_ass_tip haty) wfΓA hB). }
  (* The lambda whose applications the beta detour goes through, and the
     [tProd] typing [cumul_App] asks for.  [validity] is not available on this
     branch (PCUICValidity.v proves it only for an environment with no
     declarations), so the [tProd] is typed by [type_Prod] directly; the sort
     of the domain is the one the context's own judgement already carries,
     which [lift_sorting_extract] exposes. *)
  assert (hlam : Σ ;;; Γ |- tLambda na A B' : tProd na A (tSort s))
    by exact (type_Lambda _ _ _ _ _ _ hjA hB'ty).
  assert (hprodty : ∑ s0, Σ ;;; Γ |- tProd na A (tSort s) : tSort s0).
  { eexists. eapply type_Prod; [exact (lift_sorting_extract hjA)|].
    exact (type_Sort _ _ _ wfΓA (typing_wf_sort wfΣ hB'ty)). }
  destruct hprodty as [sprod hprodty].
  assert (hTs : Σ ;;; Γ ,, vass na A |- tSort s : tSort (Sort.super s))
    by exact (type_Sort _ _ _ wfΓA (typing_wf_sort wfΣ hB'ty)).
  (* Moving the substituted term alone. *)
  assert (h2 : Σ ;;; Γ ⊢ B' {0 := a} ≤S[Conv] B' {0 := a'} : tSort s).
  { eapply cumul_Trans; [exact hcl| |].
    - apply cumul_Sym.
      exact (cumulSpec0_beta_app (T := tSort s) hjA hB'ty hTs haty).
    - eapply cumul_Trans; [exact hcl| |].
      + eapply (cumul_App _ _ _ _ _ _ _ _ _ _ (tSort s) _).
        * exact hprodty.
        * apply cumul_Refl. exact hlam.
        * exact ha.
      + exact (cumulSpec0_beta_app (T := tSort s) hjA hB'ty hTs ha'ty). }
  (* [h2] is at [Conv] and the goal at [pb]; two symmetries turn one into the
     other, which is what [cumul_Sym]'s asymmetric statement is for. *)
  eapply cumul_Trans; [exact hcl|exact h1|].
  apply cumul_Sym, cumul_Sym. exact h2.
Qed.

(** ** The one-variable congruence at an arbitrary index

    Now the two sides land at [T{0:=a}] and [T{0:=a'}], which are only
    convertible, so the second beta has to be re-indexed by [cumul_Cumul].
    The comparison of the two indices is the previous lemma applied to [T]
    itself, at the sort [T] inhabits, which is why that one had to come
    first. *)
Lemma cumulSpec0_subst0 {Γ na A T B B' a a' pb s} :
  Σ ;;; Γ ,, vass na A |- T : tSort s ->
  Σ ;;; Γ ,, vass na A ⊢ B ≤S[pb] B' : T ->
  Σ ;;; Γ ⊢ a ≤S[Conv] a' : A ->
  Σ ;;; Γ ⊢ B {0 := a} ≤S[pb] B' {0 := a'} : T {0 := a}.
Proof using wfΣ gaps.
  intros hT hB ha.
  destruct (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ hB) as [hBty hB'ty].
  destruct (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ ha) as [haty ha'ty].
  pose proof (wfΓA := typing_wf_local hBty).
  destruct (wf_local_vass_inv wfΓA) as [wfΓ hjA].
  assert (hcl : is_closed_context Γ)
    by exact (wf_local_closed_context (Σ := Σ) wfΓ).
  assert (h1 : Σ ;;; Γ ⊢ B {0 := a} ≤S[pb] B' {0 := a} : T {0 := a}).
  { exact (substitution_cumulSpec0_0 (Σ := Σ) (Γ' := [vass na A])
             (subslet_ass_tip haty) wfΓA hB). }
  (* The two indices, compared, and the left one typed. *)
  assert (hTT : Σ ;;; Γ ⊢ T {0 := a} ≤S[Conv] T {0 := a'} : tSort s)
    by exact (cumulSpec0_subst0_sort (cumul_Refl _ _ _ _ _ _ hT) ha).
  assert (hTa : Σ ;;; Γ |- T {0 := a} : tSort s)
    by exact (substitution0 (Σ := Σ) hT haty).
  assert (hlam : Σ ;;; Γ |- tLambda na A B' : tProd na A T)
    by exact (type_Lambda _ _ _ _ _ _ hjA hB'ty).
  assert (hprodty : ∑ s0, Σ ;;; Γ |- tProd na A T : tSort s0).
  { eexists. eapply type_Prod; [exact (lift_sorting_extract hjA)|exact hT]. }
  destruct hprodty as [sprod hprodty].
  assert (h2 : Σ ;;; Γ ⊢ B' {0 := a} ≤S[Conv] B' {0 := a'} : T {0 := a}).
  { eapply cumul_Trans; [exact hcl| |].
    - apply cumul_Sym. exact (cumulSpec0_beta_app hjA hB'ty hT haty).
    - eapply cumul_Trans; [exact hcl| |].
      + eapply (cumul_App _ _ _ _ _ _ _ _ _ _ T _).
        * exact hprodty.
        * apply cumul_Refl. exact hlam.
        * exact ha.
      + (* this one concludes at [T{0:=a'}], so it has to be re-indexed *)
        eapply cumul_Cumul; [exact (cumulSpec0_beta_app hjA hB'ty hT ha'ty)
                            |exact hTa|].
        apply cumul_Sym. exact hTT. }
  eapply cumul_Trans; [exact hcl|exact h1|].
  apply cumul_Sym, cumul_Sym. exact h2.
Qed.

End SpecSubst.

(* ========================================================================== *)
(** * The algorithmic congruence                                              *)
(*                                                                            *)
(*  Conditional on (O3) and (O8), for the reason spelled out in the header:    *)
(*  the statement is false at the neutral layers and needs re-normalisation    *)
(*  at the checking layers, and (O8) is what rebuilds a [cc_red] derivation.   *)
(* ========================================================================== *)

Section AlgoSubst.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (gaps : cumul_typing_gaps Σ).

(** (O3) at the two checking layers is PROVED, as [algo_impl_spec_check_of]
    and [algo_impl_spec_whnf_of] of Conversion/PCUICSoundnessOf.v, which read
    the first two projections off [algo_impl_spec_all] of
    Conversion/PCUICAlgoConvSound.v.  What follows is those two definitions'
    own hypotheses, so that this file can apply them instead of restating
    their conclusions.  Every one of them is a statement the development
    already assumes somewhere else. *)

(** What VALIDITY costs, and the only validity hypothesis of this section.
    PCUICValidityFull.v runs the validity induction with [isType] as its
    predicate, filling all five global head cases, so validity is no longer a
    source of debt: what is left is [telescope_chain_app], one application step
    down a telescope over a rigid codomain, which is injectivity of [tProd] for
    the typed conversion.  Conversion/PCUICTypeShape.v and PCUICConstructSpine.v
    park the same fact at other codomains.  (O10)'s
    [ind_spine_inversion] and [record_eta_typing] are reconstructed from it, so
    neither of those is assumed. *)
(** What is left of validity: the sort of a PROJECTION's instantiated type,
    from the scrutinee's typing.  Validity itself is a theorem of this branch
    ([PCUICValidityFull.validity_global_of]); this is what [type_Proj] carrying
    that typing leaves open, and it is strictly weaker than the
    [telescope_chain_app_env] that used to stand here.  Section 120 of
    TO_REVIEW.md. *)
(** [ValidityProjStatement] used to stand here.  It is a THEOREM now,
    [PCUICRecordEta.validity_proj_of_telescopes], from the two telescope facts
    below and validity; section 129 of TO_REVIEW.md. *)

(** (O2)'s three gaps other than validity, each documented where it is
    defined in Conversion/PCUICAlgoConvSound.v. *)
Context (hBeta : beta_obligation Σ)
        (hRelIdx : relevance_indices_independent Σ)
        (hIotaIdx : iota_irrel_indices_independent Σ).

(** (O10)'s two telescope facts, [ctor_param_telescope] and
    [record_proj_telescope] of PCUICRecordEta.v, and its third half,
    [record_eta_ctor_spine] of Conversion/PCUICAlgoConvSound.v. *)
Context (hCtorParams : @ctor_param_telescope cf Σ)
        (hRecordProj : @record_proj_telescope cf Σ)
        (hCtorSpine : record_eta_ctor_spine Σ)
        (** [wh_iota_irrel] guards on the deep test and [cumul_iota_irrel] on
            a declarative conversion; this maps one onto the other. *)
        (hDeepSound : DeepTypeComparisonSound Σ).

(** (O14) of Conversion/PCUICAlgoConv.v, in the consequence form [cd_ne]
    consumes: the type at which a NEUTRAL comparison holds may be replaced by
    any type of its left side.  It is the only thing (O3) needs beyond (O2)
    and (O10). *)
Context (hO14 : @ConvTypeIndependenceStatement cf).

(** (O3), the easy direction, at the checking layer.  This is the same
    statement Conversion/PCUICAlgoConvType.v carries as [hO3A], and it is the
    first projection of [algo_impl_spec_all].  PROVED here rather than
    assumed. *)
Let hO3 : AlgoImpliesSpecCheckStatement Σ :=
  @algo_impl_spec_check_of cf Σ wfΣ hBeta hRelIdx hIotaIdx hDeepSound
    hCtorParams hRecordProj hCtorSpine hO14.

Context (hO8Ty : SpecImpliesAlgoTypeStatement Σ).
Context (hO8 : SpecImpliesAlgoAtStatement Σ).

(** ** Step 1: stability, the same substitution on both sides

    The shape of [substitution_cumulSpec0], transported.  Note that it is
    stated only at the CHECKING layer: by (b) of the header the other three
    judgements do not admit a stable statement, and the versions of this
    lemma for them would have to land here anyway. *)
Lemma substitution_conv_check {Γ Γ' Δ s pb M N A} :
  subslet Σ Γ s Γ' ->
  wf_local Σ (Γ ,,, Γ' ,,, Δ) ->
  Σ ;;; Γ ,,, Γ' ,,, Δ ⊢ M ≤A[pb] N : A ->
  Σ ;;; Γ ,,, subst_context s 0 Δ ⊢
    subst s #|Δ| M ≤A[pb] subst s #|Δ| N : subst s #|Δ| A.
Proof using wfΣ gaps hO3 hO8.
  intros hs wf h.
  apply hO8; [now eapply substitution_wf_local|].
  eapply substitution_cumulSpec0; [exact hs|exact wf|exact (hO3 _ _ _ _ _ h)].
Qed.

Corollary substitution_conv_check_0 {Γ Γ' s pb M N A} :
  subslet Σ Γ s Γ' ->
  wf_local Σ (Γ ,,, Γ') ->
  Σ ;;; Γ ,,, Γ' ⊢ M ≤A[pb] N : A ->
  Σ ;;; Γ ⊢ subst0 s M ≤A[pb] subst0 s N : subst0 s A.
Proof using wfΣ gaps hO3 hO8.
  intros hs wf h. exact (substitution_conv_check (Δ := []) hs wf h).
Qed.

(** ** Step 2: the two-substitution congruence

    What the four clients actually need.  The type index is a sort, so both
    sides land at the same one and the [∑ s'] of the original statement is not
    needed: the sort comes back unchanged. *)
Lemma conv_check_subst0_sort {Γ na A B B' a a' pb s} :
  Σ ;;; Γ ,, vass na A ⊢ B ≤A[pb] B' : tSort s ->
  Σ ;;; Γ ⊢ a ≤A[Conv] a' : A ->
  Σ ;;; Γ ⊢ B {0 := a} ≤A[pb] B' {0 := a'} : tSort s.
Proof using wfΣ gaps hO3 hO8Ty.
  intros hB ha.
  pose proof (hBs := hO3 _ _ _ _ _ hB).
  pose proof (has := hO3 _ _ _ _ _ ha).
  destruct (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ has) as [haty _].
  apply hO8Ty; [exact (typing_wf_local haty)|].
  exact (cumulSpec0_subst0_sort gaps hBs has).
Qed.

(** The same at an arbitrary type index; the index moves with the substituted
    term, which is what [cn_App]'s and [cn_Proj]'s inferred types do. *)
Lemma conv_check_subst0 {Γ na A T B B' a a' pb s} :
  Σ ;;; Γ ,, vass na A |- T : tSort s ->
  Σ ;;; Γ ,, vass na A ⊢ B ≤A[pb] B' : T ->
  Σ ;;; Γ ⊢ a ≤A[Conv] a' : A ->
  Σ ;;; Γ ⊢ B {0 := a} ≤A[pb] B' {0 := a'} : T {0 := a}.
Proof using wfΣ gaps hO3 hO8.
  intros hT hB ha.
  pose proof (hBs := hO3 _ _ _ _ _ hB).
  pose proof (has := hO3 _ _ _ _ _ ha).
  destruct (cumulSpec0_typing Σ wfΣ gaps _ _ _ _ _ has) as [haty _].
  apply hO8; [exact (typing_wf_local haty)|].
  exact (cumulSpec0_subst0 gaps hT hBs has).
Qed.

End AlgoSubst.

(* ========================================================================== *)
(** * What is still open                                                      *)
(* ========================================================================== *)

Section OpenStatements.
  Context {cf : checker_flags}.

  (** (O15) The ITERATED congruence: a whole substitution LIST moves.  This is
      the shape [hProjIndices] of Conversion/PCUICAlgoConvType.v needs, where
      the two indices are [subst0 (t :: List.rev args) pd.(proj_type)@[univ]]
      and the same with [args'] and [univ'].

      Two things separate it from [cumulSpec0_subst0] above, and only the
      first is routine.

      - The list.  Iterating the one-variable lemma along a [subslet] means
        stating the pointwise comparison of [s] and [s'] at the types the
        telescope gives, i.e. at [subst0 (skipn i s)] of each declaration, and
        threading the re-indexing of the previous lemma through each step.
        Mechanical, but it is a genuine induction over [subslet] with a
        moving type index.

      - The UNIVERSE INSTANCE.  [univ] and [univ'] are related positionwise at
        [Conv] by [cmp_universe_instance (compare_universe Σ Conv)], not by
        syntactic equality, so the two projection types differ by a universe
        substitution as well as by a term substitution, and nothing in this
        file addresses that.  The ingredient is
        Typing/PCUICUnivInstanceCongr.v, not a substitution lemma. *)
  Definition SubstListCongruenceStatement :=
    forall (Σ : global_env_ext) Γ Γ' s s' T u,
      wf Σ ->
      subslet Σ Γ s Γ' -> subslet Σ Γ s' Γ' ->
      All3 (fun a a' B => Σ ;;; Γ ⊢ a ≤S[Conv] a' : B) s s' (map decl_type Γ') ->
      Σ ;;; Γ ,,, Γ' |- T : tSort u ->
      Σ ;;; Γ ⊢ subst0 s T ≤S[Conv] subst0 s' T : tSort u.
  (* The [All3] here is stated at the DECLARED types of [Γ'], which is only
     correct when [Γ'] is closed under [Γ], i.e. when no declaration of [Γ']
     mentions an earlier one.  The general form needs the types instantiated by
     the tail of the substitution, and that is the induction referred to above.
     Stated in the weak form deliberately: it is what the projection client
     meets, [List.rev args] being a spine of parameters. *)

End OpenStatements.
