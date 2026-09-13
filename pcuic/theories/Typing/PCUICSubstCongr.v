(* Distributed under the terms of the MIT license. *)
(** * Typed conversion is a congruence for substitution

    (G4) of [PCUICCumulTyping.cumul_typing_gaps], [ConvSubst0Statement] of
    PCUICOpenStatementsCore.v: substituting two CONVERTIBLE terms into the
    same type gives convertible types.

    ** The proof is three rules, not an induction

    The obvious reading of (G4) is that it is the CONGRUENCE matching the
    STABILITY that Typing/PCUICInstTyp.v proves, and that it therefore wants
    its own induction over the typing derivation of the subject, one
    [cumulSpec0] congruence per typing rule, the way
    Typing/PCUICUnivInstanceCongr.v runs the universe instance congruence.
    That reading is wrong, and expensively so: sections 125 and 126 of
    TO_REVIEW.md record three designs for that induction, two of them refuted
    by [type_LetIn] and the third stopped at [type_Case].

    At ONE hole the congruence is a consequence of three rules the relation
    already has.  Write the substitution as a beta redex.  [cumul_beta] gives

        Γ ⊢ tApp (tLambda na A B) a ≤s[Conv] B{0 := a} : (tSort s){0 := a}

    at [a := u] and at [a := u'], the type index being [tSort s] on the nose
    since a sort has no variables to substitute; and [cumul_App], applied to
    [cumul_Refl] on the common head [tLambda na A B] and to the hypothesis
    [Γ ⊢ u ≤s[Conv] u' : A], relates the two redexes at that same [tSort s].
    Three [cumul_Trans] steps join them.  Nothing here is specific to the type
    being a sort: what is specific is that the hole is the LAST variable, so
    that the substitution IS a beta redex.

    ** The two typing premises

    [cumul_beta] mirrors [type_App] and so asks for its argument to be typed,
    once at [u] and once at [u'].  Hence the two premises [Σ ;;; Γ |- u : A]
    and [Σ ;;; Γ |- u' : A] that [ConvSubst0Statement] carries and that a
    reading of (G4) as a pure congruence would not have predicted.  They are
    free at both call sites, which are both inside an induction that has just
    produced them: [PCUICCumulTyping.cumulSpec0_typing] at case 9
    ([cumul_App], right) has them as the two halves of the argument's
    induction hypothesis, and [PCUICWhredSR.whred1_sr] at [wh_fix_arg] has the
    subject's typing and the induction hypothesis at the reduct.

    ** (G5) is here too

    [ConvSubstProjStatement] (G5) is the same congruence with the hole under
    the parameter spine rather than at the end.  It is not a corollary of (G4)
    as it stands, but it is one substitution later: [subst_app_simpl] peels
    the scrutinee off the front of the list and leaves (G4) at
    [subst (List.rev args) 1 pdecl.(proj_type)@[u]].  The second half of this
    file does that, and takes the one thing (G4) cannot supply itself, the
    typing of that term under the record binder, from
    [PCUICValidityProj.proj_type_under_record_binder].  The result rests on
    [IndParamsStatement] and nothing else. *)

From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTactics PCUICCases
  PCUICInduction PCUICLiftSubst PCUICUnivSubst PCUICEquality
  PCUICTyping PCUICReduction PCUICGlobalEnv PCUICClosed
  PCUICOnFreeVars PCUICGuardCondition PCUICSigmaCalculus
  PCUICCumulativitySpec PCUICCumulSize
  PCUICWeakeningEnv PCUICWeakeningEnvConv PCUICWeakeningEnvTyp
  PCUICClosedConv PCUICClosedTyp PCUICOnFreeVarsSpec
  PCUICWfUniverses PCUICValidity PCUICOpenStatementsCore
  PCUICSubslet PCUICSubstitution PCUICValidityProj PCUICProjTypeValid.

From Equations Require Import Equations.

Set Default Goal Selector "!".

Implicit Types (cf : checker_flags).

Section SubstCongr.

Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The congruence.  [B] is typed in the extended context, so the hole is the
    variable 0 and the substitution is a beta redex; [u] and [u'] are typed
    because [cumul_beta], mirroring [type_App], asks for it. *)
Lemma conv_subst0 {Γ} {na : aname} {A B s u u'} :
  Σ ;;; Γ ,, vass na A |- B : tSort s ->
  Σ ;;; Γ |- u : A ->
  Σ ;;; Γ |- u' : A ->
  @cumulSpec0 cf typing Σ Γ Conv u u' A ->
  @cumulSpec0 cf typing Σ Γ Conv (B {0 := u}) (B {0 := u'}) (tSort s).
Proof using wfΣ.
  intros hB hu hu' hc.
  pose proof (wfext := typing_wf_local hB).
  destruct (All_local_env_tip wfext) as [wfΓ hj].
  assert (hws : wf_sort Σ s) by exact (typing_wf_sort wfΣ hB).
  assert (hsort : Σ ;;; Γ ,, vass na A |- tSort s : tSort (Sort.super s))
    by (apply type_Sort; [exact wfext|exact hws]).
  (* the two beta steps, at [u] and at [u'] *)
  assert (hbeta : forall a, Σ ;;; Γ |- a : A ->
            @cumulSpec0 cf typing Σ Γ Conv
              (tApp (tLambda na A B) a) (B {0 := a}) (tSort s)).
  { intros a ha.
    exact (cumul_beta typing Σ Γ Conv na A B a (tSort s) (Sort.super s)
             hj hB hsort ha). }
  (* the congruence step, on a common head *)
  pose proof (hj0 := hj).
  destruct hj as (_ & sA & hA & _ & rA). cbn in hA, rA.
  assert (hlam : Σ ;;; Γ |- tLambda na A B : tProd na A (tSort s))
    by (eapply type_Lambda; [exact hj0|exact hB]).
  assert (hjs : lift_typing1 (typing Σ) Γ (j_vass_s na A sA))
    by (split; [exact tt
               |exists sA; split; [exact hA|split; [reflexivity|exact rA]]]).
  assert (hprod : Σ ;;; Γ |- tProd na A (tSort s)
                    : tSort (Sort.sort_of_product sA (Sort.super s)))
    by (eapply type_Prod; [exact hjs|exact hsort]).
  assert (happ : @cumulSpec0 cf typing Σ Γ Conv
                   (tApp (tLambda na A B) u) (tApp (tLambda na A B) u')
                   (tSort s)).
  { exact (cumul_App typing Σ Γ Conv _ _ u u' na A (tSort s) _ hprod
             (cumul_Refl typing Σ Γ Conv _ _ hlam) hc). }
  assert (hcl : is_closed_context Γ)
    by exact (wf_local_closed_context (Σ := Σ) wfΓ).
  eapply cumul_Trans; [exact hcl| |].
  - eapply cumul_Sym. exact (hbeta u hu).
  - eapply cumul_Trans; [exact hcl|exact happ|exact (hbeta u' hu')].
Qed.

End SubstCongr.

(** (G4), discharged: the named statement is a theorem, so no consumer has to
    assume it. *)
Lemma conv_subst0_statement {cf : checker_flags} (Σ : global_env_ext) :
  wf Σ -> ConvSubst0Statement Σ.
Proof.
  intros wfΣ Γ na A B s u u' hB hu hu' hc.
  exact (conv_subst0 (wfΣ := wfΣ) hB hu hu' hc).
Qed.

(* ========================================================================== *)
(** * (G5), the same congruence under the parameter spine                     *)
(* ========================================================================== *)

(** [ConvSubstProjStatement] substitutes [c :: List.rev args] against
    [c' :: List.rev args] into the projection's stored type, so the hole is
    under the parameter spine rather than at the end and (G4) does not apply
    to it as it stands.  It applies one step later.  [subst_app_simpl] peels
    the scrutinee off the front of the list:

      subst0 (a :: List.rev args) pty = (subst (List.rev args) 1 pty){0 := a}

    for either [a], so what is left is (G4) at
    [B := subst (List.rev args) 1 pty], the projection's type with the
    parameters in and the record value still to come.  Typing THAT in the
    context extended by the record binder is the one thing (G4) cannot supply
    itself, and it is already proved:
    [PCUICValidityProj.proj_type_under_record_binder], which is
    [validity_Proj] stopped one substitution short.  It rests on
    [ProjTypeStatement], PROVED as [PCUICProjTypeValid.projection_type_valid]
    and applied here, and on [IndParamsStatement], the parameter subslet,
    which is the hypothesis below and the same residue
    [PCUICValidityFull.validity_proj_of_ind_params] rests on.  So (G5) costs
    the development no NEW open statement.

    The statement returns its own sort rather than taking one.  The sort comes
    from [proj_type_under_record_binder] and is the same for both sides by
    construction, which is what a consumer's [type_Cumul] step wants; taking
    the sort of a given typing of the LEFT substituted type instead would ask
    for uniqueness of types to reconcile the two, which this branch does not
    have. *)
Theorem conv_subst_proj_of_ind_params {cf : checker_flags}
  {Σ : global_env_ext} {wfΣ : wf Σ} (h : @IndParamsStatement cf Σ) :
  ConvSubstProjStatement Σ.
Proof.
  intros Γ p mdecl idecl cdecl pdecl u args c c' isdecl hlen hc hc' hconv.
  destruct (@proj_type_under_record_binder cf Σ wfΣ
              (@projection_type_valid cf Σ wfΣ) h Γ p c u mdecl idecl cdecl
              pdecl args isdecl hc hlen) as [s0 hB].
  assert (e : forall a : term,
            subst0 (a :: List.rev args) pdecl.(proj_type)@[u]
            = (subst (List.rev args) 1 pdecl.(proj_type)@[u]) {0 := a})
    by (intro a; exact (subst_app_simpl [a] (List.rev args) 0
                          pdecl.(proj_type)@[u])).
  exists s0. rewrite (e c) (e c'). split; [|split].
  - exact (substitution0 (wfΣ := wfΣ) hB hc).
  - exact (substitution0 (wfΣ := wfΣ) hB hc').
  - exact (conv_subst0 (wfΣ := wfΣ) hB hc hc' hconv).
Qed.
