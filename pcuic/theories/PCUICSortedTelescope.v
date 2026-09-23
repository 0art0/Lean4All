(* Distributed under the terms of the MIT license. *)
(** Applying one argument to a rigid telescope that is convertible to a
    product, with every conversion SORTED.

    This is PCUICIndSpine.telescope_chain_app_sorted rephrased on
    PCUICBoundedEndpoint.sconv instead of on [typed_cumul_path], and proved
    from the sorted Property 1 of PCUICSortedInjectivity.v rather than from
    the decorated product injectivity that the algorithmic layer supplies.

    Why the change of vehicle. A [typed_cumul_path] decorates TARGETS only, so
    composing two of its edges at different sorts needs a sorting of the
    shared node at the second edge's sort, and that is endpoint typing. The
    walk over a constructor application composes such steps at every
    argument, which is why the path form of this statement could only be
    proved from the legacy algorithmic premises, and why the endpoint-typing
    residues that rest on it stayed open. A sorted conversion carries both of
    its endpoints, so composition costs only [SortCoherence] and injectivity's
    output is immediately usable.

    Two places would otherwise still want endpoint typing, and neither does
    here:

    - moving the argument from the application's domain to the TELESCOPE's
      domain, which is [typing_along_sconv] on the domain comparison that
      sorted injectivity returns;
    - sorting the result, which is the codomain comparison's own endpoint
      typings with the argument substituted, rather than a sorting recovered
      from a path afterwards.

    The definition branch is unchanged in substance: a let in the telescope is
    a zeta step, whose two ends are the [tLetIn] itself, typed by
    [type_LetIn_sort], and its reduct, typed by [substitution_let]. Both at
    the BODY's sort, not at the caller's, which is why the sort is generalized
    along with the telescope. *)

From Stdlib Require Import ssreflect ssrbool.
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICEquality PCUICSigmaCalculus
  PCUICContextSubst PCUICSubslet PCUICSubstitution PCUICClosed
  PCUICValidity PCUICValidityCase PCUICWfUniverses PCUICClosedTyp
  PCUICSortRelevance PCUICTypeJoin PCUICIndSpine PCUICInduction
  PCUICInjectivity PCUICBoundedEndpoint PCUICSortedInjectivity
  PCUICTelescopeChain.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

(** The statement, with [sconv] where the path form has [typed_cumul_path].
    As there, the telescope's own sorting is a premise, every caller having it
    as the declared type the arguments are applied to, and the result's
    sorting is part of the conclusion's [sconv], so a caller applying several
    arguments in a row can feed its own result back in. *)
Definition telescope_app_sconv {cf} (Σ : global_env_ext) : Type :=
  forall Γ Δ C na A B s0 s a,
    (rigid_concl C + (context_assumptions Δ <> 0)) ->
    Σ ;;; Γ |- it_mkProd_or_LetIn Δ C : tSort s0 ->
    sconv Σ Γ (it_mkProd_or_LetIn Δ C) (tProd na A B) s0 ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    ∑ T1 s1,
      arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ C) [a] T1
      × sconv Σ Γ T1 (B {0 := a}) s1.

Section SortedTelescope.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hSorts : SortCoherence Σ) (hInj : SortedTypeCtorInjStatement Σ).

(** A rigid conclusion is not convertible to a product. Both shapes of
    [rigid_concl] are a no-confusion case of sorted Property 1, and the two
    typings it needs are the [sconv]'s own. *)
Lemma rigid_not_prod_sconv {Γ C na A B s} :
  rigid_concl C -> Σ ;;; Γ |- tProd na A B : tSort s ->
  forall s0, sconv Σ Γ C (tProd na A B) s0 -> False.
Proof using hInj.
  intros rc hprod s0 hsc.
  destruct rc as [[ps ->]|[ind [u [l ->]]]].
  - exact (sno_conf_sort_prod hInj (sconv_left hsc) hprod (sconv_conv hsc)).
  - exact (sno_conf_ind_prod hInj (sconv_left hsc) hprod (sconv_conv hsc)).
Qed.

Theorem telescope_app_sconv_of : telescope_app_sconv Σ.
Proof using wfΣ hSorts hInj.
  intros Γ Δ C na A B s0 s a rc hX0 hsc hprod ha.
  (* the sort is generalized with the telescope: the definition branch hands
     the induction hypothesis the zeta reduct at the BODY's sort *)
  revert s0 C rc hX0 hsc.
  induction Δ using PCUICInduction.ctx_length_rev_ind; intros s0 C rc hX0 hsc.
  - (* the empty telescope has no assumptions, so the conclusion is rigid *)
    exfalso. destruct rc as [rc|hass].
    2:{ cbn in hass. exact (hass eq_refl). }
    exact (rigid_not_prod_sconv rc hprod s0 hsc).
  - rename Γ0 into Δ0. rename X into IH.
    rw it_mkProd_or_LetIn_app /= /mkProd_or_LetIn /= in hX0, hsc |- *.
    destruct d as [na0 [b0|] A0]; cbn in hX0, hsc |- *.
    + (* a DEFINITION: one zeta step, sorted at the body's sort *)
      pose proof (hj := inversion_LetIn_decl hX0).
      destruct (letin_sort_inv_of (wfΣ := wfΣ) Γ na0 b0 A0
                  (it_mkProd_or_LetIn Δ0 C) s0 hX0) as [sB hB].
      assert (wfext : wf_local Σ (Γ ,, vdef na0 b0 A0))
        by exact (typing_wf_local hB).
      assert (hsB : Σ ;;; Γ ,, vdef na0 b0 A0 |- tSort sB : tSort (Sort.super sB))
        by (apply type_Sort; [exact wfext|eapply typing_wf_sort; [exact wfΣ|exact hB]]).
      pose proof (hz := cumul_zeta typing Σ Γ Conv na0 A0
                          (it_mkProd_or_LetIn Δ0 C) b0 (tSort sB)
                          (Sort.super sB) hj hB hsB).
      cbn in hz.
      (* the zeta step, both of whose ends are typed at [sB] *)
      assert (hstep : sconv Σ Γ ((it_mkProd_or_LetIn Δ0 C) {0 := b0})
                        (tLetIn na0 b0 A0 (it_mkProd_or_LetIn Δ0 C)) sB).
      { refine (substitution_let hB, (type_LetIn_sort hj hB, _)).
        exact (cumul_Sym typing Σ Γ Conv _ _ (tSort sB) hz). }
      pose proof (hsc' := sconv_trans hSorts hstep hsc).
      assert (hX0' : Σ ;;; Γ |- (it_mkProd_or_LetIn Δ0 C) {0 := b0} : tSort sB)
        by exact (substitution_let hB).
      rw /subst1 subst_it_mkProd_or_LetIn in hsc', hX0'.
      assert (rc' : rigid_concl (subst [b0] (#|Δ0| + 0) C)
                    + (context_assumptions (subst_context [b0] 0 Δ0) <> 0)).
      { destruct rc as [rcc|hass];
          [left; exact (rigid_concl_subst rcc)|right].
        rw context_assumptions_subst_context.
        rw context_assumptions_app in hass. cbn in hass. lia. }
      destruct (IH (subst_context [b0] 0 Δ0)
                  ltac:(now rw subst_context_length) sB _
                  rc' hX0' hsc') as [T1 [s1 [sp1 hsc1]]].
      exists T1, s1. split; [|exact hsc1].
      eapply arity_spine_def; [exact hj|exact hB|].
      rw /subst1 subst_it_mkProd_or_LetIn. exact sp1.
    + (* an ASSUMPTION: sorted product injectivity *)
      destruct (sinj_tProd hInj hX0 hprod (sconv_conv hsc))
        as (_ & [sdom hdom] & [scod hcod]).
      (* the argument moves to the telescope's domain along the domain
         comparison, which is sorted, so no endpoint typing is needed *)
      assert (haA0 : Σ ;;; Γ |- a : A0)
        by exact (typing_along_sconv (sconv_sym hdom) ha).
      assert (wfext : wf_local Σ (Γ ,, vass na0 A0))
        by exact (typing_wf_local (sconv_left hcod)).
      pose proof (hsub := subslet_ass_tip (na := na0) haA0).
      exists ((it_mkProd_or_LetIn Δ0 C) {0 := a}), scod. split.
      * eapply arity_spine_ass; [exact hX0|exact haA0|constructor].
      * (* the codomain comparison, substituted: a sort is closed, so the
           index is unchanged, and the two endpoint typings substitute too *)
        refine (substitution0 (sconv_left hcod) haA0,
                (substitution0 (sconv_right hcod) haA0, _)).
        exact (substitution_cumulSpec0_0 (Γ' := [vass na0 A0]) hsub wfext
                 (sconv_conv hcod)).
Qed.

(** The path form follows, so a caller still speaking [typed_cumul_path] can
    be fed from here as long as it hands in a sorted conversion. The converse
    direction is what endpoint typing is for. *)
Corollary telescope_chain_app_sorted_of_sconv :
  forall Γ Δ C na A B s0 s a,
    (rigid_concl C + (context_assumptions Δ <> 0)) ->
    Σ ;;; Γ |- it_mkProd_or_LetIn Δ C : tSort s0 ->
    sconv Σ Γ (it_mkProd_or_LetIn Δ C) (tProd na A B) s0 ->
    Σ ;;; Γ |- tProd na A B : tSort s ->
    Σ ;;; Γ |- a : A ->
    ∑ T1 s1,
      arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ C) [a] T1
      × typed_cumul_path Σ Γ T1 (B {0 := a})
      × (Σ ;;; Γ |- T1 : tSort s1).
Proof using wfΣ hSorts hInj.
  intros Γ Δ C na A B s0 s a rc hX0 hsc hprod ha.
  destruct (telescope_app_sconv_of Γ Δ C na A B s0 s a rc hX0 hsc hprod ha)
    as [T1 [s1 [sp hsc1]]].
  exists T1, s1.
  exact (sp, (typed_cumul_path_of_sconv hsc1, sconv_left hsc1)).
Qed.

End SortedTelescope.
