(* Distributed under the terms of the MIT license. *)
(** Inverting a constructor application AT AN ASSIGNED INDUCTIVE TYPE, inside
    the proof of endpoint typing.

    PCUICBoundedConstructSpine.v walks the typing derivation and returns the
    arguments as an [arity_spine] along the declared constructor type,
    together with a sorted conversion from the type that spine lands at to
    the assigned one. Two things are still missing before relevant iota can
    use it, and this file supplies them.

    The spine has consumed every argument. The rule's own length premise says
    so, and with the constructor telescope let-free, which is the standing
    [ctor_args_let_free] and [ind_telescope_let_free] restriction, the spine
    therefore lands exactly at the telescope's conclusion, substituted. That
    is [arity_spine_ass_concl]; without let-freeness the residue could be a
    block of definitions, the conclusion would be a [tLetIn], and injectivity
    would not apply to it, a [tLetIn] not being in weak-head normal form.

    The parameters and the indices agree with the assigned type's. That is
    sorted Property 1 at the inductive shape, which applies because both
    sides are now applications of the inductive, both are typed (the sorted
    conversion carries their sortings) and both are in weak-head normal form.
    What comes back is the universe instance comparison and the argument
    comparisons along the declared arity, which is what the case's branch
    context needs in order to be reached from the constructor's own
    parameters. *)

From Stdlib Require Import ssreflect ssrbool.
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICCumulSize PCUICEquality
  PCUICContextSubst PCUICSubslet PCUICSubstitution PCUICClosed
  PCUICSigmaCalculus PCUICValidity PCUICValidityCase PCUICValidityCtor
  PCUICWfUniverses PCUICClosedTyp PCUICSortRelevance PCUICTypeJoin
  PCUICCasePredicate
  PCUICIndSpine PCUICInduction PCUICInjectivity PCUICBoundedEndpoint
  PCUICSortedInjectivity
  PCUICSortedTelescope PCUICConstructSpine PCUICBoundedConstructSpine.
From MetaRocq.PCUIC.Conversion Require Import PCUICConvCheck PCUICWeakHead
  PCUICChainProdInj PCUICAlgoConvCompleteness.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

Section SpineConcl.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** A spine that consumes every assumption of a let-free telescope lands at
    the telescope's conclusion under the substitution the arguments form. *)
Lemma arity_spine_ass_concl {Γ} Δ {C args T0} :
  assumption_context Δ -> rigid_concl C ->
  #|args| = context_assumptions Δ ->
  arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ C) args T0 ->
  ∑ sub, context_subst Δ args sub × (T0 = subst0 sub C).
Proof using Type.
  revert C args T0.
  induction Δ using PCUICInduction.ctx_length_rev_ind; intros C args T0 hass rc hlen sp.
  - cbn in hlen. destruct args as [|a args]; [|discriminate hlen].
    cbn in sp.
    destruct (arity_spine_nonbinder sp
                (fun na a A B e => rigid_concl_not_tLetIn rc na a A B e)
                (fun na A B e => rigid_concl_not_tProd rc na A B e)) as [_ ->].
    exists []. split; [constructor|now rw subst_empty].
  - rename Γ0 into Δ. rename X into IH.
    rw it_mkProd_or_LetIn_app in sp.
    rw context_assumptions_app in hlen.
    destruct (assumption_context_app _ _ hass) as [hassΔ hassd].
    destruct d as [na [b|] ty]; cbn in sp, hlen |- *.
    + (* excluded: the telescope is let-free *)
      exfalso. inversion hassd.
    + destruct args as [|a args]; [cbn in hlen; lia|].
      cbn in hlen. depelim sp.
      rw /subst1 subst_it_mkProd_or_LetIn Nat.add_0_r in sp.
      destruct (IH (subst_context [a] 0 Δ) ltac:(now rw subst_context_length)
                  (subst [a] #|Δ| C) args T0
                  (assumption_context_subst_ctx _ _ _ hassΔ)
                  (rigid_concl_subst rc _ _)
                  ltac:(rw context_assumptions_subst_context; lia) sp)
        as (sub & hcs & ->).
      assert (hslen : #|sub| = #|Δ|).
      { pose proof (h := context_subst_length hcs).
        rw subst_context_length in h. lia. }
      exists (sub ++ [a]). split.
      * exact (context_subst_snoc_ass (na := na) (A := ty) hslen hcs).
      * rw subst_app_simpl hslen. reflexivity.
Qed.

End SpineConcl.

Section BoundedIota.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hSorts : SortCoherence Σ) (hInj : SortedTypeCtorInjStatement Σ).
Context (hIndLF : ind_telescope_let_free Σ) (hCtorLF : ctor_args_let_free Σ).

(** The constructor telescope is let-free, which is what the two standing
    declaration restrictions say once the instance and the [inds]
    substitution are pushed through. *)
Lemma ctor_telescope_assumption {ind k mdecl idecl cdecl u} :
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  assumption_context (ctor_telescope ind mdecl cdecl u).
Proof using hIndLF hCtorLF.
  intro declc.
  pose proof (hp := ind_params_let_free_of_telescope hIndLF _ _ _ (proj1 declc)).
  pose proof (hc := hCtorLF _ _ _ _ _ declc).
  unfold ctor_telescope.
  apply assumption_context_subst_ctx.
  apply assumption_context_subst_instance.
  exact (assumption_context_app_inv _ _ hc hp).
Qed.

(** The inversion this file exists for. The length premise is the iota rule's
    own, restated through [type_of_constructor_shape]'s count. *)
Theorem construct_at_ind_below {n} (gaps : GapsBelow Σ n)
    {Γ ind k u puinst args iargs mdecl idecl cdecl}
    (d : Σ ;;; Γ |- mkApps (tConstruct ind k u) args
                  : mkApps (tInd ind puinst) iargs) :
  typing_size' d < n ->
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  #|args| = (ind_npars mdecl + context_assumptions (cstr_args cdecl))%nat ->
  ∑ sub l s0,
    consistent_instance_ext Σ (ind_universes mdecl) u
    × context_subst (ctor_telescope ind mdecl cdecl u) args sub
    × subslet Σ Γ (List.rev args)
        (smash_context [] (ctor_telescope ind mdecl cdecl u))
    × cmp_universe_instance (compare_universe Σ Conv) u puinst
    × conv_spine (fun Δ0 t v A => cumulSpec0 typing Σ Δ0 Conv t v A) (typing Σ)
        Γ (idecl.(ind_type)@[u]) (map (subst0 sub) l) iargs (tSort s0)
    × (firstn (ind_npars mdecl) (map (subst0 sub) l)
       = firstn (ind_npars mdecl) args)
    × (skipn (ind_npars mdecl) (map (subst0 sub) l)
       = map (fun t => subst (sub ++ inds (inductive_mind ind) u
                                     (ind_bodies mdecl)) 0 (subst_instance u t))
             (cstr_indices cdecl)).
Proof using wfΣ hSorts hInj hIndLF hCtorLF.
  intros hn declc hargs.
  destruct (construct_spine_of_typing hSorts hInj gaps d hn)
    as (mdecl' & idecl' & cdecl' & T0 & sT0 & declc' & cu & sp & hsc).
  destruct (declared_constructor_uniq declc' declc) as [<- [<- <-]].
  destruct (type_of_constructor_shape (u := u) declc)
    as (Δ & l & heq & hcount & _ & hpars & hΔ & hidx).
  rw heq in sp.
  assert (hass : assumption_context Δ)
    by (rw hΔ; exact (ctor_telescope_assumption declc)).
  assert (hlen : #|args| = context_assumptions Δ) by (rw hcount; exact hargs).
  destruct (arity_spine_ass_concl Δ hass (rigid_concl_ind ind u l) hlen sp)
    as (sub & hcs & e0).
  rw subst_mkApps in e0. cbn in e0. subst T0.
  (* both ends are applications of the inductive, both typed, both in
     weak-head normal form, so sorted Property 1 applies *)
  destruct (sinj_tInd hInj (sconv_left hsc) (sconv_right hsc) (sconv_conv hsc))
    as (_ & hcmp & (mdecl'' & idecl'' & s0 & hd'' & hspine)).
  destruct (declared_inductive_uniq hd'' (proj1 declc)) as [<- <-].
  exists sub, l, s0.
  refine (cu, (_, (_, (hcmp, (hspine, (hpars args sub _, hidx args sub _)))))).
  - rw /ctor_telescope -hΔ. exact hcs.
  - rw /ctor_telescope -hΔ. exact (arity_spine_subslet Δ hlen sp).
  - exact hcs.
  - exact hcs.
Qed.

End BoundedIota.
