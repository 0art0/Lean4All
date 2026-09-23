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
  PCUICGlobalEnv PCUICWeakeningEnv PCUICWeakeningEnvTyp
  PCUICUnivSubstitutionConv PCUICUnivSubstitutionTyp PCUICSubstCongr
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
    × (type_of_constructor mdecl cdecl (ind, k) u
         = it_mkProd_or_LetIn (ctor_telescope ind mdecl cdecl u)
             (mkApps (tInd ind u) l))
    × (∑ T0, arity_spine (Σ := Σ) Γ
               (it_mkProd_or_LetIn (ctor_telescope ind mdecl cdecl u)
                  (mkApps (tInd ind u) l)) args T0)
    × (#|l| = context_assumptions (ind_params mdecl ,,, ind_indices idecl))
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
    as (Δ & l & heq & hcount & hlenl & hpars & hΔ & hidx).
  destruct (on_declared_inductive (proj1 declc)) as [oni _].
  assert (hlenl0 : #|l| = context_assumptions (ind_params mdecl'
                                                 ,,, ind_indices idecl')).
  { rw hlenl context_assumptions_app.
    rw -(onNpars oni) -(cstr_indices_length declc). lia. }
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
  split; [exact cu|].
  split; [rw /ctor_telescope -hΔ; exact heq|].
  split; [rw /ctor_telescope -hΔ; eexists; exact sp|].
  split; [exact hlenl0|].
  split; [rw /ctor_telescope -hΔ; exact hcs|].
  split; [rw /ctor_telescope -hΔ; exact (arity_spine_subslet Δ hlen sp)|].
  split; [exact hcmp|].
  split; [exact hspine|].
  split; [exact (hpars args sub hcs)|exact (hidx args sub hcs)].
Qed.

(** The PARAMETER relation, at the two instances, inside endpoint typing.

    This is the field of [PCUICChainProdInj.construct_ind_spine_data2] that no
    other route reaches from here: the package's other fields are read off the
    inversion above, while this one relates the constructor's parameters to
    the ones the assigned type carries, at the two instances they are written
    at.

    Everything it needs is already in the inversion's output. The spine
    [construct_at_ind_below] returns walks the inductive's declared arity, so
    [conv_spine_firstn] cuts it at the parameter block, which is that arity's
    outermost binders; the LEFT typings come from the constructor's own
    argument subslet, whose outer half IS the parameters at [u] once the
    telescope is split at the branch context ([ctor_telescope_split]); and the
    RIGHT typings are the caller's, since the case's side conditions type its
    parameters at [puinst] and asking for them at [u] instead is the instance
    move the two-instance form exists to avoid. *)
Theorem construct_params_conv_subslet2_below {n} (gaps : GapsBelow Σ n)
    {Γ ind k u puinst args iargs mdecl idecl cdecl}
    (d : Σ ;;; Γ |- mkApps (tConstruct ind k u) args
                  : mkApps (tInd ind puinst) iargs) :
  typing_size' d < n ->
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  #|args| = (ind_npars mdecl + context_assumptions (cstr_args cdecl))%nat ->
  subslet Σ Γ (List.rev (firstn (ind_npars mdecl) iargs))
    ((ind_params mdecl)@[puinst]) ->
  conv_subslet2 (Σ := Σ) Γ
    (List.rev (firstn (ind_npars mdecl) args))
    (List.rev (firstn (ind_npars mdecl) iargs))
    ((ind_params mdecl)@[u]) ((ind_params mdecl)@[puinst]).
Proof using wfΣ hSorts hInj hIndLF hCtorLF.
  intros hn declc hargs hsr.
  pose proof (wfΓ := typing_wf_local d).
  destruct (construct_at_ind_below gaps d hn declc hargs)
    as (sub & l & s0 & cu & heq & hsp & hlenl & hcs & hsub & hcmp & hspine
        & hpars & hidx).
  destruct (on_declared_inductive declc.p1) as [oni oib].
  pose proof (enp := onNpars oni).
  pose proof (hassp := ind_params_let_free_of_telescope hIndLF _ _ _
                         (proj1 declc)).
  pose proof (hassc := hCtorLF _ _ _ _ _ declc).
  clear oni oib.
  (* the left typings: the parameters are the outer half of the constructor's
     own argument telescope *)
  rw (smash_context_assumption_context _
        (ctor_telescope_assumption declc) []) in hsub.
  cbn [List.app] in hsub.
  rw (ctor_telescope_split (Σ := Σ)
        (declared_inductive_closed_params (proj1 declc)) hassp cu) in hsub.
  destruct (subslet_app_inv hsub) as [hp _].
  rw skipn_rev in hp.
  assert (ecl : (#|args| - #|(cstr_branch_context ind mdecl cdecl)@[u]|)%nat
                = ind_npars mdecl)
    by (pose proof (assumption_context_len hassc); len; lia).
  rw ecl in hp.
  (* the spine, cut at the parameter block *)
  rw (ind_type_arity (u := u) (proj1 declc)) in hspine.
  rw subst_instance_app_ctx it_mkProd_or_LetIn_app in hspine.
  destruct (conv_spine_firstn (ind_npars mdecl) hspine) as (T1 & sp1 & _).
  rw -hpars in hp |- *.
  refine (conv_spine_conv_subslet2 (Σ := Σ) (ind_params mdecl)@[u]
            (ind_params mdecl)@[puinst] wfΓ
            (assumption_context_subst_instance u _ hassp)
            (assumption_context_subst_instance puinst _ hassp) _ _ sp1 hp hsr);
    [len; lia
    |rw hpars length_firstn context_assumptions_subst_instance enp; lia].
Qed.

(** The package itself, from inside endpoint typing.

    [PCUICChainProdInj.construct_ind_spine_conv] produces the same package
    from the algorithmic layer, on hypotheses that carry no size bound. This
    is the second producer, and it rests only on sorted Property 1, the two
    let-freeness restrictions and the caller's own side conditions: the
    instance's consistency and the arguments of the assigned type, which the
    case rule's [ctx_inst] supplies at [puinst]. Every consumer takes the
    package, so neither prover's hypotheses travel with it. *)
Theorem construct_spine_data2_below {n} (gaps : GapsBelow Σ n)
    {Γ ind k u puinst args iargs mdecl idecl cdecl}
    (d : Σ ;;; Γ |- mkApps (tConstruct ind k u) args
                  : mkApps (tInd ind puinst) iargs) :
  typing_size' d < n ->
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  #|args| = (ind_npars mdecl + context_assumptions (cstr_args cdecl))%nat ->
  consistent_instance_ext Σ (ind_universes mdecl) puinst ->
  subslet Σ Γ (List.rev iargs)
    ((ind_params mdecl ,,, ind_indices idecl)@[puinst]) ->
  construct_ind_spine_data2 (Σ := Σ) Γ ind k u args ind puinst iargs
    mdecl idecl cdecl.
Proof using wfΣ hSorts hInj hIndLF hCtorLF.
  intros hn declc hargs cu' hsr.
  pose proof (wfΓ := typing_wf_local d).
  destruct (construct_at_ind_below gaps d hn declc hargs)
    as (sub & l & s0 & cu & heq & (T0 & hsp) & hlenl & hcs & hsub & hcmp
        & hspine & hpars & hidx).
  destruct (on_declared_inductive (proj1 declc)) as [oni _].
  pose proof (enp := onNpars oni).
  pose proof (hassT := hIndLF _ _ _ (proj1 declc)).
  destruct (assumption_context_app _ _ hassT) as [hassi hassp].
  clear oni.
  (* the caller's arguments, cut down to the parameters *)
  pose proof (elsr := subslet_length hsr).
  assert (eli : #|iargs| = (ind_npars mdecl + #|ind_indices idecl|)%nat)
    by (pose proof (assumption_context_len hassp); len in elsr; lia).
  assert (hsrp : subslet Σ Γ (List.rev (firstn (ind_npars mdecl) iargs))
                   ((ind_params mdecl)@[puinst])).
  { rw subst_instance_app_ctx in hsr.
    destruct (subslet_app_inv hsr) as [hp _].
    rw skipn_rev in hp.
    assert (e : (#|iargs| - #|(ind_indices idecl)@[puinst]|)%nat
                = ind_npars mdecl)
      by (len; lia).
    rw e in hp. exact hp. }
  pose proof (hrel := construct_params_conv_subslet2_below gaps d hn declc
                        hargs hsrp).
  (* the telescope is let-free, so the smashing and the reversal are both
     identities and the inversion's subslet is the package's *)
  rw (smash_context_assumption_context _ (ctor_telescope_assumption declc) [])
    in hsub.
  cbn [List.app] in hsub.
  rw -(context_subst_assumption_rev (ctor_telescope_assumption declc) hcs)
    in hsub.
  split; [reflexivity|].
  split; [exact cu|].
  exists (ctor_telescope ind mdecl cdecl u), l, sub.
  split; [exact heq|].
  split; [exists T0; exact hsp|].
  split; [exact hcs|].
  split; [exact hsub|].
  split; [reflexivity|].
  split; [exact hlenl|].
  split; [exact hpars|].
  split; [exact hidx|].
  split; [exact hcmp|].
  right.
  split; [exact cu|]. split; [exact cu'|].
  rw !skipn_rev.
  assert (e1 : (#|map (subst0 sub) l| - #|ind_indices idecl|)%nat
               = ind_npars mdecl).
  { pose proof (h1 := assumption_context_len hassi).
    rw length_map hlenl context_assumptions_app. lia. }
  assert (e2 : (#|iargs| - #|ind_indices idecl|)%nat = ind_npars mdecl)
    by lia.
  rw e1 e2 hpars. exact hrel.
Qed.

(** ** What [branch_spine_subst_stmt] still needs from here

    Of the statement's three components, the first is now reachable: it is
    [PCUICChainProdInj.branch_ctx_subslet_alpha_of_spine] applied to
    [construct_spine_data2_below], and it asks for nothing else. The second,
    the predicate applied to the indices and the scrutinee, is
    [PCUICChainProdInj.pred_spine_typed], which rests on [wfΣ] alone.

    The third is the branch type's conversion, and it is the one piece the
    package does not carry. [PCUICChainProdInj.branch_spine_subst_of] gets it
    from [pred_ctx_index_conv], which composes two relations between index
    spines: route A relates the constructor's own index spine to the case's,
    and route B relates it to the branch type's. Route B already takes the
    package ([branch_ctx_conv_subslet2_of_spine]), so it is bounded as it
    stands. Route A is not: it is cut out of the ONE-context relation over
    the whole declared telescope at the constructor's instance, which is the
    instance move the two-instance form exists to avoid, and the narrowing
    along [pred_ctx_indices_rel_ui] that follows it wants the case's
    parameters typed at the constructor's instance for the same reason.

    In the two-instance form that composition is SHORTER, not longer, and
    nothing narrows: route A relates the constructor's index spine to the
    case's indices over the index telescope at the constructor's parameters
    and instance on the left and at the case's on the right, which is where
    route B already puts its two sides, so symmetry and transitivity compose
    them directly into the relation over the case's index telescope on both
    sides that [pred_ctx_index_conv] states.

    Two pieces are missing for route A and both are self-contained:

    - the index block of the spine, with its residual named. The walk of
      [PCUICChainProdInj.conv_spine_firstn] cuts the spine at the parameters
      but leaves the type it lands at abstract, and route A needs to know
      that it is the index telescope at the constructor's parameters, which
      is the [conv_spine] analogue of [arity_spine_ass_concl].

    - the LEFT subslet of that block: the constructor's own index spine over
      that telescope. The parameters got theirs from the constructor's
      argument subslet, which the indices have no counterpart for; theirs is
      [PCUICChainProdInj.cstr_concl_spine] instantiated and substituted, the
      composition [PCUICBranchSpine.branch_indices_subslet] performs for the
      case's parameters and which has to be redone at the constructor's. *)

End BoundedIota.
