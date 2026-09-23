(* Distributed under the terms of the MIT license. *)
(** Inverting a constructor application AT AN ASSIGNED INDUCTIVE TYPE, inside
    the proof of endpoint typing.

    PCUICBoundedConstructSpine.v walks the typing derivation and returns the
    arguments as an [arity_spine] along the declared constructor type,
    together with a sorted conversion from the type that spine lands at to
    the assigned one. Two things are still missing before relevant iota can
    use it, and this file supplies them, and then carries the result through
    [branch_spine_subst_stmt] of PCUICIotaTyping.v to the iota case itself:
    [iota_rhs_typing_below] types the relevant iota reduct at a bound, which
    is the form the case of [cumul_typing] may use.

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
  PCUICSortedTelescope PCUICConstructSpine PCUICBoundedConstructSpine
  PCUICIotaTyping.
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
    × arity_spine (Σ := Σ) Γ
        (it_mkProd_or_LetIn (ctor_telescope ind mdecl cdecl u)
           (mkApps (tInd ind u) l)) args (mkApps (tInd ind u) (map (subst0 sub) l))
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
             (cstr_indices cdecl))
    × (∑ sT0, sconv Σ Γ (mkApps (tInd ind u) (map (subst0 sub) l))
                (mkApps (tInd ind puinst) iargs) sT0).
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
  split; [rw /ctor_telescope -hΔ; exact sp|].
  split; [exact hlenl0|].
  split; [rw /ctor_telescope -hΔ; exact hcs|].
  split; [rw /ctor_telescope -hΔ; exact (arity_spine_subslet Δ hlen sp)|].
  split; [exact hcmp|].
  split; [exact hspine|].
  split; [exact (hpars args sub hcs)|].
  split; [exact (hidx args sub hcs)|].
  exists sT0. exact hsc.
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
        & hpars & hidx & _).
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
    as (sub & l & s0 & cu & heq & hsp & hlenl & hcs & hsub & hcmp
        & hspine & hpars & hidx & _).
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
  split; [eexists; exact hsp|].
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

(** ** How [branch_spine_subst_stmt] is reached from here

    Of the statement's three components, the first is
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
    stands. Route A was not: it was cut out of the ONE-context relation over
    the whole declared telescope at the constructor's instance, which is the
    instance move the two-instance form exists to avoid, and the narrowing
    along [pred_ctx_indices_rel_ui] that follows it wanted the case's
    parameters typed at the constructor's instance for the same reason.

    In the two-instance form that composition is SHORTER, not longer, and
    nothing narrows: route A relates the constructor's index spine to the
    case's indices over the index telescope at the constructor's parameters
    and instance on the left and at the case's on the right, which is where
    route B already puts its two sides, so symmetry and transitivity compose
    them directly into the relation over the case's index telescope on both
    sides that [pred_ctx_index_conv] states.

    Route A is the index block of the spine, walked as the parameters were,
    and it is [construct_indices_conv_subslet2_below] below. Its three inputs
    are in hand, and each is where the parameter block's was:

    - the block itself, with the type it lands at named:
      [PCUICChainProdInj.conv_spine_ass_block] cuts the spine at the
      parameters and says that what is left is the index telescope at the
      arguments the parameters were given, which is where the relation is
      stated. [conv_spine_firstn] performs the same cut but leaves that type
      abstract, which route A cannot use.

    - the RIGHT subslet of the block: the case's indices at [puinst], which
      is the second half of the [ctx_inst] this file's package already asks
      its caller for, split off as [construct_spine_data2_below] splits off
      the parameters.

    - the LEFT subslet: the constructor's own index spine over that
      telescope. This costs nothing new. Route B's own conclusion,
      [PCUICChainProdInj.cstr_indices_conv_rel], relates that spine to the
      branch type's over the very same context, so its LEFT PROJECTION
      through [conv_subslet2_left] is the subslet, and the
      [cstr_concl_spine] composition that produces it has already been paid
      for inside that theorem. Route B's own input is package-based too: it
      is the telescope relation that [branch_ctx_conv_subslet2_of_spine]
      reads off the package, extended by [conv_subslet2_inds], which asks
      only for the two instances' consistency and their comparison.

    [conv_spine_conv_subslet2] on those two subslets gives route A, and
    [pred_ctx_index_conv_below] composes the two routes. They are stated over
    the same pair of contexts, so symmetry on route A and transitivity with
    route B land at the case's index telescope on both sides, which is what
    [pred_ctx_index_conv] states, and nothing narrows afterwards. Both steps
    are taken along the conversion between those two contexts, which
    [PCUICChainProdInj.ind_indices_rel_gen2] builds from the parameter
    relation proved here; that lemma is the two-context form of
    [ind_indices_rel_gen], which asks for its parameters as a ONE-context
    [conv_subslet] at the constructor's instance and so could not be used
    from here.

    The other half of the predicate's spine is the scrutinee's entry:
    [construct_app_conv_ambient_below] below is the bounded form of the
    reindexing [PCUICChainProdInj.branch_spine_subst_of] closes that spine
    with, and it is SHORTER than the unbounded one, because the walk's own
    sorted conversion is already the evidence [cumul_Cumul] asks for, so the
    weak-head collapse that costs (O2) and subject reduction there is not
    needed here.

    [branch_spine_subst_below] is then that theorem redone against these
    results, with nothing else changed: the predicate's own spine, the split
    of the predicate context at the scrutinee's declaration and the branch
    type's shape all rest on [wfΣ] alone. [branch_spine_subst_of_endpoint]
    reads it at the caller's own derivation, so the statement itself follows
    from endpoint typing. *)

(** Route B inside endpoint typing: the constructor's own index spine against
    the BRANCH TYPE's, over the inductive's index telescope at the two
    parameter spines and the two instances.

    [PCUICChainProdInj.cstr_indices_conv_rel] proves this from a relation
    between the two substitutions over the declaration's full context, and the
    package carries that relation: [branch_ctx_conv_subslet2_of_spine] reads
    the constructor telescope's half off it, and [conv_subslet2_inds] supplies
    the arities' block, asking only for the two instances' consistency and
    their comparison.

    Both index spines are written at the canonical branch substitution, which
    is the package's by [context_subst_fun]. *)
Theorem branch_indices_conv_subslet2_below {n} (gaps : GapsBelow Σ n)
    {Γ ind k u puinst args iargs mdecl idecl cdecl}
    (d : Σ ;;; Γ |- mkApps (tConstruct ind k u) args
                  : mkApps (tInd ind puinst) iargs) :
  typing_size' d < n ->
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  #|args| = (ind_npars mdecl + context_assumptions (cstr_args cdecl))%nat ->
  consistent_instance_ext Σ (ind_universes mdecl) puinst ->
  subslet Σ Γ (List.rev iargs)
    ((ind_params mdecl ,,, ind_indices idecl)@[puinst]) ->
  conv_subslet2 (Σ := Σ) Γ
    (List.rev (map (fun t => subst0
         ((mk_ctx_subst
             (inst_case_context (firstn (ind_npars mdecl) args) u
                (cstr_branch_context ind mdecl cdecl))
             (skipn (ind_npars mdecl) args)
           ++ List.rev (firstn (ind_npars mdecl) args))
          ++ inds (inductive_mind ind) u (ind_bodies mdecl))
         (subst_instance u t)) (cstr_indices cdecl)))
    (List.rev (map (fun t => subst0
         ((mk_ctx_subst
             (inst_case_context (firstn (ind_npars mdecl) iargs) puinst
                (cstr_branch_context ind mdecl cdecl))
             (skipn (ind_npars mdecl) args)
           ++ List.rev (firstn (ind_npars mdecl) iargs))
          ++ inds (inductive_mind ind) puinst (ind_bodies mdecl))
         (subst_instance puinst t)) (cstr_indices cdecl)))
    (inst_case_context (firstn (ind_npars mdecl) args) u (ind_indices idecl))
    (inst_case_context (firstn (ind_npars mdecl) iargs) puinst
       (ind_indices idecl)).
Proof using wfΣ hSorts hInj hIndLF hCtorLF.
  intros hn declc hargs cu' hsr.
  pose proof (wfΓ := typing_wf_local d).
  destruct (on_declared_inductive (proj1 declc)) as [oni _].
  pose proof (enp := onNpars oni).
  pose proof (hass := hIndLF _ _ _ (proj1 declc)).
  destruct (assumption_context_app _ _ hass) as [hassi hassp].
  pose proof (wfΞ := ind_params_indices_wf_local (proj1 declc)).
  pose proof (elsr := subslet_length hsr).
  assert (eli : #|iargs| = (ind_npars mdecl + #|ind_indices idecl|)%nat)
    by (pose proof (assumption_context_len hassp); len in elsr; lia).
  assert (hlenp : #|firstn (ind_npars mdecl) iargs| = ind_npars mdecl)
    by (rw length_firstn; lia).
  assert (hleni : #|skipn (ind_npars mdecl) iargs| = #|ind_indices idecl|)
    by (rw length_skipn; lia).
  (* the package, and the telescope relation read off it *)
  pose proof (hpack := construct_spine_data2_below gaps d hn declc hargs cu'
                         hsr).
  rw -(firstn_skipn (ind_npars mdecl) iargs) in hpack.
  destruct (branch_ctx_conv_subslet2_of_spine declc wfΞ hass wfΓ hpack hlenp
              hleni)
    as (cu & _ & hui & ss0 & harity & _ & htel & hcsa & _).
  (* the package's branch substitution IS the canonical one *)
  assert (harity0 : context_assumptions
                      (inst_case_context (firstn (ind_npars mdecl) args) u
                         (cstr_branch_context ind mdecl cdecl))
                    = #|skipn (ind_npars mdecl) args|).
  { rw /inst_case_context context_assumptions_subst_context
       context_assumptions_subst_instance cstr_branch_context_assumptions.
    rw length_skipn hargs. lia. }
  assert (ess0 : ss0 = mk_ctx_subst
                    (inst_case_context (firstn (ind_npars mdecl) args) u
                       (cstr_branch_context ind mdecl cdecl))
                    (skipn (ind_npars mdecl) args))
    by exact (context_subst_fun hcsa (mk_ctx_subst_spec harity0)).
  rw -ess0.
  assert (hlenss0 : #|ss0| = #|cstr_args cdecl|).
  { pose proof (h := context_subst_length hcsa). len in h. lia. }
  assert (hlenss1 : #|mk_ctx_subst
                       (inst_case_context (firstn (ind_npars mdecl) iargs)
                          puinst (cstr_branch_context ind mdecl cdecl))
                       (skipn (ind_npars mdecl) args)| = #|cstr_args cdecl|).
  { pose proof (h := context_subst_length (mk_ctx_subst_spec harity)).
    len in h. lia. }
  assert (hlen0 : #|firstn (ind_npars mdecl) args| = #|ind_params mdecl|).
  { rw length_firstn -(assumption_context_len hassp) enp. lia. }
  assert (hlen1 : #|firstn (ind_npars mdecl) iargs| = #|ind_params mdecl|)
    by (rw -(assumption_context_len hassp) enp; exact hlenp).
  (* the arities' block put in front, so that the relation covers the
     declaration's full context *)
  assert (hdecl : conv_subslet2 (Σ := Σ) Γ
                    ((ss0 ++ List.rev (firstn (ind_npars mdecl) args))
                     ++ inds (inductive_mind ind) u (ind_bodies mdecl))
                    ((mk_ctx_subst
                        (inst_case_context (firstn (ind_npars mdecl) iargs)
                           puinst (cstr_branch_context ind mdecl cdecl))
                        (skipn (ind_npars mdecl) args)
                      ++ List.rev (firstn (ind_npars mdecl) iargs))
                     ++ inds (inductive_mind ind) puinst (ind_bodies mdecl))
                    ((arities_context (ind_bodies mdecl) ,,, ind_params mdecl
                                      ,,, cstr_args cdecl)@[u])
                    ((arities_context (ind_bodies mdecl) ,,, ind_params mdecl
                                      ,,, cstr_args cdecl)@[puinst])).
  { pose proof (hinds := conv_subslet2_inds (Γ := Γ) declc.p1 cu cu' hui wfΓ).
    pose proof (h := conv_subslet2_app
                       ((ind_params mdecl ,,, cstr_args cdecl)@[u])
                       ((ind_params mdecl ,,, cstr_args cdecl)@[puinst])
                       ((arities_context (ind_bodies mdecl))@[u])
                       ((arities_context (ind_bodies mdecl))@[puinst])
                       htel hinds).
    rw !PCUICUnivSubstitutionConv.subst_instance_app_ctx in h.
    rw !PCUICUnivSubstitutionConv.subst_instance_app_ctx -!app_context_assoc.
    exact h. }
  pose proof (hB := cstr_indices_conv_rel (firstn (ind_npars mdecl) args)
                      (firstn (ind_npars mdecl) iargs) ss0
                      (mk_ctx_subst
                         (inst_case_context (firstn (ind_npars mdecl) iargs)
                            puinst (cstr_branch_context ind mdecl cdecl))
                         (skipn (ind_npars mdecl) args))
                      declc wfΞ hass wfΓ cu cu' hui hdecl hlenss0 hlenss1
                      hlen0 hlen1 eq_refl eq_refl).
  rw /subst_instance /PCUICUnivSubst.subst_instance_list in hB.
  rw !map_map_compose in hB.
  exact hB.
Qed.

(** The INDEX relation, at the two instances, inside endpoint typing: route A.

    The parameter block's counterpart, one block further in. The spine
    [construct_at_ind_below] returns walks the inductive's declared arity, so
    cutting it at the parameters with [conv_spine_ass_block] leaves a walk of
    the index telescope AT THE PARAMETERS THE CONSTRUCTOR GAVE, which is the
    context the relation is stated over on the left; the right context is the
    same telescope at the case's parameters and instance, where the caller's
    own [ctx_inst] puts the assigned type's indices.

    The two subslets the walk needs come from the two sides it relates. The
    right one is the second half of that [ctx_inst], split off as
    [construct_spine_data2_below] splits off the first. The left one is the
    left projection of route B above, which relates the constructor's index
    spine to the branch type's over exactly this context, so it costs nothing
    that has not been paid for already.

    The left list is the constructor's own index spine, written at the
    canonical substitution the branch context's arguments form: the
    inversion's own substitution is that one, [context_subst] being
    functional. *)
Theorem construct_indices_conv_subslet2_below {n} (gaps : GapsBelow Σ n)
    {Γ ind k u puinst args iargs mdecl idecl cdecl}
    (d : Σ ;;; Γ |- mkApps (tConstruct ind k u) args
                  : mkApps (tInd ind puinst) iargs) :
  typing_size' d < n ->
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  #|args| = (ind_npars mdecl + context_assumptions (cstr_args cdecl))%nat ->
  consistent_instance_ext Σ (ind_universes mdecl) puinst ->
  subslet Σ Γ (List.rev iargs)
    ((ind_params mdecl ,,, ind_indices idecl)@[puinst]) ->
  conv_subslet2 (Σ := Σ) Γ
    (List.rev (map (fun t => subst0
         ((mk_ctx_subst
             (inst_case_context (firstn (ind_npars mdecl) args) u
                (cstr_branch_context ind mdecl cdecl))
             (skipn (ind_npars mdecl) args)
           ++ List.rev (firstn (ind_npars mdecl) args))
          ++ inds (inductive_mind ind) u (ind_bodies mdecl))
         (subst_instance u t)) (cstr_indices cdecl)))
    (List.rev (skipn (ind_npars mdecl) iargs))
    (inst_case_context (firstn (ind_npars mdecl) args) u (ind_indices idecl))
    (inst_case_context (firstn (ind_npars mdecl) iargs) puinst
       (ind_indices idecl)).
Proof using wfΣ hSorts hInj hIndLF hCtorLF.
  intros hn declc hargs cu' hsr.
  pose proof (wfΓ := typing_wf_local d).
  destruct (on_declared_inductive (proj1 declc)) as [oni _].
  pose proof (enp := onNpars oni).
  pose proof (hass := hIndLF _ _ _ (proj1 declc)).
  destruct (assumption_context_app _ _ hass) as [hassi hassp].
  pose proof (wfΞ := ind_params_indices_wf_local (proj1 declc)).
  pose proof (elsr := subslet_length hsr).
  assert (eli : #|iargs| = (ind_npars mdecl + #|ind_indices idecl|)%nat)
    by (pose proof (assumption_context_len hassp); len in elsr; lia).
  (* the caller's arguments, split into the parameters and the indices: the
     second half is the RIGHT subslet of the block *)
  assert (hsplit : subslet Σ Γ (List.rev (firstn (ind_npars mdecl) iargs))
                     ((ind_params mdecl)@[puinst])
                   × subslet Σ Γ (List.rev (skipn (ind_npars mdecl) iargs))
                       (inst_case_context (firstn (ind_npars mdecl) iargs)
                          puinst (ind_indices idecl))).
  { rw subst_instance_app_ctx in hsr.
    destruct (subslet_app_inv hsr) as [hp hi].
    rw skipn_rev in hp, hi. rw firstn_rev in hi.
    assert (e : (#|iargs| - #|(ind_indices idecl)@[puinst]|)%nat
                = ind_npars mdecl) by (len; lia).
    rw e in hp, hi.
    split; [exact hp|exact hi]. }
  destruct hsplit as [_ hsri].
  assert (hlenp : #|firstn (ind_npars mdecl) iargs| = ind_npars mdecl)
    by (rw length_firstn; lia).
  assert (hleni : #|skipn (ind_npars mdecl) iargs| = #|ind_indices idecl|)
    by (rw length_skipn; lia).
  (* the LEFT subslet: route B's left projection *)
  pose proof (hsl := conv_subslet2_left
                       (branch_indices_conv_subslet2_below gaps d hn declc hargs
                          cu' hsr)).
  (* the package, for the canonical branch substitution *)
  pose proof (hpack := construct_spine_data2_below gaps d hn declc hargs cu'
                         hsr).
  rw -(firstn_skipn (ind_npars mdecl) iargs) in hpack.
  destruct (branch_ctx_conv_subslet2_of_spine declc wfΞ hass wfΓ hpack hlenp
              hleni)
    as (_ & _ & _ & ss0 & _ & _ & _ & hcsa & hcsfull).
  assert (harity0 : context_assumptions
                      (inst_case_context (firstn (ind_npars mdecl) args) u
                         (cstr_branch_context ind mdecl cdecl))
                    = #|skipn (ind_npars mdecl) args|).
  { rw /inst_case_context context_assumptions_subst_context
       context_assumptions_subst_instance cstr_branch_context_assumptions.
    rw length_skipn hargs. lia. }
  assert (ess0 : ss0 = mk_ctx_subst
                    (inst_case_context (firstn (ind_npars mdecl) args) u
                       (cstr_branch_context ind mdecl cdecl))
                    (skipn (ind_npars mdecl) args))
    by exact (context_subst_fun hcsa (mk_ctx_subst_spec harity0)).
  rw ess0 in hcsfull.
  (* the block itself: the spine, cut at the parameters *)
  destruct (construct_at_ind_below gaps d hn declc hargs)
    as (sub & l & s0 & _ & _ & _ & hlenl & hcs & _ & _ & hspine & hpars & hidx
        & _).
  assert (esub : sub = mk_ctx_subst
                         (inst_case_context (firstn (ind_npars mdecl) args) u
                            (cstr_branch_context ind mdecl cdecl))
                         (skipn (ind_npars mdecl) args)
                       ++ List.rev (firstn (ind_npars mdecl) args))
    by exact (context_subst_fun hcs hcsfull).
  rw (ind_type_arity (u := u) (proj1 declc)) in hspine.
  rw subst_instance_app_ctx it_mkProd_or_LetIn_app in hspine.
  assert (ecap : context_assumptions ((ind_params mdecl)@[u]) = ind_npars mdecl)
    by (rw context_assumptions_subst_instance; exact enp).
  assert (hle : context_assumptions ((ind_params mdecl)@[u])
                <= #|map (subst0 sub) l|).
  { rw ecap length_map hlenl context_assumptions_app. lia. }
  subst sub.
  destruct (conv_spine_ass_block ((ind_params mdecl)@[u])
              (assumption_context_subst_instance u _ hassp) hle hspine)
    as [_ sp2].
  rw ecap hpars hidx in sp2.
  rw subst_it_mkProd_or_LetIn in sp2.
  refine (conv_spine_conv_subslet2 (Σ := Σ)
            (inst_case_context (firstn (ind_npars mdecl) args) u
               (ind_indices idecl))
            (inst_case_context (firstn (ind_npars mdecl) iargs) puinst
               (ind_indices idecl))
            wfΓ _ _ _ _ sp2 hsl hsri).
  { exact (assumption_context_subst_ctx _ _ _
             (assumption_context_subst_instance u _ hassi)). }
  { exact (assumption_context_subst_ctx _ _ _
             (assumption_context_subst_instance puinst _ hassi)). }
  { len. }
  { rw length_map (cstr_indices_length declc) /inst_case_context
       context_assumptions_subst_context context_assumptions_subst_instance
       (assumption_context_len hassi). reflexivity. }
Qed.

(** The composition, and with it the index relation [branch_spine_subst_stmt]
    waits on: the assigned type's own indices against the branch type's index
    spine, over the case's index telescope on both sides.

    This is [PCUICChainProdInj.pred_ctx_index_conv], reached inside endpoint
    typing and without the instance move. Route A and route B are stated over
    the SAME pair of contexts, the index telescope at the constructor's
    parameters and instance on the left and at the case's on the right, so
    symmetry on the first and transitivity with the second land directly at
    the case's telescope on both sides, and nothing narrows afterwards.

    Both steps are taken along the conversion between those two contexts,
    which [PCUICChainProdInj.ind_indices_rel_gen2] produces from the parameter
    relation [construct_params_conv_subslet2_below] proves, moving the
    parameters and the instance at once. *)
Theorem pred_ctx_index_conv_below {n} (gaps : GapsBelow Σ n)
    {Γ ind k u puinst args iargs mdecl idecl cdecl}
    (d : Σ ;;; Γ |- mkApps (tConstruct ind k u) args
                  : mkApps (tInd ind puinst) iargs) :
  typing_size' d < n ->
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  #|args| = (ind_npars mdecl + context_assumptions (cstr_args cdecl))%nat ->
  consistent_instance_ext Σ (ind_universes mdecl) puinst ->
  subslet Σ Γ (List.rev iargs)
    ((ind_params mdecl ,,, ind_indices idecl)@[puinst]) ->
  conv_subslet2 (Σ := Σ) Γ
    (List.rev (skipn (ind_npars mdecl) iargs))
    (List.rev (map (fun t => subst0
         ((mk_ctx_subst
             (inst_case_context (firstn (ind_npars mdecl) iargs) puinst
                (cstr_branch_context ind mdecl cdecl))
             (skipn (ind_npars mdecl) args)
           ++ List.rev (firstn (ind_npars mdecl) iargs))
          ++ inds (inductive_mind ind) puinst (ind_bodies mdecl))
         (subst_instance puinst t)) (cstr_indices cdecl)))
    (inst_case_context (firstn (ind_npars mdecl) iargs) puinst
       (ind_indices idecl))
    (inst_case_context (firstn (ind_npars mdecl) iargs) puinst
       (ind_indices idecl)).
Proof using wfΣ hSorts hInj hIndLF hCtorLF.
  intros hn declc hargs cu' hsr.
  pose proof (wfΓ := typing_wf_local d).
  destruct (on_declared_inductive (proj1 declc)) as [oni _].
  pose proof (enp := onNpars oni).
  pose proof (hass := hIndLF _ _ _ (proj1 declc)).
  destruct (assumption_context_app _ _ hass) as [hassi hassp].
  pose proof (wfΞ := ind_params_indices_wf_local (proj1 declc)).
  pose proof (elsr := subslet_length hsr).
  assert (eli : #|iargs| = (ind_npars mdecl + #|ind_indices idecl|)%nat)
    by (pose proof (assumption_context_len hassp); len in elsr; lia).
  (* the parameter half of the caller's arguments *)
  assert (hsrp : subslet Σ Γ (List.rev (firstn (ind_npars mdecl) iargs))
                   ((ind_params mdecl)@[puinst])).
  { rw subst_instance_app_ctx in hsr.
    destruct (subslet_app_inv hsr) as [hp _].
    rw skipn_rev in hp.
    assert (e : (#|iargs| - #|(ind_indices idecl)@[puinst]|)%nat
                = ind_npars mdecl) by (len; lia).
    rw e in hp. exact hp. }
  (* the two routes *)
  pose proof (hA := construct_indices_conv_subslet2_below gaps d hn declc hargs
                      cu' hsr).
  pose proof (hB := branch_indices_conv_subslet2_below gaps d hn declc hargs cu'
                      hsr).
  (* the conversion between the two index telescopes both are stated over *)
  pose proof (hp2 := construct_params_conv_subslet2_below gaps d hn declc hargs
                       hsrp).
  destruct (construct_at_ind_below gaps d hn declc hargs)
    as (_ & _ & _ & cu & _ & _ & _ & _ & _ & hcmp & _ & _ & _ & _).
  pose proof (hrelAP := ind_indices_rel_gen2 (firstn (ind_npars mdecl) args)
                          (firstn (ind_npars mdecl) iargs) (proj1 declc) wfΞ
                          cu cu' hcmp wfΓ hp2).
  assert (wfA : wf_local Σ (Γ ,,, inst_case_context
                              (firstn (ind_npars mdecl) args) u
                              (ind_indices idecl)))
    by exact (inst_case_indices_wf_local (proj1 declc) cu wfΞ wfΓ
                (conv_subslet2_left hp2)).
  assert (wfP : wf_local Σ (Γ ,,, inst_case_context
                              (firstn (ind_npars mdecl) iargs) puinst
                              (ind_indices idecl)))
    by exact (inst_case_indices_wf_local (proj1 declc) cu' wfΞ wfΓ hsrp).
  pose proof (hrelPA := conv_ctx_rel_sym wfΓ wfP hrelAP).
  pose proof (hccA := conv_ctx_rel_to_cumul_ctx_rev wfΓ wfP hrelAP).
  pose proof (hccP := conv_ctx_rel_to_cumul_ctx_rev wfΓ wfA hrelPA).
  pose proof (hsymA := conv_subslet2_sym _ _ wfΓ hrelAP wfA wfP hccA _ _ hA).
  exact (conv_subslet2_trans _ _ wfΓ hrelPA wfP wfA hccP _ _ _ _ hsymA hB).
Qed.

(** The scrutinee's own entry: the constructor application against the one the
    case's parameters and instance give it, at the AMBIENT type.

    [PCUICChainProdInj.construct_app_conv_ambient] reaches this by sorting both
    result types at the inductive's declared sort and collapsing a weak-head
    reduction, which costs it (O2) and subject reduction. Inside endpoint
    typing none of that is needed: the walk's own output already carries the
    sorted conversion from the type the constructor spine lands at to the
    assigned one, with both sides typed at one sort, and that IS what
    [cumul_Cumul] asks for. So only the congruence at the spine's own type has
    to be built here.

    That congruence is the parameter block moved and the rest left alone:
    [conv_arity_spine_of_conv_subslet2] walks the constructor's telescope, cut
    at the parameters, taking its argument conversions from the parameter
    relation in the two-context form this file proves it in, and the head is
    [cumul_Construct] at the declared constructor type. *)
Theorem construct_app_conv_ambient_below {n} (gaps : GapsBelow Σ n)
    {Γ ind k u puinst args iargs mdecl idecl cdecl}
    (d : Σ ;;; Γ |- mkApps (tConstruct ind k u) args
                  : mkApps (tInd ind puinst) iargs) :
  typing_size' d < n ->
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  #|args| = (ind_npars mdecl + context_assumptions (cstr_args cdecl))%nat ->
  consistent_instance_ext Σ (ind_universes mdecl) puinst ->
  subslet Σ Γ (List.rev iargs)
    ((ind_params mdecl ,,, ind_indices idecl)@[puinst]) ->
  @cumulSpec0 cf typing Σ Γ Conv
    (mkApps (tConstruct ind k u) args)
    (mkApps (tConstruct ind k puinst)
       (firstn (ind_npars mdecl) iargs ++ skipn (ind_npars mdecl) args))
    (mkApps (tInd ind puinst) iargs).
Proof using wfΣ hSorts hInj hIndLF hCtorLF.
  intros hn declc hargs cu' hsr.
  pose proof (wfΓ := typing_wf_local d).
  destruct (on_declared_inductive (proj1 declc)) as [oni _].
  pose proof (enp := onNpars oni).
  pose proof (hass := hIndLF _ _ _ (proj1 declc)).
  destruct (assumption_context_app _ _ hass) as [hassi hassp].
  pose proof (elsr := subslet_length hsr).
  assert (eli : #|iargs| = (ind_npars mdecl + #|ind_indices idecl|)%nat)
    by (pose proof (assumption_context_len hassp); len in elsr; lia).
  (* the parameter half of the caller's arguments, and the relation it gives *)
  assert (hsrp : subslet Σ Γ (List.rev (firstn (ind_npars mdecl) iargs))
                   ((ind_params mdecl)@[puinst])).
  { rw subst_instance_app_ctx in hsr.
    destruct (subslet_app_inv hsr) as [hp _].
    rw skipn_rev in hp.
    assert (e : (#|iargs| - #|(ind_indices idecl)@[puinst]|)%nat
                = ind_npars mdecl) by (len; lia).
    rw e in hp. exact hp. }
  pose proof (hp2 := construct_params_conv_subslet2_below gaps d hn declc hargs
                       hsrp).
  destruct (construct_at_ind_below gaps d hn declc hargs)
    as (sub & l & s0 & cu & heq & hsp & _ & _ & _ & hcmp & _ & _ & _
        & (sT0 & hsc)).
  (* the constructor's telescope, split at the parameters, and its spine cut
     at the same place *)
  pose proof (hclp := declared_inductive_closed_params (proj1 declc)).
  assert (eargs : args = firstn (ind_npars mdecl) args
                         ++ skipn (ind_npars mdecl) args)
    by (symmetry; apply firstn_skipn).
  rw (ctor_telescope_split (Σ := Σ) hclp hassp cu) it_mkProd_or_LetIn_app
    in hsp.
  rw eargs in hsp.
  assert (hassPu : assumption_context ((ind_params mdecl)@[u]))
    by exact (assumption_context_subst_instance u _ hassp).
  assert (hassPu' : assumption_context ((ind_params mdecl)@[puinst]))
    by exact (assumption_context_subst_instance puinst _ hassp).
  assert (hcap : context_assumptions ((ind_params mdecl)@[u]) = ind_npars mdecl)
    by (rw context_assumptions_subst_instance; exact enp).
  assert (hlen1 : #|firstn (ind_npars mdecl) args|
                  = context_assumptions ((ind_params mdecl)@[u]))
    by (rw hcap length_firstn; lia).
  assert (hlen2 : #|firstn (ind_npars mdecl) args|
                  = #|firstn (ind_npars mdecl) iargs|)
    by (rw !length_firstn; lia).
  pose proof (hcongr := conv_arity_spine_of_conv_subslet2
                          ((ind_params mdecl)@[u]) ((ind_params mdecl)@[puinst])
                          hassPu hassPu' ltac:(len) hlen1 hlen2 hp2 hsp).
  (* the head, at the declared constructor type *)
  assert (hcv : @cumulSpec0 cf typing Σ Γ Conv
                  (mkApps (tConstruct ind k u)
                     (firstn (ind_npars mdecl) args
                      ++ skipn (ind_npars mdecl) args))
                  (mkApps (tConstruct ind k puinst)
                     (firstn (ind_npars mdecl) iargs
                      ++ skipn (ind_npars mdecl) args))
                  (mkApps (tInd ind u) (map (subst0 sub) l))).
  { refine (cumul_mkApps_conv_arity_spine hcongr _ _ _).
    assert (etc : type_of_constructor mdecl cdecl (ind, k) u
                  = it_mkProd_or_LetIn ((ind_params mdecl)@[u])
                      (it_mkProd_or_LetIn
                         ((cstr_branch_context ind mdecl cdecl)@[u])
                         (mkApps (tInd ind u) l))).
    { rw heq (ctor_telescope_split (Σ := Σ) hclp hassp cu)
         it_mkProd_or_LetIn_app. reflexivity. }
    rw -etc.
    exact (cumul_Construct typing Σ Γ Conv ind k u puinst mdecl idecl cdecl wfΓ
             declc cu cu' hcmp). }
  rw -eargs in hcv.
  exact (cumul_Cumul typing Σ Γ Conv _ _ _ _ _ hcv (sconv_right hsc)
           (sconv_conv hsc)).
Qed.

(** ** The assembly

    [branch_spine_subst_stmt] of PCUICIotaTyping.v, proved inside endpoint
    typing. This is [PCUICChainProdInj.branch_spine_subst_of] with its three
    calls into the algorithmic layer replaced by this file's results, and
    nothing else changed: the predicate's own spine, the split of the
    predicate context at the scrutinee's declaration and the branch type's
    shape are all unconditional, resting on [wfΣ] alone.

    What the three replacements cost is the two premises this file's results
    ask their caller for, and the case rule supplies both: the assigned
    instance's consistency is the [cons] field of [case_side_conditions], and
    the arguments of the assigned type are its [ind_inst], which is a
    [ctx_inst] over the declared telescope and therefore the [subslet] the
    package wants, the telescope being let-free. *)
Theorem branch_spine_subst_below {n} (gaps : GapsBelow Σ n)
    {Γ} {ci : case_info} {mdecl idecl cdecl c ui args p indices br ps}
    (d : Σ ;;; Γ |- mkApps (tConstruct ci.(ci_ind) c ui) args
           : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) :
  typing_size' d < n ->
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
  declared_constructor Σ (ci.(ci_ind), c) mdecl idecl cdecl ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  eq_context_upto_names br.(bcontext)
    (cstr_branch_context ci.(ci_ind) mdecl cdecl) ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl indices predctx ->
  let brctxty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm c cdecl in
  let s := mk_ctx_subst brctxty.1 (List.skipn ci.(ci_npar) args) in
  subslet Σ Γ s brctxty.1
  × (Σ ;;; Γ |- mkApps ptm
                  (indices ++ [mkApps (tConstruct ci.(ci_ind) c ui) args])
              : tSort ps)
  × cumulSpec0 typing Σ Γ Conv (subst0 s brctxty.2)
      (mkApps ptm (indices ++ [mkApps (tConstruct ci.(ci_ind) c ui) args]))
      (tSort ps).
Proof using wfΣ hSorts hInj hIndLF hCtorLF.
  intros hn predctx ptm declc hargs halpha hret hside brctxty s.
  pose proof (wfΓ := typing_wf_local d).
  pose proof (hass := hIndLF _ _ _ declc.p1).
  pose proof (wfΞ := ind_params_indices_wf_local declc.p1).
  destruct (assumption_context_app _ _ hass) as [hassi hassp].
  destruct (on_declared_inductive declc.p1) as [oni _].
  pose proof (hnp := onNpars oni).
  pose proof (hside0 := hside).
  destruct hside0
    as [eqnpars wfpred cu wfpctx convpctx allowelim elimrel indinst notcofin].
  assert (hlenp : #|p.(pparams)| = ind_npars mdecl) by exact (proj1 wfpred).
  assert (hleni : #|indices| = #|ind_indices idecl|).
  { pose proof (h := ctx_inst_length indinst).
    rw context_assumptions_rev context_assumptions_subst_instance
      context_assumptions_app length_app (assumption_context_len hassi) in h.
    lia. }
  (* the two premises this file's results ask for, both from the case rule:
     the assigned type's arguments as a subslet, and the length premise at the
     declared telescope rather than at the branch's context *)
  assert (hsr : subslet Σ Γ (List.rev (p.(pparams) ++ indices))
                  ((ind_params mdecl ,,, ind_indices idecl)@[p.(puinst)])).
  { pose proof (wfΔ := ind_telescope_wf_local declc.p1 cu wfΞ wfΓ).
    pose proof (h := ctx_inst_subslet wfΔ indinst).
    rw (context_subst_assumption_rev
          (assumption_context_subst_instance _ _ hass)
          (ctx_inst_context_subst indinst)) in h.
    exact h. }
  assert (hargs' : #|args|
                   = (ind_npars mdecl
                      + context_assumptions (cstr_args cdecl))%nat).
  { pose proof (e := eq_context_upto_names_context_assumptions _ _ halpha).
    rw cstr_branch_context_assumptions in e. rw hargs eqnpars e. reflexivity. }
  (* the assigned type's arguments, cut at the parameters: this is the only
     place the bounded results' phrasing differs from the unbounded ones *)
  assert (efp : firstn (ind_npars mdecl) (p.(pparams) ++ indices)
                = p.(pparams)).
  { rw firstn_app hlenp Nat.sub_diag firstn_O app_nil_r firstn_all2;
      [lia|reflexivity]. }
  assert (efi : skipn (ind_npars mdecl) (p.(pparams) ++ indices) = indices).
  { relativize (ind_npars mdecl); [apply skipn_all_app|lia]. }
  split.
  - (* the first component: the branch context's subslet, off the package *)
    rw /s /brctxty -eqnpars.
    exact (branch_ctx_subslet_alpha_of_spine declc wfΞ hass wfΓ
             (construct_spine_data2_below gaps d hn declc hargs' cu hsr)
             hlenp hleni halpha).
  - (* the second: the predicate applied to the indices and the scrutinee *)
    destruct (pred_spine_typed (c := mkApps (tConstruct ci c ui) args)
                wfΓ declc.p1 hside d hret) as (hptm & htyped & sP & spP).
    split; [exact htyped|].
    (* the predicate context, split at the scrutinee's declaration *)
    destruct (case_predicate_spine_subst_split wfΓ declc.p1 hside d)
      as (na & ty & Δidx & sind & epred & hcsidx & hsubidx & hidxalpha & hty).
    assert (eexp : expand_lets_ctx (ind_params mdecl) (ind_indices idecl)
                   = ind_indices idecl)
      by exact (expand_lets_ctx_assumption_context _ _ hassp).
    rw eexp in hidxalpha.
    assert (hassP : assumption_context
                      (inst_case_context p.(pparams) p.(puinst)
                         (ind_indices idecl)))
      by exact (assumption_context_subst_ctx _ _ _
                  (assumption_context_subst_instance _ _ hassi)).
    assert (hassidx : assumption_context Δidx)
      by exact (assumption_context_alpha (eq_context_upto_names_sym hidxalpha)
                  hassP).
    pose proof (hlenidx := context_subst_assumptions_length hcsidx).
    assert (hlenidx2 : #|indices| = #|Δidx|)
      by (rw -(assumption_context_len hassidx); lia).
    pose proof (esind := context_subst_assumption_rev hassidx hcsidx).
    rw esind in hty.
    (* the predicate's own spine, cut at the index block *)
    pose proof (spfull := arity_spine_it_mkProd_or_LetIn_sort
                            (typing_wf_sort wfΣ hret) spP).
    rw epred in spfull.
    destruct (arity_spine_split Δidx (tProd na ty (tSort ps)) indices
                [mkApps (tConstruct ci c ui) args] (tSort ps) hassidx
                ltac:(lia) spfull) as (sp1 & sp2).
    cbn in sp1, sp2. rw hty in sp1, sp2.
    (* the index block, read at the predicate context's own binder names and
       as a one-context relation *)
    pose proof (hidxrel := pred_ctx_index_conv_below gaps d hn declc hargs' cu
                             hsr).
    rw efp efi in hidxrel.
    pose proof (hconv := conv_subslet_alpha
                  (conv_subslet_of_conv_subslet2_diag hidxrel eq_refl)
                  (eq_context_upto_names_sym hidxalpha)).
    assert (hlenI1 : #|indices|
                     = #|map (fun t : term => subst0
                           ((mk_ctx_subst (inst_case_context p.(pparams)
                                p.(puinst) (cstr_branch_context ci mdecl cdecl))
                                (skipn (ind_npars mdecl) args)
                             ++ List.rev p.(pparams))
                            ++ inds (inductive_mind ci) p.(puinst)
                                 (ind_bodies mdecl))
                           (subst_instance p.(puinst) t)) (cstr_indices cdecl)|).
    { rw length_map (cstr_indices_length declc)
        (assumption_context_len hassi). exact hleni. }
    assert (hlen1 : #|indices| = context_assumptions Δidx) by lia.
    assert (sp1' : arity_spine (Σ := Σ) Γ
                     (it_mkProd_or_LetIn Δidx (tProd na ty (tSort ps)))
                     (indices ++ [])
                     (tProd na (mkApps (tInd ci p.(puinst))
                                  (p.(pparams) ++ indices)) (tSort ps)))
      by (rw app_nil_r; exact sp1).
    pose proof (hcas1 := conv_arity_spine_of_conv_subslet (aa := []) Δidx
                           hassidx hlen1 hlenI1 hconv sp1').
    rw !app_nil_r in hcas1.
    (* the scrutinee's entry, at the ambient type, which is what the last
       declaration of the predicate context prescribes *)
    pose proof (hscr := construct_app_conv_ambient_below gaps d hn declc hargs'
                          cu hsr).
    rw efp in hscr.
    depelim sp2.
    assert (hcas2 : conv_arity_spine (Σ := Σ) Γ
                      (tProd na (mkApps (tInd ci p.(puinst))
                                   (p.(pparams) ++ indices)) (tSort ps))
                      [mkApps (tConstruct ci c ui) args]
                      [mkApps (tConstruct ci c p.(puinst))
                         (p.(pparams) ++ skipn (ind_npars mdecl) args)]
                      (tSort ps)).
    { econstructor; [exact t|exact hscr|]. cbn. constructor. }
    pose proof (hcas := conv_arity_spine_app hcas1 hcas2).
    assert (hptm' : Σ ;;; Γ |- ptm
                     : it_mkProd_or_LetIn (Δidx ,, vass na ty) (tSort ps)).
    { rw -epred. exact hptm. }
    pose proof (hfin := cumul_mkApps_conv_arity_spine hcas ptm ptm
                          (cumul_Refl typing Σ Γ Conv ptm _ hptm')).
    (* and the branch type's own shape *)
    assert (ealpha : eq_context_upto_names
                       (inst_case_context p.(pparams) p.(puinst)
                          (cstr_branch_context ci mdecl cdecl)) brctxty.1).
    { rw /brctxty case_branch_type_fst
         (PCUICRenameTyp.case_branch_context_eq halpha).
      apply eq_context_upto_names_sym.
      exact (PCUICRenameTyp.inst_case_context_alpha _ _ _ _ halpha). }
    assert (harity : context_assumptions brctxty.1
                     = #|skipn (ci_npar ci) args|).
    { rw -(eq_context_upto_names_context_assumptions _ _ ealpha).
      rw /inst_case_context context_assumptions_subst_context
              context_assumptions_subst_instance
              cstr_branch_context_assumptions.
      rw length_skipn hargs.
      pose proof (e := eq_context_upto_names_context_assumptions _ _ halpha).
      rw cstr_branch_context_assumptions in e. lia. }
    pose proof (hcs := mk_ctx_subst_spec harity).
    assert (hlens : #|s| = #|cstr_args cdecl|).
    { pose proof (h := context_subst_length hcs).
      rw -(All2_length ealpha) inst_case_context_length
              cstr_branch_context_length in h.
      rw /s -h. reflexivity. }
    assert (hlenrevp : #|List.rev p.(pparams)| = #|ind_params mdecl|).
    { len. rw hlenp -hnp. now rw (assumption_context_len hassp). }
    assert (harity1 : context_assumptions
                        (inst_case_context p.(pparams) p.(puinst)
                           (cstr_branch_context ci mdecl cdecl))
                      = #|skipn (ci_npar ci) args|)
      by (rw (eq_context_upto_names_context_assumptions _ _ ealpha);
          exact harity).
    assert (es : mk_ctx_subst (inst_case_context p.(pparams) p.(puinst)
                    (cstr_branch_context ci mdecl cdecl))
                   (skipn (ci_npar ci) args) = s).
    { symmetry.
      exact (context_subst_fun hcs
               (context_subst_eq_context_alpha ealpha
                  (mk_ctx_subst_spec harity1))). }
    rw eqnpars in hfin. rw es in hfin.
    (* the two presentations of the branch type's index spine *)
    assert (emap : forall x : term,
              subst0 ((s ++ List.rev p.(pparams))
                      ++ inds (inductive_mind ci) p.(puinst) (ind_bodies mdecl))
                (subst_instance p.(puinst) x)
              = subst0 s (subst (List.rev p.(pparams)) #|cstr_args cdecl|
                   (subst (inds (inductive_mind ci) p.(puinst)
                             (ind_bodies mdecl))
                      (#|ind_params mdecl| + #|cstr_args cdecl|)
                      (subst_instance p.(puinst) x)))).
    { intro x. rw -app_assoc -subst_flatten3 hlens hlenrevp. reflexivity. }
    rw (map_ext _ _ _ emap) in hfin.
    rw (case_branch_type_snd_subst hassp halpha hcs).
    exact (cumul_Sym typing Σ Γ Conv _ _ _ hfin).
Qed.

(** And the statement itself, from endpoint typing. [GapsBelow] holds at every
    bound once endpoint typing does, so the assembly applies to the caller's
    own derivation at its own size, and the bound never has to be tracked.

    What this file's route costs is visible in the hypotheses that are left:
    sorted Property 1 with its sort coherence, and the two let-freeness
    restrictions on the declared telescope. (O2), subject reduction and the
    sorted telescope chain, which [PCUICChainProdInj.branch_spine_subst_of]
    takes, are gone. *)
Corollary branch_spine_subst_of_endpoint
    (hgaps : PCUICCumulTypingCore.CumulTypingStatement Σ) :
  branch_spine_subst_stmt Σ.
Proof using wfΣ hSorts hInj hIndLF hCtorLF.
  intros Γ ci mdecl idecl cdecl c ui args p indices br ps predctx ptm.
  intros declc ht hargs halpha hret hside.
  exact (branch_spine_subst_below
           (gaps_below_of_cumul_typing hgaps (S (typing_size' ht))) ht
           (le_n _) declc hargs halpha hret hside).
Qed.

(** ** The iota case of endpoint typing

    [IotaRhsStatement] for ONE instance, at a bound. This is what a case of
    [Conversion/PCUICCumulTyping.cumul_typing] may use: [cumul_iota_rel]
    carries the scrutinee's typing as a premise, and
    [PCUICCumulSize.cumul_size] of the node is [S] of a maximum that includes
    that premise's [typing_size'], so the bound the assembly asks for is the
    size of the very derivation being analysed, and [GapsBelow] at it is what
    [PCUICCumulSize.typing_cumulSpec0_size_ind] hands the case.

    The proof is [PCUICIotaTyping.iota_rhs_typing] with its one use of
    [branch_spine_subst_stmt] replaced by [branch_spine_subst_below]; the
    rest, reading the branch's data off the [case_branch_typing] premise and
    recognising [iota_red] as the substitution, is unconditional. *)
Theorem iota_rhs_typing_below {n} (gaps : GapsBelow Σ n)
    {Γ} {ci : case_info} {mdecl idecl c ui args p ps brs br indices}
    (hc : Σ ;;; Γ |- mkApps (tConstruct ci.(ci_ind) c ui) args
            : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) :
  typing_size' hc < n ->
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl indices predctx ->
  case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl ptm brs ->
  nth_error brs c = Some br ->
  #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat ->
  Σ ;;; Γ |- iota_red ci.(ci_npar) p args br
         : mkApps ptm (indices ++ [mkApps (tConstruct ci.(ci_ind) c ui) args]).
Proof using wfΣ hSorts hInj hIndLF hCtorLF.
  intros hn predctx ptm isdecl hret hside hbrs hnth hargs.
  (* the branch's own data, at index [c] of [ind_ctors] *)
  destruct hbrs as [wfbrs brs_ty].
  destruct (All2i_nth_error_r _ _ _ _ _ _ brs_ty hnth)
    as [cdecl [hcdecl hbrdata]].
  cbn in hbrdata.
  destruct hbrdata as [halpha [hwfbrctx [hbody _]]].
  (* the branch context and the context [iota_red] expands lets in are equal *)
  pose proof (PCUICRenameTyp.case_branch_context_eq (ci := ci.(ci_ind))
                (mdecl := mdecl) (cdecl := cdecl) (p := p) (br := br) halpha)
    as hctxeq.
  set (brctxty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm c cdecl)
    in hbody |- *.
  assert (hbrctx : brctxty.1 = inst_case_branch_context p br) by exact hctxeq.
  (* the arguments form a substitution for it: only the arity equation is
     needed, [mk_ctx_subst] does the rest *)
  set (s := mk_ctx_subst brctxty.1 (List.skipn ci.(ci_npar) args)).
  assert (hcs : context_subst brctxty.1 (List.skipn ci.(ci_npar) args) s).
  { apply mk_ctx_subst_spec.
    rw hbrctx /inst_case_branch_context inst_case_context_assumptions.
    rw List.length_skipn hargs. lia. }
  (* the spine, at the bound, which also sorts the case's type itself *)
  destruct (branch_spine_subst_below gaps hc hn (conj isdecl hcdecl) hargs
              halpha hret hside)
    as (hsub & hss & hconv).
  cbn zeta in hsub, hss, hconv.
  (* [iota_red] is the substitution of [s] into the branch body *)
  assert (hiota : iota_red ci.(ci_npar) p args br = subst0 s (bbody br)).
  { rw /iota_red -hbrctx.
    symmetry. exact (context_subst_subst_expand_lets _ _ _ _ 0 hcs). }
  rw hiota.
  eapply type_Cumul; [| exact hss | exact hconv].
  epose proof (substitution (Γ := Γ) (Γ' := brctxty.1) (Δ := []) (s := s)
                 hsub) as X.
  cbn in X.
  exact (X hbody).
Qed.

End BoundedIota.
