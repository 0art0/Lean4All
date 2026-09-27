(* Distributed under the terms of the MIT license. *)
(** Constructor-spine inversion at an assigned inductive type for bounded iota. *)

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
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity
  PCUICNormal PCUICDeepTypeJoin.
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
Context (hSorts : SortCoherence Σ).
Context (hInj : SortedTypeCtorInjStatement Σ).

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
Proof using wfΣ hSorts hInj hIndLF hCtorLF hSorts.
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

(** Relate constructor parameters at their two universe instances. *)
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
Proof using wfΣ hSorts hInj hIndLF hCtorLF hSorts.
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

(** Build the constructor-spine package from bounded endpoint typing. *)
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
Proof using wfΣ hSorts hInj hIndLF hCtorLF hSorts.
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

(** Assemble the branch substitution from parameter and index relations. *)

(** Relate the constructor indices to the branch type indices. *)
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
Proof using wfΣ hSorts hInj hIndLF hCtorLF hSorts.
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

(** Relate constructor indices to case indices at two instances. *)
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
Proof using wfΣ hSorts hInj hIndLF hCtorLF hSorts.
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

(** Compose the two index routes for the branch substitution. *)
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
Proof using wfΣ hSorts hInj hIndLF hCtorLF hSorts.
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

(** Compare the constructor application with the case scrutinee. *)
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
Proof using wfΣ hSorts hInj hIndLF hCtorLF hSorts.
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

(** Assemble the bounded branch-spine substitution. *)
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
Proof using wfΣ hSorts hInj hIndLF hCtorLF hSorts.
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

(** Discharge the branch-spine statement using endpoint typing. *)
Corollary branch_spine_subst_of_endpoint
    (hgaps : PCUICCumulTypingCore.CumulTypingStatement Σ) :
  branch_spine_subst_stmt Σ.
Proof using wfΣ hSorts hInj hIndLF hCtorLF hSorts.
  intros Γ ci mdecl idecl cdecl c ui args p indices br ps predctx ptm.
  intros declc ht hargs halpha hret hside.
  exact (branch_spine_subst_below
           (gaps_below_of_cumul_typing hgaps (S (typing_size' ht))) ht
           (le_n _) declc hargs halpha hret hside).
Qed.

(** Type the relevant iota reduct from bounded endpoint typing. *)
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
Proof using wfΣ hSorts hInj hIndLF hCtorLF hSorts.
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
