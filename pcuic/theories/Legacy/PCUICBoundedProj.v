(* Distributed under the terms of the MIT license. *)
(** Recover the type of a projected constructor argument. *)

From Stdlib Require Import ssreflect ssrbool.
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICCumulSize PCUICEquality
  PCUICContextSubst PCUICSubslet PCUICSubstitution PCUICClosed
  PCUICSigmaCalculus PCUICCasePredicate
  PCUICValidity PCUICValidityCase PCUICValidityCtor PCUICValidityProj
  PCUICProjTypeValid
  PCUICWfUniverses PCUICClosedTyp PCUICSortRelevance PCUICTypeJoin
  PCUICIndSpine PCUICInjectivity PCUICBoundedEndpoint PCUICSortedInjectivity
  PCUICSortedTelescope PCUICConstructSpine PCUICBoundedConstructSpine
  PCUICBoundedIota PCUICIotaTyping PCUICCumulTypingCore
  PCUICOpenStatementsCore.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr.
From MetaRocq.PCUIC.Conversion Require Import PCUICChainProdInj
  PCUICAlgoConvCompleteness PCUICNormalRecord PCUICUnivSubstitutionConv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity
  PCUICNormal PCUICDeepTypeJoin.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

(* ========================================================================== *)
(** * 1. Lists, contexts, and what a spine does to a telescope                *)
(* ========================================================================== *)

(** [firstn] grows at the right, which is the orientation
    [List.rev (firstn n l)] needs: the new entry becomes the HEAD of the
    reversed list, which is where a [subslet] takes it. *)
Lemma firstn_S_nth {A} (l : list A) n x :
  nth_error l n = Some x -> firstn (S n) l = firstn n l ++ [x].
Proof.
  induction n as [|n ih] in l |- *; destruct l as [|y l]; cbn;
    intro h; try discriminate.
  - noconf h. reflexivity.
  - now rw (ih l h).
Qed.

(** Cutting a context extension short leaves the ambient context alone. *)
Lemma skipn_app_context (Γ Δ : context) k :
  k <= #|Δ| -> skipn k (Γ ,,, Δ) = Γ ,,, skipn k Δ.
Proof.
  intro h. rw /app_context skipn_app.
  now rw (proj2 (Nat.sub_0_le k #|Δ|) h) skipn_0.
Qed.

Section SpineSplit.
Context {cf : checker_flags} {Σ : global_env_ext}.

(** [PCUICBoundedIota.arity_spine_ass_concl] takes the length equation as a
    premise, which the iota rule supplies and [cumul_proj] does not. This is
    what replaces it: a spine over a LET-FREE telescope with a rigid
    conclusion either consumed every binder, or it stopped early and what it
    landed at is still a product. The second alternative is refuted by
    no-confusion at the call site, where the residual type is known to convert
    to an applied inductive. *)
Lemma arity_spine_ass_split {Γ} Δ {C args T0} :
  assumption_context Δ -> rigid_concl C ->
  arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ C) args T0 ->
  (#|args| = context_assumptions Δ) + (∑ na A B, T0 = tProd na A B).
Proof using Type.
  revert C args T0.
  induction Δ using PCUICInduction.ctx_length_rev_ind;
    intros C args T0 hass rc sp.
  - cbn in sp.
    destruct (arity_spine_nonbinder sp
                (fun na a A B e => rigid_concl_not_tLetIn rc na a A B e)
                (fun na A B e => rigid_concl_not_tProd rc na A B e)) as [-> _].
    left. reflexivity.
  - rename Γ0 into Δ. rename X into IH.
    rw it_mkProd_or_LetIn_app in sp.
    destruct (assumption_context_app _ _ hass) as [hassΔ hassd].
    destruct d as [na [b|] ty]; cbn in sp |- *.
    + exfalso. inversion hassd.
    + depelim sp.
      * right. exists na, ty, (it_mkProd_or_LetIn Δ C). reflexivity.
      * rw /subst1 subst_it_mkProd_or_LetIn Nat.add_0_r in sp.
        destruct (IH (subst_context [hd] 0 Δ)
                    ltac:(now rw subst_context_length)
                    (subst [hd] #|Δ| C) tl T0
                    (assumption_context_subst_ctx _ _ _ hassΔ)
                    (rigid_concl_subst rc _ _) sp) as [hlen|hprod].
        -- left. cbn. rw context_assumptions_app /=.
           rw context_assumptions_subst_context in hlen. lia.
        -- right. exact hprod.
Qed.

End SpineSplit.

(* ========================================================================== *)
(** * 2. Inverting a projection, with the size                                *)
(* ========================================================================== *)

Section ProjInversionBelow.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** PCUICIotaTyping.inversion_Proj, with the scrutinee's typing measured
    against the derivation it was read off. Only [type_Proj] and [type_Cumul]
    conclude at a [tProj] subject, and in both the scrutinee's typing is a
    SUB-DERIVATION, so it stays under any bound the whole derivation is under.

    The recursion is on [typing_size'] rather than through [depind], for the
    same reason as in PCUICBoundedConstructSpine.v: the size is the point. *)
Lemma inversion_Proj_bounded {m : nat} :
  forall Γ t T (d : Σ ;;; Γ |- t : T), typing_size' d <= m ->
  forall (pr : projection) c, t = tProj pr c ->
  ∑ u mdecl idecl cdecl pdecl args
    (dc : Σ ;;; Γ |- c : mkApps (tInd pr.(proj_ind) u) args),
    declared_projection Σ pr mdecl idecl cdecl pdecl
    × (typing_size' dc < typing_size' d)
    × (#|args| = ind_npars mdecl)
    × (∑ s, Σ ;;; Γ |- subst0 (c :: List.rev args) pdecl.(proj_type)@[u]
              : tSort s)
    × (forall t', Σ ;;; Γ |- t' : subst0 (c :: List.rev args) pdecl.(proj_type)@[u] ->
                  Σ ;;; Γ |- t' : T).
Proof using wfΣ.
  induction m as [m IHm] using Wf_nat.lt_wf_rect.
  intros Γ t T d hm pr c heq.
  depelim d; try solve [exfalso; discriminate heq].
  1:{ (* type_Proj *)
      noconf heq.
      exists u, mdecl, idecl, cdecl, pdecl, args, d2.
      split; [exact d1|].
      split; [cbn; lia|].
      split; [exact e|].
      split; [exists s; exact d3|].
      intros t' ht'. exact ht'. }
  (* type_Cumul *)
  unshelve epose proof
    (ih := IHm (typing_size' d1) _ Γ _ _ d1 (le_n _) pr c0 heq).
  1: cbn in hm |- *; lia.
  destruct ih as (u & mdecl & idecl & cdecl & pdecl & args & dc &
                  hdecl & hlt & hlen & hsort & hret).
  exists u, mdecl, idecl, cdecl, pdecl, args, dc.
  split; [exact hdecl|].
  split; [cbn; lia|].
  split; [exact hlen|].
  split; [exact hsort|].
  intros t' ht'. eapply type_Cumul; [exact (hret _ ht')|exact d2|exact c].
Qed.

(** The form a case of [cumul_typing] uses: the rule hands it the projection's
    typing, and everything the inversion returns stays under the same bound. *)
Corollary inversion_Proj_below {n} {Γ} {pr : projection} {c T}
    (d : Σ ;;; Γ |- tProj pr c : T) :
  typing_size' d < n ->
  ∑ u mdecl idecl cdecl pdecl args
    (dc : Σ ;;; Γ |- c : mkApps (tInd pr.(proj_ind) u) args),
    declared_projection Σ pr mdecl idecl cdecl pdecl
    × (typing_size' dc < n)
    × (#|args| = ind_npars mdecl)
    × (∑ s, Σ ;;; Γ |- subst0 (c :: List.rev args) pdecl.(proj_type)@[u]
              : tSort s)
    × (forall t', Σ ;;; Γ |- t' : subst0 (c :: List.rev args) pdecl.(proj_type)@[u] ->
                  Σ ;;; Γ |- t' : T).
Proof using wfΣ.
  intro hn.
  destruct (inversion_Proj_bounded (m := typing_size' d) Γ _ T d (le_n _)
              pr c eq_refl)
    as (u & mdecl & idecl & cdecl & pdecl & args & dc &
        hdecl & hlt & hlen & hsort & hret).
  exists u, mdecl, idecl, cdecl, pdecl, args, dc.
  split; [exact hdecl|].
  split; [lia|].
  split; [exact hlen|].
  split; [exact hsort|].
  exact hret.
Qed.

End ProjInversionBelow.

(* ========================================================================== *)
(** * 3. The projected argument, at its declared field type                   *)
(* ========================================================================== *)

Section BoundedProj.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hSorts : SortCoherence Σ).
Context (hInj : SortedTypeCtorInjStatement Σ).

Context (hIndLF : ind_telescope_let_free Σ) (hCtorLF : ctor_args_let_free Σ).

(** The length premise the iota rule carries and [cumul_proj] does not.

    A constructor application typed at an APPLIED INDUCTIVE has consumed its
    whole telescope: had it stopped early, the type it landed at would still
    be a product, and a product does not convert to an applied inductive. *)
Theorem construct_args_length_below {n} (gaps : GapsBelow Σ n)
    {Γ ind k u puinst args iargs mdecl idecl cdecl}
    (d : Σ ;;; Γ |- mkApps (tConstruct ind k u) args
                  : mkApps (tInd ind puinst) iargs) :
  typing_size' d < n ->
  declared_constructor Σ (ind, k) mdecl idecl cdecl ->
  #|args| = (ind_npars mdecl + context_assumptions (cstr_args cdecl))%nat.
Proof using wfΣ hSorts hInj hIndLF hCtorLF.
  intros hn declc.
  destruct (construct_spine_of_typing hSorts hInj gaps d hn)
    as (mdecl' & idecl' & cdecl' & T0 & sT0 & declc' & cu & sp & hsc).
  destruct (declared_constructor_uniq declc' declc) as [<- [<- <-]].
  destruct (type_of_constructor_shape (u := u) declc)
    as (Δ & l & heq & hcount & _ & _ & hΔ & _).
  rw heq in sp.
  assert (hass : assumption_context Δ)
    by (rw hΔ; exact (ctor_telescope_assumption hIndLF hCtorLF declc)).
  destruct (arity_spine_ass_split Δ hass (rigid_concl_ind ind u l) sp)
    as [hlen|(na & A & B & e)].
  - rw hlen. exact hcount.
  - exfalso. subst T0.
    pose proof (hsy := sconv_sym hsc).
    exact (sno_conf_ind_prod hInj (sconv_left hsy) (sconv_right hsy)
             (sconv_conv hsy)).
Qed.

(** Type the projected argument at its declared field type. *)
Theorem proj_field_typing_below {n} (gaps : GapsBelow Σ n)
    {Γ ind u puinst args iargs mdecl idecl cdecl j arg}
    (d : Σ ;;; Γ |- mkApps (tConstruct ind 0 u) args
                  : mkApps (tInd ind puinst) iargs) :
  typing_size' d < n ->
  declared_constructor Σ (ind, 0) mdecl idecl cdecl ->
  nth_error args (ind_npars mdecl + j) = Some arg ->
  ∑ fdecl,
    nth_error (cstr_args cdecl) (context_assumptions (cstr_args cdecl) - S j)
      = Some fdecl
    × (Σ ;;; Γ |- arg
         : subst0 (List.rev (firstn (ind_npars mdecl + j) args))
             (subst (inds (inductive_mind ind) u (ind_bodies mdecl))
                (#|ind_params mdecl| + j)
                (subst_instance u (decl_type fdecl)))).
Proof using wfΣ hSorts hInj hIndLF hCtorLF.
  intros hn declc hnth.
  pose proof (hargs := construct_args_length_below gaps d hn declc).
  destruct (construct_at_ind_below hSorts hInj hIndLF hCtorLF gaps d hn declc
              hargs)
    as (sub & l & s0 & cu & heq & hsp & hlenl & hcs & hsub & hcmp & hspine
        & hpars & hidx & _).
  pose proof (hassT := ctor_telescope_assumption hIndLF hCtorLF (u := u) declc).
  pose proof (hassA := hCtorLF _ _ _ _ _ declc).
  pose proof (hassP := ind_params_let_free_of_telescope hIndLF _ _ _
                         (proj1 declc)).
  pose proof (ea := assumption_context_len hassA).
  pose proof (ep := assumption_context_len hassP).
  destruct (PCUICWeakeningEnvTyp.on_declared_inductive (proj1 declc))
    as [oni _].
  pose proof (enp := onNpars oni).
  assert (hjlt : j < context_assumptions (cstr_args cdecl)).
  { apply nth_error_Some_length in hnth. lia. }
  (* the telescope is let-free, so the smashing is the identity *)
  rw (smash_context_assumption_context _ hassT []) in hsub.
  cbn [List.app] in hsub.
  (* the declaration the [j]-th projection is read off *)
  assert (hfd : ∑ fdecl, nth_error (cstr_args cdecl)
                           (context_assumptions (cstr_args cdecl) - S j)
                         = Some fdecl).
  { destruct (nth_error (cstr_args cdecl)
                (context_assumptions (cstr_args cdecl) - S j)) as [fd|] eqn:e.
    - exists fd; reflexivity.
    - exfalso. apply nth_error_None in e. lia. }
  destruct hfd as [fdecl hfdecl].
  exists fdecl.
  split; [exact hfdecl|].
  (* the same declaration, as the constructor's telescope carries it *)
  assert (hnthT : nth_error (ctor_telescope ind mdecl cdecl u)
                    (context_assumptions (cstr_args cdecl) - S j)
                = Some (subst_decl
                          (inds (inductive_mind ind) u (ind_bodies mdecl))
                          (#|ind_params mdecl| + j)
                          (map_decl (subst_instance u) fdecl))).
  { rw /ctor_telescope nth_error_subst_context.
    rw PCUICUnivSubstitutionConv.subst_instance_app_ctx.
    rw nth_error_app_lt; [len; lia|].
    rw nth_error_map hfdecl /=.
    f_equal. f_equal. len. }
  (* and the argument sitting at that entry of the substitution *)
  destruct (subslet_nth_error hsub hnthT) as (t & hnthr & ht & _).
  cbn in ht.
  assert (et : t = arg).
  { rw (nth_error_rev_inv args) in hnthr; [len; lia|].
    rw hargs in hnthr.
    replace (ind_npars mdecl + context_assumptions (cstr_args cdecl) -
             S (context_assumptions (cstr_args cdecl) - S j))%nat
      with (ind_npars mdecl + j)%nat in hnthr by lia.
    rw hnth in hnthr. now noconf hnthr. }
  subst t.
  assert (esk : skipn (S (context_assumptions (cstr_args cdecl) - S j))
                  (List.rev args)
              = List.rev (firstn (ind_npars mdecl + j) args)).
  { rw skipn_rev. f_equal. f_equal. lia. }
  rw esk in ht. exact ht.
Qed.

End BoundedProj.

(* ========================================================================== *)
(** * 4. What each preceding projection contributes                           *)
(* ========================================================================== *)

Section ProjStep.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

(** The parameter substitution of PCUICValidityProj.v. It is a theorem there
    ([PCUICValidityFull]'s [deep_ind_params_subslet]), and it is taken as a
    hypothesis here for the same reason PCUICValidityProj.v takes it: nothing
    below this line needs its proof, and the two proofs of it live downstream. *)
Context (hIndParams : IndParamsStatement (Σ := Σ)).

(** A projection of a value of the record type is typed at the stored
    projection type, instantiated by that value and the parameters. This is
    [type_Proj] with its sorting premise discharged by
    PCUICValidityProj.validity_Proj; nothing here is new, and it is stated so
    that the step below can be read off it. *)
Theorem proj_typed {Γ} {pr : projection} {c u args mdecl idecl cdecl pdecl} :
  declared_projection Σ pr mdecl idecl cdecl pdecl ->
  Σ ;;; Γ |- c : mkApps (tInd pr.(proj_ind) u) args ->
  #|args| = ind_npars mdecl ->
  Σ ;;; Γ |- tProj pr c : subst0 (c :: List.rev args) pdecl.(proj_type)@[u].
Proof using wfΣ hIndParams.
  intros hd hc hlen.
  destruct (validity_Proj (Σ := Σ) projection_type_valid hIndParams
              (typing_wf_local hc) hd hc hlen) as (_ & s & hs & _).
  exact (type_Proj Σ Γ pr c u mdecl idecl cdecl pdecl args s hd hc hlen hs).
Qed.

(** Identify field types with stored projection types by index induction. *)
Theorem proj_step_conv {Γ} {pr : projection} {uc cargs u args mdecl idecl cdecl
                        pdecl a} :
  declared_projection Σ pr mdecl idecl cdecl pdecl ->
  Σ ;;; Γ |- mkApps (tConstruct pr.(proj_ind) 0 uc) cargs
           : mkApps (tInd pr.(proj_ind) u) args ->
  #|args| = ind_npars mdecl ->
  nth_error cargs (pr.(proj_npars) + pr.(proj_arg)) = Some a ->
  cumulSpec0 typing Σ Γ Conv
    (tProj pr (mkApps (tConstruct pr.(proj_ind) 0 uc) cargs)) a
    (subst0 (mkApps (tConstruct pr.(proj_ind) 0 uc) cargs :: List.rev args)
       pdecl.(proj_type)@[u]).
Proof using wfΣ hIndParams.
  intros hd hc hlen hnth.
  exact (cumul_proj typing Σ Γ Conv pr cargs uc a _
           (proj_typed hd hc hlen) hnth).
Qed.

End ProjStep.

(* ========================================================================== *)
(** * 5. The two substitutions, related                                       *)
(* ========================================================================== *)

Section BoundedProjWalk.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hSorts : SortCoherence Σ).
Context (hInj : SortedTypeCtorInjStatement Σ).

Context (hIndLF : ind_telescope_let_free Σ) (hCtorLF : ctor_args_let_free Σ).
Context (hIndParams : IndParamsStatement (Σ := Σ)).

(** Walk constructor arguments against projections in the declared context. *)
Theorem proj_args_conv_subslet2_below {nb} (gaps : GapsBelow Σ nb)
    {Γ ind uc u cargs args' mdecl idecl cdecl}
    (d : Σ ;;; Γ |- mkApps (tConstruct ind 0 uc) cargs
                  : mkApps (tInd ind u) args') :
  typing_size' d < nb ->
  declared_constructor Σ (ind, 0) mdecl idecl cdecl ->
  #|args'| = ind_npars mdecl ->
  #|ind_projs idecl| = #|cstr_args cdecl| ->
  forall j, j <= #|cstr_args cdecl| ->
  conv_subslet2 (Σ := Σ) Γ
    (List.rev (firstn (ind_npars mdecl + j) cargs)
       ++ inds (inductive_mind ind) uc (ind_bodies mdecl))
    (map (subst0 [mkApps (tConstruct ind 0 uc) cargs])
         (projs ind (ind_npars mdecl) j)
       ++ List.rev args' ++ inds (inductive_mind ind) u (ind_bodies mdecl))
    ((arities_context (ind_bodies mdecl) ,,, ind_params mdecl
      ,,, skipn (#|cstr_args cdecl| - j) (cstr_args cdecl))@[uc])
    ((arities_context (ind_bodies mdecl) ,,, ind_params mdecl
      ,,, skipn (#|cstr_args cdecl| - j) (cstr_args cdecl))@[u]).
Proof using wfΣ hSorts hInj hIndLF hCtorLF hIndParams.
  intros hn declc hlenp hprojslen.
  pose proof (wfΓ := typing_wf_local d).
  pose proof (hargs := construct_args_length_below hSorts hInj hIndLF hCtorLF
                         gaps d hn declc).
  pose proof (hassA := hCtorLF _ _ _ _ _ declc).
  pose proof (hassP := ind_params_let_free_of_telescope hIndLF _ _ _
                         (proj1 declc)).
  pose proof (ea := assumption_context_len hassA).
  pose proof (ep := assumption_context_len hassP).
  destruct (PCUICWeakeningEnvTyp.on_declared_inductive (proj1 declc))
    as [oni _].
  pose proof (enp := onNpars oni).
  destruct (construct_at_ind_below hSorts hInj hIndLF hCtorLF gaps d hn declc
              hargs)
    as (sub & l & s0 & cu & heqc & hsp & hlenl & hcs & hsub & hcmp & hspine
        & hpars & hidx & _).
  destruct (hIndParams Γ ind mdecl idecl u
              (mkApps (tConstruct ind 0 uc) cargs) args' (proj1 declc) d hlenp)
    as [cu' hsubp].
  assert (look : lookup_env Σ.1 (inductive_mind ind)
                 = Some (InductiveDecl mdecl)).
  { pose proof (hd := declc.p1.p1).
    unshelve eapply declared_minductive_to_gen in hd; tea. }
  (* the two let-freeness restrictions, in the two forms this proof uses *)
  assert (esm : forall v : Instance.t,
                  smash_context [] ((ind_params mdecl)@[v])
                  = (ind_params mdecl)@[v]).
  { intro v.
    exact (smash_context_assumption_context _
             (assumption_context_subst_instance v _ hassP) []). }
  assert (ecl : forall (s : list term) (k : nat) (v : Instance.t),
                  subst_context s k ((ind_params mdecl)@[v])
                  = (ind_params mdecl)@[v]).
  { intros s k v. apply closed_ctx_subst. rw closedn_subst_instance_context.
    exact (declared_inductive_closed_params (proj1 declc)). }
  assert (efa : firstn (ind_npars mdecl) args' = args')
    by (apply firstn_all2; lia).
  (* the PARAMETER half, which is where the walk starts: the constructor's own
     parameters against the assigned type's, at the two instances, over the
     [inds] substitution the declaration's arities need *)
  assert (hbase : conv_subslet2 (Σ := Σ) Γ
      (List.rev (firstn (ind_npars mdecl) cargs)
         ++ inds (inductive_mind ind) uc (ind_bodies mdecl))
      (List.rev args' ++ inds (inductive_mind ind) u (ind_bodies mdecl))
      ((arities_context (ind_bodies mdecl) ,,, ind_params mdecl)@[uc])
      ((arities_context (ind_bodies mdecl) ,,, ind_params mdecl)@[u])).
  { assert (hsrp : subslet Σ Γ (List.rev (firstn (ind_npars mdecl) args'))
                     ((ind_params mdecl)@[u])).
    { rw efa -(esm u). exact hsubp. }
    pose proof (hpar2 := construct_params_conv_subslet2_below hSorts hInj
                           hIndLF hCtorLF gaps d hn declc hargs hsrp).
    rw efa in hpar2.
    pose proof (hinds := conv_subslet2_inds (Γ := Γ) (proj1 declc) cu cu'
                           hcmp wfΓ).
    assert (hpar2' : conv_subslet2 (Σ := Σ) Γ
                       (List.rev (firstn (ind_npars mdecl) cargs))
                       (List.rev args')
                       (subst_context
                          (inds (inductive_mind ind) uc (ind_bodies mdecl)) 0
                          ((ind_params mdecl)@[uc]))
                       (subst_context
                          (inds (inductive_mind ind) u (ind_bodies mdecl)) 0
                          ((ind_params mdecl)@[u])))
      by (rw !ecl; exact hpar2).
    pose proof (h := conv_subslet2_app _ _ _ _ hpar2' hinds).
    rw !PCUICUnivSubstitutionConv.subst_instance_app_ctx. exact h. }
  pose proof (wfΘf := ctor_decl_wf_local declc).
  intro j. induction j as [|j IH]; intro hj.
  1:{ cbn [projs map]. rw Nat.add_0_r Nat.sub_0_r skipn_all.
      cbn [List.app]. exact hbase. }
  specialize (IH ltac:(lia)).
  assert (hjlt : j < #|cstr_args cdecl|) by lia.
  (* the field declaration, and the argument that fills it *)
  destruct (nth_error (cstr_args cdecl) (#|cstr_args cdecl| - S j))
    as [fdecl|] eqn:hfd.
  2:{ exfalso. apply nth_error_None in hfd. lia. }
  destruct (nth_error cargs (ind_npars mdecl + j)) as [aj|] eqn:haj.
  2:{ exfalso. apply nth_error_None in haj. lia. }
  assert (hskip : skipn (#|cstr_args cdecl| - S j) (cstr_args cdecl)
                = fdecl :: skipn (#|cstr_args cdecl| - j) (cstr_args cdecl)).
  { rw (skipn_nth_error_cons _ _ _ hfd). do 2 f_equal. lia. }
  assert (hdb : decl_body fdecl = None)
    by exact (nth_error_assumption_context _ _ _ hassA hfd).
  destruct fdecl as [na [b|] ty]; [discriminate hdb|]. cbn in hskip.
  (* the declaration's own context at this index, and the field's sorting *)
  pose proof (wfSj := All_local_env_app_skipn
                        (Γ := arities_context (ind_bodies mdecl)
                              ,,, ind_params mdecl)
                        (Δ := cstr_args cdecl)
                        (#|cstr_args cdecl| - S j) wfΘf).
  rw hskip in wfSj.
  pose proof (wfj := All_local_env_app_skipn
                       (Γ := arities_context (ind_bodies mdecl)
                             ,,, ind_params mdecl)
                       (Δ := cstr_args cdecl)
                       (#|cstr_args cdecl| - j) wfΘf).
  destruct (All_local_env_tip wfSj) as [_ hjt].
  destruct hjt as (_ & sB & hty & _). cbn in hty.
  assert (eprojs : forall w,
             map (subst0 [w]) (projs ind (ind_npars mdecl) (S j))
             = tProj (mkProjection ind (ind_npars mdecl) j) w
               :: map (subst0 [w]) (projs ind (ind_npars mdecl) j)).
  { intro w. cbn [projs List.map]. f_equal. cbn.
    rw Nat.sub_diag /= lift0_id. reflexivity. }
  assert (htyj : (Σ.1, ind_universes mdecl) ;;;
                 arities_context (ind_bodies mdecl) ,,, ind_params mdecl
                 ,,, skipn (#|cstr_args cdecl| - j) (cstr_args cdecl)
                 |- ty : tSort sB)
    by exact hty.
  (* both substitutions grow at the head, which is where [subslet] takes the
     new entry *)
  rw hskip eprojs.
  replace (ind_npars mdecl + S j)%nat with (S (ind_npars mdecl + j))%nat
    by lia.
  rw (firstn_S_nth _ _ _ haj) List.rev_app_distr.
  cbn [List.rev List.app].
  refine (conv_subslet2_ass Γ _ _ _ _ na na (ty@[uc]) (ty@[u]) aj
            (tProj (mkProjection ind (ind_npars mdecl) j)
               (mkApps (tConstruct ind 0 uc) cargs)) IH _ _ _).
  (* the LEFT entry: the argument at the DECLARED field type *)
  1:{ destruct (proj_field_typing_below hSorts hInj hIndLF hCtorLF gaps d hn
                  declc haj) as (fd & hfd' & hajty).
      rw ea hfd in hfd'. noconf hfd'.
      rw subst_app_simpl.
      replace (0 + #|List.rev (firstn (ind_npars mdecl + j) cargs)|)%nat
        with (#|ind_params mdecl| + j)%nat
        by (rw List.length_rev length_firstn; lia).
      exact hajty. }
  (* the RIGHT entry: the projection at the STORED projection type, which
     Conversion/PCUICNormalRecord.declared_projection_domain identifies with
     the same declared field type under the projections *)
  1:{ destruct (nth_error (ind_projs idecl) j) as [pd|] eqn:hpd.
      2:{ exfalso. apply nth_error_None in hpd. lia. }
      assert (hdp : declared_projection Σ (mkProjection ind (ind_npars mdecl) j)
                      mdecl idecl cdecl pd).
      { split; [|split]; [exact declc|exact hpd|reflexivity]. }
      pose proof (hdom := declared_projection_domain
                            (w := mkApps (tConstruct ind 0 uc) cargs)
                            hdp hassP hassA cu' hlenp hpd hfd).
      cbn [proj_ind decl_type] in hdom.
      rw -hdom.
      exact (proj_typed hIndParams hdp d hlenp). }
  (* and the conversion between them, which is [cumul_proj] at the index the
     relation prescribes *)
  destruct (nth_error (ind_projs idecl) j) as [pd|] eqn:hpd.
  2:{ exfalso. apply nth_error_None in hpd. lia. }
  assert (hdp : declared_projection Σ (mkProjection ind (ind_npars mdecl) j)
                  mdecl idecl cdecl pd).
  { split; [|split]; [exact declc|exact hpd|reflexivity]. }
  pose proof (hdom := declared_projection_domain
                        (w := mkApps (tConstruct ind 0 uc) cargs)
                        hdp hassP hassA cu' hlenp hpd hfd).
  cbn [proj_ind decl_type] in hdom.
  pose proof (hstep := proj_step_conv hIndParams hdp d hlenp haj).
  rw hdom in hstep.
  pose proof (hcv := decl_term_conv_subst
                       (arities_context (ind_bodies mdecl) ,,, ind_params mdecl
                        ,,, skipn (#|cstr_args cdecl| - j) (cstr_args cdecl))
                       look wfj htyj cu cu' hcmp wfΓ IH).
  pose proof (hA0 := decl_term_typed_subst
                       (arities_context (ind_bodies mdecl) ,,, ind_params mdecl
                        ,,, skipn (#|cstr_args cdecl| - j) (cstr_args cdecl))
                       look cu wfΓ htyj (conv_subslet2_left IH)).
  cbn in hcv, hA0.
  eapply cumul_Cumul;
    [eapply cumul_Sym; exact hstep|exact hA0|eapply cumul_Sym; exact hcv].
Qed.

End BoundedProjWalk.

(* ========================================================================== *)
(** * 6. The projected argument at the stored projection type                 *)
(* ========================================================================== *)

Section BoundedProjRhs.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hSorts : SortCoherence Σ).
Context (hInj : SortedTypeCtorInjStatement Σ).

Context (hIndLF : ind_telescope_let_free Σ) (hCtorLF : ctor_args_let_free Σ).
Context (hIndParams : IndParamsStatement (Σ := Σ)).

(** [proj_arg_typing_stmt] of PCUICIotaTyping.v, at a bound. *)
Theorem proj_arg_typing_below {nb} (gaps : GapsBelow Σ nb)
    {Γ} {pr : projection} {uc u cargs args' mdecl idecl cdecl pdecl arg}
    (d : Σ ;;; Γ |- mkApps (tConstruct pr.(proj_ind) 0 uc) cargs
                  : mkApps (tInd pr.(proj_ind) u) args') :
  typing_size' d < nb ->
  declared_projection Σ pr mdecl idecl cdecl pdecl ->
  #|args'| = ind_npars mdecl ->
  nth_error cargs (pr.(proj_npars) + pr.(proj_arg)) = Some arg ->
  Σ ;;; Γ |- arg
    : subst0 (mkApps (tConstruct pr.(proj_ind) 0 uc) cargs :: List.rev args')
        pdecl.(proj_type)@[u].
Proof using wfΣ hSorts hInj hIndLF hCtorLF hIndParams.
  intros hn declp hlenp hnth.
  pose proof (declc := PCUICGlobalEnv.declared_projection_constructor' declp).
  pose proof (hpd := proj1 (proj2 declp)).
  pose proof (enpars := proj2 (proj2 declp)).
  pose proof (wfΓ := typing_wf_local d).
  pose proof (hassA := hCtorLF _ _ _ _ _ declc).
  pose proof (hassP := ind_params_let_free_of_telescope hIndLF _ _ _
                         (proj1 declc)).
  pose proof (ea := assumption_context_len hassA).
  pose proof (ep := assumption_context_len hassP).
  destruct (PCUICWeakeningEnvTyp.on_declared_inductive (proj1 declc))
    as [oni _].
  pose proof (enp := onNpars oni).
  pose proof (hargs := construct_args_length_below hSorts hInj hIndLF hCtorLF
                         gaps d hn declc).
  (* a record has as many projections as it has fields *)
  destruct (PCUICWeakeningEnvTyp.on_declared_projection declp)
    as [[_ hctors] [[[_ onps] _] _]].
  pose proof (hprojslen0 := on_projs_all _ _ _ _ _ _ onps).
  assert (hprojslen : #|ind_projs idecl| = #|cstr_args cdecl|)
    by (rw hprojslen0 ea; reflexivity).
  assert (hjlt : pr.(proj_arg) < #|cstr_args cdecl|)
    by (pose proof (nth_error_Some_length hpd); lia).
  pose proof (walk := proj_args_conv_subslet2_below hSorts hInj hIndLF hCtorLF
                        hIndParams gaps d hn declc hlenp hprojslen
                        pr.(proj_arg) ltac:(lia)).
  (* the field declaration this projection is read off *)
  destruct (nth_error (cstr_args cdecl) (#|cstr_args cdecl| - S pr.(proj_arg)))
    as [fdecl|] eqn:hfd.
  2:{ exfalso. apply nth_error_None in hfd. lia. }
  assert (hdb : decl_body fdecl = None)
    by exact (nth_error_assumption_context _ _ _ hassA hfd).
  destruct fdecl as [na [b|] ty]; [discriminate hdb|].
  pose proof (wfΘf := ctor_decl_wf_local declc).
  assert (hskip : skipn (#|cstr_args cdecl| - S pr.(proj_arg))
                    (cstr_args cdecl)
                = {| decl_name := na; decl_body := None; decl_type := ty |}
                  :: skipn (#|cstr_args cdecl| - pr.(proj_arg))
                       (cstr_args cdecl)).
  { rw (skipn_nth_error_cons _ _ _ hfd). do 2 f_equal. lia. }
  pose proof (wfSj := All_local_env_app_skipn
                        (Γ := arities_context (ind_bodies mdecl)
                              ,,, ind_params mdecl)
                        (Δ := cstr_args cdecl)
                        (#|cstr_args cdecl| - S pr.(proj_arg)) wfΘf).
  rw hskip in wfSj.
  pose proof (wfj := All_local_env_app_skipn
                       (Γ := arities_context (ind_bodies mdecl)
                             ,,, ind_params mdecl)
                       (Δ := cstr_args cdecl)
                       (#|cstr_args cdecl| - pr.(proj_arg)) wfΘf).
  destruct (All_local_env_tip wfSj) as [_ hjt].
  destruct hjt as (_ & sB & hty & _). cbn in hty.
  assert (htyj : (Σ.1, ind_universes mdecl) ;;;
                 arities_context (ind_bodies mdecl) ,,, ind_params mdecl
                 ,,, skipn (#|cstr_args cdecl| - pr.(proj_arg))
                       (cstr_args cdecl)
                 |- ty : tSort sB)
    by exact hty.
  assert (look : lookup_env Σ.1 (inductive_mind pr.(proj_ind))
                 = Some (InductiveDecl mdecl)).
  { pose proof (hd := declc.p1.p1).
    unshelve eapply declared_minductive_to_gen in hd; tea. }
  destruct (construct_at_ind_below hSorts hInj hIndLF hCtorLF gaps d hn declc
              hargs) as (sub & l & s0 & cu & _ & _ & _ & _ & _ & hcmp & _).
  destruct (hIndParams Γ pr.(proj_ind) mdecl idecl u
              (mkApps (tConstruct pr.(proj_ind) 0 uc) cargs) args'
              (proj1 declc) d hlenp) as [cu' hsubp].
  assert (haj : nth_error cargs (ind_npars mdecl + pr.(proj_arg)) = Some arg)
    by (rw enpars; exact hnth).
  (* the argument at the declared field type, over the walk's substitution *)
  destruct (proj_field_typing_below hSorts hInj hIndLF hCtorLF gaps d hn declc
              haj) as (fd & hfd' & hajty).
  rw ea hfd in hfd'. noconf hfd'.
  assert (hA : Σ ;;; Γ |- arg
             : subst0 (List.rev (firstn (ind_npars mdecl + pr.(proj_arg)) cargs)
                       ++ inds (inductive_mind pr.(proj_ind)) uc
                            (ind_bodies mdecl)) (ty@[uc])).
  { rw subst_app_simpl.
    replace (0 + #|List.rev (firstn (ind_npars mdecl + pr.(proj_arg)) cargs)|)%nat
      with (#|ind_params mdecl| + pr.(proj_arg))%nat
      by (rw List.length_rev length_firstn; lia).
    exact hajty. }
  (* and the move to the projections' substitution, at the other instance *)
  pose proof (hcv := decl_term_conv_subst
                       (arities_context (ind_bodies mdecl) ,,, ind_params mdecl
                        ,,, skipn (#|cstr_args cdecl| - pr.(proj_arg))
                              (cstr_args cdecl))
                       look wfj htyj cu cu' hcmp wfΓ walk).
  pose proof (hA0 := decl_term_typed_subst
                       (arities_context (ind_bodies mdecl) ,,, ind_params mdecl
                        ,,, skipn (#|cstr_args cdecl| - pr.(proj_arg))
                              (cstr_args cdecl))
                       look cu wfΓ htyj (conv_subslet2_left walk)).
  pose proof (hA1 := decl_term_typed_subst
                       (arities_context (ind_bodies mdecl) ,,, ind_params mdecl
                        ,,, skipn (#|cstr_args cdecl| - pr.(proj_arg))
                              (cstr_args cdecl))
                       look cu' wfΓ htyj (conv_subslet2_right walk)).
  cbn in hcv, hA0, hA1.
  (* the two sides are sorted at the two INSTANCES of one declared sort, and
     the conversion is indexed at the left one *)
  assert (hA1' : Σ ;;; Γ
               |- subst0 (map (subst0 [mkApps (tConstruct pr.(proj_ind) 0 uc)
                                         cargs])
                            (projs pr.(proj_ind) (ind_npars mdecl)
                               pr.(proj_arg))
                          ++ List.rev args'
                          ++ inds (inductive_mind pr.(proj_ind)) u
                               (ind_bodies mdecl)) (ty@[u])
               : tSort (subst_instance_sort uc sB)).
  { eapply type_Cumul;
      [exact hA1
      |apply type_Sort; [exact wfΓ|exact (typing_wf_sort wfΣ hA0)]|].
    apply cumul_Sort;
      [exact wfΓ|exact (typing_wf_sort wfΣ hA1)
      |exact (typing_wf_sort wfΣ hA0)|].
    exact (compare_sort_instances_agree (φ := Σ) sB
             (cmp_universe_instance_sym _ _ _ _ hcmp)). }
  pose proof (hdom := declared_projection_domain
                        (w := mkApps (tConstruct pr.(proj_ind) 0 uc) cargs)
                        declp hassP hassA cu' hlenp hpd hfd).
  cbn [decl_type] in hdom.
  rw hdom.
  exact (type_Cumul Σ Γ arg _ _ (subst_instance_sort uc sB) hA hA1' hcv).
Qed.

(** The form the [cumul_proj] case of Conversion/PCUICCumulTyping.cumul_typing
    uses. The rule hands it the projection's typing, whose [typing_size'] is
    under the node's [PCUICCumulSize.cumul_size], and everything above stays
    under that bound. *)
Theorem proj_rhs_typing_below {nb} (gaps : GapsBelow Σ nb)
    {Γ} {pr : projection} {uc cargs arg T}
    (d : Σ ;;; Γ |- tProj pr (mkApps (tConstruct pr.(proj_ind) 0 uc) cargs)
                  : T) :
  typing_size' d < nb ->
  nth_error cargs (pr.(proj_npars) + pr.(proj_arg)) = Some arg ->
  Σ ;;; Γ |- arg : T.
Proof using wfΣ hSorts hInj hIndLF hCtorLF hIndParams.
  intros hn hnth.
  destruct (inversion_Proj_below d hn)
    as (u & mdecl & idecl & cdecl & pdecl & args' & dc & declp & hlt & hlen
        & _ & hret).
  apply hret.
  exact (proj_arg_typing_below gaps dc hlt declp hlen hnth).
Qed.

(** And [ProjRhsStatement] itself, from unbounded endpoint typing, so that the
    two routes stand side by side as they do for relevant iota and for the
    match congruence. *)
Corollary proj_rhs_of_endpoint : CumulTypingStatement Σ -> ProjRhsStatement Σ.
Proof using wfΣ hSorts hInj hIndLF hCtorLF hIndParams.
  intros ept Γ pr cargs uc arg T hproj hnth.
  exact (proj_rhs_typing_below
           (gaps_below_of_cumul_typing ept (S (typing_size' hproj)))
           hproj (le_n _) hnth).
Qed.

End BoundedProjRhs.
