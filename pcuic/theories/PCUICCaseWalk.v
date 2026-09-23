(* Distributed under the terms of the MIT license. *)
(** Reading the two-sided walk down a declared telescope.

    [cumul_ctx_inst] compares two argument lists along ONE telescope, each
    pair at the type that telescope prescribes once the left-hand arguments
    so far have been substituted into it. It is what [cumul_Case] pins its
    predicate's parameter and index comparisons to, and what the two
    [case_side_conditions] walk with their [ctx_inst].

    Two readings of that walk are needed, and both are unconditional: as a
    [conv_arity_spine], which is the walk seen as a spine and is what a
    congruence at an application of the inductive consumes, and as a
    [conv_subslet2] over the declared context at the two instances, which is
    what the transports between the two predicate contexts consume. Each
    reading is the telescope's induction with one constructor per step; the
    substitution reading additionally takes the two [ctx_inst]s, since
    [conv_subslet2] carries a typing on each side and the walk carries
    none. *)

From Stdlib Require Import ssreflect ssrbool.
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICEquality
  PCUICContextSubst PCUICSubslet PCUICSubstitution PCUICClosed
  PCUICSigmaCalculus PCUICValidity PCUICValidityCase
  PCUICCasePredicate PCUICInduction PCUICIndSpine PCUICTypeJoin
  PCUICAbstractInstance PCUICValidityProj PCUICProjTypeValid.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr PCUICWeakeningEnvTyp
  PCUICUnivSubstitutionTyp PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICChainProdInj.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

Section Walk.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Abbreviation spec := (fun Δ x y z => @cumulSpec0 cf typing Σ Δ Conv x y z).

(** The walk down a let-free telescope IS a spine down it, with the two
    argument lists on the two sides. The telescope is given in walk order, so
    its reversal is the context the products are built from; the left-hand
    spine supplies the product sortings [conv_arity_spine] stores, and the
    trailing arguments [aa] are left alone. The recursion goes through a
    SUBSTITUTED telescope, so it is on the length rather than on the list. *)
Lemma conv_arity_spine_of_walk {Γ} n (Ξ : list context_decl) :
  #|Ξ| <= n ->
  assumption_context (List.rev Ξ) ->
  forall T0 args args' aa T',
  cumul_ctx_inst spec Γ args args' Ξ ->
  arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn (List.rev Ξ) T0) (args ++ aa) T' ->
  conv_arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn (List.rev Ξ) T0)
    (args ++ aa) (args' ++ aa) T'.
Proof using Type.
  revert Ξ. induction n as [n IHn] using Wf_nat.lt_wf_rect.
  intros Ξ hn hass T0 args args' aa T' hw sp.
  destruct Ξ as [|d Ξ0].
  - depelim hw. cbn in sp |- *. exact (conv_arity_spine_refl sp).
  - cbn in hn.
    cbn [List.rev] in hass, sp |- *.
    destruct (assumption_context_app _ _ hass) as [hass0 hassd].
    pose proof (eb := assumption_context_hd _ _ hassd).
    destruct d as [na [b|] A]; [discriminate eb|]. clear eb.
    depelim hw.
    rw it_mkProd_or_LetIn_app in sp |- *.
    cbn [it_mkProd_or_LetIn fold_left mkProd_or_LetIn
         decl_body decl_type decl_name] in sp |- *.
    cbn [List.app] in sp |- *.
    depelim sp.
    econstructor; [exact t|exact c|].
    rw /subst1 subst_it_mkProd_or_LetIn in sp |- *.
    assert (erev : List.rev (subst_telescope [i] 0 Ξ0)
                   = subst_context [i] 0 (List.rev Ξ0)).
    { rw -(List.rev_involutive Ξ0) subst_telescope_subst_context
         !List.rev_involutive. reflexivity. }
    rw -erev in sp |- *.
    refine (IHn #|Ξ0| _ (subst_telescope [i] 0 Ξ0) _ _ _ _ _ _ _ hw sp).
    + lia.
    + rw (subst_telescope_length [i] 0 Ξ0). lia.
    + rw erev. exact (assumption_context_subst_ctx _ _ _ hass0).
Qed.

(** The same walk as a substitution relation over the declared context at the
    two instances. [conv_subslet2] carries a typing on each side, which the
    walk does not, so the two [ctx_inst]s are taken as well: the left one
    types the left arguments along the left telescope and the right one the
    right arguments along the right telescope, which is exactly the pair of
    typings each step of [conv_subslet2] asks for. *)
Lemma conv_subslet2_of_walk {Γ} n (Ξ Ξ' : list context_decl) :
  #|Ξ| <= n ->
  assumption_context (List.rev Ξ) -> assumption_context (List.rev Ξ') ->
  #|Ξ| = #|Ξ'| ->
  forall args args',
  cumul_ctx_inst spec Γ args args' Ξ ->
  ctx_inst (typing Σ) Γ args Ξ ->
  ctx_inst (typing Σ) Γ args' Ξ' ->
  conv_subslet2 (Σ := Σ) Γ (List.rev args) (List.rev args')
    (List.rev Ξ) (List.rev Ξ').
Proof using Type.
  revert Ξ Ξ'. induction n as [n IHn] using Wf_nat.lt_wf_rect.
  intros Ξ Ξ' hn hass hass' elen args args' hw hi hi'.
  destruct Ξ as [|d Ξ0].
  - destruct Ξ' as [|d' Ξ0']; [|discriminate elen].
    depelim hw. depelim hi. depelim hi'. constructor.
  - destruct Ξ' as [|d' Ξ0']; [discriminate elen|].
    cbn in hn, elen.
    cbn [List.rev] in hass, hass' |- *.
    destruct (assumption_context_app _ _ hass) as [hass0 hassd].
    destruct (assumption_context_app _ _ hass') as [hass0' hassd'].
    pose proof (eb := assumption_context_hd _ _ hassd).
    destruct d as [na [b|] A]; [discriminate eb|]. clear eb.
    pose proof (eb' := assumption_context_hd _ _ hassd').
    destruct d' as [na' [b'|] A']; [discriminate eb'|]. clear eb'.
    depelim hw. depelim hi. depelim hi'.
    assert (erev : List.rev (subst_telescope [i] 0 Ξ0)
                   = subst_context [i] 0 (List.rev Ξ0)).
    { rw -(List.rev_involutive Ξ0) subst_telescope_subst_context
         !List.rev_involutive. reflexivity. }
    assert (erev' : List.rev (subst_telescope [i'] 0 Ξ0')
                    = subst_context [i'] 0 (List.rev Ξ0')).
    { rw -(List.rev_involutive Ξ0') subst_telescope_subst_context
         !List.rev_involutive. reflexivity. }
    (* the outermost declaration, which the two heads instantiate *)
    assert (hhead : conv_subslet2 (Σ := Σ) Γ [i] [i']
                      [vass na A] [vass na' A']).
    { refine (conv_subslet2_ass Γ [] [] [] [] na na' A A' i i'
                (conv_subslet2_nil Γ) _ _ _); rw subst_empty; assumption. }
    (* and the rest, at the substituted telescopes *)
    pose proof (ih := IHn #|Ξ0| ltac:(lia) (subst_telescope [i] 0 Ξ0)
                        (subst_telescope [i'] 0 Ξ0')
                        ltac:(rw (subst_telescope_length [i] 0 Ξ0); lia)
                        ltac:(rw erev;
                              exact (assumption_context_subst_ctx _ _ _ hass0))
                        ltac:(rw erev';
                              exact (assumption_context_subst_ctx _ _ _ hass0'))
                        ltac:(rw !subst_telescope_length; lia)
                        _ _ hw hi hi').
    rw erev erev' in ih.
    cbn [List.rev].
    exact (conv_subslet2_app (List.rev Ξ0) (List.rev Ξ0')
             [vass na A] [vass na' A'] ih hhead).
Qed.

(** The two readings at the form the case rule hands them in: the telescope
    is the reversal of a DECLARED context, which is how [cumul_Case] and the
    [ctx_inst] of [case_side_conditions] both write it. *)
Corollary conv_arity_spine_of_walk_ctx {Γ} (Δ : context) {T0 args args' aa T'} :
  assumption_context Δ ->
  cumul_ctx_inst spec Γ args args' (List.rev Δ) ->
  arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ T0) (args ++ aa) T' ->
  conv_arity_spine (Σ := Σ) Γ (it_mkProd_or_LetIn Δ T0)
    (args ++ aa) (args' ++ aa) T'.
Proof using Type.
  intros hass hw sp.
  pose proof (h := conv_arity_spine_of_walk #|List.rev Δ| (List.rev Δ) (le_n _)
                     ltac:(rw List.rev_involutive; exact hass)
                     T0 args args' aa T'
                     hw ltac:(rw List.rev_involutive; exact sp)).
  rw List.rev_involutive in h. exact h.
Qed.

Corollary conv_subslet2_of_walk_ctx {Γ} (Δ Δ' : context) {args args'} :
  assumption_context Δ -> assumption_context Δ' -> #|Δ| = #|Δ'| ->
  cumul_ctx_inst spec Γ args args' (List.rev Δ) ->
  ctx_inst (typing Σ) Γ args (List.rev Δ) ->
  ctx_inst (typing Σ) Γ args' (List.rev Δ') ->
  conv_subslet2 (Σ := Σ) Γ (List.rev args) (List.rev args') Δ Δ'.
Proof using Type.
  intros hass hass' elen hw hi hi'.
  pose proof (h := conv_subslet2_of_walk #|List.rev Δ| (List.rev Δ)
                     (List.rev Δ') (le_n _)
                     ltac:(rw List.rev_involutive; exact hass)
                     ltac:(rw List.rev_involutive; exact hass')
                     ltac:(rw !List.length_rev; exact elen)
                     _ _ hw hi hi').
  rw !List.rev_involutive in h. exact h.
Qed.

End Walk.

Section IndApp.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hIndLF : ind_telescope_let_free Σ).

Abbreviation spec := (fun Δ x y z => @cumulSpec0 cf typing Σ Δ Conv x y z).

(** The scrutinee's two types, related. The walk is the one [cumul_Case]
    carries, down the inductive's declared telescope at the left predicate's
    instance, and the [ctx_inst] is the left side condition's; reading the
    walk as a spine down the declared ARITY and heading it with [cumul_Ind]
    gives the conversion at the inductive's declared sort, which is where the
    arity's spine lands. *)
Lemma ind_app_conv_of_walk {Γ ind mdecl idecl u u' args args'} :
  declared_inductive Σ ind mdecl idecl ->
  wf_local Σ Γ ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  consistent_instance_ext Σ (ind_universes mdecl) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  ctx_inst (typing Σ) Γ args
    (List.rev ((ind_params mdecl ,,, ind_indices idecl)@[u])) ->
  cumul_ctx_inst spec Γ args args'
    (List.rev ((ind_params mdecl ,,, ind_indices idecl)@[u])) ->
  @cumulSpec0 cf typing Σ Γ Conv
    (mkApps (tInd ind u) args) (mkApps (tInd ind u') args')
    (tSort ((ind_sort idecl)@[u])).
Proof using wfΣ hIndLF.
  intros decli wfΓ cu cu' hui hi hw.
  pose proof (wfΞ := ind_params_indices_wf_local decli).
  pose proof (hass := hIndLF _ _ _ decli).
  assert (hassu : assumption_context
                    ((ind_params mdecl ,,, ind_indices idecl)@[u]))
    by exact (assumption_context_subst_instance _ _ hass).
  pose proof (wfΔ := ind_telescope_wf_local decli cu wfΞ wfΓ).
  destruct (ctx_inst_spine_subst wfΔ hi) as [sub hsub].
  pose proof (asp := arity_spine_it_mkProd_or_LetIn_sort
                       (ind_sort_wf decli cu wfΓ) hsub).
  assert (asp' : arity_spine (Σ := Σ) Γ
                   (it_mkProd_or_LetIn
                      ((ind_params mdecl ,,, ind_indices idecl)@[u])
                      (tSort ((ind_sort idecl)@[u])))
                   (args ++ []) (tSort ((ind_sort idecl)@[u])))
    by (rw app_nil_r; exact asp).
  pose proof (hcas := conv_arity_spine_of_walk_ctx
                        ((ind_params mdecl ,,, ind_indices idecl)@[u])
                        hassu hw asp').
  rw !app_nil_r in hcas.
  refine (cumul_mkApps_conv_arity_spine hcas _ _ _).
  rw -(ind_type_arity decli).
  exact (cumul_Ind typing Σ Γ Conv ind u u' mdecl idecl wfΓ decli cu cu' hui).
Qed.

(** The predicate context is well formed in the DECLARATION's own environment,
    parameters included. This is [PCUICProjTypeValid.wf_projection_context_gen]
    with the indices kept: the [as] binder's type is the inductive applied to
    the whole telescope's own variables, which is typed by the telescope's
    spine against its own [to_extended_list]
    ([PCUICProjTypeValid.spine_subst_smash_inv]) at the abstract instance. The
    let-freeness of the telescope is what makes the smashing and the
    let-expansion in [ind_predicate_context] disappear, so that the context is
    the telescope with one declaration on top. *)
Lemma wf_ind_predicate_context_gen {ind mdecl idecl} :
  declared_inductive Σ ind mdecl idecl ->
  wf_local (Σ.1, ind_universes mdecl)
    (ind_params mdecl ,,, ind_predicate_context ind mdecl idecl).
Proof using wfΣ hIndLF.
  intro decli.
  pose proof (hass := hIndLF _ _ _ decli).
  destruct (assumption_context_app _ _ hass) as [hassi hassp].
  destruct (on_declared_inductive decli) as [onmib oib].
  pose proof (wfΔ := ind_params_indices_wf_local decli).
  assert (eexp : expand_lets_ctx (ind_params mdecl) (ind_indices idecl)
                 = ind_indices idecl)
    by exact (expand_lets_ctx_assumption_context _ _ hassp).
  assert (esm : smash_context [] (ind_params mdecl) = ind_params mdecl)
    by exact (smash_context_assumption_context _ hassp []).
  assert (hind : (Σ.1, ind_universes mdecl) ;;;
           ind_params mdecl ,,, ind_indices idecl
           |- mkApps (tInd ind (uabs mdecl))
                (to_extended_list (ind_params mdecl ,,, ind_indices idecl))
           : tSort (ind_sort idecl)).
  { eapply type_arity_spine.
    - eapply (type_Ind _ _ ind (uabs mdecl) mdecl idecl); tea.
      exact (abstract_instance_consistent _ _ (proj1 decli)).
    - rw (subst_instance_ind_type_id decli) oib.(ind_arity_eq)
         -it_mkProd_or_LetIn_app.
      eapply arity_spine_it_mkProd_or_LetIn_sort;
        [exact (on_inductive_sort decli)|].
      pose proof (h := spine_subst_smash_inv
                         (ind_params mdecl ,,, ind_indices idecl) wfΔ).
      rw (smash_context_assumption_context _ hass []) in h.
      exact h. }
  rw /ind_predicate_context eexp esm.
  constructor; [exact wfΔ|].
  eapply has_sort_isTypeRel; [|exact hind].
  exact (ind_relevance_compat oib).
Qed.

(** The predicate context at two universe instances, over the parameters at the
    left one. This is [PCUICChainProdInj.ind_telescope_rel_halves] with the
    predicate context in place of the indices: at this level the parameters are
    still VARIABLES, identical on both sides, so nothing about the two
    parameter lists enters and the [as] binder's two types differ only through
    the instance. *)
Lemma pred_ctx_rel_halves {Γ ind mdecl idecl u u'} :
  declared_inductive Σ ind mdecl idecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  consistent_instance_ext Σ (ind_universes mdecl) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  wf_local Σ Γ ->
  conv_ctx_rel (Σ := Σ) Γ ((ind_params mdecl)@[u]) ((ind_params mdecl)@[u'])
  × conv_ctx_rel (Σ := Σ) (Γ ,,, (ind_params mdecl)@[u])
      ((ind_predicate_context ind mdecl idecl)@[u])
      ((ind_predicate_context ind mdecl idecl)@[u'])
  × wf_local Σ (Γ ,,, (ind_params mdecl)@[u]
                  ,,, (ind_predicate_context ind mdecl idecl)@[u])
  × wf_local Σ (Γ ,,, (ind_params mdecl)@[u']
                  ,,, (ind_predicate_context ind mdecl idecl)@[u']).
Proof using wfΣ hIndLF.
  intros decli cu cu' hui wfΓ.
  assert (look : lookup_env Σ.1 (inductive_mind ind)
                 = Some (InductiveDecl mdecl)).
  { pose proof (hd := decli.p1).
    unshelve eapply declared_minductive_to_gen in hd; tea. }
  pose proof (hrel := conv_ctx_rel_subst_instance
                        (ind_params mdecl ,,, ind_predicate_context ind mdecl idecl)
                        look (wf_ind_predicate_context_gen decli) cu cu' hui wfΓ).
  rw !PCUICUnivSubstitutionConv.subst_instance_app_ctx in hrel.
  set (Pu := (ind_params mdecl)@[u]) in *.
  set (Pu' := (ind_params mdecl)@[u']) in *.
  set (Xu := (ind_predicate_context ind mdecl idecl)@[u]) in *.
  set (Xu' := (ind_predicate_context ind mdecl idecl)@[u']) in *.
  assert (elen : #|Xu| = #|Xu'|) by (subst Xu Xu'; now len).
  destruct (All2_fold_app_inv Pu Pu' Xu Xu' elen hrel) as [hrelp hrelb0].
  split; [exact hrelp|].
  split.
  { eapply All2_fold_impl; [exact hrelb0|].
    intros Ξ0r Ξ1r d0 d1 hd. rw -app_context_assoc. exact hd. }
  split.
  - pose proof (h := wf_local_subst_instance_decl Σ
                       (ind_params mdecl ,,, ind_predicate_context ind mdecl idecl)
                       (inductive_mind ind) (InductiveDecl mdecl) u wfΣ look
                       (wf_ind_predicate_context_gen decli) cu).
    rw PCUICUnivSubstitutionConv.subst_instance_app_ctx in h.
    pose proof (h2 := wf_local_weaken wfΓ h).
    now rw app_context_assoc in h2.
  - pose proof (h := wf_local_subst_instance_decl Σ
                       (ind_params mdecl ,,, ind_predicate_context ind mdecl idecl)
                       (inductive_mind ind) (InductiveDecl mdecl) u' wfΣ look
                       (wf_ind_predicate_context_gen decli) cu').
    rw PCUICUnivSubstitutionConv.subst_instance_app_ctx in h.
    pose proof (h2 := wf_local_weaken wfΓ h).
    now rw app_context_assoc in h2.
Qed.

(** And the predicate contexts at two parameter lists AND two instances, which
    is the relation the case congruence's two predicates stand in. This is
    [PCUICChainProdInj.ind_indices_rel_gen2] with the predicate context in
    place of the indices: the parameters move by the two-instance substitution
    relation the walk provides, and everything above them is transported by
    [PCUICSubstCongr.conv_ctx_rel_subst]. *)
Theorem pred_ctx_rel_gen2 {Γ ind mdecl idecl u u'} (pars pars' : list term) :
  declared_inductive Σ ind mdecl idecl ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  consistent_instance_ext Σ (ind_universes mdecl) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  wf_local Σ Γ ->
  conv_subslet2 (Σ := Σ) Γ (List.rev pars) (List.rev pars')
    ((ind_params mdecl)@[u]) ((ind_params mdecl)@[u']) ->
  conv_ctx_rel (Σ := Σ) Γ
    (inst_case_context pars u (ind_predicate_context ind mdecl idecl))
    (inst_case_context pars' u' (ind_predicate_context ind mdecl idecl)).
Proof using wfΣ hIndLF.
  intros decli cu cu' hui wfΓ hcs2p.
  destruct (pred_ctx_rel_halves decli cu cu' hui wfΓ)
    as (hrelp & hrelb & wfXu & wfXu').
  set (Pu := (ind_params mdecl)@[u]) in *.
  set (Pu' := (ind_params mdecl)@[u']) in *.
  set (Xu := (ind_predicate_context ind mdecl idecl)@[u]) in *.
  set (Xu' := (ind_predicate_context ind mdecl idecl)@[u']) in *.
  assert (wfPu : wf_local Σ (Γ ,,, Pu)).
  { apply All_local_env_app_inv in wfXu as [w _]. exact w. }
  assert (wfPu' : wf_local Σ (Γ ,,, Pu')).
  { apply All_local_env_app_inv in wfXu' as [w _]. exact w. }
  assert (hccp : cumul_ctx Σ (Γ ,,, Pu') (Γ ,,, Pu))
    by exact (conv_ctx_rel_to_cumul_ctx_rev wfΓ wfPu' hrelp).
  assert (hccp' : cumul_ctx Σ (Γ ,,, Pu) (Γ ,,, Pu'))
    by exact (conv_ctx_rel_to_cumul_ctx wfΓ hrelp).
  assert (wfmix : wf_local Σ (Γ ,,, Pu ,,, Xu'))
    by exact (fst (context_cumulativity_wf_local hccp' wfPu wfXu')).
  exact (conv_ctx_rel_subst Xu Xu' wfΓ wfPu wfPu' wfXu wfmix hccp hcs2p hrelb).
Qed.

End IndApp.
