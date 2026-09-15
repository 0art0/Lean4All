(* Distributed under the terms of the MIT license. *)
(** * Universe-instance substitution for typing and for typed conversion.

    Port of upstream [Typing/PCUICUnivSubstitutionTyp.v] to the fully typed
    conversion fork.  It stands to [Conversion/PCUICUnivSubstitutionConv.v]
    exactly as [Typing/PCUICInstTyp.v] stands to
    [Conversion/PCUICInstConv.v], and is written in that file's shape: two
    motives, a handful of per-premise transport lemmas, one simultaneous
    induction through [typing_cumulSpec0_ind].

    ** What is taken on trust

    Nothing.  All 44 constructor cases are proved and every result in the file
    is closed by [Qed].  As in [PCUICRenameTyp.v] and [PCUICInstTyp.v], the
    [cumul_iota_irrel] case is kept out of line, as
    [cumul_iota_irrel_subst_instance], because of its length.

    ** The hypothesis is [wf_ext_wk], not [wf]

    The section assumes [wf_ext_wk Σ], i.e. [wf Σ.1] together with
    [on_udecl_prop Σ.1 Σ.2], exactly as upstream's [typing_subst_instance]
    does, and unlike the renaming, instantiation and context-conversion
    developments, which need only [wf Σ].  [on_udecl_prop] is not decoration:
    [consistent_ext_trans] (the lemma behind the [type_Const], [type_Ind],
    [type_Construct] and [cumul_Const] cases) and
    [consistent_instance_valid_constraints] (behind [cumul_Sort]) both need to
    know that every level of [Σ.2] is either a variable or declared in
    [Σ.1], which is precisely what [on_udecl_prop] says and what [wf Σ], a
    statement about [Σ.1] alone, does not.  [wf_ext_wk_wf] recovers [wf Σ]
    from it, and [PCUICWeakeningEnv.weaken_lookup_on_global_env'] supplies it
    at a declaration's own universes, which is how the corollaries
    [typing_subst_instance_decl] and friends are stated.

    ** [ConjMapHelpers] fits only in part

    [PCUICCumulSize]'s [ConjMapHelpers] family is the right one here, as it
    was for instantiation: this client moves the context and the terms
    together.  But five of its seven members ([lt_conj_map],
    [all_on_def_type_conj_map], [is_relevant_conj_map],
    [is_irrelevant_conj_map], [prim_hyps_conj_map]) carry the side condition
    [forall s, h (tSort s) = tSort s].  For [is_relevant_conj_map],
    [is_irrelevant_conj_map] and [prim_hyps_conj_map] it is what keeps fixed a
    sort the premise actually stores; for [lt_conj_map] and
    [all_on_def_type_conj_map] it is inherited from
    [EnvironmentTyping.lift_typing_map], which asks for it whether or not the
    judgement has a [j_univ].  Either way a universe substitution falsifies it
    ([h (tSort s) = tSort s@[u]]), so those five cannot be instantiated at all,
    and the file uses [EnvironmentTyping.lift_typing_mapu] and three short
    by-hand transports instead.  The two members with no sort side condition,
    [ctx_inst_conj_map] and [all3_cumul_conj_map], are used as they stand.
    This is a property of the client, not a defect of the family: a helper
    that also moved the sort would need a second map [hu : sort -> sort] and
    the equation [h (tSort s) = tSort (hu s)], which is a different family
    again. *)
From Stdlib Require Import ssreflect ssrbool CRelationClasses.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config Universes uGraph.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTactics PCUICCases
  PCUICInduction PCUICLiftSubst PCUICUnivSubst PCUICEquality
  PCUICTyping PCUICReduction PCUICGlobalEnv PCUICClosed
  PCUICOnFreeVars PCUICGuardCondition
  PCUICCumulativitySpec PCUICCumulSize
  PCUICWeakeningEnv PCUICWeakeningEnvConv PCUICWeakeningEnvTyp
  PCUICClosedConv PCUICClosedTyp PCUICOnFreeVarsSpec
  PCUICWfUniverses PCUICUnivSubstitutionConv.

From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".

Implicit Types (cf : checker_flags).

Section SubstInstanceTyping.

Context {cf : checker_flags}.
Context {Σ : global_env_ext} {wfΣ : wf_ext_wk Σ}.

Local Definition wfΣ1 : wf Σ := wf_ext_wk_wf _ wfΣ.
Local Existing Instance wfΣ1.

(** The two motives.  Unlike renaming and instantiation, the conversion motive
    needs no [is_closed_context Γ]: the only rule of [cumulSpec0] with an
    openness premise is [cumul_Trans], which carries [is_closed_context Γ]
    itself, and [on_free_vars_ctx_subst_instance] turns it into the
    [is_closed_context Γ@[u]] the conclusion wants.  So openness never has to
    be threaded through this induction at all. *)

Definition su_typing_pred (Γ : context) (t A : term) : Type :=
  forall u univs, consistent_instance_ext (Σ.1, univs) Σ.2 u ->
    (Σ.1, univs) ;;; Γ@[u] |- t@[u] : A@[u].

Definition su_cumul_pred (Γ : context) pb (t v A : term) : Type :=
  forall u univs, consistent_instance_ext (Σ.1, univs) Σ.2 u ->
    @cumulSpec0 cf typing (Σ.1, univs) Γ@[u] pb t@[u] v@[u] A@[u].

Notation su_conj :=
  (fun Γ' t T => ((Σ ;;; Γ' |- t : T) × su_typing_pred Γ' t T)%type) (only parsing).

(* ------------------------------------------------------------------------ *)
(** ** Transporting the nested premises                                      *)
(* ------------------------------------------------------------------------ *)

(** The universe-substitution replacement for [lt_conj_map]: same job, but the
    judgement's sort moves with everything else, so it goes through
    [lift_typing_mapu] rather than [lift_typing_map]. *)
Lemma lt_su {Γ j u univs} :
  lift_typing1 su_conj Γ j ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  lift_typing0 (typing (Σ.1, univs) Γ@[u])
    (Judge (option_map (subst_instance u) j.(j_term))
           (subst_instance u j.(j_typ))
           (option_map (subst_instance_sort u) j.(j_univ))
           j.(j_rel)).
Proof using All.
  intros X cu. destruct j as [tm ty univ rel]; cbn.
  eapply lift_typing_mapu with (f := subst_instance u) (fu := subst_instance_sort u).
  - eapply lift_typing_impl; [exact X|].
    intros t T HT. exact (HT.2 _ _ cu).
  - reflexivity.
  - intros r s. exact (relevance_subst_opt u r s).
Qed.

Lemma wfl_su {Ξ u univs} :
  All_local_env (lift_typing1 su_conj) Ξ ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  wf_local (Σ.1, univs) Ξ@[u].
Proof using All.
  intros X cu.
  induction X using All_local_env_ind1; [constructor|].
  rewrite subst_instance_cons. apply All_local_env_snoc; [assumption|].
  exact (lt_su X cu).
Qed.

(** [is_relevant] and [is_irrelevant] each store one sort, which
    [is_relevant_conj_map] would have to keep fixed; [relevance_subst] is what
    moves it. *)
Lemma is_relevant_su {Γ A u univs} :
  is_relevant (fun (_ : global_env_ext) Δ t T => su_conj Δ t T) Σ Γ A ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  is_relevant typing (Σ.1, univs) Γ@[u] A@[u].
Proof using All.
  intros [s [[_ HP] Hr]] cu. exists (subst_instance_sort u s). split.
  - exact (HP _ _ cu).
  - now apply relevance_subst.
Qed.

Lemma is_irrelevant_su {Γ A u univs} :
  is_irrelevant (fun (_ : global_env_ext) Δ t T => su_conj Δ t T) Σ Γ A ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  is_irrelevant typing (Σ.1, univs) Γ@[u] A@[u].
Proof using All.
  intros [s [[_ HP] Hr]] cu. exists (subst_instance_sort u s). split.
  - exact (HP _ _ cu).
  - now apply relevance_subst.
Qed.

Lemma prim_hyps_su {Γ p u univs} :
  primitive_typing_hyps (fun (_ : global_env_ext) Δ t T => su_conj Δ t T) Σ Γ p ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  primitive_typing_hyps typing (Σ.1, univs) Γ@[u]
    (mapu_prim (subst_instance_universe u) (subst_instance u) p).
Proof using All.
  intros [i|f|st|a wfl hty hdef hvalue] cu.
  1-3: constructor.
  cbn; constructor; cbn.
  - eapply (wf_universe_subst_instance Σ); tea. exact wfΣ1.
  - exact (hty.2 _ _ cu).
  - exact (hdef.2 _ _ cu).
  - apply All_map. eapply All_impl; [exact hvalue|].
    intros x Hx. exact (Hx.2 _ _ cu).
Qed.

(** ** The two [tCase] side-condition records *)

Lemma csc_su {Γ ci p ps mdecl idecl indices u univs} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  case_side_conditions
    (fun _ Δ' => All_local_env (lift_typing1 su_conj) Δ')
    (fun (_ : global_env_ext) Δ' t T => su_conj Δ' t T)
    Σ Γ ci p ps mdecl idecl indices
    (case_predicate_context ci.(ci_ind) mdecl idecl p) ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  case_side_conditions (fun Σ' Γ' => wf_local Σ' Γ') typing (Σ.1, univs) Γ@[u] ci
    p@[u] (subst_instance_sort u ps) mdecl idecl (List.map (subst_instance u) indices)
    (case_predicate_context ci.(ci_ind) mdecl idecl p@[u]).
Proof using All.
  intros isdecl Hside cu.
  destruct Hside as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
  econstructor; tea.
  - now eapply subst_instance_wf_predicate.
  - destruct Σ as [Σ0 φ]; cbn in *.
    eapply (consistent_ext_trans Σ0 φ univs); tea.
  - rewrite -subst_instance_case_predicate_context -subst_instance_app_ctx.
    exact (wfl_su wfpctx cu).
  - now eapply is_allowed_elimination_subst_instance.
  - now apply relevance_subst.
  - pose proof (ctx_inst_conj_map Σ _ (Δ := Γ@[u]) (h := subst_instance u)
                  (H := subst_instance u) (H1 := subst_instance u)
                  ind_inst (fun t T _ ht => ht _ _ cu)
                  eq_refl (fun d Ξ' => eq_refl)
                  (fun a Ξ' => subst_instance_subst_telescope u [a] 0 Ξ')) as c.
    assert (etel : subst_instance u
                     (List.rev (subst_instance p.(puinst)
                        (ind_params mdecl ,,, ind_indices idecl : context)))
                 = List.rev (subst_instance (subst_instance u p.(puinst))
                        (ind_params mdecl ,,, ind_indices idecl : context))).
    { rewrite -rev_subst_instance. now rewrite subst_instance_two_context. }
    rewrite map_app etel in c.
    exact c.
Qed.

Lemma cbt_su {Γ ci p ps mdecl idecl brs u univs} :
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  wf_predicate mdecl idecl p ->
  case_branch_typing
    (fun _ Δ' => All_local_env (lift_typing1 su_conj) Δ')
    (fun (_ : global_env_ext) Δ' t T => su_conj Δ' t T)
    Σ Γ ci p ps mdecl idecl
    (it_mkLambda_or_LetIn (case_predicate_context ci.(ci_ind) mdecl idecl p) p.(preturn))
    brs ->
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  case_branch_typing (fun Σ' Γ' => wf_local Σ' Γ') typing (Σ.1, univs) Γ@[u] ci
    p@[u] (subst_instance_sort u ps) mdecl idecl
    (it_mkLambda_or_LetIn
       (case_predicate_context ci.(ci_ind) mdecl idecl p@[u]) (p@[u]).(preturn))
    (List.map (map_branch (subst_instance u) id) brs).
Proof using All.
  intros isdecl wfp Hbrty cu.
  destruct Hbrty as [wfbrs Hbrs].
  econstructor.
  - now eapply subst_instance_wf_branches.
  - rewrite -{1}(map_id idecl.(ind_ctors)).
    eapply All2i_map, (All2i_impl Hbrs).
    cbn -[case_branch_type case_branch_context case_predicate_context
          it_mkLambda_or_LetIn].
    intros i cdecl br (eqbctx & wfbrctx & hbod & hbty).
    split; [exact eqbctx|].
    rewrite -subst_instance_case_predicate_context.
    rewrite (subst_instance_case_branch_type (Σ := Σ) u ci mdecl idecl p
               (case_predicate_context ci.(ci_ind) mdecl idecl p) br i cdecl).
    cbn [map_pair fst snd].
    rewrite -subst_instance_app_ctx.
    split; [exact (wfl_su wfbrctx cu)|].
    split.
    + exact (hbod.2 _ _ cu).
    + exact (hbty.2 _ _ cu).
Qed.

(* ------------------------------------------------------------------------ *)
(** ** The [cumul_iota_irrel] case, split off as its own lemma               *)
(* ------------------------------------------------------------------------ *)

Lemma cumul_iota_irrel_subst_instance :
  forall Γ pb ci mdecl idecl cdecl indices c p ps brs br s,
    let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
    let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
    declared_inductive Σ ci.(ci_ind) mdecl idecl ->
    (forall s', is_allowed_elimination idecl.(ind_kelim) s') ->
    Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
    su_typing_pred Γ c
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    is_irrelevant (fun (_ : global_env_ext) Δ' t T => su_conj Δ' t T) Σ Γ
      (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
    Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
    su_typing_pred (Γ ,,, predctx) p.(preturn) (tSort ps) ->
    case_side_conditions (fun _ Δ' => All_local_env (lift_typing1 su_conj) Δ')
      (fun (_ : global_env_ext) Δ' t T => su_conj Δ' t T)
      Σ Γ ci p ps mdecl idecl indices predctx ->
    case_branch_typing (fun _ Δ' => All_local_env (lift_typing1 su_conj) Δ')
      (fun (_ : global_env_ext) Δ' t T => su_conj Δ' t T)
      Σ Γ ci p ps mdecl idecl ptm brs ->
    nth_error (idecl.(ind_ctors)) 0 = Some cdecl ->
    nth_error brs 0 = Some br ->
    let cbty := case_branch_type ci.(ci_ind) mdecl idecl p br ptm 0 cdecl in
    @cumulSpec0 cf typing Σ (Γ ,,, cbty.1) Conv
      (lift0 #|cbty.1| (mkApps ptm (indices ++ [c]))) cbty.2 (tSort s) ->
    su_cumul_pred (Γ ,,, cbty.1) Conv
      (lift0 #|cbty.1| (mkApps ptm (indices ++ [c]))) cbty.2 (tSort s) ->
    let ci_br := mk_case_info ci.(ci_ind) ci.(ci_npar) Irrelevant in
    let get_proj x := List.rev (make_projections ci_br x p.(pparams) p.(puinst)
                        p.(pcontext)
                        (cstr_branch_context ci.(ci_ind) mdecl cdecl) cbty.1
                        cbty.1) in
    su_cumul_pred Γ pb (tCase ci p c brs) (iota_red 0 p (get_proj c) br)
      (mkApps ptm (indices ++ [c])).
Proof using All.
  intros Γ pb ci mdecl idecl cdecl indices c p ps brs br s predctx ptm isdecl helim
    ht iht hirr hret ihret Hside Hbrty hnthc hnthbr cbty hconv ihconv ci_br
    get_proj u univs cu.
  pose proof Hside as Hside0.
  destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
  pose proof Hbrty as Hbrty0.
  destruct Hbrty0 as [wf_brs brs_ty].
  pose proof (All2i_nth_error brs_ty hnthc hnthbr) as [halpha [hwfbrctx _]].
  cbn [Nat.add] in hwfbrctx.
  assert (epctx : (predctx)@[u]
                = case_predicate_context ci.(ci_ind) mdecl idecl p@[u])
    by exact (subst_instance_case_predicate_context ci.(ci_ind) mdecl idecl p u).
  set (ptm' := it_mkLambda_or_LetIn
                 (case_predicate_context ci.(ci_ind) mdecl idecl p@[u])
                 (p@[u]).(preturn)).
  assert (eptm : ptm@[u] = ptm').
  { rewrite /ptm /ptm' subst_instance_it_mkLambda_or_LetIn epctx //. }
  set (cbty' := case_branch_type ci.(ci_ind) mdecl idecl p@[u]
                  (map_branch (subst_instance u) id br) ptm' 0 cdecl).
  assert (ecbty : cbty' = map_pair (subst_instance u) (subst_instance u) cbty).
  { rewrite /cbty' /cbty /ptm' -epctx.
    exact (subst_instance_case_branch_type (Σ := Σ) u ci mdecl idecl p predctx br 0 cdecl). }
  assert (egoal3 : (mkApps ptm (indices ++ [c]))@[u]
                 = mkApps ptm' (List.map (subst_instance u) indices ++ [c@[u]])).
  { rewrite subst_instance_mkApps map_app /= eptm //. }
  assert (hskip : #|skipn 0 (get_proj c)| = context_assumptions br.(bcontext)).
  { rewrite skipn_0 /get_proj.
    exact (make_projections_case_branch_length ci.(ci_ind) mdecl idecl cdecl p br ptm
             ci_br c halpha). }
  assert (egoal2 : (iota_red 0 p (get_proj c) br)@[u]
                 = iota_red 0 p@[u]
                     (List.rev (make_projections ci_br c@[u]
                        (p@[u]).(pparams) (p@[u]).(puinst) (p@[u]).(pcontext)
                        (cstr_branch_context ci.(ci_ind) mdecl cdecl) cbty'.1 cbty'.1))
                     (map_branch (subst_instance u) id br)).
  { rewrite iota_red_subst_instance. f_equal.
    rewrite /get_proj map_rev.
    rewrite subst_instance_make_projections_ctx.
    rewrite ecbty //. }
  rewrite [(tCase ci p c brs)@[u]]/= egoal2 egoal3.
  eapply cumul_iota_irrel.
  + exact isdecl.
  + exact helim.
  + specialize (iht _ _ cu). rewrite subst_instance_mkApps map_app in iht.
    exact iht.
  + pose proof (is_irrelevant_su hirr cu) as hirr'.
    rewrite subst_instance_mkApps map_app in hirr'. exact hirr'.
  + rewrite -epctx -subst_instance_app_ctx.
    exact (ihret _ _ cu).
  + exact (csc_su isdecl Hside cu).
  + exact (cbt_su isdecl wfp Hbrty cu).
  + exact hnthc.
  + rewrite nth_error_map hnthbr //.
  + rewrite -/ptm' -/cbty' ecbty. cbn [map_pair fst snd].
    replace #|cbty.1@[u]| with #|cbty.1| by (now len).
    rewrite -egoal3 -subst_instance_lift -subst_instance_app_ctx.
    exact (ihconv _ _ cu).
Qed.

(* ------------------------------------------------------------------------ *)
(** ** The simultaneous induction                                            *)
(* ------------------------------------------------------------------------ *)

Lemma typing_cumulSpec0_subst_instance :
  (forall Γ t A, Σ ;;; Γ |- t : A -> su_typing_pred Γ t A)
  × (forall Γ pb t u A, @cumulSpec0 cf typing Σ Γ pb t u A -> su_cumul_pred Γ pb t u A).
Proof using All.
  apply (typing_cumulSpec0_ind Σ su_typing_pred su_cumul_pred).

  (* ---------------------------------------------------------------- *)
  (* T1. type_Rel *)
  - intros Γ n decl wfΓ isdecl u univs cu.
    rewrite [(tRel n)@[u]]/= subst_instance_lift.
    change (decl_type decl)@[u] with (decl_type (map_decl (subst_instance u) decl)).
    econstructor.
    + exact (wfl_su wfΓ cu).
    + rewrite /subst_instance /= /subst_instance_context /map_context nth_error_map isdecl //.

  (* T2. type_Sort *)
  - intros Γ s wfΓ hs u univs cu.
    cbn. rewrite subst_instance_univ_super.
    econstructor.
    + exact (wfl_su wfΓ cu).
    + eapply (wf_sort_subst_instance Σ); tea. exact wfΣ1.

  (* T3. type_Prod *)
  - intros Γ na A B s1 s2 X hB ihB u univs cu.
    cbn. rewrite product_subst_instance. econstructor.
    + exact (lt_su (j := j_vass_s na A s1) X cu).
    + specialize (ihB _ _ cu). now rewrite subst_instance_cons in ihB.

  (* T4. type_Lambda *)
  - intros Γ na A t B X ht iht u univs cu.
    cbn. econstructor.
    + exact (lt_su (j := j_vass na A) X cu).
    + specialize (iht _ _ cu). now rewrite subst_instance_cons in iht.

  (* T5. type_LetIn *)
  - intros Γ na b B t A X ht iht u univs cu.
    cbn. econstructor.
    + exact (lt_su (j := j_vdef na b B) X cu).
    + specialize (iht _ _ cu). now rewrite subst_instance_cons in iht.

  (* T6. type_App *)
  - intros Γ t na A B s v hty ihty ht iht hv ihv u univs cu.
    cbn. rewrite subst_instance_subst. cbn. eapply type_App.
    + specialize (ihty _ _ cu). exact ihty.
    + specialize (iht _ _ cu). exact iht.
    + exact (ihv _ _ cu).

  (* T7. type_Const *)
  - intros Γ cst ui decl wfΓ isdecl hcons u univs cu.
    cbn. rewrite subst_instance_two. econstructor.
    + exact (wfl_su wfΓ cu).
    + exact isdecl.
    + destruct Σ as [Σ0 φ]; cbn in *.
      eapply (consistent_ext_trans Σ0 φ univs); tea.

  (* T8. type_Ind *)
  - intros Γ ind ui mdecl idecl wfΓ isdecl hcons u univs cu.
    cbn. rewrite subst_instance_two. econstructor.
    + exact (wfl_su wfΓ cu).
    + exact isdecl.
    + destruct Σ as [Σ0 φ]; cbn in *.
      eapply (consistent_ext_trans Σ0 φ univs); tea.

  (* T9. type_Construct *)
  - intros Γ ind i ui mdecl idecl cdecl wfΓ isdecl hcons u univs cu.
    cbn. eapply meta_conv.
    + econstructor.
      * exact (wfl_su wfΓ cu).
      * exact isdecl.
      * destruct Σ as [Σ0 φ]; cbn in *.
        eapply (consistent_ext_trans Σ0 φ univs); tea.
    + unfold type_of_constructor; cbn.
      rewrite subst_instance_subst. f_equal.
      * unfold inds. generalize #|ind_bodies mdecl|. induction n; [reflexivity|].
        cbn. now rewrite IHn.
      * symmetry. apply subst_instance_two.

  (* T10. type_Case *)
  - intros Γ ci p c brs indices ps mdecl idecl predctx ptm isdecl Hpret IHpret Hc IHc
      Hside Hbrty u univs cu.
    pose proof Hside as Hside0.
    destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
    unfold ptm in *. unfold predctx in *. clear ptm predctx.
    set (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
    assert (epctx : predctx@[u] = case_predicate_context ci.(ci_ind) mdecl idecl p@[u])
      by exact (subst_instance_case_predicate_context ci.(ci_ind) mdecl idecl p u).
    cbn [subst_instance subst_instance_constr].
    rewrite subst_instance_mkApps map_app.
    rewrite subst_instance_it_mkLambda_or_LetIn epctx.
    eapply type_Case.
    + exact isdecl.
    + rewrite -epctx -subst_instance_app_ctx. exact (IHpret _ _ cu).
    + specialize (IHc _ _ cu).
      rewrite subst_instance_mkApps map_app in IHc. exact IHc.
    + exact (csc_su isdecl Hside cu).
    + exact (cbt_su isdecl wfp Hbrty cu).

  (* T11. type_Proj *)
  - intros Γ pr c ui mdecl idecl cdecl pdecl args sp isdecl hc ihc e hs ihs
      u univs cu.
    (* the conclusion type moves by the same two rewrites as the rule's sort
       premise, which is that type *)
    specialize (ihs _ _ cu). cbn in ihs.
    rewrite subst_instance_subst in ihs. cbn in ihs.
    rewrite subst_instance_rev subst_instance_two in ihs.
    cbn. rewrite subst_instance_subst. cbn. rewrite subst_instance_rev.
    rewrite subst_instance_two.
    econstructor.
    + exact isdecl.
    + specialize (ihc _ _ cu). rewrite subst_instance_mkApps in ihc. exact ihc.
    + rewrite length_map. assumption.
    + exact ihs.

  (* T12. type_Fix *)
  - intros Γ mfix n decl wfΓ guard hdecl hmfixt hmfixb wffixctx wffix u univs cu.
    cbn. eapply meta_conv.
    + eapply type_Fix.
      * exact (wfl_su wfΓ cu).
      * eapply fix_guard_subst_instance; tea.
      * rewrite nth_error_map hdecl //.
      * apply All_map. eapply All_impl; [exact hmfixt|].
        intros d Hd. unfold on_def_type in *.
        exact (lt_su (j := j_vass d.(dname) d.(dtype)) Hd cu).
      * apply All_map. eapply All_impl; [exact hmfixb|].
        intros d Hd. unfold on_def_body in *.
        pose proof (lt_su Hd cu) as h.
        cbn [j_term j_typ j_univ j_rel option_map] in h.
        rewrite subst_instance_app_ctx fix_context_subst_instance in h.
        rewrite subst_instance_lift fix_context_length in h.
        rewrite fix_context_length length_map. exact h.
      * red. rewrite -wffix. unfold wf_fixpoint, wf_fixpoint_gen.
        f_equal.
        { rewrite forallb_map. solve_all. cbn. destruct (dbody x) => //. }
        rewrite map_map_compose. now rewrite subst_instance_check_one_fix.
    + reflexivity.

  (* T13. type_CoFix *)
  - intros Γ mfix n decl wfΓ guard hdecl hmfixt hmfixb wffixctx wfcofix u univs cu.
    cbn. eapply meta_conv.
    + eapply type_CoFix.
      * exact (wfl_su wfΓ cu).
      * eapply cofix_guard_subst_instance; tea.
      * rewrite nth_error_map hdecl //.
      * apply All_map. eapply All_impl; [exact hmfixt|].
        intros d Hd. unfold on_def_type in *.
        exact (lt_su (j := j_vass d.(dname) d.(dtype)) Hd cu).
      * apply All_map. eapply All_impl; [exact hmfixb|].
        intros d Hd. unfold on_def_body in *.
        pose proof (lt_su Hd cu) as h.
        cbn [j_term j_typ j_univ j_rel option_map] in h.
        rewrite subst_instance_app_ctx fix_context_subst_instance in h.
        rewrite subst_instance_lift fix_context_length in h.
        rewrite fix_context_length length_map. exact h.
      * red. rewrite -wfcofix. unfold wf_cofixpoint, wf_cofixpoint_gen.
        rewrite map_map_compose. now rewrite subst_instance_check_one_cofix.
    + reflexivity.

  (* T14. type_Cumul *)
  - intros Γ t A B s ht iht hB ihB cum icum u univs cu.
    eapply type_Cumul.
    + exact (iht _ _ cu).
    + exact (ihB _ _ cu).
    + exact (icum _ _ cu).

  (* ---------------------------------------------------------------- *)
  (* C1. cumul_Trans *)
  - intros Γ pb t v w A hclΓ c1 ic1 c2 ic2 u univs cu.
    eapply cumul_Trans.
    + rewrite on_free_vars_ctx_subst_instance. exact hclΓ.
    + exact (ic1 _ _ cu).
    + exact (ic2 _ _ cu).

  (* C2. cumul_Sym *)
  - intros Γ pb t v A c ic u univs cu.
    eapply cumul_Sym. exact (ic _ _ cu).

  (* C3. cumul_Refl *)
  - intros Γ pb t A ht iht u univs cu.
    eapply cumul_Refl. exact (iht _ _ cu).

  (* C4. cumul_Cumul *)
  - intros Γ pb t v A B s c1 ic1 hB ihB c2 ic2 u univs cu.
    eapply cumul_Cumul.
    + exact (ic1 _ _ cu).
    + exact (ihB _ _ cu).
    + exact (ic2 _ _ cu).

  (* C5. cumul_Ind.  Bare rule: the conclusion type is [ind_type idecl]
     instantiated, and [subst_instance_two] composes the two instances,
     exactly as at [cumul_Const] below. *)
  - intros Γ pb i ui ui' mdecl idecl wfΓ hdecl cup cup' hcmp u univs cu.
    cbn. rewrite subst_instance_two. eapply cumul_Ind.
    + exact (wfl_su wfΓ cu).
    + exact hdecl.
    + destruct Σ as [Σ0 φ]; cbn in *. eapply (consistent_ext_trans Σ0 φ univs); tea.
    + destruct Σ as [Σ0 φ]; cbn in *. eapply (consistent_ext_trans Σ0 φ univs); tea.
    + apply precompose_subst_instance.
      eapply cmp_universe_instance_impl; [|exact hcmp].
      apply eq_universe_subst_instance.
      now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2).

  (* C6. cumul_Construct.  Same, through [type_of_constructor]: the [inds]
     substitution is invariant under instantiation because its entries are
     bare [tInd]s, and [subst_instance_two] composes on the constructor's
     type.  This is [type_Construct]'s own computation, at T9 above. *)
  - intros Γ pb i k ui ui' mdecl idecl cdecl wfΓ hdecl cup cup' hcmp u univs cu.
    assert (e : (type_of_constructor mdecl cdecl (i, k) ui)@[u]
                = type_of_constructor mdecl cdecl (i, k) ui@[u]).
    { unfold type_of_constructor; cbn.
      rewrite subst_instance_subst. f_equal.
      - unfold inds. generalize #|ind_bodies mdecl|. induction n; [reflexivity|].
        cbn. now rewrite IHn.
      - apply subst_instance_two. }
    cbn [subst_instance subst_instance_constr]. rewrite e. eapply cumul_Construct.
    + exact (wfl_su wfΓ cu).
    + exact hdecl.
    + destruct Σ as [Σ0 φ]; cbn in *. eapply (consistent_ext_trans Σ0 φ univs); tea.
    + destruct Σ as [Σ0 φ]; cbn in *. eapply (consistent_ext_trans Σ0 φ univs); tea.
    + apply precompose_subst_instance.
      eapply cmp_universe_instance_impl; [|exact hcmp].
      apply eq_universe_subst_instance.
      now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2).

  (* C7. cumul_Sort *)
  - intros Γ pb s s' wfΓ hs hs' hcmp u univs cu.
    cbn. rewrite subst_instance_univ_super. eapply cumul_Sort.
    + exact (wfl_su wfΓ cu).
    + eapply (wf_sort_subst_instance Σ); tea. exact wfΣ1.
    + eapply (wf_sort_subst_instance Σ); tea. exact wfΣ1.
    + refine (compare_sort_subst_instance Conv _ _ u _ _ _ hcmp).
      now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2).

  (* C8. cumul_Const *)
  - intros Γ pb c decl ui ui' wfΓ hdecl cup cup' hcmp u univs cu.
    cbn. rewrite subst_instance_two. eapply cumul_Const.
    + exact (wfl_su wfΓ cu).
    + exact hdecl.
    + destruct Σ as [Σ0 φ]; cbn in *. eapply (consistent_ext_trans Σ0 φ univs); tea.
    + destruct Σ as [Σ0 φ]; cbn in *. eapply (consistent_ext_trans Σ0 φ univs); tea.
    + apply precompose_subst_instance.
      eapply cmp_universe_instance_impl; [|exact hcmp].
      apply eq_universe_subst_instance.
      now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2).

  (* C9. cumul_App *)
  - intros Γ pb t t' v v' na A B s hprod ihprod c1 ic1 c2 ic2 u univs cu.
    cbn. rewrite subst_instance_subst. cbn. eapply cumul_App.
    + exact (ihprod _ _ cu).
    + exact (ic1 _ _ cu).
    + exact (ic2 _ _ cu).

  (* C10. cumul_Lambda *)
  - intros Γ pb na na' ty ty' codom s s2 t t' eqna X c1 ic1 hcod ihcod c2 ic2
           u univs cu.
    cbn. eapply cumul_Lambda; [exact eqna| |exact (ic1 _ _ cu)| |].
    + exact (lt_su (j := j_vass_s na ty s) X cu).
    + specialize (ihcod _ _ cu). now rewrite subst_instance_cons in ihcod.
    + specialize (ic2 _ _ cu). now rewrite subst_instance_cons in ic2.

  (* C11. cumul_Prod *)
  - intros Γ pb na na' a a' b b' s1 s2 eqna X c1 ic1 c2 ic2 u univs cu.
    cbn. rewrite product_subst_instance. eapply cumul_Prod; [exact eqna| |exact (ic1 _ _ cu)|].
    + exact (lt_su (j := j_vass_s na a s1) X cu).
    + specialize (ic2 _ _ cu). now rewrite subst_instance_cons in ic2.

  (* C12. cumul_LetIn *)
  - intros Γ pb na na' t t' ty ty' codom s s2 v v' eqna X c1 ic1 c2 ic2
           hcod ihcod c3 ic3 u univs cu.
    cbn. eapply cumul_LetIn;
      [exact eqna| |exact (ic1 _ _ cu)|exact (ic2 _ _ cu)| |].
    + exact (lt_su (j := Judge (Some t) ty (Some s) (Some na.(binder_relevance))) X cu).
    + specialize (ihcod _ _ cu). now rewrite subst_instance_cons in ihcod.
    + specialize (ic3 _ _ cu). now rewrite subst_instance_cons in ic3.

  (* C13. cumul_Case *)
  - intros Γ pb ci p p' pty ps ps' c c' brs brs' typs indices indices' mdecl idecl
      predctx ptm predctx' ptm' isdecl
      hret ihret Hside Hbrty hret' ihret' Hside' Hbrty'
      hp hcc ihcc hbrs u univs cu.
    pose proof Hside as Hside0.
    destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
    pose proof Hside' as Hside0'.
    destruct Hside0'
      as [eq_npars2 wfp2 cup2 wfpctx2 conv_pctx2 isallowed2 Her2 ind_inst2 iscof2].
    unfold ptm in *. unfold predctx in *. clear ptm predctx.
    unfold ptm' in *. unfold predctx' in *. clear ptm' predctx'.
    set (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
    assert (epctx : predctx@[u] = case_predicate_context ci.(ci_ind) mdecl idecl p@[u])
      by exact (subst_instance_case_predicate_context ci.(ci_ind) mdecl idecl p u).
    (* the same at the MIRROR predicate [p'] *)
    set (predctx2 := case_predicate_context ci.(ci_ind) mdecl idecl p') in *.
    assert (epctx2 : predctx2@[u] = case_predicate_context ci.(ci_ind) mdecl idecl p'@[u])
      by exact (subst_instance_case_predicate_context ci.(ci_ind) mdecl idecl p' u).
    cbn [subst_instance subst_instance_constr].
    rewrite subst_instance_mkApps map_app.
    rewrite subst_instance_it_mkLambda_or_LetIn epctx.
    eapply cumul_Case.
    + exact isdecl.
    + rewrite -epctx -subst_instance_app_ctx. exact (ihret _ _ cu).
    + exact (csc_su isdecl Hside cu).
    + exact (cbt_su isdecl wfp Hbrty cu).
    + rewrite -epctx2 -subst_instance_app_ctx. exact (ihret' _ _ cu).
    + exact (csc_su isdecl Hside' cu).
    + exact (cbt_su isdecl wfp2 Hbrty' cu).
    + (* cumul_predicate *)
      destruct hp as [hpars3 [huniv [hpctxeq hpret]]].
      refine (_, (_, (hpctxeq, _))).
      * exact (all3_cumul_conj_map Σ _ (Δ := Γ@[u]) (h := subst_instance u)
                 (Q := fun Δ' => cumulSpec0 typing (Σ.1, univs) Δ' Conv)
                 hpars3 (fun t v A _ hc => hc _ _ cu)).
      * apply precompose_subst_instance.
        eapply cmp_universe_instance_impl; [|exact huniv].
        apply eq_universe_subst_instance.
        now eapply consistent_instance_valid_constraints with (Σ := Σ.1) (φ := Σ.2).
      * specialize (hpret.2 _ _ cu) as h.
        rewrite subst_instance_app_ctx inst_case_predicate_context_subst_instance in h.
        exact h.
    + specialize (ihcc _ _ cu).
      rewrite subst_instance_mkApps map_app in ihcc. exact ihcc.
    + (* cumul_branches *)
      unfold cumul_branches, cumul_branch in *.
      apply (All3_map_all _ brs brs' typs (map_branch (subst_instance u) id)
               (map_branch (subst_instance u) id) (subst_instance u)).
      eapply All3_impl; [exact hbrs|].
      cbn. intros br br' ty [eqb hbod].
      split; [exact eqb|].
      specialize (hbod.2 _ _ cu) as h.
      rewrite subst_instance_app_ctx inst_case_branch_context_subst_instance in h.
      exact h.

  (* C14. cumul_Proj *)
  - intros Γ pb pr c c' ui mdecl idecl cdecl pdecl args sp isdecl hlen hps ihps
      cc icc u univs cu.
    specialize (ihps _ _ cu). cbn in ihps.
    rewrite subst_instance_subst in ihps. cbn in ihps.
    rewrite subst_instance_rev subst_instance_two in ihps.
    cbn. rewrite subst_instance_subst. cbn.
    rewrite subst_instance_rev subst_instance_two.
    eapply cumul_Proj; tea.
    + rewrite length_map. assumption.
    + (* the conclusion type's sort is [ihps], which [tea] has already used:
         it was moved by the same two rewrites the conclusion type is *)
      specialize (icc _ _ cu). now rewrite subst_instance_mkApps in icc.

  (* C15. cumul_Fix *)
  - intros Γ pb mfix mfix' idx decl hnth wfΓ g1 g2 hty1 hbod1 hty2 hbod2 wfc1 wfc2
      wf1 wf2 hmf u univs cu.
    cbn. change ((dtype decl)@[u])
      with (dtype (map_def (subst_instance u) (subst_instance u) decl)).
    eapply cumul_Fix.
    + rewrite nth_error_map hnth //.
    + exact (wfl_su wfΓ cu).
    + eapply fix_guard_subst_instance; tea.
    + eapply fix_guard_subst_instance; tea.
    + apply All_map. eapply All_impl; [exact hty1|].
      intros d Hd. unfold on_def_type in *.
      exact (lt_su (j := j_vass d.(dname) d.(dtype)) Hd cu).
    + apply All_map. eapply All_impl; [exact hbod1|].
      intros d Hd. unfold on_def_body in *.
      pose proof (lt_su Hd cu) as h.
      cbn [j_term j_typ j_univ j_rel option_map] in h.
      rewrite subst_instance_app_ctx fix_context_subst_instance in h.
      rewrite subst_instance_lift fix_context_length in h.
      rewrite fix_context_length length_map. exact h.
    + apply All_map. eapply All_impl; [exact hty2|].
      intros d Hd. unfold on_def_type in *.
      exact (lt_su (j := j_vass d.(dname) d.(dtype)) Hd cu).
    + apply All_map. eapply All_impl; [exact hbod2|].
      intros d Hd. unfold on_def_body in *.
      pose proof (lt_su Hd cu) as h.
      cbn [j_term j_typ j_univ j_rel option_map] in h.
      rewrite subst_instance_app_ctx fix_context_subst_instance in h.
      rewrite subst_instance_lift fix_context_length in h.
      rewrite fix_context_length length_map. exact h.
    + red. rewrite -wf1. unfold wf_fixpoint, wf_fixpoint_gen.
      f_equal.
      { rewrite forallb_map. solve_all. cbn. destruct (dbody x) => //. }
      rewrite map_map_compose. now rewrite subst_instance_check_one_fix.
    + red. rewrite -wf2. unfold wf_fixpoint, wf_fixpoint_gen.
      f_equal.
      { rewrite forallb_map. solve_all. cbn. destruct (dbody x) => //. }
      rewrite map_map_compose. now rewrite subst_instance_check_one_fix.
    + unfold cumul_mfixpoint. apply All2_map.
      eapply All2_impl; [exact hmf|].
      cbn. intros d d' [s [cty [cbod [hrarg hname]]]].
      exists (subst_instance_sort u s). repeat split.
      * exact (cty.2 _ _ cu).
      * specialize (cbod.2 _ _ cu) as h.
        rewrite subst_instance_app_ctx fix_context_subst_instance in h.
        rewrite subst_instance_lift fix_context_length in h.
        rewrite fix_context_length length_map. exact h.
      * exact hrarg.
      * exact hname.

  (* C16. cumul_CoFix *)
  - intros Γ pb mfix mfix' idx decl hnth wfΓ g1 g2 hty1 hbod1 hty2 hbod2 wfc1 wfc2
      wf1 wf2 hmf u univs cu.
    cbn. change ((dtype decl)@[u])
      with (dtype (map_def (subst_instance u) (subst_instance u) decl)).
    eapply cumul_CoFix.
    + rewrite nth_error_map hnth //.
    + exact (wfl_su wfΓ cu).
    + eapply cofix_guard_subst_instance; tea.
    + eapply cofix_guard_subst_instance; tea.
    + apply All_map. eapply All_impl; [exact hty1|].
      intros d Hd. unfold on_def_type in *.
      exact (lt_su (j := j_vass d.(dname) d.(dtype)) Hd cu).
    + apply All_map. eapply All_impl; [exact hbod1|].
      intros d Hd. unfold on_def_body in *.
      pose proof (lt_su Hd cu) as h.
      cbn [j_term j_typ j_univ j_rel option_map] in h.
      rewrite subst_instance_app_ctx fix_context_subst_instance in h.
      rewrite subst_instance_lift fix_context_length in h.
      rewrite fix_context_length length_map. exact h.
    + apply All_map. eapply All_impl; [exact hty2|].
      intros d Hd. unfold on_def_type in *.
      exact (lt_su (j := j_vass d.(dname) d.(dtype)) Hd cu).
    + apply All_map. eapply All_impl; [exact hbod2|].
      intros d Hd. unfold on_def_body in *.
      pose proof (lt_su Hd cu) as h.
      cbn [j_term j_typ j_univ j_rel option_map] in h.
      rewrite subst_instance_app_ctx fix_context_subst_instance in h.
      rewrite subst_instance_lift fix_context_length in h.
      rewrite fix_context_length length_map. exact h.
    + red. rewrite -wf1. unfold wf_cofixpoint, wf_cofixpoint_gen.
      rewrite map_map_compose. now rewrite subst_instance_check_one_cofix.
    + red. rewrite -wf2. unfold wf_cofixpoint, wf_cofixpoint_gen.
      rewrite map_map_compose. now rewrite subst_instance_check_one_cofix.
    + unfold cumul_mfixpoint. apply All2_map.
      eapply All2_impl; [exact hmf|].
      cbn. intros d d' [s [cty [cbod [hrarg hname]]]].
      exists (subst_instance_sort u s). repeat split.
      * exact (cty.2 _ _ cu).
      * specialize (cbod.2 _ _ cu) as h.
        rewrite subst_instance_app_ctx fix_context_subst_instance in h.
        rewrite subst_instance_lift fix_context_length in h.
        rewrite fix_context_length length_map. exact h.
      * exact hrarg.
      * exact hname.

  (* C17. cumul_beta *)
  - intros Γ pb na A t a B sB X ht iht hB ihB ha iha u univs cu.
    cbn. rewrite !subst_instance_subst. cbn. eapply cumul_beta.
    + exact (lt_su (j := j_vass na A) X cu).
    + specialize (iht _ _ cu). now rewrite subst_instance_cons in iht.
    + specialize (ihB _ _ cu). now rewrite subst_instance_cons in ihB.
    + exact (iha _ _ cu).

  (* C18. cumul_zeta *)
  - intros Γ pb na A t a B sB X ht iht hB ihB u univs cu.
    cbn. rewrite !subst_instance_subst. cbn. eapply cumul_zeta.
    + exact (lt_su (j := j_vdef na a A) X cu).
    + specialize (iht _ _ cu). now rewrite subst_instance_cons in iht.
    + specialize (ihB _ _ cu). now rewrite subst_instance_cons in ihB.

  (* C19. cumul_rel *)
  - intros Γ pb i body decl wfΓ hnth hbody u univs cu.
    cbn. rewrite !subst_instance_lift.
    eapply (cumul_rel _ _ _ _ i body@[u] (map_decl (subst_instance u) decl)).
    + exact (wfl_su wfΓ cu).
    + rewrite /subst_instance /= /subst_instance_context /map_context nth_error_map hnth //.
    + cbn. rewrite hbody //.

  (* C20. cumul_iota_rel *)
  - intros Γ pb ci mdecl idecl cnum ui args p ps brs br indices predctx ptm isdecl
      ht iht hrel hret ihret Hside Hbrty hnth hlen u univs cu.
    pose proof Hside as Hside0.
    destruct Hside0 as [eq_npars wfp cup wfpctx conv_pctx isallowed Her ind_inst iscof].
    unfold ptm in *. unfold predctx in *. clear ptm predctx.
    set (predctx := case_predicate_context ci.(ci_ind) mdecl idecl p) in *.
    assert (epctx : predctx@[u] = case_predicate_context ci.(ci_ind) mdecl idecl p@[u])
      by exact (subst_instance_case_predicate_context ci.(ci_ind) mdecl idecl p u).
    cbn [subst_instance subst_instance_constr].
    rewrite !subst_instance_mkApps map_app.
    cbn [List.map]. rewrite subst_instance_mkApps.
    rewrite subst_instance_it_mkLambda_or_LetIn epctx.
    rewrite iota_red_subst_instance.
    cbn [subst_instance subst_instance_constr].
    eapply cumul_iota_rel.
    + exact isdecl.
    + specialize (iht _ _ cu).
      rewrite !subst_instance_mkApps map_app in iht. exact iht.
    + pose proof (is_relevant_su hrel cu) as hr'.
      rewrite subst_instance_mkApps map_app in hr'. exact hr'.
    + rewrite -epctx -subst_instance_app_ctx. exact (ihret _ _ cu).
    + exact (csc_su isdecl Hside cu).
    + exact (cbt_su isdecl wfp Hbrty cu).
    + rewrite nth_error_map hnth //.
    + cbn. now len.

  (* C21. cumul_iota_irrel *)
  - exact cumul_iota_irrel_subst_instance.

  (* C22. cumul_fix *)
  - intros Γ pb mfix idx args narg fn arg Targ T ht iht hunf hcstr hnth
      harg iharg hrel u univs cu.
    unfold unfold_fix in hunf.
    destruct (nth_error mfix idx) as [d|] eqn:E; [|discriminate].
    noconf hunf.
    cbn [subst_instance subst_instance_constr].
    rewrite !subst_instance_mkApps. cbn [subst_instance subst_instance_constr].
    eapply cumul_fix.
    + specialize (iht _ _ cu). now rewrite subst_instance_mkApps in iht.
    + unfold unfold_fix. rewrite nth_error_map E.
      cbn [option_map map_def rarg dbody].
      now rewrite subst_instance_subst fix_subst_instance_subst.
    + unfold is_constructor in *.
      destruct (nth_error args (rarg d)) eqn:E2; [|discriminate].
      rewrite nth_error_map E2. cbn [option_map].
      now rewrite isConstruct_app_subst_instance.
    + rewrite nth_error_map hnth //.
    + exact (iharg _ _ cu).
    + exact (is_relevant_su hrel cu).

  (* C23. cumul_cofix_case *)
  - intros Γ pb ip p mfix idx args narg fn brs T ht iht hunf u univs cu.
    unfold unfold_cofix in hunf.
    destruct (nth_error mfix idx) as [d|] eqn:E; [|discriminate].
    noconf hunf.
    cbn [subst_instance subst_instance_constr].
    rewrite !subst_instance_mkApps. cbn [subst_instance subst_instance_constr].
    eapply cumul_cofix_case.
    + specialize (iht _ _ cu).
      cbn [subst_instance subst_instance_constr] in iht.
      rewrite subst_instance_mkApps in iht.
      cbn [subst_instance subst_instance_constr] in iht. exact iht.
    + unfold unfold_cofix. rewrite nth_error_map E.
      cbn [option_map map_def rarg dbody].
      now rewrite subst_instance_subst cofix_subst_instance_subst.

  (* C24. cumul_cofix_proj *)
  - intros Γ pb pr mfix idx args narg fn T ht iht hunf u univs cu.
    unfold unfold_cofix in hunf.
    destruct (nth_error mfix idx) as [d|] eqn:E; [|discriminate].
    noconf hunf.
    cbn [subst_instance subst_instance_constr].
    rewrite !subst_instance_mkApps. cbn [subst_instance subst_instance_constr].
    eapply cumul_cofix_proj.
    + specialize (iht _ _ cu).
      cbn [subst_instance subst_instance_constr] in iht.
      rewrite subst_instance_mkApps in iht.
      cbn [subst_instance subst_instance_constr] in iht. exact iht.
    + unfold unfold_cofix. rewrite nth_error_map E.
      cbn [option_map map_def rarg dbody].
      now rewrite subst_instance_subst cofix_subst_instance_subst.

  (* C25. cumul_delta *)
  - intros Γ pb c decl body isdecl ui ht iht hbody u univs cu.
    cbn. rewrite !subst_instance_two. eapply cumul_delta; tea.
    + specialize (iht _ _ cu). cbn in iht. now rewrite subst_instance_two in iht.

  (* C26. cumul_proj *)
  - intros Γ pb pr args ui arg T ht iht hnth u univs cu.
    cbn. rewrite !subst_instance_mkApps /=.
    eapply cumul_proj.
    + specialize (iht _ _ cu). cbn in iht.
      rewrite subst_instance_mkApps in iht. exact iht.
    + rewrite nth_error_map hnth //.

  (* C27. cumul_PI *)
  - intros Γ pb t v A ht iht hu ihu hirr u univs cu.
    eapply cumul_PI.
    + exact (iht _ _ cu).
    + exact (ihu _ _ cu).
    + exact (is_irrelevant_su hirr cu).

  (* C28. cumul_η_fun *)
  - intros Γ pb na t v A B X ht iht hu ihu c ic u univs cu.
    cbn. eapply cumul_η_fun.
    + exact (lt_su (j := j_vass na A) X cu).
    + exact (iht _ _ cu).
    + exact (ihu _ _ cu).
    + specialize (ic _ _ cu).
      rewrite subst_instance_cons in ic.
      cbn [subst_instance subst_instance_constr] in ic.
      rewrite !subst_instance_lift in ic. exact ic.

  (* C29. cumul_η_record *)
  - intros Γ pb t v pr mdecl idecl cdecl pdecl univ args isdecl ind ht iht hu ihu
      nargs build_record get_proj c ic u univs cu.
    rewrite subst_instance_mkApps /=.
    eapply cumul_η_record; tea.
    + specialize (iht _ _ cu). rewrite subst_instance_mkApps /= in iht. exact iht.
    + specialize (ihu _ _ cu). rewrite subst_instance_mkApps /= in ihu. exact ihu.
    + specialize (ic _ _ cu).
      rewrite !subst_instance_mkApps !map_app !map_mapi /= in ic. exact ic.
Qed.

(** ** The convenient corollaries *)

Lemma typing_subst_instance {Γ t A u univs} :
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  Σ ;;; Γ |- t : A ->
  (Σ.1, univs) ;;; Γ@[u] |- t@[u] : A@[u].
Proof using All.
  intros cu h. exact (fst typing_cumulSpec0_subst_instance _ _ _ h _ _ cu).
Qed.

Lemma cumulSpec0_subst_instance {Γ pb t v A u univs} :
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  @cumulSpec0 cf typing Σ Γ pb t v A ->
  @cumulSpec0 cf typing (Σ.1, univs) Γ@[u] pb t@[u] v@[u] A@[u].
Proof using All.
  intros cu h. exact (snd typing_cumulSpec0_subst_instance _ _ _ _ _ h _ _ cu).
Qed.

Lemma wf_local_subst_instance {Γ u univs} :
  consistent_instance_ext (Σ.1, univs) Σ.2 u ->
  wf_local Σ Γ ->
  wf_local (Σ.1, univs) Γ@[u].
Proof using All.
  intros cu h.
  eapply wfl_su; [|exact cu].
  eapply All_local_env_impl; [exact h|].
  intros Δ j Hj. eapply lift_typing_impl; [exact Hj|].
  intros t T HT. split; [exact HT|].
  intros u' univs' cu'. exact (typing_subst_instance cu' HT).
Qed.

End SubstInstanceTyping.

(* ------------------------------------------------------------------------ *)
(** * The declaration-level corollaries                                       *)
(* ------------------------------------------------------------------------ *)

Section Decl.
Context {cf : checker_flags}.

Lemma typing_subst_instance' Σ φ Γ t T u univs :
  wf_ext_wk (Σ, univs) ->
  (Σ, univs) ;;; Γ |- t : T ->
  consistent_instance_ext (Σ, φ) univs u ->
  (Σ, φ) ;;; Γ@[u] |- t@[u] : T@[u].
Proof using All.
  intros wfΣ h cu.
  exact (typing_subst_instance (Σ := (Σ, univs)) (wfΣ := wfΣ) (univs := φ) cu h).
Qed.

Lemma typing_subst_instance_decl Σ Γ t T c decl u :
  wf Σ.1 ->
  lookup_env Σ.1 c = Some decl ->
  (Σ.1, universes_decl_of_decl decl) ;;; Γ |- t : T ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u ->
  Σ ;;; Γ@[u] |- t@[u] : T@[u].
Proof using All.
  destruct Σ as [Σ φ]. intros wfΣ look h cu.
  eapply typing_subst_instance'; tea.
  split; [exact wfΣ|].
  eapply weaken_lookup_on_global_env'; tea.
Qed.

Lemma cumulSpec0_subst_instance_decl Σ Γ pb t v A c decl u :
  wf Σ.1 ->
  lookup_env Σ.1 c = Some decl ->
  @cumulSpec0 cf typing (Σ.1, universes_decl_of_decl decl) Γ pb t v A ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u ->
  @cumulSpec0 cf typing Σ Γ@[u] pb t@[u] v@[u] A@[u].
Proof using All.
  destruct Σ as [Σ φ]. intros wfΣ look h cu.
  unshelve eapply (cumulSpec0_subst_instance
                     (Σ := (Σ, universes_decl_of_decl decl)) (univs := φ) cu h).
  split; [exact wfΣ|].
  eapply weaken_lookup_on_global_env'; tea.
Qed.

Lemma wf_local_subst_instance_decl Σ Γ c decl u :
  wf Σ.1 ->
  lookup_env Σ.1 c = Some decl ->
  wf_local (Σ.1, universes_decl_of_decl decl) Γ ->
  consistent_instance_ext Σ (universes_decl_of_decl decl) u ->
  wf_local Σ Γ@[u].
Proof using All.
  destruct Σ as [Σ φ]. intros wfΣ look h cu.
  unshelve eapply (wf_local_subst_instance
                     (Σ := (Σ, universes_decl_of_decl decl)) (univs := φ) cu h).
  split; [exact wfΣ|].
  eapply weaken_lookup_on_global_env'; tea.
Qed.

End Decl.
