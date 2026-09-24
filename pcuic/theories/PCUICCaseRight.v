(* Distributed under the terms of the MIT license. *)
(** Type the right endpoint of case congruence. *)

From Stdlib Require Import ssreflect ssrbool.
From Stdlib Require Import Lia.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICEquality
  PCUICContextSubst PCUICSubslet PCUICSubstitution PCUICClosed
  PCUICSigmaCalculus PCUICValidity PCUICValidityCase PCUICValidityProj
  PCUICCasePredicate PCUICInduction PCUICIndSpine PCUICTypeJoin
  PCUICOpenStatementsCore PCUICCumulTypingCore PCUICCaseWalk
  PCUICUnivSubstitutionConv PCUICWfUniverses.
From MetaRocq.PCUIC.Typing Require Import PCUICSubstCongr
  PCUICContextConversionTyp PCUICRenameTyp PCUICUnivSubstitutionTyp
  PCUICWeakeningEnvTyp PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICChainProdInj
  PCUICCaseDiscriminator PCUICAlgoConvCompleteness.
From Equations Require Import Equations.
From Equations.Prop Require Import DepElim.

Set Default Goal Selector "!".
Local Open Scope type_scope.

Implicit Types (cf : checker_flags).

Section CaseRight.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context (hIndLF : ind_telescope_let_free Σ).

Abbreviation spec := (fun Δ x y z => @cumulSpec0 cf typing Σ Δ Conv x y z).

(** The predicate context is an assumption context: with the declared
    telescope let-free the let-expansion inside [ind_predicate_context] does
    nothing, so it is the index block with the [as] binder on top. *)
Lemma assumption_context_ind_predicate_context {ind mdecl idecl} :
  declared_inductive Σ ind mdecl idecl ->
  assumption_context (ind_predicate_context ind mdecl idecl).
Proof using hIndLF.
  intro decli.
  pose proof (hass := hIndLF _ _ _ decli).
  destruct (assumption_context_app _ _ hass) as [hassi hassp].
  rw /ind_predicate_context /=
     (expand_lets_ctx_assumption_context _ _ hassp).
  now constructor.
Qed.

Lemma assumption_context_inst_pred_ctx {ind mdecl idecl pars u} :
  declared_inductive Σ ind mdecl idecl ->
  assumption_context
    (inst_case_context pars u (ind_predicate_context ind mdecl idecl)).
Proof using hIndLF.
  intro decli.
  apply assumption_context_subst_context.
  apply assumption_context_subst_instance.
  exact (assumption_context_ind_predicate_context decli).
Qed.

(** The walk's two halves as substitution relations: the parameters at the two
    instances of the declared parameter context, and the indices at the two
    INSTANTIATED index contexts. Both come from one application of
    [PCUICCaseWalk.conv_subslet2_of_walk_ctx] to the whole telescope, cut by
    [PCUICChainProdInj.conv_subslet2_skipn] and
    [PCUICSubstCongr.conv_subslet2_firstn]; the cut is exactly at the
    parameters because the walk consumes one argument per declaration. *)
Lemma walk_subslet2_halves {Γ mdecl idecl u u' pars pars' idx idx'} :
  assumption_context (ind_params mdecl ,,, ind_indices idecl) ->
  #|idx| = #|ind_indices idecl| ->
  #|idx'| = #|ind_indices idecl| ->
  ctx_inst (typing Σ) Γ (pars ++ idx)
    (List.rev ((ind_params mdecl ,,, ind_indices idecl)@[u])) ->
  ctx_inst (typing Σ) Γ (pars' ++ idx')
    (List.rev ((ind_params mdecl ,,, ind_indices idecl)@[u'])) ->
  cumul_ctx_inst spec Γ (pars ++ idx) (pars' ++ idx')
    (List.rev ((ind_params mdecl ,,, ind_indices idecl)@[u])) ->
  conv_subslet2 (Σ := Σ) Γ (List.rev pars) (List.rev pars')
    ((ind_params mdecl)@[u]) ((ind_params mdecl)@[u'])
  × conv_subslet2 (Σ := Σ) Γ (List.rev idx) (List.rev idx')
      (inst_case_context pars u (ind_indices idecl))
      (inst_case_context pars' u' (ind_indices idecl)).
Proof using wfΣ.
  intros hass hleni hleni' hi hi' hw.
  assert (hassu : forall v, assumption_context
                    ((ind_params mdecl ,,, ind_indices idecl)@[v]))
    by (intro v; exact (assumption_context_subst_instance v _ hass)).
  pose proof (hfull := conv_subslet2_of_walk_ctx
                         ((ind_params mdecl ,,, ind_indices idecl)@[u])
                         ((ind_params mdecl ,,, ind_indices idecl)@[u'])
                         (hassu u) (hassu u') ltac:(len) hw hi hi').
  rw !subst_instance_app_ctx in hfull.
  rw !List.rev_app_distr in hfull.
  assert (eli : #|(ind_indices idecl)@[u]| = #|List.rev idx|)
    by (rw List.length_rev; len; lia).
  assert (eli' : #|(ind_indices idecl)@[u']| = #|List.rev idx'|)
    by (rw List.length_rev; len; lia).
  assert (esk : forall (n : nat) (l r : list term),
            n = #|l| -> skipn n (l ++ r) = r).
  { intros n l r e. rw e. now apply skipn_all_app. }
  assert (efi : forall (n : nat) (l r : list term),
            n = #|l| -> firstn n (l ++ r) = l).
  { intros n l r e. rw e.
    now rw firstn_app firstn_all Nat.sub_diag /= app_nil_r. }
  assert (elenI : #|(ind_indices idecl)@[u]| = #|(ind_indices idecl)@[u']|)
    by (rw !length_map; reflexivity).
  split.
  - pose proof (h := conv_subslet2_skipn ((ind_params mdecl)@[u])
                       ((ind_params mdecl)@[u']) ((ind_indices idecl)@[u])
                       ((ind_indices idecl)@[u']) elenI hfull).
    rw (esk _ _ _ eli) (esk _ _ _ eli') in h. exact h.
  - pose proof (h := conv_subslet2_firstn ((ind_params mdecl)@[u])
                       ((ind_params mdecl)@[u']) ((ind_indices idecl)@[u])
                       ((ind_indices idecl)@[u']) elenI hfull).
    rw (esk _ _ _ eli) (esk _ _ _ eli')
       (efi _ _ _ eli) (efi _ _ _ eli') in h.
    exact h.
Qed.

(** The two predicate contexts, aligned. The index blocks move by the walk's
    parameter half through [PCUICCaseWalk.pred_ctx_rel_gen2], and the result is
    read at the two predicates' own binder names, which is where the rule's
    [eq_context_upto_names] premises on the two [pcontext]s are used. *)
Lemma pred_ctx_cumul {Γ ci p p' ps ps' indices indices' mdecl idecl} :
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl indices predctx ->
  case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p' ps' mdecl idecl indices' predctx' ->
  cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst) ->
  conv_subslet2 (Σ := Σ) Γ (List.rev p.(pparams)) (List.rev p'.(pparams))
    ((ind_params mdecl)@[p.(puinst)]) ((ind_params mdecl)@[p'.(puinst)]) ->
  cumul_ctx Σ (Γ ,,, predctx') (Γ ,,, predctx).
Proof using wfΣ hIndLF.
  intros predctx predctx' isdecl hside hside' hui hp2.
  destruct hside as [_ _ cu wfpctx convpctx _ _ _ _ _ _].
  destruct hside' as [_ _ cu' wfpctx' convpctx' _ _ _ _ _ _].
  pose proof (wfΓ := (All_local_env_app_inv wfpctx).1).
  set (Θ := ind_predicate_context ci.(ci_ind) mdecl idecl) in *.
  pose proof (hrel := pred_ctx_rel_gen2 hIndLF p.(pparams) p'.(pparams) isdecl
                        cu cu' hui wfΓ hp2).
  (* the two contexts, up to their binder names *)
  assert (ex : eq_context_upto_names predctx
                 (inst_case_context p.(pparams) p.(puinst) Θ)).
  { rw /predctx (case_predicate_context_eq convpctx).
    exact (inst_case_context_alpha _ _ _ _ convpctx). }
  assert (ey : eq_context_upto_names predctx'
                 (inst_case_context p'.(pparams) p'.(puinst) Θ)).
  { rw /predctx' (case_predicate_context_eq convpctx').
    exact (inst_case_context_alpha _ _ _ _ convpctx'). }
  (* well formedness of the unnamed primed context, by substituting the primed
     parameters into the predicate context at their instance *)
  destruct (pred_ctx_rel_halves hIndLF isdecl cu cu' hui wfΓ)
    as (_ & _ & _ & wfXu').
  assert (wfY' : wf_local Σ (Γ ,,, inst_case_context p'.(pparams) p'.(puinst) Θ))
    by exact (substitution_wf_local (conv_subslet2_right hp2) wfXu').
  exact (conv_ctx_rel_move (cumul_ctx_pb_refl wfΓ) wfpctx'
           (assumption_context_inst_pred_ctx isdecl) ey ex
           (conv_ctx_rel_sym wfΓ wfY' hrel)).
Qed.

(** The right scrutinee at the RIGHT parameter spine. Its typing at the left
    spine is endpoint typing on the rule's own scrutinee premise; what is added
    here is the congruence between the two spines, at the inductive's declared
    sort, and the primed spine's own sorting, which the primed side condition's
    [ctx_inst] gives. The two sorts are the declared one at the two instances,
    and the instances agreeing pointwise is what moves one to the other. *)
Lemma scrut_right_typing {Γ ind mdecl idecl u u' pars pars' idx idx' c'} :
  declared_inductive Σ ind mdecl idecl ->
  wf_local Σ Γ ->
  consistent_instance_ext Σ (ind_universes mdecl) u ->
  consistent_instance_ext Σ (ind_universes mdecl) u' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  ctx_inst (typing Σ) Γ (pars ++ idx)
    (List.rev ((ind_params mdecl ,,, ind_indices idecl)@[u])) ->
  ctx_inst (typing Σ) Γ (pars' ++ idx')
    (List.rev ((ind_params mdecl ,,, ind_indices idecl)@[u'])) ->
  cumul_ctx_inst spec Γ (pars ++ idx) (pars' ++ idx')
    (List.rev ((ind_params mdecl ,,, ind_indices idecl)@[u])) ->
  Σ ;;; Γ |- c' : mkApps (tInd ind u) (pars ++ idx) ->
  Σ ;;; Γ |- c' : mkApps (tInd ind u') (pars' ++ idx').
Proof using wfΣ hIndLF.
  intros decli wfΓ cu cu' hui hi hi' hw hc'.
  pose proof (wfΞ := ind_params_indices_wf_local decli).
  pose proof (hcv := ind_app_conv_of_walk hIndLF decli wfΓ cu cu' hui hi hw).
  (* the primed spine's own sorting, at the primed instance's declared sort *)
  destruct (ctx_inst_spine_subst (ind_telescope_wf_local decli cu' wfΞ wfΓ) hi')
    as [sub' hsub'].
  pose proof (hB' := ind_app_sorted decli cu' wfΓ hsub').
  (* and moved to the left instance's, the two being the same declared sort *)
  assert (hB : Σ ;;; Γ |- mkApps (tInd ind u') (pars' ++ idx')
                 : tSort ((ind_sort idecl)@[u])).
  { eapply (type_Cumul Σ Γ _ _ _ (Sort.super ((ind_sort idecl)@[u])));
      [exact hB'| |].
    - apply type_Sort; [exact wfΓ|exact (ind_sort_wf decli cu wfΓ)].
    - eapply cumul_Sort;
        [exact wfΓ|exact (ind_sort_wf decli cu' wfΓ)
        |exact (ind_sort_wf decli cu wfΓ)|].
      exact (compare_sort_instances_agree (φ := Σ) (ind_sort idecl)
               (cmp_universe_instance_sym _ _ _ _ hui)). }
  exact (type_Cumul Σ Γ c' _ _ _ hc' hB hcv).
Qed.

(** The two predicate spines as a substitution relation over the two predicate
    contexts. The index block is the walk's index half, read at the two
    contexts' own binder names; the scrutinee's entry is the rule's own
    conversion premise, whose type is exactly what the predicate context's last
    declaration prescribes
    ([PCUICCasePredicate.case_predicate_spine_subst_split]). *)
Lemma pred_spine_subslet2 {Γ ci p p' ps ps' c c' indices indices' mdecl idecl} :
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl indices predctx ->
  case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p' ps' mdecl idecl indices' predctx' ->
  Σ ;;; Γ |- c : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices) ->
  Σ ;;; Γ |- c'
    : mkApps (tInd ci.(ci_ind) p'.(puinst)) (p'.(pparams) ++ indices') ->
  spec Γ c c' (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
  conv_subslet2 (Σ := Σ) Γ (List.rev indices) (List.rev indices')
    (inst_case_context p.(pparams) p.(puinst) (ind_indices idecl))
    (inst_case_context p'.(pparams) p'.(puinst) (ind_indices idecl)) ->
  conv_subslet2 (Σ := Σ) Γ (c :: List.rev indices) (c' :: List.rev indices')
    predctx predctx'.
Proof using wfΣ hIndLF.
  intros predctx predctx' isdecl hside hside' hc hc' hconv hidx.
  pose proof (hass := hIndLF _ _ _ isdecl).
  destruct (assumption_context_app _ _ hass) as [hassi hassp].
  assert (eexp : expand_lets_ctx (ind_params mdecl) (ind_indices idecl)
                 = ind_indices idecl)
    by exact (expand_lets_ctx_assumption_context _ _ hassp).
  assert (hassI : forall pars v,
            assumption_context (inst_case_context pars v (ind_indices idecl))).
  { intros pars v. apply assumption_context_subst_context.
    exact (assumption_context_subst_instance _ _ hassi). }
  pose proof (hside0 := hside).
  destruct hside0 as [_ _ _ wfpctx _ _ _ _ _ _ _].
  pose proof (wfΓ := (All_local_env_app_inv wfpctx).1).
  destruct (case_predicate_spine_subst_split wfΓ isdecl hside hc)
    as (na & ty & Δidx & sind & epred & hcsidx & _ & hidxalpha & hty).
  destruct (case_predicate_spine_subst_split wfΓ isdecl hside' hc')
    as (na' & ty' & Δidx' & sind' & epred' & hcsidx' & _ & hidxalpha' & hty').
  rw eexp in hidxalpha, hidxalpha'.
  assert (hassidx : assumption_context Δidx)
    by exact (assumption_context_alpha
                (eq_context_upto_names_sym hidxalpha) (hassI _ _)).
  assert (hassidx' : assumption_context Δidx')
    by exact (assumption_context_alpha
                (eq_context_upto_names_sym hidxalpha') (hassI _ _)).
  rw (context_subst_assumption_rev hassidx hcsidx) in hty.
  rw (context_subst_assumption_rev hassidx' hcsidx') in hty'.
  rw /predctx /predctx' epred epred'.
  refine (conv_subslet2_ass Γ Δidx Δidx' (List.rev indices) (List.rev indices')
            na na' ty ty' c c' _ _ _ _).
  - exact (conv_subslet2_alpha hidx (eq_context_upto_names_sym hidxalpha)
             (eq_context_upto_names_sym hidxalpha')).
  - rw hty. exact hc.
  - rw hty'. exact hc'.
  - rw hty. exact hconv.
Qed.

(** [CaseRightStatement] for one instance, given the two judgements endpoint
    typing supplies about the rule's own premises: the scrutinee premise's two
    ends, and the right return type's sorting at the LEFT sort, which is the
    right end of the predicate's own return-type comparison. Both premises are
    strictly smaller than the case node, so the [cumul_Case] case of endpoint
    typing has them at the bound it is handed. *)
Theorem case_right_of_endpoints
    {Γ ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl} :
  let predctx := case_predicate_context ci.(ci_ind) mdecl idecl p in
  let ptm := it_mkLambda_or_LetIn predctx p.(preturn) in
  let predctx' := case_predicate_context ci.(ci_ind) mdecl idecl p' in
  let ptm' := it_mkLambda_or_LetIn predctx' p'.(preturn) in
  declared_inductive Σ ci.(ci_ind) mdecl idecl ->
  Σ ;;; Γ ,,, predctx |- p.(preturn) : tSort ps ->
  case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl indices predctx ->
  case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p ps mdecl idecl ptm brs ->
  Σ ;;; Γ ,,, predctx' |- p'.(preturn) : tSort ps' ->
  case_side_conditions (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p' ps' mdecl idecl indices' predctx' ->
  case_branch_typing (fun Σ Γ => All_local_env (lift_typing1 (typing Σ)) Γ)
    typing Σ Γ ci p' ps' mdecl idecl ptm' brs' ->
  cumul_predicate spec (compare_universe Σ Conv) Γ p p'
    (List.rev ((ind_params mdecl ,,, ind_indices idecl)@[p.(puinst)])) ps ->
  spec Γ c c' (mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
  cumul_branches spec Γ p brs brs' typs ->
  (Σ ;;; Γ |- c
     : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
  (Σ ;;; Γ |- c'
     : mkApps (tInd ci.(ci_ind) p.(puinst)) (p.(pparams) ++ indices)) ->
  (Σ ;;; Γ ,,, inst_case_predicate_context p |- p'.(preturn) : tSort ps) ->
  ∑ s, (Σ ;;; Γ |- c'
          : mkApps (tInd ci.(ci_ind) p'.(puinst)) (p'.(pparams) ++ indices'))
       × (Σ ;;; Γ |- mkApps ptm (indices ++ [c]) : tSort s)
       × spec Γ (mkApps ptm' (indices' ++ [c'])) (mkApps ptm (indices ++ [c]))
           (tSort s).
Proof using wfΣ hIndLF.
  intros predctx ptm predctx' ptm'.
  intros isdecl hret hside hbrs hret' hside' hbrs' hpred hcv hbr hc hc'0 hret0.
  destruct hpred as (hwalk & hui & _ & hpreturn).
  pose proof (hside0 := hside). pose proof (hside'0 := hside').
  destruct hside0 as [_ wfpred cu wfpctx convpctx _ _ indinst _ _ eqidx].
  destruct hside'0 as [_ wfpred' cu' wfpctx' convpctx' _ _ indinst' _ _ eqidx'].
  (* the predicate context is the instantiated one, the rule's own
     [eq_context_upto_names] premise on [pcontext] making the two equal *)
  assert (hret2 : Σ ;;; Γ ,,, predctx |- p'.(preturn) : tSort ps).
  { rw /predctx (case_predicate_context_eq convpctx). exact hret0. }
  pose proof (wfΓ := (All_local_env_app_inv wfpctx).1).
  pose proof (hcl := wf_local_closed_context wfΓ).
  pose proof (hass := hIndLF _ _ _ isdecl).
  destruct (assumption_context_app _ _ hass) as [hassi hassp].
  (* the walk, at the two index lists the side conditions pin *)
  rw eqidx eqidx' in hwalk.
  (* the two index blocks have the declared length *)
  assert (hlen : forall (pars idxs : list term) (v : Instance.t),
            ctx_inst (typing Σ) Γ (pars ++ idxs)
              (List.rev ((ind_params mdecl ,,, ind_indices idecl)@[v])) ->
            #|pars| = ind_npars mdecl ->
            #|idxs| = #|ind_indices idecl|).
  { intros pars idxs v h e.
    pose proof (h0 := ctx_inst_length h).
    rw context_assumptions_rev context_assumptions_subst_instance
      context_assumptions_app length_app (assumption_context_len hassi) in h0.
    rw -(onNpars (on_declared_inductive isdecl).1)
       (assumption_context_len hassp) in e.
    rw (assumption_context_len hassp) in h0. lia. }
  pose proof (hleni := hlen _ _ _ indinst (proj1 wfpred)).
  pose proof (hleni' := hlen _ _ _ indinst' (proj1 wfpred')).
  (* the walk's two halves *)
  destruct (walk_subslet2_halves hass hleni hleni' indinst indinst' hwalk)
    as [hp2 hidx].
  (* (1) the right scrutinee, at the right parameter spine *)
  pose proof (hc'1 := scrut_right_typing isdecl wfΓ cu cu' hui indinst indinst'
                        hwalk hc'0).
  (* the two predicate contexts and the two predicate spines *)
  pose proof (hcc := pred_ctx_cumul isdecl hside hside' hui hp2).
  pose proof (hcs2 := pred_spine_subslet2 isdecl hside hside' hc hc'1 hcv hidx).
  destruct (pred_spine_typed wfΓ isdecl hside hc hret)
    as (_ & htyped & sP & spP).
  destruct (pred_spine_typed wfΓ isdecl hside' hc'1 hret')
    as (_ & _ & sP' & spP').
  (* the predicate contexts are assumption contexts, so their substitutions
     are the reversed argument lists *)
  assert (halphaP : eq_context_upto_names predctx
            (inst_case_context p.(pparams) p.(puinst)
               (ind_predicate_context ci.(ci_ind) mdecl idecl))).
  { rw /predctx (case_predicate_context_eq convpctx).
    exact (inst_case_context_alpha _ _ _ _ convpctx). }
  assert (halphaP' : eq_context_upto_names predctx'
            (inst_case_context p'.(pparams) p'.(puinst)
               (ind_predicate_context ci.(ci_ind) mdecl idecl))).
  { rw /predctx' (case_predicate_context_eq convpctx').
    exact (inst_case_context_alpha _ _ _ _ convpctx'). }
  assert (hassP : assumption_context predctx)
    by exact (assumption_context_alpha (eq_context_upto_names_sym halphaP)
                (assumption_context_inst_pred_ctx isdecl)).
  assert (hassP' : assumption_context predctx')
    by exact (assumption_context_alpha (eq_context_upto_names_sym halphaP')
                (assumption_context_inst_pred_ctx isdecl)).
  pose proof (spP0 := spP). destruct spP0 as [_ _ csP subP].
  pose proof (spP'0 := spP'). destruct spP'0 as [_ _ csP' subP'].
  assert (esP : sP = c :: List.rev indices).
  { rw (context_subst_assumption_rev hassP csP) List.rev_app_distr.
    reflexivity. }
  assert (esP' : sP' = c' :: List.rev indices').
  { rw (context_subst_assumption_rev hassP' csP') List.rev_app_distr.
    reflexivity. }
  rw -esP -esP' in hcs2.
  (* (3) each case type reduces to its own substituted return type *)
  destruct (beta_telescope (Σ := Σ) spP hassP hret) as [_ [hbeta _]].
  assert (hret3 : Σ ;;; Γ ,,, predctx' |- p'.(preturn) : tSort ps)
    by exact (context_cumulativity_typing hcc wfpctx' hret2).
  destruct (beta_telescope (Σ := Σ) spP' hassP' hret3) as [_ [hbeta' _]].
  (* and the two substituted return types are related in two steps: the
     return types' own comparison substituted, then the substitution moved *)
  assert (hpret : spec (Γ ,,, predctx) p.(preturn) p'.(preturn) (tSort ps)).
  { rw /predctx (case_predicate_context_eq convpctx). exact hpreturn. }
  pose proof (hm1 := conv_subslet_subst_conv wfΓ wfpctx subP hpret).
  cbn in hm1.
  pose proof (hm2 := typing_subst_congr_list2 wfΓ wfpctx' hcc hcs2 hret2).
  cbn in hm2.
  exists ps. refine (hc'1, (htyped, _)).
  apply (cumul_Sym typing Σ Γ Conv).
  eapply cumul_Trans; [exact hcl|exact hbeta|].
  eapply cumul_Trans; [exact hcl|exact hm1|].
  eapply cumul_Trans; [exact hcl|exact hm2|].
  exact (cumul_Sym typing Σ Γ Conv _ _ _ hbeta').
Qed.

(** And the obligation itself, from endpoint typing. This is not how the
    [cumul_Case] case of Conversion/PCUICCumulTyping.cumul_typing uses the
    theorem above, since that would close the loop the bounded machinery
    exists to avoid: the case reads the two judgements off its own bound
    instead. It records what the obligation costs once endpoint typing is
    available, and it is what a caller with endpoint typing in hand may use. *)
Corollary case_right_of_endpoint_typing
    (hgaps : PCUICCumulTypingCore.CumulTypingStatement Σ) :
  CaseRightStatement Σ.
Proof using wfΣ hIndLF.
  intros Γ ci p p' ps ps' c c' brs brs' typs indices indices' mdecl idecl.
  intros predctx ptm predctx' ptm'.
  intros isdecl hret hside hbrs hret' hside' hbrs' hpred hcv hbr.
  destruct (hgaps _ _ _ _ _ hcv) as [hc hc'].
  exact (case_right_of_endpoints isdecl hret hside hbrs hret' hside' hbrs'
           hpred hcv hbr hc hc'
           (snd (hgaps _ _ _ _ _ (hpred.2.2).2))).
Qed.

End CaseRight.
