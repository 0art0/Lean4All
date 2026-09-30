(* Distributed under the terms of the MIT license. *)
(** Dependent projection types under related record observations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICEquality PCUICSubslet PCUICSubstitution
  PCUICWeakeningTyp PCUICContextSubst PCUICClosedTyp PCUICClosed
  PCUICUnivSubst PCUICUnivSubstitutionConv PCUICUnivSubstitutionTyp
  PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICWfUniverses PCUICEndpointTyping PCUICCtxInst
  PCUICCaseInstantiation PCUICAnnotatedSmash PCUICAnnotatedProjection
  PCUICSubstCongr PCUICSigmaCalculus PCUICContextConversionTyp
  PCUICAnnotatedBeta.
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
Set Default Goal Selector "!".

Lemma projection_assumption_context_instance u (Δ : context) :
  assumption_context Δ -> assumption_context (subst_instance u Δ).
Proof. induction 1; cbn; constructor; assumption. Qed.

Lemma projection_conv_subslet2_diag {cf : checker_flags} {Σ : global_env_ext}
    {Γ s s' Δ} :
  conv_subslet (Σ := Σ) Γ s s' Δ -> conv_subslet2 (Σ := Σ) Γ s s' Δ Δ.
Proof. induction 1; constructor; assumption. Qed.

Section Fields.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma annotated_field_typing {Γ Δ u n na sd A} :
  wf_local Σ (Γ ,,, subst_instance u Δ) ->
  nth_error Δ n = Some (vass na sd A) ->
  Σ ;;; Γ ,,, subst_instance u (skipn (S n) Δ) |- A@[u] : tSort (subst_instance_sort u sd).
Proof using Type.
  intros hw hn.
  assert (hn' : nth_error (Γ ,,, subst_instance u Δ) n =
    Some (vass na (subst_instance_sort u sd) A@[u])).
  { rw nth_error_app_lt; [rw subst_instance_length; exact (nth_error_Some_length hn)|].
    change (nth_error (map (subst_instance u) Δ) n =
      Some (vass na (subst_instance_sort u sd) A@[u])). now rw nth_error_map hn. }
  pose proof (hj := All_local_env_nth_error hw hn').
  assert (he : skipn (S n) (Γ ,,, subst_instance u Δ) =
    Γ ,,, subst_instance u (skipn (S n) Δ)).
  { unfold app_context. rw skipn_app.
    assert (hlen : S n <= #|subst_instance u Δ|).
    { rw subst_instance_length. pose proof (nth_error_Some_length hn). lia. }
    rw (proj2 (Nat.sub_0_le _ _) hlen). cbn [skipn].
    change (skipn (S n) (map (subst_instance u) Δ) ++ Γ =
      map (subst_instance u) (skipn (S n) Δ) ++ Γ). now rw map_skipn. }
  rw he in hj. exact (unlift_TypUniv hj).
Qed.

Definition projection_arguments ind md id u pars c k :=
  record_projections ind md.(ind_npars) u pars
    (map (fun pd => subst_instance_sort u pd.(proj_sort)) id.(ind_projs)) c k ++ List.rev pars.
Definition projection_prefix md cd u k :=
  subst_instance u (skipn (context_assumptions cd.(cstr_args) - k)
    (smash_context [] (md.(ind_params) ,,, cd.(cstr_args)))).

Lemma projection_observations_subslet {Γ ind md id cd u pars pars' c c'} :
  declared_constructor Σ (ind, 0) md id cd ->
  on_projections md ind.(inductive_mind) ind.(inductive_ind) id id.(ind_indices) cd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  Σ ;;; Γ |- c : tInd ind u pars -> Σ ;;; Γ |- c' : tInd ind u pars' ->
  #|pars| = md.(ind_npars) -> #|pars'| = md.(ind_npars) ->
  ctx_inst (typing Σ) Γ pars (List.rev (subst_instance u md.(ind_params))) ->
  ctx_inst (typing Σ) Γ pars' (List.rev (subst_instance u md.(ind_params))) ->
  conv_subslet (Σ := Σ) Γ (List.rev pars) (List.rev pars')
    (subst_instance u (smash_context [] md.(ind_params))) ->
  (forall k pd, nth_error id.(ind_projs) k = Some pd ->
    cumulSpec0 typing Σ Γ Conv
      (tProj (mkProjection ind md.(ind_npars) k) u pars (subst_instance_sort u pd.(proj_sort)) c)
      (tProj (mkProjection ind md.(ind_npars) k) u pars' (subst_instance_sort u pd.(proj_sort)) c')
      (subst0 (c :: List.rev pars) pd.(proj_type)@[u])) ->
  forall k, k <= context_assumptions cd.(cstr_args) ->
  conv_subslet (Σ := Σ) Γ
    (projection_arguments ind md id u pars c k)
    (projection_arguments ind md id u pars' c' k)
    (projection_prefix md cd u k).
Proof using wfΣ.
  intros hd hps hu hc hc' hl hl' hi hi' hp hobs k hk.
  induction k as [|k ih].
  - unfold projection_arguments, projection_prefix. cbn [record_projections app].
    rw Nat.sub_0_r projection_parameters_suffix. exact hp.
  - specialize (ih ltac:(lia)).
    pose proof (hplen := on_projs_all _ _ _ _ _ _ hps).
    destruct (nth_error id.(ind_projs) k) as [pd|] eqn:hpd.
    2:{ apply nth_error_None in hpd. lia. }
    pose proof (hpd0 := nth_error_alli hpd (on_projs _ _ _ _ _ _ hps)).
    set (Sctx := smash_context [] (md.(ind_params) ,,, cd.(cstr_args))).
    set (N := context_assumptions cd.(cstr_args)) in *.
    change (match nth_error Sctx (N - S k) with
      | Some d => on_proj md id ind.(inductive_mind) ind.(inductive_ind) k pd d
      | None => False end) in hpd0.
    destruct (nth_error Sctx (N - S k)) as [d|] eqn:hn; [|contradiction hpd0].
    pose proof (hb := annotated_assumption_nth (assumption_context_smash_nil _) hn).
    destruct d as [na [b|] A sd]; [discriminate hb|].
    assert (hskip : skipn (N - S k) Sctx = vass na sd A :: skipn (N - k) Sctx).
    { rw (annotated_skipn_nth _ _ _ hn). f_equal. f_equal. lia. }
    assert (hpt : forall pars0 c0, #|pars0| = md.(ind_npars) ->
      subst0 (c0 :: List.rev pars0) pd.(proj_type)@[u] =
      subst0 (projection_arguments ind md id u pars0 c0 k) A@[u]).
    { intros pars0 c0 hlen. apply (instantiate_projection_type (d := vass na sd A));
        [exact hpd0|exact (subst_instance_id_mdecl Σ u md hu)| |lia].
      rw hlen. symmetry. exact (onNpars (on_declared_inductive (proj1 hd)).1). }
    assert (hdp : declared_projection Σ (mkProjection ind md.(ind_npars) k) md id cd pd)
      by exact (conj hd (conj hpd eq_refl)).
    pose proof (ht := declared_projection_typing hdp hc hl hi).
    pose proof (ht' := declared_projection_typing hdp hc' hl' hi').
    pose proof (he := hobs k pd hpd).
    rw (hpt pars c hl) in ht, he. rw (hpt pars' c' hl') in ht'.
    unfold projection_prefix. fold Sctx N. rw hskip.
    cbn [subst_instance subst_instance_context map_context_su].
    unfold projection_arguments. cbn [record_projections].
    rw nth_error_map hpd. cbn [option_map app].
    constructor; [exact ih|exact ht|exact ht'|exact he].
Qed.

End Fields.

Section ProjectionEndpoints.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma projection_scrutinee_right {Γ p md id cd pd u args args' c c'} :
  declared_projection Σ p md id cd pd ->
  ctx_inst (typing Σ) Γ args' (List.rev (subst_instance u md.(ind_params))) ->
  cumul_ctx_inst (fun Δ t t' A => cumulSpec0 typing Σ Δ Conv t t' A)
    Γ args args' (List.rev (subst_instance u md.(ind_params))) ->
  Σ ;;; Γ |- c : tInd p.(proj_ind) u args ->
  Σ ;;; Γ |- c' : tInd p.(proj_ind) u args ->
  Σ ;;; Γ |- c' : tInd p.(proj_ind) u args'.
Proof using wfΣ.
  intros hd hi' hargs hc hc'.
  destruct (on_declared_projection hd) as [[_ _] [[[_ hps] _] _]].
  pose proof (hnoidx := on_projs_noidx _ _ _ _ _ _ hps).
  apply length_zero_iff_nil in hnoidx.
  pose proof (hu := annotated_scrutinee_instance (proj1 (proj1 hd)) hc).
  pose proof (hw := typing_wf_local hc).
  assert (htel : ind_telescope md id u = subst_instance u md.(ind_params)).
  { unfold ind_telescope. rw hnoidx. reflexivity. }
  assert (hconv : cumulSpec0 typing Σ Γ Conv
    (tInd p.(proj_ind) u args) (tInd p.(proj_ind) u args')
    (tSort (subst_instance_sort u id.(ind_sort)))).
  { eapply cumul_Ind; [exact hw|exact (proj1 (proj1 hd))|exact hu|exact hu
      |reflexivity|].
    now rw htel. }
  eapply type_Cumul; [exact hc'| |exact hconv].
  eapply type_Ind; [exact hw|exact (proj1 (proj1 hd))|exact hu|].
  now rw htel.
Qed.

Lemma projection_type_conversion {Γ p md id cd pd u args args' c c'} :
  declared_projection Σ p md id cd pd ->
  Σ ;;; Γ |- c : tInd p.(proj_ind) u args ->
  Σ ;;; Γ |- c' : tInd p.(proj_ind) u args' ->
  #|args| = md.(ind_npars) -> #|args'| = md.(ind_npars) ->
  ctx_inst (typing Σ) Γ args (List.rev (subst_instance u md.(ind_params))) ->
  ctx_inst (typing Σ) Γ args' (List.rev (subst_instance u md.(ind_params))) ->
  cumul_ctx_inst (fun Δ t t' A => cumulSpec0 typing Σ Δ Conv t t' A)
    Γ args args' (List.rev (subst_instance u md.(ind_params))) ->
  conv_subslet (Σ := Σ) Γ (List.rev args) (List.rev args')
    (subst_instance u (smash_context [] md.(ind_params))) ->
  cumulSpec0 typing Σ Γ Conv c c' (tInd p.(proj_ind) u args) ->
  cumulSpec0 typing Σ Γ Conv
    (subst0 (c :: List.rev args) pd.(proj_type)@[u])
    (subst0 (c' :: List.rev args') pd.(proj_type)@[u])
    (tSort (subst_instance_sort u pd.(proj_sort))).
Proof using wfΣ.
  intros hd hc hc' hlen hlen' hi hi' hargs hpars hcc.
  pose proof (hu := annotated_scrutinee_instance (proj1 (proj1 hd)) hc).
  destruct (on_declared_projection hd) as [[_ _] [[[_ hps] hbound] _]].
  pose proof (hpd := proj1 (proj2 hd)).
  pose proof (hplen := on_projs_all _ _ _ _ _ _ hps).
  pose proof (hp := nth_error_alli hpd (on_projs _ _ _ _ _ _ hps)).
  set (fields := smash_context [] (md.(ind_params) ,,, cd.(cstr_args))) in *.
  set (N := context_assumptions cd.(cstr_args)) in *.
  change (match nth_error fields (N - S p.(proj_arg)) with
    | Some d => on_proj md id p.(proj_ind).(inductive_mind)
        p.(proj_ind).(inductive_ind) p.(proj_arg) pd d
    | None => False end) in hp.
  destruct (nth_error fields (N - S p.(proj_arg))) as [d|] eqn:hfield;
    [|contradiction hp].
  pose proof (hb := annotated_assumption_nth (assumption_context_smash_nil _) hfield).
  destruct d as [na [b|] A sd]; [discriminate hb|].
  pose proof (hsort := on_proj_sort _ _ _ _ _ _ _ hp).
  assert (hobs : forall k pd0, nth_error id.(ind_projs) k = Some pd0 ->
    cumulSpec0 typing Σ Γ Conv
      (tProj (mkProjection p.(proj_ind) md.(ind_npars) k) u args
        (subst_instance_sort u pd0.(proj_sort)) c)
      (tProj (mkProjection p.(proj_ind) md.(ind_npars) k) u args'
        (subst_instance_sort u pd0.(proj_sort)) c')
      (subst0 (c :: List.rev args) pd0.(proj_type)@[u])).
  { intros k pd0 hk.
    assert (hd0 : declared_projection Σ
      (mkProjection p.(proj_ind) md.(ind_npars) k) md id cd pd0)
      by exact (conj (proj1 hd) (conj hk eq_refl)).
    eapply cumul_Proj;
      [exact hd0|apply compare_sort_refl| | |exact hu|exact hu|exact hlen| |
       exact hargs|exact hcc|reflexivity].
    { exact (typing_wf_sort wfΣ (declared_projection_sorting hd0 hc hlen hi)). }
    { (* the two observations record the SAME instance *)
      apply cmp_universe_instance_refl; intro x; reflexivity. }
    exact (declared_projection_sorting hd0 hc hlen hi). }
  pose proof (hsub := projection_observations_subslet (proj1 hd) hps hu
    hc hc' hlen hlen' hi hi' hpars hobs p.(proj_arg) ltac:(lia)).
  set (prefix := subst_instance u (skipn (N - p.(proj_arg)) fields)).
  assert (hleft : subst0 (c :: List.rev args) pd.(proj_type)@[u] =
    subst0 (projection_arguments p.(proj_ind) md id u args c p.(proj_arg)) A@[u]).
  { apply (instantiate_projection_type (d := vass na sd A));
      [exact hp|exact (subst_instance_id_mdecl Σ u md hu)| |rw hplen; lia].
    rw hlen. symmetry. exact (onNpars (on_declared_inductive (proj1 (proj1 hd))).1). }
  assert (hright : subst0 (c' :: List.rev args') pd.(proj_type)@[u] =
    subst0 (projection_arguments p.(proj_ind) md id u args' c' p.(proj_arg)) A@[u]).
  { apply (instantiate_projection_type (d := vass na sd A));
      [exact hp|exact (subst_instance_id_mdecl Σ u md hu)| |rw hplen; lia].
    rw hlen'. symmetry. exact (onNpars (on_declared_inductive (proj1 (proj1 hd))).1). }
  assert (hA : Σ ;;; Γ ,,, prefix |- A@[u] : tSort (subst_instance_sort u sd)).
  { unfold prefix. replace (N - p.(proj_arg)) with (S (N - S p.(proj_arg))) by lia.
    eapply annotated_field_typing.
    - unfold fields in hfield. exact (projection_fields_wf (proj1 hd) hps hu hc hlen hi).
    - exact hfield. }
  assert (hsub2 : conv_subslet2 (Σ := Σ) Γ
    (projection_arguments p.(proj_ind) md id u args c p.(proj_arg))
    (projection_arguments p.(proj_ind) md id u args' c' p.(proj_arg))
    prefix prefix).
  { apply projection_conv_subslet2_diag.
    unfold projection_prefix in hsub. exact hsub. }
  cbn in hsort. rw hleft hright hsort. cbn.
  pose proof (hx := typing_subst_congr_list2 (typing_wf_local hc)
    (typing_wf_local hA) (cumul_ctx_pb_refl (typing_wf_local hA)) hsub2 hA).
  cbn in hx. exact hx.
Qed.

(** The scrutinee at the RIGHT node's instance.  Only [cumul_Ind] reaches that
    type, and it is what asks the congruence for the two instances'
    consistency; the right arguments are walked at the right instance by
    transporting the walk across the two instantiations of one telescope, as
    [ept_Ind] does for a saturated node. *)
Lemma projection_scrutinee_instance {Γ p md id cd pd u u' args args' c'} :
  declared_projection Σ p md id cd pd ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  consistent_instance_ext Σ md.(ind_universes) u' ->
  wf_local Σ Γ ->
  cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args'
    (List.rev (subst_instance u md.(ind_params))) ->
  Σ ;;; Γ |- c' : tInd p.(proj_ind) u args ->
  (Σ ;;; Γ |- c' : tInd p.(proj_ind) u' args')
  × ctx_inst (typing Σ) Γ args'
      (List.rev (subst_instance u' md.(ind_params))).
Proof using wfΣ.
  intros hd hui hu hu' hw hargs hc'.
  destruct (on_declared_projection hd) as [[_ _] [[[_ hps] _] _]].
  pose proof (hnoidx := on_projs_noidx _ _ _ _ _ _ hps).
  apply length_zero_iff_nil in hnoidx.
  assert (htel : forall v, ind_telescope md id v = subst_instance v md.(ind_params)).
  { intro v. unfold ind_telescope. rw hnoidx. reflexivity. }
  assert (hargs' : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ args args'
    (List.rev (ind_telescope md id u))) by (rw htel; exact hargs).
  pose proof (hept := ept_Ind hw (proj1 (proj1 hd)) hu hu' hui hargs').
  assert (hconv : cumulSpec0 typing Σ Γ Conv
    (tInd p.(proj_ind) u args) (tInd p.(proj_ind) u' args')
    (tSort (subst_instance_sort u id.(ind_sort)))).
  { eapply cumul_Ind; [exact hw|exact (proj1 (proj1 hd))|exact hu|exact hu'
      |exact hui|exact (cumul_ctx_inst_impl hargs' (fun _ _ _ h => h.1))]. }
  split.
  - eapply type_Cumul; [exact hc'|exact (snd hept)|exact hconv].
  - (* the right arguments, walked at the RIGHT instance *)
    destruct (ept_ind_telescope hw (proj1 (proj1 hd)) hu) as [hwu _].
    destruct (ept_ind_telescope hw (proj1 (proj1 hd)) hu') as [hwu' _].
    pose proof (hi' := (cumul_ctx_inst_subslet hwu hargs').1).
    assert (hargs'' : ctx_inst (typing Σ) Γ args'
      (List.rev (ind_telescope md id u'))).
    { unfold ind_telescope in hi' |- *.
      exact (ctx_inst_instances (ept_ind_lookup (proj1 (proj1 hd))) hu hu' hui
               hw (ept_ind_telescope_decl (proj1 (proj1 hd))) hi'). }
    rw (htel u') in hargs''. exact hargs''.
Qed.

Lemma ept_Proj {Γ p md id cd pd u u' args args' s s' c c'} :
  declared_projection Σ p md id cd pd ->
  compare_sort Σ Conv s s' -> wf_sort Σ s' ->
  cmp_universe_instance (compare_universe Σ Conv) u u' ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  consistent_instance_ext Σ md.(ind_universes) u' ->
  #|args| = md.(ind_npars) ->
  Σ ;;; Γ |- subst0 (c :: List.rev args) pd.(proj_type)@[u] : tSort s ->
  cumul_ctx_inst (fun Δ t t' A =>
    cumulSpec0 typing Σ Δ Conv t t' A ×
    (Σ ;;; Δ |- t : A) × (Σ ;;; Δ |- t' : A))
    Γ args args' (List.rev (subst_instance u md.(ind_params))) ->
  cumulSpec0 typing Σ Γ Conv c c' (tInd p.(proj_ind) u args) ->
  ept (Σ := Σ) Γ c c' (tInd p.(proj_ind) u args) ->
  compare_sort Σ Conv (subst_instance_sort u pd.(proj_sort)) s ->
  ept (Σ := Σ) Γ (tProj p u args s c) (tProj p u' args' s' c')
    (subst0 (c :: List.rev args) pd.(proj_type)@[u]).
Proof using wfΣ.
  intros hd eqs ws' hui hu hu' hlen hs hargs hcc [hc hc0'] hsort.
  pose proof (hi := cumul_ctx_inst_left hargs).
  pose proof (hwpars := ept_cstr_telescope (typing_wf_local hc) (proj1 hd)
    (annotated_scrutinee_instance (proj1 (proj1 hd)) hc)).
  destruct (on_declared_projection hd) as [[_ _] [[[_ hps] _] _]].
  pose proof (hnoidx := on_projs_noidx _ _ _ _ _ _ hps).
  apply length_zero_iff_nil in hnoidx.
  assert (hwP : wf_local Σ (Γ ,,, subst_instance u md.(ind_params))).
  { unfold cstr_telescope in hwpars. rw app_context_assoc in hwpars.
    exact (All_local_env_app_inv hwpars).1. }
  pose proof (hwalk := cumul_ctx_inst_subslet hwP hargs).
  destruct hwalk as [hi' [ss [ss' [hcs [hcs' hsub2]]]]].
  assert (hpars : conv_subslet (Σ := Σ) Γ (List.rev args) (List.rev args')
    (subst_instance u (smash_context [] md.(ind_params)))).
  { rw annotated_smash_instance.
    exact (annotated_conv_subslet_smash hcs hcs'
      (conv_subslet_of_conv_subslet2_diag hsub2 eq_refl)). }
  assert (hlen' : #|args'| = md.(ind_npars)).
  { pose proof (ctx_inst_length hi'). rw context_assumptions_rev
      context_assumptions_subst_instance (onNpars (on_declared_inductive (proj1 (proj1 hd))).1) in H.
    exact H. }
  pose proof (hc' := projection_scrutinee_right hd hi'
    (cumul_ctx_inst_impl hargs (fun _ _ _ h => h.1)) hc hc0').
  split.
  - eapply type_Proj;
      [exact hd|exact (annotated_scrutinee_instance (proj1 (proj1 hd)) hc)
      |exact hc|exact hlen|exact hi|exact hs|exact hsort].
  - pose proof (htsort := declared_projection_sorting hd hc hlen hi).
    pose proof (htconv := projection_type_conversion hd hc hc' hlen hlen' hi hi'
      (cumul_ctx_inst_impl hargs (fun _ _ _ h => h.1)) hpars hcc).
    pose proof (ws := typing_wf_sort wfΣ hs).
    pose proof (wsd := typing_wf_sort wfΣ htsort).
    pose proof (hss := cumul_Sort typing Σ Γ Conv _ _ (typing_wf_local hc)
      wsd ws hsort).
    (* Everything above stands at the LEFT instance.  The right node records
       its OWN, so its scrutinee, its walk and its type move there, and the two
       instantiations of the projection's declared type are related by the
       universe instance congruence. *)
    destruct (projection_scrutinee_instance hd hui hu hu'
                (typing_wf_local hc) hargs hc0') as [hc'' hi''].
    pose proof (htsortU' := declared_projection_sorting hd hc'' hlen' hi'').
    pose proof (wsdU' := typing_wf_sort wfΣ htsortU').
    assert (esortU : compare_sort Σ Conv (subst_instance_sort u pd.(proj_sort))
                       (subst_instance_sort u' pd.(proj_sort)))
      by (apply (compare_sort_substu _ Conv); exact hui).
    (* the declared field type at the two instances: the fields before this one
       record the instance too, so the two substitutions differ and the
       congruence is read under both of them *)
    pose proof (cInst := declared_projection_instance_conv hd hu hu' hui
                           hc' hc'' hlen' hi' hi'').
    assert (cFull : cumulSpec0 typing Σ Γ Conv
      (subst0 (c :: List.rev args) pd.(proj_type)@[u])
      (subst0 (c' :: List.rev args') pd.(proj_type)@[u'])
      (tSort (subst_instance_sort u pd.(proj_sort)))).
    { eapply cumul_Trans;
        [exact (wf_local_closed_context (typing_wf_local hc))
        |exact htconv|exact cInst]. }
    assert (htconvs : cumulSpec0 typing Σ Γ Conv
      (subst0 (c :: List.rev args) pd.(proj_type)@[u])
      (subst0 (c' :: List.rev args') pd.(proj_type)@[u']) (tSort s)).
    { eapply cumul_Cumul; [exact cFull| |exact hss].
      exact (type_Sort Σ Γ s (typing_wf_local hs) ws). }
    (* the right node's own sort condition and sorting *)
    assert (hsortU' : compare_sort Σ Conv
              (subst_instance_sort u' pd.(proj_sort)) s').
    { eapply compare_sort_trans; [apply compare_sort_sym'; exact esortU|].
      eapply compare_sort_trans; [exact hsort|exact eqs]. }
    assert (htsortU's : Σ ;;; Γ |-
      subst0 (c' :: List.rev args') pd.(proj_type)@[u'] : tSort s')
      by exact (typing_sort_move wsdU' ws' hsortU' (typing_wf_local hc)
                  htsortU').
    assert (ht' : Σ ;;; Γ |- tProj p u' args' s' c' :
      subst0 (c' :: List.rev args') pd.(proj_type)@[u']).
    { eapply type_Proj;
        [exact hd|exact hu'|exact hc''|exact hlen'|exact hi''|exact htsortU's
        |exact hsortU']. }
    eapply type_Cumul; [exact ht'|exact hs|]. now apply cumul_Sym.
Qed.

End ProjectionEndpoints.
