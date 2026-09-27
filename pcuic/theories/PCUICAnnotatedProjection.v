(* Distributed under the terms of the MIT license. *)
(** Typing the dependent fields of annotated primitive projections. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICSubslet PCUICSubstitution
  PCUICWeakeningTyp PCUICContextSubst PCUICClosedTyp PCUICClosed
  PCUICUnivSubst PCUICUnivSubstitutionConv PCUICUnivSubstitutionTyp
  PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICEndpointTyping PCUICCtxInst
  PCUICCaseInstantiation PCUICAnnotatedValidity PCUICAnnotatedSmash PCUICSigmaCalculus.
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
Set Default Goal Selector "!".

Fixpoint record_projections ind npars u pars sorts c k :=
  match k with
  | 0 => []
  | S k =>
    tProj (mkProjection ind npars k) u pars
      (match nth_error sorts k with Some s => s | None => Sort.type0 end) c ::
    record_projections ind npars u pars sorts c k
  end.

Lemma record_projections_length ind npars u pars sorts c k :
  #|record_projections ind npars u pars sorts c k| = k.
Proof. induction k; cbn; congruence. Qed.

Lemma projection_parameter_substitution (P : context) pars c :
  assumption_context P -> #|P| = #|pars| ->
  map (subst0 (c :: List.rev pars)) (to_extended_list_k P 1) = pars.
Proof.
  intros hass hlen.
  rw (to_extended_list_k_lift 1 0) map_map_compose.
  transitivity (map (subst0 (List.rev pars)) (to_extended_list_k P 0)).
  - apply map_ext. intro t. exact (annotated_subst_insert c (List.rev pars) 0 t).
  - exact (context_subst_subst_to_extended_list_k
      (context_subst_assumption_context P pars hass hlen)).
Qed.

Lemma instantiate_projection_list ind npars u v pars P sorts c k :
  subst_instance_instance u v = u ->
  assumption_context P -> #|P| = #|pars| -> k <= #|sorts| ->
  map (fun t => subst0 (c :: List.rev pars) t@[u])
    (projs ind npars v (to_extended_list_k P 1) sorts k) =
  record_projections ind npars u pars (map (subst_instance_sort u) sorts) c k.
Proof.
  intros huv hass hlen hk. induction k as [|k ih]; [reflexivity|].
  cbn [projs record_projections].
  destruct (nth_error sorts k) as [s|] eqn:hn.
  - rw nth_error_map hn. cbn [option_map].
    cbn -[subst_instance_instance subst_instance_sort]. rw huv.
    rw PCUICUnivSubst.map_subst_instance_to_extended_list_k.
    rw (projection_parameter_substitution P pars c hass hlen).
    rw Nat.sub_diag /= lift0_id. f_equal. apply ih. lia.
  - apply nth_error_None in hn. lia.
Qed.

Lemma instantiate_projection_type {ind md id k pd d u pars c} :
  on_proj md id ind.(inductive_mind) ind.(inductive_ind) k pd d ->
  subst_instance_instance u (abstract_ind_instance md) = u ->
  #|pars| = context_assumptions md.(ind_params) ->
  k <= #|id.(ind_projs)| ->
  subst0 (c :: List.rev pars) pd.(proj_type)@[u] =
  subst0 (record_projections ind md.(ind_npars) u pars
    (map (fun pd => subst_instance_sort u pd.(proj_sort)) id.(ind_projs)) c k ++ List.rev pars)
    d.(decl_type)@[u].
Proof.
  destruct ind as [mind i]. intros hp hu hn hk. cbn in hp. rw (on_proj_type _ _ _ _ _ _ _ hp).
  rw subst_instance_subst subst_instance_lift.
  rw -(Nat.add_0_r 0) distr_subst_rec.
  cbn [Nat.add]. rw length_map projs_length map_map_compose.
  rw (instantiate_projection_list (mkInd mind i) md.(ind_npars) u (abstract_ind_instance md)
    pars (smash_context [] md.(ind_params)) (map proj_sort id.(ind_projs)) c k
    hu (assumption_context_smash_nil _) ltac:(now len) ltac:(now rw length_map)).
  rw map_map_compose Nat.add_0_r annotated_subst_insert.
  rw subst_app_simpl. now rw record_projections_length.
Qed.

Lemma annotated_skipn_nth {A} (l : list A) n x :
  nth_error l n = Some x -> skipn n l = x :: skipn (S n) l.
Proof.
  induction l in n |- *; destruct n; cbn; try discriminate.
  - now intros [= ->].
  - intro h. now apply IHl.
Qed.

Lemma annotated_assumption_nth {Δ d n} :
  assumption_context Δ -> nth_error Δ n = Some d -> d.(decl_body) = None.
Proof.
  intros ha. induction ha in n |- *; destruct n; cbn; try discriminate.
  - now intros [= <-].
  - apply IHha.
Qed.

Lemma projection_parameters_suffix P A :
  skipn (context_assumptions A) (smash_context [] (P ,,, A)) = smash_context [] P.
Proof.
  rw annotated_smash_app /app_context skipn_app.
  assert (hlen : #|expand_lets_ctx P (smash_context [] A)| = context_assumptions A) by now len.
  rw -hlen skipn_all Nat.sub_diag. reflexivity.
Qed.

Section ProjectionTyping.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {Γ : context} {ind : inductive} {md : mutual_inductive_body}
  {id : one_inductive_body} {cd : constructor_body} {u : Instance.t}
  {pars : list term} {c : term}.
Context (hd : declared_constructor Σ (ind, 0) md id cd).
Context (hps : on_projections md ind.(inductive_mind) ind.(inductive_ind)
  id id.(ind_indices) cd).
Context (hu : consistent_instance_ext Σ md.(ind_universes) u).
Context (hc : Σ ;;; Γ |- c : tInd ind u pars).
Context (hlenpars : #|pars| = md.(ind_npars)).
Context (hip : ctx_inst (typing Σ) Γ pars (List.rev (subst_instance u md.(ind_params)))).

Let fields := smash_context [] (md.(ind_params) ,,, cd.(cstr_args)).
Let nfields := context_assumptions cd.(cstr_args).
Let sorts := map (fun pd => subst_instance_sort u pd.(proj_sort)) id.(ind_projs).
Let rprojs k := record_projections ind md.(ind_npars) u pars sorts c k.

Lemma projection_fields_wf : wf_local Σ (Γ ,,, subst_instance u fields).
Proof using All.
  unfold fields. rw annotated_smash_instance.
  apply annotated_wf_smash. rw subst_instance_app_ctx.
  exact (ept_cstr_telescope (typing_wf_local hc) hd hu).
Qed.

Lemma projection_parameters_subslet :
  subslet Σ Γ (List.rev pars) (subst_instance u (smash_context [] md.(ind_params))).
Proof using All.
  rw annotated_smash_instance.
  apply (annotated_subslet_smash (ctx_inst_context_subst hip)).
  apply ctx_inst_subslet.
  pose proof (hw := ept_cstr_telescope (typing_wf_local hc) hd hu).
  unfold cstr_telescope in hw. rw app_context_assoc in hw.
  exact (All_local_env_app_inv hw).1.
Qed.

Lemma projection_prefix_subslet k : k <= nfields ->
  subslet Σ Γ (rprojs k ++ List.rev pars)
    (subst_instance u (skipn (nfields - k) fields)).
Proof using All.
  induction k as [|k ih]; intro hk.
  - cbn [rprojs record_projections app]. rw Nat.sub_0_r.
    unfold fields, nfields. rw projection_parameters_suffix.
    exact projection_parameters_subslet.
  - specialize (ih ltac:(lia)).
    assert (hplen : #|id.(ind_projs)| = nfields) by exact (on_projs_all _ _ _ _ _ _ hps).
    destruct (nth_error id.(ind_projs) k) as [pd|] eqn:hpd.
    2:{ apply nth_error_None in hpd. lia. }
    pose proof (hp := nth_error_alli hpd (on_projs _ _ _ _ _ _ hps)).
    change (on_projection md id ind.(inductive_mind) ind.(inductive_ind) cd k pd) in hp.
    change (match nth_error fields (nfields - S k) with
      | Some d => on_proj md id ind.(inductive_mind) ind.(inductive_ind) k pd d
      | None => False end) in hp.
    destruct (nth_error fields (nfields - S k)) as [d|] eqn:hfield; [|contradiction hp].
    pose proof (hsort := on_proj_sort _ _ _ _ _ _ _ hp).
    assert (hass : assumption_context fields) by exact (assumption_context_smash_nil _).
    assert (hb : d.(decl_body) = None).
    { exact (annotated_assumption_nth hass hfield). }
    destruct d as [na [b|] A sd]; [discriminate hb|].
    assert (hskip : skipn (nfields - S k) fields =
      vass na sd A :: skipn (nfields - k) fields).
    { rw (annotated_skipn_nth _ _ _ hfield). f_equal. f_equal. lia. }
    assert (hw : wf_local Σ (Γ ,,, subst_instance u fields)) by exact projection_fields_wf.
    assert (hn : nth_error (Γ ,,, subst_instance u fields) (nfields - S k) =
      Some (vass na (subst_instance_sort u sd) A@[u])).
    { rw nth_error_app_lt; [rw subst_instance_length; exact (nth_error_Some_length hfield)|].
      change (nth_error (map (subst_instance u) fields) (nfields - S k) =
        Some (vass na (subst_instance_sort u sd) A@[u])).
      now rw nth_error_map hfield. }
    pose proof (hj := All_local_env_nth_error hw hn).
    assert (heskip : skipn (S (nfields - S k)) (Γ ,,, subst_instance u fields) =
      Γ ,,, subst_instance u (skipn (nfields - k) fields)).
    { unfold app_context. rw skipn_app.
      assert (hnlen : S (nfields - S k) <= #|subst_instance u fields|).
      { rw subst_instance_length. pose proof (nth_error_Some_length hfield). lia. }
      rw (proj2 (Nat.sub_0_le _ _) hnlen). cbn [skipn].
      change (skipn (S (nfields - S k)) (map (subst_instance u) fields) ++ Γ =
        map (subst_instance u) (skipn (nfields - k) fields) ++ Γ).
      rw -map_skipn. f_equal. f_equal. f_equal. lia. }
    rw heskip in hj.
    pose proof (hA := substitution (Δ := []) ih (unlift_TypUniv hj)).
    assert (hpt : subst0 (c :: List.rev pars) pd.(proj_type)@[u] =
      subst0 (rprojs k ++ List.rev pars) A@[u]).
    { apply (instantiate_projection_type (d := vass na sd A)); [exact hp| | |lia].
      - exact (subst_instance_id_mdecl Σ u md hu).
      - rw hlenpars. symmetry. exact (onNpars (on_declared_inductive (proj1 hd)).1). }
    assert (hdp : declared_projection Σ (mkProjection ind md.(ind_npars) k) md id cd pd)
      by exact (conj hd (conj hpd eq_refl)).
    assert (hproj : Σ ;;; Γ |- tProj (mkProjection ind md.(ind_npars) k) u pars
      (subst_instance_sort u pd.(proj_sort)) c : subst0 (rprojs k ++ List.rev pars) A@[u]).
    { rw -hpt. eapply type_Proj; [exact hdp|exact hc|exact hlenpars|exact hip| |reflexivity].
      rw hpt hsort. exact hA. }
    rw hskip. cbn [subst_instance subst_instance_context map_context_su].
    unfold rprojs at 1. cbn [record_projections].
    unfold sorts. rw nth_error_map hpd. cbn [option_map app].
    constructor; [exact ih|exact hproj].
Qed.

End ProjectionTyping.

Section ProjectionInversion.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma annotated_projection_inversion {Γ p u pars s c T} :
  Σ ;;; Γ |- tProj p u pars s c : T ->
  ∑ md id cd pd,
    declared_projection Σ p md id cd pd ×
    (Σ ;;; Γ |- c : tInd p.(proj_ind) u pars) ×
    (#|pars| = md.(ind_npars)) ×
    ctx_inst (typing Σ) Γ pars (List.rev (subst_instance u md.(ind_params))) ×
    (Σ ;;; Γ |- subst0 (c :: List.rev pars) pd.(proj_type)@[u] : tSort s) ×
    compare_sort Σ Conv (subst_instance_sort u pd.(proj_sort)) s ×
    (forall t, Σ ;;; Γ |- t : subst0 (c :: List.rev pars) pd.(proj_type)@[u] ->
      Σ ;;; Γ |- t : T).
Proof using Type.
  clear wfΣ. intro ht. depind ht.
  - exists mdecl, idecl, cdecl, pdecl. exact (d, (ht1, (e, (c0, (ht2, (c1, fun t h => h)))))).
  - destruct IHht1
      as [md [id [cd [pd [hd [hc [hlen [hi [hs [hcompat hr]]]]]]]]]].
    exists md, id, cd, pd. refine (hd, (hc, (hlen, (hi, (hs, (hcompat, _)))))).
    intros t h. eapply type_Cumul; [exact (hr _ h)|exact ht2|exact c].
Qed.

Lemma annotated_ind_instance {Γ ind u args T md id} :
  declared_inductive Σ ind md id -> Σ ;;; Γ |- tInd ind u args : T ->
  consistent_instance_ext Σ md.(ind_universes) u.
Proof using wfΣ.
  intros hd ht. depind ht.
  - assert (he : mdecl = md /\ idecl = id).
    { pose proof hd as hd1. pose proof d as hd2.
      unshelve eapply declared_inductive_to_gen in hd1; tea.
      unshelve eapply declared_inductive_to_gen in hd2; tea.
      exact (declared_inductive_inj hd1 hd2). }
    destruct he as [-> ->]. assumption.
  - eauto.
Qed.

Lemma annotated_scrutinee_instance {Γ ind u args c md id} :
  declared_inductive Σ ind md id -> Σ ;;; Γ |- c : tInd ind u args ->
  consistent_instance_ext Σ md.(ind_universes) u.
Proof using wfΣ.
  intros hd hc. destruct (annotated_validity hc) as [s hs].
  exact (annotated_ind_instance hd hs).
Qed.

End ProjectionInversion.

Section DeclaredProjectionTyping.
Context {cf : checker_flags} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma annotated_subslet_head {Γ a s Δ} :
  subslet Σ Γ (a :: s) Δ -> ∑ T, Σ ;;; Γ |- a : T.
Proof using Type. intro hs. depelim hs; eexists; eassumption. Qed.

Lemma annotated_projection_unique {p md id cd pd md' id' cd' pd'} :
  declared_projection Σ p md id cd pd -> declared_projection Σ p md' id' cd' pd' ->
  md = md' /\ id = id' /\ cd = cd' /\ pd = pd'.
Proof using wfΣ.
  intros hd hd'.
  unshelve eapply declared_projection_to_gen in hd; tea.
  unshelve eapply declared_projection_to_gen in hd'; tea.
  exact (declared_projection_inj hd hd').
Qed.

Lemma declared_projection_sorting {Γ p md id cd pd u pars c} :
  declared_projection Σ p md id cd pd ->
  Σ ;;; Γ |- c : tInd p.(proj_ind) u pars ->
  #|pars| = md.(ind_npars) ->
  ctx_inst (typing Σ) Γ pars (List.rev (subst_instance u md.(ind_params))) ->
  Σ ;;; Γ |- subst0 (c :: List.rev pars) pd.(proj_type)@[u]
    : tSort (subst_instance_sort u pd.(proj_sort)).
Proof using wfΣ.
  intros hd hc hlen hi.
  pose proof (hu := annotated_scrutinee_instance (proj1 (proj1 hd)) hc).
  destruct (on_declared_projection hd) as [[_ _] [[[_ hps] hbound] _]].
  pose proof (hs := projection_prefix_subslet (proj1 hd) hps hu hc hlen hi (S p.(proj_arg)) ltac:(lia)).
  change (subslet Σ Γ
    (record_projections p.(proj_ind) md.(ind_npars) u pars
      (map (fun pd => subst_instance_sort u pd.(proj_sort)) id.(ind_projs)) c (S p.(proj_arg)) ++ List.rev pars)
    (subst_instance u (skipn (context_assumptions cd.(cstr_args) - S p.(proj_arg))
      (smash_context [] (md.(ind_params) ,,, cd.(cstr_args)))))) in hs.
  cbn [record_projections] in hs.
  rw nth_error_map (proj1 (proj2 hd)) in hs. cbn [option_map app] in hs.
  assert (ep : mkProjection p.(proj_ind) md.(ind_npars) p.(proj_arg) = p).
  { rw (proj2 (proj2 hd)). destruct p; reflexivity. }
  rw ep in hs.
  destruct (annotated_subslet_head hs) as [T ht].
  destruct (annotated_projection_inversion ht) as [md' [id' [cd' [pd' [hd' [_ [_ [_ [hpt [_ _]]]]]]]]]].
  destruct (annotated_projection_unique hd hd') as [-> [-> [-> ->]]]. exact hpt.
Qed.

Lemma declared_projection_typing {Γ p md id cd pd u pars c} :
  declared_projection Σ p md id cd pd ->
  Σ ;;; Γ |- c : tInd p.(proj_ind) u pars ->
  #|pars| = md.(ind_npars) ->
  ctx_inst (typing Σ) Γ pars (List.rev (subst_instance u md.(ind_params))) ->
  Σ ;;; Γ |- tProj p u pars (subst_instance_sort u pd.(proj_sort)) c
    : subst0 (c :: List.rev pars) pd.(proj_type)@[u].
Proof using wfΣ.
  intros hd hc hlen hi. eapply type_Proj; [exact hd|exact hc|exact hlen|exact hi| |reflexivity].
  exact (declared_projection_sorting hd hc hlen hi).
Qed.

End DeclaredProjectionTyping.
