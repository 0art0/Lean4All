(* Distributed under the terms of the MIT license. *)
(** Typing the dependent fields of annotated primitive projections. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICLiftSubst
  PCUICTyping PCUICCumulativitySpec PCUICSubslet PCUICSubstitution
  PCUICWeakeningTyp PCUICContextSubst PCUICClosedTyp PCUICClosed
  PCUICUnivSubst PCUICUnivSubstitutionConv PCUICUnivSubstitutionTyp
  PCUICGlobalEnv PCUICWeakeningEnvTyp PCUICConversionBoundary PCUICCtxInst
  PCUICEquality PCUICSubstCongr PCUICWfUniverses
  PCUICCaseInstantiation PCUICAnnotatedTypingBoundary PCUICAnnotatedSmash PCUICSigmaCalculus.
From MetaRocq.PCUIC.Typing Require Import PCUICUnivInstanceCongr.
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.

Section AbstractPositivity.
Context {positivity_criterion : PositivityCriterion} {positivity_stable : PositivityStable}.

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
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.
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
  exact (conv_boundary_cstr_telescope (typing_wf_local hc) hd hu).
Qed.

Lemma projection_parameters_subslet :
  subslet Σ Γ (List.rev pars) (subst_instance u (smash_context [] md.(ind_params))).
Proof using All.
  rw annotated_smash_instance.
  apply (annotated_subslet_smash (ctx_inst_context_subst hip)).
  apply ctx_inst_subslet.
  pose proof (hw := conv_boundary_cstr_telescope (typing_wf_local hc) hd hu).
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
    pose proof (hp := unbox (nth_error_alli hpd (on_projs _ _ _ _ _ _ hps))).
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
    { rw -hpt. eapply type_Proj;
        [exact hdp|exact hu|exact hc|exact hlenpars|exact hip| |reflexivity].
      rw hpt hsort. exact hA. }
    rw hskip. cbn [subst_instance subst_instance_context map_context_su].
    unfold rprojs at 1. cbn [record_projections].
    unfold sorts. rw nth_error_map hpd. cbn [option_map app].
    constructor; [exact ih|exact hproj].
Qed.

End ProjectionTyping.

(** ** The eta expansion of a record value walks its constructor's telescope

    The expansion is a constructor NODE, so typing it asks for the telescope
    walk, and the projections' own typings come as a substitution for the
    SMASHED fields ([projection_prefix_subslet]).  Reading that substitution
    back as a walk is [PCUICCtxInst.ctx_inst_of_smash], so what is left here is
    to line up the two lists: the walk's arguments are the parameters followed
    by the projections in INCREASING order, while the substitution is the
    projections in decreasing order followed by the reversed parameters. *)
Lemma record_projections_rev_firstn ind npars u pars (l : list projection_body)
    c k :
  k <= #|l| ->
  record_projections ind npars u pars
    (map (fun pd => subst_instance_sort u pd.(proj_sort)) l) c k
  = List.rev (List.firstn k (mapi (fun i pd =>
      tProj (mkProjection ind npars i) u pars
        (subst_instance u pd.(proj_sort)) c) l)).
Proof.
  induction k as [|k ih]; intro hk; [reflexivity|].
  cbn [record_projections].
  destruct (nth_error l k) as [pd|] eqn:hpd.
  2:{ apply nth_error_None in hpd. lia. }
  rw (rev_firstn_S _ k (tProj (mkProjection ind npars k) u pars
    (subst_instance u pd.(proj_sort)) c)).
  1:{ rw nth_error_mapi hpd. reflexivity. }
  rw nth_error_map hpd /=. f_equal. apply ih. lia.
Qed.

(** The two orders: the projections a record's expansion applies, in increasing
    order, reversed, are the ones a projection's substitution carries. *)
Lemma record_projections_rev ind npars u pars (l : list projection_body) c :
  record_projections ind npars u pars
    (map (fun pd => subst_instance_sort u pd.(proj_sort)) l) c #|l|
  = List.rev (mapi (fun i pd =>
      tProj (mkProjection ind npars i) u pars
        (subst_instance u pd.(proj_sort)) c) l).
Proof.
  rw (record_projections_rev_firstn ind npars u pars l c #|l| (le_n _)).
  f_equal. apply firstn_all2. now len.
Qed.

Section RecordEtaWalk.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {Γ : context} {ind : inductive} {md : mutual_inductive_body}
  {id : one_inductive_body} {cd : constructor_body} {u : Instance.t}
  {pars : list term} {x : term}.
Context (hd : declared_constructor Σ (ind, 0) md id cd).
Context (heta : eta_record id = true).
Context (hu : consistent_instance_ext Σ md.(ind_universes) u).
Context (hx : Σ ;;; Γ |- x : tInd ind u pars).
Context (hlenpars : #|pars| = md.(ind_npars)).
Context (hip : ctx_inst (typing Σ) Γ pars
  (List.rev (subst_instance u md.(ind_params)))).

(** The record's data, read off the eta flag: one constructor, which is the
    declared one, and as many projections as the constructor has fields. *)
Lemma record_eta_one_ctor : id.(ind_ctors) = [cd].
Proof using hd heta.
  pose proof (he := heta). pose proof (hcd := proj2 hd).
  unfold eta_record in he.
  destruct (ind_ctors id) as [|cd0 [|cd1 cs]] eqn:ectors; try discriminate he.
  cbn in hcd. injection hcd as e. rw e. reflexivity.
Qed.

Lemma record_eta_fields :
  #|id.(ind_projs)| = context_assumptions cd.(cstr_args).
Proof using hd heta.
  pose proof (he := heta). unfold eta_record in he.
  rw record_eta_one_ctor in he.
  destruct id.(ind_indices); try discriminate he.
  now apply Nat.eqb_eq in he.
Qed.

(** The parameters alone, as a substitution for the smashed parameters.  This
    is [projection_parameters_subslet] without the projections, which a record
    with NO field does not have. *)
Lemma record_parameters_subslet :
  subslet Σ Γ (List.rev pars)
    (subst_instance u (smash_context [] md.(ind_params))).
Proof using All.
  rw annotated_smash_instance.
  apply (annotated_subslet_smash (ctx_inst_context_subst hip)).
  apply ctx_inst_subslet.
  pose proof (hw := conv_boundary_cstr_telescope (typing_wf_local hx) hd hu).
  unfold cstr_telescope in hw. rw app_context_assoc in hw.
  exact (All_local_env_app_inv hw).1.
Qed.

Lemma record_eta_subslet :
  subslet Σ Γ
    (List.rev (pars ++ PCUICCumulativitySpec.record_projections ind md id u pars x))
    (subst_instance u (smash_context [] (md.(ind_params) ,,, cd.(cstr_args)))).
Proof using All.
  rw rev_app_distr.
  change (PCUICCumulativitySpec.record_projections ind md id u pars x)
    with (mapi (fun i pd => tProj (mkProjection ind md.(ind_npars) i) u pars
      (subst_instance u pd.(proj_sort)) x) id.(ind_projs)).
  rw -(record_projections_rev ind md.(ind_npars) u pars id.(ind_projs) x).
  rw record_eta_fields.
  destruct (ind_projs id) as [|pd0 ps] eqn:eprojs.
  2:{ (* at least one field, so the block declares its projections *)
      pose proof (ho := (on_declared_inductive (proj1 hd)).2.(onProjections)).
      rw eprojs record_eta_one_ctor in ho. cbn in ho.
      rw -eprojs.
      pose proof (hs := projection_prefix_subslet hd ho hu hx hlenpars hip
        (context_assumptions cd.(cstr_args)) (le_n _)).
      rw Nat.sub_diag skipn_0 in hs. exact hs. }
  (* no field: the walk is the parameters', and smashing the constructor's
     arguments adds nothing *)
  assert (hnf : context_assumptions cd.(cstr_args) = 0)
    by (rw -record_eta_fields eprojs; reflexivity).
  rw hnf /=.
  assert (hsm : smash_context [] (md.(ind_params) ,,, cd.(cstr_args))
      = smash_context [] md.(ind_params)).
  { rw -(projection_parameters_suffix md.(ind_params) cd.(cstr_args)) hnf
      skipn_0. reflexivity. }
  rw hsm. exact record_parameters_subslet.
Qed.

Theorem record_eta_instantiation :
  ctx_inst (typing Σ) Γ
    (pars ++ PCUICCumulativitySpec.record_projections ind md id u pars x)
    (List.rev (cstr_telescope ind md cd u)).
Proof using All.
  apply ctx_inst_of_smash.
  - exact (conv_boundary_cstr_telescope (typing_wf_local hx) hd hu).
  - rw length_app hlenpars.
    unfold PCUICCumulativitySpec.record_projections.
    rw mapi_length record_eta_fields.
    unfold cstr_telescope, app_context.
    rw context_assumptions_app !context_assumptions_subst_instance.
    pose proof (onNpars (on_declared_inductive (proj1 hd)).1) as e.
    rw -e. lia.
  - assert (hsm : smash_context [] (cstr_telescope ind md cd u)
        = subst_instance u
            (smash_context [] (md.(ind_params) ,,, cd.(cstr_args)))).
    { rw annotated_smash_instance subst_instance_app_ctx /=. reflexivity. }
    rw hsm. exact record_eta_subslet.
Qed.

End RecordEtaWalk.

Section ProjectionInversion.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.

Lemma annotated_projection_inversion {Γ p u pars s c T} :
  Σ ;;; Γ |- tProj p u pars s c : T ->
  ∑ md id cd pd,
    declared_projection Σ p md id cd pd ×
    (* the node records the instance, and [type_Proj] asks for it to be
       declared, which a congruence for the node asks for on both sides *)
    consistent_instance_ext Σ md.(ind_universes) u ×
    (Σ ;;; Γ |- c : tInd p.(proj_ind) u pars) ×
    (#|pars| = md.(ind_npars)) ×
    ctx_inst (typing Σ) Γ pars (List.rev (subst_instance u md.(ind_params))) ×
    (Σ ;;; Γ |- subst0 (c :: List.rev pars) pd.(proj_type)@[u] : tSort s) ×
    compare_sort Σ Conv (subst_instance_sort u pd.(proj_sort)) s ×
    (forall t, Σ ;;; Γ |- t : subst0 (c :: List.rev pars) pd.(proj_type)@[u] ->
      Σ ;;; Γ |- t : T).
Proof using Type.
  clear wfΣ. intro ht. depind ht.
  - exists mdecl, idecl, cdecl, pdecl.
    refine (_, (_, (_, (_, (_, (_, (_, fun t h => h))))))); eassumption.
  - destruct IHht1
      as [md [id [cd [pd [hd [cu [hc [hlen [hi [hs [hcompat hr]]]]]]]]]]].
    exists md, id, cd, pd.
    refine (hd, (cu, (hc, (hlen, (hi, (hs, (hcompat, _))))))).
    intros t h. eapply type_Conv; [exact (hr _ h)|exact ht2|exact c].
  - destruct IHht1
      as [md [id [cd [pd [hd [cu [hc [hlen [hi [hs [hcompat hr]]]]]]]]]]].
    exists md, id, cd, pd.
    refine (hd, (cu, (hc, (hlen, (hi, (hs, (hcompat, _))))))).
    intros t h. eapply type_Raise; [exact (hr _ h)|exact ht2|eassumption|eassumption].
  - destruct IHht1
      as [md [id [cd [pd [hd [cu [hc [hlen [hi [hs [hcompat hr]]]]]]]]]]].
    exists md, id, cd, pd.
    refine (hd, (cu, (hc, (hlen, (hi, (hs, (hcompat, _))))))).
    intros t h. eapply type_Lower; [exact (hr _ h)|exact ht2|eassumption|eassumption].
Qed.

Lemma annotated_ind_instance {Γ ind u args T md id} :
  declared_inductive Σ ind md id -> Σ ;;; Γ |- tInd ind u args : T ->
  consistent_instance_ext Σ md.(ind_universes) u.
Proof using wfΣ gc.
  intros hd ht. depind ht.
  - assert (he : mdecl = md /\ idecl = id).
    { pose proof hd as hd1. pose proof d as hd2.
      unshelve eapply declared_inductive_to_gen in hd1; tea.
      unshelve eapply declared_inductive_to_gen in hd2; tea.
      exact (declared_inductive_inj hd1 hd2). }
    destruct he as [-> ->]. assumption.
  - eauto.
  - eauto.
  - eauto.
Qed.

Lemma annotated_scrutinee_instance {Γ ind u args c md id} :
  declared_inductive Σ ind md id -> Σ ;;; Γ |- c : tInd ind u args ->
  consistent_instance_ext Σ md.(ind_universes) u.
Proof using wfΣ gc gcc positivity_stable.
  intros hd hc. destruct (annotated_typing_boundary hc) as [s hs].
  exact (annotated_ind_instance hd hs).
Qed.

End ProjectionInversion.

Section DeclaredProjectionTyping.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.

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
Proof using wfΣ gc gcc positivity_stable.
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
  destruct (annotated_projection_inversion ht)
    as [md' [id' [cd' [pd' [hd' [_ [_ [_ [_ [hpt [_ _]]]]]]]]]]].
  destruct (annotated_projection_unique hd hd') as [-> [-> [-> ->]]]. exact hpt.
Qed.

Lemma declared_projection_typing {Γ p md id cd pd u pars c} :
  declared_projection Σ p md id cd pd ->
  Σ ;;; Γ |- c : tInd p.(proj_ind) u pars ->
  #|pars| = md.(ind_npars) ->
  ctx_inst (typing Σ) Γ pars (List.rev (subst_instance u md.(ind_params))) ->
  Σ ;;; Γ |- tProj p u pars (subst_instance_sort u pd.(proj_sort)) c
    : subst0 (c :: List.rev pars) pd.(proj_type)@[u].
Proof using wfΣ gc gcc positivity_stable.
  intros hd hc hlen hi.
  eapply type_Proj;
    [exact hd|exact (annotated_scrutinee_instance (proj1 (proj1 hd)) hc)
    |exact hc|exact hlen|exact hi| |reflexivity].
  exact (declared_projection_sorting hd hc hlen hi).
Qed.

End DeclaredProjectionTyping.

(** ** A field type at two universe instances

    The field types of a record are declared over the record's parameters and
    the fields before them, and a projection node records the instance it is
    read at.  Comparing one field type at two equal instances therefore needs
    the universe instance congruence under TWO substitutions, one per instance:
    the fields before this one contribute their own projections, at [u] on the
    left and at [v] on the right, so the two substitutions differ.
    [PCUICUnivInstanceCongr.subst_instance_conv_decl2] is that congruence, and
    the relation between the two substitutions is built here, one field at a
    time, by the projection node's own congruence [cumul_Proj]. *)
Section ProjectionInstances.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} {wfΣ : wf Σ}.
Context {Γ : context} {ind : inductive} {md : mutual_inductive_body}
  {id : one_inductive_body} {cd : constructor_body} {u v : Instance.t}
  {pars : list term} {c : term}.
Context (hd : declared_constructor Σ (ind, 0) md id cd).
Context (hps : on_projections md ind.(inductive_mind) ind.(inductive_ind)
  id id.(ind_indices) cd).
Context (hu : consistent_instance_ext Σ md.(ind_universes) u).
Context (hv : consistent_instance_ext Σ md.(ind_universes) v).
Context (hcmp : cmp_universe_instance (compare_universe Σ Conv) u v).
Context (hc : Σ ;;; Γ |- c : tInd ind u pars).
Context (hcv : Σ ;;; Γ |- c : tInd ind v pars).
Context (hlenpars : #|pars| = md.(ind_npars)).
Context (hip : ctx_inst (typing Σ) Γ pars (List.rev (subst_instance u md.(ind_params)))).
Context (hipv : ctx_inst (typing Σ) Γ pars (List.rev (subst_instance v md.(ind_params)))).

Let fields := smash_context [] (md.(ind_params) ,,, cd.(cstr_args)).
Let nfields := context_assumptions cd.(cstr_args).
Let rprojs (w : Instance.t) k := record_projections ind md.(ind_npars) w pars
  (map (fun pd => subst_instance_sort w pd.(proj_sort)) id.(ind_projs)) c k.

(** The head of a substitution that fills an assumption. *)
Lemma annotated_subslet_ass_head {s a Ξ} {na : aname} {sT T} :
  subslet Σ Γ (a :: s) (vass na sT T :: Ξ) -> Σ ;;; Γ |- a : subst0 s T.
Proof using Type. intro hs. depelim hs. assumption. Qed.

(** What the global environment says about the [k]-th field: it is the
    assumption the constructor's smashed arguments hold at that position, it
    records the sort the projection caches, and instantiating it is what
    instantiating the projection's type does. *)
Lemma projection_field_data {pd k} :
  nth_error id.(ind_projs) k = Some pd -> k < nfields ->
  ∑ (na : aname) (A : term),
    (nth_error fields (nfields - S k) = Some (vass na pd.(proj_sort) A)) ×
    (forall w, consistent_instance_ext Σ md.(ind_universes) w ->
      subst0 (c :: List.rev pars) pd.(proj_type)@[w] =
      subst0 (rprojs w k ++ List.rev pars) A@[w]).
Proof using hd hlenpars hps wfΣ gc gcc positivity_stable.
  intros hpd hk.
  pose proof (hp := unbox (nth_error_alli hpd (on_projs _ _ _ _ _ _ hps))).
  change (match nth_error fields (nfields - S k) with
    | Some d => on_proj md id ind.(inductive_mind) ind.(inductive_ind) k pd d
    | None => False end) in hp.
  destruct (nth_error fields (nfields - S k)) as [d|] eqn:hfield; [|contradiction hp].
  pose proof (hsort := on_proj_sort _ _ _ _ _ _ _ hp).
  assert (hass : assumption_context fields) by exact (assumption_context_smash_nil _).
  assert (hb : d.(decl_body) = None) by exact (annotated_assumption_nth hass hfield).
  destruct d as [na [b|] A sd]; [discriminate hb|]. cbn in hsort.
  assert (hplen : #|id.(ind_projs)| = nfields) by exact (on_projs_all _ _ _ _ _ _ hps).
  assert (hnp : #|pars| = context_assumptions md.(ind_params)).
  { rw hlenpars. symmetry. exact (onNpars (on_declared_inductive (proj1 hd)).1). }
  exists na, A. split; [rw hsort; reflexivity|].
  intros w cw.
  apply (instantiate_projection_type (d := vass na sd A));
    [exact hp|exact (subst_instance_id_mdecl Σ w md cw)|exact hnp|lia].
Qed.

(** The parameters, which both sides share, against the two instantiations of
    the declared parameter context.  The walk the node carries gives the two
    substitutions and their relation, and smashing them is what a projection's
    substitution asks for. *)
Lemma projection_parameters_conv_subslet2 :
  conv_subslet2 (Σ := Σ) Γ (List.rev pars) (List.rev pars)
    (subst_instance u (smash_context [] md.(ind_params)))
    (subst_instance v (smash_context [] md.(ind_params))).
Proof using All.
  rw !annotated_smash_instance.
  assert (hwp : wf_local (Σ.1, md.(ind_universes)) md.(ind_params))
    by exact (All_local_env_app_inv (conv_boundary_cstr_telescope_decl hd)).1.
  destruct (conv_subslet2_instances_decl (conv_boundary_ind_lookup (proj1 hd)) hu hv hcmp
              (typing_wf_local hc) hwp (cumul_ctx_inst_refl_typed hip))
    as [_ [sp [sp' [hcs [hcs' hsub2]]]]].
  exact (annotated_conv_subslet2_smash hcs hcs' hsub2).
Qed.

Lemma projection_prefix_conv_subslet2 k : k <= nfields ->
  conv_subslet2 (Σ := Σ) Γ (rprojs u k ++ List.rev pars)
    (rprojs v k ++ List.rev pars)
    (subst_instance u (skipn (nfields - k) fields))
    (subst_instance v (skipn (nfields - k) fields)).
Proof using All.
  induction k as [|k ih]; intro hk.
  - cbn [rprojs record_projections app]. rw Nat.sub_0_r.
    unfold fields, nfields. rw projection_parameters_suffix.
    exact projection_parameters_conv_subslet2.
  - specialize (ih ltac:(lia)).
    assert (hplen : #|id.(ind_projs)| = nfields) by exact (on_projs_all _ _ _ _ _ _ hps).
    destruct (nth_error id.(ind_projs) k) as [pd|] eqn:hpd.
    2:{ apply nth_error_None in hpd. lia. }
    destruct (projection_field_data hpd ltac:(lia)) as (na & A & hfield & hinst).
    assert (hskip : skipn (nfields - S k) fields =
      vass na pd.(proj_sort) A :: skipn (nfields - k) fields).
    { rw (annotated_skipn_nth _ _ _ hfield). f_equal. f_equal. lia. }
    (* the two one-instance walks, read at their heads *)
    pose proof (hsu := projection_prefix_subslet hd hps hu hc hlenpars hip (S k) hk).
    pose proof (hsv := projection_prefix_subslet hd hps hv hcv hlenpars hipv (S k) hk).
    rw hskip in hsu. rw hskip in hsv.
    cbn [subst_instance subst_instance_context map_context_su] in hsu, hsv.
    unfold rprojs in hsu, hsv. cbn [record_projections] in hsu, hsv.
    rw nth_error_map hpd in hsu. rw nth_error_map hpd in hsv.
    cbn [option_map app] in hsu, hsv.
    pose proof (htu := annotated_subslet_ass_head hsu).
    pose proof (htv := annotated_subslet_ass_head hsv).
    (* the two nodes' comparison, which is the projection's own congruence *)
    assert (hdp : declared_projection Σ (mkProjection ind md.(ind_npars) k) md id cd pd)
      by exact (conj hd (conj hpd eq_refl)).
    assert (hcnode : cumulSpec0 typing Σ Γ Conv
      (tProj (mkProjection ind md.(ind_npars) k) u pars
         (subst_instance_sort u pd.(proj_sort)) c)
      (tProj (mkProjection ind md.(ind_npars) k) v pars
         (subst_instance_sort v pd.(proj_sort)) c)
      (subst0 (rprojs u k ++ List.rev pars) A@[u])).
    { rw -(hinst u hu). eapply cumul_Proj.
      - exact hdp.
      - apply (compare_sort_substu _ Conv). exact hcmp.
      - exact (typing_wf_sort wfΣ
                 (declared_projection_sorting hdp hcv hlenpars hipv)).
      - exact hcmp.
      - exact hu.
      - exact hv.
      - exact hlenpars.
      - exact (declared_projection_sorting hdp hc hlenpars hip).
      - exact (cumul_ctx_inst_refl hip).
      - exact (cumul_Refl typing Σ Γ Conv c _ hc).
      - apply compare_sort_refl. }
    rw hskip. cbn [subst_instance subst_instance_context map_context_su].
    unfold rprojs at 1 2. cbn [record_projections].
    rw !nth_error_map hpd. cbn [option_map app].
    eapply conv_subslet2_ass; [exact ih|exact htu|exact htv|exact hcnode].
Qed.

(** The universe instance congruence at a field type.  The two sides record
    their own instance and nothing else differs, so the comparison is the
    declared field type's congruence under the two substitutions the fields
    before it make. *)
Theorem projection_field_instance_conv {pd k} :
  nth_error id.(ind_projs) k = Some pd -> k < nfields ->
  cumulSpec0 typing Σ Γ Conv
    (subst0 (c :: List.rev pars) pd.(proj_type)@[u])
    (subst0 (c :: List.rev pars) pd.(proj_type)@[v])
    (tSort (subst_instance_sort u pd.(proj_sort))).
Proof using All.
  intros hpd hk.
  destruct (projection_field_data hpd hk) as (na & A & hfield & hinst).
  (* the declared field type, in the declared context BELOW its own binder *)
  assert (hwf : wf_local (Σ.1, md.(ind_universes)) fields).
  { unfold fields.
    pose proof (h := annotated_wf_smash (Σ := (Σ.1, md.(ind_universes)))
                       (Γ := []) (Δ := md.(ind_params) ,,, cd.(cstr_args))).
    rw !app_context_nil_l in h. exact (h (conv_boundary_cstr_telescope_decl hd)). }
  pose proof (hj := All_local_env_nth_error hwf hfield).
  assert (heskip : skipn (S (nfields - S k)) fields = skipn (nfields - k) fields).
  { f_equal. lia. }
  rw heskip in hj.
  pose proof (hA := unlift_TypUniv hj). cbn in hA.
  (* the two substitutions, and the congruence under them *)
  pose proof (hsub2 := projection_prefix_conv_subslet2 k ltac:(lia)).
  pose proof (hcg := subst_instance_conv_decl2 (conv_boundary_ind_lookup (proj1 hd))
                       hA hu hv hcmp (typing_wf_local hc) hsub2).
  rw (hinst u hu) (hinst v hv). exact hcg.
Qed.

End ProjectionInstances.

(** The same read off a [declared_projection]: the record's projections and the
    field index's bound are what the global environment says about the block,
    so a consumer only has to supply the two nodes' scrutinee and parameter
    walks. *)
Corollary declared_projection_instance_conv {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    {Σ : global_env_ext} {wfΣ : wf Σ} {Γ p md id cd pd u v pars c} :
  declared_projection Σ p md id cd pd ->
  consistent_instance_ext Σ md.(ind_universes) u ->
  consistent_instance_ext Σ md.(ind_universes) v ->
  cmp_universe_instance (compare_universe Σ Conv) u v ->
  Σ ;;; Γ |- c : tInd p.(proj_ind) u pars ->
  Σ ;;; Γ |- c : tInd p.(proj_ind) v pars ->
  #|pars| = md.(ind_npars) ->
  ctx_inst (typing Σ) Γ pars (List.rev (subst_instance u md.(ind_params))) ->
  ctx_inst (typing Σ) Γ pars (List.rev (subst_instance v md.(ind_params))) ->
  cumulSpec0 typing Σ Γ Conv
    (subst0 (c :: List.rev pars) pd.(proj_type)@[u])
    (subst0 (c :: List.rev pars) pd.(proj_type)@[v])
    (tSort (subst_instance_sort u pd.(proj_sort))).
Proof.
  intros hd hu hv hcmp hcu hcv hlen hip hipv.
  destruct (on_declared_projection hd) as [[_ _] [[[_ hps] _] _]].
  pose proof (hpd := proj1 (proj2 hd)).
  refine (projection_field_instance_conv (proj1 hd) hps hu hv hcmp hcu hcv hlen
            hip hipv hpd _).
  pose proof (h := nth_error_Some_length hpd).
  rw (on_projs_all _ _ _ _ _ _ hps) in h. exact h.
Qed.

End AbstractPositivity.

Set Default Goal Selector "!".
