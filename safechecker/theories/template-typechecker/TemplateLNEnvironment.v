(* Distributed under the terms of the MIT license. *)
(** An optional environment walk using the certified LN constant worker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes UniversesDec.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
  PCUICGuardSpecification PCUICWfUniverses PCUICEnvUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateEnvWalk.
From MetaRocq.SafeChecker Require Import TemplateLNConstantCheck TemplateDirectEnvCheck
  TemplateDirectUniverseLevels TemplateConversion TemplateConversionFoundations
  TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectDeclarationCheck
  TemplateSyntaxSharingScope TemplateBidirectional.
From MetaRocq.SafeChecker Require Import TemplateConversionLazyDeltaCorrectness.
From MetaRocq.Export Require TemplateContract.
From Partial Require Import Partial.
From Stdlib Require Import List ssreflect ssrbool.
Import ListNotations.
Local Open Scope type_scope.

Module TemplateLNEnvironment.
Local Definition constant_worker :=
  Ast.Env.global_declarations -> template_universe_comparison ->
  (sort -> bool) -> (universes_decl -> Instance.t -> bool) ->
  (bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool) ->
  MetaRocq.Common.Environment.Retroknowledge.t -> kername -> Ast.Env.constant_body ->
  partial (option Ast.Env.constant_body).

Section Algorithm.
Context (check_constant : constant_worker) (sprop : bool) (guard : direct_environment_guard) (check_ind : direct_inductive_worker)
  (univs : ContextSet.t)
  (retro : MetaRocq.Common.Environment.Retroknowledge.t).

Local Definition check_declaration_using :
    Ast.Env.global_declarations -> kername -> Ast.Env.global_decl ->
    partial (option Ast.Env.global_decl) :=
  let ambient := prepare_ambient_universes univs in
  let check_universes := on_prepared_udecl_dec univs ambient
    (prepare_ambient_universes_constraints univs) in
  let reference := direct_global_declaration sprop guard check_ind univs retro in
  fun decls kn raw =>
  match raw with
  | Ast.Env.ConstantDecl c =>
    match direct_registered_tags retro kn with
    | [] =>
      if direct_freshb kn decls then
        let udecl := raw_universes_decl raw in
        if check_universes udecl then
          let levels := direct_ext_levels univs udecl in
          let prepared := direct_declaration_universes univs ambient udecl in
          let valid_instance := direct_prepared_instanceb levels prepared in
          let ext := (direct_prefix univs retro decls, udecl) in
          direct_bind (check_constant decls
            (template_prepared_universes prepared retro (template_summary_of decls))
            (direct_sortb sprop levels) valid_instance (guard ext) retro kn c)
            (fun checked => p_ret (Some (Ast.Env.ConstantDecl checked)))
        else p_ret None
      else p_ret None
    | _ :: _ => reference decls kn raw
    end
  | Ast.Env.InductiveDecl _ => reference decls kn raw
  end.

Local Definition check_declarations_using : list (kername * Ast.Env.global_decl) ->
    partial (option Ast.Env.global_declarations) :=
  let check := check_declaration_using in
  fix walk raws :=
    match raws with
    | [] => p_ret (Some [])
    | (kn, raw) :: rest => direct_bind (walk rest) (fun decls =>
        direct_bind (template_syntax_scope (check decls kn raw))
          (fun d => p_ret (Some ((kn, d) :: decls))))
    end.
End Algorithm.

Local Definition staged_worker complete use_cache fuel : constant_worker :=
  fun ds universes valid_sort valid_instance guard retro kn raw =>
    TemplateLNConstantCheck.check_staged_with_mode complete use_cache ds universes
      valid_sort valid_instance guard fuel retro kn raw.

Local Definition encoded_worker : constant_worker :=
  fun ds universes valid_sort valid_instance guard retro kn raw =>
    if TemplateContract.cast_free (Ast.Env.cst_type raw) &&
       option_default TemplateContract.cast_free (Ast.Env.cst_body raw) true then
      TemplateLNConstantCheck.check_encoded_view ds universes
        valid_sort valid_instance guard retro kn raw
    else p_ret None.

Definition check_declaration_with_mode complete use_cache sprop guard check_ind fuel :=
  check_declaration_using (staged_worker complete use_cache fuel) sprop guard check_ind.
Definition check_declarations_with_mode complete use_cache sprop guard check_ind fuel :=
  check_declarations_using (staged_worker complete use_cache fuel) sprop guard check_ind.

Definition check_declaration_with_cache := check_declaration_with_mode false.
Definition check_declaration := check_declaration_with_cache false.
Definition check_declarations_with_cache := check_declarations_with_mode false.
Definition check_declarations := check_declarations_with_cache false.

Local Definition check_environment_using worker sprop guard check_ind (raw : Ast.Env.global_env) :
    partial (option Ast.Env.global_env) :=
  if on_global_univs_dec raw.(Ast.Env.universes) then
    direct_bind (check_declarations_using worker sprop guard check_ind raw.(Ast.Env.universes)
      raw.(Ast.Env.retroknowledge) raw.(Ast.Env.declarations))
      (fun ds => p_ret (Some (direct_prefix raw.(Ast.Env.universes) raw.(Ast.Env.retroknowledge) ds)))
  else p_ret None.

Definition check_environment_with_mode complete use_cache sprop guard check_ind fuel :=
  check_environment_using (staged_worker complete use_cache fuel) sprop guard check_ind.

(** Encoded checking over the actual checked prefix. Ordinary input
    constants with casts require a separate validation of the original
    cast targets and are declined by this entry. *)
Definition check_environment_encoded :=
  check_environment_using encoded_worker.

Definition check_environment_with_cache := check_environment_with_mode false.
Definition check_environment := check_environment_with_cache false.
Definition check_environment_complete sprop guard check_ind :=
  check_environment_with_mode true false sprop guard check_ind 0.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}
  (guard : direct_environment_guard) (check_ind : direct_inductive_worker)
  (resources : direct_environment_resources guard check_ind)
  (complete use_cache : bool) (fuel : nat) (univs : ContextSet.t)
  (retro : MetaRocq.Common.Environment.Retroknowledge.t) (hunivs : on_global_univs univs).

Lemma check_declaration_with_mode_correct ds decls
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls)
    (hretro : retroknowledge_wellformed_env (mk_global_env univs ds retro))
    (surface : surface_inductives (mk_global_env univs ds retro)) kn raw :
  exists result, check_declaration_with_mode complete use_cache use_sprop guard check_ind fuel univs retro decls kn raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ d,
        on_global_decls_data (lift_typing typing) univs retro ds kn d *
        (trans_global_decl kn d = Some checked) *
        global_decl_adaptation template_adaptation raw checked *
        retroknowledge_wellformed_env (mk_global_env univs ((kn, d) :: ds) retro) *
        surface_inductives (mk_global_env univs ((kn, d) :: ds) retro) ∥
    end.
Proof.
  unfold check_declaration_with_mode, check_declaration_using, staged_worker.
  destruct raw as [rawc|rawm].
  2: exact (direct_global_declaration_correct guard check_ind resources univs retro
    hunivs ds decls wfds translated hretro surface kn (Ast.Env.InductiveDecl rawm)).
  destruct (direct_registered_tags retro kn) as [|tag tags] eqn:registered.
  2: exact (direct_global_declaration_correct guard check_ind resources univs retro
    hunivs ds decls wfds translated hretro surface kn (Ast.Env.ConstantDecl rawc)).
  rewrite direct_declaration_universes_prepare. fold (on_udecl_dec univs).
  destruct (direct_freshb kn decls) eqn:fresh.
  2: { exists None. split; [apply hasdef_ret|exact I]. }
  apply (direct_freshb_spec _ _ _ translated) in fresh.
  destruct (on_udecl_dec univs (raw_universes_decl (Ast.Env.ConstantDecl rawc))) as [udecl|bad].
  2: { exists None. split; [apply hasdef_ret|exact I]. }
  pose (Σ := (mk_global_env univs ds retro, raw_universes_decl (Ast.Env.ConstantDecl rawc)) : global_env_ext).
  assert (wfΣ : wf Σ) by exact (box hunivs, wfds).
  destruct (resources.(direct_env_injectivity) _ wfΣ) as [hInj].
  pose proof (retroI := retroknowledge_wellformed_of_env Σ hretro).
  destruct (resources.(direct_env_normalization) _ wfΣ) as [hNorm].
  destruct (resources.(direct_env_comparison) _ wfΣ) as [hComparison].
  pose proof (hHeads := comparison_neutral_injectivity hComparison).
  pose proof (guarded := resources.(direct_env_guard) _ _ wfΣ translated).
  pose proof (eq_surface := surface_inductives_quot_eq _ (Retroknowledge.retro_eq retro) surface).
  destruct (TemplateLNConstantCheck.check_staged_with_mode_correct wfΣ hInj hHeads hNorm hComparison
    decls translated
    (direct_sortb use_sprop (global_ext_levels Σ)) (direct_instanceb (global_ext_levels Σ) Σ)
    (direct_sortb_spec Σ) (direct_instanceb_spec _ _) _ guarded eq_surface complete use_cache fuel kn rawc)
    as [[checked|] [computed sound]].
  - exists (Some (Ast.Env.ConstantDecl checked)). split.
    + try rewrite (TemplateConversionEnvironment.template_summary_translated _ _ translated).
      eapply direct_bind_some; [exact computed|apply hasdef_ret].
    + destruct sound as [[[d [typed erased]]] ->]. apply sq. exists (ConstantDecl d).
      assert (equal : d.(cst_universes) = rawc.(Ast.Env.cst_universes)).
      { exact (f_equal Ast.Env.cst_universes erased). }
      split; [split; [split; [split|]|]|]; cycle 4.
      { apply surface_inductives_cons; [exact surface|discriminate]. }
      * refine {| kn_fresh := fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
        -- cbn. now rewrite equal.
        -- cbn. rewrite equal. exact typed.
      * cbn. now rewrite erased.
      * exact (direct_constant_view_adaptation Σ decls wfΣ translated rawc).
      * apply (retroknowledge_wellformed_cons _ _ _ _ _ hretro). intros tag' cdecl hc _. exfalso.
        rewrite direct_primitive_constant_env in hc.
        apply (proj2 (direct_registered_tags_spec _ _ _)) in hc. rewrite registered in hc. exact hc.
  - exists None. split; [|exact I].
    try rewrite (TemplateConversionEnvironment.template_summary_translated _ _ translated).
    now apply direct_bind_none.
Qed.

Theorem check_declarations_with_mode_correct raws :
  exists result, check_declarations_with_mode complete use_cache use_sprop guard check_ind fuel univs retro raws ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ ds,
        on_global_decls (lift_typing typing) univs retro ds * (trans_global_decls ds = Some checked) *
        direct_declarations_adaptation raws checked *
        retroknowledge_wellformed_env (mk_global_env univs ds retro) *
        surface_inductives (mk_global_env univs ds retro) ∥
    end.
Proof.
  unfold check_declarations_with_mode, check_declarations_using.
  induction raws as [|[kn raw] rest ih].
  - exists (Some []). split; [apply hasdef_ret|]. apply sq. exists [].
    split; [split; [split; [split; [constructor|reflexivity]|constructor]|apply retroknowledge_wellformed_nil]|].
    intros kn' m. discriminate.
  - destruct ih as [[decls|] [computed sound]].
    2: { exists None. split; [now apply direct_bind_none|exact I]. }
    destruct sound as [[ds [[[[wfds translated] adapted_tail] hretro] surface]]].
    destruct (check_declaration_with_mode_correct ds decls wfds translated hretro surface kn raw)
      as [[checked|] [accepted sound]].
    + exists (Some ((kn, checked) :: decls)). split.
      * try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated). eapply direct_bind_some; [exact computed|].
        eapply direct_bind_some; [exact accepted|apply hasdef_ret].
      * destruct sound as [[d [[[[typed erased] adapted_head] hretro'] surface']]]. apply sq. exists ((kn, d) :: ds).
        split; [|exact surface']. split; [|exact hretro']. split.
        2: { constructor; [split; [reflexivity|exact adapted_head]|exact adapted_tail]. }
        split.
        -- constructor; assumption.
        -- now apply trans_global_declarations_cons.
    + exists None. split; [|exact I]. eapply direct_bind_some; [exact computed|].
      now apply direct_bind_none.
Qed.
End Correctness.
Definition check_declaration_with_cache_correct {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard check_ind resources :=
  @check_declaration_with_mode_correct cf gc pc pst gcc guard check_ind resources false.
Definition check_declarations_with_cache_correct {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard check_ind resources :=
  @check_declarations_with_mode_correct cf gc pc pst gcc guard check_ind resources false.

Theorem check_environment_with_mode_correct {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard check_ind complete use_cache fuel
    (resources : direct_environment_resources guard check_ind) raw :
  exists result, check_environment_with_mode complete use_cache use_sprop guard check_ind fuel raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ Σ, wf Σ * (trans_global_env Σ = Some checked) *
        direct_environment_adaptation raw checked * retroknowledge_wellformed_env Σ ∥
    end.
Proof.
  unfold check_environment_with_mode, check_environment_using.
  destruct (on_global_univs_dec raw.(Ast.Env.universes)) as [univs|invalid].
  2: { exists None. split; [apply hasdef_ret|exact I]. }
  destruct (check_declarations_with_mode_correct guard check_ind resources complete use_cache fuel raw.(Ast.Env.universes) raw.(Ast.Env.retroknowledge) univs raw.(Ast.Env.declarations))
    as [[ds|] [computed sound]].
  - eexists. split; [eapply direct_bind_some; [exact computed|apply hasdef_ret]|].
    destruct sound as [[decls [[[[wfdecls translated] adapted] hretro] _]]]. apply sq.
    exists (mk_global_env raw.(Ast.Env.universes) decls raw.(Ast.Env.retroknowledge)). split; [|exact hretro]. split.
    2: { split; [split; reflexivity|exact adapted]. }
    split.
    + exact (box univs, wfdecls).
    + unfold trans_global_env. cbn [declarations universes retroknowledge]. now rw translated.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

Definition check_environment_with_cache_correct {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard check_ind :=
  @check_environment_with_mode_correct cf gc pc pst gcc guard check_ind false.

Definition check_environment_complete_correct {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard check_ind :=
  @check_environment_with_mode_correct cf gc pc pst gcc guard check_ind true false 0.

Definition check_environment_correct {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard check_ind fuel :=
  @check_environment_with_cache_correct cf gc pc pst gcc guard check_ind false fuel.

Section EncodedSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  (guard : direct_environment_guard) (check_ind : direct_inductive_worker)
  (resources : direct_environment_resources guard check_ind)
  (univs : ContextSet.t) (retro : MetaRocq.Common.Environment.Retroknowledge.t)
  (hunivs : on_global_univs univs).

Local Lemma direct_bind_accepts {X Y} (input : partial (option X))
    (next : X -> partial (option Y)) result :
  direct_bind input next ↦ Some result ->
  exists x, input ↦ Some x /\ next x ↦ Some result.
Proof.
  unfold direct_bind.
  intros observed.
  destruct (TemplateLazyDeltaCorrectness.hasdef_bind_inv _ _ _ observed)
    as [[x|] [first continued]].
  - now exists x.
  - apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in continued. discriminate.
Qed.

Local Lemma check_encoded_declaration_sound ds decls
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls)
    (hretro : retroknowledge_wellformed_env (mk_global_env univs ds retro))
    (surface : surface_inductives (mk_global_env univs ds retro)) kn raw checked :
  check_declaration_using encoded_worker use_sprop guard check_ind univs retro decls kn raw
    ↦ Some checked ->
  ∥ ∑ d,
    on_global_decls_data (lift_typing typing) univs retro ds kn d *
    (trans_global_decl kn d = Some checked) *
    global_decl_adaptation template_adaptation raw checked *
    retroknowledge_wellformed_env (mk_global_env univs ((kn, d) :: ds) retro) *
    surface_inductives (mk_global_env univs ((kn, d) :: ds) retro) ∥.
Proof.
  unfold check_declaration_using.
  destruct raw as [rawc|rawm].
  1: destruct (direct_registered_tags retro kn) as [|tag tags] eqn:registered.
  all: try solve [
    match goal with
    | |- direct_global_declaration _ _ _ _ _ _ _ ?raw ↦ Some _ -> _ =>
      intros observed;
      destruct (direct_global_declaration_correct guard check_ind resources univs retro
        hunivs ds decls wfds translated hretro surface kn raw) as [result [computed sound]];
      pose proof (@direct_hasdef_unique _ _ _ _ computed observed) as equal;
      now subst result
    end].
  rewrite direct_declaration_universes_prepare. fold (on_udecl_dec univs).
  destruct (direct_freshb kn decls) eqn:fresh.
  2: { intros observed. apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed. discriminate. }
  apply (direct_freshb_spec _ _ _ translated) in fresh.
  destruct (on_udecl_dec univs (raw_universes_decl (Ast.Env.ConstantDecl rawc))) as [udecl|bad].
  2: { intros observed. apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed. discriminate. }
  intros observed.
  try rw (TemplateConversionEnvironment.template_summary_translated _ _ translated) in observed.
  destruct (direct_bind_accepts _ _ _ observed) as [accepted [computed returned]].
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned.
  injection returned as <-.
  unfold encoded_worker in computed.
  destruct (TemplateContract.cast_free (Ast.Env.cst_type rawc) &&
    option_default TemplateContract.cast_free (Ast.Env.cst_body rawc) true).
  2: { apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in computed. discriminate. }
  pose (Σ := (mk_global_env univs ds retro, raw_universes_decl (Ast.Env.ConstantDecl rawc)) : global_env_ext).
  assert (wfΣ : wf Σ) by exact (box hunivs, wfds).
  destruct (resources.(direct_env_injectivity) _ wfΣ) as [hInj].
  pose proof (retroI := retroknowledge_wellformed_of_env Σ hretro).
  destruct (resources.(direct_env_normalization) _ wfΣ) as [hNorm].
  destruct (resources.(direct_env_comparison) _ wfΣ) as [hComparison].
  pose proof (hHeads := comparison_neutral_injectivity hComparison).
  pose proof (guarded := resources.(direct_env_guard) _ _ wfΣ translated).
  pose proof (eq_surface := surface_inductives_quot_eq _ (Retroknowledge.retro_eq retro) surface).
  destruct (TemplateLNConstantCheck.check_encoded_view_sound wfΣ hInj hHeads hNorm hComparison
    decls translated
    (direct_sortb use_sprop (global_ext_levels Σ)) (direct_instanceb (global_ext_levels Σ) Σ)
    (direct_sortb_spec Σ) (direct_instanceb_spec _ _) _ guarded eq_surface kn rawc accepted computed)
    as [[[d [typed erased]]] ->].
  apply sq. exists (ConstantDecl d).
  assert (equal : d.(cst_universes) = rawc.(Ast.Env.cst_universes)).
  { exact (f_equal Ast.Env.cst_universes erased). }
  split; [split; [split; [split|]|]|]; cycle 4.
  { apply surface_inductives_cons; [exact surface|discriminate]. }
  - refine {| kn_fresh := fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
    + cbn. now rewrite equal.
    + cbn. rewrite equal. exact typed.
  - cbn. now rewrite erased.
  - exact (direct_constant_view_adaptation Σ decls wfΣ translated rawc).
  - apply (retroknowledge_wellformed_cons _ _ _ _ _ hretro). intros tag' cdecl hc _. exfalso.
    rewrite direct_primitive_constant_env in hc.
    apply (proj2 (direct_registered_tags_spec _ _ _)) in hc. rewrite registered in hc. exact hc.
Qed.

Local Lemma check_encoded_declarations_sound raws checked :
  check_declarations_using encoded_worker use_sprop guard check_ind univs retro raws ↦ Some checked ->
  ∥ ∑ ds, on_global_decls (lift_typing typing) univs retro ds *
      (trans_global_decls ds = Some checked) *
      direct_declarations_adaptation raws checked *
      retroknowledge_wellformed_env (mk_global_env univs ds retro) *
      surface_inductives (mk_global_env univs ds retro) ∥.
Proof.
  unfold check_declarations_using.
  revert checked.
  induction raws as [|[kn raw] rest IH]; intros checked observed.
  - apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed. injection observed as <-.
    apply sq. exists [].
    split; [split; [split; [split; [constructor|reflexivity]|constructor]|apply retroknowledge_wellformed_nil]|].
    intros kn' m. discriminate.
  - destruct (direct_bind_accepts _ _ _ observed) as [decls [computed continued]].
    destruct (IH _ computed) as [[ds [[[[wfds translated] adapted_tail] hretro] surface]]].
    destruct (direct_bind_accepts _ _ _ continued) as [accepted [accepted_observed returned]].
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <-.
    destruct (check_encoded_declaration_sound ds decls wfds translated hretro surface kn raw
      accepted accepted_observed) as [[d [[[[typed erased] adapted_head] hretro'] surface']]].
    apply sq. exists ((kn, d) :: ds).
    split; [|exact surface']. split; [|exact hretro']. split.
    2: { constructor; [split; [reflexivity|exact adapted_head]|exact adapted_tail]. }
    split.
    + constructor; assumption.
    + now apply trans_global_declarations_cons.
Qed.
End EncodedSoundness.

Theorem check_environment_encoded_sound {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    guard check_ind (resources : direct_environment_resources guard check_ind) raw checked :
  check_environment_encoded use_sprop guard check_ind raw ↦ Some checked ->
  ∥ ∑ Σ, wf Σ * (trans_global_env Σ = Some checked) *
    direct_environment_adaptation raw checked * retroknowledge_wellformed_env Σ ∥.
Proof.
  unfold check_environment_encoded, check_environment_using.
  destruct (on_global_univs_dec raw.(Ast.Env.universes)) as [univs|invalid].
  2: { intros observed. apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed. discriminate. }
  intros observed.
  destruct (direct_bind_accepts _ _ _ observed) as [ds [computed returned]].
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <-.
  destruct (check_encoded_declarations_sound guard check_ind resources _ _ univs
    _ _ computed) as [[decls [[[[wfdecls translated] adapted] hretro] _]]].
  apply sq.
  exists (mk_global_env raw.(Ast.Env.universes) decls raw.(Ast.Env.retroknowledge)).
  split; [|exact hretro]. split.
  2: { split; [split; reflexivity|exact adapted]. }
  split.
  - exact (box univs, wfdecls).
  - unfold trans_global_env. cbn [declarations universes retroknowledge]. now rw translated.
Qed.

End TemplateLNEnvironment.
