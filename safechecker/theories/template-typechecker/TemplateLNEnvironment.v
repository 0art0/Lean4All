(* Distributed under the terms of the MIT license. *)
(** Environment checking with the encoded LN constant worker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Kernames Universes UniversesDec.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPrimitiveFree
  PCUICGuardSpecification PCUICWfUniverses PCUICEnvUniverses PCUICUniformDeclaration.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateEnvWalk.
From MetaRocq.SafeChecker Require Import TemplateLNConstantCheck TemplateDirectEnvCheck
  TemplateDirectUniverseLevels TemplateConversion TemplateConversionFoundations
  TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectDeclarationCheck
  TemplateSyntaxSharingScope TemplateBidirectional.
From MetaRocq.SafeChecker Require Import TemplateConversionLazyDeltaCorrectness TemplateDeclarationIndex.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate.
From MetaRocq.SafeChecker Require Import TemplateDirectKernelEnvironment TemplateDirectKernelCompleteness TemplateDirectInductiveCorrectness
  TemplateDirectInductive TemplateLNKernelConversion TemplateDirectCheckCompleteness
  TemplateDirectDeclarationCheckCompleteness TemplateStaged TemplateLNInductiveArities.
From Partial Require Import Partial.
From Stdlib Require Import List ssreflect ssrbool.
Import ListNotations.
Local Open Scope type_scope.

From MetaRocq.PCUIC Require PCUICIrrelevantFields PCUICTelescopeWf PCUICConversionBoundary.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From Stdlib Require Import Lia.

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
  TemplateLNConstantCheck.check_encoded_view.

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

(** Encoded checking over the actual checked prefix, with validation of
    supported original casts before adapting constant types and bodies. *)
Definition check_environment_encoded :=
  check_environment_using encoded_worker.

Definition check_environment_with_cache := check_environment_with_mode false.
Definition check_environment := check_environment_with_cache false.
Definition check_environment_complete := check_environment_encoded.

(** Encoded constant checking and encoded parameter and index telescopes.
    Constructor and projection checking uses the pending signature. *)
Definition check_environment_with_ln_arities sprop guard :=
  check_environment_encoded sprop (direct_completed_guard guard)
    (check_ln_uniform_inductive sprop guard).

Definition check_environment_staged_complete sprop guard check_ind :=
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
  rw direct_declaration_universes_prepare. fold (on_udecl_dec univs).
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
    + try rw (TemplateConversionEnvironment.template_summary_translated _ _ translated).
      eapply direct_bind_some; [exact computed|apply hasdef_ret].
    + destruct sound as [[[d [typed erased]]] ->]. apply sq. exists (ConstantDecl d).
      assert (equal : d.(cst_universes) = rawc.(Ast.Env.cst_universes)).
      { exact (f_equal Ast.Env.cst_universes erased). }
      split; [split; [split; [split|]|]|]; cycle 4.
      { apply surface_inductives_cons; [exact surface|discriminate]. }
      * refine {| kn_fresh := fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
        -- cbn. now rw equal.
        -- cbn. rw equal. exact typed.
      * cbn. now rw erased.
      * exact (direct_constant_view_adaptation Σ decls wfΣ translated rawc).
      * apply (retroknowledge_wellformed_cons _ _ _ _ _ hretro). intros tag' cdecl hc _. exfalso.
        rw direct_primitive_constant_env in hc.
        apply (proj2 (direct_registered_tags_spec _ _ _)) in hc. rw registered in hc. exact hc.
  - exists None. split; [|exact I].
    try rw (TemplateConversionEnvironment.template_summary_translated _ _ translated).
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

Definition check_environment_staged_complete_correct {cf : checker_flags} {gc : GuardChecker}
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
  rw direct_declaration_universes_prepare. fold (on_udecl_dec univs).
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
    + cbn. now rw equal.
    + cbn. rw equal. exact typed.
  - cbn. now rw erased.
  - exact (direct_constant_view_adaptation Σ decls wfΣ translated rawc).
  - apply (retroknowledge_wellformed_cons _ _ _ _ _ hretro). intros tag' cdecl hc _. exfalso.
    rw direct_primitive_constant_env in hc.
    apply (proj2 (direct_registered_tags_spec _ _ _)) in hc. rw registered in hc. exact hc.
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

Section LNAritySoundness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  guard (resources : direct_inductive_resources guard)
  univs (retro : Retroknowledge.t) (hunivs : on_global_univs univs).

Local Lemma check_declaration_with_ln_arities_sound ds decls
    (formed : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls)
    (hretro : retroknowledge_wellformed_env (mk_global_env univs ds retro))
    (surface : surface_inductives (mk_global_env univs ds retro)) kn raw checked :
  check_declaration_using encoded_worker use_sprop (direct_completed_guard guard)
    (check_ln_uniform_inductive use_sprop guard) univs retro decls kn raw ↦ Some checked ->
  ∥ ∑ d, on_global_decls_data (lift_typing typing) univs retro ds kn d *
      (trans_global_decl kn d = Some checked) *
      retroknowledge_wellformed_env (mk_global_env univs ((kn, d) :: ds) retro) *
      surface_inductives (mk_global_env univs ((kn, d) :: ds) retro) ∥.
Proof.
  destruct raw as [c|m].
  - pose (reject_inductive := (fun _ _ _ => p_ret None) : direct_inductive_worker).
    assert (constant_resources : direct_environment_resources (direct_completed_guard guard) reject_inductive).
    { refine {| direct_env_injectivity := direct_inductive_injectivity guard resources;
                direct_env_normalization := direct_inductive_normalization guard resources;
                direct_env_comparison := direct_inductive_comparison guard resources |}.
      - intros Θ prefix wfΘ erased.
        exact (direct_inductive_guard guard resources Θ _ wfΘ (staged_translation_completed _ _ erased)).
      - intros Θ prefix wfΘ erased name block universes.
        exists None. split; [apply hasdef_ret|exact I]. }
    intros observed.
    assert (constant_observed : check_declaration_using encoded_worker use_sprop
      (direct_completed_guard guard) reject_inductive univs retro decls kn (Ast.Env.ConstantDecl c)
      ↦ Some checked) by exact observed.
    destruct (check_encoded_declaration_sound (direct_completed_guard guard) reject_inductive
      constant_resources univs retro hunivs ds decls formed translated hretro surface
      kn (Ast.Env.ConstantDecl c) checked constant_observed)
      as [[d [[[[typed erased] _] wellformed] closed]]].
    exact (sq (existT d (((typed, erased), wellformed), closed))).
  - unfold check_declaration_using, direct_global_declaration.
    try rewrite direct_declaration_universes_prepare. fold (on_udecl_dec univs).
    destruct (direct_freshb kn decls) eqn:fresh.
    2: { intros observed. apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed. discriminate. }
    apply (direct_freshb_spec _ _ _ translated) in fresh.
    destruct (on_udecl_dec univs (raw_universes_decl (Ast.Env.InductiveDecl m))) as [udecl|bad].
    2: { intros observed. apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed. discriminate. }
    intros observed.
    try rewrite (TemplateConversionEnvironment.template_summary_translated _ _ translated) in observed.
    destruct (direct_bind_accepts _ _ _ observed) as [out [computed returned]].
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <-.
    pose (Σ := (mk_global_env univs ds retro, m.(Ast.Env.ind_universes)) : global_env_ext).
    assert (wfΣ : wf Σ) by exact (box hunivs, formed).
    pose proof (retroI := retroknowledge_wellformed_of_env Σ hretro).
    destruct (check_ln_uniform_inductive_sound guard resources Σ decls wfΣ translated
      kn m out fresh udecl eq_refl computed) as [[d [[[[typed erased] universes] body_surface] _]]].
    apply sq. exists (InductiveDecl d).
    split; [split; [split|]|].
    + refine {| kn_fresh := fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
      * cbn. now rewrite universes.
      * cbn. rewrite universes. exact typed.
    + cbn. now rewrite erased.
    + apply (retroknowledge_wellformed_cons _ _ _ _ _ hretro). intros tag cdecl _ impossible. discriminate.
    + apply surface_inductives_cons; [exact surface|now intros ? [= <-]].
Qed.

Local Lemma check_declarations_with_ln_arities_sound raws checked :
  check_declarations_using encoded_worker use_sprop (direct_completed_guard guard)
    (check_ln_uniform_inductive use_sprop guard) univs retro raws ↦ Some checked ->
  ∥ ∑ ds, on_global_decls (lift_typing typing) univs retro ds *
      (trans_global_decls ds = Some checked) *
      retroknowledge_wellformed_env (mk_global_env univs ds retro) *
      surface_inductives (mk_global_env univs ds retro) ∥.
Proof.
  unfold check_declarations_using.
  induction raws as [|[kn raw] rest IH] in checked |- *; intros observed.
  - apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed. injection observed as <-.
    apply sq. exists []. split; [split; [split; [constructor|reflexivity]|apply retroknowledge_wellformed_nil]|].
    intros name ind. discriminate.
  - destruct (direct_bind_accepts _ _ _ observed) as [decls [computed continued]].
    destruct (IH _ computed) as [[ds [[[formed translated] hretro] surface]]].
    destruct (direct_bind_accepts _ _ _ continued) as [accepted [accepted_observed returned]].
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <-.
    destruct (check_declaration_with_ln_arities_sound ds decls formed translated hretro surface kn raw
      accepted accepted_observed) as [[d [[[typed erased] hretro'] surface']]].
    apply sq. exists ((kn, d) :: ds).
    split; [split; [split|exact hretro']|exact surface'].
    + constructor; assumption.
    + now apply trans_global_declarations_cons.
Qed.
End LNAritySoundness.

Theorem check_environment_with_ln_arities_sound {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect} guard (resources : direct_inductive_resources guard) raw checked :
  check_environment_with_ln_arities use_sprop guard raw ↦ Some checked ->
  ∥ ∑ Σ, wf Σ * (trans_global_env Σ = Some checked) * retroknowledge_wellformed_env Σ ∥.
Proof.
  unfold check_environment_with_ln_arities, check_environment_encoded, check_environment_using.
  destruct (on_global_univs_dec raw.(Ast.Env.universes)) as [univs|invalid].
  2: { intros observed. apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed. discriminate. }
  intros observed.
  destruct (direct_bind_accepts _ _ _ observed) as [ds [computed returned]].
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <-.
  destruct (check_declarations_with_ln_arities_sound guard resources _ _ univs
    _ _ computed) as [[decls [[[formed translated] hretro] _]]].
  apply sq. exists (mk_global_env raw.(Ast.Env.universes) decls raw.(Ast.Env.retroknowledge)).
  split; [split|exact hretro].
  - exact (box univs, formed).
  - unfold trans_global_env. cbn [declarations universes retroknowledge]. now rewrite translated.
Qed.

(** Soundness of accepted results from the complete entry. *)
Definition check_environment_complete_correct {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard check_ind :=
  @check_environment_encoded_sound cf gc pc pst gcc guard check_ind.

Local Lemma encoded_and_staged_constant_output declarations universes valid_sort valid_instance
    guard retro kn raw encoded staged :
  encoded_worker declarations universes valid_sort valid_instance guard retro kn raw ↦ Some encoded ->
  staged_worker true false 0 declarations universes valid_sort valid_instance guard retro kn raw ↦ Some staged ->
  encoded = staged.
Proof.
  unfold encoded_worker, TemplateLNConstantCheck.check_encoded_view,
    staged_worker, TemplateLNConstantCheck.check_staged_with_mode,
    TemplateLNConstantCheck.check_staged_complete.
  intros encoded_result staged_result.
  apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in encoded_result as [er [_ encoded_result]].
  apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in staged_result as [sr [_ staged_result]].
  destruct er, sr; cbn in encoded_result, staged_result;
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in encoded_result, staged_result; congruence.
Qed.

Local Lemma encoded_and_staged_declaration_output sprop guard check_ind univs retro ds kn raw
    encoded staged :
  check_declaration_using encoded_worker sprop guard check_ind univs retro ds kn raw ↦ Some encoded ->
  check_declaration_using (staged_worker true false 0) sprop guard check_ind univs retro ds kn raw ↦ Some staged ->
  encoded = staged.
Proof.
  unfold check_declaration_using. cbv zeta.
  destruct raw as [c|m]; last first.
  { intros encoded_result staged_result.
    pose proof (@direct_hasdef_unique _ _ _ _ encoded_result staged_result). congruence. }
  destruct (direct_registered_tags retro kn).
  2: { intros encoded_result staged_result.
       pose proof (@direct_hasdef_unique _ _ _ _ encoded_result staged_result). congruence. }
  destruct (direct_freshb kn ds); last first.
  { intros encoded_result _. apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in encoded_result.
    discriminate. }
  destruct (on_prepared_udecl_dec univs (prepare_ambient_universes univs)
    (prepare_ambient_universes_constraints univs) (raw_universes_decl (Ast.Env.ConstantDecl c))); last first.
  { intros encoded_result _. apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in encoded_result.
    discriminate. }
  intros encoded_result staged_result.
  destruct (direct_bind_accepts _ _ _ encoded_result) as [ec [encoded_checked encoded_returned]].
  destruct (direct_bind_accepts _ _ _ staged_result) as [sc [staged_checked staged_returned]].
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in encoded_returned, staged_returned.
  pose proof (encoded_and_staged_constant_output _ _ _ _ _ _ _ _ _ _ encoded_checked staged_checked).
  congruence.
Qed.

Local Lemma encoded_and_staged_declarations_output sprop guard check_ind univs retro raws encoded staged :
  check_declarations_using encoded_worker sprop guard check_ind univs retro raws ↦ Some encoded ->
  check_declarations_using (staged_worker true false 0) sprop guard check_ind univs retro raws ↦ Some staged ->
  encoded = staged.
Proof.
  revert encoded staged.
  induction raws as [|[kn raw] tail IH]; intros encoded staged enc sta;
    cbn [check_declarations_using] in enc, sta.
  - apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in enc, sta. congruence.
  - destruct (direct_bind_accepts _ _ _ enc) as [ep [enc_prefix enc_next]].
    destruct (direct_bind_accepts _ _ _ sta) as [sp [sta_prefix sta_next]].
    pose proof (same_prefix := IH ep sp enc_prefix sta_prefix). subst sp.
    destruct (direct_bind_accepts _ _ _ enc_next) as [ed [enc_head enc_out]].
    destruct (direct_bind_accepts _ _ _ sta_next) as [sd [sta_head sta_out]].
    unfold template_syntax_scope in enc_head, sta_head.
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in enc_out, sta_out.
    pose proof (encoded_and_staged_declaration_output _ _ _ _ _ _ _ _ _ _ enc_head sta_head).
    congruence.
Qed.

(** The two workers construct the same checked view whenever both accept.
    The equality uses only their observations and original declaration data. *)
Theorem check_environment_encoded_output_agreement sprop guard check_ind raw encoded staged :
  check_environment_encoded sprop guard check_ind raw ↦ Some encoded ->
  check_environment_staged_complete sprop guard check_ind raw ↦ Some staged ->
  encoded = staged.
Proof.
  unfold check_environment_encoded, check_environment_staged_complete, check_environment_with_mode,
    check_environment_using.
  destruct (on_global_univs_dec raw.(Ast.Env.universes)); last first.
  { intros encoded_result _. apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in encoded_result.
    discriminate. }
  intros encoded_result staged_result.
  destruct (direct_bind_accepts _ _ _ encoded_result) as [ed [enc enc_out]].
  destruct (direct_bind_accepts _ _ _ staged_result) as [sd [sta sta_out]].
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in enc_out, sta_out.
  pose proof (encoded_and_staged_declarations_output _ _ _ _ _ _ _ _ enc sta).
  congruence.
Qed.

(** It is sufficient to replay acceptance of ordinary constants. The shared
    walk supplies the same checked prefix and guard to both workers. *)
Definition encoded_constant_acceptance (raws : Ast.Env.global_declarations) :=
  forall ds universes valid_sort valid_instance guard retro kn raw checked,
    In (kn, Ast.Env.ConstantDecl raw) raws ->
    staged_worker true false 0 ds universes valid_sort valid_instance guard retro kn raw ↦ Some checked ->
    exists result, encoded_worker ds universes valid_sort valid_instance guard retro kn raw ↦ Some result.

Local Lemma check_encoded_declaration_accepts sprop guard check_ind univs retro ds kn raw checked :
  encoded_constant_acceptance [(kn, raw)] ->
  check_declaration_using (staged_worker true false 0) sprop guard check_ind univs retro ds kn raw ↦ Some checked ->
  check_declaration_using encoded_worker sprop guard check_ind univs retro ds kn raw ↦ Some checked.
Proof.
  intros accept_constant.
  unfold check_declaration_using. cbv zeta.
  destruct raw as [c|m]; [|trivial].
  destruct (direct_registered_tags retro kn); [|trivial].
  destruct (direct_freshb kn ds); last first.
  { intro rejected. apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in rejected. discriminate. }
  destruct (on_prepared_udecl_dec univs (prepare_ambient_universes univs)
    (prepare_ambient_universes_constraints univs) (raw_universes_decl (Ast.Env.ConstantDecl c))); last first.
  { intro rejected. apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in rejected. discriminate. }
  intros accepted.
  destruct (direct_bind_accepts _ _ _ accepted) as [cst [staged returned]].
  destruct (accept_constant _ _ _ _ _ _ _ _ _ (or_introl eq_refl) staged) as [encoded observed].
  pose proof (same := encoded_and_staged_constant_output _ _ _ _ _ _ _ _ _ _ observed staged).
  eapply direct_bind_some; [now rewrite <- same|exact returned].
Qed.

Local Lemma check_encoded_declarations_accept sprop guard check_ind univs retro raws checked :
  encoded_constant_acceptance raws ->
  check_declarations_using (staged_worker true false 0) sprop guard check_ind univs retro raws ↦ Some checked ->
  check_declarations_using encoded_worker sprop guard check_ind univs retro raws ↦ Some checked.
Proof.
  revert checked.
  induction raws as [|[kn raw] tail IH]; intros checked accept_constants staged;
    cbn [check_declarations_using] in staged |- *.
  - exact staged.
  - destruct (direct_bind_accepts _ _ _ staged) as [prefix [accepted continued]].
    eapply direct_bind_some.
    { apply (IH prefix); [|exact accepted].
      intros ds universes valid_sort valid_instance configured retroknowledge key constant result occurs.
      apply accept_constants. now right. }
    destruct (direct_bind_accepts _ _ _ continued) as [decl [head returned]].
    eapply direct_bind_some; [|exact returned].
    unfold template_syntax_scope in head |- *.
    apply check_encoded_declaration_accepts; [|exact head].
    intros ds universes valid_sort valid_instance configured retroknowledge key constant result occurs.
    apply accept_constants.
    left. destruct occurs as [same|impossible]; [exact same|contradiction].
Qed.

Theorem check_environment_encoded_accepts_from_constants sprop guard check_ind raw checked :
  encoded_constant_acceptance raw.(Ast.Env.declarations) ->
  check_environment_staged_complete sprop guard check_ind raw ↦ Some checked ->
  check_environment_encoded sprop guard check_ind raw ↦ Some checked.
Proof.
  intros accept_constants.
  unfold check_environment_encoded, check_environment_staged_complete, check_environment_with_mode,
    check_environment_using.
  destruct (on_global_univs_dec raw.(Ast.Env.universes)); [|trivial].
  intro staged.
  destruct (direct_bind_accepts _ _ _ staged) as [prefix [accepted returned]].
  eapply direct_bind_some; [now apply check_encoded_declarations_accept|exact returned].
Qed.


Module C := TemplateLNKernelConversion.TemplateLNKernelConversion.

(** The comparison certificates are required at each translated prefix where
    the encoded worker checks an ordinary constant. *)
Definition encoded_prefix_comparison {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} : Prop :=
  forall (Σ : global_env_ext) decls (formed : wf Σ)
    (injectivity : DeepTypeCtorInjStatement Σ)
    (normalization : TypingCertificates.DeepNormalizationIn Σ)
    (comparison : DeclarativeComparisonInjectivity Σ),
    trans_global_decls Σ.1.(declarations) = Some decls ->
    C.coupled_certified_head_progress (Σ := Σ) (declarations := decls) (fun _ => true).

Lemma encoded_prefix_comparison_from_ranked_requirements
    {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} :
  (forall (Σ : global_env_ext) decls (formed : wf Σ)
    (injectivity : DeepTypeCtorInjStatement Σ)
    (normalization : TypingCertificates.DeepNormalizationIn Σ)
    (comparison : DeclarativeComparisonInjectivity Σ),
    trans_global_decls Σ.1.(declarations) = Some decls ->
    C.ranked_plain_requirements (declarations := decls) formed injectivity normalization) ->
  encoded_prefix_comparison.
Proof.
  intros prefix Σ decls formed injectivity normalization comparison translated.
  exact (C.coupled_certified_head_progress_from_plain_comparison formed injectivity
    (comparison_neutral_injectivity comparison) normalization comparison translated
    (prefix Σ decls formed injectivity normalization comparison translated)).
Qed.

Lemma encoded_prefix_comparison_from_runtime_rank
    {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} :
  (forall (Σ : global_env_ext) decls (formed : wf Σ)
    (injectivity : DeepTypeCtorInjStatement Σ)
    (normalization : TypingCertificates.DeepNormalizationIn Σ)
    (comparison : DeclarativeComparisonInjectivity Σ),
    trans_global_decls Σ.1.(declarations) = Some decls ->
    C.runtime_ranked_neutral_requirements (declarations := decls) formed injectivity normalization /\
    C.runtime_ranked_value_requirements (declarations := decls) formed injectivity normalization) ->
  encoded_prefix_comparison.
Proof.
  intros prefix Σ decls formed injectivity normalization comparison translated.
  destruct (prefix Σ decls formed injectivity normalization comparison translated)
    as [neutrals values].
  exact (C.coupled_certified_head_progress_from_runtime_rank formed injectivity
    (comparison_neutral_injectivity comparison) normalization comparison translated
    neutrals values).
Qed.

Lemma encoded_prefix_comparison_from_counted_split_steps
    {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} :
  (forall (Σ : global_env_ext) decls (formed : wf Σ)
    (injectivity : DeepTypeCtorInjStatement Σ)
    (normalization : TypingCertificates.DeepNormalizationIn Σ)
    (comparison : DeclarativeComparisonInjectivity Σ),
    trans_global_decls Σ.1.(declarations) = Some decls ->
    C.counted_split_neutral_progress (Σ := Σ) (declarations := decls)) ->
  encoded_prefix_comparison.
Proof.
  intros prefix Σ decls formed injectivity normalization comparison translated.
  pose proof (neutrals := prefix Σ decls formed injectivity normalization comparison translated).
  exact (C.coupled_certified_head_progress_from_counted_split_steps formed injectivity
    (comparison_neutral_injectivity comparison) normalization comparison translated neutrals).
Qed.

Lemma encoded_prefix_comparison_without_singletons {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} :
  (forall (Σ : global_env_ext) decls (formed : wf Σ)
    (injectivity : DeepTypeCtorInjStatement Σ)
    (normalization : TypingCertificates.DeepNormalizationIn Σ)
    (comparison : DeclarativeComparisonInjectivity Σ),
    trans_global_decls Σ.1.(declarations) = Some decls ->
    C.H.no_singleton_guards decls) ->
  encoded_prefix_comparison.
Proof.
  intros prefix Σ decls formed injectivity normalization comparison translated.
  pose proof (disabled := prefix Σ decls formed injectivity normalization comparison translated).
  exact (C.coupled_certified_head_progress_without_singletons formed injectivity
    (comparison_neutral_injectivity comparison) normalization comparison translated _ eq_refl disabled).
Qed.

Lemma no_singleton_guards_without_sprop {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}
    (Σ : global_env_ext) decls (formed : wf Σ)
    (translated : trans_global_decls Σ.1.(declarations) = Some decls) :
  use_sprop = false -> C.H.no_singleton_guards decls.
Proof.
  intros disabled ind md body cd raw_lookup irrelevant _ _.
  assert (source :
    exists md' body', declared_inductive Σ.1 ind md' body' /\
      body'.(ind_relevance) = Irrelevant).
  { unfold template_inductive in raw_lookup.
    rw (TemplateConversionEnvironment.template_lookup_translated _ _ _ translated) in raw_lookup.
    destruct (lookup_global Σ.1.(declarations) ind.(inductive_mind))
      as [[constant|md']|] eqn:lookup; cbn [trans_global_decl option_map] in raw_lookup;
      try discriminate.
    unfold trans_minductive_body in raw_lookup.
    set (translate := trans_one_ind_body ind.(inductive_mind)
      (length md'.(ind_bodies)) (length md'.(ind_params))
      (Instance.of_level_instance (abstract_instance md'.(ind_universes)))) in raw_lookup.
    destruct (map_option_out (map translate md'.(ind_bodies)))
      as [bodies|] eqn:translated_bodies; [|discriminate].
    cbn [option_map Ast.Env.ind_bodies] in raw_lookup.
    destruct (nth_error bodies ind.(inductive_ind)) as [body_raw|] eqn:index; [|discriminate].
    injection raw_lookup as _ <-.
    assert (in_range : ind.(inductive_ind) < length md'.(ind_bodies)).
    { assert (bound : ind.(inductive_ind) < length bodies).
      { apply nth_error_Some. now rw index. }
      pose proof (map_option_out_length _ _ translated_bodies) as lengths.
      rw length_map in lengths. now rw lengths. }
    destruct (nth_error md'.(ind_bodies) ind.(inductive_ind)) as [body'|] eqn:selected.
    2: { apply nth_error_None in selected. lia. }
    destruct (TemplateConversionEnvironment.template_translated_nth translate _ _ _ _
      translated_bodies selected) as [raw [at_index body_translated]].
    rw index in at_index. injection at_index as ->.
    unfold translate, trans_one_ind_body in body_translated.
    destruct body'.(ind_kelim); [|discriminate].
    injection body_translated as <-.
    exists md', body'. split; [|exact irrelevant].
    split; [now apply lookup_global_Some_if_In|exact selected]. }
  destruct source as [md' [body' [declared irrelevant_source]]].
  pose proof (PCUICIrrelevantFields.irrelevant_ind_sort (wfΣ := formed) declared irrelevant_source) as sort.
  destruct (PCUICWeakeningEnvTyp.on_declared_inductive (wfΣ := formed) declared) as [_ welltyped].
  destruct (onArity welltyped) as [_ [s [typed _]]].
  cbn in typed. rw (ind_arity_eq welltyped) sort in typed.
  destruct (PCUICTelescopeWf.it_mkProd_or_LetIn_body _ _ _ _ _ typed) as [A typed_indices].
  destruct (PCUICTelescopeWf.it_mkProd_or_LetIn_body _ _ _ _ _ typed_indices) as [B typed_sort].
  pose proof (PCUICConversionBoundary.conv_boundary_Sort_wf typed_sort) as enabled.
  discriminate (eq_trans (eq_sym disabled) enabled).
Qed.

Lemma encoded_prefix_comparison_without_sprop {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} :
  use_sprop = false -> encoded_prefix_comparison.
Proof.
  intros disabled.
  apply encoded_prefix_comparison_without_singletons.
  intros Σ decls formed injectivity normalization comparison translated.
  exact (no_singleton_guards_without_sprop Σ decls formed translated disabled).
Qed.

Local Definition encoded_comparison_at_prefix {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}
    (decls : Ast.Env.global_declarations) : Prop :=
  forall (Σ : global_env_ext) (formed : wf Σ)
    (injectivity : DeepTypeCtorInjStatement Σ)
    (normalization : TypingCertificates.DeepNormalizationIn Σ)
    (comparison : DeclarativeComparisonInjectivity Σ),
    trans_global_decls Σ.1.(declarations) = Some decls ->
    C.coupled_certified_head_progress (Σ := Σ) (declarations := decls) (fun _ => true).

Local Definition encoded_inductive_acceptance
    {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
    {gcc : GuardCheckerCorrect} guard univs retro (check_ind : direct_inductive_worker) :=
  forall ds decls,
    encoded_comparison_at_prefix decls ->
    on_global_decls (lift_typing typing) univs retro ds ->
    trans_global_decls ds = Some decls ->
    forall kn md raw,
      on_global_decls_data (lift_typing typing) univs retro ds kn (InductiveDecl md) ->
      direct_declaration_ordinary_positivity univs retro ds kn (InductiveDecl md) ->
      trans_minductive_body kn md = Some raw ->
      retroknowledge_wellformed_env (mk_global_env univs ds retro) ->
      direct_uniform_certificate univs retro ds kn (InductiveDecl md) ->
      direct_global_declaration use_sprop (direct_completed_guard guard) check_ind
        univs retro decls kn (Ast.Env.InductiveDecl raw) ↦ Some (Ast.Env.InductiveDecl raw).

Section EncodedCompleteness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : GuardCheckerCorrect}
  guard (resources : direct_inductive_resources guard)
  (complete : direct_inductive_guard_complete guard)
  univs (retro : Retroknowledge.t) (hunivs : on_global_univs univs)
  (check_ind : direct_inductive_worker)
  (inductive_accepts : encoded_inductive_acceptance guard univs retro check_ind).

Local Lemma check_encoded_declaration_complete ds decls
    (comparison_progress : encoded_comparison_at_prefix decls)
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls) kn d raw
    (valid : on_global_decls_data (lift_typing typing) univs retro ds kn d)
    (ordinary : direct_declaration_ordinary_positivity univs retro ds kn d)
    (erased : trans_global_decl kn d = Some raw)
    (hinv : forall tag cdecl, direct_primitive_constant retro tag = Some kn ->
      d = ConstantDecl cdecl -> primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None)
    (hprefix : retroknowledge_wellformed_env (mk_global_env univs ds retro))
    (uniform : direct_uniform_certificate univs retro ds kn d) :
  check_declaration_using encoded_worker use_sprop (direct_completed_guard guard)
    check_ind univs retro decls kn raw ↦ Some raw.
Proof.
  pose proof (reference := direct_kernel_declaration_complete guard resources complete univs retro
    hunivs ds decls wfds translated kn d raw valid ordinary erased hinv hprefix uniform).
  unfold check_declaration_using.
  destruct raw as [c|m].
  2: {
    destruct d as [cd|md]; [discriminate|].
    cbn in erased.
    destruct (trans_minductive_body kn md) as [raw|] eqn:body; [|discriminate].
    injection erased as <-.
    exact (inductive_accepts ds decls comparison_progress wfds translated
      kn md raw valid ordinary body hprefix uniform). }
  destruct (direct_registered_tags retro kn) as [|tag tags] eqn:registered.
  2: {
    unfold direct_global_declaration in reference |- *.
    rewrite registered in reference |- *.
    exact reference. }
  clear reference.
  destruct d as [cd|md].
  2: { cbn in erased. destruct (trans_minductive_body kn md); discriminate. }
  cbn in erased. injection erased as <-.
  destruct valid as [fresh own universes_valid typed].
  assert (freshb : direct_freshb kn decls = true)
    by (now apply (direct_freshb_spec _ _ _ translated)).
  rw direct_declaration_universes_prepare. fold (on_udecl_dec univs).
  rw freshb.
  destruct (on_udecl_dec univs (raw_universes_decl (Ast.Env.ConstantDecl (trans_constant_body cd))))
    as [udecl|bad]; [|exact (False_rect _ (bad universes_valid))].
  pose (Σ := (mk_global_env univs ds retro, cd.(cst_universes)) : global_env_ext).
  assert (formed : wf Σ) by exact (box hunivs, wfds).
  pose proof (retroI := retroknowledge_wellformed_of_env Σ hprefix).
  destruct resources as [injectivity normalization comparison guard_correct].
  destruct (injectivity Σ formed) as [hInj], (normalization Σ formed) as [hNorm],
    (comparison Σ formed) as [hComparison].
  pose (heads := comparison_neutral_injectivity hComparison).
  pose proof (prefix := staged_translation_completed _ _ translated).
  pose proof (guard_correct Σ _ formed prefix) as guarded.
  pose proof (complete Σ _ formed prefix) as complete_guard.
  pose (settings := TemplateDirectCheckCompleteness.public_direct_settings formed hInj heads hNorm hComparison
    translated (direct_sortb use_sprop (global_ext_levels Σ)) (direct_sortb_spec Σ)
    _ guarded complete_guard).
  assert (forward : direct_forward_translation settings).
  { intros name declaration lookup.
    destruct (template_lookup_translated_some ds decls name declaration translated lookup)
      as [raw' [erased' found]].
    exists raw'. now split. }
  pose proof (head_progress := comparison_progress Σ formed hInj hNorm hComparison translated).
  try rw (TemplateConversionEnvironment.template_summary_translated _ _ translated).
  eapply direct_bind_some; [|apply hasdef_ret].
  exact (TemplateLNConstantCheck.check_encoded_view_complete settings translated eq_refl
    head_progress forward kn cd typed).
Qed.

Local Lemma check_encoded_declarations_complete ds raws
    (valid : on_global_decls (lift_typing typing) univs retro ds)
    (ordinary : direct_declarations_ordinary_positivity univs retro ds)
    (certificates : uniform_declaration_certificates univs retro ds)
    (erased : trans_global_decls ds = Some raws)
    (prefix_progress : forall newer prefix, raws = newer ++ prefix ->
      encoded_comparison_at_prefix prefix)
    (hretro : forall kn d, In (kn, d) ds -> forall tag cdecl,
      direct_primitive_constant retro tag = Some kn -> d = ConstantDecl cdecl ->
      primitive_invariants tag cdecl /\ cdecl.(cst_quot) = None) :
  check_declarations_using encoded_worker use_sprop (direct_completed_guard guard)
    check_ind univs retro raws ↦ Some raws.
Proof.
  induction valid as [|ds kn d formed IH valid] in raws, ordinary, certificates, erased, prefix_progress, hretro |- *.
  - cbn in erased. injection erased as <-. apply hasdef_ret.
  - destruct ordinary as [ordinary_tail ordinary_head], certificates as [uniform_tail uniform_head].
    change (match option_map (fun d => (kn, d)) (trans_global_decl kn d), trans_global_decls ds with
      | Some entry, Some tail => Some (entry :: tail) | _, _ => None
      end = Some raws) in erased.
    destruct (trans_global_decl kn d) as [raw|] eqn:decl,
      (trans_global_decls ds) as [rest|] eqn:tail; try discriminate.
    injection erased as <-. cbn [check_declarations_using].
    pose proof (tail_retro := fun name decl occurs => hretro name decl (or_intror occurs)).
    assert (tail_progress : forall newer prefix, rest = newer ++ prefix ->
      encoded_comparison_at_prefix prefix).
    { intros newer prefix suffix.
      exact (prefix_progress ((kn, raw) :: newer) prefix (f_equal (cons (kn, raw)) suffix)). }
    eapply direct_bind_some; [exact (IH _ ordinary_tail uniform_tail eq_refl tail_progress tail_retro)|].
    eapply direct_bind_some; [|apply hasdef_ret].
    unfold template_syntax_scope.
    eapply check_encoded_declaration_complete; try eassumption.
    + exact (tail_progress [] rest eq_refl).
    + exact (hretro kn d (or_introl eq_refl)).
    + exact (retroknowledge_wellformed_env_of_decls _ _ _ tail_retro).
Qed.
End EncodedCompleteness.

Local Theorem check_environment_encoded_accepts_with_inductive_at_prefixes {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}
    guard (resources : direct_inductive_resources guard) (complete : direct_inductive_guard_complete guard)
    Σ raw
    (comparison_progress : forall newer prefix, Ast.Env.declarations raw = newer ++ prefix ->
      encoded_comparison_at_prefix prefix)
    (valid : wf Σ) (ordinary : direct_environment_ordinary_positivity Σ)
    (certificates : uniform_declaration_certificates Σ.(universes) Σ.(retroknowledge) Σ.(declarations))
    (erased : trans_global_env Σ = Some raw) (hretro : retroknowledge_wellformed_env Σ)
    (check_ind : direct_inductive_worker)
    (inductive_accepts : encoded_inductive_acceptance guard Σ.(universes) Σ.(retroknowledge) check_ind) :
  check_environment_encoded use_sprop (direct_completed_guard guard) check_ind raw ↦ Some raw.
Proof.
  pose proof (registered := retroknowledge_wellformed_decls Σ hretro). clear hretro.
  destruct Σ as [univs ds retro]. cbn [declarations universes retroknowledge] in registered, certificates.
  change (option_map (fun decls => direct_prefix univs retro decls) (trans_global_decls ds) = Some raw) in erased.
  destruct (trans_global_decls ds) as [decls|] eqn:translated; [|discriminate].
  cbn in erased. injection erased as <-.
  unfold check_environment_complete, check_environment_encoded, check_environment_using.
  cbn [Ast.Env.universes Ast.Env.retroknowledge Ast.Env.declarations direct_prefix].
  destruct (on_global_univs_dec univs) as [ambient|bad]; [|exact (False_rect _ (bad (unbox valid.1)))].
  eapply direct_bind_some; [|apply hasdef_ret].
  exact (check_encoded_declarations_complete guard resources complete
    univs retro ambient check_ind inductive_accepts ds decls valid.2 ordinary certificates translated comparison_progress registered).
Qed.

Local Theorem check_environment_complete_accepts_at_prefixes {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}
    guard (resources : direct_inductive_resources guard) (complete : direct_inductive_guard_complete guard)
    Σ raw
    (comparison_progress : forall newer prefix, Ast.Env.declarations raw = newer ++ prefix ->
      encoded_comparison_at_prefix prefix)
    (valid : wf Σ) (ordinary : direct_environment_ordinary_positivity Σ)
    (certificates : uniform_declaration_certificates Σ.(universes) Σ.(retroknowledge) Σ.(declarations))
    (erased : trans_global_env Σ = Some raw) (hretro : retroknowledge_wellformed_env Σ) :
  check_environment_complete use_sprop (direct_completed_guard guard)
    (direct_uniform_inductive use_sprop guard) raw ↦ Some raw.
Proof.
  eapply (check_environment_encoded_accepts_with_inductive_at_prefixes guard resources complete Σ raw
    comparison_progress valid ordinary certificates erased hretro).
  intros ds decls _ formed translated kn md rawmd typed positive body hprefix uniform.
  eapply (direct_kernel_declaration_complete guard resources complete
    Σ.(universes) Σ.(retroknowledge) (unbox valid.1) ds decls formed translated kn (InductiveDecl md));
    try eassumption.
  - cbn. now rewrite body.
  - intros tag cdecl _ impossible. discriminate impossible.
Qed.

Theorem check_environment_complete_accepts {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}
    guard (resources : direct_inductive_resources guard) (complete : direct_inductive_guard_complete guard)
    (comparison_progress : encoded_prefix_comparison)
    Σ raw (valid : wf Σ) (ordinary : direct_environment_ordinary_positivity Σ)
    (certificates : uniform_declaration_certificates Σ.(universes) Σ.(retroknowledge) Σ.(declarations))
    (erased : trans_global_env Σ = Some raw) (hretro : retroknowledge_wellformed_env Σ) :
  check_environment_complete use_sprop (direct_completed_guard guard)
    (direct_uniform_inductive use_sprop guard) raw ↦ Some raw.
Proof.
  eapply (check_environment_complete_accepts_at_prefixes guard resources complete Σ raw);
    try eassumption.
  intros newer prefix _ Θ formed injectivity normalization comparison translated.
  exact (comparison_progress Θ prefix formed injectivity normalization comparison translated).
Qed.

Theorem check_environment_with_ln_arities_accepts {cf : checker_flags} {gc : GuardChecker}
    {gcc : GuardCheckerCorrect}
    guard (resources : direct_inductive_resources guard) (complete : direct_inductive_guard_complete guard)
    (comparison_progress : encoded_prefix_comparison)
    Σ raw (valid : wf Σ) (ordinary : direct_environment_ordinary_positivity Σ)
    (certificates : uniform_declaration_certificates Σ.(universes) Σ.(retroknowledge) Σ.(declarations))
    (erased : trans_global_env Σ = Some raw) (hretro : retroknowledge_wellformed_env Σ) :
  check_environment_with_ln_arities use_sprop guard raw ↦ Some raw.
Proof.
  unfold check_environment_with_ln_arities.
  eapply (check_environment_encoded_accepts_with_inductive_at_prefixes guard resources complete Σ raw
    (fun _ prefix _ Θ formed injectivity normalization comparison translated =>
      comparison_progress Θ prefix formed injectivity normalization comparison translated)
    valid ordinary certificates erased hretro).
  intros ds decls progress formed translated kn md rawmd typed positive body hprefix uniform.
  destruct typed as [fresh own valid_universes typed].
  pose (prefix := (mk_global_env Σ.(universes) ds Σ.(retroknowledge),
    md.(ind_universes)) : global_env_ext).
  assert (formed_prefix : wf prefix) by exact (valid.1, formed).
  pose proof (signature := completed_mutual_signature_trans kn md rawmd body).
  pose proof (raw_universes := f_equal signature_universes signature).
  cbn [completed_mutual_signature trans_mutual_signature signature_universes] in raw_universes.
  pose proof (retro := retroknowledge_wellformed_of_env prefix hprefix).
  destruct (direct_inductive_injectivity guard resources prefix formed_prefix) as [hInj],
    (direct_inductive_normalization guard resources prefix formed_prefix) as [hNorm],
    (direct_inductive_comparison guard resources prefix formed_prefix) as [hComparison].
  pose proof (head_progress := progress prefix formed_prefix hInj hNorm hComparison translated).
  pose proof (accepted := check_ln_uniform_inductive_complete guard resources prefix decls
    formed_prefix translated kn md rawmd complete head_progress eq_refl fresh valid_universes
    typed positive body uniform).
  assert (freshb : direct_freshb kn decls = true)
    by (now apply (direct_freshb_spec _ _ _ translated)).
  unfold direct_global_declaration.
  fold (on_udecl_dec Σ.(universes)).
  rewrite freshb.
  cbn [raw_universes_decl].
  rewrite raw_universes.
  destruct (on_udecl_dec Σ.(universes) md.(ind_universes)) as [universes|bad].
  2: { exfalso. exact (bad valid_universes). }
  eapply direct_bind_some; [exact accepted|apply hasdef_ret].
Qed.


(** Singleton elimination may use ordinary head comparison in every checked prefix. *)
Corollary check_environment_complete_with_ordinary_guards {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}
    guard (resources : direct_inductive_resources guard) (complete : direct_inductive_guard_complete guard)
    Σ raw (valid : wf Σ) (ordinary : direct_environment_ordinary_positivity Σ)
    (certificates : uniform_declaration_certificates Σ.(universes) Σ.(retroknowledge) Σ.(declarations))
    (erased : trans_global_env Σ = Some raw) (hretro : retroknowledge_wellformed_env Σ)
    (guards : forall newer prefix, Ast.Env.declarations raw = newer ++ prefix ->
      forall (Θ : global_env_ext), wf Θ ->
      trans_global_decls Θ.1.(declarations) = Some prefix ->
      C.coupled_ordinary_guards (Σ := Θ) (declarations := prefix) (fun _ => true)) :
  check_environment_complete use_sprop (direct_completed_guard guard)
    (direct_uniform_inductive use_sprop guard) raw ↦ Some raw.
Proof.
  eapply (check_environment_complete_accepts_at_prefixes guard resources complete Σ raw);
    try eassumption.
  intros newer prefix suffix Θ formed injectivity normalization comparison translated.
  exact (C.coupled_certified_head_progress_from_ordinary_guards formed injectivity
    (comparison_neutral_injectivity comparison) normalization comparison translated _ eq_refl
    (guards newer prefix suffix Θ formed translated)).
Qed.

Local Lemma translated_declaration_names source raw :
  trans_global_decls source = Some raw -> map fst source = map fst raw.
Proof.
  induction source as [|[kn d] source IH] in raw |- *.
  - cbn. intros [= <-]. reflexivity.
  - unfold trans_global_decls at 1.
    cbn [map map_option_out fst snd].
    destruct (trans_global_decl kn d) as [rd|]; cbn [option_map]; [|discriminate].
    change (trans_global_decls source) with (map_option_out
      (map (fun d => option_map (pair (fst d)) (trans_global_decl (fst d) (snd d))) source))
      in IH.
    destruct (map_option_out _) as [tail|]; [|discriminate].
    intros [= <-]. cbn. now rw (IH tail eq_refl).
Qed.

Local Lemma template_lookup_suffix newer (prefix : Ast.Env.global_declarations) name decl :
  NoDup (map fst (newer ++ prefix)) ->
  template_lookup prefix name = Some decl ->
  template_lookup (newer ++ prefix) name = Some decl.
Proof.
  intros unique found.
  change (template_lookup_list prefix name = Some decl) in found.
  change (template_lookup_list (newer ++ prefix) name = Some decl).
  assert (inside : In (name, decl) prefix).
  { clear unique. induction prefix as [|[kn d] tail IH]; cbn in found |- *.
    - discriminate.
    - destruct (ReflectEq.eqb_spec kn name) as [->|different].
      + left. now injection found as ->.
      + right. exact (IH found). }
  induction newer as [|[kn d] tail IH]; [exact found|].
  cbn in unique |- *.
  inversion unique as [|? ? fresh unique_tail]; subst.
  destruct (ReflectEq.eqb_spec kn name) as [->|different].
  - exfalso. apply fresh. rw map_app.
    apply in_or_app. right. exact (in_map fst _ _ inside).
  - exact (IH unique_tail).
Qed.

(** Prefixes with no guarded singleton eliminations may still use [SProp]. *)
Corollary check_environment_complete_without_singletons {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}
    guard (resources : direct_inductive_resources guard) (complete : direct_inductive_guard_complete guard)
    Σ raw (valid : wf Σ) (ordinary : direct_environment_ordinary_positivity Σ)
    (certificates : uniform_declaration_certificates Σ.(universes) Σ.(retroknowledge) Σ.(declarations))
    (erased : trans_global_env Σ = Some raw) (hretro : retroknowledge_wellformed_env Σ)
    (no_singletons : C.H.no_singleton_guards (Ast.Env.declarations raw)) :
  check_environment_complete use_sprop (direct_completed_guard guard)
    (direct_uniform_inductive use_sprop guard) raw ↦ Some raw.
Proof.
  eapply (check_environment_complete_accepts_at_prefixes guard resources complete Σ raw);
    try eassumption.
  intros newer prefix suffix Θ formed injectivity normalization comparison translated.
  apply (C.coupled_certified_head_progress_without_singletons formed injectivity
    (comparison_neutral_injectivity comparison) normalization comparison translated _
    eq_refl).
  assert (names : NoDup (map fst (Ast.Env.declarations raw))).
  { destruct Σ as [univs ds retro].
    change (option_map (fun decls => direct_prefix univs retro decls)
      (trans_global_decls ds) = Some raw) in erased.
    destruct (trans_global_decls ds) as [raws|] eqn:decls; [|discriminate].
    cbn in erased. injection erased as <-.
    change (NoDup (map fst raws)).
    rewrite <- (translated_declaration_names _ _ decls).
    eapply NoDup_on_global_decls. exact valid.2. }
  intros ind md body cd declared irrelevant singleton ctors.
  apply (no_singletons ind md body cd); try eassumption.
  unfold template_inductive in declared |- *.
  destruct (template_lookup prefix (inductive_mind ind)) as [[|block]|] eqn:found;
    try discriminate.
  assert (names_app : NoDup (map fst (newer ++ prefix))) by now rewrite <- suffix.
  rw suffix.
  rw (template_lookup_suffix newer prefix _ _ names_app found).
  exact declared.
Qed.

(** With [SProp] disabled, well-formed prefixes cannot prepare singleton
    guards, so the encoded environment checker needs no comparison premise. *)
Corollary check_environment_complete_without_sprop {cf : checker_flags} {gc : GuardChecker}
    {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect}
    guard (resources : direct_inductive_resources guard) (complete : direct_inductive_guard_complete guard)
    (disabled : use_sprop = false)
    Σ raw (valid : wf Σ) (ordinary : direct_environment_ordinary_positivity Σ)
    (certificates : uniform_declaration_certificates Σ.(universes) Σ.(retroknowledge) Σ.(declarations))
    (erased : trans_global_env Σ = Some raw) (hretro : retroknowledge_wellformed_env Σ) :
  check_environment_complete use_sprop (direct_completed_guard guard)
    (direct_uniform_inductive use_sprop guard) raw ↦ Some raw.
Proof.
  exact (check_environment_complete_accepts guard resources complete
    (encoded_prefix_comparison_without_sprop disabled) Σ raw valid ordinary certificates erased hretro).
Qed.

End TemplateLNEnvironment.
