(* Distributed under the terms of the MIT license. *)
(** * A direct Template environment walk

    Prefixes and successful results contain only Template declarations.
    Annotated environments are existential witnesses in Prop. The inductive
    worker is an explicit parameter, with separate correctness and acceptance
    contracts; constants use the structural direct checker. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst UniversesDec Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateEnvUniverses TemplateEnvWalk
  TemplateBidirectional TemplateDirectCheck TemplateDirectCheckCasts TemplateDirectCheckRecursive
  TemplateDirectCheckCompleteness TemplateDirectCheckAcceptanceHelpers TemplateDirectDeclarationCheck.
From MetaRocq.SafeChecker Require Import TemplateDirectConversionModel TemplateConversionTwoContexts.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition direct_sortb (sprop : bool) (levels : LevelSet.t) (s : sort) : bool :=
  match s with
  | sSProp => sprop
  | sProp => negb sprop
  | sType u => LevelExprSet.for_all
      (fun l => LevelSet.mem (LevelExpr.get_level l) levels) u
  end.

Lemma direct_sortb_spec {cf : checker_flags} (Σ : global_env_ext) s :
  direct_sortb use_sprop (global_ext_levels Σ) s = true <-> wf_sort Σ s.
Proof.
  change (wf_sortb Σ s = true <-> wf_sort Σ s).
  split; [apply (elimT (wf_sort_reflect Σ (s := s)))|apply (introT (wf_sort_reflect Σ (s := s)))].
Qed.

Definition direct_ext_levels (univs : ContextSet.t) (udecl : universes_decl) :=
  LevelSet.union (levels_of_udecl udecl) (global_levels univs).
Definition direct_ext_constraints (univs : ContextSet.t) (udecl : universes_decl) :=
  UnivConstraintSet.union (constraints_of_udecl udecl) (snd univs).

Definition direct_freshb (kn : kername) (decls : Ast.Env.global_declarations) :=
  forallb (fun kd => negb (eqb kd.1 kn)) decls.

Lemma direct_freshb_spec kn ds raws (translated : trans_global_decls ds = Some raws) :
  direct_freshb kn raws = true <-> fresh_global kn ds.
Proof.
  revert raws translated. induction ds as [|[name d] ds ih]; intros raws translated.
  - cbn in translated. injection translated as <-. split; [intro; constructor|intro; reflexivity].
  - unfold trans_global_decls in translated. cbn [map map_option_out option_map fst snd] in translated.
    destruct (trans_global_decl name d) as [rd|] eqn:decl;
      cbn [option_map] in translated; [|discriminate].
    destruct (map_option_out _) as [rs|] eqn:tail; [|discriminate].
    injection translated as <-.
    cbn [direct_freshb forallb]. rw andb_true_iff negb_true_iff (ih _ tail).
    assert (different : eqb name kn = false <-> name <> kn).
    { destruct (eqb_spec name kn); split; intros; congruence. }
    rw different.
    split.
    + intros [neq fresh]. constructor; assumption.
    + intro fresh. inversion fresh; subst. split; assumption.
Qed.

Definition direct_inductive_worker := Ast.Env.global_env_ext -> kername ->
  Ast.Env.mutual_inductive_body -> partial (option Ast.Env.mutual_inductive_body).
Definition direct_environment_guard := Ast.Env.global_env_ext -> bool ->
  Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool.

Section Algorithm.
Context (sprop : bool) (guard : direct_environment_guard) (check_ind : direct_inductive_worker)
  (univs : ContextSet.t) (retro : Retroknowledge.t).

Definition direct_prefix (decls : Ast.Env.global_declarations) : Ast.Env.global_env :=
  {| Ast.Env.universes := univs; Ast.Env.declarations := decls; Ast.Env.retroknowledge := retro |}.

Definition direct_global_declaration : Ast.Env.global_declarations ->
    kername -> Ast.Env.global_decl -> partial (option Ast.Env.global_decl) :=
  let check_universes := on_udecl_dec univs in
  fun decls kn raw => if direct_freshb kn decls then
    if check_universes (raw_universes_decl raw) then
      let udecl := raw_universes_decl raw in
      let levels := direct_ext_levels univs udecl in
      let constraints := direct_ext_constraints univs udecl in
      let Σ := (direct_prefix decls, udecl) in
      match raw with
      | Ast.Env.ConstantDecl c =>
          let prepared := prepare_universes constraints in
          let valid_instance := direct_prepared_instanceb levels prepared in
          direct_bind (direct_constant_declaration decls (template_prepared_universes prepared)
            (direct_sortb sprop levels) valid_instance (guard Σ) c)
            (fun _ => p_ret (Some (Ast.Env.ConstantDecl (direct_constant_view decls valid_instance c))))
      | Ast.Env.InductiveDecl m =>
          direct_bind (check_ind Σ kn m) (fun checked => p_ret (Some (Ast.Env.InductiveDecl checked)))
      end
    else p_ret None
  else p_ret None.

Definition direct_global_declarations : Ast.Env.global_declarations ->
    partial (option Ast.Env.global_declarations) :=
  let check_declaration := direct_global_declaration in
  fix walk raws := match raws with
  | [] => p_ret (Some [])
  | (kn, raw) :: rest => direct_bind (walk rest) (fun decls =>
      direct_bind (check_declaration decls kn raw) (fun d => p_ret (Some ((kn, d) :: decls))))
  end.
End Algorithm.

(** The annotated argument of [direct_raw_ext] is used only in specifications. *)
Definition direct_raw_ext (Σ : global_env_ext) (decls : Ast.Env.global_declarations) : Ast.Env.global_env_ext :=
  (direct_prefix Σ.1.(universes) Σ.1.(retroknowledge) decls, Σ.2).

Definition direct_declarations_adaptation :=
  All2 (fun (a b : kername * Ast.Env.global_decl) =>
    (a.1 = b.1) * global_decl_adaptation template_adaptation a.2 b.2).

Definition direct_environment_adaptation (raw checked : Ast.Env.global_env) :=
  (raw.(Ast.Env.universes) = checked.(Ast.Env.universes)) *
  (raw.(Ast.Env.retroknowledge) = checked.(Ast.Env.retroknowledge)) *
  direct_declarations_adaptation raw.(Ast.Env.declarations) checked.(Ast.Env.declarations).

Lemma direct_constant_view_adaptation {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (Σ : global_env_ext) decls
    (wfΣ : wf Σ) (translated : trans_global_decls Σ.1.(declarations) = Some decls) raw :
  constant_adaptation template_adaptation raw
    (direct_constant_view decls (direct_instanceb (global_ext_levels Σ) Σ) raw).
Proof.
  pose proof (environment := completed_direct_environment_contract wfΣ decls translated).
  unfold constant_adaptation, direct_constant_view. cbn.
  split; [eapply direct_cast_view_adaptation; eauto using direct_instanceb_spec|].
  split.
  - destruct raw.(Ast.Env.cst_body); cbn [option_adaptation option_map]; [|exact tt].
    eapply direct_cast_view_adaptation; eauto using direct_instanceb_spec.
  - split; [reflexivity|split; reflexivity].
Qed.

Definition direct_inductive_correct {cf : checker_flags} {gc : GuardChecker} (check_ind : direct_inductive_worker) : Prop :=
  forall (Σ : global_env_ext) decls,
    wf Σ -> trans_global_decls Σ.1.(declarations) = Some decls ->
    forall kn raw, raw.(Ast.Env.ind_universes) = Σ.2 ->
    exists result, check_ind (direct_raw_ext Σ decls) kn raw ↦ result /\
      match result with
      | None => True
      | Some checked => ∥ ∑ m,
          on_inductive (lift_typing typing) Σ kn m *
          (trans_minductive_body kn m = Some checked) * (m.(ind_universes) = Σ.2) *
          mutual_inductive_adaptation template_adaptation raw checked ∥
      end.

Record direct_environment_resources {cf : checker_flags} {gc : GuardChecker}
    (guard : direct_environment_guard) (check_ind : direct_inductive_worker) : Prop := {
  direct_env_injectivity : forall (Σ : global_env_ext), wf Σ -> ∥ Property1 Σ ∥;
  direct_env_quot_retyping : forall (Σ : global_env_ext), wf Σ -> ∥ QuotReductRetyping Σ ∥;
  direct_env_normalization : forall (Σ : global_env_ext), wf Σ -> ∥ TypingCertificates.DeepNormalizationIn Σ ∥;
  direct_env_comparison : forall (Σ : global_env_ext), wf Σ -> ∥ DeclarativeComparisonInjectivity Σ ∥;
  direct_env_guard : forall (Σ : global_env_ext) decls, wf Σ ->
    trans_global_decls Σ.1.(declarations) = Some decls ->
    direct_recursive_guard_spec (Σ := Σ) (guard (direct_raw_ext Σ decls));
  direct_env_inductive : direct_inductive_correct check_ind
}.

Arguments direct_env_injectivity {cf gc guard check_ind} _.
Arguments direct_env_quot_retyping {cf gc guard check_ind} _.

Arguments direct_env_normalization {cf gc guard check_ind} _.

Arguments direct_env_comparison {cf gc guard check_ind} _.

Arguments direct_env_guard {cf gc guard check_ind} _.

Arguments direct_env_inductive {cf gc guard check_ind} _.

Lemma trans_global_declarations_cons kn d ds rd rds :
  trans_global_decl kn d = Some rd -> trans_global_decls ds = Some rds ->
  trans_global_decls ((kn, d) :: ds) = Some ((kn, rd) :: rds).
Proof.
  intros head tail. unfold trans_global_decls in *. cbn [map map_option_out fst snd].
  now rw head tail.
Qed.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (guard : direct_environment_guard) (check_ind : direct_inductive_worker)
  (resources : direct_environment_resources guard check_ind)
  (univs : ContextSet.t) (retro : Retroknowledge.t) (hunivs : on_global_univs univs).

Lemma direct_global_declaration_correct ds decls
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls) kn raw :
  exists result, direct_global_declaration use_sprop guard check_ind univs retro decls kn raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ d,
        on_global_decls_data (lift_typing typing) univs retro ds kn d *
        (trans_global_decl kn d = Some checked) *
        global_decl_adaptation template_adaptation raw checked ∥
    end.
Proof.
  unfold direct_global_declaration.
  destruct (direct_freshb kn decls) eqn:fresh.
  2: { exists None. split; [apply hasdef_ret|exact I]. }
  apply (direct_freshb_spec _ _ _ translated) in fresh.
  destruct (on_udecl_dec univs (raw_universes_decl raw)) as [udecl|bad].
  2: { exists None. split; [apply hasdef_ret|exact I]. }
  pose (Σ := (mk_global_env univs ds retro, raw_universes_decl raw) : global_env_ext).
  assert (wfΣ : wf Σ) by exact (hunivs, wfds).
  destruct (resources.(direct_env_injectivity) _ wfΣ) as [hInj].
  destruct (resources.(direct_env_quot_retyping) _ wfΣ) as [hQuot].
  destruct (resources.(direct_env_normalization) _ wfΣ) as [hNorm].
  destruct (resources.(direct_env_comparison) _ wfΣ) as [hComparison].
  pose proof (guarded := resources.(direct_env_guard) _ _ wfΣ translated).
  destruct raw as [rawc|rawm].
  - destruct (direct_constant_declaration_correct wfΣ hInj hNorm hComparison
      (completed_direct_environment_contract wfΣ decls translated)
      (completed_direct_conversion_contract wfΣ hInj hQuot hNorm hComparison decls translated)
      (direct_sortb use_sprop (global_ext_levels Σ)) (direct_instanceb (global_ext_levels Σ) Σ)
      (direct_sortb_spec Σ) (direct_instanceb_spec _ _) _ guarded rawc)
      as [[s|] [computed sound]].
    + eexists. split.
      * eapply direct_bind_some; [exact computed|apply hasdef_ret].
      * destruct sound as [[d [typed erased]]]. apply sq. exists (ConstantDecl d). split.
        2: { exact (direct_constant_view_adaptation Σ decls wfΣ translated rawc). }
        split.
        -- assert (equal : d.(cst_universes) = rawc.(Ast.Env.cst_universes)).
           { exact (f_equal Ast.Env.cst_universes erased). }
           refine {| kn_fresh := fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
           ++ cbn. now rw equal.
           ++ cbn. rw equal. exact typed.
        -- cbn. now rw erased.
    + exists None. split; [now apply direct_bind_none|exact I].
  - destruct (resources.(direct_env_inductive) Σ decls wfΣ translated kn rawm eq_refl)
      as [[checked|] [computed sound]].
    + exists (Some (Ast.Env.InductiveDecl checked)). split.
      * eapply direct_bind_some; [exact computed|apply hasdef_ret].
      * destruct sound as [[m [[[typed erased] equal] adapted]]].
        apply sq. exists (InductiveDecl m). split; [|exact adapted]. split.
        -- refine {| kn_fresh := fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
           ++ cbn. rw equal. exact udecl.
           ++ cbn. rw equal. exact typed.
        -- cbn. now rw erased.
    + exists None. split; [now apply direct_bind_none|exact I].
Qed.

Theorem direct_global_declarations_correct raws :
  exists result, direct_global_declarations use_sprop guard check_ind univs retro raws ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ ds,
        on_global_decls (lift_typing typing) univs retro ds * (trans_global_decls ds = Some checked) *
        direct_declarations_adaptation raws checked ∥
    end.
Proof.
  induction raws as [|[kn raw] rest ih].
  - exists (Some []). split; [apply hasdef_ret|]. apply sq. exists []. split; [split; [constructor|reflexivity]|constructor].
  - destruct ih as [[decls|] [computed sound]].
    2: { exists None. split; [now apply direct_bind_none|exact I]. }
    destruct sound as [[ds [[wfds translated] adapted_tail]]].
    destruct (direct_global_declaration_correct ds decls wfds translated kn raw)
      as [[checked|] [accepted sound]].
    + exists (Some ((kn, checked) :: decls)). split.
      * eapply direct_bind_some; [exact computed|].
        eapply direct_bind_some; [exact accepted|apply hasdef_ret].
      * destruct sound as [[d [[typed erased] adapted_head]]]. apply sq. exists ((kn, d) :: ds). split.
        2: { constructor; [split; [reflexivity|exact adapted_head]|exact adapted_tail]. }
        split.
        -- constructor; assumption.
        -- now apply trans_global_declarations_cons.
    + exists None. split; [|exact I]. eapply direct_bind_some; [exact computed|].
      now apply direct_bind_none.
Qed.
End Correctness.

Definition direct_global_environment sprop guard check_ind (raw : Ast.Env.global_env) :
    partial (option Ast.Env.global_env) :=
  if on_global_univs_dec raw.(Ast.Env.universes) then
    direct_bind (direct_global_declarations sprop guard check_ind raw.(Ast.Env.universes)
      raw.(Ast.Env.retroknowledge) raw.(Ast.Env.declarations))
      (fun ds => p_ret (Some (direct_prefix raw.(Ast.Env.universes) raw.(Ast.Env.retroknowledge) ds)))
  else p_ret None.

Theorem direct_global_environment_correct {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard check_ind
    (resources : direct_environment_resources guard check_ind) raw :
  exists result, direct_global_environment use_sprop guard check_ind raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ Σ, wf Σ * (trans_global_env Σ = Some checked) *
        direct_environment_adaptation raw checked ∥
    end.
Proof.
  unfold direct_global_environment.
  destruct (on_global_univs_dec raw.(Ast.Env.universes)) as [univs|invalid].
  2: { exists None. split; [apply hasdef_ret|exact I]. }
  destruct (direct_global_declarations_correct guard check_ind resources raw.(Ast.Env.universes) raw.(Ast.Env.retroknowledge) univs raw.(Ast.Env.declarations))
    as [[ds|] [computed sound]].
  - eexists. split; [eapply direct_bind_some; [exact computed|apply hasdef_ret]|].
    destruct sound as [[decls [[wfdecls translated] adapted]]]. apply sq.
    exists (mk_global_env raw.(Ast.Env.universes) decls raw.(Ast.Env.retroknowledge)). split.
    2: { split; [split; reflexivity|exact adapted]. }
    split.
    + exact (univs, wfdecls).
    + unfold trans_global_env. cbn [declarations universes retroknowledge]. now rw translated.
  - exists None. split; [now apply direct_bind_none|exact I].
Qed.

Inductive direct_environment_certificate {gc : GuardChecker} sprop guard check_ind : Prop :=
| certify_direct_environment {cf : checker_flags} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} :
    sprop = use_sprop -> direct_environment_resources guard check_ind ->
    direct_environment_certificate sprop guard check_ind.

Definition direct_global_environment_domain {gc : GuardChecker} sprop guard check_ind raw
    (certificate : direct_environment_certificate sprop guard check_ind) :
    defined (direct_global_environment sprop guard check_ind raw).
Proof.
  destruct certificate as [cf gcc -> resources].
  destruct (direct_global_environment_correct guard check_ind resources raw) as [r [[domain computed] sound]].
  exact domain.
Qed.

Definition check_template_direct_environment {gc : GuardChecker} sprop guard check_ind raw
    (certificate : direct_environment_certificate sprop guard check_ind) : option Ast.Env.global_env :=
  value (direct_global_environment sprop guard check_ind raw)
    (direct_global_environment_domain sprop guard check_ind raw certificate).

Theorem check_template_direct_environment_sound {gc : GuardChecker} sprop guard check_ind raw certificate checked :
  check_template_direct_environment sprop guard check_ind raw certificate = Some checked ->
  ∥ ∑ (cf : checker_flags) Σ, @wf cf gc Σ * (trans_global_env Σ = Some checked) *
    direct_environment_adaptation raw checked ∥.
Proof.
  intro accepted. pose proof (computed := proj2 (hasdef_equiv _ _ _) accepted).
  destruct certificate as [cf gcc -> resources].
  destruct (direct_global_environment_correct guard check_ind resources raw) as [result [actual sound]].
  pose proof (same := direct_hasdef_unique _ _ _ actual computed). subst result.
  destruct sound as [[Σ sound]]. apply sq. exists cf, Σ. exact sound.
Qed.

Definition direct_inductive_complete {cf : checker_flags} {gc : GuardChecker} (check_ind : direct_inductive_worker) : Prop :=
  forall (Σ : global_env_ext) decls,
    wf Σ -> trans_global_decls Σ.1.(declarations) = Some decls ->
    forall kn m raw, m.(ind_universes) = Σ.2 ->
    on_inductive (lift_typing typing) Σ kn m -> trans_minductive_body kn m = Some raw ->
    check_ind (direct_raw_ext Σ decls) kn raw ↦ Some raw.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (guard : direct_environment_guard) (check_ind : direct_inductive_worker)
  (resources : direct_environment_resources guard check_ind)
  (guard_complete : forall (Σ : global_env_ext) decls, wf Σ ->
    trans_global_decls Σ.1.(declarations) = Some decls ->
    direct_recursive_guard_complete (Σ := Σ) (guard (direct_raw_ext Σ decls)))
  (ind_complete : direct_inductive_complete check_ind)
  (univs : ContextSet.t) (retro : Retroknowledge.t) (hunivs : on_global_univs univs).

Lemma direct_global_constant_complete ds decls kn c (plain : quot_free_decl (ConstantDecl c))
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls)
    (typed : on_global_decls_data (lift_typing typing) univs retro ds kn (ConstantDecl c)) :
  direct_global_declaration use_sprop guard check_ind univs retro decls kn
    (Ast.Env.ConstantDecl (trans_constant_body c)) ↦ Some (Ast.Env.ConstantDecl (trans_constant_body c)).
Proof.
  destruct typed as [freshdata udecl udecl_valid typed].
  assert (fresh : direct_freshb kn decls = true).
  { apply (direct_freshb_spec _ _ _ translated). exact freshdata. }
  unfold direct_global_declaration. rw fresh.
  destruct (on_udecl_dec _ _) as [ok|bad]; [|exfalso; exact (bad udecl_valid)].
  pose (Σ := (mk_global_env univs ds retro, c.(cst_universes)) : global_env_ext).
  assert (wfΣ : wf Σ) by exact (hunivs, wfds).
  destruct (resources.(direct_env_injectivity) _ wfΣ) as [hInj].
  destruct (resources.(direct_env_quot_retyping) _ wfΣ) as [hQuot].
  destruct (resources.(direct_env_normalization) _ wfΣ) as [hNorm].
  destruct (resources.(direct_env_comparison) _ wfΣ) as [hComparison].
  pose (settings := {| direct_complete_model := completed_direct_check_model wfΣ hInj hQuot hNorm hComparison decls translated;
    direct_complete_sort := direct_sortb use_sprop (global_ext_levels Σ);
    direct_complete_instance := direct_instanceb (global_ext_levels Σ) Σ;
    direct_complete_sorts := direct_sortb_spec Σ;
    direct_complete_instances := direct_instanceb_spec _ _;
    direct_complete_guard := guard (direct_raw_ext Σ decls);
    direct_complete_guard_sound := resources.(direct_env_guard) _ _ wfΣ translated;
    direct_complete_guard_total := guard_complete _ _ wfΣ translated |}).
  destruct (direct_constant_declaration_complete settings c plain typed)
    as [view [s computed]].
  eapply direct_bind_some; [exact computed|].
  change (p_ret (Some (Ast.Env.ConstantDecl
    (direct_constant_view decls (direct_instanceb (global_ext_levels Σ) Σ) (trans_constant_body c)))) ↦
    Some (Ast.Env.ConstantDecl (trans_constant_body c))).
  rw view. apply hasdef_ret.
Qed.

Lemma direct_global_declaration_complete ds decls kn d raw (plain : quot_free_decl d)
    (wfds : on_global_decls (lift_typing typing) univs retro ds)
    (translated : trans_global_decls ds = Some decls)
    (typed : on_global_decls_data (lift_typing typing) univs retro ds kn d)
    (erased : trans_global_decl kn d = Some raw) :
  direct_global_declaration use_sprop guard check_ind univs retro decls kn raw ↦ Some raw.
Proof.
  destruct d as [c|m].
  - cbn in erased. injection erased as <-.
    exact (direct_global_constant_complete ds decls kn c plain wfds translated typed).
  - destruct typed as [freshdata udecl udecl_valid typed].
    assert (fresh : direct_freshb kn decls = true).
    { apply (direct_freshb_spec _ _ _ translated). exact freshdata. }
    cbn in erased. destruct (trans_minductive_body kn m) as [rm|] eqn:body; [|discriminate].
    injection erased as <-.
    assert (equal : rm.(Ast.Env.ind_universes) = m.(ind_universes)).
    { unfold trans_minductive_body in body. destruct (map_option_out _) as [bs|]; [|discriminate].
      injection body as <-. reflexivity. }
    unfold direct_global_declaration. rw fresh.
    cbn [raw_universes_decl]. rw equal.
    destruct (on_udecl_dec _ _) as [ok|bad]; [|exfalso; exact (bad udecl_valid)].
    eapply direct_bind_some; [|apply hasdef_ret].
    exact (ind_complete (mk_global_env univs ds retro, m.(ind_universes)) decls
      (hunivs, wfds) translated kn m rm eq_refl typed body).
Qed.

Theorem direct_global_declarations_complete ds decls
    (typed : on_global_decls (lift_typing typing) univs retro ds)
    (plain : quot_free ds)
    (translated : trans_global_decls ds = Some decls) :
  direct_global_declarations use_sprop guard check_ind univs retro decls ↦ Some decls.
Proof.
  induction typed as [|ds kn d wfds ih data] in decls, plain, translated |- *.
  - cbn in translated. injection translated as <-. apply hasdef_ret.
  - inversion plain as [|? ? head_plain tail_plain]; subst.
    change (trans_global_decls ((kn, d) :: ds) = Some decls) in translated.
    unfold trans_global_decls in translated. cbn [map map_option_out fst snd] in translated.
    destruct (trans_global_decl kn d) as [rd|] eqn:head; cbn [option_map] in translated; [|discriminate].
    destruct (map_option_out _) as [rds|] eqn:tail; [|discriminate].
    injection translated as <-. eapply direct_bind_some; [exact (ih _ tail_plain tail)|].
    eapply direct_bind_some; [|apply hasdef_ret].
    exact (direct_global_declaration_complete ds rds kn d rd head_plain wfds tail data head).
Qed.

(** Constant-only completeness needs no acceptance assumption on the
    inductive worker, so it also applies to [direct_reject_inductive]. *)
Theorem direct_constant_declarations_complete ds decls
    (typed : on_global_decls (lift_typing typing) univs retro ds)
    (constants : Forall (fun kd => match kd.2 with ConstantDecl _ => True | _ => False end) ds)
    (plain : quot_free ds)
    (translated : trans_global_decls ds = Some decls) :
  direct_global_declarations use_sprop guard check_ind univs retro decls ↦ Some decls.
Proof.
  induction typed as [|ds kn d wfds ih data] in decls, constants, plain, translated |- *.
  - cbn in translated. injection translated as <-. apply hasdef_ret.
  - inversion constants as [|? ? constant tail_constants]; subst.
    inversion plain as [|? ? head_plain tail_plain]; subst.
    destruct d as [c|m]; [|exact (False_rect _ constant)].
    change (trans_global_decls ((kn, ConstantDecl c) :: ds) = Some decls) in translated.
    unfold trans_global_decls in translated. cbn [map map_option_out fst snd trans_global_decl option_map] in translated.
    destruct (map_option_out _) as [rds|] eqn:tail; [|discriminate].
    injection translated as <-. eapply direct_bind_some; [exact (ih _ tail_constants tail_plain tail)|].
    eapply direct_bind_some; [|apply hasdef_ret].
    exact (direct_global_constant_complete ds rds kn c head_plain wfds tail data).
Qed.
End Completeness.

Section PublicCompleteness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (guard : direct_environment_guard) (check_ind : direct_inductive_worker)
  (resources : direct_environment_resources guard check_ind)
  (guard_complete : forall (Σ : global_env_ext) decls, wf Σ ->
    trans_global_decls Σ.1.(declarations) = Some decls ->
    direct_recursive_guard_complete (Σ := Σ) (guard (direct_raw_ext Σ decls)))
  (ind_complete : direct_inductive_complete check_ind).

Theorem direct_global_environment_complete Σ raw
    (typed : wf Σ) (plain : quot_free Σ.(declarations))
    (translated : trans_global_env Σ = Some raw) :
  direct_global_environment use_sprop guard check_ind raw ↦ Some raw.
Proof.
  unfold trans_global_env in translated.
  destruct (trans_global_decls Σ.(declarations)) as [decls|] eqn:ds; [|discriminate].
  injection translated as <-.
  unfold direct_global_environment. cbn [Ast.Env.universes Ast.Env.declarations Ast.Env.retroknowledge].
  destruct (on_global_univs_dec _) as [valid|invalid]; [|exfalso; exact (invalid typed.1)].
  eapply direct_bind_some; [|apply hasdef_ret].
  exact (direct_global_declarations_complete guard check_ind resources guard_complete ind_complete
    Σ.(universes) Σ.(retroknowledge) typed.1 Σ.(declarations) decls typed.2 plain ds).
Qed.

Theorem check_template_direct_environment_complete Σ raw certificate
    (typed : wf Σ) (plain : quot_free Σ.(declarations))
    (translated : trans_global_env Σ = Some raw) :
  check_template_direct_environment use_sprop guard check_ind raw certificate = Some raw.
Proof.
  exact (proj1 (hasdef_equiv _ _ _) (direct_global_environment_complete Σ raw typed plain translated)).
Qed.

Theorem direct_constant_environment_complete Σ raw
    (typed : wf Σ)
    (constants : Forall (fun kd => match kd.2 with ConstantDecl _ => True | _ => False end) Σ.(declarations))
    (plain : quot_free Σ.(declarations))
    (translated : trans_global_env Σ = Some raw) :
  direct_global_environment use_sprop guard check_ind raw ↦ Some raw.
Proof.
  unfold trans_global_env in translated.
  destruct (trans_global_decls Σ.(declarations)) as [decls|] eqn:ds; [|discriminate].
  injection translated as <-.
  unfold direct_global_environment. cbn [Ast.Env.universes Ast.Env.declarations Ast.Env.retroknowledge].
  destruct (on_global_univs_dec _) as [valid|invalid]; [|exfalso; exact (invalid typed.1)].
  eapply direct_bind_some; [|apply hasdef_ret].
  exact (direct_constant_declarations_complete guard check_ind resources guard_complete
    Σ.(universes) Σ.(retroknowledge) typed.1 Σ.(declarations) decls typed.2 constants plain ds).
Qed.

Theorem check_template_direct_constant_environment_complete Σ raw certificate
    (typed : wf Σ)
    (constants : Forall (fun kd => match kd.2 with ConstantDecl _ => True | _ => False end) Σ.(declarations))
    (plain : quot_free Σ.(declarations))
    (translated : trans_global_env Σ = Some raw) :
  check_template_direct_environment use_sprop guard check_ind raw certificate = Some raw.
Proof.
  exact (proj1 (hasdef_equiv _ _ _) (direct_constant_environment_complete Σ raw typed constants plain translated)).
Qed.
End PublicCompleteness.

(** A concrete, conservative worker for clients checking constant-only
    environments. It rejects every inductive block; it is not a replacement
    for the direct constructor and positivity checker. *)
Definition direct_reject_inductive : direct_inductive_worker := fun _ _ _ => p_ret None.

Lemma direct_reject_inductive_correct {cf : checker_flags} {gc : GuardChecker} :
  @direct_inductive_correct cf gc direct_reject_inductive.
Proof.
  intros Σ decls wfΣ translated kn raw universes.
  exists None. split; [apply hasdef_ret|exact I].
Qed.
