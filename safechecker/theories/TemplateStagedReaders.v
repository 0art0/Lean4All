(* Distributed under the terms of the MIT license. *)
(** Telescope reading over staged declarations. The computation traverses
    raw Template types; annotated telescopes and typing witnesses occur only
    in the proofs. In particular, pending inductives need no elimination
    permission to read their fully applied type. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICLiftSubst PCUICContextSubst PCUICAnnotatedSpine PCUICConversionBoundary
  PCUICAnnotatedCumulTyping PCUICUnivSubst.
From MetaRocq.PCUIC Require Import PCUICAlphaAdmissible PCUICCtxInst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalSound.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial
  TemplateConversionFoundations TemplateConversionSimulations TemplateConversionPartialProofs
  TemplateConversionVerdicts TemplateConversionTwoContexts PartialFixpointGraph TemplateStagedEnvironment TemplateStagedConversion.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Import TemplateConversionTranslation TemplateConversionInferenceSoundness
  TemplateConversionEnvironment TemplateConversionBlock TemplateConversionGlobalSoundness
  TemplateConversionTelescope TemplateConversionLocalModel
  TemplateConversionPartialGraph TemplateConversionPartialInference
  TemplateConversionPartialReduction TemplateConversionPartialPrefixes.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section LocalTelescope.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Context `{model : template_local_model declarations universes}.
Local Abbreviation exec := template_local_exec.

Lemma template_generic_apply_type_prefix Γ A B args C
    (nonempty : args <> [])
    (prefix : forall H, template_local_call (request_whnf Γ B) (Some H) ->
      template_local_call (request_whnf Γ A) (Some H))
    (continued : exec (TemplatePartial.p_apply_type TemplatePartial.call_whnf Γ B args) (Some C)) :
  exec (TemplatePartial.p_apply_type TemplatePartial.call_whnf Γ A args) (Some C).
Proof.
  destruct args as [|a args]; [contradiction|]. cbn [TemplatePartial.p_apply_type] in continued |- *.
  destruct (template_generic_bind_inv declarations universes _ _ _ continued)
    as [[failed impossible]|[H [read rest]]]; [discriminate impossible|].
  destruct H; try (apply template_local_ret_inv in rest; discriminate rest).
  eapply template_generic_bind.
  - apply template_generic_head, prefix.
    exact (template_generic_call_inv declarations universes (request_whnf Γ B) _ read).
  - exact rest.
Qed.

Lemma template_generic_apply_telescope tel : forall s T σ args C Γ,
  template_source_telescope tel s T σ args = Some C ->
  exec (TemplatePartial.p_apply_type TemplatePartial.call_whnf (trans_local Γ)
    (trans (subst0 σ (it_mkProd_or_LetIn (List.rev tel) s T))) (map trans args)) (Some (trans C)).
Proof.
  induction tel as [|[na [value|] A sa] tel ih]; intros s T σ args C Γ computed;
    destruct args as [|a args].
  all: try solve [cbn [template_source_telescope] in computed; injection computed as <-;
    template_local_constructor].
  - discriminate computed.
  - rw template_telescope_product_cons.
    cbn [mkProd_or_LetIn subst0 subst trans].
    eapply template_generic_apply_type_prefix; [discriminate| |].
    + intros H exposed. apply template_generic_whnf_let. exact exposed.
    + change (exec (TemplatePartial.p_apply_type TemplatePartial.call_whnf (trans_local Γ)
        (Ast.subst0 [trans (subst0 σ value)] (trans (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T))))
        (map trans (a :: args))) (Some (trans C))).
      rw -(trans_subst (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)) [subst0 σ value] 0).
      rw /subst1 -(subst_app_simpl [subst0 σ value] σ 0).
      exact (ih s T (subst0 σ value :: σ) (a :: args) C Γ computed).
  - rw template_telescope_product_cons.
    cbn [mkProd_or_LetIn subst0 subst trans map].
    eapply template_generic_apply_type_cons.
    + apply template_generic_whnf_leaf; exact I.
    + rw -(trans_subst (subst σ 1 (it_mkProd_or_LetIn (List.rev tel) s T)) [a] 0).
      rw /subst1 -(subst_app_simpl [a] σ 0).
      exact (ih s T (a :: σ) args C Γ computed).
Qed.

(** The typed telescope theorem has no search bound. Its annotated result is
    hidden in [Prop], and the actual reader executes directly on the erasure. *)
Lemma template_generic_typed_telescope {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) Γ tel s T args
    (arguments : ctx_inst (typing Σ) Γ args (List.rev tel))
    (sorted : typing Σ Γ (it_mkProd_or_LetIn tel s T) (tSort (it_sort_of_prod tel s))) :
  exists C,
    ∥ cumulSpec0 typing Σ Γ Conv C (subst0 (ctx_inst_sub arguments) T) (tSort s) ∥ /\
    exec (TemplatePartial.p_apply_type TemplatePartial.call_whnf (trans_local Γ)
      (trans (it_mkProd_or_LetIn tel s T)) (map trans args)) (Some (trans C)).
Proof.
  pose proof (made := ctx_inst_sub_spec arguments).
  destruct (template_source_telescope_total (List.rev tel) s T [] args _ made) as [C computed].
  exists C. split.
  - constructor. apply (template_source_telescope_conversion wfΣ (List.rev tel) s T [] args _ C Γ).
    + now rw subst_telescope_empty.
    + exact made.
    + exact computed.
    + now rw rev_involutive subst_empty.
  - pose proof (applied := template_generic_apply_telescope (List.rev tel) s T [] args C Γ computed).
    now rw rev_involutive subst_empty in applied.
Qed.
End LocalTelescope.

Section StagedReaders.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (ds : template_staged_declarations)
  (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds)
  (universes : template_universe_comparison).
Let declarations := staged_completed_view ds.
Local Instance staged_model : template_local_model declarations universes :=
  staged_split_local_model ds universes.
Let body := staged_split_step ds universes.

Lemma staged_declared_constant kn cb : declared_constant Σ kn cb ->
  template_lookup declarations kn = Some (Ast.Env.ConstantDecl (trans_constant_body cb)).
Proof.
  intro declared. unfold declarations. rw staged_completed_view_lookup.
  apply (staged_constant_translation _ _ _ _ translated).
  exact (declared_constant_to_gen (wfΣ := wfΣ) declared).
Qed.

(** Both directions of the constant translation, as the quotient lemmas of
    the Template step read them. *)
Lemma staged_constants_translated : template_constants_translated Σ declarations.
Proof.
  split; [exact staged_declared_constant|].
  intros c cb lookup. unfold declarations in lookup. rw staged_completed_view_lookup in lookup.
  pose proof (related := staged_lookup_translation _ _ c translated).
  unfold staged_completed_lookup in lookup.
  destruct (lookup_global _ c) as [d|] eqn:found; destruct (staged_lookup ds c) as [[raw|sig]|];
    try contradiction; try discriminate lookup.
  injection lookup as e. subst raw.
  destruct d as [d'|m].
  - exists d'. split; [apply declared_constant_from_gen; exact found|].
    inversion related; subst. match goal with H : trans_global_decl _ _ = Some _ |- _ =>
      cbn in H; now injection H end.
  - exfalso. inversion related; subst. match goal with H : trans_global_decl _ _ = Some _ |- _ =>
      cbn in H; destruct (trans_minductive_body c m); discriminate H end.
Qed.

Lemma staged_delta_prefix Γ kn cb value inst :
  declared_constant Σ kn cb -> cb.(cst_body) = Some value ->
  template_generic_prefix declarations universes (trans_local Γ)
    (trans (tConst kn inst)) (trans (subst_instance inst value)).
Proof.
  intros declared defined result execution. rw trans_subst_instance in execution.
  eapply template_generic_whnf_constant with (cb := trans_constant_body cb).
  - exact (staged_declared_constant _ _ declared).
  - unfold trans_constant_body. cbn. rw defined. reflexivity.
  - exact execution.
Qed.

Lemma staged_bare_constructor_reader Γ ind k inst md id cd
    (declared : declared_constructor Σ (ind,k) md id cd)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  graph body (split_local (request_infer Γ (Ast.tConstruct ind k inst)))
    (Some (trans (subst_instance inst cd.(cstr_type)))).
Proof.
  pose proof (source := declared_constructor_to_gen (wfΣ := wfΣ) declared).
  destruct (staged_constructor_translation _ _ _ _ _ _ _ translated
    (proj1 (proj1 source)) (proj2 (proj1 source)) (proj2 source)) as [rmd [block found]].
  unfold graph. cbn [body staged_split_step TemplateSplit.step TemplatePartial.step TemplatePartial.p_infer_step].
  rw staged_completed_view_constructor found. cbn [option_map fst snd].
  cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
  rw (template_constructor_type_restored ind inst md rmd cd block consistent).
  constructor.
Qed.

(** These witnesses are existential propositions: neither their annotated
    result nor the source typing derivation becomes part of the executable
    reader. *)
Definition staged_reader_complete Γ t : Prop :=
  exists T, ∥ typing Σ Γ t T ∥ /\
    graph body (split_local (request_infer (trans_local Γ) (trans t))) (Some (trans T)).

Theorem staged_inductive_reader_total Γ ind inst args A
    (typed : typing Σ Γ (tInd ind inst args) A) :
  staged_reader_complete Γ (tInd ind inst args).
Proof.
  destruct (inversion_tInd typed) as [md [id [context [declared [consistent instances]]]]].
  destruct (conv_boundary_ind_telescope (wfΣ := wfΣ) context declared consistent) as [telescopeWf sortWf].
  pose proof (bodySorted := type_Sort Σ (Γ ,,, ind_telescope md id inst)
    (subst_instance inst id.(ind_sort)) telescopeWf sortWf).
  pose proof (aritySorted := type_annotated_prod (wfΣ := wfΣ) bodySorted).
  destruct (template_generic_typed_telescope declarations universes (model := staged_model)
    wfΣ Γ _ _ _ args instances aritySorted) as [X [[types] applied]].
  change (cumulSpec0 typing Σ Γ Conv X (tSort (subst_instance inst id.(ind_sort)))
    (tSort (Sort.super (subst_instance inst id.(ind_sort))))) in types.
  assert (original : typing Σ Γ (tInd ind inst args) (tSort (subst_instance inst id.(ind_sort)))).
  { eapply template_source_head_typing; [exact wfΣ|exact typed|]. now econstructor. }
  exists X. split.
  - constructor. eapply type_Cumul; [exact original|exact (cumul_typing wfΣ _ Conv _ _ _ types).1|now apply cumul_Sym].
  - cbn [trans]. eapply (template_generic_infer_mkApps declarations universes (model := staged_model)).
    + apply staged_split_value_graph.
      exact (staged_split_inductive_reader Σ wfΣ ds translated universes _ _ _ _ _ declared).
    + rw (template_inductive_arity wfΣ declared). exact applied.
Qed.

Corollary staged_inductive_reader_value Γ ind inst args A
    (typed : typing Σ Γ (tInd ind inst args) A) :
  exists T, ∥ typing Σ Γ (tInd ind inst args) T ∥ /\
    staged_split_run ds universes
      (split_local (request_infer (trans_local Γ) (trans (tInd ind inst args)))) ↦ Some (trans T).
Proof.
  destruct (staged_inductive_reader_total _ _ _ _ _ typed) as [T [checked execution]].
  exists T. split; [exact checked|now apply staged_split_graph_value].
Qed.
Theorem staged_constructor_reader_total Γ ind k inst args A
    (typed : typing Σ Γ (tConstruct ind k inst args) A) :
  staged_reader_complete Γ (tConstruct ind k inst args).
Proof.
  destruct (inversion_tConstruct typed) as [md [id [cd [context [declared [consistent instances]]]]]].
  pose proof (bodySorted := conv_boundary_cstr_conclusion (wfΣ := wfΣ) context declared consistent).
  pose proof (aritySorted := type_annotated_prod (wfΣ := wfΣ) bodySorted).
  destruct (template_generic_typed_telescope declarations universes (model := staged_model)
    wfΣ Γ _ _ _ args instances aritySorted) as [X [[types] applied]].
  rw (cstr_concl_subst consistent (ctx_inst_context_subst instances)) in types.
  assert (original : typing Σ Γ (tConstruct ind k inst args) (cstr_node_type ind md cd inst args)).
  { eapply template_source_head_typing; [exact wfΣ|exact typed|]. now econstructor. }
  exists X. split.
  - constructor. eapply type_Cumul;
      [exact original|exact (cumul_typing wfΣ _ Conv _ _ _ types).1|now apply cumul_Sym].
  - cbn [trans]. eapply (template_generic_infer_mkApps declarations universes (model := staged_model)).
    + exact (staged_bare_constructor_reader _ _ _ _ _ _ _ declared consistent).
    + rw (template_constructor_arity wfΣ declared). exact applied.
Qed.

Corollary staged_constructor_reader_value Γ ind k inst args A
    (typed : typing Σ Γ (tConstruct ind k inst args) A) :
  exists T, ∥ typing Σ Γ (tConstruct ind k inst args) T ∥ /\
    staged_split_run ds universes
      (split_local (request_infer (trans_local Γ) (trans (tConstruct ind k inst args)))) ↦ Some (trans T).
Proof.
  destruct (staged_constructor_reader_total _ _ _ _ _ _ typed) as [T [checked execution]].
  exists T. split; [exact checked|now apply staged_split_graph_value].
Qed.
(** Functionality connects any successful execution to the typed result
    established above, without extracting an annotated witness. *)
Lemma staged_reader_result_sound Γ t raw :
  staged_reader_complete Γ t ->
  staged_split_run ds universes
    (split_local (request_infer (trans_local Γ) (trans t))) ↦ Some raw ->
  exists T, ∥ typing Σ Γ t T ∥ /\ trans T = raw.
Proof.
  intros [T [typed complete]] execution.
  pose proof (same := graph_functional body _ _ _ complete
    (staged_split_value_graph _ _ _ _ execution)).
  injection same as same. exists T. split; assumption.
Qed.
End StagedReaders.

(** Constructor checking uses this exact provisional environment: only the
    completed prefix needs an ordinary erasure. The new block is represented
    by signatures, with no manufactured elimination permissions. *)
Corollary arities_inductive_reader_value {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
    (Σ : global_env_ext) raw kn md
    (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some raw)
    (wfAr : wf (arities_env Σ kn md)) universes Γ ind inst args A
    (typed : typing (arities_env Σ kn md) Γ (tInd ind inst args) A) :
  exists T, ∥ typing (arities_env Σ kn md) Γ (tInd ind inst args) T ∥ /\
    staged_split_run (stage_arities raw kn (trans_mutual_signature md)) universes
      (split_local (request_infer (trans_local Γ) (trans (tInd ind inst args)))) ↦ Some (trans T).
Proof.
  exact (staged_inductive_reader_value wfAr _
    (stage_arities_translation Σ raw kn md translated) universes _ _ _ _ _ typed).
Qed.
