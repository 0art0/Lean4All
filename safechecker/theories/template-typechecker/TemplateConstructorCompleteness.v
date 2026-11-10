(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require PCUICNormalComparisonInduction PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICTyping PCUICTelescopeWf PCUICCumulativitySpec PCUICContextSubst PCUICSubslet PCUICCtxInst PCUICUnivSubst PCUICWfUniverses PCUICWeakeningEnv PCUICUnivSubstitutionConv PCUICConversionBoundary.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp PCUICWeakeningTyp PCUICWeakeningEnvTyp.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require PCUICGuardAnnotationInterface TemplateAnnotationSearch TemplateCheckCompleteness TemplateTelescopeCompleteness.
From MetaRocq.PCUIC Require PCUICTelescopeType PCUICConstructorType.
From MetaRocq.SafeChecker Require TemplateIndCheck TemplateBlockReadback.
From MetaRocq.TemplatePCUIC Require TemplateEnvWalk.
From MetaRocq.PCUIC Require PCUICIndProjCheck.
From MetaRocq.SafeChecker Require TemplateConstructorReadback.
From MetaRocq.PCUIC Require PCUICAbstractUniverseIdentity.
From MetaRocq.SafeChecker Require PCUICArityContextTransport PCUICNestedPositivitySpec.
From MetaRocq.Template Require Ast.
From Stdlib Require ssreflect ssrbool Lia.

(** * TemplateConstructorCompleteness *)
(** Formation and certification of canonical constructor types. *)
Import PCUICNormalComparisonInduction.
Import PCUICNormalCertificate PCUICNormalInjectivity.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICTelescopeWf PCUICCumulativitySpec PCUICContextSubst PCUICSubslet.
Import PCUICContextConversionTyp PCUICWeakeningTyp.
Import PCUICToTemplate.
Import PCUICGuardAnnotationInterface TemplateAnnotationSearch TemplateCheckCompleteness TemplateTelescopeCompleteness PCUICTelescopeType PCUICConstructorType TemplateIndCheck TemplateBlockReadback.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
(** The declaration's sorted type supplies the full argument context,
    including local definitions. *)
Lemma source_constructor_context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    {kn m i body indices constructor universes}
    (w : wf (arities_env Σ kn m))
    (typed : on_constructor (lift_typing typing) Σ kn m i body indices constructor universes) :
  wf_local (arities_env Σ kn m) (m.(ind_params) ,,, constructor.(cstr_args)).
Proof.
  destruct typed.(on_ctype) as [unused [s [sorted conditions]]].
  rw typed.(cstr_eq) in sorted.
  destruct (it_mkProd_or_LetIn_body (wfΣ := w) _ _ _ _ _ sorted) as [T inner].
  rw app_context_nil_l in inner.
  exact (it_mkProd_or_LetIn_wf_local (wfΣ := w) _ _ _ _ _ inner).
Qed.

Lemma source_constructor_indices_typing {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext}
    {kn m i body indices constructor universes}
    (typed : on_constructor (lift_typing typing) Σ kn m i body indices constructor universes) :
  ctx_inst (typing (arities_env Σ kn m)) (m.(ind_params) ,,, constructor.(cstr_args))
    constructor.(cstr_indices) (List.rev (lift_context #|constructor.(cstr_args)| 0 indices)).
Proof.
  eapply ctx_inst_impl; [exact typed.(on_cindices)|].
  intros t A ht. exact (unlift_TermTyp ht).
Qed.

(** * TemplateConstructorCheckingCompleteness *)
Set Default Goal Selector "1".
(** Completeness of constructor checking in a matching arities environment. *)
Import PCUICNormalComparisonInduction.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICCtxInst PCUICUnivSubst PCUICWfUniverses PCUICWeakeningEnv PCUICUnivSubstitutionConv PCUICConversionBoundary PCUICTelescopeWf.
Import PCUICContextConversionTyp PCUICWeakeningEnvTyp.
Import PCUICGuardAnnotationInterface TemplateEnvWalk PCUICIndProjCheck TemplateAnnotationSearch TemplateIndCheck TemplateBlockReadback TemplateConstructorReadback TemplateTelescopeCompleteness TemplateCheckCompleteness PCUICTelescopeType PCUICAbstractUniverseIdentity PCUICArityContextTransport.
Import PCUICToTemplate.
Import PCUICNestedPositivitySpec.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Lemma source_arities_declared {Σ kn m i body} :
  nth_error m.(ind_bodies) i = Some body ->
  declared_inductive (arities_env Σ kn m) (mkInd kn i)
    (arities_decl m) (arities_body body).
Proof.
  intros found. split.
  - left. reflexivity.
  - cbn. rw nth_error_map found. reflexivity.
Qed.

(** This also applies to arities rebuilt by the checker: only their own
    context and universe validity are needed. *)
Lemma abstract_arities_metadata {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
    {kn m i body}
    (w : wf (arities_env Σ kn m))
    (found : nth_error m.(ind_bodies) i = Some body)
    (same_universes : Σ.2 = m.(ind_universes))
    (universes_valid : on_udecl_prop Σ.1 Σ.2)
    (arity : wf_local (arities_env Σ kn m) (m.(ind_params) ,,, body.(ind_indices)))
    (sort_valid : wf_sort (arities_env Σ kn m) body.(ind_sort)) :
  declared_inductive (arities_env Σ kn m) (mkInd kn i)
      (arities_decl m) (arities_body body) /\
  consistent_instance_ext (arities_env Σ kn m) m.(ind_universes)
      (abstract_ind_instance m) /\
  m.(ind_params)@[abstract_ind_instance m] = m.(ind_params) /\
  body.(ind_indices)@[abstract_ind_instance m] = body.(ind_indices) /\
  body.(ind_sort)@[abstract_ind_instance m] = body.(ind_sort).
Proof.
  assert (extended : wf_ext_wk (arities_env Σ kn m)).
  { split; [exact w|exact universes_valid]. }
  assert (instance_same : declaration_instance (arities_env Σ kn m) = abstract_ind_instance m).
  { unfold declaration_instance, abstract_ind_instance, arities_env. cbn.
    now rw same_universes. }
  split; [exact (source_arities_declared found)|].
  split.
  - rw -same_universes -instance_same. exact (abstract_instance_consistent _ extended).
  - split.
    + rw -instance_same. apply abstract_typed_context_identity => //.
      exact (All_local_env_app_inv arity).1.
    + split.
      * rw -instance_same. apply abstract_context_identity => //.
        pose proof (typed_universes := env_prop_wf_local wf_types _ w _ arity).
        move: typed_universes. rw /wf_ctx_universes /app_context forallb_app.
        now move/andP => [indices_valid params_valid].
      * rw -instance_same. exact (abstract_sort_identity _ _ extended sort_valid).
Qed.
