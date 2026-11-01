(* Distributed under the terms of the MIT license. *)
(** Completeness of constructor checking in a matching arities environment. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
  PCUICCtxInst PCUICUnivSubst PCUICWfUniverses PCUICWeakeningEnv PCUICUnivSubstitutionConv
  PCUICConversionBoundary PCUICTelescopeWf.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICWeakeningEnvTyp.
From MetaRocq.SafeChecker Require Import  PCUICGuardAnnotationInterface
  TemplateEnvWalk
  PCUICEqualityDec TemplateAnnotationSearch TemplateAnnotationCompleteness
  TemplateElaborationCompleteness
  TemplateIndCheck TemplateBlockReadback TemplateConstructorReadback
   TemplateConstructorCompleteness
  TemplateTelescopeCompleteness TemplateMetadataCompleteness TemplateFixpointCompleteness
   PCUICTelescopeType PCUICAbstractUniverseIdentity
   PCUICArityContextTransport.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import  PCUICPositivityAnnotations.
From MetaRocq.Template Require Ast.
From Stdlib Require Import ssreflect ssrbool Lia.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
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
Lemma abstract_arities_metadata {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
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
