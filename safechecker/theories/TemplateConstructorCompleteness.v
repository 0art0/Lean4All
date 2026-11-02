(* Distributed under the terms of the MIT license. *)
(** Formation and certification of canonical constructor types. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICTelescopeWf
  PCUICCumulativitySpec PCUICContextSubst PCUICSubslet.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICWeakeningTyp.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import  PCUICGuardAnnotationInterface
  TemplateAnnotationSearch
  TemplateMetadataCompleteness TemplateFixpointCompleteness
  TemplateTelescopeCompleteness  PCUICTelescopeType
   PCUICConstructorType TemplateIndCheck TemplateBlockReadback.
From MetaRocq.Template Require Ast.
From Stdlib Require Import ssreflect ssrbool.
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
