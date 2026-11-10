(* Distributed under the terms of the MIT license. *)
(** The local requests of the one-context checker are the split checker's
    own (weak head normalisation, type and sort inference, with the singleton
    guard served by the split comparison), so their soundness is the split
    checker's totality read through the functionality of its graph. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICGuardSpecification.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionPartial TemplateConversionTwoContexts TemplateConversionSplitTotality.
From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.UntypedSafeChecker Require Import UntypedConversion UntypedConversionGraph
  UntypedConversionSoundness UntypedConversionStepSoundness UntypedCaseAssembly.
From Partial Require Import Util Partial PFix.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Import TemplateConversionSplitTotality.TemplateConversionTwoContextsTotal.
Set Default Goal Selector "!".

Section Local.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation split := (TemplateSplit.step declarations universes).

Theorem untyped_local_sound : untyped_local_obligations (Σ := Σ) (declarations := declarations).
Proof.
 constructor.
 - intros Γ' t' r derivation Γ t A s -> -> typed sorted relevant w computed. subst r.
   destruct (template_split_value_head_total wfΣ hInj hHeads hNorm hComparison translated Γ t A s typed sorted relevant)
     as [H [[converted _] total]].
   pose proof (same := graph_functional split _ _ _ derivation total). injection same as ->.
   exact (sq (H; (eq_refl, converted))).
 - intros Γ' t' r derivation Γ t A -> -> typed X computed. subst r.
   destruct (template_split_reader_total wfΣ hInj hHeads hNorm hComparison translated t Γ A typed)
     as [t0 [X0 [[[same typed0] raised] total]]].
   pose proof (agree := graph_functional split _ _ _ derivation total). injection agree as ->.
   exact (sq (t0; (X0; (same, (typed0, (eq_refl, raised)))))).
 - intros Γ' A' r derivation Γ A s0 -> -> sorted s computed. subst r.
   destruct (template_split_sort_total wfΣ hInj hHeads hNorm hComparison translated sorted)
     as [A1 [s1 [[[same sorted1] below] total]]].
   pose proof (agree := graph_functional split _ _ _ derivation total). injection agree as ->.
   exact (sq (A1; (same, (sorted1, below)))).
Qed.

(** The soundness theorem of the one-context checker, with no obligation left. *)
Theorem untyped_reference_checker_sound Γ t u :
 untyped_reference_conversion declarations universes (trans_local Γ) (trans t) (trans u) ↦ Some true ->
 untyped_convertible (Σ := Σ) Γ t u.
Proof.
 exact (untyped_sound_from_steps wfΣ hInj hHeads hNorm hComparison translated untyped_local_sound
   (untyped_case_sound wfΣ hInj hHeads hNorm hComparison translated) Γ t u).
Qed.
End Local.
