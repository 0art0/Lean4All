(* Distributed under the terms of the MIT license. *)
(** Weak-head certificates for relevant Template case evaluation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution
  PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection PCUICEquality PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase
  PCUICDeepNormal PCUICComputationalNormalCertification.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateConversionContexts TemplateConversionInference TemplateConversionInferenceSoundness
  TemplateConversionTelescope TemplateConversionGlobalSoundness TemplateConversionEnvironment
  TemplateConversionCase TemplateConversionCaseTransport TemplateConversionProjection
  TemplateConversionSpine TemplateConversionSyntactic TemplateMetadataCompleteness
  TemplateConversionVariables TemplateConversionBlock TemplateConversionHeadReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionSingleton TemplateConversionComparison TemplateSyntaxEquality.


From MetaRocq.SafeChecker Require Import TemplateConversionWhnfSimulation TemplateConversionWhnfCaseShape
 TemplateConversionCaseSimulation.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormalDeterminism PCUICNormalComparisonInduction.
Module D := PCUICDeepNormal.

Section RelevantCase.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison) (n : nat).
Local Abbreviation head := (template_whnf declarations universes n).
Local Abbreviation infer := (template_infer declarations universes n).
Local Abbreviation sort_of := (template_sort declarations universes n).
Local Abbreviation compare := (template_compare_with n (template_compare_worker declarations universes n)).
Hypothesis strong_heads : forall Γ t A s raw, typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
 Sort.is_sprop s = false -> head (trans_local Γ) (trans t) = Some raw ->
 ∥ template_whnf_origin Σ Γ t A raw ∥.

Theorem template_relevant_case_whnf_origin_step {Γ ci p c brs T source_sort raw md id}
 (typed : typing Σ Γ (tCase ci p c brs) T)
 (sorted : typing Σ Γ T (tSort source_sort)) (nonproof : Sort.is_sprop source_sort = false)
 (declared : declared_inductive Σ ci.(ci_ind) md id) (relevant : id.(ind_relevance) = Relevant)
 (read : template_whnf declarations universes (S n) (trans_local Γ)
   (trans (tCase ci p c brs)) = Some raw) : ∥ template_whnf_origin Σ Γ (tCase ci p c brs) T raw ∥.
Proof.
 destruct (ComputationalSoundness.annotated_case_parts typed)
   as [ps [md' [id' [declared' [returned [scrutinee [side branches]]]]]]].
 destruct (declared_inductive_inj
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
   (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared')) as [-> ->].
 rw template_whnf_case_next in read. fold trans in read.
 pose proof (read_original := read).
 destruct (template_declared_inductive wfΣ translated declared)
   as [rawmd [rawid [[block body] lookup]]].
 unfold template_case_step in read.
 rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) relevant in read.
 destruct (head (trans_local Γ) (trans c)) as [rawc|] eqn:read_c; [|discriminate].
 assert (sortedI : typing Σ Γ (tInd ci.(ci_ind) p.(puinst) (p.(pparams) ++ p.(pindices)))
   (tSort id.(ind_sort)@[p.(puinst)])).
 { eapply type_Ind; [exact (typing_wf_local scrutinee)|exact declared| |]; destruct side; assumption. }
 assert (relevantI : Sort.is_sprop id.(ind_sort)@[p.(puinst)] = false).
 { pose proof (compat := ind_relevance_compat (on_declared_inductive (wfΣ := wfΣ) declared).2).
   rw relevant in compat. destruct id.(ind_sort); cbn in compat |- *; try contradiction; try discriminate; reflexivity. }
 destruct (strong_heads _ _ _ _ _ scrutinee sortedI relevantI read_c) as [[c' [erased [converted normal_c']]]].
 pose proof (scrutinee' := (cumul_typing wfΣ _ Conv _ _ _ converted).2).
 pose proof (congruence := ComputationalSoundness.case_scrutinee_comparison_sound wfΣ typed
   (fun A atA => conv_retarget (wfΣ := wfΣ) converted atA)).
 pose proof (typed' := (cumul_typing wfΣ _ Conv _ _ _ congruence).2).
 destruct (template_relevant_case_scrutinee_shape wfΣ hNorm hInj hComparison
   typed' sorted nonproof declared relevant normal_c') as [[neutral]|[[idx [u [values source]]]]].
 - assert (not_value : PCUICDeepNormalDeterminism.value_former c' = false).
   { eapply PCUICDeepNormalDeterminism.whne_not_value_former; exact neutral. }
   destruct (AstUtils.decompose_app rawc) as [h args] eqn:decomposed.
   destruct h; try discriminate read; try (injection read as <-; sq; exists (tCase ci p c' brs); split;
     [cbn [trans]; now rw erased|split; [exact congruence|apply D.dn_whnf_ne; eapply D.dn_whne_case; eassumption]]).
   assert (source_head : AstUtils.decompose_app (trans c') = (Ast.tConstruct ind idx u, args)) by (now rw erased).
   destruct (template_trans_constructor_inv wfΣ hInj scrutinee' source_head) as [fields [shape fields_erased]].
   subst c'. discriminate not_value.
 - subst c'. rw -erased in read.
   change (trans (tConstruct ci.(ci_ind) idx u values)) with (Ast.mkApps (Ast.tConstruct ci.(ci_ind) idx u) (map trans values)) in read.
   rw (AstUtils.decompose_app_mkApps (Ast.tConstruct _ _ _) _ eq_refl) ReflectEq.eqb_refl in read.
 destruct (universes.(template_instance_compare) u p.(puinst)) as [same|] eqn:instances; [|discriminate].
 destruct same; [|discriminate].
 rw nth_error_map in read.
 destruct (nth_error brs idx) as [br|] eqn:branch; [|discriminate].
 rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map in read.
 destruct (nth_error id.(ind_ctors) idx) as [cd|] eqn:constructor; [|discriminate].
 destruct branches as [size branches].
 pose proof (branch_shape := (All2i_nth_error branches constructor branch).1).
 assert (npars : md.(ind_npars) = ci.(ci_npar)) by (destruct side; assumption).
 pose proof (arity := template_constructor_case_arity wfΣ (conj declared constructor) npars branch_shape scrutinee').
 pose proof (parameters := template_case_parameters wfΣ declared side).
 assert (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst)) by (destruct side; assumption).
 rw (template_case_step_iota wfΣ translated universes head sort_of infer compare
   declared relevant constructor branch branch_shape consistent parameters arity instances
   ltac:(rw erased; exact read_c)) in read_original.
 pose proof (step := template_iota_reduction_sound wfΣ hInj declared relevant branch arity typed').
 assert (to_branch : cumulSpec0 typing Σ Γ Conv (tCase ci p c brs)
     (iota_red ci.(ci_npar) p values br) T).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact congruence|exact step]. }
 exact (template_whnf_origin_continue wfΣ universes n strong_heads typed sorted nonproof to_branch read_original).
Qed.
End RelevantCase.
