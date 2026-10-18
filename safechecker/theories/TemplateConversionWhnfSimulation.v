(* Distributed under the terms of the MIT license. *)
(** Kernel weak-head certificates for successful Template evaluation. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
  PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICAnnotatedTypingUnique
  PCUICAnnotatedSpine PCUICConversionBoundary PCUICAlphaAdmissible PCUICSubstitution
  PCUICCtxInst PCUICContextSubst PCUICTelescopeWf PCUICCases PCUICGlobalEnv
  PCUICWeakeningEnvTyp PCUICWfUniverses PCUICClosedTyp PCUICAnnotatedProjection.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalSound PCUICNormalComplete PCUICComputationalNormalSound PCUICAlphaCase.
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

From MetaRocq.SafeChecker Require Import TemplateConversionSimulation TemplateConversionComparison TemplateConversionCorrectness TemplateElaborationCompleteness.

From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal.
From MetaRocq.SafeChecker Require Import TemplateConversionOpaqueHeads.

Definition template_whnf_origin {cf : checker_flags} (Σ : global_env_ext) Γ t A raw : Type :=
 ∑ u, (trans u = raw) * (cumulSpec0 typing Σ Γ Conv t u A * PCUICDeepNormal.whnf Σ Γ u).

Section WhnfHeadSteps.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison) (n : nat).
Hypothesis heads : forall Γ t A s raw, typing Σ Γ t A -> typing Σ Γ A (tSort s) ->
 Sort.is_sprop s = false ->
 template_whnf declarations universes n (trans_local Γ) (trans t) = Some raw ->
 ∥ template_whnf_origin Σ Γ t A raw ∥.

Lemma template_whnf_origin_self {Γ t A raw}
 (typed : typing Σ Γ t A) (normal : PCUICDeepNormal.whnf Σ Γ t) (erased : trans t = raw) :
 ∥ template_whnf_origin Σ Γ t A raw ∥.
Proof. sq. exists t. exact (erased, (cumul_Refl typing Σ Γ Conv t A typed, normal)). Qed.

Lemma template_whnf_origin_simple_self {Γ t A raw}
 (typed : typing Σ Γ t A) (simple : template_simple_source_head t = true)
 (opaque : template_head_opaque_leaves declarations (trans_local Γ) (trans t)) (erased : trans t = raw) :
 ∥ template_whnf_origin Σ Γ t A raw ∥.
Proof.
 destruct (template_simple_source_whnf wfΣ translated typed simple opaque) as [normal].
 exact (template_whnf_origin_self typed normal erased).
Qed.

Lemma template_whnf_origin_continue {Γ t u A s raw}
 (typed : typing Σ Γ t A) (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false)
 (converted : cumulSpec0 typing Σ Γ Conv t u A)
 (read : template_whnf declarations universes n (trans_local Γ) (trans u) = Some raw) :
 ∥ template_whnf_origin Σ Γ t A raw ∥.
Proof.
 destruct (heads _ _ _ _ _ (cumul_typing wfΣ _ Conv _ _ _ converted).2 sorted nonproof read)
   as [[v [erased [next normal]]]].
 sq. exists v. split; [exact erased|]. split; [|exact normal].
 eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact converted|exact next].
Qed.

Theorem template_whnf_origin_simple_step {Γ t A s raw}
 (typed : typing Σ Γ t A) (sorted : typing Σ Γ A (tSort s)) (nonproof : Sort.is_sprop s = false)
 (simple : match t with tApp _ _ _ _ _ _ _ | tCase _ _ _ _ | tProj _ _ _ _ _ => False | _ => True end)
 (read : template_whnf declarations universes (S n) (trans_local Γ) (trans t) = Some raw) :
 ∥ template_whnf_origin Σ Γ t A raw ∥.
Proof.
 pose proof (supported := template_source_supported typed).
 destruct t as [i|ident|i es|sort|na sa sb X Y|na sa sb X Y b|
   na sa a X b Y|na sa sb X Y f a|kn inst|ind inst args|
   ind k inst args|ci p c brs|p inst pars sort c|ds k|ds k|prim]; try contradiction.
 - destruct (template_typed_rel_lookup typed) as [d selected].
   destruct d.(decl_body) as [body|] eqn:defined.
   + rw (template_whnf_trans_local_definition declarations universes n Γ i d body selected defined) in read.
     eapply template_whnf_origin_continue; [exact typed|exact sorted|exact nonproof| |exact read].
     eapply ComputationalSoundness.rel_step_comparison_sound; [exact wfΣ| |exact typed].
     now rw selected /= defined.
   + rw (template_whnf_trans_assumption declarations universes n Γ i d selected defined) in read.
     injection read as <-. eapply template_whnf_origin_self; [exact typed| |reflexivity].
     apply PCUICDeepNormal.dn_whnf_ne. apply PCUICDeepNormal.dn_whne_rel. now rw selected /= defined.
 - injection read as <-. eapply template_whnf_origin_simple_self; [exact typed|reflexivity|exact I|reflexivity].
 - injection read as <-. eapply template_whnf_origin_simple_self; [exact typed|reflexivity|exact I|reflexivity].
 - injection read as <-. eapply template_whnf_origin_simple_self; [exact typed|reflexivity|exact I|reflexivity].
 - rw template_whnf_trans_let in read.
   eapply template_whnf_origin_continue; [exact typed|exact sorted|exact nonproof| |exact read].
   exact (ComputationalSoundness.let_step_comparison_sound wfΣ typed).
 - destruct (inversion_tConst typed) as [cb [context [declared consistent]]].
   destruct cb.(cst_body) as [body|] eqn:defined.
   + rw (template_whnf_trans_constant wfΣ translated universes n Γ kn inst cb body declared defined) in read.
     eapply template_whnf_origin_continue; [exact typed|exact sorted|exact nonproof| |exact read].
     exact (ComputationalSoundness.constant_step_comparison_sound wfΣ declared defined typed).
   + rw (template_whnf_trans_axiom wfΣ translated universes n Γ kn inst cb declared defined) in read.
     injection read as <-. eapply template_whnf_origin_self; [exact typed| |reflexivity].
     apply PCUICDeepNormal.dn_whnf_ne. eapply PCUICDeepNormal.dn_whne_const; eassumption.
 - destruct n; destruct args; try discriminate read;
     injection read as <-; (eapply template_whnf_origin_simple_self; [exact typed|reflexivity|exact I|reflexivity]).
 - destruct n; destruct args; try discriminate read;
     injection read as <-; (eapply template_whnf_origin_simple_self; [exact typed|reflexivity|exact I|reflexivity]).
 - injection read as <-. eapply template_whnf_origin_simple_self; [exact typed|reflexivity|exact I|reflexivity].
 - injection read as <-. eapply template_whnf_origin_simple_self; [exact typed|reflexivity|exact I|reflexivity].
Qed.
End WhnfHeadSteps.
