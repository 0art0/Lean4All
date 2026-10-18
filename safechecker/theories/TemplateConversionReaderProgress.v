(* Distributed under the terms of the MIT license. *)
(** * Eventual type inference from eventual type-head evaluation

    The exposed type is fixed before its fuel bound is chosen. Source-size
    induction handles all term constructors; reduction is needed only for
    types, through [type_heads]. This is a component of the termination
    argument, not an unconditional termination theorem for conversion. *)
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

From MetaRocq.PCUIC Require Import PCUICInduction PCUICSize.
Module C := TypingCertificates.

(** A fixed exposed type and a bound shared by all later evaluations. *)
Definition template_type_head_complete {cf : checker_flags} (Σ : global_env_ext)
 declarations universes Γ A s : Type :=
 ∑ H, (cumulSpec0 typing Σ Γ Conv A H (tSort s) * C.whnf Σ Γ H) *
   eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans A) = Some (trans H)).

Section HeadProgress.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).

Lemma template_type_head_sort {Γ s r} (typed : typing Σ Γ (tSort s) (tSort r)) :
 template_type_head_complete Σ declarations universes Γ (tSort s) r.
Proof.
 exists (tSort s). split.
 - exact (cumul_Refl typing Σ Γ Conv _ _ typed, C.dn_whnf_sort Σ Γ s).
 - exists 1. intros [|fuel] enough; [lia|reflexivity].
Qed.

Lemma template_type_head_product {Γ na sa sb A B r}
 (typed : typing Σ Γ (tProd na sa sb A B) (tSort r)) :
 template_type_head_complete Σ declarations universes Γ (tProd na sa sb A B) r.
Proof.
 exists (tProd na sa sb A B). split.
 - exact (cumul_Refl typing Σ Γ Conv _ _ typed, C.dn_whnf_prod Σ Γ na sa sb A B).
 - exists 1. intros [|fuel] enough; [lia|reflexivity].
Qed.

Lemma template_type_head_inductive {Γ ind u args r}
 (typed : typing Σ Γ (tInd ind u args) (tSort r)) :
 template_type_head_complete Σ declarations universes Γ (tInd ind u args) r.
Proof.
 exists (tInd ind u args). split.
 - exact (cumul_Refl typing Σ Γ Conv _ _ typed, C.dn_whnf_ind Σ Γ ind u args).
 - exists 2. intros [|[|fuel]] enough; try lia. apply template_whnf_inductive.
Qed.

(** Finite source head contractions transfer the bound of the exposed type.
    The returned head and its normalization certificate are preserved. *)
Lemma template_type_head_prefix {Γ A B r}
 (typed : typing Σ Γ A (tSort r)) (steps : template_head_contractions Σ Γ A B) :
 template_type_head_complete Σ declarations universes Γ B r ->
 template_type_head_complete Σ declarations universes Γ A r.
Proof.
 intros [H [[converted normal] exposed]]. exists H. split.
 - split; [|exact normal].
   eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)| |exact converted].
   exact (template_head_contractions_sound wfΣ hInj steps _ typed).
 - exact (template_head_contractions_eventually wfΣ translated universes steps _ exposed).
Qed.
End HeadProgress.

Section ReaderProgress.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
 (hNorm : C.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Hypothesis type_heads : forall Γ A s, typing Σ Γ A (tSort s) ->
 template_type_head_complete Σ declarations universes Γ A s.

Lemma template_reader_head_progress {Γ t A}
 (typed : typing Σ Γ t A)
 (reader : template_reader_complete Σ declarations universes Γ t) :
 ∑ X H sx, (typing Σ Γ t X * typing Σ Γ X (tSort sx) *
   cumulSpec0 typing Σ Γ Conv X H (tSort sx) * C.whnf Σ Γ H) *
   (eventually (fun fuel => template_infer declarations universes fuel (trans_local Γ) (trans t) = Some (trans X)) *
    eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans X) = Some (trans H))).
Proof.
 destruct reader as [X [inferred read]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sx sortedX].
 destruct (type_heads _ _ _ sortedX) as [H [[converted normal] exposed]].
 exists X, H, sx. exact ((((inferred, sortedX), converted), normal), (read, exposed)).
Qed.

Lemma template_reader_sort_progress {Γ A s}
 (typed : typing Σ Γ A (tSort s))
 (reader : template_reader_complete Σ declarations universes Γ A) :
 template_sort_complete Σ declarations universes Γ A.
Proof.
 destruct (template_reader_head_progress typed reader) as [X [H [sx [[[[inferred sortedX] converted] normal] [read exposed]]]]].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typed inferred
   (type_Sort Σ Γ s (typing_wf_local typed) (typing_wf_sort wfΣ typed))).
 pose proof (at_sx := conv_retarget (wfΣ := wfΣ) (cumul_Sym typing Σ Γ Conv _ _ _ types) sortedX).
 assert (sort_to_H : cumulSpec0 typing Σ Γ Conv (tSort s) H (tSort sx)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|now apply cumul_Sym|exact converted]. }
 destruct (PCUICNormalComplete.whnf_conv_sort wfΣ hInj normal sort_to_H) as [target [shape sorts]].
 subst H. exact (template_sort_complete_from_reader wfΣ declarations universes Γ A X target sx inferred converted read exposed).
Qed.

Lemma template_reader_product_progress {Γ f na sa sb A B}
 (typed : typing Σ Γ f (tProd na sa sb A B))
 (reader : template_reader_complete Σ declarations universes Γ f) :
 ∑ X na' sa' sb' A' B', typing Σ Γ f (tProd na' sa' sb' A' B') *
   (eventually (fun fuel => template_infer declarations universes fuel (trans_local Γ) (trans f) = Some (trans X)) *
    eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans X) =
      Some (trans (tProd na' sa' sb' A' B')))).
Proof.
 destruct (template_reader_head_progress typed reader) as [X [H [sx [[[[inferred sortedX] converted] normal] [read exposed]]]]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [sp sortedP].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typed inferred sortedP).
 pose proof (convertedP := conv_retarget (wfΣ := wfΣ) converted (cumul_typing wfΣ _ Conv _ _ _ types).2).
 assert (product_to_H : cumulSpec0 typing Σ Γ Conv (tProd na sa sb A B) H (tSort sp)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact types|exact convertedP]. }
 destruct (property1_product_left hInj Γ Conv na sa sb A B H sp sx sp
   (C.dn_whnf_prod Σ Γ na sa sb A B) normal sortedP (cumul_typing wfΣ _ Conv _ _ _ converted).2 product_to_H)
   as [na' [sa' [sb' [A' [B' [shape rest]]]]]]. subst H.
 exists X, na', sa', sb', A', B'. split; [|exact (read, exposed)].
 eapply type_Cumul; [exact inferred|exact (cumul_typing wfΣ _ Conv _ _ _ converted).2|exact converted].
Qed.

Lemma template_reader_inductive_progress {Γ c ind u args}
 (typed : typing Σ Γ c (tInd ind u args))
 (reader : template_reader_complete Σ declarations universes Γ c) :
 ∑ X u' args', typing Σ Γ c (tInd ind u' args') *
   (eventually (fun fuel => template_infer declarations universes fuel (trans_local Γ) (trans c) = Some (trans X)) *
    eventually (fun fuel => template_whnf declarations universes fuel (trans_local Γ) (trans X) = Some (trans (tInd ind u' args')))).
Proof.
 destruct (template_reader_head_progress typed reader) as [X [H [sx [[[[inferred sortedX] converted] normal] [read exposed]]]]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [si sortedI].
 pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ typed inferred sortedI).
 pose proof (convertedI := conv_retarget (wfΣ := wfΣ) converted (cumul_typing wfΣ _ Conv _ _ _ types).2).
 assert (ind_to_H : cumulSpec0 typing Σ Γ Conv (tInd ind u args) H (tSort si)).
 { eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) typed)|exact types|exact convertedI]. }
 destruct (property1_ind_left hInj Γ Conv ind u args H si sx si
   (C.dn_whnf_ind Σ Γ ind u args) normal sortedI (cumul_typing wfΣ _ Conv _ _ _ converted).2 ind_to_H)
   as [u' [args' [md [id [shape rest]]]]]. subst H.
 exists X, u', args'. split; [|exact (read, exposed)].
 eapply type_Cumul; [exact inferred|exact (cumul_typing wfΣ _ Conv _ _ _ converted).2|exact converted].
Qed.

Theorem template_reader_progress t : forall Γ T, typing Σ Γ t T ->
 template_reader_complete Σ declarations universes Γ t.
Proof.
 revert t. refine (well_founded_induction_type (well_founded_ltof term size) _ _).
 intros t ih Γ T typed.
 pose proof (supported := template_source_supported typed).
 destruct t as [i|ident|i es|s|na sa sb A B|na sa sb A B b|
   na sa a A b B|na sa sb A B f a|kn inst|ind inst args|
   ind k inst args|ci p c brs|p inst pars s c|ds k|ds k|prim]; try contradiction.
 - exact (template_rel_reader_complete wfΣ declarations universes typed).
 - exact (template_sort_reader_complete wfΣ declarations universes typed).
 - destruct (inversion_tProd typed) as [judge codomain].
   destruct judge as [_ [sx [domain [same relevance]]]]. cbn in same. subst sx.
   pose proof (readA := ih A ltac:(unfold ltof; cbn; lia) Γ _ domain).
   pose proof (readB := ih B ltac:(unfold ltof; cbn; lia) (Γ ,, vass na sa A) _ codomain).
   exact (template_product_reader_complete wfΣ hInj hNorm declarations universes domain relevance codomain
     (template_reader_sort_progress domain readA) (template_reader_sort_progress codomain readB)).
 - destruct (inversion_tLambda typed) as [judge [cached body]].
   destruct judge as [_ [sx [domain [same relevance]]]]. cbn in same. subst sx.
   exact (template_lambda_reader_complete wfΣ hInj hNorm declarations universes domain relevance cached body
     (ih b ltac:(unfold ltof; cbn; lia) (Γ ,, vass na sa A) _ body)).
 - destruct (inversion_tLetIn typed) as [sortB [judge [cached body]]].
   destruct judge as [value [sx [domain [same relevance]]]]. cbn in same. subst sx.
   exact (template_let_reader_complete wfΣ hInj hNorm declarations universes domain relevance value cached body
     (ih b ltac:(unfold ltof; cbn; lia) (Γ ,, vdef na sa a A) _ body)).
 - destruct (inversion_App_parts typed) as [domain [codomain [function argument]]].
   pose proof (read_f := ih f ltac:(unfold ltof; cbn; lia) Γ _ function).
   destruct (template_reader_product_progress function read_f) as [X [na' [sa' [sb' [A' [B' [new_function [read exposed]]]]]]]].
   exact (template_application_reader_complete wfΣ hInj declarations universes function argument new_function read exposed).
 - exact (template_constant_reader_complete wfΣ translated universes typed).
 - exact (template_inductive_reader_complete wfΣ translated universes typed).
 - exact (template_constructor_reader_complete wfΣ translated universes typed).
 - destruct (ComputationalSoundness.annotated_case_parts typed)
     as [ps [md [id [declared [returned [scrutinee [side branches]]]]]]].
   pose proof (read_c := ih c ltac:(unfold ltof; cbn; lia) Γ _ scrutinee).
   destruct (template_reader_inductive_progress scrutinee read_c) as [X [u [args [new_scrutinee [read exposed]]]]].
   exact (template_case_reader_complete_from_exposed_head wfΣ hInj hNorm translated universes
     typed declared new_scrutinee read exposed).
 - destruct (inversion_tProj typed) as [md [id [cd [pd [declared [cu [scrutinee rest]]]]]]].
   pose proof (read_c := ih c ltac:(unfold ltof; cbn; lia) Γ _ scrutinee).
   destruct (template_reader_inductive_progress scrutinee read_c) as [X [v [args [new_scrutinee [read exposed]]]]].
   exact (template_projection_reader_complete wfΣ translated universes hInj
     typed declared new_scrutinee read exposed).
 - exact (template_fix_reader_complete wfΣ declarations universes typed).
 - exact (template_cofix_reader_complete wfΣ declarations universes typed).
Qed.

Theorem template_sort_progress {Γ A s} (typed : typing Σ Γ A (tSort s)) :
 template_sort_complete Σ declarations universes Γ A.
Proof. exact (template_reader_sort_progress typed (template_reader_progress _ _ _ typed)). Qed.
(** The selected type and its sort are shared by every sufficiently large
    run. Fixpoint relevance inspection uses precisely these two readings. *)
Theorem template_reader_with_sort_progress {Γ t A} (typed : typing Σ Γ t A) :
 ∑ X s, (typing Σ Γ t X * typing Σ Γ X (tSort s)) *
   (eventually (fun fuel => template_infer declarations universes fuel (trans_local Γ)
      (trans t) = Some (trans X)) *
    eventually (fun fuel => template_sort declarations universes fuel (trans_local Γ)
      (trans X) = Some s)).
Proof.
 destruct (template_reader_progress t Γ A typed) as [X [inferred read]].
 destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [sx sortedX].
 destruct (template_sort_progress sortedX) as [s [sorted read_sort]].
 exists X, s. exact ((inferred, sorted), (read, read_sort)).
Qed.

Lemma template_assigned_sort_relevance {Γ t A X sa sx}
 (typed : typing Σ Γ t A) (inferred : typing Σ Γ t X)
 (sortedA : typing Σ Γ A (tSort sa)) (sortedX : typing Σ Γ X (tSort sx)) :
 Sort.is_sprop sa = Sort.is_sprop sx.
Proof.
 exact (PCUICNormalComplete.compare_sort_is_prop (Σ := Σ) Conv sa sx
   (PCUICNormalComplete.chain_sort_indices wfΣ hNorm hInj
     (typing_unique wfΣ Γ t A X typed inferred) sortedA sortedX)).
Qed.

End ReaderProgress.
