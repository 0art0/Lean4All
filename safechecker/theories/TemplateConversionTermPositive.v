(* Distributed under the terms of the MIT license. *)
(** Acceptance soundness for term comparison after weak-head evaluation. *)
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

From MetaRocq.SafeChecker Require Import PCUICConversionCongruence TemplateConversionBinders
 TemplateConversionReadiness TemplateConversionPositive TemplateConversionRecord.

From MetaRocq.SafeChecker Require Import TemplateConversionWorkerPositive TemplateConversionRecordPositive.

Lemma template_translated_npars kn md raw
 (translated : trans_minductive_body kn md = Some raw) : raw.(Ast.Env.ind_npars) = md.(ind_npars).
Proof.
 unfold trans_minductive_body in translated. destruct (map_option_out _) as [bodies|]; [|discriminate].
 injection translated as <-. reflexivity.
Qed.

Definition template_compare_observations declarations universes infer sort_of compare neutral Γ A t u : option bool :=
 let '(h,args) := AstUtils.decompose_app A in
 match h with
 | Ast.tInd ind inst =>
   match template_inductive declarations ind with
   | Some (md,id) => if template_eta_record id then
       template_compare_fields
         (template_record_field_operation infer sort_of compare Γ ind md.(Ast.Env.ind_npars) t u) 0 id.(Ast.Env.ind_projs)
     else template_compare_ready_heads universes sort_of compare neutral Γ t u
   | None => None end
 | Ast.tSort _ | Ast.tRel _ | Ast.tConst _ _ | Ast.tApp _ _ | Ast.tCase _ _ _ _ | Ast.tProj _ _
 | Ast.tFix _ _ =>
   template_compare_ready_heads universes sort_of compare neutral Γ t u
 | _ => None
 end.

Lemma template_compare_step_observations declarations universes head sort_of infer compare neutral
 Γ A s t u C t' u'
 (not_product : match C with Ast.tProd _ _ _ => False | _ => True end)
 (type_head : head Γ A = Some C) (left_head : head Γ t = Some t') (right_head : head Γ u = Some u') :
 template_compare_step declarations universes head sort_of infer compare neutral Γ A s t u =
 template_compare_observations declarations universes infer sort_of compare neutral Γ C t' u'.
Proof.
 unfold template_compare_step. rw type_head.
 destruct C; try contradiction; rw left_head right_head; reflexivity.
Qed.

Section ObservationsAcceptance.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).
Variable infer : Ast.Env.context -> Ast.term -> option Ast.term.
Variable sort_of : Ast.Env.context -> Ast.term -> option sort.
Variable compare : Ast.Env.context -> Ast.term -> sort -> Ast.term -> Ast.term -> option bool.
Variable neutral : Ast.Env.context -> Ast.term -> Ast.term -> option bool.
Hypothesis readers : forall Γ t A raw, typing Σ Γ t A ->
 infer (trans_local Γ) (trans t) = Some raw -> ∥ template_reader_origin Σ Γ t raw ∥.
Hypothesis sorts : forall Γ t A s, typing Σ Γ t A ->
 sort_of (trans_local Γ) (trans t) = Some s -> ∥ typing Σ Γ t (tSort s) ∥.
Hypothesis types : forall Γ A B sa sb,
 typing Σ Γ A (tSort sa) -> typing Σ Γ B (tSort sb) ->
 compare (trans_local Γ) (Ast.tSort sa) (Sort.super sa) (trans A) (trans B) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv A B (tSort sa) ∥.
Hypothesis terms : forall Γ A s t u,
 typing Σ Γ A (tSort s) -> typing Σ Γ t A -> typing Σ Γ u A ->
 compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Hypothesis neutrals : forall Γ t u A B,
 typing Σ Γ t A -> typing Σ Γ u B ->
 template_head_ready (trans t) -> template_head_ready (trans u) ->
 neutral (trans_local Γ) (trans t) (trans u) = Some true ->
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Theorem template_compare_observations_accepts {Γ C s t u}
 (sorted : typing Σ Γ C (tSort s)) (left : typing Σ Γ t C) (right : typing Σ Γ u C)
 (left_ready : template_head_ready (trans t)) (right_ready : template_head_ready (trans u))
 (computed : template_compare_observations declarations (template_constraint_universes Σ)
   infer sort_of compare neutral (trans_local Γ) (trans C) (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u C ∥.
Proof.
 unfold template_compare_observations in computed.
 destruct (AstUtils.decompose_app (trans C)) as [h args] eqn:decomposed.
 destruct h; try discriminate computed;
   try solve [exact (template_compare_ready_heads_accepts wfΣ hInj hNorm _ _ _ sorts types neutrals
     left right left_ready right_ready computed)].
 destruct (template_trans_inductive_inv wfΣ hInj sorted decomposed) as [source_args [shape erased]].
 subst C.
 destruct (inversion_tInd sorted) as [md [id [context [declared [instance walk]]]]].
 destruct (template_declared_inductive wfΣ translated declared) as [rawmd [rawid [[block body] lookup]]].
 rw lookup in computed.
 destruct (template_eta_record rawid) eqn:raw_record.
 - pose proof (record := eq_trans (eq_sym (template_translated_eta_record _ _ _ _ _ _ body)) raw_record).
   destruct (eta_record_inv record) as [cd [constructors [indices rest]]].
   assert (constructor : declared_constructor Σ (ind, 0) md id cd).
   { split; [exact declared|now rw constructors]. }
   rw (template_translated_projections _ _ _ _ _ _ body) template_compare_fields_map
     (template_translated_npars _ _ _ block) in computed.
   exact (template_record_loop_typed_accepts wfΣ constructor record left right
     infer sort_of compare readers sorts terms computed).
 - exact (template_compare_ready_heads_accepts wfΣ hInj hNorm _ _ _ sorts types neutrals
     left right left_ready right_ready computed).
Qed.


Variable head : Ast.Env.context -> Ast.term -> option Ast.term.
Hypothesis heads : forall Γ t A raw, typing Σ Γ t A ->
 head (trans_local Γ) (trans t) = Some raw -> ∥ template_head_origin Σ Γ t A raw ∥.
Hypothesis head_ready : forall Γ t raw, head Γ t = Some raw -> template_head_ready raw.

Theorem template_compare_step_nonproduct_accepts {Γ A C s t u parent_sort}
 (sorted : typing Σ Γ C (tSort s))
 (type_conversion : cumulSpec0 typing Σ Γ Conv A C (tSort s))
 (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (not_product : match trans C with Ast.tProd _ _ _ => False | _ => True end)
 (type_head : head (trans_local Γ) (trans A) = Some (trans C))
 (computed : template_compare_step declarations (template_constraint_universes Σ) head sort_of infer compare neutral
   (trans_local Γ) (trans A) parent_sort (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
 destruct (head (trans_local Γ) (trans t)) as [rawt|] eqn:readt.
 2:{ unfold template_compare_step in computed. rw type_head in computed.
     destruct (trans C); try contradiction; rw readt in computed; discriminate. }
 destruct (head (trans_local Γ) (trans u)) as [rawu|] eqn:readu.
 2:{ unfold template_compare_step in computed. rw type_head in computed.
     destruct (trans C); try contradiction; rw readt readu in computed; discriminate. }
 rw (template_compare_step_observations _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   not_product type_head readt readu) in computed.
 destruct (heads _ _ _ _ left readt) as [[t' [erasedt convertedt]]].
 destruct (heads _ _ _ _ right readu) as [[u' [erasedu convertedu]]].
 pose proof (typedt := (cumul_typing wfΣ _ Conv _ _ _ convertedt).2).
 pose proof (typedu := (cumul_typing wfΣ _ Conv _ _ _ convertedu).2).
 assert (left_at_C : typing Σ Γ t' C) by (eapply type_Cumul; eassumption).
 assert (right_at_C : typing Σ Γ u' C) by (eapply type_Cumul; eassumption).
 pose proof (readyt := head_ready _ _ _ readt). rw -erasedt in readyt.
 pose proof (readyu := head_ready _ _ _ readu). rw -erasedu in readyu.
 rw -erasedt -erasedu in computed.
 destruct (template_compare_observations_accepts sorted left_at_C right_at_C readyt readyu computed) as [compared].
 apply sq. eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) left)|exact convertedt|].
 eapply cumul_Trans; [exact (typing_closed_context (wfΣ := wfΣ) left)| |].
 - exact (conv_retarget (wfΣ := wfΣ) compared typedt).
 - eapply conv_retarget; [apply cumul_Sym; exact convertedu|exact typedu].
Qed.


Theorem template_compare_step_terms_accepts {Γ A s t u}
 (sorted : typing Σ Γ A (tSort s)) (left : typing Σ Γ t A) (right : typing Σ Γ u A)
 (computed : template_compare_step declarations (template_constraint_universes Σ) head sort_of infer compare neutral
   (trans_local Γ) (trans A) s (trans t) (trans u) = Some true) :
 ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.
Proof.
 destruct (head (trans_local Γ) (trans A)) as [rawC|] eqn:readA.
 2:{ unfold template_compare_step in computed. rw readA in computed. discriminate. }
 destruct (heads _ _ _ _ sorted readA) as [[C [erasedC convertedA]]].
 pose proof (typedC := (cumul_typing wfΣ _ Conv _ _ _ convertedA).2).
 rw -erasedC in readA.
 destruct (trans C) eqn:shape;
   try solve [eapply template_compare_step_nonproduct_accepts;
     [exact typedC|exact convertedA|exact left|exact right|rw shape; exact I|now rw shape|exact computed]].
 destruct (template_trans_product_inv _ _ _ _ shape) as [sa [sb [D [E [[source erasedD] erasedE]]]]].
 subst C.
 assert (left_at_product : typing Σ Γ t (tProd na sa sb D E)) by (eapply type_Cumul; eassumption).
 assert (right_at_product : typing Σ Γ u (tProd na sa sb D E)) by (eapply type_Cumul; eassumption).
 eapply (template_compare_step_eta_accepts wfΣ declarations (template_constraint_universes Σ)
   head sort_of infer compare neutral sorts terms left typedC left_at_product right_at_product);
   [|exact computed].
 rw shape. exact readA.
Qed.
End ObservationsAcceptance.
