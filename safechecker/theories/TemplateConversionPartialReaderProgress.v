(* Distributed under the terms of the MIT license. *)
(** Primitive inference graph rules. Projection inference uses the actual
    scrutinee instance and parameters rather than the stored annotations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCumulativitySpec
 PCUICAnnotatedTypingBoundary PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique
 PCUICConversionBoundary PCUICWfUniverses PCUICClosedTyp PCUICCases PCUICGlobalEnv
 PCUICInduction PCUICSize PCUICAnnotatedProjection PCUICAlphaAdmissible.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComplete PCUICComputationalNormalSound.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
 TemplateConversionContexts TemplateConversionInferenceSoundness TemplateConversionProjection
 TemplateConversionGlobalSoundness TemplateConversionCase TemplateConversionEnvironment
 TemplateConversionPartial TemplateConversionPartialGraph TemplateConversionPartialProgress
 TemplateConversionPartialInference TemplateConversionPartialSimulation PartialFixpointGraph.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

(** These forms read only syntax and declarations. In particular translated
    cases retain their indices and never infer the type of their scrutinee. *)
Definition template_partial_immediate_reader (t : Ast.term) : Prop :=
 match t with
 | Ast.tRel _ | Ast.tSort _ | Ast.tCast _ _ _ | Ast.tConst _ _ | Ast.tInd _ _
 | Ast.tConstruct _ _ _ | Ast.tFix _ _ | Ast.tCoFix _ _ => True
 | Ast.tCase _ p _ _ => exists indices, p.(Ast.pinvert) = Some indices
 | _ => False
 end.

Section Immediate.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplatePartial.step declarations universes.

Lemma template_partial_immediate_inference Γ t A fuel
 (immediate : template_partial_immediate_reader t)
 (computed : template_infer declarations universes fuel Γ t = Some A) :
 graph body (request_infer Γ t) (Some A).
Proof.
 destruct fuel as [|fuel]; [discriminate computed|].
 apply (orec_returns_graph body (request_infer Γ t)).
 change (orec_returns body
   (TemplatePartial.p_infer_step declarations TemplatePartial.call_whnf
     TemplatePartial.sort_of TemplatePartial.infer Γ t) (Some A)).
 destruct t; cbn [template_partial_immediate_reader] in immediate; try contradiction.
 all: try match type of immediate with ex _ => destruct immediate as [indices indices_ready] end.
 all: cbn [template_infer template_infer_step] in computed.
 all: cbn [TemplatePartial.p_infer_step TemplatePartial.action_bind
   TemplatePartial.lift_option orec_bind].
 all: try (rw indices_ready in computed |- *).
 all: repeat match type of computed with
   | context [match ?x with _ => _ end] => destruct x eqn:?; try discriminate computed
   end.
 all: try (rw computed; constructor).
 all: try (injection computed as <-); constructor.
Qed.
End Immediate.

Section Specifications.
Context {cf : checker_flags} (Σ : global_env_ext)
 (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison).
Let body := TemplatePartial.step declarations universes.

Definition template_partial_reader_complete Γ t : Type :=
 {X : term & typing Σ Γ t X *
   graph body (request_infer (trans_local Γ) (trans t)) (Some (trans X))}.
End Specifications.

Section SourceOperations.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Let body := TemplatePartial.step declarations universes.

Lemma template_partial_reader_immediate Γ t
 (immediate : template_partial_immediate_reader (trans t))
 (reader : template_reader_complete Σ declarations universes Γ t) :
 template_partial_reader_complete Σ declarations universes Γ t.
Proof.
 destruct reader as [X [typed [bound complete]]]. exists X. split; [exact typed|].
 exact (template_partial_immediate_inference declarations universes _ _ _ bound immediate
   (complete bound (Nat.le_refl bound))).
Qed.

Lemma template_partial_infer_projection Γ p u pars s c X md id cd pd v args
 (declared : declared_projection Σ p md id cd pd)
 (count : #|args| = md.(ind_npars))
 (read : graph body (request_infer (trans_local Γ) (trans c)) (Some (trans X)))
 (exposed : graph body (request_whnf (trans_local Γ) (trans X))
   (Some (trans (tInd p.(proj_ind) v args)))) :
 graph body (request_infer (trans_local Γ) (trans (tProj p u pars s c)))
   (Some (trans (subst0 (c :: List.rev args) pd.(proj_type)@[v]))).
Proof.
 apply (orec_returns_graph body (request_infer (trans_local Γ) (trans (tProj p u pars s c)))).
 change (orec_returns body
   (TemplatePartial.p_infer_step declarations TemplatePartial.call_whnf
     TemplatePartial.sort_of TemplatePartial.infer (trans_local Γ) (Ast.tProj p (trans c)))
   (Some (trans (subst0 (c :: List.rev args) pd.(proj_type)@[v])))).
 cbn [TemplatePartial.p_infer_step].
 eapply template_partial_bind; [apply template_partial_infer; exact read|].
 eapply template_partial_bind; [apply template_partial_head; exact exposed|].
 destruct (template_declared_inductive wfΣ translated (proj1 (proj1 declared)))
   as [rawmd [rawid [[block metadata] lookup]]].
 change (orec_returns body
   (let '(head,arguments) := AstUtils.decompose_app
      (Ast.mkApps (Ast.tInd p.(proj_ind) v) (map trans args)) in
    match head with
    | Ast.tInd ind inst => if eqb ind p.(proj_ind) then
        TemplatePartial.action_bind (TemplatePartial.lift_option (template_inductive declarations ind))
          (fun pair => let '(md,id) := pair in
          TemplatePartial.action_bind
            (TemplatePartial.lift_option (nth_error id.(Ast.Env.ind_projs) p.(proj_arg)))
            (fun pd => TemplatePartial.lift_option
              (Some (template_projection_type inst pd (trans c) (firstn p.(proj_npars) arguments)))))
      else TemplatePartial.lift_option None
    | _ => TemplatePartial.lift_option None end)
   (Some (trans (subst0 (c :: List.rev args) pd.(proj_type)@[v])))).
 rw (AstUtils.decompose_app_mkApps (Ast.tInd p.(proj_ind) v) _ eq_refl)
   ReflectEq.eqb_refl lookup.
 cbn [TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw (template_translated_projections _ _ _ _ _ _ metadata)
   nth_error_map (proj1 (proj2 declared)).
 cbn [option_map TemplatePartial.action_bind TemplatePartial.lift_option orec_bind].
 rw firstn_map -(proj2 (proj2 declared)) -count firstn_all.
 unfold template_projection_type. cbn [trans_projection_body Ast.Env.proj_type].
 rw -trans_subst_instance trans_subst /= map_rev. constructor.
Qed.
End SourceOperations.
