(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require utils.
From MetaRocq.PCUIC Require PCUICOnFreeVars PCUICAst PCUICAstUtils PCUICInduction PCUICSize PCUICLiftSubst PCUICClosed PCUICTyping PCUICAnnotatedSpine PCUICCtxInst PCUICConversionBoundary PCUICAnnotatedTypingBoundary PCUICCumulativitySpec PCUICWfUniverses.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.PCUIC.Conversion Require PCUICNormalInjectivity.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp PCUICClosedTyp.
From MetaRocq.SafeChecker Require TemplateBidirectional TemplateAnnotationSearch TemplateCheckCompleteness PCUICNestedPositivitySpec.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From Equations.Prop Require DepElim.
From Stdlib Require ssreflect ssrbool Lia.

(** * TemplateRecoveryVariables *)
(** Test free variables in Template syntax against a predicate. *)
Import utils.
Import PCUICOnFreeVars.

Fixpoint template_free_vars (P : nat -> bool) (t : Ast.term) : bool :=
  match t with
  | Ast.tRel n => P n
  | Ast.tVar _ | Ast.tSort _ | Ast.tConst _ _ | Ast.tInd _ _
  | Ast.tConstruct _ _ _ | Ast.tInt _ | Ast.tFloat _ | Ast.tString _ | Ast.tNat _ _ => true
  | Ast.tStr _ _ x => template_free_vars P x
  | Ast.tEvar _ args => forallb (template_free_vars P) args
  | Ast.tCast t _ A => template_free_vars P t && template_free_vars P A
  | Ast.tProd _ A B | Ast.tLambda _ A B =>
    template_free_vars P A && template_free_vars (shiftnP 1 P) B
  | Ast.tLetIn _ b A t => template_free_vars P b && template_free_vars P A
    && template_free_vars (shiftnP 1 P) t
  | Ast.tApp f args => template_free_vars P f && forallb (template_free_vars P) args
  | Ast.tProj _ c => template_free_vars P c
  | Ast.tCase _ p c brs => forallb (template_free_vars P) p.(Ast.pparams)
    && (match p.(Ast.pinvert) with
        | Some indices => forallb (template_free_vars P) indices
        | None => true
        end)
    && template_free_vars (shiftnP #|p.(Ast.pcontext)| P) p.(Ast.preturn)
    && template_free_vars P c
    && forallb (fun b => template_free_vars (shiftnP #|b.(Ast.bcontext)| P) b.(Ast.bbody)) brs
  | Ast.tFix defs _ | Ast.tCoFix defs _ =>
    forallb (fun d => template_free_vars P d.(TemplateBasicAst.dtype)
      && template_free_vars (shiftnP #|defs| P) d.(TemplateBasicAst.dbody)) defs
  | Ast.tArray _ arr def ty => forallb (template_free_vars P) arr
    && template_free_vars P def && template_free_vars P ty
  end.

(** * TemplateRecoverySkeleton *)
(** Structural facts about erased PCUIC terms used by direct checking. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICInduction PCUICSize PCUICLiftSubst PCUICClosed PCUICTyping PCUICAnnotatedSpine PCUICCtxInst PCUICConversionBoundary PCUICAnnotatedTypingBoundary PCUICCumulativitySpec PCUICWfUniverses.
Import PCUICNormalInjectivity.
Import PCUICContextConversionTyp PCUICClosedTyp.
Import TemplateBidirectional TemplateAnnotationSearch TemplateCheckCompleteness PCUICNestedPositivitySpec.
Import PCUICToTemplate.
Import DepElim.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition ordinary_template_head (raw : Ast.term) :=
  match raw with Ast.tInd _ _ | Ast.tConstruct _ _ _ => false | _ => true end.

Lemma typed_function_ordinary_head {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
    (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ) {Γ t T} (typed : Σ ⨾ Γ ⊢ t : T) :
  forall na sA sB A B, Σ ⨾ Γ ⊢ t : tProd na sA sB A B ->
    ordinary_template_head (application_head (trans t)).
Proof.
  depind typed; cbn [trans application_head ordinary_template_head];
    try (intros; reflexivity).
  - intros. rw application_head_mkApps. eapply IHtyped2; eauto.
  - intros. rw application_head_mkApps. cbn.
    exfalso. eapply (sort_assigned_not_product wfΣ hInj hNorm); [|eassumption].
    eapply type_Ind; eassumption.
  - intros. rw application_head_mkApps. cbn.
    exfalso. eapply (inductive_assigned_not_product wfΣ hInj hNorm); [|eassumption].
    eapply type_Construct; eassumption.
  - intros. destruct p as [tag [i|f|st|arr]]; reflexivity.
  - intros. eapply IHtyped1; eauto.
  - intros. exfalso. eapply (sort_assigned_not_product wfΣ hInj hNorm); [|eassumption].
    eapply type_Up; eassumption.
  - intros. eapply IHtyped1; eauto.
  - intros. eapply IHtyped1; eauto.
  - intros. eapply IHtyped1; eauto.
Qed.

Section Subjects.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (settings : validation_settings Σ).
Local Abbreviation hInj := settings.(validation_injectivity).

Context (infer : forall Γ, ∥ wf_local Σ Γ ∥ -> forall raw,
  option (inferred_term (Σ := Σ) Γ raw)).
End Subjects.

Section Recovery.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (settings : validation_settings Σ)
  (recursive_compatibility : annotation_recursive_compatibility (Σ := Σ)).
Local Abbreviation hInj := settings.(validation_injectivity).

End Recovery.
