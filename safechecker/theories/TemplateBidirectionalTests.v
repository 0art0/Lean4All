(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICDeepNormal
  PCUICNormalCertificate PCUICNormalInjectivity.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import PCUICSafeConversionView TemplateBidirectional.
Set Default Goal Selector "!".

Definition recovery_name := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition raw_identity := Ast.tLambda recovery_name (Ast.tSort Sort.type0) (Ast.tRel 0).
Definition recovered_identity := tLambda recovery_name (Sort.super Sort.type0) (Sort.super Sort.type0)
  (tSort Sort.type0) (tSort Sort.type0) (tRel 0).
Definition recovery_context := [vass recovery_name (Sort.super Sort.type0) (tSort Sort.type0)].

Section Recovery.
Context {cf : checker_flags} {Σ : global_env_ext}
  (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
  (normalize : normalization_function (Σ := Σ)) (budget : nat).
Context (h0 : wf_sort Σ Sort.type0).
Local Abbreviation deriv := (annotation_derivation wfΣ hInj hNorm hComparison normalize budget).

Definition recover_domain Γ :
  deriv (ej_sort Γ (Ast.tSort Sort.type0) (tSort Sort.type0) (Sort.super Sort.type0)).
Proof.
  eapply annotate_sort; [apply annotate_Sort; exact h0|apply dn_red_refl].
Defined.

(** Both missing sorts and the missing codomain are constructed. *)
Definition recover_identity Γ :
  deriv (ej_infer Γ raw_identity recovered_identity
    (tProd recovery_name (Sort.super Sort.type0) (Sort.super Sort.type0) (tSort Sort.type0) (tSort Sort.type0))).
Proof.
  apply annotate_Lambda.
  - exact (recover_domain Γ).
  - reflexivity.
  - apply annotate_Rel with (decl := vass recovery_name (Sort.super Sort.type0) (tSort Sort.type0)).
    reflexivity.
  - apply recover_domain.
Defined.

Example identity_recovery_is_typed Γ (hw : ∥ wf_local Σ Γ ∥) :
  ∥ typing Σ Γ recovered_identity
    (tProd recovery_name (Sort.super Sort.type0) (Sort.super Sort.type0) (tSort Sort.type0) (tSort Sort.type0)) ∥.
Proof. exact (annotation_recovery wfΣ hInj hNorm hComparison normalize budget (recover_identity Γ) hw). Qed.

Example identity_readback : trans recovered_identity = raw_identity.
Proof. reflexivity. Qed.

Context (hw : wf_local Σ recovery_context).
Definition recovery_domain_typing : typing Σ recovery_context (tSort Sort.type0) (tSort (Sort.super Sort.type0)).
Proof. now apply type_Sort. Defined.

Definition check_variable : deriv (ej_check recovery_context (Ast.tRel 0) (tRel 0) (tSort Sort.type0)).
Proof.
  eapply annotate_check with (hinferred := recovery_domain_typing)
    (hexpected := recovery_domain_typing).
  - apply annotate_Rel with (decl := vass recovery_name (Sort.super Sort.type0) (tSort Sort.type0)).
    reflexivity.
  - apply isconv_term_view_normalized_reflexive.
Defined.

Definition recover_cast kind :
  deriv (ej_infer recovery_context (Ast.tCast (Ast.tRel 0) kind (Ast.tSort Sort.type0))
    (tRel 0) (tSort Sort.type0)).
Proof. eapply annotate_Cast; [apply recover_domain|exact check_variable]. Defined.

Example checked_cast_removal_is_typed (kind : cast_kind) :
  ∥ typing Σ recovery_context (tRel 0) (tSort Sort.type0) ∥.
Proof. exact (annotation_recovery wfΣ hInj hNorm hComparison normalize budget (recover_cast kind) (sq hw)). Qed.

Example checked_cast_readback kind :
  template_adaptation (Ast.tCast (Ast.tRel 0) kind (Ast.tSort Sort.type0)) (Ast.tRel 0).
Proof. exact (annotation_readback wfΣ hInj hNorm hComparison normalize budget (recover_cast kind)). Qed.

Definition recover_application :
  deriv (ej_infer recovery_context (Ast.mkApps raw_identity [Ast.tRel 0])
    (tApp recovery_name (Sort.super Sort.type0) (Sort.super Sort.type0) (tSort Sort.type0) (tSort Sort.type0)
      recovered_identity (tRel 0)) (tSort Sort.type0)).
Proof.
  eapply annotate_App.
  - eapply annotate_product; [apply recover_identity|apply dn_red_refl].
  - exact check_variable.
Defined.

Example application_recovery_is_typed :
  ∥ typing Σ recovery_context
    (tApp recovery_name (Sort.super Sort.type0) (Sort.super Sort.type0) (tSort Sort.type0) (tSort Sort.type0)
      recovered_identity (tRel 0)) (tSort Sort.type0) ∥.
Proof. exact (annotation_recovery wfΣ hInj hNorm hComparison normalize budget recover_application (sq hw)). Qed.
(** A declared unary inductive is expanded into a lambda with a saturated
    head. The recursive checks below contain no typing certificate for it. *)
Definition recover_unary_inductive ind inst md id
    (hd : declared_inductive Σ ind md id)
    (hu : consistent_instance_ext Σ md.(ind_universes) inst)
    (htel : ind_telescope md id inst = recovery_context)
    (hsort : id.(ind_sort)@[inst] = Sort.type0) :
  deriv (ej_infer [] (Ast.tInd ind inst)
    (tLambda recovery_name (Sort.super Sort.type0) (Sort.super Sort.type0)
      (tSort Sort.type0) (tSort Sort.type0) (tInd ind inst [tRel 0]))
    (tProd recovery_name (Sort.super Sort.type0) (Sort.super Sort.type0)
      (tSort Sort.type0) (tSort Sort.type0))).
Proof.
  pose proof (annotate_Ind_eta wfΣ hInj hNorm hComparison normalize budget
    [] ind inst md id (Sort.super Sort.type0) hd hu) as h.
  cbn zeta in h. rewrite htel, hsort in h. apply h.
  - apply annotate_context_ass; [apply annotate_context_nil|apply recover_domain|reflexivity].
  - apply annotate_arguments_ass; [exact check_variable|apply annotate_arguments_nil].
  - apply recover_domain.
Defined.

Example unary_eta_recovery_is_typed ind inst md id
    (hd : declared_inductive Σ ind md id)
    (hu : consistent_instance_ext Σ md.(ind_universes) inst)
    (htel : ind_telescope md id inst = recovery_context)
    (hsort : id.(ind_sort)@[inst] = Sort.type0) :
  ∥ typing Σ []
    (tLambda recovery_name (Sort.super Sort.type0) (Sort.super Sort.type0)
      (tSort Sort.type0) (tSort Sort.type0) (tInd ind inst [tRel 0]))
    (tProd recovery_name (Sort.super Sort.type0) (Sort.super Sort.type0)
      (tSort Sort.type0) (tSort Sort.type0)) ∥.
Proof.
  apply (annotation_recovery wfΣ hInj hNorm hComparison normalize budget
    (recover_unary_inductive ind inst md id hd hu htel hsort)).
  apply sq. constructor.
Qed.
End Recovery.
