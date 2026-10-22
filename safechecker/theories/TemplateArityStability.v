(* Distributed under the terms of the MIT license. *)
(** A syntax bound fixes the complete certificate returned by arity recovery. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import TemplateAnnotationSearch TemplateEnvWalk TemplateEnvCheck
  TemplateIndCheck TemplateMetadataCompleteness TemplateRecoveryStability PCUICEqualityDec TemplateEnvUniverses.
From MetaRocq.Template Require Ast TemplateBasicAst.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition recovery_declaration_depth (d : TemplateBasicAst.context_decl Ast.term) :=
  Nat.max (recovery_depth d.(TemplateBasicAst.decl_type))
    (match d.(TemplateBasicAst.decl_body) with Some b => recovery_depth b | None => 0 end).
Definition recovery_context_depth := recovery_list_depth recovery_declaration_depth.
Definition recovery_arity_depth (raw : Ast.Env.mutual_inductive_body) :=
  Nat.max (recovery_context_depth raw.(Ast.Env.ind_params))
    (recovery_list_depth (fun body => recovery_context_depth body.(Ast.Env.ind_indices))
      raw.(Ast.Env.ind_bodies)).

Section Stability.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).
Local Definition normalize := principal_head_exposure wfΣ hInj hNorm hComparison.
Local Abbreviation search := (infer_template wfΣ hInj hNorm hComparison normalize guards).

Lemma check_template_stable raw lower upper
    (low : recovery_depth raw <= lower) (up : recovery_depth raw <= upper)
    Γ hw A s (sorted : ∥ typing Σ Γ A (tSort s) ∥) :
  check_template wfΣ hInj hNorm hComparison normalize guards lower hw raw sorted =
  check_template wfΣ hInj hNorm hComparison normalize guards upper hw raw sorted.
Proof.
  unfold check_template.
  rw (infer_template_stable wfΣ hInj hNorm hComparison normalize guards
    (recovery_depth raw) raw (Nat.le_refl _) lower upper low up Γ hw).
  reflexivity.
Qed.

Lemma check_context_rel_stable raw lower upper
    (low : recovery_context_depth raw <= lower) (up : recovery_context_depth raw <= upper)
    Γ hw :
  check_context_rel wfΣ hInj hNorm hComparison guards lower Γ hw raw =
  check_context_rel wfΣ hInj hNorm hComparison guards upper Γ hw raw.
Proof.
  induction raw as [|d raw ih]; [reflexivity|].
  change (Nat.max (recovery_declaration_depth d) (recovery_context_depth raw) <= lower) in low.
  change (Nat.max (recovery_declaration_depth d) (recovery_context_depth raw) <= upper) in up.
  cbn [check_context_rel]. rw (ih ltac:(lia) ltac:(lia)).
  destruct (check_context_rel _ _ _ _ _ upper Γ hw raw) as [[Δ cert]|]; [|reflexivity].
  unfold TemplateEnvCheck.normalize. fold normalize.
  unfold recovery_declaration_depth in low, up.
  rw (infer_template_stable wfΣ hInj hNorm hComparison normalize guards
    (recovery_depth d.(TemplateBasicAst.decl_type)) _ (Nat.le_refl _) lower upper
    ltac:(lia) ltac:(lia)).
  destruct (search upper _ _ d.(TemplateBasicAst.decl_type)) as [inferred|]; [|reflexivity].
  destruct expose_sort as [[A [s sorted]]|]; [|reflexivity].
  destruct Classes.eq_dec; [|reflexivity].
  destruct d as [name [b|] ty]; [|reflexivity].
  cbn [TemplateBasicAst.decl_type TemplateBasicAst.decl_body] in low, up.
  cbn [TemplateBasicAst.decl_body].
  rw (check_template_stable b lower upper ltac:(lia) ltac:(lia)). reflexivity.
Qed.

Lemma check_context_stable raw lower upper
    (low : recovery_context_depth raw <= lower) (up : recovery_context_depth raw <= upper) :
  check_context wfΣ hInj hNorm hComparison guards lower raw =
  check_context wfΣ hInj hNorm hComparison guards upper raw.
Proof. unfold check_context. rw (check_context_rel_stable raw lower upper low up). reflexivity. Qed.

Lemma check_body_shape_stable raw lower upper
    (low : recovery_context_depth raw.(Ast.Env.ind_indices) <= lower)
    (up : recovery_context_depth raw.(Ast.Env.ind_indices) <= upper) params hp :
  check_body_shape wfΣ hInj hNorm hComparison guards lower params hp raw =
  check_body_shape wfΣ hInj hNorm hComparison guards upper params hp raw.
Proof.
  unfold check_body_shape.
  rw (check_context_rel_stable _ lower upper low up). reflexivity.
Qed.

Theorem check_arities_stable kn raw lower upper
    (low : recovery_arity_depth raw <= lower) (up : recovery_arity_depth raw <= upper) :
  check_arities wfΣ hInj hNorm hComparison guards lower kn raw =
  check_arities wfΣ hInj hNorm hComparison guards upper kn raw.
Proof.
  unfold recovery_arity_depth in low, up.
  unfold check_arities.
  destruct Classes.eq_dec; [|reflexivity].
  destruct fresh_global_dec; [|reflexivity].
  destruct on_udecl_dec; [|reflexivity].
  rw (check_context_stable raw.(Ast.Env.ind_params) lower upper ltac:(lia) ltac:(lia)).
  destruct (check_context _ _ _ _ _ upper _) as [[params cert]|]; [|reflexivity].
  destruct Classes.eq_dec; [|reflexivity].
  destruct raw as [finite npars rawparams bodies univs variance].
  cbn [Ast.Env.ind_bodies] in low, up |- *.
  destruct bodies as [|body bodies]; [reflexivity|].
  destruct bodies; [|reflexivity].
  cbn [recovery_list_depth fold_right] in low, up.
  rw (check_body_shape_stable body lower upper ltac:(lia) ltac:(lia)). reflexivity.
Qed.

(** Eventual success can be represented by one certificate, including any
    additional evidence supplied by completeness, using certificate stability. *)
Theorem check_arities_eventually_fixed kn raw
    (P : checked_arities (Σ := Σ) kn raw -> Type)
    (complete : eventually (fun fuel =>
      {ar : checked_arities (Σ := Σ) kn raw &
        (check_arities wfΣ hInj hNorm hComparison guards fuel kn raw = Some ar) * P ar})) :
  {ar : checked_arities (Σ := Σ) kn raw &
    (forall fuel, recovery_arity_depth raw <= fuel ->
      check_arities wfΣ hInj hNorm hComparison guards fuel kn raw = Some ar) * P ar}.
Proof.
  destruct complete as [bound complete].
  destruct (complete (Nat.max bound (recovery_arity_depth raw)) ltac:(lia))
    as [ar [found evidence]].
  exists ar. split; [|exact evidence]. intros fuel enough.
  rw (check_arities_stable kn raw fuel
    (Nat.max bound (recovery_arity_depth raw)) enough ltac:(lia)).
  exact found.
Qed.
End Stability.
