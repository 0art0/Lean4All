(* Distributed under the terms of the MIT license. *)
(** Fixed constant certificates and recovered constant prefixes. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
  PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require Import TemplateAnnotatedTypingCompleteness PCUICGuardAnnotationInterface
  TemplateBidirectional TemplateAnnotationSearch
  TemplateMetadataCompleteness TemplateEnvWalk TemplateEnvCheck TemplateIndCheck
  TemplateRecoveryStability TemplateArityStability TemplateConstantCompleteness
  TemplateFixpointCompleteness TemplateUnboundedChecker TemplateEnvUniverses.
From MetaRocq.Template Require Ast.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition recovery_constant_depth (raw : Ast.Env.constant_body) :=
  Nat.max (recovery_depth raw.(Ast.Env.cst_type))
    (match raw.(Ast.Env.cst_body) with Some b => recovery_depth b | None => 0 end).

Section Constant.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
  (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (hNorm : ∥ TypingCertificates.DeepNormalizationIn Σ ∥)
  (hComparison : ∥ DeclarativeComparisonInjectivity Σ ∥)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).
Local Definition normalize := principal_head_exposure wfΣ hInj hNorm hComparison.

Theorem check_constant_stable raw lower upper
    (low : recovery_constant_depth raw <= lower)
    (up : recovery_constant_depth raw <= upper) :
  check_constant wfΣ hInj hNorm hComparison guards lower raw =
  check_constant wfΣ hInj hNorm hComparison guards upper raw.
Proof.
  unfold recovery_constant_depth in low, up. unfold check_constant.
  unfold TemplateEnvCheck.normalize. fold normalize.
  rw (infer_template_stable wfΣ hInj hNorm hComparison normalize guards
    (recovery_depth raw.(Ast.Env.cst_type)) _ (Nat.le_refl _) lower upper
    ltac:(lia) ltac:(lia)).
  destruct (infer_template _ _ _ _ _ _ upper _ _ _) as [inferred|]; [|reflexivity].
  destruct expose_sort as [[A [s sorted]]|]; [|reflexivity].
  destruct Classes.eq_dec; [|reflexivity].
  destruct raw as [ty [body|] univs rel]; [|reflexivity].
  cbn [Ast.Env.cst_type Ast.Env.cst_body] in low, up |- *.
  rw (check_template_stable wfΣ hInj hNorm hComparison guards body lower upper
    ltac:(lia) ltac:(lia)). reflexivity.
Qed.

Theorem check_constant_eventually_fixed raw
    (P : checked_constant (Σ := Σ) raw -> Type)
    (complete : eventually (fun fuel =>
      {result : checked_constant (Σ := Σ) raw &
        (check_constant wfΣ hInj hNorm hComparison guards fuel raw = Some result) * P result})) :
  {result : checked_constant (Σ := Σ) raw &
    (forall fuel, recovery_constant_depth raw <= fuel ->
      check_constant wfΣ hInj hNorm hComparison guards fuel raw = Some result) * P result}.
Proof.
  destruct complete as [bound ready].
  destruct (ready (Nat.max bound (recovery_constant_depth raw)) ltac:(lia))
    as [result [found evidence]].
  exists result. split; [|exact evidence]. intros fuel enough.
  rw (check_constant_stable raw fuel (Nat.max bound (recovery_constant_depth raw))
    enough ltac:(lia)). exact found.
Qed.
End Constant.

Theorem check_constant_typed_fixed {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} {Σ : global_env_ext}
    (wfΣ : wf Σ) (hInj : Property1 Σ)
    (hNorm : TypingCertificates.DeepNormalizationIn Σ)
    (hComparison : DeclarativeComparisonInjectivity Σ)
    (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}) d
    (typed : on_constant_decl (lift_typing typing) Σ d) :
  {result : checked_constant (Σ := Σ) (PCUICToTemplate.trans_constant_body d) &
    (forall fuel, recovery_constant_depth (PCUICToTemplate.trans_constant_body d) <= fuel ->
      check_constant (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) guards fuel
        (PCUICToTemplate.trans_constant_body d) = Some result) *
    constant_semantic_agreement Σ d result.π1}.
Proof.
  apply check_constant_eventually_fixed.
  exact (check_constant_complete_with_agreement wfΣ hInj hNorm hComparison guards d typed).
Qed.

Definition constant_prefix (raws : Ast.Env.global_declarations) : Type :=
  All (fun entry => match entry.2 with
    | Ast.Env.ConstantDecl _ => True | Ast.Env.InductiveDecl _ => False end) raws.

Definition recovery_constant_prefix_depth (raws : Ast.Env.global_declarations) :=
  recovery_list_depth (fun entry => match entry.2 with
    | Ast.Env.ConstantDecl raw => recovery_constant_depth raw
    | Ast.Env.InductiveDecl _ => 0 end) raws.

Section Prefix.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect} (res : environment_resources cf)
  (ind_read : inductive_readback)
  (ind_read_universes : forall kn a b, ind_read kn a b ->
    b.(ind_universes) = a.(Ast.Env.ind_universes)).

Theorem check_constant_prefix_stable univs retro huniv raws
    (constants : constant_prefix raws) lower upper
    (low : recovery_constant_prefix_depth raws <= lower)
    (up : recovery_constant_prefix_depth raws <= upper)
    (lower_ind upper_ind : inductive_checker ind_read) :
  check_declarations template_adaptation ind_read ind_read_universes
    (template_constant_checker (resources_at_fuel res lower)) lower_ind
    univs retro huniv raws =
  check_declarations template_adaptation ind_read ind_read_universes
    (template_constant_checker (resources_at_fuel res upper)) upper_ind
    univs retro huniv raws.
Proof.
  induction constants as [|[kn raw] raws head constants ih]; [reflexivity|].
  destruct raw as [raw|raw]; [|contradiction].
  change (Nat.max (recovery_constant_depth raw) (recovery_constant_prefix_depth raws) <= lower) in low.
  change (Nat.max (recovery_constant_depth raw) (recovery_constant_prefix_depth raws) <= upper) in up.
  cbn [check_declarations]. rw (ih ltac:(lia) ltac:(lia)).
  destruct (check_declarations _ _ _ _ upper_ind _ _ _ raws) as [[decls [checked readback]]|];
    [|reflexivity].
  unfold check_declaration.
  destruct fresh_global_dec; [|reflexivity].
  destruct on_udecl_dec; [|reflexivity].
  unfold template_constant_checker.
  cbn [resources_at_fuel res_inj res_norm res_comparison_injectivity res_guard res_fuel].
  rw (check_constant_stable _ _ _ _ _ raw lower upper ltac:(lia) ltac:(lia)).
  reflexivity.
Qed.

Theorem check_constant_environment_stable raw
    (constants : constant_prefix raw.(Ast.Env.declarations)) lower upper
    (low : recovery_constant_prefix_depth raw.(Ast.Env.declarations) <= lower)
    (up : recovery_constant_prefix_depth raw.(Ast.Env.declarations) <= upper)
    (lower_ind upper_ind : inductive_checker ind_read) :
  check_template_env (resources_at_fuel res lower) ind_read_universes lower_ind raw =
  check_template_env (resources_at_fuel res upper) ind_read_universes upper_ind raw.
Proof.
  unfold check_template_env, check_global_env.
  destruct on_global_univs_dec; [|reflexivity].
  rw (check_constant_prefix_stable _ _ _ _ constants lower upper low up lower_ind upper_ind).
  reflexivity.
Qed.
End Prefix.

Theorem check_template_constant_environment_stable {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    (res : environment_resources cf) raw
    (constants : constant_prefix raw.(Ast.Env.declarations)) lower upper
    (low : recovery_constant_prefix_depth raw.(Ast.Env.declarations) <= lower)
    (up : recovery_constant_prefix_depth raw.(Ast.Env.declarations) <= upper) :
  check_template_environment_bounded (resources_at_fuel res lower) raw =
  check_template_environment_bounded (resources_at_fuel res upper) raw.
Proof.
  unfold check_template_environment_bounded.
  exact (check_constant_environment_stable res _ _ raw constants lower upper low up _ _).
Qed.

(** Any eventual completeness result for a constant-only environment can use
    one recovered environment and its complete dependent certificate. *)
Theorem check_template_constant_environment_eventually_fixed {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
    (res : environment_resources cf) raw
    (constants : constant_prefix raw.(Ast.Env.declarations))
    (P : checked_global_env template_adaptation block_readback raw -> Type)
    (complete : eventually (fun fuel =>
      {result : checked_global_env template_adaptation block_readback raw &
        (check_template_environment_bounded (resources_at_fuel res fuel) raw = Some result) *
        P result})) :
  {result : checked_global_env template_adaptation block_readback raw &
    (forall fuel, recovery_constant_prefix_depth raw.(Ast.Env.declarations) <= fuel ->
      check_template_environment_bounded (resources_at_fuel res fuel) raw = Some result) *
    P result}.
Proof.
  destruct complete as [bound ready].
  destruct (ready (Nat.max bound (recovery_constant_prefix_depth raw.(Ast.Env.declarations)))
    ltac:(lia)) as [result [found evidence]].
  exists result. split; [|exact evidence]. intros fuel enough.
  rw (check_template_constant_environment_stable res raw constants fuel
    (Nat.max bound (recovery_constant_prefix_depth raw.(Ast.Env.declarations)))
    enough ltac:(lia)). exact found.
Qed.
