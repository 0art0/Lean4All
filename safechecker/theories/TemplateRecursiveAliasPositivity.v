(* Distributed under the terms of the MIT license. *)
(** Positivity certificates for recovered recursive local aliases. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICSize PCUICLiftSubst PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate
  PCUICNormalComparisonInduction.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require Import PCUICSafeConversion TemplateBidirectional
  TemplateAnnotationSearch TemplateAnnotationCompleteness TemplateElaborationCompleteness
  TemplateGlobalApplicationCompleteness TemplateGlobalHeadCompleteness
  TemplateTypingCompleteness TemplateFixpointCompleteness TemplateMetadataCompleteness
  TemplateRecoveryPositivity TemplateRecoveryBinders.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Alias.
Context {cf : checker_flags} {Σ : global_env_ext}
  (settings : validation_settings Σ).
Local Abbreviation search := (infer_template (sq settings.(validation_environment))
  (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
  (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
  settings.(validation_conversion_budget) settings.(validation_head_fuel) settings.(validation_guard)).

Lemma inferred_reference_subject fuel Γ hw n result
    (found : search fuel Γ hw (Ast.tRel n) = Some result) :
  result.π1 = tRel n.
Proof.
  destruct fuel; [discriminate found|]. cbn [infer_template] in found.
  destruct (from_some_result _ _ _ found) as [d [lookup accepted]].
  destruct reduced_principal_type as [A typed].
  injection accepted as same. subst result. reflexivity.
Qed.

(** The reconstructed let substitutes the checked value. Checking retains
    the inferred subject, and recovery retains the body's reference. *)
Lemma recovered_alias_shape fuel Γ hw na rawvalue rawA result
    (found : search (S fuel) Γ hw
      (Ast.tLetIn na rawvalue rawA (Ast.tRel 0)) = Some result) :
  {value_result : inferred_term (Σ := Σ) Γ rawvalue &
    (search fuel Γ hw rawvalue = Some value_result) *
    {A : term & {s : sort & {B : term &
      result.π1 = tLetIn na s value_result.π1 A (tRel 0) B}}}}.
Proof.
  destruct (recovered_let_shape settings fuel Γ hw na rawvalue rawA (Ast.tRel 0) result found)
    as [value [value_found [A [s [hwbody [body [body_found [cache shape]]]]]]]].
  pose proof (body_same := inferred_reference_subject fuel
    (Γ ,, vdef na s value.π1 A) hwbody 0 body body_found).
  exists value. split; [exact value_found|]. exists A, s, cache. now rw shape body_same.
Qed.

Theorem recovered_constructor_alias_positive kn target i fuel Γ hw na rawvalue rawA result
    (values : forall inferred, search fuel Γ hw rawvalue = Some inferred ->
      positive_cstr kn target i Γ inferred.π1)
    (found : search (S fuel) Γ hw
      (Ast.tLetIn na rawvalue rawA (Ast.tRel 0)) = Some result) :
  positive_cstr kn target i Γ result.π1.
Proof.
  destruct (recovered_alias_shape fuel Γ hw na rawvalue rawA result found)
    as [value [value_found [A [s [B shape]]]]].
  rw shape. apply pos_let.
  change (positive_cstr kn target i Γ (lift0 0 value.π1)).
  rw lift0_p. exact (values value value_found).
Qed.

Theorem recovered_argument_alias_positive kn target fuel Γ hw na rawvalue rawA result
    (values : forall inferred, search fuel Γ hw rawvalue = Some inferred ->
      positive_cstr_arg kn target Γ inferred.π1)
    (found : search (S fuel) Γ hw
      (Ast.tLetIn na rawvalue rawA (Ast.tRel 0)) = Some result) :
  positive_cstr_arg kn target Γ result.π1.
Proof.
  destruct (recovered_alias_shape fuel Γ hw na rawvalue rawA result found)
    as [value [value_found [A [s [B shape]]]]].
  rw shape. apply pos_arg_let.
  change (positive_cstr_arg kn target Γ (lift0 0 value.π1)).
  rw lift0_p. exact (values value value_found).
Qed.
End Alias.

Section ArityAliases.
Context {cf : checker_flags} (Σ : global_env_ext) (kn : kername) (block : mutual_inductive_body)
  (prefix_wf : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
  (settings : validation_settings (arities_env Σ kn block)).
Local Abbreviation Ψ := (arities_env Σ kn block).
Local Abbreviation search := (infer_template (sq settings.(validation_environment))
  (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
  (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
  settings.(validation_conversion_budget) settings.(validation_head_fuel) settings.(validation_guard)).

(** A recursive alias is accepted with a uniform bound. Its value may contain
    the recursive block; no absence or annotation-agreement premise is imposed
    on that value. Argument absence is the kernel's constructor-conclusion rule. *)
Theorem constructor_alias_recovery_uniform Γ na s A cache T i target args
    declared_block declared_body
    (recursive_compatibility : annotation_recursive_compatibility (Σ := Ψ))
    (declared : declared_inductive Ψ (mkInd kn i) declared_block declared_body)
    (instance : consistent_instance_ext Ψ declared_block.(ind_universes)
      (abstract_ind_instance target))
    (arguments_typed : ctx_inst (typing Ψ) Γ args
      (List.rev (ind_telescope declared_block declared_body (abstract_ind_instance target))))
    (arguments_absent : All (no_block_occ kn Γ) args)
    (typed : typing Ψ Γ
      (tLetIn na s (tInd (mkInd kn i) (abstract_ind_instance target) args) A (tRel 0) cache) T) :
  eventually (fun fuel => forall Γ', ∥ conv_ctx Ψ Γ' Γ ∥ -> forall hw,
    {result : inferred_term (Σ := Ψ) Γ'
      (trans (tLetIn na s (tInd (mkInd kn i) (abstract_ind_instance target) args) A (tRel 0) cache)) &
      (search fuel Γ' hw
        (trans (tLetIn na s (tInd (mkInd kn i) (abstract_ind_instance target) args) A (tRel 0) cache)) =
        Some result) *
      (∥ cumulSpec0 typing Ψ Γ' Conv
        (tLetIn na s (tInd (mkInd kn i) (abstract_ind_instance target) args) A (tRel 0) cache)
        result.π1 T ∥ * positive_cstr kn target i Γ' result.π1)}).
Proof.
  destruct (constructor_conclusion_recovery_uniform Σ kn block prefix_wf fresh settings
    Γ i declared_block declared_body target args recursive_compatibility declared instance
    arguments_typed arguments_absent) as [value_bound values].
  destruct (typed_erasure_inference_complete settings recursive_compatibility typed)
    as [term_bound terms].
  exists (Nat.max term_bound (S value_bound)). intros fuel enough Γ' contexts hw.
  destruct fuel as [|fuel]; [lia|].
  destruct (terms (S fuel) ltac:(lia) Γ' contexts hw) as [result [found compared]].
  destruct (values fuel ltac:(lia) Γ' contexts hw) as [value [value_found [value_compared positive]]].
  exists result. split; [exact found|]. split; [exact compared|].
  eapply (recovered_constructor_alias_positive settings kn target i fuel Γ' hw na
    (trans (tInd (mkInd kn i) (abstract_ind_instance target) args)) (trans A) result).
  - intros other other_found. rw value_found in other_found.
    injection other_found as same. now subst other.
  - exact found.
Qed.
(** The same bound construction applies when the alias is a recursive
    constructor argument rather than the constructor's conclusion. *)
Theorem argument_alias_recovery_uniform Γ na s A cache T ind target body args
    declared_block declared_body
    (recursive_compatibility : annotation_recursive_compatibility (Σ := Ψ))
    (declared : declared_inductive Ψ ind declared_block declared_body)
    (instance : consistent_instance_ext Ψ declared_block.(ind_universes)
      (abstract_ind_instance target))
    (arguments_typed : ctx_inst (typing Ψ) Γ args
      (List.rev (ind_telescope declared_block declared_body (abstract_ind_instance target))))
    (member : mdecl_at_i kn target body ind)
    (count : #|args| = ind_realargs body)
    (arguments_absent : All (no_block_occ kn Γ) args)
    (typed : typing Ψ Γ
      (tLetIn na s (tInd ind (abstract_ind_instance target) args) A (tRel 0) cache) T) :
  eventually (fun fuel => forall Γ', ∥ conv_ctx Ψ Γ' Γ ∥ -> forall hw,
    {result : inferred_term (Σ := Ψ) Γ'
      (trans (tLetIn na s (tInd ind (abstract_ind_instance target) args) A (tRel 0) cache)) &
      (search fuel Γ' hw
        (trans (tLetIn na s (tInd ind (abstract_ind_instance target) args) A (tRel 0) cache)) =
        Some result) *
      (∥ cumulSpec0 typing Ψ Γ' Conv
        (tLetIn na s (tInd ind (abstract_ind_instance target) args) A (tRel 0) cache)
        result.π1 T ∥ * positive_cstr_arg kn target Γ' result.π1)}).
Proof.
  destruct (recursive_head_recovery_uniform Σ kn block prefix_wf fresh settings
    Γ ind declared_block declared_body target body args recursive_compatibility declared instance
    arguments_typed member count arguments_absent) as [value_bound values].
  destruct (typed_erasure_inference_complete settings recursive_compatibility typed)
    as [term_bound terms].
  exists (Nat.max term_bound (S value_bound)). intros fuel enough Γ' contexts hw.
  destruct fuel as [|fuel]; [lia|].
  destruct (terms (S fuel) ltac:(lia) Γ' contexts hw) as [result [found compared]].
  destruct (values fuel ltac:(lia) Γ' contexts hw) as [value [value_found [value_compared positive]]].
  exists result. split; [exact found|]. split; [exact compared|].
  eapply (recovered_argument_alias_positive settings kn target fuel Γ' hw na
    (trans (tInd ind (abstract_ind_instance target) args)) (trans A) result).
  - intros other other_found. rw value_found in other_found.
    injection other_found as same. now subst other.
  - exact found.
Qed.
End ArityAliases.
