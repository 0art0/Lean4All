From MetaRocq.PCUIC Require Import PCUICNormalComparisonInduction.
(* Distributed under the terms of the MIT license. *)
(** Raw non-opening calls preserve the represented-source invariant and terminate
    locally. The representative may be typed in a checked extension (including
    staged arities), while raw lookup and saturation use the completed prefix.
    This bridge consumes exact source erasure and saturation; it neither assumes
    typing of symbolic outputs nor proves repeated container opening finite. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversionFoundations TemplateConversionEnvironmentModel
 TemplateNestedPositivitySymbolicComputation TemplateNestedPositivityRepresentativeInvariant
 TemplateNestedPositivityNormalization TemplateNestedPositivityOpeningTermination
 PCUICNestedPositivitySourceAnnotations PCUICNestedPositivitySaturation
 PCUICNestedPositivityTypeNormalization
 TemplateDirectKernelEnvironment.
From Stdlib Require Import ssreflect ssrbool Relations.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Import TemplateConversionTranslation TemplateConversionEnvironment.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Definition nested_represented_request {cf:checker_flags}{gc:GuardChecker}
 (full:global_env_ext)(signature:nested_head_signature)q:Prop :=
 ∥∑ Γ source,(#|Γ|=nested_inspection_depth q) *
  ((trans source=nested_inspection_term q) *
   (nested_head_saturated signature source * nested_represented_source full(Γ,source)))∥.
Section Representation.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)
 {declarations:Ast.Env.global_declarations}
 (translated:trans_global_decls Σ.1.(PCUICEnvironment.declarations)=Some declarations)
 (signature:nested_head_signature)(models:nested_signature_models Σ signature)
 (full:global_env_ext)(wfFull:wf full)(extends_prefix:extends Σ.1 full.1)
 (assumptions:direct_kernel_assumptions).
Theorem nested_represented_computation_transition kn child parent
 (edge:nested_computation_descent declarations kn child parent):
 nested_represented_request full signature parent -> nested_represented_request full signature child.
Proof.
 intros[[Γ[source[depth[erased[saturated represented]]]]]].
 destruct(nested_computation_reflect wfΣ translated signature models kn child parent edge Γ source depth erased saturated)
   as[[Δ[t[count[reduced[valid matched]]]]]].
 apply sq. exists Δ,t. split;[exact count|]. split;[exact matched|]. split;[exact valid|].
 eapply nested_represented_source_path;[exact wfFull|exact assumptions| |exact represented].
 clear -reduced wfFull extends_prefix. induction reduced as[x y edge|x y z _ left _ right].
 - apply rt_step. apply nrt_computation. eapply nested_source_descent_extension;eassumption.
 - eapply rt_trans;eassumption.
Qed.
Theorem nested_represented_computation_path kn child parent
 (path:clos_refl_trans _ (nested_computation_descent declarations kn)child parent):
 nested_represented_request full signature parent -> nested_represented_request full signature child.
Proof.
 induction path;intro represented.
 - eapply nested_represented_computation_transition;eassumption.
 - exact represented.
 - apply IHpath1,IHpath2,represented.
Qed.
(** Sorted sources need only the type-inspection relation, so their local
    computation terminates under the existing contract in SProp mode too. *)
Theorem nested_typed_sorted_request_accessible Γ source s q kn
 (typed:typing full Γ source(tSort s))
 (depth:#|Γ|=nested_inspection_depth q)
 (erased:trans source=nested_inspection_term q)
 (saturated:nested_head_saturated signature source):
 Acc(nested_computation_descent declarations kn)q.
Proof.
 destruct(kernel_injectivity assumptions full wfFull)as[injectivity].
 destruct(kernel_comparison assumptions full wfFull)as[comparison].
 destruct(kernel_normalization assumptions full wfFull)as[normalization].
 eapply nested_symbolic_type_computation_accessible;
   [exact wfΣ|exact translated|exact models| |exact depth|exact erased|exact saturated].
 eapply nested_type_accessibility_prefix;[exact wfFull|exact extends_prefix|].
 exact(nested_sorted_type_accessible wfFull injectivity (comparison_neutral_injectivity comparison) normalization comparison _ _ _ typed).
Qed.
Context(prop_mode:use_sprop=false).
Theorem nested_represented_computation_accessible kn q
 (represented:nested_represented_request full signature q):
 Acc(nested_computation_descent declarations kn)q.
Proof.
 destruct represented as[[Γ[source[depth[erased[saturated represented]]]]]].
 eapply(nested_symbolic_computation_accessible wfΣ translated signature models Γ source);
 [|exact depth|exact erased|exact saturated].
 eapply nested_source_accessibility_prefix;[exact wfFull|exact extends_prefix|].
 eapply nested_represented_source_accessible;eassumption.
Qed.
Corollary nested_represented_annotated_path_computation kn Γ source root q
 (path:clos_refl_trans _ (nested_representative_transition full)(Γ,source)root)
 (represented:nested_represented_source full root)
 (depth:#|Γ|=nested_inspection_depth q)
 (erased:trans source=nested_inspection_term q)
 (saturated:nested_head_saturated signature source):
 Acc(nested_computation_descent declarations kn)q.
Proof.
 apply nested_represented_computation_accessible.
 apply sq. exists Γ,source. split;[exact depth|]. split;[exact erased|]. split;[exact saturated|].
 eapply nested_represented_source_path;eassumption.
Qed.
Lemma nested_typed_request_represented Γ source T q
 (typed:typing full Γ source T)
 (depth:#|Γ|=nested_inspection_depth q)
 (erased:trans source=nested_inspection_term q)
 (saturated:nested_head_saturated signature source):nested_represented_request full signature q.
Proof.
 apply sq. exists Γ,source. split;[exact depth|]. split;[exact erased|]. split;[exact saturated|].
 eapply nested_typed_source_represented;exact typed.
Qed.
End Representation.
