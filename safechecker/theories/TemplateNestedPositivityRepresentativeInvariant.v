From MetaRocq.PCUIC Require Import PCUICNormalComparisonInduction.
(* Distributed under the terms of the MIT license. *)
(** A typed computational representative is preserved along annotated source
    descent and declared container openings. Context depth is preserved, while
    the restoration stack adjusts under binders and extends at openings.
    Representation preservation works in both Prop and SProp modes.
    Every state on a finite path has hereditary source accessibility in Prop
    mode. This does not make the opening relation well founded, or assert that
    arbitrary raw syntax has the required annotated opening witnesses. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivityRepresentativeDescent
 PCUICNestedPositivityRestorationAccessibility PCUICNestedPositivityRestorationStack
 PCUICNestedPositivitySourceAnnotations PCUICNestedPositivitySourceNormalization
 TemplateNestedPositivityNormalization TemplateNestedPositivityOpeningRestoration
 TemplateDirectKernelEnvironment PCUICPositivitySkeleton
 PCUICNestedPositivityTypeNormalization PCUICNestedPositivityTypeRestoration.
From Stdlib Require Import ssreflect ssrbool Relations.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section Invariant.
Context {cf:checker_flags}{gc:GuardChecker}{gcc:GuardCheckerCorrect} (Σ:global_env_ext).
Definition nested_represented_source (state:context * term):Prop :=
 ∥∑ entries Γ representative T,
 All(fun entry=>lookup_env Σ entry.(restoration_marker_head).(inductive_mind)=None)entries *
 (typing Σ Γ representative T *
  (lift_erasure(nested_restore_markers entries(snd state))representative *
   (#|Γ|=#|fst state|)))∥.

(** Annotated computational calls and declared constructor openings. This relation
    records the source of a raw opening; its reflexive-transitive closure only
    describes finite paths, and imposes no well-foundedness claim. *)
Inductive nested_representative_transition : (context * term)->(context * term)->Prop :=
| nrt_computation child parent : nested_source_descent Σ child parent ->
 nested_representative_transition child parent
| nrt_open Γ name c md body cd marker nrec u args output:
 declared_constructor Σ(mkInd name 0,c)md body cd ->
 lookup_env Σ marker.(inductive_mind)=None ->
 All(no_ind_occ marker.(inductive_mind))args ->
 abstract_nested_constructor Σ(mkInd name 0)marker(abstract_ind_instance md)nrec
   (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params))(nested_constructor_source name md body cd)output ->
 nested_representative_transition
   (Γ,nested_constructor_instance u(firstn md.(ind_npars)args)output)
   (Γ,tInd(mkInd name 0)u args).

Lemma nested_typed_source_represented Γ source T (typed:typing Σ Γ source T):
 nested_represented_source(Γ,source).
Proof.
 apply sq. exists [],Γ,source,T. split;[constructor|]. split;[exact typed|split;[apply lift_erasure_refl|reflexivity]].
Qed.
Context(wfΣ:wf Σ)(assumptions:direct_kernel_assumptions).
Theorem nested_represented_source_transition child parent
 (step:nested_representative_transition child parent):
 nested_represented_source parent -> nested_represented_source child.
Proof.
 destruct step as[ [Δ child] [Γ source] edge|Γ name c md body cd marker nrec u args output declared fresh marker_free abstraction];
 intros[[entries[represented_context[representative[T[older[typed[same depth]]]]]]]];
 cbn in same,depth.
 - destruct(kernel_injectivity assumptions Σ wfΣ)as[injectivity].
   destruct(kernel_comparison assumptions Σ wfΣ)as[comparison].
   destruct(kernel_normalization assumptions Σ wfΣ)as[normalization].
   destruct(nested_representative_source_descent wfΣ injectivity (comparison_neutral_injectivity comparison) normalization entries Γ source Δ child
     represented_context representative T edge older typed same depth)
    as[[entries'[Δ'[child'[U[names[child_typed[aligned count]]]]]]]].
   apply sq. exists entries',Δ',child',U. split;[exact names|]. split;[exact child_typed|now split].
 - destruct(nested_declared_opening_represented wfΣ assumptions entries name c md body cd
     marker nrec represented_context u args representative T output older fresh marker_free declared typed same abstraction)
    as[[field[U[well_typed aligned]]]].
   apply sq. exists(entries++[{|restoration_marker_head:=marker;restoration_owner_head:=mkInd name 0;
     restoration_omitted_parameters:=firstn nrec(firstn md.(ind_npars)args)|}]),represented_context,field,U.
   split;[apply All_app_inv;[exact older|constructor;[exact fresh|constructor]]|].
   split;[exact well_typed|]. split;[|exact depth].
   rw nested_restore_markers_app. exact aligned.
Qed.
Theorem nested_represented_source_path child parent
 (path:clos_refl_trans _ nested_representative_transition child parent):
 nested_represented_source parent -> nested_represented_source child.
Proof.
 induction path;intro represented.
 - eapply nested_represented_source_transition;eassumption.
 - exact represented.
 - apply IHpath1,IHpath2,represented.
Qed.
(** An opened field is a restored constructor type even when its parent is
    represented only by an existential typing judgment. *)
Theorem nested_represented_opening_type_accessible Γ name c md body cd marker nrec u args output
 (declared:declared_constructor Σ(mkInd name 0,c)md body cd)
 (fresh:lookup_env Σ marker.(inductive_mind)=None)
 (marker_free:All(no_ind_occ marker.(inductive_mind))args)
 (abstraction:abstract_nested_constructor Σ(mkInd name 0)marker(abstract_ind_instance md)nrec
   (firstn nrec(to_extended_list(smash_context [] md.(ind_params))))
   (smash_context [] md.(ind_params))(nested_constructor_source name md body cd)output)
 (represented:nested_represented_source(Γ,tInd(mkInd name 0)u args)):
 Acc(nested_type_descent Σ)(Γ,nested_constructor_instance u(firstn md.(ind_npars)args)output).
Proof.
 destruct represented as[[entries[base[representative[T[older[typed[same depth]]]]]]]].
 pose proof(nested_declared_opening_type_accessible wfΣ assumptions entries name c md body cd
   marker nrec base u args representative T output older fresh marker_free declared typed same abstraction)as normal.
 eapply nested_type_accessibility_erasure;[exact normal|apply lift_erasure_refl].
Qed.
Context(prop_mode:use_sprop=false).
Theorem nested_represented_source_accessible state
 (represented:nested_represented_source state):Acc(nested_source_descent Σ)state.
Proof.
 destruct state as[Γ source]. destruct represented as[[entries[represented_context[representative[T[older[typed[same depth]]]]]]]].
 destruct(kernel_injectivity assumptions Σ wfΣ)as[injectivity].
 destruct(kernel_normalization assumptions Σ wfΣ)as[normalization].
 destruct(kernel_comparison assumptions Σ wfΣ)as[comparison].
 apply(nested_restorations_accessibility wfΣ entries Γ source older).
 eapply nested_source_accessibility_erasure;[|exact same].
 exact(nested_typed_prop_source_accessible wfΣ injectivity (comparison_neutral_injectivity comparison) normalization comparison prop_mode _ _ _ typed).
Qed.
Corollary nested_represented_path_source_accessible child parent
 (path:clos_refl_trans _ nested_representative_transition child parent)
 (represented:nested_represented_source parent):Acc(nested_source_descent Σ)child.
Proof. apply nested_represented_source_accessible. eapply nested_represented_source_path;eassumption. Qed.
End Invariant.
