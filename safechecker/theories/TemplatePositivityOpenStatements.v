(* Distributed under the terms of the MIT license. *)
(** * Open statements about positivity through annotation recovery

    Recovery rebuilds the let-bound values of a constructor telescope, and the
    recovered value replaces the source's when the telescope's positivity is
    transported. Positivity reduces, so this is a property of the two values,
    not only of their occurrences of the block
    ([PCUICRecursiveSubstitution.positive_value_replacement]). The general
    recovery statement below only permits substitutions generated from actual
    typed recovery calls; unrelated values with the same positivity
    observations do not suffice. This file exports the earlier statements, so
    every open statement about positivity is reachable from here. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICSigmaCalculus PCUICCumulativitySpec.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp.
From MetaRocq.SafeChecker Require Import PCUICSafeConversion TemplateAnnotationSearch
  TemplateMetadataCompleteness PCUICRecursiveSubstitution
  PCUICPositivityInstantiation.
From MetaRocq.SafeChecker Require Export PCUICPositivityOpenStatements.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** REDUCTION. A saturated inductive value may be replaced by the same
    inductive at other arguments, when neither list mentions the block. No
    positivity step looks inside an inductive node: it is never a redex and
    its arguments are never moved, so the two values reduce alike wherever
    they are substituted. Proving it needs a simulation in which the
    substituted node is opaque, rather than the skeleton simulation, since
    the arguments may differ in computational structure (recovery can
    eta-expand them). *)
Definition SaturatedValueReplacementStatement {cf : checker_flags} (Σ : global_env_ext) :=
  forall kn md i ind args args',
    forallb (no_ind_occ kn) args -> forallb (no_ind_occ kn) args' -> #|args| = #|args'| ->
    positive_value_replacement Σ kn md i
      (tInd ind (abstract_ind_instance md) args)
      (tInd ind (abstract_ind_instance md) args').

(** The pairs permitted when substituting a recovered let value. Each pair
    comes from successful recovery of a well-typed source under a converted
    context, with the conversion certificate supplied by completeness. *)
Inductive recovered_value_pair {cf : checker_flags} {Σ : global_env_ext}
    (settings : validation_settings Σ) : term -> term -> Type :=
| recovered_pair Γ Γ' T fuel hw b value :
    typing Σ Γ b T ->
    ∥ conv_ctx Σ Γ' Γ ∥ ->
    infer_template (sq settings.(validation_environment))
      (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
      (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
      settings.(validation_guard) fuel Γ' hw (trans b) = Some value ->
    ∥ cumulSpec0 typing Σ Γ' Conv b value.π1 T ∥ ->
    recovered_value_pair settings b value.π1.

(** REDUCTION. A constructor argument that is not a variable, a product, a
    let or an inductive node (an application, a constant, a match...) may be
    positive through reduction while it mentions the block, as
    [constType (I a) (I a)] does. Its certified recovered term, under a
    substitution built from actual recovered let values, is then positive too.
    The absence of the block and the impossibility of a constructor type of that shape are proved
    ([TemplateRecoveryInstantiation.recovered_nonspine_transport]); this is the
    remaining half. Like the value replacements, it holds when recovery keeps
    what the term reduces to, which the skeleton simulation does not cover. *)
Definition RecoveredNonspineArgumentStatement {cf : checker_flags}
    (Σ : global_env_ext) (settings : validation_settings Σ)
    (kn : kername) (md : mutual_inductive_body) (i : nat) :=
  forall t t' σ τ,
    positivity_spine t = false ->
    recovered_value_pair settings t t' ->
    positive_recovery_substitution Σ (recovered_value_pair settings) kn md i σ τ ->
    forall Δ Δ', closedn #|Δ'| (inst τ t') ->
    positive_cstr_arg Σ kn md Δ (inst σ t) ->
    positive_cstr_arg Σ kn md Δ' (inst τ t').
