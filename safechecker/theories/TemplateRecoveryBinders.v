(* Distributed under the terms of the MIT license. *)
(** Composing positivity certificates through recovered products and lets. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICSize
  PCUICLiftSubst PCUICClosed PCUICTyping.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.SafeChecker Require Import TemplateBidirectional TemplateAnnotationSearch
  TemplateMetadataCompleteness TemplateGlobalApplicationCompleteness
  TemplateRecoveryOccurrence TemplateRecoverySubstitution.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateOccurrence.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Shapes.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}
  (settings : validation_settings Σ).
Local Abbreviation search := (infer_template (sq settings.(validation_environment))
  (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
  (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
 settings.(validation_guard)).

Lemma recovered_subject_closed Γ raw (result : inferred_term (Σ := Σ) Γ raw) :
  closedn #|Γ| result.π1.
Proof.
  pose proof (typed := map_squash fst result.π2.π2). destruct typed as [typed].
  exact (subject_closed (wfΣ := settings.(validation_environment)) typed).
Qed.

Lemma recovered_product_shape fuel Γ hw na rawA rawB result
    (found : search (S fuel) Γ hw (Ast.tProd na rawA rawB) = Some result) :
  {domain : inferred_term (Σ := Σ) Γ rawA &
    (search fuel Γ hw rawA = Some domain) *
    {A : term & {sA : sort &
    {hwB : ∥ wf_local Σ (Γ ,, vass na sA A) ∥ &
    {body : inferred_term (Σ := Σ) (Γ ,, vass na sA A) rawB &
      (search fuel (Γ ,, vass na sA A) hwB rawB = Some body) *
      ((A = domain.π1) * {sB : sort &
        result.π1 = tProd na sA sB A body.π1})}}}}}.
Proof.
  cbn [infer_template] in found.
  destruct (search fuel Γ hw rawA) as [domain|] eqn:domain_found; [|discriminate found].
  destruct (expose_sort (sq settings.(validation_environment))
    settings.(validation_normalizer) domain)
    as [[A [sA hpA]]|] eqn:domain_sorted; [|discriminate found].
  pose proof (sameA := expose_sort_retains_subject settings.(validation_environment) settings.(validation_normalizer)
 domain (existT _ A (existT _ sA hpA)) domain_sorted).
  destruct (Classes.eq_dec (relevance_of_sort sA) na.(binder_relevance)); [|discriminate found].
  match type of found with
  | context [search fuel ?extended ?extended_wf rawB] =>
    destruct (search fuel extended extended_wf rawB) as [body|] eqn:body_found;
      [exists domain; split; [reflexivity|]; exists A, sA, extended_wf, body|]
  end; [|discriminate found].
  destruct (expose_sort (sq settings.(validation_environment))
    settings.(validation_normalizer) body)
    as [[B [sB hpB]]|] eqn:body_sorted; [|discriminate found].
  pose proof (sameB := expose_sort_retains_subject settings.(validation_environment) settings.(validation_normalizer)
 body (existT _ B (existT _ sB hpB)) body_sorted).
  injection found as same. subst result. cbn in sameA, sameB |- *.
  split; [exact body_found|]. split; [exact sameA|]. exists sB. now rw sameB.
Qed.

Lemma recovered_let_shape fuel Γ hw na rawvalue rawA rawbody result
    (found : search (S fuel) Γ hw (Ast.tLetIn na rawvalue rawA rawbody) = Some result) :
  {value : inferred_term (Σ := Σ) Γ rawvalue &
    (search fuel Γ hw rawvalue = Some value) *
    {A : term & {s : sort &
    {hwbody : ∥ wf_local Σ (Γ ,, vdef na s value.π1 A) ∥ &
    {body : inferred_term (Σ := Σ) (Γ ,, vdef na s value.π1 A) rawbody &
      (search fuel (Γ ,, vdef na s value.π1 A) hwbody rawbody = Some body) *
      {cache : term & result.π1 = tLetIn na s value.π1 A body.π1 cache}}}}}}.
Proof.
  cbn [infer_template] in found.
  destruct (search fuel Γ hw rawA) as [inferredA|]; [|discriminate found].
  destruct (expose_sort (sq settings.(validation_environment))
    settings.(validation_normalizer) inferredA)
    as [[A [s hpA]]|]; [|discriminate found].
  destruct (Classes.eq_dec (relevance_of_sort s) na.(binder_relevance)); [|discriminate found].
  destruct (search fuel Γ hw rawvalue) as [value|] eqn:value_found; [|discriminate found].
  destruct (check_inferred (sq settings.(validation_environment)) (sq settings.(validation_injectivity))
    (sq settings.(validation_normalization)) (sq settings.(validation_comparison_injectivity))
    settings.(validation_normalizer)
    (map_squash fst hpA) value) as [[b hpb]|] eqn:value_checked; [|discriminate found].
  pose proof (retained := check_inferred_retains_subject settings.(validation_environment)
    settings.(validation_injectivity) settings.(validation_normalization)
    settings.(validation_comparison_injectivity) settings.(validation_normalizer)

    (map_squash fst hpA) value (existT _ b hpb) value_checked).
  cbn in retained. subst b.
  match type of found with
  | context [search fuel ?extended ?extended_wf rawbody] =>
    destruct (search fuel extended extended_wf rawbody) as [[body [B hpbody]]|] eqn:body_found;
      [exists value; split; [reflexivity|]; exists A, s, extended_wf,
        (existT _ body (existT _ B hpbody))|]
  end; [|discriminate found].
  destruct (computed_assigned_sort (sq settings.(validation_environment)) settings.(validation_normalizer)
 (map_squash fst hpbody)) as [[sB hB]|]; [|discriminate found].
  destruct (normalize_cache_products (sq settings.(validation_environment))
    (sq settings.(validation_injectivity)) settings.(validation_normalizer) (size B)
 _ B sB hB) as [cache cert].
  injection found as same. subst result. split; [exact body_found|]. exists cache. reflexivity.
Qed.
End Shapes.

Section Positivity.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext) (kn : kername) (block : mutual_inductive_body)
  (prefix_wf : wf Σ) (fresh : fresh_global kn Σ.1.(declarations))
  (settings : validation_settings (arities_env Σ kn block)).
Local Abbreviation Ψ := (arities_env Σ kn block).
Local Abbreviation search := (infer_template (sq settings.(validation_environment))
  (sq settings.(validation_injectivity)) (sq settings.(validation_normalization))
  (sq settings.(validation_comparison_injectivity)) settings.(validation_normalizer)
 settings.(validation_guard)).

End Positivity.
