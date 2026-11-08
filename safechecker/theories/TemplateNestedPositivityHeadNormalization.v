(* Distributed under the terms of the MIT license. *)
(** Selected head-reduction accessibility from the existing normalization
    certificates, for terms whose type is not in SProp. *)
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification PCUICWfUniverses PCUICAnnotatedTypingBoundary.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete.
From MetaRocq.SafeChecker Require Import PCUICPositivityTypedReduction TemplateNestedPositivityNormalization TemplateNestedPositivityUniform TemplateNestedPositivity TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateConversionSimulations.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Module C:=TypingCertificates.
Local Open Scope type_scope.
Import TemplateConversionEnvironment.
Set Default Goal Selector "!".
Section Normalization.
Context {cf:checker_flags} {gc:GuardChecker} {gcc:PCUICGuardSpecification.GuardCheckerCorrect}
 {Σ:global_env_ext}(wfΣ:wf Σ)(hInj:Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)(hNorm:C.DeepNormalizationIn Σ).

Lemma positivity_head_chain_accessible Γ : forall t u,
 C.whred Σ Γ t u -> C.whnf Σ Γ u -> forall T, typing Σ Γ t T ->
 Acc(fun next source=>∥ positivity_step Σ Γ source next ∥) t.
Proof.
 fix build 3. intros t u steps head T typed. unfold C.whred in steps. depelim steps.
 - constructor. intros next [step]. exfalso.
   exact(PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj head
     (positivity_step_certified wfΣ hInj hHeads hNorm _ _ _ step _ typed)).
 - constructor. intros next [step].
   pose proof(PCUICNormalComplete.weak_head_step_unique wfΣ _ _ _ _ steps1
     (positivity_step_certified wfΣ hInj hHeads hNorm _ _ _ step _ typed)) as same.
   subst next. eapply build; [exact steps2|exact head|].
   exact(positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ step _ typed).1.
Qed.
Lemma positivity_normal_accessible Γ t n A nA s
 (normal:C.deep_normal Σ Γ t n A nA s)(nonproof:Sort.is_sprop s=false) :
 Acc(fun next source=>∥ positivity_step Σ Γ source next ∥) t.
Proof.
 unfold C.deep_normal in normal. depelim normal; [|discriminate].
 unfold C.deep_red_term in normal2. depelim normal2.
 eapply positivity_head_chain_accessible; eassumption.
Qed.
Theorem positivity_typed_nonproof_accessible Γ t A s
 (typed:typing Σ Γ t A)(sorted:typing Σ Γ A (tSort s))(nonproof:Sort.is_sprop s=false) :
 Acc(fun next source=>∥ positivity_step Σ Γ source next ∥) t.
Proof.
 destruct(@C.deep_type_normalization_in _ _ Σ hNorm _ _ _ _ typed sorted) as [nA [n normal]].
 exact(positivity_normal_accessible _ _ _ _ _ _ normal nonproof).
Qed.

Theorem positivity_typed_prop_accessible (prop_mode:use_sprop=false) Γ t T
 (typed:typing Σ Γ t T) :
 Acc(fun next source=>∥ positivity_step Σ Γ source next ∥) t.
Proof.
 destruct(annotated_typing_boundary (wfΣ:=wfΣ) typed) as [s sorted].
 eapply positivity_typed_nonproof_accessible; [exact typed|exact sorted|].
 pose proof(typing_wf_sort wfΣ sorted) as valid_sort.
 destruct s; cbn in *; congruence.
Qed.

(** * Head descent through lifts

    [nested_head_descent] reads a term below its root lifts. Its
    accessibility is measured by the weak-head reduction to a weak-head
    normal form, counting only the steps that the surface core takes:
    dropping, merging and pushing a lift are not counted. *)
Definition up_step_weight (t u : term) : nat :=
 match t with
 | tUp _ _ A => match A with tUp _ _ _ => 0 | _ => match u with tUp _ _ _ => 1 | _ => 0 end end
 | _ => 1
 end.

Inductive counted_red Γ : term -> nat -> Type :=
| cr_whnf t : C.whnf Σ Γ t -> counted_red Γ t 0
| cr_step t u n : C.whred1 Σ Γ t u -> counted_red Γ u n -> counted_red Γ t (up_step_weight t u + n).

Lemma counted_red_of_whred Γ t u : C.whred Σ Γ t u -> C.whnf Σ Γ u -> ∑ n, counted_red Γ t n.
Proof.
 intros steps head. unfold C.whred in steps. depind steps.
 - exists 0. now constructor.
 - destruct (IHsteps2 head) as [n rest].
   eexists. exact(cr_step _ _ _ _ steps1 rest).
Qed.

Definition term_unlifted (t : term) : Prop := match t with tUp _ _ _ => False | _ => True end.

Lemma mkApps_up_nil f l a b c : mkApps f l = tUp a b c -> l = [].
Proof.
 destruct l using rev_ind; [reflexivity|]. rewrite PCUICAstUtils.mkApps_app. cbn. discriminate.
Qed.

Lemma mkApps_up_head f l a b c : mkApps f l = tUp a b c -> f = tUp a b c.
Proof. intros e. pose proof(mkApps_up_nil _ _ _ _ _ e). subst l. exact e. Qed.

Lemma whne_not_up Γ a b t : C.certified_derivation Σ (C.nj_whne Γ (tUp a b t)) -> False.
Proof.
 intros h. inversion h; subst.
 all: match goal with
   | H : mkApps _ _ = tUp _ _ _ |- _ => discriminate(mkApps_up_head _ _ _ _ _ H)
   | H : tUp _ _ _ = mkApps _ _ |- _ => discriminate(mkApps_up_head _ _ _ _ _ (eq_sym H))
   end.
Qed.

Lemma up_step_cases Γ s s' A u : C.whred1 Σ Γ (tUp s s' A) u ->
 (u = A) +
 (∑ s0 A0, (A = tUp s0 s A0) * (u = tUp s0 s' A0)) +
 (∑ na sA sB A0 B, (A = tProd na sA sB A0 B) * (u = tProd na sA s' A0 (tUp sB s' B))) +
 ((term_unlifted A) * ∑ A', (u = tUp s s' A') * C.whred1 Σ Γ A A').
Proof.
 intros h. unfold C.whred1 in h. inversion h; subst.
 all: try (exfalso; match goal with
   | H : mkApps _ _ = tUp _ _ _ |- _ => discriminate(mkApps_up_head _ _ _ _ _ H)
   | H : tUp _ _ _ = mkApps _ _ |- _ => discriminate(mkApps_up_head _ _ _ _ _ (eq_sym H))
   end).
 - left. left. left. reflexivity.
 - left. left. right. do 2 eexists. split; reflexivity.
 - left. right. do 5 eexists. split; reflexivity.
 - right. split; [|eexists; split; [reflexivity|eassumption]].
   destruct A; cbn in *; first [exact I | contradiction].
Qed.

Lemma surface_core_idem t : source_surface_core (source_surface_core t) = source_surface_core t.
Proof. induction t; try reflexivity. exact IHt. Qed.

Lemma whnf_surface_core_nostep Γ t : C.whnf Σ Γ t -> forall v, C.whred1 Σ Γ (source_surface_core t) v -> False.
Proof.
 intros head v step. destruct t; try (exact(PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj head step)).
 unfold C.whnf in head. depelim head.
 all: try (exfalso; match goal with H:C.certified_derivation _ (C.nj_whne _ (tUp _ _ _)) |- _ => exact(whne_not_up _ _ _ _ H) end).
 all: try (exfalso; match goal with H : tUp _ _ _ = mkApps _ _ |- _ => discriminate(mkApps_up_head _ _ _ _ _ (eq_sym H)) end).
 all: cbn in step.
 all: try (eapply(PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj); [|exact step];
   first [apply C.dn_whnf_ind|apply C.dn_whnf_sort]).
 assert(inner:C.whnf Σ Γ t) by (apply C.dn_whnf_ne; exact head).
 assert(core:source_surface_core t = t).
 { destruct t; try reflexivity. exfalso.
   exact(whne_not_up _ _ _ _ head). }
 rewrite core in step.
 exact(PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj inner step).
Qed.

Lemma term_up_shape t : (∑ a b t0, t = tUp a b t0) + (term_unlifted t).
Proof. destruct t; try (right; exact I). left. do 3 eexists. reflexivity. Qed.

Lemma surface_core_unlifted t : term_unlifted t -> source_surface_core t = t.
Proof. destruct t; try reflexivity. contradiction. Qed.

Lemma up_step_weight_unlifted t u : term_unlifted t -> up_step_weight t u = 1.
Proof. destruct t; try reflexivity. contradiction. Qed.

Lemma up_step_weight_drop a b t : up_step_weight (tUp a b t) t = 0.
Proof. destruct t; reflexivity. Qed.

Lemma up_step_weight_inner a b t t' : term_unlifted t -> up_step_weight (tUp a b t) (tUp a b t') = 1.
Proof. destruct t; try reflexivity. contradiction. Qed.

Lemma prod_nostep Γ na sA sB A B v : C.whred1 Σ Γ (tProd na sA sB A B) v -> False.
Proof. exact(PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj (C.dn_whnf_prod _ _ _ _ _ _ _)). Qed.

Lemma counted_red_core_stuck Γ W m : counted_red Γ W m ->
 (forall v, C.whred1 Σ Γ (source_surface_core W) v -> False) -> m = 0.
Proof.
 intros cr. induction cr as [W head|W W' m step rest IH]; intros stuck; [reflexivity|].
 destruct(term_up_shape W) as [[a [b [W0 ->]]]|unlifted].
 - destruct(up_step_cases _ _ _ _ _ step) as [[[same|[s0 [A0 [-> ->]]]]|[na [sA [sB [A0 [B [-> ->]]]]]]]|[notup [A' [-> inner]]]].
   + subst W'. rewrite up_step_weight_drop IH; [exact stuck|reflexivity].
   + cbn. apply IH. exact stuck.
   + cbn. apply IH. cbn. apply prod_nostep.
   + exfalso. apply(stuck A'). cbn. rewrite surface_core_unlifted; [exact notup|exact inner].
 - exfalso. apply(stuck W'). rewrite surface_core_unlifted; [exact unlifted|exact step].
Qed.

Lemma counted_red_core_unique Γ U n : counted_red Γ U n ->
 forall W m, counted_red Γ W m -> source_surface_core U = source_surface_core W -> n = m.
Proof.
 intros cr. induction cr as [U head|U U' n step rest IH]; intros W m crW same.
 - symmetry. apply(counted_red_core_stuck _ _ _ crW). rewrite -same. exact(whnf_surface_core_nostep _ _ head).
 - assert(shape:((source_surface_core U' = source_surface_core U) * (up_step_weight U U' = 0)) +
     ((forall v, C.whred1 Σ Γ (source_surface_core U') v -> False) *
      (forall v, C.whred1 Σ Γ (source_surface_core U) v -> False) * (up_step_weight U U' = 0)) +
     (∑ X', C.whred1 Σ Γ (source_surface_core U) X' * (source_surface_core U' = source_surface_core X') * (up_step_weight U U' = 1))).
   { destruct(term_up_shape U) as [[a [b [U0 ->]]]|unlifted].
     - destruct(up_step_cases _ _ _ _ _ step) as [[[same'|[s0 [A0 [-> ->]]]]|[na [sA [sB [A0 [B [-> ->]]]]]]]|[notup [A' [-> inner]]]].
       + subst U'. left. left. split; [reflexivity|apply up_step_weight_drop].
       + left. left. split; reflexivity.
       + left. right. split; [split|reflexivity]; cbn; apply prod_nostep.
       + right. exists A'. cbn. rewrite surface_core_unlifted; [exact notup|].
         split; [split; [exact inner|reflexivity]|].
         destruct U0; cbn in *; first [reflexivity|contradiction].
     - right. exists U'. rewrite surface_core_unlifted; [exact unlifted|].
       split; [split; [exact step|reflexivity]|]. exact(up_step_weight_unlifted _ _ unlifted). }
   destruct shape as [[[core weight]|[[stuck stuckU] weight]]|[X' [[stepX coreU'] weight]]].
   + rewrite weight. cbn. eapply IH; [exact crW|]. rewrite core. exact same.
   + rewrite weight. cbn. rewrite(counted_red_core_stuck _ _ _ rest stuck).
     symmetry. apply(counted_red_core_stuck _ _ _ crW). rewrite -same. exact stuckU.
   + rewrite weight. clear weight. rewrite same in stepX. clear same step.
     induction crW as [W headW|W W' m stepW restW IHW].
     * exfalso. exact(whnf_surface_core_nostep _ _ headW _ stepX).
     * destruct(term_up_shape W) as [[a [b [W0 ->]]]|unlifted].
       -- destruct(up_step_cases _ _ _ _ _ stepW) as [[[same'|[s0 [A0 [-> ->]]]]|[na [sA [sB [A0 [B [-> ->]]]]]]]|[notup [A' [-> inner]]]].
          ++ subst W'. rewrite up_step_weight_drop. apply IHW. exact stepX.
          ++ cbn. apply IHW. exact stepX.
          ++ exfalso. exact(prod_nostep _ _ _ _ _ _ _ stepX).
          ++ cbn in stepX. rewrite surface_core_unlifted in stepX; [exact notup|].
             pose proof(PCUICNormalComplete.weak_head_step_unique wfΣ _ _ _ _ stepX inner) as e. subst A'.
             rewrite up_step_weight_inner; [exact notup|]. f_equal. eapply IH; [exact restW|]. rewrite coreU'. reflexivity.
       -- rewrite surface_core_unlifted in stepX; [exact unlifted|].
          pose proof(PCUICNormalComplete.weak_head_step_unique wfΣ _ _ _ _ stepX stepW) as e. subst W'.
          rewrite up_step_weight_unlifted; [exact unlifted|]. f_equal. eapply IH; [exact restW|exact coreU'].
Qed.

Definition head_typed_nonproof Γ t :=
 ∑ A s, typing Σ Γ t A * typing Σ Γ A (tSort s) * (Sort.is_sprop s = false).

Lemma counted_red_of_typed Γ t : head_typed_nonproof Γ t -> ∑ n, counted_red Γ t n.
Proof.
 intros [A [s [[typed sorted] nonproof]]].
 destruct(@C.deep_type_normalization_in _ _ Σ hNorm _ _ _ _ typed sorted) as [nA [n normal]].
 unfold C.deep_normal in normal. depelim normal; [|discriminate].
 unfold C.deep_red_term in normal2. depelim normal2.
 eapply counted_red_of_whred; eassumption.
Qed.

Lemma surface_core_typed_nonproof Γ t : head_typed_nonproof Γ t -> head_typed_nonproof Γ (source_surface_core t).
Proof.
 intros typed. destruct t; try exact typed.
 destruct typed as [A [s0 [[typed _] _]]].
 destruct(source_surface_core_sorted typed) as [k core_sorted].
 exists (tSort k), (Sort.super k). split; [split|].
 - exact core_sorted.
 - exact(type_Sort Σ Γ k (typing_wf_local core_sorted) (typing_wf_sort wfΣ core_sorted)).
 - destruct k; reflexivity.
Qed.

Theorem nested_head_typed_accessible Γ t : head_typed_nonproof Γ t -> Acc (nested_head_descent Σ Γ) t.
Proof.
 intros typed. destruct(counted_red_of_typed _ _ typed) as [n counted].
 revert t typed counted. induction n as [n IH] using (well_founded_induction_type lt_wf).
 intros t typed counted. constructor. intros next [step].
 pose proof(surface_core_typed_nonproof _ _ typed) as core_typed.
 destruct core_typed as [A [s [[core_t sorted] nonproof]]].
 pose proof(positivity_step_typing wfΣ hInj hHeads hNorm _ _ _ step _ core_t).1 as next_t.
 assert(next_typed:head_typed_nonproof Γ next) by (exists A, s; split; [split|]; assumption).
 destruct(counted_red_of_typed _ _ next_typed) as [m next_counted].
 pose proof(cr_step _ _ _ _ (positivity_step_certified wfΣ hInj hHeads hNorm _ _ _ step _ core_t) next_counted) as core_counted.
 rewrite up_step_weight_unlifted in core_counted.
 { pose proof(source_surface_core_not_lift t) as h. unfold term_unlifted. exact h. }
 pose proof(counted_red_core_unique _ _ _ counted _ _ core_counted (eq_sym (surface_core_idem t))) as weight.
 apply(IH m); [lia|exact next_typed|exact next_counted].
Qed.

End Normalization.
