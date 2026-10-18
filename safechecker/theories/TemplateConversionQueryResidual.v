(* Distributed under the terms of the MIT license. *)
(** Remove a retained head step without selecting another normalization witness. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICClosedTyp PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity
 PCUICNormalComparisonInduction PCUICComputationalNormalCertification.
From MetaRocq.SafeChecker Require Import TemplateConversionReaderPlan TemplateConversionReaderOrder
 PCUICCertifiedHeadComputation PCUICCertifiedNormalComputation.
From Equations Require Import Equations.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section ResidualQueries.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ).

Definition template_query_step_conversion {Γ A B s}
 (query : template_type_query (Σ := Σ) Γ A s) (step : C.whred1 Σ Γ A B) :
 cumulSpec0 typing Σ Γ Conv A B (tSort s).
Proof.
 pose proof (source := template_query_source_typing query).
 pose proof (computed := certified_head_derivation_computation wfΣ hNorm hInj
   (certified_type_computation wfΣ hNorm hInj hComparison) _ step _ source).
 exact (ComputationalCertification.computation_step_sound wfΣ hInj computed source).2.
Defined.

Definition template_query_after_step {Γ A B s}
 (query : template_type_query (Σ := Σ) Γ A s)
 (step : C.whred1 Σ Γ A B) (tail : C.whred Σ Γ B (query_head query))
 (stopped : C.whnf Σ Γ (query_head query)) :
 template_type_query (Σ := Σ) Γ B s.
Proof.
 pose proof (converted := template_query_step_conversion query step).
 refine {| query_head := query_head query; query_form := query_form query;
   query_normal := query_normal query;
   query_reduction := C.dn_red_type Σ Γ B (query_head query) s
     (cumul_typing wfΣ _ Conv _ _ _ converted).2 tail stopped _ |}.
 eapply cumul_Trans.
 - exact (wf_local_closed_context (wfΣ := wfΣ) (typing_wf_local (template_query_source_typing query))).
 - exact (cumul_Sym typing Σ Γ Conv _ _ _ converted).
 - exact (template_query_conversion query).
Defined.

Lemma template_query_after_step_form {Γ A B s}
 (query : template_type_query (Σ := Σ) Γ A s)
 (step : C.whred1 Σ Γ A B) (tail : C.whred Σ Γ B (query_head query))
 (stopped : C.whnf Σ Γ (query_head query)) :
 query_form (template_query_after_step query step tail stopped) = query_form query.
Proof. reflexivity. Qed.

(** The residual is smaller when the removed step is the first step of the
    source certificate, rather than merely another path to the same head. *)
Lemma template_query_after_first_step_lt Γ A B H s n
 (sorted : typing Σ Γ A (tSort s))
 (step : C.whred1 Σ Γ A B) (tail : C.whred Σ Γ B H) (stopped : C.whnf Σ Γ H)
 (converted : cumulSpec0 typing Σ Γ Conv A H (tSort s))
 (normal : C.deep_type_whnf Σ Γ H n s) :
 let source : template_type_query (Σ := Σ) Γ A s :=
   {| query_head := H; query_form := n;
      query_reduction := C.dn_red_type Σ Γ A H s sorted
        (C.dn_red_step Σ Γ A B H step tail) stopped converted;
      query_normal := normal |} in
 template_query_lt (template_pack_query (template_query_after_step source step tail stopped))
   (template_pack_query source).
Proof.
 intro source. apply template_query_retained_decreases; [reflexivity|].
 unfold template_query_after_step.
 apply template_query_residual_decreases.
Qed.

(** Expose the first step and retain the exact reduction tail and endpoint
    certificate. The returned decrease is independent of certificate padding. *)
Definition template_query_first_step {Γ A s} (source : template_type_query (Σ := Σ) Γ A s) :
 option ({B : term & {target : template_type_query (Σ := Σ) Γ B s &
   C.whred1 Σ Γ A B *
   (query_head target = query_head source) *
   template_query_lt (template_pack_query target) (template_pack_query source)}}).
Proof.
 destruct source as [H n reduction normal].
 unfold C.deep_red_type in reduction. depelim reduction.
 rename reduction2 into stopped. rename reduction1 into prefix. depelim prefix.
 - exact None.
 - let parent := constr:({| query_head := H; query_form := n;
       query_reduction := C.dn_red_type Σ Γ A H s t
         (C.dn_red_step Σ Γ A u H prefix1 prefix2) stopped c;
       query_normal := normal |}) in
   refine (Some (u; template_query_after_step parent prefix1 prefix2 stopped; _)).
   split; [split; [exact prefix1|reflexivity]|].
   apply template_query_after_first_step_lt.
Defined.
End ResidualQueries.
