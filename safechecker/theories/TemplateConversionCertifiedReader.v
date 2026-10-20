(* Distributed under the terms of the MIT license. *)
(** Inference dependencies selected from retained neutral and spine
    certificates. The callers need no separate principal-source hypothesis. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComplete.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
 TemplateConversionRank TemplateConversionPartial TemplateConversionPartialOrder
 TemplateConversionPrincipalReaderOrder TemplateConversionPrincipalSources
 PCUICCertifiedComparisonOrder PartialFixpointGraph.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Definition template_certified_spine_source_statement
 {cf : checker_flags} {Σ : global_env_ext} (j : C.normalization_judgment) : Type :=
 match j with
 | C.nj_spine Γ h T args n R => template_principal_spine (Σ := Σ) Γ T args R
 | _ => unit
 end.

Lemma template_certified_spine_source {cf : checker_flags} {Σ : global_env_ext}
 j (cert : C.certified_derivation Σ j) : template_certified_spine_source_statement (Σ := Σ) j.
Proof.
 induction cert; cbn [template_certified_spine_source_statement] in *; try exact tt.
 - constructor.
 - depelim cert4. econstructor; eassumption.
Qed.

Section Readers.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Local Abbreviation csize c := (certified_derivation_size _ c).
Let body := TemplatePartial.step declarations universes.

(** The chosen type comes from inference on the original term. Only the
    head queries selected from its certificate need recursive progress. *)
Theorem template_certified_neutral_reader Γ f n A s
 (cert : C.deep_neutral Σ Γ f n A s) :
 {T : term & {source : template_principal_source (Σ := Σ) Γ f T &
   typing Σ Γ f T *
   {trace : C.whred Σ Γ T A &
     (typing Σ Γ T (tSort s) * (csize trace < csize cert)) *
     (forall evidence : template_partial_evidence (Σ := Σ),
       csize cert <= comparison_forest_size evidence.1 ->
       (forall Δ U (query : template_head_task (Σ := Σ) Δ U),
         template_partial_evidence_lt
           (template_task_forest (task_head Δ U query), template_task_syntax (task_head Δ U query))
           evidence ->
         forall u, typing Σ Δ U (tSort u) ->
         graph body (request_whnf (trans_local Δ) (trans U)) (Some (trans query.(head_task_end)))) ->
       graph body (request_infer (trans_local Γ) (trans f)) (Some (trans T)))}}}.
Proof.
 destruct (template_neutral_principal_source wfΣ hInj hNorm Γ f n A s cert)
   as [T [source typed]].
 destruct (template_principal_reader wfΣ hNorm hInj translated universes _ cert _ source)
   as [trace [[sorted lower] read]].
 exists T, source. split; [exact typed|].
 exists trace. split; [exact (sorted, lower)|].
 intros evidence bounded earlier.
 exact (template_principal_reader_shared wfΣ hNorm hInj translated universes
   Γ f n A s T cert source evidence bounded earlier).
Qed.

Theorem template_certified_spine_reader Γ h T args n R
 (cert : C.deep_spine Σ Γ h T args n R) evidence
 (bounded : csize cert <= comparison_forest_size evidence.1)
 (earlier : forall Δ U (query : template_head_task (Σ := Σ) Δ U),
   template_partial_evidence_lt
     (template_task_forest (task_head Δ U query), template_task_syntax (task_head Δ U query)) evidence ->
   forall u, typing Σ Δ U (tSort u) ->
   graph body (request_whnf (trans_local Δ) (trans U)) (Some (trans query.(head_task_end)))) :
 orec_returns body (TemplatePartial.p_apply_type TemplatePartial.call_whnf
   (trans_local Γ) (trans T) (map (fun a => trans a.(aa_arg)) args)) (Some (trans R)).
Proof.
 destruct (template_principal_spine_reader wfΣ hNorm hInj
   (declarations := declarations) universes _ cert R (template_certified_spine_source _ cert))
   as [same run].
 apply (run _ bounded). intros Δ U query lower.
 apply earlier. left. cbn [fst]. rw template_task_forest_size. exact lower.
Qed.

(** A recursive application compares its next argument at the domain exposed
    by inference, and continues at that product's codomain. Both certificates
    are retained children, including for fixpoint and cofixpoint heads. *)
Lemma template_certified_spine_step Γ h T a args n R
 (cert : C.deep_spine Σ Γ h T (a :: args) n R)
 nb sc sd D E (exposed : C.whred Σ Γ T (tProd nb sc sd D E)) :
 {nD : normal_form & {narg : normal_form & {nargs : normal_form &
   {domain : C.deep_type Σ Γ D nD sc &
   {argument : C.deep_normal Σ Γ a.(aa_arg) narg D nD sc &
   {rest : C.deep_spine Σ Γ (mkApp a h) (subst0 [a.(aa_arg)] E) args nargs R &
     csize argument + csize rest < csize cert}}}}}}.
Proof.
 depelim cert. depelim cert4.
 match goal with
 | red : C.certified_derivation _ (C.nj_red _ T _),
   stop : C.certified_derivation _ (C.nj_whnf _ _) |- _ =>
   pose proof (same := whnf_reduct_unique wfΣ hNorm hInj red stop
     exposed (C.dn_whnf_prod Σ Γ nb sc sd D E))
 end.
 injection same as names domsort codsort domains codomains.
 subst nb sc sd D E.
 exists nA', narg', nargs, cert5, cert6, cert7.
 change (csize cert6 + csize cert7 < Datatypes.S
   (csize cert1 + csize cert2 + csize cert3 + Datatypes.S (csize cert4_1 + csize cert4_2)
    + csize cert5 + csize cert6 + csize cert7 + csize cert8)). lia.
Qed.
End Readers.
