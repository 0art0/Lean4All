(* Distributed under the terms of the MIT license. *)
(** A declaration-headed neutral spine reads its actual inferred type.
    Every product exposure is a smaller retained head task. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
 PCUICCertifiedComparisonOrder TemplateConversionApplicationProgress TemplateConversionRank TemplateConversionPartial
 TemplateConversionPartialInference TemplateConversionPartialSimulation.
From MetaRocq.SafeChecker Require Import TemplateConversionLocalModel.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Section Reader.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).
Local Abbreviation csize c := (certified_derivation_size _ c).
Let body := TemplatePartial.step declarations universes.

Lemma template_partial_declared_head_reader Γ f T
 (declared : template_declared_head_type (Σ := Σ) Γ f T) :
 graph body (request_infer (trans_local Γ) (trans f)) (Some (trans T)).
Proof.
 destruct declared.
 - apply (template_partial_infer_source_rel declarations universes (model := template_partial_local_model declarations universes)). exact e.
 - exact (template_partial_infer_source_constant wfΣ translated universes (model := template_partial_local_model declarations universes) Γ kn cb inst d).
Qed.

Definition template_partial_declared_spine_statement j (cert : C.certified_derivation Σ j) : Type :=
 match j as j0 return C.certified_derivation Σ j0 -> Type with
 | C.nj_neutral Γ f _ A s => fun cert => forall parent : template_task (Σ := Σ),
     csize cert <= template_task_certificate parent ->
     (forall Δ T (query : template_head_task (Σ := Σ) Δ T),
       template_task_lt (task_head Δ T query) parent ->
       forall u, typing Σ Δ T (tSort u) ->
       graph body (request_whnf (trans_local Δ) (trans T)) (Some (trans query.(head_task_end)))) ->
     template_declared_spine f ->
     ∑ T, ∑ red : C.whred Σ Γ T A,
       (typing Σ Γ T (tSort s) * (csize red < csize cert)) *
       graph body (request_infer (trans_local Γ) (trans f)) (Some (trans T))
 | _ => fun _ => unit
 end cert.

Theorem template_partial_declared_spine_reader j (cert : C.certified_derivation Σ j) :
 template_partial_declared_spine_statement j cert.
Proof.
 induction cert; cbn [template_partial_declared_spine_statement] in *; try exact tt.
 all: intros parent bounded earlier spine; cbn [template_declared_spine] in spine; try contradiction.
 - exists (lift0 (S i) decl.(decl_type)), (C.dn_red_refl Σ Γ _).
   split; [split; [exact t|]|].
   + change (1 < S (csize cert)). pose proof (certified_derivation_size_positive _ cert). lia.
   + exact (template_partial_declared_head_reader Γ _ _ (declared_head_rel Γ i decl e)).
 - exists decl.(cst_type)@[u], (C.dn_red_refl Σ Γ _).
   split; [split; [exact t0|]|].
   + change (1 < S (csize cert)). pose proof (certified_derivation_size_positive _ cert). lia.
   + exact (template_partial_declared_head_reader Γ _ _ (declared_head_const Γ _ u decl d)).
 - assert (smaller : csize cert2 < template_task_certificate parent).
   { eapply Nat.lt_le_trans; [|exact bounded].
     change (csize cert2 < Datatypes.S (csize cert1 + csize cert2 + csize cert3 +
       csize cert4 + csize cert5 + csize cert6 + csize cert7)). lia. }
   destruct (IHcert2 parent (Nat.lt_le_incl _ _ smaller) earlier spine)
     as [T [trace [[sorted trace_smaller] read]]].
   pose (query := ({| head_task_end := tProd na' sA' sB' A' B'; head_task_red := trace;
     head_task_stop := C.dn_whnf_prod Σ Γ na' sA' sB' A' B' |} : template_head_task (Σ := Σ) Γ T)).
   assert (query_smaller : template_task_lt (task_head Γ T query) parent).
   { left. change (csize trace + 1 < template_task_certificate parent). lia. }
   pose proof (exposed := earlier Γ T query query_smaller _ sorted).
   exists (subst0 [a] B'), (C.dn_red_refl Σ Γ _). split; [split; [exact t0|]|].
   + change (1 < Datatypes.S (csize cert1 + csize cert2 + csize cert3 +
       csize cert4 + csize cert5 + csize cert6 + csize cert7)).
     pose proof (certified_derivation_size_positive _ cert1). lia.
   + rw trans_subst /=.
     eapply template_partial_infer_mkApp; [exact read|exact exposed].
 - exfalso. pose proof (atomic := template_declared_spine_head _ spine).
   rw head_mkApps in atomic. exact atomic.
 - assert (smaller : csize cert1 <= template_task_certificate parent).
   { eapply Nat.le_trans; [|exact bounded]. change (csize cert1 <= S (csize cert1 + csize cert2)). lia. }
   destruct (IHcert1 parent smaller earlier spine) as [T [prefix [[sorted lower] read]]].
   unfold C.deep_red_type in cert2. depelim cert2.
   destruct (template_compose_red_size _ prefix _ cert2_1) as [combined combined_size].
   exists T, combined. split; [split; [exact sorted|]|exact read].
   change (csize combined < S (csize cert1 + S (csize cert2_1 + csize cert2_2))). lia.
Qed.
End Reader.
