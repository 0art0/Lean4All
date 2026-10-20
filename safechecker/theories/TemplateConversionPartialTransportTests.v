(* Distributed under the terms of the MIT license. *)
(** A dependent declaration type: let T := A in (T -> T). Reading [f x]
    crosses the declarations of both f and x before exposing the product. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec
 PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICWfUniverses PCUICRenameDef PCUICSigmaCalculus PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalRenaming.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTypedTests
 TemplateConversionHeadReduction TemplateConversionPartial TemplateConversionPartialTransport
 TemplateConversionTranslation TemplateConversionRank TemplateConversionPartialTests
 TemplateConversionPartialGraph TemplateConversionPartialReduction TemplateConversionPartialEndpoint PartialFixpointGraph.
From MetaRocq.SafeChecker Require Import TemplateConversionLocalModel.
From Partial Require Import Partial PFix.
From Stdlib Require Import ssreflect.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

Definition transport_dependent_product :=
 tProd typed_test_name Sort.type0 Sort.type0 (tRel 0) (tRel 1).
Definition transport_dependent_product_sort := Sort.sort_of_product Sort.type0 Sort.type0.
Definition transport_dependent_type :=
 tLetIn typed_test_name (Sort.super Sort.type0) (tRel 0) (tSort Sort.type0)
   transport_dependent_product (tSort transport_dependent_product_sort).
Definition transport_dependent_function_decl :=
 vass typed_test_name transport_dependent_product_sort transport_dependent_type.
Definition transport_dependent_argument_decl := vass typed_test_name Sort.type0 (tRel 1).
Definition transport_dependent_context :=
 transport_dependent_argument_decl :: transport_dependent_function_decl :: typed_test_context.
Definition transport_dependent_application :=
 tApp typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3) (tRel 1) (tRel 0).

Section Typed.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma transport_dependent_assumption Γ A (typed : typing Σ Γ A (tSort Sort.type0)) :
 lift_typing typing Σ Γ (j_vass_s typed_test_name A Sort.type0).
Proof. split; [exact tt|]. exists Sort.type0. split; [exact typed|]. now split. Qed.

Definition transport_dependent_let_decl :=
 vdef typed_test_name (Sort.super Sort.type0) (tRel 0) (tSort Sort.type0).

Lemma transport_dependent_let_wf :
 wf_local Σ (transport_dependent_let_decl :: typed_test_context).
Proof.
 constructor; [exact typed_test_context_wf|].
 split; [exact typed_test_left|]. exists (Sort.super Sort.type0).
 split; [exact typed_test_sorted|]. now split.
Qed.

Lemma transport_dependent_body_sorted :
 typing Σ (transport_dependent_let_decl :: typed_test_context)
   transport_dependent_product (tSort transport_dependent_product_sort).
Proof.
 assert (domain : typing Σ (transport_dependent_let_decl :: typed_test_context) (tRel 0) (tSort Sort.type0)).
 { exact (type_Rel Σ _ 0 _ transport_dependent_let_wf eq_refl). }
 pose proof (declaration := transport_dependent_assumption _ _ domain).
 apply type_Prod; [exact declaration|].
 exact (type_Rel Σ _ 1 transport_dependent_let_decl
   (localenv_cons_abs transport_dependent_let_wf declaration) eq_refl).
Qed.

Lemma transport_dependent_conversion :
 cumulSpec0 typing Σ typed_test_context Conv transport_dependent_type
   transport_dependent_product (tSort transport_dependent_product_sort).
Proof.
 assert (declaration : lift_typing typing Σ typed_test_context
   (Judge (Some (tRel 0)) (tSort Sort.type0) (Some (Sort.super Sort.type0)) (Some Relevant))).
 { split; [exact typed_test_left|]. exists (Sort.super Sort.type0).
   split; [exact typed_test_sorted|]. now split. }
 exact (cumul_zeta typing Σ typed_test_context Conv typed_test_name (tSort Sort.type0)
   transport_dependent_product (tRel 0) (tSort transport_dependent_product_sort)
   (Sort.super Sort.type0) (Sort.super transport_dependent_product_sort) declaration transport_dependent_body_sorted
   (type_Sort Σ _ transport_dependent_product_sort transport_dependent_let_wf
     (wf_sort_product (wf_sort_type0 Σ) (wf_sort_type0 Σ)))).
Qed.

Lemma transport_dependent_context_wf : wf_local Σ transport_dependent_context.
Proof.
 assert (function_context : wf_local Σ (transport_dependent_function_decl :: typed_test_context)).
 { constructor; [exact typed_test_context_wf|]. split; [exact tt|].
   exists transport_dependent_product_sort. split.
   - exact (cumul_typing wfΣ _ Conv _ _ _ transport_dependent_conversion).1.
   - split; reflexivity. }
 constructor; [exact function_context|]. apply transport_dependent_assumption.
 exact (type_Rel Σ _ 1 typed_test_decl function_context eq_refl).
Qed.

Lemma transport_dependent_application_with_argument_typed a
 (argument : typing Σ transport_dependent_context a (tRel 2)) :
 typing Σ transport_dependent_context
   (tApp typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3) (tRel 1) a) (tRel 2).
Proof.
 pose proof (renaming := template_declaration_prefix_renaming transport_dependent_context
   transport_dependent_context_wf 1 transport_dependent_function_decl eq_refl).
 pose proof (converted := nren_cumul renaming
   (cumul_typing wfΣ _ Conv _ _ _ transport_dependent_conversion).1 transport_dependent_conversion).
 change (cumulSpec0 typing Σ transport_dependent_context Conv
   (rename (lift_renaming 2 0) transport_dependent_type)
   (rename (lift_renaming 2 0) transport_dependent_product) (tSort transport_dependent_product_sort)) in converted.
 rw -!lift_rename in converted.
 assert (function : typing Σ transport_dependent_context (tRel 1)
   (tProd typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3))).
 { eapply type_Cumul.
   - exact (type_Rel Σ _ 1 transport_dependent_function_decl transport_dependent_context_wf eq_refl).
   - exact (cumul_typing wfΣ _ Conv _ _ _ converted).2.
   - exact converted. }
 assert (domain : typing Σ transport_dependent_context (tRel 2) (tSort Sort.type0)).
 { exact (type_Rel Σ _ 2 typed_test_decl transport_dependent_context_wf eq_refl). }
 pose proof (declaration := transport_dependent_assumption _ _ domain).
 change (typing Σ transport_dependent_context
   (tApp typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3) (tRel 1) a) ((tRel 3){0 := a})).
 apply type_App; [exact declaration| |exact function|].
 - exact (type_Rel Σ _ 3 typed_test_decl
     (localenv_cons_abs transport_dependent_context_wf declaration) eq_refl).
 - exact argument.
Qed.

Lemma transport_dependent_application_typed :
 typing Σ transport_dependent_context transport_dependent_application (tRel 2).
Proof.
 apply transport_dependent_application_with_argument_typed.
 exact (type_Rel Σ _ 0 transport_dependent_argument_decl transport_dependent_context_wf eq_refl).
Qed.

Definition transport_dependent_identity_let a :=
 tLetIn typed_test_name Sort.type0 a (tRel 2) (tRel 0) (tRel 3).
Definition transport_dependent_delayed_argument :=
 transport_dependent_identity_let (transport_dependent_identity_let (tRel 0)).

Lemma transport_dependent_identity_let_typed a
 (typed : typing Σ transport_dependent_context a (tRel 2)) :
 typing Σ transport_dependent_context (transport_dependent_identity_let a) (tRel 2).
Proof.
 assert (declaration : lift_typing typing Σ transport_dependent_context
   (Judge (Some a) (tRel 2) (Some Sort.type0) (Some Relevant))).
 { split; [exact typed|]. exists Sort.type0. split.
   - exact (type_Rel Σ _ 2 typed_test_decl transport_dependent_context_wf eq_refl).
   - split; reflexivity. }
 pose proof (extended := localenv_cons_def (na := typed_test_name) transport_dependent_context_wf declaration).
 change (typing Σ transport_dependent_context (transport_dependent_identity_let a) ((tRel 3){0 := a})).
 eapply type_LetIn; [exact declaration| |].
 - exact (type_Rel Σ _ 3 typed_test_decl extended eq_refl).
 - exact (type_Rel Σ _ 0 _ extended eq_refl).
Qed.

Lemma transport_dependent_delayed_application_typed :
 typing Σ transport_dependent_context
   (tApp typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3) (tRel 1)
     transport_dependent_delayed_argument) (tRel 2).
Proof.
 apply transport_dependent_application_with_argument_typed.
 apply transport_dependent_identity_let_typed, transport_dependent_identity_let_typed.
 exact (type_Rel Σ _ 0 transport_dependent_argument_decl transport_dependent_context_wf eq_refl).
Qed.

Definition transport_dependent_trace :
 template_head_contractions Σ typed_test_context transport_dependent_type transport_dependent_product.
Proof.
 eapply template_head_next; [apply template_head_zeta|].
 change (template_head_contractions Σ typed_test_context transport_dependent_product transport_dependent_product).
 constructor.
Defined.

Definition transport_dependent_head : template_head_task (Σ := Σ) typed_test_context transport_dependent_type.
Proof.
 refine {| head_task_end := transport_dependent_product;
   head_task_stop := C.dn_whnf_prod Σ typed_test_context typed_test_name Sort.type0 Sort.type0 (tRel 0) (tRel 1) |}.
 eapply C.dn_red_step; [apply C.dn_zeta|].
 change (C.whred Σ typed_test_context transport_dependent_product transport_dependent_product).
 constructor.
Defined.

Example transport_dependent_retained_trace_supported :
 (match template_primitive_red_extract _ transport_dependent_head.(head_task_red) with
  | Some _ => true | None => false end) = true.
Proof. reflexivity. Qed.

Context {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
 (universes : template_universe_comparison).

Lemma transport_dependent_runtime_exposure :
 graph (TemplatePartial.step declarations universes)
   (request_whnf (trans_local transport_dependent_context) (trans (lift 2 0 transport_dependent_type)))
   (Some (Ast.tProd typed_test_name (Ast.tRel 2) (Ast.tRel 3))).
Proof.
 exact (template_partial_certified_declaration_exposure wfΣ translated universes
   transport_dependent_context transport_dependent_context_wf 1 transport_dependent_function_decl eq_refl
   transport_dependent_head typed_test_name Sort.type0 Sort.type0 (tRel 0) (tRel 1)
   eq_refl transport_dependent_retained_trace_supported).
Qed.

Lemma transport_dependent_application_graph :
 graph (TemplatePartial.step declarations universes)
   (request_infer (trans_local transport_dependent_context) (trans transport_dependent_application))
   (Some (Ast.tRel 2)).
Proof.
 exact (template_partial_declared_application_reader wfΣ translated universes
   transport_dependent_context transport_dependent_context_wf 1 transport_dependent_function_decl eq_refl
   typed_test_name Sort.type0 Sort.type0 (tRel 0) (tRel 1) transport_dependent_trace
   typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3) (tRel 0)).
Qed.

Example transport_dependent_application_computes :
 value (template_partial_run declarations universes
   (request_infer (trans_local transport_dependent_context) (trans transport_dependent_application)))
   (ex_intro _ _ transport_dependent_application_graph) = Some (Ast.tRel 2).
Proof. vm_compute. reflexivity. Qed.

(** Two surface-distinct, established applications force neutral comparison
    to infer f's type and expose it in the runtime context. The total syntax
    shortcut cannot settle the nested lets in the right argument. *)
Example transport_dependent_neutral_shortcut_misses :
 template_partial_shortcut (trans transport_dependent_application)
   (trans (tApp typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3) (tRel 1)
     transport_dependent_delayed_argument)) = false.
Proof. reflexivity. Qed.

Lemma transport_dependent_argument_graph :
 graph (TemplatePartial.step declarations universes)
   (request_compare (trans_local transport_dependent_context) (Ast.tRel 2)
     (template_relevance_sort Relevant) (Ast.tRel 0) (trans transport_dependent_delayed_argument))
   (Some true).
Proof. unfold graph. template_graph. Qed.

Lemma transport_dependent_neutral_graph :
 graph (TemplatePartial.step declarations universes)
   (request_neutral (trans_local transport_dependent_context) (trans transport_dependent_application)
     (trans (tApp typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3) (tRel 1)
       transport_dependent_delayed_argument))) (Some true).
Proof.
 exact (template_partial_declared_neutral_application wfΣ translated universes
   transport_dependent_context transport_dependent_context_wf 1 transport_dependent_function_decl eq_refl
   typed_test_name Sort.type0 Sort.type0 (tRel 0) (tRel 1) transport_dependent_trace
   (tRel 0) transport_dependent_delayed_argument true transport_dependent_neutral_shortcut_misses
   transport_dependent_argument_graph).
Qed.

Example transport_dependent_neutral_computes :
 value (template_partial_run declarations universes
   (request_neutral (trans_local transport_dependent_context) (trans transport_dependent_application)
     (trans (tApp typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3) (tRel 1)
       transport_dependent_delayed_argument))))
   (ex_intro _ _ transport_dependent_neutral_graph) = Some true.
Proof. vm_compute. reflexivity. Qed.

Lemma transport_dependent_comparison_graph :
 graph (TemplatePartial.step declarations universes)
   (request_compare (trans_local transport_dependent_context) (Ast.tRel 2) Sort.type0
     (trans transport_dependent_application)
     (trans (tApp typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3) (tRel 1)
       transport_dependent_delayed_argument))) (Some true).
Proof.
 let body := constr:(TemplatePartial.step declarations universes) in
 assert (subjects : forall arg, graph body
   (request_whnf (trans_local transport_dependent_context) (Ast.tApp (Ast.tRel 1) [arg]))
   (Some (Ast.tApp (Ast.tRel 1) [arg]))).
 { intro arg. apply (template_partial_ordinary_spine declarations universes (model := template_partial_local_model declarations universes)
     (trans_local transport_dependent_context) (Ast.tRel 1) [arg]); [exact I|].
   apply template_partial_whnf_assumption with (d := trans_decl transport_dependent_function_decl);
     reflexivity. }
 apply orec_returns_graph.
 change (orec_returns (TemplatePartial.step declarations universes)
   (if template_partial_shortcut (trans transport_dependent_application)
      (trans (tApp typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3) (tRel 1)
        transport_dependent_delayed_argument)) then o_ret (Some true) else
    TemplatePartial.p_compare_step declarations universes TemplatePartial.call_whnf TemplatePartial.compare
      TemplatePartial.neutral (trans_local transport_dependent_context) (Ast.tRel 2) Sort.type0
      (trans transport_dependent_application)
      (trans (tApp typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3) (tRel 1)
        transport_dependent_delayed_argument))) (Some true)).
 rw transport_dependent_neutral_shortcut_misses. unfold TemplatePartial.p_compare_step.
 eapply template_partial_bind.
 - apply template_partial_head.
   apply template_partial_whnf_assumption with (d := trans_decl typed_test_decl); reflexivity.
 - eapply template_partial_bind; [apply template_partial_head, subjects|].
   eapply template_partial_bind; [apply template_partial_head, subjects|].
   apply template_partial_neutral. exact transport_dependent_neutral_graph.
Qed.

Example transport_dependent_comparison_computes :
 value (isconv_template_partial declarations universes (trans_local transport_dependent_context)
   (Ast.tRel 2) Sort.type0 (trans transport_dependent_application)
   (trans (tApp typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3) (tRel 1)
     transport_dependent_delayed_argument)))
   (ex_intro _ _ transport_dependent_comparison_graph) = Some true.
Proof. vm_compute. reflexivity. Qed.
End Typed.
