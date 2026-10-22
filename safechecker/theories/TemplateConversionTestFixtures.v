(* Distributed under the terms of the MIT license. *)
(** Fixtures shared by the Template conversion tests: a bounded observer that
    reflects finite executions into call graphs, and a dependent declaration
    context with its typing derivations. *)

(** * [TemplateConversionObservation] *)
From MetaRocq.SafeChecker Require TemplateConversionPartial TemplateConversionDirectTests.
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require BasicAst Universes.
From MetaRocq.Template Require Ast.
From Partial Require Partial PFix.
Module TemplateConversionObservation.
Arguments existT {A P}.
Import TemplateConversionPartial TemplateConversionDirectTests.TemplateConversionParityTests TemplateConversionDirectTests.TemplateConversionTests.
Import utils.
Import BasicAst Universes.
Import Ast.
Import Partial PFix.
Set Default Goal Selector "!".

(** A bounded observer is used only to reflect finite test executions into
    call-graph proofs. It is not the implementation of the partial checker. *)
Section Observation.
Context {Q : Type} {R : Q -> Type} (step : forall q, orec Q R (R q)).
Fixpoint observe_tree {X} (call : forall q, option (R q)) (tree : orec Q R X) : option X :=
 match tree with
 | o_ret result => Some result
 | o_grd _ _ => None
 | o_rec q k => match call q with
   | Some result => observe_tree call (k result)
   | None => None
   end
 end.
Fixpoint observe (depth : nat) (q : Q) : option (R q) :=
 match depth with
 | 0 => None
 | S depth => observe_tree (observe depth) (step q)
 end.
Lemma observe_tree_graph call
 (calls : forall q result, call q = Some result -> graph step q result)
 a (tree : orec Q R (R a)) result :
 observe_tree call tree = Some result -> orec_graph step tree result.
Proof.
 induction tree as [r | P k ih | q k ih] in result |- *; cbn.
 - intro same. inversion same; subst result. exact (@ret_graph Q R step a r).
 - discriminate.
 - destruct (call q) as [r|] eqn:called; [|discriminate].
   intro rest. eapply (@rec_graph Q R step a q k r).
   + apply calls. exact called.
   + apply ih. exact rest.
Qed.
Lemma observe_graph depth q result :
 observe depth q = Some result -> graph step q result.
Proof.
 induction depth as [|depth ih] in q, result |- *; [discriminate|].
 cbn. apply observe_tree_graph. exact ih.
Qed.
End Observation.

Ltac template_graph :=
 match goal with
 | |- @orec_graph ?Q ?R ?step ?q (?step ?q) ?result =>
   apply (@observe_graph Q R step 256 q result); vm_compute; reflexivity
 end.

End TemplateConversionObservation.

(** * [TemplateConversionTransportFixtures] *)
From MetaRocq.PCUIC Require PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICWfUniverses PCUICRenameDef PCUICSigmaCalculus PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require PCUICNormalRenaming.
From MetaRocq.SafeChecker Require TemplateConversionFoundations TemplateConversionPrincipalReaders TemplateConversionHeadRanks TemplateConversionPartialProofs PartialFixpointGraph TemplateConversionVerdicts.
From Stdlib Require ssreflect.
From MetaRocq.Common Require config.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
Module TemplateConversionTransportFixtures.
Arguments existT {A P}.
(** A dependent declaration type: let T := A in (T -> T). Reading [f x]
    crosses the declarations of both f and x before exposing the product. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICWfUniverses PCUICRenameDef PCUICSigmaCalculus PCUICLiftSubst.
Import PCUICNormalCertificate PCUICNormalRenaming.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionDirectTests.TemplateConversionTypedTests TemplateConversionFoundations.TemplateConversionHeadReduction TemplateConversionPartial TemplateConversionPrincipalReaders.TemplateConversionPartialTransport TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionObservation TemplateConversionPartialProofs.TemplateConversionPartialGraph TemplateConversionPartialProofs.TemplateConversionPartialReduction TemplateConversionPartialProofs.TemplateConversionPartialEndpoint PartialFixpointGraph.
Import TemplateConversionVerdicts.TemplateConversionLocalModel.
Import Partial PFix.
Import ssreflect.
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
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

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

End Typed.
End TemplateConversionTransportFixtures.

Export TemplateConversionObservation TemplateConversionTransportFixtures.
