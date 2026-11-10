(* Distributed under the terms of the MIT license. *)
(** Fixtures shared by the Template conversion tests: finite call-graph proofs and a dependent declaration
    context with its typing derivations. *)

(** * [TemplateConversionObservation] *)
From MetaRocq.SafeChecker Require TemplateConversionPartial TemplateConversionDirectTests.
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require BasicAst Universes.
From MetaRocq.Template Require Ast.
From Partial Require Partial PFix.
(** Direct construction of finite rocq-partial call graphs for regression tests.
    The tactic builds a finite call-tree witness. Its structural verifier is
    proved sound below; no observation budget or untrusted proof cast is used. *)
From Partial Require Import Util Partial PFix.

From MetaRocq.Utils Require Import PartialFixpoint.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
(** A lifted partial call inside a fixpoint body returns what the call
    returns; the join of the inference pipeline runs its calls this way. *)
Lemma test_o_lift_returns {A' : Type} {B' : A' -> Type} {X'} (f : forall a, orec A' B' (B' a))
  (u : partial X') x : u ↦ x -> orec_returns f (o_lift u) x.
Proof.
 intros computed. pose proof computed as [d e]. unfold o_lift.
 apply returns_guard with (h := d). replace (value u d) with x; [constructor|].
 symmetry. apply e.
Qed.
Inductive test_trace := trace_ret | trace_call (called rest : test_trace).
Fixpoint trace_run {Q R} (body : forall q : Q, orec Q R (R q))
 (trace : test_trace) {C} (tree : orec Q R C) : option C :=
 match trace, tree with
 | trace_ret, o_ret a => Some a
 | trace_call called rest, o_rec q next =>
   match trace_run body called (body q) with
   | Some answer => trace_run body rest (next answer)
   | None => None
   end
 | _, _ => None
 end.
Lemma trace_run_sound {Q R} (body : forall q : Q, orec Q R (R q)) trace :
 forall C (tree : orec Q R C) r,
 trace_run body trace tree = Some r -> orec_returns body tree r.
Proof.
 induction trace as [|called ihcalled rest ihrest]; intros C tree r h;
 destruct tree as [a|P next|q next]; cbn in h; try discriminate.
 - injection h as <-. constructor.
 - destruct (trace_run body called (body q)) as [answer|] eqn:ha; try discriminate.
   econstructor.
   + apply orec_returns_graph. exact (ihcalled _ _ _ ha).
   + exact (ihrest _ _ _ h).
Qed.
(** Witness search records the next outstanding call and its position in the
    tree. VM reduction computes only data, avoiding normalization of recursive
    continuations in Ltac. Search itself is untrusted: [trace_run_sound] checks
    the completed witness before it is used as a graph proof. *)
Inductive trace_progress (Q C : Type) :=
| trace_done (answer : C)
| trace_need (query : Q) (plug : test_trace -> test_trace)
| trace_blocked.
Arguments trace_done {Q C} answer.
Arguments trace_need {Q C} query plug.
Arguments trace_blocked {Q C}.
Fixpoint trace_probe {Q R} (body : forall q : Q, orec Q R (R q))
 (trace : test_trace) {C} (tree : orec Q R C) : trace_progress Q C :=
 match tree with
 | o_ret a => trace_done a
 | o_grd _ _ => trace_blocked
 | o_rec q next =>
   match trace with
   | trace_ret => trace_need q (fun called => trace_call called trace_ret)
   | trace_call called rest =>
     match trace_probe body called (body q) with
     | trace_done answer =>
       match trace_probe body rest (next answer) with
       | trace_done result => trace_done result
       | trace_need query plug => trace_need query (fun t => trace_call called (plug t))
       | trace_blocked => trace_blocked
       end
     | trace_need query plug => trace_need query (fun t => trace_call (plug t) rest)
     | trace_blocked => trace_blocked
     end
   end
 end.
Ltac trace_search body tree trace finish :=
 let outcome := eval vm_compute in (trace_probe body trace tree) in
 lazymatch outcome with
 | trace_done ?answer => finish answer trace
 | trace_need ?query ?plug =>
   trace_search body (body query) constr:(trace_ret) ltac:(fun answer called =>
     let extended := eval vm_compute in (plug called) in
     trace_search body tree extended finish)
 end.
Ltac trace_certificate body tree finish :=
 trace_search body tree constr:(trace_ret) finish.
Ltac partial_graph_certificate Q R body q tree :=
 trace_certificate body tree ltac:(fun answer trace =>
   let proof := constr:(ltac:(
     apply orec_returns_graph;
     apply (trace_run_sound body trace);
     vm_compute; reflexivity) : @orec_graph Q R body q tree answer) in
   constr:(@existT (R q) (fun v => @orec_graph Q R body q tree v) answer proof)).
Ltac solve_partial_graph :=
 lazymatch goal with
 | |- @graph ?Q ?R ?body ?q ?r =>
     let query := eval vm_compute in q in
     let certificate := partial_graph_certificate Q R body query (body query) in
     lazymatch certificate with @existT _ _ ?answer ?proof => exact proof end
 end.

Module TemplateConversionObservation. End TemplateConversionObservation.

(** * [TemplateConversionTransportFixtures] *)
From MetaRocq.PCUIC Require PCUICCumulativitySpec PCUICAnnotatedCumulTyping PCUICAnnotatedTypingBoundary PCUICWfUniverses PCUICRenameDef PCUICSigmaCalculus PCUICLiftSubst.
From MetaRocq.PCUIC.Conversion Require PCUICNormalRenaming.
From MetaRocq.SafeChecker Require TemplateConversionFoundations TemplateConversionPrincipalReaders TemplateConversionHeadRanks TemplateConversionPartialProofs.
From MetaRocq.Utils Require PartialFixpoint.
From MetaRocq.SafeChecker Require TemplateConversionVerdicts.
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
Import TemplateConversion TemplateConversionDirectTests.TemplateConversionTypedTests TemplateConversionFoundations.TemplateConversionHeadReduction TemplateConversionPartial TemplateConversionPrincipalReaders.TemplateConversionPartialTransport TemplateConversionFoundations.TemplateConversionTranslation TemplateConversionHeadRanks.TemplateConversionRank TemplateConversionObservation TemplateConversionPartialProofs.TemplateConversionPartialGraph TemplateConversionPartialProofs.TemplateConversionPartialReduction TemplateConversionPartialProofs.TemplateConversionPartialEndpoint PartialFixpoint.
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
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ).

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
 convSpec0 typing Σ typed_test_context  transport_dependent_type
   transport_dependent_product (tSort transport_dependent_product_sort).
Proof.
 assert (declaration : lift_typing typing Σ typed_test_context
   (Judge (Some (tRel 0)) (tSort Sort.type0) (Some (Sort.super Sort.type0)) (Some Relevant))).
 { split; [exact typed_test_left|]. exists (Sort.super Sort.type0).
   split; [exact typed_test_sorted|]. now split. }
 exact (conv_zeta typing Σ typed_test_context  typed_test_name (tSort Sort.type0)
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
   - exact (conv_typing wfΣ _  _ _ _ transport_dependent_conversion).1.
   - constructor; split; reflexivity. }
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
 pose proof (converted := nren_conv renaming
   (conv_typing wfΣ _  _ _ _ transport_dependent_conversion).1 transport_dependent_conversion).
 change (convSpec0 typing Σ transport_dependent_context
   (rename (lift_renaming 2 0) transport_dependent_type)
   (rename (lift_renaming 2 0) transport_dependent_product) (tSort transport_dependent_product_sort)) in converted.
 rw -!lift_rename in converted.
 assert (function : typing Σ transport_dependent_context (tRel 1)
   (tProd typed_test_name Sort.type0 Sort.type0 (tRel 2) (tRel 3))).
 { eapply type_Conv.
   - exact (type_Rel Σ _ 1 transport_dependent_function_decl transport_dependent_context_wf eq_refl).
   - exact (conv_typing wfΣ _  _ _ _ converted).2.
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
   - constructor; split; reflexivity. }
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

(** Expand the speculative phase only when it is the computation being proved.
    Keeping it folded inside recursive checker callbacks preserves proof sharing. *)
From MetaRocq.SafeChecker Require Import TemplateConversionLazyDelta TemplateConversionLazyDeltaBackend TemplateConversionDeltaHeights.
Ltac test_lazy_delta_head application :=
  lazymatch application with
  | ?function ?argument => test_lazy_delta_head function
  | _ => application
  end.
Ltac test_lazy_delta_step finish :=
  lazymatch goal with
  | |- ?computation ↦ ?answer =>
    let function := test_lazy_delta_head computation in
    lazymatch function with
    | @TemplateDeltaHeights.compare =>
        lazymatch computation with
        | TemplateDeltaHeights.compare ?reference ?declarations ?Γ ?t ?u =>
          let prefix := eval vm_compute in (TemplateDeltaHeights.schedule declarations (t,u)) in
          let next := constr:(match prefix with
            | None => reference Γ t u
            | Some q => TemplateLazyDelta.positive_or_else (reference Γ (fst q) (snd q))
                (fun _ => reference Γ t u) end) in
          progress change (next ↦ answer); finish
        end
    | @TemplateLazyDeltaBackend.compare =>
        progress unfold TemplateLazyDeltaBackend.compare; finish
    | @TemplateLazyDelta.compare =>
        progress cbn [TemplateLazyDelta.compare]; finish
    | @TemplateLazyDelta.arguments =>
        progress cbn [TemplateLazyDelta.arguments]; finish
    | @TemplateLazyDelta.positive_or_else =>
        progress unfold TemplateLazyDelta.positive_or_else; finish
    | @TemplateLazyDeltaBackend.head_state =>
        progress (unfold TemplateLazyDeltaBackend.head_state;
          cbn [TemplateLazyDeltaBackend.head_relevance]); finish
    | @TemplateLazyDeltaBackend.argument_state =>
        progress unfold TemplateLazyDeltaBackend.argument_state; finish
    end
  end.
