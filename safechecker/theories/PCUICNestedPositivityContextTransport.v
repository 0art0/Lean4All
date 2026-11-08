(* Distributed under the terms of the MIT license. *)
(** Nested positivity depends on a local context only through its length.
    In particular, changing a product domain retains the codomain witness after
    transporting it to the updated binder. Declaration-source abstraction
    witnesses stay in their original parameter contexts. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICPositivityReduction.
From MetaRocq.SafeChecker Require Import PCUICPositivityReduce PCUICPositivityPreservation.
From Stdlib Require Import ssreflect ssrbool.
Local Open Scope type_scope.
Set Default Goal Selector "!".
Section ContextTransport.
Context {cf:checker_flags} (Σ:global_env_ext)(kn:kername)(md:mutual_inductive_body).
Lemma nested_no_block_occ_context Γ Δ t (size:#|Γ|=#|Δ|) :
 no_block_occ kn Γ t -> no_block_occ kn Δ t.
Proof. rw(no_block_occ_context kn Γ Δ t size). trivial. Qed.
Lemma nested_absent_arguments_context Γ Δ args (size:#|Γ|=#|Δ|) :
 All(fun t => Box(no_block_occ kn Γ t))args -> All(fun t => Box(no_block_occ kn Δ t))args.
Proof. intro absent. eapply All_impl; [exact absent|]. intros t [free]. constructor.
 exact(nested_no_block_occ_context _ _ _ size free). Qed.
Fixpoint nested_positive_argument_context heads Γ t
 (positive:nested_positive_argument Σ kn md heads Γ t) {struct positive} :
 forall Δ, #|Γ|=#|Δ| -> nested_positive_argument Σ kn md heads Δ t
with nested_positive_container_context heads Γ marker u t
 (positive:nested_positive_container Σ kn md heads Γ marker u t) {struct positive} :
 forall Δ, #|Γ|=#|Δ| -> nested_positive_container Σ kn md heads Δ marker u t.
Proof.
 - destruct positive as [heads Γ t absent|heads Γ args ind body count absent current|
   heads Γ na sA sB A B absent positive|heads Γ na s b A B T positive|
   heads Γ t reduct reduced positive|heads Γ ind u args active absent|
   heads Γ ind u args container body nrec declared singleton independent zero foreign parameters bound count absent closed fields|
   heads Γ s s' A positive];
   intros Δ size.
   + apply npa_closed. exact(nested_no_block_occ_context _ _ _ size absent).
   + eapply npa_recursive; [exact count| |exact current]. eapply nested_absent_arguments_context; eassumption.
   + apply npa_product.
     * exact(nested_no_block_occ_context _ _ _ size absent).
     * eapply nested_positive_argument_context; [exact positive|]. cbn. now rw size.
   + apply npa_let. eapply nested_positive_argument_context; eassumption.
   + eapply npa_reduction.
     * exact(positivity_reduction_context Σ Γ Δ _ _ reduced).
     * eapply nested_positive_argument_context; eassumption.
   + eapply npa_head; [exact active|]. eapply nested_absent_arguments_context; eassumption.
   + eapply npa_nested; try eassumption.
     * eapply nested_absent_arguments_context; eassumption.
     * now rw -size.
     * intros marker fresh different index headfree argsfree sourcefree.
       specialize(fields marker fresh different index headfree argsfree sourcefree).
       revert fields. generalize body.(ind_ctors). fix traverse 2.
       intros cds fields. destruct fields as [|cd cds [abstracted [abstraction positive]] tail].
       -- constructor.
       -- constructor; [|exact(traverse _ tail)]. exists abstracted. split; [exact abstraction|].
          eapply nested_positive_container_context; eassumption.
   + apply npa_up. eapply nested_positive_argument_context; eassumption.
 - destruct positive as [heads Γ marker u args absent|
   heads Γ marker u na sA sB A B argument positive|
   heads Γ marker u na s b A B T positive|
   heads Γ marker u t reduct reduced positive]; intros Δ size.
   + apply npc_conclusion. eapply nested_absent_arguments_context; eassumption.
   + apply npc_product.
     * eapply nested_positive_argument_context; eassumption.
     * eapply nested_positive_container_context; [exact positive|]. cbn. now rw size.
   + apply npc_let. eapply nested_positive_container_context; eassumption.
   + eapply npc_reduction.
     * exact(positivity_reduction_context Σ Γ Δ _ _ reduced).
     * eapply nested_positive_container_context; eassumption.
Defined.
Theorem nested_positive_constructor_context i Γ t
 (positive:nested_positive_constructor Σ kn md i Γ t) :
 forall Δ, #|Γ|=#|Δ| -> nested_positive_constructor Σ kn md i Δ t.
Proof.
 induction positive; intros Δ size.
 - apply npc_outer_conclusion. eapply nested_absent_arguments_context; eassumption.
 - apply npc_outer_product.
   + eapply nested_positive_argument_context; eassumption.
   + apply IHpositive. cbn. now rw size.
 - apply npc_outer_let. now apply IHpositive.
Qed.
End ContextTransport.

(** Abstraction's local context only indexes selected reductions. Unlike
    positivity, its transport therefore needs no context-length agreement. *)
Section AbstractionContext.
Context {cf:checker_flags}(Σ:global_env_ext)(owner marker:inductive)(u:Instance.t)(nrec:nat).
Theorem nested_abstraction_context : forall parameters Γ source output,
 abstract_nested_constructor Σ owner marker u nrec parameters Γ source output ->
 forall Δ, abstract_nested_constructor Σ owner marker u nrec parameters Δ source output.
Proof.
 fix transport 5. intros parameters Γ source output abstraction Δ.
 destruct abstraction as [parameters Γ t absent
 |parameters Γ args uniform absent
 |parameters Γ ind inst args outputs foreign fields
 |parameters Γ na sA sB A B A' B' domain body
 |parameters Γ na sA sB A B b A' b' domain body
 |parameters Γ source middle output reduction rest
 |parameters Γ s s' A A' body].
 - now apply anc_closed.
 - apply anc_recursive; [|exact absent]. eapply All2_impl; [exact uniform|].
   intros a b [r [steps up]]. exists r. split; [|exact up].
   exact (up_reduct_map _ _ _ _ (fun t => t) ltac:(intros; do 2 eexists; reflexivity)
     (fun x y step => up_reduct_red _ _ _ _ (positivity_reduction_context Σ Γ Δ _ _ step)) _ _ steps).
 - apply anc_inductive; [exact foreign|].
   revert args outputs fields. fix traverse 3. intros args outputs fields.
   destruct fields as [|a b args outputs first rest].
   + constructor.
   + constructor; [exact(transport _ _ _ _ first Δ)|exact(traverse _ _ rest)].
 - apply anc_product; [exact(transport _ _ _ _ domain Δ)|exact(transport _ _ _ _ body _)].
 - apply anc_lambda; [exact(transport _ _ _ _ domain Δ)|exact(transport _ _ _ _ body _)].
 - eapply anc_reduction; [exact(positivity_reduction_context Σ Γ Δ _ _ reduction)|].
   exact(transport _ _ _ _ rest Δ).
 - apply anc_up. exact(transport _ _ _ _ body Δ).
Qed.
End AbstractionContext.
