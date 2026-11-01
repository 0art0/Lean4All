(* Distributed under the terms of the MIT license. *)
(** Structural invariants needed to reflect generic opening certificates back
    into PCUIC. These apply before any typing of the symbolic copy head. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICClosed PCUICLiftSubst PCUICTyping.
From MetaRocq.SafeChecker Require Import PCUICNestedPositivitySaturation
 PCUICNestedPositivitySaturationContexts PCUICNestedPositivityConstructorShape.
From MetaRocq.SetModel Require Import NestedUniformInstantiation.
From Stdlib Require Import ssreflect ssrbool Lia.
Local Open Scope type_scope.
Set Default Goal Selector "!".

Lemma nested_saturated_context_prefix signature (Γ : context) n :
 test_context (nested_head_saturated signature) Γ ->
 test_context (nested_head_saturated signature) (firstn n Γ).
Proof.
 induction Γ as [|d Γ ih] in n |- *; destruct n; cbn; try easy.
 move/andP=> [tail head]. apply/andP; split; [now apply ih|exact head].
Qed.

Lemma nested_uniform_source_saturated signature nrec params s abstracted :
 test_context (nested_head_saturated signature) (smash_context [] params) ->
 nested_head_saturated signature abstracted ->
 nested_head_saturated signature (nested_uniform_source nrec params s abstracted).
Proof.
 intros parameters source. unfold nested_uniform_source.
 rw nested_telescope_saturation. apply/andP; split; [|exact source].
 now apply nested_saturated_context_prefix.
Qed.

Lemma nested_uniform_source_telescope marker nrec params s abstracted :
 nested_constructor_telescope marker abstracted ->
 nested_constructor_telescope marker (nested_uniform_source nrec params s abstracted).
Proof. intro shape. apply nested_constructor_telescope_products. exact shape. Qed.

Theorem nested_uniform_callback_invariants signature marker u nrec actual params s abstracted depth :
 #|actual| = context_assumptions params -> nrec <= #|actual| ->
 closedn_ctx 0 (smash_context [] params) -> closedn #|actual| abstracted ->
 forallb (closedn depth) (firstn nrec actual) ->
 test_context (nested_head_saturated signature) (smash_context [] params) ->
 nested_head_saturated signature abstracted ->
 forallb (nested_head_saturated signature) (firstn nrec actual) ->
 nested_constructor_telescope marker abstracted ->
 let result := it_mkProd_or_LetIn (nested_uniform_context u nrec actual params)
   (subst_instance u s) (nested_uniform_instance u nrec actual abstracted) in
 closedn depth result * nested_head_saturated signature result *
 nested_constructor_telescope marker result.
Proof.
 intros count bound context_scope source_scope arguments_scope parameters source arguments shape.
 cbn zeta. rw -(nested_uniform_source_instance u nrec actual params s abstracted count).
 have prefix_count : #|firstn nrec actual| = nrec by (rw length_firstn; apply Nat.min_l; exact bound).
 have wrapped_scope : closedn nrec (nested_uniform_source nrec params s abstracted).
 { apply nested_uniform_source_scoped; rw ?smash_context_length -?count; assumption. }
 split; [split|].
 - unfold nested_constructor_instance. apply closedn_subst0; [now rw forallb_rev|].
   rw closedn_subst_instance List.length_rev prefix_count.
   eapply closed_upwards; [exact wrapped_scope|lia].
 - unfold nested_constructor_instance. apply nested_head_saturated_subst.
   + rw nested_head_saturated_instance. now apply nested_uniform_source_saturated.
   + now rw forallb_rev.
 - apply nested_constructor_instance_telescope. now apply nested_uniform_source_telescope.
Qed.
