(* Distributed under the terms of the MIT license. *)
(** Instantiate the uniform parameter prefix while keeping the other parameters
    as variables. Positivity of this generic instance must be established before
    using it at a particular nonuniform suffix. The composition theorem below
    justifies recovering the existing actual-argument constructor instance. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICClosed PCUICTyping PCUICUnivSubst.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Definition nested_uniform_instance u nrec (actual : list term) abstracted :=
 subst (List.rev (firstn nrec actual)) #|skipn nrec actual| (subst_instance u abstracted).

Theorem nested_uniform_instance_complete u nrec actual abstracted :
 subst (List.rev (skipn nrec actual)) 0 (nested_uniform_instance u nrec actual abstracted) =
 nested_constructor_instance u actual abstracted.
Proof.
 unfold nested_uniform_instance, nested_constructor_instance.
 rw -(List.length_rev (skipn nrec actual)).
 change (subst (List.rev (skipn nrec actual)) 0
   (subst (List.rev (firstn nrec actual)) (0 + #|List.rev (skipn nrec actual)|)
     (subst_instance u abstracted)) = subst (List.rev actual) 0 (subst_instance u abstracted)).
 rw -subst_app_simpl -List.rev_app_distr firstn_skipn. reflexivity.
Qed.

Theorem nested_uniform_instance_suffix_independent u nrec actual actual' abstracted :
 #|actual| = #|actual'| -> firstn nrec actual = firstn nrec actual' ->
 nested_uniform_instance u nrec actual abstracted = nested_uniform_instance u nrec actual' abstracted.
Proof. intros count prefix. unfold nested_uniform_instance. now rw !length_skipn count prefix. Qed.

Theorem nested_uniform_instance_all u actual abstracted :
 nested_uniform_instance u #|actual| actual abstracted = nested_constructor_instance u actual abstracted.
Proof. unfold nested_uniform_instance, nested_constructor_instance. now rw firstn_all skipn_all. Qed.

Theorem nested_uniform_instance_none u actual abstracted :
 nested_uniform_instance u 0 actual abstracted = subst_instance u abstracted.
Proof. unfold nested_uniform_instance. cbn [firstn List.rev]. apply subst_empty. Qed.

Theorem nested_uniform_instance_scoped u nrec actual abstracted k :
 forallb (closedn k) (firstn nrec actual) -> closedn #|actual| abstracted ->
 closedn (k + #|skipn nrec actual|) (nested_uniform_instance u nrec actual abstracted).
Proof.
 intros actual_scoped source_scoped. unfold nested_uniform_instance.
 apply closedn_subst.
 - now rw forallb_rev.
 - rw closedn_subst_instance List.length_rev length_firstn length_skipn.
   eapply closed_upwards; [exact source_scoped|]. lia.
Qed.

(** The residual parameter telescope is the newest segment of the smashed
    original parameters. Its types are specialized by the fixed prefix. *)
Definition nested_uniform_context u nrec actual params :=
 subst_context (List.rev (firstn nrec actual)) 0
   (firstn #|skipn nrec actual| (subst_instance u (smash_context [] params))).
Theorem nested_uniform_context_length u nrec actual params :
 #|actual| = context_assumptions params ->
 #|nested_uniform_context u nrec actual params| = #|actual| - nrec.
Proof.
 intro count. unfold nested_uniform_context.
 rw subst_context_length length_firstn subst_instance_length smash_context_length.
 cbn. rw length_skipn -count. apply Nat.min_l. lia.
Qed.
Theorem nested_uniform_context_suffix_independent u nrec actual actual' params :
 #|actual| = #|actual'| -> firstn nrec actual = firstn nrec actual' ->
 nested_uniform_context u nrec actual params = nested_uniform_context u nrec actual' params.
Proof. intros count prefix. unfold nested_uniform_context. now rw !length_skipn count prefix. Qed.

(** Bind the changing parameters before instantiating the fixed prefix. This
    gives an ordinary constructor telescope in the original ambient context. *)
Definition nested_uniform_source nrec params s abstracted :=
 it_mkProd_or_LetIn (firstn (#|smash_context [] params| - nrec) (smash_context [] params)) s abstracted.

Lemma nested_uniform_context_instance_firstn u n (Γ : context) :
 subst_instance u (firstn n Γ) = firstn n (subst_instance u Γ).
Proof. induction Γ in n |- *; destruct n; cbn; [reflexivity|reflexivity|reflexivity|]. f_equal. exact (IHΓ n). Qed.

Theorem nested_uniform_source_instance u nrec actual params s abstracted :
 #|actual| = context_assumptions params ->
 nested_constructor_instance u (firstn nrec actual) (nested_uniform_source nrec params s abstracted) =
 it_mkProd_or_LetIn (nested_uniform_context u nrec actual params) (subst_instance u s)
   (nested_uniform_instance u nrec actual abstracted).
Proof.
 intro count. unfold nested_constructor_instance, nested_uniform_source,
   nested_uniform_context, nested_uniform_instance.
 rw subst_instance_it_mkProd_or_LetIn subst_it_mkProd_or_LetIn.
 rw nested_uniform_context_instance_firstn !length_firstn subst_instance_length
   !length_skipn !smash_context_length. cbn.
 rw -count (Nat.min_l (#|actual| - nrec) #|actual| ltac:(lia)) Nat.add_0_r. reflexivity.
Qed.

Theorem nested_uniform_source_scoped nrec params s abstracted :
 nrec <= #|smash_context [] params| ->
 closedn_ctx 0 (smash_context [] params) ->
 closedn #|smash_context [] params| abstracted ->
 closedn nrec (nested_uniform_source nrec params s abstracted).
Proof.
 intros bound params_scoped source_scoped.
 set (Γ := smash_context [] params) in *.
 assert (prefix_scoped : closedn_ctx nrec (firstn (#|Γ| - nrec) Γ)).
 { rw -(firstn_skipn (#|Γ| - nrec) Γ) in params_scoped.
   change (closedn_ctx 0 ((skipn (#|Γ| - nrec) Γ) ,,, firstn (#|Γ| - nrec) Γ) = true) in params_scoped.
   rw closedn_ctx_app in params_scoped. move/andP: params_scoped=> [_ suffix_scoped].
   cbn in suffix_scoped. rw length_skipn in suffix_scoped.
   replace (#|Γ| - (#|Γ| - nrec)) with nrec in suffix_scoped by lia.
   exact suffix_scoped. }
 unfold nested_uniform_source. change (closedn nrec (it_mkProd_or_LetIn (firstn (#|Γ| - nrec) Γ) s abstracted) = true).
 rw closedn_it_mkProd_or_LetIn prefix_scoped /= length_firstn
   (Nat.min_l (#|Γ| - nrec) #|Γ| ltac:(lia)).
 replace (nrec + (#|Γ| - nrec)) with #|Γ| by lia. exact source_scoped.
Qed.

(** Padding lets an existing full-substitution caller check the generic source:
    none of the changing actuals is used by the padded term. *)
Lemma nested_uniform_subst_padding nrec actual t :
 subst (List.rev actual) 0 (lift #|skipn nrec actual| 0 t) =
 subst (List.rev (firstn nrec actual)) 0 t.
Proof.
 replace (List.rev actual) with
   (List.rev (skipn nrec actual) ++ List.rev (firstn nrec actual))
   by (rw -List.rev_app_distr firstn_skipn; reflexivity).
 rw subst_app_decomp.
 have count : #|skipn nrec actual| =
   #|map (lift0 #|List.rev (firstn nrec actual)|) (List.rev (skipn nrec actual))|.
 { now rw length_map List.length_rev. }
 rw (@simpl_subst_k _ t 0 _ count). reflexivity.
Qed.

Theorem nested_uniform_padded_instance u nrec actual source :
 nested_constructor_instance u actual (lift #|skipn nrec actual| 0 source) =
 nested_constructor_instance u (firstn nrec actual) source.
Proof. unfold nested_constructor_instance. rw subst_instance_lift. apply nested_uniform_subst_padding. Qed.
