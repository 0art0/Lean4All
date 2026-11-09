(* Distributed under the terms of the MIT license. *)
(** Syntactic output of container specialization (Lamiaux et al., Section 3.1).
    Views record which parameters disappear and which nonrecursive captures
    become indices. They are explicit input, not an inference algorithm or a
    proof that the source declarations are typed. Original families precede
    specialized copies in the target block. No checker criterion is changed. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICLiftSubst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault PCUICWeakeningEnvTyp.
From MetaRocq.SetModel Require Import SupportedSpec.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Inductive nested_family_reference :=
| nested_original_family (index : nat)
| nested_copied_family (index : nat).
Definition nested_family_number originals reference :=
 match reference with nested_original_family i => i | nested_copied_family i => originals + i end.
Lemma nested_family_numbers_separate originals i j :
 i < originals -> nested_family_number originals (nested_original_family i) <>
 nested_family_number originals (nested_copied_family j).
Proof. cbn. lia. Qed.

Inductive nested_field_view :=
| nfv_constant (t : term)
| nfv_recursive (index : nat) (args : list term)
| nfv_container (container : inductive) (instance : Instance.t)
    (parameters captures indices : list term) (copy : nat)
| nfv_product (na : aname) (sA sB : sort) (A : term) (body : nested_field_view).

Fixpoint nested_field_source owner u view : term :=
 match view with
 | nfv_constant t => t
 | nfv_recursive i args => tInd (mkInd owner i) u args
 | nfv_container ind v parameters captures indices copy => tInd ind v (parameters ++ indices)
 | nfv_product na sA sB A body => tProd na sA sB A (nested_field_source owner u body)
 end.
Fixpoint nested_field_target owner u originals view : term :=
 match view with
 | nfv_constant t => t
 | nfv_recursive i args => tInd (mkInd owner i) u args
 | nfv_container ind v parameters captures indices copy =>
     tInd (mkInd owner (originals + copy)) u (captures ++ indices)
 | nfv_product na sA sB A body => tProd na sA sB A (nested_field_target owner u originals body)
 end.

(** Retained terms must mention neither the source block nor the new mutual
    block. In particular, a recursive actual parameter cannot be retained as
    an index. Closedness is checked at the current binder depth. *)
Definition nested_retained source target (Γ : context) t :=
 no_block_occ source Γ t && no_ind_occ target t.
Lemma nested_retained_target source target Γ t :
 nested_retained source target Γ t -> no_block_occ target Γ t.
Proof. unfold nested_retained, no_block_occ. move/andP=> [/andP [closed _] absent]. now apply/andP. Qed.

Section Output.
Context (source target : kername) (md : mutual_inductive_body) (originals : nat).
Inductive nested_field_valid (Γ : context) : nested_field_view -> Type :=
| nfv_valid_constant t : nested_retained source target Γ t -> nested_field_valid Γ (nfv_constant t)
| nfv_valid_recursive i args body :
    i < originals -> nth_error md.(ind_bodies) i = Some body ->
    #|args| = ind_realargs body -> All (nested_retained source target Γ) args ->
    nested_field_valid Γ (nfv_recursive i args)
| nfv_valid_container ind v parameters captures indices copy body :
    ind.(inductive_mind) <> source ->
    nth_error md.(ind_bodies) (originals + copy) = Some body ->
    #|captures ++ indices| = ind_realargs body ->
    All (nested_retained source target Γ) (captures ++ indices) ->
    nested_field_valid Γ (nfv_container ind v parameters captures indices copy)
| nfv_valid_product na sA sB A body :
    nested_retained source target Γ A ->
    nested_field_valid (vass na sA A :: Γ) body ->
    nested_field_valid Γ (nfv_product na sA sB A body).

Lemma nested_field_target_positive Σ Γ view : nested_field_valid Γ view ->
 positive_cstr_arg Σ target md Γ (nested_field_target target (abstract_ind_instance md) originals view).
Proof.
 induction 1; cbn.
 - apply pos_arg_closed. eapply nested_retained_target; eassumption.
 - eapply pos_arg_concl; [eassumption| |split; [reflexivity|eassumption]].
   eapply All_impl; [eassumption|]. intros t ht. constructor. exact (nested_retained_target source target Γ t ht).
 - eapply pos_arg_concl; [eassumption| |split; [reflexivity|eassumption]].
   eapply All_impl; [eassumption|]. intros t ht. constructor. exact (nested_retained_target source target Γ t ht).
 - apply pos_arg_ass; [eapply nested_retained_target; eassumption|assumption].
Qed.
Lemma nested_field_target_plain Γ view : nested_field_valid Γ view ->
 no_ind_occ target (nested_field_target target (abstract_ind_instance md) originals view) ||
 prod_ind_shape target (nested_field_target target (abstract_ind_instance md) originals view).
Proof.
 induction 1 as [Γ t ht | Γ i args body hi lookup len args_ok |
   Γ ind v parameters captures indices copy body foreign lookup len args_ok |
   Γ na sA sB A body hA valid IH]; cbn.
 - unfold nested_retained in ht. move/andP: ht=> [_ h]. now rw h.
 - now rw eqb_refl orb_true_r.
 - now rw eqb_refl orb_true_r.
 - unfold nested_retained in hA. move/andP: hA=> [_ h]. now rw h.
Qed.
End Output.

Inductive nested_constructor_view :=
| ncv_result (args : list term)
| ncv_argument (na : aname) (sA sB : sort) (field : nested_field_view) (rest : nested_constructor_view).
Fixpoint nested_constructor_target owner u originals result view : term :=
 match view with
 | ncv_result args => tInd (mkInd owner result) u args
 | ncv_argument na sA sB field rest => tProd na sA sB
     (nested_field_target owner u originals field)
     (nested_constructor_target owner u originals result rest)
 end.
Inductive nested_constructor_valid source target md originals (Γ : context) : nested_constructor_view -> Type :=
| ncv_valid_result args : All (nested_retained source target Γ) args ->
    nested_constructor_valid source target md originals Γ (ncv_result args)
| ncv_valid_argument na sA sB field rest :
    nested_field_valid source target md originals Γ field ->
    nested_constructor_valid source target md originals
      (vass na sA (nested_field_target target (abstract_ind_instance md) originals field) :: Γ) rest ->
    nested_constructor_valid source target md originals Γ (ncv_argument na sA sB field rest).
Theorem nested_constructor_target_positive source target md originals Σ Γ result view :
 nested_constructor_valid source target md originals Γ view ->
 positive_cstr Σ target md result Γ
   (nested_constructor_target target (abstract_ind_instance md) originals result view).
Proof.
 induction 1; cbn.
 - apply pos_concl. eapply All_impl; [eassumption|]. intros t ht. constructor. exact (nested_retained_target source target Γ t ht).
 - apply pos_ass; [eapply nested_field_target_positive; eassumption|assumption].
Qed.
Corollary nested_constructor_target_production {cf : checker_flags} {gc : GuardChecker} source target md originals Σ Γ result view :
 nested_constructor_valid source target md originals Γ view ->
 comparison_positive_constructor (cumulSpec0 typing) Σ target md result Γ
   (nested_constructor_target target (abstract_ind_instance md) originals result view).
Proof. intro valid. apply positive_constructor_is_comparison_nested. eapply nested_constructor_target_positive; eassumption. Qed.

(** Substitution preserves the capture/parameter distinction; under products
    it increments the de Bruijn cutoff. These equations do not supply a
    typing or validity theorem for the substituted view. *)
Fixpoint nested_field_subst values k view :=
 match view with
 | nfv_constant t => nfv_constant (subst values k t)
 | nfv_recursive i args => nfv_recursive i (map (subst values k) args)
 | nfv_container ind u parameters captures indices copy => nfv_container ind u
     (map (subst values k) parameters) (map (subst values k) captures) (map (subst values k) indices) copy
 | nfv_product na sA sB A body => nfv_product na sA sB (subst values k A) (nested_field_subst values (S k) body)
 end.
Lemma nested_field_source_subst owner u values k view :
 nested_field_source owner u (nested_field_subst values k view) = subst values k (nested_field_source owner u view).
Proof. induction view in k |- *; cbn; try reflexivity; [now rw map_app|now rw IHview]. Qed.
Lemma nested_field_target_subst owner u originals values k view :
 nested_field_target owner u originals (nested_field_subst values k view) =
 subst values k (nested_field_target owner u originals view).
Proof. induction view in k |- *; cbn; try reflexivity; [now rw map_app|now rw IHview]. Qed.

(** Constructor fields in outermost-first order, as consumed by [postel]. *)
Fixpoint nested_constructor_fields target u originals view : context :=
 match view with
 | ncv_result _ => []
 | ncv_argument na sA sB field rest =>
     vass na sA (nested_field_target target u originals field) ::
     nested_constructor_fields target u originals rest
 end.
Fixpoint nested_constructor_result view : list term :=
 match view with ncv_result args => args | ncv_argument _ _ _ _ rest => nested_constructor_result rest end.
Fixpoint nested_constructor_subst values k view :=
 match view with
 | ncv_result args => ncv_result (map (subst values k) args)
 | ncv_argument na sA sB field rest => ncv_argument na sA sB
     (nested_field_subst values k field) (nested_constructor_subst values (S k) rest)
 end.
Lemma nested_constructor_target_subst target u originals result values k view :
 nested_constructor_target target u originals result (nested_constructor_subst values k view) =
 subst values k (nested_constructor_target target u originals result view).
Proof.
 induction view in k |- *; cbn; [reflexivity|]. now rw nested_field_target_subst IHview.
Qed.

Lemma nested_constructor_fields_plain source target md originals Γ view :
 nested_constructor_valid source target md originals Γ view ->
 plain_tel target (nested_constructor_fields target (abstract_ind_instance md) originals view).
Proof.
 induction 1; cbn; [constructor|]. constructor; [|assumption].
 split; [reflexivity|]. intros _. eapply nested_field_target_plain; eassumption.
Qed.

Lemma nested_retained_source source target Γ t :
 nested_retained source target Γ t -> no_ind_occ source t.
Proof. unfold nested_retained, no_block_occ. move/andP=> [/andP [_ h] _]. exact h. Qed.
Lemma nested_field_target_removes_source source target md originals Γ view :
 source <> target -> nested_field_valid source target md originals Γ view ->
 no_ind_occ source (nested_field_target target (abstract_ind_instance md) originals view).
Proof.
 intro different. induction 1 as [Γ t ht | Γ i args body hi lookup len args_ok |
   Γ ind v parameters captures indices copy body foreign lookup len args_ok |
   Γ na sA sB A body hA valid IH]; cbn.
 - exact (nested_retained_source source target Γ t ht).
 - apply/andP; split.
   + destruct (eqb_spec source target); [contradiction|reflexivity].
   + apply All_forallb. eapply All_impl; [exact args_ok|].
     intros t ht. exact (nested_retained_source source target Γ t ht).
 - apply/andP; split.
   + destruct (eqb_spec source target); [contradiction|reflexivity].
   + apply All_forallb. eapply All_impl; [exact args_ok|].
     intros t ht. exact (nested_retained_source source target Γ t ht).
 - apply/andP; split; [exact (nested_retained_source source target Γ A hA)|exact IH].
Qed.

Lemma nested_retained_closed source target Γ t :
 nested_retained source target Γ t -> closedn #|Γ| t.
Proof. unfold nested_retained, no_block_occ. move/andP=> [/andP [h _] _]. exact h. Qed.
Theorem nested_field_target_scoped source target md originals Γ view :
 nested_field_valid source target md originals Γ view ->
 closedn #|Γ| (nested_field_target target (abstract_ind_instance md) originals view).
Proof.
 induction 1 as [Γ t ht | Γ i args body hi lookup len args_ok |
   Γ ind v parameters captures indices copy body foreign lookup len args_ok |
   Γ na sA sB A body hA valid IH]; cbn.
 - exact (nested_retained_closed source target Γ t ht).
 - apply All_forallb. eapply All_impl; [exact args_ok|].
   intros t ht. exact (nested_retained_closed source target Γ t ht).
 - apply All_forallb. eapply All_impl; [exact args_ok|].
   intros t ht. exact (nested_retained_closed source target Γ t ht).
 - apply/andP; split; [exact (nested_retained_closed source target Γ A hA)|exact IH].
Qed.
Theorem nested_constructor_target_scoped source target md originals Γ result view :
 nested_constructor_valid source target md originals Γ view ->
 closedn #|Γ| (nested_constructor_target target (abstract_ind_instance md) originals result view).
Proof.
 induction 1; cbn.
 - apply All_forallb. eapply All_impl; [eassumption|].
   intros t ht. exact (nested_retained_closed source target Γ t ht).
 - apply/andP; split; [eapply nested_field_target_scoped; eassumption|assumption].
Qed.
