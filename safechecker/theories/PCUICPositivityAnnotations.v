(* Distributed under the terms of the MIT license. *)
(** Positivity through reconstruction of erased annotations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICLiftSubst PCUICClosed PCUICTyping PCUICUnivSubst.
From MetaRocq.SafeChecker Require Import PCUICPositivityPreservation PCUICPositivityPrefix PCUICConstructorType.
From MetaRocq.SafeChecker Require Export PCUICPositivitySkeleton.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Transport.
Context {cf : checker_flags} (Σ : global_env_ext).

(** Definition values need not be free of recursive occurrences: lift
    erasure is preserved when both values are substituted. The target may
    have fewer lifts than the source: a dropped lift is read through, as
    [pos_arg_up] does, and a kept one is read through on both sides. *)
Theorem positive_argument_annotation_transport kn md Γ t
    (positive : positive_cstr_arg Σ kn md Γ t) :
  forall Γ' t', lift_erasure t t' -> closedn #|Γ'| t' ->
    positive_cstr_arg Σ kn md Γ' t'.
Proof.
  induction positive; intros Γ' t' same closed.
  - apply pos_arg_closed.
    exact (same_annotations_block_absence kn Γ Γ' ty t' (lift_erasure_skeleton _ _ same) closed i).
  - destruct (lift_erasure_ind_inv _ _ _ _ same) as [l' [-> args]].
    apply pos_arg_concl with (idecl := idecl).
    + now rw -(All2_length args).
    + eapply lift_erasure_arguments; [exact args|exact closed|exact a].
    + exact m.
  - destruct (lift_erasure_letin_full_inv _ _ _ _ _ _ _ same) as [s1 [b1 [A1 [u1 [T1 [-> [values [_ bodies]]]]]]]].
    apply pos_arg_let. apply IHpositive.
    + apply lift_erasure_subst; [now repeat constructor|exact bodies].
    + cbn in closed. move/andP: closed=> [/andP [/andP [value tyclosed] body] cache].
      apply closedn_subst0; [cbn; now rw value|cbn; now rw Nat.add_1_r].
  - destruct (lift_erasure_prod_inv _ _ _ _ _ _ same) as [sA1 [sB1 [A1 [B1 [-> [types bodies]]]]]].
    cbn in closed. move/andP: closed=> [domain body].
    apply pos_arg_ass.
    + exact (same_annotations_block_absence kn Γ Γ' ty A1 (lift_erasure_skeleton _ _ types) domain i).
    + apply IHpositive; [exact bodies|exact body].
  - change (positivity_reduction Σ Γ ty ty') in p.
    destruct (lift_erasure_reduction_simulation Σ Γ Γ' ty ty' t' p same) as [u' [red' eu]].
    eapply pos_arg_red; [exact red'|].
    apply IHpositive; [exact eu|].
    exact (positivity_reduction_closed Σ Γ' t' u' red' _ closed).
  - destruct (lift_erasure_up_inv _ _ _ _ same) as [dropped|[r [r' [A1 [-> kept]]]]].
    + exact (IHpositive _ _ dropped closed).
    + apply pos_arg_up. apply IHpositive; [exact kept|exact closed].
Qed.

Theorem positive_constructor_annotation_transport kn md i Γ t
    (positive : positive_cstr Σ kn md i Γ t) :
  forall Γ' t', lift_erasure t t' -> closedn #|Γ'| t' ->
    positive_cstr Σ kn md i Γ' t'.
Proof.
  induction positive; intros Γ' t' same closed.
  - destruct (lift_erasure_ind_inv _ _ _ _ same) as [l' [-> args]].
    apply pos_concl. eapply lift_erasure_arguments; [exact args|exact closed|exact a].
  - destruct (lift_erasure_letin_full_inv _ _ _ _ _ _ _ same) as [s1 [b1 [A1 [u1 [T1 [-> [values [_ bodies]]]]]]]].
    apply pos_let. apply IHpositive.
    + apply lift_erasure_subst; [now repeat constructor|exact bodies].
    + cbn in closed. move/andP: closed=> [/andP [/andP [value tyclosed] body] cache].
      apply closedn_subst0; [cbn; now rw value|cbn; now rw Nat.add_1_r].
  - destruct (lift_erasure_prod_inv _ _ _ _ _ _ same) as [sA1 [sB1 [A1 [B1 [-> [types bodies]]]]]].
    cbn in closed. move/andP: closed=> [domain body].
    apply pos_ass.
    + exact (positive_argument_annotation_transport kn md Γ ty p Γ' A1 types domain).
    + apply IHpositive; [exact bodies|exact body].
Qed.

(** Unlike equality of declaration fields, this relation allows all hidden
    term annotations and declaration sorts to be reconstructed, and lifts to
    be removed. *)
Definition same_annotation_fields :=
  All2 (fun d d' : context_decl =>
    (d.(decl_name) = d'.(decl_name)) *
    (body_erasure d d' * lift_erasure d.(decl_type) d'.(decl_type))).

Lemma same_annotation_fields_shape Δ Δ' (fields : same_annotation_fields Δ Δ') :
  same_context_definition_shape Δ Δ'.
Proof.
  eapply All2_impl; [exact fields|]. intros d d' [names [values types]].
  unfold body_erasure in values.
  destruct d.(decl_body), d'.(decl_body); cbn in values |- *; easy.
Qed.

Lemma same_annotation_fields_refl Δ : same_annotation_fields Δ Δ.
Proof.
  apply All2_refl. intros d. split; [reflexivity|]. split; [|apply lift_erasure_refl].
  unfold body_erasure. destruct (decl_body d); [apply lift_erasure_refl|exact I].
Qed.

Lemma same_annotation_telescope Δ Δ' (fields : same_annotation_fields Δ Δ') :
  forall s s' t t', lift_erasure t t' ->
    lift_erasure (it_mkProd_or_LetIn Δ s t) (it_mkProd_or_LetIn Δ' s' t').
Proof.
  induction fields as [|d d' Δ Δ' [names [values types]] fields ih]; intros s s' t t' same.
  - exact same.
  - rw !it_mkProd_or_LetIn_cons. apply ih.
    unfold body_erasure in values.
    destruct d as [na [b|] A sd], d' as [na' [b'|] A' sd'];
      cbn in names, values, types |- *; try easy; subst; now constructor.
Qed.

Lemma same_annotation_canonical u kn i params args params' args' values values' s s'
    (parameters : same_annotation_fields params params')
    (arguments : same_annotation_fields args args')
    (indices : All2 lift_erasure values values') :
  lift_erasure
    (cstr_canonical u kn i params args values s)
    (cstr_canonical u kn i params' args' values' s').
Proof.
  unfold cstr_canonical. apply same_annotation_telescope; [exact parameters|].
  apply same_annotation_telescope; [exact arguments|].
  constructor.
  rw -(All2_length arguments)
    -(same_context_definition_shape_variables _ _ _ (same_annotation_fields_shape _ _ parameters)).
  apply All2_app; [apply All2_refl; apply lift_erasure_refl|exact indices].
Qed.

Theorem positive_canonical_annotation_transport kn source target i params args params' args'
    values values' s s'
    (universes : source.(ind_universes) = target.(ind_universes))
    (arities : All2 (fun b b' => ind_realargs b = ind_realargs b') source.(ind_bodies) target.(ind_bodies))
    (parameters : same_annotation_fields params params')
    (arguments : same_annotation_fields args args')
    (indices : All2 lift_erasure values values')
    (closed : closedn 0 (cstr_canonical (abstract_ind_instance target) kn i params' args' values' s'))
    (positive : positive_cstr Σ kn source i []
      (cstr_canonical (abstract_ind_instance source) kn i params args values s)) :
  positive_cstr Σ kn target i []
    (cstr_canonical (abstract_ind_instance target) kn i params' args' values' s').
Proof.
  pose proof (transported := positive_constructor_block_transport Σ kn source target universes arities
    _ _ _ positive [] eq_refl).
  eapply positive_constructor_annotation_transport; [exact transported| |exact closed].
  assert (instance : abstract_ind_instance source = abstract_ind_instance target).
  { unfold abstract_ind_instance. now rw universes. }
  rw instance. exact (same_annotation_canonical _ _ _ _ _ _ _ _ _ _ _ parameters arguments indices).
Qed.
(** Reannotating the parameter telescope of one block. The parameters'
    values must keep their skeletons: positivity reduces, and a changed value
    can change whether a field is positive. *)
Corollary positive_canonical_parameter_reannotation kn md i params params' args indices s
    (parameters : same_annotation_fields params params')
    (target_closed : closedn 0
      (cstr_canonical (abstract_ind_instance md) kn i params' args indices s))
    (positive : positive_cstr Σ kn md i []
      (cstr_canonical (abstract_ind_instance md) kn i params args indices s)) :
  positive_cstr Σ kn md i []
    (cstr_canonical (abstract_ind_instance md) kn i params' args indices s).
Proof.
  eapply positive_canonical_annotation_transport;
    [reflexivity| |exact parameters|apply same_annotation_fields_refl|
     apply All2_refl; apply lift_erasure_refl|exact target_closed|exact positive].
  apply All2_refl. intros. reflexivity.
Qed.
End Transport.
