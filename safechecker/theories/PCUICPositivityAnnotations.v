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

(** Definition values need not be free of recursive occurrences: matching
    computational annotations is preserved when both values are substituted. *)
Theorem positive_argument_annotation_transport kn md Γ t
    (positive : positive_cstr_arg Σ kn md Γ t) :
  forall Γ' t', same_computational_annotations t t' -> closedn #|Γ'| t' ->
    positive_cstr_arg Σ kn md Γ' t'.
Proof.
  induction positive; intros Γ' t' same closed.
  - apply pos_arg_closed. exact (same_annotations_block_absence kn Γ Γ' ty t' same closed i).
  - destruct t'; cbn in same; try discriminate.
    unfold same_computational_annotations in same; cbn in same.
    injection same as names instances arguments. rw -names -instances.
    apply pos_arg_concl with (idecl := idecl).
    + pose proof (counts := f_equal (@List.length term) arguments).
      rw !length_map in counts. now rw -counts.
    + eapply same_annotations_arguments; [exact arguments|exact closed|exact a].
    + exact m.
  - destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
    injection same as names values types bodies.
    apply pos_arg_let. apply IHpositive.
    + apply same_annotations_subst; [cbn; now rw values|exact bodies].
    + cbn in closed. move/andP: closed=> [/andP [/andP [value tyclosed] body] cache].
      apply closedn_subst0; [cbn; now rw value|cbn; now rw Nat.add_1_r].
  - destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
    injection same as names types bodies.
    cbn in closed. move/andP: closed=> [domain body].
    apply pos_arg_ass.
    + exact (same_annotations_block_absence kn Γ Γ' ty t'1 types domain i).
    + apply IHpositive; [exact bodies|exact body].
  - change (positivity_reduction Σ Γ ty ty') in p.
    destruct (skeleton_reduction_simulation Σ Γ Γ' ty ty' p t' same) as [u' [red' eu]].
    eapply pos_arg_red; [exact red'|].
    apply IHpositive; [exact eu|].
    exact (positivity_reduction_closed Σ Γ' t' u' red' _ closed).
Qed.

Theorem positive_constructor_annotation_transport kn md i Γ t
    (positive : positive_cstr Σ kn md i Γ t) :
  forall Γ' t', same_computational_annotations t t' -> closedn #|Γ'| t' ->
    positive_cstr Σ kn md i Γ' t'.
Proof.
  induction positive; intros Γ' t' same closed.
  - destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
    injection same as names instances arguments. rw -names -instances.
    apply pos_concl. eapply same_annotations_arguments; [exact arguments|exact closed|exact a].
  - destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
    injection same as names values types bodies.
    apply pos_let. apply IHpositive.
    + apply same_annotations_subst; [cbn; now rw values|exact bodies].
    + cbn in closed. move/andP: closed=> [/andP [/andP [value tyclosed] body] cache].
      apply closedn_subst0; [cbn; now rw value|cbn; now rw Nat.add_1_r].
  - destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
    injection same as names types bodies.
    cbn in closed. move/andP: closed=> [domain body].
    apply pos_ass.
    + exact (positive_argument_annotation_transport kn md Γ ty p Γ' t'1 types domain).
    + apply IHpositive; [exact bodies|exact body].
Qed.

(** Unlike equality of declaration fields, this relation allows all hidden
    term annotations and declaration sorts to be reconstructed. *)
Definition same_annotation_fields :=
  All2 (fun d d' : context_decl =>
    (d.(decl_name) = d'.(decl_name)) *
    ((option_map annotation_skeleton d.(decl_body) = option_map annotation_skeleton d'.(decl_body)) *
     same_computational_annotations d.(decl_type) d'.(decl_type))).

Lemma same_annotation_fields_shape Δ Δ' (fields : same_annotation_fields Δ Δ') :
  same_context_definition_shape Δ Δ'.
Proof.
  eapply All2_impl; [exact fields|]. intros d d' [names [values types]].
  destruct d.(decl_body), d'.(decl_body); cbn in values |- *; easy.
Qed.

Lemma same_annotation_fields_refl Δ : same_annotation_fields Δ Δ.
Proof. apply All2_refl. intros d. repeat split; reflexivity. Qed.

Lemma same_annotation_telescope Δ Δ' (fields : same_annotation_fields Δ Δ') :
  forall s s' t t', same_computational_annotations t t' ->
    same_computational_annotations
      (it_mkProd_or_LetIn Δ s t) (it_mkProd_or_LetIn Δ' s' t').
Proof.
  induction fields as [|d d' Δ Δ' [names [values types]] fields ih]; intros s s' t t' same.
  - exact same.
  - rw !it_mkProd_or_LetIn_cons. apply ih.
    destruct d as [na [b|] A sd], d' as [na' [b'|] A' sd'];
      cbn in names, values, types; try discriminate;
      unfold same_computational_annotations in *; cbn; rw names types same;
      [injection values as values; now rw values|reflexivity].
Qed.

Lemma same_annotation_canonical u kn i params args params' args' values values' s s'
    (parameters : same_annotation_fields params params')
    (arguments : same_annotation_fields args args')
    (indices : map annotation_skeleton values = map annotation_skeleton values') :
  same_computational_annotations
    (cstr_canonical u kn i params args values s)
    (cstr_canonical u kn i params' args' values' s').
Proof.
  unfold cstr_canonical. apply same_annotation_telescope; [exact parameters|].
  apply same_annotation_telescope; [exact arguments|].
  unfold same_computational_annotations. cbn. rw !map_app.
  rw -(All2_length arguments)
    -(same_context_definition_shape_variables _ _ _ (same_annotation_fields_shape _ _ parameters)) indices.
  reflexivity.
Qed.

Theorem positive_canonical_annotation_transport kn source target i params args params' args'
    values values' s s'
    (universes : source.(ind_universes) = target.(ind_universes))
    (arities : All2 (fun b b' => ind_realargs b = ind_realargs b') source.(ind_bodies) target.(ind_bodies))
    (parameters : same_annotation_fields params params')
    (arguments : same_annotation_fields args args')
    (indices : map annotation_skeleton values = map annotation_skeleton values')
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
    [reflexivity| |exact parameters|apply same_annotation_fields_refl|reflexivity
    |exact target_closed|exact positive].
  apply All2_refl. intros. reflexivity.
Qed.
End Transport.
