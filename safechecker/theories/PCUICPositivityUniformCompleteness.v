(* Distributed under the terms of the MIT license. *)
(** A positivity derivation supplies one bound for all reconstructed annotations. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICSize
  PCUICClosed PCUICLiftSubst PCUICPositivityReduction.
From MetaRocq.SafeChecker Require Import PCUICEqualityDec PCUICPositivityReduce
  PCUICPositivityCheck PCUICPositivityCompleteness PCUICPositivityAnnotations
  PCUICPositivityPreservation TemplateAnnotationCompleteness TemplateMetadataCompleteness TemplateIndCheck.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma positive_step_complete_at Σ kn md fuel Γ t u (step : positivity_step Σ Γ t u)
    (ready : {result & check_positive_arg Σ kn md fuel Γ u = Some result}) :
  {result & check_positive_arg Σ kn md (S fuel) Γ t = Some result}.
Proof.
  cbn [check_positive_arg].
  destruct (computable_eq_dec (no_block_occ kn Γ t) true); [eexists; reflexivity|].
  pose proof (shape := step_shape Σ Γ t u step).
  destruct t; try contradiction shape; cbv beta zeta iota.
  1: { pose proof (let_step_inv Σ Γ _ _ _ _ _ _ _ step) as ->.
    destruct ready as [result found]. unfold subst1 in found.
    rw found. eexists. reflexivity. }
  all: pose proof (computed := head_reduct_finds Σ Γ _ _ step).
  all: destruct (inspect _) as [[u'|] reduct];
    assert (same := eq_trans (eq_sym reduct) computed); [|discriminate same].
  all: injection same as ->; destruct ready as [result found];
    rw found; eexists; reflexivity.
Qed.

Section Completeness.
Context {cf : checker_flags} (Σ : global_env_ext) (kn : kername) (md : mutual_inductive_body).

Definition uniform_positive_argument (t : term) : Type :=
  eventually (fun fuel => forall target,
    md.(ind_universes) = target.(ind_universes) ->
    All2 (fun b b' => ind_realargs b = ind_realargs b') md.(ind_bodies) target.(ind_bodies) ->
    forall Γ' t', same_computational_annotations t t' -> closedn #|Γ'| t' ->
    {result & check_positive_arg Σ kn target fuel Γ' t' = Some result}).

Definition uniform_positive_constructor i (t : term) : Type :=
  eventually (fun fuel => forall target,
    md.(ind_universes) = target.(ind_universes) ->
    All2 (fun b b' => ind_realargs b = ind_realargs b') md.(ind_bodies) target.(ind_bodies) ->
    forall Γ' t', same_computational_annotations t t' -> closedn #|Γ'| t' ->
    {result & check_positive_cstr Σ kn target fuel i Γ' t' = Some result}).

Lemma positive_reduction_uniform Γ t u (red : positivity_reduction Σ Γ t u) :
  uniform_positive_argument u -> uniform_positive_argument t.
Proof.
  induction red as [t|t u v step red ih]; [exact id|]. intro ready.
  destruct (ih ready) as [bound complete]. exists (S bound).
  intros fuel enough target universes arities Γ' t' same closed.
  destruct fuel as [|fuel]; [lia|].
  destruct (skeleton_step_simulation Σ Γ Γ' t u step t' same) as [u' [step' related]].
  eapply positive_step_complete_at; [exact step'|].
  apply (complete fuel ltac:(lia) target universes arities Γ' u' related).
  exact (positivity_step_closed Σ Γ' t' u' step' _ closed).
Qed.

Theorem positive_argument_uniform_complete Γ t (positive : positive_cstr_arg Σ kn md Γ t) :
  uniform_positive_argument t.
Proof.
  induction positive.
  - exists 1. intros fuel enough target universes arities Γ' t' same closed.
    destruct fuel; [lia|].
    pose proof (absent := same_annotations_block_absence kn Γ Γ' ty t' same closed i).
    cbn [check_positive_arg]. destruct (computable_eq_dec (no_block_occ kn Γ' t') true);
      [eexists; reflexivity|contradiction].
  - exists 1. intros fuel enough target universes arities Γ' t' same closed.
    destruct fuel; [lia|]. destruct t'; unfold same_computational_annotations in same;
      cbn in same; try discriminate. injection same as names instances arguments.
    rw -names -instances in closed |- *.
     cbn [check_positive_arg].
    destruct (computable_eq_dec (no_block_occ kn Γ' (tInd ind (abstract_ind_instance md) args)) true);
      [eexists; reflexivity|].
    destruct (positive_block_lookup kn md target arities ind idecl m)
      as [body [count declared]].
    assert (instance : abstract_ind_instance md = abstract_ind_instance target).
    { unfold abstract_ind_instance. now rw universes. }
    assert (lengths : #|args| = ind_realargs body).
    { pose proof (lengths := f_equal (@List.length term) arguments).
      rw !length_map in lengths. now rw -lengths -count. }
    pose proof (absent := same_annotations_arguments kn Γ Γ' l args arguments closed a).
    destruct (block_occurrence_complete kn target Γ' ind _ args body instance declared lengths absent)
      as [result found]. rw found. destruct result as [body' [count' [absent' [declared' instance']]]].
    eexists. reflexivity.
  - destruct IHpositive as [bound complete]. exists (S bound).
    intros fuel enough target universes arities Γ' t' same closed. destruct fuel; [lia|].
    destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
    injection same as names values types bodies.
    cbn in closed. move/andP: closed=> [/andP [/andP [value tyclosed] body] cache].
    assert (sub_same : same_computational_annotations (subst0 [b] ty') (subst0 [t'1] t'3)).
    { apply same_annotations_subst; [cbn; now rw values|exact bodies]. }
    assert (sub_closed : closedn #|Γ'| (subst0 [t'1] t'3)).
    { apply closedn_subst0; [cbn; now rw value|cbn; now rw Nat.add_1_r]. }
    destruct (complete fuel ltac:(lia) target universes arities Γ' _ sub_same sub_closed)
      as [result found].
    cbn [check_positive_arg]. destruct computable_eq_dec; [eexists; reflexivity|].
    rw found. eexists. reflexivity.
  - destruct IHpositive as [bound complete]. exists (S bound).
    intros fuel enough target universes arities Γ' t' same closed. destruct fuel; [lia|].
    destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
    injection same as names types bodies.
    cbn in closed. move/andP: closed=> [domain body].
    pose proof (absent := same_annotations_block_absence kn Γ Γ' ty t'1 types domain i).
    destruct (complete fuel ltac:(lia) target universes arities
      (Γ' ,, vass na0 sA0 t'1) t'2 bodies body) as [result found].
    cbn [check_positive_arg]. destruct computable_eq_dec; [eexists; reflexivity|].
    destruct (computable_eq_dec (no_block_occ kn Γ' t'1) true); [|contradiction].
    rw found. eexists. reflexivity.
  - exact (positive_reduction_uniform _ _ _ p IHpositive).
Qed.

Theorem positive_constructor_uniform_complete i Γ t (positive : positive_cstr Σ kn md i Γ t) :
  uniform_positive_constructor i t.
Proof.
  induction positive.
  - exists 1. intros fuel enough target universes arities Γ' t' same closed.
    destruct fuel; [lia|]. destruct t'; unfold same_computational_annotations in same;
      cbn in same; try discriminate. injection same as names instances arguments.
    rw -names -instances in closed |- *.

    assert (instance : abstract_ind_instance md = abstract_ind_instance target).
    { unfold abstract_ind_instance. now rw universes. }
    pose proof (absent := same_annotations_arguments kn Γ Γ' l args arguments closed a).
    assert (all_absent : forallb (no_block_occ kn Γ') args = true) by (now apply All_forallb).
    cbn [check_positive_cstr].
    destruct (computable_eq_dec (mkInd kn i) (mkInd kn i)); [|contradiction].
    destruct (computable_eq_dec (abstract_ind_instance md) (abstract_ind_instance target)); [|contradiction].
    destruct (computable_eq_dec (forallb (no_block_occ kn Γ') args) true); [|contradiction].
    eexists. reflexivity.
  - destruct IHpositive as [bound complete]. exists (S bound).
    intros fuel enough target universes arities Γ' t' same closed. destruct fuel; [lia|].
    destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
    injection same as names values types bodies.
    cbn in closed. move/andP: closed=> [/andP [/andP [value tyclosed] body] cache].
    assert (sub_same : same_computational_annotations (subst0 [b] ty') (subst0 [t'1] t'3)).
    { apply same_annotations_subst; [cbn; now rw values|exact bodies]. }
    assert (sub_closed : closedn #|Γ'| (subst0 [t'1] t'3)).
    { apply closedn_subst0; [cbn; now rw value|cbn; now rw Nat.add_1_r]. }
    destruct (complete fuel ltac:(lia) target universes arities Γ' _ sub_same sub_closed)
      as [result found]. cbn [check_positive_cstr]. rw found. eexists. reflexivity.
  - destruct (positive_argument_uniform_complete _ _ p) as [arg_bound arguments].
    destruct IHpositive as [body_bound bodies_ready]. exists (S (Nat.max arg_bound body_bound)).
    intros fuel enough target universes arities Γ' t' same closed. destruct fuel; [lia|].
    destruct t'; unfold same_computational_annotations in same; cbn in same; try discriminate.
    injection same as names types bodies.
    cbn in closed. move/andP: closed=> [domain body].
    destruct (arguments fuel ltac:(lia) target universes arities Γ' t'1 types domain)
      as [arg found_arg].
    destruct (bodies_ready fuel ltac:(lia) target universes arities
      (Γ' ,, vass na0 sA0 t'1) t'2 bodies body) as [result found].
    cbn [check_positive_cstr]. rw found_arg found. eexists. reflexivity.
Qed.
End Completeness.

(** One bound works for the full list, even when the reconstructed block and
    constructor annotations depend on the recovery fuel. *)
Theorem check_positives_uniform_complete {cf : checker_flags} Σ kn md i cds
    (positive : All (fun cd => positive_cstr Σ kn md i [] cd.(cstr_type)) cds) :
  eventually (fun fuel => forall target,
    md.(ind_universes) = target.(ind_universes) ->
    All2 (fun b b' => ind_realargs b = ind_realargs b') md.(ind_bodies) target.(ind_bodies) ->
    forall cds', All2 (fun original rebuilt =>
      same_computational_annotations original.(cstr_type) rebuilt.(cstr_type) *
      closedn 0 rebuilt.(cstr_type)) cds cds' ->
    {result & check_positives Σ kn target fuel i cds' = Some result}).
Proof.
  induction positive as [|cd cds head tail ih].
  - exists 0. intros fuel enough target universes arities cds' shapes.
    depelim shapes. eexists. reflexivity.
  - destruct (positive_constructor_uniform_complete Σ kn md i [] _ head)
      as [head_bound head_complete].
    destruct ih as [tail_bound tail_complete].
    exists (Nat.max head_bound tail_bound).
    intros fuel enough target universes arities cds' shapes.
    depelim shapes.
    match goal with h : same_computational_annotations _ _ * _ |- _ =>
      destruct h as [same closed]
    end.
    destruct (head_complete fuel ltac:(lia) target universes arities [] _ same closed)
      as [head_result found_head].
    destruct (tail_complete fuel ltac:(lia) target universes arities _ shapes)
      as [tail_result found_tail].
    cbn [check_positives]. unfold check_constructor_positive. rw found_head found_tail.
    eexists. reflexivity.
Qed.
