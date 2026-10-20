(* Distributed under the terms of the MIT license. *)
(** Every kernel positivity derivation supplies a sufficient checker fuel. *)
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.PCUIC Require Import PCUICSize.
From MetaRocq.SafeChecker Require Import FuelSearch PCUICEqualityDec PCUICPositivityReduce PCUICPositivityCheck TemplateAnnotationCompleteness TemplateMetadataCompleteness.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Completeness.
Context (Σ : global_env_ext) (kn : kername) (md : mutual_inductive_body).

Lemma block_occurrence_complete Γ ind u args id
    (instance : u = abstract_ind_instance md)
    (declared : mdecl_at_i kn md id ind) (count : #|args| = ind_realargs id)
    (closed : All (no_block_occ kn Γ) args) :
  {result & check_block_occurrence kn md Γ ind u args = Some result}.
Proof.
  destruct declared as [mind lookup].
  unfold check_block_occurrence.
  destruct (computable_eq_dec u (abstract_ind_instance md)) as [same_instance|different]; [|contradiction].
  destruct (computable_eq_dec ind.(inductive_mind) kn) as [same_name|different]; [|contradiction].
  eapply from_some_some; [exact lookup|]. intro found.
  destruct (computable_eq_dec #|args| (ind_realargs id)) as [same_length|different]; [|contradiction].
  assert (all_closed : forallb (no_block_occ kn Γ) args = true) by (now apply All_forallb).
  destruct (computable_eq_dec (forallb (no_block_occ kn Γ) args) true) as [yes|no]; [|contradiction].
  eexists. reflexivity.
Qed.

(** One step of reduction before a type the checker accepts: the checker
    either finds the type closed or computes that very step. *)
Lemma positive_step_complete {Γ t u} (step : positivity_step Σ Γ t u) :
  eventually (fun fuel => {result & check_positive_arg Σ kn md fuel Γ u = Some result}) ->
  eventually (fun fuel => {result & check_positive_arg Σ kn md fuel Γ t = Some result}).
Proof.
  intros [bound complete]. exists (S bound). intros fuel enough.
  destruct fuel as [|fuel]; [lia|]. cbn [check_positive_arg].
  destruct (computable_eq_dec (no_block_occ kn Γ t) true); [eexists; reflexivity|].
  pose proof (step_shape Σ Γ t u step) as shape.
  destruct t; try contradiction shape; cbv beta zeta iota.
  1: { pose proof (let_step_inv Σ Γ _ _ _ _ _ _ _ step) as ->.
    destruct (complete fuel ltac:(lia)) as [result found]. unfold subst1 in found.
    rw found. eexists. reflexivity. }
  all: pose proof (head_reduct_finds Σ Γ _ _ step) as computed.
  all: destruct (inspect _) as [[u'|] reduct];
    assert (same := eq_trans (eq_sym reduct) computed); [|discriminate same].
  all: injection same as ->; destruct (complete fuel ltac:(lia)) as [result found];
      rw found; eexists; reflexivity.
Qed.

Lemma positive_reduction_complete {Γ t u} (red : positivity_reduction Σ Γ t u) :
  eventually (fun fuel => {result & check_positive_arg Σ kn md fuel Γ u = Some result}) ->
  eventually (fun fuel => {result & check_positive_arg Σ kn md fuel Γ t = Some result}).
Proof.
  induction red; [exact id|]. intro complete. exact (positive_step_complete p (IHred complete)).
Qed.

Theorem positive_argument_complete {Γ t} (positive : positive_cstr_arg Σ kn md Γ t) :
  eventually (fun fuel => {result & check_positive_arg Σ kn md fuel Γ t = Some result}).
Proof.
  induction positive.
  - exists 1. intros fuel enough. destruct fuel as [|fuel]; [lia|].
    cbn [check_positive_arg].
    destruct (computable_eq_dec (no_block_occ kn Γ ty) true); [eexists; reflexivity|contradiction].
  - exists 1. intros fuel enough. destruct fuel as [|fuel]; [lia|].
    cbn [check_positive_arg].
    destruct (computable_eq_dec (no_block_occ kn Γ (tInd ind (abstract_ind_instance md) l)) true);
      [eexists; reflexivity|].
    destruct (block_occurrence_complete Γ ind (abstract_ind_instance md) l idecl
      eq_refl m e a) as [result found]. rw found. destruct result as [id [count [no_occ [declared inst]]]].
    eexists. reflexivity.
  - destruct IHpositive as [bound complete]. exists (S bound). intros fuel enough.
    destruct fuel as [|fuel]; [lia|]. cbn [check_positive_arg].
    destruct (computable_eq_dec (no_block_occ kn Γ (tLetIn na s b ty ty' T)) true); [eexists; reflexivity|].
    destruct (complete fuel ltac:(lia)) as [result found]. rw found. eexists. reflexivity.
  - destruct IHpositive as [bound complete]. exists (S bound). intros fuel enough.
    destruct fuel as [|fuel]; [lia|]. cbn [check_positive_arg].
    destruct (computable_eq_dec (no_block_occ kn Γ (tProd na sA sB ty ty')) true); [eexists; reflexivity|].
    destruct (computable_eq_dec (no_block_occ kn Γ ty) true); [|contradiction].
    destruct (complete fuel ltac:(lia)) as [result found]. rw found. eexists. reflexivity.
- exact (positive_reduction_complete p IHpositive).
Qed.

Theorem positive_constructor_complete {i Γ t} (positive : positive_cstr Σ kn md i Γ t) :
  eventually (fun fuel => {result & check_positive_cstr Σ kn md fuel i Γ t = Some result}).
Proof.
  induction positive.
  - exists 1. intros fuel enough. destruct fuel as [|fuel]; [lia|].
    cbn [check_positive_cstr].
    destruct (computable_eq_dec (mkInd kn i) (mkInd kn i)); [|contradiction].
    destruct (computable_eq_dec (abstract_ind_instance md) (abstract_ind_instance md)); [|contradiction].
    assert (all_closed : forallb (no_block_occ kn Γ) l = true) by (now apply All_forallb).
    destruct (computable_eq_dec (forallb (no_block_occ kn Γ) l) true); [|contradiction].
    eexists. reflexivity.
  - destruct IHpositive as [bound complete]. exists (S bound). intros fuel enough.
    destruct fuel as [|fuel]; [lia|]. cbn [check_positive_cstr].
    destruct (complete fuel ltac:(lia)) as [result found]. rw found. eexists. reflexivity.
  - destruct (eventually_pair _ _ (positive_argument_complete p) IHpositive)
      as [bound complete].
    exists (S bound). intros fuel enough. destruct fuel as [|fuel]; [lia|].
    destruct (complete fuel ltac:(lia)) as [[argument found_argument] [body found_body]].
    cbn [check_positive_cstr]. rw found_argument found_body. eexists. reflexivity.
Qed.

Theorem constructor_positivity_complete i cd
    (positive : positive_cstr Σ kn md i [] cd.(cstr_type)) :
  eventually (fun fuel => {result & check_constructor_positive Σ kn md fuel i cd = Some result}).
Proof. exact (positive_constructor_complete positive). Qed.
End Completeness.
(** Squashed positivity supplies termination for certificate search. *)
Definition positive_argument_unsquash Σ kn md Γ t
    (positive : ∥ positive_cstr_arg Σ kn md Γ t ∥) : positive_cstr_arg Σ kn md Γ t.
Proof.
  pose (run := fun fuel => check_positive_arg Σ kn md fuel Γ t).
  assert (terminates : defined (search_fuel run)).
  { destruct positive as [p]. destruct (positive_argument_complete Σ kn md p) as [bound enough].
    apply search_fuel_defined. exists bound. intros fuel ge.
    destruct (enough fuel ge) as [result found]. now exists result. }
  exact (value (search_fuel run) terminates).
Defined.
Definition positive_constructor_unsquash Σ kn md i Γ t
    (positive : ∥ positive_cstr Σ kn md i Γ t ∥) : positive_cstr Σ kn md i Γ t.
Proof.
  pose (run := fun fuel => check_positive_cstr Σ kn md fuel i Γ t).
  assert (terminates : defined (search_fuel run)).
  { destruct positive as [p]. destruct (positive_constructor_complete Σ kn md p) as [bound enough].
    apply search_fuel_defined. exists bound. intros fuel ge.
    destruct (enough fuel ge) as [result found]. now exists result. }
  exact (value (search_fuel run) terminates).
Defined.
