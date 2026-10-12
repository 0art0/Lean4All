(* Distributed under the terms of the MIT license. *)
(** Every kernel positivity derivation supplies a sufficient checker fuel. *)
From Partial Require Import Util Partial.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping.
From MetaRocq.SafeChecker Require Import FuelSearch PCUICEqualityDec PCUICPositivityCheck TemplateAnnotationCompleteness TemplateMetadataCompleteness.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Completeness.
Context (kn : kername) (md : mutual_inductive_body).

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

Theorem positive_argument_complete {Γ t} (positive : positive_cstr_arg kn md Γ t) :
  eventually (fun fuel => {result & check_positive_arg kn md fuel Γ t = Some result}).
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
Qed.

Theorem positive_constructor_complete {i Γ t} (positive : positive_cstr kn md i Γ t) :
  eventually (fun fuel => {result & check_positive_cstr kn md fuel i Γ t = Some result}).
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
    (positive : positive_cstr kn md i [] cd.(cstr_type)) :
  eventually (fun fuel => {result & check_constructor_positive kn md fuel i cd = Some result}).
Proof. exact (positive_constructor_complete positive). Qed.
End Completeness.
(** Squashed positivity supplies termination for certificate search. *)
Definition positive_argument_unsquash kn md Γ t
    (positive : ∥ positive_cstr_arg kn md Γ t ∥) : positive_cstr_arg kn md Γ t.
Proof.
  pose (run := fun fuel => check_positive_arg kn md fuel Γ t).
  assert (terminates : defined (search_fuel run)).
  { destruct positive as [p]. destruct (positive_argument_complete kn md p) as [bound enough].
    apply search_fuel_defined. exists bound. intros fuel ge.
    destruct (enough fuel ge) as [result found]. now exists result. }
  exact (value (search_fuel run) terminates).
Defined.
Definition positive_constructor_unsquash kn md i Γ t
    (positive : ∥ positive_cstr kn md i Γ t ∥) : positive_cstr kn md i Γ t.
Proof.
  pose (run := fun fuel => check_positive_cstr kn md fuel i Γ t).
  assert (terminates : defined (search_fuel run)).
  { destruct positive as [p]. destruct (positive_constructor_complete kn md p) as [bound enough].
    apply search_fuel_defined. exists bound. intros fuel ge.
    destruct (enough fuel ge) as [result found]. now exists result. }
  exact (value (search_fuel run) terminates).
Defined.
