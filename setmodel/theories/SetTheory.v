(* Distributed under the terms of the MIT license. *)
From MetaRocq.SetModel Require Import SetLogic.

(** * The set theory the model is built in

    REVIEW SURFACE.  The consistency theorem is proved for every model of
    this signature: IZF with ω Grothendieck universes, as in [ZF_axioms.v]
    of Felicissimo, Leray, Pujet, Tabareau, Tanter and Winterhalter,
    "Definitional Proof Irrelevance Made Accessible" (LICS 2026), whose
    statements are kept verbatim, plus one closure property of the
    universes under W-types ([ZFuniv_W]).  Every axiom holds in [V_θ] for
    ZFC with an ω-sequence of inaccessible cardinals below [θ]; since
    [ZFSet : Set] lives inside Rocq, a model of the whole development needs
    ZFC with ω+n inaccessibles: Rocq's own universes on top of the ω
    universes of the model.  It is a module type and not a list of global
    axioms, so the consistency theorem is relative to it and nothing is
    postulated.

    The axioms are skolemised statements of higher-order logic embedded in
    Rocq's [SProp], see [SetLogic.v]. *)

Module Type IZFU.

  (* Sort for sets *)
  Parameter ZFSet : Set.

  (* Membership relation *)
  Parameter ZFin : ZFSet -> ZFSet -> SProp.
  Notation "A ∈ B" := (ZFin A B) (at level 45, no associativity).
  Notation "'∃' a '∈' A ',' P" := (exS ZFSet (fun x => x ∈ A ∧ (fun a => P) x)) (at level 100, a at level 44).
  Notation "'∃!' a '∈' A ',' P" := (exU ZFSet (fun x => x ∈ A ∧ (fun a => P) x)) (at level 100, a at level 44).
  Notation "'∀' a '∈' A ',' P" := (forall x : ZFSet, x ∈ A -> (fun a => P) x) (at level 100, a at level 44).

  (* Subset relation *)
  Definition ZFsub : ZFSet -> ZFSet -> SProp :=
    fun A B => forall (a : ZFSet), a ∈ A -> a ∈ B.
  Notation "A ⊂ B" := (ZFsub A B) (at level 45, no associativity).

  (* Extensionality *)
  Axiom ZFext : forall (A B : ZFSet), A ⊂ B -> B ⊂ A -> A ≡ B.

  (* Empty set *)
  Parameter ZFempty : ZFSet.
  Notation "∅" := ZFempty.
  Axiom ZFinempty : ∀ a ∈ ∅, FalseS.

  (* Comprehension, quantifying over predicates instead of a scheme *)
  Parameter ZFcomp : ZFSet -> (ZFSet -> SProp) -> ZFSet.
  Notation "'{' x 'ϵ' A '∣' F '}'" := (ZFcomp A (fun x => F)) (at level 0).
  Axiom ZFincomp : forall (A : ZFSet) (φ : ZFSet -> SProp) (a : ZFSet),
    a ∈ { x ϵ A ∣ φ x } ↔ (a ∈ A) ∧ φ a.

  (* Pairing *)
  Parameter ZFpairing : ZFSet -> ZFSet -> ZFSet.
  Notation "'{' a ';' b '}'" := (ZFpairing a b) (at level 0).
  Axiom ZFinpairing : forall (a b x : ZFSet), x ∈ { a ; b } ↔ x ≡ a ∨ x ≡ b.

  Definition setSingl : ZFSet -> ZFSet := fun a => { a ; a }.

  (* Union *)
  Parameter ZFunion : ZFSet -> ZFSet.
  Notation "⋃" := ZFunion.
  Axiom ZFinunion : forall (A a : ZFSet), a ∈ ⋃ A ↔ ∃ x ∈ A, a ∈ x.

  (* Replacement, quantifying over relations instead of a scheme *)
  Parameter ZFreplacement : ZFSet -> (ZFSet -> ZFSet -> SProp) -> ZFSet.
  Notation "'{' y '∥' P '∥' x 'ϵ' A '}'" := (ZFreplacement A (fun x y => P)) (at level 0).
  Axiom ZFinreplacement : forall (A : ZFSet) (φ : ZFSet -> ZFSet -> SProp) (b : ZFSet),
    (∀ x ∈ A, exU ZFSet (φ x)) -> (b ∈ { y ∥ φ x y ∥ x ϵ A } ↔ ∃ x ∈ A, φ x b).

  (* Infinity *)
  Parameter ZFinfinity : ZFSet.
  Definition ω := ZFinfinity.
  Definition ZFsuc : ZFSet -> ZFSet := fun x => { x ; setSingl x }.
  Axiom ZFininfinity : forall (x : ZFSet), x ∈ ω ↔
    forall (P : ZFSet -> SProp), P ∅ -> (forall x, P x -> P (ZFsuc x)) -> P x.

  (* Power set *)
  Parameter ZFpower : ZFSet -> ZFSet.
  Definition 𝒫 := ZFpower.
  Axiom ZFinpower : forall (A x : ZFSet), x ∈ 𝒫 A ↔ x ⊂ A.

  (* Russell's definite description operator *)
  Parameter ZFdescr : ZFSet -> ZFSet.
  Definition ι := ZFdescr.
  Axiom ZFindescr : forall (A : ZFSet), (exU ZFSet (fun a => a ∈ A)) -> ι A ∈ A.

  (* Countably many Grothendieck universes *)
  Parameter ZFuniv : nat -> ZFSet.
  Definition 𝕍 := ZFuniv.
  Axiom ZFuniv_uncountable : forall n, ω ∈ 𝕍 n.
  Axiom ZFuniv_hierarchy : forall n, 𝕍 n ∈ 𝕍 (S n).
  Axiom ZFuniv_trans : forall n x y, x ∈ y -> y ∈ 𝕍 n -> x ∈ 𝕍 n.
  Axiom ZFuniv_pair : forall n x y, x ∈ 𝕍 n -> y ∈ 𝕍 n -> { x ; y } ∈ 𝕍 n.
  Axiom ZFuniv_power : forall n x, x ∈ 𝕍 n -> 𝒫 x ∈ 𝕍 n.
  Axiom ZFuniv_union : forall n I (φ : ZFSet -> ZFSet -> SProp), I ∈ 𝕍 n ->
    (∀ i ∈ I, ∃! x ∈ 𝕍 n, φ i x) -> ⋃ { x ϵ 𝕍 n ∣ ∃ i ∈ I, φ i x } ∈ 𝕍 n.
  Axiom ZFuniv_descr : forall n x, x ⊂ 𝕍 n -> ι x ∈ 𝕍 n.

  (** The addition to the axioms above: each universe is closed under
      W-types.  [W] is a set of trees [⟨a, f⟩], [f] a function from [B a]
      to [W] given by its graph; [W] holds exactly those trees, and it is
      the least such set, i.e. it supports induction.  This is what an
      inductive type with functional recursive arguments is interpreted
      by.  It holds in ZFC with inaccessibles: [W] is the initial algebra of
      a polynomial functor whose arities are smaller than the universe. *)
  Definition ZFpair (a b : ZFSet) : ZFSet := { setSingl a ; { a ; b } }.

  Definition ZFgraph (f X Y : ZFSet) : SProp :=
    (∀ p ∈ f, ∃ x ∈ X, ∃ y ∈ Y, p ≡ ZFpair x y) ∧
    (∀ x ∈ X, ∃! y ∈ Y, ZFpair x y ∈ f).

  Axiom ZFuniv_W : forall n (A : ZFSet) (B : ZFSet -> ZFSet),
    A ∈ 𝕍 n -> (∀ a ∈ A, B a ∈ 𝕍 n) ->
    exS ZFSet (fun W =>
      W ∈ 𝕍 n ∧
      (forall w, w ∈ W ↔ ∃ a ∈ A, exS ZFSet (fun f => ZFgraph f (B a) W ∧ w ≡ ZFpair a f)) ∧
      (forall P : ZFSet -> SProp,
         (forall a f, a ∈ A -> ZFgraph f (B a) W ->
            (forall b w, ZFpair b w ∈ f -> P w) -> P (ZFpair a f)) ->
         ∀ w ∈ W, P w)).

End IZFU.

(** IZFU with excluded middle on membership, under which the consistency
    theorem also admits the axiom of excluded middle
    ([ConsistencySpec.ConsistencyEMSig]).  It holds in [V_θ] for ZFC as
    well; it is the only addition. *)
Module Type IZFU_EM.
  Include IZFU.
  Axiom ZFem : forall a A : ZFSet, a ∈ A ∨ ¬ (a ∈ A).
End IZFU_EM.

(** IZFU_EM with a global choice operator: every inhabited set has a chosen
    element.  Under it the consistency theorem also admits the axiom of
    choice ([ConsistencySpec.ConsistencyACSig]).  Excluded middle is kept
    because choice proves it inside the kernel (Diaconescu, from
    [choice_type], [funext_type] and [propext_type]).  It holds in [V_θ]
    for ZFC: a choice function on [V_θ \ {∅}] exists in the ambient ZFC,
    and [ZFchoice] is interpreted by it. *)
Module Type IZFU_AC.
  Include IZFU_EM.
  Parameter ZFchoice : ZFSet -> ZFSet.
  Axiom ZFchoice_spec : forall X : ZFSet, exS ZFSet (fun y => y ∈ X) -> ZFchoice X ∈ X.
End IZFU_AC.

(** NOT review surface.  The choice operator the model of global
    environments is built with, over a model [Z] of [IZFU]: an operator
    choosing an element of a set that contains [∅], the one property every
    model of [IZFU] has for free.  [NoChoice Z] provides it for every model
    of [IZFU] (choosing [∅]), [ChoiceOf Z] for every model of [IZFU_AC].
    Both are definitions over [Z] ([<:] keeps them transparent), so the
    assumptions of a theorem proved with them are those of [Z]. *)
Module Type ChoiceOp (Import Z : IZFU).
  Parameter ZFchoice : ZFSet -> ZFSet.
  Axiom ZFchoice_empty : forall X : ZFSet, ∅ ∈ X -> ZFchoice X ∈ X.
End ChoiceOp.

Module NoChoice (Import Z : IZFU) <: ChoiceOp Z.
  Definition ZFchoice (X : ZFSet) : ZFSet := ∅.
  Lemma ZFchoice_empty (X : ZFSet) : ∅ ∈ X -> ZFchoice X ∈ X.
  Proof. exact (fun h => h). Qed.
End NoChoice.

Module ChoiceOf (Import Z : IZFU_AC) <: ChoiceOp Z.
  Definition ZFchoice : ZFSet -> ZFSet := ZFchoice.
  Lemma ZFchoice_empty (X : ZFSet) : ∅ ∈ X -> ZFchoice X ∈ X.
  Proof. intros h. apply ZFchoice_spec. exact (exS_intro _ _ ∅ h). Qed.
End ChoiceOf.
