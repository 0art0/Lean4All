(* Distributed under the terms of the MIT license. *)
(** * Comparison progress through retained normalization certificates

    Recursive premises retain their own contexts, types and sorts. Following
    a premise therefore supports binder descent and eta expansion without
    comparing the sizes of fresh certificates supplied by normalization. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst.
From MetaRocq.PCUIC Require Import PCUICTyping PCUICCumulativitySpec.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate.
From Stdlib Require Import List Lia Arith.Wf_nat Init.Wf Relations.Relation_Operators.
Import ListNotations.
Local Open Scope type_scope.
Module CC := TypingCertificates.

(** Count normalization constructors, excluding their typing and conversion
    evidence. *)
Definition certified_derivation_size {cf : checker_flags} {Σ} j
    (cert : CC.certified_derivation Σ j) : nat.
Proof.
  induction cert.
  all: first
    [ exact (Datatypes.S (IHcert1 + IHcert2 + IHcert3 + IHcert4 + IHcert5 + IHcert6 + IHcert7 + IHcert8))
    | exact (Datatypes.S (IHcert1 + IHcert2 + IHcert3 + IHcert4 + IHcert5 + IHcert6 + IHcert7))
    | exact (Datatypes.S (IHcert1 + IHcert2 + IHcert3 + IHcert4 + IHcert5 + IHcert6))
    | exact (Datatypes.S (IHcert1 + IHcert2 + IHcert3 + IHcert4 + IHcert5))
    | exact (Datatypes.S (IHcert1 + IHcert2 + IHcert3 + IHcert4))
    | exact (Datatypes.S (IHcert1 + IHcert2 + IHcert3))
    | exact (Datatypes.S (IHcert1 + IHcert2))
    | exact (Datatypes.S IHcert)
    | exact 1 ].
Defined.

Section CertificateOrder.
Context {cf : checker_flags} {Σ : global_env_ext}.

Definition comparison_certificate :=
  { j : CC.normalization_judgment & CC.certified_derivation Σ j }.

Definition comparison_certificate_size (c : comparison_certificate) : nat :=
  certified_derivation_size (projT1 c) (projT2 c).

Definition pack_comparison_certificate {j} (cert : CC.certified_derivation Σ j) :
    comparison_certificate := existT _ j cert.

(** Enumerate the recursive premises of every normalization constructor. *)
Definition comparison_certificate_children (c : comparison_certificate) :
    list comparison_certificate.
Proof.
  destruct c as [j cert]. destruct cert.
  all: repeat match goal with
    | child : CC.certified_derivation Σ ?k |- _ =>
        refine (existT _ k child :: _); clear child
    end.
  all: exact [].
Defined.

Definition comparison_certificate_child (x y : comparison_certificate) : Prop :=
  In x (comparison_certificate_children y).

Lemma comparison_certificate_child_smaller x y :
  comparison_certificate_child x y ->
  comparison_certificate_size x < comparison_certificate_size y.
Proof.
  destruct y as [j cert]. destruct cert; intro child.
  all: unfold comparison_certificate_child in child.
  all: cbv beta iota zeta delta [comparison_certificate_children] in child.
  all: cbn [In] in child.
  all: repeat match goal with
    | H : _ \/ _ |- _ => destruct H as [H|H]
    end.
  all: try contradiction.
  all: subst x.
  all: cbv beta iota zeta delta
    [comparison_certificate_size certified_derivation_size
      CC.certified_derivation_rec projT1 projT2].
  all: lia.
Qed.

Definition comparison_certificate_lt (x y : comparison_certificate) : Prop :=
  comparison_certificate_size x < comparison_certificate_size y.

Lemma comparison_certificate_lt_well_founded :
  well_founded comparison_certificate_lt.
Proof. exact (well_founded_ltof _ comparison_certificate_size). Qed.

Lemma comparison_certificate_child_well_founded :
  well_founded comparison_certificate_child.
Proof.
  intro c. induction (comparison_certificate_lt_well_founded c)
    as [c earlier ih].
  constructor. intros child selected.
  exact (ih child (comparison_certificate_child_smaller child c selected)).
Qed.

(** A comparison call may pass through reduction, weak-head, neutral and walk
    wrappers before reaching the premise it compares. *)
Definition comparison_certificate_descendant :=
  clos_trans comparison_certificate comparison_certificate_child.

Lemma comparison_certificate_descendant_smaller x y :
  comparison_certificate_descendant x y ->
  comparison_certificate_lt x y.
Proof.
  intro descent. induction descent as [x y child|x y z xy ihxy yz ihyz].
  - exact (comparison_certificate_child_smaller x y child).
  - unfold comparison_certificate_lt in *. lia.
Qed.

(** Function eta compares the applications under the binder. Its certificate
    is already a recursive premise, despite the larger source syntax. *)
Lemma function_eta_comparison_child Γ na sA sB f A B S nA nB nf
    (typed : typing Σ Γ f (tProd na sA sB A B))
    (sorted : typing Σ Γ (tProd na sA sB A B) (tSort S))
    (sorts : normal_sort_eqb Σ S (Sort.sort_of_product sA sB) = true)
    (domain : CC.deep_type Σ Γ A nA sA)
    (codomain : CC.deep_type Σ (Γ ,, vass na sA A) B nB sB)
    (body : CC.deep_normal Σ (Γ ,, vass na sA A)
      (tApp na sA sB (lift0 1 A) (lift 1 1 B) (lift0 1 f) (tRel 0))
      nf B nB sB) :
  comparison_certificate_child (pack_comparison_certificate body)
    (pack_comparison_certificate
      (CC.dn_normal_fun Σ Γ na sA sB f A B S nA nB nf
        typed sorted sorts domain codomain body)).
Proof.
  unfold comparison_certificate_child.
  cbv beta iota zeta delta
    [pack_comparison_certificate comparison_certificate_children].
  cbn [In]. auto.
Qed.

(** Record eta walks the parameters and projections stored in the retained
    record certificate. The walk then exposes each field certificate. *)
Lemma record_eta_comparison_child Γ t ind md id cd u params nI s nargs
    (declared : declared_constructor Σ (ind, 0) md id cd)
    (record : eta_record id = true)
    (typed : typing Σ Γ t (tInd ind u params))
    (type_cert : CC.deep_type_whnf Σ Γ (tInd ind u params) nI s)
    (fields : CC.deep_args Σ Γ
      (params ++ record_projections ind md id u params t)
      (List.rev (cstr_telescope ind md cd u)) nargs) :
  comparison_certificate_child (pack_comparison_certificate fields)
    (pack_comparison_certificate
      (CC.dn_normal_record Σ Γ t ind md id cd u params nI s nargs
        declared record typed type_cert fields)).
Proof.
  unfold comparison_certificate_child.
  cbv beta iota zeta delta
    [pack_comparison_certificate comparison_certificate_children].
  cbn [In]. auto.
Qed.

(** After one head contraction, reuse the type and endpoint certificates and
    the remaining reduction path. The rebuilt residual certificate is smaller
    even though it is not literally a subtree of the original one. *)
Lemma head_residual_comparison_decreases Γ t u v A A' n nA s
    (type_red : CC.deep_red_type Σ Γ A A' s)
    (sorted : typing Σ Γ A' (tSort s))
    (source : typing Σ Γ t A') (target : typing Σ Γ u A')
    (step : CC.whred1 Σ Γ t u) (tail : CC.whred Σ Γ u v)
    (head : CC.whnf Σ Γ v)
    (source_conv : cumulSpec0 typing Σ Γ Conv t v A')
    (target_conv : cumulSpec0 typing Σ Γ Conv u v A')
    (normal : CC.deep_normal_whnf Σ Γ v n A' nA s)
    (nonproof : Sort.is_sprop s = false) :
  comparison_certificate_lt
    (pack_comparison_certificate
      (CC.dn_normal_red Σ Γ u v A A' n nA s type_red
        (CC.dn_red_term Σ Γ u v A' s sorted target tail head target_conv)
        normal nonproof))
    (pack_comparison_certificate
      (CC.dn_normal_red Σ Γ t v A A' n nA s type_red
        (CC.dn_red_term Σ Γ t v A' s sorted source
          (CC.dn_red_step Σ Γ t u v step tail) head source_conv)
        normal nonproof)).
Proof.
  unfold comparison_certificate_lt.
  cbv beta iota zeta delta
    [pack_comparison_certificate comparison_certificate_size
      certified_derivation_size CC.certified_derivation_rec projT1 projT2].
  lia.
Qed.

Record retained_normalizations (Γ : context) (t u A : term) (s : sort) : Type := {
  retained_left_form : normal_form;
  retained_left_type_form : normal_form;
  retained_right_form : normal_form;
  retained_right_type_form : normal_form;
  retained_left_derivation : CC.deep_normal Σ Γ t
    retained_left_form A retained_left_type_form s;
  retained_right_derivation : CC.deep_normal Σ Γ u
    retained_right_form A retained_right_type_form s
}.

Definition retain_typed_normalizations (normalizes : CC.DeepNormalizationIn Σ)
    {Γ t u A s} (left : typing Σ Γ t A) (right : typing Σ Γ u A)
    (sorted : typing Σ Γ A (tSort s)) : retained_normalizations Γ t u A s.
Proof.
  destruct (@CC.deep_type_normalization_in cf Σ normalizes Γ t A s left sorted)
    as [nA [n left_cert]].
  destruct (@CC.deep_type_normalization_in cf Σ normalizes Γ u A s right sorted)
    as [nA' [n' right_cert]].
  exact {| retained_left_form := n; retained_left_type_form := nA;
    retained_right_form := n'; retained_right_type_form := nA';
    retained_left_derivation := left_cert;
    retained_right_derivation := right_cert |}.
Defined.

(** The left certificate decreases on congruence descent. A step confined to
    the right side retains the left certificate and decreases the right one.
    Metadata may carry the common comparison type and transported typings. *)
Context {metadata : Type}.
Definition certified_comparison :=
  comparison_certificate * comparison_certificate * metadata.

Definition certified_comparison_lt (x y : certified_comparison) : Prop :=
  comparison_certificate_size (fst (fst x)) <
    comparison_certificate_size (fst (fst y)) \/
  (fst (fst x) = fst (fst y) /\
   comparison_certificate_size (snd (fst x)) <
     comparison_certificate_size (snd (fst y))).

Lemma certified_comparison_well_founded :
  well_founded certified_comparison_lt.
Proof.
  intros [[left right] m].
  induction (comparison_certificate_lt_well_founded left)
    as [left earlier_left ih_left] in right, m |- *.
  induction (comparison_certificate_lt_well_founded right)
    as [right earlier_right ih_right] in m |- *.
  constructor. intros [[left' right'] m'] [left_step|[same right_step]].
  - exact (ih_left left' left_step right' m').
  - cbn in same. subst left'. exact (ih_right right' right_step m').
Qed.

Definition certified_comparison_child (x y : certified_comparison) : Prop :=
  comparison_certificate_child (fst (fst x)) (fst (fst y)) \/
  (fst (fst x) = fst (fst y) /\
   comparison_certificate_child (snd (fst x)) (snd (fst y))).

Lemma certified_comparison_child_decreases x y :
  certified_comparison_child x y -> certified_comparison_lt x y.
Proof.
  intros [left|[same right]].
  - left. now apply comparison_certificate_child_smaller.
  - right. split; [exact same|].
    now apply comparison_certificate_child_smaller.
Qed.

Lemma certified_comparison_child_well_founded :
  well_founded certified_comparison_child.
Proof.
  intro c. induction (certified_comparison_well_founded c) as [c earlier ih].
  constructor. intros child selected.
  exact (ih child (certified_comparison_child_decreases child c selected)).
Qed.

Lemma certified_comparison_left_child left left' right right'
    (before after : metadata) :
  comparison_certificate_child left' left ->
  certified_comparison_child ((left', right'), after) ((left, right), before).
Proof. intro selected. left. exact selected. Qed.

Lemma certified_comparison_right_child left right right'
    (before after : metadata) :
  comparison_certificate_child right' right ->
  certified_comparison_child ((left, right'), after) ((left, right), before).
Proof. intro selected. right. split; [reflexivity|exact selected]. Qed.

Definition retained_comparison_step (x y : certified_comparison) : Prop :=
  comparison_certificate_descendant (fst (fst x)) (fst (fst y)) \/
  (fst (fst x) = fst (fst y) /\
   comparison_certificate_descendant (snd (fst x)) (snd (fst y))).

Lemma retained_comparison_step_decreases x y :
  retained_comparison_step x y -> certified_comparison_lt x y.
Proof.
  intros [left|[same right]].
  - left. exact (comparison_certificate_descendant_smaller _ _ left).
  - right. split; [exact same|].
    exact (comparison_certificate_descendant_smaller _ _ right).
Qed.

Lemma retained_comparison_step_well_founded :
  well_founded retained_comparison_step.
Proof.
  intro c. induction (certified_comparison_well_founded c) as [c earlier ih].
  constructor. intros child selected.
  exact (ih child (retained_comparison_step_decreases child c selected)).
Qed.

Definition retained_normalizations_task {Γ t u A s}
    (normal : retained_normalizations Γ t u A s) (m : metadata) :
    certified_comparison :=
  ((pack_comparison_certificate (retained_left_derivation _ _ _ _ _ normal),
    pack_comparison_certificate (retained_right_derivation _ _ _ _ _ normal)), m).

Definition typed_retained_comparison_accessible
    (normalizes : CC.DeepNormalizationIn Σ) {Γ t u A s}
    (left : typing Σ Γ t A) (right : typing Σ Γ u A)
    (sorted : typing Σ Γ A (tSort s)) (m : metadata) :
    { normal : retained_normalizations Γ t u A s &
      Acc retained_comparison_step (retained_normalizations_task normal m) } :=
  let normal := retain_typed_normalizations normalizes left right sorted in
  existT _ normal
    (retained_comparison_step_well_founded (retained_normalizations_task normal m)).

Lemma typed_retained_comparison_accessible_sq
    (normalizes : ∥ CC.DeepNormalizationIn Σ ∥) {Γ t u A s}
    (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
    (sorted : ∥ typing Σ Γ A (tSort s) ∥) (m : metadata) :
    ∥ { normal : retained_normalizations Γ t u A s &
      Acc retained_comparison_step (retained_normalizations_task normal m) } ∥.
Proof.
  sq. exact (typed_retained_comparison_accessible normalizes left right sorted m).
Qed.

(** A recursion principle with no fuel parameter. The transparent prefix is
    a computation optimization; its tail is the proved accessibility. *)
Definition certified_comparison_rec (P : certified_comparison -> Type)
    (body : forall c,
      (forall child, certified_comparison_lt child c -> P child) -> P c) :
    forall c, P c :=
  @Fix _ certified_comparison_lt
    (Acc_intro_generator 1000 certified_comparison_well_founded) P body.

End CertificateOrder.

(** The evaluator keeps syntax and squashed evidence, rather than inspecting
    normalization proofs. Lift the certificate order to those requests. A
    recursive call must select a smaller residual of the retained certificate,
    for every certificate representing its parent. This rules out replacing
    the parent with an unrelated freshly padded normalization proof. *)
Section RepresentedRequests.
Context {cf : checker_flags} {Σ : global_env_ext} {request : Type}
  (represents : request -> @comparison_certificate cf Σ -> Prop).

Definition retained_request_lt (child parent : request) : Prop :=
  forall certificate, represents parent certificate ->
    exists residual, represents child residual /\
      comparison_certificate_lt residual certificate.

Lemma represented_request_accessible r certificate :
  represents r certificate -> Acc retained_request_lt r.
Proof.
  induction (comparison_certificate_lt_well_founded certificate)
    as [certificate earlier ih] in r |- *.
  intro represented. constructor. intros child selected.
  destruct (selected certificate represented) as [residual [represented' lower]].
  exact (ih residual lower child represented').
Qed.

Lemma retained_request_well_founded
    (supported : forall r, ∥ { certificate & represents r certificate } ∥) :
  well_founded retained_request_lt.
Proof.
  intro r. destruct (supported r) as [[certificate represented]].
  exact (represented_request_accessible r certificate represented).
Qed.

Definition supported_retained_request_lt (child parent : request) : Prop :=
  ∥ { certificate & represents parent certificate } ∥ /\
  retained_request_lt child parent.

Lemma represented_supported_request_accessible r certificate :
  represents r certificate -> Acc supported_retained_request_lt r.
Proof.
  intro represented.
  pose proof (represented_request_accessible r certificate represented) as accessible.
  clear represented certificate.
  induction accessible as [r earlier ih].
  constructor. intros child [supported selected]. exact (ih child selected).
Qed.

Lemma supported_retained_request_well_founded :
  well_founded supported_retained_request_lt.
Proof.
  intro r. constructor. intros child [supported selected].
  destruct supported as [[certificate represented]].
  destruct (selected certificate represented) as [residual [represented' smaller]].
  exact (represented_supported_request_accessible child residual represented').
Qed.
End RepresentedRequests.
