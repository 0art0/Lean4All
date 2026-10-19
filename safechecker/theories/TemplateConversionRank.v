(* Distributed under the terms of the MIT license. *)
(** * One rank for the direct checker's recursive calls

    A call is ranked by the normalization certificates it follows: a head
    evaluation by a certified reduction of its term and a certificate of the
    weak-head normal form it reaches, and type and value comparisons by
    their operands' deep certificates. Every call head evaluation makes is
    then ranked by a piece of its caller's certificates. A reduct keeps the rest of the
    reduction, a guard keeps the two type certificates its step or its stuck
    form carries, and a forced subterm keeps the steps its frame lifts.

    A forced subterm's certificate can be as large as its frame's (a
    fixpoint head under its spine is as stuck as the spine), so the rank is
    lexicographic: certificate size first, then the size of the syntax. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICSize PCUICTyping PCUICGlobalEnv.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalForms PCUICNormalCertificate PCUICNormalSound.
From MetaRocq.PCUIC Require Import PCUICCumulativitySpec PCUICAnnotatedCumulTyping.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalComparisonInduction
  PCUICNormalComplete PCUICComputationalNormalSound.
From MetaRocq.SafeChecker Require Import PCUICCertifiedComparisonOrder PCUICFixArgumentRelevance
  TemplateConversionHeadOrder.
From Stdlib Require Import ssreflect ssrbool Lia.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.

(** A spine is its head or an application, so it is no other node. *)
Lemma mkApps_shape f args : (mkApps f args = f) + (isApp (mkApps f args) = true).
Proof.
  induction args as [|a args ih] in f |- *; [now left|right].
  cbn [mkApps]. destruct (ih (mkApp a f)) as [same|app]; [now rw same|exact app].
Qed.

Ltac spine_absurd :=
  match goal with
  | h : ?t = mkApps ?f ?args |- _ =>
    let copy := fresh in pose proof h as copy;
    destruct (mkApps_shape f args) as [same|app];
    [rw same in copy; discriminate copy|rw -copy in app; cbn in app; discriminate app]
  | h : mkApps ?f ?args = ?t |- _ =>
    let copy := fresh in pose proof h as copy;
    destruct (mkApps_shape f args) as [same|app];
    [rw same in copy; discriminate copy|rw copy in app; cbn in app; discriminate app]
  end.

Section Rank.
Context {cf : checker_flags} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).

Lemma certified_derivation_size_positive j (cert : C.certified_derivation Σ j) :
  0 < certified_derivation_size j cert.
Proof. destruct cert; cbn; lia. Qed.

Lemma size_red_refl Γ t : csize (C.dn_red_refl Σ Γ t) = 1.
Proof. reflexivity. Qed.
Lemma size_red_step Γ t u v (step : C.whred1 Σ Γ t u) (rest : C.whred Σ Γ u v) :
  csize (C.dn_red_step Σ Γ t u v step rest) = S (csize step + csize rest).
Proof. reflexivity. Qed.
Lemma size_whnf_ne Γ t (neutral : C.whne Σ Γ t) : csize (C.dn_whnf_ne Σ Γ t neutral) = S (csize neutral).
Proof. reflexivity. Qed.
Lemma size_step_case Γ ci p c c' brs T md id declared relevant typed (inner : C.whred1 Σ Γ c c') :
  csize (C.dn_step_case Σ Γ ci p c c' brs T md id declared relevant typed inner) = S (csize inner).
Proof. reflexivity. Qed.
Lemma size_whne_case Γ ci p c brs T md id declared relevant typed (inner : C.whne Σ Γ c) :
  csize (C.dn_whne_case Σ Γ ci p c brs T md id declared relevant typed inner) = S (csize inner).
Proof. reflexivity. Qed.
Lemma size_iota_irrel Γ ci p c brs d nl nr hl hr agree :
  csize (C.dn_iota_irrel Σ Γ ci p c brs d nl nr hl hr agree) = S (csize hl + csize hr).
Proof. reflexivity. Qed.
Lemma size_whne_case_irrel Γ ci p c brs d nl nr hl hr disagree :
  csize (C.dn_whne_case_irrel Σ Γ ci p c brs d nl nr hl hr disagree) = S (csize hl + csize hr).
Proof. reflexivity. Qed.

(** A head evaluation: a certified reduction of [t] to a certified weak-head
    normal form. *)
Record template_head_task Γ t : Type := {
  head_task_end : term;
  head_task_red : C.whred Σ Γ t head_task_end;
  head_task_stop : C.whnf Σ Γ head_task_end }.
Arguments head_task_end {Γ t} _.
Arguments head_task_red {Γ t} _.
Arguments head_task_stop {Γ t} _.

Definition template_head_task_size {Γ t} (h : template_head_task Γ t) : nat :=
  csize h.(head_task_red) + csize h.(head_task_stop).

(** A comparison of two types at one sort, by their deep certificates. *)
Record template_type_task Γ A B s : Type := {
  type_task_left_form : normal_form;
  type_task_right_form : normal_form;
  type_task_left : C.deep_type Σ Γ A type_task_left_form s;
  type_task_right : C.deep_type Σ Γ B type_task_right_form s }.
Arguments type_task_left_form {Γ A B s} _.
Arguments type_task_right_form {Γ A B s} _.
Arguments type_task_left {Γ A B s} _.
Arguments type_task_right {Γ A B s} _.

Definition template_type_task_size {Γ A B s} (h : template_type_task Γ A B s) : nat :=
  csize h.(type_task_left) + csize h.(type_task_right).

(** Value comparison retains the normalizations of both subjects. Their
    type forms need not be syntactically the same: the comparison rules
    transport typing after accepting the preceding dependent components. *)
Record template_value_task Γ t u A s : Type := {
  value_task_left_form : normal_form;
  value_task_right_form : normal_form;
  value_task_left_type_form : normal_form;
  value_task_right_type_form : normal_form;
  value_task_left : C.deep_normal Σ Γ t value_task_left_form A value_task_left_type_form s;
  value_task_right : C.deep_normal Σ Γ u value_task_right_form A value_task_right_type_form s }.
Arguments value_task_left {Γ t u A s} _.
Arguments value_task_right {Γ t u A s} _.

Definition template_value_task_size {Γ t u A s} (h : template_value_task Γ t u A s) : nat :=
  csize h.(value_task_left) + csize h.(value_task_right).

Inductive template_task : Type :=
| task_head Γ t (h : template_head_task Γ t)
| task_types Γ A B s (h : template_type_task Γ A B s)
| task_values Γ t u A s (h : template_value_task Γ t u A s).

Definition template_task_certificate (x : template_task) : nat :=
  match x with
  | task_head _ _ h => template_head_task_size h
  | task_types _ _ _ _ h => template_type_task_size h
  | task_values _ _ _ _ _ h => template_value_task_size h
  end.

Definition template_task_syntax (x : template_task) : nat :=
  match x with
  | task_head _ t _ => size t
  | task_types _ A B _ _ => size A + size B
  | task_values _ t u A _ _ => size A + size t + size u
  end.

Definition template_task_lt (child parent : template_task) : Prop :=
  template_task_certificate child < template_task_certificate parent \/
  (template_task_certificate child = template_task_certificate parent /\
   template_task_syntax child < template_task_syntax parent).

Theorem template_task_lt_well_founded : well_founded template_task_lt.
Proof.
  assert (ranked : forall certificate syntax task,
    template_task_certificate task = certificate -> template_task_syntax task = syntax ->
    Acc template_task_lt task).
  { intro certificate. induction certificate as [certificate before_certificate] using lt_wf_ind.
    intro syntax. induction syntax as [syntax before_syntax] using lt_wf_ind.
    intros task same_certificate same_syntax. constructor.
    intros child [less|[equal less]].
    - exact (before_certificate (template_task_certificate child) ltac:(lia)
        (template_task_syntax child) child eq_refl eq_refl).
    - exact (before_syntax (template_task_syntax child) ltac:(lia) child ltac:(lia) eq_refl). }
  intro task. exact (ranked _ _ task eq_refl eq_refl).
Qed.

Lemma template_task_lt_certificate child parent :
  template_task_certificate child < template_task_certificate parent ->
  template_task_lt child parent.
Proof. now left. Qed.

(** ** Reducts and guards *)

Local Lemma guard_in_step a b r w : a + b < S (S (a + b) + r) + w.
Proof. lia. Qed.
Local Lemma guard_at_stop a b r : 0 < r -> a + b < r + S (S (a + b)).
Proof. lia. Qed.

(** Evaluation continues with the reduct, ranked by the rest of the
    reduction. *)
Lemma template_head_reduct_smaller Γ t u w (step : C.whred1 Σ Γ t u)
  (rest : C.whred Σ Γ u w) (stop : C.whnf Σ Γ w) :
  template_task_lt
    (task_head Γ u {| head_task_end := w; head_task_red := rest; head_task_stop := stop |})
    (task_head Γ t {| head_task_end := w;
      head_task_red := C.dn_red_step Σ Γ t u w step rest; head_task_stop := stop |}).
Proof.
  left. unfold template_task_certificate, template_task_syntax, template_head_task_size, template_type_task_size; cbn [head_task_red head_task_stop head_task_end type_task_left type_task_right]. rw size_red_step.
  pose proof (certified_derivation_size_positive _ step). lia.
Qed.

(** The guard of an irrelevant singleton match compares the two types whose
    certificates the step carries. *)
Lemma template_step_guard_smaller Γ ci p c brs (d : C.irrelevant_case_data Σ Γ ci p c brs)
  nl nr hl hr agree w (rest : C.whred Σ Γ (C.ic_reduct d) w) (stop : C.whnf Σ Γ w) :
  template_task_lt
    (task_types (C.ic_context d) (C.ic_left d) (C.ic_right d) d.(C.ic_sort)
      {| type_task_left := hl; type_task_right := hr |})
    (task_head Γ (tCase ci p c brs) {| head_task_end := w;
      head_task_red := C.dn_red_step Σ Γ _ _ w (C.dn_iota_irrel Σ Γ ci p c brs d nl nr hl hr agree) rest;
      head_task_stop := stop |}).
Proof.
  left. unfold template_task_certificate, template_task_syntax, template_head_task_size, template_type_task_size; cbn [head_task_red head_task_stop head_task_end type_task_left type_task_right]. rw size_red_step size_iota_irrel. apply guard_in_step.
Qed.

(** The same comparison decides that the match is stuck. *)
Lemma template_stuck_guard_smaller Γ ci p c brs (d : C.irrelevant_case_data Σ Γ ci p c brs)
  nl nr hl hr disagree (red : C.whred Σ Γ (tCase ci p c brs) (tCase ci p c brs)) :
  template_task_lt
    (task_types (C.ic_context d) (C.ic_left d) (C.ic_right d) d.(C.ic_sort)
      {| type_task_left := hl; type_task_right := hr |})
    (task_head Γ (tCase ci p c brs) {| head_task_end := tCase ci p c brs; head_task_red := red;
      head_task_stop := C.dn_whnf_ne Σ Γ _ (C.dn_whne_case_irrel Σ Γ ci p c brs d nl nr hl hr disagree) |}).
Proof.
  left. unfold template_task_certificate, template_task_syntax, template_head_task_size, template_type_task_size; cbn [head_task_red head_task_stop head_task_end type_task_left type_task_right]. rw size_whnf_ne size_whne_case_irrel.
  apply guard_at_stop. apply certified_derivation_size_positive.
Qed.

(** ** Head queries made by type comparison

    Type comparison first exposes its operands. Keep the head trace already
    stored by [dn_type_red]; asking normalization for a new trace would lose
    the size bound needed by the joint induction. *)
Definition template_retained_type_head_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_red_type Γ A _ _ => fun cert =>
      ∑ head : template_head_task Γ A, template_head_task_size head < csize cert
  | C.nj_type Γ A _ _ => fun cert =>
      ∑ head : template_head_task Γ A, template_head_task_size head < csize cert
  | _ => fun _ => unit
  end cert.

Lemma template_retained_type_head j (cert : C.certified_derivation Σ j) :
  template_retained_type_head_statement j cert.
Proof.
  induction cert; cbn [template_retained_type_head_statement] in *; try exact tt.
  - exists {| head_task_end := A'; head_task_red := cert1; head_task_stop := cert2 |}.
    unfold template_head_task_size. cbn [head_task_red head_task_stop].
    change (csize cert1 + csize cert2 < S (csize cert1 + csize cert2)). lia.
  - destruct IHcert1 as [head smaller]. exists head.
    change (template_head_task_size head < S (csize cert1 + csize cert2)). lia.
Qed.

Corollary template_type_left_head_smaller Γ A B s (parent : template_type_task Γ A B s) :
  ∑ head : template_head_task Γ A,
    template_task_lt (task_head Γ A head) (task_types Γ A B s parent).
Proof.
  destruct (template_retained_type_head _ parent.(type_task_left)) as [head smaller].
  exists head. left. change (template_head_task_size head < template_type_task_size parent).
  unfold template_type_task_size. lia.
Qed.

Corollary template_type_right_head_smaller Γ A B s (parent : template_type_task Γ A B s) :
  ∑ head : template_head_task Γ B,
    template_task_lt (task_head Γ B head) (task_types Γ A B s parent).
Proof.
  destruct (template_retained_type_head _ parent.(type_task_right)) as [head smaller].
  exists head. left. change (template_head_task_size head < template_type_task_size parent).
  unfold template_type_task_size. lia.
Qed.

(** A relevant value normalization stores two head traces: one for its
    type, one for its subject. Both are retained, so neither call needs a
    fresh normalization witness. Proof values are accepted before head
    evaluation and do not require either trace. *)
Definition template_retained_value_heads_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_red_term Γ t _ _ _ => fun cert =>
      ∑ head : template_head_task Γ t, template_head_task_size head < csize cert
  | C.nj_normal Γ t _ A _ s => fun cert => Sort.is_sprop s = false ->
      (∑ head : template_head_task Γ A, template_head_task_size head < csize cert) *
      (∑ head : template_head_task Γ t, template_head_task_size head < csize cert)
  | _ => fun _ => unit
  end cert.

Lemma template_retained_value_heads j (cert : C.certified_derivation Σ j) :
  template_retained_value_heads_statement j cert.
Proof.
  induction cert; cbn [template_retained_value_heads_statement] in *; try exact tt.
  - exists {| head_task_end := t'; head_task_red := cert1; head_task_stop := cert2 |}.
    unfold template_head_task_size. cbn [head_task_red head_task_stop].
    change (csize cert1 + csize cert2 < S (csize cert1 + csize cert2)). lia.
  - intros nonproof.
    destruct (template_retained_type_head _ cert1) as [type_head type_smaller].
    destruct IHcert2 as [term_head term_smaller].
    split; [exists type_head|exists term_head].
    + change (template_head_task_size type_head < S (csize cert1 + csize cert2 + csize cert3)). lia.
    + change (template_head_task_size term_head < S (csize cert1 + csize cert2 + csize cert3)). lia.
  - intros nonproof. discriminate nonproof.
Qed.

Corollary template_value_type_head_smaller Γ t u A s (parent : template_value_task Γ t u A s)
  (nonproof : Sort.is_sprop s = false) :
  ∑ head : template_head_task Γ A,
    template_task_lt (task_head Γ A head) (task_values Γ t u A s parent).
Proof.
  destruct (template_retained_value_heads _ parent.(value_task_left) nonproof)
    as [[head smaller] _].
  exists head. left. change (template_head_task_size head < template_value_task_size parent).
  unfold template_value_task_size. lia.
Qed.

Corollary template_value_left_head_smaller Γ t u A s (parent : template_value_task Γ t u A s)
  (nonproof : Sort.is_sprop s = false) :
  ∑ head : template_head_task Γ t,
    template_task_lt (task_head Γ t head) (task_values Γ t u A s parent).
Proof.
  destruct (template_retained_value_heads _ parent.(value_task_left) nonproof)
    as [_ [head smaller]].
  exists head. left. change (template_head_task_size head < template_value_task_size parent).
  unfold template_value_task_size. lia.
Qed.

Corollary template_value_right_head_smaller Γ t u A s (parent : template_value_task Γ t u A s)
  (nonproof : Sort.is_sprop s = false) :
  ∑ head : template_head_task Γ u,
    template_task_lt (task_head Γ u head) (task_values Γ t u A s parent).
Proof.
  destruct (template_retained_value_heads _ parent.(value_task_right) nonproof)
    as [_ [head smaller]].
  exists head. left. change (template_head_task_size head < template_value_task_size parent).
  unfold template_value_task_size. lia.
Qed.

(** ** Forced subterms

    A frame forces its hole when each of its steps is a step of the hole, or
    happens once the hole is in weak-head normal form, and when its stuck
    forms are stuck because the hole is. *)
Definition template_frame_steps Γ (F : term -> term) (P : term -> Type) : Type :=
  forall x y, P x -> forall step : C.whred1 Σ Γ (F x) y,
    (∑ x' (inner : C.whred1 Σ Γ x x'), (y = F x') * P x' * (csize inner <= csize step)) +
    (∑ stop : C.whnf Σ Γ x, csize stop <= 2).

Definition template_frame_stops Γ (F : term -> term) (P : term -> Type) : Type :=
  forall x, P x -> forall stop : C.whnf Σ Γ (F x), ∑ inner : C.whnf Σ Γ x, csize inner <= csize stop.

Definition template_forced_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_red Γ t w => fun red => forall F P, template_frame_steps Γ F P -> template_frame_stops Γ F P ->
      forall x, P x -> t = F x -> forall stop : C.whnf Σ Γ w,
      ∑ inner : template_head_task Γ x, template_head_task_size inner <= csize red + csize stop
  | _ => fun _ => unit
  end cert.

Lemma template_forced_reduction j (cert : C.certified_derivation Σ j) :
  template_forced_statement j cert.
Proof.
  induction cert; cbn [template_forced_statement] in *; try exact tt.
  - intros F P steps stops x invariant -> stop.
    destruct (stops x invariant stop) as [inner smaller].
    exists {| head_task_end := x; head_task_red := C.dn_red_refl Σ Γ x; head_task_stop := inner |}.
    unfold template_task_certificate, template_task_syntax, template_head_task_size, template_type_task_size; cbn [head_task_red head_task_stop head_task_end type_task_left type_task_right]. rw !size_red_refl. lia.
  - intros F P steps stops x invariant -> stop.
    destruct (steps x u invariant cert1) as [[x' [inner [[-> invariant'] smaller]]]|[inner small]].
    + destruct (IHcert2 F P steps stops x' invariant' eq_refl stop) as [rest bounded].
      exists {| head_task_end := rest.(head_task_end);
        head_task_red := C.dn_red_step Σ Γ x x' _ inner rest.(head_task_red);
        head_task_stop := rest.(head_task_stop) |}.
      unfold template_task_certificate, template_task_syntax, template_head_task_size, template_type_task_size in *; cbn [head_task_red head_task_stop head_task_end type_task_left type_task_right] in *. rw !size_red_step. lia.
    + exists {| head_task_end := x; head_task_red := C.dn_red_refl Σ Γ x; head_task_stop := inner |}.
      unfold template_task_certificate, template_task_syntax, template_head_task_size, template_type_task_size; cbn [head_task_red head_task_stop head_task_end type_task_left type_task_right]. rw !size_red_refl !size_red_step.
      pose proof (certified_derivation_size_positive _ cert1).
      pose proof (certified_derivation_size_positive _ cert2).
      pose proof (certified_derivation_size_positive _ stop). lia.
Qed.

Theorem template_forced_subterm_smaller Γ F P x (steps : template_frame_steps Γ F P)
  (stops : template_frame_stops Γ F P) (invariant : P x) (syntax : size x < size (F x))
  (parent : template_head_task Γ (F x)) :
  ∑ inner : template_head_task Γ x, template_task_lt (task_head Γ x inner) (task_head Γ (F x) parent).
Proof.
  destruct parent as [w red stop].
  destruct (template_forced_reduction _ red F P steps stops x invariant eq_refl stop) as [inner bounded].
  exists inner.
  destruct (Nat.lt_ge_cases (template_head_task_size inner) (csize red + csize stop)) as [less|more].
  - left. exact less.
  - right. split; [|exact syntax].
    change (template_head_task_size inner = csize red + csize stop)%nat. lia.
Qed.

(** *** The scrutinee of a relevant match *)

Lemma template_same_inductive (wfΣ : wf Σ) {ind md id md' id'}
  (declared : declared_inductive Σ ind md id) (declared' : declared_inductive Σ ind md' id') :
  id' = id.
Proof.
  pose proof (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared) as first.
  pose proof (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared') as second.
  now destruct (declared_inductive_inj first second).
Qed.

Lemma template_irrelevant_case_relevant (wfΣ : wf Σ) {Γ ci p c brs md id}
  (declared : declared_inductive Σ ci.(ci_ind) md id) (relevant : id.(ind_relevance) = Relevant)
  (d : C.irrelevant_case_data Σ Γ ci p c brs) : False.
Proof.
  pose proof (template_same_inductive wfΣ declared d.(C.ic_declared)) as same.
  pose proof d.(C.ic_relevance) as irrelevant. rw same relevant in irrelevant. discriminate.
Qed.

Section CaseFrame.
Context (wfΣ : wf Σ) {Γ : context} {ci : case_info} {p : predicate term} {brs : list (branch term)}
  {md : mutual_inductive_body} {id : one_inductive_body}
  (declared : declared_inductive Σ ci.(ci_ind) md id) (relevant : id.(ind_relevance) = Relevant).

Lemma template_case_frame_steps : template_frame_steps Γ (fun c => tCase ci p c brs) (fun _ => True).
Proof.
  intros x y _ step. depelim step.
  all: try solve [exfalso; spine_absurd].
  - right. exists (C.dn_whnf_construct Σ Γ _ k u args). change (1 <= 2)%nat. lia.
  - exfalso. exact (template_irrelevant_case_relevant wfΣ declared relevant d).
  - left. match goal with inner : C.certified_derivation Σ (C.nj_step _ _ ?x') |- _ =>
      exists x', inner end.
    split; [split; [reflexivity|exact I]|]. rw size_step_case. lia.
Qed.

Lemma template_case_frame_stops : template_frame_stops Γ (fun c => tCase ci p c brs) (fun _ => True).
Proof.
  intros x _ stop. depelim stop.
  all: try solve [exfalso; spine_absurd].
  depelim stop.
  all: try solve [exfalso; spine_absurd].
  - exists (C.dn_whnf_ne Σ Γ x stop). rw !size_whnf_ne size_whne_case. lia.
  - exfalso. exact (template_irrelevant_case_relevant wfΣ declared relevant d).
  - exfalso. pose proof (template_same_inductive wfΣ declared d) as same. subst. congruence.
Qed.
End CaseFrame.

Corollary template_case_scrutinee_smaller (wfΣ : wf Σ) {Γ ci p c brs md id}
  (declared : declared_inductive Σ ci.(ci_ind) md id) (relevant : id.(ind_relevance) = Relevant)
  (parent : template_head_task Γ (tCase ci p c brs)) :
  ∑ inner : template_head_task Γ c,
    template_task_lt (task_head Γ c inner) (task_head Γ (tCase ci p c brs) parent).
Proof.
  apply (template_forced_subterm_smaller Γ (fun c => tCase ci p c brs) (fun _ => True) c
    (template_case_frame_steps wfΣ declared relevant) (template_case_frame_stops wfΣ declared relevant) I).
  cbn. lia.
Qed.

(** *** The scrutinee of a projection *)

Lemma size_step_proj Γ p u pars s c c' (inner : C.whred1 Σ Γ c c') :
  csize (C.dn_step_proj Σ Γ p u pars s c c' inner) = S (csize inner).
Proof. reflexivity. Qed.
Lemma size_whne_proj Γ p u pars s c (inner : C.whne Σ Γ c) :
  csize (C.dn_whne_proj Σ Γ p u pars s c inner) = S (csize inner).
Proof. reflexivity. Qed.

Lemma template_projection_frame_steps Γ p u pars s :
  template_frame_steps Γ (fun c => tProj p u pars s c) (fun _ => True).
Proof.
  intros x y _ step. depelim step.
  all: try solve [exfalso; spine_absurd].
  - right. exists (C.dn_whnf_cofix_app Σ Γ mfix idx args). change (1 <= 2)%nat. lia.
  - right. exists (C.dn_whnf_construct Σ Γ _ 0 u' args). change (1 <= 2)%nat. lia.
  - left. match goal with inner : C.certified_derivation Σ (C.nj_step _ _ ?x') |- _ =>
      exists x', inner end.
    split; [split; [reflexivity|exact I]|]. rw size_step_proj. lia.
Qed.

Lemma template_projection_frame_stops Γ p u pars s :
  template_frame_stops Γ (fun c => tProj p u pars s c) (fun _ => True).
Proof.
  intros x _ stop. depelim stop.
  all: try solve [exfalso; spine_absurd].
  depelim stop.
  all: try solve [exfalso; spine_absurd].
  exists (C.dn_whnf_ne Σ Γ x stop). rw !size_whnf_ne size_whne_proj. lia.
Qed.

Corollary template_projection_scrutinee_smaller {Γ p u pars s c}
  (parent : template_head_task Γ (tProj p u pars s c)) :
  ∑ inner : template_head_task Γ c,
    template_task_lt (task_head Γ c inner) (task_head Γ (tProj p u pars s c) parent).
Proof.
  apply (template_forced_subterm_smaller Γ (fun c => tProj p u pars s c) (fun _ => True) c
    (template_projection_frame_steps Γ p u pars s) (template_projection_frame_stops Γ p u pars s) I).
  cbn. lia.
Qed.

(** *** The function of an application

    A fixpoint spine gains an argument when it is applied, and its steps then
    happen in the shorter spine or once the shorter spine is too short to
    reach its recursive argument. *)

Lemma size_step_app Γ na sA sB A B f f' a (inner : C.whred1 Σ Γ f f') :
  csize (C.dn_step_app Σ Γ na sA sB A B f f' a inner) = S (csize inner).
Proof. reflexivity. Qed.
Lemma size_whne_app Γ na sA sB A B f a (inner : C.whne Σ Γ f) nofix :
  csize (C.dn_whne_app Σ Γ na sA sB A B f a inner nofix) = S (csize inner).
Proof. reflexivity. Qed.

Lemma spine_snoc_inv h args na sA sB A B x a (napp : isApp h = false)
  (same : mkApps h args = tApp na sA sB A B x a) :
  ∑ args', (args = args' ++ [mk_app_annot na sA sB A B a]) × (x = mkApps h args').
Proof.
  destruct args as [|b args _] using rev_ind.
  - cbn in same. subst h. discriminate napp.
  - rw mkApps_app in same. cbn in same. unfold mkApp in same. noconf same.
    exists args. split; [|reflexivity]. destruct b; cbn in *; now subst.
Qed.

Lemma template_short_fix_whnf Γ mfix idx args narg fn
  (unfolded : unfold_fix mfix idx = Some (narg, fn)) (short : #|args| <= narg) :
  ∑ stop : C.whnf Σ Γ (mkApps (tFix mfix idx) args), csize stop <= 2.
Proof.
  unshelve eexists (C.dn_whnf_ne Σ Γ _ (C.dn_whne_fix_short Σ Γ mfix idx args narg fn unfolded _)).
  - apply nth_error_None. rw length_map. exact short.
  - change (2 <= 2)%nat. lia.
Qed.

Definition template_application_step_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_step Γ t y => fun step => forall na sA sB A B x a, t = tApp na sA sB A B x a ->
      (∑ x' (inner : C.whred1 Σ Γ x x'), (y = tApp na sA sB A B x' a) * (csize inner <= csize step)) +
      (∑ stop : C.whnf Σ Γ x, csize stop <= 2)
  | _ => fun _ => unit
  end cert.

Lemma template_application_step j (cert : C.certified_derivation Σ j) :
  template_application_step_statement j cert.
Proof.
  destruct cert; cbn [template_application_step_statement]; try exact tt.
  all: intros na0 sA0 sB0 A0 B0 x a0 same; try discriminate same.
  - noconf same. right. exists (C.dn_whnf_lambda Σ Γ na' sA' sB' A' B' b). change (1 <= 2)%nat. lia.
  - destruct (spine_snoc_inv (tFix mfix idx) _ _ _ _ _ _ _ _ eq_refl same) as [args' [-> ->]].
    destruct (Compare_dec.lt_dec narg #|args'|) as [inside|outside].
    + left. exists (mkApps fn args').
      pose proof t as typed. rw mkApps_app in typed. cbn [mkApps mkApp] in typed.
      destruct (inversion_App_parts typed) as [_ [_ [function _]]].
      unshelve eexists (C.dn_fix Σ Γ mfix idx args' narg fn a Targ _ function e _ _ t0 i).
      * unfold is_constructor in *. rw map_app nth_error_app1 in e0; [now rw length_map|exact e0].
      * rw nth_error_app1 in e1; [exact inside|exact e1].
      * split; [now rw mkApps_app|]. change (1 <= 1)%nat. lia.
    + right. apply (template_short_fix_whnf Γ mfix idx args' narg fn e).
      apply nth_error_Some_length in e1. rw length_app in e1. cbn in e1. lia.
  - destruct (spine_snoc_inv (tFix mfix idx) _ _ _ _ _ _ _ _ eq_refl same) as [args' [shape ->]].
    destruct suffix as [|b suffix _] using rev_ind.
    + apply app_inj_tail in shape as [<- _].
      right. apply (template_short_fix_whnf Γ mfix idx pre narg fn e). lia.
    + rw app_comm_cons app_assoc in shape. apply app_inj_tail in shape as [<- ->].
      left. eexists _, (C.dn_fix_arg Σ Γ mfix idx pre a suffix a' narg fn Targ e e0 t i cert).
      split; [|change (S (csize cert) <= S (csize cert))%nat; lia].
      now rw app_comm_cons app_assoc mkApps_app.
  - noconf same. left. exists f', cert. split; [reflexivity|]. change (csize cert <= S (csize cert))%nat. lia.
Qed.

Lemma template_application_frame_steps Γ na sA sB A B a :
  template_frame_steps Γ (fun f => tApp na sA sB A B f a) (fun _ => True).
Proof.
  intros x y _ step.
  destruct (template_application_step _ step na sA sB A B x a eq_refl) as [[x' [inner [same small]]]|done].
  - left. exists x', inner. exact (same, I, small).
  - now right.
Qed.

Definition template_application_stop_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_whne Γ t => fun stuck => forall na sA sB A B x a, t = tApp na sA sB A B x a ->
      ∑ inner : C.whnf Σ Γ x, csize inner <= S (csize stuck)
  | _ => fun _ => unit
  end cert.

Lemma template_application_stuck j (cert : C.certified_derivation Σ j) :
  template_application_stop_statement j cert.
Proof.
  destruct cert; cbn [template_application_stop_statement]; try exact tt.
  all: intros na0 sA0 sB0 A0 B0 x a0 same; try discriminate same.
  - noconf same. exists (C.dn_whnf_ne Σ Γ f cert).
    change (S (csize cert) <= S (S (csize cert)))%nat. lia.
  - destruct (spine_snoc_inv (tFix mfix idx) _ _ _ _ _ _ _ _ eq_refl same) as [args' [-> ->]].
    destruct (template_short_fix_whnf Γ mfix idx args' narg fn e) as [inner small].
    + pose proof e0 as none. apply nth_error_None in none. rw length_map length_app in none. cbn in none. lia.
    + exists inner. change (csize inner <= 2)%nat. exact small.
  - destruct (spine_snoc_inv (tFix mfix idx) _ _ _ _ _ _ _ _ eq_refl same) as [args' [-> ->]].
    destruct (Compare_dec.lt_dec narg #|args'|) as [inside|outside].
    + pose proof e0 as found. rw map_app nth_error_app1 in found; [now rw length_map|].
      exists (C.dn_whnf_ne Σ Γ _ (C.dn_whne_fix_stuck Σ Γ mfix idx args' narg fn a e found cert)).
      change (S (S (csize cert)) <= S (S (csize cert)))%nat. lia.
    + destruct (template_short_fix_whnf Γ mfix idx args' narg fn e) as [inner small]; [lia|].
      exists inner. pose proof (certified_derivation_size_positive _ cert).
      change (csize inner <= S (S (csize cert)))%nat. lia.
  - destruct (spine_snoc_inv (tFix mfix idx) _ _ _ _ _ _ _ _ eq_refl same) as [args' [-> ->]].
    destruct (Compare_dec.lt_dec narg #|args'|) as [inside|outside].
    + pose proof e0 as found. rw nth_error_app1 in found; [exact inside|].
      exists (C.dn_whnf_ne Σ Γ _ (C.dn_whne_fix_irrel Σ Γ mfix idx args' narg fn a Targ e found t i)).
      change (2 <= 2)%nat. lia.
    + destruct (template_short_fix_whnf Γ mfix idx args' narg fn e) as [inner small]; [lia|].
      exists inner. change (csize inner <= 2)%nat. exact small.
Qed.

Definition template_application_whnf_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_whnf Γ t => fun stop => forall na sA sB A B x a, t = tApp na sA sB A B x a ->
      ∑ inner : C.whnf Σ Γ x, csize inner <= csize stop
  | _ => fun _ => unit
  end cert.

Lemma template_application_whnf j (cert : C.certified_derivation Σ j) :
  template_application_whnf_statement j cert.
Proof.
  destruct cert; cbn [template_application_whnf_statement]; try exact tt.
  all: intros na0 sA0 sB0 A0 B0 x a0 same; try discriminate same.
  - subst t. destruct (template_application_stuck _ cert na0 sA0 sB0 A0 B0 x a0 eq_refl) as [inner small].
    exists inner. rw size_whnf_ne. exact small.
  - destruct (spine_snoc_inv (tCoFix mfix idx) _ _ _ _ _ _ _ _ eq_refl same) as [args' [-> ->]].
    exists (C.dn_whnf_cofix_app Σ Γ mfix idx args'). change (1 <= 1)%nat. lia.
Qed.

Lemma template_application_frame_stops Γ na sA sB A B a :
  template_frame_stops Γ (fun f => tApp na sA sB A B f a) (fun _ => True).
Proof. intros x _ stop. exact (template_application_whnf _ stop na sA sB A B x a eq_refl). Qed.

Lemma size_transport_red Γ t t' w (same : t = t') (red : C.whred Σ Γ t w) :
  csize (eq_rect t (fun t => C.whred Σ Γ t w) red t' same) = csize red.
Proof. now destruct same. Qed.

(** The function of an application, and by iteration the head of a spine,
    is ranked by its caller's certificates. *)
Lemma template_spine_head_bound Γ h args (parent : template_head_task Γ (mkApps h args)) :
  ∑ inner : template_head_task Γ h, template_head_task_size inner <= template_head_task_size parent.
Proof.
  revert parent. induction args as [|b args ih] using rev_ind; intro parent.
  - exists parent. apply le_n.
  - destruct parent as [w red stop].
    pose (red' := eq_rect _ (fun t => C.whred Σ Γ t w) red _ (mkApps_app h args [b])).
    destruct (template_forced_reduction _ red' _ (fun _ => True)
      (template_application_frame_steps Γ b.(aa_name) b.(aa_sdom) b.(aa_scod) b.(aa_dom) b.(aa_cod) b.(aa_arg))
      (template_application_frame_stops Γ b.(aa_name) b.(aa_sdom) b.(aa_scod) b.(aa_dom) b.(aa_cod) b.(aa_arg))
      (mkApps h args) I eq_refl stop) as [shorter bounded].
    destruct (ih shorter) as [inner smaller].
    exists inner. unfold template_head_task_size in *. cbn [head_task_red head_task_stop head_task_end] in *.
    pose proof (size_transport_red Γ _ _ w (mkApps_app h args [b]) red) as same.
    fold red' in same. lia.
Qed.

Corollary template_spine_head_smaller Γ h args (nonempty : args <> [])
  (parent : template_head_task Γ (mkApps h args)) :
  ∑ inner : template_head_task Γ h,
    template_task_lt (task_head Γ h inner) (task_head Γ (mkApps h args) parent).
Proof.
  destruct (template_spine_head_bound Γ h args parent) as [inner bounded].
  exists inner.
  destruct (Compare_dec.lt_dec (template_head_task_size inner) (template_head_task_size parent))
    as [less|more].
  - now left.
  - right. split; [cbn [template_task_certificate]; lia|].
    cbn [template_task_syntax]. rw size_mkApps. destruct args; [contradiction|]. cbn. lia.
Qed.
End Rank.

(** *** The recursive argument of a fixpoint

    A relevant recursive argument stays relevant along its reduction, which
    is what keeps the spine from being stuck on an irrelevant argument
    instead. *)
Section FixArgument.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Definition template_relevant_argument Γ x : Type :=
  ∑ T, typing Σ Γ x T * is_relevant typing Σ Γ T.

Lemma template_relevant_not_irrelevant {Γ x T} (relevant : template_relevant_argument Γ x)
  (typed : typing Σ Γ x T) (irrelevant : is_irrelevant typing Σ Γ T) : False.
Proof.
  destruct relevant as [U [typedU [s [sortedU relevantU]]]].
  destruct irrelevant as [s' [sortedT irrelevantT]].
  pose proof (ComputationalSoundness.typing_types_comparison wfΣ typedU typed sortedU) as converted.
  pose proof ((cumul_typing wfΣ _ Conv _ _ _ converted).2) as sortedTs.
  pose proof (sort_relevance_unique wfΣ hInj sortedTs sortedT) as same.
  cbn in *. congruence.
Qed.

Lemma template_relevant_argument_step {Γ x x'} (relevant : template_relevant_argument Γ x)
  (step : C.whred1 Σ Γ x x') : template_relevant_argument Γ x'.
Proof.
  destruct relevant as [T [typed rel]]. exists T. split; [|exact rel].
  exact (template_head_step_preserves_typing wfΣ hInj hNorm hComparison typed step).
Qed.

Context {Γ : context} {mfix : mfixpoint} {idx narg : nat} {fn : term} {pre : list app_annot}
  (unfolded : unfold_fix mfix idx = Some (narg, fn)) (length_pre : #|pre| = narg).

Lemma template_short_spine_whnf : C.whnf Σ Γ (mkApps (tFix mfix idx) pre).
Proof.
  apply C.dn_whnf_ne. apply (C.dn_whne_fix_short Σ Γ mfix idx pre narg fn unfolded).
  apply nth_error_None. rw length_map. lia.
Qed.

Lemma template_fix_spine_inv mfix' idx' args na sA sB A B x
  (same : mkApps (tFix mfix' idx') args = tApp na sA sB A B (mkApps (tFix mfix idx) pre) x) :
  (mfix' = mfix) * (idx' = idx) * (args = pre ++ [mk_app_annot na sA sB A B x]).
Proof.
  destruct (spine_snoc_inv (tFix mfix' idx') _ _ _ _ _ _ _ _ eq_refl same) as [args' [-> heads]].
  destruct (mkApps_eq_inj heads eq_refl eq_refl) as [head ->]. noconf head. now split.
Qed.

Definition template_fix_argument_step_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_step Δ t y => fun step => Δ = Γ -> forall na sA sB A B x,
      t = tApp na sA sB A B (mkApps (tFix mfix idx) pre) x ->
      (∑ x' (inner : C.whred1 Σ Γ x x'),
        (y = tApp na sA sB A B (mkApps (tFix mfix idx) pre) x') * (csize inner <= csize step)) +
      (∑ stop : C.whnf Σ Γ x, csize stop <= 2)
  | _ => fun _ => unit
  end cert.

Lemma template_fix_argument_step j (cert : C.certified_derivation Σ j) :
  template_fix_argument_step_statement j cert.
Proof.
  destruct cert; cbn [template_fix_argument_step_statement]; try exact tt.
  all: intros -> na0 sA0 sB0 A0 B0 x same; try discriminate same.
  - noconf same. exfalso. symmetry in H. spine_absurd.
  - destruct (template_fix_spine_inv _ _ _ _ _ _ _ _ _ same) as [[-> ->] ->].
    pose proof e as same_unfold. rw unfolded in same_unfold. noconf same_unfold.
    pose proof e0 as found. unfold is_constructor in found.
    rw map_app nth_error_app2 in found; [rw length_map; lia|].
    rw length_map -length_pre Nat.sub_diag in found. cbn in found.
    revert found. destruct x; cbn; try discriminate; intros _.
    right. exists (C.dn_whnf_construct Σ Γ _ _ _ _). change (1 <= 2)%nat. lia.
  - destruct (template_fix_spine_inv _ _ _ _ _ _ _ _ _ same) as [[-> ->] shape].
    pose proof e as same_unfold. rw unfolded in same_unfold. noconf same_unfold.
    pose proof (f_equal (@length _) shape) as sizes. rw !length_app in sizes. cbn in sizes.
    destruct suffix; [|cbn in sizes; lia].
    apply app_inj_tail in shape as [-> ->].
    left. exists a', cert. split; [now rw mkApps_app|]. change (csize cert <= S (csize cert))%nat. lia.
  - noconf same. exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj template_short_spine_whnf cert).
Qed.
Definition template_fix_argument_stuck_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_whne Δ t => fun stuck => Δ = Γ -> forall na sA sB A B x, template_relevant_argument Γ x ->
      t = tApp na sA sB A B (mkApps (tFix mfix idx) pre) x ->
      ∑ inner : C.whnf Σ Γ x, csize inner <= S (csize stuck)
  | _ => fun _ => unit
  end cert.

Lemma template_fix_argument_stuck j (cert : C.certified_derivation Σ j) :
  template_fix_argument_stuck_statement j cert.
Proof.
  destruct cert; cbn [template_fix_argument_stuck_statement]; try exact tt.
  all: intros -> na0 sA0 sB0 A0 B0 x relevant same; try discriminate same.
  - noconf same. exfalso. unfold C.isFixApp in e. rw head_mkApps in e. discriminate e.
  - destruct (template_fix_spine_inv _ _ _ _ _ _ _ _ _ same) as [[-> ->] ->].
    exfalso. pose proof e as same_unfold. rw unfolded in same_unfold. noconf same_unfold.
    pose proof e0 as none. apply nth_error_None in none. rw length_map length_app in none. cbn in none. lia.
  - destruct (template_fix_spine_inv _ _ _ _ _ _ _ _ _ same) as [[-> ->] ->].
    pose proof e as same_unfold. rw unfolded in same_unfold. noconf same_unfold.
    pose proof e0 as found. rw map_app nth_error_app2 in found; [rw length_map; lia|].
    rw length_map -length_pre Nat.sub_diag in found. cbn in found. noconf found.
    exists (C.dn_whnf_ne Σ Γ _ cert). change (S (csize cert) <= S (S (csize cert)))%nat. lia.
  - destruct (template_fix_spine_inv _ _ _ _ _ _ _ _ _ same) as [[-> ->] ->].
    exfalso. pose proof e as same_unfold. rw unfolded in same_unfold. noconf same_unfold.
    pose proof e0 as found. rw nth_error_app2 in found; [lia|].
    rw -length_pre Nat.sub_diag in found. cbn in found. noconf found.
    exact (template_relevant_not_irrelevant relevant t i).
Qed.

Definition template_fix_argument_whnf_statement j (cert : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_whnf Δ t => fun stop => Δ = Γ -> forall na sA sB A B x, template_relevant_argument Γ x ->
      t = tApp na sA sB A B (mkApps (tFix mfix idx) pre) x ->
      ∑ inner : C.whnf Σ Γ x, csize inner <= csize stop
  | _ => fun _ => unit
  end cert.

Lemma template_fix_argument_whnf j (cert : C.certified_derivation Σ j) :
  template_fix_argument_whnf_statement j cert.
Proof.
  destruct cert; cbn [template_fix_argument_whnf_statement]; try exact tt.
  all: intros -> na0 sA0 sB0 A0 B0 x relevant same; try discriminate same.
  - subst t. destruct (template_fix_argument_stuck _ cert eq_refl na0 sA0 sB0 A0 B0 x relevant eq_refl)
      as [inner small]. exists inner. rw size_whnf_ne. exact small.
  - exfalso. destruct (spine_snoc_inv (tCoFix mfix0 idx0) _ _ _ _ _ _ _ _ eq_refl same) as [args' [_ heads]].
    destruct (mkApps_eq_inj heads eq_refl eq_refl) as [head _]. discriminate head.
Qed.

Lemma template_fix_argument_frame_steps na sA sB A B :
  template_frame_steps (Σ := Σ) Γ (fun x => tApp na sA sB A B (mkApps (tFix mfix idx) pre) x)
    (template_relevant_argument Γ).
Proof.
  intros x y relevant step.
  destruct (template_fix_argument_step _ step eq_refl na sA sB A B x eq_refl)
    as [[x' [inner [same small]]]|done].
  - left. exists x', inner. exact (same, template_relevant_argument_step relevant inner, small).
  - now right.
Qed.

Lemma template_fix_argument_frame_stops na sA sB A B :
  template_frame_stops (Σ := Σ) Γ (fun x => tApp na sA sB A B (mkApps (tFix mfix idx) pre) x)
    (template_relevant_argument Γ).
Proof.
  intros x relevant stop. exact (template_fix_argument_whnf _ stop eq_refl na sA sB A B x relevant eq_refl).
Qed.
End FixArgument.

Section Transport.
Context {cf : checker_flags} {Σ : global_env_ext}.

Definition template_head_task_transport {Γ t t'} (same : t = t') (task : template_head_task (Σ := Σ) Γ t) :
  template_head_task (Σ := Σ) Γ t' :=
  eq_rect t (template_head_task Γ) task t' same.

Lemma template_head_task_transport_size {Γ t t'} (same : t = t') task :
  template_head_task_size (template_head_task_transport (Γ := Γ) same task) = template_head_task_size task.
Proof. now destruct same. Qed.
End Transport.

(** The evaluator reduces the recursive argument of a fixpoint spine once it
    knows the argument is relevant. *)
Corollary template_fix_argument_smaller {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : C.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
  {Γ mfix idx narg fn pre suffix} (b : app_annot)
  (unfolded : unfold_fix mfix idx = Some (narg, fn)) (length_pre : #|pre| = narg)
  (relevant : template_relevant_argument (Σ := Σ) Γ b.(aa_arg))
  (parent : template_head_task (Σ := Σ) Γ (mkApps (tFix mfix idx) (pre ++ b :: suffix))) :
  ∑ inner : template_head_task Γ b.(aa_arg),
    template_task_lt (task_head Γ b.(aa_arg) inner) (task_head Γ _ parent).
Proof.
  pose (whole := template_head_task_transport
    (eq_trans (f_equal (mkApps (tFix mfix idx)) (app_assoc pre [b] suffix))
      (mkApps_app (tFix mfix idx) (pre ++ [b]) suffix)) parent).
  destruct (template_spine_head_bound Γ _ suffix whole) as [spine bounded].
  pose (spine' := template_head_task_transport (mkApps_app (tFix mfix idx) pre [b]) spine).
  destruct spine' as [w red stop] eqn:spine_shape.
  destruct (template_forced_reduction _ red _ _
    (template_fix_argument_frame_steps wfΣ hInj hNorm hComparison unfolded length_pre
      b.(aa_name) b.(aa_sdom) b.(aa_scod) b.(aa_dom) b.(aa_cod))
    (template_fix_argument_frame_stops wfΣ hInj unfolded length_pre
      b.(aa_name) b.(aa_sdom) b.(aa_scod) b.(aa_dom) b.(aa_cod))
    b.(aa_arg) relevant eq_refl stop) as [inner smaller].
  exists inner.
  assert (chain : template_head_task_size inner <= template_head_task_size parent).
  { pose proof (template_head_task_transport_size (Γ := Γ) (mkApps_app (tFix mfix idx) pre [b]) spine) as same1.
    fold spine' in same1.
    pose proof (template_head_task_transport_size (Γ := Γ)
      (eq_trans (f_equal (mkApps (tFix mfix idx)) (app_assoc pre [b] suffix))
        (mkApps_app (tFix mfix idx) (pre ++ [b]) suffix)) parent) as same2.
    fold whole in same2.
    assert (shape : template_head_task_size spine' = (certified_derivation_size _ red + certified_derivation_size _ stop)%nat) by (rw spine_shape; reflexivity).
    change (pre ++ [b] ++ suffix) with (pre ++ b :: suffix) in same2. lia. }
  destruct (Compare_dec.lt_dec (template_head_task_size inner) (template_head_task_size parent))
    as [less|more].
  - now left.
  - right. split; [cbn [template_task_certificate]; lia|].
    cbn [template_task_syntax]. rw size_mkApps list_size_app. cbn.
    destruct b; unfold annot_size; cbn. lia.
Qed.

Arguments head_task_end {cf Σ Γ t} _.
Arguments head_task_red {cf Σ Γ t} _.
Arguments head_task_stop {cf Σ Γ t} _.
Arguments type_task_left_form {cf Σ Γ A B s} _.
Arguments type_task_right_form {cf Σ Γ A B s} _.
Arguments type_task_left {cf Σ Γ A B s} _.
Arguments type_task_right {cf Σ Γ A B s} _.
Arguments value_task_left {cf Σ Γ t u A s} _.
Arguments value_task_right {cf Σ Γ t u A s} _.

(** Removing a forced reduction prefix retains the caller's actual tail.
    In particular it does not select a fresh normalization certificate for
    the partially evaluated application or fixpoint spine. *)
Section Prefixes.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ).
Local Abbreviation csize c := (certified_derivation_size _ c).

Definition template_head_prefix_statement j (prefix : C.certified_derivation Σ j) : Type :=
  match j as j0 return C.certified_derivation Σ j0 -> Type with
  | C.nj_red Γ t u => fun prefix => forall parent : template_head_task (Σ := Σ) Γ t,
      ∑ residual : template_head_task (Σ := Σ) Γ u,
        (residual.(head_task_end) = parent.(head_task_end)) *
        (template_head_task_size residual <= template_head_task_size parent) *
        (0 < template_red_length prefix ->
          template_head_task_size residual < template_head_task_size parent)
  | _ => fun _ => unit
  end prefix.

Lemma template_head_after_prefix j (prefix : C.certified_derivation Σ j) :
  template_head_prefix_statement j prefix.
Proof.
  induction prefix; cbn [template_head_prefix_statement] in *; try exact tt.
  - intro parent. exists parent. split; [split; [reflexivity|lia]|].
    intro positive. change (0 < 0) in positive. lia.
  - intros [w red stopped]. unfold C.whred in red. depelim red.
    + exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj stopped prefix1).
    + pose proof (same := PCUICNormalComplete.weak_head_step_unique wfΣ _ _ _ _ prefix1 red1).
      subst u0.
      destruct (IHprefix2 {| head_task_end := w; head_task_red := red2;
        head_task_stop := stopped |}) as [residual [[endpoint bounded] strict]].
      assert (smaller : template_head_task_size residual <
        template_head_task_size {| head_task_end := w;
          head_task_red := C.dn_red_step Σ Γ t u w red1 red2; head_task_stop := stopped |}).
      { change (template_head_task_size residual <= csize red2 + csize stopped) in bounded.
        change (template_head_task_size residual < S (csize red1 + csize red2) + csize stopped).
        lia. }
      exists residual. split; [split; [exact endpoint|lia]|]. intros positive. exact smaller.
Qed.

Corollary template_head_after_nonempty_prefix Γ t u (prefix : C.whred Σ Γ t u)
  (nonempty : 0 < template_red_length prefix) (parent : template_head_task (Σ := Σ) Γ t) :
  ∑ residual : template_head_task (Σ := Σ) Γ u,
    (residual.(head_task_end) = parent.(head_task_end)) *
    template_task_lt (task_head Γ u residual) (task_head Γ t parent).
Proof.
  destruct (template_head_after_prefix _ prefix parent) as [residual [[endpoint bounded] smaller]].
  exists residual. split; [exact endpoint|]. left. exact (smaller nonempty).
Qed.
End Prefixes.

Section EndpointOrder.
Context {cf : checker_flags} {Σ : global_env_ext}.
Local Abbreviation csize c := (certified_derivation_size _ c).

Lemma template_task_lt_trans (child middle parent : template_task (Σ := Σ)) :
  template_task_lt child middle -> template_task_lt middle parent -> template_task_lt child parent.
Proof.
  unfold template_task_lt. intros [first|[first syntax1]] [second|[second syntax2]].
  all: first [left; lia|right; split; lia].
Qed.

(** Rechecking the endpoint of a smaller head task is smaller too. A
    nonempty reduction strictly decreases the certificate component; a
    reflexive reduction leaves the original task unchanged. *)
Lemma template_head_endpoint_smaller Γ t (inner : template_head_task (Σ := Σ) Γ t)
  (parent : template_task (Σ := Σ))
  (smaller : template_task_lt (task_head Γ t inner) parent) :
  template_task_lt
    (task_head Γ inner.(head_task_end)
      {| head_task_end := inner.(head_task_end);
         head_task_red := C.dn_red_refl Σ Γ inner.(head_task_end);
         head_task_stop := inner.(head_task_stop) |}) parent.
Proof.
  destruct inner as [w red stop]. unfold C.whred in red. depelim red; [exact smaller|].
  destruct smaller as [less|[same syntax]]; left.
  - change (1 + csize stop < template_task_certificate parent).
    change (S (csize red1 + csize red2) + csize stop < template_task_certificate parent) in less.
    pose proof (certified_derivation_size_positive _ red1).
    pose proof (certified_derivation_size_positive _ red2). lia.
  - change (1 + csize stop < template_task_certificate parent).
    change ((S (csize red1 + csize red2) + csize stop)%nat = template_task_certificate parent) in same.
    pose proof (certified_derivation_size_positive _ red1).
    pose proof (certified_derivation_size_positive _ red2). lia.
Qed.
End EndpointOrder.

Section NonemptyHeads.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hNorm : C.DeepNormalizationIn Σ) (hInj : Property1 Σ).
Lemma template_head_task_reduces Γ t u (step : C.whred1 Σ Γ t u)
  (task : template_head_task (Σ := Σ) Γ t) :
  0 < template_red_length task.(head_task_red).
Proof.
  destruct task as [w red stop]. unfold C.whred in red. depelim red.
  - exfalso. exact (PCUICNormalComplete.deep_whnf_nostep wfΣ hNorm hInj stop step).
  - change (0 < S (template_red_length red2)). lia.
Qed.
End NonemptyHeads.
