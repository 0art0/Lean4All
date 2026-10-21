(* Distributed under the terms of the MIT license. *)
(** Positivity and occurrence support for simultaneous instantiation. *)
From MetaRocq.Utils Require Import utils MRPred.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction
  PCUICLiftSubst PCUICClosed PCUICOnFreeVars PCUICSigmaCalculus PCUICTyping.
From MetaRocq.SafeChecker Require Import PCUICPositivityAnnotations
  PCUICPositivityPreservation PCUICSubstitutionSupport PCUICInstantiationSupport
  PCUICPositivityReduce.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Derive Signature for positive_cstr_arg positivity_reduction.

Section Instantiation.
Context {cf : checker_flags} (Σ : global_env_ext).

(** Inversions of argument positivity at a product, a let and an inductive
    node. A product and an inductive node never take a positivity step and a
    let only steps by zeta, so a derivation ending in reduction reduces to
    one of the syntactic rules. *)
Lemma positive_arg_prod_inv {kn md Γ na sA sB A B} :
  positive_cstr_arg Σ kn md Γ (tProd na sA sB A B) ->
  no_block_occ kn Γ (tProd na sA sB A B) +
  (no_block_occ kn Γ A × positive_cstr_arg Σ kn md (Γ ,, vass na sA A) B).
Proof.
  intro positive. remember (tProd na sA sB A B) as t eqn:shape.
  induction positive; try discriminate shape.
  - left. now subst.
  - injection shape; intros; subst. right. split; assumption.
  - subst. depelim p.
    + exact (IHpositive eq_refl).
    + exfalso. exact (step_shape _ _ _ _ p).
Qed.

Lemma positive_arg_let_inv {kn md Γ na s b ty ty' T} :
  positive_cstr_arg Σ kn md Γ (tLetIn na s b ty ty' T) ->
  no_block_occ kn Γ (tLetIn na s b ty ty' T) +
  positive_cstr_arg Σ kn md Γ (ty' {0 := b}).
Proof.
  intro positive. remember (tLetIn na s b ty ty' T) as t eqn:shape.
  induction positive; try discriminate shape.
  - left. now subst.
  - injection shape; intros; subst. right. assumption.
  - subst. depelim p.
    + exact (IHpositive eq_refl).
    + apply let_step_inv in p. subst u. right.
      eapply pos_arg_red; [exact p0|exact positive].
Qed.

Lemma positive_arg_ind_inv {kn md Γ ind u l} :
  positive_cstr_arg Σ kn md Γ (tInd ind u l) ->
  no_block_occ kn Γ (tInd ind u l) +
  (∑ idecl, (u = abstract_ind_instance md) × (#|l| = ind_realargs idecl) ×
    All (no_block_occ kn Γ) l × mdecl_at_i kn md idecl ind).
Proof.
  intro positive. remember (tInd ind u l) as t eqn:shape.
  induction positive; try discriminate shape.
  - left. now subst.
  - injection shape; intros; subst. right. exists idecl.
    refine (_, (_, (_, _))); first [reflexivity|assumption].
  - subst. depelim p.
    + exact (IHpositive eq_refl).
    + exfalso. exact (step_shape _ _ _ _ p).
Qed.

(** Whether positivity of a term is decided by its own syntax: a variable, a
    product, a let or an inductive node. Any other term is positive only
    through reduction or when it does not mention the block. *)
Definition positivity_spine t :=
  match t with tRel _ | tProd _ _ _ _ _ | tLetIn _ _ _ _ _ _ | tInd _ _ _ => true
    | _ => false end.

(** Only preservation of absence is needed. A recovered value is permitted to
    lose an occurrence; positivity never requires the converse implication. *)
Definition positive_value_simulation kn md i (b b' : term) : Type :=
  (no_ind_occ kn b -> no_ind_occ kn b') *
  ((forall k Γ Γ', closedn #|Γ'| (lift0 k b') ->
      positive_cstr_arg Σ kn md Γ (lift0 k b) ->
      positive_cstr_arg Σ kn md Γ' (lift0 k b')) *
   (forall k Γ Γ', closedn #|Γ'| (lift0 k b') ->
      positive_cstr Σ kn md i Γ (lift0 k b) ->
      positive_cstr Σ kn md i Γ' (lift0 k b'))).

Lemma positive_value_simulation_refl kn md i b : positive_value_simulation kn md i b b.
Proof.
  split; [easy|]. split; intros k Γ Γ' closed positive.
  - eapply positive_argument_annotation_transport; [exact positive|reflexivity|exact closed].
  - eapply positive_constructor_annotation_transport; [exact positive|reflexivity|exact closed].
Qed.

Lemma positive_value_simulation_lift kn md i b b'
    (compatible : positive_value_simulation kn md i b b') k :
  positive_value_simulation kn md i (lift0 k b) (lift0 k b').
Proof.
  split.
  - unfold lift0. rw !no_ind_occ_lift. exact compatible.1.
  - split.
    + intros h Γ Γ' closed positive.
      change (is_true (closedn #|Γ'| (lift h 0 (lift k 0 b')))) in closed.
      change (positive_cstr_arg Σ kn md Γ (lift h 0 (lift k 0 b))) in positive.
      change (positive_cstr_arg Σ kn md Γ' (lift h 0 (lift k 0 b'))).
      rw (simpl_lift b' k 0 h 0 ltac:(lia) ltac:(lia)) in closed.
      rw (simpl_lift b k 0 h 0 ltac:(lia) ltac:(lia)) in positive.
      rw (simpl_lift b' k 0 h 0 ltac:(lia) ltac:(lia)). exact (compatible.2.1 (h + k)%nat Γ Γ' closed positive).
    + intros h Γ Γ' closed positive.
      change (is_true (closedn #|Γ'| (lift h 0 (lift k 0 b')))) in closed.
      change (positive_cstr Σ kn md i Γ (lift h 0 (lift k 0 b))) in positive.
      change (positive_cstr Σ kn md i Γ' (lift h 0 (lift k 0 b'))).
      rw (simpl_lift b' k 0 h 0 ltac:(lia) ltac:(lia)) in closed.
      rw (simpl_lift b k 0 h 0 ltac:(lia) ltac:(lia)) in positive.
      rw (simpl_lift b' k 0 h 0 ltac:(lia) ltac:(lia)). exact (compatible.2.2 (h + k)%nat Γ Γ' closed positive).
Qed.

Definition positive_instantiation_simulation kn md i (σ τ : substitutionT) : Type :=
  forall n, positive_value_simulation kn md i (σ n) (τ n).

Lemma positive_instantiation_simulation_up kn md i σ τ
    (compatible : positive_instantiation_simulation kn md i σ τ) k :
  positive_instantiation_simulation kn md i (up k σ) (up k τ).
Proof.
  intros n. unfold up. destruct (k <=? n).
  - rw -(lift0_rename k (σ (n - k))) -(lift0_rename k (τ (n - k))).
    apply positive_value_simulation_lift. exact (compatible (n - k)).
  - apply positive_value_simulation_refl.
Qed.

Lemma positive_instantiation_simulation_cons kn md i σ τ b b'
    (compatible : positive_instantiation_simulation kn md i σ τ)
    (value : positive_value_simulation kn md i b b') :
  positive_instantiation_simulation kn md i (subst_cons b σ) (subst_cons b' τ).
Proof. intros [|n]; [exact value|exact (compatible n)]. Qed.

Lemma instantiated_let_body σ b body :
  subst0 [inst σ b] (inst (up 1 σ) body) = inst (subst_cons (inst σ b) σ) body.
Proof. now rw subst0_inst subst_consn_tip inst_assoc up_Up Up_comp. Qed.

Lemma lifted_instantiation σ t k :
  lift0 k (inst σ t) = inst (fun n => lift0 k (σ n)) t.
Proof.
  rw (lift0_rename k (inst σ t)) (rename_inst (rshiftk k) (inst σ t)) inst_assoc.
  apply inst_ext. intros n. unfold subst_compose.
  rw -(rename_inst (rshiftk k) (σ n)). exact (eq_sym (lift0_rename k (σ n))).
Qed.

Lemma positive_instantiation_simulation_lift kn md i σ τ
    (compatible : positive_instantiation_simulation kn md i σ τ) k :
  positive_instantiation_simulation kn md i
    (fun n => lift0 k (σ n)) (fun n => lift0 k (τ n)).
Proof. intro n. apply positive_value_simulation_lift. exact (compatible n). Qed.

(** Recovery starts from variables and only changes substitutions by entering
    binders or substituting an actually recovered let value. Pointwise
    positivity observations alone do not certify such a recovery step. *)
Context (recovered : term -> term -> Type).

Inductive positive_recovery_substitution kn md i : substitutionT -> substitutionT -> Type :=
| prs_ids : positive_recovery_substitution kn md i ids ids
| prs_up σ τ :
    positive_recovery_substitution kn md i σ τ ->
    positive_recovery_substitution kn md i (up 1 σ) (up 1 τ)
| prs_lift σ τ k :
    positive_recovery_substitution kn md i σ τ ->
    positive_recovery_substitution kn md i
      (fun n => lift0 k (σ n)) (fun n => lift0 k (τ n))
| prs_let σ τ b b' :
    positive_recovery_substitution kn md i σ τ ->
    recovered b b' ->
    positive_value_simulation kn md i (inst σ b) (inst τ b') ->
    positive_recovery_substitution kn md i
      (subst_cons (inst σ b) σ) (subst_cons (inst τ b') τ).

Lemma positive_recovery_substitution_values kn md i σ τ
    (compatible : positive_recovery_substitution kn md i σ τ) :
  positive_instantiation_simulation kn md i σ τ.
Proof.
  induction compatible.
  - intro n. apply positive_value_simulation_refl.
  - now apply positive_instantiation_simulation_up.
  - now apply positive_instantiation_simulation_lift.
  - now apply positive_instantiation_simulation_cons.
Qed.

Definition positivity_instantiation_transport kn md i t t' : Type :=
  forall σ τ, positive_recovery_substitution kn md i σ τ ->
    (no_ind_occ kn (inst σ t) -> no_ind_occ kn (inst τ t')) *
    ((forall Γ Γ', closedn #|Γ'| (inst τ t') ->
        positive_cstr_arg Σ kn md Γ (inst σ t) -> positive_cstr_arg Σ kn md Γ' (inst τ t')) *
     (forall Γ Γ', closedn #|Γ'| (inst τ t') ->
        positive_cstr Σ kn md i Γ (inst σ t) -> positive_cstr Σ kn md i Γ' (inst τ t'))).

Lemma transport_instantiated_value kn md i b b'
    (transport : positivity_instantiation_transport kn md i b b') σ τ
    (compatible : positive_recovery_substitution kn md i σ τ) :
  positive_value_simulation kn md i (inst σ b) (inst τ b').
Proof.
  split; [exact (transport σ τ compatible).1|]. split; intros k Γ Γ' closed positive.
  - rw lifted_instantiation in closed. rw lifted_instantiation in positive. rw lifted_instantiation.
    exact ((transport _ _ (prs_lift kn md i σ τ k compatible)).2.1
      Γ Γ' closed positive).
  - rw lifted_instantiation in closed. rw lifted_instantiation in positive. rw lifted_instantiation.
    exact ((transport _ _ (prs_lift kn md i σ τ k compatible)).2.2
      Γ Γ' closed positive).
Qed.

Lemma instantiation_transport_reference kn md i n :
  positivity_instantiation_transport kn md i (tRel n) (tRel n).
Proof.
  intros σ τ related.
  pose proof (compatible := positive_recovery_substitution_values kn md i σ τ related).
  cbn [inst]. split; [exact (compatible n).1|]. split.
  - intros Γ Γ' closed positive. pose proof (transfer := (compatible n).2.1 0 Γ Γ').
    rw !lift0_p in transfer. exact (transfer closed positive).
  - intros Γ Γ' closed positive. pose proof (transfer := (compatible n).2.2 0 Γ Γ').
    rw !lift0_p in transfer. exact (transfer closed positive).
Qed.

Lemma instantiation_transport_product kn md i na sA sB sA' sB' A A' B B'
    (domains : positivity_instantiation_transport kn md i A A')
    (bodies : positivity_instantiation_transport kn md i B B') :
  positivity_instantiation_transport kn md i
    (tProd na sA sB A B) (tProd na sA' sB' A' B').
Proof.
  intros σ τ compatible.
  pose proof (domain := domains σ τ compatible).
  pose proof (body := bodies _ _ (prs_up kn md i σ τ compatible)).
  assert (absent : no_ind_occ kn (inst σ (tProd na sA sB A B)) ->
    no_ind_occ kn (inst τ (tProd na sA' sB' A' B'))).
  { cbn [inst no_ind_occ]. move/andP=> [a b]. apply/andP; split; [exact (domain.1 a)|exact (body.1 b)]. }
  split; [exact absent|]. split; intros Γ Γ' closed positive;
    cbn [inst] in positive, closed |- *; cbn [closedn] in closed;
    move/andP: closed=> [domain_closed body_closed].
  - move: (positive_arg_prod_inv positive) => {positive} [i0|[i0 positive]].
    + apply pos_arg_closed. unfold no_block_occ in *. move/andP: i0=> [_ occurrence].
      apply/andP; split; [cbn; now rw domain_closed body_closed|exact (absent occurrence)].
    + apply pos_arg_ass.
      * unfold no_block_occ in *. move/andP: i0=> [_ occurrence].
        apply/andP; split; [exact domain_closed|exact (domain.1 occurrence)].
      * exact (body.2.1 (Γ ,, vass na sA (inst σ A))
          (Γ' ,, vass na sA' (inst τ A')) body_closed positive).
  - depelim positive. apply pos_ass.
    + exact (domain.2.1 _ _ domain_closed p).
    + exact (body.2.2 (Γ ,, vass na sA (inst σ A))
        (Γ' ,, vass na sA' (inst τ A')) body_closed positive).
Qed.

Lemma instantiation_transport_let kn md i na s s' b b' A A' body body' T T'
    (value_recovered : recovered b b')
    (values : positivity_instantiation_transport kn md i b b')
    (bodies : positivity_instantiation_transport kn md i body body')
    (annotations : forall σ τ, positive_recovery_substitution kn md i σ τ ->
      no_ind_occ kn (inst σ A) -> no_ind_occ kn (inst τ A')) :
  positivity_instantiation_transport kn md i
    (tLetIn na s b A body T) (tLetIn na s' b' A' body' T').
Proof.
  intros σ τ compatible.
  pose proof (value := values σ τ compatible).
  pose proof (body_open := bodies _ _ (prs_up kn md i σ τ compatible)).
  pose proof (body_transfer := bodies _ _ (prs_let kn md i σ τ b b' compatible value_recovered (transport_instantiated_value kn md i b b' values σ τ compatible))).
  assert (absent : no_ind_occ kn (inst σ (tLetIn na s b A body T)) ->
    no_ind_occ kn (inst τ (tLetIn na s' b' A' body' T'))).
  { cbn [inst no_ind_occ]. move/andP=> [/andP [bv annotation_absent] bd]. apply/andP; split.
    - apply/andP; split; [exact (value.1 bv)|exact (annotations σ τ compatible annotation_absent)].
    - exact (body_open.1 bd). }
  split; [exact absent|]. split; intros Γ Γ' closed positive;
    cbn [inst] in positive, closed |- *.
  - move: (positive_arg_let_inv positive) => {positive} [i0|positive].
    + apply pos_arg_closed. unfold no_block_occ in *. move/andP: i0=> [_ occurrence].
      apply/andP; split; [exact closed|exact (absent occurrence)].
    + apply pos_arg_let. unfold subst1 in positive.
      rw instantiated_let_body in positive. rw instantiated_let_body.
      apply (body_transfer.2.1 Γ Γ'); [|exact positive].
      rw -instantiated_let_body. cbn [closedn] in closed.
      move/andP: closed=> [/andP [/andP [value_closed _] body_closed] _].
      apply closedn_subst0; [cbn; now rw value_closed|cbn; now rw Nat.add_1_r].
  - depelim positive. apply pos_let.
    rw instantiated_let_body in positive. rw instantiated_let_body.
    apply (body_transfer.2.2 Γ Γ'); [|exact positive].
    rw -instantiated_let_body. cbn [closedn] in closed.
    move/andP: closed=> [/andP [/andP [value_closed _] body_closed] _].
    apply closedn_subst0; [cbn; now rw value_closed|cbn; now rw Nat.add_1_r].
Qed.
End Instantiation.
