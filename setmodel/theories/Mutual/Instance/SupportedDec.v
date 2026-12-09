(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import ssreflect.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICReflect.
From MetaRocq.SetModel Require Import ConsistencySpec.

(** * Deciding the side conditions of the consistency theorem

    Boolean versions of [only_supported], [axiom_free] and the [safe_axioms]
    predicates, with reflection lemmas. *)

Lemma forallb_Forall_iff {A} (P : A -> Prop) (p : A -> bool) l :
  (forall x, p x <-> P x) -> forallb p l <-> Forall P l.
Proof.
  intros h. symmetry. apply reflect_iff, forallbP. intros x. apply iff_reflect. symmetry. exact (h x).
Qed.

Fixpoint safe_axioms_declsb (em ac : bool) (decls : global_declarations) : bool :=
  match decls with
  | [] => true
  | (_, ConstantDecl cb) :: rest =>
    option_default (fun _ => true) cb.(cst_body)
      (option_default (fun _ => true) cb.(cst_quot) (safe_axiom_type em ac rest cb.(cst_type))) &&
    safe_axioms_declsb em ac rest
  | (_, InductiveDecl _) :: rest => safe_axioms_declsb em ac rest
  end.

Lemma safe_axioms_declsb_spec em ac decls : safe_axioms_declsb em ac decls <-> safe_axioms_decls em ac decls.
Proof.
  induction decls as [|[kn [cb|mdecl]] rest IH]; cbn; [easy| |exact IH].
  rw andb_and IH. destruct (cst_body cb); cbn.
  - split; intros [h1 h2]; split; try exact h2; [discriminate|reflexivity].
  - destruct (cst_quot cb); cbn; [|intuition congruence].
    split; intros [h1 h2]; split; try exact h2; [intros _ e; discriminate e|reflexivity].
Qed.

Definition safe_axiomsb (Σ : global_env) : bool := safe_axioms_declsb false false Σ.(declarations).
Definition classical_safe_axiomsb (Σ : global_env) : bool := safe_axioms_declsb true false Σ.(declarations).
Definition choice_safe_axiomsb (Σ : global_env) : bool := safe_axioms_declsb true true Σ.(declarations).

Lemma safe_axiomsb_spec Σ : safe_axiomsb Σ <-> safe_axioms Σ.
Proof. apply safe_axioms_declsb_spec. Qed.

Lemma classical_safe_axiomsb_spec Σ : classical_safe_axiomsb Σ <-> classical_safe_axioms Σ.
Proof. apply safe_axioms_declsb_spec. Qed.

Lemma choice_safe_axiomsb_spec Σ : choice_safe_axiomsb Σ <-> choice_safe_axioms Σ.
Proof. apply safe_axioms_declsb_spec. Qed.

Definition variant_ctorb (kn : kername) (cdecl : constructor_body) : bool :=
  forallb (fun d => no_ind_occ kn d.(decl_type) && option_default (no_ind_occ kn) d.(decl_body) true)
    cdecl.(cstr_args) &&
  forallb (no_ind_occ kn) cdecl.(cstr_indices).

Lemma variant_ctorb_spec kn cdecl : variant_ctorb kn cdecl <-> variant_ctor kn cdecl.
Proof.
  unfold variant_ctorb, variant_ctor. rw andb_and.
  split; intros [h1 h2]; split; try exact h2.
  all: eapply forallb_Forall_iff; [|eassumption].
  all: intros d; rw andb_and; reflexivity.
Qed.

Definition variant_declb (kn : kername) (mdecl : mutual_inductive_body) : bool :=
  forallb (fun idecl => forallb (variant_ctorb kn) idecl.(ind_ctors)) mdecl.(ind_bodies).

Lemma variant_declb_spec kn mdecl : variant_declb kn mdecl <-> variant_decl kn mdecl.
Proof.
  apply forallb_Forall_iff. intros idecl. apply forallb_Forall_iff. apply variant_ctorb_spec.
Qed.

Definition lets_no_occb (kn : kername) (cdecl : constructor_body) : bool :=
  forallb (fun d => option_default (no_ind_occ kn) d.(decl_body) true) cdecl.(cstr_args).

Lemma lets_no_occb_spec kn cdecl :
  lets_no_occb kn cdecl <->
  Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true) cdecl.(cstr_args).
Proof. apply forallb_Forall_iff. reflexivity. Qed.

Definition prop_blockb (kn : kername) (mdecl : mutual_inductive_body) : bool :=
  forallb (fun idecl => Sort.is_propositional idecl.(ind_sort) && forallb (lets_no_occb kn) idecl.(ind_ctors))
    mdecl.(ind_bodies).

Lemma prop_blockb_spec kn mdecl : prop_blockb kn mdecl <-> prop_block kn mdecl.
Proof.
  apply forallb_Forall_iff. intros idecl. rw andb_and.
  rw (forallb_Forall_iff _ _ _ (lets_no_occb_spec kn)). reflexivity.
Qed.

Definition rel_blockb (kn : kername) (mdecl : mutual_inductive_body) : bool :=
  forallb (fun idecl =>
    negb (Sort.is_propositional idecl.(ind_sort)) &&
    forallb (fun cdecl => lets_no_occb kn cdecl && rec_args_ok kn [] (List.rev cdecl.(cstr_args)))
      idecl.(ind_ctors))
    mdecl.(ind_bodies).

Lemma rel_blockb_spec kn mdecl : rel_blockb kn mdecl <-> rel_block kn mdecl.
Proof.
  apply forallb_Forall_iff. intros idecl. rw !andb_and.
  have e1 : negb (Sort.is_propositional idecl.(ind_sort)) <-> Sort.is_propositional idecl.(ind_sort) = false
    by (destruct Sort.is_propositional; cbn; split; congruence).
  have e3 : forallb (fun cdecl => lets_no_occb kn cdecl && rec_args_ok kn [] (List.rev cdecl.(cstr_args)))
              idecl.(ind_ctors) <->
            Forall (fun cdecl => Forall (fun d => option_default (no_ind_occ kn) d.(decl_body) true)
                                   cdecl.(cstr_args) /\
                                 rec_args_ok kn [] (List.rev cdecl.(cstr_args))) idecl.(ind_ctors).
  { apply forallb_Forall_iff. intros cdecl. rw andb_and lets_no_occb_spec. reflexivity. }
  rw e1 e3. tauto.
Qed.

Definition supported_declb (kn : kername) (mdecl : mutual_inductive_body) : bool :=
  variant_declb kn mdecl || prop_blockb kn mdecl || rel_blockb kn mdecl.

Lemma supported_declb_spec kn mdecl : supported_declb kn mdecl <-> supported_decl kn mdecl.
Proof.
  unfold supported_declb, supported_decl, is_true. rw !orb_true_iff.
  rw -(variant_declb_spec kn mdecl) -(prop_blockb_spec kn mdecl) -(rel_blockb_spec kn mdecl). tauto.
Qed.

Definition plain_telb (kn : kername) (Δ : context) : bool :=
  forallb (fun d => option_default (no_ind_occ kn) d.(decl_body) true &&
    match d.(decl_body) with
    | None => no_ind_occ kn d.(decl_type) || prod_ind_shape kn d.(decl_type)
    | Some _ => true
    end) Δ.

Lemma plain_telb_spec kn Δ : plain_telb kn Δ <-> plain_tel kn Δ.
Proof.
  apply forallb_Forall_iff. intros d. rw andb_and.
  destruct (decl_body d); cbn; split; intros [h1 h2]; split; try easy.
Qed.

Definition plain_positivityb (kn : kername) (mdecl : mutual_inductive_body) : bool :=
  forallb (fun d => no_ind_occ kn d.(decl_type) && option_default (no_ind_occ kn) d.(decl_body) true)
    mdecl.(ind_params) &&
  forallb (fun idecl => forallb (fun cdecl => plain_telb kn cdecl.(cstr_args)) idecl.(ind_ctors))
    mdecl.(ind_bodies).

Lemma plain_positivityb_spec kn mdecl : plain_positivityb kn mdecl <-> plain_positivity kn mdecl.
Proof.
  unfold plain_positivityb, plain_positivity. rw andb_and.
  rw (forallb_Forall_iff (fun d => no_ind_occ kn d.(decl_type) /\ option_default (no_ind_occ kn) d.(decl_body) true)).
  { intros d. rw andb_and. reflexivity. }
  rw (forallb_Forall_iff (fun idecl => Forall (fun cdecl => plain_tel kn cdecl.(cstr_args)) idecl.(ind_ctors))).
  { intros idecl. apply forallb_Forall_iff. intros cdecl. apply plain_telb_spec. }
  reflexivity.
Qed.

(** A non-propositional sort is allowed exactly when the eliminations are
    [IntoAny]. *)
Definition sprop_elim_proofsb (mdecl : mutual_inductive_body) : bool :=
  forallb (fun idecl =>
    match idecl.(ind_sort), idecl.(ind_kelim) with
    | sSProp, Some IntoAny => forallb constructor_fields_are_proofs idecl.(ind_ctors)
    | _, _ => true
    end) mdecl.(ind_bodies).

Lemma sprop_elim_proofsb_spec mdecl : sprop_elim_proofsb mdecl <-> sprop_elim_proofs mdecl.
Proof.
  apply forallb_Forall_iff. intros idecl.
  have hf : forallb constructor_fields_are_proofs idecl.(ind_ctors) <->
            Forall (fun cdecl => constructor_fields_are_proofs cdecl) idecl.(ind_ctors)
    by (apply forallb_Forall_iff; reflexivity).
  destruct (ind_sort idecl) as [| |u] eqn:es; [|split; [easy|intros _; easy]|split; [easy|intros _; easy]].
  destruct (ind_kelim idecl) as [[]|] eqn:ek.
  all: split; [intros h _ s hs hal|intros h].
  all: cbn in *.
  all: first [ easy | (destruct s; cbn in *; congruence) | now apply hf
             | (apply hf; apply (h eq_refl Sort.type0); reflexivity) ].
Qed.

Definition plain_declb (kn : kername) (mdecl : mutual_inductive_body) : bool :=
  plain_positivityb kn mdecl && sprop_elim_proofsb mdecl.

Lemma plain_declb_spec kn mdecl : plain_declb kn mdecl <-> plain_decl kn mdecl.
Proof.
  unfold plain_declb, plain_decl. rw andb_and plain_positivityb_spec sprop_elim_proofsb_spec.
  reflexivity.
Qed.

Definition only_supportedb (Σ : global_env) : bool :=
  forallb (fun d => match d.2 with
                    | InductiveDecl mdecl => supported_declb d.1 mdecl && plain_declb d.1 mdecl
                    | ConstantDecl _ => true end)
    Σ.(declarations).

Lemma only_supportedb_spec Σ : only_supportedb Σ <-> only_supported Σ.
Proof.
  apply forallb_Forall_iff. intros [kn [cb|mdecl]]; cbn; [easy|].
  rw andb_and supported_declb_spec plain_declb_spec. reflexivity.
Qed.

Definition axiom_freeb (Σ : global_env) : bool :=
  forallb (fun d => match d.2 with
                    | ConstantDecl cb =>
                      option_default (fun _ => true) cb.(cst_body) (option_default (fun _ => true) cb.(cst_quot) false)
                    | InductiveDecl _ => true end)
    Σ.(declarations).

Lemma axiom_freeb_spec Σ : axiom_freeb Σ <-> axiom_free Σ.
Proof.
  apply forallb_Forall_iff. intros [kn [cb|mdecl]]; cbn; [|easy].
  destruct (cst_body cb), (cst_quot cb); cbn; intuition congruence.
Qed.

Lemma axiom_freeP Σ : reflect (axiom_free Σ) (axiom_freeb Σ).
Proof. apply iff_reflect. symmetry. apply axiom_freeb_spec. Qed.

Lemma safe_axiomsP Σ : reflect (safe_axioms Σ) (safe_axiomsb Σ).
Proof. apply iff_reflect. symmetry. apply safe_axiomsb_spec. Qed.

Lemma classical_safe_axiomsP Σ : reflect (classical_safe_axioms Σ) (classical_safe_axiomsb Σ).
Proof. apply iff_reflect. symmetry. apply classical_safe_axiomsb_spec. Qed.

Lemma choice_safe_axiomsP Σ : reflect (choice_safe_axioms Σ) (choice_safe_axiomsb Σ).
Proof. apply iff_reflect. symmetry. apply choice_safe_axiomsb_spec. Qed.

Lemma only_supportedP Σ : reflect (only_supported Σ) (only_supportedb Σ).
Proof. apply iff_reflect. symmetry. apply only_supportedb_spec. Qed.
