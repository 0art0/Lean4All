(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICNestedPositivity PCUICPositivityReduction PCUICAnnotationSkeleton.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

(** The installed Rocq kernel is an independent oracle for the shapes below. *)
Set Warnings "-register-all".
Module RocqExamples.
Inductive rose : Type := node : list rose -> rose.
Inductive double_rose : Type := double_node : list (list double_rose) -> double_rose.
Inductive function_rose : Type := function_node : (nat -> list function_rose) -> function_rose.
Inductive callback (A : Type) : Type := callback_node : (A -> nat) -> callback A.
Fail Inductive bad_callback : Type := bad_callback_node : callback bad_callback -> bad_callback.
Inductive phantom (A : Type) : Type := phantom_node : phantom A.
Inductive phantom_rose : Type := phantom_rose_node : phantom (phantom_rose -> nat) -> phantom_rose.
Inductive indexed (A : Type) : Type -> Type := indexed_node : indexed A A.
Fail Inductive bad_index : Type := bad_index_node : indexed nat bad_index -> bad_index.
Fail Inductive negative : Type := negative_node : (negative -> nat) -> negative.
Inductive nonuniform (A : Type) : Type := nonuniform_node : nonuniform (list A) -> nonuniform A.
Fail Inductive bad_nonuniform : Type := bad_nonuniform_node : nonuniform bad_nonuniform -> bad_nonuniform.
Inductive mutual_left (A : Type) : Type := ml : A -> mutual_right A -> mutual_left A
with mutual_right (A : Type) : Type := mr : mutual_left A -> mutual_right A.
Fail Inductive bad_mutual : Type := bad_mutual_node : mutual_left bad_mutual -> bad_mutual.
(** Accepted by Rocq, deliberately rejected by the container-only policy. *)
Inductive equality_nested : Type :=
| equality_node : forall x y : equality_nested, x = y -> equality_nested.
End RocqExamples.
Set Warnings "+register-all".

Definition nested_test_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition nested_test_kn s : kername := (MPfile ["NestedPositivity"], s).
Definition nested_test_ind s := mkInd (nested_test_kn s) 0.
Definition nested_test_product A B := tProd nested_test_name Sort.type0 Sort.type0 A B.
Definition nested_test_params : context := [vass nested_test_name Sort.type1 (tSort Sort.type0)].
Definition nested_test_list A := tInd (nested_test_ind "list") [] [A].
Definition nested_test_marker s := mkInd (nested_test_kn s) 0.

(** These fixtures retain the declaration fields read by positivity. Constructor
    typing is a separate premise, not asserted by these shape tests. *)
Definition nested_test_ctor args : constructor_body :=
  {| cstr_name := "ctor"; cstr_args := args; cstr_indices := [];
     cstr_type := tSort Sort.type0; cstr_arity := context_assumptions args |}.
Definition nested_test_body (params : context) (ctors : list constructor_body) : one_inductive_body :=
  {| ind_name := "body"; ind_indices := []; ind_sort := Sort.type0;
     ind_type := it_mkProd_or_LetIn params Sort.type1 (tSort Sort.type0);
     ind_type_sort := Sort.type1; ind_kelim := Some IntoAny;
     ind_ctors := ctors; ind_projs := []; ind_relevance := Relevant |}.
Definition nested_test_block params body : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := context_assumptions params; ind_npars_rec := context_assumptions params;
     ind_params := params; ind_bodies := [body]; ind_universes := Monomorphic_ctx;
     ind_variance := None |}.
Definition nested_test_outer_body := nested_test_body [] [].
Definition nested_test_outer := nested_test_block [] nested_test_outer_body.
Definition nested_test_self := tInd (nested_test_ind "rose") [] [].
Definition nested_test_nil := nested_test_ctor [].
Definition nested_test_cons := nested_test_ctor
  [vass nested_test_name Sort.type0 (nested_test_list (tRel 1));
   vass nested_test_name Sort.type0 (tRel 0)].
Definition nested_test_list_body := nested_test_body nested_test_params [nested_test_nil; nested_test_cons].
Definition nested_test_list_block := nested_test_block nested_test_params nested_test_list_body.

Definition nested_test_phantom_body := nested_test_body nested_test_params [nested_test_nil].
Definition nested_test_phantom_block := nested_test_block nested_test_params nested_test_phantom_body.

Lemma nested_product_reduction_rigid Σ Γ na sA sB A B reduct :
  positivity_red Σ Γ (tProd na sA sB A B) reduct ->
  reduct = tProd na sA sB A B.
Proof.
  intro h. change (positivity_reduction Σ Γ (tProd na sA sB A B) reduct) in h.
  inversion h; subst.
  - reflexivity.
  - match goal with h : positivity_step _ _ _ _ |- _ => inversion h end;
    match goal with
    | e : mkApps _ _ = _ |- _ =>
      apply (f_equal head) in e; rewrite head_mkApps in e; discriminate
    | e : _ = mkApps _ _ |- _ =>
      apply (f_equal head) in e; rewrite head_mkApps in e; discriminate
    end.
Qed.

Lemma nested_inductive_reduction_rigid Σ Γ ind u args reduct :
  positivity_red Σ Γ (tInd ind u args) reduct -> reduct = tInd ind u args.
Proof.
  intro h. change (positivity_reduction Σ Γ (tInd ind u args) reduct) in h.
  inversion h; subst.
  - reflexivity.
  - match goal with h : positivity_step _ _ _ _ |- _ => inversion h end;
    match goal with
    | e : mkApps _ _ = _ |- _ =>
      apply (f_equal head) in e; rewrite head_mkApps in e; discriminate
    | e : _ = mkApps _ _ |- _ =>
      apply (f_equal head) in e; rewrite head_mkApps in e; discriminate
    end.
Qed.

Lemma nested_product_domain Σ kn md heads Γ na sA sB A B :
  nested_positive_argument Σ kn md heads Γ (tProd na sA sB A B) ->
  no_block_occ kn Γ A.
Proof.
  intro h. remember (tProd na sA sB A B) as target eqn:e in h.
  induction h; inversion e; subst.
  - unfold no_block_occ in *. cbn in *.
    match goal with h : is_true ((_ && _) && (_ && _)) |- _ =>
      move/andP: h => [/andP [ha hb] /andP [ia ib]];
      apply/andP; split; assumption
    end.
  - assumption.
  - match goal with h : positivity_red _ _ (tProd _ _ _ _ _) _ |- _ =>
      apply nested_product_reduction_rigid in h; subst; auto
    end.
Qed.

(** An index telescope that depends on the recursive block cannot provide
    a nesting step, even when the actual index values are block-free. *)
Lemma reject_recursive_index_types (Σ : global_env_ext) kn md Γ ind u args
  (foreign : ind.(inductive_mind) <> kn)
  (occurs : no_block_occ kn Γ (tInd ind u args) = false)
  (recursive_indices : forall container body,
     declared_inductive Σ ind container body ->
     nested_indices_nonrecursive kn u container.(ind_params) (firstn container.(ind_npars) args) body = false) :
  nested_positive_cstr_arg Σ kn md Γ (tInd ind u args) -> False.
Proof.
  intro h. unfold nested_positive_cstr_arg in h.
  remember (tInd ind u args) as target eqn:e in h.
  remember ([] : list nesting_head) as heads eqn:empty in h.
  induction h; inversion e; subst.
  - match goal with h : is_true (no_block_occ _ _ _) |- _ =>
      rewrite occurs in h; discriminate
    end.
  - match goal with h : mdecl_at_i _ _ _ _ |- _ =>
      destruct h as [same _]; contradiction
    end.
  - match goal with h : positivity_red _ _ (tInd _ _ _) _ |- _ =>
      apply nested_inductive_reduction_rigid in h; subst; auto
    end.
  - contradiction.
  - match goal with
    | declared : declared_inductive _ _ _ _,
      independent : is_true (nested_indices_nonrecursive _ _ _ _ _) |- _ =>
        pose proof (recursive_indices _ _ declared) as bad;
        rewrite bad in independent; discriminate
    end.
Qed.

Section Examples.
Context (Σ : global_env_ext).
Hypothesis declared_list : declared_inductive Σ (nested_test_ind "list")
  nested_test_list_block nested_test_list_body.

Hypothesis declared_phantom : declared_inductive Σ (nested_test_ind "phantom")
  nested_test_phantom_block nested_test_phantom_body.

Ltac no_occurrence := vm_compute; reflexivity.
Ltac abstract_list_constructor :=
  vm_compute;
  repeat first [apply anc_product | apply anc_closed; no_occurrence |
    apply anc_recursive;
      [repeat first [apply All2_nil | apply All2_cons; [eexists; split; [apply up_reduct_red; constructor|apply up_of_refl]|]]
      |repeat constructor; no_occurrence]].

(** The prefix is checked on formal variables, not on actual parameters. *)
Example list_constructor_abstraction :
  abstract_nested_constructor Σ (nested_test_ind "list") (nested_test_marker "list_marker") [] 1
    [tRel 0] nested_test_params
    (nested_constructor_source (nested_test_kn "list") nested_test_list_block
      nested_test_list_body nested_test_cons)
    (tProd nested_test_name Sort.type0 (Sort.sort_of_product Sort.type0 Sort.type0) (tRel 0)
      (nested_test_product (tInd (nested_test_marker "list_marker") [] [])
        (tInd (nested_test_marker "list_marker") [] []))).
Proof. abstract_list_constructor. Qed.

Ltac use_list :=
  eapply npa_nested with (container := nested_test_list_block)
    (body := nested_test_list_body) (nrec := 1);
  [exact declared_list | reflexivity | reflexivity | reflexivity | discriminate | reflexivity |
   cbn; lia | reflexivity | repeat constructor | no_occurrence | vm_compute; reflexivity |];
  let marker := fresh "marker" in intros marker _ _ _ _ _ _.

Ltac direct_rose :=
  eapply npa_recursive with (body := nested_test_outer_body);
  [reflexivity | constructor | split; reflexivity].

Ltac list_constructors element_positive :=
  constructor;
  [ eexists; split; [abstract_list_constructor|];
    cbn [nested_constructor_instance]; apply npc_conclusion; constructor
  | constructor;
    [ eexists; split; [abstract_list_constructor|];
      cbn [nested_constructor_instance nested_test_product];
      apply npc_product;
      [ element_positive
      | apply npc_product;
        [ apply npa_head; [left; reflexivity|constructor]
        | apply npc_conclusion; constructor ] ]
    | constructor ] ].

Example rose_list_argument :
  nested_positive_argument Σ (nested_test_kn "rose") nested_test_outer [] []
    (nested_test_list nested_test_self).
Proof.
  use_list.
  list_constructors direct_rose.
Qed.

Example repeatedly_nested_list_argument :
  nested_positive_argument Σ (nested_test_kn "rose") nested_test_outer [] []
    (nested_test_list (nested_test_list nested_test_self)).
Proof.
  use_list.
  list_constructors ltac:(
    use_list;
    list_constructors direct_rose).
Qed.

Example positive_function_argument :
  nested_positive_cstr_arg Σ (nested_test_kn "rose") nested_test_outer []
    (tProd nested_test_name Sort.type1 Sort.type0 (tSort Sort.type0)
      (nested_test_list nested_test_self)).
Proof.
  apply npa_product; [no_occurrence|].
  use_list. list_constructors direct_rose.
Qed.

(** Rocq accepts a negative-looking parameter when the container never uses
    it. This prevents replacing constructor inspection by an overly restrictive
    requirement that every actual parameter itself be strictly positive. *)
Example phantom_unused_negative_parameter :
  nested_positive_cstr_arg Σ (nested_test_kn "rose") nested_test_outer []
    (tInd (nested_test_ind "phantom") []
      [nested_test_product nested_test_self (tSort Sort.type0)]).
Proof.
  eapply npa_nested with (container := nested_test_phantom_block)
    (body := nested_test_phantom_body) (nrec := 1);
  [exact declared_phantom | reflexivity | reflexivity | reflexivity | discriminate | reflexivity |
   cbn; lia | reflexivity | repeat constructor | no_occurrence | vm_compute; reflexivity |].
  intros marker _ _ _ _ _ _.
  constructor; [|constructor].
  eexists; split; [abstract_list_constructor|].
  cbn [nested_constructor_instance]. apply npc_conclusion. constructor.
Qed.

(** Index-domain independence restricts only nesting containers. An ordinary
    recursive use of an indexed inductive retains the old rule. *)
Definition ordinary_indexed_body : one_inductive_body :=
  {| ind_name := "indexed_self";
     ind_indices := [vass nested_test_name Sort.type1 (tSort Sort.type0)];
     ind_sort := Sort.type0;
     ind_type := nested_test_product (tSort Sort.type0) (tSort Sort.type0);
     ind_type_sort := Sort.type1; ind_kelim := Some IntoAny;
     ind_ctors := []; ind_projs := []; ind_relevance := Relevant |}.

Example ordinary_indexed_recursion :
  nested_positive_cstr_arg Σ (nested_test_kn "indexed_self")
    (nested_test_block [] ordinary_indexed_body)
    [vass nested_test_name Sort.type1 (tSort Sort.type0)]
    (tInd (nested_test_ind "indexed_self") [] [tRel 0]).
Proof.
  apply positive_argument_is_nested.
  eapply pos_arg_concl with (idecl := ordinary_indexed_body).
  - reflexivity.
  - constructor; [constructor; no_occurrence|constructor].
  - split; reflexivity.
Qed.

Example rose_constructor :
  nested_positive_constructor Σ (nested_test_kn "rose") nested_test_outer 0 []
    (nested_test_product (nested_test_list nested_test_self) nested_test_self).
Proof.
  apply npc_outer_product; [exact rose_list_argument|].
  apply npc_outer_conclusion. constructor.
Qed.

Example reject_negative_domain :
  nested_positive_argument Σ (nested_test_kn "rose") nested_test_outer [] []
    (nested_test_product nested_test_self nested_test_self) -> False.
Proof.
  intro h. apply nested_product_domain in h. vm_compute in h. discriminate.
Qed.

(** A recursive occurrence in an index cannot satisfy the nesting rule's
    non-uniform suffix condition, even with all parameters uniform. *)
Example reject_recursive_index :
  All (fun occurrence_term => Box (no_block_occ (nested_test_kn "rose") [] occurrence_term))
    (skipn 1 [tSort Sort.type0; nested_test_self]) -> False.
Proof. intro h. pose proof (All_box_forallb _ _ h) as absent.
  vm_compute in absent. discriminate. Qed.

Example reject_equality_nesting
  (eq_signature : forall container body,
    declared_inductive Σ (nested_test_ind "eq") container body ->
    exists nx nA ny sx sA sy s,
      container.(ind_npars) = 2 /\
      container.(ind_params) = [vass nx sx (tRel 0); vass nA sA (tSort s)] /\
      body.(ind_indices) = [vass ny sy (tRel 1)]) :
  nested_positive_cstr_arg Σ (nested_test_kn "rose") nested_test_outer
    [vass nested_test_name Sort.type0 nested_test_self;
     vass nested_test_name Sort.type0 nested_test_self]
    (tInd (nested_test_ind "eq") [] [nested_test_self; tRel 1; tRel 0]) -> False.
Proof.
  apply reject_recursive_index_types.
  - discriminate.
  - vm_compute. reflexivity.
  - intros container body declared.
    destruct (eq_signature _ _ declared) as
      (nx & nA & ny & sx & sA & sy & s & parameters & context & indices).
    unfold nested_indices_nonrecursive. rewrite parameters context indices.
    vm_compute. reflexivity.
Qed.

End Examples.

Module OccurrenceIndices.

Definition block_name : kername := (MPfile ["OccurrenceTests"], "recursive").
Definition recursive_head := tInd (mkInd block_name 0) [] [].

(** These raw terms isolate occurrence traversal, independently of typing. *)
Definition case_with_indices (indices : list term) : term :=
  tCase {| ci_ind := mkInd (MPfile ["OccurrenceTests"], "foreign") 0;
           ci_npar := 0; ci_relevance := Relevant |}
    {| pparams := []; pindices := indices; psort := Sort.type0;
       puinst := []; pcontext := []; preturn := tSort Sort.type0 |}
    (tRel 0) [].

Check eq_refl : no_ind_occ block_name (case_with_indices []) = true.
Check eq_refl : no_ind_occ block_name (case_with_indices [tSort Sort.type0]) = true.
Check eq_refl : no_ind_occ block_name (case_with_indices [recursive_head]) = false.
Check eq_refl : no_ind_occ block_name
  (case_with_indices [tInd (mkInd (MPfile ["OccurrenceTests"], "foreign") 0) [] [recursive_head]]) = false.

Check eq_refl : no_ind_occ block_name
  (annotation_skeleton (case_with_indices [recursive_head])) = false.

End OccurrenceIndices.
