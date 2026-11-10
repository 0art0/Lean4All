(* Distributed under the terms of the MIT license. *)
(** A declaration need not be usable as a source for the current nested
    abstraction. Rejection of the phantom-hidden example is an explicit
    language-policy choice for the proposed declaration certificate. These
    tests characterize that restriction, including its difference from the
    old positivity criterion; they do not claim runtime integration. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICUniformParameters PCUICUniformParametersTests PCUICAstUtils PCUICPositivityReduction.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

Module RocqPhantomUniformity.
  Inductive phantom (A : Type) : Type := phantom_intro.
  Inductive hidden (F : Type -> Type) : Type :=
  | hidden_intro : phantom (F (hidden F)) -> hidden F.
  Inductive nested_hidden : Type :=
  | nested_hidden_intro : hidden (fun _ => nested_hidden) -> nested_hidden.
End RocqPhantomUniformity.

(** These rejection proofs use the production weak-head reduction, not a
    mock identity reduction. A neutral application cannot expose a new head. *)
Lemma uniform_neutral_no_step Σ Γ t reduct : positivity_step Σ Γ t reduct ->
  forall k, head t = tRel k -> False.
Proof.
  induction 1; intros neutral_index eq; try discriminate.
  - rw head_mkApps in eq. discriminate.
  - rw head_mkApps in eq. discriminate.
  - rw head_mkApps in eq. discriminate.
  - apply (IHX neutral_index).
    change (head (mkApp (mk_app_annot na sA sB A B a) f) = tRel neutral_index) in eq.
    now rw head_tapp in eq.
  - rw head_mkApps in eq. discriminate.
Qed.

Lemma uniform_inert_reduction Σ Γ t reduct :
  (exists k, head t = tRel k) \/
  (exists ind u args, t = tInd ind u args) \/
  (exists na sA sB A B, t = tProd na sA sB A B) ->
  positivity_red Σ Γ t reduct -> reduct = t.
Proof.
  intros inert reduced. change (positivity_reduction Σ Γ t reduct) in reduced.
  inversion reduced; subst; [reflexivity |]. exfalso.
  destruct inert as [[k eq] | [[ind0 [inst0 [args0 eq]]] | [na0 [sA0 [sB0 [A0 [B0 eq]]]]]]].
  - eapply uniform_neutral_no_step; eassumption.
  - subst t. match goal with h : positivity_step _ _ _ _ |- _ => inversion h end;
      match goal with e : mkApps _ _ = _ |- _ =>
        apply (f_equal head) in e; rw head_mkApps in e; discriminate end.
  - subst t. match goal with h : positivity_step _ _ _ _ |- _ => inversion h end;
      match goal with e : mkApps _ _ = _ |- _ =>
        apply (f_equal head) in e; rw head_mkApps in e; discriminate end.
Qed.

Inductive uniform_obstruction (kn : kername) : term -> Prop :=
| uo_neutral na sA sB A B k arg :
    no_ind_occ kn (tApp na sA sB A B (tRel k) arg) = false ->
    uniform_obstruction kn (tApp na sA sB A B (tRel k) arg)
| uo_inductive ind u args arg :
    no_ind_occ kn (tInd ind u args) = false ->
    ind.(inductive_mind) <> kn -> In arg args -> uniform_obstruction kn arg ->
    uniform_obstruction kn (tInd ind u args)
| uo_product na sA sB A B :
    no_ind_occ kn (tProd na sA sB A B) = false ->
    uniform_obstruction kn A -> uniform_obstruction kn (tProd na sA sB A B).

Lemma uniform_obstruction_absent kn t :
  uniform_obstruction kn t -> no_ind_occ kn t = false.
Proof. destruct 1; assumption. Qed.

Lemma uniform_obstruction_rigid Σ Γ kn t reduct :
  uniform_obstruction kn t -> positivity_red Σ Γ t reduct -> reduct = t.
Proof.
  intros blocked reduced. eapply uniform_inert_reduction; [|exact reduced].
  destruct blocked.
  - left. eexists; reflexivity.
  - right; left. do 3 eexists; reflexivity.
  - right; right. do 5 eexists; reflexivity.
Qed.

Lemma uniform_obstruction_excludes_source Σ kn u heads nonproof compare n
    (own_heads : forall ind, heads ind -> ind.(inductive_mind) = kn) :
  forall parameters Γ t,
    uniform_source Σ kn u heads nonproof compare n parameters Γ t ->
    uniform_obstruction kn t -> False.
Proof.
  fix exclude 4. intros parameters Γ t checked blocked.
  destruct checked as [parameters Γ t absent |
    parameters Γ ind args owner relevant same absent |
    parameters Γ ind v args relevant foreign children |
    parameters Γ na sA sB A B relevant domain codomain |
    parameters Γ na sA sB A B b relevant domain body |
    parameters Γ t reduct relevant reduced rest |
    parameters Γ s s' A relevant inner |
    parameters Γ upT ups upf relevant inner].
  - pose proof (uniform_obstruction_absent _ _ blocked) as eq.
    rw eq in absent. discriminate.
  - inversion blocked; subst. match goal with h : _ <> kn |- _ =>
      apply h; now apply own_heads end.
  - inversion blocked; subst. clear blocked relevant foreign.
    match goal with h : In ?arg args, h' : uniform_obstruction kn ?arg |- _ =>
      rename h into member; rename h' into obstruction end.
    clear -exclude children member obstruction.
    revert args children member. fix fields 2. intros args children member.
    destruct children as [|arg' args one rest].
    + contradiction.
    + destruct member as [eq | member].
      * subst arg'. exact (exclude _ _ _ one obstruction).
      * eapply fields; eassumption.
  - inversion blocked; subst. eapply (exclude _ _ _ domain); eassumption.
  - inversion blocked.
  - pose proof (uniform_obstruction_rigid _ _ _ _ _ blocked reduced) as eq.
    subst reduct. exact (exclude _ _ _ rest blocked).
  - inversion blocked.
  - inversion blocked.
Qed.

Definition obstruction_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition obstruction_kn s : kername := (MPfile ["UniformObstruction"], s).
Definition obstruction_ind s := mkInd (obstruction_kn s) 0.
Definition obstruction_type := tSort Sort.type0.
Definition obstruction_parameter := vass obstruction_name Sort.type1 obstruction_type.
Definition obstruction_phantom_body : one_inductive_body :=
  {| ind_name := "phantom"; ind_indices := []; ind_sort := Sort.type0;
     ind_type := tProd obstruction_name Sort.type1 Sort.type1 obstruction_type obstruction_type;
     ind_type_sort := Sort.type1; ind_kelim := Some IntoAny;
     ind_ctors := [nullary_constructor]; ind_projs := []; ind_relevance := Relevant |}.
Definition obstruction_phantom : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 1; ind_npars_rec := 1; ind_params := [obstruction_parameter];
     ind_bodies := [obstruction_phantom_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition obstruction_F := tProd obstruction_name Sort.type1 Sort.type1 obstruction_type obstruction_type.
Definition obstruction_parameters := [vass obstruction_name Sort.type1 obstruction_F].
Definition obstruction_application :=
  tApp obstruction_name Sort.type1 Sort.type1 obstruction_type obstruction_type (tRel 0)
    (tInd (obstruction_ind "hidden") [] [tRel 0]).
Definition obstruction_field := tInd (obstruction_ind "phantom") [] [obstruction_application].
Definition obstruction_constructor : constructor_body :=
  {| cstr_name := "hidden_intro";
     cstr_args := [vass obstruction_name Sort.type0 obstruction_field];
     cstr_indices := []; cstr_type := obstruction_type; cstr_arity := 1 |}.
Definition obstruction_body : one_inductive_body :=
  {| ind_name := "hidden"; ind_indices := []; ind_sort := Sort.type0;
     ind_type := tProd obstruction_name Sort.type1 Sort.type1 obstruction_F obstruction_type;
     ind_type_sort := Sort.type1; ind_kelim := Some IntoAny;
     ind_ctors := [obstruction_constructor]; ind_projs := []; ind_relevance := Relevant |}.
Definition obstruction_block : mutual_inductive_body :=
  {| ind_finite := Finite; ind_npars := 1; ind_npars_rec := 1; ind_params := obstruction_parameters;
     ind_bodies := [obstruction_body]; ind_universes := Monomorphic_ctx; ind_variance := None |}.
Definition obstruction_source := uniform_constructor_source (obstruction_kn "hidden")
  obstruction_block 0 obstruction_body obstruction_constructor.

Example phantom_source_obstruction : uniform_obstruction (obstruction_kn "hidden") obstruction_source.
Proof.
  apply uo_product; [reflexivity |].
  eapply uo_inductive; [reflexivity | discriminate | left; reflexivity |].
  apply uo_neutral. reflexivity.
Qed.

Theorem phantom_declaration_has_no_source_certificate cmp Σ n :
  uniform_block cmp Σ (obstruction_kn "hidden") obstruction_block n -> False.
Proof.
  intros [_ _ constructors]. inversion constructors; subst.
  match goal with h : All _ _ |- _ => inversion h; subst end.
  eapply uniform_obstruction_excludes_source; [|eassumption|exact phantom_source_obstruction].
  intros ind [[name index]]. exact name.
Qed.

(** Approved rejection boundary: even a checker returning any available
    certificate cannot select a count for this source shape. *)
Example phantom_declaration_count_rejected cmp Σ check :
  uniform_block_maximum_with cmp Σ (obstruction_kn "hidden") obstruction_block check = None.
Proof.
  apply uniform_block_maximum_with_rejects.
  exact (phantom_declaration_has_no_source_certificate cmp Σ).
Qed.

Theorem phantom_source_has_no_abstraction cmp Σ n marker parameters Γ output :
  comparison_abstract_nested_constructor cmp Σ (obstruction_ind "hidden") marker [] n
    parameters Γ obstruction_source output -> False.
Proof.
  intro abstracted.
  pose proof (comparison_abstraction_uniform _ _ _ _ _ _ _ _ _ _ abstracted) as checked.
  eapply uniform_obstruction_excludes_source; [|exact checked|exact phantom_source_obstruction].
  intros ind [eq]. now subst ind.
Qed.

(** As in the other positivity fixtures, constructor typing is independent.
    The Rocq declarations above check the actual type-theoretic example. *)
Section Accepted.
  Context (Σ : global_env_ext).
  Hypothesis declared_phantom : declared_inductive Σ (obstruction_ind "phantom")
    obstruction_phantom obstruction_phantom_body.

  Context (cmp : global_env_ext -> context -> term -> term -> term -> Type).
  Hypothesis phantom_nonproof : nested_comparison_nonproof cmp
    (Σ.1, Monomorphic_ctx) [obstruction_parameter]
    (tInd (obstruction_ind "phantom") [] [tRel 0]).
  Hypothesis phantom_parameter_reflexivity :
    ∑ A, cmp (Σ.1, Monomorphic_ctx) [obstruction_parameter]  (tRel 0) (tRel 0) A.

  Lemma phantom_declaration_positive :
    comparison_positive_constructor cmp Σ (obstruction_kn "hidden")
      obstruction_block 0 obstruction_parameters obstruction_source.
  Proof.
    apply cpc_outer_product.
    - eapply cpa_nested with (container := obstruction_phantom)
        (body := obstruction_phantom_body) (nrec := 1);
        [exact declared_phantom | reflexivity | reflexivity | reflexivity | discriminate |
         reflexivity | cbn; lia | reflexivity | repeat constructor | reflexivity | reflexivity |].
      intros marker _ _ _ _ _ _. constructor; [|constructor].
      exists (tInd marker [] []). split.
      + apply canc_recursive.
        * exact phantom_nonproof.
        * constructor; [exact phantom_parameter_reflexivity | constructor].
        * repeat constructor.
      + apply cpc_conclusion. constructor.
    - apply cpc_outer_conclusion. repeat constructor.
  Qed.
End Accepted.

Example phantom_declaration_positive_mock (Σ : global_env_ext)
    (declared : declared_inductive Σ (obstruction_ind "phantom")
      obstruction_phantom obstruction_phantom_body) :
  comparison_positive_constructor mock_comparison Σ (obstruction_kn "hidden")
 obstruction_block      0 obstruction_parameters obstruction_source.
Proof.
  apply phantom_declaration_positive.
  - exact declared.
  - apply mock_nonproof.
  - exists obstruction_type; exact tt.
Qed.
