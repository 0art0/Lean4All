(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICUniformParameters.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".

(** Source-certificate tests, independent of constructor typing. Identity
    reduction makes a changed parameter observably nonuniform. *)
Section Prefixes.
  Local Instance identity_reduction : PositivityReduction :=
    fun _ _ t v => Box (t = v).
  Context (Σ : global_env_ext).
  Definition owner := mkInd (MPfile ["UniformParameters"], "container") 0.
  Definition marker := mkInd (MPfile ["UniformParameters"], "marker") 0.
  Definition changed := [tRel 1; tSort Sort.type0].

  Definition first_parameter_uniform :
    reduction_uniform_source Σ owner [] 1 [tRel 1] [] (tInd owner [] changed).
  Proof.
    apply us_recursive; [now constructor | exact tt | |].
    - constructor; [|constructor]. exists (tRel 1).
      split; [apply up_reduct_red; now apply box | constructor].
    - repeat constructor.
  Defined.

  Example nonuniform_suffix_retained :
    uniform_render Σ owner.(inductive_mind) [] (fun ind => Box (ind = owner))
      (fun _ _ => unit) (fun Γ arg parameter => ∑ r, up_reduct Σ Γ arg r * up_of parameter r) 1 (fun _ => marker) [tRel 1] []
      (tInd owner [] changed) first_parameter_uniform =
    tInd marker [] [tSort Sort.type0].
  Proof. reflexivity. Qed.

  Lemma recursive_source_uniform n : forall parameters Γ source,
    reduction_uniform_source Σ owner [] n parameters Γ source ->
    forall args, source = tInd owner [] args ->
    All2 (fun arg formal => ∑ r, up_reduct Σ Γ arg r * up_of formal r) (firstn n args) parameters.
  Proof.
    fix descend 4. intros parameters Γ source checked.
    destruct checked as [parameters Γ t absent |
      parameters Γ ind arguments head relevant same absent |
      parameters Γ ind v arguments relevant foreign children |
      parameters Γ na sA sB A B relevant domain codomain |
      parameters Γ na sA sB A B b relevant domain body |
      parameters Γ t reduct relevant reduced rest |
      parameters Γ s s' A relevant inner |
      parameters Γ upT ups upf relevant inner]; intros args eq.
    - subst t. discriminate.
    - inversion eq; subst. exact same.
    - inversion eq; subst. contradiction.
    - discriminate.
    - discriminate.
    - apply (descend _ _ _ rest args). destruct reduced as [equal]. congruence.
    - discriminate.
    - discriminate.
  Qed.

  (** Identity reduction only peels lifts, and a sort carries none. *)
  Lemma up_reduct_sort Γ s r : up_reduct Σ Γ (tSort s) r -> r = tSort s.
  Proof.
    intro red. remember (tSort s) as t eqn:e. revert e.
    induction red as [a b red|s0 s0' a b red ih|T0 s0' a b red ih|a b c ab ihab bc ihbc]; intros e.
    - destruct red as [equal]. congruence.
    - discriminate.
    - discriminate.
    - specialize (ihab e). subst b. now apply ihbc.
  Qed.

  Example changed_second_parameter_rejected :
    reduction_uniform_source Σ owner [] 2 [tRel 1; tRel 0] []
      (tInd owner [] changed) -> False.
  Proof.
    intro checked. pose proof (recursive_source_uniform _ _ _ _ checked _ eq_refl) as same.
    clear checked. rename same into checked.
    inversion checked; subst. match goal with h : All2 _ _ _ |- _ => inversion h end.
    subst. match goal with h : ∑ r, _ |- _ => destruct h as [r [red up]] end.
    apply up_reduct_sort in red. subst r. inversion up.
  Qed.
  Definition changed_prefix_certificate n :=
    reduction_uniform_source Σ owner [] n (firstn n [tRel 1; tRel 0]) []
      (tInd owner [] changed).

  Definition changed_prefix_check n : option (changed_prefix_certificate n).
  Proof.
    destruct n as [|[|n]].
    - apply Some. apply us_recursive; [now constructor | exact tt | constructor |].
      repeat constructor.
    - exact (Some first_parameter_uniform).
    - exact None.
  Defined.

  Lemma changed_prefix_check_complete n : n <= 2 ->
    changed_prefix_check n = None -> changed_prefix_certificate n -> False.
  Proof.
    intros bounded missing cert. destruct n as [|[|[|n]]].
    - discriminate.
    - discriminate.
    - exact (changed_second_parameter_rejected cert).
    - lia.
  Qed.

  Example maximal_changed_prefix :
    certified_prefix_scan changed_prefix_certificate changed_prefix_check 2 =
      Some (1; first_parameter_uniform).
  Proof. reflexivity. Qed.

  Example maximal_changed_prefix_correct n :
    n <= 2 -> changed_prefix_certificate n -> n <= 1.
  Proof.
    destruct (certified_prefix_scan_maximal _ _ 2 1 first_parameter_uniform
      changed_prefix_check_complete maximal_changed_prefix) as [_ maximal].
    exact (maximal n).
  Qed.
End Prefixes.

(** The same source can have multiple abstraction traversals. Factoring must
    preserve the chosen result, rather than reconstructing an arbitrary one. *)
Section Traversals.
  Local Instance example_reduction : PositivityReduction :=
    fun _ _ t v => Box (t = tRel 0 /\ v = tRel 1).
  Context (Σ : global_env_ext) (owner marker : inductive).

  Definition chosen_reduction :
    abstract_nested_constructor Σ owner marker [] 0 [] [] (tRel 0) (tRel 1).
  Proof.
    eapply anc_reduction; [apply box; split; reflexivity |].
    apply anc_closed. reflexivity.
  Defined.

  Example exact_reduced_output :
    { checked : reduction_uniform_source Σ owner [] 0 [] [] (tRel 0) |
      uniform_render Σ owner.(inductive_mind) [] (fun ind => Box (ind = owner))
        (fun _ _ => unit) (fun Γ arg parameter => ∑ r, up_reduct Σ Γ arg r * up_of parameter r) 0 (fun _ => marker) [] []
        (tRel 0) checked = tRel 1 }.
  Proof. exact (reduction_abstraction_factor _ _ _ _ _ _ _ _ _ chosen_reduction). Qed.
End Traversals.

(** Every mutual member is checked at its own index. The mock comparison
    isolates the declaration traversal; it does not assert kernel typing. *)
Section MutualMembers.
  Local Instance identity_reduction_mutual : PositivityReduction :=
    fun _ _ t v => Box (t = v).
  Definition mock_comparison (_ : global_env_ext) (_ : context)
      (_ _ _ : term) := unit.
  Context (Σ : global_env).
  Definition mutual_name : kername := (MPfile ["UniformParameters"], "mutual").
  Definition nullary_constructor : constructor_body :=
    {| cstr_name := "ctor"; cstr_args := []; cstr_indices := [];
       cstr_type := tSort Sort.type0; cstr_arity := 0 |}.
  Definition nullary_body : one_inductive_body :=
    {| ind_name := "body"; ind_indices := []; ind_sort := Sort.type0;
       ind_type := tSort Sort.type0; ind_type_sort := Sort.type1;
       ind_kelim := Some IntoAny; ind_ctors := [nullary_constructor];
       ind_projs := []; ind_relevance := Relevant |}.
  Definition mutual_block : mutual_inductive_body :=
    {| ind_finite := Finite; ind_npars := 0; ind_npars_rec := 0; ind_params := [];
       ind_bodies := [nullary_body; nullary_body];
       ind_universes := Monomorphic_ctx; ind_variance := None |}.

  Lemma mock_nonproof Σ' Γ t : nested_comparison_nonproof mock_comparison Σ' Γ t  .
  Proof.
    exists (tSort Sort.type0), Sort.type1. split.
    - split; exact tt.
    - constructor; discriminate.
  Qed.

  Lemma mutual_member_source i : i < 2 ->
    uniform_block_source mock_comparison Σ mutual_name mutual_block   0
      (tInd (mkInd mutual_name i) [] []).
  Proof.
    intro bound. apply us_recursive.
    - constructor; split; [reflexivity | exact bound].
    - apply mock_nonproof.
    - constructor.
    - constructor.
  Qed.

  Example both_members_certified :
    uniform_block mock_comparison Σ mutual_name mutual_block   0.
  Proof.
    constructor; [constructor; reflexivity | constructor; reflexivity |].
    constructor.
    - constructor; [apply mutual_member_source; lia | constructor].
    - constructor; [ | constructor].
      constructor; [apply mutual_member_source; lia | constructor].
  Qed.

  Example second_constructor_source_has_index_one :
    uniform_constructor_source mutual_name mutual_block 1 nullary_body nullary_constructor =
    tInd (mkInd mutual_name 1) [] [].
  Proof. reflexivity. Qed.
End MutualMembers.
