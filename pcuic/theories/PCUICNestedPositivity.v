(* Distributed under the terms of the MIT license. *)
(** * Strict positivity with nested inductive containers

    The shared environment-typing condition admits container nesting.
    A nesting step inspects a previously declared,
    single-body container whose instantiated index types are nonrecursive.
    It abstracts its recursive head BEFORE substituting the actual parameters,
    just as [kernel/indtypes.ml] does. This distinction
    is essential for [list (list I)]: the list introduced by a parameter must
    not be confused with a recursive reference in list's own constructors.

    A fresh named head represents Rocq's temporary local inductive variable.
    Uniform recursive parameters are checked and removed by abstraction;
    every remaining argument (a non-uniform parameter or index) must be
    free of the block being defined. Index types and index definitions must
    also be free of that block after parameter instantiation. This permits
    indexed proof containers while excluding equality at the recursive type.
    No variance oracle or axiom is used.
    As with the existing judgment, uses are intended in a well-formed prefix
    environment, with separately checked constructor typing. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Export PCUICAst PCUICTyping PCUICPositivityReduction.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
Set Default Goal Selector "!".


(** The judgments and the ordinary-positivity embeddings are defined in
    [Common.EnvironmentTyping.GlobalMaps], below the syntax-specific typing
    relation, and re-exported by [PCUICTyping]. *)

(** Retrieve the constructor certificates required by the comparison criterion. *)
Lemma comparison_positivity_constructors {cf : checker_flags} {gc : GuardChecker}
    Σ kn md
    (formed : on_inductive (pc := comparison_positivity_criterion (convSpec0 typing))
      (lift_typing typing) Σ kn md) :
    positive_mutual_inductive_body
      (fun i cd => comparison_positive_constructor (convSpec0 typing) Σ kn md i [] cd.(cstr_type)) md.
Proof.
  destruct (on_inductive_positive formed) as [staged|positive]; [|exact positive].
  unfold positive_mutual_inductive_body.
  set (P := positive_inductive_body
    (fun i cd => comparison_positive_constructor (convSpec0 typing) Σ kn md i [] cd.(cstr_type))).
  change (Alli P 0 md.(ind_bodies)).
  rewrite <- (f_equal ind_bodies staged).
  cbn [arities_decl ind_bodies].
  generalize 0.
  induction md.(ind_bodies) as [|body bodies ih]; intros i; cbn; constructor.
  - constructor.
  - apply ih.
Qed.

Lemma comparison_positivity_constructor {cf : checker_flags} {gc : GuardChecker}
    Σ kn md i body j cd
    (formed : on_inductive (pc := comparison_positivity_criterion (convSpec0 typing))
      (lift_typing typing) Σ kn md) :
    nth_error md.(ind_bodies) i = Some body ->
    nth_error body.(ind_ctors) j = Some cd ->
    comparison_positive_constructor (convSpec0 typing) Σ kn md i [] cd.(cstr_type).
Proof.
  intros selected constructor_at.
  exact (positive_mutual_inductive_body_constructor
    (fun i cd => comparison_positive_constructor (convSpec0 typing) Σ kn md i [] cd.(cstr_type))
    md i body j cd (comparison_positivity_constructors Σ kn md formed) selected constructor_at).
Qed.

(** Finishing constructor metadata preserves positivity when the current block's
    universes and recursive arities stay fixed. Declared nesting containers are
    read from [Σ], so their constructor witnesses remain unchanged. *)
Section BlockTransport.
Context (Σ : global_env_ext) (kn : kername) (source target : mutual_inductive_body)
  (universes : source.(ind_universes) = target.(ind_universes))
  (arities : All2 (fun body body' => Box (ind_realargs body = ind_realargs body'))
    source.(ind_bodies) target.(ind_bodies)).

Fixpoint nested_positive_argument_block_transport heads Γ t
    (positive : nested_positive_argument Σ kn source heads Γ t) {struct positive} :
    nested_positive_argument Σ kn target heads Γ t
with nested_positive_container_block_transport heads Γ marker u t
    (positive : nested_positive_container Σ kn source heads Γ marker u t) {struct positive} :
    nested_positive_container Σ kn target heads Γ marker u t.
Proof.
  - destruct positive as [heads Γ t absent |
      heads Γ args ind body count absent current |
      heads Γ na sA sB A B absent codomain |
      heads Γ na s b A B T rest |
      heads Γ t reduct reduced rest |
      heads Γ ind u args active absent |
      heads Γ ind u args container body nrec declared single independent zero foreign
        parameters prefix count absent closed captures constructors |
      heads Γ s s' A inner |
          heads Γ T s' f inner].
    + now apply npa_closed.
    + destruct current as [name lookup].
      destruct (All2_nth_error_Some _ _ arities lookup) as [body' [found [counts]]].
      assert (instance : abstract_ind_instance source = abstract_ind_instance target).
      { unfold abstract_ind_instance. now rw universes. }
      rw instance. eapply npa_recursive with (body := body').
      * now rw -counts.
      * exact absent.
      * now split.
    + apply npa_product; [exact absent|eapply nested_positive_argument_block_transport; exact codomain].
    + apply npa_let. eapply nested_positive_argument_block_transport; exact rest.
    + eapply npa_reduction; [exact reduced|eapply nested_positive_argument_block_transport; exact rest].
    + now apply npa_head.
    + eapply npa_nested; try eassumption.
      intros marker fresh different index freshheads freshargs freshsources.
      specialize (constructors marker fresh different index freshheads freshargs freshsources).
      revert constructors. generalize (ind_ctors body).
      fix fields 2. intros cds constructors. destruct constructors as [|cd cds payload rest].
      * constructor.
      * constructor; [|eapply fields; eassumption].
        destruct payload as [abstracted [abstracted_ok checked]]. exists abstracted. split.
        -- exact abstracted_ok.
        -- eapply nested_positive_container_block_transport; exact checked.
    + apply npa_up. eapply nested_positive_argument_block_transport; exact inner.
    + apply npa_upA. eapply nested_positive_argument_block_transport; exact inner.
  - destruct positive as [heads Γ marker u args absent |
      heads Γ marker u na sA sB A B domain codomain |
      heads Γ marker u na s b A B T rest |
      heads Γ marker u t reduct reduced rest].
    + now apply npc_conclusion.
    + apply npc_product.
      * eapply nested_positive_argument_block_transport; exact domain.
      * eapply nested_positive_container_block_transport; exact codomain.
    + apply npc_let. eapply nested_positive_container_block_transport; exact rest.
    + eapply npc_reduction; [exact reduced|eapply nested_positive_container_block_transport; exact rest].
Defined.

Lemma nested_positive_constructor_block_transport i Γ t :
  nested_positive_constructor Σ kn source i Γ t ->
  nested_positive_constructor Σ kn target i Γ t.
Proof.
  induction 1.
  - assert (instance : abstract_ind_instance source = abstract_ind_instance target).
    { unfold abstract_ind_instance. now rw universes. }
    rw instance. now apply npc_outer_conclusion.
  - eapply npc_outer_product; [eapply nested_positive_argument_block_transport; eassumption|assumption].
  - now apply npc_outer_let.
Qed.
End BlockTransport.

Section ComparisonBlockTransport.
Context (cmp : global_env_ext -> context -> term -> term -> term -> Type).
Context (Σ : global_env_ext) (kn : kername) (source target : mutual_inductive_body)
  (universes : source.(ind_universes) = target.(ind_universes))
  (arities : All2 (fun body body' => Box (ind_realargs body = ind_realargs body'))
    source.(ind_bodies) target.(ind_bodies)).

Fixpoint comparison_positive_argument_block_transport heads Γ t
    (positive : comparison_positive_argument cmp Σ kn source heads Γ t) {struct positive} :
    comparison_positive_argument cmp Σ kn target heads Γ t
with comparison_positive_container_block_transport heads Γ marker u t
    (positive : comparison_positive_container cmp Σ kn source heads Γ marker u t) {struct positive} :
    comparison_positive_container cmp Σ kn target heads Γ marker u t.
Proof.
  - destruct positive as [heads Γ t absent |
      heads Γ args ind body count absent current |
      heads Γ na sA sB A B absent codomain |
      heads Γ na s b A B T rest |
      heads Γ t reduct reduced rest |
      heads Γ ind u args active absent |
      heads Γ ind u args container body nrec declared single independent zero foreign
        parameters prefix count absent closed captures constructors |
      heads Γ s s' A inner |
          heads Γ T s' f inner].
    + now apply cpa_closed.
    + destruct current as [name lookup].
      destruct (All2_nth_error_Some _ _ arities lookup) as [body' [found [counts]]].
      assert (instance : abstract_ind_instance source = abstract_ind_instance target).
      { unfold abstract_ind_instance. now rw universes. }
      rw instance. eapply cpa_recursive with (body := body').
      * now rw -counts.
      * exact absent.
      * now split.
    + apply cpa_product; [exact absent|eapply comparison_positive_argument_block_transport; exact codomain].
    + apply cpa_let. eapply comparison_positive_argument_block_transport; exact rest.
    + eapply cpa_reduction; [exact reduced|eapply comparison_positive_argument_block_transport; exact rest].
    + now apply cpa_head.
    + eapply cpa_nested; try eassumption.
      intros marker fresh different index freshheads freshargs freshsources.
      specialize (constructors marker fresh different index freshheads freshargs freshsources).
      revert constructors. generalize (ind_ctors body).
      fix fields 2. intros cds constructors. destruct constructors as [|cd cds payload rest].
      * constructor.
      * constructor; [|eapply fields; eassumption].
        destruct payload as [abstracted [abstracted_ok checked]]. exists abstracted. split.
        -- exact abstracted_ok.
        -- eapply comparison_positive_container_block_transport; exact checked.
    + apply cpa_up. eapply comparison_positive_argument_block_transport; exact inner.
    + apply cpa_upA. eapply comparison_positive_argument_block_transport; exact inner.
  - destruct positive as [heads Γ marker u args absent |
      heads Γ marker u na sA sB A B domain codomain |
      heads Γ marker u na s b A B T rest |
      heads Γ marker u t reduct reduced rest].
    + now apply cpc_conclusion.
    + apply cpc_product.
      * eapply comparison_positive_argument_block_transport; exact domain.
      * eapply comparison_positive_container_block_transport; exact codomain.
    + apply cpc_let. eapply comparison_positive_container_block_transport; exact rest.
    + eapply cpc_reduction; [exact reduced|eapply comparison_positive_container_block_transport; exact rest].
Defined.

Lemma comparison_positive_constructor_block_transport i Γ t :
  comparison_positive_constructor cmp Σ kn source i Γ t ->
  comparison_positive_constructor cmp Σ kn target i Γ t.
Proof.
  induction 1.
  - assert (instance : abstract_ind_instance source = abstract_ind_instance target).
    { unfold abstract_ind_instance. now rw universes. }
    rw instance. now apply cpc_outer_conclusion.
  - eapply cpc_outer_product; [eapply comparison_positive_argument_block_transport; eassumption|assumption].
  - now apply cpc_outer_let.
Qed.
End ComparisonBlockTransport.
