(* Distributed under the terms of the MIT license. *)
(** Absence invariants for the concrete cache reducer. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst PCUICAnnotatedProjection
  PCUICAnnotatedTypingBoundary PCUICCtxInst PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICDeepNormalDeterminism PCUICComputationalNormalComparison.
From MetaRocq.SafeChecker Require Import PCUICPositivityPreservation
  PCUICSafeConversionView PCUICCacheArguments TemplateAnnotationSearch TemplateBidirectional.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Assumption types may mention the recursive block. Only bodies that the
    evaluator can unfold must be free of it. *)
Definition context_bodies_absent (kn : kername) (Γ : context) :=
  forall n d b, nth_error Γ n = Some d -> d.(decl_body) = Some b -> no_ind_occ kn b.

Lemma context_bodies_absent_assumption kn Γ na s A
    (absent : context_bodies_absent kn Γ) :
  context_bodies_absent kn (Γ ,, vass na s A).
Proof.
  intros [|n] d b lookup body; cbn in lookup.
  - injection lookup as <-. discriminate body.
  - exact (absent n d b lookup body).
Qed.

Lemma context_bodies_absent_assumptions kn Γ (assumptions : assumption_context Γ) :
  context_bodies_absent kn Γ.
Proof.
  intros n d b lookup body.
  pose proof (annotated_assumption_nth assumptions lookup) as empty_body.
  rw empty_body in body. discriminate body.
Qed.

Lemma map_cache_children_absent kn transform
    (preserves : forall Γ t, context_bodies_absent kn Γ -> no_ind_occ kn t ->
      no_ind_occ kn (transform Γ t)) Γ u
    (bodies : context_bodies_absent kn Γ) (absent : no_ind_occ kn u) :
  no_ind_occ kn (map_cache_children transform Γ u).
Proof.
  destruct u; cbn [map_cache_children] in *; try exact absent.
  - move/andP: absent=> [domain codomain]. apply/andP. split.
    + exact (preserves Γ _ bodies domain).
    + exact (preserves _ _ (context_bodies_absent_assumption kn Γ _ _ _ bodies) codomain).
  - move/andP: absent=> [function argument]. apply/andP; split.
    + exact (preserves Γ _ bodies function).
    + exact (preserves Γ _ bodies argument).
  - move/andP: absent=> [name arguments]. apply/andP. split; [exact name|].
    rw forallb_map. eapply forallb_impl; [|exact arguments].
    intros arg member absent_arg. exact (preserves Γ arg bodies absent_arg).
  - move/andP: absent=> [name arguments]. apply/andP. split; [exact name|].
    rw forallb_map. eapply forallb_impl; [|exact arguments].
    intros arg member absent_arg. exact (preserves Γ arg bodies absent_arg).
Qed.

Section Reduction.
Context {cf : checker_flags} {Σ : global_env_ext} (kn : kername).
Context (constants : forall c d b, declared_constant Σ c d ->
  d.(cst_body) = Some b -> no_ind_occ kn b).

Lemma direct_head_step_absent Γ t (u : term) (step : shallow_step Γ t u)
    (bodies : context_bodies_absent kn Γ)
    (absent : no_ind_occ kn t)
    (computed : direct_head_step (Σ := Σ) Γ t = Some (existT _ u step)) :
  no_ind_occ kn u.
Proof.
  destruct t; cbn [direct_head_step] in computed; try discriminate.
  - pose proof step.(shallow_derivation) as derivation. clear computed step.
    depelim derivation; try head_absurd.
    destruct (nth_error Γ n) as [d|] eqn:lookup; cbn in e; [|discriminate].
    injection e as body_eq.
    rw no_ind_occ_lift. exact (bodies n d _ lookup body_eq).
  - injection computed as <-. cbn in absent.
    move/andP: absent=> [/andP [value ty] body].
    apply no_ind_occ_subst; [cbn; now rw value|exact body].
  - destruct t3; try discriminate.
    injection computed as <-. cbn in absent.
    move/andP: absent=> [function argument].
    move/andP: function=> [dom' body].
    apply no_ind_occ_subst; [cbn; now rw argument|exact body].
  - pose proof step.(shallow_derivation) as derivation. clear computed step.
    depelim derivation; try head_absurd.
    rw no_ind_occ_subst_instance. eapply constants; eassumption.
Qed.
Lemma shallow_head_step_absent Γ t :
  forall u (step : shallow_step Γ t u),
    context_bodies_absent kn Γ -> no_ind_occ kn t ->
    shallow_head_step (Σ := Σ) Γ t = Some (existT _ u step) -> no_ind_occ kn u.
Proof.
  induction t; intros result step bodies absent computed;
    cbn [shallow_head_step] in computed;
    match goal with
    | h : context [direct_head_step Γ ?node] |- _ =>
      destruct (direct_head_step Γ node) as [[v hstep]|] eqn:direct;
      cbn in computed;
      [injection computed as <-; eapply direct_head_step_absent; eassumption|]
    end; try discriminate.
  - destruct (shallow_head_step Γ t3) as [[v hstep]|] eqn:headed;
      cbn in computed; [|discriminate].
    injection computed as <-. cbn in absent |- *.
    move/andP: absent=> [function argument].
    now rw argument (IHt3 v hstep bodies function eq_refl).
  - destruct (shallow_head_step Γ t) as [[v hstep]|] eqn:headed;
      cbn in computed; [|discriminate].
    injection computed as <-. cbn in absent |- *.
    move/andP: absent=> [head scrutinee].
    now rw head (IHt v hstep bodies scrutinee eq_refl).
Qed.

Theorem reduce_head_absent fuel Γ t
    (bodies : context_bodies_absent kn Γ) (absent : no_ind_occ kn t) :
  no_ind_occ kn (reduce_head (Σ := Σ) fuel Γ t).π1.
Proof.
  induction fuel as [|fuel ih] in t, absent |- *; cbn [reduce_head]; [exact absent|].
  destruct (shallow_head_step Γ t) as [[u step]|] eqn:headed; cbn; [|exact absent].
  destruct (reduce_head fuel Γ u) as [v steps] eqn:reduced; cbn.
  specialize (ih u (shallow_head_step_absent Γ t u step bodies absent headed)).
  now rw reduced in ih.
Qed.
Theorem reduce_cache_argument_absent depth head_fuel :
  forall Γ t, context_bodies_absent kn Γ -> no_ind_occ kn t ->
    no_ind_occ kn (reduce_cache_argument
      (fun Γ t => reduce_head (Σ := Σ) head_fuel Γ t) depth Γ t).
Proof.
  induction depth as [|depth ih]; intros Γ t bodies absent;
    cbn [reduce_cache_argument];
    destruct (reduce_head head_fuel Γ t) as [u steps] eqn:headed; cbn;
    pose proof (reduce_head_absent head_fuel Γ t bodies absent) as absent_head;
    rw headed in absent_head; cbn in absent_head.
  - exact absent_head.
  - exact (map_cache_children_absent kn _ ih Γ u bodies absent_head).
Qed.

Context (w : wf Σ) (inj : Property1 Σ).

Theorem reduce_cache_argument_block_absent depth head_fuel Γ t T
    (typed : typing Σ Γ t T)
    (bodies : context_bodies_absent kn Γ) (absent : no_block_occ kn Γ t) :
  no_block_occ kn Γ (reduce_cache_argument
    (fun Γ t => reduce_head (Σ := Σ) head_fuel Γ t) depth Γ t).
Proof.
  unfold no_block_occ in absent |- *. move/andP: absent=> [closed absent].
  apply/andP. split.
  - exact (subject_closed (wfΣ := w)
      (reduce_cache_argument_sound
        (fun Γ t => reduce_head (Σ := Σ) head_fuel Γ t) w inj depth Γ t T typed).1).
  - exact (reduce_cache_argument_absent depth head_fuel Γ t bodies absent).
Qed.
Theorem reduce_head_positive_argument fuel md Γ t T
    (typed : typing Σ Γ t T) (bodies : context_bodies_absent kn Γ)
    (positive : positive_cstr_arg kn md Γ t) :
  positive_cstr_arg kn md Γ (reduce_head (Σ := Σ) fuel Γ t).π1.
Proof.
  induction fuel as [|fuel ih] in Γ, t, T, typed, bodies, positive |- *.
  - exact positive.
  - destruct positive.
    + apply pos_arg_closed.
      exact (reduce_cache_argument_block_absent 0 (S fuel) Γ ty T typed bodies i).
    + cbn [reduce_head shallow_head_step direct_head_step].
      eapply pos_arg_concl; eassumption.
    + cbn [reduce_head shallow_head_step direct_head_step shallow_zeta].
      assert (body_typed : typing Σ Γ (ty'{0 := b}) T).
      { exact (ComputationalComparison.comp_whred_comparison_sound w inj
          (reduce_head (Σ := Σ) 1 Γ (tLetIn na s b ty ty' T0)).π2 typed).1. }
      destruct (reduce_head fuel Γ (ty'{0 := b})) as [u steps] eqn:headed; cbn.
      pose proof (ih Γ _ T body_typed bodies positive) as result.
      now rw headed in result.
    + cbn [reduce_head shallow_head_step direct_head_step].
      eapply pos_arg_ass; eassumption.
Qed.

Lemma reduce_cache_arguments_block_absent depth head_fuel Γ args Δ
    (inputs : ctx_inst (typing Σ) Γ args Δ)
    (bodies : context_bodies_absent kn Γ) (absent : All (no_block_occ kn Γ) args) :
  All (no_block_occ kn Γ)
    (map (reduce_cache_argument
      (fun Γ t => reduce_head (Σ := Σ) head_fuel Γ t) depth Γ) args).
Proof.
  induction inputs in absent |- *.
  - constructor.
  - depelim absent. cbn. constructor.
    + eapply reduce_cache_argument_block_absent; eassumption.
    + now apply IHinputs.
  - now apply IHinputs.
Qed.

Theorem reduce_cache_argument_positive_argument depth head_fuel md :
  forall Γ t T, typing Σ Γ t T -> context_bodies_absent kn Γ ->
    positive_cstr_arg kn md Γ t ->
    positive_cstr_arg kn md Γ (reduce_cache_argument
      (fun Γ t => reduce_head (Σ := Σ) head_fuel Γ t) depth Γ t).
Proof.
  induction depth as [|depth ih]; intros Γ t T typed bodies positive.
  - exact (reduce_head_positive_argument head_fuel md Γ t T typed bodies positive).
  - pose proof (rebuilt_typed := (reduce_cache_argument_sound
      (fun Γ t => reduce_head (Σ := Σ) head_fuel Γ t) w inj (S depth) Γ t T typed).1).
    pose proof (head_positive := reduce_head_positive_argument head_fuel md Γ t T typed bodies positive).
    cbn [reduce_cache_argument] in rebuilt_typed |- *.
    destruct (reduce_head head_fuel Γ t) as [u steps] eqn:headed; cbn in *.
    cbn in head_positive.
    pose proof (head_typed := (ComputationalComparison.comp_whred_comparison_sound w inj steps typed).1).
    destruct head_positive.
    + apply pos_arg_closed. unfold no_block_occ in i |- *.
      move/andP: i=> [closed absent]. apply/andP. split.
      * exact (subject_closed (wfΣ := w) rebuilt_typed).
      * eapply map_cache_children_absent; [|exact bodies|exact absent].
        exact (reduce_cache_argument_absent depth head_fuel).
    + cbn [map_cache_children]. eapply pos_arg_concl with (idecl := idecl).
      * now rw length_map.
      * destruct (typed_ind_arguments _ _ _ _ _ head_typed)
          as [decl [body [declared [instance inputs]]]].
        exact (reduce_cache_arguments_block_absent depth head_fuel Γ l _ inputs bodies a).
      * exact m.
    + cbn [map_cache_children]. now apply pos_arg_let.
    + cbn [map_cache_children]. apply pos_arg_ass.
      * eapply reduce_cache_argument_block_absent;
          [exact (unlift_TypUniv (annotated_prod_decl head_typed))|exact bodies|exact i].
      * pose proof (codomain_typed := recovered_product_codom head_typed).
        pose proof (codomain_positive := ih _ _ _ codomain_typed
          (context_bodies_absent_assumption kn Γ _ _ _ bodies) head_positive).
        eapply positive_argument_block_transport;
          [reflexivity| |exact codomain_positive|reflexivity].
        apply All2_refl. reflexivity.
Qed.

Theorem reduce_cache_argument_positive_constructor depth head_fuel md i :
  forall Γ t T, typing Σ Γ t T -> context_bodies_absent kn Γ ->
    positive_cstr kn md i Γ t ->
    positive_cstr kn md i Γ (reduce_cache_argument
      (fun Γ t => reduce_head (Σ := Σ) head_fuel Γ t) depth Γ t).
Proof.
  induction depth as [|depth ih]; intros Γ t T typed bodies positive;
    cbn [reduce_cache_argument];
    destruct (reduce_head head_fuel Γ t) as [u steps] eqn:headed; cbn.
  - eapply positive_constructor_head_reduction; eassumption.
  - assert (head_positive : positive_cstr kn md i Γ u).
    { eapply positive_constructor_head_reduction; eassumption. }
    pose proof (head_typed := (ComputationalComparison.comp_whred_comparison_sound w inj steps typed).1).
    destruct head_positive.
    + cbn [map_cache_children]. apply pos_concl.
      destruct (typed_ind_arguments _ _ _ _ _ head_typed)
        as [decl [body [declared [instance inputs]]]].
      exact (reduce_cache_arguments_block_absent depth head_fuel Γ l _ inputs bodies a).
    + cbn [map_cache_children]. now apply pos_let.
    + cbn [map_cache_children]. apply pos_ass.
      * exact (reduce_cache_argument_positive_argument depth head_fuel md Γ _ _
          (unlift_TypUniv (annotated_prod_decl head_typed)) bodies p).
      * pose proof (codomain_typed := recovered_product_codom head_typed).
        pose proof (codomain_positive := ih _ _ _ codomain_typed
          (context_bodies_absent_assumption kn Γ _ _ _ bodies) head_positive).
        eapply positive_constructor_block_transport;
          [reflexivity| |exact codomain_positive|reflexivity].
        apply All2_refl. reflexivity.
Qed.

End Reduction.
