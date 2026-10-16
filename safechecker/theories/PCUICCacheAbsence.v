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

Lemma map_typed_absent {cf : checker_flags} {Σ : global_env_ext} kn Γ
    (transform : forall t, typed_term (Σ := Σ) Γ t -> term)
    (preserves : forall t typed, no_ind_occ kn t -> no_ind_occ kn (transform t typed)) :
  forall args hargs, forallb (no_ind_occ kn) args ->
    forallb (no_ind_occ kn) (map_typed Γ transform args hargs).
Proof.
  induction args as [|a args ih]; intros hargs absent; cbn in *; [reflexivity|].
  move/andP: absent=> [head rest]. apply/andP. split; [now apply preserves|now apply ih].
Qed.

Lemma map_cache_children_absent {cf : checker_flags} {Σ : global_env_ext}
    (wfΣ : ∥ wf Σ ∥) kn (transform : forall Γ t, typed_term (Σ := Σ) Γ t -> term)
    (preserves : forall Γ t typed, context_bodies_absent kn Γ -> no_ind_occ kn t ->
      no_ind_occ kn (transform Γ t typed)) Γ u typed
    (bodies : context_bodies_absent kn Γ) (absent : no_ind_occ kn u) :
  no_ind_occ kn (map_cache_children wfΣ transform Γ u typed).
Proof.
  destruct u; cbn [map_cache_children] in *; try exact absent.
  - move/andP: absent=> [domain codomain]. apply/andP. split.
    + exact (preserves Γ _ _ bodies domain).
    + exact (preserves _ _ _ (context_bodies_absent_assumption kn Γ _ _ _ bodies) codomain).
  - move/andP: absent=> [function argument]. apply/andP; split.
    + exact (preserves Γ _ _ bodies function).
    + exact (preserves Γ _ _ bodies argument).
  - move/andP: absent=> [name arguments]. apply/andP. split; [exact name|].
    apply map_typed_absent; [|exact arguments].
    intros t typed' absent'. exact (preserves Γ t typed' bodies absent').
  - move/andP: absent=> [name arguments]. apply/andP. split; [exact name|].
    apply map_typed_absent; [|exact arguments].
    intros t typed' absent'. exact (preserves Γ t typed' bodies absent').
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
Lemma plug_frame_absent_focus frame t :
  no_ind_occ kn (plug_frame frame t) -> no_ind_occ kn t.
Proof.
  destruct frame; cbn.
  - move/andP=> [focus _]. exact focus.
  - move/andP=> [_ focus]. exact focus.
  - move/andP=> [rest _]. move/andP: rest=> [_ focus]. exact focus.
Qed.

Lemma plug_frame_absent_transport frame t u
    (absent : no_ind_occ kn (plug_frame frame t))
    (changed : no_ind_occ kn u) :
  no_ind_occ kn (plug_frame frame u).
Proof.
  destruct frame; cbn in *.
  - move/andP: absent=> [_ argument]. apply/andP. now split.
  - move/andP: absent=> [family _]. apply/andP. now split.
  - move/andP: absent=> [rest branches].
    move/andP: rest=> [prefix _].
    apply/andP. split; [|exact branches].
    apply/andP. now split.
Qed.

Lemma plug_frames_absent_focus frames t :
  no_ind_occ kn (plug_frames frames t) -> no_ind_occ kn t.
Proof.
  induction frames as [|frame rest ih] in t |- *; cbn; [easy|].
  intro absent. exact (plug_frame_absent_focus frame t (ih _ absent)).
Qed.

Lemma plug_frames_absent_transport frames t u
    (absent : no_ind_occ kn (plug_frames frames t))
    (changed : no_ind_occ kn u) :
  no_ind_occ kn (plug_frames frames u).
Proof.
  revert t u absent changed.
  induction frames as [|frame rest ih]; intros t u absent changed;
    cbn in *; [exact changed|].
  apply (ih (plug_frame frame t) (plug_frame frame u)); [exact absent|].
  exact (plug_frame_absent_transport frame t u
    (plug_frames_absent_focus rest _ absent) changed).
Qed.

Lemma shallow_head_step_at_absent Γ frames t :
  forall u (step : shallow_step Γ (plug_frames frames t) u),
    context_bodies_absent kn Γ -> no_ind_occ kn (plug_frames frames t) ->
    shallow_head_step_at (Σ := Σ) Γ frames t = Some (existT _ u step) ->
    no_ind_occ kn u.
Proof.
  induction t in frames |- *; intros result step bodies absent computed;
    cbn [shallow_head_step_at] in computed;
    match goal with
    | h : context [direct_head_step Γ ?node] |- _ =>
      destruct (direct_head_step Γ node) as [[v hstep]|] eqn:direct;
      cbn in computed
    end.
  all: try (destruct (lift_frames_step Γ frames hstep) as [lifted|]
    eqn:lifted_step; cbn in computed; [|discriminate];
    injection computed as <-;
    eapply plug_frames_absent_transport; [exact absent|];
    eapply direct_head_step_absent; [exact bodies
      |exact (plug_frames_absent_focus frames _ absent)|exact direct]).
  all: try discriminate.
  - exact (IHt3 (ShallowApp na sA sB t1 t2 t4 :: frames)
      result step bodies absent computed).
  - match type of computed with
    | shallow_head_step_at Γ ?next t = _ =>
      exact (IHt next result step bodies absent computed)
    end.
  - match type of computed with
    | shallow_head_step_at Γ ?next t = _ =>
      exact (IHt next result step bodies absent computed)
    end.
Qed.

Lemma shallow_head_step_absent Γ t :
  forall u (step : shallow_step Γ t u),
    context_bodies_absent kn Γ -> no_ind_occ kn t ->
    shallow_head_step (Σ := Σ) Γ t = Some (existT _ u step) -> no_ind_occ kn u.
Proof.
  exact (shallow_head_step_at_absent Γ [] t).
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
Context (w : wf Σ) (inj : Property1 Σ).

Lemma reduce_head_block_absent fuel Γ t T (typed : typing Σ Γ t T)
    (bodies : context_bodies_absent kn Γ) (absent : no_block_occ kn Γ t) :
  no_block_occ kn Γ (reduce_head (Σ := Σ) fuel Γ t).π1.
Proof.
  unfold no_block_occ in absent |- *. move/andP: absent=> [closed absent].
  apply/andP. split.
  - exact (subject_closed (wfΣ := w)
      (ComputationalComparison.comp_whred_comparison_sound w inj
        (reduce_head (Σ := Σ) fuel Γ t).π2 typed).1).
  - exact (reduce_head_absent fuel Γ t bodies absent).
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
      exact (reduce_head_block_absent (S fuel) Γ ty T typed bodies i).
    + cbn [reduce_head shallow_head_step shallow_head_step_at direct_head_step].
      eapply pos_arg_concl; eassumption.
    + cbn [reduce_head shallow_head_step shallow_head_step_at
        direct_head_step shallow_zeta plug_frames lift_frames_step].
      assert (body_typed : typing Σ Γ (ty'{0 := b}) T).
      { exact (ComputationalComparison.comp_whred_comparison_sound w inj
          (reduce_head (Σ := Σ) 1 Γ (tLetIn na s b ty ty' T0)).π2 typed).1. }
      destruct (reduce_head (Σ := Σ) fuel Γ (ty'{0 := b})) as [u steps]
        eqn:headed; cbn.
      pose proof (ih Γ _ T body_typed bodies positive) as result.
      rw headed. cbn. now rw headed in result.
    + cbn [reduce_head shallow_head_step shallow_head_step_at direct_head_step].
      eapply pos_arg_ass; eassumption.
Qed.

(** The typed cache pass, with any head reducer that computes what
    [reduce_head] computes at SOME fuel. The checker's reducer,
    [principal_cache_head], is one by [principal_cache_head_fuel]. *)
Context (wfΣ : ∥ wf Σ ∥) (hInj : ∥ Property1 Σ ∥)
  (reduce : forall Γ t, typed_term (Σ := Σ) Γ t -> {u : term & PCUICDeepNormal.whred Σ Γ t u})
  (fuelled : forall Γ t typed,
    {k : nat & (reduce Γ t typed).π1 = (reduce_head (Σ := Σ) k Γ t).π1}).

Theorem reduce_cache_argument_absent depth :
  forall Γ t typed, context_bodies_absent kn Γ -> no_ind_occ kn t ->
    no_ind_occ kn (reduce_cache_argument wfΣ hInj reduce depth Γ t typed).
Proof.
  induction depth as [|depth ih]; intros Γ t typed bodies absent;
    cbn [reduce_cache_argument];
    destruct (fuelled Γ t typed) as [k same];
    pose proof (reduce_head_absent k Γ t bodies absent) as absent_head;
    rw -same in absent_head;
    destruct (reduce Γ t typed) as [u steps]; cbn in *.
  - exact absent_head.
  - exact (map_cache_children_absent wfΣ kn _ ih Γ u _ bodies absent_head).
Qed.

Theorem reduce_cache_argument_block_absent depth Γ t typed T
    (ht : typing Σ Γ t T)
    (bodies : context_bodies_absent kn Γ) (absent : no_block_occ kn Γ t) :
  no_block_occ kn Γ (reduce_cache_argument wfΣ hInj reduce depth Γ t typed).
Proof.
  unfold no_block_occ in absent |- *. move/andP: absent=> [closed absent].
  apply/andP. split.
  - exact (subject_closed (wfΣ := w)
      (reduce_cache_argument_sound wfΣ hInj reduce w inj depth Γ t typed T ht).1).
  - exact (reduce_cache_argument_absent depth Γ t typed bodies absent).
Qed.

Lemma reduce_cache_arguments_block_absent depth Γ args Δ
    (inputs : ctx_inst (typing Σ) Γ args Δ)
    (bodies : context_bodies_absent kn Γ) (absent : All (no_block_occ kn Γ) args) :
  forall hargs, All (no_block_occ kn Γ)
    (map_typed Γ (reduce_cache_argument wfΣ hInj reduce depth Γ) args hargs).
Proof.
  induction inputs in absent |- *; intro hargs.
  - constructor.
  - depelim absent. cbn. constructor.
    + eapply reduce_cache_argument_block_absent; eassumption.
    + now apply IHinputs.
  - now apply IHinputs.
Qed.

Theorem reduce_cache_argument_positive_argument depth md :
  forall Γ t typed T, typing Σ Γ t T -> context_bodies_absent kn Γ ->
    positive_cstr_arg kn md Γ t ->
    positive_cstr_arg kn md Γ (reduce_cache_argument wfΣ hInj reduce depth Γ t typed).
Proof.
  induction depth as [|depth ih]; intros Γ t typed T ht bodies positive.
  - cbn [reduce_cache_argument]. destruct (fuelled Γ t typed) as [k same]. rw same.
    exact (reduce_head_positive_argument k md Γ t T ht bodies positive).
  - pose proof (rebuilt_typed := (reduce_cache_argument_sound wfΣ hInj reduce w inj
      (S depth) Γ t typed T ht).1).
    destruct (fuelled Γ t typed) as [k same].
    pose proof (head_positive := reduce_head_positive_argument k md Γ t T ht bodies positive).
    rw -same in head_positive.
    cbn [reduce_cache_argument] in rebuilt_typed |- *.
    destruct (reduce Γ t typed) as [u steps]; cbn in *.
    pose proof (head_typed := (ComputationalComparison.comp_whred_comparison_sound w inj steps ht).1).
    revert rebuilt_typed. generalize (typed_reduct wfΣ hInj typed steps). intros hu rebuilt_typed.
    destruct head_positive.
    + apply pos_arg_closed. unfold no_block_occ in i |- *.
      move/andP: i=> [closed absent]. apply/andP. split.
      * exact (subject_closed (wfΣ := w) rebuilt_typed).
      * eapply map_cache_children_absent; [|exact bodies|exact absent].
        exact (reduce_cache_argument_absent depth).
    + cbn [map_cache_children]. eapply pos_arg_concl with (idecl := idecl).
      * rw map_typed_length. eassumption.
      * destruct (typed_ind_arguments _ _ _ _ _ head_typed)
          as [decl [body [declared [instance inputs]]]].
        exact (reduce_cache_arguments_block_absent depth Γ l _ inputs bodies a _).
      * exact m.
    + cbn [map_cache_children]. now apply pos_arg_let.
    + cbn [map_cache_children]. apply pos_arg_ass.
      * eapply reduce_cache_argument_block_absent;
          [exact (unlift_TypUniv (annotated_prod_decl head_typed))|exact bodies|exact i].
      * pose proof (codomain_typed := recovered_product_codom head_typed).
        pose proof (codomain_positive := ih _ _ (typed_prod_codomain hu) _ codomain_typed
          (context_bodies_absent_assumption kn Γ _ _ _ bodies) head_positive).
        eapply positive_argument_block_transport;
          [reflexivity| |exact codomain_positive|reflexivity].
        apply All2_refl. reflexivity.
Qed.

Theorem reduce_cache_argument_positive_constructor depth md i :
  forall Γ t typed T, typing Σ Γ t T -> context_bodies_absent kn Γ ->
    positive_cstr kn md i Γ t ->
    positive_cstr kn md i Γ (reduce_cache_argument wfΣ hInj reduce depth Γ t typed).
Proof.
  induction depth as [|depth ih]; intros Γ t typed T ht bodies positive;
    cbn [reduce_cache_argument];
    destruct (reduce Γ t typed) as [u steps]; cbn.
  - eapply positive_constructor_head_reduction; eassumption.
  - assert (head_positive : positive_cstr kn md i Γ u).
    { eapply positive_constructor_head_reduction; eassumption. }
    pose proof (head_typed := (ComputationalComparison.comp_whred_comparison_sound w inj steps ht).1).
    generalize (typed_reduct wfΣ hInj typed steps). intro hu.
    destruct head_positive.
    + cbn [map_cache_children]. apply pos_concl.
      destruct (typed_ind_arguments _ _ _ _ _ head_typed)
        as [decl [body [declared [instance inputs]]]].
      exact (reduce_cache_arguments_block_absent depth Γ l _ inputs bodies a _).
    + cbn [map_cache_children]. now apply pos_let.
    + cbn [map_cache_children]. apply pos_ass.
      * exact (reduce_cache_argument_positive_argument depth md Γ _ _ _
          (unlift_TypUniv (annotated_prod_decl head_typed)) bodies p).
      * pose proof (codomain_typed := recovered_product_codom head_typed).
        pose proof (codomain_positive := ih _ _ (typed_prod_codomain hu) _ codomain_typed
          (context_bodies_absent_assumption kn Γ _ _ _ bodies) head_positive).
        eapply positive_constructor_block_transport;
          [reflexivity| |exact codomain_positive|reflexivity].
        apply All2_refl. reflexivity.
Qed.

End Reduction.
