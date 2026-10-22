(* Distributed under the terms of the MIT license. *)
(** Absence invariants for the concrete cache reducer. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICLiftSubst PCUICAnnotatedProjection
  PCUICAnnotatedTypingBoundary PCUICCtxInst PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalSyntax PCUICDeepNormalDeterminism PCUICComputationalNormalComparison.
From MetaRocq.SafeChecker Require Import PCUICPositivityPreservation
  PCUICSafeConversionView PCUICCacheArguments TemplateAnnotationSearch TemplateBidirectional
  PCUICPositivityReduce PCUICPositivityOpenStatements.
From Equations.Prop Require Import DepElim.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section ShallowPositivity.
Context {cf : checker_flags} {gc : GuardChecker} (Σ : global_env_ext).

Lemma direct_head_step_const Γ c u decl body x :
  lookup_env Σ c = Some (ConstantDecl decl) -> decl.(cst_body) = Some body ->
  direct_head_step (Σ := Σ) Γ (tConst c u) = Some x -> x.π1 = body@[u].
Proof.
  intros lookup body_eq. unfold direct_head_step. cbn.
  move: (@eq_refl _ (lookup_env Σ c)). rw {2 3}lookup. intros e. cbn.
  move: (@eq_refl _ (cst_body decl)). rw {2 3}body_eq. intros e'. cbn.
  intros [= <-]. reflexivity.
Qed.

(** Fixpoint and cofixpoint spines are where positivity reduction and the
    cache reducer part ways: the cache reducer never unfolds them. *)
Definition stuck_spine_head h :=
  match h with tFix _ _ | tCoFix _ _ => true | _ => false end.

Lemma direct_app_nonlambda Γ na sA sB A B f a :
  (match f with tLambda _ _ _ _ _ _ => false | _ => true end) = true ->
  direct_head_step (Σ := Σ) Γ (tApp na sA sB A B f a) = None.
Proof. destruct f; try discriminate; reflexivity. Qed.

Lemma stuck_spine_not_lambda h args : stuck_spine_head h = true ->
  (match mkApps h args with tLambda _ _ _ _ _ _ => false | _ => true end) = true.
Proof.
  intros stuck. destruct args as [|x args _] using rev_ind;
    [destruct h; try discriminate; reflexivity|].
  rw mkApps_app. destruct x. reflexivity.
Qed.

Lemma stuck_spine_no_shallow Γ h args : stuck_spine_head h = true ->
  forall frames, shallow_head_step_at (Σ := Σ) Γ frames (mkApps h args) = None.
Proof.
  intros stuck. induction args as [|x args ih] using rev_ind; intro frames.
  - destruct h; try discriminate; reflexivity.
  - rw mkApps_app. destruct x as [na sA sB A B a]. cbn [mkApps mkApp].
    unfold mkApp. cbn [aa_name aa_sdom aa_scod aa_dom aa_cod aa_arg shallow_head_step_at].
    rw direct_app_nonlambda; [exact (stuck_spine_not_lambda h args stuck)|exact (ih (ShallowApp na sA sB A B a :: frames))].
Qed.

Ltac direct_result computed :=
  let t' := fresh "t'" in let hstep := fresh "hstep" in
  let direct := fresh "direct" in let lifted := fresh "lifted" in
  cbn [shallow_head_step_at] in computed;
  match type of computed with
  | context [direct_head_step ?G ?node] =>
    destruct (direct_head_step G node) as [[t' hstep]|] eqn:direct;
      cbn [option_map] in computed; [|discriminate computed]
  end;
  match type of computed with
  | context [lift_frames_step ?G ?F ?S] =>
    destruct (lift_frames_step G F S) as [lifted|];
      cbn [option_map] in computed; [|discriminate computed]
  end;
  injection computed as <-; cbn [projT1].

(** Where the cache reducer and positivity reduction both step, they agree. *)
Lemma shallow_positivity_step_at Γ t v (step : positivity_step Σ Γ t v) :
  forall frames r, shallow_head_step_at (Σ := Σ) Γ frames t = Some r ->
    r.π1 = plug_frames frames v.
Proof.
  induction step; intros frames r computed.
  - direct_result computed. cbn in direct. injection direct as <- _. reflexivity.
  - direct_result computed. cbn in direct. injection direct as <- _. reflexivity.
  - direct_result computed.
    pose proof (direct_head_step_const Γ c u decl body _ e e0 direct) as same.
    cbn [projT1] in same. now rw same.
  - cbn in computed. discriminate computed.
  - cbn [shallow_head_step_at direct_head_step] in computed.
    now rw (stuck_spine_no_shallow Γ (tCoFix mfix idx) args eq_refl) in computed.
  - cbn in computed. discriminate computed.
  - now rw (stuck_spine_no_shallow Γ (tFix mfix idx) args eq_refl) in computed.
  - now rw (stuck_spine_no_shallow Γ (tFix mfix idx) _ eq_refl) in computed.
  - cbn [shallow_head_step_at] in computed.
    assert (nonlambda : (match f with tLambda _ _ _ _ _ _ => false | _ => true end) = true).
    { destruct f; try reflexivity. exfalso. eapply lambda_no_step. exact step. }
    rw (direct_app_nonlambda Γ na sA sB A B f a nonlambda) in computed.
    exact (IHstep (ShallowApp na sA sB A B a :: frames) r computed).
  - cbn [shallow_head_step_at direct_head_step] in computed.
    exact (IHstep (ShallowCase ci p brs :: frames) r computed).
  - cbn [shallow_head_step_at direct_head_step] in computed.
    exact (IHstep (ShallowProj p u pars s :: frames) r computed).
Qed.

Corollary shallow_positivity_step Γ t v r :
  positivity_step Σ Γ t v -> shallow_head_step (Σ := Σ) Γ t = Some r -> r.π1 = v.
Proof. intros step computed. exact (shallow_positivity_step_at Γ t v step [] r computed). Qed.
End ShallowPositivity.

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

Lemma map_typed_absent {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext} kn Γ
    (transform : forall t, typed_term (Σ := Σ) Γ t -> term)
    (preserves : forall t typed, no_ind_occ kn t -> no_ind_occ kn (transform t typed)) :
  forall args hargs, forallb (no_ind_occ kn) args ->
    forallb (no_ind_occ kn) (map_typed Γ transform args hargs).
Proof.
  induction args as [|a args ih]; intros hargs absent; cbn in *; [reflexivity|].
  move/andP: absent=> [head rest]. apply/andP. split; [now apply preserves|now apply ih].
Qed.

Lemma map_cache_children_absent {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}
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
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (kn : kername).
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

(** One step of the cache reducer keeps an argument positive. When
    positivity was established through positivity reduction, the two
    reducers agree on the step they both take; the cache reducer's other
    steps unfold local definitions, where positivity reduction is stuck. *)
Lemma shallow_step_positive_argument md Γ t
    (positive : positive_cstr_arg Σ kn md Γ t) :
  forall T u h, typing Σ Γ t T -> context_bodies_absent kn Γ ->
    shallow_head_step (Σ := Σ) Γ t = Some (existT _ u h) ->
    positive_cstr_arg Σ kn md Γ u.
Proof.
  induction positive; intros T0 u h typed bodies computed.
  - apply pos_arg_closed.
    pose proof (reduce_head_block_absent 1 Γ ty T0 typed bodies i) as absent.
    cbn [reduce_head] in absent. rw computed in absent. exact absent.
  - cbn in computed. discriminate computed.
  - cbn in computed. injection computed as <- _. exact positive.
  - cbn in computed. discriminate computed.
  - change (positivity_reduction Σ Γ ty ty') in p.
    destruct p as [|ty v ty'' first rest].
    + exact (IHpositive T0 u h typed bodies computed).
    + pose proof (shallow_positivity_step Σ Γ ty v _ first computed) as same.
      cbn [projT1] in same. subst v.
      eapply pos_arg_red; [exact rest|exact positive].
Qed.

Theorem reduce_head_positive_argument fuel md Γ t T
    (typed : typing Σ Γ t T) (bodies : context_bodies_absent kn Γ)
    (positive : positive_cstr_arg Σ kn md Γ t) :
  positive_cstr_arg Σ kn md Γ (reduce_head (Σ := Σ) fuel Γ t).π1.
Proof.
  induction fuel as [|fuel ih] in t, T, typed, positive |- *; cbn [reduce_head];
    [exact positive|].
  destruct (shallow_head_step Γ t) as [[u step]|] eqn:headed; cbn; [|exact positive].
  pose proof (step_typed := (ComputationalComparison.comp_whred_comparison_sound w inj
    (reduce_head (Σ := Σ) 1 Γ t).π2 typed).1).
  cbn [reduce_head] in step_typed. rw headed in step_typed. cbn in step_typed.
  pose proof (ih u T step_typed
    (shallow_step_positive_argument md Γ t positive T u step typed bodies headed))
    as result.
  destruct (reduce_head fuel Γ u) as [v steps]. exact result.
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

(** The reduction case is open: [CacheChildrenReducedPositivityStatement]. *)
Context (reduced_children : CacheChildrenReducedPositivityStatement Σ kn wfΣ hInj reduce).

Theorem reduce_cache_argument_positive_argument depth md :
  forall Γ t typed T, typing Σ Γ t T -> context_bodies_absent kn Γ ->
    positive_cstr_arg Σ kn md Γ t ->
    positive_cstr_arg Σ kn md Γ (reduce_cache_argument wfΣ hInj reduce depth Γ t typed).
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
    + eapply reduced_children; eassumption.
Qed.

Theorem reduce_cache_argument_positive_constructor depth md i :
  forall Γ t typed T, typing Σ Γ t T -> context_bodies_absent kn Γ ->
    positive_cstr Σ kn md i Γ t ->
    positive_cstr Σ kn md i Γ (reduce_cache_argument wfΣ hInj reduce depth Γ t typed).
Proof.
  induction depth as [|depth ih]; intros Γ t typed T ht bodies positive;
    cbn [reduce_cache_argument];
    destruct (reduce Γ t typed) as [u steps]; cbn.
  - eapply positive_constructor_head_reduction; eassumption.
  - assert (head_positive : positive_cstr Σ kn md i Γ u).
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
