(* Distributed under the terms of the MIT license. *)
(** Syntactic comparison is invariant under locally nameless quotation.
    It also survives opening the eta bodies of weak-head-normal operands. *)
From Stdlib Require Import List Bool Arith Lia.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Utils Require Import All_Forall ReflectEq.
From MetaRocq.Template Require Ast.
From MetaRocq.Template Require Import TemplateSyntaxSharing.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate TemplateSyntaxEquality.
From MetaRocq.PCUIC Require Import PCUICSigmaCalculus PCUICLiftSubst PCUICNormalCertificate.
From MetaRocq.SafeChecker Require Import TemplateLNKernelReadback TemplateLNKernelSubstitution
  TemplateConversion TemplateConversionPartial TemplateConversionFoundations
  TemplateConversionSimulations TemplateConversionSplitTypes TemplateConversionSplitNeutrals.

Module TemplateLNKernelShortcuts.
Module K := TemplateLNKernelReadback.
Module H := TemplateLNKernelSubstitution.
Import ListNotations TemplateConversionShortcutSoundness TemplateConversionShortcutStructure.

Local Lemma map_free_subst_one f depth value body :
  K.map_free f depth (shared_subst0 [value] body) =
  shared_subst0 [K.map_free f depth value] (K.map_free f (S depth) body).
Proof.
  change (K.map_free f depth (shared_subst [value] 0 body) = shared_subst [K.map_free f depth value] 0 (K.map_free f (S depth) body)). rewrite !shared_subst_exact.
  exact (H.map_free_subst_under f [value] body depth 0).
Qed.

Local Lemma surface_step_map_free f :
  forall raw depth, template_surface_step (K.map_free f depth raw) =
  option_map (K.map_free f depth) (template_surface_step raw).
Proof.
  intros raw depth. destruct raw; try reflexivity.
  - cbn [K.map_free K.map_free_step template_surface_step option_map].
    now rewrite map_free_subst_one.
  - rename raw into head.
    destruct head; destruct args as [|arg args];
      cbn [K.map_free K.map_free_step map template_surface_step option_map]; try reflexivity.
    all: try rewrite !H.map_free_mkApps, ?map_free_subst_one, ?map_app.
    all: try rewrite map_free_subst_one.
    all: reflexivity.
Qed.

Local Lemma map_free_probe f depth x y :
  template_partial_probe x y = true ->
  template_partial_probe (K.map_free f depth x) (K.map_free f depth y) = true.
Proof.
  unfold template_partial_probe.
  destruct (eqb_template_term_spec x y) as [->|different].
  { intros _. now rewrite eqb_template_term_physical. }
  destruct (eqb_template_term (K.map_free f depth x) (K.map_free f depth y)); [auto|].
  rewrite !surface_step_map_free.
  destruct (template_surface_step x) as [x'|], (template_surface_step y) as [y'|];
    cbn [option_map]; try discriminate.
  all: repeat rewrite orb_true_iff.
  all: intros accepted; repeat (destruct accepted as [accepted|accepted]; [left|right]).
  all: apply eqb_template_term_physical; f_equal;
    exact (ReflectEq.elimP (eqb_template_term_spec _ _) accepted).
Qed.

Local Lemma map_free_shortcut_arguments f depth xs ys :
  All (fun x => forall d y, template_partial_shortcut x y = true ->
    template_partial_shortcut (K.map_free f d x) (K.map_free f d y) = true) xs ->
  lazy_forallb2 template_partial_shortcut xs ys = true ->
  lazy_forallb2 template_partial_shortcut
    (map (K.map_free f depth) xs) (map (K.map_free f depth) ys) = true.
Proof.
  intros steps. revert ys.
  induction steps as [|x xs compare rest compare_rest]; intros [|y ys] observed;
    cbn [map lazy_forallb2] in observed |- *; try discriminate; try reflexivity.
  destruct (template_partial_shortcut x y) eqn:head; try discriminate.
  rewrite (compare depth y head).
  exact (compare_rest ys observed).
Qed.

Theorem map_free_shortcut f x :
  forall depth y, template_partial_shortcut x y = true ->
  template_partial_shortcut (K.map_free f depth x) (K.map_free f depth y) = true.
Proof.
  induction x using term_forall_list_rect; intros depth y accepted.
  all: rewrite template_partial_shortcut_structure in accepted.
  all: destruct (template_partial_probe _ y) eqn:probe.
  all: try solve [rewrite template_partial_shortcut_structure, (map_free_probe f depth _ _ probe); reflexivity].
  all: apply template_partial_structure_accepts.
  all: destruct y; cbn [template_partial_structure K.map_free K.map_free_step] in accepted |- *;
    try discriminate accepted; try exact accepted.
  1: apply ReflectEq.eqb_eq in accepted. subst n0. reflexivity || apply ReflectEq.eqb_refl.
  all: repeat match goal with
    | H : (if ?b then ?c else false) = true |- _ =>
        change (b && c = true) in H;
        apply andb_true_iff in H as [? ?]
    | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H as [? ?]
    end.
  all: repeat match goal with
    | |- (if ?b then ?c else false) = true =>
        change (b && c = true); apply andb_true_iff; split
    | |- (_ && _)%bool = true => apply andb_true_iff; split
    end.
  all: first [assumption | eapply map_free_shortcut_arguments; eassumption |
    match goal with
    | IH : forall d y, template_partial_shortcut ?x y = true -> _
      |- template_partial_shortcut (K.map_free ?rename ?d ?x) (K.map_free ?rename ?d ?y) = true =>
        apply (IH d y); assumption
    end].
Qed.

Lemma read_shortcut size x y :
  template_partial_shortcut (K.syntax (K.read size x)) (K.syntax (K.read size y)) =
  template_partial_shortcut x y.
Proof.
  change (template_partial_shortcut (K.map_free (K.name_index size) 0 x)
    (K.map_free (K.name_index size) 0 y) = template_partial_shortcut x y).
  destruct (template_partial_shortcut x y) eqn:raw,
    (template_partial_shortcut (K.map_free (K.name_index size) 0 x)
      (K.map_free (K.name_index size) 0 y)) eqn:encoded; try reflexivity.
  - rewrite (map_free_shortcut (K.name_index size) x 0 y raw) in encoded. discriminate.
  - pose proof (map_free_shortcut (K.relative_index size) _ 0 _ encoded) as closed.
    rewrite !K.map_free_cancel in closed by apply K.relative_name_index. congruence.
Qed.

Local Definition surface_result t :=
  match template_surface_step t with Some next => next | None => t end.

Local Lemma shortcut_after_surface_left x y :
  template_surface_step x = Some y -> template_partial_shortcut x y = true.
Proof.
  intro next. rewrite template_partial_shortcut_structure. unfold template_partial_probe.
  rewrite next. destruct (eqb_template_term x y), (template_surface_step y);
    rewrite ?(eqb_template_term_physical y y eq_refl); reflexivity.
Qed.

Local Lemma shortcut_after_surface_right x y :
  template_surface_step y = Some x -> template_partial_shortcut x y = true.
Proof.
  intro next. rewrite template_partial_shortcut_structure. unfold template_partial_probe.
  rewrite next. destruct (eqb_template_term x y), (template_surface_step x);
    rewrite ?(eqb_template_term_physical x x eq_refl);
    repeat rewrite ?Bool.orb_true_l, ?Bool.orb_true_r; reflexivity.
Qed.

Local Lemma probe_surface_results x y :
  template_partial_probe x y = true ->
  template_partial_shortcut (surface_result x) (surface_result y) = true.
Proof.
  unfold template_partial_probe.
  destruct (eqb_template_term_spec x y) as [->|distinct].
  { intros _. apply TemplateConversionTwoContextsProgress.template_partial_shortcut_reflexive. }
  unfold surface_result.
  destruct (template_surface_step x) as [a|] eqn:nextL,
    (template_surface_step y) as [b|] eqn:nextR; try discriminate.
  - rewrite !orb_true_iff. intros [[same|same]|same].
    + apply shortcut_after_surface_left. now rewrite (ReflectEq.elimP (eqb_template_term_spec _ _) same).
    + apply shortcut_after_surface_right. now rewrite <- (ReflectEq.elimP (eqb_template_term_spec _ _) same).
    + rewrite (ReflectEq.elimP (eqb_template_term_spec _ _) same).
      apply TemplateConversionTwoContextsProgress.template_partial_shortcut_reflexive.
  - intro same. rewrite (ReflectEq.elimP (eqb_template_term_spec _ _) same).
    apply TemplateConversionTwoContextsProgress.template_partial_shortcut_reflexive.
  - intro same. rewrite <- (ReflectEq.elimP (eqb_template_term_spec _ _) same).
    apply TemplateConversionTwoContextsProgress.template_partial_shortcut_reflexive.
Qed.

Local Lemma shortcut_lift_renaming f amount raw : forall depth,
  K.map_free f depth (Ast.lift amount depth raw) =
  K.map_free (fun index => f (amount + index)) depth raw.
Proof.
  revert raw. fix IH 1. intros raw depth.
  destruct raw as [i|name|key args|s|t kind A|na A B|na A b|na v A b|head args
    |kn u|ind u|ind n u|ci p c branches|p c|defs n|defs n|w|x|str|u values default A|ind n|names payload body];
    cbn [K.map_free K.map_free_step Ast.lift]; try reflexivity.
  - destruct (depth <=? i) eqn:shift; cbn [K.map_free K.map_free_step].
    + apply Nat.leb_le in shift.
      rewrite (proj2 (Nat.ltb_ge i depth) shift).
      rewrite (proj2 (Nat.ltb_ge (amount + i) depth) ltac:(lia)).
      f_equal. replace (amount + i - depth) with (amount + (i - depth)) by lia.
      reflexivity.
    + apply Nat.leb_gt in shift. now rewrite (proj2 (Nat.ltb_lt _ _) shift).
  - f_equal. rewrite !map_map. induction args as [|arg args tail]; cbn [map]; [reflexivity|]. now rewrite IH, tail.
  - now rewrite !IH.
  - now rewrite !IH.
  - now rewrite !IH.
  - now rewrite !IH.
  - rewrite IH. f_equal. rewrite !map_map. induction args as [|arg args tail]; cbn [map]; [reflexivity|]. now rewrite IH, tail.
  - rewrite IH. f_equal.
    + destruct p as [instance params context ret invert].
      unfold Ast.map_predicate_k, Ast.map_predicate. cbn.
      rewrite IH. f_equal.
      * rewrite !map_map. induction params as [|arg params tail]; cbn [map]; [reflexivity|].
        now rewrite IH, tail.
      * destruct invert as [indices|]; cbn [option_map]; [|reflexivity].
        f_equal. rewrite !map_map. induction indices as [|arg indices tail]; cbn [map]; [reflexivity|].
        now rewrite IH, tail.
    + rewrite !map_map.
      induction branches as [|[context body] branches tail]; cbn [map]; [reflexivity|].
      rewrite tail. unfold Ast.map_branch. cbn.
      now rewrite IH.
  - now rewrite IH.
  - f_equal. rewrite !length_map, !map_map. generalize (length defs) as size.
    induction defs as [|[name ty body rarg] defs tail]; intro size; cbn [map]; [reflexivity|].
    rewrite tail. unfold TemplateBasicAst.map_def. cbn.
    now rewrite !IH.
  - f_equal. rewrite !length_map, !map_map. generalize (length defs) as size.
    induction defs as [|[name ty body rarg] defs tail]; intro size; cbn [map]; [reflexivity|].
    rewrite tail. unfold TemplateBasicAst.map_def. cbn.
    now rewrite !IH.
  - rewrite !IH. f_equal. rewrite !map_map.
    induction values as [|arg values tail]; cbn [map]; [reflexivity|]. now rewrite IH, tail.
  - now rewrite IH.
Qed.

Local Lemma shortcut_lift_cancel amount depth x y :
  template_partial_shortcut (Ast.lift amount depth x) (Ast.lift amount depth y) = true ->
  template_partial_shortcut x y = true.
Proof.
  intro observed.
  pose proof (map_free_shortcut (fun n => n - amount) _ depth _ observed) as restored.
  assert (pointwise : forall n, amount + n - amount = n) by lia.
  assert (identity : forall t, K.map_free (fun n => n) depth t = t).
  { intro t.
    pose proof (cancel := K.map_free_cancel (fun n => n) (fun n => n)
      (fun _ => eq_refl) t depth).
    rewrite (K.map_free_compose (fun n => n) (fun n => n)
      (fun n => n) (fun _ => eq_refl) t depth) in cancel.
    exact cancel. }
  rewrite !shortcut_lift_renaming in restored.
  pose proof (renaming := fun t => eq_trans
    (K.map_free_compose (fun n => amount + n) (fun n => n - amount)
      (fun n => n) pointwise t depth) (identity t)).
  rewrite <- (K.map_free_compose (fun n => amount + n) (fun n => n - amount) _ (fun n => eq_refl) x depth),
    <- (K.map_free_compose (fun n => amount + n) (fun n => n - amount) _ (fun n => eq_refl) y depth),
    (renaming x), (renaming y) in restored. exact restored.
Qed.

Definition raw_eta_application x :=
  Ast.mkApps (Ast.lift 1 0 x) [Ast.tRel 0].

Local Lemma eta_lambda_surface na A b :
  template_surface_step (raw_eta_application (Ast.tLambda na (trans A) (trans b))) = Some (trans b).
Proof.
  unfold raw_eta_application. cbn [Ast.mkApps Ast.lift template_surface_step].
  change (Some (shared_subst [Ast.tRel 0] 0 (Ast.lift 1 1 (trans b))) = Some (trans b)).
  rewrite shared_subst_exact, <- trans_lift.
  change (Some (Ast.subst (map trans [PCUICAst.tRel 0]) 0 (trans (PCUICAst.lift 1 1 b))) = Some (trans b)).
  rewrite <- trans_subst. f_equal. f_equal.
  exact (eq_trans (PCUICSigmaCalculus.subst_reli_lift_id 0 0 b (Nat.le_refl 0))
    (PCUICLiftSubst.lift0_id b 0)).
Qed.

Local Lemma eta_lambdas_preserve_shortcut na nb A B b d :
  template_partial_shortcut
    (raw_eta_application (Ast.tLambda na (trans A) (trans b)))
    (raw_eta_application (Ast.tLambda nb (trans B) (trans d))) = true ->
  template_partial_shortcut (trans b) (trans d) = true.
Proof.
  rewrite template_partial_shortcut_structure at 1.
  destruct (template_partial_probe _ _) eqn:probe.
  - intros _. pose proof (ready := probe_surface_results _ _ probe).
    unfold surface_result in ready. now rewrite !eta_lambda_surface in ready.
  - unfold raw_eta_application.
    cbn [Ast.mkApps Ast.lift template_partial_structure].
    destruct (template_partial_shortcut
      (Ast.tLambda na (Ast.lift 1 0 (trans A)) (Ast.lift 1 1 (trans b)))
      (Ast.tLambda nb (Ast.lift 1 0 (trans B)) (Ast.lift 1 1 (trans d)))) eqn:head;
      [|discriminate].
    intros _. rewrite template_partial_shortcut_structure in head.
    unfold template_partial_probe in head.
    destruct (eqb_template_term_spec
      (Ast.tLambda na (Ast.lift 1 0 (trans A)) (Ast.lift 1 1 (trans b)))
      (Ast.tLambda nb (Ast.lift 1 0 (trans B)) (Ast.lift 1 1 (trans d)))) as [same|different].
    + injection same as _ _ same.
      apply (shortcut_lift_cancel 1 1).
      rewrite same. apply TemplateConversionTwoContextsProgress.template_partial_shortcut_reflexive.
    + cbn [template_surface_step template_partial_structure] in head.
      apply (shortcut_lift_cancel 1 1).
      repeat match type of head with context [if ?c then _ else false] =>
        destruct c; try discriminate
      end.
      exact head.
Qed.

Local Lemma shortcut_distinct_lambda_head name A body head :
  Ast.isLambda head = false ->
  template_surface_step head = None ->
  template_partial_shortcut (Ast.tLambda name A body) head = false.
Proof.
  intros not_lambda stopped.
  rewrite template_partial_shortcut_structure.
  unfold template_partial_probe.
  rewrite stopped.
  cbn [template_surface_step].
  destruct (eqb_template_term_spec (Ast.tLambda name A body) head) as [same|different].
  - subst head. discriminate not_lambda.
  - destruct head; try discriminate not_lambda; reflexivity.
Qed.

Local Lemma eta_lambda_stopped_application_shortcut name A body head x args :
  Ast.isLambda head = false ->
  template_surface_step head = None ->
  template_surface_step (Ast.tApp head (x :: args)) = None ->
  template_partial_shortcut (raw_eta_application (Ast.tLambda name (trans A) (trans body)))
    (Ast.tApp head (x :: args)) = true ->
  template_partial_shortcut (trans body) (Ast.tApp head (x :: args)) = true.
Proof.
  intros not_lambda head_stop stopped.
  rewrite template_partial_shortcut_structure at 1.
  destruct (template_partial_probe _ _) eqn:probe.
  - intros _. pose proof (ready := probe_surface_results _ _ probe).
    unfold surface_result in ready. now rewrite eta_lambda_surface, stopped in ready.
  - unfold raw_eta_application.
    cbn [Ast.mkApps Ast.lift template_partial_structure].
    rewrite (shortcut_distinct_lambda_head name _ _ head not_lambda head_stop).
    discriminate.
Qed.

Local Lemma shortcut_distinct_lambda_head_right name A body head :
  Ast.isLambda head = false ->
  template_surface_step head = None ->
  template_partial_shortcut head (Ast.tLambda name A body) = false.
Proof.
  intros not_lambda stopped.
  rewrite template_partial_shortcut_structure.
  unfold template_partial_probe.
  rewrite stopped.
  cbn [template_surface_step].
  destruct (eqb_template_term_spec head (Ast.tLambda name A body)) as [same|different].
  - subst head. discriminate not_lambda.
  - destruct head; try discriminate not_lambda; reflexivity.
Qed.

Local Lemma eta_stopped_application_lambda_shortcut name A body head x args :
  Ast.isLambda head = false ->
  template_surface_step head = None ->
  template_surface_step (Ast.tApp head (x :: args)) = None ->
  template_partial_shortcut (Ast.tApp head (x :: args))
    (raw_eta_application (Ast.tLambda name (trans A) (trans body))) = true ->
  template_partial_shortcut (Ast.tApp head (x :: args)) (trans body) = true.
Proof.
  intros not_lambda head_stop stopped.
  rewrite template_partial_shortcut_structure at 1.
  destruct (template_partial_probe _ _) eqn:probe.
  - intros _. pose proof (ready := probe_surface_results _ _ probe).
    unfold surface_result in ready. now rewrite eta_lambda_surface, stopped in ready.
  - unfold raw_eta_application.
    cbn [Ast.mkApps Ast.lift template_partial_structure].
    rewrite (shortcut_distinct_lambda_head_right name _ _ head not_lambda head_stop).
    discriminate.
Qed.

Local Lemma eta_application_nonempty x :
  exists head arg args, raw_eta_application x = Ast.tApp head (arg :: args).
Proof.
  unfold raw_eta_application.
  destruct (Ast.lift 1 0 x) as [ |  |  |  |  |  |  |  | head args |  |  |  |  |  |  |  |  |  |  |  |  | ];
    try (repeat eexists; reflexivity).
  destruct args; repeat eexists; reflexivity.
Qed.

Local Lemma application_surface_stopped_head head x args :
  template_surface_step (Ast.tApp head (x :: args)) = None ->
  Ast.isLambda head = false /\ template_surface_step head = None.
Proof.
  intro stopped.
  destruct head; cbn [Ast.isLambda template_surface_step option_map] in *;
    try discriminate; split; reflexivity.
Qed.

Local Lemma eta_mixed_left_stopped_shortcut name A body other :
  template_surface_step (raw_eta_application other) = None ->
  template_partial_shortcut (raw_eta_application (Ast.tLambda name (trans A) (trans body)))
    (raw_eta_application other) = true ->
  template_partial_shortcut (trans body) (raw_eta_application other) = true.
Proof.
  destruct (eta_application_nonempty other) as (head & arg & args & ->).
  intros stopped.
  destruct (application_surface_stopped_head head arg args stopped) as [not_lambda head_stop].
  exact (eta_lambda_stopped_application_shortcut name A body head arg args not_lambda head_stop stopped).
Qed.

Local Lemma eta_mixed_right_stopped_shortcut name A body other :
  template_surface_step (raw_eta_application other) = None ->
  template_partial_shortcut (raw_eta_application other)
    (raw_eta_application (Ast.tLambda name (trans A) (trans body))) = true ->
  template_partial_shortcut (raw_eta_application other) (trans body) = true.
Proof.
  destruct (eta_application_nonempty other) as (head & arg & args & ->).
  intros stopped.
  destruct (application_surface_stopped_head head arg args stopped) as [not_lambda head_stop].
  exact (eta_stopped_application_lambda_shortcut name A body head arg args not_lambda head_stop stopped).
Qed.

Import TemplateConversionTwoContextsShortcuts TemplateConversionTranslation.

Local Lemma template_stuck_shape_lift t :
  forall amount depth,
  template_stuck_shape (PCUICAst.lift amount depth t) = template_stuck_shape t.
Proof.
  induction t; intros amount depth;
    cbn [PCUICAst.lift template_stuck_shape]; try reflexivity.
  all: try solve [auto].
  all: try solve [match goal with
    | |- context [if ?test then _ else _] => destruct test; reflexivity
    end].
Qed.

Local Lemma eta_application_of_stuck_has_no_surface_step h :
  template_stuck_shape h = true ->
  template_surface_step (raw_eta_application (trans h)) = None.
Proof.
  intro stuck.
  unfold raw_eta_application.
  rewrite <- trans_lift.
  change (template_surface_step (trans
    (PCUICAst.tApp (mkBindAnn nAnon Relevant) Sort.type0 Sort.type0
      (PCUICAst.tRel 0) (PCUICAst.tRel 0) (PCUICAst.lift 1 0 h) (PCUICAst.tRel 0))) = None).
  apply template_stuck_surface_step.
  cbn [template_stuck_shape]. now rewrite template_stuck_shape_lift.
Qed.

Import TypingCertificates.

Local Definition whnf_eta_surface {cf : config.checker_flags} {gc : PCUICGuard.GuardChecker}
    {Σ : PCUICAst.PCUICEnvironment.global_env_ext} (j : normalization_judgment) : Prop :=
  match j with
  | nj_whne _ t => template_stuck_shape t = true
  | nj_whnf _ t => Ast.isLambda (trans t) = false ->
      template_surface_step (raw_eta_application (trans t)) = None
  | _ => True
  end.

Local Lemma whnf_eta_surface_stopped {cf : config.checker_flags} {gc : PCUICGuard.GuardChecker}
    {Σ : PCUICAst.PCUICEnvironment.global_env_ext} {j}
    (derivation : certified_derivation Σ j) :
  whnf_eta_surface (Σ := Σ) j.
Proof.
  induction derivation; cbn [whnf_eta_surface template_stuck_shape] in *; try exact I;
    try reflexivity; try assumption; try (intro not_lambda; discriminate);
    try (intros _; reflexivity);
    try (rewrite template_stuck_shape_mkApps; reflexivity).
  all: try solve [intros _; apply eta_application_of_stuck_has_no_surface_step; assumption].
  all: try solve [intros _; apply eta_application_of_stuck_has_no_surface_step;
    rewrite template_stuck_shape_mkApps; reflexivity].
  all: try solve [intros _; unfold raw_eta_application; cbn [trans];
    destruct args; reflexivity].
  all: try solve [match goal with primitive : PCUICAst.prim_val |- _ =>
      destruct primitive as [tag value]; destruct value; intros _; reflexivity end].
  intros _. change (template_surface_step (raw_eta_application (trans A)) = None).
  apply eta_application_of_stuck_has_no_surface_step. exact IHderivation.
Qed.


Local Lemma eta_surface_lambda_view x name raw_type body :
  trans x = Ast.tLambda name raw_type body ->
  exists A b, raw_type = trans A /\ body = trans b.
Proof.
  intro erased.
  pose proof (same := TemplateConversionReduction.source_surface_core_trans x).
  rewrite erased in same.
  pose proof (shape := TemplateConversionReduction.template_trans_isLambda x).
  rewrite erased in shape.
  destruct (TemplateConversionReduction.source_surface_core x)
    as [| | | | | |nb sa sb A B b| | | | | | | | | | | | | ]; try discriminate shape.
  cbn [trans] in same. injection same as _ <- <-.
  now exists A, b.
Qed.

Definition raw_optimized_eta_body (x : Ast.term) :=
  match x with
  | Ast.tLambda _ _ body => body
  | raw => raw_eta_application raw
  end.

Local Lemma stopped_eta_bodies_preserve_shortcut
    {cf : config.checker_flags} {gc : PCUICGuard.GuardChecker}
    {Σ : PCUICAst.PCUICEnvironment.global_env_ext} Γ Δ x y :
  whnf Σ Γ x -> whnf Σ Δ y ->
  template_partial_shortcut (raw_eta_application (trans x)) (raw_eta_application (trans y)) = true ->
  template_partial_shortcut (raw_optimized_eta_body (trans x)) (raw_optimized_eta_body (trans y)) = true.
Proof.
  intros stoppedX stoppedY.
  pose proof (stepX := whnf_eta_surface_stopped stoppedX).
  pose proof (stepY := whnf_eta_surface_stopped stoppedY).
  cbn [whnf_eta_surface] in stepX, stepY.
  assert (body : forall t, Ast.isLambda t = false ->
      raw_optimized_eta_body t = raw_eta_application t).
  { now destruct t. }
  destruct (Ast.isLambda (trans x)) eqn:lambdaX, (Ast.isLambda (trans y)) eqn:lambdaY.
  - destruct (trans x) eqn:erasedX; try discriminate lambdaX.
    destruct (trans y) eqn:erasedY; try discriminate lambdaY.
    destruct (eta_surface_lambda_view x _ _ _ erasedX) as (A & b & -> & ->).
    destruct (eta_surface_lambda_view y _ _ _ erasedY) as (B & d & -> & ->).
    apply eta_lambdas_preserve_shortcut.
  - specialize (stepY eq_refl).
    destruct (trans x) eqn:erasedX; try discriminate lambdaX.
    destruct (eta_surface_lambda_view x _ _ _ erasedX) as (A & b & -> & ->).
    rewrite (body _ lambdaY). apply eta_mixed_left_stopped_shortcut. exact stepY.
  - specialize (stepX eq_refl).
    destruct (trans y) eqn:erasedY; try discriminate lambdaY.
    destruct (eta_surface_lambda_view y _ _ _ erasedY) as (B & d & -> & ->).
    rewrite (body _ lambdaX). apply eta_mixed_right_stopped_shortcut. exact stepX.
  - now rewrite (body _ lambdaX), (body _ lambdaY).
Qed.

Lemma quoted_stopped_eta_bodies_preserve_shortcut
    {cf : config.checker_flags} {gc : PCUICGuard.GuardChecker}
    {Σ : PCUICAst.PCUICEnvironment.global_env_ext} Γ Δ size x y :
  whnf Σ Γ x -> whnf Σ Δ y ->
  template_partial_shortcut
    (K.syntax (K.read size (raw_eta_application (trans x))))
    (K.syntax (K.read size (raw_eta_application (trans y)))) = true ->
  template_partial_shortcut
    (K.syntax (K.read size (raw_optimized_eta_body (trans x))))
    (K.syntax (K.read size (raw_optimized_eta_body (trans y)))) = true.
Proof.
  intros stoppedX stoppedY.
  rewrite !read_shortcut.
  exact (stopped_eta_bodies_preserve_shortcut Γ Δ x y stoppedX stoppedY).
Qed.

End TemplateLNKernelShortcuts.
