(* Distributed under the terms of the MIT license. *)
(** Typed origins and conversion of erased application spines. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping PCUICCtxInst
  PCUICAlphaAdmissible PCUICAnnotatedSpine PCUICAnnotatedCumulTyping
  PCUICAnnotatedTypingUnique PCUICAnnotatedTypingBoundary PCUICConversionChain
  PCUICCumulativitySpec PCUICEquality.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalSound
  PCUICDeepNormal PCUICNormalCertificate PCUICComputationalNormalSound.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.Template Require Ast AstUtils.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTranslation
  TemplateElaborationCompleteness TemplateConversionCorrectness TemplateSyntaxEquality
  TemplateConversionInferenceSoundness TemplateConversionReduction.
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

(** Saturated inductive and constructor nodes contribute their own
    arguments to the flattened Template spine. Its bare raw head therefore
    need not itself be the erasure of a well-typed PCUIC term. *)
Definition template_origin_head (h : term) : Ast.term :=
  match h with
  | tInd ind inst _ => Ast.tInd ind inst
  | tConstruct ind k inst _ => Ast.tConstruct ind k inst
  | _ => trans h
  end.

Definition template_origin_prefix (h : term) : list term :=
  match h with
  | tInd _ _ args | tConstruct _ _ _ args => args
  | _ => []
  end.

Lemma template_origin_head_not_app h : isApp h = false ->
  Ast.isApp (template_origin_head h) = false.
Proof.
  destruct h; try reflexivity; try discriminate.
  destruct prim as [tag value]. destruct value; reflexivity.
Qed.

Lemma template_origin_trans h : isApp h = false ->
  trans h = Ast.mkApps (template_origin_head h) (map trans (template_origin_prefix h)).
Proof.
  destruct h; try reflexivity; try discriminate.
Qed.

Theorem template_decompose_trans {t h args}
  (decomposed : decompose_app t = (h, args)) :
  AstUtils.decompose_app (trans t) =
    (template_origin_head h,
      map trans (template_origin_prefix h) ++ map (fun a => trans a.(aa_arg)) args).
Proof.
  pose proof (not_app := decompose_app_notApp _ _ _ decomposed).
  pose proof (rebuilt := decompose_app_inv decomposed).
  rw rebuilt trans_mkApps (template_origin_trans h not_app) AstUtils.mkApps_app.
  apply AstUtils.decompose_app_mkApps. now rw (template_origin_head_not_app h not_app).
Qed.

Lemma template_syntactic_identical_application_components fuel f g xs ys
  (identical : Ast.tApp f xs = Ast.tApp g ys) :
  TemplateSyntacticComparison.template_syntax_equal fuel f g = true /\
  forallb2 (TemplateSyntacticComparison.template_syntax_equal fuel) xs ys = true.
Proof.
  injection identical as <- <-. split; [apply template_syntax_equal_refl|].
  induction xs as [|x xs ih]; [reflexivity|].
  cbn [forallb2]. now rw template_syntax_equal_refl ih.
Qed.

(** Once surface contractions stop, an accepted raw application supplies
    the smaller comparisons used by structural congruence. This also covers
    the exact-syntax shortcut, which can accept before inspecting the fuel. *)
Lemma template_syntactic_application_components fuel f g xs ys
  (left_stopped : template_surface_step (Ast.tApp f xs) = None)
  (right_stopped : template_surface_step (Ast.tApp g ys) = None)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (Ast.tApp f xs) (Ast.tApp g ys) = true) :
  TemplateSyntacticComparison.template_syntax_equal fuel f g = true /\
  forallb2 (TemplateSyntacticComparison.template_syntax_equal fuel) xs ys = true.
Proof.
  assert (step : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (Ast.tApp f xs) (Ast.tApp g ys) =
    if eqb_template_term (Ast.tApp f xs) (Ast.tApp g ys) then true else
      TemplateSyntacticComparison.template_syntax_equal fuel f g &&
      forallb2 (TemplateSyntacticComparison.template_syntax_equal fuel) xs ys).
  { change ((if eqb_template_term (Ast.tApp f xs) (Ast.tApp g ys) then true else
      match template_surface_step (Ast.tApp f xs) with
      | Some x => TemplateSyntacticComparison.template_syntax_equal fuel x (Ast.tApp g ys)
      | None => match template_surface_step (Ast.tApp g ys) with
        | Some y => TemplateSyntacticComparison.template_syntax_equal fuel (Ast.tApp f xs) y
        | None => TemplateSyntacticComparison.template_syntax_equal fuel f g &&
          forallb2 (TemplateSyntacticComparison.template_syntax_equal fuel) xs ys
        end end) = if eqb_template_term (Ast.tApp f xs) (Ast.tApp g ys) then true else
      TemplateSyntacticComparison.template_syntax_equal fuel f g &&
      forallb2 (TemplateSyntacticComparison.template_syntax_equal fuel) xs ys).
    now rw left_stopped right_stopped. }
  rw step in accepted. destruct (eqb_template_term _ _) eqn:identical.
  - apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
    exact (template_syntactic_identical_application_components fuel _ _ _ _ identical).
  - now apply andb_true_iff in accepted.
Qed.

Lemma template_trans_application_spine f args
  (not_app : isApp f = false) (no_prefix : template_origin_prefix f = [])
  (nonempty : args <> []) :
  trans (mkApps f args) = Ast.tApp (trans f) (map (fun a => trans a.(aa_arg)) args).
Proof.
  assert (raw_not_app : Ast.isApp (trans f) = false).
  { rw (template_origin_trans f not_app) no_prefix /=.
    exact (template_origin_head_not_app f not_app). }
  rw trans_mkApps. destruct args as [|a args]; [contradiction|].
  cbn [map]. unfold Ast.mkApps.
  destruct (trans f); try reflexivity; discriminate raw_not_app.
Qed.

Section TypedOrigins.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_context_arguments_typed {Γ args tel}
  (walk : ctx_inst (typing Σ) Γ args tel) :
  All (fun a => ∑ A, typing Σ Γ a A) args.
Proof.
  induction walk; [constructor| |assumption].
  constructor; [eexists; eassumption|assumption].
Qed.

Lemma template_mkApps_components_typed {Γ f args T}
  (typed : typing Σ Γ (mkApps f args) T) :
  (∑ F, typing Σ Γ f F) * All (fun a => ∑ A, typing Σ Γ a.(aa_arg) A) args.
Proof.
  induction args as [|a args ih] in f, T, typed |- *.
  - split; [now exists T|constructor].
  - destruct (ih _ _ typed) as [[F prefix] tail].
    split.
    + eexists. exact (annotated_app_head prefix).
    + constructor; [eexists; exact (annotated_app_argument prefix)|exact tail].
Qed.

Lemma template_origin_prefix_typed {Γ h T} (typed : typing Σ Γ h T) :
  All (fun a => ∑ A, typing Σ Γ a A) (template_origin_prefix h).
Proof.
  destruct h; try constructor.
  - destruct (inversion_tInd (wfΣ := wfΣ) typed) as [md [id [local [declared [instance walk]]]]].
    exact (template_context_arguments_typed walk).
  - destruct (inversion_tConstruct (wfΣ := wfΣ) typed) as [md [id [cd [local [declared [instance walk]]]]]].
    exact (template_context_arguments_typed walk).
Qed.

(** All arguments of the raw spine have typed source origins, including
    the prefix supplied by a saturated inductive or constructor head. *)
Theorem template_decomposed_origin_typed {Γ t T h args}
  (typed : typing Σ Γ t T) (decomposed : decompose_app t = (h, args)) :
  (∑ F, typing Σ Γ h F) *
  All (fun a => ∑ A, typing Σ Γ a A)
    (template_origin_prefix h ++ map aa_arg args).
Proof.
  pose proof (rebuilt := decompose_app_inv decomposed).
  rw rebuilt in typed.
  destruct (template_mkApps_components_typed typed) as [[F head] arguments].
  split; [now exists F|]. apply All_app_inv.
  - exact (template_origin_prefix_typed head).
  - apply All_map. exact arguments.
Qed.
End TypedOrigins.

(** The two subjects may initially have different assigned types. This is
    the invariant needed when annotations and intermediate types are erased. *)
Definition template_heterogeneous_conversion {cf : checker_flags} (Σ : global_env_ext)
  Γ t u : Prop :=
  forall A B, typing Σ Γ t A -> typing Σ Γ u B ->
    ∥ cumulSpec0 typing Σ Γ Conv t u A ∥.

Section SpineCongruence.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

(** A genuine application cannot have a saturated inductive or constructor
    as its source head: its canonical result would have to be a product. *)
Lemma template_product_head_not_saturated {Γ f na sA sB A B}
  (typed : typing Σ Γ f (tProd na sA sB A B)) :
  match f with tInd _ _ _ | tConstruct _ _ _ _ => False | _ => True end.
Proof.
  destruct (typing_head_chain typed) as [C [canonical chain]].
  pose proof (canonical_typed := template_source_head_typing wfΣ typed canonical).
  destruct f; try exact I.
  all: depelim canonical; exfalso.
  all: destruct (annotated_typing_boundary (wfΣ := wfΣ) typed) as [s product].
  all: destruct (annotated_typing_boundary (wfΣ := wfΣ) canonical_typed) as [r result].
  all: pose proof (types := ComputationalSoundness.typing_types_comparison wfΣ
    typed canonical_typed product).
  all: lazymatch type of result with
  | typing _ _ ?Y _ =>
    destruct (property1_product_left hInj Γ Conv na sA sB A B Y s r s
    (TypingCertificates.dn_whnf_prod _ _ _ _ _ _ _) ltac:(first [apply TypingCertificates.dn_whnf_sort |
      apply TypingCertificates.dn_whnf_ind]) product result types)
    as [na' [sA' [sB' [A' [B' [impossible rest]]]]]]; discriminate impossible
  end.
Qed.

Lemma template_product_head_no_prefix {Γ f na sA sB A B}
  (typed : typing Σ Γ f (tProd na sA sB A B)) :
  template_origin_prefix f = [].
Proof.
  pose proof (not_saturated := template_product_head_not_saturated typed).
  destruct f; try reflexivity; contradiction.
Qed.

Lemma template_application_spine_no_prefix {Γ f args T}
  (nonempty : args <> []) (typed : typing Σ Γ (mkApps f args) T) :
  template_origin_prefix f = [].
Proof.
  destruct args as [|a args]; [contradiction|].
  change (typing Σ Γ (mkApps (mkApp a f) args) T) in typed.
  destruct (template_mkApps_components_typed typed) as [[F head] tail].
  exact (template_product_head_no_prefix (annotated_app_head head)).
Qed.

Lemma template_application_heterogeneous_conversion {Γ f g a b}
  (heads : template_heterogeneous_conversion Σ Γ f g)
  (arguments : template_heterogeneous_conversion Σ Γ a.(aa_arg) b.(aa_arg)) :
  template_heterogeneous_conversion Σ Γ
    (mkApp a f) (mkApp b g).
Proof.
  intros T U left right.
  destruct (heads _ _ (annotated_app_head left) (annotated_app_head right)) as [head_conversion].
  destruct (arguments _ _ (annotated_app_argument left) (annotated_app_argument right)) as [argument_conversion].
  pose proof (converted := reconstructed_application_conversion wfΣ hInj
    head_conversion argument_conversion (annotated_app_head right)).
  apply sq. exact (conversion_retype wfΣ converted left).
Qed.

Theorem template_mkApps_heterogeneous_conversion {Γ f g args args'}
  (heads : template_heterogeneous_conversion Σ Γ f g)
  (arguments : All2 (fun a b =>
    template_heterogeneous_conversion Σ Γ a.(aa_arg) b.(aa_arg)) args args') :
  template_heterogeneous_conversion Σ Γ (mkApps f args) (mkApps g args').
Proof.
  induction arguments in f, g, heads |- *; [exact heads|].
  apply IHarguments. exact (template_application_heterogeneous_conversion heads r).
Qed.

(** This is the structural application step of the syntactic-shortcut
    induction. Recursive soundness is needed only at the smaller budget. *)
Theorem template_syntactic_spines_sound fuel Γ f g args args'
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (heads : TemplateSyntacticComparison.template_syntax_equal fuel (trans f) (trans g) = true)
  (arguments : forallb2 (TemplateSyntacticComparison.template_syntax_equal fuel)
    (map (fun a => trans a.(aa_arg)) args)
    (map (fun a => trans a.(aa_arg)) args') = true) :
  template_heterogeneous_conversion Σ Γ (mkApps f args) (mkApps g args').
Proof.
  apply template_mkApps_heterogeneous_conversion; [exact (smaller Γ f g heads)|].
  induction args as [|a args ih] in args', arguments |- *;
    destruct args' as [|b args']; cbn in arguments; try discriminate; [constructor|].
  apply andb_true_iff in arguments as [head tail].
  constructor; [exact (smaller Γ a.(aa_arg) b.(aa_arg) head)|exact (ih _ tail)].
Qed.
(** Soundness of the actual structural shortcut on ordinary application
    spines. Saturated global heads retain their separate origin prefix above;
    their bare Template heads are not passed to the typed induction premise. *)
Theorem template_syntactic_stopped_application_sound fuel Γ f g args args'
  (left_head : isApp f = false) (right_head : isApp g = false)
  (left_nonempty : args <> []) (right_nonempty : args' <> [])
  (left_stopped : template_surface_step (trans (mkApps f args)) = None)
  (right_stopped : template_surface_step (trans (mkApps g args')) = None)
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (mkApps f args)) (trans (mkApps g args')) = true) :
  template_heterogeneous_conversion Σ Γ (mkApps f args) (mkApps g args').
Proof.
  intros T U left right.
  pose proof (left_prefix := template_application_spine_no_prefix left_nonempty left).
  pose proof (right_prefix := template_application_spine_no_prefix right_nonempty right).
  pose proof (left_shape := template_trans_application_spine f args left_head left_prefix left_nonempty).
  pose proof (right_shape := template_trans_application_spine g args' right_head right_prefix right_nonempty).
  rw left_shape in left_stopped. rw right_shape in right_stopped.
  rw left_shape right_shape in accepted.
  destruct (template_syntactic_application_components fuel _ _ _ _
    left_stopped right_stopped accepted) as [heads arguments].
  exact (template_syntactic_spines_sound fuel Γ f g args args' smaller heads arguments T U left right).
Qed.
(** For two source application spines, this step also covers surface
    contractions on either side. Every recursive comparison uses the
    predecessor budget. *)
Theorem template_syntactic_application_sound fuel Γ f g args args'
  (left_head : isApp f = false) (right_head : isApp g = false)
  (left_nonempty : args <> []) (right_nonempty : args' <> [])
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (mkApps f args)) (trans (mkApps g args')) = true) :
  template_heterogeneous_conversion Σ Γ (mkApps f args) (mkApps g args').
Proof.
  intros T U left right.
  destruct (eqb_template_term (trans (mkApps f args)) (trans (mkApps g args')))
    eqn:identical.
  - apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
    pose proof (left_prefix := template_application_spine_no_prefix left_nonempty left).
    pose proof (right_prefix := template_application_spine_no_prefix right_nonempty right).
    rw (template_trans_application_spine f args left_head left_prefix left_nonempty)
      (template_trans_application_spine g args' right_head right_prefix right_nonempty) in identical.
    destruct (template_syntactic_identical_application_components fuel _ _ _ _ identical)
      as [heads arguments].
    exact (template_syntactic_spines_sound fuel Γ f g args args'
      smaller heads arguments T U left right).
  - pose proof (checked := accepted).
    cbn [TemplateSyntacticComparison.template_syntax_equal] in checked.
    rw identical in checked.
    destruct (template_surface_step (trans (mkApps f args))) as [raw_left|] eqn:left_step.
    + destruct (template_surface_step_sound wfΣ hInj left left_step)
        as [v [erased converted]].
      rw -erased in checked.
      destruct (smaller Γ v (mkApps g args') checked T U
        (cumul_typing wfΣ _ Conv _ _ _ converted).2 right) as [rest].
      apply sq. eapply cumul_Trans.
      * exact (typing_closed_context (wfΣ := wfΣ) left).
      * exact converted.
      * exact rest.
    + destruct (template_surface_step (trans (mkApps g args'))) as [raw_right|] eqn:right_step.
      * destruct (template_surface_step_sound wfΣ hInj right right_step)
          as [v [erased converted]].
        rw -erased in checked.
        destruct (smaller Γ (mkApps f args) v checked T U left
          (cumul_typing wfΣ _ Conv _ _ _ converted).2) as [rest].
        pose proof (back := conversion_retype wfΣ
          (cumul_Sym typing Σ Γ Conv _ _ _ converted)
          (cumul_typing wfΣ _ Conv _ _ _ rest).2).
        apply sq. eapply cumul_Trans.
        -- exact (typing_closed_context (wfΣ := wfΣ) left).
        -- exact rest.
        -- exact back.
      * exact (template_syntactic_stopped_application_sound fuel Γ f g args args'
          left_head right_head left_nonempty right_nonempty left_step right_step
          smaller accepted T U left right).
Qed.
End SpineCongruence.

Section GlobalCongruence.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

(** Each argument is compared at the type obtained from the left telescope.
    The right-hand typing supplies an independent type for the recursive
    premise; its original dependent telescope need not be identical. *)
Lemma template_heterogeneous_telescope {Γ args args' tel}
  (walk : ctx_inst (typing Σ) Γ args tel)
  (right_arguments : All (fun b => ∑ B, typing Σ Γ b B) args')
  (pairs : All2 (template_heterogeneous_conversion Σ Γ) args args') :
  ∥ cumul_ctx_inst (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A)
    Γ args args' tel ∥.
Proof.
  induction walk as [|na sd t a args tel typed walk ih|na sd b t args tel walk ih]
    in args', right_arguments, pairs |- *.
  - depelim pairs. apply sq. constructor.
  - depelim pairs. depelim right_arguments.
    match goal with witness : ∑ B, typing Σ Γ _ B |- _ =>
      destruct witness as [B right] end.
    destruct (t0 _ _ typed right) as [converted].
    destruct (ih _ right_arguments pairs) as [tail].
    apply sq. econstructor; eassumption.
  - destruct (ih _ right_arguments pairs) as [tail].
    apply sq. now constructor.
Qed.

Theorem template_inductive_heterogeneous_conversion {Γ ind inst args args'}
  (pairs : All2 (template_heterogeneous_conversion Σ Γ) args args') :
  template_heterogeneous_conversion Σ Γ
    (tInd ind inst args) (tInd ind inst args').
Proof.
  intros A B left right.
  pose proof (right_arguments := template_origin_prefix_typed wfΣ right).
  destruct (inversion_tInd (wfΣ := wfΣ) left)
    as [md [id [local [declared [instance walk]]]]].
  destruct (template_heterogeneous_telescope walk right_arguments pairs) as [arguments].
  assert (converted : cumulSpec0 typing Σ Γ Conv
    (tInd ind inst args) (tInd ind inst args') (tSort (subst_instance inst id.(ind_sort)))).
  { eapply cumul_Ind; try eassumption.
    apply cmp_universe_instance_refl. intro z. reflexivity. }
  apply sq. exact (conversion_retype wfΣ converted left).
Qed.

Theorem template_constructor_heterogeneous_conversion {Γ ind k inst args args'}
  (pairs : All2 (template_heterogeneous_conversion Σ Γ) args args') :
  template_heterogeneous_conversion Σ Γ
    (tConstruct ind k inst args) (tConstruct ind k inst args').
Proof.
  intros A B left right.
  pose proof (right_arguments := template_origin_prefix_typed wfΣ right).
  destruct (inversion_tConstruct (wfΣ := wfΣ) left)
    as [md [id [cd [local [declared [instance walk]]]]]].
  destruct (template_heterogeneous_telescope walk right_arguments pairs) as [arguments].
  assert (converted : cumulSpec0 typing Σ Γ Conv
    (tConstruct ind k inst args) (tConstruct ind k inst args')
    (cstr_node_type ind md cd inst args)).
  { eapply cumul_Construct; try eassumption.
    apply cmp_universe_instance_refl. intro z. reflexivity. }
  apply sq. exact (conversion_retype wfΣ converted left).
Qed.
End GlobalCongruence.

(** Only bare symbols are used here. Their saturation arguments are handled
    separately and are the only recursive comparisons on these heads. *)
Definition template_global_head (h : Ast.term) : bool :=
  match h with
  | Ast.tInd _ _ | Ast.tConstruct _ _ _ => true
  | _ => false
  end.

Lemma template_global_syntax_equal fuel h g
  (left_global : template_global_head h = true)
  (right_global : template_global_head g = true)
  (accepted : TemplateSyntacticComparison.template_syntax_equal fuel h g = true) :
  h = g.
Proof.
  destruct h; cbn [template_global_head] in left_global; try discriminate.
  all: destruct g; cbn [template_global_head] in right_global; try discriminate.
  all: destruct fuel; cbn [TemplateSyntacticComparison.template_syntax_equal] in accepted;
    destruct (eqb_template_term _ _) eqn:identical; try discriminate.
  all: try solve [now apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical].
  all: cbn [template_surface_step] in accepted; try discriminate.
  all: repeat rw andb_true_iff in accepted;
    repeat match goal with h : _ /\ _ |- _ => destruct h end;
    repeat match goal with h : eqb _ _ = true |- _ => apply ReflectEq.eqb_eq in h end;
    congruence.
Qed.

Lemma template_global_mkApps h a args
  (global : template_global_head h = true) :
  Ast.mkApps h (a :: args) = Ast.tApp h (a :: args).
Proof. destruct h; try discriminate global; reflexivity. Qed.

Lemma template_global_spine_stopped h args
  (global : template_global_head h = true) :
  template_surface_step (Ast.mkApps h args) = None.
Proof. destruct h; try discriminate global; destruct args; reflexivity. Qed.

Lemma template_global_spine_mismatch fuel h g a args
  (left_global : template_global_head h = true)
  (right_global : template_global_head g = true) :
  TemplateSyntacticComparison.template_syntax_equal fuel h (Ast.tApp g (a :: args)) = false /\
  TemplateSyntacticComparison.template_syntax_equal fuel (Ast.tApp h (a :: args)) g = false.
Proof.
  destruct h; try discriminate left_global.
  all: destruct g; try discriminate right_global.
  all: destruct fuel; split; reflexivity.
Qed.

Lemma template_syntactic_global_components fuel h g args args'
  (left_global : template_global_head h = true)
  (right_global : template_global_head g = true)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (Ast.mkApps h args) (Ast.mkApps g args') = true) :
  h = g /\ forallb2 (TemplateSyntacticComparison.template_syntax_equal fuel) args args' = true.
Proof.
  destruct args as [|a args], args' as [|b args'].
  - split; [exact (template_global_syntax_equal _ _ _ left_global right_global accepted)|reflexivity].
  - rw (template_global_mkApps g b args' right_global) in accepted.
    cbn [Ast.mkApps] in accepted.
    rw (proj1 (template_global_spine_mismatch _ _ _ _ _ left_global right_global)) in accepted.
    discriminate.
  - rw (template_global_mkApps h a args left_global) in accepted.
    cbn [Ast.mkApps] in accepted.
    rw (proj2 (template_global_spine_mismatch _ _ _ _ _ left_global right_global)) in accepted.
    discriminate.
  - pose proof (left_stopped := template_global_spine_stopped h (a :: args) left_global).
    pose proof (right_stopped := template_global_spine_stopped g (b :: args') right_global).
    rw (template_global_mkApps h a args left_global) in left_stopped.
    rw (template_global_mkApps g b args' right_global) in right_stopped.
    rw (template_global_mkApps h a args left_global)
      (template_global_mkApps g b args' right_global) in accepted.
    destruct (template_syntactic_application_components _ _ _ _ _
      left_stopped right_stopped accepted) as [heads arguments].
    split; [exact (template_global_syntax_equal _ _ _ left_global right_global heads)|exact arguments].
Qed.

Section GlobalSyntax.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ).

Lemma template_syntactic_arguments_sound fuel Γ args args'
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : forallb2 (TemplateSyntacticComparison.template_syntax_equal fuel)
    (map trans args) (map trans args') = true) :
  All2 (template_heterogeneous_conversion Σ Γ) args args'.
Proof.
  induction args as [|a args ih] in args', accepted |- *;
    destruct args' as [|b args']; cbn in accepted; try discriminate; [constructor|].
  apply andb_true_iff in accepted as [head tail].
  constructor; [exact (smaller Γ a b head)|exact (ih _ tail)].
Qed.

Theorem template_syntactic_inductive_sound fuel Γ ind ind' inst inst' args args'
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (tInd ind inst args)) (trans (tInd ind' inst' args')) = true) :
  template_heterogeneous_conversion Σ Γ (tInd ind inst args) (tInd ind' inst' args').
Proof.
  destruct (template_syntactic_global_components fuel (Ast.tInd ind inst) (Ast.tInd ind' inst')
    (map trans args) (map trans args') eq_refl eq_refl accepted)
    as [heads arguments].
  injection heads as <- <-.
  apply (template_inductive_heterogeneous_conversion wfΣ).
  exact (template_syntactic_arguments_sound fuel Γ args args' smaller arguments).
Qed.

Theorem template_syntactic_constructor_sound fuel Γ ind ind' k k' inst inst' args args'
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (tConstruct ind k inst args)) (trans (tConstruct ind' k' inst' args')) = true) :
  template_heterogeneous_conversion Σ Γ
    (tConstruct ind k inst args) (tConstruct ind' k' inst' args').
Proof.
  destruct (template_syntactic_global_components fuel (Ast.tConstruct ind k inst) (Ast.tConstruct ind' k' inst')
    (map trans args) (map trans args') eq_refl eq_refl accepted)
    as [heads arguments].
  injection heads as <- <- <-.
  apply (template_constructor_heterogeneous_conversion wfΣ).
  exact (template_syntactic_arguments_sound fuel Γ args args' smaller arguments).
Qed.
End GlobalSyntax.
