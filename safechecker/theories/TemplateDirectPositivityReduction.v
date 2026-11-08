(* Distributed under the terms of the MIT license. *)
(** Erasure lemmas for the direct positivity reducer. *)
From Equations Require Import Equations.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICTyping
  PCUICPositivityReduction PCUICAnnotatedProjection PCUICAnnotatedSpine PCUICCases PCUICEquality PCUICInduction PCUICAnnotatedTypingBoundary PCUICGlobalEnv.
From MetaRocq.PCUIC.Typing Require Import PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICComputationalNormalSound.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateDirectPositivity PCUICPositivityTypedReduction
  TemplateConversionFoundations TemplateConversionEnvironmentModel PCUICPositivityReduce.
From Stdlib Require Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TemplateConversionTranslation TemplateConversionEnvironment
  TemplateConversionHeadReduction TemplateConversionCase.

(** Positivity reduction reads constants and elimination metadata, but never
    the record-eta flag. Keeping this view separate lets an original staged
    constructor be interpreted against the completed declaration table. *)
Record template_positivity_view {cf : checker_flags} (Σ : global_env_ext)
    declarations : Prop := {
  template_positivity_constant : forall kn cb, declared_constant Σ kn cb ->
    template_lookup declarations kn = Some (Ast.Env.ConstantDecl (trans_constant_body cb));
  template_positivity_eliminable : forall ind md id, declared_inductive Σ ind md id ->
    id.(ind_kelim) <> None -> template_completed_inductive_translation Σ declarations ind md id;
  template_positivity_constructor : forall ind k md id cd, declared_constructor Σ (ind,k) md id cd ->
    template_completed_inductive_translation Σ declarations ind md id
}.

Definition template_environment_positivity_view {cf : checker_flags}
    {Σ : global_env_ext} {declarations}
    (view : template_environment_view Σ declarations) : template_positivity_view Σ declarations :=
  {| template_positivity_constant := template_view_constant _ _ view;
     template_positivity_eliminable := template_view_eliminable _ _ view;
     template_positivity_constructor := template_view_constructor _ _ view |}.
#[global] Coercion template_environment_positivity_view : template_environment_view >-> template_positivity_view.

Lemma direct_positivity_select_nth {X Y} (visit : X -> Y) args n :
  direct_positivity_select visit args n = option_map visit (nth_error args n).
Proof. induction args in n |- *; destruct n; cbn; auto. Qed.

Definition direct_positivity_fix_head t :=
  match fst (AstUtils.decompose_app t) with Ast.tFix _ _ => true | _ => false end.

Lemma direct_positivity_map_apps xs ys (o : option Ast.term) :
  option_map (fun t => Ast.mkApps t (xs ++ ys)) o =
  option_map (fun t => Ast.mkApps t ys) (option_map (fun t => Ast.mkApps t xs) o).
Proof. destruct o; cbn [option_map]; [now rw AstUtils.mkApps_app|reflexivity]. Qed.

Lemma direct_positivity_reduct_app declarations f args :
  direct_positivity_fix_head f = false ->
  (match f with Ast.tLambda _ _ _ => False | Ast.tApp _ [] => False | _ => True end) ->
  direct_positivity_reduct declarations (Ast.mkApps f args) =
    option_map (fun f' => Ast.mkApps f' args) (direct_positivity_reduct declarations f).
Proof.
  intros nonfix shape. destruct args as [|a args]; [cbn [Ast.mkApps]; now destruct (direct_positivity_reduct declarations f)|].
  destruct f; cbn [Ast.mkApps direct_positivity_reduct] in *;
    try contradiction; try discriminate; try reflexivity.
  all: try (match goal with
    |- match ?o with _ => _ end = _ => destruct o as [[]|] end; reflexivity).
  destruct args0 as [|b rest]; [contradiction|].
  unfold direct_positivity_fix_head, AstUtils.decompose_app in nonfix. cbn [fst] in nonfix.
  change (direct_positivity_reduct declarations (Ast.tApp f ((b :: rest) ++ a :: args)) =
    option_map (fun f' => Ast.mkApps f' (a :: args))
      (direct_positivity_reduct declarations (Ast.tApp f (b :: rest)))).
  destruct f; try discriminate nonfix;
    cbn [direct_positivity_reduct]; try apply direct_positivity_map_apps;
    try reflexivity.
  cbn [app option_map]. now rw AstUtils.mkApps_app.
Qed.

Lemma direct_positivity_fix_head_apps f args :
  direct_positivity_fix_head (Ast.mkApps f args) = direct_positivity_fix_head f.
Proof. destruct f, args; reflexivity. Qed.

(** A spine whose head is not a lift. *)
Definition spine_unlifted (t : term) : Prop :=
  match fst (decompose_app t) with tUp _ _ _ => False | _ => True end.

Lemma spine_unlifted_app na sA sB A B f a :
  spine_unlifted (tApp na sA sB A B f a) = spine_unlifted f.
Proof.
  unfold spine_unlifted, decompose_app. cbn [decompose_app_rec].
  now rw decompose_app_rec_head.
Qed.

Lemma spine_unlifted_mkApps f args :
  isApp f = false -> match f with tUp _ _ _ => False | _ => True end ->
  spine_unlifted (mkApps f args).
Proof.
  intros napp h. unfold spine_unlifted. rw decompose_app_mkApps; [now rw napp|exact h].
Qed.

(** A lift is erased, so the readback sees a fixpoint under it: the two
    heads agree only on a spine whose head is not a lift. *)
Lemma direct_positivity_fix_head_trans t (unlifted : spine_unlifted t) :
  direct_positivity_fix_head (trans t) = fix_spine t.
Proof.
  induction t; cbn [trans]; try reflexivity.
  all: try (unfold spine_unlifted in unlifted; cbn in unlifted; contradiction).
  all: try (rw direct_positivity_fix_head_apps fix_spine_app;
    rw spine_unlifted_app in unlifted; exact (IHt3 unlifted)).
  all: try (rw direct_positivity_fix_head_apps; reflexivity).
  destruct prim as [tag value]. destruct value; reflexivity.
Qed.

(** No positivity step other than a lift drop (TO_REVIEW note 61) starts at a
    spine headed by a lift. *)
Lemma positivity_step_unlifted {Σ Γ t u} (step : positivity_step Σ Γ t u) :
  positivity_drop step = false -> spine_unlifted t.
Proof.
  induction step; cbn [positivity_drop]; intro real; try discriminate real;
    try (rw spine_unlifted_app; now apply IHstep);
    try (apply spine_unlifted_mkApps; reflexivity || exact I);
    try (unfold spine_unlifted; cbn; exact I).
Qed.

Lemma direct_positivity_mkApps_nonempty h l :
  match h with Ast.tApp _ [] => False | _ => True end ->
  match Ast.mkApps h l with Ast.tApp _ [] => False | _ => True end.
Proof.
  intros nonempty. destruct l as [|a l]; [exact nonempty|].
  destruct h; cbn; try exact I. destruct args; cbn; exact I.
Qed.

Lemma direct_positivity_trans_nonempty t :
  match trans t with Ast.tApp _ [] => False | _ => True end.
Proof.
  induction t; cbn [trans]; try exact I; try exact IHt.
  all: try (apply direct_positivity_mkApps_nonempty; first [exact I|assumption]).
  destruct prim as [tag value]; destruct value; exact I.
Qed.

Lemma direct_positivity_mkApps_nonlambda h l :
  match h with Ast.tLambda _ _ _ => False | _ => True end ->
  match Ast.mkApps h l with Ast.tLambda _ _ _ => False | _ => True end.
Proof. intros shape. destruct l; [exact shape|]. destruct h; cbn; exact I. Qed.

Lemma direct_positivity_trans_lambda t :
  match t with tLambda _ _ _ _ _ _ | tUp _ _ _ => False | _ => True end ->
  match trans t with Ast.tLambda _ _ _ => False | _ => True end.
Proof.
  intros shape. destruct t; try contradiction; cbn [trans]; try exact I.
  all: try (match goal with |- context [Ast.mkApps ?h [?a]] =>
    destruct h; cbn; exact I end).
  all: try (apply direct_positivity_mkApps_nonlambda; exact I).
  destruct prim as [tag value]; destruct value; exact I.
Qed.

Lemma direct_positivity_step_app declarations Γ Σ na sA sB A B f f' a :
  fix_spine f = false -> forall step : positivity_step Σ Γ f f', positivity_drop step = false ->
  direct_positivity_reduct declarations (trans f) = Some (trans f') ->
  direct_positivity_reduct declarations (trans (tApp na sA sB A B f a)) =
    Some (trans (tApp na sA sB A B f' a)).
Proof.
  intros nonfix step real reduced. cbn [trans].
  pose proof (unlifted := positivity_step_unlifted step real).
  rw direct_positivity_reduct_app; [| |now rw reduced].
  - now rw direct_positivity_fix_head_trans.
  - pose proof (direct_positivity_trans_nonempty f) as nonempty.
    assert (shape : match f with tLambda _ _ _ _ _ _ | tUp _ _ _ => False | _ => True end).
    { destruct f; try exact I;
        try (unfold spine_unlifted in unlifted; cbn in unlifted; contradiction).
      exfalso; eapply lambda_no_step; exact step. }
    pose proof (direct_positivity_trans_lambda f shape) as nonlambda.
    destruct (trans f); try exact I; assumption.
Qed.

Lemma direct_positivity_reduct_fix declarations ds idx args :
  direct_positivity_reduct declarations (Ast.mkApps (Ast.tFix ds idx) args) =
  direct_positivity_fix ds idx args
    (direct_positivity_select (direct_positivity_reduct declarations) args).
Proof.
  destruct args as [|a args]; [|reflexivity].
  cbn [Ast.mkApps direct_positivity_reduct]. unfold direct_positivity_fix.
  destruct (template_fix_relevance ds idx) as [[|]|], (template_unfold false ds idx) as [[n body]|];
    try reflexivity. destruct n; reflexivity.
Qed.

Section TypedErasure.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (view : template_positivity_view Σ declarations).

Lemma direct_positivity_iota_trans Γ ci p args brs md id cd br k
  (completed : template_completed_inductive_translation Σ declarations ci.(ci_ind) md id)
  (constructor : nth_error id.(ind_ctors) k = Some cd)
  (branch : nth_error brs k = Some br)
  (shape : eq_context_upto_names br.(bcontext) (cstr_branch_context ci.(ci_ind) md cd))
  (consistent : consistent_instance_ext Σ md.(ind_universes) p.(puinst))
  (parameters : ctx_inst (typing Σ) Γ p.(pparams) (List.rev (subst_instance p.(puinst) md.(ind_params))))
  (arity : #|args| = (ci.(ci_npar) + context_assumptions br.(bcontext))%nat) :
  direct_positivity_iota declarations ci (template_erased_predicate p)
    (map trans args) (map template_erased_branch brs) k =
  Some (trans (iota_red ci.(ci_npar) p args br)).
Proof.
  destruct completed as [rawmd [rawid [[block body] lookup]]].
  unfold direct_positivity_iota. rw lookup /= nth_error_map branch /=.
  rw (template_translated_inductive_constructors _ _ _ _ _ _ body) nth_error_map constructor /=.
  change (match template_fields_context ci.(ci_ind) p.(puinst) rawmd
    (trans_constructor_body ci.(ci_ind).(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
      (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd)
    (map trans p.(pparams)) (map decl_name br.(bcontext)) with
  | Some fields => match template_context_values fields (skipn ci.(ci_npar) (map trans args)) with
    | Some values => Some (Ast.subst0 values (trans br.(bbody)))
    | None => None end
  | None => None end = Some (trans (iota_red ci.(ci_npar) p args br))).
  rw (template_fields_context_branch _ _ _ _ _ _ block consistent parameters shape) -map_skipn.
  destruct (template_iota_substitution ci.(ci_npar) p br args arity) as [values [computed reduct]].
  now rw computed /= reduct.
Qed.

Lemma direct_positivity_delta Γ kn inst cb body T
  (declared : lookup_env Σ kn = Some (ConstantDecl cb))
  (hasbody : cb.(cst_body) = Some body) (typed : typing Σ Γ (tConst kn inst) T) :
  direct_positivity_reduct declarations (trans (tConst kn inst)) =
  Some (trans (subst_instance inst body)).
Proof.
  cbn [trans direct_positivity_reduct].
  rw (template_positivity_constant _ _ view _ _ (declared_constant_from_gen declared)).
  cbn [trans_constant_body Ast.Env.cst_body]. rw hasbody /= trans_subst_instance.
  reflexivity.
Qed.
End TypedErasure.

Lemma direct_positivity_reduct_nonvalue declarations t t'
  (reduced : direct_positivity_reduct declarations t = Some t') :
  match fst (AstUtils.decompose_app t) with Ast.tConstruct _ _ _ | Ast.tCoFix _ _ => False | _ => True end.
Proof.
  destruct t; cbn in *; try exact I; try discriminate.
  destruct t; cbn in *; try exact I; discriminate.
Qed.

Lemma direct_positivity_step_fix declarations mfix idx args narg fn
  (relevant : fix_recursive_relevance mfix idx = Some Relevant)
  (unfolded : unfold_fix mfix idx = Some (narg, fn))
  (constructor : is_constructor narg (map aa_arg args) = true) :
  direct_positivity_reduct declarations (trans (mkApps (tFix mfix idx) args)) =
  Some (trans (mkApps fn args)).
Proof.
  rw !trans_mkApps. cbn [trans]. rw direct_positivity_reduct_fix.
  unfold direct_positivity_fix.
  unfold fix_recursive_relevance in relevant.
  destruct (nth_error mfix idx) as [d|] eqn:declared; [|discriminate].
  destruct (telescope_binder (rarg d) (dtype d)) as [na|] eqn:binder;
    cbn [option_map] in relevant; [|discriminate].
  rw (trans_fix_relevance _ _ _ _ declared binder).
  injection relevant as ->. rw trans_unfold_fix unfolded /=.
  unfold is_constructor in constructor. rw nth_error_map in constructor.
  rw nth_error_map. destruct (nth_error args narg) as [a|] eqn:selected; [|discriminate].
  cbn [option_map] in *.
  destruct a as [na0 sa sb A B a]. destruct a; try discriminate constructor.
  cbn [aa_arg trans]. rw AstUtils.decompose_app_mkApps; reflexivity.
Qed.

Lemma direct_positivity_replace_split {X} (pre : list X) a suffix a' :
  firstn #|pre| (pre ++ a :: suffix) ++ a' :: skipn (S #|pre|) (pre ++ a :: suffix) =
  pre ++ a' :: suffix.
Proof. induction pre; cbn; [reflexivity|now rw IHpre]. Qed.

Lemma direct_positivity_step_fix_arg declarations mfix idx pre a suffix a' narg fn
  (relevant : fix_recursive_relevance mfix idx = Some Relevant)
  (unfolded : unfold_fix mfix idx = Some (narg, fn))
  (index : #|pre| = narg)
  (reduced : direct_positivity_reduct declarations (trans a.(aa_arg)) = Some (trans a')) :
  direct_positivity_reduct declarations (trans (mkApps (tFix mfix idx) (pre ++ a :: suffix))) =
  Some (trans (mkApps (tFix mfix idx)
    (pre ++ mk_app_annot a.(aa_name) a.(aa_sdom) a.(aa_scod) a.(aa_dom) a.(aa_cod) a' :: suffix))).
Proof.
  rw !trans_mkApps. cbn [trans]. rw direct_positivity_reduct_fix.
  unfold direct_positivity_fix.
  unfold fix_recursive_relevance in relevant.
  destruct (nth_error mfix idx) as [d|] eqn:declared; [|discriminate].
  destruct (telescope_binder (rarg d) (dtype d)) as [na|] eqn:binder;
    cbn [option_map] in relevant; [|discriminate].
  rw (trans_fix_relevance _ _ _ _ declared binder).
  injection relevant as ->. rw trans_unfold_fix unfolded /=.
  assert (selected : nth_error (pre ++ a :: suffix) narg = Some a).
  { rw -index (nth_error_app_ge pre (a :: suffix) #|pre| ltac:(lia)) Nat.sub_diag. reflexivity. }
  rw nth_error_map selected /=.
  pose proof (direct_positivity_reduct_nonvalue _ _ _ reduced) as nonvalue.
  destruct (AstUtils.decompose_app (trans (aa_arg a))) as [head rawargs] eqn:decomposed.
  cbn [fst] in nonvalue. destruct head; try contradiction;
    rw direct_positivity_select_nth nth_error_map selected /= reduced /=;
    f_equal.
  all: rw !map_app /= -index.
  all: replace #|pre| with #|map (fun a => trans a.(aa_arg)) pre| by apply length_map.
  all: now rw direct_positivity_replace_split.
Qed.

Section StepErasure.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : PCUICNormalCertificate.TypingCertificates.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations} (view : template_positivity_view Σ declarations).

Theorem direct_positivity_step_trans Γ t u (step : positivity_step Σ Γ t u) :
  forall T, typing Σ Γ t T -> direct_positivity_reduct declarations (trans t) = Some (trans u).
Proof.
  induction step; intros result_type typed.
  - cbn [trans direct_positivity_reduct Ast.mkApps]. now rw trans_subst.
  - cbn [trans direct_positivity_reduct]. now rw trans_subst.
  - eapply direct_positivity_delta; eassumption.
  - assert (declared : declared_inductive Σ ci.(ci_ind) mdecl idecl).
    { apply declared_inductive_from_gen. exact (lookup_inductive_declared _ _ _ _ e). }
    pose proof (positivity_typed_branch_context wfΣ _ _ _ _ _ _ _ _ _ _ _ typed declared e1 e2) as alpha.
    rw (positivity_iota_alpha _ _ _ _ _ _ _ alpha).
    pose proof (template_positivity_constructor _ _ view _ _ _ _ _ (conj declared e1)) as completed.
    destruct completed as [rmd [rid [[block body] lookup]]].
    cbn [trans direct_positivity_reduct]. rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) e0.
    rw AstUtils.decompose_app_mkApps; [reflexivity|]. rw /= eqb_refl.
    destruct (ComputationalSoundness.annotated_case_parts typed)
      as [ps [md [id [actual [returned [scrutinee [side branches]]]]]]].
    destruct (declared_inductive_inj
      (declared_inductive_to_gen (wfΣ := wfΣ) declared)
      (declared_inductive_to_gen (wfΣ := wfΣ) actual)) as [-> ->].
    eapply (direct_positivity_iota_trans (Σ := Σ) Γ ci p args brs mdecl idecl cdecl br k).
    + exists rmd, rid. repeat split; eassumption.
    + exact e1.
    + exact e2.
    + exact alpha.
    + destruct side. assumption.
    + exact (template_case_parameters wfΣ actual side).
    + rw (eq_context_upto_names_context_assumptions _ _ alpha) cstr_branch_context_assumptions. exact e3.
  - cbn [trans]. rw trans_mkApps. cbn [trans direct_positivity_reduct].
    rw AstUtils.decompose_app_mkApps; [reflexivity|].
    rw /= trans_unfold_cofix e /=. now rw trans_mkApps.
  - cbn [trans direct_positivity_reduct]. rw AstUtils.decompose_app_mkApps; [reflexivity|].
    rw /= eqb_refl /= nth_error_map e. reflexivity.
  - eapply direct_positivity_step_fix; eassumption.
  - eapply direct_positivity_step_fix_arg; try eassumption.
    assert (selected : nth_error (pre ++ a :: suffix) narg = Some a).
    { rw -e1 (nth_error_app_ge pre (a :: suffix) #|pre| ltac:(lia)) Nat.sub_diag. reflexivity. }
    destruct (positivity_spine_argument _ _ _ _ _ _ typed selected) as [argument sorted].
    exact (IHstep _ argument).
  - exfalso. exact (typed_up_product wfΣ hInj hNorm (annotated_app_head typed)).
  - exfalso. destruct (ComputationalSoundness.annotated_case_parts typed)
      as [ps [md [id [d [hp [hc rest]]]]]].
    exact (typed_up_inductive wfΣ hInj hNorm hc).
  - exfalso. destruct (annotated_projection_inversion typed)
      as [md [id [cd [pd [declared [consistent [scrutinee rest]]]]]]].
    exact (typed_up_inductive wfΣ hInj hNorm scrutinee).
  - exfalso. pose proof (positivity_step_typed_real wfΣ hInj hNorm _ _ _
      (pos_up_fix_arg Σ Γ mfix idx pre a suffix s s' x narg fn e e0 e1 e2) _ typed) as real.
    discriminate real.
  - eapply (direct_positivity_step_app declarations Γ Σ na sA sB A B f f' a e step).
    + exact (positivity_step_typed_real wfΣ hInj hNorm _ _ _ step _ (annotated_app_head typed)).
    + exact (IHstep _ (annotated_app_head typed)).
  - assert (declared : declared_inductive Σ ci.(ci_ind) mdecl idecl).
    { apply declared_inductive_from_gen. exact (lookup_inductive_declared _ _ _ _ e). }
    destruct (template_positivity_eliminable _ _ view _ _ _ declared
      (template_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ typed declared))
      as [rmd [rid [[block body] lookup]]].
    destruct (ComputationalSoundness.annotated_case_parts typed)
      as [ps [md [id [actual [returned [scrutinee [side branches]]]]]]].
    specialize (IHstep _ scrutinee).
    pose proof (direct_positivity_reduct_nonvalue _ _ _ IHstep) as nonvalue.
    cbn [trans direct_positivity_reduct]. rw lookup /= (template_translated_relevance _ _ _ _ _ _ body) e0.
    destruct (AstUtils.decompose_app (trans c)) as [head args] eqn:parts.
    cbn [fst] in nonvalue. destruct head; try contradiction; now rw IHstep.
  - destruct (annotated_projection_inversion typed)
      as [md [id [cd [pd [declared [consistent [scrutinee rest]]]]]]].
    specialize (IHstep _ scrutinee).
    pose proof (direct_positivity_reduct_nonvalue _ _ _ IHstep) as nonvalue.
    cbn [trans direct_positivity_reduct].
    destruct (AstUtils.decompose_app (trans c)) as [head args] eqn:parts.
    cbn [fst] in nonvalue. destruct head; try contradiction; now rw IHstep.
Qed.
End StepErasure.
