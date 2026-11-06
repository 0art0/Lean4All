(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes.
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
From MetaRocq.TemplatePCUIC Require PCUICToTemplateOccurrence PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion PartialFixpoint PCUICNestedPositivitySpec TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateConversionSimulations PCUICCertifiedComparisonOrder.
From Partial Require Util Partial PFix.
From Stdlib Require ssreflect ssrbool Lia Wf_nat.
From Equations Require Equations.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityReduction PCUICAnnotatedProjection PCUICAnnotatedSpine PCUICCases PCUICEquality PCUICInduction PCUICAnnotatedTypingBoundary PCUICGlobalEnv PCUICSize PCUICWfUniverses PCUICAlphaAdmissible PCUICBranchInstantiation PCUICPrimitiveFree PCUICTelescopeWf PCUICWeakeningEnvTyp.
From MetaRocq.PCUIC.Typing Require PCUICClosedTyp.
From MetaRocq.PCUIC.Conversion Require PCUICNormalInjectivity PCUICComputationalNormalSound PCUICConstructorObserver PCUICNormalCertificate PCUICNormalComparisonInduction.

(** * TemplateDirectPositivity *)
(** Positivity runs on checked Template types. The structural one-step
    reducer deliberately omits local delta and irrelevant iota. Iteration
    and telescope descent are recorded in a partial fixed point. The typed
    reduction and product-descent ranks justify the total API in
    TemplateDirectPositivity; source witnesses remain in proofs. *)
Import utils.
Import config BasicAst Universes.
Import PCUICToTemplateOccurrence.
Import TemplateConversion PartialFixpoint.
Import Util Partial PFix.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Local Notation "'let*' x ':=' p 'in' q" :=
  (match p with Some x => q | None => None end)
  (at level 10, x pattern, p at level 100, q at level 200).

(** Only the selected argument is visited, even after extraction. *)
Fixpoint direct_positivity_select {X Y} (visit : X -> Y) (args : list X) n : option Y :=
  match args, n with
  | [], _ => None
  | arg :: _, 0 => Some (visit arg)
  | _ :: args, S n => direct_positivity_select visit args n
  end.

Definition direct_positivity_fix ds idx args (argument : nat -> option (option Ast.term)) :=
  match template_fix_relevance ds idx, template_unfold false ds idx with
  | Some Relevant, Some (narg, body) =>
      let* a := nth_error args narg in
      match fst (AstUtils.decompose_app a) with
      | Ast.tConstruct _ _ _ => Some (Ast.mkApps body args)
      | _ => let* answer := argument narg in
             let* a' := answer in
             Some (Ast.mkApps (Ast.tFix ds idx)
               (firstn narg args ++ a' :: skipn (S narg) args))
      end
  | _, _ => None
  end.

Definition direct_positivity_iota declarations ci (p : Ast.predicate Ast.term) args brs k :=
  let* (md, id) := template_inductive declarations ci.(ci_ind) in
  let* cd := nth_error id.(Ast.Env.ind_ctors) k in
  let* br := nth_error brs k in
  let* fields := template_fields_context ci.(ci_ind) p.(Ast.puinst) md cd
    p.(Ast.pparams) br.(Ast.bcontext) in
  let* values := template_context_values fields (skipn ci.(ci_npar) args) in
  Some (Ast.subst0 values br.(Ast.bbody)).

Fixpoint direct_positivity_reduct (declarations : Ast.Env.global_declarations)
    (t : Ast.term) : option Ast.term :=
  match t with
  | Ast.tLetIn _ b _ body => Some (Ast.subst0 [b] body)
  | Ast.tConst kn inst =>
      let* d := template_lookup declarations kn in
      match d with
      | Ast.Env.ConstantDecl cb => option_map (subst_instance inst) cb.(Ast.Env.cst_body)
      | _ => None
      end
  | Ast.tApp f args =>
      match f, args with
      | Ast.tFix ds idx, _ =>
          direct_positivity_fix ds idx args
            (direct_positivity_select (direct_positivity_reduct declarations) args)
      | Ast.tLambda _ _ body, a :: rest => Some (Ast.mkApps (Ast.subst0 [a] body) rest)
      | _, _ => option_map (fun f' => Ast.mkApps f' args) (direct_positivity_reduct declarations f)
      end
  | Ast.tCase ci p c brs =>
      let* (_, id) := template_inductive declarations ci.(ci_ind) in
      match id.(Ast.Env.ind_relevance) with
      | Relevant =>
          let '(head, args) := AstUtils.decompose_app c in
          match head with
          | Ast.tConstruct ind k _ =>
              if eqb ind ci.(ci_ind) then direct_positivity_iota declarations ci p args brs k else None
          | _ => option_map (fun c' => Ast.tCase ci p c' brs) (direct_positivity_reduct declarations c)
          end
      | Irrelevant => None
      end
  | Ast.tProj pr c =>
      let '(head, args) := AstUtils.decompose_app c in
      match head with
      | Ast.tConstruct ind k _ =>
          if eqb ind pr.(proj_ind) && Nat.eqb k 0
          then nth_error args (pr.(proj_npars) + pr.(proj_arg)) else None
      | Ast.tCoFix ds idx => option_map (fun '(_, body) => Ast.tProj pr (Ast.mkApps body args))
          (template_unfold true ds idx)
      | _ => option_map (fun c' => Ast.tProj pr c') (direct_positivity_reduct declarations c)
      end
  | _ => None
  end.

(** Both checks read a named block. The constructor check requires its own
    telescope to be manifest; only argument types undergo head reduction. *)
Inductive direct_positivity_request :=
| positive_argument_request (t : Ast.term)
| positive_constructor_request (i : nat) (t : Ast.term).
Definition direct_positivity_response (_ : direct_positivity_request) := bool.

Definition direct_positive_occurrence kn u (arities : list nat) t : bool :=
  let '(head, args) := AstUtils.decompose_app t in
  match head with
  | Ast.tInd ind inst =>
      eqb ind.(inductive_mind) kn && eqb inst u &&
      match nth_error arities ind.(inductive_ind) with
      | Some n => Nat.eqb #|args| n && forallb (template_no_ind_occ kn) args
      | None => false
      end
  | _ => false
  end.

Definition direct_positive_conclusion kn u i t : bool :=
  let '(head, args) := AstUtils.decompose_app t in
  match head with
  | Ast.tInd ind inst => eqb ind (mkInd kn i) && eqb inst u && forallb (template_no_ind_occ kn) args
  | _ => false
  end.

Definition direct_positivity_body declarations kn u arities (q : direct_positivity_request) :
    orec direct_positivity_request direct_positivity_response bool :=
  match q with
  | positive_argument_request t =>
      if template_no_ind_occ kn t then o_ret true else
      match t with
      | Ast.tProd _ A B =>
          if template_no_ind_occ kn A then o_rec (positive_argument_request B) o_ret else o_ret false
      | Ast.tLetIn _ b _ B => o_rec (positive_argument_request (Ast.subst0 [b] B)) o_ret
      | _ =>
          if direct_positive_occurrence kn u arities t then o_ret true else
          match direct_positivity_reduct declarations t with
          | Some t' => o_rec (positive_argument_request t') o_ret
          | None => o_ret false
          end
      end
  | positive_constructor_request i t =>
      match t with
      | Ast.tProd _ A B => o_rec (positive_argument_request A) (fun accepted =>
          if accepted then o_rec (positive_constructor_request i B) o_ret else o_ret false)
      | Ast.tLetIn _ b _ B => o_rec (positive_constructor_request i (Ast.subst0 [b] B)) o_ret
      | _ => o_ret (direct_positive_conclusion kn u i t)
      end
  end.

Definition direct_positivity declarations kn u arities :=
  computational_pfix (direct_positivity_body declarations kn u arities).

Lemma direct_positivity_graph_value declarations kn u arities q answer :
  graph (direct_positivity_body declarations kn u arities) q answer ->
  direct_positivity declarations kn u arities q ↦ answer.
Proof. apply (proj1 (computational_pfix_graph_iff _ _ _)). Qed.

(** * TemplateDirectPositivityReduction *)
Set Default Goal Selector "1".
(** Erasure lemmas for the direct positivity reducer. *)
Import Equations.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityReduction PCUICAnnotatedProjection PCUICAnnotatedSpine PCUICCases PCUICEquality PCUICInduction PCUICAnnotatedTypingBoundary PCUICGlobalEnv.
Import PCUICClosedTyp.
Import PCUICNormalInjectivity PCUICComputationalNormalSound.
Import PCUICToTemplate.
Import TemplateConversion PCUICNestedPositivitySpec TemplateConversionFoundations TemplateConversionEnvironmentModel.
Import ssreflect ssrbool Lia.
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

Lemma direct_positivity_fix_head_trans t :
  direct_positivity_fix_head (trans t) = fix_spine t.
Proof.
  induction t; cbn [trans]; try reflexivity.
  - rw direct_positivity_fix_head_apps fix_spine_app. exact IHt3.
  - rw direct_positivity_fix_head_apps. reflexivity.
  - rw direct_positivity_fix_head_apps. reflexivity.
  - destruct prim as [tag value]. destruct value; reflexivity.
Qed.

Lemma direct_positivity_trans_nonempty t :
  match trans t with Ast.tApp _ [] => False | _ => True end.
Proof.
  destruct t; cbn [trans]; try exact I.
  - destruct (trans t3); cbn; try exact I.
    destruct args; exact I.
  - destruct args; exact I.
  - destruct args; exact I.
  - destruct prim as [tag value]. destruct value; exact I.
Qed.

Lemma direct_positivity_step_app declarations Γ Σ na sA sB A B f f' a :
  fix_spine f = false -> positivity_step Σ Γ f f' ->
  direct_positivity_reduct declarations (trans f) = Some (trans f') ->
  direct_positivity_reduct declarations (trans (tApp na sA sB A B f a)) =
    Some (trans (tApp na sA sB A B f' a)).
Proof.
  intros nonfix step reduced. cbn [trans].
  rw direct_positivity_reduct_app; [| |now rw reduced].
  - now rw direct_positivity_fix_head_trans.
  - pose proof (direct_positivity_trans_nonempty f) as nonempty.
    destruct f; cbn [trans] in *; try exact I;
      try (exfalso; eapply lambda_no_step; exact step).
    + destruct (trans f3); cbn in *; try exact I.
      destruct args; exact I.
    + destruct args; exact I.
    + destruct args; exact I.
    + destruct prim as [tag value]. destruct value; exact I.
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
  unfold direct_positivity_fix. rw trans_fix_relevance.
  change (fix_recursive_relevance mfix idx) with
    (match nth_error mfix idx with Some d => option_map binder_relevance (telescope_binder (rarg d) (dtype d)) | None => None end) in relevant.
  rw relevant trans_unfold_fix unfolded /=.
  unfold is_constructor in constructor. rw nth_error_map in constructor.
  rw nth_error_map. destruct (nth_error args narg) as [a|] eqn:selected; [|discriminate].
  cbn [option_map] in *.
  destruct a as [na sa sb A B a]. destruct a; try discriminate constructor.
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
  unfold direct_positivity_fix. rw trans_fix_relevance.
  fold (fix_recursive_relevance mfix idx).
  rw relevant trans_unfold_fix unfolded /=.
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
  - eapply direct_positivity_step_app; [exact e|exact step|].
    exact (IHstep _ (annotated_app_head typed)).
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

(** * TemplateDirectPositivityReflection *)
Set Default Goal Selector "1".
(** A successful Template positivity step reflects a source positivity step
    when the input has already been checked. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv PCUICPositivityReduction PCUICCases PCUICEquality PCUICAnnotatedSpine PCUICAnnotatedProjection PCUICSize PCUICWfUniverses PCUICAnnotatedTypingBoundary PCUICAlphaAdmissible PCUICBranchInstantiation.
Import PCUICClosedTyp.
Import PCUICNormalInjectivity PCUICConstructorObserver PCUICComputationalNormalSound.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations TemplateConversionEnvironmentModel TemplateConversionSimulations PCUICNestedPositivitySpec.
Import ssreflect ssrbool Lia Wf_nat.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TemplateConversionTranslation TemplateConversionEnvironment
  TemplateConversionHeadReduction TemplateConversionCase TemplateConversionSimulation.

Lemma direct_positive_ordinary_head t (nonlambda : isLambda t = false) :
  match trans t with Ast.tLambda _ _ _ | Ast.tApp _ [] => False | _ => True end.
Proof.
  destruct t; cbn [trans isLambda] in *; try exact I; try discriminate.
  - destruct (trans t3); cbn; try exact I. destruct args; exact I.
  - destruct args; exact I.
  - destruct args; exact I.
  - destruct prim as [tag value]. destruct value; exact I.
Qed.

Section Reflection.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  {declarations : Ast.Env.global_declarations} (view : template_positivity_view Σ declarations).

Lemma direct_positive_iota_progress Γ ci p k u args brs T md id
  (typed : typing Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) T)
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (relevant : id.(ind_relevance) = Relevant) :
  ∑ result, positivity_step Σ Γ (tCase ci p (tConstruct ci.(ci_ind) k u args) brs) result.
Proof.
  destruct (constructor_case_branch_data (wfΣ := wfΣ) typed) as [br [branch count]].
  destruct (ComputationalSoundness.annotated_case_parts typed)
    as [ps [md' [id' [declared' [returned [scrutinee [side branches]]]]]]].
  destruct (declared_inductive_inj
    (declared_inductive_to_gen (wfΣ := wfΣ) declared)
    (declared_inductive_to_gen (wfΣ := wfΣ) declared')) as [same_md same_id]. subst md' id'.
  destruct (inversion_tConstruct_decl scrutinee) as [md' [id' [cd [constructor consistent]]]].
  destruct (declared_inductive_inj
    (declared_inductive_to_gen (wfΣ := wfΣ) declared)
    (declared_inductive_to_gen (wfΣ := wfΣ) (proj1 constructor))) as [same_md same_id]. subst md' id'.
  pose proof (positivity_typed_branch_context wfΣ _ _ _ _ _ _ _ _ _ _ _ typed declared (proj2 constructor) branch) as alpha.
  pose proof (template_case_parameters wfΣ declared side) as parameters.
  pose proof (ctx_inst_length parameters) as parameter_count.
  rw context_assumptions_rev context_assumptions_subst_instance
    -(declared_minductive_ind_npars (wfΣ := wfΣ) (proj1 declared)) in parameter_count.
  eexists. eapply pos_iota.
  - exact (declared_inductive_lookup_gen (declared_inductive_to_gen (wfΣ := wfΣ) declared)).
  - exact relevant.
  - exact (proj2 constructor).
  - exact branch.
  - rw (eq_context_upto_names_context_assumptions _ _ alpha) cstr_branch_context_assumptions in count. exact count.
  - exact parameter_count.
  - exact (closed_cstr_branch_context_npars (wfΣ := wfΣ) constructor).
  - rw (All2_length alpha). apply cstr_branch_context_length.
Qed.

Lemma direct_positive_fix_progress Γ ds idx args T raw
  (typed : typing Σ Γ (mkApps (tFix ds idx) args) T)
  (recurse : forall n a raw,
    nth_error args n = Some a -> direct_positivity_reduct declarations (trans a.(aa_arg)) = Some raw ->
    ∥ ∑ result, positivity_step Σ Γ a.(aa_arg) result ∥)
  (reduces : direct_positivity_reduct declarations (trans (mkApps (tFix ds idx) args)) = Some raw) :
  ∥ ∑ result, positivity_step Σ Γ (mkApps (tFix ds idx) args) result ∥.
Proof.
  rw trans_mkApps direct_positivity_reduct_fix /direct_positivity_fix trans_fix_relevance trans_unfold_fix in reduces.
  fold (fix_recursive_relevance ds idx) in reduces.
  destruct (fix_recursive_relevance ds idx) as [[|]|] eqn:relevance;
    destruct (unfold_fix ds idx) as [[narg body]|] eqn:unfolding; cbn [option_map fst snd] in reduces; try discriminate.
  rw nth_error_map in reduces.
  destruct (nth_error args narg) as [a|] eqn:selected; cbn [option_map fst snd] in reduces; try discriminate.
  destruct (AstUtils.decompose_app (trans a.(aa_arg))) as [head arguments] eqn:decomposed.
  destruct head; try (cbn [fst] in reduces).
  all: try match type of reduces with
  | context [direct_positivity_select _ _ _] =>
    rw direct_positivity_select_nth nth_error_map selected /= in reduces;
    destruct (direct_positivity_reduct declarations (trans a.(aa_arg))) as [a'|] eqn:step;
      [|discriminate];
    destruct (recurse _ _ _ selected step) as [[result reduction]];
    destruct (nth_error_split_at args narg a selected) as [shape length];
    apply sq; rw {1}shape; eexists; eapply pos_fix_arg; eassumption
  end.
  destruct (positivity_spine_argument _ _ _ _ _ _ typed selected) as [argument sorted].
  destruct (template_trans_constructor_inv wfΣ hInj argument decomposed) as [source [shape erased]].
  apply sq. eexists. eapply pos_fix; [exact relevance|exact unfolding|].
  unfold is_constructor. rw nth_error_map selected. cbn [option_map].
  change (isConstruct_app a.(aa_arg) = true). rw shape. reflexivity.
Qed.

Lemma direct_positive_progress t : forall Γ T raw,
  typing Σ Γ t T -> direct_positivity_reduct declarations (trans t) = Some raw ->
  ∥ ∑ result, positivity_step Σ Γ t result ∥.
Proof.
  induction t as [t ih] using (well_founded_induction (well_founded_ltof term size)).
  intros Γ T raw typed reduces.
  destruct (fix_spine t) eqn:fixhead.
  - unfold fix_spine in fixhead.
    destruct (decompose_app t) as [head args] eqn:spine.
    destruct head; try discriminate fixhead.
    pose proof (decompose_app_inv spine) as shape. subst t.
    eapply direct_positive_fix_progress; [exact typed| |exact reduces].
    intros n a answer selected step.
    eapply ih; [| |exact step].
    + unfold ltof. rw size_mkApps.
      pose proof (nth_error_size (annot_size size) selected). unfold annot_size in *. lia.
    + exact (positivity_spine_argument _ _ _ _ _ _ typed selected).1.
  - destruct t as [n|name|e args|s|na sa sb A B|na sa sb A B b|na sb b A body B|
      na sa sb A B f a|kn inst|ind inst args|ind k inst args|ci p c brs|
      pr inst pars s c|ds idx|ds idx|prim].
    all: try (cbn [trans direct_positivity_reduct] in reduces; discriminate).
    + apply sq. eexists. apply pos_zeta.
    + rw fix_spine_app in fixhead.
      destruct (isLambda f) eqn:lambda.
      * destruct f; try discriminate lambda. apply sq. eexists. apply pos_beta.
      * cbn [trans] in reduces.
        rw (direct_positivity_reduct_app declarations (trans f) [trans a]
          ltac:(now rw direct_positivity_fix_head_trans) (direct_positive_ordinary_head f lambda)) in reduces.
        destruct (direct_positivity_reduct declarations (trans f)) as [f'|] eqn:step; [|discriminate].
        destruct (ih f ltac:(unfold ltof; cbn; lia) Γ _ _ (annotated_app_head typed) step)
          as [[result reduction]].
        apply sq. eexists. now apply pos_step_app.
    + destruct (inversion_tConst typed) as [cb [local [declared consistent]]].
      pose proof (template_positivity_constant Σ declarations view kn cb declared) as lookup.
      cbn [trans direct_positivity_reduct] in reduces. rw lookup in reduces.
      change (option_map (subst_instance inst) (option_map trans cb.(cst_body)) = Some raw) in reduces.
      destruct cb.(cst_body) as [body|] eqn:defined; [|discriminate].
      apply sq. eexists. eapply pos_delta.
      * exact (declared_constant_to_gen (wfΣ := wfΣ) declared).
      * exact defined.
      * exact (declared_constant_closed_body _ _ _ _ wfΣ declared defined).
    + destruct args; discriminate reduces.
    + destruct args; discriminate reduces.
    + destruct (ComputationalSoundness.annotated_case_parts typed)
        as [ps [md [id [declared [returned [scrutinee [side branches]]]]]]].
      destruct (template_positivity_eliminable Σ declarations view _ _ _ declared
        (template_typed_case_eliminable wfΣ _ _ _ _ _ _ _ _ typed declared))
        as [rawmd [rawid [[block body] lookup]]].
      cbn [trans direct_positivity_reduct] in reduces. rw lookup in reduces.
      rw (template_translated_relevance _ _ _ _ _ _ body) in reduces.
      destruct id.(ind_relevance) eqn:relevance; [|discriminate].
      destruct (AstUtils.decompose_app (trans c)) as [head args] eqn:spine.
      destruct head.
      all: try (destruct (direct_positivity_reduct declarations (trans c)) as [c'|] eqn:step;
        [|discriminate];
        destruct (ih c ltac:(unfold ltof; cbn; lia) Γ _ _ scrutinee step) as [[result reduction]];
        apply sq; eexists; eapply pos_step_case;
        [exact (declared_inductive_lookup_gen (declared_inductive_to_gen (wfΣ := wfΣ) declared))
        |exact relevance|exact reduction]).
      destruct (eqb_spec ind ci.(ci_ind)); [subst ind|discriminate].
      destruct (template_trans_constructor_inv wfΣ hInj scrutinee spine) as [source [shape erased]].
      subst c. apply sq. exact (direct_positive_iota_progress _ _ _ _ _ _ _ _ _ _ typed declared relevance).
    + destruct (annotated_projection_inversion typed) as [md [id [cd [pd [declared [consistent [scrutinee rest]]]]]]].
      cbn [trans direct_positivity_reduct] in reduces.
      destruct (AstUtils.decompose_app (trans c)) as [head args] eqn:spine.
      destruct head.
      all: try (destruct (direct_positivity_reduct declarations (trans c)) as [c'|] eqn:step;
        [|discriminate];
        destruct (ih c ltac:(unfold ltof; cbn; lia) Γ _ _ scrutinee step) as [[result reduction]];
        apply sq; eexists; exact (pos_step_proj Σ Γ _ _ _ _ _ _ reduction)).
      * destruct (eqb_spec ind pr.(proj_ind)); [subst ind|discriminate].
        destruct idx; [|discriminate].
        destruct (template_trans_constructor_inv wfΣ hInj scrutinee spine) as [source [shape erased]].
        subst c. cbn in reduces. rw -erased nth_error_map in reduces.
        destruct (nth_error source (pr.(proj_npars) + pr.(proj_arg))) as [a|] eqn:selected; [|discriminate].
        apply sq. eexists. exact (pos_proj Σ Γ _ _ _ _ _ _ _ selected).
      * destruct (template_trans_cofix_spine_inv _ _ _ _ spine) as [source [arguments [[shape definitions] erased]]].
        subst c. rw -definitions trans_unfold_cofix in reduces.
        destruct (unfold_cofix source idx) as [[narg body]|] eqn:unfolding; [|discriminate].
        apply sq. eexists. exact (pos_cofix_proj Σ Γ _ _ _ _ _ _ _ _ _ unfolding).
    + destruct prim as [tag value]. destruct value; discriminate reduces.
Qed.

Theorem direct_positivity_reduct_sound Γ t T raw
  (typed : typing Σ Γ t T)
  (reduces : direct_positivity_reduct declarations (trans t) = Some raw) :
  ∥ ∑ result, positivity_step Σ Γ t result * (trans result = raw) ∥.
Proof.
  destruct (direct_positive_progress t Γ T raw typed reduces) as [[result step]].
  pose proof (direct_positivity_step_trans wfΣ view _ _ _ step _ typed) as simulated.
  rw reduces in simulated. injection simulated as same.
  apply sq. exists result. split; [exact step|symmetry; exact same].
Qed.
End Reflection.

(** * TemplateDirectPositivityTotal *)
Set Default Goal Selector "1".
(** Positivity is total on checked types. The normalization certificate and
    its rank occur only in the proof of the partial function's domain. *)
Import PCUICPrimitiveFree.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityReduction.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
Import PCUICToTemplate PCUICToTemplateOccurrence.
Import TemplateConversionSimulations TemplateConversionFoundations TemplateConversionEnvironmentModel PCUICNestedPositivitySpec PCUICCertifiedComparisonOrder PartialFixpoint PartialFixpoint.
Import Util Partial PFix.
Import ssreflect ssrbool Lia Wf_nat.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Module C := TypingCertificates.
Import TemplateConversionTranslation TemplateConversionSimulation.

Lemma direct_positive_let_inv t na b A body : trans t = Ast.tLetIn na b A body ->
  ∑ s value ty result T,
    (t = tLetIn na s value ty result T) * (trans value = b) * (trans ty = A) * (trans result = body).
Proof.
  destruct t; cbn [trans]; try discriminate.
  - intros [= names values types bodies]. exists sB, t1, t2, t3, t4.
    repeat split; try assumption. now rw names.
  - cbn [Ast.mkApps]. destruct (trans t3); discriminate.
  - destruct args; discriminate.
  - destruct args; discriminate.
  - destruct prim as [tag value]. destruct value; discriminate.
Qed.

Definition direct_positive_request (kind : option nat) t :=
  match kind with
  | Some i => positive_constructor_request i t
  | None => positive_argument_request t
  end.

Section Total.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : C.DeepNormalizationIn Σ)
  {declarations : Ast.Env.global_declarations} (view : template_environment_view Σ declarations)
  (kn : kername) (u : Instance.t) (arities : list nat).
Let worker := direct_positivity_body declarations kn u arities.

Lemma direct_positivity_domain_rank rank : forall Γ t n s (cert : C.deep_type Σ Γ t n s),
  certified_derivation_size _ cert < rank -> forall kind,
  exists answer, graph worker (direct_positive_request kind (trans t)) answer.
Proof.
  induction rank as [rank ih] using lt_wf_ind.
  intros Γ t n s cert smaller kind.
  assert (recurse : forall Δ v nv sv (child : C.deep_type Σ Δ v nv sv),
    certified_derivation_size _ child < certified_derivation_size _ cert -> forall kind,
    exists answer, graph worker (direct_positive_request kind (trans v)) answer).
  { intros. eapply ih; [exact smaller|eassumption]. }
  assert (product : forall na rawA rawB, trans t = Ast.tProd na rawA rawB -> forall kind,
    exists answer, graph worker (direct_positive_request kind (trans t)) answer).
  { intros na rawA rawB erased mode.
    destruct (template_trans_product_inv _ _ _ _ erased) as [sa [sb [A [B [[shape left] right]]]]].
    subst t rawA rawB.
    destruct (positivity_product_children_smaller wfΣ hInj hNorm _ _ _ _ _ _ _ _ cert)
      as [nA [nB [ca [cb [lessA lessB]]]]].
    destruct (recurse _ _ _ _ cb lessB mode) as [b codomain].
    destruct mode as [i|].
    - destruct (recurse _ _ _ _ ca lessA None) as [a domain].
      destruct a.
      + exists b. unfold graph, worker. cbn [direct_positive_request direct_positivity_body trans].
        apply orec_returns_graph. eapply returns_call; [exact domain|]. eapply returns_call; [exact codomain|constructor].
      + exists false. unfold graph, worker. cbn [direct_positive_request direct_positivity_body trans].
        apply orec_returns_graph. eapply returns_call; [exact domain|constructor].
    - unfold graph, worker. cbn [direct_positive_request direct_positivity_body trans template_no_ind_occ].
      destruct (template_no_ind_occ kn (trans A)), (template_no_ind_occ kn (trans B)); cbn;
        try (eexists; constructor).
      exists b. apply orec_returns_graph. eapply returns_call; [exact codomain|constructor]. }
  assert (letin : forall na rawb rawA rawbody, trans t = Ast.tLetIn na rawb rawA rawbody -> forall kind,
    exists answer, graph worker (direct_positive_request kind (trans t)) answer).
  { intros na rawb rawA rawbody erased mode.
    destruct (direct_positive_let_inv _ _ _ _ _ erased) as [sb [value [A [body [T [[[shape values] types] bodies]]]]]].
    subst t rawb rawA rawbody.
    destruct (positivity_type_reduct_smaller wfΣ hInj hHeads hNorm _ _ _ _ _ cert
      (pos_zeta Σ Γ na sb value A body T)) as [child less].
    destruct (recurse _ _ _ _ child less mode) as [answer execution].
    destruct mode as [i|].
    - exists answer. unfold graph, worker. cbn [direct_positive_request direct_positivity_body trans].
      rw -(trans_subst body [value] 0). apply orec_returns_graph. eapply returns_call; [exact execution|constructor].
    - unfold graph, worker. cbn [direct_positive_request direct_positivity_body trans template_no_ind_occ].
      destruct (template_no_ind_occ kn (trans value) && template_no_ind_occ kn (trans A) && template_no_ind_occ kn (trans body));
        [exists true; constructor|].
      exists answer. rw -(trans_subst body [value] 0). apply orec_returns_graph. eapply returns_call; [exact execution|constructor]. }
  destruct kind as [i|].
  - destruct (trans t) eqn:erased;
      try (eexists; cbn [direct_positive_request graph worker direct_positivity_body]; constructor).
    + exact (product _ _ _ eq_refl (Some i)).
    + exact (letin _ _ _ _ eq_refl (Some i)).
  - unfold direct_positive_request, graph, worker.
    cbn [direct_positivity_body].
    destruct (template_no_ind_occ kn (trans t)) eqn:free; [exists true; constructor|].
    assert (fallback : exists answer, orec_returns worker
      (if direct_positive_occurrence kn u arities (trans t) then o_ret true else
       match direct_positivity_reduct declarations (trans t) with
       | Some next => o_rec (positive_argument_request next) o_ret
       | None => o_ret false end) answer).
    { destruct (direct_positive_occurrence kn u arities (trans t)); [exists true; constructor|].
      destruct (direct_positivity_reduct declarations (trans t)) as [next|] eqn:reduced; [|exists false; constructor].
      destruct (direct_positivity_reduct_sound wfΣ hInj view _ _ _ _ (C.deep_type_has_type _ _ _ _ _ cert) reduced)
        as [[result [step erased]]].
      destruct (positivity_type_reduct_smaller wfΣ hInj hHeads hNorm _ _ _ _ _ cert step) as [child less].
      destruct (recurse _ _ _ _ child less None) as [answer execution].
      exists answer. eapply returns_call; [now rw -erased|constructor]. }
    destruct (trans t) eqn:erased;
      try (destruct fallback as [answer execution]; exists answer; apply orec_returns_graph; exact execution).
    + destruct (product _ _ _ eq_refl None) as [answer execution].
      exists answer. unfold graph, worker in execution. cbn [direct_positive_request direct_positivity_body] in execution.
      rw free in execution. exact execution.
Qed.

Theorem direct_positivity_typed_total Γ t s kind (typed : typing Σ Γ t (tSort s)) :
  exists answer, graph worker (direct_positive_request kind (trans t)) answer.
Proof.
  destruct (comparison_type_normalization wfΣ hNorm typed) as [n cert].
  exact (direct_positivity_domain_rank (S (certified_derivation_size _ cert)) Γ t n s cert ltac:(lia) kind).
Qed.
End Total.

(** This certificate is a proposition. No source term or normalization
    certificate is inspected by the extracted positivity checker. *)
Inductive direct_positivity_certificate {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (declarations : Ast.Env.global_declarations)
    (raw : Ast.term) : Prop :=
| certify_direct_positivity {cf : checker_flags} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} :
    ∥ wf Σ ∥ -> ∥ Property1 Σ ∥ -> ∥ DeclarativeNeutralInjectivity Σ ∥ -> ∥ RetroknowledgeWellformed Σ ∥ -> ∥ C.DeepNormalizationIn Σ ∥ ->
    ∥ template_environment_view Σ declarations ∥ ->
    ∥ ∑ Γ t s, typing Σ Γ t (tSort s) * (trans t = raw) ∥ ->
    direct_positivity_certificate declarations raw.

Lemma direct_positivity_domain {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations kn u arities kind raw
  (certificate : direct_positivity_certificate declarations raw) :
  defined (direct_positivity declarations kn u arities (direct_positive_request kind raw)).
Proof.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [view] [[Γ [t [s [typed erased]]]]]].
  subst raw.
  destruct (direct_positivity_typed_total wfΣ hInj hHeads hNorm view kn u arities Γ t s kind typed)
    as [answer execution].
  exact (proj1 (direct_positivity_graph_value _ _ _ _ _ _ execution)).
Qed.

Definition check_template_direct_positivity {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations kn u arities kind raw
  (certificate : direct_positivity_certificate declarations raw) : bool :=
  value (direct_positivity declarations kn u arities (direct_positive_request kind raw))
    (direct_positivity_domain declarations kn u arities kind raw certificate).

Lemma check_template_direct_positivity_graph {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} declarations kn u arities kind raw certificate :
  graph (direct_positivity_body declarations kn u arities) (direct_positive_request kind raw)
    (check_template_direct_positivity declarations kn u arities kind raw certificate).
Proof. apply computational_pfix_graph. Qed.

(** * TemplateDirectPositivityCorrectness *)
Set Default Goal Selector "1".
(** Accepted raw positivity checks certify the kernel's positivity relation. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityReduction PCUICTelescopeWf PCUICAnnotatedTypingBoundary PCUICAnnotatedSpine.
Import PCUICClosedTyp.
Import PCUICNormalInjectivity.
Import PCUICToTemplate PCUICToTemplateOccurrence.
Import TemplateConversionSimulations TemplateConversionFoundations TemplateConversionEnvironmentModel PCUICNestedPositivitySpec PartialFixpoint.
Import Util Partial PFix.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TemplateConversionTranslation TemplateConversionSimulation.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  {declarations : Ast.Env.global_declarations} (view : template_environment_view Σ declarations)
  (kn : kername) (md : mutual_inductive_body).
Let worker := direct_positivity_body declarations kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)).

Lemma direct_positive_closed Γ t T (typed : typing Σ Γ t T) :
  template_no_ind_occ kn (trans t) = true -> no_block_occ kn Γ t.
Proof.
  intro free. unfold no_block_occ. apply/andP. split.
  - exact (subject_closed (wfΣ := wfΣ) typed).
  - now rw -no_ind_occ_trans.
Qed.

Lemma direct_positive_closed_arguments Γ args :
  forallb (template_no_ind_occ kn) (map trans args) = true ->
  forallb (closedn #|Γ|) args = true -> All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args.
Proof.
  induction args as [|a args ih]; cbn; intros free closed; [constructor|].
  move/andP: free => [free rest]. move/andP: closed => [closed others].
  constructor; [|exact (ih rest others)].
  constructor. unfold no_block_occ. rw -no_ind_occ_trans. now apply/andP.
Qed.

Lemma direct_positive_occurrence_sound Γ t T (typed : typing Σ Γ t T) :
  direct_positive_occurrence kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)) (trans t) = true ->
  positive_cstr_arg Σ kn md Γ t.
Proof.
  unfold direct_positive_occurrence.
  destruct (AstUtils.decompose_app (trans t)) as [head args] eqn:spine.
  destruct head; try discriminate.
  move/andP => [identity remaining]. move/andP: identity => [name instance].
  apply eqb_eq in name. apply eqb_eq in instance.
  rw nth_error_map in remaining.
  destruct (nth_error md.(ind_bodies) ind.(inductive_ind)) as [id|] eqn:found; [|discriminate].
  move/andP: remaining => [count free]. move/Nat.eqb_eq: count => count.
  destruct (template_trans_inductive_inv wfΣ hInj typed spine) as [source [shape erased]].
  subst t u args. rw length_map in count.
  eapply pos_arg_concl; [exact count| |now split].
  eapply direct_positive_closed_arguments; [exact free|].
  exact (subject_closed (wfΣ := wfΣ) typed).
Qed.

Lemma direct_positive_conclusion_sound i Γ t T (typed : typing Σ Γ t T) :
  direct_positive_conclusion kn (abstract_ind_instance md) i (trans t) = true ->
  positive_cstr Σ kn md i Γ t.
Proof.
  unfold direct_positive_conclusion.
  destruct (AstUtils.decompose_app (trans t)) as [head args] eqn:spine.
  destruct head; try discriminate.
  move/andP => [identity free]. move/andP: identity => [name instance].
  apply eqb_eq in name. apply eqb_eq in instance.
  destruct (template_trans_inductive_inv wfΣ hInj typed spine) as [source [shape erased]].
  subst t ind u args. apply pos_concl.
  eapply direct_positive_closed_arguments; [exact free|].
  exact (subject_closed (wfΣ := wfΣ) typed).
Qed.

Definition direct_positive_post (q : direct_positivity_request) (answer : bool) : Prop :=
  match q with
  | positive_argument_request raw => forall Γ t T, trans t = raw -> typing Σ Γ t T ->
      answer = true -> ∥ positive_cstr_arg Σ kn md Γ t ∥
  | positive_constructor_request i raw => forall Γ t T, trans t = raw -> typing Σ Γ t T ->
      answer = true -> ∥ positive_cstr Σ kn md i Γ t ∥
  end.

Lemma direct_positive_worker_sound : funind worker (fun _ => True) direct_positive_post.
Proof.
  intros q _. destruct q as [raw|i raw]; unfold worker; cbn [direct_positivity_body].
  - destruct (template_no_ind_occ kn raw) eqn:free.
    + cbn [orec_ind_step direct_positive_post]. intros Γ t T erased typed accepted.
      apply sq. apply pos_arg_closed. eapply direct_positive_closed; [exact typed|now rw erased].
    + assert (fallback : orec_ind_step (positive_argument_request raw) (fun _ => True) direct_positive_post
        (if direct_positive_occurrence kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)) raw
         then o_ret true else match direct_positivity_reduct declarations raw with
         | Some next => o_rec (positive_argument_request next) o_ret | None => o_ret false end)).
      { destruct (direct_positive_occurrence kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)) raw) eqn:occurs.
        - cbn [orec_ind_step direct_positive_post]. intros Γ t T erased typed accepted.
          apply sq. eapply direct_positive_occurrence_sound; [exact typed|now rw erased].
        - destruct (direct_positivity_reduct declarations raw) as [next|] eqn:reduces.
          + cbn [orec_ind_step]. split; [exact I|]. intros answer child.
            cbn [direct_positive_post] in *. intros Γ t T erased typed accepted.
            destruct (direct_positivity_reduct_sound wfΣ hInj view _ _ _ _ typed ltac:(now rw erased))
              as [[result [step reflected]]].
            destruct (child Γ result T reflected (positivity_step_typing wfΣ hInj hHeads _ _ _ step _ typed).1 accepted) as [positive].
            apply sq. eapply pos_arg_red; [eapply pos_red_step; [exact step|apply pos_red_refl]|exact positive].
          + cbn [orec_ind_step direct_positive_post]. intros; discriminate. }
      destruct raw; try exact fallback.
      * destruct (template_no_ind_occ kn raw1) eqn:domain.
        -- cbn [orec_ind_step]. split; [exact I|]. intros answer child.
           cbn [direct_positive_post] in *. intros Γ t T erased typed accepted.
           destruct (template_trans_product_inv _ _ _ _ erased) as [sa [sb [A [B [[shape left] right]]]]]. subst t.
           destruct (child _ B _ right (inversion_Prod_codom typed) accepted) as [positive].
           apply sq. apply pos_arg_ass; [|exact positive].
           eapply direct_positive_closed; [exact (unlift_TypUniv (annotated_prod_decl typed))|now rw left].
        -- cbn [orec_ind_step direct_positive_post]. intros; discriminate.
  - assert (conclusion : orec_ind_step (positive_constructor_request i raw) (fun _ => True) direct_positive_post
      (o_ret (direct_positive_conclusion kn (abstract_ind_instance md) i raw))).
    { cbn [orec_ind_step direct_positive_post]. intros Γ t T erased typed accepted.
      apply sq. eapply direct_positive_conclusion_sound; [exact typed|now rw erased]. }
    destruct raw; try exact conclusion.
    + cbn [orec_ind_step]. split; [exact I|]. intros domain argument.
      destruct domain; cbn [orec_ind_step].
      * split; [exact I|]. intros answer child.
        cbn [direct_positive_post] in *. intros Γ t T erased typed accepted.
        destruct (template_trans_product_inv _ _ _ _ erased) as [sa [sb [A [B [[shape left] right]]]]]. subst t.
        destruct (argument Γ A _ left (unlift_TypUniv (annotated_prod_decl typed)) eq_refl) as [positiveA].
        destruct (child _ B _ right (inversion_Prod_codom typed) accepted) as [positiveB].
        apply sq. now apply pos_ass.
      * cbn [direct_positive_post]. intros; discriminate.
    + cbn [orec_ind_step]. split; [exact I|]. intros answer child.
      cbn [direct_positive_post] in *. intros Γ t T erased typed accepted.
      destruct (direct_positive_let_inv _ _ _ _ _ erased) as [s [b [A [body [B [[[shape values] types] bodies]]]]]]. subst t.
      assert (substituted : trans (subst0 [b] body) = Ast.subst0 [raw1] raw3).
      { rw trans_subst. cbn [map]. now rw values bodies. }
      destruct (child Γ _ T substituted
        (positivity_step_typing wfΣ hInj hHeads _ _ _ (pos_zeta Σ Γ na s b A body B) _ typed).1 accepted) as [positive].
      apply sq. now apply pos_let.
Qed.

Theorem direct_positive_argument_sound Γ t T (typed : typing Σ Γ t T) :
  graph worker (positive_argument_request (trans t)) true -> ∥ positive_cstr_arg Σ kn md Γ t ∥.
Proof.
  intro execution.
  exact (funind_graph worker _ _ _ _ direct_positive_worker_sound I execution Γ t T eq_refl typed eq_refl).
Qed.

Theorem direct_positive_constructor_sound i Γ t T (typed : typing Σ Γ t T) :
  graph worker (positive_constructor_request i (trans t)) true -> ∥ positive_cstr Σ kn md i Γ t ∥.
Proof.
  intro execution.
  exact (funind_graph worker _ _ _ _ direct_positive_worker_sound I execution Γ t T eq_refl typed eq_refl).
Qed.
End Correctness.

(** * TemplateDirectPositivityCompleteness *)
Set Default Goal Selector "1".
(** Every typed kernel-positive type is accepted by the raw checker. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICPositivityReduction PCUICTelescopeWf PCUICAnnotatedSpine.
Import PCUICNormalInjectivity.
Import PCUICToTemplate PCUICToTemplateOccurrence.
Import TemplateConversionSimulations TemplateConversionFoundations TemplateConversionEnvironmentModel PCUICNestedPositivitySpec PartialFixpoint.
Import Util Partial PFix.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Import TemplateConversionTranslation TemplateConversionSimulation.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  {declarations : Ast.Env.global_declarations} (view : template_environment_view Σ declarations)
  (kn : kername) (md : mutual_inductive_body).
Let worker := direct_positivity_body declarations kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)).

Lemma direct_positive_free_arguments Γ args (free : All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args) :
  forallb (template_no_ind_occ kn) (map trans args) = true.
Proof.
  induction free as [|a args [free] rest ih]; cbn; [reflexivity|]. rw no_ind_occ_trans ih Bool.andb_true_r.
  move/andP: free => [_ free]. exact free.
Qed.

Lemma direct_positive_occurrence_complete Γ ind args id
  (count : #|args| = ind_realargs id) (free : All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args)
  (declared : mdecl_at_i kn md id ind) :
  direct_positive_occurrence kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies))
    (trans (tInd ind (abstract_ind_instance md) args)) = true.
Proof.
  cbn [trans]. unfold direct_positive_occurrence.
  rw (AstUtils.decompose_app_mkApps (Ast.tInd ind (abstract_ind_instance md)) _ eq_refl).
  destruct declared as [name found]. cbn [inductive_mind].
  rw name !eqb_refl nth_error_map found. cbn [option_map].
  rw length_map count Nat.eqb_refl. cbn. exact (direct_positive_free_arguments _ _ free).
Qed.

Lemma direct_positive_conclusion_complete i Γ args (free : All (fun occurrence_term => Box (no_block_occ kn Γ occurrence_term)) args) :
  direct_positive_conclusion kn (abstract_ind_instance md) i
    (trans (tInd (mkInd kn i) (abstract_ind_instance md) args)) = true.
Proof.
  cbn [trans]. unfold direct_positive_conclusion.
  rw (AstUtils.decompose_app_mkApps (Ast.tInd (mkInd kn i) (abstract_ind_instance md)) _ eq_refl).
  rw !eqb_refl. cbn. exact (direct_positive_free_arguments _ _ free).
Qed.

Lemma direct_positive_step_complete Γ t result (step : positivity_step Σ Γ t result) T
  (typed : typing Σ Γ t T)
  (accepted : graph worker (positive_argument_request (trans result)) true) :
  graph worker (positive_argument_request (trans t)) true.
Proof.
  unfold graph, worker. cbn [direct_positivity_body].
  destruct (template_no_ind_occ kn (trans t)); [constructor|].
  assert (fallback : orec_returns worker
    (if direct_positive_occurrence kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)) (trans t)
     then o_ret true else match direct_positivity_reduct declarations (trans t) with
     | Some next => o_rec (positive_argument_request next) o_ret | None => o_ret false end) true).
  { destruct (direct_positive_occurrence kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)) (trans t)); [constructor|].
    rw (direct_positivity_step_trans wfΣ view _ _ _ step _ typed).
    eapply returns_call; [exact accepted|constructor]. }
  destruct (trans t) eqn:erased; try (apply orec_returns_graph; exact fallback).
  destruct (template_trans_product_inv _ _ _ _ erased) as [sa [sb [A [B [[shape left] right]]]]].
  subst t. exfalso. exact (step_shape _ _ _ _ step).
Qed.

Lemma direct_positive_reduction_complete Γ t result (red : positivity_reduction Σ Γ t result) :
  forall T, typing Σ Γ t T -> graph worker (positive_argument_request (trans result)) true ->
  graph worker (positive_argument_request (trans t)) true.
Proof.
  induction red as [t|t u v reduction red ih]; intros T typed accepted; [exact accepted|].
  eapply direct_positive_step_complete; [exact reduction|exact typed|].
  exact (ih _ (positivity_step_typing wfΣ hInj hHeads _ _ _ reduction _ typed).1 accepted).
Qed.

Theorem direct_positive_argument_complete Γ t (positive : positive_cstr_arg Σ kn md Γ t) :
  forall T, typing Σ Γ t T -> graph worker (positive_argument_request (trans t)) true.
Proof.
  induction positive as
    [Γ ty free|Γ l ind idecl count free declared|Γ na s b ty ty' T positive ih|
     Γ na sa sb ty ty' free positive ih|Γ ty ty' reduction positive ih]; intros result_type typed.
  - unfold graph, worker. cbn [direct_positivity_body].
    move/andP: free => [_ absent]. rw no_ind_occ_trans absent. constructor.
  - unfold graph, worker. cbn [direct_positivity_body].
    destruct (template_no_ind_occ kn (trans (tInd ind (abstract_ind_instance md) l))); [constructor|].
    pose proof (direct_positive_occurrence_complete Γ ind l idecl count free declared) as occurs.
    cbn [trans] in occurs |- *. destruct l; cbn in occurs |- *;
      rw occurs; constructor.
  - pose proof (ih _ (positivity_step_typing wfΣ hInj hHeads _ _ _
      (pos_zeta Σ Γ na s b ty ty' T) _ typed).1) as accepted.
    unfold graph, worker. cbn [direct_positivity_body].
    destruct (template_no_ind_occ kn (trans (tLetIn na s b ty ty' T))); [constructor|].
    cbn [trans]. rw -(trans_subst ty' [b] 0).
    apply orec_returns_graph. eapply returns_call; [exact accepted|constructor].
  - pose proof (ih _ (inversion_Prod_codom typed)) as accepted.
    unfold graph, worker. cbn [direct_positivity_body trans template_no_ind_occ].
    move/andP: free => [_ absent]. rw no_ind_occ_trans absent.
    destruct (template_no_ind_occ kn (trans ty')); [constructor|].
    apply orec_returns_graph. eapply returns_call; [exact accepted|constructor].
  - eapply direct_positive_reduction_complete; [exact reduction|exact typed|].
    exact (ih _ (positivity_reduction_typing wfΣ hInj hHeads _ _ _ reduction _ typed)).
Qed.

Theorem direct_positive_constructor_complete i Γ t (positive : positive_cstr Σ kn md i Γ t) :
  forall T, typing Σ Γ t T -> graph worker (positive_constructor_request i (trans t)) true.
Proof.
  induction positive as [Γ l free|Γ na s b ty ty' T positive ih|Γ na sa sb ty ty' argument positive ih]; intros result_type typed.
  - unfold graph, worker. cbn [direct_positivity_body].
    pose proof (direct_positive_conclusion_complete i Γ l free) as conclusion.
    cbn [trans] in conclusion |- *. destruct l; cbn in conclusion |- *; rw conclusion; constructor.
  - pose proof (ih _ (positivity_step_typing wfΣ hInj hHeads _ _ _
      (pos_zeta Σ Γ na s b ty ty' T) _ typed).1) as accepted.
    unfold graph, worker. cbn [direct_positivity_body trans]. rw -(trans_subst ty' [b] 0).
    apply orec_returns_graph. eapply returns_call; [exact accepted|constructor].
  - pose proof (direct_positive_argument_complete _ _ argument _ (unlift_TypUniv (annotated_prod_decl typed))) as domain.
    pose proof (ih _ (inversion_Prod_codom typed)) as codomain.
    unfold graph, worker. cbn [direct_positivity_body trans].
    apply orec_returns_graph. eapply returns_call; [exact domain|].
    eapply returns_call; [exact codomain|constructor].
Qed.
End Completeness.

(** * TemplateDirectPositivityAPI *)
Set Default Goal Selector "1".
(** Total positivity checking, with source witnesses confined to proofs. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICPositivityReduction.
Import PCUICNormalCertificate PCUICNormalInjectivity.
Import PCUICToTemplate.
Import TemplateConversionEnvironmentModel PCUICNestedPositivitySpec PartialFixpoint.
Import Util Partial PFix.
Import ssreflect ssrbool.
Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section TypedAPI.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  {declarations : Ast.Env.global_declarations} (view : template_environment_view Σ declarations)
  (kn : kername) (md : mutual_inductive_body).

Theorem check_template_direct_positive_argument_spec Γ t T
  (typed : typing Σ Γ t T) certificate :
  check_template_direct_positivity declarations kn (abstract_ind_instance md)
    (map ind_realargs md.(ind_bodies)) None (trans t) certificate = true <->
  ∥ positive_cstr_arg Σ kn md Γ t ∥.
Proof.
  pose proof (execution := check_template_direct_positivity_graph declarations kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)) None (trans t) certificate).
  split.
  - intro accepted. rw accepted in execution.
    exact (direct_positive_argument_sound wfΣ hInj hHeads view kn md _ _ _ typed execution).
  - intros [positive].
    exact (graph_functional _ _ _ _ execution
      (direct_positive_argument_complete wfΣ hInj hHeads view kn md _ _ positive _ typed)).
Qed.

Theorem check_template_direct_positive_constructor_spec i Γ t T
  (typed : typing Σ Γ t T) certificate :
  check_template_direct_positivity declarations kn (abstract_ind_instance md)
    (map ind_realargs md.(ind_bodies)) (Some i) (trans t) certificate = true <->
  ∥ positive_cstr Σ kn md i Γ t ∥.
Proof.
  pose proof (execution := check_template_direct_positivity_graph declarations kn (abstract_ind_instance md) (map ind_realargs md.(ind_bodies)) (Some i) (trans t) certificate).
  split.
  - intro accepted. rw accepted in execution.
    exact (direct_positive_constructor_sound wfΣ hInj hHeads view kn md _ _ _ _ typed execution).
  - intros [positive].
    exact (graph_functional _ _ _ _ execution
      (direct_positive_constructor_complete wfΣ hInj hHeads view kn md _ _ _ positive _ typed)).
Qed.

(** In a staged block, typing is retained in the arities environment; the
    resulting positivity judgment uses the completed declaration prefix. *)
Corollary check_template_direct_positive_constructor_prefix (prefix : global_env_ext)
  (reflects : positivity_environment_prefix prefix Σ) i Γ t T
  (typed : typing Σ Γ t T) certificate :
  check_template_direct_positivity declarations kn (abstract_ind_instance md)
    (map ind_realargs md.(ind_bodies)) (Some i) (trans t) certificate = true ->
  ∥ positive_cstr prefix kn md i Γ t ∥.
Proof.
  intro accepted.
  destruct (proj1 (check_template_direct_positive_constructor_spec _ _ _ _ typed certificate) accepted) as [positive].
  apply sq. exact (positive_constructor_prefix wfΣ reflects hInj hHeads _ _ _ _ _ positive _ typed).
Qed.
End TypedAPI.
