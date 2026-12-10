(* Distributed under the terms of the MIT license. *)
From Equations.Prop Require Import DepElim.
From Stdlib Require Import List PeanoNat Bool.
From MetaRocq.Common Require Import config BasicAst Kernames Universes UniversesDec.
From MetaRocq.Utils Require Import ReflectEq MRSquash MRProd utils.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICGuardSpecification
  PCUICGlobalEnv PCUICConversionBoundary PCUICPrimitiveFree PCUICPositivityDefault PCUICWeakeningEnvTyp
  PCUICTelescopeWf PCUICEnvUniverses PCUICTelescopeType PCUICNestedPositivity PCUICUniformParameters.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICErasureNormalDeterminism.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate PCUICToTemplateVariance.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateLNKernelConversion
  TemplateLNKernelReadback TemplateLNKernelTyping TemplateDirectCheck
  TemplateDirectDeclarationCheck TemplateDirectCheckCompleteness TemplateDirectArityCheck TemplateDirectConversionModel TemplateDirectCheckEliminations
  TemplateDirectEnvCheck TemplateDirectInductive TemplateDirectInductiveCorrectness
  TemplateStaged TemplateIndCheck TemplateConstructorReadback
  TemplateConversionLazyDeltaCorrectness TemplateConversionSimulations
  TemplateConversionEnvironmentModel TemplateConversionFoundations
  TemplateDirectKernelEnvironment TemplateDirectKernelCompleteness
  TemplateDeclarationUniformity TemplateDeclarationUniformityKernel.
From Partial Require Import Util Partial.
Import ListNotations.

Module T := TemplateLNKernelTyping.TemplateLNKernelTyping.
Module K := TemplateLNKernelReadback.
Local Open Scope type_scope.

(** Check parameter and index telescopes in the completed prefix before
    staging the signatures of the mutual block. *)
Section ContextWorker.
Context (declarations : Ast.Env.global_declarations)
  (universes : template_universe_comparison) (unfolds : TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.conversion_policy)
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool).

Local Fixpoint check_context (prefix raw : Ast.Env.context) : partial (option (list sort)) :=
  match raw with
  | [] => p_ret (Some [])
  | d :: rest =>
    TemplateLNKernelTyping.TemplateLNKernelTyping.bind_some (check_context prefix rest) (fun sorts =>
      TemplateLNKernelTyping.TemplateLNKernelTyping.bind_some (TemplateLNKernelTyping.TemplateLNKernelTyping.check_cast_declaration_with_policy declarations universes unfolds valid_sort valid_instance guard
        (K.read_context (direct_context_view declarations valid_instance rest ++ prefix))
        d.(TemplateBasicAst.decl_name).(binder_relevance)
        d.(TemplateBasicAst.decl_type) d.(TemplateBasicAst.decl_body))
        (fun s => p_ret (Some (s :: sorts))))
  end.

Local Abbreviation declaration_view :=
  (TemplateBasicAst.map_decl (direct_cast_view declarations valid_instance)).

Local Fixpoint check_open_context (prefix : K.context) (raw : Ast.Env.context) :
    partial (option (list sort * K.context)) :=
  match raw with
  | [] => p_ret (Some ([], prefix))
  | d :: rest =>
    TemplateLNKernelTyping.TemplateLNKernelTyping.bind_some (check_open_context prefix rest) (fun result =>
      let '(sorts, locals) := result in
      TemplateLNKernelTyping.TemplateLNKernelTyping.bind_some (TemplateLNKernelTyping.TemplateLNKernelTyping.check_cast_declaration_with_policy declarations universes unfolds
        valid_sort valid_instance guard locals
        d.(TemplateBasicAst.decl_name).(binder_relevance)
        d.(TemplateBasicAst.decl_type) d.(TemplateBasicAst.decl_body))
        (fun s => p_ret (Some (s :: sorts,
          TemplateBasicAst.map_decl (K.read (length locals)) (declaration_view d) :: locals))))
  end.

Local Definition check_context_cached (prefix raw : Ast.Env.context) : partial (option (list sort)) :=
  TemplateLNKernelTyping.TemplateLNKernelTyping.bind_some (check_open_context (K.read_context prefix) raw)
    (fun result => p_ret (Some (fst result))).

Local Lemma check_open_context_observation prefix raw sorts locals :
  check_open_context (K.read_context prefix) raw ↦ Some (sorts, locals) <->
  (check_context prefix raw ↦ Some sorts /\
   locals = K.read_context (direct_context_view declarations valid_instance raw ++ prefix)).
Proof.
  revert sorts locals.
  induction raw as [|d rest IH]; intros sorts locals; split.
  - intro observed.
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed. injection observed as <- <-.
    split; [apply hasdef_ret|reflexivity].
  - intros [observed ->].
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed. injection observed as <-.
    apply hasdef_ret.
  - intro observed.
    cbn [check_open_context] in observed.
    destruct (TemplateLNKernelTyping.TemplateLNKernelTyping.bind_some_observation _ _ _ observed) as [[ss opened] [checked next]].
    apply IH in checked as [checked ->].
    destruct (TemplateLNKernelTyping.TemplateLNKernelTyping.bind_some_observation _ _ _ next) as [s [head result]].
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in result. injection result as <- <-.
    split.
    + cbn [check_context]. eapply TemplateLNKernelTyping.TemplateLNKernelTyping.bind_some_accepts; [exact checked|].
      eapply TemplateLNKernelTyping.TemplateLNKernelTyping.bind_some_accepts; [exact head|apply hasdef_ret].
    + cbn [direct_context_view app K.read_context].
      now rewrite K.read_context_length.
  - intros [observed ->].
    cbn [check_context] in observed.
    destruct (TemplateLNKernelTyping.TemplateLNKernelTyping.bind_some_observation _ _ _ observed) as [ss [checked tail]].
    destruct (TemplateLNKernelTyping.TemplateLNKernelTyping.bind_some_observation _ _ _ tail) as [s [head result]].
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in result. injection result as <-.
    cbn [check_open_context].
    eapply TemplateLNKernelTyping.TemplateLNKernelTyping.bind_some_accepts; [apply IH; split; [exact checked|reflexivity]|].
    eapply TemplateLNKernelTyping.TemplateLNKernelTyping.bind_some_accepts; [exact head|].
    cbn [direct_context_view app K.read_context].
    rewrite K.read_context_length. apply hasdef_ret.
Qed.

Local Lemma check_context_cached_observation prefix raw sorts :
  check_context_cached prefix raw ↦ Some sorts <-> check_context prefix raw ↦ Some sorts.
Proof.
  unfold check_context_cached. split.
  - intro observed.
    destruct (TemplateLNKernelTyping.TemplateLNKernelTyping.bind_some_observation _ _ _ observed) as [[ss locals] [checked result]].
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in result. injection result as <-.
    exact (proj1 (proj1 (check_open_context_observation prefix raw ss locals) checked)).
  - intro observed.
    eapply TemplateLNKernelTyping.TemplateLNKernelTyping.bind_some_accepts.
    + apply check_open_context_observation. split; [exact observed|reflexivity].
    + apply hasdef_ret.
Qed.
End ContextWorker.

Section ContextSoundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (declarations : Ast.Env.global_declarations)
  (translated : trans_global_decls (PCUICEnvironment.declarations (fst Σ)) = Some declarations)
  (unfolds : TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.conversion_policy)
  (unfolds_valid : TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.policy_valid (Σ := Σ) unfolds)
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (guard_spec : direct_recursive_guard_spec (Σ := Σ) guard)
  (valid_instance_spec : forall u i,
    valid_instance u i = true <-> consistent_instance_ext Σ u i)
  (valid_sort_spec : forall s, valid_sort s = true <-> wf_sort Σ s).
Local Abbreviation universes := (template_universes Σ).

Local Lemma check_surface_context_sound Γ raw sorts :
  wf_local Σ Γ ->
  check_context declarations universes unfolds valid_sort valid_instance guard
    (trans_local Γ) raw ↦ Some sorts ->
  ∥ { Δ : context & wf_local Σ (Γ ,,, Δ) ×
      (trans_local Δ = direct_context_view declarations valid_instance raw) ×
      Forall (fun d => PCUICErasureNormalDeterminism.not_up d.(decl_type)) Δ } ∥.
Proof.
  intros formed observed. revert sorts observed.
  induction raw as [|[name rawb rawA] rest IH]; intros sorts observed.
  - apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed. injection observed as <-.
    apply sq. exists []. exact (formed, (eq_refl, Forall_nil _)).
  - cbn [check_context] in observed.
    destruct (TemplateLNKernelTyping.TemplateLNKernelTyping.bind_some_observation _ _ _ observed) as [ss [checked tail]].
    destruct (IH ss checked) as [(Δ & prefix & erased & surface)].
    destruct (TemplateLNKernelTyping.TemplateLNKernelTyping.bind_some_observation _ _ _ tail) as [s [head result]].
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in result. injection result as <-.
    rewrite <- erased in head.
    assert (combined : trans_local (Γ ,,, Δ) = trans_local Δ ++ trans_local Γ).
    { unfold trans_local, app_context. apply map_app. }
    assert (head' : TemplateLNKernelTyping.TemplateLNKernelTyping.check_cast_declaration_with_policy declarations universes unfolds valid_sort
      valid_instance guard (K.read_context (trans_local (Γ ,,, Δ)))
      (binder_relevance name) rawA rawb ↦ Some s).
    { rewrite combined. exact head. }
    destruct (TemplateLNKernelTyping.TemplateLNKernelTyping.check_declaration_with_casts_sound wfΣ hInj hHeads hNorm hComparison
      declarations translated unfolds unfolds_valid guard guard_spec valid_sort valid_instance valid_instance_spec valid_sort_spec
      (Γ ,,, Δ) (binder_relevance name) rawA rawb s prefix head')
      as [(A & body & sorted & typed & relevant & erasedA & erasedb)].
    destruct (surface_sorted wfΣ hInj hNorm sorted) as [s0 [sorted0 relevant0]].
    assert (rel : Box (s0 = s0 /\ isSortRel s0 (binder_relevance name))).
    { constructor. split; [reflexivity|]. exact (eq_trans relevant0 relevant). }
    apply sq. exists ({| decl_name := name; decl_body := body;
      decl_type := source_surface_core A; decl_sort := s0 |} :: Δ).
    split; [|split].
    + apply wf_local_of_wf_local_c. destruct body as [b|].
      * exact (localenv_c_def rel (typing_source_surface_core wfΣ hInj hNorm typed sorted)
          sorted0 (wf_local_c_of_wf_local prefix)).
      * exact (localenv_c_abs rel sorted0 (wf_local_c_of_wf_local prefix)).
    + cbn [trans_local direct_context_view map trans_decl TemplateBasicAst.map_decl].
      fold (trans_local Δ). fold (direct_context_view declarations valid_instance rest).
      rewrite erased. unfold TemplateBasicAst.map_decl, trans_decl. cbn. now rewrite template_trans_source_surface_core, erasedA, erasedb.
    + constructor; [apply source_surface_core_not_lift|exact surface].
Qed.
End ContextSoundness.

Section ContextCompleteness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion}
  {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect}
  {Σ : global_env_ext} (resources : TemplateLNKernelTyping.TemplateLNKernelTyping.inference_resources Σ).

Local Abbreviation declarations := (TemplateLNKernelTyping.TemplateLNKernelTyping.inference_declarations Σ resources).
Local Abbreviation valid_instance := (TemplateLNKernelTyping.TemplateLNKernelTyping.inference_valid_instance Σ resources).
Local Abbreviation view := (direct_context_view declarations valid_instance).
Local Abbreviation cast_view := (direct_cast_view declarations valid_instance).

Local Lemma check_translated_context_complete Γ Δ :
  wf_local Σ (Γ ,,, Δ) ->
  view (trans_local Δ) = trans_local Δ ->
  exists sorts, check_context declarations (template_universes Σ) (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.ln_only (TemplateLNKernelTyping.TemplateLNKernelTyping.inference_guard Σ resources))
    (TemplateLNKernelTyping.TemplateLNKernelTyping.inference_valid_sort Σ resources) valid_instance (TemplateLNKernelTyping.TemplateLNKernelTyping.inference_guard Σ resources)
    (trans_local Γ) (trans_local Δ) ↦ Some sorts.
Proof.
  induction Δ as [|[name body A s] Δ IH]; intros formed adapted.
  - exists []. apply hasdef_ret.
  - pose proof (formed_c := wf_local_c_of_wf_local formed).
    change (All_local_env_c (typing Σ) ((Γ ,,, Δ) ,, mkdecl name body A s)) in formed_c.
    assert (prefix : wf_local Σ (Γ ,,, Δ)).
    { exact (wf_local_app_l Σ (Γ ,,, Δ) [_] formed). }
    assert (fields : (view (trans_local Δ) = trans_local Δ) /\
      (cast_view (trans A) = trans A) /\
      (forall b, body = Some b -> cast_view (trans b) = trans b)).
    { change (TemplateBasicAst.map_decl cast_view
        (TemplateBasicAst.mkdecl name (option_map trans body) (trans A)) ::
        view (trans_local Δ) =
        TemplateBasicAst.mkdecl name (option_map trans body) (trans A) :: trans_local Δ) in adapted.
      injection adapted as rest. simpl in rest |- *.
      split; [congruence|]. split; [congruence|].
      intros b ->. cbn in *. congruence. }
    destruct fields as (tail & domain & value).
    destruct (IH prefix tail) as [sorts checked].
    assert (typed : (typing Σ (Γ ,,, Δ) A (tSort s)) *
      ((match body with Some b => typing Σ (Γ ,,, Δ) b A | None => unit end) *
      (relevance_of_sort s = binder_relevance name))).
    { destruct body; depelim formed_c;
        match goal with H : Box (_ /\ _) |- _ => destruct H as [[same relevant]] end;
        subst; repeat split; try assumption; exact tt. }
    destruct typed as [sorted [typed relevant]].
    destruct (TemplateLNKernelTyping.TemplateLNKernelTyping.check_translated_declaration_complete resources (Γ ,,, Δ) A body s
      (binder_relevance name) sorted typed relevant domain value) as [actual observed].
    exists (actual :: sorts).
    cbn [trans_local check_context].
    eapply TemplateLNKernelTyping.TemplateLNKernelTyping.bind_some_accepts; [exact checked|].
    change (TemplateLNKernelTyping.TemplateLNKernelTyping.bind_some (TemplateLNKernelTyping.TemplateLNKernelTyping.check_cast_declaration_with_policy declarations (template_universes Σ)
      (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.ln_only (TemplateLNKernelTyping.TemplateLNKernelTyping.inference_guard Σ resources)) (TemplateLNKernelTyping.TemplateLNKernelTyping.inference_valid_sort Σ resources) valid_instance (TemplateLNKernelTyping.TemplateLNKernelTyping.inference_guard Σ resources)
      (K.read_context (view (trans_local Δ) ++ trans_local Γ))
      (binder_relevance name) (trans A) (option_map trans body))
      (fun r => p_ret (Some (r :: sorts))) ↦ Some (actual :: sorts)).
    assert (combined : trans_local (Γ ,,, Δ) = view (trans_local Δ) ++ trans_local Γ).
    { rewrite tail. unfold trans_local, app_context. apply map_app. }
    rewrite <- combined.
    eapply TemplateLNKernelTyping.TemplateLNKernelTyping.bind_some_accepts; [exact observed|apply hasdef_ret].
Qed.
End ContextCompleteness.

Arguments existT {A P}.

Section ArityWorker.
Context (declarations : Ast.Env.global_declarations)
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (check_telescope : Ast.Env.context -> Ast.Env.context -> partial (option (list sort))).
Local Abbreviation view := (direct_context_view declarations valid_instance).

Local Definition check_arity_body raw_params (raw : Ast.Env.one_inductive_body) :
    partial (option template_inductive_signature) :=
  if valid_sort raw.(Ast.Env.ind_sort) &&
     ReflectEq.eqb (relevance_of_sort raw.(Ast.Env.ind_sort)) raw.(Ast.Env.ind_relevance) &&
     ReflectEq.eqb raw.(Ast.Env.ind_type)
       (template_products raw_params (template_products raw.(Ast.Env.ind_indices) (Ast.tSort raw.(Ast.Env.ind_sort))))
  then direct_bind (check_telescope (view raw_params) raw.(Ast.Env.ind_indices)) (fun _ =>
    p_ret (Some (direct_arity_signature (view raw_params) (view raw.(Ast.Env.ind_indices)) raw)))
  else p_ret None.

Local Fixpoint check_arity_bodies params (raws : list Ast.Env.one_inductive_body) :
    partial (option (list template_inductive_signature)) :=
  match raws with
  | [] => p_ret (Some [])
  | raw :: rest => direct_bind (check_arity_body params raw) (fun b =>
      direct_bind (check_arity_bodies params rest) (fun bs => p_ret (Some (b :: bs))))
  end.

Local Definition check_arities_with_universe_check (valid_universes : unit -> bool) (kn : kername)
    (raw : Ast.Env.mutual_inductive_body) : partial (option template_mutual_signature) :=
  if direct_freshb kn declarations then
    if valid_universes tt then
      if Nat.eqb (direct_context_assumptions raw.(Ast.Env.ind_params)) raw.(Ast.Env.ind_npars)
        && (Nat.leb raw.(Ast.Env.ind_npars_rec) raw.(Ast.Env.ind_npars)
          && template_variance_universes_ok raw) then
        direct_bind (check_telescope [] raw.(Ast.Env.ind_params)) (fun _ =>
          direct_bind (check_arity_bodies raw.(Ast.Env.ind_params) raw.(Ast.Env.ind_bodies)) (fun bodies =>
            p_ret (Some (direct_arity_block (view raw.(Ast.Env.ind_params)) bodies raw))))
      else p_ret None
    else p_ret None
  else p_ret None.
End ArityWorker.

Section AritySoundness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (check_telescope : Ast.Env.context -> Ast.Env.context -> partial (option (list sort)))
  (context_sound : forall Γ raw sorts, wf_local Σ Γ ->
     check_telescope (trans_local Γ) raw ↦ Some sorts ->
     ∥ { Δ : context & wf_local Σ (Γ ,,, Δ) ×
       (trans_local Δ = direct_context_view declarations valid_instance raw) ×
       Forall (fun d => not_up d.(decl_type)) Δ } ∥).
Local Abbreviation view := (direct_context_view declarations valid_instance).
Local Lemma check_arity_body_sound params raw_params raw
    (wfparams : wf_local Σ params) (params_view : trans_local params = view raw_params) :
  forall signature,
    check_arity_body declarations valid_sort valid_instance check_telescope raw_params raw ↦ Some signature ->
∥ ∑ indices,
        wf_local Σ (params ,,, indices) * wf_sort Σ raw.(Ast.Env.ind_sort) *
        isSortRel raw.(Ast.Env.ind_sort) raw.(Ast.Env.ind_relevance) *
        (trans_inductive_signature (arity_body params indices raw.(Ast.Env.ind_sort)
          raw.(Ast.Env.ind_name) raw.(Ast.Env.ind_kelim) raw.(Ast.Env.ind_relevance)) = signature) *
        Forall (fun d => not_up d.(decl_type)) indices ∥.
Proof.
  intros signature observed. unfold check_arity_body in observed.
  destruct (_ && _ && _) eqn:valid;
    [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  apply andb_true_iff in valid as [valid shape]. apply andb_true_iff in valid as [sorted relevant].
  destruct (TemplateLNKernelTyping.TemplateLNKernelTyping.bind_some_observation _ _ _ observed) as [ss [checked returned]].
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <-.
  rewrite <- params_view in checked.
  destruct (context_sound params raw.(Ast.Env.ind_indices) ss wfparams checked)
    as [[indices [wfindices [erased surface]]]].
  apply sq. exists indices. split; [split; [split; [split|]|]|exact surface].
  - exact wfindices.
  - now apply sorts.
  - now apply eqb_eq in relevant.
  - rewrite <- erased, <- params_view. symmetry. apply direct_arity_signature_trans.
Qed.
Local Lemma check_arity_bodies_sound params raw_params raws
    (wfparams : wf_local Σ params) (params_view : trans_local params = view raw_params) :
  forall signatures,
    check_arity_bodies declarations valid_sort valid_instance check_telescope raw_params raws ↦ Some signatures ->
∥ ∑ bodies,
        (map trans_inductive_signature bodies = signatures) *
        (forall kn md, md.(ind_params) = params -> forall i,
          Alli (on_ind_body (lift_typing typing) Σ kn md) i (map arities_body bodies)) *
        Forall (fun b => Forall (fun d => not_up d.(decl_type)) b.(ind_indices)) bodies ∥.
Proof.
  induction raws as [|raw rest IH]; intros signatures observed.
  - apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed. injection observed as <-.
    apply sq. exists []. split; [split; [reflexivity|]|constructor]. intros. constructor.
  - cbn [check_arity_bodies] in observed.
    destruct (TemplateLNKernelTyping.TemplateLNKernelTyping.bind_some_observation _ _ _ observed) as [signature [head next]].
    destruct (TemplateLNKernelTyping.TemplateLNKernelTyping.bind_some_observation _ _ _ next) as [tail [checked returned]].
    apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <-.
    destruct (check_arity_body_sound params raw_params raw wfparams params_view signature head)
      as [[indices [[[[wfindices sorted] relevant] erased] surface]]].
    destruct (IH tail checked) as [[bodies [[erasedBodies validBodies] surfaces]]].
    apply sq. exists (arity_body params indices raw.(Ast.Env.ind_sort)
      raw.(Ast.Env.ind_name) raw.(Ast.Env.ind_kelim) raw.(Ast.Env.ind_relevance) :: bodies).
    split; [split|constructor; [exact surface|exact surfaces]].
    + cbn [map]. now rewrite erased, erasedBodies.
    + intros kn md parameters i. constructor.
      * exact (on_ind_body_arity wfΣ parameters wfindices sorted relevant).
      * now apply validBodies.
Qed.
Local Theorem check_arities_sound kn raw
    (own_universes : raw.(Ast.Env.ind_universes) = Σ.2) :
  forall signature,
    check_arities_with_universe_check declarations valid_sort valid_instance check_telescope
      (fun _ => match on_udecl_dec Σ.1.(PCUICEnvironment.universes) raw.(Ast.Env.ind_universes) with left _ => true | right _ => false end)
      kn raw ↦ Some signature ->
∥ ∑ m,
        wf (arities_env Σ kn m) * (trans_mutual_signature m = signature) *
        (m.(ind_universes) = Σ.2) *
        (forall b, In b m.(ind_bodies) ->
          Forall (fun d => not_up d.(decl_type)) (m.(ind_params) ,,, b.(ind_indices))) ∥.
Proof.
  intros signature observed. unfold check_arities_with_universe_check in observed.
  destruct (direct_freshb kn declarations) eqn:fresh;
    [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  apply (direct_freshb_spec _ _ _ translated) in fresh.
  destruct (on_udecl_dec _ _) as [udecl|bad];
    [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  destruct (Nat.eqb _ _ && _) eqn:npars;
    [|apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in observed; discriminate].
  apply andb_true_iff in npars as [npars variance].
  apply andb_true_iff in variance as [recursive_bound variance].
  apply Nat.leb_le in recursive_bound. apply Nat.eqb_eq in npars.
  destruct (TemplateLNKernelTyping.TemplateLNKernelTyping.bind_some_observation _ _ _ observed) as [ss [checked next]].
  destruct (TemplateLNKernelTyping.TemplateLNKernelTyping.bind_some_observation _ _ _ next) as [signatures [checkedBodies returned]].
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <-.
  destruct (context_sound [] raw.(Ast.Env.ind_params) ss localenv_nil checked)
    as [[params [wfparams [erased surfaceParams]]]].
  rewrite app_context_nil_l in wfparams.
  destruct (check_arity_bodies_sound params raw.(Ast.Env.ind_params) raw.(Ast.Env.ind_bodies)
    wfparams erased signatures checkedBodies) as [[bodies [[bodiesErased bodiesValid] surfaces]]].
    apply sq. exists (arities_block raw params bodies). split; [split; [split|exact own_universes]|].
    3: { intros b inb. cbn in inb |- *. unfold app_context. apply List.Forall_app; split; [|exact surfaceParams].
      eapply Forall_forall in surfaces; [exact surfaces|exact inb]. }
    2: { rewrite <- erased, <- bodiesErased. reflexivity. }
    assert (parameters : context_assumptions params = raw.(Ast.Env.ind_npars)).
    { rewrite <- direct_context_assumptions_trans, erased, direct_context_assumptions_view. exact npars. }
    assert (same_env : (mk_global_env Σ.1.(PCUICEnvironment.universes)
      Σ.1.(PCUICEnvironment.declarations) Σ.1.(retroknowledge), raw.(Ast.Env.ind_universes)) = Σ).
    { rewrite own_universes. destruct Σ as [g u]. destruct g. reflexivity. }
    split; [exact wfΣ.1|]. constructor; [exact wfΣ.2|].
    refine {| kn_fresh := fresh; on_udecl_udecl := _; on_global_decl_d := _ |}.
    + exact udecl.
    + cbn. rewrite same_env.
      refine {| onInductives := _; onParams := _; onNpars := _; onVariance := _; onNparsRec := _ |}.
      * exact (bodiesValid kn (arities_decl (arities_block raw params bodies)) eq_refl 0).
      * exact wfparams.
      * exact parameters.
      * apply (fun h : pcuic_inductive_variance_ok _ _ = true => h).
        exact (pcuic_inductive_variance_ok_arities _ _).
      * exact recursive_bound.
      * left. apply arities_decl_idempotent.
Qed.
End AritySoundness.
From Stdlib Require Import ssreflect ssrbool.

Section ArityCompleteness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (check_telescope : Ast.Env.context -> Ast.Env.context -> partial (option (list sort)))
  (context_complete : forall Γ Δ, wf_local Σ (Γ ,,, Δ) ->
    direct_context_view declarations valid_instance (trans_local Δ) = trans_local Δ /\
    exists ss, check_telescope (trans_local Γ) (trans_local Δ) ↦ Some ss).
Local Lemma check_arity_body_complete params indices raw
    (typed : wf_local Σ (params ,,, indices))
    (sorted : wf_sort Σ raw.(Ast.Env.ind_sort))
    (relevant : isSortRel raw.(Ast.Env.ind_sort) raw.(Ast.Env.ind_relevance))
    (erased : raw.(Ast.Env.ind_indices) = trans_local indices)
    (shape : raw.(Ast.Env.ind_type) = template_products (trans_local params)
      (template_products raw.(Ast.Env.ind_indices) (Ast.tSort raw.(Ast.Env.ind_sort)))) :
  check_arity_body declarations valid_sort valid_instance check_telescope
    (trans_local params) raw ↦ Some (completed_inductive_signature raw).
Proof.
  pose proof (wfparams := (All_local_env_app_inv typed).1).
  destruct (context_complete [] params) as [paramsView paramsChecked].
  { now rw app_context_nil_l. }
  destruct (context_complete params indices typed) as [indicesView [ss indicesChecked]].
  unfold check_arity_body.
  rw (proj2 (sorts _) sorted).
  change (relevance_of_sort raw.(Ast.Env.ind_sort) = raw.(Ast.Env.ind_relevance)) in relevant.
  rw relevant eqb_refl shape eqb_refl. cbn [andb]. rw paramsView erased.
  eapply direct_bind_some; [exact indicesChecked|]. rw indicesView.
  unfold direct_arity_signature, completed_inductive_signature. rw shape erased.
  apply hasdef_ret.
Qed.

Local Lemma check_arity_body_complete_typed kn md i b raw
    (typed : on_ind_body (lift_typing typing) Σ kn md i b)
    (erased : completed_inductive_signature raw = trans_inductive_signature b) :
  check_arity_body declarations valid_sort valid_instance check_telescope
    (trans_local md.(ind_params)) raw ↦ Some (trans_inductive_signature b).
Proof.
  pose proof (f_equal signature_indices erased) as indices.
  pose proof (f_equal signature_sort erased) as sorted.
  pose proof (f_equal signature_type erased) as shape.
  pose proof (f_equal signature_relevance erased) as relevant.
  cbn in indices, sorted, shape, relevant.
  destruct (onArity typed) as [unused [s [arity rel]]].
  rw (ind_arity_eq typed) in arity.
  destruct (it_mkProd_or_LetIn_body (wfΣ := wfΣ) _ _ _ _ _ arity) as [T indexType].
  rw app_context_nil_l in indexType.
  destruct (it_mkProd_or_LetIn_body (wfΣ := wfΣ) _ _ _ _ _ indexType) as [U sortType].
  rw -erased. eapply check_arity_body_complete.
  - exact (typing_wf_local sortType).
  - rw sorted. exact (conv_boundary_Sort_wf sortType).
  - rw sorted relevant. exact (ind_relevance_compat typed).
  - exact indices.
  - rw shape (ind_arity_eq typed) indices sorted.
    rw (template_products_trans b.(ind_indices) (Sort.super b.(ind_sort)) (tSort b.(ind_sort))).
    rw (template_products_trans md.(ind_params) (it_sort_of_prod b.(ind_indices) (Sort.super b.(ind_sort))) _).
    reflexivity.
Qed.

Local Lemma check_arity_bodies_complete kn md bs raws i
    (typed : Alli (on_ind_body (lift_typing typing) Σ kn md) i bs)
    (erased : map completed_inductive_signature raws = map trans_inductive_signature bs) :
  check_arity_bodies declarations valid_sort valid_instance check_telescope
    (trans_local md.(ind_params)) raws ↦ Some (map trans_inductive_signature bs).
Proof.
  induction typed in raws, erased |- *; destruct raws as [|raw raws]; try discriminate erased.
  - apply hasdef_ret.
  - pose proof (f_equal (fun xs => List.hd (completed_inductive_signature raw) xs) erased) as head.
    pose proof (f_equal (@List.tl template_inductive_signature) erased) as tail.
    cbn [map List.hd List.tl] in head, tail. cbn [check_arity_bodies map].
    eapply direct_bind_some; [exact (check_arity_body_complete_typed _ _ _ _ _ p head)|].
    eapply direct_bind_some; [exact (IHtyped raws tail)|apply hasdef_ret].
Qed.

Local Theorem check_arities_complete kn md raw
    (typed : on_inductive (lift_typing typing) Σ kn md)
    (fresh : fresh_global kn Σ.1.(PCUICEnvironment.declarations))
    (udecl : on_udecl Σ.1.(PCUICEnvironment.universes) raw.(Ast.Env.ind_universes))
    (erased : completed_mutual_signature raw = trans_mutual_signature md) :
  check_arities_with_universe_check declarations valid_sort valid_instance check_telescope
    (fun _ => match on_udecl_dec Σ.1.(PCUICEnvironment.universes) raw.(Ast.Env.ind_universes) with left _ => true | right _ => false end)
    kn raw ↦ Some (trans_mutual_signature md).
Proof.
  pose proof (f_equal signature_params erased) as params.
  pose proof (f_equal signature_bodies erased) as bodies.
  pose proof (f_equal signature_npars erased) as npars.
  cbn in params, bodies, npars.
  destruct (context_complete [] md.(ind_params)) as [paramsView [ss checked]].
  { rw app_context_nil_l. exact (onParams typed). }
  unfold check_arities_with_universe_check.
  rw (proj2 (direct_freshb_spec _ _ _ translated) fresh).
  destruct (on_udecl_dec _ _) as [valid|invalid]; [|contradiction].
  assert (recursive_bound : Nat.leb raw.(Ast.Env.ind_npars_rec) raw.(Ast.Env.ind_npars) = true).
  { apply Nat.leb_le. pose proof (f_equal signature_npars_rec erased) as nrec.
    cbn in nrec. rw nrec npars. exact (onNparsRec typed). }
  rw recursive_bound params direct_context_assumptions_trans (onNpars typed) npars Nat.eqb_refl.
  rw (template_variance_universes_ok_spec raw md
    (f_equal signature_variance erased) (f_equal signature_universes erased)).
  pose proof (onVariance typed : pcuic_inductive_variance_ok kn md = true) as variance.
  apply andb_true_iff in variance as [-> _]. cbn.
  eapply direct_bind_some; [exact checked|].
  eapply direct_bind_some.
  - exact (check_arity_bodies_complete kn md _ _ 0 (onInductives typed) bodies).
  - rw paramsView. replace (direct_arity_block (trans_local (ind_params md))
      (map trans_inductive_signature (ind_bodies md)) raw)
      with (completed_mutual_signature raw).
    + rw erased. apply hasdef_ret.
    + unfold direct_arity_block, completed_mutual_signature. now rw params bodies.
Qed.
End ArityCompleteness.


Definition check_ln_prepared_arities declarations univs prepared retro
    valid_sort guard kn raw :=
  let valid_instance := direct_prepared_instanceb (direct_ext_levels univs raw.(Ast.Env.ind_universes)) prepared in
  let universes := template_prepared_universes prepared retro (template_summary_of declarations) in
  check_arities_with_universe_check declarations valid_sort valid_instance
    (check_context_cached declarations universes (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.ln_only guard)
      valid_sort valid_instance guard)
    (fun _ => on_full_prepared_udeclb univs raw.(Ast.Env.ind_universes) prepared)
    kn raw.

Section LNArityCompletion.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}.
Context (settings : direct_complete_settings Σ).
Context (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) =
  Some settings.(direct_complete_declarations)).
Context (signatures : settings.(direct_complete_signatures) =
  completed_direct_signatures settings.(direct_complete_declarations)).

Context (certificates : TemplateLNKernelConversion.TemplateLNKernelConversion.ln_certificates_exist (Σ := Σ)
  (declarations := settings.(direct_complete_declarations))).

Local Definition arity_inference_resources : TemplateLNKernelTyping.TemplateLNKernelTyping.inference_resources Σ := {|
  TemplateLNKernelTyping.TemplateLNKernelTyping.inference_wf := settings.(direct_complete_environment);
  TemplateLNKernelTyping.TemplateLNKernelTyping.inference_injectivity := settings.(direct_complete_injectivity);
  TemplateLNKernelTyping.TemplateLNKernelTyping.inference_normalization := settings.(direct_complete_normalization);
  TemplateLNKernelTyping.TemplateLNKernelTyping.inference_comparison := settings.(direct_complete_comparison);
  TemplateLNKernelTyping.TemplateLNKernelTyping.inference_declarations := settings.(direct_complete_declarations);
  TemplateLNKernelTyping.TemplateLNKernelTyping.inference_translation := translated;
  TemplateLNKernelTyping.TemplateLNKernelTyping.inference_ln_certificates := certificates;
  TemplateLNKernelTyping.TemplateLNKernelTyping.inference_valid_sort := settings.(direct_complete_sort);
  TemplateLNKernelTyping.TemplateLNKernelTyping.inference_valid_instance := settings.(direct_complete_instance);
  TemplateLNKernelTyping.TemplateLNKernelTyping.inference_guard := settings.(direct_complete_guard);
  TemplateLNKernelTyping.TemplateLNKernelTyping.inference_guard_sound := settings.(direct_complete_guard_sound);
  TemplateLNKernelTyping.TemplateLNKernelTyping.inference_sorts := fun u => proj2 (settings.(direct_complete_sorts) u);
  TemplateLNKernelTyping.TemplateLNKernelTyping.inference_instances := fun u i => proj2 (settings.(direct_complete_instances) u i);
  TemplateLNKernelTyping.TemplateLNKernelTyping.inference_guards := settings.(direct_complete_guard_total);
  TemplateLNKernelTyping.TemplateLNKernelTyping.inference_retro := settings.(direct_complete_retro);
  TemplateLNKernelTyping.TemplateLNKernelTyping.inference_sorts_valid := fun u => proj1 (settings.(direct_complete_sorts) u);
  TemplateLNKernelTyping.TemplateLNKernelTyping.inference_instances_valid := fun u i => proj1 (settings.(direct_complete_instances) u i)
|}.

Local Abbreviation declarations := settings.(direct_complete_declarations).
Local Abbreviation valid_instance := settings.(direct_complete_instance).
Local Abbreviation valid_sort := settings.(direct_complete_sort).
Local Abbreviation guard := settings.(direct_complete_guard).
Local Abbreviation view := (direct_context_view declarations valid_instance).
Local Abbreviation telescope := (check_context_cached declarations (template_universes Σ)
  (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.ln_only guard) valid_sort valid_instance guard).

Local Lemma translated_context_view Γ Δ :
  wf_local Σ (Γ ,,, Δ) ->
  view (trans_local Δ) = trans_local Δ.
Proof.
  induction Δ as [|[name body A s] Δ IH]; intro formed.
  - reflexivity.
  - destruct (All_local_env_tip formed) as [prefix decl].
    destruct decl as [typed [u [sorted relevance]]].
    pose proof (type_view := direct_cast_view_typed_erasure settings sorted).
    rewrite signatures in type_view.
    change (TemplateBasicAst.map_decl (direct_cast_view declarations valid_instance)
      (trans_decl (mkdecl name body A s)) :: view (trans_local Δ) =
      trans_decl (mkdecl name body A s) :: trans_local Δ).
    rewrite (IH prefix). f_equal.
    unfold TemplateBasicAst.map_decl, trans_decl. cbn. rewrite type_view.
    destruct body as [b|]; [|reflexivity].
    pose proof (body_view := direct_cast_view_typed_erasure settings typed).
    rewrite signatures in body_view. cbn. now rewrite body_view.
Qed.

Local Lemma check_ln_arity_context_complete Γ Δ :
  wf_local Σ (Γ ,,, Δ) ->
  view (trans_local Δ) = trans_local Δ /\
  exists sorts, telescope (trans_local Γ) (trans_local Δ) ↦ Some sorts.
Proof.
  intro formed. pose proof (cast_view := translated_context_view Γ Δ formed).
  split; [exact cast_view|].
  destruct (check_translated_context_complete arity_inference_resources Γ Δ formed cast_view)
    as [sorts observed].
  exists sorts. now apply check_context_cached_observation.
Qed.

Local Theorem check_ln_arities_complete kn md raw
    (typed : on_inductive (lift_typing typing) Σ kn md)
    (fresh : fresh_global kn Σ.1.(PCUICEnvironment.declarations))
    (udecl : on_udecl Σ.1.(PCUICEnvironment.universes) raw.(Ast.Env.ind_universes))
    (erased : completed_mutual_signature raw = trans_mutual_signature md) :
  check_arities_with_universe_check declarations valid_sort valid_instance telescope
    (fun _ => match on_udecl_dec Σ.1.(PCUICEnvironment.universes) raw.(Ast.Env.ind_universes) with left _ => true | right _ => false end)
    kn raw ↦ Some (trans_mutual_signature md).
Proof.
  exact (check_arities_complete settings.(direct_complete_environment) translated
    valid_sort valid_instance settings.(direct_complete_sorts) telescope
    check_ln_arity_context_complete kn md raw typed fresh udecl erased).
Qed.
End LNArityCompletion.

Section PreparedArityCorrectness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
  {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
  {retro : RetroknowledgeWellformed Σ}
  (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations}
  (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations)
  (valid_sort : sort -> bool) (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (guard_sound : direct_recursive_guard_spec (Σ := Σ) guard).

Local Abbreviation run_arities kn raw :=
  (check_ln_prepared_arities declarations Σ.1.(PCUICEnvironment.universes)
    (prepare_universes (direct_ext_constraints Σ.1.(PCUICEnvironment.universes) raw.(Ast.Env.ind_universes)))
    Σ.1.(PCUICEnvironment.retroknowledge) valid_sort guard kn raw).

Local Lemma check_ln_prepared_arities_computation kn raw
    (own : raw.(Ast.Env.ind_universes) = Σ.2) :
  run_arities kn raw =
  check_arities_with_universe_check declarations valid_sort
    (direct_instanceb (global_ext_levels Σ) Σ)
    (check_context_cached declarations (template_universes Σ) (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.ln_only guard)
      valid_sort (direct_instanceb (global_ext_levels Σ) Σ) guard)
    (fun _ => match on_udecl_dec Σ.1.(PCUICEnvironment.universes) raw.(Ast.Env.ind_universes) with left _ => true | right _ => false end)
    kn raw.
Proof.
  unfold check_ln_prepared_arities, direct_ext_constraints.
  rw on_full_prepared_udeclb_prepare own.
  try rw (TemplateConversionFoundations.TemplateConversionEnvironment.template_summary_translated _ _ translated).
  destruct (on_udecl_dec Σ.1.(PCUICEnvironment.universes) Σ.2); reflexivity.
Qed.

Theorem check_ln_prepared_arities_sound kn raw signature
    (own : raw.(Ast.Env.ind_universes) = Σ.2) :
  run_arities kn raw ↦ Some signature ->
  ∥ ∑ m, wf (arities_env Σ kn m) * (trans_mutual_signature m = signature) *
      (m.(ind_universes) = Σ.2) *
      (forall b, In b m.(ind_bodies) ->
        Forall (fun d => not_up d.(decl_type)) (m.(ind_params) ,,, b.(ind_indices))) ∥.
Proof.
  rewrite (check_ln_prepared_arities_computation kn raw own).
  refine (check_arities_sound wfΣ translated valid_sort
    (direct_instanceb (global_ext_levels Σ) Σ) sorts _ _ kn raw own signature).
  intros Γ rawctx ss formed observed.
  apply check_context_cached_observation in observed.
  exact (check_surface_context_sound wfΣ hInj hHeads hNorm hComparison declarations translated
    (TemplateLNReferenceLeaves.TemplateLNReferenceLeaves.ln_only guard) I valid_sort _ guard guard_sound (direct_instanceb_spec _ _) sorts
    Γ rawctx ss formed observed).
Qed.

Context (guard_complete : direct_recursive_guard_complete (Σ := Σ) guard).

Theorem check_ln_prepared_arities_complete
    (certificates : TemplateLNKernelConversion.TemplateLNKernelConversion.ln_certificates_exist (Σ := Σ) (declarations := declarations))
    kn md raw
    (own : raw.(Ast.Env.ind_universes) = Σ.2)
    (typed : on_inductive (lift_typing typing) Σ kn md)
    (fresh : fresh_global kn Σ.1.(PCUICEnvironment.declarations))
    (udecl : on_udecl Σ.1.(PCUICEnvironment.universes) raw.(Ast.Env.ind_universes))
    (erased : completed_mutual_signature raw = trans_mutual_signature md) :
  run_arities kn raw ↦ Some (trans_mutual_signature md).
Proof.
  pose (settings := TemplateDirectCheckCompleteness.public_direct_settings wfΣ hInj hHeads hNorm hComparison translated
    valid_sort sorts guard guard_sound guard_complete).
  rewrite (check_ln_prepared_arities_computation kn raw own).
  exact (check_ln_arities_complete settings translated eq_refl certificates kn md raw typed fresh udecl erased).
Qed.
End PreparedArityCorrectness.


Local Lemma direct_bind_observed {X Y} (input : partial (option X))
    (next : X -> partial (option Y)) result :
  direct_bind input next ↦ Some result ->
  exists x, input ↦ Some x /\ next x ↦ Some result.
Proof.
  unfold direct_bind.
  intros observed.
  destruct (TemplateLazyDeltaCorrectness.hasdef_bind_inv _ _ _ observed)
    as [[x|] [first continued]].
  - now exists x.
  - apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in continued. discriminate.
Qed.

Definition check_ln_staged_inductive (sprop : bool) (guard : direct_staged_guard)
    (env : Ast.Env.global_env_ext) kn (raw : Ast.Env.mutual_inductive_body) :
    partial (option Ast.Env.mutual_inductive_body) :=
  let declarations := env.1.(Ast.Env.declarations) in
  let univs := env.1.(Ast.Env.universes) in
  let udecl := raw.(Ast.Env.ind_universes) in
  let levels := direct_ext_levels univs udecl in
  let constraints := direct_ext_constraints univs udecl in
  let valid_sort := direct_sortb sprop levels in
  let prepared := prepare_universes constraints in
  let prefix := stage_completed declarations in
  let guarded := guard univs udecl env.1.(Ast.Env.retroknowledge) in
  direct_bind (check_ln_prepared_arities declarations univs prepared env.1.(Ast.Env.retroknowledge) valid_sort (guarded prefix) kn raw)
    (fun signature =>
      let pending := stage_arities declarations kn signature in
      direct_bind (direct_prepared_inductive_bodies pending levels env.1.(Ast.Env.retroknowledge) valid_sort (guarded pending)
        kn signature prepared 0 signature.(signature_bodies) raw.(Ast.Env.ind_bodies))
        (fun bodies =>
          (* The variance condition of [on_inductive] ([onVariance]). *)
          if template_variance_okb (direct_finished_block signature bodies)
          then p_ret (Some (direct_finished_block signature bodies)) else p_ret None)).

Theorem check_ln_staged_inductive_sound {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard
    (resources : direct_inductive_resources guard) (Σ : global_env_ext) decls
    (wfΣ : wf Σ) (translated : trans_global_decls Σ.1.(declarations) = Some decls)
    kn raw (own : raw.(Ast.Env.ind_universes) = Σ.2) {hretroW : RetroknowledgeWellformed Σ} :
  forall checked,
    check_ln_staged_inductive use_sprop guard (direct_raw_ext Σ decls) kn raw ↦ Some checked ->
    ∥ ∑ completed,
        on_inductive (lift_typing typing) Σ kn completed *
        (trans_minductive_body kn completed = Some checked) * (completed.(ind_universes) = Σ.2) *
        inductive_surface completed ∥.
Proof.
  intros accepted observation.
  destruct resources as [injectivity normalization comparison guarded].
  destruct (injectivity Σ wfΣ) as [hInj], (normalization Σ wfΣ) as [hNorm],
    (comparison Σ wfΣ) as [hComparison].
  pose proof (hHeads := comparison_neutral_injectivity hComparison).
  pose proof (prefix := staged_translation_completed _ _ translated).
  pose proof (guarded Σ _ wfΣ prefix) as guardPrefix.

  unfold check_ln_staged_inductive, direct_raw_ext, direct_prefix in observation.
  cbn in observation.
  destruct (direct_bind_observed _ _ _ observation) as [signature [arity remaining]].
  destruct (check_ln_prepared_arities_sound wfΣ hInj hHeads hNorm hComparison translated
    (direct_sortb use_sprop (global_ext_levels Σ)) (direct_sortb_spec Σ)
    (guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) (stage_completed decls))
    guardPrefix kn raw signature own ltac:(rewrite own in arity |- *; exact arity))
    as [[md [[[wfAr erased] sameUniverses] surfaceMd]]].
  subst signature.
  destruct (direct_bind_observed _ _ _ remaining) as [bodies [built returned]].
  pose proof (pending := stage_arities_translation Σ decls kn md translated).
  destruct (injectivity _ wfAr) as [hInjAr], (normalization _ wfAr) as [hNormAr],
    (comparison _ wfAr) as [hComparisonAr].
  pose proof (guarded _ _ wfAr pending) as guardPending.
  pose proof (hQuotAr := comparison_neutral_injectivity hComparisonAr).
  destruct (direct_inductive_bodies_correct Σ kn md wfΣ wfAr sameUniverses
    hInjAr hQuotAr hNormAr hComparisonAr _ pending
    (direct_sortb use_sprop (global_ext_levels (arities_env Σ kn md)))
    (direct_sortb_spec (arities_env Σ kn md)) _ guardPending 0 md.(ind_bodies)
    raw.(Ast.Env.ind_bodies) (direct_all_bodies_selected md.(ind_bodies)))
    as [result [checked valid]].

  assert (observed : result = Some bodies).
  { eapply direct_hasdef_unique; [exact checked|].
    rewrite own in built. exact built. }
  subst result.
  destruct (template_variance_okb (direct_finished_block (trans_mutual_signature md) bodies))
    eqn:variance.
  2: { apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. discriminate. }
  apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned. injection returned as <-.
  destruct valid as [[completed [[[[same formed] erased] readback] positive]]].
  pose proof (finished := direct_finished_block_erasure kn md completed bodies same erased).
  apply sq. exists (direct_source_finished_block md completed). split; [split; [split|]|].
  - refine (direct_finished_block_correct Σ kn md completed same
      (direct_arities_formation Σ kn md sameUniverses wfAr) formed _
      (direct_finished_block_positivity Σ kn md completed same positive)).
    now rw -(template_variance_okb_trans _ _ _ finished).
  - exact finished.
  - exact sameUniverses.
  - exact (direct_finished_block_surface Σ kn md completed wfAr hNormAr hInjAr surfaceMd same formed).
Qed.


Theorem check_ln_staged_inductive_complete {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} guard
    (resources : direct_inductive_resources guard) (guards_complete : direct_inductive_guard_complete guard)
    (Σ : global_env_ext) decls (wfΣ : wf Σ) {hretroW : RetroknowledgeWellformed Σ}
    (translated : trans_global_decls Σ.1.(declarations) = Some decls)
    (certificates : TemplateLNKernelConversion.TemplateLNKernelConversion.ln_certificates_exist (Σ := Σ) (declarations := decls))
    kn md raw (own : md.(ind_universes) = Σ.2)
    (fresh : fresh_global kn Σ.1.(declarations)) (universesValid : on_udecl Σ.1.(universes) md.(ind_universes))
    (valid : on_inductive (lift_typing typing) Σ kn md)
    (ordinary : direct_ordinary_positivity Σ kn md)
    (erased : trans_minductive_body kn md = Some raw) :
  check_ln_staged_inductive use_sprop guard (direct_raw_ext Σ decls) kn raw ↦ Some raw.
Proof.
  assert (wfAr : wf (arities_env Σ kn md)).
  { destruct Σ as [[univs source retro] udecl]. cbn in *. subst udecl.
    exact (wf_arities_env (unbox wfΣ.1) wfΣ.2 fresh universesValid valid). }
  pose proof (signature := completed_mutual_signature_trans kn md raw erased).
  assert (rawown : raw.(Ast.Env.ind_universes) = Σ.2).
  { pose proof (equal := f_equal signature_universes signature). cbn in equal. now rw equal. }
  destruct resources as [injectivity normalization comparison guarded].
  destruct (injectivity Σ wfΣ) as [hInj], (normalization Σ wfΣ) as [hNorm], (comparison Σ wfΣ) as [hComparison].
  pose proof (hHeads := comparison_neutral_injectivity hComparison).
  pose proof (prefix := staged_translation_completed _ _ translated).
  pose proof (guarded Σ _ wfΣ prefix) as guardPrefix.
  pose proof (guards_complete Σ _ wfΣ prefix) as completePrefix.

  assert (raw_universes_valid : on_udecl Σ.1.(universes) raw.(Ast.Env.ind_universes)).
  { rewrite rawown. now rewrite <- own. }
  pose proof (arity := check_ln_prepared_arities_complete wfΣ hInj hHeads hNorm hComparison
    translated (direct_sortb use_sprop (global_ext_levels Σ)) (direct_sortb_spec Σ)
    (guard Σ.1.(universes) Σ.2 Σ.1.(retroknowledge) (stage_completed decls))
    guardPrefix completePrefix certificates kn md raw rawown valid fresh raw_universes_valid signature).
  pose proof (pending := stage_arities_translation Σ decls kn md translated).
  destruct (injectivity _ wfAr) as [hInjAr], (normalization _ wfAr) as [hNormAr], (comparison _ wfAr) as [hComparisonAr].
  pose proof (guarded _ _ wfAr pending) as guardPending.
  pose proof (guards_complete _ _ wfAr pending) as completePending.
  pose proof (hQuotAr := comparison_neutral_injectivity hComparisonAr).
  pose proof (bodies := direct_inductive_bodies_complete Σ kn md wfΣ wfAr own hInjAr hQuotAr hNormAr hComparisonAr _ pending
    (direct_sortb use_sprop (global_ext_levels (arities_env Σ kn md))) (direct_sortb_spec (arities_env Σ kn md))
    _ guardPending completePending 0 md.(ind_bodies) raw.(Ast.Env.ind_bodies)
    (direct_all_bodies_selected md.(ind_bodies)) (onInductives valid) ordinary (direct_translated_bodies kn md raw erased)).

  unfold check_ln_staged_inductive, direct_raw_ext, direct_prefix. cbn.
  rewrite rawown in arity |- *.
  eapply direct_bind_some; [exact arity|]. eapply direct_bind_some; [exact bodies|].
  cbv beta. rw -signature.
  have finished : direct_finished_block (completed_mutual_signature raw) raw.(Ast.Env.ind_bodies) = raw
    by destruct raw.
  rw finished (template_variance_okb_trans _ _ _ erased).
  rw (onVariance valid : pcuic_inductive_variance_ok kn md = true). apply hasdef_ret.
Qed.

Definition check_ln_uniform_inductive sprop guard : direct_inductive_worker :=
  fun env kn raw =>
    direct_bind (check_ln_staged_inductive sprop guard env kn raw) (fun checked =>
      p_bind (declaration_uniform_block env.1.(Ast.Env.declarations)
        (direct_uniform_environment env.1) kn checked)
        (fun uniform => p_ret (if uniform then Some checked else None))).

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : GuardCheckerCorrect}
  guard (resources : direct_inductive_resources guard)
  (Σ : global_env_ext) decls (formed : wf Σ)
  (translated : trans_global_decls Σ.1.(declarations) = Some decls)
  {retro : RetroknowledgeWellformed Σ}.

Local Lemma uniform_inductive_resources kn md
    (typed : on_inductive (lift_typing typing) Σ kn md)
    (fresh : fresh_global kn Σ.1.(declarations))
    (valid_universes : on_udecl Σ.1.(universes) md.(ind_universes))
    (own : md.(ind_universes) = Σ.2) :
  let staged := arities_env (Σ.1, md.(ind_universes)) kn md in
  ∥ (on_inductive (lift_typing typing) (Σ.1, md.(ind_universes)) kn md) *
     ({ staged_formed : wf staged &
        RetroknowledgeWellformed staged * DeepTypeCtorInjStatement staged *
          TypingCertificates.DeepNormalizationIn staged * DeclarativeComparisonInjectivity staged }) ∥.
Proof.
  cbn zeta.
  assert (typed' : on_inductive (lift_typing typing) (Σ.1, md.(ind_universes)) kn md).
  { rewrite own. now destruct Σ. }
  assert (pending : wf (arities_env (Σ.1, md.(ind_universes)) kn md)).
  { destruct Σ as [[univs ds knowledge] udecl].
    exact (wf_arities_env (unbox formed.1) formed.2 fresh valid_universes typed'). }
  assert (pending_retro : RetroknowledgeWellformed (arities_env (Σ.1, md.(ind_universes)) kn md)).
  { apply retroknowledge_wellformed_arities_env. rewrite own. now destruct Σ. }
  destruct resources as [injectivity normalization comparison guarded].
  destruct (injectivity _ pending) as [injective], (normalization _ pending) as [normal],
    (comparison _ pending) as [comparable].
  apply sq. split; [exact typed'|]. exists pending. exact (((pending_retro, injective), normal), comparable).
Qed.

Theorem check_ln_uniform_inductive_sound kn raw checked
    (fresh : fresh_global kn Σ.1.(declarations))
    (valid_universes : on_udecl Σ.1.(universes) raw.(Ast.Env.ind_universes))
    (own : raw.(Ast.Env.ind_universes) = Σ.2) :
  check_ln_uniform_inductive use_sprop guard (direct_raw_ext Σ decls) kn raw ↦ Some checked ->
  ∥ ∑ md,
    on_inductive (lift_typing typing) Σ kn md *
    (trans_minductive_body kn md = Some checked) * (md.(ind_universes) = Σ.2) *
    inductive_surface md *
    (forall i body, nth_error md.(ind_bodies) i = Some body ->
      forall cd, In cd body.(ind_ctors) ->
      ∥ constructor_uniform (convSpec0 typing) (Σ.1, md.(ind_universes)) kn md cd.(cstr_type) ∥) ∥.
Proof.
  unfold check_ln_uniform_inductive.
  intros observed.
  destruct (direct_bind_observed _ _ _ observed)
    as [out [checked_block continued]].
  apply TemplateLazyDeltaCorrectness.hasdef_bind_inv in continued as [accepted [uniform returned]].
  destruct accepted; apply TemplateLazyDeltaCorrectness.hasdef_ret_inv in returned; try discriminate.
  injection returned as <-.
  destruct (check_ln_staged_inductive_sound guard resources Σ decls formed translated kn raw own
    out checked_block) as [[md [[[typed erased] same] surface]]].
  assert (valid_md : on_udecl Σ.1.(universes) md.(ind_universes)).
  { rewrite same. now rewrite own in valid_universes. }
  destruct (uniform_inductive_resources kn md typed fresh valid_md same)
    as [[typed' [pending [[[pending_retro injective] normal] comparable]]]].
  apply sq. exists md. refine ((((typed, erased), same), surface), _).
  exact (declaration_checked_block_sound Σ.1 decls kn md out translated erased
    (onNpars typed') pending (hretroW := pending_retro) injective normal comparable typed' uniform).
Qed.

Theorem check_ln_uniform_inductive_complete kn md raw
    (complete : direct_inductive_guard_complete guard)
    (certificates : TemplateLNKernelConversion.TemplateLNKernelConversion.ln_certificates_exist (Σ := Σ) (declarations := decls))
    (own : md.(ind_universes) = Σ.2)
    (fresh : fresh_global kn Σ.1.(declarations))
    (valid_universes : on_udecl Σ.1.(universes) md.(ind_universes))
    (typed : on_inductive (lift_typing typing) Σ kn md)
    (ordinary : direct_ordinary_positivity Σ kn md)
    (translated_block : trans_minductive_body kn md = Some raw)
    (uniform : forall i body, nth_error md.(ind_bodies) i = Some body ->
      forall cd, In cd body.(ind_ctors) ->
      ∥ constructor_uniform (convSpec0 typing) (Σ.1, md.(ind_universes)) kn md cd.(cstr_type) ∥) :
  check_ln_uniform_inductive use_sprop guard (direct_raw_ext Σ decls) kn raw ↦ Some raw.
Proof.
  pose proof (checked := check_ln_staged_inductive_complete guard resources complete Σ decls
    formed translated certificates kn md raw own fresh valid_universes typed ordinary translated_block).
  destruct (uniform_inductive_resources kn md typed fresh valid_universes own)
    as [[typed' [pending [[[pending_retro injective] normal] comparable]]]].
  unfold check_ln_uniform_inductive.
  eapply direct_bind_some; [exact checked|].
  eapply hasdef_bind.
  - exact (declaration_checked_block_complete Σ.1 decls kn md raw translated translated_block
      (onNpars typed') pending (hretroW := pending_retro) injective normal comparable typed' uniform).
  - apply hasdef_ret.
Qed.
End Correctness.
