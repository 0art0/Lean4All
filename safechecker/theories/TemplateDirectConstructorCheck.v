(* Distributed under the terms of the MIT license. *)
From MetaRocq.PCUIC Require PCUICPrimitiveFree PCUICAst PCUICTyping PCUICLiftSubst PCUICCtxInst PCUICWeakeningEnvTyp PCUICCumulativitySpec PCUICAnnotatedSpine PCUICConversionBoundary PCUICAnnotatedTypingBoundary PCUICSubstitution PCUICUnivSubst.
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes UniversesDec.
From MetaRocq.PCUIC.Typing Require PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICContextSelfInstantiation PCUICUnivSubstitutionConv PCUICComputationalNormalSound.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From MetaRocq.SafeChecker Require TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts TemplateDirectConversionModel TemplateDirectCheck TemplateDirectCheckApplication TemplateDirectCheckEliminations TemplateDirectCheckCompleteness TemplateDirectDeclarationCheck TemplateDirectArityCheck TemplateConstructorReadback TemplateIndCheck TemplateEnvWalk PCUICConstructorType PCUICTelescopeType TemplateBidirectional TemplateBlockReadback TemplateConversionAgreements TemplateStaged.
From Partial Require Util Partial.
From Stdlib Require ssreflect ssrbool.
From MetaRocq.Template Require Ast TemplateBasicAst.

(** * TemplateDirectConstructorCheck *)
(** Constructor fields are checked on Template syntax in the provisional
    environment. The result contains checked Template fields and inferred
    argument sorts, never an annotated PCUIC constructor. *)
Import PCUICPrimitiveFree.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICLiftSubst PCUICCtxInst.
Import PCUICWeakeningTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts TemplateDirectConversionModel TemplateDirectCheck TemplateDirectCheckApplication TemplateDirectCheckEliminations TemplateDirectCheckEliminations TemplateDirectCheckCompleteness TemplateDirectCheckCompleteness TemplateDirectDeclarationCheck TemplateDirectArityCheck TemplateConstructorReadback TemplateIndCheck TemplateEnvWalk PCUICConstructorType PCUICTelescopeType TemplateBidirectional.
Import Util Partial.
Import ssreflect ssrbool.
Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Record direct_constructor_data := {
  direct_constructor_checked : Ast.Env.constructor_body;
  direct_constructor_sorts : list sort
}.

Fixpoint direct_lift_context n k (ctx : Ast.Env.context) : Ast.Env.context :=
  match ctx with
  | [] => []
  | d :: rest => TemplateBasicAst.map_decl (Ast.lift n (#|rest| + k)) d ::
      direct_lift_context n k rest
  end.

Lemma direct_lift_context_trans n k Γ :
  direct_lift_context n k (trans_local Γ) = trans_local (lift_context n k Γ).
Proof.
  induction Γ as [|d Γ ih]; [reflexivity|].
  rw lift_context_snoc.
  change (TemplateBasicAst.map_decl (Ast.lift n (#|trans_local Γ| + k)) (trans_decl d) ::
    direct_lift_context n k (trans_local Γ) =
    trans_decl (lift_decl n (#|Γ| + k) d) :: trans_local (lift_context n k Γ)).
  rw trans_local_length ih. f_equal.
  destruct d as [na [b|] A s];
    unfold trans_decl, lift_decl, map_decl, TemplateBasicAst.map_decl; cbn; now rw !trans_lift.
Qed.

Definition direct_named_constructor_erasure (cd : constructor_body) : Ast.Env.constructor_body :=
  {| Ast.Env.cstr_name := cd.(cstr_name); Ast.Env.cstr_args := trans_local cd.(cstr_args);
     Ast.Env.cstr_indices := map trans cd.(cstr_indices); Ast.Env.cstr_type := trans cd.(cstr_type);
     Ast.Env.cstr_arity := cd.(cstr_arity) |}.

Section Algorithm.
Context (declarations : Ast.Env.global_declarations) (universes : template_universe_comparison)
  `{signatures : direct_signature_backend declarations}
  `{backend : template_split_backend declarations universes}
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool).
Local Abbreviation infer := (template_direct_infer_terms declarations universes valid_sort valid_instance guard).
Local Abbreviation view := (direct_cast_view declarations valid_instance).
Local Abbreviation context_view := (direct_context_view declarations valid_instance).

Definition direct_constructor_inputs Γ indices : list direct_argument :=
  map (fun t => (view t, fun _ : unit => infer t Γ)) indices.

(** Here recursive block references have already been replaced by names.
    Arguments and indices are checked before the complete stored type. *)
Definition direct_named_constructor kn i u params indices (raw : Ast.Env.constructor_body) :
    partial (option direct_constructor_data) :=
  direct_bind (direct_context declarations universes valid_sort valid_instance guard
    params raw.(Ast.Env.cstr_args)) (fun sorts =>
    let args := context_view raw.(Ast.Env.cstr_args) in
    if eqb (template_assumptions args) raw.(Ast.Env.cstr_arity) then
      direct_bind (direct_arguments declarations universes (args ++ params)
        (List.rev (direct_lift_context #|args| 0 indices)) []
        (direct_constructor_inputs (args ++ params) raw.(Ast.Env.cstr_indices))) (fun _ =>
      direct_bind (direct_sort declarations universes [] (infer raw.(Ast.Env.cstr_type) [])) (fun _ =>
        let conclusion := template_constructor_type kn i u params args (map view raw.(Ast.Env.cstr_indices)) in
        if eqb (view raw.(Ast.Env.cstr_type)) conclusion then
          p_ret (Some {| direct_constructor_checked :=
            {| Ast.Env.cstr_name := raw.(Ast.Env.cstr_name);
               Ast.Env.cstr_args := args;
               Ast.Env.cstr_indices := map view raw.(Ast.Env.cstr_indices);
               Ast.Env.cstr_type := conclusion;
               Ast.Env.cstr_arity := raw.(Ast.Env.cstr_arity) |};
            direct_constructor_sorts := sorts |})
        else p_ret None))
    else p_ret None).
End Algorithm.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signatures : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signatures)
  (conversion : direct_conversion_contract Σ declarations backend)
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (instances : forall u inst, valid_instance u inst = true <-> consistent_instance_ext Σ u inst)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (guard_sound : direct_recursive_guard_spec (Σ := Σ) guard).
Local Abbreviation universes := (template_universes Σ).
Local Abbreviation view := (direct_cast_view declarations valid_instance).
Local Abbreviation context_view := (direct_context_view declarations valid_instance).
Local Abbreviation infer := (template_direct_infer_terms declarations universes valid_sort valid_instance guard).

Local Lemma constructor_inference_correct t Γ (wfΓ : wf_local Σ Γ) :
  direct_inference_correct (Σ := Σ) Γ (view t) (infer t (trans_local Γ)).
Proof.
  exact (template_direct_infer_terms_view_correct wfΣ hInj hNorm hComparison translated conversion
    valid_sort valid_instance sorts instances guard guard_sound t Γ wfΓ).
Qed.

Lemma direct_constructor_context_adaptation raw :
  context_adaptation template_adaptation raw (context_view raw).
Proof.
  pose proof (adapt := direct_cast_view_adaptation wfΣ translated valid_instance instances).
  induction raw as [|[na [b|] A] rest ih];
    cbn [direct_context_view map]; constructor; try exact ih.
  all: unfold decl_adaptation, option_adaptation;
    cbn [TemplateBasicAst.map_decl TemplateBasicAst.decl_name
      TemplateBasicAst.decl_body TemplateBasicAst.decl_type option_map];
    repeat split; try exact tt; apply adapt.
Qed.

Lemma direct_constructor_indices_adaptation raw :
  All2 template_adaptation raw (map view raw).
Proof.
  induction raw as [|t ts ih]; cbn; constructor; [|exact ih].
  exact (direct_cast_view_adaptation wfΣ translated valid_instance instances t).
Qed.

Definition direct_named_constructor_spec kn i u params indices s raw result : Prop :=
  match result with
  | None => True
  | Some data => ∥ ∑ args xs,
      wf_local Σ (params ,,, args) *
      ctx_inst (typing Σ) (params ,,, args) xs (List.rev (lift_context #|args| 0 indices)) *
      (context_assumptions args = raw.(Ast.Env.cstr_arity)) *
      (trans_local args = data.(direct_constructor_checked).(Ast.Env.cstr_args)) *
      (map trans xs = data.(direct_constructor_checked).(Ast.Env.cstr_indices)) *
      (trans (cstr_canonical u kn i params args xs s) = data.(direct_constructor_checked).(Ast.Env.cstr_type)) *
      (map decl_sort args = data.(direct_constructor_sorts)) *
      constructor_adaptation template_adaptation raw data.(direct_constructor_checked) ∥
  end.

Theorem direct_named_constructor_correct kn i u params indices s raw
    (wfparams : wf_local Σ params) (wfindices : wf_local Σ (params ,,, indices)) :
  exists result, direct_named_constructor declarations universes valid_sort valid_instance guard
      kn i u (trans_local params) (trans_local indices) raw ↦ result /\
    direct_named_constructor_spec kn i u params indices s raw result.
Proof.
  destruct (direct_context_correct wfΣ hInj hNorm hComparison translated conversion
    valid_sort valid_instance sorts instances guard guard_sound params wfparams raw.(Ast.Env.cstr_args))
    as [[ss|] [contexts context_sound]].
  2: { exists None. split; [now apply direct_bind_none|exact I]. }
  destruct context_sound as [[args [[wfargs erasedargs] args_sorts]]].
  unfold direct_named_constructor.
  destruct (eqb (template_assumptions (context_view raw.(Ast.Env.cstr_args))) raw.(Ast.Env.cstr_arity)) eqn:arity.
  2: { exists None. split; [eapply direct_bind_some; [exact contexts|rw ?arity; apply hasdef_ret]|exact I]. }
  assert (wfcheck : wf_local Σ ((params ,,, args) ,,,
    List.rev (subst_telescope [] 0 (List.rev (lift_context #|args| 0 indices))))).
  { rw subst_telescope_empty List.rev_involutive.
    exact (weakening_wf_local (wfΣ := wfΣ) wfindices wfargs). }
  assert (inputs_correct : All (fun input => direct_inference_correct (Σ := Σ) (params ,,, args)
    input.1 (input.2 tt)) (direct_constructor_inputs declarations universes valid_sort valid_instance guard
      (trans_local (params ,,, args)) raw.(Ast.Env.cstr_indices))).
  { apply All_map. induction raw.(Ast.Env.cstr_indices) as [|t ts ih]; constructor;
      [exact (constructor_inference_correct t _ wfargs)|exact ih]. }
  destruct (direct_arguments_correct wfΣ hInj hNorm hComparison translated conversion
    (params ,,, args) (List.rev (lift_context #|args| 0 indices)) [] _ wfcheck inputs_correct)
    as [[[]|] [arguments arguments_sound]].
  all: let returned := match type of arguments with _ ↦ ?result => result end in
    assert (arguments_raw : direct_arguments declarations universes
      (context_view raw.(Ast.Env.cstr_args) ++ trans_local params)
      (List.rev (direct_lift_context #|context_view raw.(Ast.Env.cstr_args)| 0 (trans_local indices))) []
      (direct_constructor_inputs declarations universes valid_sort valid_instance guard
        (context_view raw.(Ast.Env.cstr_args) ++ trans_local params) raw.(Ast.Env.cstr_indices)) ↦ returned).
  all: try (rw -erasedargs trans_local_length direct_lift_context_trans -map_rev -map_app; exact arguments).
  2: { exists None. split; [|exact I]. eapply direct_bind_some; [exact contexts|]. rw ?arity. now apply direct_bind_none. }
  assert (wfempty : wf_local Σ []) by constructor.
  destruct (direct_sort_correct wfΣ hInj hNorm hComparison translated conversion [] _ _
    (constructor_inference_correct raw.(Ast.Env.cstr_type) [] wfempty))
    as [[sort|] [type_sorted type_sound]].
  2: { exists None. split; [|exact I]. eapply direct_bind_some; [exact contexts|]. rw ?arity.
    eapply direct_bind_some; [exact arguments_raw|]. now apply direct_bind_none. }
  destruct (eqb (view raw.(Ast.Env.cstr_type))
    (template_constructor_type kn i u (trans_local params) (context_view raw.(Ast.Env.cstr_args))
      (map view raw.(Ast.Env.cstr_indices)))) eqn:shape.
  2: { exists None. split; [|exact I]. eapply direct_bind_some; [exact contexts|]. rw ?arity.
    eapply direct_bind_some; [exact arguments_raw|]. eapply direct_bind_some; [exact type_sorted|]. rw ?shape. apply hasdef_ret. }
  eexists. split.
  - eapply direct_bind_some; [exact contexts|]. rw ?arity.
    eapply direct_bind_some; [exact arguments_raw|]. eapply direct_bind_some; [exact type_sorted|]. rw ?shape. apply hasdef_ret.
  - destruct arguments_sound as [[xs [inst erasedxs]]].
    rw subst_telescope_empty in inst.
    cbn [direct_named_constructor_spec]. apply sq. exists args, xs.
    assert (xs_erased : map trans xs = map view raw.(Ast.Env.cstr_indices)).
    { exact (eq_trans erasedxs (map_map _ _ _)). }
    split.
    2: { unfold constructor_adaptation; cbn. repeat split; try reflexivity.
      - apply direct_constructor_context_adaptation.
      - apply direct_constructor_indices_adaptation.
      - apply eqb_eq in shape. rw -shape.
        exact (direct_cast_view_adaptation wfΣ translated valid_instance instances _). }
    repeat split; try assumption.
    + apply eqb_eq in arity. rw -erasedargs in arity.
      exact (eq_trans (eq_sym (direct_context_assumptions_trans args)) arity).
    + cbn. rw -erasedargs -xs_erased. symmetry. apply template_constructor_type_trans.
Qed.
Theorem direct_named_constructor_formation kn i u params indices md id raw data
    (declared : declared_inductive Σ (mkInd kn i) md id)
    (consistent : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : md.(ind_params)@[u] = params)
    (arity_indices : id.(ind_indices)@[u] = indices)
    (sound : direct_named_constructor_spec kn i u params indices id.(ind_sort)@[u] raw (Some data)) :
  ∥ ∑ cd,
    (cd.(cstr_type) = cstr_canonical u kn i params cd.(cstr_args) cd.(cstr_indices) id.(ind_sort)@[u]) *
    (context_assumptions cd.(cstr_args) = cd.(cstr_arity)) *
    wf_local Σ (params ,,, cd.(cstr_args)) *
    ctx_inst (typing Σ) (params ,,, cd.(cstr_args)) cd.(cstr_indices)
      (List.rev (lift_context #|cd.(cstr_args)| 0 indices)) *
    typing Σ [] cd.(cstr_type)
      (tSort (it_sort_of_prod params (it_sort_of_prod cd.(cstr_args) id.(ind_sort)@[u]))) *
    (direct_named_constructor_erasure cd = data.(direct_constructor_checked)) *
    (map decl_sort cd.(cstr_args) = data.(direct_constructor_sorts)) *
    constructor_adaptation template_adaptation raw data.(direct_constructor_checked) ∥.
Proof.
  destruct sound as [[args [xs [[[[[[[wfargs inst] arity] erasedargs] erasedxs] erasedtype] sorted] adapted]]]].
  pose proof (conclusion := constructor_conclusion_from_indices wfΣ
    declared consistent parameters arity_indices wfargs inst).
  pose proof (typed := cstr_canonical_typing wfΣ wfargs conclusion).
  apply sq. exists (cstr_decl kn i u params id.(ind_sort)@[u] raw args xs).
  cbn [cstr_decl]. split; [|exact adapted].
  repeat split; try assumption; try reflexivity.
  change ({| Ast.Env.cstr_name := raw.(Ast.Env.cstr_name); Ast.Env.cstr_args := trans_local args;
    Ast.Env.cstr_indices := map trans xs;
    Ast.Env.cstr_type := trans (cstr_canonical u kn i params args xs id.(ind_sort)@[u]);
    Ast.Env.cstr_arity := raw.(Ast.Env.cstr_arity) |} = direct_constructor_checked data).
  destruct adapted as [name [context [values [ty count]]]].
  rw erasedargs erasedxs erasedtype name count.
  now destruct (direct_constructor_checked data).
Qed.

End Correctness.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (settings : direct_complete_settings Σ).
Local Abbreviation declarations := settings.(direct_complete_declarations).
Local Abbreviation universes := (template_universes Σ).
#[local] Instance constructor_signatures : direct_signature_backend declarations := settings.(direct_complete_signatures).
#[local] Instance constructor_backend : template_split_backend declarations universes := settings.(direct_complete_backend).
Local Abbreviation valid_sort := settings.(direct_complete_sort).
Local Abbreviation valid_instance := settings.(direct_complete_instance).
Local Abbreviation guard := settings.(direct_complete_guard).
Local Abbreviation view := (direct_cast_view declarations valid_instance).
Local Abbreviation context_view := (direct_context_view declarations valid_instance).

Lemma direct_named_constructor_complete kn i u params indices args xs s r raw
    (wfargs : wf_local Σ (params ,,, args))
    (wfindices : wf_local Σ (params ,,, indices))
    (inst : ctx_inst (typing Σ) (params ,,, args) xs (List.rev (lift_context #|args| 0 indices)))
    (typed : typing Σ [] (cstr_canonical u kn i params args xs s) (tSort r))
    (rawargs : raw.(Ast.Env.cstr_args) = trans_local args)
    (rawindices : raw.(Ast.Env.cstr_indices) = map trans xs)
    (rawtype : raw.(Ast.Env.cstr_type) = trans (cstr_canonical u kn i params args xs s))
    (rawarity : raw.(Ast.Env.cstr_arity) = context_assumptions args) :
  exists ss, direct_named_constructor declarations universes valid_sort valid_instance guard
      kn i u (trans_local params) (trans_local indices) raw ↦
    Some {| direct_constructor_checked := raw; direct_constructor_sorts := ss |}.
Proof.
  destruct (direct_context_complete settings params args wfargs) as [args_view [ss contexts]].
  assert (ready : All (direct_ready settings (params ,,, args)) xs).
  { clear -gcc settings inst.
    induction inst as [|na sort A a ts Δ ha tail ih|na sort b A ts Δ tail ih].
    - constructor.
    - constructor; [exact (template_direct_infer_terms_complete settings ha)|exact ih].
    - exact ih. }
  pose proof (indices_view := direct_ready_views settings ready).
  pose proof (type_view := direct_cast_view_typed_erasure settings typed).
  assert (wfcheck : wf_local Σ ((params ,,, args) ,,,
    List.rev (subst_telescope [] 0 (List.rev (lift_context #|args| 0 indices))))).
  { rw subst_telescope_empty List.rev_involutive.
    exact (weakening_wf_local (wfΣ := settings.(direct_complete_environment)) wfindices wfargs). }
  pose proof (arguments := direct_arguments_accepts settings.(direct_complete_environment)
    settings.(direct_complete_injectivity) (direct_complete_heads settings) settings.(direct_complete_normalization)
    settings.(direct_complete_comparison) settings.(direct_complete_translation) settings.(direct_complete_conversion)
    _ _ [] _ _ wfcheck ltac:(now rw subst_telescope_empty)
    (direct_ready_arguments settings ready)).
  destruct (direct_sort_accepts settings.(direct_complete_environment)
    settings.(direct_complete_injectivity) (direct_complete_heads settings) settings.(direct_complete_normalization)
    settings.(direct_complete_comparison) settings.(direct_complete_translation) settings.(direct_complete_conversion)
    _ _ _ _ typed (template_direct_infer_terms_complete settings typed).2)
    as [sort [sorted rest]].
  exists ss. unfold direct_named_constructor.
  eapply direct_bind_some; [now rw rawargs|].
  rw rawargs args_view rawarity.
  change (template_assumptions (trans_local args)) with (direct_context_assumptions (trans_local args)).
  rw direct_context_assumptions_trans eqb_refl.
  eapply direct_bind_some.
  - rw trans_local_length direct_lift_context_trans -map_rev -map_app rawindices.
    exact arguments.
  - eapply direct_bind_some; [now rw rawtype|].
    rw rawtype type_view rawindices indices_view (template_constructor_type_trans _ _ _ _ _ _ s) eqb_refl.
    replace {| Ast.Env.cstr_name := raw.(Ast.Env.cstr_name); Ast.Env.cstr_args := trans_local args;
      Ast.Env.cstr_indices := map trans xs; Ast.Env.cstr_type := trans (cstr_canonical u kn i params args xs s);
      Ast.Env.cstr_arity := context_assumptions args |} with raw.
    + apply hasdef_ret.
    + rw -rawargs -rawindices -rawtype -rawarity. now destruct raw.
Qed.
End Completeness.

(** * TemplateDirectBlockConstructors *)
Set Default Goal Selector "1".
(** Recursive block variables are named for checking and abstracted again for
    the returned Template declaration. Annotated constructors are witnesses
    under squash, never intermediate runtime values. *)
Import PCUICPrimitiveFree.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICCtxInst.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionTwoContexts TemplateDirectConversionModel TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectCheckCompleteness TemplateBlockReadback TemplateIndCheck TemplateEnvWalk TemplateBidirectional PCUICConstructorType PCUICTelescopeType.
Import Util Partial.
Import ssreflect ssrbool.
Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition direct_name_constructor kn ninds npars u (raw : Ast.Env.constructor_body) :=
  {| Ast.Env.cstr_name := raw.(Ast.Env.cstr_name);
     Ast.Env.cstr_args := name_block_context kn ninds npars u raw.(Ast.Env.cstr_args);
     Ast.Env.cstr_indices := map (name_inductive_block kn ninds (npars + #|raw.(Ast.Env.cstr_args)|) u)
       raw.(Ast.Env.cstr_indices);
     Ast.Env.cstr_type := name_inductive_block kn ninds 0 u raw.(Ast.Env.cstr_type);
     Ast.Env.cstr_arity := raw.(Ast.Env.cstr_arity) |}.

Definition direct_abstract_constructor kn ninds npars u (raw : Ast.Env.constructor_body) :=
  {| Ast.Env.cstr_name := raw.(Ast.Env.cstr_name);
     Ast.Env.cstr_args := abstract_block_context kn ninds npars u raw.(Ast.Env.cstr_args);
     Ast.Env.cstr_indices := map (abstract_inductive_block kn ninds (npars + #|raw.(Ast.Env.cstr_args)|) u)
       raw.(Ast.Env.cstr_indices);
     Ast.Env.cstr_type := abstract_inductive_block kn ninds 0 u raw.(Ast.Env.cstr_type);
     Ast.Env.cstr_arity := raw.(Ast.Env.cstr_arity) |}.

Lemma direct_name_constructor_trans kn ninds npars u cd :
  direct_name_constructor kn ninds npars u (trans_constructor_body kn ninds npars u cd) =
    direct_named_constructor_erasure cd.
Proof.
  destruct (translated_constructor_naming kn ninds npars u cd) as [args [indices ty]].
  unfold direct_name_constructor, direct_named_constructor_erasure.
  rw args indices ty. reflexivity.
Qed.

Lemma direct_abstract_constructor_trans kn ninds npars u cd :
  direct_abstract_constructor kn ninds npars u (direct_named_constructor_erasure cd) =
    trans_constructor_body kn ninds npars u cd.
Proof.
  unfold direct_abstract_constructor, direct_named_constructor_erasure.
  cbn [Ast.Env.cstr_name Ast.Env.cstr_args Ast.Env.cstr_indices Ast.Env.cstr_type Ast.Env.cstr_arity].
  rw trans_local_length map_map. reflexivity.
Qed.

Lemma direct_named_constructor_readback kn ninds params u raw cd :
  constructor_adaptation template_adaptation
    (direct_name_constructor kn ninds #|params| u raw) (direct_named_constructor_erasure cd) ->
  constructor_readback kn ninds params u raw cd.
Proof.
  intros [name [args [indices [ty count]]]].
  unfold constructor_readback. repeat split; try symmetry; try assumption.
  exact (All2_map_right_inv indices).
Qed.

Definition direct_block_constructor declarations universes
    `{signatures : direct_signature_backend declarations}
    `{backend : template_split_backend declarations universes}
    valid_sort valid_instance guard kn ninds i u params indices raw : partial (option direct_constructor_data) :=
  direct_bind (direct_named_constructor declarations universes valid_sort valid_instance guard
    kn i u params indices (direct_name_constructor kn ninds #|params| u raw)) (fun data =>
    p_ret (Some {| direct_constructor_checked :=
      direct_abstract_constructor kn ninds #|params| u data.(direct_constructor_checked);
      direct_constructor_sorts := data.(direct_constructor_sorts) |})).

Record direct_constructor_evidence {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext)
    kn ninds i u params indices s raw data : Type := {
  constructor_source : constructor_body;
  constructor_source_shape : constructor_source.(cstr_type) =
    cstr_canonical u kn i params constructor_source.(cstr_args) constructor_source.(cstr_indices) s;
  constructor_source_arity : context_assumptions constructor_source.(cstr_args) = constructor_source.(cstr_arity);
  constructor_source_context : wf_local Σ (params ,,, constructor_source.(cstr_args));
  constructor_source_indices : ctx_inst (typing Σ) (params ,,, constructor_source.(cstr_args))
    constructor_source.(cstr_indices) (List.rev (lift_context #|constructor_source.(cstr_args)| 0 indices));
  constructor_source_typing : typing Σ [] constructor_source.(cstr_type)
    (tSort (it_sort_of_prod params (it_sort_of_prod constructor_source.(cstr_args) s)));
  constructor_source_readback : constructor_readback kn ninds params u raw constructor_source;
  constructor_source_erasure : trans_constructor_body kn ninds #|params| u constructor_source = data.(direct_constructor_checked);
  constructor_source_sorts : map decl_sort constructor_source.(cstr_args) = data.(direct_constructor_sorts)
}.

Section Correctness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signatures : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signatures)
  (conversion : direct_conversion_contract Σ declarations backend)
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (instances : forall u inst, valid_instance u inst = true <-> consistent_instance_ext Σ u inst)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (guard_sound : direct_recursive_guard_spec (Σ := Σ) guard).

Theorem direct_block_constructor_correct kn ninds i u params indices md id raw
    (declared : declared_inductive Σ (mkInd kn i) md id)
    (consistent : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : md.(ind_params)@[u] = params)
    (arity_indices : id.(ind_indices)@[u] = indices)
    (wfparams : wf_local Σ params) (wfindices : wf_local Σ (params ,,, indices)) :
  exists result, direct_block_constructor declarations (template_universes Σ) valid_sort valid_instance guard
    kn ninds i u (trans_local params) (trans_local indices) raw ↦ result /\
    match result with
    | None => True
    | Some data => ∥ direct_constructor_evidence Σ kn ninds i u params indices id.(ind_sort)@[u] raw data ∥
    end.
Proof.
  unfold direct_block_constructor. rw trans_local_length.
  destruct (direct_named_constructor_correct wfΣ hInj hNorm hComparison translated conversion
    valid_sort valid_instance sorts instances guard guard_sound kn i u params indices id.(ind_sort)@[u]
    (direct_name_constructor kn ninds #|params| u raw) wfparams wfindices)
    as [[data|] [computed sound]].
  2: { exists None. split; [now apply direct_bind_none|exact I]. }
  eexists. split; [eapply direct_bind_some; [exact computed|apply hasdef_ret]|].
  destruct (direct_named_constructor_formation wfΣ kn i u params indices md id _ data
    declared consistent parameters arity_indices sound)
    as [[cd [[[[[[[shape count] context] inst] typed] erased] args_sorts] adapted]]].
  apply sq. refine {| constructor_source := cd; constructor_source_shape := shape;
    constructor_source_arity := count; constructor_source_context := context;
    constructor_source_indices := inst; constructor_source_typing := typed;
    constructor_source_readback := _; constructor_source_erasure := _;
    constructor_source_sorts := _ |}.
  - apply direct_named_constructor_readback. now rw erased.
  - cbn. rw -erased. symmetry. apply direct_abstract_constructor_trans.
  - exact args_sorts.
Qed.
End Correctness.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (settings : direct_complete_settings Σ).
Local Abbreviation declarations := settings.(direct_complete_declarations).
Local Abbreviation universes := (template_universes Σ).
#[local] Instance block_signatures : direct_signature_backend declarations := settings.(direct_complete_signatures).
#[local] Instance block_backend : template_split_backend declarations universes := settings.(direct_complete_backend).

Theorem direct_block_constructor_complete kn ninds i u params indices cd s r
    (wfargs : wf_local Σ (params ,,, cd.(cstr_args)))
    (wfindices : wf_local Σ (params ,,, indices))
    (inst : ctx_inst (typing Σ) (params ,,, cd.(cstr_args)) cd.(cstr_indices)
      (List.rev (lift_context #|cd.(cstr_args)| 0 indices)))
    (typed : typing Σ [] cd.(cstr_type) (tSort r))
    (shape : cd.(cstr_type) = cstr_canonical u kn i params cd.(cstr_args) cd.(cstr_indices) s)
    (arity : context_assumptions cd.(cstr_args) = cd.(cstr_arity)) :
  exists ss, direct_block_constructor declarations universes
    settings.(direct_complete_sort) settings.(direct_complete_instance) settings.(direct_complete_guard)
    kn ninds i u (trans_local params) (trans_local indices) (trans_constructor_body kn ninds #|params| u cd) ↦
    Some {| direct_constructor_checked := trans_constructor_body kn ninds #|params| u cd;
      direct_constructor_sorts := ss |}.
Proof.
  destruct (direct_named_constructor_complete settings kn i u params indices cd.(cstr_args)
    cd.(cstr_indices) s r (direct_named_constructor_erasure cd) wfargs wfindices inst
    ltac:(now rw -shape) eq_refl eq_refl ltac:(cbn; now rw shape) ltac:(cbn; symmetry; exact arity))
    as [ss computed].
  exists ss. unfold direct_block_constructor. rw trans_local_length direct_name_constructor_trans.
  eapply direct_bind_some; [exact computed|].
  cbn [direct_constructor_checked direct_constructor_sorts]. rw direct_abstract_constructor_trans.
  apply hasdef_ret.
Qed.
End Completeness.

Fixpoint direct_block_constructors declarations universes
    `{signatures : direct_signature_backend declarations}
    `{backend : template_split_backend declarations universes}
    valid_sort valid_instance guard kn ninds i u params indices raws : partial (option (list direct_constructor_data)) :=
  match raws with
  | [] => p_ret (Some [])
  | raw :: rest => direct_bind
      (direct_block_constructor declarations universes valid_sort valid_instance guard kn ninds i u params indices raw)
      (fun data => direct_bind
        (direct_block_constructors declarations universes valid_sort valid_instance guard kn ninds i u params indices rest)
        (fun datas => p_ret (Some (data :: datas))))
  end.

Section Lists.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) {retro : RetroknowledgeWellformed Σ}
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) {declarations}
  `{signatures : direct_signature_backend declarations}
  `{backend : template_split_backend declarations (template_universes Σ)}
  (translated : direct_environment_contract Σ declarations signatures)
  (conversion : direct_conversion_contract Σ declarations backend)
  (valid_sort : sort -> bool) (valid_instance : universes_decl -> Instance.t -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (instances : forall u inst, valid_instance u inst = true <-> consistent_instance_ext Σ u inst)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (guard_sound : direct_recursive_guard_spec (Σ := Σ) guard).

Theorem direct_block_constructors_correct kn ninds i u params indices md id raws
    (declared : declared_inductive Σ (mkInd kn i) md id)
    (consistent : consistent_instance_ext Σ md.(ind_universes) u)
    (parameters : md.(ind_params)@[u] = params)
    (arity_indices : id.(ind_indices)@[u] = indices)
    (wfparams : wf_local Σ params) (wfindices : wf_local Σ (params ,,, indices)) :
  exists result, direct_block_constructors declarations (template_universes Σ) valid_sort valid_instance guard
    kn ninds i u (trans_local params) (trans_local indices) raws ↦ result /\
    match result with
    | None => True
    | Some datas => ∥ All2 (direct_constructor_evidence Σ kn ninds i u params indices id.(ind_sort)@[u]) raws datas ∥
    end.
Proof.
  induction raws as [|raw rest ih]; cbn [direct_block_constructors].
  - exists (Some []). split; [apply hasdef_ret|apply sq; constructor].
  - destruct (direct_block_constructor_correct wfΣ hInj hNorm hComparison translated conversion
      valid_sort valid_instance sorts instances guard guard_sound kn ninds i u params indices md id raw
      declared consistent parameters arity_indices wfparams wfindices) as [[data|] [computed sound]].
    2: { exists None. split; [now apply direct_bind_none|exact I]. }
    destruct ih as [[datas|] [tail tail_sound]].
    + exists (Some (data :: datas)). split.
      * eapply direct_bind_some; [exact computed|]. eapply direct_bind_some; [exact tail|apply hasdef_ret].
      * destruct sound as [sound], tail_sound as [tail_sound]. apply sq. now constructor.
    + exists None. split; [eapply direct_bind_some; [exact computed|now apply direct_bind_none]|exact I].
Qed.
End Lists.

Section ListCompleteness.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (settings : direct_complete_settings Σ).
Local Abbreviation declarations := settings.(direct_complete_declarations).
Local Abbreviation universes := (template_universes Σ).
#[local] Instance list_signatures : direct_signature_backend declarations := settings.(direct_complete_signatures).
#[local] Instance list_backend : template_split_backend declarations universes := settings.(direct_complete_backend).

Theorem direct_block_constructors_complete kn ninds i u params indices s cds
    (wfindices : wf_local Σ (params ,,, indices))
    (ready : All (fun cd => wf_local Σ (params ,,, cd.(cstr_args)) *
      ctx_inst (typing Σ) (params ,,, cd.(cstr_args)) cd.(cstr_indices)
        (List.rev (lift_context #|cd.(cstr_args)| 0 indices)) *
      (∑ r, typing Σ [] cd.(cstr_type) (tSort r)) *
      (cd.(cstr_type) = cstr_canonical u kn i params cd.(cstr_args) cd.(cstr_indices) s) *
      (context_assumptions cd.(cstr_args) = cd.(cstr_arity))) cds) :
  exists datas, direct_block_constructors declarations universes
    settings.(direct_complete_sort) settings.(direct_complete_instance) settings.(direct_complete_guard)
    kn ninds i u (trans_local params) (trans_local indices)
    (map (trans_constructor_body kn ninds #|params| u) cds) ↦ Some datas /\
    map direct_constructor_checked datas = map (trans_constructor_body kn ninds #|params| u) cds.
Proof.
  induction ready as [|cd cds [[[[wfargs inst] [r typed]] shape] arity] ready ih].
  - exists []. split; [apply hasdef_ret|reflexivity].
  - destruct (direct_block_constructor_complete settings kn ninds i u params indices cd s r
      wfargs wfindices inst typed shape arity) as [ss computed].
    destruct ih as [datas [tail erased]].
    exists ({| direct_constructor_checked := trans_constructor_body kn ninds #|params| u cd;
      direct_constructor_sorts := ss |} :: datas). split.
    + cbn [map direct_block_constructors].
      eapply direct_bind_some; [exact computed|]. eapply direct_bind_some; [exact tail|apply hasdef_ret].
    + cbn [map direct_constructor_checked]. now rw erased.
Qed.
End ListCompleteness.

(** * TemplateDirectConstructorSortCompleteness *)
Set Default Goal Selector "1".
(** Completeness retains comparison of inferred and source argument sorts. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICLiftSubst PCUICCtxInst.
Import PCUICWeakeningTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts TemplateDirectConversionModel TemplateDirectCheck TemplateDirectCheckApplication TemplateDirectCheckEliminations TemplateDirectCheckEliminations TemplateDirectCheckCompleteness TemplateDirectCheckCompleteness TemplateDirectDeclarationCheck TemplateDirectArityCheck TemplateConstructorReadback TemplateIndCheck TemplateEnvWalk PCUICConstructorType PCUICTelescopeType TemplateBidirectional.
Import Util Partial.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (settings : direct_complete_settings Σ).
Local Abbreviation declarations := settings.(direct_complete_declarations).
Local Abbreviation universes := (template_universes Σ).
#[local] Instance sort_constructor_signatures : direct_signature_backend declarations := settings.(direct_complete_signatures).
#[local] Instance sort_constructor_backend : template_split_backend declarations universes := settings.(direct_complete_backend).
Local Abbreviation valid_sort := settings.(direct_complete_sort).
Local Abbreviation valid_instance := settings.(direct_complete_instance).
Local Abbreviation guard := settings.(direct_complete_guard).
Local Abbreviation view := (direct_cast_view declarations valid_instance).
Local Abbreviation context_view := (direct_context_view declarations valid_instance).

Lemma direct_context_complete_sorts Γ Δ (typed : wf_local Σ (Γ ,,, Δ)) :
  exists ss, direct_context declarations universes valid_sort valid_instance guard
    (trans_local Γ) (trans_local Δ) ↦ Some ss /\
    Forall2 (compare_sort Σ Conv) (map decl_sort Δ) ss.
Proof.
  induction Δ as [|[na b A s] Δ ih].
  - exists []. split; [apply hasdef_ret|constructor].
  - destruct (All_local_env_tip typed) as [tail decl].
    destruct (ih tail) as [ss [computed sameTail]].
    destruct (direct_declaration_complete settings _ _ _ _ _ decl) as [r [checked same]].
    pose proof (erased := proj1 (direct_context_complete settings Γ Δ tail)).
    exists (r :: ss). split.
    + cbn [trans_local map direct_context].
      eapply direct_bind_some; [exact computed|]. rw erased -map_app.
      eapply direct_bind_some; [exact checked|apply hasdef_ret].
    + constructor; assumption.
Qed.

Lemma direct_named_constructor_complete_sorts kn i u params indices args xs s r raw
    (wfargs : wf_local Σ (params ,,, args))
    (wfindices : wf_local Σ (params ,,, indices))
    (inst : ctx_inst (typing Σ) (params ,,, args) xs (List.rev (lift_context #|args| 0 indices)))
    (typed : typing Σ [] (cstr_canonical u kn i params args xs s) (tSort r))
    (rawargs : raw.(Ast.Env.cstr_args) = trans_local args)
    (rawindices : raw.(Ast.Env.cstr_indices) = map trans xs)
    (rawtype : raw.(Ast.Env.cstr_type) = trans (cstr_canonical u kn i params args xs s))
    (rawarity : raw.(Ast.Env.cstr_arity) = context_assumptions args) :
  exists ss, direct_named_constructor declarations universes valid_sort valid_instance guard
      kn i u (trans_local params) (trans_local indices) raw ↦
    Some {| direct_constructor_checked := raw; direct_constructor_sorts := ss |} /\
    Forall2 (compare_sort Σ Conv) (map decl_sort args) ss.
Proof.
  pose proof (args_view := proj1 (direct_context_complete settings params args wfargs)).
  destruct (direct_context_complete_sorts params args wfargs) as [ss [contexts same]].
  assert (ready : All (direct_ready settings (params ,,, args)) xs).
  { clear -gcc settings inst.
    induction inst as [|na sort A a ts Δ ha tail ih|na sort b A ts Δ tail ih].
    - constructor.
    - constructor; [exact (template_direct_infer_terms_complete settings ha)|exact ih].
    - exact ih. }
  pose proof (indices_view := direct_ready_views settings ready).
  pose proof (type_view := direct_cast_view_typed_erasure settings typed).
  assert (wfcheck : wf_local Σ ((params ,,, args) ,,,
    List.rev (subst_telescope [] 0 (List.rev (lift_context #|args| 0 indices))))).
  { rw subst_telescope_empty List.rev_involutive.
    exact (weakening_wf_local (wfΣ := settings.(direct_complete_environment)) wfindices wfargs). }
  pose proof (arguments := direct_arguments_accepts settings.(direct_complete_environment)
    settings.(direct_complete_injectivity) (direct_complete_heads settings) settings.(direct_complete_normalization)
    settings.(direct_complete_comparison) settings.(direct_complete_translation) settings.(direct_complete_conversion)
    _ _ [] _ _ wfcheck ltac:(now rw subst_telescope_empty)
    (direct_ready_arguments settings ready)).
  destruct (direct_sort_accepts settings.(direct_complete_environment)
    settings.(direct_complete_injectivity) (direct_complete_heads settings) settings.(direct_complete_normalization)
    settings.(direct_complete_comparison) settings.(direct_complete_translation) settings.(direct_complete_conversion)
    _ _ _ _ typed (template_direct_infer_terms_complete settings typed).2)
    as [sort [sorted rest]].
  exists ss. split; [|exact same]. unfold direct_named_constructor.
  eapply direct_bind_some; [now rw rawargs|].
  rw rawargs args_view rawarity.
  change (template_assumptions (trans_local args)) with (direct_context_assumptions (trans_local args)).
  rw direct_context_assumptions_trans eqb_refl.
  eapply direct_bind_some.
  - rw trans_local_length direct_lift_context_trans -map_rev -map_app rawindices.
    exact arguments.
  - eapply direct_bind_some; [now rw rawtype|].
    rw rawtype type_view rawindices indices_view (template_constructor_type_trans _ _ _ _ _ _ s) eqb_refl.
    replace {| Ast.Env.cstr_name := raw.(Ast.Env.cstr_name); Ast.Env.cstr_args := trans_local args;
      Ast.Env.cstr_indices := map trans xs; Ast.Env.cstr_type := trans (cstr_canonical u kn i params args xs s);
      Ast.Env.cstr_arity := context_assumptions args |} with raw.
    + apply hasdef_ret.
    + rw -rawargs -rawindices -rawtype -rawarity. now destruct raw.
Qed.
End Completeness.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (settings : direct_complete_settings Σ).
Local Abbreviation declarations := settings.(direct_complete_declarations).
Local Abbreviation universes := (template_universes Σ).
#[local] Instance sort_block_signatures : direct_signature_backend declarations := settings.(direct_complete_signatures).
#[local] Instance sort_block_backend : template_split_backend declarations universes := settings.(direct_complete_backend).

Theorem direct_block_constructor_complete_sorts kn ninds i u params indices cd s r
    (wfargs : wf_local Σ (params ,,, cd.(cstr_args)))
    (wfindices : wf_local Σ (params ,,, indices))
    (inst : ctx_inst (typing Σ) (params ,,, cd.(cstr_args)) cd.(cstr_indices)
      (List.rev (lift_context #|cd.(cstr_args)| 0 indices)))
    (typed : typing Σ [] cd.(cstr_type) (tSort r))
    (shape : cd.(cstr_type) = cstr_canonical u kn i params cd.(cstr_args) cd.(cstr_indices) s)
    (arity : context_assumptions cd.(cstr_args) = cd.(cstr_arity)) :
  exists ss, direct_block_constructor declarations universes
    settings.(direct_complete_sort) settings.(direct_complete_instance) settings.(direct_complete_guard)
    kn ninds i u (trans_local params) (trans_local indices) (trans_constructor_body kn ninds #|params| u cd) ↦
    Some {| direct_constructor_checked := trans_constructor_body kn ninds #|params| u cd;
      direct_constructor_sorts := ss |} /\
    Forall2 (compare_sort Σ Conv) (map decl_sort cd.(cstr_args)) ss.
Proof.
  destruct (direct_named_constructor_complete_sorts settings kn i u params indices cd.(cstr_args)
    cd.(cstr_indices) s r (direct_named_constructor_erasure cd) wfargs wfindices inst
    ltac:(now rw -shape) eq_refl eq_refl ltac:(cbn; now rw shape) ltac:(cbn; symmetry; exact arity))
    as [ss [computed same]].
  exists ss. split; [|exact same]. unfold direct_block_constructor. rw trans_local_length direct_name_constructor_trans.
  eapply direct_bind_some; [exact computed|].
  cbn [direct_constructor_checked direct_constructor_sorts]. rw direct_abstract_constructor_trans.
  apply hasdef_ret.
Qed.
End Completeness.

Section ListCompleteness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (settings : direct_complete_settings Σ).
Local Abbreviation declarations := settings.(direct_complete_declarations).
Local Abbreviation universes := (template_universes Σ).
#[local] Instance sort_list_signatures : direct_signature_backend declarations := settings.(direct_complete_signatures).
#[local] Instance sort_list_backend : template_split_backend declarations universes := settings.(direct_complete_backend).

Theorem direct_block_constructors_complete_sorts kn ninds i u params indices s cds
    (wfindices : wf_local Σ (params ,,, indices))
    (ready : All (fun cd => wf_local Σ (params ,,, cd.(cstr_args)) *
      ctx_inst (typing Σ) (params ,,, cd.(cstr_args)) cd.(cstr_indices)
        (List.rev (lift_context #|cd.(cstr_args)| 0 indices)) *
      (∑ r, typing Σ [] cd.(cstr_type) (tSort r)) *
      (cd.(cstr_type) = cstr_canonical u kn i params cd.(cstr_args) cd.(cstr_indices) s) *
      (context_assumptions cd.(cstr_args) = cd.(cstr_arity))) cds) :
  exists datas, direct_block_constructors declarations universes
    settings.(direct_complete_sort) settings.(direct_complete_instance) settings.(direct_complete_guard)
    kn ninds i u (trans_local params) (trans_local indices)
    (map (trans_constructor_body kn ninds #|params| u) cds) ↦ Some datas /\
    Forall2 (fun cd data => trans_constructor_body kn ninds #|params| u cd = data.(direct_constructor_checked) /\
      Forall2 (compare_sort Σ Conv) (map decl_sort cd.(cstr_args)) data.(direct_constructor_sorts)) cds datas.
Proof.
  induction ready as [|cd cds [[[[wfargs inst] [r typed]] shape] arity] ready ih].
  - exists []. split; [apply hasdef_ret|constructor].
  - destruct (direct_block_constructor_complete_sorts settings kn ninds i u params indices cd s r
      wfargs wfindices inst typed shape arity) as [ss [computed same]].
    destruct ih as [datas [tail erased]].
    exists ({| direct_constructor_checked := trans_constructor_body kn ninds #|params| u cd;
      direct_constructor_sorts := ss |} :: datas). split.
    + cbn [map direct_block_constructors].
      eapply direct_bind_some; [exact computed|]. eapply direct_bind_some; [exact tail|apply hasdef_ret].
    + constructor; [now split|exact erased].
Qed.
End ListCompleteness.

(** * TemplateStagedHeads *)
Set Default Goal Selector "1".
(** Total inference of inductive heads through staged signatures. Pending
    blocks use the same named inductive nodes and universe instances as PCUIC;
    no completed declaration is fabricated for them. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedSpine PCUICConversionBoundary.
Import PCUICContextSelfInstantiation PCUICUnivSubstitutionConv.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionFoundations TemplateConversionAgreements TemplateDirectCheck TemplateBidirectional TemplateBidirectional TemplateStaged.
Import TemplateDirectConversionModel.
Import ssreflect ssrbool.
Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.
Arguments existT {A P}.

Definition staged_inductive_context inst md id : Ast.Env.context :=
  TemplateBasicAst.map_context (subst_instance inst) (id.(signature_indices) ++ md.(signature_params)).
Definition staged_inductive_head md id ind inst : Ast.term * Ast.term :=
  let Δ := staged_inductive_context inst md id in
  (template_abstract Δ (Ast.mkApps (Ast.tInd ind inst) (template_context_arguments Δ 0)),
   direct_abstract_type Δ (Ast.tSort (subst_instance inst id.(signature_sort)))).
Definition infer_staged_inductive_head ds
    (valid_instance : universes_decl -> Instance.t -> bool) ind inst : option (Ast.term * Ast.term) :=
  match staged_signature ds ind with
  | Some (md,id) => if valid_instance md.(signature_universes) inst
      then Some (staged_inductive_head md id ind inst) else None
  | None => None end.

Lemma staged_inductive_context_trans md id inst :
  staged_inductive_context inst (trans_mutual_signature md) (trans_inductive_signature id) =
    trans_local (ind_telescope md id inst).
Proof.
  unfold staged_inductive_context, ind_telescope.
  cbn [trans_mutual_signature trans_inductive_signature signature_indices signature_params].
  rw trans_local_subst_instance. unfold app_context, trans_local. now rw map_app.
Qed.
Lemma staged_inductive_head_trans md id ind inst s :
  staged_inductive_head (trans_mutual_signature md) (trans_inductive_signature id) ind inst =
    (trans (it_mkLambda_or_LetIn (ind_telescope md id inst) (tSort id.(ind_sort)@[inst]) s
      (tInd ind inst (to_extended_list (ind_telescope md id inst)))),
     trans (it_type_of_lambda_or_LetIn (ind_telescope md id inst)
       (tSort id.(ind_sort)@[inst], s)).1).
Proof.
  unfold staged_inductive_head. rw staged_inductive_context_trans.
  cbn [trans_inductive_signature signature_sort].
  rw template_context_arguments_trans trans_it_mkLambda_or_LetIn. f_equal.
  exact (direct_abstract_type_trans _ (tSort id.(ind_sort)@[inst]) s).
Qed.
Lemma staged_inductive_head_completed md id ind inst :
  staged_inductive_head (completed_mutual_signature md) (completed_inductive_signature id) ind inst =
    direct_inductive_head md id ind inst.
Proof.
  unfold staged_inductive_head, direct_inductive_head, staged_inductive_context, template_inductive_telescope.
  rw List.rev_involutive. reflexivity.
Qed.
Lemma infer_staged_inductive_head_completed ds valid ind inst :
  infer_staged_inductive_head (stage_completed ds) valid ind inst =
    direct_global_head ds valid (Ast.tInd ind inst).
Proof.
  unfold infer_staged_inductive_head, direct_global_head.
  rw -completed_direct_signature_lookup.
  destruct (@direct_signature_lookup ds (completed_direct_signatures ds) ind) as [[md id]|];
    [|reflexivity].
  destruct (valid md.(signature_universes) inst); reflexivity.
Qed.

Section Soundness.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    {declarations : template_staged_declarations}
    (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) declarations)
    (valid_instance : universes_decl -> Instance.t -> bool)
    (valid_instance_spec : forall univs u,
      valid_instance univs u = true <-> consistent_instance_ext Σ univs u).

Lemma staged_inductive_head_sound Γ ind inst md id
    (wfΓ : wf_local Σ Γ) (declared : declared_inductive Σ ind md id)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  let result := staged_inductive_head (trans_mutual_signature md) (trans_inductive_signature id) ind inst in
  ∥ ∑ t A, typing Σ Γ t A * template_adaptation (Ast.tInd ind inst) (trans t) *
      (trans t = result.1) * (trans A = result.2) ∥.
Proof.
  pose (Δ := ind_telescope md id inst).
  pose proof (boundary := conv_boundary_ind_telescope (wfΣ := wfΣ) wfΓ declared consistent).
  pose proof (closed := conv_boundary_ind_telescope (wfΣ := wfΣ) (Γ := []) localenv_nil declared consistent).
  rw app_context_nil_l in closed.
  pose proof (args := ctx_inst_closed_self (wfΣ := wfΣ) closed.1 wfΓ).
  pose (s := Sort.super id.(ind_sort)@[inst]).
  rw (staged_inductive_head_trans _ _ _ _ s). cbn [fst snd].
  apply sq. eexists; eexists. repeat split; try reflexivity.
  - apply (type_annotated_lambda (wfΣ := wfΣ)).
    + eapply type_Ind; [exact boundary.1|exact declared|exact consistent|exact args].
    + apply type_Sort; exact boundary.1 || exact boundary.2.
  - apply adapt_ind_eta. exact (declared_inductive_telescope_closed wfΣ ind md id inst declared).
Qed.

Theorem infer_staged_inductive_head_sound Γ ind inst view A (wfΓ : wf_local Σ Γ) :
  infer_staged_inductive_head declarations valid_instance ind inst = Some (view,A) ->
  ∥ ∑ t T, typing Σ Γ t T * template_adaptation (Ast.tInd ind inst) (trans t) *
    (trans t = view) * (trans T = A) ∥.
Proof.
  unfold infer_staged_inductive_head.
  destruct (staged_signature declarations ind) as [[sm sb]|] eqn:found; [|discriminate].
  destruct (valid_instance sm.(signature_universes) inst) eqn:valid; [|discriminate].
  intro accepted. injection accepted as <- <-.
  destruct (staged_signature_lookup _ _ _ _ _ translated found)
    as [md [id [lookup [selected [-> ->]]]]].
  apply staged_inductive_head_sound; [exact wfΓ| |].
  - apply declared_inductive_from_gen. now split.
  - exact (proj1 (valid_instance_spec _ _) valid).
Qed.

Theorem infer_staged_inductive_head_complete ind inst md id
    (declared : declared_inductive Σ ind md id)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  infer_staged_inductive_head declarations valid_instance ind inst =
    Some (staged_inductive_head (trans_mutual_signature md) (trans_inductive_signature id) ind inst).
Proof.
  pose proof (source := declared_inductive_to_gen (wfΣ := wfΣ) declared).
  unfold infer_staged_inductive_head.
  rw (staged_signature_translation _ _ _ _ _ translated (proj1 source) (proj2 source)).
  cbn [trans_mutual_signature signature_universes].
  now rw (proj2 (valid_instance_spec _ _) consistent).
Qed.
End Soundness.

Definition infer_staged_constructor_head ds
    (valid_instance : universes_decl -> Instance.t -> bool) ind k inst : option (Ast.term * Ast.term) :=
  match staged_constructor ds ind k with
  | Some (md,cd) => if valid_instance md.(Ast.Env.ind_universes) inst
      then Some (direct_constructor_head md cd ind k inst) else None
  | None => None end.
Definition infer_staged_constant ds
    (valid_instance : universes_decl -> Instance.t -> bool) kn inst : option Ast.term :=
  match staged_completed_lookup ds kn with
  | Some (Ast.Env.ConstantDecl cb) =>
      if valid_instance cb.(Ast.Env.cst_universes) inst then Some (subst_instance inst cb.(Ast.Env.cst_type)) else None
  | _ => None end.
Definition infer_staged_global_head ds valid raw : option (Ast.term * Ast.term) :=
  match raw with
  | Ast.tInd ind inst => infer_staged_inductive_head ds valid ind inst
  | Ast.tConstruct ind k inst => infer_staged_constructor_head ds valid ind k inst
  | Ast.tConst kn inst => option_map (fun A => (raw,A)) (infer_staged_constant ds valid kn inst)
  | _ => None end.

Lemma infer_staged_constructor_head_completed ds valid ind k inst :
  infer_staged_constructor_head (stage_completed ds) valid ind k inst =
    direct_global_head ds valid (Ast.tConstruct ind k inst).
Proof. unfold infer_staged_constructor_head, direct_global_head. now rw staged_constructor_agrees. Qed.
Lemma infer_staged_pending_constructor ds valid ind k inst s :
  staged_lookup ds ind.(inductive_mind) = Some (template_pending s) ->
  infer_staged_constructor_head ds valid ind k inst = None.
Proof. intro found. unfold infer_staged_constructor_head. now rw (staged_pending_no_constructor _ _ _ _ found). Qed.

Section GlobalSoundness.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
    {declarations : template_staged_declarations}
    (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) declarations)
    (valid_instance : universes_decl -> Instance.t -> bool)
    (valid_instance_spec : forall univs u,
      valid_instance univs u = true <-> consistent_instance_ext Σ univs u).

Theorem infer_staged_constructor_head_sound Γ ind k inst view A (wfΓ : wf_local Σ Γ) :
  infer_staged_constructor_head declarations valid_instance ind k inst = Some (view,A) ->
  ∥ ∑ t T, typing Σ Γ t T * template_adaptation (Ast.tConstruct ind k inst) (trans t) *
    (trans t = view) * (trans T = A) ∥.
Proof.
  unfold infer_staged_constructor_head.
  destruct (staged_constructor declarations ind k) as [[rm rc]|] eqn:found; [|discriminate].
  destruct (valid_instance rm.(Ast.Env.ind_universes) inst) eqn:valid; [|discriminate].
  intro accepted. injection accepted as <- <-.
  destruct (staged_constructor_lookup _ _ _ _ _ _ translated found)
    as [md [id [cd [lookup [selected [ctor [block <-]]]]]]].
  rw (direct_translated_universes _ _ _ block) in valid.
  apply (direct_constructor_head_sound wfΣ Γ ind k inst md id cd rm wfΓ); [| |exact block].
  - split; [apply declared_inductive_from_gen; now split|exact ctor].
  - exact (proj1 (valid_instance_spec _ _) valid).
Qed.

Theorem infer_staged_constant_sound Γ kn inst A (wfΓ : wf_local Σ Γ) :
  infer_staged_constant declarations valid_instance kn inst = Some A ->
  ∥ ∑ T, typing Σ Γ (tConst kn inst) T * (trans T = A) ∥.
Proof.
  unfold infer_staged_constant.
  destruct (staged_completed_lookup declarations kn) as [[rc|rm]|] eqn:found; try discriminate.
  destruct (valid_instance rc.(Ast.Env.cst_universes) inst) eqn:valid; [|discriminate].
  intro accepted. injection accepted as <-.
  destruct (staged_completed_lookup_translation _ _ _ _ translated found) as [d [source erased]].
  destruct d as [cb|md]; cbn [trans_global_decl] in erased.
  - injection erased as <-. cbn [trans_constant_body Ast.Env.cst_type Ast.Env.cst_universes] in *.
    apply sq. exists (subst_instance inst cb.(cst_type)). split; [|apply trans_subst_instance].
    apply type_Const; [exact wfΓ|apply declared_constant_from_gen; exact source|].
    exact (proj1 (valid_instance_spec _ _) valid).
  - destruct (trans_minductive_body _ _); discriminate.
Qed.

Theorem infer_staged_global_head_sound Γ raw view A (wfΓ : wf_local Σ Γ) :
  infer_staged_global_head declarations valid_instance raw = Some (view,A) ->
  ∥ ∑ t T, typing Σ Γ t T * template_adaptation raw (trans t) *
    (trans t = view) * (trans T = A) ∥.
Proof.
  destruct raw; cbn [infer_staged_global_head]; try discriminate.
  - match goal with |- context [infer_staged_constant _ _ ?name _] => rename name into kn end.
    destruct (infer_staged_constant declarations valid_instance kn u) as [T|] eqn:found; [|discriminate].
    intro accepted. injection accepted as <- <-.
    destruct (infer_staged_constant_sound Γ kn u T wfΓ found) as [[B [typed erased]]].
    apply sq. exists (tConst kn u), B. repeat split; try assumption; try reflexivity. apply adapt_refl.
  - exact (infer_staged_inductive_head_sound wfΣ translated valid_instance valid_instance_spec Γ ind u view A wfΓ).
  - exact (infer_staged_constructor_head_sound Γ ind idx u view A wfΓ).
Qed.
End GlobalSoundness.

Section GlobalCompleteness.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {Σ : global_env_ext} (wfΣ : wf Σ)
    {declarations : template_staged_declarations}
    (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) declarations)
    (valid_instance : universes_decl -> Instance.t -> bool)
    (valid_instance_spec : forall univs u,
      valid_instance univs u = true <-> consistent_instance_ext Σ univs u).

Theorem infer_staged_constant_complete kn inst cb
    (declared : declared_constant Σ kn cb)
    (consistent : consistent_instance_ext Σ cb.(cst_universes) inst) :
  infer_staged_constant declarations valid_instance kn inst = Some (trans (subst_instance inst cb.(cst_type))).
Proof.
  unfold infer_staged_constant.
  rw (staged_constant_translation _ _ _ _ translated (declared_constant_to_gen (wfΣ := wfΣ) declared)).
  cbn [trans_constant_body Ast.Env.cst_universes Ast.Env.cst_type].
  rw (proj2 (valid_instance_spec _ _) consistent). now rw trans_subst_instance.
Qed.

Theorem infer_staged_constructor_head_complete ind k inst md id cd
    (declared : declared_constructor Σ (ind,k) md id cd)
    (consistent : consistent_instance_ext Σ md.(ind_universes) inst) :
  exists rmd, trans_minductive_body ind.(inductive_mind) md = Some rmd /\
    infer_staged_constructor_head declarations valid_instance ind k inst =
    Some (direct_constructor_head rmd
      (trans_constructor_body ind.(inductive_mind) #|md.(ind_bodies)| #|md.(ind_params)|
        (Instance.of_level_instance (abstract_instance md.(ind_universes))) cd) ind k inst).
Proof.
  destruct (declared_constructor_to_gen (wfΣ := wfΣ) declared) as [[lookup position] ctor].
  destruct (staged_constructor_translation _ _ _ _ _ _ _ translated lookup position ctor) as [rmd [block found]].
  exists rmd. split; [exact block|]. unfold infer_staged_constructor_head. rw found.
  rw (direct_translated_universes _ _ _ block) (proj2 (valid_instance_spec _ _) consistent). reflexivity.
Qed.
End GlobalCompleteness.

(** The constructor-checking stage obtains its translation witness directly
    from the completed prefix; it needs no translation of a completed version
    of the pending block. *)
Theorem infer_arities_global_head_sound {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext}
    kn md raw valid_instance
    (wfstage : wf (arities_env Σ kn md))
    (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some raw)
    (valid_instance_spec : forall univs u,
      valid_instance univs u = true <-> consistent_instance_ext (arities_env Σ kn md) univs u)
    Γ term view A (wfΓ : wf_local (arities_env Σ kn md) Γ) :
  infer_staged_global_head (stage_arities raw kn (trans_mutual_signature md)) valid_instance term = Some (view,A) ->
  ∥ ∑ t T, typing (arities_env Σ kn md) Γ t T * template_adaptation term (trans t) *
    (trans t = view) * (trans T = A) ∥.
Proof.
  exact (infer_staged_global_head_sound wfstage (stage_arities_translation _ _ _ _ translated)
    valid_instance valid_instance_spec Γ term view A wfΓ).
Qed.

(** * TemplateStagedDirectCheck *)
Set Default Goal Selector "1".
(** Direct structural checking while a mutual block has only checked arities.
    Pending signatures support type formation; completed declarations alone
    support constructors, projections and elimination. *)
Import PCUICPrimitiveFree.
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICAnnotatedTypingBoundary.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICComputationalNormalSound.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionTwoContexts TemplateStaged TemplateStaged TemplateDirectConversionModel TemplateBidirectional TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectCheckEliminations TemplateDirectCheckCompleteness TemplateDirectCheckCompleteness.
Import Util Partial.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition template_direct_infer_staged ds universes valid_sort valid_instance guard raw Γ :=
  @template_direct_infer_terms (staged_completed_view ds) universes
    (staged_direct_signatures ds) (staged_split_backend ds universes)
    valid_sort valid_instance guard raw Γ.

Inductive staged_direct_certificate {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (ds : template_staged_declarations)
    (levels : LevelSet.t) (constraints : UnivConstraintSet.t) (retro : MetaRocq.Common.Environment.Retroknowledge.t)
    (valid_sort : sort -> bool)
    (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
    (Γ : Ast.Env.context) : Prop :=
| certify_staged_direct_context {cf : checker_flags} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} :
    ∥ wf Σ ∥ -> ∥ Property1 Σ ∥ -> ∥ DeclarativeNeutralInjectivity Σ ∥ -> ∥ RetroknowledgeWellformed Σ ∥ -> ∥ TypingCertificates.DeepNormalizationIn Σ ∥ ->
    ∥ DeclarativeComparisonInjectivity Σ ∥ ->
    ∥ staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds ∥ ->
    levels = global_ext_levels Σ -> constraints = Σ -> retro = Σ.1.(PCUICEnvironment.retroknowledge) ->
    (forall s, valid_sort s = true <-> wf_sort Σ s) ->
    direct_recursive_guard_spec (Σ := Σ) guard ->
    ∥ ∑ Δ, wf_local Σ Δ * (trans_local Δ = Γ) ∥ ->
    staged_direct_certificate ds levels constraints retro valid_sort guard Γ.

Definition staged_direct_domain {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} ds levels constraints retro valid_sort guard raw Γ
    (certificate : staged_direct_certificate ds levels constraints retro valid_sort guard Γ) :
    defined (template_direct_infer_staged ds (template_environment_universes constraints retro (staged_quot_names_of ds))
      valid_sort (direct_instanceb levels constraints) guard raw Γ).
Proof.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    lvs agrees retroEq sorts guarded [context]].
  destruct context as [Δ [wfΔ erased]]. subst Γ levels constraints retro.
  try rw (staged_quot_names_translated _ _ translated).
  exact (template_direct_model_infer_terms_total
    (staged_direct_check_model wfΣ hInj hHeads hNorm hComparison ds translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts
    (direct_instanceb_spec _ _) guard guarded raw Δ wfΔ).
Qed.

Definition infer_template_direct_staged {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} ds levels constraints retro valid_sort guard raw Γ
    (certificate : staged_direct_certificate ds levels constraints retro valid_sort guard Γ) : option Ast.term :=
  value (template_direct_infer_staged ds (template_environment_universes constraints retro (staged_quot_names_of ds))
    valid_sort (direct_instanceb levels constraints) guard raw Γ)
    (staged_direct_domain ds levels constraints retro valid_sort guard raw Γ certificate).

Theorem infer_template_direct_staged_sound {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} ds levels constraints retro valid_sort guard raw Γ certificate A :
  infer_template_direct_staged ds levels constraints retro valid_sort guard raw Γ certificate = Some A ->
  ∥ ∑ (cf : checker_flags) (Σ : global_env_ext) Δ t T,
      All_local_env (lift_typing1 (@typing cf gc Σ)) Δ * (trans_local Δ = Γ) * @typing cf gc Σ Δ t T *
      template_adaptation raw (trans t) * (trans T = A) ∥.
Proof.
  intro accepted. pose proof (computed := proj2 (hasdef_equiv _ _ _) accepted). clear accepted.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    lvs agrees retroEq sorts guarded [context]].
  destruct context as [Δ [wfΔ erased]]. subst Γ levels constraints retro.
  revert computed. try rw (staged_quot_names_translated _ _ translated). intro computed.
  destruct (template_direct_model_infer_terms_sound
    (staged_direct_check_model wfΣ hInj hHeads hNorm hComparison ds translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts
    (direct_instanceb_spec _ _) guard guarded raw Δ A wfΔ computed) as [[t [T [[typed adapted] erasedT]]]].
  apply sq. exists cf, Σ, Δ, t, T. repeat split; assumption || reflexivity.
Qed.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) {hretroW : RetroknowledgeWellformed Σ}
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) ds
  (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds)
  (valid_sort : sort -> bool) (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (sound_guard : direct_recursive_guard_spec (Σ := Σ) guard)
  (complete_guard : direct_recursive_guard_complete (Σ := Σ) guard).

Local Definition staged_direct_settings : direct_complete_settings Σ := {|
  direct_complete_model := staged_direct_check_model wfΣ hInj hHeads hNorm hComparison ds translated;
  direct_complete_sort := valid_sort;
  direct_complete_instance := direct_instanceb (global_ext_levels Σ) Σ;
  direct_complete_sorts := sorts;
  direct_complete_instances := direct_instanceb_spec _ _;
  direct_complete_guard := guard;
  direct_complete_guard_sound := sound_guard;
  direct_complete_guard_total := complete_guard |}.

Theorem template_direct_infer_staged_complete Γ t A (typed : typing Σ Γ t A) :
  exists T, template_direct_infer_staged ds (template_universes Σ)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) guard (trans t) (trans_local Γ) ↦ Some (trans T) /\
    ∥ typing Σ Γ t T ∥.
Proof.
  destruct (template_direct_infer_terms_complete staged_direct_settings typed)
    as [view [T [inferred computed]]].
  exists T. split; assumption.
Qed.

Theorem infer_template_direct_staged_complete Γ t A certificate (typed : typing Σ Γ t A) :
  exists T, infer_template_direct_staged ds (global_ext_levels Σ) Σ Σ.1.(PCUICEnvironment.retroknowledge) valid_sort guard
    (trans t) (trans_local Γ) certificate = Some (trans T) /\ ∥ typing Σ Γ t T ∥.
Proof.
  destruct (template_direct_infer_staged_complete _ _ _ typed) as [T [computed inferred]].
  exists T. split; [|exact inferred].
  unfold infer_template_direct_staged. match goal with |- value _ ?d = _ => generalize d end. rw (staged_quot_names_translated _ _ translated). intro h.
  exact (proj1 (hasdef_equiv _ _ _) computed).
Qed.
(** State the inferred type's agreement explicitly, in addition to its typing
    witness. These annotated terms and their sorts remain under squash. *)
Theorem infer_template_direct_staged_type_agreement Γ t A certificate (typed : typing Σ Γ t A) :
  exists T, infer_template_direct_staged ds (global_ext_levels Σ) Σ Σ.1.(PCUICEnvironment.retroknowledge) valid_sort guard
    (trans t) (trans_local Γ) certificate = Some (trans T) /\
    ∥ ∑ s, typing Σ Γ t T * typing Σ Γ T (tSort s) *
      cumulSpec0 typing Σ Γ Conv T A (tSort s) ∥.
Proof.
  destruct (infer_template_direct_staged_complete _ _ _ certificate typed)
    as [T [computed [inferred]]].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) inferred) as [s sorted].
  exists T. split; [exact computed|].
  apply sq. exists s. split; [now split|].
  exact (ComputationalSoundness.typing_types_comparison wfΣ inferred typed sorted).
Qed.
End Completeness.

(** * TemplateStagedConstructorCheck *)
Set Default Goal Selector "1".
(** Total checking of named constructor fields against a staged signature. *)
Import PCUICPrimitiveFree.
Import utils.
Import config BasicAst UniversesDec Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICSubstitution PCUICConversionBoundary PCUICUnivSubst PCUICCtxInst.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICUnivSubstitutionConv.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionTwoContexts TemplateDirectConversionModel TemplateDirectCheck TemplateDirectCheckEliminations TemplateStaged TemplateStaged PCUICConstructorType PCUICTelescopeType TemplateDirectCheckCompleteness TemplateEnvWalk TemplateBidirectional.
Import Util Partial.
Import ssreflect ssrbool.
Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition staged_prepared_named_constructor ds levels prepared retro valid_sort guard kn i u params indices raw :=
  @direct_named_constructor (staged_completed_view ds) (template_prepared_universes prepared retro (staged_quot_names_of ds))
    (staged_direct_signatures ds) (staged_split_backend ds (template_prepared_universes prepared retro (staged_quot_names_of ds)))
    valid_sort (direct_prepared_instanceb levels prepared) guard kn i u params indices raw.

Definition staged_named_constructor ds levels constraints retro valid_sort guard kn i u params indices raw :=
  let prepared := prepare_universes constraints in
  staged_prepared_named_constructor ds levels prepared retro valid_sort guard kn i u params indices raw.

Inductive staged_constructor_certificate {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (ds : template_staged_declarations)
    (levels : LevelSet.t) (constraints : UnivConstraintSet.t) (retro : MetaRocq.Common.Environment.Retroknowledge.t) (valid_sort : sort -> bool)
    (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
    (kn : kername) (i : nat) (u : Instance.t) (params indices : Ast.Env.context) : Prop :=
| certify_staged_constructor {cf : checker_flags} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} :
    ∥ wf Σ ∥ -> ∥ Property1 Σ ∥ -> ∥ DeclarativeNeutralInjectivity Σ ∥ -> ∥ RetroknowledgeWellformed Σ ∥ -> ∥ TypingCertificates.DeepNormalizationIn Σ ∥ ->
    ∥ DeclarativeComparisonInjectivity Σ ∥ ->
    ∥ staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds ∥ ->
    levels = global_ext_levels Σ -> constraints = Σ -> retro = Σ.1.(PCUICEnvironment.retroknowledge) ->
    (forall s, valid_sort s = true <-> wf_sort Σ s) ->
    direct_recursive_guard_spec (Σ := Σ) guard ->
    ∥ ∑ md id, declared_inductive Σ (mkInd kn i) md id *
      consistent_instance_ext Σ md.(ind_universes) u *
      (trans_local md.(ind_params)@[u] = params) *
      (trans_local id.(ind_indices)@[u] = indices) ∥ ->
    staged_constructor_certificate ds levels constraints retro valid_sort guard kn i u params indices.

Lemma staged_named_constructor_domain {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} ds levels constraints retro valid_sort guard kn i u params indices raw
    (certificate : staged_constructor_certificate ds levels constraints retro valid_sort guard kn i u params indices) :
  defined (staged_named_constructor ds levels constraints retro valid_sort guard kn i u params indices raw).
Proof.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    lvs agrees retroEq sorts guarded [source]].
  destruct source as [md [id [[[declared consistent] parameters] arity_indices]]].
  subst levels constraints retro params indices.
  assert (wfempty : wf_local Σ []) by constructor.
  pose proof (context := (conv_boundary_ind_telescope (wfΣ := wfΣ) wfempty declared consistent).1).
  rw app_context_nil_l /ind_telescope subst_instance_app_ctx in context.
  pose proof (parameters_wf := (All_local_env_app_inv context).1).
  destruct (direct_named_constructor_correct wfΣ hInj hNorm hComparison
    (staged_direct_environment_contract wfΣ ds translated)
    (staged_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison ds translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts (direct_instanceb_spec _ _)
    guard guarded kn i u md.(ind_params)@[u] id.(ind_indices)@[u] id.(ind_sort)@[u] raw parameters_wf context)
    as [result [computed sound]].
  try unfold staged_named_constructor; try unfold staged_prepared_named_constructor; try rw (staged_quot_names_translated _ _ translated).
  destruct computed as [domain computed]. exact domain.
Qed.

Definition check_template_staged_named_constructor {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} ds levels constraints retro valid_sort guard kn i u params indices raw
    (certificate : staged_constructor_certificate ds levels constraints retro valid_sort guard kn i u params indices) :
    option direct_constructor_data :=
  value (staged_named_constructor ds levels constraints retro valid_sort guard kn i u params indices raw)
    (staged_named_constructor_domain ds levels constraints retro valid_sort guard kn i u params indices raw certificate).

Theorem check_template_staged_named_constructor_sound {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} ds levels constraints retro valid_sort guard kn i u params indices raw
    certificate data :
  check_template_staged_named_constructor ds levels constraints retro valid_sort guard kn i u params indices raw certificate = Some data ->
  ∥ ∑ (cf : checker_flags) (Σ : global_env_ext) (md : mutual_inductive_body) (id : one_inductive_body) (cd : constructor_body),
    declared_inductive Σ (mkInd kn i) md id *
    (trans_local md.(ind_params)@[u] = params) * (trans_local id.(ind_indices)@[u] = indices) *
    (cd.(cstr_type) = cstr_canonical u kn i md.(ind_params)@[u] cd.(cstr_args) cd.(cstr_indices) id.(ind_sort)@[u]) *
    (context_assumptions cd.(cstr_args) = cd.(cstr_arity)) *
    @typing cf gc Σ [] cd.(cstr_type)
      (tSort (it_sort_of_prod md.(ind_params)@[u] (it_sort_of_prod cd.(cstr_args) id.(ind_sort)@[u]))) *
    (direct_named_constructor_erasure cd = data.(direct_constructor_checked)) *
    (map decl_sort cd.(cstr_args) = data.(direct_constructor_sorts)) *
    constructor_adaptation template_adaptation raw data.(direct_constructor_checked) ∥.
Proof.
  intro accepted. pose proof (computed := proj2 (hasdef_equiv _ _ _) accepted). clear accepted.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    lvs agrees retroEq sorts guarded [source]].
  destruct source as [md [id [[[declared consistent] parameters] arity_indices]]].
  subst levels constraints retro params indices.
  assert (wfempty : wf_local Σ []) by constructor.
  pose proof (context := (conv_boundary_ind_telescope (wfΣ := wfΣ) wfempty declared consistent).1).
  rw app_context_nil_l /ind_telescope subst_instance_app_ctx in context.
  pose proof (parameters_wf := (All_local_env_app_inv context).1).
  destruct (direct_named_constructor_correct wfΣ hInj hNorm hComparison
    (staged_direct_environment_contract wfΣ ds translated)
    (staged_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison ds translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts (direct_instanceb_spec _ _)
    guard guarded kn i u md.(ind_params)@[u] id.(ind_indices)@[u] id.(ind_sort)@[u] raw parameters_wf context)
    as [result [execution sound]].
  try unfold staged_named_constructor in computed; try unfold staged_prepared_named_constructor in computed; try rw (staged_quot_names_translated _ _ translated) in computed. try unfold staged_named_constructor; try unfold staged_prepared_named_constructor; try rw (staged_quot_names_translated _ _ translated). assert (result = Some data) by (eapply direct_hasdef_unique; [exact execution|exact computed]).
  subst result.
  destruct (direct_named_constructor_formation wfΣ kn i u _ _ md id raw data declared consistent eq_refl eq_refl sound)
    as [[cd [[[[[[[shape arity] wfargs] inst] typed] erased] args_sorts] adapted]]].
  apply sq. exists cf, Σ, md, id, cd. split; [|exact adapted].
  repeat first [assumption | reflexivity | split].
Qed.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) {hretroW : RetroknowledgeWellformed Σ}
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) ds
  (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds)
  (valid_sort : sort -> bool) (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (sound_guard : direct_recursive_guard_spec (Σ := Σ) guard)
  (complete_guard : direct_recursive_guard_complete (Σ := Σ) guard).

Theorem check_template_staged_named_constructor_complete kn i u params indices args xs s r raw
    (wfargs : wf_local Σ (params ,,, args)) (wfindices : wf_local Σ (params ,,, indices))
    (inst : ctx_inst (typing Σ) (params ,,, args) xs (List.rev (lift_context #|args| 0 indices)))
    (typed : typing Σ [] (cstr_canonical u kn i params args xs s) (tSort r))
    (rawargs : raw.(Ast.Env.cstr_args) = trans_local args)
    (rawindices : raw.(Ast.Env.cstr_indices) = map trans xs)
    (rawtype : raw.(Ast.Env.cstr_type) = trans (cstr_canonical u kn i params args xs s))
    (rawarity : raw.(Ast.Env.cstr_arity) = context_assumptions args) certificate :
  exists ss, check_template_staged_named_constructor ds (global_ext_levels Σ) Σ Σ.1.(PCUICEnvironment.retroknowledge) valid_sort guard
    kn i u (trans_local params) (trans_local indices) raw certificate =
    Some {| direct_constructor_checked := raw; direct_constructor_sorts := ss |}.
Proof.
  pose (settings := TemplateDirectConstructorCheck.staged_direct_settings wfΣ hInj hHeads hNorm hComparison
    ds translated valid_sort sorts guard sound_guard complete_guard).
  destruct (direct_named_constructor_complete settings kn i u params indices args xs s r raw
    wfargs wfindices inst typed rawargs rawindices rawtype rawarity) as [ss computed].
  exists ss. try unfold check_template_staged_named_constructor; try (match goal with |- value _ ?d = _ => generalize d end); try unfold staged_named_constructor; try unfold staged_prepared_named_constructor; try rw (staged_quot_names_translated _ _ translated); try intro hdom. exact (proj1 (hasdef_equiv _ _ _) computed).
Qed.
End Completeness.

(** * TemplateStagedBlockConstructors *)
Set Default Goal Selector "1".
(** Total checking of encoded constructor lists against a staged signature. *)
Import PCUICPrimitiveFree.
Import utils.
Import config BasicAst UniversesDec Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICSubstitution PCUICConversionBoundary PCUICUnivSubst PCUICCtxInst.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICUnivSubstitutionConv.
Import PCUICToTemplate.
Import TemplateConversion TemplateConversionTwoContexts TemplateDirectConversionModel TemplateDirectCheck TemplateDirectCheckEliminations TemplateStaged TemplateStaged PCUICConstructorType PCUICTelescopeType TemplateDirectCheckCompleteness TemplateEnvWalk TemplateBidirectional.
Import Util Partial.
Import ssreflect ssrbool.
Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition staged_prepared_block_constructors ds levels prepared retro valid_sort guard kn ninds i u params indices raws :=
  @direct_block_constructors (staged_completed_view ds) (template_prepared_universes prepared retro (staged_quot_names_of ds))
    (staged_direct_signatures ds) (staged_split_backend ds (template_prepared_universes prepared retro (staged_quot_names_of ds)))
    valid_sort (direct_prepared_instanceb levels prepared) guard kn ninds i u params indices raws.

Definition staged_block_constructors ds levels constraints retro valid_sort guard kn ninds i u params indices raws :=
  let prepared := prepare_universes constraints in
  staged_prepared_block_constructors ds levels prepared retro valid_sort guard kn ninds i u params indices raws.

Lemma staged_block_constructors_domain {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} ds levels constraints retro valid_sort guard kn ninds i u params indices raws
    (certificate : staged_constructor_certificate ds levels constraints retro valid_sort guard kn i u params indices) :
  defined (staged_block_constructors ds levels constraints retro valid_sort guard kn ninds i u params indices raws).
Proof.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    lvs agrees retroEq sorts guarded [source]].
  destruct source as [md [id [[[declared consistent] parameters] arity_indices]]].
  subst levels constraints retro params indices.
  assert (wfempty : wf_local Σ []) by constructor.
  pose proof (context := (conv_boundary_ind_telescope (wfΣ := wfΣ) wfempty declared consistent).1).
  rw app_context_nil_l /ind_telescope subst_instance_app_ctx in context.
  pose proof (parameters_wf := (All_local_env_app_inv context).1).
  destruct (direct_block_constructors_correct wfΣ hInj hNorm hComparison
    (staged_direct_environment_contract wfΣ ds translated)
    (staged_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison ds translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts (direct_instanceb_spec _ _)
    guard guarded kn ninds i u md.(ind_params)@[u] id.(ind_indices)@[u] md id raws
    declared consistent eq_refl eq_refl parameters_wf context) as [result [computed sound]].
  try unfold staged_block_constructors; try unfold staged_prepared_block_constructors; try rw (staged_quot_names_translated _ _ translated). destruct computed as [domain computed]. exact domain.
Qed.

Definition check_template_staged_block_constructors {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} ds levels constraints retro valid_sort guard kn ninds i u params indices raws
    (certificate : staged_constructor_certificate ds levels constraints retro valid_sort guard kn i u params indices) :
    option (list direct_constructor_data) :=
  value (staged_block_constructors ds levels constraints retro valid_sort guard kn ninds i u params indices raws)
    (staged_block_constructors_domain ds levels constraints retro valid_sort guard kn ninds i u params indices raws certificate).

Theorem check_template_staged_block_constructors_sound {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} ds levels constraints retro valid_sort guard kn ninds i u params indices raws
    certificate datas :
  check_template_staged_block_constructors ds levels constraints retro valid_sort guard kn ninds i u params indices raws certificate = Some datas ->
  ∥ ∑ (cf : checker_flags) (Σ : global_env_ext) (md : mutual_inductive_body) (id : one_inductive_body),
    declared_inductive Σ (mkInd kn i) md id *
    (trans_local md.(ind_params)@[u] = params) * (trans_local id.(ind_indices)@[u] = indices) *
    All2 (@direct_constructor_evidence cf gc pc pst Σ kn ninds i u md.(ind_params)@[u] id.(ind_indices)@[u] id.(ind_sort)@[u]) raws datas ∥.
Proof.
  intro accepted. pose proof (computed := proj2 (hasdef_equiv _ _ _) accepted). clear accepted.
  destruct certificate as [cf gcc Σ [wfΣ] [hInj] [hHeads] [hretroW] [hNorm] [hComparison] [translated]
    lvs agrees retroEq sorts guarded [source]].
  destruct source as [md [id [[[declared consistent] parameters] arity_indices]]].
  subst levels constraints retro params indices.
  assert (wfempty : wf_local Σ []) by constructor.
  pose proof (context := (conv_boundary_ind_telescope (wfΣ := wfΣ) wfempty declared consistent).1).
  rw app_context_nil_l /ind_telescope subst_instance_app_ctx in context.
  pose proof (parameters_wf := (All_local_env_app_inv context).1).
  destruct (direct_block_constructors_correct wfΣ hInj hNorm hComparison
    (staged_direct_environment_contract wfΣ ds translated)
    (staged_direct_conversion_contract wfΣ hInj hHeads hNorm hComparison ds translated)
    valid_sort (direct_instanceb (global_ext_levels Σ) Σ) sorts (direct_instanceb_spec _ _)
    guard guarded kn ninds i u md.(ind_params)@[u] id.(ind_indices)@[u] md id raws
    declared consistent eq_refl eq_refl parameters_wf context) as [result [execution sound]].
  try unfold staged_block_constructors in computed; try unfold staged_prepared_block_constructors in computed; try rw (staged_quot_names_translated _ _ translated) in computed. try unfold staged_block_constructors; try unfold staged_prepared_block_constructors; try rw (staged_quot_names_translated _ _ translated). assert (result = Some datas) by (eapply direct_hasdef_unique; [exact execution|exact computed]).
  subst result. destruct sound as [sound]. apply sq. exists cf, Σ, md, id.
  repeat first [assumption | reflexivity | split].
Qed.

Section Completeness.
Context {cf : checker_flags} {gc : GuardChecker}{pc:PositivityCriterion}{pst:PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) {hretroW : RetroknowledgeWellformed Σ}
  (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ) ds
  (translated : staged_declarations_translation Σ.1.(PCUICEnvironment.declarations) ds)
  (valid_sort : sort -> bool) (sorts : forall s, valid_sort s = true <-> wf_sort Σ s)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (sound_guard : direct_recursive_guard_spec (Σ := Σ) guard)
  (complete_guard : direct_recursive_guard_complete (Σ := Σ) guard).

Theorem check_template_staged_block_constructors_complete kn ninds i u params indices s cds
    (wfindices : wf_local Σ (params ,,, indices))
    (ready : All (fun cd => wf_local Σ (params ,,, cd.(cstr_args)) *
      ctx_inst (typing Σ) (params ,,, cd.(cstr_args)) cd.(cstr_indices)
        (List.rev (lift_context #|cd.(cstr_args)| 0 indices)) *
      (∑ r, typing Σ [] cd.(cstr_type) (tSort r)) *
      (cd.(cstr_type) = cstr_canonical u kn i params cd.(cstr_args) cd.(cstr_indices) s) *
      (context_assumptions cd.(cstr_args) = cd.(cstr_arity))) cds) certificate :
  exists datas, check_template_staged_block_constructors ds (global_ext_levels Σ) Σ Σ.1.(PCUICEnvironment.retroknowledge) valid_sort guard
    kn ninds i u (trans_local params) (trans_local indices)
    (map (trans_constructor_body kn ninds #|params| u) cds) certificate = Some datas /\
    map direct_constructor_checked datas = map (trans_constructor_body kn ninds #|params| u) cds.
Proof.
  pose (settings := TemplateDirectConstructorCheck.staged_direct_settings wfΣ hInj hHeads hNorm hComparison
    ds translated valid_sort sorts guard sound_guard complete_guard).
  destruct (direct_block_constructors_complete settings kn ninds i u params indices s cds wfindices ready)
    as [datas [computed erased]].
  exists datas. split; [|exact erased]. try unfold check_template_staged_block_constructors; try (match goal with |- value _ ?d = _ => generalize d end); try unfold staged_block_constructors; try unfold staged_prepared_block_constructors; try rw (staged_quot_names_translated _ _ translated); try intro hdom. exact (proj1 (hasdef_equiv _ _ _) computed).
Qed.
End Completeness.
