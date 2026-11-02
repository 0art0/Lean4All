(** Constructor fields are checked on Template syntax in the provisional
    environment. The result contains checked Template fields and inferred
    argument sorts, never an annotated PCUIC constructor. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICLiftSubst
  PCUICCtxInst.
From MetaRocq.PCUIC.Typing Require Import PCUICWeakeningTyp.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionFoundations TemplateConversionTwoContexts
  TemplateDirectConversionModel TemplateDirectCheck TemplateDirectCheckArguments
  TemplateDirectCheckCasts TemplateDirectCheckRecursive TemplateDirectCheckAcceptance TemplateDirectCheckCompleteness TemplateDirectDeclarationCheck
  TemplateDirectArityCheck TemplateConstructorReadback TemplateIndCheck TemplateEnvWalk
  PCUICConstructorType PCUICTelescopeType TemplateBidirectional.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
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
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (settings : direct_complete_settings Σ).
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
