(** Recursive block variables are named for checking and abstracted again for
    the returned Template declaration. Annotated constructors are witnesses
    under squash, never intermediate runtime values. *)
From MetaRocq.PCUIC Require Import PCUICPrimitiveFree.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICCtxInst.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate
  PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionTwoContexts
  TemplateDirectConversionModel TemplateDirectConstructorCheck TemplateDirectCheck
  TemplateDirectCheckRecursive TemplateDirectCheckCompleteness
  TemplateBlockReadback TemplateIndCheck TemplateEnvWalk TemplateBidirectional
  PCUICConstructorType PCUICTelescopeType.
From Partial Require Import Util Partial.
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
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
