(* Distributed under the terms of the MIT license. *)
(** Soundness of the direct Template syntactic shortcut. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICAnnotatedSpine PCUICTyping PCUICCumulativitySpec
  PCUICAlphaAdmissible PCUICCases PCUICAnnotatedCumulTyping PCUICAnnotatedTypingUnique PCUICAnnotatedTypingBoundary
  PCUICAnnotatedProjection PCUICConversionBoundary PCUICGlobalEnv PCUICWeakeningEnvTyp
  PCUICCtxInst PCUICEquality PCUICWfUniverses.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalInjectivity PCUICNormalCertificate
  PCUICNormalSound PCUICNormalComplete PCUICUnivSubstitutionConv PCUICAlphaCase
  PCUICComputationalNormalSound PCUICNormalComparisonInduction.
From MetaRocq.PCUIC.Typing Require Import PCUICContextConversionTyp PCUICClosedTyp.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateConversionSpine
  TemplateConversionBinders TemplateConversionComparison TemplateConversionContexts
  TemplateConversionCorrectness TemplateSyntaxEquality
  TemplateElaborationCompleteness TemplateProjectionCompleteness PCUICConversionCongruence
  TemplateConversionReduction TemplateConversionCoherence TemplateFixpointCompleteness
  TemplateBidirectional PCUICSafeConversionComplete TemplateMetadataCompleteness.
From Stdlib Require Import ssreflect ssrbool.
From Equations Require Import Equations.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Lemma template_syntactic_projection_components fuel p p' c c'
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (Ast.tProj p c) (Ast.tProj p' c') = true) :
  p = p' /\ TemplateSyntacticComparison.template_syntax_equal fuel c c' = true.
Proof.
  assert (step : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (Ast.tProj p c) (Ast.tProj p' c') =
    if eqb_template_term (Ast.tProj p c) (Ast.tProj p' c') then true else
      eqb p p' && TemplateSyntacticComparison.template_syntax_equal fuel c c').
  { reflexivity. }
  rw step in accepted. destruct (eqb_template_term _ _) eqn:identical.
  - apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
    injection identical as <- <-. split; [reflexivity|apply template_syntax_equal_refl].
  - apply andb_true_iff in accepted as [projections scrutinees].
    apply ReflectEq.eqb_eq in projections. exact (conj projections scrutinees).
Qed.

Section ProjectionSoundness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

(** Type uniqueness recovers the erased universe instances and parameter
    comparisons from the scrutinees, including dependent parameter lets. *)
Theorem template_projection_heterogeneous_conversion {Γ p u u' pars pars' s s' c c'}
  (scrutinees : template_heterogeneous_conversion Σ Γ c c') :
  template_heterogeneous_conversion Σ Γ
    (tProj p u pars s c) (tProj p u' pars' s' c').
Proof.
  intros T U left right.
  destruct (annotated_projection_inversion left)
    as [md [id [cd [pd [declared [cu [hc [count [walk [sorted [compat retarget]]]]]]]]]]].
  destruct (annotated_projection_inversion right)
    as [md' [id' [cd' [pd' [declared' [cu' [hc' [count' [walk' [sorted' [compat' retarget']]]]]]]]]]].
  destruct (annotated_projection_unique (wfΣ := wfΣ) declared declared')
    as [-> [-> [-> ->]]].
  destruct (scrutinees _ _ hc hc') as [converted_scrutinees].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [r head].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc') as [r' head'].
  destruct (reconstructed_type_conversion wfΣ converted_scrutinees hc') as [q compared_types].
  destruct (property1_ind_injective hInj _ _ _ _ _ _ _ _ _ head head' compared_types)
    as [md0 [id0 [declared0 [instance [instance' [instances arguments]]]]]].
  assert (same : md0 = md' /\ id0 = id').
  { exact (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) (proj1 (proj1 declared')))
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)). }
  destruct same as [-> ->].
  rw (projection_parameter_telescope wfΣ declared' u) in arguments.
  assert (sorts : compare_sort Σ Conv s s').
  { eapply compare_sort_trans; [symmetry; exact compat|].
    eapply compare_sort_trans; [|exact compat'].
    apply (compare_sort_substu _ Conv). exact instances. }
  assert (converted : cumulSpec0 typing Σ Γ Conv
    (tProj p u pars s c) (tProj p u' pars' s' c')
    (subst0 (c :: List.rev pars) pd'.(proj_type)@[u])).
  { eapply cumul_Proj; try eassumption.
    exact (typing_wf_sort wfΣ sorted'). }
  apply sq. exact (conversion_retype wfΣ converted left).
Qed.

Theorem template_syntactic_projection_sound fuel Γ p p' u u' pars pars' s s' c c'
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (tProj p u pars s c)) (trans (tProj p' u' pars' s' c')) = true) :
  template_heterogeneous_conversion Σ Γ
    (tProj p u pars s c) (tProj p' u' pars' s' c').
Proof.
  destruct (template_syntactic_projection_components fuel p p' (trans c) (trans c') accepted)
    as [<- compared].
  apply template_projection_heterogeneous_conversion. exact (smaller Γ c c' compared).
Qed.
End ProjectionSoundness.

Lemma template_syntactic_case_components fuel ci ci' p p' c c' brs brs'
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (Ast.tCase ci p c brs) (Ast.tCase ci' p' c' brs') = true) :
  ci = ci' /\
  TemplateSyntacticComparison.template_syntax_equal fuel c c' = true /\
  TemplateSyntacticComparison.template_syntax_equal fuel p.(Ast.preturn) p'.(Ast.preturn) = true /\
  forallb2 (fun b b' => TemplateSyntacticComparison.template_syntax_equal fuel
    b.(Ast.bbody) b'.(Ast.bbody)) brs brs' = true.
Proof.
  cbn [TemplateSyntacticComparison.template_syntax_equal] in accepted.
  destruct (eqb_template_term _ _) eqn:identical.
  - apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
    injection identical as <- <- <- <-. split; [reflexivity|].
    split; [apply template_syntax_equal_refl|].
    split; [apply template_syntax_equal_refl|].
    induction brs as [|b brs ih]; [reflexivity|].
    cbn [forallb2]. now rw template_syntax_equal_refl ih.
  - cbn [template_surface_step] in accepted.
    repeat rw andb_true_iff in accepted.
    destruct accepted as [[[[[[info params] instances] contexts] returns] scrutinees] branches].
    apply ReflectEq.eqb_eq in info.
    split; [exact info|]. split; [exact scrutinees|]. split; [exact returns|].
    induction brs as [|b brs ih] in brs', branches |- *;
      destruct brs' as [|b' brs']; cbn in branches; try discriminate; [reflexivity|].
    repeat rw andb_true_iff in branches.
    destruct branches as [[branch_contexts body] tail].
    cbn [forallb2]. rw body. cbn. exact (ih _ tail).
Qed.

Section CaseSoundness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Lemma template_case_branch_heterogeneous {Γ ci md id p p' c c' brs brs' T U k cd br br'}
  (left : typing Σ Γ (tCase ci p c brs) T)
  (right : typing Σ Γ (tCase ci p' c' brs') U)
  (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
  (arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
    (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope md id p.(puinst))))
  (declared : declared_constructor Σ (ci.(ci_ind), k) md id cd)
  (judge_left : branch_judgement (Σ := Σ) Γ ci md id p p.(psort)
    (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd br)
  (judge_right : branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
    (case_motive (case_predicate_context ci.(ci_ind) md id p') p') k cd br')
  (bodies : forall Δ, template_heterogeneous_conversion Σ Δ br.(bbody) br'.(bbody)) :
  ∥ cumul_branch (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A) Γ p br br'
    (case_branch_type ci.(ci_ind) md id p br
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p) k cd).2 ∥.
Proof.
  destruct (case_branch_ctx_conv (sq wfΣ) instances declared
    (sq judge_left.1) (sq judge_right.1) (sq judge_left.2.1) (sq judge_right.2.1)
    (sq left) (sq right) (sq arguments)) as [contexts].
  pose proof (moved := context_conversion_typing (wfΣ := wfΣ)
    contexts judge_left.2.1 judge_right.2.2.1).
  pose proof (compared := bodies _ _ _ judge_left.2.2.1 moved).
  exact (branch_comparison_alpha compared (sq judge_left.1) (sq judge_right.1)).
Qed.

Lemma template_case_branches_heterogeneous {Γ ci md id p p' c c' brs brs' T U}
  (left : typing Σ Γ (tCase ci p c brs) T)
  (right : typing Σ Γ (tCase ci p' c' brs') U)
  (instances : cmp_universe_instance (compare_universe Σ Conv) p.(puinst) p'.(puinst))
  (arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
    (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope md id p.(puinst))))
  (declared : declared_inductive Σ ci.(ci_ind) md id)
  (bodies : All2 (fun br br' => forall Δ,
    template_heterogeneous_conversion Σ Δ br.(bbody) br'.(bbody)) brs brs') :
  ∥ ∑ typs, cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A)
    Γ p brs brs' typs ∥.
Proof.
  destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side branches]]]].
  destruct (case_node_data (sq wfΣ) declared (sq right)) as [[hret' [hc' [side' branches']]]].
  destruct (case_branches_declared declared (case_branches_judgements (sq branches))) as [judges].
  destruct (case_branches_judgements (sq branches')) as [judges'].
  assert (walk : forall n ctors bs bs',
    All2i (branch_declared (Σ := Σ) Γ ci md id p p.(psort)
      (case_motive (case_predicate_context ci.(ci_ind) md id p) p)) n ctors bs ->
    All2i (branch_judgement (Σ := Σ) Γ ci md id p' p'.(psort)
      (case_motive (case_predicate_context ci.(ci_ind) md id p') p')) n ctors bs' ->
    All2 (fun br br' => forall Δ,
      template_heterogeneous_conversion Σ Δ br.(bbody) br'.(bbody)) bs bs' ->
    ∥ ∑ typs, cumul_branches (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A)
      Γ p bs bs' typs ∥).
  { intros n ctors bs bs' jl.
    induction jl as [|n cd br ctors bs judge tail ih] in bs' |- *; intros jr pairs.
    - depelim jr. apply sq. exists []. constructor.
    - depelim jr. depelim pairs.
      destruct judge as [hd jleft].
      destruct (template_case_branch_heterogeneous left right instances arguments
        hd jleft b t) as [compared].
      destruct (ih _ jr pairs) as [[typs compared_tail]].
      apply sq. exists ((case_branch_type ci.(ci_ind) md id p br
        (case_motive (case_predicate_context ci.(ci_ind) md id p) p) n cd).2 :: typs).
      constructor; assumption. }
  exact (walk _ _ _ _ judges judges' bodies).
Qed.

Theorem template_case_heterogeneous_conversion {Γ ci p p' c c' brs brs'}
  (scrutinees : template_heterogeneous_conversion Σ Γ c c')
  (returns : forall Δ, template_heterogeneous_conversion Σ Δ p.(preturn) p'.(preturn))
  (branches : All2 (fun br br' => forall Δ,
    template_heterogeneous_conversion Σ Δ br.(bbody) br'.(bbody)) brs brs') :
  template_heterogeneous_conversion Σ Γ (tCase ci p c brs) (tCase ci p' c' brs').
Proof.
  intros T U left right.
  destruct (inversion_tCase (wfΣ := wfΣ) left)
    as [md [id [indices [ps [declared rest]]]]].
  destruct (case_node_data (sq wfΣ) declared (sq left)) as [[hret [hc [side hbr]]]].
  destruct (case_node_data (sq wfΣ) declared (sq right)) as [[hret' [hc' [side' hbr']]]].
  destruct (scrutinees _ _ hc hc') as [converted_scrutinees].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc) as [r head].
  destruct (annotated_typing_boundary (wfΣ := wfΣ) hc') as [r' head'].
  pose proof (compared_types := ComputationalSoundness.typing_types_comparison wfΣ
    (cumul_typing wfΣ _ Conv _ _ _ converted_scrutinees).2 hc' head).
  destruct (property1_ind_injective hInj _ _ _ _ _ _ _ _ _ head head' compared_types)
    as [md0 [id0 [declared0 [instance [instance' [instances arguments]]]]]].
  assert (same : md0 = md /\ id0 = id).
  { exact (declared_inductive_inj
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared)
      (declared_inductive_to_gen (P := lift_typing typing) (wfΣ := wfΣ) declared0)). }
  destruct same as [-> ->].
  assert (typed_arguments : cumul_ctx_inst (typed_cumul (Σ := Σ)) Γ
    (p.(pparams) ++ p.(pindices)) (p'.(pparams) ++ p'.(pindices))
    (List.rev (ind_telescope md id p.(puinst)))).
  { eapply cumul_ctx_inst_impl; [exact arguments|]. intros a b A compared.
    exact (compared, cumul_typing wfΣ _ Conv _ _ _ compared). }
  destruct (case_predicate_ctx_conv (sq wfΣ) instances declared
    (sq left) (sq right) (sq typed_arguments)) as [contexts].
  pose proof (right_return := context_conversion_typing (wfΣ := wfΣ)
    contexts (typing_wf_local hret) hret').
  destruct (returns _ _ _ hret right_return) as [converted_returns].
  pose proof (sorts := sort_of_type_unique wfΣ hNorm hInj
    (cumul_typing wfΣ _ Conv _ _ _ converted_returns).2 right_return).
  pose proof (converted_branches := template_case_branches_heterogeneous
    left right instances typed_arguments declared branches).
  exact (case_frame_conversion (sq wfΣ) instances sorts declared (sq left) (sq right)
    (sq typed_arguments) (sq converted_scrutinees) (sq converted_returns) converted_branches).
Qed.

Theorem template_syntactic_case_sound fuel Γ ci ci' p p' c c' brs brs'
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (tCase ci p c brs)) (trans (tCase ci' p' c' brs')) = true) :
  template_heterogeneous_conversion Σ Γ (tCase ci p c brs) (tCase ci' p' c' brs').
Proof.
  destruct (template_syntactic_case_components fuel ci ci' _ _ _ _ _ _ accepted)
    as [<- [scrutinees [returns branches]]].
  apply template_case_heterogeneous_conversion.
  - exact (smaller Γ c c' scrutinees).
  - intro Δ. exact (smaller Δ p.(preturn) p'.(preturn) returns).
  - induction brs as [|br brs ih] in brs', branches |- *;
      destruct brs' as [|br' brs']; cbn in branches; try discriminate; [constructor|].
    apply andb_true_iff in branches as [body tail].
    constructor; [intro Δ; exact (smaller Δ br.(bbody) br'.(bbody) body)|exact (ih _ tail)].
Qed.
End CaseSoundness.

Section RecursiveSoundness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Definition template_recursive_components Γ (d e : def sort term) : Prop :=
  d.(rarg) = e.(rarg) /\ eq_binder_annot d.(dname) e.(dname) /\
  template_heterogeneous_conversion Σ Γ d.(dtype) e.(dtype) /\
  forall Δ, template_heterogeneous_conversion Σ Δ d.(dbody) e.(dbody).

Lemma template_recursive_block_heterogeneous {Γ ds es}
  (left_context : wf_local Σ (Γ ,,, fix_context ds))
  (left_types : All (on_def_type (lift_typing1 (typing Σ)) Γ) ds)
  (right_types : All (on_def_type (lift_typing1 (typing Σ)) Γ) es)
  (left_bodies : All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds)
  (right_bodies : All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es)
  (components : All2 (template_recursive_components Γ) ds es) :
  ∥ cumul_mfixpoint (fun Δ a b A => cumulSpec0 typing Σ Δ Conv a b A)
    (compare_sort Σ Conv) Γ ds es ∥.
Proof.
  assert (type_relations : ∥ All2 (fun d e =>
    cumulSpec0 typing Σ Γ Conv d.(dtype) e.(dtype) (tSort d.(dsort)) *
    (typing Σ Γ e.(dtype) (tSort d.(dsort)) *
    (eq_binder_annot d.(dname) e.(dname) * compare_sort Σ Conv d.(dsort) e.(dsort)))) ds es ∥).
  { apply All2_sq.
    eapply All2_impl; [exact (All2_All_mix_right right_types (All2_All_mix_left left_types components))|].
    intros d e [[typed_left [rarg [annots [types bodies]]]] typed_right].
    destruct (def_type_typing (sq typed_left)) as [tl].
    destruct (def_type_typing (sq typed_right)) as [tr].
    destruct (types _ _ tl tr) as [compared].
    pose proof (right_at_left := (cumul_typing wfΣ _ Conv _ _ _ compared).2).
    apply sq. exact (compared, (right_at_left, (annots,
      sort_of_type_unique wfΣ hNorm hInj right_at_left tr))). }
  destruct type_relations as [type_relations].
  destruct (recursive_contexts_conv (sq wfΣ) (sq left_context) (sq type_relations)) as [contexts].
  apply All2_sq.
  eapply All2_impl; [exact (All2_All_mix_right right_bodies
    (All2_All_mix_left left_bodies (All2_prod _ _ _ _ type_relations components)))|].
  intros d e [[typed_left [types [rarg [annots [heads bodies]]]]] typed_right].
  destruct (def_body_typing (sq typed_left)) as [bl].
  destruct (def_body_typing (sq typed_right)) as [br].
  pose proof (moved := context_conversion_typing (wfΣ := wfΣ) contexts left_context br).
  destruct (bodies _ _ _ bl moved) as [compared].
  apply sq. exact (types.1, (compared, (rarg, (annots, types.2.2.2)))).
Qed.

Theorem template_recursive_heterogeneous_conversion {Γ ds es k} is_cofix
  (components : All2 (template_recursive_components Γ) ds es) :
  template_heterogeneous_conversion Σ Γ
    (template_recursive_source is_cofix ds k) (template_recursive_source is_cofix es k).
Proof.
  intros T U left right.
  assert (left_context : ∥ wf_local Σ (Γ ,,, fix_context ds) ∥).
  { destruct is_cofix; [exact (cofix_block_context_wf (sq wfΣ) (sq left))|
      exact (fix_block_context_wf (sq wfΣ) (sq left))]. }
  assert (left_data : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) ds *
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context ds) Γ) ds ∥).
  { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) (sq left))|
      exact (fix_block_data (sq wfΣ) (sq left))]. }
  assert (right_data : ∥ All (on_def_type (lift_typing1 (typing Σ)) Γ) es *
    All (on_def_body (lift_typing1 (typing Σ)) (fix_context es) Γ) es ∥).
  { destruct is_cofix; [exact (cofix_block_data (sq wfΣ) (sq right))|
      exact (fix_block_data (sq wfΣ) (sq right))]. }
  destruct left_context as [left_context], left_data as [[lt lb]], right_data as [[rt rb]].
  destruct (template_recursive_block_heterogeneous left_context lt rt lb rb components) as [block].
  apply sq. destruct is_cofix.
  - destruct (inversion_tCoFix (wfΣ := wfΣ) left)
      as [decl [local [guard [selected [types [bodies wf_block]]]]]].
    destruct (inversion_tCoFix (wfΣ := wfΣ) right)
      as [decl' [local' [guard' [selected' [types' [bodies' wf_block']]]]]].
    eapply conversion_retype; [exact wfΣ| |exact left].
    eapply cumul_CoFix; eassumption.
  - destruct (inversion_tFix (wfΣ := wfΣ) left)
      as [decl [local [guard [selected [types [bodies wf_block]]]]]].
    destruct (inversion_tFix (wfΣ := wfΣ) right)
      as [decl' [local' [guard' [selected' [types' [bodies' wf_block']]]]]].
    eapply conversion_retype; [exact wfΣ| |exact left].
    eapply cumul_Fix; eassumption.
Qed.

Lemma template_syntactic_recursive_components fuel Γ ds es
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : forallb2 (template_definition_syntax fuel)
    (map template_erased_definition ds) (map template_erased_definition es) = true) :
  All2 (template_recursive_components Γ) ds es.
Proof.
  induction ds as [|d ds ih] in es, accepted |- *;
    destruct es as [|e es]; cbn [map forallb2] in accepted; try discriminate; [constructor|].
  apply andb_true_iff in accepted as [definition tail].
  change (TemplateSyntacticComparison.template_syntax_equal fuel (trans d.(dtype)) (trans e.(dtype)) &&
    TemplateSyntacticComparison.template_syntax_equal fuel (trans d.(dbody)) (trans e.(dbody)) &&
    eqb d.(rarg) e.(rarg) && eqb d.(dname).(binder_relevance) e.(dname).(binder_relevance) = true) in definition.
  apply andb_true_iff in definition as [prefix names].
  apply andb_true_iff in prefix as [prefix recursive_arguments].
  apply andb_true_iff in prefix as [types bodies].
  apply ReflectEq.eqb_eq in recursive_arguments. apply ReflectEq.eqb_eq in names.
  constructor; [|exact (ih _ tail)].
  split; [exact recursive_arguments|]. split; [exact names|].
  split; [exact (smaller Γ d.(dtype) e.(dtype) types)|].
  intro Δ. exact (smaller Δ d.(dbody) e.(dbody) bodies).
Qed.

Theorem template_syntactic_recursive_sound fuel Γ is_cofix ds es k l
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (trans (template_recursive_source is_cofix ds k))
    (trans (template_recursive_source is_cofix es l)) = true) :
  template_heterogeneous_conversion Σ Γ
    (template_recursive_source is_cofix ds k) (template_recursive_source is_cofix es l).
Proof.
  assert (raw : TemplateSyntacticComparison.template_syntax_equal (S fuel)
    (if is_cofix then Ast.tCoFix (map template_erased_definition ds) k
     else Ast.tFix (map template_erased_definition ds) k)
    (if is_cofix then Ast.tCoFix (map template_erased_definition es) l
     else Ast.tFix (map template_erased_definition es) l) = true).
  { destruct is_cofix; exact accepted. }
  destruct (template_recursive_syntax_components fuel is_cofix _ _ _ _ raw) as [<- definitions].
  apply template_recursive_heterogeneous_conversion.
  exact (template_syntactic_recursive_components fuel Γ ds es smaller definitions).
Qed.
End RecursiveSoundness.

(** Stopped comparisons preserve the outer constructor. Flattened global
    spines need the finer distinction below between ordinary and global apps. *)
Definition template_syntactic_tag (t : Ast.term) : nat :=
  match t with
  | Ast.tRel _ => 0 | Ast.tVar _ => 1 | Ast.tEvar _ _ => 2 | Ast.tSort _ => 3
  | Ast.tCast _ _ _ => 4 | Ast.tProd _ _ _ => 5 | Ast.tLambda _ _ _ => 6
  | Ast.tLetIn _ _ _ _ => 7 | Ast.tApp _ _ => 8 | Ast.tConst _ _ => 9
  | Ast.tInd _ _ => 10 | Ast.tConstruct _ _ _ => 11 | Ast.tCase _ _ _ _ => 12
  | Ast.tProj _ _ => 13 | Ast.tFix _ _ => 14 | Ast.tCoFix _ _ => 15
  | Ast.tInt _ => 16 | Ast.tFloat _ => 17 | Ast.tString _ => 18 | Ast.tArray _ _ _ _ => 19
  end.

Lemma template_syntactic_stopped_tag fuel x y
  (left_stopped : template_surface_step x = None)
  (right_stopped : template_surface_step y = None)
  (accepted : TemplateSyntacticComparison.template_syntax_equal fuel x y = true) :
  template_syntactic_tag x = template_syntactic_tag y.
Proof.
  destruct fuel; cbn [TemplateSyntacticComparison.template_syntax_equal] in accepted;
    destruct (eqb_template_term _ _) eqn:identical; try discriminate.
  all: try solve [apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical;
    now subst y].
  rw left_stopped right_stopped in accepted.
  destruct x, y; cbn in accepted; try discriminate; reflexivity.
Qed.

Lemma template_syntactic_stopped_global fuel x y
  (left_stopped : template_surface_step x = None)
  (right_stopped : template_surface_step y = None)
  (accepted : TemplateSyntacticComparison.template_syntax_equal fuel x y = true) :
  template_global_head x = template_global_head y.
Proof.
  pose proof (same := template_syntactic_stopped_tag _ _ _ left_stopped right_stopped accepted).
  destruct x, y; cbn in same; try discriminate; reflexivity.
Qed.

Lemma template_surface_application_head_stopped h args :
  template_surface_step (Ast.tApp h args) = None -> template_surface_step h = None.
Proof.
  destruct h; try reflexivity; cbn [template_surface_step]; try discriminate.
Qed.

Definition template_ordinary_application (t : Ast.term) : bool :=
  match t with Ast.tApp h _ => negb (template_global_head h) | _ => false end.

Lemma template_syntactic_stopped_application_origin fuel x y
  (left_stopped : template_surface_step x = None)
  (right_stopped : template_surface_step y = None)
  (accepted : TemplateSyntacticComparison.template_syntax_equal fuel x y = true) :
  template_ordinary_application x = template_ordinary_application y.
Proof.
  destruct fuel; cbn [TemplateSyntacticComparison.template_syntax_equal] in accepted;
    destruct (eqb_template_term _ _) eqn:identical; try discriminate.
  all: try solve [apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical; now subst y].
  rw left_stopped right_stopped in accepted.
  destruct x, y; try discriminate accepted; try reflexivity.
  apply andb_true_iff in accepted as [heads arguments].
  unfold template_ordinary_application.
  rw (template_syntactic_stopped_global _ _ _
    (template_surface_application_head_stopped _ _ left_stopped)
    (template_surface_application_head_stopped _ _ right_stopped) heads).
  reflexivity.
Qed.

Section SourceShape.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ).

Lemma template_product_head_not_raw_global {Γ f na sa sb A B}
  (typed : typing Σ Γ f (tProd na sa sb A B)) :
  template_global_head (trans f) = false.
Proof.
  pose proof (not_saturated := template_product_head_not_saturated wfΣ hInj typed).
  destruct f; try reflexivity; try contradiction.
  - cbn [trans Ast.mkApps]. destruct (trans f3); reflexivity.
  - destruct prim as [tag value]. destruct value; reflexivity.
Qed.

(** Typing rules out applying a saturated global node. Consequently the
    raw ordinary-application test recovers the source application shape. *)
Lemma template_source_application_origin {Γ t T} (typed : typing Σ Γ t T) :
  template_ordinary_application (trans t) = isApp t.
Proof.
  destruct t; try reflexivity.
  - lazymatch type of typed with typing _ _ ?subject _ =>
      change (template_ordinary_application (trans subject) = true);
      remember subject as app eqn:source end.
    destruct (decompose_app app) as [f args] eqn:decomposed.
    pose proof (head_not_app := decompose_app_notApp _ _ _ decomposed).
    pose proof (rebuilt := decompose_app_inv decomposed).
    assert (nonempty : args <> []).
    { intro empty. subst args. cbn in rebuilt.
      rw -rebuilt source in head_not_app. discriminate. }
    rw rebuilt in typed |- *.
    pose proof (no_prefix := template_application_spine_no_prefix wfΣ hInj nonempty typed).
    rw (template_trans_application_spine f args head_not_app no_prefix nonempty).
    destruct args as [|a args]; [contradiction|].
    change (typing Σ Γ (mkApps (mkApp a f) args) T) in typed.
    destruct (template_mkApps_components_typed typed) as [[F head] tail].
    cbn [template_ordinary_application].
    rw (template_product_head_not_raw_global (annotated_app_head head)).
    reflexivity.
  - destruct args; reflexivity.
  - destruct args; reflexivity.
  - destruct prim as [tag value]. destruct value; reflexivity.
Qed.
End SourceShape.

Definition template_syntactic_leaf (t : Ast.term) : bool :=
  match t with Ast.tRel _ | Ast.tSort _ | Ast.tConst _ _ => true | _ => false end.

Lemma template_syntactic_leaf_equal fuel x y
  (left_leaf : template_syntactic_leaf x = true)
  (right_leaf : template_syntactic_leaf y = true)
  (accepted : TemplateSyntacticComparison.template_syntax_equal fuel x y = true) : x = y.
Proof.
  destruct x; try discriminate left_leaf.
  all: destruct y; try discriminate right_leaf.
  all: destruct fuel; cbn [TemplateSyntacticComparison.template_syntax_equal] in accepted;
    destruct (eqb_template_term _ _) eqn:identical; try discriminate.
  all: try solve [now apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical].
  all: cbn [template_surface_step] in accepted; try discriminate;
    repeat rw andb_true_iff in accepted;
    repeat match goal with h : _ /\ _ |- _ => destruct h end;
    repeat match goal with h : eqb _ _ = true |- _ => apply ReflectEq.eqb_eq in h end;
    congruence.
Qed.

Section StoppedSoundness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ).

Lemma template_source_supported {Γ t T} (typed : typing Σ Γ t T) :
  match t with tVar _ | tEvar _ _ | tPrim _ => False | _ => True end.
Proof.
  destruct (typing_head_chain typed) as [C [canonical chain]].
  destruct t; try exact I; depelim canonical.
Qed.

Lemma template_syntactic_source_application_sound fuel Γ t u
  (left_app : isApp t = true) (right_app : isApp u = true)
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel) (trans t) (trans u) = true) :
  template_heterogeneous_conversion Σ Γ t u.
Proof.
  destruct (decompose_app t) as [f args] eqn:decomposed.
  destruct (decompose_app u) as [g args'] eqn:decomposed'.
  pose proof (left_head := decompose_app_notApp _ _ _ decomposed).
  pose proof (right_head := decompose_app_notApp _ _ _ decomposed').
  pose proof (left_rebuilt := decompose_app_inv decomposed).
  pose proof (right_rebuilt := decompose_app_inv decomposed').
  assert (left_nonempty : args <> []).
  { intro empty. rw left_rebuilt empty /= in left_app. congruence. }
  assert (right_nonempty : args' <> []).
  { intro empty. rw right_rebuilt empty /= in right_app. congruence. }
  rw left_rebuilt right_rebuilt in accepted |- *.
  exact (template_syntactic_application_sound wfΣ hInj fuel Γ f g args args'
    left_head right_head left_nonempty right_nonempty smaller accepted).
Qed.

(** Assemble all structural families under one predecessor-budget premise.
    Surface contractions and exact erasure are handled by the outer induction. *)
Theorem template_syntactic_stopped_sound fuel Γ t u
  (smaller : forall Δ x y,
    TemplateSyntacticComparison.template_syntax_equal fuel (trans x) (trans y) = true ->
    template_heterogeneous_conversion Σ Δ x y)
  (left_stopped : template_surface_step (trans t) = None)
  (right_stopped : template_surface_step (trans u) = None)
  (accepted : TemplateSyntacticComparison.template_syntax_equal (S fuel) (trans t) (trans u) = true) :
  template_heterogeneous_conversion Σ Γ t u.
Proof.
  intros T U left right.
  pose proof (origins := template_syntactic_stopped_application_origin _ _ _ left_stopped right_stopped accepted).
  rw (template_source_application_origin wfΣ hInj left)
    (template_source_application_origin wfΣ hInj right) in origins.
  destruct (isApp t) eqn:left_app.
  - assert (right_app : isApp u = true) by congruence.
    exact (template_syntactic_source_application_sound fuel Γ t u left_app right_app
      smaller accepted T U left right).
  - assert (right_app : isApp u = false) by congruence.
    pose proof (supported_left := template_source_supported left).
    pose proof (supported_right := template_source_supported right).
    pose proof (tags := template_syntactic_stopped_tag _ _ _ left_stopped right_stopped accepted).
    destruct t; try discriminate left_app; try contradiction.
    all: destruct u; try discriminate right_app; try contradiction.
    all: try solve [eapply (template_syntactic_product_sound wfΣ hInj hNorm); eassumption].
    all: try solve [eapply (template_syntactic_lambda_sound wfΣ hInj hNorm); eassumption].
    all: try solve [eapply (template_syntactic_projection_sound wfΣ hInj); eassumption].
    all: try solve [eapply (template_syntactic_case_sound wfΣ hInj hNorm); eassumption].
    all: try solve [eapply (template_syntactic_inductive_sound wfΣ); eassumption].
    all: try solve [eapply (template_syntactic_constructor_sound wfΣ); eassumption].
    all: try solve [eapply (template_syntactic_recursive_sound wfΣ hInj hNorm fuel Γ false); eassumption].
    all: try solve [eapply (template_syntactic_recursive_sound wfΣ hInj hNorm fuel Γ true); eassumption].
    all: try discriminate left_stopped; try discriminate right_stopped.
    all: cbn [trans template_syntactic_tag Ast.mkApps] in tags; try discriminate tags.
    all: try solve [
      lazymatch type of accepted with
      | TemplateSyntacticComparison.template_syntax_equal ?n ?x ?y = true =>
        pose proof (same := template_syntactic_leaf_equal n x y eq_refl eq_refl accepted)
      end; injection same; intros; subst; apply sq; now apply cumul_Refl].
    all: try solve [
      lazymatch type of left with typing _ _ ?x _ =>
      lazymatch type of right with typing _ _ ?y _ =>
        destruct (template_syntactic_global_components fuel
          (template_origin_head x) (template_origin_head y)
          (map trans (template_origin_prefix x)) (map trans (template_origin_prefix y))
          eq_refl eq_refl accepted) as [impossible _]; discriminate impossible
      end end].
    all: repeat match type of tags with
      | context [map trans ?args] => destruct args; cbn [trans Ast.mkApps map template_syntactic_tag] in tags
      end.
    all: discriminate tags.
Qed.
End StoppedSoundness.

Lemma template_forallb2_mono {X Y} (p q : X -> Y -> bool) xs ys
  (related : forall x y, p x y = true -> q x y = true) :
  forallb2 p xs ys = true -> forallb2 q xs ys = true.
Proof.
  intro checked. apply All2_forallb2.
  eapply All2_impl; [exact (forallb2_All2 checked)|].
  intros x y h. exact (related x y h).
Qed.

Local Ltac template_promote_syntax ih :=
  repeat match goal with h : _ && _ = true |- _ => apply andb_true_iff in h as [? ?] end;
  first [assumption | apply ih; assumption |
    apply andb_true_iff; split; [template_promote_syntax ih | template_promote_syntax ih] |
    match goal with
    | h : forallb2 ?p ?xs ?ys = true |- forallb2 ?q ?xs ?ys = true =>
      eapply (template_forallb2_mono p q xs ys); [intros a b checked; cbn in checked |- *; template_promote_syntax ih |exact h]
    end].

Lemma template_syntax_equal_incr fuel x y :
  TemplateSyntacticComparison.template_syntax_equal fuel x y = true ->
  TemplateSyntacticComparison.template_syntax_equal (S fuel) x y = true.
Proof.
  induction fuel as [|fuel ih] in x, y |- *.
  - cbn [TemplateSyntacticComparison.template_syntax_equal].
    fold TemplateSyntacticComparison.template_syntax_equal.
    destruct (eqb_template_term x y); [reflexivity|discriminate].
  - cbn [TemplateSyntacticComparison.template_syntax_equal].
    fold TemplateSyntacticComparison.template_syntax_equal.
    destruct (eqb_template_term x y); [reflexivity|].
    destruct (template_surface_step x) as [x'|] eqn:left_step; [exact (ih x' y)|].
    destruct (template_surface_step y) as [y'|] eqn:right_step.
    + pose proof (ih x y') as enough.
      cbn [TemplateSyntacticComparison.template_syntax_equal] in enough.
      rw left_step in enough. exact enough.
    + destruct x, y; cbn -[TemplateSyntacticComparison.template_syntax_equal];
      intro checked; try discriminate; template_promote_syntax ih.
Qed.

Lemma template_syntax_equal_monotone lower upper x y (enough : lower <= upper) :
  TemplateSyntacticComparison.template_syntax_equal lower x y = true ->
  TemplateSyntacticComparison.template_syntax_equal upper x y = true.
Proof.
  induction enough; [trivial|]. intro accepted.
  apply template_syntax_equal_incr. exact (IHenough accepted).
Qed.

Lemma template_syntax_equal_eventually fuel x y
  (accepted : TemplateSyntacticComparison.template_syntax_equal fuel x y = true) :
  eventually (fun budget => TemplateSyntacticComparison.template_syntax_equal budget x y = true).
Proof.
  exists fuel. intros budget enough.
  exact (template_syntax_equal_monotone fuel budget x y enough accepted).
Qed.

Section SyntacticSoundness.
Context {cf : checker_flags} {Σ : global_env_ext} (wfΣ : wf Σ)
  (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ)
  (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
  (compatible : annotation_recursive_compatibility (Σ := Σ)).

(** Every successful syntactic shortcut is sound. Normalization remains a
    logical hypothesis; recursive compatibility supports exact erasure
    coherence. The executable shortcut constructs no annotations. *)
Theorem template_syntactic_sound fuel Γ t u
  (accepted : TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u) = true) :
  template_heterogeneous_conversion Σ Γ t u.
Proof.
  induction fuel as [|fuel smaller] in Γ, t, u, accepted |- *.
  - intros A B left right.
    cbn [TemplateSyntacticComparison.template_syntax_equal] in accepted.
    destruct (eqb_template_term _ _) eqn:identical; [|discriminate].
    apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
    exact (typed_erasure_heterogeneous_conversion wfΣ hInj hNorm hComparison
      guards compatible left right identical).
  - intros A B left right.
    pose proof (checked := accepted).
    cbn [TemplateSyntacticComparison.template_syntax_equal] in checked.
    destruct (eqb_template_term _ _) eqn:identical.
    + apply (@ReflectEq.eqb_eq Ast.term template_term_reflect) in identical.
      exact (typed_erasure_heterogeneous_conversion wfΣ hInj hNorm hComparison
        guards compatible left right identical).
    + destruct (template_surface_step (trans t)) as [raw_left|] eqn:left_step.
      * destruct (template_surface_step_sound wfΣ hInj left left_step) as [v [erased converted]].
        rw -erased in checked.
        destruct (smaller Γ v u checked A B (cumul_typing wfΣ _ Conv _ _ _ converted).2 right) as [rest].
        apply sq. eapply cumul_Trans.
        -- exact (typing_closed_context (wfΣ := wfΣ) left).
        -- exact converted.
        -- exact rest.
      * destruct (template_surface_step (trans u)) as [raw_right|] eqn:right_step.
        -- destruct (template_surface_step_sound wfΣ hInj right right_step) as [v [erased converted]].
           rw -erased in checked.
           destruct (smaller Γ t v checked A B left (cumul_typing wfΣ _ Conv _ _ _ converted).2) as [rest].
           pose proof (back := conversion_retype wfΣ (cumul_Sym typing Σ Γ Conv _ _ _ converted)
             (cumul_typing wfΣ _ Conv _ _ _ rest).2).
           apply sq. eapply cumul_Trans.
           ++ exact (typing_closed_context (wfΣ := wfΣ) left).
           ++ exact rest.
           ++ exact back.
        -- exact (template_syntactic_stopped_sound wfΣ hInj hNorm fuel Γ t u
             smaller left_step right_step accepted A B left right).
Qed.

Theorem template_syntactic_certified_agreement declarations universes fuel {Γ t u A s}
  (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
  (sorted : ∥ typing Σ Γ A (tSort s) ∥)
  (accepted : TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u) = true) :
  isconv_template_direct declarations universes fuel (trans_local Γ) (trans A) s
    (trans t) (trans u) = Some true /\
  conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    left right sorted) = true.
Proof.
  split.
  - unfold isconv_template_direct, template_compare, template_compare_with. now rw accepted.
  - apply isconv_term_view_iff. destruct left as [left], right as [right].
    exact (template_syntactic_sound fuel Γ t u accepted A A left right).
Qed.

(** The fast wrapper adds no remaining shortcut obligation to the worker's
    induction premise. In SProp the common typing justifies irrelevance. *)
Theorem template_compare_with_correct fuel later {Γ A s t u answer}
  (left : typing Σ Γ t A) (right : typing Σ Γ u A)
  (sorted : typing Σ Γ A (tSort s))
  (worker : forall b,
    later (trans_local Γ) (trans A) s (trans t) (trans u) = Some b ->
    template_verdict Σ Γ A t u b)
  (computed : template_compare_with fuel later
    (trans_local Γ) (trans A) s (trans t) (trans u) = Some answer) :
  template_verdict Σ Γ A t u answer.
Proof.
  unfold template_compare_with in computed.
  destruct (TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u)) eqn:syntactic.
  - injection computed as <-. split; [intro|intros; reflexivity].
    exact (template_syntactic_sound fuel Γ t u syntactic A A left right).
  - destruct (Sort.is_sprop s) eqn:irrelevant.
    + injection computed as <-. split; [intro|intros; reflexivity].
      apply sq. apply cumul_PI; [exact left|exact right|].
      exists s. split; [exact sorted|]. destruct s; try discriminate irrelevant; reflexivity.
    + exact (worker answer computed).
Qed.

(** Type-directed recursive comparison can use syntactic acceptance even
    before the two inferred types have been compared. The independently
    established input typings suffice for this shortcut. *)
Theorem template_compare_typed_syntactic_correct fuel infer sort_of compare
  {Γ t u T A B s answer}
  (atT : typing Σ Γ t T)
  (left_type : typing Σ Γ t A) (right_type : typing Σ Γ u B)
  (sorted : typing Σ Γ A (tSort s))
  (inferred_left : infer (trans_local Γ) (trans t) = Some (trans A))
  (inferred_right : infer (trans_local Γ) (trans u) = Some (trans B))
  (read_sort : sort_of (trans_local Γ) (trans A) = Some s)
  (types : forall b,
    compare (trans_local Γ) (Ast.tSort s) (Sort.super s) (trans A) (trans B) = Some b ->
    template_verdict Σ Γ (tSort s) A B b)
  (terms : typing Σ Γ u A -> forall b,
    compare (trans_local Γ) (trans A) s (trans t) (trans u) = Some b ->
    template_verdict Σ Γ A t u b)
  (computed : template_compare_typed fuel infer sort_of compare
    (trans_local Γ) (trans t) (trans u) = Some answer) :
  template_verdict Σ Γ T t u answer.
Proof.
  refine (template_compare_typed_correct wfΣ fuel infer sort_of compare atT left_type right_type
    sorted inferred_left inferred_right read_sort _ types terms computed).
  intro syntactic. exact (template_syntactic_sound fuel Γ t u syntactic T B atT right_type).
Qed.

(** An accepted shortcut supplies a stable budget for actual agreement with
    the certified checker. No bound for the recursive worker is required. *)
Theorem template_syntactic_eventual_agreement declarations universes fuel {Γ t u A s}
  (left : ∥ typing Σ Γ t A ∥) (right : ∥ typing Σ Γ u A ∥)
  (sorted : ∥ typing Σ Γ A (tSort s) ∥)
  (accepted : TemplateSyntacticComparison.template_syntax_equal fuel (trans t) (trans u) = true) :
  eventually (fun budget =>
    isconv_template_direct declarations universes budget (trans_local Γ) (trans A) s
      (trans t) (trans u) =
    Some (conversion_answer (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
      left right sorted))).
Proof.
  exists fuel. intros budget enough.
  destruct (template_syntactic_certified_agreement declarations universes budget left right sorted
    (template_syntax_equal_monotone fuel budget (trans t) (trans u) enough accepted))
    as [direct certified]. now rw direct certified.
Qed.
End SyntacticSoundness.
