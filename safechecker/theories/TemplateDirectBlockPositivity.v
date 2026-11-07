(* Distributed under the terms of the MIT license. *)
(** Positivity of already checked, encoded constructor lists. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICCtxInst PCUICCumulativitySpec PCUICAnnotatedTypingBoundary.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateDirectPositivity TemplateDirectPositivityTotal
  TemplateDirectPositivityCorrectness TemplateDirectPositivityCompleteness
  TemplateDirectConstructorCheck TemplateDirectBlockConstructors TemplateDirectInductiveSorts
  TemplateConversionEnvironmentModel PCUICPositivityStaged PCUICTelescopeType.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool Program.Equality.
From MetaRocq.PCUIC Require Import PCUICPositivityDefault.
From MetaRocq.PCUIC Require Import PCUICWeakeningEnvTyp.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Fixpoint direct_block_positivity declarations kn ninds npars u arities i
    (datas : list direct_constructor_data) : partial bool :=
  match datas with
  | [] => p_ret true
  | data :: rest => p_bind
      (direct_positivity declarations kn u arities
        (positive_constructor_request i
          (direct_name_constructor kn ninds npars u data.(direct_constructor_checked)).(Ast.Env.cstr_type)))
      (fun accepted => if accepted then direct_block_positivity declarations kn ninds npars u arities i rest
        else p_ret false)
  end.

Definition All_uncons {A} {P : A -> Type} {x l} (h : All P (x :: l)) :
  P x × All P l.
Proof. depelim h. split; assumption. Defined.

Definition All_hd {A} {P : A -> Type} {x l} (h : All P (x :: l)) : P x :=
  (All_uncons h).1.
Definition All_tl {A} {P : A -> Type} {x l} (h : All P (x :: l)) : All P l :=
  (All_uncons h).2.


Definition direct_positive_constructor_input {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext)
    kn ninds npars u (cd : constructor_body) (data : direct_constructor_data) : Type :=
  (∑ s, typing Σ [] cd.(cstr_type) (tSort s)) *
  (trans_constructor_body kn ninds npars u cd = data.(direct_constructor_checked)) *
  constructor_spine_shaped cd.(cstr_type).

Section Lists.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : Property1 Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ) (hComparison : DeclarativeComparisonInjectivity Σ)
  {declarations : Ast.Env.global_declarations} (view : template_environment_view Σ declarations)
  (kn : kername) (md : mutual_inductive_body) (ninds npars i : nat).

Theorem direct_block_positivity_correct cds datas
  (inputs : All2 (direct_positive_constructor_input Σ kn ninds npars (abstract_ind_instance md)) cds datas) :
  exists answer,
    direct_block_positivity declarations kn ninds npars (abstract_ind_instance md)
      (map ind_realargs md.(ind_bodies)) i datas ↦ answer /\
    (answer = true -> ∥ All (fun cd => positive_cstr Σ kn md i [] cd.(cstr_type)) cds ∥).
Proof.
  induction inputs as [|cd data cds datas [[[s typed] erased] shaped] inputs ih].
  - exists true. split; [apply hasdef_ret|]. intro. apply sq. constructor.
  - destruct (direct_positivity_typed_total wfΣ hInj hHeads hNorm hComparison view kn (abstract_ind_instance md)
      (map ind_realargs md.(ind_bodies)) [] cd.(cstr_type) s (Some i) typed) as [answer graph].
    cbn [direct_block_positivity]. rw -erased direct_name_constructor_trans.
    cbn [direct_named_constructor_erasure Ast.Env.cstr_type].
    destruct answer.
    + destruct ih as [answer [execution sound]]. exists answer. split.
      * eapply hasdef_bind; [exact (direct_positivity_graph_value _ _ _ _ _ _ graph)|exact execution].
      * intro accepted. destruct (sound accepted) as [positive].
        destruct (direct_positive_constructor_sound wfΣ hInj hHeads hNorm view kn md _ _ _ _ typed shaped graph) as [head].
        apply sq. now constructor.
    + exists false. split.
      * eapply hasdef_bind; [exact (direct_positivity_graph_value _ _ _ _ _ _ graph)|apply hasdef_ret].
      * discriminate.
Qed.

Theorem direct_block_positivity_complete cds datas
  (inputs : All2 (direct_positive_constructor_input Σ kn ninds npars (abstract_ind_instance md)) cds datas)
  (positive : All (fun cd => positive_cstr Σ kn md i [] cd.(cstr_type)) cds) :
  direct_block_positivity declarations kn ninds npars (abstract_ind_instance md)
    (map ind_realargs md.(ind_bodies)) i datas ↦ true.
Proof.
  induction inputs as [|cd data cds datas [[[s typed] erased] shaped] inputs ih]; [apply hasdef_ret|].
  dependent destruction positive.
  cbn [direct_block_positivity]. rw -erased direct_name_constructor_trans.
  eapply hasdef_bind.
  - apply direct_positivity_graph_value. eapply direct_positive_constructor_complete; eassumption.
  - apply ih. assumption.
Qed.
End Lists.

(** The only environment change is in the proof: constructor typing stays
    in the arities environment, while positivity is reflected to the prefix. *)
Theorem direct_block_positivity_prefix {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (Σ : global_env_ext)
    kn md ninds npars i datas cds declarations
    (wfAr : wf (arities_env Σ kn md)) (hInj : Property1 (arities_env Σ kn md)) (hHeads : DeclarativeNeutralInjectivity (arities_env Σ kn md))
    (hNorm : TypingCertificates.DeepNormalizationIn (arities_env Σ kn md))
    (hComparison : DeclarativeComparisonInjectivity (arities_env Σ kn md))
    (view : template_environment_view (arities_env Σ kn md) declarations)
    (inputs : All2 (direct_positive_constructor_input (arities_env Σ kn md)
      kn ninds npars (abstract_ind_instance md)) cds datas) :
  exists answer,
    direct_block_positivity declarations kn ninds npars (abstract_ind_instance md)
      (map ind_realargs md.(ind_bodies)) i datas ↦ answer /\
    (answer = true -> ∥ All (fun cd => positive_cstr Σ kn md i [] cd.(cstr_type)) cds ∥).
Proof.
  destruct (direct_block_positivity_correct wfAr hInj hHeads hNorm hComparison view kn md ninds npars i cds datas inputs)
    as [answer [execution sound]].
  exists answer. split; [exact execution|]. intro accepted. destruct (sound accepted) as [positive].
  clear execution sound. apply sq. induction inputs as [|cd data cds datas [[[s typed] erased] shaped] inputs ih]; [constructor|].
  dependent destruction positive. constructor; [|now apply ih].
  eapply positive_constructor_prefix; [exact wfAr|apply arities_positivity_prefix|exact hInj|exact hHeads|exact hNorm|eassumption|exact typed].
Qed.

Lemma direct_evidence_on_nested_constructor {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (Σ : global_env_ext)
    kn md ninds i body raw data
    (wfAr : wf (arities_env Σ kn md))
    (evidence : direct_constructor_evidence (arities_env Σ kn md)
      kn ninds i (abstract_ind_instance md) md.(ind_params) body.(ind_indices) body.(ind_sort) raw data)
    (relevant : isSortRel body.(ind_sort) body.(ind_relevance))
    (positive : positive_constructor Σ kn md i (constructor_source _ _ _ _ _ _ _ _ _ _ evidence).(cstr_type)) :
  on_constructor (lift_typing typing) Σ kn md i body body.(ind_indices)
    (constructor_source _ _ _ _ _ _ _ _ _ _ evidence)
    (assumption_sorts (constructor_source _ _ _ _ _ _ _ _ _ _ evidence).(cstr_args)).
Proof.
  destruct evidence as [cd shape arity context indices typed readback erased sorts]. cbn in positive |- *.
  refine {| cstr_args_length := arity; cstr_eq := shape; on_ctype := _;
    on_cargs := sorts_local_ctx_of_wf_local _ context; on_cindices := _;
    on_ctype_positive := positive; on_lets_in_type := I |}.
  - split; [exact tt|]. eexists. split; [exact typed|]. constructor; split; [exact I|].
    now rw !relevance_it_sort_of_prod.
  - eapply ctx_inst_impl; [exact indices|]. intros t A termTyped.
    split; [exact termTyped|].
    destruct (annotated_typing_boundary (wfΣ := wfAr) termTyped) as [s sorted].
    exists s. split; [exact sorted|]. constructor; split; exact I.
Qed.

Lemma direct_evidence_on_constructor {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (Σ : global_env_ext)
    kn md ninds i body raw data
    (wfAr : wf (arities_env Σ kn md))
    (evidence : direct_constructor_evidence (arities_env Σ kn md)
      kn ninds i (abstract_ind_instance md) md.(ind_params) body.(ind_indices) body.(ind_sort) raw data)
    (relevant : isSortRel body.(ind_sort) body.(ind_relevance))
    (positive : positive_cstr Σ kn md i [] (constructor_source _ _ _ _ _ _ _ _ _ _ evidence).(cstr_type)) :
  on_constructor (lift_typing typing) Σ kn md i body body.(ind_indices)
    (constructor_source _ _ _ _ _ _ _ _ _ _ evidence)
    (assumption_sorts (constructor_source _ _ _ _ _ _ _ _ _ _ evidence).(cstr_args)).
Proof.
  apply (direct_evidence_on_nested_constructor Σ kn md ninds i body raw data wfAr evidence relevant).
  exact (positive_constructor_is_comparison_nested (cumulSpec0 typing) _ _ _ _ _ _ positive).
Qed.

Lemma direct_constructor_evidence_list {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (Σ : global_env_ext)
    kn md ninds i body raws datas
    (wfAr : wf (arities_env Σ kn md))
    (relevant : isSortRel body.(ind_sort) body.(ind_relevance))
    (evidence : All2 (direct_constructor_evidence (arities_env Σ kn md) kn ninds i
      (abstract_ind_instance md) md.(ind_params) body.(ind_indices) body.(ind_sort)) raws datas) :
  ∑ cds,
    All2 (direct_positive_constructor_input (arities_env Σ kn md) kn ninds #|md.(ind_params)|
      (abstract_ind_instance md)) cds datas *
    All2 (direct_constructor_encoding kn ninds #|md.(ind_params)| (abstract_ind_instance md)) cds datas *
    (All (fun cd => positive_cstr Σ kn md i [] cd.(cstr_type)) cds ->
      on_constructors (lift_typing typing) Σ kn md i body body.(ind_indices) cds
        (map (fun cd => assumption_sorts cd.(cstr_args)) cds)) *
    All2 (TemplateIndCheck.constructor_readback kn ninds md.(ind_params) (abstract_ind_instance md)) raws cds.
Proof.
  induction evidence as [|raw data raws datas head tail [cds [[[inputs encoded] formed] readback]]].
  - exists []. repeat split; constructor.
  - exists (constructor_source _ _ _ _ _ _ _ _ _ _ head :: cds). repeat split.
    + constructor; [|exact inputs]. split; [split|].
      * eexists. exact (constructor_source_typing _ _ _ _ _ _ _ _ _ _ head).
      * exact (constructor_source_erasure _ _ _ _ _ _ _ _ _ _ head).
      * clear -head. destruct head as [cd shape]. cbn. rw shape.
        apply constructor_spine_shaped_it_mkProd_or_LetIn, constructor_spine_shaped_it_mkProd_or_LetIn.
        exact I.
    + constructor; [apply direct_constructor_encoding_evidence|exact encoded].
    + intro positive. constructor.
      * exact (direct_evidence_on_constructor Σ kn md ninds i body raw data wfAr head relevant (All_hd positive)).
      * exact (formed (All_tl positive)).
    + constructor; [exact (constructor_source_readback _ _ _ _ _ _ _ _ _ _ head)|exact readback].
Qed.
