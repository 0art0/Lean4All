From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst UniversesDec Universes.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICIndexedSingleton PCUICCtxInst PCUICCumulativitySpec PCUICAnnotatedTypingBoundary PCUICPositivityDefault PCUICWeakeningEnvTyp PCUICLiftSubst PCUICAstUtils PCUICGlobalEnv PCUICUnivSubst PCUICNestedPositivity PCUICTelescopeWf PCUICWeakeningEnv PCUICWfUniverses PCUICPrimitiveFree.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate PCUICToTemplateVariance.
From MetaRocq.PCUIC Require PCUICEnvUniverses.
From MetaRocq.SafeChecker Require TemplateDirectConstructorCheck TemplateConstructorReadback.
From MetaRocq.PCUIC Require PCUICTelescopeType.
From MetaRocq.SafeChecker Require TemplateDirectPositivity TemplateConversionEnvironmentModel PCUICNestedPositivitySpec TemplateConversion TemplateConversionFoundations.
From MetaRocq.TemplatePCUIC Require TemplateSyntaxEquality.
From MetaRocq.SafeChecker Require TemplateDirectArityCheck TemplateIndCheck TemplateCheckCompleteness TemplateStaged TemplateDirectConversionModel TemplateDirectDeclarationCheck TemplateDirectCheck TemplateDirectEnvCheck.
From MetaRocq.Utils Require PartialFixpoint.
From MetaRocq.SafeChecker Require TemplateConstructorCompleteness TemplateDirectCheckEliminations TemplateDirectCheckCompleteness TemplateConversionTwoContexts.
From Stdlib Require ssreflect ssrbool Program.Equality Lia.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From Partial Require Util Partial PFix.
From MetaRocq.Template Require Ast TemplateBasicAst.
From MetaRocq.PCUIC.Typing Require PCUICWeakeningEnvTyp.

(** * TemplateDirectInductiveSorts *)
(** Elimination and universe checks consume only Template fields and sorts
    produced by the constructor checker. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst UniversesDec Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICIndexedSingleton.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICEnvUniverses TemplateConstructorReadback PCUICTelescopeType TemplateDirectConstructorCheck.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.

#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Fixpoint direct_assumption_sorts (args : Ast.Env.context) (sorts : list sort) : option (list sort) :=
  match args, sorts with
  | [], [] => Some []
  | d :: args, s :: sorts => option_map
      (fun tail => match d.(TemplateBasicAst.decl_body) with None => s :: tail | Some _ => tail end)
      (direct_assumption_sorts args sorts)
  | _, _ => None
  end.

Lemma direct_assumption_sorts_trans args :
  direct_assumption_sorts (trans_local args) (map decl_sort args) = Some (assumption_sorts args).
Proof.
  induction args as [|[na [b|] A s] args ih]; cbn; rw ?ih; reflexivity.
Qed.

Lemma direct_assumption_sorts_mapi args sorts f n :
  direct_assumption_sorts (mapi_rec (fun i d => TemplateBasicAst.map_decl (f i) d) args n) sorts =
  direct_assumption_sorts args sorts.
Proof.
  induction args as [|[na [b|] A] args ih] in n, sorts |- *;
    destruct sorts; cbn; try reflexivity; rw ih; reflexivity.
Qed.

Lemma direct_assumption_sorts_abstract kn ninds npars u args :
  direct_assumption_sorts (abstract_block_context kn ninds npars u (trans_local args))
    (map decl_sort args) = Some (assumption_sorts args).
Proof.
  unfold abstract_block_context, mapi.
  rw direct_assumption_sorts_mapi. apply direct_assumption_sorts_trans.
Qed.

Fixpoint direct_index_position k (indices : list Ast.term) : option nat :=
  match indices with
  | [] => None
  | t :: indices => if match t with Ast.tRel n => Nat.eqb k n | _ => false end then Some 0
      else option_map S (direct_index_position k indices)
  end.

Lemma direct_rel_test_trans k t :
  (match trans t with Ast.tRel n => Nat.eqb k n | _ => false end) =
  (match up_rel_index t with Some n => Nat.eqb k n | None => false end).
Proof.
  induction t; cbn; try reflexivity; try assumption.
  all: try (destruct (trans t3); reflexivity).
  all: try (destruct args; reflexivity).
  destruct prim as [? v]; destruct v; reflexivity.
Qed.

Lemma direct_index_position_trans k indices :
  direct_index_position k (map trans indices) = constructor_index_position k indices.
Proof.
  induction indices as [|t indices ih]; cbn; [reflexivity|].
  rw direct_rel_test_trans ih. reflexivity.
Qed.

Fixpoint direct_fields_recoverable k (args : Ast.Env.context) (indices : list Ast.term) : bool :=
  match args with
  | [] => true
  | d :: args =>
      (match d.(TemplateBasicAst.decl_body) with
       | Some _ => true
       | None => match d.(TemplateBasicAst.decl_name).(binder_relevance) with
         | Irrelevant => true
         | Relevant => match direct_index_position k indices with Some _ => true | None => false end
         end
       end) && direct_fields_recoverable (S k) args indices
  end.

Definition direct_indices_cover (cd : Ast.Env.constructor_body) :=
  direct_fields_recoverable 0 cd.(Ast.Env.cstr_args) cd.(Ast.Env.cstr_indices).

Lemma direct_fields_recoverable_trans k args indices :
  direct_fields_recoverable k (trans_local args) (map trans indices) =
  constructor_arguments_recoverable_from k args indices.
Proof.
  induction args as [|[na [b|] A s] args ih] in k |- *;
    cbn; rw ?ih ?direct_index_position_trans; reflexivity.
Qed.

Lemma direct_indices_cover_trans cd :
  direct_indices_cover (direct_named_constructor_erasure cd) = constructor_arguments_recoverable cd.
Proof. apply direct_fields_recoverable_trans. Qed.

Definition direct_sprop_elimination kelim (ctors : list Ast.Env.constructor_body) : bool :=
  match kelim with
  | None | Some IntoSProp => true
  | Some _ => match ctors with [] => true | [cd] => direct_indices_cover cd | _ => false end
  end.

Lemma direct_sprop_elimination_spec kelim ctors :
  direct_sprop_elimination kelim (map direct_named_constructor_erasure ctors) = true <->
  check_sprop_elimination kelim ctors.
Proof.
  destruct kelim as [[| |]|]; cbn; try tauto.
  all: destruct ctors as [|cd [|cd' ctors]]; cbn; try tauto; try (split; [discriminate|contradiction]);
    change (direct_indices_cover (direct_named_constructor_erasure cd) = true <->
      constructor_indices_cover cd);
    rw direct_indices_cover_trans; apply constructor_arguments_recoverable_spec.
Qed.

Definition direct_prepared_inductive_sorts (prepared : prepared_universes) kelim
    (ctors : list Ast.Env.constructor_body) (sorts : list (list sort)) finite s : bool :=
  (is_allowed_ind_elimination kelim s ||
    match kelim, sorts with None, [] => true | _, _ => false end) &&
  match Sort.to_family s with
  | Sort.fSProp => direct_sprop_elimination kelim ctors
  | Sort.fProp => ind_eliminations_subset kelim (elim_sort_prop_ind finite sorts)
  | Sort.fType => if prepared_constructors_smaller_dec prepared sorts s then true else false
  end.

Definition direct_inductive_sorts constraints :=
  direct_prepared_inductive_sorts (prepare_universes constraints).

Lemma direct_inductive_permission kelim (sorts : list (list sort)) s :
  (is_allowed_ind_elimination kelim s ||
    match kelim, sorts with None, [] => true | _, _ => false end) = true <->
  (is_allowed_ind_elimination kelim s = true \/ (kelim = None /\ sorts = [])).
Proof.
  rw orb_true_iff. destruct kelim, sorts; cbn; intuition congruence.
Qed.

Lemma direct_inductive_sorts_spec {cf : checker_flags} (Σ : global_env_ext)
    kelim ctors sorts finite s :
  direct_inductive_sorts Σ kelim (map direct_named_constructor_erasure ctors) sorts finite s = true <->
  ∥ check_ind_sorts Σ kelim ctors sorts finite s ∥.
Proof.
  unfold direct_inductive_sorts, direct_prepared_inductive_sorts, check_ind_sorts. rw andb_true_iff direct_inductive_permission.
  destruct (Sort.to_family s); cbn.
  - rw direct_sprop_elimination_spec. split.
    + intros [permission allowed]. apply sq. split; constructor; assumption.
    + intros [[[permission] [allowed]]]. split; assumption.
  - split.
    + intros [permission allowed]. apply sq. split; constructor; assumption.
    + intros [[[permission] [allowed]]]. split; assumption.
  - destruct (prepared_constructors_smaller_dec (prepare_universes Σ) sorts s) as [small|large]; split.
    + intros [permission _]. apply sq. split; constructor; assumption.
    + intros [[[permission] [allowed]]]. split; [assumption|reflexivity].
    + intros [_ impossible]. discriminate.
    + intros [[[permission] [allowed]]]. contradiction.
Qed.

Fixpoint direct_constructor_sortss (datas : list direct_constructor_data) : option (list (list sort)) :=
  match datas with
  | [] => Some []
  | data :: datas =>
      match direct_assumption_sorts data.(direct_constructor_checked).(Ast.Env.cstr_args)
        data.(direct_constructor_sorts), direct_constructor_sortss datas with
      | Some sorts, Some tail => Some (sorts :: tail)
      | _, _ => None
      end
  end.

Definition direct_constructor_encoding kn ninds npars u cd data :=
  trans_constructor_body kn ninds npars u cd = data.(direct_constructor_checked) /\
  map decl_sort cd.(cstr_args) = data.(direct_constructor_sorts).

Lemma direct_constructor_sortss_trans kn ninds npars u cds datas
    (erased : All2 (direct_constructor_encoding kn ninds npars u) cds datas) :
  direct_constructor_sortss datas = Some (map (fun cd => assumption_sorts cd.(cstr_args)) cds).
Proof.
  induction erased as [|cd data cds datas [encoded sorts] rest ih]; cbn [direct_constructor_sortss map];
    [reflexivity|].
  rw -encoded -sorts. change
    (match direct_assumption_sorts (abstract_block_context kn ninds npars u (trans_local cd.(cstr_args)))
      (map decl_sort cd.(cstr_args)), direct_constructor_sortss datas with
     | Some ss, Some tail => Some (ss :: tail) | _, _ => None end =
       Some (assumption_sorts cd.(cstr_args) :: map (fun cd => assumption_sorts cd.(cstr_args)) cds)).
  rw direct_assumption_sorts_abstract ih. reflexivity.
Qed.

Lemma direct_constructor_names_trans kn ninds npars u cds datas
    (erased : All2 (direct_constructor_encoding kn ninds npars u) cds datas) :
  map (fun data => direct_name_constructor kn ninds npars u data.(direct_constructor_checked)) datas =
    map direct_named_constructor_erasure cds.
Proof.
  induction erased as [|cd data cds datas [encoded sorts] rest ih]; cbn; [reflexivity|].
  rw -encoded direct_name_constructor_trans ih. reflexivity.
Qed.

Definition direct_prepared_block_sorts kn ninds npars u (prepared : prepared_universes) kelim
    datas finite s : bool :=
  match direct_constructor_sortss datas with
  | None => false
  | Some sorts => direct_prepared_inductive_sorts prepared kelim
      (map (fun data => direct_name_constructor kn ninds npars u data.(direct_constructor_checked)) datas)
      sorts finite s
  end.

Definition direct_block_sorts kn ninds npars u constraints :=
  direct_prepared_block_sorts kn ninds npars u (prepare_universes constraints).

Theorem direct_block_sorts_spec {cf : checker_flags} (Σ : global_env_ext)
    kn ninds npars u kelim cds datas finite s
    (erased : All2 (direct_constructor_encoding kn ninds npars u) cds datas) :
  direct_block_sorts kn ninds npars u Σ kelim datas finite s = true <->
  ∥ check_ind_sorts Σ kelim cds (map (fun cd => assumption_sorts cd.(cstr_args)) cds) finite s ∥.
Proof.
  unfold direct_block_sorts, direct_prepared_block_sorts.
  rw (direct_constructor_sortss_trans _ _ _ _ _ _ erased)
    (direct_constructor_names_trans _ _ _ _ _ _ erased).
  apply direct_inductive_sorts_spec.
Qed.

Lemma direct_constructor_encoding_evidence {pc : PositivityCriterion} {pst : PositivityStable} {cf : checker_flags} {gc : GuardChecker} {Σ : global_env_ext}
    kn ninds i u params indices s raw data
    (evidence : direct_constructor_evidence Σ kn ninds i u params indices s raw data) :
  direct_constructor_encoding kn ninds #|params| u (constructor_source Σ kn ninds i u params indices s raw data evidence) data.
Proof.
  split;
    [exact (constructor_source_erasure Σ kn ninds i u params indices s raw data evidence)|
     exact (constructor_source_sorts Σ kn ninds i u params indices s raw data evidence)].
Qed.

(** * TemplateDirectBlockPositivity *)
Set Default Goal Selector "1".
(** Positivity of already checked, encoded constructor lists. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICCtxInst PCUICCumulativitySpec PCUICAnnotatedTypingBoundary.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalCertificate PCUICNormalInjectivity.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateDirectPositivity TemplateDirectConstructorCheck TemplateConversionEnvironmentModel PCUICNestedPositivitySpec PCUICTelescopeType.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool Program.Equality.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICPositivityDefault.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICWeakeningEnvTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
From MetaRocq.PCUIC.Conversion Require Import PCUICNormalComparisonInduction.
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
  (∑ s, Σ ⨾ [] ⊢ cd.(cstr_type) : tSort s) *
  (trans_constructor_body kn ninds npars u cd = data.(direct_constructor_checked)) *
  constructor_spine_shaped cd.(cstr_type).

Section Lists.
Context {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ) (hInj : DeepTypeCtorInjStatement Σ) (hHeads : DeclarativeNeutralInjectivity Σ)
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
    (wfAr : wf (arities_env Σ kn md)) (hInj : DeepTypeCtorInjStatement (arities_env Σ kn md)) (hHeads : DeclarativeNeutralInjectivity (arities_env Σ kn md))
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
  exact (positive_constructor_is_comparison_nested (convSpec0 typing) _ _ _ _ _ _ positive).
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

(** * TemplateDirectInductiveSortTransport *)
Set Default Goal Selector "1".
(** The checker may infer convertible, rather than syntactically equal, sorts. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes UniversesDec.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICEnvUniverses TemplateDirectConstructorCheck TemplateConstructorReadback PCUICTelescopeType.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".

Lemma direct_eq_sort_propositional constraints s t (same : eq_sort constraints s t) :
  Sort.is_propositional s = Sort.is_propositional t.
Proof. destruct s, t; cbn in *; contradiction || reflexivity. Qed.

Lemma direct_propositional_sorts constraints ss tt
    (same : Forall2 (eq_sort constraints) ss tt) :
  forallb Sort.is_propositional ss = forallb Sort.is_propositional tt.
Proof. induction same; cbn; [reflexivity|now rw (direct_eq_sort_propositional _ _ _ H) IHsame]. Qed.

Lemma direct_prop_elimination_sorts constraints finite ss tt
    (same : Forall2 (Forall2 (eq_sort constraints)) ss tt) :
  elim_sort_prop_ind finite ss = elim_sort_prop_ind finite tt.
Proof.
  destruct same as [|s t ss tt head tail]; [reflexivity|].
  destruct tail; cbn [elim_sort_prop_ind]; [now rw (direct_propositional_sorts _ _ _ head)|reflexivity].
Qed.

Lemma direct_smaller_sorts constraints ss tt s
    (same : Forall2 (Forall2 (eq_sort constraints)) ss tt) :
  check_constructors_smaller constraints ss s -> check_constructors_smaller constraints tt s.
Proof.
  assert (each : forall xs ys, Forall2 (eq_sort constraints) xs ys ->
    Forall (fun x => constructor_arg_smaller constraints x s) xs ->
    Forall (fun y => constructor_arg_smaller constraints y s) ys).
  { intros xs ys related. induction related; intros small; inversion small; subst; constructor.
    - eapply eq_constructor_arg_smaller; eassumption.
    - now apply IHrelated. }
  intros small. induction same as [|x y xs ys head tail ih]; inversion small; subst; constructor.
  - eapply each; eassumption.
  - now apply ih.
Qed.

Lemma direct_sortss_symmetric constraints ss tt :
  Forall2 (Forall2 (eq_sort constraints)) ss tt -> Forall2 (Forall2 (eq_sort constraints)) tt ss.
Proof.
  intros same. induction same; constructor; [|assumption].
  induction H; constructor; [now symmetry|assumption].
Qed.

Lemma direct_inductive_sorts_transport constraints kelim ctors ss tt finite s
    (same : Forall2 (Forall2 (eq_sort constraints)) ss tt) :
  direct_inductive_sorts constraints kelim ctors ss finite s =
  direct_inductive_sorts constraints kelim ctors tt finite s.
Proof.
  assert (empty : match kelim, ss with None, [] => true | _, _ => false end =
    match kelim, tt with None, [] => true | _, _ => false end).
  { destruct same; destruct kelim; reflexivity. }
  unfold direct_inductive_sorts, direct_prepared_inductive_sorts. rw empty.
  destruct (Sort.to_family s); [reflexivity| |].
  - now rw (direct_prop_elimination_sorts _ _ _ _ same).
  - destruct (prepared_constructors_smaller_dec (prepare_universes constraints) ss s) as [left|left],
      (prepared_constructors_smaller_dec (prepare_universes constraints) tt s) as [right|right]; try reflexivity.
    + exfalso. apply right. exact (direct_smaller_sorts _ _ _ _ same left).
    + exfalso. apply left. exact (direct_smaller_sorts _ _ _ _ (direct_sortss_symmetric _ _ _ same) right).
Qed.

Lemma direct_assumption_sorts_compare constraints args ss
    (same : Forall2 (eq_sort constraints) (map decl_sort args) ss) :
  exists tt, direct_assumption_sorts (trans_local args) ss = Some tt /\
    Forall2 (eq_sort constraints) (assumption_sorts args) tt.
Proof.
  induction args as [|[na b A s] args ih] in ss, same |- *; inversion same; subst.
  - exists []. split; [reflexivity|constructor].
  - match goal with H : Forall2 _ (map decl_sort args) ?rest |- _ =>
      destruct (ih rest H) as [tt [computed tail]] end.
    destruct b; cbn [trans_local map direct_assumption_sorts trans_decl assumption_sorts]; rw computed; cbn.
    + exists tt. now split.
    + exists (y :: tt). split; [reflexivity|constructor; assumption].
Qed.

Lemma direct_constructor_sortss_compare constraints kn ninds npars u cds datas
    (same : Forall2 (fun cd data => trans_constructor_body kn ninds npars u cd = data.(direct_constructor_checked) /\
      Forall2 (eq_sort constraints) (map decl_sort cd.(cstr_args)) data.(direct_constructor_sorts)) cds datas) :
  exists sortss, direct_constructor_sortss datas = Some sortss /\
    Forall2 (Forall2 (eq_sort constraints)) (map (fun cd => assumption_sorts cd.(cstr_args)) cds) sortss.
Proof.
  induction same as [|cd data cds datas [erased sorts] same ih].
  - exists []. split; [reflexivity|constructor].
  - destruct ih as [tail [computedTail sameTail]].
    destruct (direct_assumption_sorts_compare _ _ _ sorts) as [head [computed sameHead]].
    exists (head :: tail). split; [|constructor; assumption].
    cbn [direct_constructor_sortss]. rw -erased.
    change (match direct_assumption_sorts
      (abstract_block_context kn ninds npars u (trans_local cd.(cstr_args))) data.(direct_constructor_sorts),
      direct_constructor_sortss datas with Some a, Some b => Some (a :: b) | _, _ => None end = Some (head :: tail)).
    unfold abstract_block_context, mapi. rw direct_assumption_sorts_mapi computed computedTail. reflexivity.
Qed.

Theorem direct_block_sorts_complete_comparison {cf : checker_flags} (Σ : global_env_ext)
    kn ninds npars u kelim cds datas finite s
    (same : Forall2 (fun cd data => trans_constructor_body kn ninds npars u cd = data.(direct_constructor_checked) /\
      Forall2 (eq_sort Σ) (map decl_sort cd.(cstr_args)) data.(direct_constructor_sorts)) cds datas)
    (valid : check_ind_sorts Σ kelim cds (map (fun cd => assumption_sorts cd.(cstr_args)) cds) finite s) :
  direct_block_sorts kn ninds npars u Σ kelim datas finite s = true.
Proof.
  destruct (direct_constructor_sortss_compare _ _ _ _ _ _ _ same) as [sortss [computed sorts]].
  assert (names : map (fun data => direct_name_constructor kn ninds npars u data.(direct_constructor_checked)) datas =
    map direct_named_constructor_erasure cds).
  { clear -same. induction same as [|cd data cds datas [erased _] same ih]; cbn; [reflexivity|].
    now rw -erased direct_name_constructor_trans ih. }
  unfold direct_block_sorts, direct_prepared_block_sorts. rw computed names. fold (direct_inductive_sorts Σ).
  rw -(direct_inductive_sorts_transport _ _ _ _ _ _ _ sorts).
  apply (proj2 (direct_inductive_sorts_spec _ _ _ _ _ _)). now apply sq.
Qed.

(** Completeness up to smaller inferred sorts (TO_REVIEW.md, note 68): the
    erasure forgets lifts, so the checker may infer an argument sort below the
    declared one. The sort check is monotone in the argument sorts. *)
Definition direct_sort_below constraints (s r : sort) := leq_sort constraints r s.

Lemma direct_below_propositional constraints s r (below : direct_sort_below constraints s r) :
  Sort.is_propositional s = Sort.is_propositional r.
Proof.
  apply Bool.eq_iff_eq_true. split; intros h; apply (@leq_prop_is_propositonal constraints _ _ below); exact h.
Qed.

Lemma direct_propositional_sorts_below constraints ss tt
    (below : Forall2 (direct_sort_below constraints) ss tt) :
  forallb Sort.is_propositional ss = forallb Sort.is_propositional tt.
Proof. induction below; cbn; [reflexivity|now rw (direct_below_propositional _ _ _ H) IHbelow]. Qed.

Lemma direct_prop_elimination_sorts_below constraints finite ss tt
    (below : Forall2 (Forall2 (direct_sort_below constraints)) ss tt) :
  elim_sort_prop_ind finite ss = elim_sort_prop_ind finite tt.
Proof.
  destruct below as [|s t ss tt head tail]; [reflexivity|].
  destruct tail; cbn [elim_sort_prop_ind]; [now rw (direct_propositional_sorts_below _ _ _ head)|reflexivity].
Qed.

Lemma direct_smaller_sorts_below constraints ss tt s
    (below : Forall2 (Forall2 (direct_sort_below constraints)) ss tt) :
  check_constructors_smaller constraints ss s -> check_constructors_smaller constraints tt s.
Proof.
  assert (each : forall xs ys, Forall2 (direct_sort_below constraints) xs ys ->
    Forall (fun x => constructor_arg_smaller constraints x s) xs ->
    Forall (fun y => constructor_arg_smaller constraints y s) ys).
  { intros xs ys related. induction related as [|x y xs ys hxy _ ih]; intros small; inversion small; subst; constructor.
    - match goal with h : constructor_arg_smaller _ x s |- _ => destruct h as [prop|leq] end.
      + left. now rw -(direct_below_propositional _ _ _ hxy).
      + right. unfold direct_sort_below in hxy. etransitivity; eassumption.
    - now apply ih. }
  intros small. induction below as [|x y xs ys head tail ih]; inversion small; subst; constructor.
  - eapply each; eassumption.
  - now apply ih.
Qed.

Lemma direct_inductive_sorts_below constraints kelim ctors ss tt finite s
    (below : Forall2 (Forall2 (direct_sort_below constraints)) ss tt) :
  direct_inductive_sorts constraints kelim ctors ss finite s = true ->
  direct_inductive_sorts constraints kelim ctors tt finite s = true.
Proof.
  assert (empty : match kelim, ss with None, [] => true | _, _ => false end =
    match kelim, tt with None, [] => true | _, _ => false end).
  { destruct below; destruct kelim; reflexivity. }
  unfold direct_inductive_sorts, direct_prepared_inductive_sorts. rw empty.
  destruct (Sort.to_family s); [now auto| |].
  - now rw (direct_prop_elimination_sorts_below _ _ _ _ below).
  - destruct (prepared_constructors_smaller_dec (prepare_universes constraints) ss s) as [left|left],
      (prepared_constructors_smaller_dec (prepare_universes constraints) tt s) as [right|right]; try now auto.
    exfalso. apply right. exact (direct_smaller_sorts_below _ _ _ _ below left).
Qed.

Lemma direct_assumption_sorts_below constraints args ss
    (below : Forall2 (direct_sort_below constraints) (map decl_sort args) ss) :
  exists tt, direct_assumption_sorts (trans_local args) ss = Some tt /\
    Forall2 (direct_sort_below constraints) (assumption_sorts args) tt.
Proof.
  induction args as [|[na b A s] args ih] in ss, below |- *; inversion below; subst.
  - exists []. split; [reflexivity|constructor].
  - match goal with H : Forall2 _ (map decl_sort args) ?rest |- _ =>
      destruct (ih rest H) as [tt [computed tail]] end.
    destruct b; cbn [trans_local map direct_assumption_sorts trans_decl assumption_sorts]; rw computed; cbn.
    + exists tt. now split.
    + exists (y :: tt). split; [reflexivity|constructor; assumption].
Qed.

Lemma direct_constructor_sortss_below constraints kn ninds npars u cds datas
    (same : Forall2 (fun cd data => trans_constructor_body kn ninds npars u cd = data.(direct_constructor_checked) /\
      Forall2 (direct_sort_below constraints) (map decl_sort cd.(cstr_args)) data.(direct_constructor_sorts)) cds datas) :
  exists sortss, direct_constructor_sortss datas = Some sortss /\
    Forall2 (Forall2 (direct_sort_below constraints)) (map (fun cd => assumption_sorts cd.(cstr_args)) cds) sortss.
Proof.
  induction same as [|cd data cds datas [erased sorts] same ih].
  - exists []. split; [reflexivity|constructor].
  - destruct ih as [tail [computedTail sameTail]].
    destruct (direct_assumption_sorts_below _ _ _ sorts) as [head [computed sameHead]].
    exists (head :: tail). split; [|constructor; assumption].
    cbn [direct_constructor_sortss]. rw -erased.
    change (match direct_assumption_sorts
      (abstract_block_context kn ninds npars u (trans_local cd.(cstr_args))) data.(direct_constructor_sorts),
      direct_constructor_sortss datas with Some a, Some b => Some (a :: b) | _, _ => None end = Some (head :: tail)).
    unfold abstract_block_context, mapi. rw direct_assumption_sorts_mapi computed computedTail. reflexivity.
Qed.

Theorem direct_block_sorts_complete_below {cf : checker_flags} (Σ : global_env_ext)
    kn ninds npars u kelim cds datas finite s
    (same : Forall2 (fun cd data => trans_constructor_body kn ninds npars u cd = data.(direct_constructor_checked) /\
      Forall2 (direct_sort_below Σ) (map decl_sort cd.(cstr_args)) data.(direct_constructor_sorts)) cds datas)
    (valid : check_ind_sorts Σ kelim cds (map (fun cd => assumption_sorts cd.(cstr_args)) cds) finite s) :
  direct_block_sorts kn ninds npars u Σ kelim datas finite s = true.
Proof.
  destruct (direct_constructor_sortss_below _ _ _ _ _ _ _ same) as [sortss [computed sorts]].
  assert (names : map (fun data => direct_name_constructor kn ninds npars u data.(direct_constructor_checked)) datas =
    map direct_named_constructor_erasure cds).
  { clear -same. induction same as [|cd data cds datas [erased _] same ih]; cbn; [reflexivity|].
    now rw -erased direct_name_constructor_trans ih. }
  unfold direct_block_sorts, direct_prepared_block_sorts. rw computed names. fold (direct_inductive_sorts Σ).
  apply (direct_inductive_sorts_below _ _ _ _ _ _ _ sorts).
  apply (proj2 (direct_inductive_sorts_spec _ _ _ _ _ _)). now apply sq.
Qed.

(** * TemplateDirectProjectionFields *)
Set Default Goal Selector "1".
(** Projection metadata is computed from checked constructor fields.
    Hidden projection annotations are reconstructed only in proofs. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICLiftSubst.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversion TemplateConversionFoundations TemplateSyntaxEquality TemplateDirectArityCheck TemplateIndCheck TemplateCheckCompleteness TemplateDirectConstructorCheck.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConversionFoundations.TemplateConversionTranslation
  TemplateConversionFoundations.TemplateConversionContexts.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Fixpoint direct_smash_context (acc ctx : Ast.Env.context) : Ast.Env.context :=
  match ctx with
  | [] => acc
  | d :: ctx => match d.(TemplateBasicAst.decl_body) with
    | Some b => direct_smash_context (template_subst_context [b] 0 acc) ctx
    | None => direct_smash_context (acc ++ [d]) ctx
    end
  end.

Lemma direct_smash_context_trans acc ctx :
  direct_smash_context (trans_local acc) (trans_local ctx) = trans_local (smash_context acc ctx).
Proof.
  induction ctx as [|[na [b|] A s] ctx ih] in acc |- *; cbn [trans_local map direct_smash_context smash_context].
  - reflexivity.
  - change (direct_smash_context (template_subst_context [trans b] 0 (trans_local acc))
      (trans_local ctx) = trans_local (smash_context (subst_context [b] 0 acc) ctx)).
    rw -(trans_subst_context [b] 0 acc). exact (ih _).
  - change (direct_smash_context (trans_local acc ++ [trans_decl (vass na s A)])
      (trans_local ctx) = trans_local (smash_context (acc ++ [vass na s A]) ctx)).
    specialize (ih (acc ++ [vass na s A])). unfold trans_local in *.
    rw map_app in ih. exact ih.
Qed.

Fixpoint direct_field_projections ind npars k : list Ast.term :=
  match k with
  | 0 => []
  | S k => Ast.tProj (mkProjection ind npars k) (Ast.tRel 0) :: direct_field_projections ind npars k
  end.

Lemma direct_field_projections_trans ind npars u params sorts k :
  direct_field_projections ind npars k = map trans (projs ind npars u params sorts k).
Proof. induction k; cbn; rw ?IHk; reflexivity. Qed.

Definition direct_projection_type kn i npars k (field : Ast.Env.context_decl) : Ast.term :=
  TemplateSyntaxSharing.shared_subst (direct_field_projections (mkInd kn i) npars k) 0
    (TemplateSyntaxSharing.shared_lift 1 k field.(TemplateBasicAst.decl_type)).

Definition direct_projection_field kn i npars params args k (raw : Ast.Env.projection_body) : bool :=
  match nth_error (direct_smash_context [] (args ++ params)) (template_assumptions args - S k) with
  | Some field =>
      eqb (binder_name field.(TemplateBasicAst.decl_name)) (nNamed raw.(Ast.Env.proj_name)) &&
      eqb field.(TemplateBasicAst.decl_name).(binder_relevance) raw.(Ast.Env.proj_relevance) &&
      eqb raw.(Ast.Env.proj_type) (direct_projection_type kn i npars k field)
  | None => false
  end.

Fixpoint direct_projection_fields kn i npars params args k (raws : list Ast.Env.projection_body) : bool :=
  match raws with
  | [] => true
  | raw :: rest => direct_projection_field kn i npars params args k raw &&
      direct_projection_fields kn i npars params args (S k) rest
  end.

Definition direct_projections kn i npars params (indices : Ast.Env.context) permission finite
    (ctors : list Ast.Env.constructor_body) (raws : list Ast.Env.projection_body) : bool :=
  match raws with
  | [] => true
  | _ => match ctors with
    | [cd] => eqb #|indices| 0 && eqb permission (Some IntoAny) && eqb finite BiFinite &&
        eqb #|raws| (template_assumptions cd.(Ast.Env.cstr_args)) &&
        direct_projection_fields kn i npars params cd.(Ast.Env.cstr_args) 0 raws
    | _ => false
    end
  end.

Lemma direct_projection_type_trans kn i npars k u params sorts d :
  direct_projection_type kn i npars k (trans_decl d) =
    trans (subst (projs (mkInd kn i) npars u params sorts k) 0 (lift 1 k d.(decl_type))).
Proof.
  unfold direct_projection_type. rw trans_subst trans_lift -direct_field_projections_trans.
  reflexivity.
Qed.

Lemma direct_projection_field_spec kn i npars params args k raw u sorts :
  direct_projection_field kn i npars (trans_local params) (trans_local args) k raw = true <->
  exists d, (nth_error (field_decls params args) (context_assumptions args - S k) = Some d) /\
    (binder_name d.(decl_name) = nNamed raw.(Ast.Env.proj_name)) /\
    (trans_projection_body (proj_body_of kn i u params args npars sorts k raw) = raw).
Proof.
  unfold direct_projection_field.
  pose proof (direct_context_assumptions_trans args) as count.
  change (template_assumptions (trans_local args) = context_assumptions args) in count.
  rw count.
  replace (trans_local args ++ trans_local params) with (trans_local (args ++ params))
    by (unfold trans_local; apply map_app).
  rw (direct_smash_context_trans [] (args ++ params)).
  unfold trans_local. rw nth_error_map.
  unfold proj_body_of, field_decls.
  destruct (nth_error (smash_context [] (args ++ params)) (context_assumptions args - S k))
    as [d|] eqn:field; cbn [option_map].
  - rw (direct_projection_type_trans kn i npars k u
      (to_extended_list_k (smash_context [] params) 1) sorts d).
    split.
    + intro accepted. apply andb_true_iff in accepted as [both ty].
      apply andb_true_iff in both as [name relevance].
      apply eqb_eq in name. apply eqb_eq in relevance. apply eqb_eq in ty.
      exists d. split; [reflexivity|]. split; [exact name|].
      destruct raw as [rn rr rt]. cbn in *. subst. reflexivity.
    + intros [d' [same [name erased]]]. injection same as <-.
      pose proof (f_equal Ast.Env.proj_relevance erased) as relevance.
      pose proof (f_equal Ast.Env.proj_type erased) as ty.
      cbn [trans_projection_body PE.proj_relevance PE.proj_type Ast.Env.proj_relevance Ast.Env.proj_type] in relevance, ty.
      change (((binder_name d.(decl_name) == nNamed raw.(Ast.Env.proj_name)) &&
        (d.(decl_name).(binder_relevance) == raw.(Ast.Env.proj_relevance))) &&
        (raw.(Ast.Env.proj_type) == trans (subst (projs (mkInd kn i) npars u
          (to_extended_list_k (smash_context [] params) 1) sorts k) 0 (lift 1 k d.(decl_type)))) = true).
      rw name -relevance -ty !eqb_refl. reflexivity.
  - split; [discriminate|intros [d [bad _]]; discriminate bad].
Qed.

Lemma direct_projection_fields_nth kn i npars params args raws k :
  direct_projection_fields kn i npars params args k raws = true <->
  forall j raw, nth_error raws j = Some raw ->
    direct_projection_field kn i npars params args (k + j) raw = true.
Proof.
  induction raws as [|raw raws ih] in k |- *.
  - split; [intros _ [|j] p bad; discriminate bad|reflexivity].
  - cbn [direct_projection_fields]. split.
    + intro checked. apply andb_true_iff in checked as [head tail].
      intros [|j] p found.
      * cbn in found. injection found as <-. now rw Nat.add_0_r.
      * cbn in found. rw Nat.add_succ_r. exact (proj1 (ih (S k)) tail j p found).
    + intro all. apply andb_true_iff. split.
      * specialize (all 0 raw eq_refl). now rw Nat.add_0_r in all.
      * apply (proj2 (ih (S k))). intros j p found.
        specialize (all (S j) p found). now rw Nat.add_succ_r in all.
Qed.

Lemma direct_projection_fields_erasure kn i npars params args raws u sorts k
    (checked : direct_projection_fields kn i npars (trans_local params) (trans_local args) k raws = true) :
  map trans_projection_body (mapi_rec (proj_body_of kn i u params args npars sorts) raws k) = raws.
Proof.
  induction raws as [|raw raws ih] in k, checked |- *; [reflexivity|].
  cbn [direct_projection_fields] in checked. apply andb_true_iff in checked as [head tail].
  destruct (proj1 (direct_projection_field_spec kn i npars params args k raw u sorts) head)
    as [d [field [name erased]]].
  cbn [mapi_rec map]. rw erased. f_equal. exact (ih _ tail).
Qed.

Lemma direct_projection_field_name kn i npars params args k raw
    (checked : direct_projection_field kn i npars (trans_local params) (trans_local args) k raw = true) :
  {d & (nth_error (field_decls params args) (context_assumptions args - S k) = Some d) *
    (binder_name d.(decl_name) = nNamed raw.(Ast.Env.proj_name))}.
Proof.
  destruct (nth_error (field_decls params args) (context_assumptions args - S k)) as [d|] eqn:field.
  - exists d. split; [reflexivity|].
    destruct (proj1 (direct_projection_field_spec kn i npars params args k raw [] []) checked)
      as [d' [found [name _]]]. rw field in found. injection found as <-. exact name.
  - exfalso.
    destruct (proj1 (direct_projection_field_spec kn i npars params args k raw [] []) checked)
      as [d' [found _]]. rw field in found. discriminate found.
Qed.

Lemma direct_projection_field_complete m body cd kn i k p
    (checked : on_projection m body kn i cd k p) :
  direct_projection_field kn i m.(ind_npars) (trans_local m.(ind_params))
    (trans_local cd.(cstr_args)) k (trans_projection_body p) = true.
Proof.
  apply (proj2 (direct_projection_field_spec kn i m.(ind_npars) m.(ind_params)
    cd.(cstr_args) k (trans_projection_body p) (abstract_ind_instance m) (map proj_sort body.(ind_projs)))).
  unfold on_projection in checked.
  destruct (nth_error (smash_context [] (cd.(cstr_args) ++ m.(ind_params)))
    (context_assumptions cd.(cstr_args) - S k)) as [d|] eqn:field; [|contradiction].
  destruct checked as [name ty sorted relevance].
  exists d. split; [exact field|]. split; [exact name|].
  unfold proj_body_of, field_decls. rw field. unfold trans_projection_body. cbn.
  rw -relevance ty. reflexivity.
Qed.

Definition direct_source_projections m kn i ctors raws : list projection_body :=
  match ctors with
  | [cd] => proj_bodies kn i (abstract_ind_instance m) m.(ind_params)
      cd.(cstr_args) m.(ind_npars) raws
  | _ => []
  end.

Lemma direct_projections_sound m body kn i indices raws
    (generated : body.(ind_projs) = direct_source_projections m kn i body.(ind_ctors) raws)
    (checked : direct_projections kn i m.(ind_npars) (trans_local m.(ind_params))
      (trans_local indices) body.(ind_kelim) m.(ind_finite)
      (map direct_named_constructor_erasure body.(ind_ctors)) raws = true) :
  ∥ (match body.(ind_projs), body.(ind_ctors) return Type with
      | [], _ => unit
      | _, [cd] => on_projections m kn i body indices cd
      | _, _ => Empty_set
      end) * (map trans_projection_body body.(ind_projs) = raws) ∥.
Proof.
  destruct raws as [|raw raws].
  - assert (empty : body.(ind_projs) = []).
    { rw generated. destruct body.(ind_ctors) as [|cd [|cd' cds]]; reflexivity. }
    apply sq. rw empty. split; [exact tt|reflexivity].
  - destruct body.(ind_ctors) as [|cd [|cd' cds]] eqn:ctors;
      cbn [map direct_projections] in checked; try discriminate checked.
    apply andb_true_iff in checked as [checks fields].
    apply andb_true_iff in checks as [checks count].
    apply andb_true_iff in checks as [checks finite].
    apply andb_true_iff in checks as [no_indices permission].
    apply eqb_eq in no_indices. apply eqb_eq in permission. apply eqb_eq in count.
    apply eqb_eq in finite.
    rw trans_local_length in no_indices.
    change (#|raw :: raws| = direct_context_assumptions (trans_local cd.(cstr_args))) in count.
    rw direct_context_assumptions_trans in count.
    cbn [direct_source_projections] in generated.
    pose proof (direct_projection_fields_erasure kn i m.(ind_npars) m.(ind_params)
      cd.(cstr_args) (raw :: raws) (abstract_ind_instance m)
      (proj_sorts m.(ind_params) cd.(cstr_args) #|raw :: raws|) 0 fields) as erased.
    change (map trans_projection_body (proj_bodies kn i (abstract_ind_instance m)
      m.(ind_params) cd.(cstr_args) m.(ind_npars) (raw :: raws)) = raw :: raws) in erased.
    assert (valid : on_projections m kn i body indices cd).
    { apply (generated_projections_correct m body cd kn i indices (raw :: raws));
        try assumption.
      - rw ctors. reflexivity.
      - intros k p found. apply (direct_projection_field_name kn i m.(ind_npars)
          m.(ind_params) cd.(cstr_args) k p).
        exact (proj1 (direct_projection_fields_nth kn i m.(ind_npars)
          (trans_local m.(ind_params)) (trans_local cd.(cstr_args)) (raw :: raws) 0) fields k p found). }
    apply sq. split.
    + destruct body.(ind_projs); [exact tt|exact valid].
    + rw generated. exact erased.
Qed.

Lemma direct_projections_complete m body kn i indices
    (checked : match body.(ind_projs), body.(ind_ctors) return Type with
      | [], _ => unit
      | _, [cd] => on_projections m kn i body indices cd
      | _, _ => Empty_set
      end) :
  direct_projections kn i m.(ind_npars) (trans_local m.(ind_params)) (trans_local indices)
    body.(ind_kelim) m.(ind_finite) (map direct_named_constructor_erasure body.(ind_ctors))
    (map trans_projection_body body.(ind_projs)) = true.
Proof.
  destruct body.(ind_projs) as [|p ps] eqn:projs; [reflexivity|].
  destruct body.(ind_ctors) as [|cd [|cd' cds]] eqn:ctors; try contradiction.
  destruct checked as [one no_indices permission finite count fields].
  cbn [map direct_projections].
  rw trans_local_length no_indices permission finite !eqb_refl.
  change ((#|map trans_projection_body (p :: ps)| == direct_context_assumptions (trans_local cd.(cstr_args))) &&
    direct_projection_fields kn i m.(ind_npars) (trans_local m.(ind_params))
      (trans_local cd.(cstr_args)) 0 (map trans_projection_body (p :: ps)) = true).
  rw length_map direct_context_assumptions_trans -count projs eqb_refl.
  cbn [andb]. apply (proj2 (direct_projection_fields_nth kn i m.(ind_npars)
    (trans_local m.(ind_params)) (trans_local cd.(cstr_args)) (map trans_projection_body (p :: ps)) 0)).
  intros k raw found. rw nth_error_map in found.
  destruct (nth_error (p :: ps) k) as [src|] eqn:position; cbn in found; [|discriminate found].
  injection found as <-. apply (direct_projection_field_complete m body cd kn i k src).
  rw projs in fields. exact (unbox (Alli_nth_error _ _ 0 _ k src fields position)).
Qed.

Definition direct_block_projections kn ninds i u npars params indices permission finite
    (datas : list direct_constructor_data) raws : bool :=
  direct_projections kn i npars params indices permission finite
    (map (fun data => direct_name_constructor kn ninds #|params| u data.(direct_constructor_checked)) datas) raws.

Lemma direct_block_projections_sound m body kn ninds i u indices datas raws
    (encoded : All2 (direct_constructor_encoding kn ninds #|m.(ind_params)| u) body.(ind_ctors) datas)
    (generated : body.(ind_projs) = direct_source_projections m kn i body.(ind_ctors) raws)
    (checked : direct_block_projections kn ninds i u m.(ind_npars) (trans_local m.(ind_params))
      (trans_local indices) body.(ind_kelim) m.(ind_finite) datas raws = true) :
  ∥ (match body.(ind_projs), body.(ind_ctors) return Type with
      | [], _ => unit
      | _, [cd] => on_projections m kn i body indices cd
      | _, _ => Empty_set
      end) * (map trans_projection_body body.(ind_projs) = raws) ∥.
Proof.
  unfold direct_block_projections in checked. rw trans_local_length in checked.
  rw (direct_constructor_names_trans kn ninds #|m.(ind_params)| u _ _ encoded) in checked.
  exact (direct_projections_sound m body kn i indices raws generated checked).
Qed.

Lemma direct_block_projections_complete m body kn ninds i u indices datas
    (encoded : All2 (direct_constructor_encoding kn ninds #|m.(ind_params)| u) body.(ind_ctors) datas)
    (checked : match body.(ind_projs), body.(ind_ctors) return Type with
      | [], _ => unit
      | _, [cd] => on_projections m kn i body indices cd
      | _, _ => Empty_set
      end) :
  direct_block_projections kn ninds i u m.(ind_npars) (trans_local m.(ind_params))
    (trans_local indices) body.(ind_kelim) m.(ind_finite) datas (map trans_projection_body body.(ind_projs)) = true.
Proof.
  unfold direct_block_projections. rw trans_local_length.
  rw (direct_constructor_names_trans kn ninds #|m.(ind_params)| u _ _ encoded).
  exact (direct_projections_complete m body kn i indices checked).
Qed.

(** * TemplateDirectInductiveCheck *)
Set Default Goal Selector "1".
(** The declaration pipeline stays on Template syntax. A pending entry stores
    signatures only; constructor checks cannot eliminate the pending block. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst UniversesDec Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplateVariance.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateStaged TemplateDirectConversionModel TemplateDirectDeclarationCheck TemplateDirectCheck TemplateDirectArityCheck TemplateDirectConstructorCheck TemplateDirectEnvCheck.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".

(** Guard implementations receive the actual staged signatures. *)
Definition direct_staged_guard := ContextSet.t -> universes_decl -> Retroknowledge.t ->
  template_staged_declarations -> bool -> Ast.Env.context ->
  TemplateBasicAst.mfixpoint Ast.term -> bool.

(** Projection metadata is produced before constructor elaboration. Keep already
    canonical metadata unchanged; otherwise apply the same staged term view as
    constructor fields, and let the existing exact projection check validate it.
    No field is accepted merely because its type was replaced by the expected one. *)
Definition direct_projection_view (view : Ast.term -> Ast.term) (p : Ast.Env.projection_body) :=
  {| Ast.Env.proj_name := p.(Ast.Env.proj_name);
     Ast.Env.proj_relevance := p.(Ast.Env.proj_relevance);
     Ast.Env.proj_type := view p.(Ast.Env.proj_type) |}.

Definition direct_body_projections (raw : Ast.Env.one_inductive_body) projs :=
  {| Ast.Env.ind_name := raw.(Ast.Env.ind_name);
     Ast.Env.ind_indices := raw.(Ast.Env.ind_indices);
     Ast.Env.ind_sort := raw.(Ast.Env.ind_sort);
     Ast.Env.ind_type := raw.(Ast.Env.ind_type);
     Ast.Env.ind_kelim := raw.(Ast.Env.ind_kelim);
     Ast.Env.ind_ctors := raw.(Ast.Env.ind_ctors);
     Ast.Env.ind_projs := projs;
     Ast.Env.ind_relevance := raw.(Ast.Env.ind_relevance) |}.

Definition direct_projection_metadata view kn ninds i u npars params indices finite
    (ctors : list Ast.Env.constructor_body) (raw : Ast.Env.one_inductive_body) :=
  if direct_projections kn i npars params indices (Some raw.(Ast.Env.ind_kelim)) finite
      (map (direct_name_constructor kn ninds #|params| u) ctors) raw.(Ast.Env.ind_projs)
  then raw
  else direct_body_projections raw (map (direct_projection_view view) raw.(Ast.Env.ind_projs)).

Lemma direct_projection_metadata_ctors view kn ninds i u npars params indices finite ctors raw :
  (direct_projection_metadata view kn ninds i u npars params indices finite ctors raw).(Ast.Env.ind_ctors) =
  raw.(Ast.Env.ind_ctors).
Proof. unfold direct_projection_metadata. destruct (direct_projections _ _ _ _ _ _ _ _ _); reflexivity. Qed.

Definition direct_staged_projection_metadata ds valid_instance kn signature i body raw datas :=
  direct_projection_metadata
    (@TemplateDirectCheckEliminations.direct_cast_view (staged_completed_view ds) (staged_direct_signatures ds) valid_instance)
    kn #|signature.(signature_bodies)| i
    (Instance.of_level_instance (abstract_instance signature.(signature_universes)))
    signature.(signature_npars) signature.(signature_params) body.(signature_indices)
    signature.(signature_finite) (map direct_constructor_checked datas) raw.

Lemma direct_staged_projection_metadata_ctors ds vi kn signature i body raw datas :
  (direct_staged_projection_metadata ds vi kn signature i body raw datas).(Ast.Env.ind_ctors) = raw.(Ast.Env.ind_ctors).
Proof. apply direct_projection_metadata_ctors. Qed.

Definition direct_finished_body (signature : template_inductive_signature)
    (raw : Ast.Env.one_inductive_body) (datas : list direct_constructor_data) : Ast.Env.one_inductive_body :=
  {| Ast.Env.ind_name := signature.(signature_name);
     Ast.Env.ind_indices := signature.(signature_indices);
     Ast.Env.ind_sort := signature.(signature_sort);
     Ast.Env.ind_type := signature.(signature_type);
     Ast.Env.ind_kelim := raw.(Ast.Env.ind_kelim);
     Ast.Env.ind_ctors := map direct_constructor_checked datas;
     Ast.Env.ind_projs := raw.(Ast.Env.ind_projs);
     Ast.Env.ind_relevance := signature.(signature_relevance) |}.

Definition direct_finished_block (signature : template_mutual_signature)
    (bodies : list Ast.Env.one_inductive_body) : Ast.Env.mutual_inductive_body :=
  {| Ast.Env.ind_finite := signature.(signature_finite);
     Ast.Env.ind_npars := signature.(signature_npars); Ast.Env.ind_npars_rec := signature.(signature_npars_rec);
     Ast.Env.ind_params := signature.(signature_params);
     Ast.Env.ind_bodies := bodies;
     Ast.Env.ind_universes := signature.(signature_universes);
     Ast.Env.ind_variance := signature.(signature_variance) |}.

Definition direct_signature_realargs params (signature : template_inductive_signature) :=
  direct_context_assumptions params + direct_context_assumptions signature.(signature_indices).

Section Bodies.
Context (ds : template_staged_declarations) (levels : LevelSet.t) (constraints : UnivConstraintSet.t)
  (retro : MetaRocq.Common.Environment.Retroknowledge.t) (valid_sort : sort -> bool)
  (guard : bool -> Ast.Env.context -> TemplateBasicAst.mfixpoint Ast.term -> bool)
  (kn : kername) (signature : template_mutual_signature).
Local Definition u := Instance.of_level_instance (abstract_instance signature.(signature_universes)).
Local Definition ninds := #|signature.(signature_bodies)|.
Local Definition params := signature.(signature_params).
Local Definition arities := map (direct_signature_realargs params) signature.(signature_bodies).

(** Metadata completion shares the prepared universe state. *)
Definition direct_prepared_finish_constructor_metadata prepared i body raw datas (positive:bool) : partial (option Ast.Env.one_inductive_body) :=
  if positive &&
        direct_prepared_block_sorts kn ninds #|params| u prepared (Some raw.(Ast.Env.ind_kelim))
          datas signature.(signature_finite) body.(signature_sort) &&
        direct_block_projections kn ninds i u signature.(signature_npars) params
          body.(signature_indices) (Some raw.(Ast.Env.ind_kelim)) signature.(signature_finite)
          datas raw.(Ast.Env.ind_projs)
      then p_ret (Some (direct_finished_body body raw datas)) else p_ret None.

Definition direct_prepared_finish_constructor_checks prepared i body raw datas : partial (option Ast.Env.one_inductive_body) :=
  p_bind (direct_block_positivity (staged_completed_view ds) kn ninds #|params| u arities i datas)
    (direct_prepared_finish_constructor_metadata prepared i body raw datas).

Definition direct_prepared_inductive_body prepared i body raw :=
  direct_bind (staged_prepared_block_constructors ds levels prepared retro valid_sort guard kn ninds i u
    params body.(signature_indices) raw.(Ast.Env.ind_ctors))
    (fun datas => direct_prepared_finish_constructor_checks prepared i body
      (direct_staged_projection_metadata ds (direct_prepared_instanceb levels prepared) kn signature i body raw datas) datas).

Fixpoint direct_prepared_inductive_bodies prepared i bodies raws : partial (option (list Ast.Env.one_inductive_body)) :=
  match bodies, raws with
  | [], [] => p_ret (Some [])
  | body :: rest, raw :: raws => direct_bind (direct_prepared_inductive_body prepared i body raw) (fun checked =>
      direct_bind (direct_prepared_inductive_bodies prepared (S i) rest raws) (fun tail => p_ret (Some (checked :: tail))))
  | _, _ => p_ret None
  end.

Definition direct_finish_constructor_metadata :=
  direct_prepared_finish_constructor_metadata (prepare_universes constraints).

Definition direct_finish_constructor_checks :=
  direct_prepared_finish_constructor_checks (prepare_universes constraints).

Definition direct_inductive_body :=
  direct_prepared_inductive_body (prepare_universes constraints).

End Bodies.

Definition direct_inductive_bodies ds levels constraints retro valid_sort guard kn signature :=
  direct_prepared_inductive_bodies ds levels retro valid_sort guard kn signature (prepare_universes constraints).

Definition direct_inductive (sprop : bool) (guard : direct_staged_guard)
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
  direct_bind (direct_prepared_arities_worker declarations univs prepared env.1.(Ast.Env.retroknowledge) valid_sort (guarded prefix) kn raw)
    (fun signature =>
      let pending := stage_arities declarations kn signature in
      direct_bind (direct_prepared_inductive_bodies pending levels env.1.(Ast.Env.retroknowledge) valid_sort (guarded pending)
        kn signature prepared 0 signature.(signature_bodies) raw.(Ast.Env.ind_bodies))
        (fun bodies =>
          (* The variance condition of [on_inductive] ([onVariance]). *)
          if template_variance_okb (direct_finished_block signature bodies)
          then p_ret (Some (direct_finished_block signature bodies)) else p_ret None)).

Definition direct_completed_guard (guard : direct_staged_guard) : direct_environment_guard :=
  fun env => guard env.1.(Ast.Env.universes) env.2 env.1.(Ast.Env.retroknowledge)
    (stage_completed env.1.(Ast.Env.declarations)).

(** * TemplateDirectInductiveAssembly *)
Set Default Goal Selector "1".
Import PCUICPositivityDefault.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICWeakeningEnvTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
(* Distributed under the terms of the MIT license. *)
(** Proof-only completion of a pending signature. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICAstUtils PCUICTyping PCUICGlobalEnv PCUICUnivSubst PCUICNestedPositivity.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateStaged TemplateDirectConstructorCheck PCUICTelescopeType PCUICNestedPositivitySpec TemplateDirectArityCheck TemplateConversionEnvironmentModel PartialFixpoint.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalInjectivity PCUICNormalCertificate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool Program.Equality Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition direct_source_finished_body m kn i (signature : one_inductive_body)
    (raw : Ast.Env.one_inductive_body) (cds : list constructor_body) : one_inductive_body :=
  {| ind_name := signature.(ind_name);
     ind_indices := signature.(ind_indices);
     ind_sort := signature.(ind_sort);
     ind_type := signature.(ind_type);
     ind_type_sort := signature.(ind_type_sort);
     ind_kelim := Some raw.(Ast.Env.ind_kelim);
     ind_ctors := cds;
     ind_projs := direct_source_projections m kn i cds raw.(Ast.Env.ind_projs);
     ind_relevance := signature.(ind_relevance) |}.
Definition direct_source_finished_block (signature : mutual_inductive_body)
    (bodies : list one_inductive_body) : mutual_inductive_body :=
  {| ind_finite := signature.(ind_finite);
     ind_npars := signature.(ind_npars); ind_npars_rec := signature.(ind_npars_rec);
     ind_params := signature.(ind_params);
     ind_bodies := bodies;
     ind_universes := signature.(ind_universes);
     ind_variance := signature.(ind_variance) |}.

Definition direct_same_signature (source target : one_inductive_body) : Prop :=
  arities_body source = arities_body target.

Lemma direct_finished_body_signature m kn i signature raw cds :
  direct_same_signature signature (direct_source_finished_body m kn i signature raw cds).
Proof. reflexivity. Qed.

Lemma direct_finished_block_arities signature bodies
  (same : All2 direct_same_signature signature.(ind_bodies) bodies) :
  arities_decl (direct_source_finished_block signature bodies) = arities_decl signature.
Proof.
  assert (map arities_body bodies = map arities_body signature.(ind_bodies)).
  { induction same; cbn; [reflexivity|]. now rw IHsame -r. }
  unfold arities_decl, direct_source_finished_block. cbn. now rw H.
Qed.

Lemma direct_finished_block_environment Σ kn signature bodies
  (same : All2 direct_same_signature signature.(ind_bodies) bodies) :
  arities_env Σ kn (direct_source_finished_block signature bodies) = arities_env Σ kn signature.
Proof. unfold arities_env. now rw (direct_finished_block_arities signature bodies same). Qed.

Lemma direct_same_signature_realargs source target
  (same : direct_same_signature source target) :
  ind_realargs source = ind_realargs target.
Proof.
  pose proof (f_equal ind_type same) as types.
  cbn in types. unfold ind_realargs. now rw types.
Qed.

Lemma direct_realargs_arity params indices s :
  (match destArity [] (ind_arity params indices s) with
   | Some (ctx, _) => #|smash_context [] ctx| | None => 0 end) =
  (context_assumptions params + context_assumptions indices)%nat.
Proof.
  unfold ind_arity. rw !destArity_it_mkProd_or_LetIn.
  cbn [destArity]. rw smash_context_length !context_assumptions_app. cbn.
  lia.
Qed.

Lemma direct_signature_realargs_trans {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) kn md i body
  (formed : on_ind_body (lift_typing typing) Σ kn md i body) :
  direct_signature_realargs (trans_local md.(ind_params)) (trans_inductive_signature body) = ind_realargs body.
Proof.
  unfold direct_signature_realargs. cbn [trans_inductive_signature signature_indices].
  change (direct_context_assumptions (trans_local md.(ind_params)) +
    direct_context_assumptions (trans_local body.(ind_indices)) = ind_realargs body)%nat.
  rw !direct_context_assumptions_trans.
  unfold ind_realargs. rw (ind_arity_eq formed).
  symmetry. apply direct_realargs_arity.
Qed.

Lemma direct_finished_body_erasure m kn ninds i body raw cds datas
  (encoded : All2 (TemplateDirectInductive.direct_constructor_encoding kn ninds #|m.(ind_params)|
    (abstract_ind_instance m)) cds datas)
  (projections : map trans_projection_body (direct_source_projections m kn i cds raw.(Ast.Env.ind_projs)) = raw.(Ast.Env.ind_projs)) :
  trans_one_ind_body kn ninds #|m.(ind_params)| (abstract_ind_instance m)
    (direct_source_finished_body m kn i body raw cds) =
  Some (direct_finished_body (trans_inductive_signature body) raw datas).
Proof.
  assert (constructors : map (trans_constructor_body kn ninds #|m.(ind_params)| (abstract_ind_instance m)) cds =
    map TemplateDirectConstructorCheck.direct_constructor_checked datas).
  { clear projections. induction encoded as [|cd data cds datas [same sorts] tail ih]; cbn; [reflexivity|]. now rw same ih. }
  unfold trans_one_ind_body, direct_source_finished_body, direct_finished_body.
  cbn. now rw constructors projections.
Qed.

Lemma direct_arities_formation {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) kn md
    (own : md.(ind_universes) = Σ.2) (formed : wf (arities_env Σ kn md)) :
  on_inductive (lift_typing typing) Σ kn (arities_decl md).
Proof.
  destruct Σ as [[univs decls retro] udecl]. cbn in own. subst udecl.
  destruct formed as [univsValid declsValid].
  cbn in declsValid. inversion declsValid; subst.
  match goal with valid : on_global_decls_data _ _ _ _ _ _ |- _ =>
    destruct valid as [fresh own valid declaration]; exact declaration end.
Qed.

Lemma direct_arities_signature_counts {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) kn md
  (formed : on_inductive (lift_typing typing) Σ kn (arities_decl md)) :
  map (direct_signature_realargs (trans_local md.(ind_params)))
    (map trans_inductive_signature md.(ind_bodies)) = map ind_realargs md.(ind_bodies).
Proof.
  pose proof (onInductives formed) as bodies.
  cbn [arities_decl ind_bodies] in bodies.
  revert bodies. generalize 0. induction (ind_bodies md) as [|body rest ih]; intros i bodies; cbn; [reflexivity|].
  dependent destruction bodies. f_equal; [|now apply (ih (S i))].
  exact (direct_signature_realargs_trans Σ kn (arities_decl md) i (arities_body body) o).
Qed.

Lemma direct_constructor_signature_transport {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) kn md i body target indices cd ss
    (same : direct_same_signature body target)
    (formed : on_constructor (lift_typing typing) Σ kn md i body indices cd ss) :
  on_constructor (lift_typing typing) Σ kn md i target indices cd ss.
Proof.
  destruct body, target. unfold direct_same_signature, arities_body in same.
  inversion same; subst. destruct formed. constructor; assumption.
Qed.

Lemma direct_finished_body_correct {cf:checker_flags} {gc:GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable}
 (Σ:global_env_ext) kn md i body raw datas cds
 (bodyValid:on_ind_body (lift_typing typing) Σ kn (arities_decl md) i (arities_body body))
 (encoded:All2 (direct_constructor_encoding kn #|md.(ind_bodies)| #|md.(ind_params)|
   (abstract_ind_instance md)) cds datas)
 (constructors:on_constructors (lift_typing typing) Σ kn md i body body.(ind_indices) cds
   (map(fun cd=>assumption_sorts cd.(cstr_args)) cds))
 (readback:All2 (TemplateIndCheck.constructor_readback kn #|md.(ind_bodies)| md.(ind_params)
   (abstract_ind_instance md)) raw.(Ast.Env.ind_ctors) cds)
 (sorts:direct_block_sorts kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) Σ
   (Some raw.(Ast.Env.ind_kelim)) datas md.(ind_finite) body.(ind_sort)=true)
 (projections:direct_block_projections kn #|md.(ind_bodies)| i (abstract_ind_instance md) md.(ind_npars)
   (trans_local md.(ind_params)) (trans_local body.(ind_indices)) (Some raw.(Ast.Env.ind_kelim))
   md.(ind_finite) datas raw.(Ast.Env.ind_projs)=true) :
 ∥ ∑ completed,
   direct_same_signature body completed *
   on_ind_body (lift_typing typing) Σ kn md i completed *
   (trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) completed =
     Some(direct_finished_body (trans_inductive_signature body) raw datas)) *
   All2 (TemplateIndCheck.constructor_readback kn #|md.(ind_bodies)| md.(ind_params)
     (abstract_ind_instance md)) raw.(Ast.Env.ind_ctors) completed.(ind_ctors) ∥.
Proof.
  pose (completed := direct_source_finished_body md kn i body raw cds).
  destruct (direct_block_projections_sound md completed kn #|md.(ind_bodies)| i (abstract_ind_instance md)
    body.(ind_indices) datas raw.(Ast.Env.ind_projs) encoded eq_refl projections) as [[projected erased]].
  destruct (proj1 (direct_block_sorts_spec Σ kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md)
    (Some raw.(Ast.Env.ind_kelim)) cds datas md.(ind_finite) body.(ind_sort) encoded) sorts) as [sorted].
  apply sq. exists completed. split; [split; [split; [reflexivity|]|]|].
  - econstructor 1 with (ind_cunivs := map (fun cd => assumption_sorts cd.(cstr_args)) cds).
    + exact (ind_arity_eq bodyValid).
    + exact (ind_type_sort_eq bodyValid).
    + exact (onArity bodyValid).
    + eapply All2_impl; [exact constructors|]. intros cd us valid.
      exact (direct_constructor_signature_transport Σ kn md i body completed body.(ind_indices) cd us eq_refl valid).
    + exact projected.
    + exact sorted.
    + exact (ind_relevance_compat bodyValid).
  - exact (direct_finished_body_erasure md kn #|md.(ind_bodies)| i body raw cds datas encoded erased).
  - exact readback.
Qed.

Section FinishBody.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (Σ : global_env_ext) (kn : kername) (md : mutual_inductive_body)
  (wfAr : wf (arities_env Σ kn md)) (hInj : DeepTypeCtorInjStatement (arities_env Σ kn md)) (hHeads : DeclarativeNeutralInjectivity (arities_env Σ kn md))
  (hNorm : TypingCertificates.DeepNormalizationIn (arities_env Σ kn md)) (hComparison : PCUICNormalComparisonInduction.DeclarativeComparisonInjectivity (arities_env Σ kn md))
  (ds : template_staged_declarations)
  (view : template_environment_view (arities_env Σ kn md) (staged_completed_view ds))
  (formed : on_inductive (lift_typing typing) Σ kn (arities_decl md)).

Lemma direct_finish_constructor_checks_correct i body raw datas
  (bodyValid : on_ind_body (lift_typing typing) Σ kn (arities_decl md) i (arities_body body))
  (evidence : All2 (direct_constructor_evidence (arities_env Σ kn md) kn #|md.(ind_bodies)| i
      (abstract_ind_instance md) md.(ind_params) body.(ind_indices) body.(ind_sort)) raw.(Ast.Env.ind_ctors) datas) :
  exists result,
    direct_finish_constructor_checks ds Σ kn (trans_mutual_signature md) i
      (trans_inductive_signature body) raw datas ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ completed,
        direct_same_signature body completed *
        on_ind_body (lift_typing typing) Σ kn md i completed *
        (trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) completed = Some checked) *
        All2 (TemplateIndCheck.constructor_readback kn #|md.(ind_bodies)| md.(ind_params)
          (abstract_ind_instance md)) raw.(Ast.Env.ind_ctors) completed.(ind_ctors) ∥
    end.
Proof.
  destruct (direct_constructor_evidence_list Σ kn md #|md.(ind_bodies)| i body _ _ wfAr
    (ind_relevance_compat bodyValid) evidence) as [cds [[[inputs encoded] constructors] readback]].
  destruct (direct_block_positivity_prefix Σ kn md #|md.(ind_bodies)| #|md.(ind_params)| i datas cds
    (staged_completed_view ds) wfAr hInj hHeads hNorm hComparison view inputs) as [positive [execution positiveSound]].
  unfold direct_finish_constructor_checks, direct_prepared_finish_constructor_checks, direct_prepared_finish_constructor_metadata.
  cbv beta iota zeta delta [TemplateDirectInductive.ninds TemplateDirectInductive.params TemplateDirectInductive.u
    TemplateDirectInductive.arities trans_mutual_signature trans_inductive_signature signature_bodies signature_params signature_universes
    signature_finite signature_npars signature_sort signature_indices].
  rw ?length_map ?trans_local_length (direct_arities_signature_counts Σ kn md formed).
  fold (abstract_ind_instance md).
  fold (direct_block_sorts kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) Σ).
  destruct positive.
  2: { exists None. split; [eapply hasdef_bind; [exact execution|apply hasdef_ret]|exact I]. }
  destruct (direct_block_sorts kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) Σ
    (Some raw.(Ast.Env.ind_kelim)) datas md.(ind_finite) body.(ind_sort)) eqn:sorts.
  2: { exists None. split; [eapply hasdef_bind; [exact execution|apply hasdef_ret]|exact I]. }
  destruct (direct_block_projections kn #|md.(ind_bodies)| i (abstract_ind_instance md) md.(ind_npars)
    (trans_local md.(ind_params)) (trans_local body.(ind_indices)) (Some raw.(Ast.Env.ind_kelim))
    md.(ind_finite) datas raw.(Ast.Env.ind_projs)) eqn:projections.
  2: { exists None. split; [eapply hasdef_bind; [exact execution|apply hasdef_ret]|exact I]. }
  exists (Some (direct_finished_body (trans_inductive_signature body) raw datas)).
  split; [eapply hasdef_bind; [exact execution|apply hasdef_ret]|].
  destruct (positiveSound eq_refl) as [positive].
  eapply direct_finished_body_correct; try eassumption. exact(constructors positive).
Qed.
End FinishBody.

Lemma direct_finished_constructor_transport {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) kn md bodies
    (same : All2 direct_same_signature md.(ind_bodies) bodies) i body indices cd ss
    (formed : on_constructor (lift_typing typing) Σ kn md i body indices cd ss) :
  on_constructor (lift_typing typing) Σ kn (direct_source_finished_block md bodies) i body indices cd ss.
Proof.
  pose proof (env := direct_finished_block_environment Σ kn md bodies same).
  assert (arities : All2 (fun a b => Box (ind_realargs a = ind_realargs b)) md.(ind_bodies) bodies).
  { eapply All2_impl; [exact same|]. intros a b equal. apply box. now apply direct_same_signature_realargs. }
  destruct formed as [count shape typed args indicesTyped positive lets].
  constructor; cbn.
  - exact count.
  - exact shape.
  - now rw env.
  - now rw env.
  - now rw env.
  - exact (positive_constructor_complete Σ kn md (direct_source_finished_block md bodies) i _ eq_refl arities
      (eq_sym (direct_finished_block_arities md bodies same)) positive).
  - exact lets.
Qed.

Lemma direct_finished_projections_transport md bodies kn i body indices cd
    (formed : on_projections md kn i body indices cd) :
  on_projections (direct_source_finished_block md bodies) kn i body indices cd.
Proof.
  destruct formed as [record noidx elim finite count fields].
  constructor; [exact record|exact noidx|exact elim|exact finite|exact count|].
  eapply Alli_impl; [exact fields|]. intros k p [valid]. constructor.
  unfold on_projection in *. cbn.
  destruct (nth_error (smash_context [] (cstr_args cd ++ ind_params md))
    (context_assumptions (cstr_args cd) - S k)) as [decl|]; [|exact valid].
  destruct valid. constructor; assumption.
Qed.

Lemma direct_finished_body_transport {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) kn md bodies
    (same : All2 direct_same_signature md.(ind_bodies) bodies) i body
    (formed : on_ind_body (lift_typing typing) Σ kn md i body) :
  on_ind_body (lift_typing typing) Σ kn (direct_source_finished_block md bodies) i body.
Proof.
  destruct formed as [arity sort typed ss constructors projections sorts relevant].
  econstructor 1 with (ind_cunivs := ss).
  - exact arity.
  - exact sort.
  - exact typed.
  - eapply All2_impl; [exact constructors|]. intros cd us valid.
    exact (direct_finished_constructor_transport Σ kn md bodies same i body body.(ind_indices) cd us valid).
  - destruct (ind_projs body); [exact tt|]. destruct (ind_ctors body) as [|cd [|cd' rest]];
      try exact projections.
    exact (direct_finished_projections_transport md bodies kn i body body.(ind_indices) cd projections).
  - exact sorts.
  - exact relevant.
Qed.

Lemma direct_finished_block_correct {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) kn md bodies
    (same : All2 direct_same_signature md.(ind_bodies) bodies)
    (arities : on_inductive (lift_typing typing) Σ kn (arities_decl md))
    (formed : Alli (on_ind_body (lift_typing typing) Σ kn md) 0 bodies)
    (variance : pcuic_inductive_variance_ok kn (direct_source_finished_block md bodies) = true) :
  on_inductive (lift_typing typing) Σ kn (direct_source_finished_block md bodies).
Proof.
  constructor.
  - eapply Alli_impl; [exact formed|]. intros i body valid.
    exact (direct_finished_body_transport Σ kn md bodies same i body valid).
  - exact (onParams arities).
  - exact (onNpars arities).
  - exact variance.
  - exact (onNparsRec arities).
Qed.

Lemma direct_finished_block_erasure kn md bodies checked
    (same : All2 direct_same_signature md.(ind_bodies) bodies)
    (erased : All2 (fun source raw => trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
      (abstract_ind_instance md) source = Some raw) bodies checked) :
  trans_minductive_body kn (direct_source_finished_block md bodies) =
    Some (direct_finished_block (trans_mutual_signature md) checked).
Proof.
  pose proof (count := All2_length same).
  assert (mapped : map_option_out (map (trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
      (abstract_ind_instance md)) bodies) = Some checked).
  { clear same count. induction erased; cbn; [reflexivity|]. now rw r IHerased. }
  unfold trans_minductive_body, direct_source_finished_block. cbn. rw -count.
  fold (abstract_ind_instance md).
  rw mapped. reflexivity.
Qed.

(** * TemplateDirectInductiveMetadata *)
Set Default Goal Selector "1".
(** Recover pending-body premises from checked arities, only in proofs. *)
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICUnivSubst PCUICTelescopeWf PCUICWeakeningEnv PCUICWfUniverses.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICWeakeningEnvTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateConstructorCompleteness TemplateIndCheck.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Record direct_pending_body_metadata {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} (Σ : global_env_ext) kn md i body := {
  pending_body_formed : on_ind_body (lift_typing typing) Σ kn (arities_decl md) i (arities_body body);
  pending_body_declared : declared_inductive (arities_env Σ kn md) (mkInd kn i) (arities_decl md) (arities_body body);
  pending_body_instance : consistent_instance_ext (arities_env Σ kn md) md.(ind_universes) (abstract_ind_instance md);
  pending_params_identity : md.(ind_params)@[abstract_ind_instance md] = md.(ind_params);
  pending_indices_identity : body.(ind_indices)@[abstract_ind_instance md] = body.(ind_indices);
  pending_sort_identity : body.(ind_sort)@[abstract_ind_instance md] = body.(ind_sort);
  pending_params_typed : wf_local (arities_env Σ kn md) md.(ind_params);
  pending_indices_typed : wf_local (arities_env Σ kn md) (md.(ind_params) ,,, body.(ind_indices))
}.

Lemma direct_pending_metadata {cf : checker_flags} {gc : GuardChecker} {pc : PositivityCriterion} {pst : PositivityStable} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (Σ : global_env_ext) kn md
    (wfΣ : wf Σ) (wfAr : wf (arities_env Σ kn md)) (own : md.(ind_universes) = Σ.2)
    i body (found : nth_error md.(ind_bodies) i = Some body) :
  ∥ direct_pending_body_metadata Σ kn md i body ∥.
Proof.
  pose proof (formed := direct_arities_formation Σ kn md own wfAr).
  pose proof (bodies := onInductives formed).
  assert (selected : nth_error (arities_decl md).(ind_bodies) i = Some (arities_body body)).
  { cbn. now rw nth_error_map found. }
  pose proof (valid := Alli_nth_error _ _ _ _ _ _ bodies selected).
  destruct (onArity valid) as [_ [s [typed _]]].
  rw (ind_arity_eq valid) in typed. cbn [arities_decl arities_body ind_params ind_indices ind_sort] in typed.
  destruct (it_mkProd_or_LetIn_body md.(ind_params) _ _ _ _ typed) as [T indicesTyped].
  rw app_context_nil_l in indicesTyped.
  pose proof (context := it_mkProd_or_LetIn_wf_local body.(ind_indices) _ _ _ _ indicesTyped).
  destruct (it_mkProd_or_LetIn_body body.(ind_indices) _ _ _ _ indicesTyped) as [U sortTyped].
  pose proof (sortValid := typing_sort_wf wfΣ sortTyped).
  pose proof (extended := weakening_env_wf_local Σ _ context _ wfAr (extends_add_global_decl _ _)).
  assert (universes : on_udecl_prop Σ.1 Σ.2).
  { rw -own. apply (weaken_lookup_on_global_env' (arities_env Σ kn md).1 kn (InductiveDecl (arities_decl md)) wfAr).
    cbn. now rw eqb_refl. }
  destruct (abstract_arities_metadata wfAr found (eq_sym own) universes extended sortValid)
    as [declared [consistent [parameters [indices sort]]]].
  apply sq. refine {| pending_body_formed := valid; pending_body_declared := declared;
    pending_body_instance := consistent; pending_params_identity := parameters;
    pending_indices_identity := indices; pending_sort_identity := sort;
    pending_params_typed := (All_local_env_app_inv extended).1;
    pending_indices_typed := extended |}.
Qed.

(** * TemplateDirectInductiveTyping *)
Set Default Goal Selector "1".
(** Typed pending signatures justify the complete direct body worker. *)
Import PCUICPrimitiveFree.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import utils.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import config BasicAst Universes.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICUnivSubst.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICNormalInjectivity PCUICNormalCertificate PCUICNormalComparisonInduction.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICToTemplate.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import TemplateStaged TemplateDirectConversionModel TemplateDirectConstructorCheck TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectCheckCompleteness TemplateDirectArityCheck TemplateIndCheck TemplateConversionEnvironmentModel TemplateConversionTwoContexts.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import Util Partial PFix.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import ssreflect ssrbool Lia.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICPositivityDefault.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Import PCUICWeakeningEnvTyp.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
From MetaRocq.SafeChecker Require Import TemplateDirectCheckCompleteness.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Section Body.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (Σ : global_env_ext) kn md
  (wfAr : wf (arities_env Σ kn md))
  (hInj : DeepTypeCtorInjStatement (arities_env Σ kn md)) (hHeads : DeclarativeNeutralInjectivity (arities_env Σ kn md)) {hretroW : RetroknowledgeWellformed (arities_env Σ kn md)}
  (hNorm : TypingCertificates.DeepNormalizationIn (arities_env Σ kn md))
  (hComparison : DeclarativeComparisonInjectivity (arities_env Σ kn md))
  ds (translated : staged_declarations_translation (arities_env Σ kn md).1.(declarations) ds)
  (valid_sort : sort -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort (arities_env Σ kn md) s)
  guard (guarded : direct_recursive_guard_spec (Σ := arities_env Σ kn md) guard)
  (formed : on_inductive (lift_typing typing) Σ kn (arities_decl md)).

Lemma direct_inductive_body_correct i body raw
    (bodyValid : on_ind_body (lift_typing typing) Σ kn (arities_decl md) i (arities_body body))
    (declared : declared_inductive (arities_env Σ kn md) (mkInd kn i) (arities_decl md) (arities_body body))
    (consistent : consistent_instance_ext (arities_env Σ kn md) md.(ind_universes) (abstract_ind_instance md))
    (params_identity : md.(ind_params)@[abstract_ind_instance md] = md.(ind_params))
    (indices_identity : body.(ind_indices)@[abstract_ind_instance md] = body.(ind_indices))
    (sort_identity : body.(ind_sort)@[abstract_ind_instance md] = body.(ind_sort))
    (wfparams : wf_local (arities_env Σ kn md) md.(ind_params))
    (wfindices : wf_local (arities_env Σ kn md) (md.(ind_params) ,,, body.(ind_indices))) :
  exists result,
    direct_inductive_body ds (global_ext_levels (arities_env Σ kn md)) (arities_env Σ kn md) (arities_env Σ kn md).1.(retroknowledge)
      valid_sort guard kn (trans_mutual_signature md) i (trans_inductive_signature body) raw ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ completed,
        direct_same_signature body completed *
        on_ind_body (lift_typing typing) Σ kn md i completed *
        (trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)| (abstract_ind_instance md) completed = Some checked) *
        All2 (constructor_readback kn #|md.(ind_bodies)| md.(ind_params) (abstract_ind_instance md))
          raw.(Ast.Env.ind_ctors) completed.(ind_ctors) ∥
    end.
Proof.
  pose proof (contract := staged_direct_environment_contract wfAr ds translated).
  destruct (direct_block_constructors_correct wfAr hInj hNorm hComparison contract
    (staged_direct_conversion_contract wfAr hInj hHeads hNorm hComparison ds translated)
    valid_sort (direct_instanceb (global_ext_levels (arities_env Σ kn md)) (arities_env Σ kn md))
    sorts (direct_instanceb_spec _ _) guard guarded kn #|md.(ind_bodies)| i (abstract_ind_instance md)
    md.(ind_params) body.(ind_indices) (arities_decl md) (arities_body body) raw.(Ast.Env.ind_ctors)
    declared consistent params_identity indices_identity wfparams wfindices)
    as [[datas|] [computed sound]].
  - destruct sound as [evidence]. cbn in evidence. rw sort_identity in evidence.
    pose (repaired := direct_staged_projection_metadata ds
      (direct_instanceb (global_ext_levels (arities_env Σ kn md)) (arities_env Σ kn md))
      kn (trans_mutual_signature md) i (trans_inductive_signature body) raw datas).
    assert (samectors : repaired.(Ast.Env.ind_ctors) = raw.(Ast.Env.ind_ctors))
      by apply direct_staged_projection_metadata_ctors.
    assert (evidence' : All2 (direct_constructor_evidence (arities_env Σ kn md) kn #|md.(ind_bodies)| i
      (abstract_ind_instance md) md.(ind_params) body.(ind_indices) body.(ind_sort)) repaired.(Ast.Env.ind_ctors) datas).
    { now rw samectors. }
    destruct (direct_finish_constructor_checks_correct Σ kn md wfAr hInj hHeads hNorm hComparison ds
      (@direct_environment_view _ _ _ _ contract) formed i body repaired datas bodyValid evidence')
      as [result [finished accepted]].
    rw samectors in accepted.
    exists result. split; [|exact accepted]. unfold direct_inductive_body.
    eapply direct_bind_some; [|exact finished].
    cbv beta iota zeta delta [TemplateDirectInductive.ninds TemplateDirectInductive.u
      TemplateDirectInductive.params trans_mutual_signature trans_inductive_signature
      signature_bodies signature_params signature_universes signature_indices].
    try unfold staged_prepared_block_constructors. try rw (staged_summary_translated _ _ translated). rw length_map. exact computed.
  - exists None. split; [|exact I]. unfold direct_inductive_body. apply direct_bind_none.
    cbv beta iota zeta delta [TemplateDirectInductive.ninds TemplateDirectInductive.u
      TemplateDirectInductive.params trans_mutual_signature trans_inductive_signature
      signature_bodies signature_params signature_universes signature_indices].
    try unfold staged_prepared_block_constructors. try rw (staged_summary_translated _ _ translated). rw length_map. exact computed.
Qed.
End Body.


Section Bodies.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardSpecification.GuardCheckerCorrect} (Σ : global_env_ext) kn md
  (wfΣ : wf Σ) {hretroW : RetroknowledgeWellformed Σ} (wfAr : wf (arities_env Σ kn md)) (own : md.(ind_universes) = Σ.2)
  (hInj : DeepTypeCtorInjStatement (arities_env Σ kn md)) (hHeads : DeclarativeNeutralInjectivity (arities_env Σ kn md))
  (hNorm : TypingCertificates.DeepNormalizationIn (arities_env Σ kn md))
  (hComparison : DeclarativeComparisonInjectivity (arities_env Σ kn md))
  ds (translated : staged_declarations_translation (arities_env Σ kn md).1.(declarations) ds)
  (valid_sort : sort -> bool)
  (sorts : forall s, valid_sort s = true <-> wf_sort (arities_env Σ kn md) s)
  guard (guarded : direct_recursive_guard_spec (Σ := arities_env Σ kn md) guard).

Lemma direct_inductive_bodies_correct i bodies raws
    (selected : Alli (fun j body => nth_error md.(ind_bodies) j = Some body) i bodies) :
  exists result,
    direct_inductive_bodies ds (global_ext_levels (arities_env Σ kn md)) (arities_env Σ kn md) (arities_env Σ kn md).1.(retroknowledge)
      valid_sort guard kn (trans_mutual_signature md) i (map trans_inductive_signature bodies) raws ↦ result /\
    match result with
    | None => True
    | Some checked => ∥ ∑ completed,
        All2 direct_same_signature bodies completed *
        Alli (on_ind_body (lift_typing typing) Σ kn md) i completed *
        All2 (fun source raw => trans_one_ind_body kn #|md.(ind_bodies)| #|md.(ind_params)|
          (abstract_ind_instance md) source = Some raw) completed checked *
        All2 (fun raw source => All2 (constructor_readback kn #|md.(ind_bodies)| md.(ind_params)
          (abstract_ind_instance md)) raw.(Ast.Env.ind_ctors) source.(ind_ctors)) raws completed ∥
    end.
Proof.
  induction selected as [i|i body bodies found selected ih] in raws |- *; destruct raws as [|raw raws];
    cbn [map direct_inductive_bodies].
  - exists (Some []). split; [apply hasdef_ret|apply sq; exists []; repeat split; constructor].
  - exists None. split; [apply hasdef_ret|exact I].
  - exists None. split; [apply hasdef_ret|exact I].
  - destruct (direct_pending_metadata Σ kn md wfΣ wfAr own i body found)
      as [[valid declared consistent parameters indices sort wfparams wfindices]].
    destruct (direct_inductive_body_correct Σ kn md wfAr hInj hHeads hNorm hComparison ds translated
      valid_sort sorts guard guarded (direct_arities_formation Σ kn md own wfAr)
      i body raw valid declared consistent parameters indices sort wfparams wfindices)
      as [[checked|] [computed sound]].
    2: { exists None. split; [now apply direct_bind_none|exact I]. }
    destruct (ih raws) as [[checkedTail|] [tail tailSound]].
    2: { exists None. split; [eapply direct_bind_some; [exact computed|now apply direct_bind_none]|exact I]. }
    exists (Some (checked :: checkedTail)). split.
    + eapply direct_bind_some; [exact computed|]. eapply direct_bind_some; [exact tail|apply hasdef_ret].
    + destruct sound as [[source [[[same formed] erased] readback]]],
        tailSound as [[sources [[[sameTail formedTail] erasedTail] readbackTail]]].
      apply sq. exists (source :: sources). repeat split; constructor; assumption.
Qed.
End Bodies.

Lemma direct_all_bodies_selected (bodies : list one_inductive_body) :
  Alli (fun i body => nth_error bodies i = Some body) 0 bodies.
Proof.
  apply forall_nth_error_Alli. intros i body found. exact found.
Qed.
