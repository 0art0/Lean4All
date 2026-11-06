(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require BasicAst Universes.
From MetaRocq.Template Require Ast.
From MetaRocq.PCUIC Require PCUICAst PCUICCumulativitySpec.
From MetaRocq.SafeChecker Require TemplateGuardSpecification TemplateDirectInductive TemplateDirectInductiveCorrectness TemplateDirectKernelEnvironment TemplateDirectEnvCheck TemplateDirectArityTests TemplateDirectDeclarationTests TemplateDirectConstructorCheck TemplateConstructorReadback TemplateStaged TemplateConversion TemplateDirectCheck TemplateConversionTwoContexts TemplateConversionBackend TemplateSyntaxEquality TemplateConversionPartial TemplateConversionSplitValues PartialFixpoint TemplateConversionTestFixtures TemplateDirectCheckApplication TemplateDirectCheckEliminations TemplateDirectConversionModel TemplateDirectDeclarationCheck TemplateDirectCheckTests TemplateStagedTests.
From Partial Require Util Partial.
From Stdlib Require ssreflect ssrbool.

(** * TemplateDirectInductiveTests *)
(** Fixtures for the concrete Template declaration and environment APIs. *)
Import utils.
Import BasicAst Universes.
Import Ast.
Import PCUICAst PCUICCumulativitySpec.
Import TemplateGuardSpecification TemplateDirectInductive TemplateDirectInductiveCorrectness TemplateDirectKernelEnvironment TemplateDirectEnvCheck TemplateDirectArityTests TemplateDirectDeclarationTests TemplateDirectConstructorCheck TemplateConstructorReadback TemplateStaged TemplateConversion TemplateDirectCheck.
Import Util Partial.
Import ssreflect ssrbool.
Set Default Goal Selector "!".

Definition inductive_test_kn := declaration_test_kn "direct_inductive".
Definition inductive_test_guard : direct_staged_guard := fun _ _ _ _ _ _ _ => false.
Definition inductive_test_ref i := Ast.tInd (mkInd inductive_test_kn i) [].
Definition inductive_test_ctor ninds i args :=
  direct_abstract_constructor inductive_test_kn ninds 0 []
    {| Ast.Env.cstr_name := "make"; Ast.Env.cstr_args := args; Ast.Env.cstr_indices := [];
       Ast.Env.cstr_type := TemplateConstructorReadback.template_constructor_type inductive_test_kn i [] [] args [];
       Ast.Env.cstr_arity := template_assumptions args |}.
Definition inductive_test_body_sort s (args : Ast.Env.context) ctors projs : Ast.Env.one_inductive_body :=
  {| Ast.Env.ind_name := "direct"; Ast.Env.ind_indices := [];
     Ast.Env.ind_sort := s; Ast.Env.ind_type := Ast.tSort s;
     Ast.Env.ind_kelim := IntoAny; Ast.Env.ind_ctors := ctors; Ast.Env.ind_projs := projs;
     Ast.Env.ind_relevance := Relevant |}.
Definition inductive_test_body := inductive_test_body_sort Sort.type0.
Definition inductive_test_nullary := inductive_test_body [] [inductive_test_ctor 1 0 []] [].
Definition inductive_test_recursive_args := [Ast.Env.vass declaration_test_name (inductive_test_ref 0)].
Definition inductive_test_recursive := inductive_test_body []
  [inductive_test_ctor 1 0 []; inductive_test_ctor 1 0 inductive_test_recursive_args] [].
Definition inductive_test_negative_args := [Ast.Env.vass declaration_test_name
  (Ast.tProd declaration_test_name (inductive_test_ref 0) (inductive_test_ref 0))].
Definition inductive_test_negative := inductive_test_body [] [inductive_test_ctor 1 0 inductive_test_negative_args] [].
Definition inductive_test_mutual := [
  inductive_test_body [] [inductive_test_ctor 2 0 [Ast.Env.vass declaration_test_name (inductive_test_ref 1)]] [];
  inductive_test_body [] [inductive_test_ctor 2 1 [Ast.Env.vass declaration_test_name (inductive_test_ref 0)]] []].
Definition inductive_test_field_name := {| binder_name := nNamed "field"; binder_relevance := Relevant |}.
Definition inductive_test_record := inductive_test_body_sort (Sort.super Sort.sProp) []
  [inductive_test_ctor 1 0 [Ast.Env.vass inductive_test_field_name (Ast.tSort Sort.sProp)]]
  [{| Ast.Env.proj_name := "field"; Ast.Env.proj_relevance := Relevant; Ast.Env.proj_type := Ast.tSort Sort.sProp |}].
Definition inductive_test_block bodies := arity_test_block [] 0 bodies.
Definition inductive_test_environment declarations :=
  direct_prefix declaration_test_univs Retroknowledge.empty declarations.
Definition inductive_test_user_constant : Ast.Env.constant_body :=
  {| Ast.Env.cst_type := inductive_test_ref 0;
     Ast.Env.cst_body := Some (Ast.tConstruct (mkInd inductive_test_kn 0) 0 []);
     Ast.Env.cst_universes := Monomorphic_ctx;
     Ast.Env.cst_relevance := Relevant;
     Ast.Env.cst_quot := None |}.

Example direct_mutual_rejects_missing_raw_body ds levels constraints sort guard kn signature i body :
  direct_inductive_bodies ds levels constraints MetaRocq.Common.Environment.Retroknowledge.empty sort guard kn signature i [body] [] ↦ None.
Proof. apply hasdef_ret. Qed.
Example direct_mutual_rejects_extra_raw_body ds levels constraints sort guard kn signature i raw :
  direct_inductive_bodies ds levels constraints MetaRocq.Common.Environment.Retroknowledge.empty sort guard kn signature i [] [raw] ↦ None.
Proof. apply hasdef_ret. Qed.

(** Public entry points for extraction. The certificate remains a proof
    argument of the public checker; extraction erases it. These fixtures
    contain no recursive term blocks, so their Template guard rejects all
    such blocks. The sort flag selects ordinary Prop, used by the record
    fixture, rather than SProp. *)
Definition inductive_test_kernel_guard : GuardChecker :=
  {| PCUICGuard.guard := fun _ _ _ _ => False;
     PCUICGuard.guard_obligations := fun _ _ => nil |}.
Definition inductive_test_template_guard : TemplateGuardChecker :=
  {| TemplateGuardSpecification.template_guard := inductive_test_guard |}.
Definition inductive_test_run_environment :=
  @check_template_kernel_environment inductive_test_kernel_guard
    inductive_test_template_guard false.
Definition inductive_test_run bodies :=
  inductive_test_run_environment (inductive_test_environment
    [(inductive_test_kn, Ast.Env.InductiveDecl (inductive_test_block bodies))]).

(** * TemplateDirectConstructorTests *)
Set Default Goal Selector "1".
Import utils.
Import BasicAst Universes.
Import Ast.
Import TemplateConversion TemplateConversionTwoContexts TemplateConversionBackend TemplateSyntaxEquality TemplateConversionPartial TemplateConversionSplitValues PartialFixpoint TemplateConversionTestFixtures TemplateDirectCheckApplication TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectCheckEliminations TemplateDirectConversionModel TemplateDirectConstructorCheck TemplateConstructorReadback TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectCheckEliminations TemplateDirectCheckApplication TemplateDirectDeclarationCheck TemplateStaged TemplateStaged TemplateDirectDeclarationTests TemplateDirectCheckTests TemplateDirectCheckTests TemplateStagedTests.
Import Util Partial.
Import ssreflect ssrbool.
Set Default Goal Selector "!".

Definition constructor_test_args := [Ast.Env.vass heads_name (Ast.tRel 0)].
Definition constructor_test_params := [heads_parameter].
Definition constructor_test_raw args values arity :=
  {| Ast.Env.cstr_name := Ast.Env.cstr_name (heads_ctor [] [] (Ast.tRel 0));
     Ast.Env.cstr_args := args; Ast.Env.cstr_indices := values;
     Ast.Env.cstr_type := TemplateConstructorReadback.template_constructor_type
       heads_box.(inductive_mind) 0 [] constructor_test_params args values;
     Ast.Env.cstr_arity := arity |}.
Definition constructor_test_run ds indices raw :=
  @direct_named_constructor (staged_completed_view ds)
    (template_constraint_universes UnivConstraintSet.empty)
    (staged_direct_signatures ds) (staged_split_backend ds (template_constraint_universes UnivConstraintSet.empty))
    declaration_test_sort declaration_test_instance (fun _ _ _ => false)
    heads_box.(inductive_mind) 0 [] constructor_test_params indices raw.
Definition constructor_test_result raw ss :=
  Some {| direct_constructor_checked := raw; direct_constructor_sorts := ss |}.

Ltac constructor_exec :=
  unfold constructor_test_run, constructor_test_raw, constructor_test_result;
  cbv beta iota zeta delta [constructor_test_params constructor_test_args heads_parameter
    Ast.Env.vass Ast.Env.vdef TemplateBasicAst.decl_name TemplateBasicAst.decl_body TemplateBasicAst.decl_type TemplateBasicAst.map_decl
    template_assumptions Ast.Env.cstr_args Ast.Env.cstr_indices Ast.Env.cstr_type Ast.Env.cstr_arity
    TemplateConstructorReadback.template_constructor_type template_products template_variables
    direct_named_constructor direct_constructor_inputs direct_lift_context
    direct_context direct_declaration direct_context_view
    template_direct_infer_terms direct_cast_view direct_projection Ast.isApp map];
  cases_step.

Example constructor_checks_pending_block :
  constructor_test_run staged_test_declarations [] (constructor_test_raw constructor_test_args [] 1) ↦
    constructor_test_result (constructor_test_raw constructor_test_args [] 1) [Sort.type0].
Proof. constructor_exec. Qed.
Example constructor_checks_empty_arguments :
  constructor_test_run staged_test_declarations [] (constructor_test_raw [] [] 0) ↦
    constructor_test_result (constructor_test_raw [] [] 0) [].
Proof. constructor_exec. Qed.
Example constructor_rejects_bad_arity :
  constructor_test_run staged_test_declarations [] (constructor_test_raw constructor_test_args [] 0) ↦ None.
Proof. constructor_exec. Qed.
Example constructor_rejects_unbound_argument :
  constructor_test_run staged_test_declarations []
    (constructor_test_raw [Ast.Env.vass heads_name (Ast.tRel 1)] [] 1) ↦ None.
Proof. constructor_exec. Qed.
Example constructor_rejects_extra_index :
  constructor_test_run staged_test_declarations []
    (constructor_test_raw constructor_test_args [Ast.tRel 0] 1) ↦ None.
Proof. constructor_exec. Qed.

Definition constructor_test_indices := [Ast.Env.vass heads_name (Ast.tRel 0)].
Definition constructor_test_indexed :=
  stage_arities heads_declarations heads_box.(inductive_mind)
    (staged_test_block constructor_test_params
      [staged_test_body constructor_test_params constructor_test_indices Sort.type0] Monomorphic_ctx).
Example constructor_checks_dependent_index :
  constructor_test_run constructor_test_indexed constructor_test_indices
    (constructor_test_raw constructor_test_args [Ast.tRel 0] 1) ↦
    constructor_test_result (constructor_test_raw constructor_test_args [Ast.tRel 0] 1) [Sort.type0].
Proof. unfold constructor_test_indexed, constructor_test_indices. constructor_exec. Qed.
Example constructor_rejects_bad_index :
  constructor_test_run constructor_test_indexed constructor_test_indices
    (constructor_test_raw constructor_test_args [Ast.tSort Sort.type0] 1) ↦ None.
Proof. unfold constructor_test_indexed, constructor_test_indices. constructor_exec. Qed.
Example constructor_rejects_unbound_index :
  constructor_test_run constructor_test_indexed constructor_test_indices
    (constructor_test_raw constructor_test_args [Ast.tRel 2] 1) ↦ None.
Proof. unfold constructor_test_indexed, constructor_test_indices. constructor_exec. Qed.

Definition constructor_test_let_args :=
  Ast.Env.vdef heads_name (Ast.tRel 0) (Ast.tRel 1) :: constructor_test_args.
Example constructor_preserves_argument_let :
  constructor_test_run constructor_test_indexed constructor_test_indices
    (constructor_test_raw constructor_test_let_args [Ast.tRel 0] 1) ↦
    constructor_test_result (constructor_test_raw constructor_test_let_args [Ast.tRel 0] 1)
      [Sort.type0; Sort.type0].
Proof. unfold constructor_test_indexed, constructor_test_indices, constructor_test_let_args. constructor_exec. Qed.
Example constructor_does_not_count_let_as_argument :
  constructor_test_run constructor_test_indexed constructor_test_indices
    (constructor_test_raw constructor_test_let_args [Ast.tRel 0] 2) ↦ None.
Proof. unfold constructor_test_indexed, constructor_test_indices, constructor_test_let_args. constructor_exec. Qed.
Example constructor_rejects_malformed_stored_type :
  constructor_test_run staged_test_declarations []
    {| Ast.Env.cstr_name := Ast.Env.cstr_name (constructor_test_raw constructor_test_args [] 1);
       Ast.Env.cstr_args := constructor_test_args; Ast.Env.cstr_indices := [];
       Ast.Env.cstr_type := Ast.tSort Sort.type0; Ast.Env.cstr_arity := 1 |} ↦ None.
Proof. constructor_exec. Qed.

Example constructor_checks_argument_cast :
  constructor_test_run staged_test_declarations []
    (constructor_test_raw [Ast.Env.vass heads_name
      (Ast.tCast (Ast.tRel 0) Cast (Ast.tSort Sort.type0))] [] 1) ↦
    constructor_test_result (constructor_test_raw constructor_test_args [] 1) [Sort.type0].
Proof. constructor_exec. Qed.
Example constructor_checks_index_cast :
  constructor_test_run constructor_test_indexed constructor_test_indices
    (constructor_test_raw constructor_test_args [Ast.tCast (Ast.tRel 0) Cast (Ast.tRel 1)] 1) ↦
    constructor_test_result (constructor_test_raw constructor_test_args [Ast.tRel 0] 1) [Sort.type0].
Proof. unfold constructor_test_indexed, constructor_test_indices. constructor_exec. Qed.
Example constructor_rejects_bad_argument_cast :
  constructor_test_run staged_test_declarations []
    (constructor_test_raw [Ast.Env.vass heads_name
      (Ast.tCast (Ast.tRel 0) Cast (Ast.tSort Sort.sProp))] [] 1) ↦ None.
Proof. constructor_exec. Qed.
Example constructor_checks_stored_type_cast :
  constructor_test_run staged_test_declarations []
    {| Ast.Env.cstr_name := Ast.Env.cstr_name (constructor_test_raw constructor_test_args [] 1);
       Ast.Env.cstr_args := constructor_test_args; Ast.Env.cstr_indices := [];
       Ast.Env.cstr_type := Ast.tCast
         (Ast.Env.cstr_type (constructor_test_raw constructor_test_args [] 1)) Cast
         (Ast.tSort (Sort.super Sort.type0)); Ast.Env.cstr_arity := 1 |} ↦
    constructor_test_result (constructor_test_raw constructor_test_args [] 1) [Sort.type0].
Proof. constructor_exec. Qed.

(** * TemplateDirectBlockConstructorTests *)
Set Default Goal Selector "1".
Import utils.
Import BasicAst Universes.
Import Ast.
Import TemplateConversion TemplateConversionTwoContexts TemplateConversionBackend TemplateSyntaxEquality TemplateConversionPartial TemplateConversionSplitValues PartialFixpoint TemplateConversionTestFixtures TemplateDirectCheckApplication TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectCheckEliminations TemplateDirectConstructorCheck TemplateDirectConstructorCheck TemplateDirectConversionModel TemplateDirectConstructorCheck TemplateConstructorReadback TemplateDirectCheck TemplateDirectCheckEliminations TemplateDirectCheckEliminations TemplateDirectCheckApplication TemplateDirectDeclarationCheck TemplateStaged TemplateStaged TemplateDirectDeclarationTests TemplateDirectCheckTests TemplateDirectCheckTests TemplateStagedTests.
Import Util Partial.
Import ssreflect ssrbool.
Set Default Goal Selector "!".

Definition block_test_named i args arity :=
  {| Ast.Env.cstr_name := Ast.Env.cstr_name (constructor_test_raw [] [] 0);
     Ast.Env.cstr_args := args; Ast.Env.cstr_indices := [];
     Ast.Env.cstr_type := TemplateConstructorReadback.template_constructor_type
       heads_box.(inductive_mind) i [] constructor_test_params args [];
     Ast.Env.cstr_arity := arity |}.
Definition block_test_encoded ninds i args arity :=
  direct_abstract_constructor heads_box.(inductive_mind) ninds 1 [] (block_test_named i args arity).
Definition block_test_data ninds i args arity sorts :=
  {| direct_constructor_checked := block_test_encoded ninds i args arity; direct_constructor_sorts := sorts |}.
Definition block_test_run ds ninds i raws :=
  staged_block_constructors ds declaration_test_levels UnivConstraintSet.empty MetaRocq.Common.Environment.Retroknowledge.empty declaration_test_sort
    (fun _ _ _ => false) heads_box.(inductive_mind) ninds i [] constructor_test_params [] raws.
Definition block_test_recursive_args := [Ast.Env.vass heads_name
  (Ast.mkApps (Ast.tInd heads_box []) [Ast.tRel 0])].
Definition block_test_mutual := stage_arities heads_declarations heads_box.(inductive_mind)
  (staged_test_block constructor_test_params
    [staged_test_body constructor_test_params [] Sort.type0;
     staged_test_body constructor_test_params [] Sort.type0] Monomorphic_ctx).
Definition block_test_let_args := [Ast.Env.vdef heads_name (Ast.tRel 0) (Ast.tSort Sort.type0)].
Definition block_test_cast_args := [Ast.Env.vass heads_name
  (Ast.tCast (Ast.tRel 0) Cast (Ast.tSort Sort.type0))].

Ltac block_constructor_exec :=
  cbv beta iota zeta delta [block_test_run block_test_encoded block_test_named block_test_data
    block_test_recursive_args block_test_let_args block_test_cast_args
    constructor_test_raw constructor_test_params constructor_test_args heads_parameter
    staged_block_constructors staged_prepared_block_constructors direct_block_constructors direct_block_constructor];
  repeat match goal with
  | |- context [direct_name_constructor ?kn ?n ?p ?u ?raw] =>
      let result := eval vm_compute in (direct_name_constructor kn n p u raw) in
      change (direct_name_constructor kn n p u raw) with result
  | |- context [direct_abstract_constructor ?kn ?n ?p ?u ?raw] =>
      let result := eval vm_compute in (direct_abstract_constructor kn n p u raw) in
      change (direct_abstract_constructor kn n p u raw) with result
  end;
  constructor_exec.

Example block_constructor_empty_list : block_test_run staged_test_declarations 1 0 [] ↦ Some [].
Proof. block_constructor_exec. Qed.
Example block_constructor_roundtrip :
  block_test_run staged_test_declarations 1 0 [block_test_encoded 1 0 constructor_test_args 1] ↦
    Some [block_test_data 1 0 constructor_test_args 1 [Sort.type0]].
Proof. block_constructor_exec. Qed.
Example block_constructor_recursive_reference :
  block_test_run staged_test_declarations 1 0 [block_test_encoded 1 0 block_test_recursive_args 1] ↦
    Some [block_test_data 1 0 block_test_recursive_args 1 [Sort.type0]].
Proof. block_constructor_exec. Qed.
Example block_constructor_mutual_first :
  block_test_run block_test_mutual 2 0 [block_test_encoded 2 0 block_test_recursive_args 1] ↦
    Some [block_test_data 2 0 block_test_recursive_args 1 [Sort.type0]].
Proof. block_constructor_exec. Qed.
Example block_constructor_mutual_second :
  block_test_run block_test_mutual 2 1 [block_test_encoded 2 1 block_test_recursive_args 1] ↦
    Some [block_test_data 2 1 block_test_recursive_args 1 [Sort.type0]].
Proof. block_constructor_exec. Qed.
Example block_constructor_later_entry :
  block_test_run staged_test_declarations 1 0
    [block_test_encoded 1 0 [] 0; block_test_encoded 1 0 block_test_recursive_args 1] ↦
    Some [block_test_data 1 0 [] 0 []; block_test_data 1 0 block_test_recursive_args 1 [Sort.type0]].
Proof. block_constructor_exec. Qed.
Example block_constructor_rejects_later_entry :
  block_test_run staged_test_declarations 1 0
    [block_test_encoded 1 0 [] 0; block_test_encoded 1 0 constructor_test_args 0] ↦ None.
Proof. block_constructor_exec. Qed.
Example block_constructor_preserves_let :
  block_test_run staged_test_declarations 1 0 [block_test_encoded 1 0 block_test_let_args 0] ↦
    Some [block_test_data 1 0 block_test_let_args 0 [Sort.super Sort.type0]].
Proof. block_constructor_exec. Qed.
Example block_constructor_adapts_cast :
  block_test_run staged_test_declarations 1 0 [block_test_encoded 1 0 block_test_cast_args 1] ↦
    Some [block_test_data 1 0 constructor_test_args 1 [Sort.type0]].
Proof. block_constructor_exec. Qed.

Definition block_test_nested_args :=
  [Ast.Env.vass heads_name (Ast.mkApps (Ast.tInd heads_box []) [Ast.tRel 0]);
   Ast.Env.vdef heads_name (Ast.tRel 0) (Ast.tSort Sort.type0)].
Definition block_test_other_args := [Ast.Env.vass heads_name
  (Ast.mkApps (Ast.tInd (mkInd heads_box.(inductive_mind) 1) []) [Ast.tRel 0])].
Example block_constructor_binder_offsets :
  block_test_run staged_test_declarations 1 0 [block_test_encoded 1 0 block_test_nested_args 1] ↦
    Some [block_test_data 1 0 block_test_nested_args 1 [Sort.type0; Sort.super Sort.type0]].
Proof. unfold block_test_nested_args. block_constructor_exec. Qed.
Example block_constructor_other_mutual_reference :
  block_test_run block_test_mutual 2 0 [block_test_encoded 2 0 block_test_other_args 1] ↦
    Some [block_test_data 2 0 block_test_other_args 1 [Sort.type0]].
Proof. unfold block_test_other_args. block_constructor_exec. Qed.
Example block_constructor_unbound_reference :
  block_test_run staged_test_declarations 1 0
    [block_test_encoded 1 0 [Ast.Env.vass heads_name (Ast.tRel 99)] 1] ↦ None.
Proof. block_constructor_exec. Qed.

(** * TemplateDirectInductiveSortTests *)
Set Default Goal Selector "1".
Import utils.
Import BasicAst Universes.
Import Ast.
Import TemplateDirectInductive TemplateDirectConstructorCheck TemplateDirectCheckTests TemplateDirectConstructorCheck.
Import ssreflect ssrbool.
Set Default Goal Selector "!".

Definition sort_test_named args indices := constructor_test_raw args indices 1.
Definition sort_test_data := sort_test_named constructor_test_args [].
Definition sort_test_indexed := sort_test_named constructor_test_args [Ast.tRel 0].
Definition sort_test_proof := sort_test_named
  [Ast.Env.vass {| binder_name := nAnon; binder_relevance := Irrelevant |} (Ast.tRel 0)] [].
Definition sort_test_let := sort_test_named block_test_let_args [].
Definition sort_test_run := direct_inductive_sorts UnivConstraintSet.empty.
Definition sort_test_block := direct_block_sorts heads_box.(inductive_mind) 1 1 [] UnivConstraintSet.empty.
Ltac sort_test_exec := vm_compute; reflexivity.

Example sort_extract_assumptions :
  direct_assumption_sorts (constructor_test_args ++ block_test_let_args)
    [Sort.type0; Sort.super Sort.type0] = Some [Sort.type0].
Proof. sort_test_exec. Qed.
Example sort_missing_metadata : direct_assumption_sorts constructor_test_args [] = None.
Proof. sort_test_exec. Qed.
Example sort_excess_metadata : direct_assumption_sorts [] [Sort.type0] = None.
Proof. sort_test_exec. Qed.
Example sort_empty_sprop : sort_test_run (Some IntoAny) [] [] Finite Sort.sSProp = true.
Proof. sort_test_exec. Qed.
Example sort_sprop_uncovered_data :
  sort_test_run (Some IntoAny) [sort_test_data] [[Sort.type0]] Finite Sort.sSProp = false.
Proof. sort_test_exec. Qed.
Example sort_sprop_indexed_data :
  sort_test_run (Some IntoAny) [sort_test_indexed] [[Sort.type0]] Finite Sort.sSProp = true.
Proof. sort_test_exec. Qed.
Example sort_sprop_wrong_index :
  sort_test_run (Some IntoAny) [sort_test_named constructor_test_args [Ast.tRel 1]]
    [[Sort.type0]] Finite Sort.sSProp = false.
Proof. sort_test_exec. Qed.
Example sort_sprop_proof_field :
  sort_test_run (Some IntoAny) [sort_test_proof] [[Sort.sSProp]] Finite Sort.sSProp = true.
Proof. sort_test_exec. Qed.
Example sort_sprop_let_field : sort_test_run (Some IntoAny) [sort_test_let] [[]] Finite Sort.sSProp = true.
Proof. sort_test_exec. Qed.
Example sort_sprop_multiple_constructors :
  sort_test_run (Some IntoAny) [sort_test_proof; sort_test_proof] [[Sort.sSProp]; [Sort.sSProp]]
    Finite Sort.sSProp = false.
Proof. sort_test_exec. Qed.
Example sort_sprop_restricted_elimination :
  sort_test_run (Some IntoSProp) [sort_test_data; sort_test_data] [[Sort.type0]; [Sort.type0]]
    Finite Sort.sSProp = true.
Proof. sort_test_exec. Qed.
Example sort_prop_empty : sort_test_run (Some IntoAny) [] [] Finite Sort.sProp = true.
Proof. sort_test_exec. Qed.
Example sort_prop_proof : sort_test_run (Some IntoAny) [sort_test_proof] [[Sort.sProp]] Finite Sort.sProp = true.
Proof. sort_test_exec. Qed.
Example sort_prop_data_elimination :
  sort_test_run (Some IntoAny) [sort_test_data] [[Sort.type0]] Finite Sort.sProp = false.
Proof. sort_test_exec. Qed.
Example sort_prop_restricted_elimination :
  sort_test_run (Some IntoProp) [sort_test_data] [[Sort.type0]] Finite Sort.sProp = true.
Proof. sort_test_exec. Qed.
Example sort_type_bounded :
  sort_test_run (Some IntoAny) [sort_test_data] [[Sort.type0]] Finite Sort.type0 = true.
Proof. sort_test_exec. Qed.
Example sort_type_unbounded :
  sort_test_run (Some IntoAny) [sort_test_data] [[Sort.super Sort.type0]] Finite Sort.type0 = false.
Proof. sort_test_exec. Qed.
Example sort_type_sprop_field :
  sort_test_run (Some IntoAny) [sort_test_data] [[Sort.sSProp]] Finite Sort.type0 = true.
Proof. sort_test_exec. Qed.
Example sort_type_prop_field :
  sort_test_run (Some IntoAny) [sort_test_data] [[Sort.sProp]] Finite Sort.type0 = true.
Proof. sort_test_exec. Qed.
Example sort_type_requires_permission : sort_test_run (Some IntoSProp) [] [] Finite Sort.type0 = false.
Proof. sort_test_exec. Qed.
Example sort_encoded_constructor :
  sort_test_block (Some IntoAny) [block_test_data 1 0 block_test_recursive_args 1 [Sort.type0]]
    Finite Sort.type0 = true.
Proof. sort_test_exec. Qed.
Example sort_encoded_let :
  sort_test_block (Some IntoAny) [block_test_data 1 0 block_test_let_args 0 [Sort.super Sort.type0]]
    Finite Sort.type0 = true.
Proof. sort_test_exec. Qed.
Example sort_encoded_missing_metadata :
  sort_test_block (Some IntoAny) [block_test_data 1 0 constructor_test_args 1 []] Finite Sort.type0 = false.
Proof. sort_test_exec. Qed.
