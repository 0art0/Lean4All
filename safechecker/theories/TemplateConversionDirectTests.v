(* Distributed under the terms of the MIT license. *)
(** Fixtures for the direct Template checkers: declarations, contexts and
    typings that the split tests reuse. *)

(** * [TemplateConversionParityTests] *)
From MetaRocq.Utils Require utils.
From MetaRocq.Common Require config BasicAst Universes UnivConstraintType uGraph.
From MetaRocq.PCUIC Require PCUICAst PCUICTyping PCUICReflect.
From MetaRocq.PCUIC.Typing Require PCUICContextConversionTyp.
From MetaRocq.PCUIC.Conversion Require PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
From MetaRocq.SafeChecker Require PCUICSafeConversionComplete PCUICComponentRefutationTests PCUICSafeConversionViewTests TemplateConversion PCUICSafeConversionAttemptTests PCUICUncheckedGuard.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
Module TemplateConversionParityTests.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** The same inputs and expected verdicts as the certified comparison suite.
    Supplied typing witnesses are retained to share fixtures; the raw checker
    does not inspect them. One annotation-erasure collision is asserted as an
    explicit difference, rather than excluded from the suite. *)
Import utils.
Import config BasicAst Universes UnivConstraintType uGraph.
Import PCUICAst PCUICTyping PCUICReflect.
Import PCUICContextConversionTyp.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
Import PCUICSafeConversionComplete PCUICComponentRefutationTests PCUICSafeConversionViewTests.
Import PCUICToTemplate.
Import TemplateConversion PCUICSafeConversionAttemptTests PCUICUncheckedGuard.
Set Default Goal Selector "!".
#[local] Existing Instance sprop_checker_flags.
#[local] Existing Instances accept_all_guard accept_all_guard_correct.

Example projection_parameter_annotations_have_identical_erasure :
  trans (view_par_proj [tInd view_record_ind [] []] (tRel 0)) =
  trans (view_par_proj [view_boxed_record] (tRel 0)).
Proof. reflexivity. Qed.

End TemplateConversionParityTests.

(** * [TemplateConversionCoherenceTests] *)
From MetaRocq.PCUIC Require PCUICCumulativitySpec.
From MetaRocq.SafeChecker Require TemplateFixpointCompleteness TemplateConversionSimulations.
From Stdlib Require ssreflect ssrbool.
Module TemplateConversionCoherenceTests.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** The annotation-only rejection fixture has no pair of typing certificates
    under the existing recovery hypotheses. This is a logical regression, not
    a computation test quantified over possibly inconsistent typing witnesses. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.
Import PCUICSafeConversionComplete PCUICSafeConversionViewTests TemplateFixpointCompleteness TemplateConversionSimulations.TemplateConversionCoherence TemplateConversionParityTests.
Import ssreflect ssrbool.
Set Default Goal Selector "!".
#[local] Existing Instance sprop_checker_flags.

Theorem projection_parameter_fixture_has_no_typed_pair
  {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect}
  (wfΣ : wf view_record_env) (hInj : Property1 view_record_env)
  (hNorm : TypingCertificates.DeepNormalizationIn view_record_env)
  (hComparison : DeclarativeComparisonInjectivity view_record_env)
  (guards : forall kind Γ ds, {guard kind view_record_env Γ ds} +
    {~ guard kind view_record_env Γ ds})
  (ht : ∥ typing view_record_env view_app_context
    (view_par_proj [tInd view_record_ind [] []] (tRel 0)) view_boxed_record ∥)
  (hu : ∥ typing view_record_env view_app_context
    (view_par_proj [view_boxed_record] (tRel 0)) view_boxed_record ∥)
  (hAs : ∥ typing view_record_env view_app_context view_boxed_record (tSort Sort.type1) ∥) :
  False.
Proof.
  pose proof (accepted := certified_view_equal_erasure wfΣ hInj hNorm hComparison
    guards ht hu hAs projection_parameter_annotations_have_identical_erasure).
  assert (rejected : conversion_answer
    (isconv_term_view (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison) ht hu hAs) = false).
  { reflexivity. }
  congruence.
Qed.
End TemplateConversionCoherenceTests.

(** * [TemplateConversionTests] *)
From MetaRocq.Template Require Ast AstUtils TemplateBasicAst.
Module TemplateConversionTests.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Computation tests of the Template-only prototype. These definitions use
    raw Template syntax and require no PCUIC sources or typing witnesses. *)
Import utils.
Import BasicAst Universes.
Import Ast AstUtils TemplateBasicAst.
Import TemplateConversion.
Import ssreflect ssrbool.
Local Open Scope string_scope.
Module R := Ast.
Module RE := Ast.Env.
Module RB := TemplateBasicAst.
Definition direct_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition direct_other_name : aname := {| binder_name := nNamed "x"; binder_relevance := Relevant |}.
Definition direct_bool := mkInd (MPfile [],"DirectBool") 0.
Definition direct_wrapper := mkInd (MPfile [],"DirectWrapper") 0.
Definition direct_record := mkInd (MPfile [],"DirectRecord") 0.
Definition direct_coind := mkInd (MPfile [],"DirectCoind") 0.
Definition direct_stream := mkInd (MPfile [],"DirectStream") 0.
Definition direct_proof := mkInd (MPfile [],"DirectProof") 0.
Definition direct_B := R.tInd direct_bool [].
Definition direct_W := R.tInd direct_wrapper [].
Definition direct_R := R.tInd direct_record [].
Definition direct_C := R.tInd direct_coind [].
Definition direct_S := R.tInd direct_stream [].
Definition direct_false := R.tConstruct direct_bool 0 [].
Definition direct_true := R.tConstruct direct_bool 1 [].
Definition direct_P := R.mkApps (R.tInd direct_proof []) [direct_true].
Definition direct_arrow A B := R.tProd direct_name A B.
Definition direct_id := R.tLambda direct_name direct_B (R.tRel 0).
Definition direct_box x := R.mkApps (R.tConstruct direct_record 0 []) [x].
Definition direct_projection := mkProjection direct_record 0 0.
Fixpoint direct_constructor_arguments arity ty : RE.context :=
 match arity,ty with
 | S n,R.tProd na A B => direct_constructor_arguments n B ++ [RE.vass na A]
 | _,_ => [] end.
Definition direct_ctor name ty arity : RE.constructor_body :=
 {| RE.cstr_name := name; RE.cstr_args := direct_constructor_arguments arity ty; RE.cstr_indices := [];
    RE.cstr_type := ty; RE.cstr_arity := arity |}.
Definition direct_projection_body name ty : RE.projection_body :=
 {| RE.proj_name := name; RE.proj_relevance := Relevant; RE.proj_type := ty |}.
Definition direct_ind_body name s relevance ctors projs : RE.one_inductive_body :=
 {| RE.ind_name := name; RE.ind_indices := []; RE.ind_sort := s;
    RE.ind_type := R.tSort s; RE.ind_kelim := IntoAny;
    RE.ind_ctors := ctors; RE.ind_projs := projs; RE.ind_relevance := relevance |}.
Definition direct_block finite body : RE.mutual_inductive_body :=
 {| RE.ind_finite := finite; RE.ind_npars := 0; RE.ind_params := [];
    RE.ind_bodies := [body]; RE.ind_universes := Monomorphic_ctx; RE.ind_variance := None |}.
Definition direct_axiom_kn := (MPfile [],"DirectAxiom").
Definition direct_alias_kn := (MPfile [],"DirectAlias").
Definition direct_global_constant body : RE.constant_body :=
 {| RE.cst_type := direct_B; RE.cst_body := body;
    RE.cst_universes := Monomorphic_ctx; RE.cst_relevance := Relevant |}.
Definition direct_env : RE.global_declarations :=
 [(direct_bool.(inductive_mind), RE.InductiveDecl (direct_block Finite
    (direct_ind_body "Bool" Sort.type0 Relevant
      [direct_ctor "false" (R.tRel 0) 0; direct_ctor "true" (R.tRel 0) 0] [])));
  (direct_record.(inductive_mind), RE.InductiveDecl (direct_block BiFinite
    (direct_ind_body "Box" Sort.type0 Relevant
      [direct_ctor "box" (direct_arrow direct_B (R.tRel 1)) 1]
      [direct_projection_body "field" direct_B])));
  (direct_wrapper.(inductive_mind), RE.InductiveDecl (direct_block Finite
    (direct_ind_body "Wrapper" Sort.type0 Relevant
      [direct_ctor "wrap" (direct_arrow direct_B (R.tRel 1)) 1] [])));
  (direct_coind.(inductive_mind), RE.InductiveDecl (direct_block CoFinite
    (direct_ind_body "Coind" Sort.type0 Relevant
      [direct_ctor "next" (direct_arrow direct_B (R.tRel 1)) 1] [])));
  (direct_stream.(inductive_mind), RE.InductiveDecl (direct_block CoFinite
    (direct_ind_body "Stream" Sort.type0 Relevant
      [direct_ctor "cons" (direct_arrow direct_B (direct_arrow (R.tRel 1) (R.tRel 2))) 2]
      [direct_projection_body "head" direct_B; direct_projection_body "tail" direct_S])));
  (direct_proof.(inductive_mind), RE.InductiveDecl (direct_block Finite
    {| RE.ind_name := "Proof"; RE.ind_indices := [RE.vass direct_name direct_B];
       RE.ind_sort := Sort.sSProp; RE.ind_type := direct_arrow direct_B (R.tSort Sort.sSProp);
       RE.ind_kelim := IntoAny; RE.ind_relevance := Irrelevant;
       RE.ind_ctors := [{| RE.cstr_name := "proof"; RE.cstr_args := []; RE.cstr_indices := [direct_true];
         RE.cstr_type := R.mkApps (R.tRel 0) [direct_true]; RE.cstr_arity := 0 |}]; RE.ind_projs := [] |}));
  (direct_axiom_kn,RE.ConstantDecl (direct_global_constant None));
  (direct_alias_kn,RE.ConstantDecl (direct_global_constant (Some direct_true)))].
Definition direct_value_context := [RE.vass direct_name direct_B].
Definition direct_function_context := [RE.vass direct_name (direct_arrow direct_B direct_B)].
Definition direct_case_info : case_info :=
 {| ci_ind := direct_bool; ci_npar := 0; ci_relevance := Relevant |}.
Definition direct_predicate : R.predicate R.term :=
 {| R.puinst := []; R.pparams := []; R.pcontext := [direct_name]; R.preturn := direct_B; R.pinvert := None |}.
Definition direct_branch body : R.branch R.term := {| R.bcontext := []; R.bbody := body |}.
Definition direct_case c last := R.tCase direct_case_info direct_predicate c
 [direct_branch direct_false; direct_branch last].
Definition direct_fix body : RB.mfixpoint R.term :=
 [{| RB.dname := direct_name; RB.dtype := direct_arrow direct_B direct_B;
     RB.dbody := R.tLambda direct_name direct_B body; RB.rarg := 0 |}].
Definition direct_cofix body : RB.mfixpoint R.term :=
 [{| RB.dname := direct_name; RB.dtype := direct_C;
     RB.dbody := R.mkApps (R.tConstruct direct_coind 0 []) [body]; RB.rarg := 0 |}].
Definition direct_stream_block head : RB.mfixpoint R.term :=
 [{| RB.dname := direct_name; RB.dtype := direct_S;
     RB.dbody := R.mkApps (R.tConstruct direct_stream 0 []) [head;R.tRel 0]; RB.rarg := 0 |}].

(** A match that stores its indices is compared at declared types: each
    branch body at its branch's motive application, read off the
    declaration rather than inferred from the body. *)
Definition direct_indexed_case c last := R.tCase direct_case_info
 {| R.puinst := []; R.pparams := []; R.pcontext := [direct_name]; R.preturn := direct_B; R.pinvert := Some [] |}
 c [direct_branch direct_false; direct_branch last].
Definition direct_beta_alias :=
 R.mkApps (R.tLambda direct_name (R.tVar "unknown") (R.tConst direct_alias_kn [])) [direct_true].
(** Recursive bodies are compared at their declared type, so a body whose
    type cannot be inferred is still compared by reduction. *)
Definition direct_uninferable_cofix : RB.mfixpoint R.term :=
 [{| RB.dname := direct_name; RB.dtype := direct_C;
     RB.dbody := R.mkApps (R.tLambda direct_name (R.tVar "unknown")
       (R.mkApps (R.tConstruct direct_coind 0 []) [direct_true])) [direct_true]; RB.rarg := 0 |}].
Definition direct_proof_case_info : case_info :=
 {| ci_ind := direct_proof; ci_npar := 0; ci_relevance := Relevant |}.
Definition direct_proof_predicate : R.predicate R.term :=
 {| R.puinst := []; R.pparams := []; R.pcontext := [direct_name;direct_name]; R.preturn := direct_B;
    R.pinvert := Some [direct_true] |}.
Definition direct_dependent_function_type :=
 R.tProd direct_name (R.tSort Sort.type0) (R.tProd direct_name (R.tRel 0) (R.tRel 1)).
Definition direct_parameterized_record := mkInd (MPfile [],"DirectParameterizedRecord") 0.
Definition direct_parameterized_type A := R.mkApps (R.tInd direct_parameterized_record []) [A].
Definition direct_parameterized_body : RE.one_inductive_body :=
 {| RE.ind_name := "ParameterizedRecord"; RE.ind_indices := []; RE.ind_sort := Sort.type0;
    RE.ind_type := direct_arrow (R.tSort Sort.type0) (R.tSort Sort.type0);
    RE.ind_kelim := IntoAny; RE.ind_relevance := Relevant;
    RE.ind_ctors :=
     [{| RE.cstr_name := "parameterized_box";
         RE.cstr_args := [RE.vass direct_name (R.tRel 0)]; RE.cstr_indices := [];
         RE.cstr_type := direct_arrow (R.tSort Sort.type0)
           (direct_arrow (R.tRel 0) (R.mkApps (R.tRel 2) [R.tRel 1])); RE.cstr_arity := 1 |}];
    RE.ind_projs := [direct_projection_body "parameterized_field" (R.tRel 1)] |}.
Definition direct_parameterized_env : RE.global_declarations :=
 (direct_parameterized_record.(inductive_mind), RE.InductiveDecl
   {| RE.ind_finite := BiFinite; RE.ind_npars := 1;
      RE.ind_params := [RE.vass direct_name (R.tSort Sort.type0)];
      RE.ind_bodies := [direct_parameterized_body]; RE.ind_universes := Monomorphic_ctx;
      RE.ind_variance := None |}) :: direct_env.
Definition direct_parameterized_projection := mkProjection direct_parameterized_record 1 0.
Definition direct_parameterized_box A x := R.mkApps (R.tConstruct direct_parameterized_record 0 []) [A;x].
Definition direct_field_case_info : case_info :=
 {| ci_ind := direct_wrapper; ci_npar := 0; ci_relevance := Relevant |}.
Definition direct_field_branch body : R.branch R.term := {| R.bcontext := [direct_name]; R.bbody := body |}.
Example direct_universe_constraints_are_decided :
 template_sort_compare (template_constraint_universes UnivConstraintSet.empty)
   Sort.type0 Sort.type1 = Some false.
Proof. vm_compute. reflexivity. Qed.
Example direct_universe_instance_constraints_are_decided :
 template_instance_compare (template_constraint_universes UnivConstraintSet.empty)
   [Universe.make LevelExpr.set] [Universe.make LevelExpr.type1] = Some false.
Proof. vm_compute. reflexivity. Qed.

Definition direct_parameterized_constructor_type :=
 direct_arrow (R.tSort Sort.type0) (direct_arrow (R.tRel 0) (direct_parameterized_type (R.tRel 1))).
Definition direct_parameterized_variant := mkInd (MPfile [],"DirectParameterizedVariant") 0.
Definition direct_parameterized_variant_type A := R.mkApps (R.tInd direct_parameterized_variant []) [A].
Definition direct_parameterized_variant_box A x := R.mkApps (R.tConstruct direct_parameterized_variant 0 []) [A;x].
Definition direct_parameterized_case_env : RE.global_declarations :=
 (direct_parameterized_variant.(inductive_mind), RE.InductiveDecl
   {| RE.ind_finite := Finite; RE.ind_npars := 1;
      RE.ind_params := [RE.vass direct_name (R.tSort Sort.type0)];
      RE.ind_bodies :=
       [{| RE.ind_name := "Variant"; RE.ind_indices := []; RE.ind_sort := Sort.type0;
           RE.ind_type := direct_parameterized_body.(RE.ind_type); RE.ind_kelim := IntoAny;
           RE.ind_relevance := Relevant; RE.ind_ctors := direct_parameterized_body.(RE.ind_ctors);
           RE.ind_projs := [] |}];
      RE.ind_universes := Monomorphic_ctx; RE.ind_variance := None |}) :: direct_env.
Definition direct_parameterized_case_info : case_info :=
 {| ci_ind := direct_parameterized_variant; ci_npar := 1; ci_relevance := Relevant |}.
Definition direct_parameterized_predicate : R.predicate R.term :=
 {| R.puinst := []; R.pparams := [direct_B]; R.pcontext := [direct_name]; R.preturn := direct_B; R.pinvert := None |}.
Definition direct_second_argument_fix : RB.mfixpoint R.term :=
 [{| RB.dname := direct_name;
     RB.dtype := direct_arrow direct_B (direct_arrow direct_B direct_B);
     RB.dbody := R.tLambda direct_name direct_B (R.tLambda direct_name direct_B (R.tRel 0)); RB.rarg := 1 |}].
Definition direct_named_fix : RB.mfixpoint R.term :=
 [{| RB.dname := direct_other_name; RB.dtype := direct_arrow direct_B direct_B;
     RB.dbody := R.tLambda direct_other_name direct_B (R.tRel 0); RB.rarg := 0 |}].
Definition direct_mutual_cofix last : RB.mfixpoint R.term :=
 (direct_cofix direct_true) ++ (direct_cofix last).
Definition direct_omega_lambda := R.tLambda direct_name direct_B (R.mkApps (R.tRel 0) [R.tRel 0]).
(** Let-bindings in parameters and constructor telescopes are retained by
    Template declarations, although they are not explicit constructor arguments. *)
Definition direct_let_ind := mkInd (MPfile [],"DirectLetFields") 0.
Definition direct_let_parameters : RE.context :=
 [RE.vdef direct_name (R.tRel 0) (R.tSort Sort.type0);
  RE.vass direct_name (R.tSort Sort.type0)].
Definition direct_let_fields : RE.context :=
 [RE.vdef direct_name (R.tRel 0) (R.tRel 1); RE.vass direct_name (R.tRel 0)].
Definition direct_let_constructor : RE.constructor_body :=
 {| RE.cstr_name := "let_fields"; RE.cstr_args := direct_let_fields; RE.cstr_indices := [];
    RE.cstr_type := R.tProd direct_name (R.tSort Sort.type0)
      (R.tLetIn direct_name (R.tRel 0) (R.tSort Sort.type0)
        (R.tProd direct_name (R.tRel 0)
          (R.tLetIn direct_name (R.tRel 0) (R.tRel 1) (R.mkApps (R.tRel 4) [R.tRel 3]))));
    RE.cstr_arity := 1 |}.
Definition direct_let_env : RE.global_declarations :=
 (direct_let_ind.(inductive_mind),RE.InductiveDecl
  {| RE.ind_finite := Finite; RE.ind_npars := 1; RE.ind_params := direct_let_parameters;
     RE.ind_bodies :=
      [{| RE.ind_name := "LetFields"; RE.ind_indices := []; RE.ind_sort := Sort.type0;
          RE.ind_type := R.tProd direct_name (R.tSort Sort.type0)
            (R.tLetIn direct_name (R.tRel 0) (R.tSort Sort.type0) (R.tSort Sort.type0));
          RE.ind_kelim := IntoAny; RE.ind_relevance := Relevant;
          RE.ind_ctors := [direct_let_constructor]; RE.ind_projs := [] |}];
     RE.ind_universes := Monomorphic_ctx; RE.ind_variance := None |}) :: direct_env.
Definition direct_let_case x body :=
 R.tCase {| ci_ind := direct_let_ind; ci_npar := 1; ci_relevance := Relevant |}
   direct_parameterized_predicate x
   [{| R.bcontext := [direct_name;direct_name]; R.bbody := body |}].
Example direct_parameter_let_is_materialized :
 template_parameter_values
   {| RE.ind_finite := Finite; RE.ind_npars := 1; RE.ind_params := direct_let_parameters;
      RE.ind_bodies := []; RE.ind_universes := Monomorphic_ctx; RE.ind_variance := None |}
   [] [direct_B] = Some [direct_B;direct_B].
Proof. vm_compute. reflexivity. Qed.
Definition direct_index_let_ind := mkInd (MPfile [],"DirectIndexLet") 0.
Definition direct_index_let_env : RE.global_declarations :=
 (direct_index_let_ind.(inductive_mind),RE.InductiveDecl (direct_block Finite
  {| RE.ind_name := "IndexLet"; RE.ind_indices := direct_let_parameters; RE.ind_sort := Sort.type1;
     RE.ind_type := R.tProd direct_name (R.tSort Sort.type0)
       (R.tLetIn direct_name (R.tRel 0) (R.tSort Sort.type0) (R.tSort Sort.type1));
     RE.ind_kelim := IntoAny; RE.ind_relevance := Relevant;
     RE.ind_ctors := [{| RE.cstr_name := "index_let"; RE.cstr_args := []; RE.cstr_indices := [direct_B];
       RE.cstr_type := R.mkApps (R.tRel 0) [direct_B]; RE.cstr_arity := 0 |}]; RE.ind_projs := [] |})) :: direct_env.
Definition direct_index_let_case c body :=
 R.tCase {| ci_ind := direct_index_let_ind; ci_npar := 0; ci_relevance := Relevant |}
   {| R.puinst := []; R.pparams := []; R.pcontext := [direct_name;direct_name;direct_name];
      R.preturn := R.tRel 1; R.pinvert := None |} c [direct_branch body].
Definition direct_index_let_context :=
 [RE.vass direct_name (R.mkApps (R.tInd direct_index_let_ind []) [direct_B])].
(** The indices are read through the parameter and the fields: [tag A a]
    has index [a]. *)
Definition direct_tag_ind := mkInd (MPfile [],"DirectTag") 0.
Definition direct_tag_env : RE.global_declarations :=
 (direct_tag_ind.(inductive_mind),RE.InductiveDecl
  {| RE.ind_finite := Finite; RE.ind_npars := 1;
     RE.ind_params := [RE.vass direct_name (R.tSort Sort.type0)];
     RE.ind_bodies := [{| RE.ind_name := "Tag"; RE.ind_indices := [RE.vass direct_name (R.tRel 0)];
       RE.ind_sort := Sort.type0;
       RE.ind_type := R.tProd direct_name (R.tSort Sort.type0)
         (R.tProd direct_name (R.tRel 0) (R.tSort Sort.type0));
       RE.ind_kelim := IntoAny; RE.ind_relevance := Relevant;
       RE.ind_ctors := [{| RE.cstr_name := "tag"; RE.cstr_args := [RE.vass direct_name (R.tRel 0)];
         RE.cstr_indices := [R.tRel 0];
         RE.cstr_type := R.tProd direct_name (R.tSort Sort.type0)
           (R.tProd direct_name (R.tRel 0) (R.mkApps (R.tRel 2) [R.tRel 1; R.tRel 0]));
         RE.cstr_arity := 1 |}]; RE.ind_projs := [] |}];
     RE.ind_universes := Monomorphic_ctx; RE.ind_variance := None |}) :: direct_env.
(** The second record field depends on the first through a local definition. *)
Definition direct_dependent_record := mkInd (MPfile [],"DirectDependentRecord") 0.
Definition direct_D := R.tInd direct_dependent_record [].
Definition direct_dependent_projection k := mkProjection direct_dependent_record 0 k.
Definition direct_dependent_record_env : RE.global_declarations :=
 (direct_dependent_record.(inductive_mind),RE.InductiveDecl (direct_block BiFinite
  (direct_ind_body "DependentRecord" Sort.type1 Relevant
   [{| RE.cstr_name := "dependent_record";
       RE.cstr_args := [RE.vass direct_name (R.tRel 0);
         RE.vdef direct_name (R.tRel 0) (R.tSort Sort.type0);
         RE.vass direct_name (R.tSort Sort.type0)];
       RE.cstr_indices := [];
       RE.cstr_type := R.tProd direct_name (R.tSort Sort.type0)
         (R.tLetIn direct_name (R.tRel 0) (R.tSort Sort.type0)
           (R.tProd direct_name (R.tRel 0) (R.tRel 3))); RE.cstr_arity := 2 |}]
   [direct_projection_body "type" (R.tSort Sort.type0);
    direct_projection_body "value" (R.tProj (direct_dependent_projection 0) (R.tRel 0))]))) :: direct_env.
Definition direct_irrelevant_name : aname :=
 {| binder_name := nAnon; binder_relevance := Irrelevant |}.

(** Index-determined data permits large elimination, but the proof-field
    reconstruction rule must not synthesize irrelevant data projections. *)
Definition direct_indexed_data_ind := mkInd (MPfile [],"DirectIndexedData") 0.
Definition direct_indexed_data_env : RE.global_declarations :=
 (direct_indexed_data_ind.(inductive_mind), RE.InductiveDecl (direct_block Finite
   {| RE.ind_name := "IndexedData"; RE.ind_indices := [RE.vass direct_name direct_B];
      RE.ind_sort := Sort.sSProp; RE.ind_type := direct_arrow direct_B (R.tSort Sort.sSProp);
      RE.ind_kelim := IntoAny; RE.ind_relevance := Irrelevant;
      RE.ind_ctors := [{| RE.cstr_name := "indexed_data";
        RE.cstr_args := [RE.vass direct_name direct_B]; RE.cstr_indices := [R.tRel 0];
        RE.cstr_type := direct_arrow direct_B (R.mkApps (R.tRel 1) [R.tRel 0]);
        RE.cstr_arity := 1 |}]; RE.ind_projs := [] |})) :: direct_env.
Definition direct_indexed_data_case c :=
 R.tCase {| ci_ind := direct_indexed_data_ind; ci_npar := 0; ci_relevance := Relevant |}
   {| R.puinst := []; R.pparams := []; R.pcontext := [direct_irrelevant_name; direct_name];
      R.preturn := direct_B; R.pinvert := Some [direct_true] |}
   c [{| R.bcontext := [direct_name]; R.bbody := direct_true |}].

Definition direct_singleton_field_ind := mkInd (MPfile [],"DirectSingletonField") 0.
Definition direct_singleton_field_type := R.tInd direct_singleton_field_ind [].
Definition direct_singleton_field_info : case_info :=
 {| ci_ind := direct_singleton_field_ind; ci_npar := 0; ci_relevance := Relevant |}.
Definition direct_singleton_field_names := [direct_irrelevant_name;direct_irrelevant_name].
Definition direct_singleton_field_env : RE.global_declarations :=
 (direct_singleton_field_ind.(inductive_mind),RE.InductiveDecl (direct_block Finite
  (direct_ind_body "SingletonField" Sort.sSProp Irrelevant
   [{| RE.cstr_name := "singleton_field";
       RE.cstr_args := [RE.vdef direct_irrelevant_name (R.tRel 0) direct_P;
         RE.vass direct_irrelevant_name direct_P]; RE.cstr_indices := [];
       RE.cstr_type := R.tProd direct_irrelevant_name direct_P
         (R.tLetIn direct_irrelevant_name (R.tRel 0) direct_P (R.tRel 2)); RE.cstr_arity := 1 |}]
   []))) :: direct_env.
Definition direct_singleton_field_case relevance result body :=
 R.tCase {| ci_ind := direct_singleton_field_ind; ci_npar := 0; ci_relevance := relevance |}
   {| R.puinst := []; R.pparams := []; R.pcontext := [direct_irrelevant_name]; R.preturn := result;
      R.pinvert := Some [] |}
   (R.tRel 0) [{| R.bcontext := direct_singleton_field_names; R.bbody := body |}].
Definition direct_renamed_singleton_projection :=
 R.tCase {| ci_ind := direct_singleton_field_ind; ci_npar := 0; ci_relevance := Irrelevant |}
   {| R.puinst := []; R.pparams := []; R.pcontext := [direct_irrelevant_name]; R.preturn := direct_P;
      R.pinvert := Some [] |}
   (R.tRel 0)
   [{| R.bcontext := [{| binder_name := nNamed "alias"; binder_relevance := Irrelevant |};
       {| binder_name := nNamed "field"; binder_relevance := Irrelevant |}]; R.bbody := R.tRel 1 |}].

(** A blocked recursive application can itself be the comparison type.
    Exposing its fixpoint head must still permit comparison of inhabitants. *)
Definition direct_type_fix : RB.mfixpoint R.term :=
 [{| RB.dname := direct_name; RB.dtype := direct_arrow direct_B (R.tSort Sort.type0);
     RB.dbody := R.tLambda direct_name direct_B direct_B; RB.rarg := 0 |}].
Definition direct_blocked_type k := R.mkApps (R.tFix direct_type_fix 0) [R.tRel k].
Definition direct_blocked_type_context : RE.context :=
 [RE.vass direct_name (direct_blocked_type 1);
  RE.vass direct_name (direct_blocked_type 0); RE.vass direct_name direct_B].
Definition direct_blocked_type_alias_context : RE.context :=
 [RE.vdef direct_name (R.tRel 0) (direct_blocked_type 1);
  RE.vass direct_name (direct_blocked_type 0); RE.vass direct_name direct_B].
Definition direct_index_let_type_fix : RB.mfixpoint R.term :=
 let domain := R.mkApps (R.tInd direct_index_let_ind []) [direct_B] in
 [{| RB.dname := direct_name; RB.dtype := direct_arrow domain (R.tSort Sort.type0);
     RB.dbody := R.tLambda direct_name domain direct_B; RB.rarg := 0 |}].
Definition direct_let_constructor_fix : RB.mfixpoint R.term :=
 let domain := R.mkApps (R.tInd direct_let_ind []) [direct_B] in
 [{| RB.dname := direct_name; RB.dtype := direct_arrow domain direct_B;
     RB.dbody := R.tLambda direct_name domain direct_true; RB.rarg := 0 |}].
End TemplateConversionTests.

(** * [TemplateConversionTypedTests] *)
From MetaRocq.PCUIC Require PCUICWfUniverses PCUICAnnotatedCumulTyping PCUICAnnotatedSpine.
From MetaRocq.PCUIC.Conversion Require PCUICComputationalNormalComparison.
From MetaRocq.SafeChecker Require TemplateConversionFoundations TemplateMetadataCompleteness TemplateBidirectional TemplateSyntaxEquality.
From Stdlib Require Lia.
Module TemplateConversionTypedTests.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Comparisons with constructed source typing derivations. Unlike the
    synthetic family fixtures, these tests assume no typing of the inputs. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec PCUICWfUniverses PCUICAnnotatedCumulTyping PCUICAnnotatedSpine.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction PCUICComputationalNormalComparison.
Import PCUICToTemplate.
Import PCUICSafeConversionComplete TemplateConversion TemplateConversionFoundations.TemplateConversionCorrectness TemplateConversionFoundations.TemplateConversionVariables TemplateConversionFoundations.TemplateConversionInference TemplateConversionFoundations.TemplateConversionInferenceSoundness TemplateConversionSimulations.TemplateConversionReduction TemplateConversionFoundations.TemplateConversionHeadReduction TemplateConversionFoundations.TemplateConversionComparison TemplateMetadataCompleteness TemplateConversionSimulations.TemplateConversionSyntactic TemplateFixpointCompleteness TemplateBidirectional TemplateSyntaxEquality.
Import ssreflect ssrbool Lia.
Set Default Goal Selector "!".
Local Open Scope type_scope.

Definition typed_test_name : aname := {| binder_name := nAnon; binder_relevance := Relevant |}.
Definition typed_test_decl := vass typed_test_name (Sort.super Sort.type0) (tSort Sort.type0).
Definition typed_test_context := [typed_test_decl;typed_test_decl].

Section Typings.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext}.

Lemma typed_test_domain Γ (wfΓ : wf_local Σ Γ) :
  lift_typing typing Σ Γ (j_vass_s typed_test_name (tSort Sort.type0) (Sort.super Sort.type0)).
Proof.
  split; [exact tt|]. exists (Sort.super Sort.type0). split.
  - exact (type_Sort Σ Γ Sort.type0 wfΓ (wf_sort_type0 Σ)).
  - now split.
Qed.

Lemma typed_test_extend Γ : wf_local Σ Γ -> wf_local Σ (typed_test_decl :: Γ).
Proof. intro wfΓ. exact (localenv_cons_abs wfΓ (typed_test_domain Γ wfΓ)). Qed.

Lemma typed_test_context_wf : wf_local Σ typed_test_context.
Proof. apply typed_test_extend. apply typed_test_extend. constructor. Qed.

Definition typed_test_left : typing Σ typed_test_context (tRel 0) (tSort Sort.type0) :=
  type_Rel Σ typed_test_context 0 typed_test_decl typed_test_context_wf eq_refl.
Definition typed_test_right : typing Σ typed_test_context (tRel 1) (tSort Sort.type0) :=
  type_Rel Σ typed_test_context 1 typed_test_decl typed_test_context_wf eq_refl.
Definition typed_test_sorted : typing Σ typed_test_context (tSort Sort.type0) (tSort (Sort.super Sort.type0)) :=
  type_Sort Σ typed_test_context Sort.type0 typed_test_context_wf (wf_sort_type0 Σ).

Definition typed_test_beta :=
  tApp typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0) (tSort Sort.type0) (tSort Sort.type0)
    (tLambda typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0) (tSort Sort.type0) (tSort Sort.type0) (tRel 0))
    (tRel 0).

Definition typed_test_beta_codomain :
  typing Σ (typed_test_decl :: typed_test_context) (tSort Sort.type0) (tSort (Sort.super Sort.type0)) :=
  type_Sort Σ _ Sort.type0 (typed_test_extend _ typed_test_context_wf) (wf_sort_type0 Σ).
Definition typed_test_beta_body :
  typing Σ (typed_test_decl :: typed_test_context) (tRel 0) (tSort Sort.type0) :=
  type_Rel Σ _ 0 typed_test_decl (typed_test_extend _ typed_test_context_wf) eq_refl.

Definition typed_test_beta_conversion :
  cumulSpec0 typing Σ typed_test_context Conv typed_test_beta (tRel 0) (tSort Sort.type0) :=
  cumul_beta typing Σ typed_test_context Conv typed_test_name (tSort Sort.type0) (tRel 0) (tRel 0)
    (tSort Sort.type0) (Sort.super Sort.type0) (Sort.super Sort.type0)
    (typed_test_domain _ typed_test_context_wf) typed_test_beta_codomain typed_test_beta_body typed_test_left.

Context (wfΣ : wf Σ) (hInj : Property1 Σ)
  (hNorm : TypingCertificates.DeepNormalizationIn Σ)
  (hComparison : DeclarativeComparisonInjectivity Σ).

Definition typed_test_beta_typed : typing Σ typed_test_context typed_test_beta (tSort Sort.type0) :=
  (cumul_typing wfΣ _ _ _ _ _ typed_test_beta_conversion).1.

(** A genuine cache change: the source lambda records a let-expression as
    its codomain; the bare reader infers the let's reduct from the body. *)
Definition typed_test_cached_codomain :=
  tLetIn typed_test_name (Sort.super (Sort.super Sort.type0))
    (tSort Sort.type0) (tSort (Sort.super Sort.type0)) (tRel 0) (tSort (Sort.super Sort.type0)).

Lemma typed_test_cached_codomain_conversion Γ (wfΓ : wf_local Σ Γ) :
  cumulSpec0 typing Σ Γ Conv typed_test_cached_codomain (tSort Sort.type0)
    (tSort (Sort.super Sort.type0)).
Proof.
  assert (definition : lift_typing typing Σ Γ
    (Judge (Some (tSort Sort.type0)) (tSort (Sort.super Sort.type0))
      (Some (Sort.super (Sort.super Sort.type0))) (Some Relevant))).
  { split.
    - exact (type_Sort Σ Γ Sort.type0 wfΓ (wf_sort_type0 Σ)).
    - exists (Sort.super (Sort.super Sort.type0)). split.
      + exact (type_Sort Σ Γ _ wfΓ (wf_sort_super (wf_sort_type0 Σ))).
      + now split. }
  pose proof (extended := localenv_cons_def (na := typed_test_name) wfΓ definition).
  apply cumul_zeta with (sB := Sort.super (Sort.super Sort.type0)); [exact definition| |].
  - exact (type_Rel Σ _ 0 _ extended eq_refl).
  - exact (type_Sort Σ _ _ extended (wf_sort_super (wf_sort_type0 Σ))).
Qed.

Definition typed_test_cached_lambda :=
  tLambda typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
    (tSort Sort.type0) typed_test_cached_codomain (tRel 0).

Lemma typed_test_cached_body :
  typing Σ (typed_test_decl :: typed_test_context) (tRel 0) typed_test_cached_codomain.
Proof.
  pose proof (conversion := typed_test_cached_codomain_conversion _
    (typed_test_extend _ typed_test_context_wf)).
  eapply type_Cumul.
  - exact typed_test_beta_body.
  - exact (cumul_typing wfΣ _ Conv _ _ _ conversion).1.
  - now apply cumul_Sym.
Qed.

(** The application records the reduct as its codomain, while its lambda
    records the let-expression. Both typings below are constructed. *)
Definition typed_test_mixed_beta :=
  tApp typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
    (tSort Sort.type0) (tSort Sort.type0) typed_test_cached_lambda (tRel 0).

(** Two successive head contractions exercise the general surface trace
    theorem on a source whose typing is constructed from the kernel rules. *)
Definition typed_test_two_beta :=
  tApp typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
    (tSort Sort.type0) (tSort Sort.type0)
    (tLambda typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
      (tSort Sort.type0) (tSort Sort.type0) (tRel 0)) typed_test_beta.

Definition typed_test_two_beta_typed :
  typing Σ typed_test_context typed_test_two_beta (tSort Sort.type0) :=
  type_App Σ typed_test_context _ typed_test_name (tSort Sort.type0) (tSort Sort.type0)
    (Sort.super Sort.type0) (Sort.super Sort.type0) typed_test_beta
    (typed_test_domain _ typed_test_context_wf) typed_test_beta_codomain
    (annotated_app_head typed_test_beta_typed) typed_test_beta_typed.

Definition typed_test_two_beta_steps :
  template_surface_steps (trans typed_test_two_beta) (trans (tRel 0)) :=
  template_surface_cons (trans typed_test_two_beta) (trans typed_test_beta) (trans (tRel 0)) eq_refl
    (template_surface_cons (trans typed_test_beta) (trans (tRel 0)) (trans (tRel 0))
      eq_refl (template_surface_refl (trans (tRel 0)))).

Example established_two_beta_steps_preserve_typing_and_conversion :
  {u : term & (trans u = trans (tRel 0)) *
    cumulSpec0 typing Σ typed_test_context Conv typed_test_two_beta u (tSort Sort.type0)}.
Proof.
  exact (template_surface_steps_sound wfΣ hInj _ _ typed_test_two_beta_steps
    _ _ _ typed_test_two_beta_typed eq_refl).
Qed.

Definition typed_test_alias_decl :=
  vass typed_test_name (Sort.super Sort.type0) typed_test_cached_codomain.
Definition typed_test_alias_context := typed_test_alias_decl :: typed_test_context.

Lemma typed_test_alias_context_wf : wf_local Σ typed_test_alias_context.
Proof.
  constructor; [exact typed_test_context_wf|].
  split; [exact tt|]. exists (Sort.super Sort.type0). split.
  - exact (cumul_typing wfΣ _ Conv _ _ _
      (typed_test_cached_codomain_conversion _ typed_test_context_wf)).1.
  - now split.
Qed.

Definition typed_test_alias_variable :
  typing Σ typed_test_alias_context (tRel 0) typed_test_cached_codomain :=
  type_Rel Σ typed_test_alias_context 0 typed_test_alias_decl typed_test_alias_context_wf eq_refl.

Definition typed_test_alias_head_steps :
  template_head_contractions Σ typed_test_alias_context typed_test_cached_codomain (tSort Sort.type0).
Proof. econstructor; [apply template_head_zeta|constructor]. Defined.

Definition typed_test_two_beta_head_steps :
  template_head_contractions Σ typed_test_context typed_test_two_beta (tRel 0).
Proof.
  econstructor; [apply template_head_beta|].
  econstructor; [apply template_head_beta|constructor].
Defined.

Example established_two_beta_head_steps_preserve_type :
  cumulSpec0 typing Σ typed_test_context Conv typed_test_two_beta (tRel 0) (tSort Sort.type0).
Proof.
  exact (template_head_contractions_sound wfΣ hInj typed_test_two_beta_head_steps
    _ typed_test_two_beta_typed).
Qed.

Definition typed_test_product_domain (index : nat) :=
  vass typed_test_name Sort.type0 (tRel index).
Definition typed_test_product (index : nat) :=
  tProd typed_test_name Sort.type0 (Sort.super Sort.type0) (tRel index) (tSort Sort.type0).
Definition typed_test_product_sort := Sort.sort_of_product Sort.type0 (Sort.super Sort.type0).

Lemma typed_test_product_typed index (domain : typing Σ typed_test_context (tRel index) (tSort Sort.type0)) :
  typing Σ typed_test_context (typed_test_product index) (tSort typed_test_product_sort).
Proof.
  assert (declaration : lift_typing typing Σ typed_test_context
    (j_vass_s typed_test_name (tRel index) Sort.type0)).
  { split; [exact tt|]. exists Sort.type0. exact (domain, conj eq_refl eq_refl). }
  exact (type_Prod Σ typed_test_context typed_test_name (tRel index) (tSort Sort.type0)
    Sort.type0 (Sort.super Sort.type0) declaration
    (type_Sort Σ _ Sort.type0 (localenv_cons_abs typed_test_context_wf declaration) (wf_sort_type0 Σ))).
Qed.

Lemma established_variables_not_convertible :
  ∥ cumulSpec0 typing Σ typed_test_context Conv (tRel 0) (tRel 1) (tSort Sort.type0) ∥ -> False.
Proof.
  intro converted.
  pose proof ((isconv_term_view_iff (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    (sq typed_test_left) (sq typed_test_right) (sq typed_test_sorted)).2 converted) as accepted.
  change (false = true) in accepted. discriminate.
Qed.

Definition typed_test_arrow :=
  tProd typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
    (tSort Sort.type0) (tSort Sort.type0).
Definition typed_test_arrow_sort := Sort.sort_of_product (Sort.super Sort.type0) (Sort.super Sort.type0).
Definition typed_test_function_decl := vass typed_test_name typed_test_arrow_sort typed_test_arrow.
Definition typed_test_function_context := [typed_test_function_decl; typed_test_function_decl].

Lemma typed_test_arrow_sorted Γ (wfΓ : wf_local Σ Γ) :
  typing Σ Γ typed_test_arrow (tSort typed_test_arrow_sort).
Proof.
  exact (type_Prod Σ Γ typed_test_name (tSort Sort.type0) (tSort Sort.type0)
    (Sort.super Sort.type0) (Sort.super Sort.type0) (typed_test_domain Γ wfΓ)
    (type_Sort Σ _ Sort.type0 (typed_test_extend Γ wfΓ) (wf_sort_type0 Σ))).
Qed.

Lemma typed_test_function_extend Γ : wf_local Σ Γ -> wf_local Σ (typed_test_function_decl :: Γ).
Proof.
  intro wfΓ. constructor; [exact wfΓ|].
  split; [exact tt|]. exists typed_test_arrow_sort.
  split; [exact (typed_test_arrow_sorted Γ wfΓ)|]. now split.
Qed.

Lemma typed_test_function_context_wf : wf_local Σ typed_test_function_context.
Proof. apply typed_test_function_extend. apply typed_test_function_extend. constructor. Qed.

Definition typed_test_function_left : typing Σ typed_test_function_context (tRel 0) typed_test_arrow :=
  type_Rel Σ _ 0 typed_test_function_decl typed_test_function_context_wf eq_refl.
Definition typed_test_function_right : typing Σ typed_test_function_context (tRel 1) typed_test_arrow :=
  type_Rel Σ _ 1 typed_test_function_decl typed_test_function_context_wf eq_refl.
Definition typed_test_function_sorted := typed_test_arrow_sorted _ typed_test_function_context_wf.
Definition typed_test_eta_body index :=
  tApp typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
    (tSort Sort.type0) (tSort Sort.type0) (tRel (S index)) (tRel 0).

Definition typed_test_eta_body_left :
  typing Σ (typed_test_decl :: typed_test_function_context) (typed_test_eta_body 0) (tSort Sort.type0) :=
  ComputationalComparison.comp_eta_expansion_typing wfΣ typed_test_function_sorted typed_test_function_left.
Definition typed_test_eta_body_right :
  typing Σ (typed_test_decl :: typed_test_function_context) (typed_test_eta_body 1) (tSort Sort.type0) :=
  ComputationalComparison.comp_eta_expansion_typing wfΣ typed_test_function_sorted typed_test_function_right.
Definition typed_test_eta_codomain :
  typing Σ (typed_test_decl :: typed_test_function_context) (tSort Sort.type0) (tSort (Sort.super Sort.type0)) :=
  type_Sort Σ _ Sort.type0 (typed_test_extend _ typed_test_function_context_wf) (wf_sort_type0 Σ).

Lemma established_eta_bodies_not_convertible :
  ∥ cumulSpec0 typing Σ (typed_test_decl :: typed_test_function_context) Conv
      (typed_test_eta_body 0) (typed_test_eta_body 1) (tSort Sort.type0) ∥ -> False.
Proof.
  intro converted.
  pose proof ((isconv_term_view_iff (sq wfΣ) (sq hInj) (sq hNorm) (sq hComparison)
    (sq typed_test_eta_body_left) (sq typed_test_eta_body_right) (sq typed_test_eta_codomain)).2 converted) as accepted.
  change (false = true) in accepted. discriminate.
Qed.

(** A product whose domain reduces by beta exercises structural shortcut
    recursion: the roots neither have equal erasures nor reduce themselves. *)
Definition typed_test_shortcut_sort := Sort.sort_of_product Sort.type0 (Sort.super Sort.type0).
Definition typed_test_shortcut_product domain :=
  tProd typed_test_name Sort.type0 (Sort.super Sort.type0) domain (tSort Sort.type0).

Lemma typed_test_shortcut_product_typed domain
  (typed_domain : typing Σ typed_test_context domain (tSort Sort.type0)) :
  typing Σ typed_test_context (typed_test_shortcut_product domain) (tSort typed_test_shortcut_sort).
Proof.
  assert (declaration : lift_typing typing Σ typed_test_context
    (j_vass_s typed_test_name domain Sort.type0)).
  { split; [exact tt|]. exists Sort.type0. split; [exact typed_domain|now split]. }
  apply type_Prod; [exact declaration|].
  apply type_Sort; [exact (localenv_cons_abs typed_test_context_wf declaration)|exact (wf_sort_type0 Σ)].
Qed.

Example established_structural_shortcut_computes :
  eqb_template_term (trans (typed_test_shortcut_product typed_test_beta))
    (trans (typed_test_shortcut_product (tRel 0))) = false /\
  TemplateSyntacticComparison.template_syntax_equal 2
    (trans (typed_test_shortcut_product typed_test_beta))
    (trans (typed_test_shortcut_product (tRel 0))) = true.
Proof. split; reflexivity. Qed.

Context (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds}).

Example established_structural_shortcut_sound :
  ∥ cumulSpec0 typing Σ typed_test_context Conv
    (typed_test_shortcut_product typed_test_beta) (typed_test_shortcut_product (tRel 0))
    (tSort typed_test_shortcut_sort) ∥.
Proof.
  exact (template_syntactic_sound wfΣ hInj hNorm hComparison guards
    2 typed_test_context (typed_test_shortcut_product typed_test_beta)
    (typed_test_shortcut_product (tRel 0)) eq_refl _ _
    (typed_test_shortcut_product_typed _ typed_test_beta_typed)
    (typed_test_shortcut_product_typed _ typed_test_left)).
Qed.

End Typings.
End TemplateConversionTypedTests.

(** * [TemplateConversionIndexedProofTests] *)
From MetaRocq.Template Require Loader.
From MetaRocq.SafeChecker Require TemplateQuoteCheck TemplateIndCheck TemplateAnnotationSearch TemplateEnvWalk PCUICUncheckedGuard.
Module TemplateConversionIndexedProofTests.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** Indexed proof arguments must have convertible types before irrelevance
    applies. The environment and both comparison inputs are checked below. *)
Import utils.
Import config.
Import PCUICAst PCUICTyping.
Import Loader.
Import PCUICToTemplate.
Import TemplateQuoteCheck TemplateIndCheck TemplateAnnotationSearch TemplateEnvWalk PCUICSafeConversionComplete PCUICUncheckedGuard TemplateConversion.
Set Default Goal Selector "!".
#[local] Existing Instance sprop_checker_flags.
#[local] Existing Instances accept_all_guard accept_all_guard_correct.

Set Definitional UIP.
Inductive ComparisonStrictEq (A : Set) (x : A) : A -> SProp :=
| comparison_refl : ComparisonStrictEq A x x.

Definition comparison_transport (A : Set) (P : A -> Set) (x y : A)
  (e : ComparisonStrictEq A x y) (value : P x) : P y :=
  match e in ComparisonStrictEq _ _ z return P z with
  | comparison_refl => value
  end.

Definition comparison_family (A B : Set) (index : nat) : Set :=
  match index with O => A | S _ => B end.

Definition comparison_left (A B : Set) (value : A)
  (p q : ComparisonStrictEq nat 0 1) (r : ComparisonStrictEq nat 0 2) : B :=
  comparison_transport nat (comparison_family A B) 0 1 p value.
Definition comparison_same (A B : Set) (value : A)
  (p q : ComparisonStrictEq nat 0 1) (r : ComparisonStrictEq nat 0 2) : B :=
  comparison_transport nat (comparison_family A B) 0 1 q value.
Definition comparison_different (A B : Set) (value : A)
  (p q : ComparisonStrictEq nat 0 1) (r : ComparisonStrictEq nat 0 2) : B :=
  comparison_transport nat (comparison_family A B) 0 2 r value.

(** This root includes the three declarations in one checked environment. *)
Definition comparison_inputs (A B : Set) (value : A)
  (p q : ComparisonStrictEq nat 0 1) (r : ComparisonStrictEq nat 0 2)
  (choose : B -> B -> B -> B) : B :=
  choose (comparison_left A B value p q r) (comparison_same A B value p q r)
    (comparison_different A B value p q r).

MetaRocq Quote Definition comparison_left_raw := comparison_left.
MetaRocq Quote Definition comparison_same_raw := comparison_same.
MetaRocq Quote Definition comparison_different_raw := comparison_different.
MetaRocq Quote Recursively Definition comparison_program := comparison_inputs.

Definition comparison_checked_environment :=
  check_template_environment_bounded quoted_resources comparison_program.1.

Example comparison_environment_is_well_formed : accepted comparison_checked_environment = true.
Proof. vm_compute. reflexivity. Qed.

Record established_comparison := {
  established_environment : global_env_ext;
  established_wellformed : ∥ wf established_environment ∥;
  established_left : term;
  established_right : term;
  established_type : term;
  established_sort : sort;
  established_left_typed : ∥ typing established_environment [] established_left established_type ∥;
  established_right_typed : ∥ typing established_environment [] established_right established_type ∥;
  established_type_sorted : ∥ typing established_environment [] established_type (tSort established_sort) ∥
}.

(** Annotation recovery supplies witnesses only for these tests. The direct
    checker receives the raw constants and does not call recovery. *)
Definition establish_comparison (left_raw right_raw : Ast.term) : option established_comparison.
Proof.
  destruct comparison_checked_environment as [[env [[[wf_env same_universes] same_retro] readback]]|];
    [|exact None].
  pose (Σ := empty_ext env).
  pose (inj := assumed_injectivity Σ wf_env).
  pose (norm := assumed_normalization Σ wf_env).
  pose (comp := assumed_comparison_injectivity Σ wf_env).
  pose (normalize := principal_head_exposure (Σ := Σ) wf_env inj norm comp).
  pose (guards := unchecked_guard_checker assumed_guarded Σ).
  destruct (infer_template (Σ := Σ) wf_env inj norm comp normalize guards 256 [] (sq localenv_nil) left_raw)
    as [[left [A left_info]]|]; [|exact None].
  destruct (read_type_sort (Σ := Σ) wf_env normalize [] A
    (is_type_of_typing (Σ := Σ) wf_env (map_squash fst left_info))) as [[s sorted]|]; [|exact None].
  destruct (check_template (Σ := Σ) wf_env inj norm comp normalize guards 256
    (Γ := []) (sq localenv_nil) right_raw sorted) as [[right right_info]|]; [|exact None].
  exact (Some {| established_environment := Σ; established_wellformed := wf_env;
    established_left := left; established_right := right; established_type := A; established_sort := s;
    established_left_typed := map_squash fst left_info;
    established_right_typed := map_squash fst right_info; established_type_sorted := sorted |}).
Defined.

Definition comparison_certified_answer left right : option bool :=
  option_map (fun input =>
    let Σ := input.(established_environment) in
    let w := input.(established_wellformed) in
    conversion_answer (isconv_term_view w (assumed_injectivity Σ w) (assumed_normalization Σ w)
      (assumed_comparison_injectivity Σ w) input.(established_left_typed)
      input.(established_right_typed) input.(established_type_sorted)))
    (establish_comparison left right).

Example comparison_different_inputs_are_established_and_reerase :
  option_map (fun input => (trans input.(established_left), trans input.(established_right)))
    (establish_comparison comparison_left_raw comparison_different_raw) =
    Some (comparison_left_raw, comparison_different_raw).
Proof. vm_compute. reflexivity. Qed.

Example comparison_same_inputs_are_established_and_reerase :
  option_map (fun input => (trans input.(established_left), trans input.(established_right)))
    (establish_comparison comparison_left_raw comparison_same_raw) =
    Some (comparison_left_raw, comparison_same_raw).
Proof. vm_compute. reflexivity. Qed.

End TemplateConversionIndexedProofTests.

(** * [TemplateConversionSoundnessTests] *)
From MetaRocq.SafeChecker Require TemplateConversionVerdicts.
Module TemplateConversionSoundnessTests.
Arguments existT [A]%_type_scope P%_function_scope x _.
(** General verdict agreement on constructed typed inputs. *)
Import utils.
Import config BasicAst Universes.
Import PCUICAst PCUICTyping PCUICCumulativitySpec.
Import PCUICNormalCertificate PCUICNormalInjectivity PCUICNormalComparisonInduction.

Import PCUICToTemplate.
Import TemplateConversion TemplateConversionTypedTests TemplateFixpointCompleteness TemplateBidirectional PCUICSafeConversionComplete.
Import ssreflect ssrbool.
Set Default Goal Selector "!".

Definition typed_test_function_eta :=
 tLambda typed_test_name (Sort.super Sort.type0) (Sort.super Sort.type0)
   (tSort Sort.type0) (tSort Sort.type0) (typed_test_eta_body 0).

Section Eta.
Context {cf : checker_flags} {gc : GuardChecker} {gcc : PCUICGuardCondition.GuardCheckerCorrect} {Σ : global_env_ext} (wfΣ : wf Σ)
 (hInj : Property1 Σ) (hNorm : TypingCertificates.DeepNormalizationIn Σ)
 (hComparison : DeclarativeComparisonInjectivity Σ)
 (guards : forall kind Γ ds, {guard kind Σ Γ ds} + {~ guard kind Σ Γ ds})
 {declarations : Ast.Env.global_declarations}
 (translated : trans_global_decls Σ.1.(PCUICEnvironment.declarations) = Some declarations).

Lemma typed_test_function_eta_typed : typing Σ typed_test_function_context typed_test_function_eta typed_test_arrow.
Proof.
 apply type_Lambda.
 - exact (typed_test_domain _ typed_test_function_context_wf).
 - exact typed_test_eta_codomain.
 - exact (typed_test_eta_body_left wfΣ).
Qed.

End Eta.
End TemplateConversionSoundnessTests.

Export TemplateConversionParityTests TemplateConversionCoherenceTests TemplateConversionTests TemplateConversionTypedTests TemplateConversionIndexedProofTests TemplateConversionSoundnessTests.

