(* Distributed under the terms of the MIT license. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.PCUIC Require Import PCUICAst PCUICTyping PCUICNestedPositivity PCUICNestedPositivityTests PCUICNestedPositivityIndexedTests.
From MetaRocq.Template Require Ast.
From MetaRocq.TemplatePCUIC Require Import PCUICToTemplate.
From MetaRocq.SafeChecker Require Import TemplateNestedPositivity TemplateConversionTestFixtures.
From Partial Require Import Util Partial PFix.

(** These metadata fixtures exercise positivity, not constructor typing. *)
Notation "'nt_declaration' name md" :=
 (ltac:(let raw := eval vm_compute in (trans_minductive_body (nested_test_kn name) md) in
   lazymatch raw with
   | Some ?body => exact (nested_test_kn name, Ast.Env.InductiveDecl body)
   | None => fail 1 "positivity fixture has no Template readback"
   end)) (at level 10, name at level 9, md at level 9).
Definition nt_declarations :=
 [nt_declaration "list" nested_test_list_block;
  nt_declaration "phantom" nested_test_phantom_block;
  nt_declaration "AllUnit" indexed_all_block].
Definition nt_self := trans nested_test_self.
Definition nt_list t := Ast.mkApps (Ast.tInd (nested_test_ind "list") []) [t].
Definition nt_run decls depth t := template_nested_positive_argument decls
 (nested_test_kn "rose") [] [0] depth t.
Ltac nested_exec := unfold nt_run, template_nested_positive_argument,
 template_nested_positive_constructor;
 apply template_nested_positivity_graph_value; solve_partial_graph.

Example nested_list_accepts : nt_run nt_declarations 0 (nt_list nt_self) ↦ true.
Proof. nested_exec. Qed.
Example repeated_nested_list_accepts : nt_run nt_declarations 0 (nt_list (nt_list nt_self)) ↦ true.
Proof. nested_exec. Qed.
Example direct_recursion_accepts : nt_run nt_declarations 0 nt_self ↦ true.
Proof. nested_exec. Qed.
Example negative_domain_rejected :
 nt_run nt_declarations 0 (Ast.tProd nested_test_name nt_self (Ast.tSort Sort.type0)) ↦ false.
Proof. nested_exec. Qed.
Example positive_function_accepts :
 nt_run nt_declarations 0 (Ast.tProd nested_test_name (Ast.tSort Sort.type0) (nt_list nt_self)) ↦ true.
Proof. nested_exec. Qed.
Example phantom_negative_parameter_accepts : nt_run nt_declarations 0
 (Ast.mkApps (Ast.tInd (nested_test_ind "phantom") [])
   [Ast.tProd nested_test_name nt_self (Ast.tSort Sort.type0)]) ↦ true.
Proof. nested_exec. Qed.
Example indexed_predicate_accepts : nt_run nt_declarations 0
 (trans (tInd (nested_test_ind "AllUnit") [] [indexed_recursive_predicate; indexed_nil])) ↦ true.
Proof. nested_exec. Qed.
Example nested_outer_constructor_accepts : template_nested_positive_constructor nt_declarations
 (nested_test_kn "rose") [] [0] 0 (Ast.tProd nested_test_name (nt_list nt_self) nt_self) ↦ true.
Proof. nested_exec. Qed.

Definition nt_contravariant := nested_test_block nested_test_params
 (nested_test_body nested_test_params
   [nested_test_ctor [vass nested_test_name Sort.type0
     (tProd nested_test_name Sort.type0 Sort.type0 (tRel 0) indexed_unit)]]).
Example contravariant_container_rejected :
 nt_run [nt_declaration "contra" nt_contravariant] 0
  (Ast.mkApps (Ast.tInd (nested_test_ind "contra") []) [nt_self]) ↦ false.
Proof. nested_exec. Qed.

Definition nt_nonuniform := nested_test_block nested_test_params
 (nested_test_body nested_test_params
   [nested_test_ctor [vass nested_test_name Sort.type0 (nested_test_list indexed_unit)]]).
Example original_nonuniform_parameter_rejected :
 nt_run [nt_declaration "list" nt_nonuniform] 0 (nt_list nt_self) ↦ false.
Proof. nested_exec. Qed.

Definition nt_eq_params :=
 [vass nested_test_name Sort.type0 (tRel 0);
  vass nested_test_name Sort.type1 (tSort Sort.type0)].
Definition nt_eq_body : one_inductive_body :=
 {| ind_name := "eq"; ind_indices := [vass nested_test_name Sort.type0 (tRel 1)];
    ind_sort := Sort.sProp;
    ind_type := it_mkProd_or_LetIn nt_eq_params Sort.type1
      (tProd nested_test_name Sort.type0 Sort.type1 (tRel 1) (tSort Sort.sProp));
    ind_type_sort := Sort.type1; ind_kelim := Some IntoAny;
    ind_ctors := [indexed_ctor [] [tRel 0]]; ind_projs := []; ind_relevance := Irrelevant |}.
Definition nt_eq_block := nested_test_block nt_eq_params nt_eq_body.
Example equality_at_recursive_carrier_rejected : nt_run [nt_declaration "eq" nt_eq_block] 2
 (Ast.mkApps (Ast.tInd (nested_test_ind "eq") []) [nt_self; Ast.tRel 1; Ast.tRel 0]) ↦ false.
Proof. nested_exec. Qed.
Example recursive_index_value_rejected : nt_run [nt_declaration "eq" nt_eq_block] 0
 (Ast.mkApps (Ast.tInd (nested_test_ind "eq") []) [Ast.tSort Sort.type0; nt_self; nt_self]) ↦ false.
Proof. nested_exec. Qed.

Example parameter_let_index_dependency_rejected :
 nested_template_indices (nested_test_kn "rose") [] (trans_local indexed_parameters_with_let)
 [nt_self] (trans_local [vass nested_test_name Sort.type0 (tRel 1)]) = false.
Proof. vm_compute. reflexivity. Qed.
Example parameter_let_data_index_accepts :
 nested_template_indices (nested_test_kn "rose") [] (trans_local indexed_parameters_with_let)
 [nt_self] (trans_local [vass nested_test_name Sort.type0 (tRel 0)]) = true.
Proof. vm_compute. reflexivity. Qed.

Definition nt_two_parameters :=
 [vass nested_test_name Sort.type1 (tSort Sort.type0);
  vass nested_test_name Sort.type1 (tSort Sort.type0)].
Definition nt_hidden_nonuniform := nested_test_block nt_two_parameters
 (nested_test_body nt_two_parameters [nested_test_ctor
   [vass nested_test_name Sort.type0
     (tInd (nested_test_ind "hidden") [] [indexed_unit; tRel 0])]]).
(** Substituting A := unit first would hide the changed first parameter. *)
Example specialization_cannot_hide_nonuniformity :
 nt_run [nt_declaration "hidden" nt_hidden_nonuniform] 0
  (trans (tInd (nested_test_ind "hidden") [] [indexed_unit; nested_test_self])) ↦ false.
Proof. nested_exec. Qed.

Inductive reducible_parameter_container (A B : Type) : Type :=
 | parameter_node : reducible_parameter_container A (let unused := A in B) ->
   reducible_parameter_container A B.
Inductive reducible_parameter_tree : Type :=
 | tree_node : reducible_parameter_container reducible_parameter_tree unit -> reducible_parameter_tree.

Definition nt_zeta_nonrecursive_parameter := nested_test_block nt_two_parameters
 (nested_test_body nt_two_parameters [nested_test_ctor
   [vass nested_test_name Sort.type0
    (tInd (nested_test_ind "prefix") []
      [tRel 1; tLetIn nested_test_name Sort.type1 (tRel 1) (tSort Sort.type0)
         (tRel 1) (tSort Sort.type0)])]]).
Example reducible_later_uniform_parameter_accepts : nt_run
 [nt_declaration "prefix" nt_zeta_nonrecursive_parameter] 0
 (trans (tInd (nested_test_ind "prefix") [] [nested_test_self; indexed_unit])) ↦ true.
Proof. nested_exec. Qed.
Lemma larger_uniform_prefix_accepts (Σ : global_env_ext)
 (declared : declared_inductive Σ (nested_test_ind "prefix") nt_zeta_nonrecursive_parameter
   (hd ordinary_indexed_body nt_zeta_nonrecursive_parameter.(ind_bodies))) :
 nested_positive_cstr_arg Σ (nested_test_kn "rose") nested_test_outer []
   (tInd (nested_test_ind "prefix") [] [nested_test_self; indexed_unit]).
Proof.
 eapply npa_nested with (container := nt_zeta_nonrecursive_parameter)
  (body := hd ordinary_indexed_body nt_zeta_nonrecursive_parameter.(ind_bodies)) (nrec := 2);
 [exact declared|reflexivity|reflexivity|reflexivity|discriminate|reflexivity|
  apply Nat.le_refl|reflexivity|constructor|reflexivity|].
 intros marker _ _ _ _ _ _.
 constructor; [|constructor].
 eexists; split.
 - vm_compute.
   apply anc_product.
   + apply anc_recursive.
     * repeat first [apply All2_nil|apply All2_cons|(eexists; split; [apply up_reduct_red|apply up_of_refl])|apply pos_red_refl|
         eapply pos_red_step; [apply pos_zeta|apply pos_red_refl]].
     * repeat constructor.
   + apply anc_recursive.
     * repeat first [apply All2_nil|apply All2_cons|(eexists; split; [apply up_reduct_red|apply up_of_refl])|apply pos_red_refl].
     * repeat constructor.
 - cbn [nested_constructor_instance].
   apply npc_product.
   + apply npa_head; [left;reflexivity|constructor].
   + apply npc_conclusion. constructor.
Qed.

(** A syntactically present parameter disappears before it can occur negatively.
    Both the Rocq kernel and the declarative abstraction accept this shape. *)
Inductive discarded_domain (A:Type) : Type :=
| discarded_node : ((let unused := A in unit) -> A) -> discarded_domain A.
Inductive discarded_tree : Type :=
| discarded_tree_node : discarded_domain discarded_tree -> discarded_tree.
Definition nt_discarded_domain := nested_test_block nested_test_params
 (nested_test_body nested_test_params [nested_test_ctor
   [vass nested_test_name Sort.type0
    (tProd nested_test_name Sort.type0 Sort.type0
      (tLetIn nested_test_name Sort.type1 (tRel 0) (tSort Sort.type0) indexed_unit (tSort Sort.type0))
      (tRel 1))]]).
Example discarded_domain_accepts : nt_run
 [nt_declaration "discard" nt_discarded_domain] 0
 (trans(tInd(nested_test_ind "discard") [] [nested_test_self])) ↦ true.
Proof. nested_exec. Qed.
Lemma discarded_domain_declaratively_positive (Σ:global_env_ext)
 (declared:declared_inductive Σ (nested_test_ind "discard") nt_discarded_domain
  (hd ordinary_indexed_body nt_discarded_domain.(ind_bodies))) :
 nested_positive_cstr_arg Σ (nested_test_kn "rose") nested_test_outer []
 (tInd(nested_test_ind "discard") [] [nested_test_self]).
Proof.
 eapply npa_nested with (container:=nt_discarded_domain)
  (body:=hd ordinary_indexed_body nt_discarded_domain.(ind_bodies)) (nrec:=1);
 [exact declared|reflexivity|reflexivity|reflexivity|discriminate|reflexivity|
  apply Nat.le_refl|reflexivity|constructor|reflexivity|].
 intros marker _ _ _ _ _ _. constructor; [|constructor].
 eexists; split.
 - vm_compute. apply anc_product.
   + apply anc_product.
     * eapply anc_reduction; [eapply pos_red_step; [apply pos_zeta|apply pos_red_refl]|].
       apply anc_closed. reflexivity.
     * apply anc_closed. reflexivity.
   + apply anc_recursive; repeat first [apply All2_nil|apply All2_cons|(eexists; split; [apply up_reduct_red|apply up_of_refl])|apply pos_red_refl|constructor].
 - cbn[nested_constructor_instance]. apply npc_product.
   + apply npa_product; [reflexivity|]. eapply npa_recursive with (body:=nested_test_outer_body); [reflexivity|constructor|split; reflexivity].
   + apply npc_conclusion. constructor.
Qed.

Definition nt_beta_discarded_domain := nested_test_block nested_test_params
 (nested_test_body nested_test_params [nested_test_ctor
   [vass nested_test_name Sort.type0
    (tProd nested_test_name Sort.type0 Sort.type0
      (tApp nested_test_name Sort.type1 Sort.type1 (tSort Sort.type0) (tSort Sort.type0)
        (tLambda nested_test_name Sort.type1 Sort.type1 (tSort Sort.type0) (tSort Sort.type0) indexed_unit)
        (tRel 0))
      (tRel 1))]]).
Example beta_discarded_domain_accepts : nt_run
 [nt_declaration "discard" nt_beta_discarded_domain] 0
 (trans(tInd(nested_test_ind "discard") [] [nested_test_self])) ↦ true.
Proof. nested_exec. Qed.

(** Delta reduction must also discard a parameter before specialization. *)
Definition discarded_carrier (A:Type) : Type := unit.
Inductive unfolded_domain (A:Type) : Type :=
| unfolded_node : (discarded_carrier A -> A) -> unfolded_domain A.
Inductive unfolded_tree : Type :=
| unfolded_tree_node : unfolded_domain unfolded_tree -> unfolded_tree.
Definition nt_delta_discarded_domain := nested_test_block nested_test_params
 (nested_test_body nested_test_params [nested_test_ctor
   [vass nested_test_name Sort.type0
    (tProd nested_test_name Sort.type0 Sort.type0
      (tApp nested_test_name Sort.type1 Sort.type1 (tSort Sort.type0) (tSort Sort.type0)
        (tConst (nested_test_kn "discard_parameter") []) (tRel 0)) (tRel 1))]]).
Definition nt_discard_parameter := (nested_test_kn "discard_parameter", Ast.Env.ConstantDecl
 {| Ast.Env.cst_type:=Ast.tProd nested_test_name (Ast.tSort Sort.type0) (Ast.tSort Sort.type0);
    Ast.Env.cst_body:=Some(Ast.tLambda nested_test_name (Ast.tSort Sort.type0) (trans indexed_unit));
    Ast.Env.cst_universes:=Monomorphic_ctx; Ast.Env.cst_relevance:=Relevant; Ast.Env.cst_quot:=None |}).
Example delta_discarded_domain_accepts : nt_run
 [nt_declaration "discard" nt_delta_discarded_domain;nt_discard_parameter] 0
 (trans(tInd(nested_test_ind "discard") [] [nested_test_self])) ↦ true.
Proof. nested_exec. Qed.

Definition nt_beta_parameter := nested_test_block nested_test_params
 (nested_test_body nested_test_params [nested_test_ctor
   [vass nested_test_name Sort.type0 (nested_test_list
     (tApp nested_test_name Sort.type1 Sort.type1 (tSort Sort.type0) (tSort Sort.type0)
       (tLambda nested_test_name Sort.type1 Sort.type1 (tSort Sort.type0) (tSort Sort.type0) (tRel 0))
       (tRel 0)))]]).
Example uniformity_checked_after_reduction :
 nt_run [nt_declaration "list" nt_beta_parameter] 0 (nt_list nt_self) ↦ true.
Proof. nested_exec. Qed.

Definition nt_higher_order := nested_test_block nested_test_params
 (nested_test_body nested_test_params
  [nested_test_ctor [vass nested_test_name Sort.type0 (tRel 0)];
   nested_test_ctor [vass nested_test_name Sort.type0
     (tInd (nested_test_ind "AllUnit") []
       [tLambda nested_test_name Sort.type0 Sort.type1 indexed_unit (tSort Sort.type0)
          (tInd (nested_test_ind "tree") [] [tRel 1]); indexed_nil])]]).
Example recursive_container_under_lambda : nt_run
 (nt_declaration "tree" nt_higher_order :: nt_declarations) 0
 (Ast.mkApps (Ast.tInd (nested_test_ind "tree") []) [nt_self]) ↦ true.
Proof. nested_exec. Qed.

Definition nt_mutual_container : mutual_inductive_body :=
 {| ind_finite := Finite; ind_npars := 1; ind_params := nested_test_params;
    ind_bodies := [nested_test_list_body; nested_test_list_body];
    ind_universes := Monomorphic_ctx; ind_variance := None |}.
Example mutual_container_rejected : nt_run [nt_declaration "list" nt_mutual_container] 0
 (nt_list nt_self) ↦ false.
Proof. nested_exec. Qed.
Example ordinary_mutual_recursion_accepts : template_nested_positive_argument []
 (nested_test_kn "rose") [] [0;0] 0 (Ast.tInd (mkInd (nested_test_kn "rose") 1) []) ↦ true.
Proof. nested_exec. Qed.

Example fresh_marker_avoids_declarations : nt_run
 (nt_declaration "rose_nested" nested_test_phantom_block :: nt_declarations) 0
 (nt_list nt_self) ↦ true.
Proof. nested_exec. Qed.

(** Collisions enlarge a structural module path, rather than a bounded
    primitive string. The general proof covers arbitrarily many collisions. *)
Example fresh_marker_extends_module_path :
 graph (nested_template_body
   (nt_declaration "rose_nested" nested_test_phantom_block :: nt_declarations)
   (nested_test_kn "rose") [] [0])
   (nt_fresh (nested_test_kn "rose_nested") [] [] [])
   (MPdot (nested_test_kn "rose_nested").1 "_nested", (nested_test_kn "rose_nested").2).
Proof. TemplateConversionTestFixtures.solve_partial_graph. Qed.

(** Exact-application checks are required when reducing symbolic fields.
    These pairs differ only by an extra constructor argument. *)
Definition nt_projection_input args :=
 Ast.tProj (mkProjection (nested_test_ind "list") 0 0)
   (Ast.mkApps (Ast.tConstruct (nested_test_ind "list") 0 []) args).
Example projection_full_application_accepts :
 nt_run nt_declarations 0 (nt_projection_input [nt_self]) ↦ true.
Proof. nested_exec. Qed.
Example projection_extra_argument_rejected :
 nt_run nt_declarations 0 (nt_projection_input [Ast.tSort Sort.type0; nt_self]) ↦ false.
Proof. nested_exec. Qed.
Definition nt_case_instance_input u npars args :=
 Ast.tCase {| ci_ind:=nested_test_ind "list"; ci_npar:=npars; ci_relevance:=Relevant |}
   {| Ast.puinst:=u; Ast.pparams:=[Ast.tSort Sort.type0]; Ast.pcontext:=[];
      Ast.preturn:=Ast.tSort Sort.type0; Ast.pinvert:=None |}
   (Ast.mkApps (Ast.tConstruct (nested_test_ind "list") 0 u) args)
   [{| Ast.bcontext:=[]; Ast.bbody:=nt_self |}].
Definition nt_case_input := nt_case_instance_input [].
Example case_full_application_accepts :
 nt_run nt_declarations 0 (nt_case_input 1 [Ast.tSort Sort.type0]) ↦ true.
Proof. nested_exec. Qed.
Example case_extra_argument_rejected :
 nt_run nt_declarations 0 (nt_case_input 2 [Ast.tSort Sort.type0;Ast.tSort Sort.type0]) ↦ false.
Proof. nested_exec. Qed.

Example case_wrong_universe_instance_rejected :
 nt_run nt_declarations 0
 (nt_case_instance_input [Universe.make LevelExpr.set] 1 [Ast.tSort Sort.type0]) ↦ false.
Proof. nested_exec. Qed.

Definition nt_fix_input args :=
 Ast.mkApps (Ast.tFix
  [{| TemplateBasicAst.dname:=nested_test_name;
      TemplateBasicAst.dtype:=Ast.tProd nested_test_name (Ast.tSort Sort.type0) (Ast.tSort Sort.type0);
      TemplateBasicAst.dbody:=Ast.tLambda nested_test_name (Ast.tSort Sort.type0) nt_self;
      TemplateBasicAst.rarg:=0 |}] 0)
  [Ast.mkApps (Ast.tConstruct (nested_test_ind "list") 0 []) args].
Example fix_full_constructor_argument_accepts :
 nt_run nt_declarations 0 (nt_fix_input [Ast.tSort Sort.type0]) ↦ true.
Proof. nested_exec. Qed.
Example fix_extra_constructor_argument_rejected :
 nt_run nt_declarations 0 (nt_fix_input [Ast.tSort Sort.type0;Ast.tSort Sort.type0]) ↦ false.
Proof. nested_exec. Qed.

Definition nt_run_example {p : partial bool} {expected} (execution : p ↦ expected) : bool :=
 value p (proj1 execution).
Definition nt_extracted_examples : list (bool * bool) :=
 [(nt_run_example nested_list_accepts, true);
  (nt_run_example repeated_nested_list_accepts, true);
  (nt_run_example negative_domain_rejected, false);
  (nt_run_example phantom_negative_parameter_accepts, true);
  (nt_run_example discarded_domain_accepts, true);
  (nt_run_example beta_discarded_domain_accepts, true);
  (nt_run_example delta_discarded_domain_accepts, true);
  (nt_run_example indexed_predicate_accepts, true);
  (nt_run_example equality_at_recursive_carrier_rejected, false);
  (nt_run_example contravariant_container_rejected, false);
  (nt_run_example specialization_cannot_hide_nonuniformity, false);
  (nt_run_example uniformity_checked_after_reduction, true);
  (nt_run_example reducible_later_uniform_parameter_accepts, true);
  (nt_run_example recursive_container_under_lambda, true);
  (nt_run_example mutual_container_rejected, false);
  (nt_run_example ordinary_mutual_recursion_accepts, true);
  (nt_run_example fresh_marker_avoids_declarations, true);
  (nt_run_example projection_full_application_accepts, true);
  (nt_run_example projection_extra_argument_rejected, false);
  (nt_run_example case_full_application_accepts, true);
  (nt_run_example case_extra_argument_rejected, false);
  (nt_run_example case_wrong_universe_instance_rejected, false);
  (nt_run_example fix_full_constructor_argument_accepts, true);
  (nt_run_example fix_extra_constructor_argument_rejected, false)].
