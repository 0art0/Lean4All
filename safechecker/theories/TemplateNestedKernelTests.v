(* Distributed under the terms of the MIT license. *)

(** * TemplateNestedKernelEnvironmentTests *)

(** Native end-to-end regressions for declaration and environment checking.
    These exercise the extracted API; they do not assert global termination. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateNestedKernel TemplateDirectInductiveTests
  TemplateDirectArityTests TemplateDirectDeclarationTests TemplateDirectBlockConstructors
  TemplateConstructorReadback TemplateConversion TemplateDirectEnvCheck.
From MetaRocq.SafeChecker Require PCUICNativeTypingData TemplateNestedPositivityChecker TemplateUniformityPrimitives TemplateIndCheck TemplateNestedPositivityTypedChecker TemplateNestedPositivitySoundness TemplateConversionTestFixtures.
From MetaRocq.PCUIC Require PCUICAst PCUICNestedPositivityTests PCUICNestedPositivityIndexedTests.
From MetaRocq.TemplatePCUIC Require PCUICToTemplate.
From Partial Require Util Partial PFix.

Definition nested_env_box_kn := declaration_test_kn "nested_box".
Definition nested_env_tree_kn := declaration_test_kn "nested_tree".
Definition nested_env_box t := Ast.mkApps (Ast.tInd(mkInd nested_env_box_kn 0) []) [t].
Definition nested_env_self i := Ast.tInd(mkInd nested_env_tree_kn i) [].
Definition nested_env_ctor kn ninds i params fields :=
 direct_abstract_constructor kn ninds #|params| []
   {| Ast.Env.cstr_name:="make"; Ast.Env.cstr_args:=fields; Ast.Env.cstr_indices:=[];
      Ast.Env.cstr_type:=TemplateConstructorReadback.template_constructor_type kn i [] params fields [];
      Ast.Env.cstr_arity:=template_assumptions fields |}.
Definition nested_env_body params ctors : Ast.Env.one_inductive_body :=
 {| Ast.Env.ind_name:="nested"; Ast.Env.ind_indices:=[]; Ast.Env.ind_sort:=Sort.type0;
    Ast.Env.ind_type:=template_products params (Ast.tSort Sort.type0);
    Ast.Env.ind_kelim:=IntoAny; Ast.Env.ind_ctors:=ctors; Ast.Env.ind_projs:=[];
    Ast.Env.ind_relevance:=Relevant |}.
Definition nested_env_box_block := arity_test_block arity_test_param 1
 [nested_env_body arity_test_param [nested_env_ctor nested_env_box_kn 1 0 arity_test_param
   [Ast.Env.vass declaration_test_name (Ast.tRel 0)]]].
Definition nested_env_tree_body ninds i field := nested_env_body []
 [nested_env_ctor nested_env_tree_kn ninds i [] [Ast.Env.vass declaration_test_name field]].
Definition nested_env_with bodies := inductive_test_environment
 [(nested_env_tree_kn,Ast.Env.InductiveDecl(arity_test_block [] 0 bodies));
  (nested_env_box_kn,Ast.Env.InductiveDecl nested_env_box_block)].
Definition nested_env_positive := nested_env_with
 [nested_env_tree_body 1 0 (nested_env_box(nested_env_self 0))].
Definition nested_env_repeated := nested_env_with
 [nested_env_tree_body 1 0 (nested_env_box(nested_env_box(nested_env_self 0)))].
Definition nested_env_negative := nested_env_with
 [nested_env_tree_body 1 0 (nested_env_box(Ast.tProd declaration_test_name (nested_env_self 0) (nested_env_self 0)))].
Definition nested_env_bad_type := nested_env_with
 [nested_env_tree_body 1 0 (Ast.mkApps (Ast.tInd(mkInd nested_env_box_kn 0) []) [])].
Definition nested_env_mutual := nested_env_with
 [nested_env_tree_body 2 0 (nested_env_box(nested_env_self 1));
  nested_env_tree_body 2 1 (nested_env_box(nested_env_self 0))].
Definition nested_env_run := @run_template_nested_kernel_environment
 inductive_test_template_guard false.

(** The recursive container uses q:P where its formal proof parameter is p:P.
    Instantiating p with [proof_intro Tree] forces the abstraction prefix to
    include that proof parameter. Acceptance therefore needs typed proof
    irrelevance, not syntactic identity or proof-body reduction. *)
Definition nested_env_proof_name :=
 {| binder_name := nNamed "proof"; binder_relevance := Irrelevant |}.
Definition nested_env_proof_kn := declaration_test_kn "nested_proof".
Definition nested_env_proof_type := Ast.tInd (mkInd nested_env_proof_kn 0) [].
Definition nested_env_proof_block := arity_test_block [] 0
 [{| Ast.Env.ind_name := "proof"; Ast.Env.ind_indices := []; Ast.Env.ind_sort := Sort.sSProp;
     Ast.Env.ind_type := Ast.tSort Sort.sSProp; Ast.Env.ind_kelim := IntoSProp;
     Ast.Env.ind_ctors := [nested_env_ctor nested_env_proof_kn 1 0 []
       [Ast.Env.vass declaration_test_name (Ast.tSort Sort.type0)]];
     Ast.Env.ind_projs := []; Ast.Env.ind_relevance := Irrelevant |}].
Definition nested_env_proof_container_kn := declaration_test_kn "proof_container".
Definition nested_env_proof_container A P p :=
 Ast.mkApps (Ast.tInd (mkInd nested_env_proof_container_kn 0) []) [A;P;p].
Definition nested_env_proof_params :=
 [Ast.Env.vass nested_env_proof_name (Ast.tRel 0);
  Ast.Env.vass declaration_test_name (Ast.tSort Sort.sSProp);
  Ast.Env.vass declaration_test_name (Ast.tSort Sort.type0)].
Definition nested_env_proof_container_block := arity_test_block nested_env_proof_params 3
 [nested_env_body nested_env_proof_params
  [nested_env_ctor nested_env_proof_container_kn 1 0 nested_env_proof_params
   [Ast.Env.vass declaration_test_name
      (nested_env_proof_container (Ast.tRel 4) (Ast.tRel 3) (Ast.tRel 0));
    Ast.Env.vass nested_env_proof_name (Ast.tRel 2);
    Ast.Env.vass declaration_test_name (Ast.tRel 2)]]].
Definition nested_env_sprop_uniform := inductive_test_environment
 [(nested_env_tree_kn,Ast.Env.InductiveDecl (arity_test_block [] 0
   [nested_env_tree_body 1 0 (nested_env_proof_container (nested_env_self 0)
     nested_env_proof_type
     (Ast.mkApps (Ast.tConstruct (mkInd nested_env_proof_kn 0) 0 []) [nested_env_self 0]))]));
  (nested_env_proof_container_kn,Ast.Env.InductiveDecl nested_env_proof_container_block);
  (nested_env_proof_kn,Ast.Env.InductiveDecl nested_env_proof_block)].
Definition nested_env_sprop_run := @run_template_nested_kernel_environment
 inductive_test_template_guard true.

(** * TemplateNestedPositivityNativeData *)

Import utils.
Import BasicAst Universes.
Import PCUICNativeTypingData TemplateNestedPositivityChecker TemplateUniformityPrimitives TemplateIndCheck TemplateConversion.

(** Run on the actual native declaration, without reconstructed annotation
    caches or hand-written container fixtures. *)
Definition nt_native_block : Ast.Env.mutual_inductive_body :=
 ltac:(let block := eval vm_compute in native_block in
   lazymatch block with Some ?md => exact md end).
Definition nt_native_prefix := filter
 (fun d => negb (eqb d.1 native_owner.(inductive_mind))) native_env.(Ast.Env.declarations).
Definition nt_native_arities := map
 (fun b => nt_native_block.(Ast.Env.ind_npars) + template_assumptions b.(Ast.Env.ind_indices))
 nt_native_block.(Ast.Env.ind_bodies).
Definition nt_native_types := Eval vm_compute in
 match nt_native_block.(Ast.Env.ind_bodies) with
 | [body] => map (fun cd => name_inductive_block native_owner.(inductive_mind) 1 0
   (nested_template_instance nt_native_block) cd.(Ast.Env.cstr_type)) body.(Ast.Env.ind_ctors)
 | _ => [] end.
(** The universe constraints and retroknowledge passed to the typed container
    reader are those of the native environment, as in the kernel check. *)
Definition nt_native_environment : nested_positivity_environment :=
 {| nested_global_constraints := native_env.(Ast.Env.universes).2;
    nested_retroknowledge := native_env.(Ast.Env.retroknowledge) |}.

(** * TemplateNestedPositivityTypedExhaustiveTests *)

(** Native execution of the context-aware nested-positivity worker on small
    fixtures and on the actual PCUIC typing constructors. The explicit
    definedness argument erases at extraction; these runs do not assert
    universal termination. Block fixtures exercise the Boolean API whose
    comparison-positivity soundness is proved separately. *)
Import utils.
Import BasicAst Universes.
Import PCUICAst PCUICNestedPositivityTests PCUICNestedPositivityIndexedTests.
Import PCUICToTemplate.
Import TemplateNestedPositivityChecker TemplateNestedPositivityTypedChecker TemplateNestedPositivitySoundness PCUICNativeTypingData TemplateConversionTestFixtures.
Import Util Partial PFix.

(** Metadata fixtures exercise positivity, not constructor typing. *)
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

Definition ne_input:= (Ast.Env.global_declarations*(kername*(Instance.t*(list nat*nested_template_request))))%type.
Definition ne_pack declarations kn instance arities request:ne_input:=(declarations,(kn,(instance,(arities,request)))).
Definition ne_request declarations depth t:ne_input:=
 ne_pack declarations(nested_test_kn "rose")[][0](nt_argument [] None [] depth t).
Definition nte_compute(input:ne_input):partial bool:=
 let '(declarations,(kn,(instance,(arities,request)))):=input in
 match request with
 |nt_argument heads bound rec depth t=>template_nested_typed_exhaustive declarations {| nested_global_constraints := UnivConstraintSet.empty; nested_retroknowledge := MetaRocq.Common.Environment.Retroknowledge.empty |} kn instance arities
   (nt_argument heads bound rec depth t)
 |nt_constructor heads bound rec depth head u reduce t=>template_nested_typed_exhaustive declarations {| nested_global_constraints := UnivConstraintSet.empty; nested_retroknowledge := MetaRocq.Common.Environment.Retroknowledge.empty |} kn instance arities
   (nt_constructor heads bound rec depth head u reduce t)
 |_=>p_ret false end.
Definition nte_run input(terminates:defined(nte_compute input)):bool:=value(nte_compute input)terminates.

(** List/phantom argument cases; the complete block fixtures below cover the
    typed reader's remaining integration tests. *)
Definition nte_cases:list(ne_input*bool):=[
 (ne_request nt_declarations 0 (nt_list nt_self), true);
 (ne_request nt_declarations 0 (nt_list (nt_list nt_self)), true);
 (ne_request nt_declarations 0 (Ast.tProd nested_test_name nt_self (Ast.tSort Sort.type0)), false);
 (ne_request nt_declarations 0
 (Ast.mkApps (Ast.tInd (nested_test_ind "phantom") [])
   [Ast.tProd nested_test_name nt_self (Ast.tSort Sort.type0)]), true)].
(** The actual quoted PCUIC typing constructors, checked against the native
    environment's universe constraints and retroknowledge as in the kernel. *)
Definition nte_native_compute(t:Ast.term):partial bool:=
 template_nested_typed_exhaustive_constructor nt_native_prefix nt_native_environment
   native_owner.(inductive_mind) (nested_template_instance nt_native_block) nt_native_arities 0 t.
Definition nte_native_run t(terminates:defined(nte_native_compute t)):bool:=
 value(nte_native_compute t)terminates.
Definition nte_native_cases:=nt_native_types.

Definition nte_block_compute(env:Ast.Env.global_env):partial bool:=
 match env.(Ast.Env.declarations)with
 |(kn,Ast.Env.InductiveDecl md)::declarations=>
   template_nested_typed_positive_block declarations {| nested_global_constraints := UnivConstraintSet.empty; nested_retroknowledge := MetaRocq.Common.Environment.Retroknowledge.empty |} kn md
 |_=>p_ret false end.
Definition nte_block_run env(terminates:defined(nte_block_compute env)):bool.
Proof.
 unfold nte_block_compute in terminates.
 destruct env.(Ast.Env.declarations)as[|[kn [constant|md]]declarations].
 - exact false.
 - exact false.
 - exact(check_template_nested_typed_positive_block declarations {| nested_global_constraints := UnivConstraintSet.empty; nested_retroknowledge := MetaRocq.Common.Environment.Retroknowledge.empty |} kn md terminates).
Defined.
Definition nte_block_cases:=[(nested_env_positive,true);(nested_env_repeated,true);
 (nested_env_negative,false);(nested_env_mutual,true)].
