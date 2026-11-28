(* Distributed under the terms of the MIT license. *)

(** * TemplateNestedKernelEnvironmentTests *)

(** Native end-to-end regressions for declaration and environment checking.
    These exercise the extracted API; they do not assert global termination. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import -(notations) Ast.
From MetaRocq.Template Require Import AstUtils.
From MetaRocq.SafeChecker Require Import TemplateNestedKernel TemplateDirectInductiveTests
  TemplateDirectArityTests TemplateDirectDeclarationTests TemplateDirectConstructorCheck TemplateNestedPositivityLinks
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

(** A constructor-local value may occur only in a dead let inside a later
    nested parameter. Positivity reduces that parameter; raw lexical support
    deliberately still observes the value. *)
Definition nested_env_capture_kn := declaration_test_kn "capture_container".
Definition nested_env_capture A :=
 Ast.mkApps (Ast.tInd (mkInd nested_env_capture_kn 0) []) [A].
Definition nested_env_capture_block := arity_test_block arity_test_param 1
 [nested_env_body arity_test_param
  [nested_env_ctor nested_env_capture_kn 1 0 arity_test_param
   [Ast.Env.vass declaration_test_name
     (nested_env_box (Ast.tLetIn declaration_test_name (Ast.tRel 0)
       (Ast.tRel 1) (Ast.tRel 2)));
    Ast.Env.vass declaration_test_name (Ast.tRel 0)]]].
Definition nested_env_capture_leaf :=
 let leaf := nested_env_ctor nested_env_tree_kn 1 0 [] [] in
 {| Ast.Env.cstr_name := "leaf"; Ast.Env.cstr_args := leaf.(Ast.Env.cstr_args);
    Ast.Env.cstr_indices := leaf.(Ast.Env.cstr_indices);
    Ast.Env.cstr_type := leaf.(Ast.Env.cstr_type); Ast.Env.cstr_arity := leaf.(Ast.Env.cstr_arity) |}.
Definition nested_env_dead_capture := inductive_test_environment
 [(nested_env_tree_kn, Ast.Env.InductiveDecl (arity_test_block [] 0
    [nested_env_body []
      [nested_env_capture_leaf;
       nested_env_ctor nested_env_tree_kn 1 0 []
         [Ast.Env.vass declaration_test_name (nested_env_capture (nested_env_self 0))]]]));
  (nested_env_capture_kn, Ast.Env.InductiveDecl nested_env_capture_block);
  (nested_env_box_kn, Ast.Env.InductiveDecl nested_env_box_block)].

(** The container's recursive occurrence is itself nested. After opening Rose,
    the node field is Box(rose-marker), not a direct active-head application. *)
Definition nested_env_rose_kn := declaration_test_kn "nested_rose".
Definition nested_env_rose A := Ast.mkApps (Ast.tInd (mkInd nested_env_rose_kn 0) []) [A].
Definition nested_env_rose_node :=
 let cd := nested_env_ctor nested_env_rose_kn 1 0 arity_test_param
   [Ast.Env.vass declaration_test_name (nested_env_box (nested_env_rose (Ast.tRel 0)))] in
 {| Ast.Env.cstr_name := "node"; Ast.Env.cstr_args := cd.(Ast.Env.cstr_args);
    Ast.Env.cstr_indices := cd.(Ast.Env.cstr_indices);
    Ast.Env.cstr_type := cd.(Ast.Env.cstr_type); Ast.Env.cstr_arity := cd.(Ast.Env.cstr_arity) |}.
Definition nested_env_rose_block := arity_test_block arity_test_param 1
 [nested_env_body arity_test_param
   [nested_env_ctor nested_env_rose_kn 1 0 arity_test_param
      [Ast.Env.vass declaration_test_name (Ast.tRel 0)];
    nested_env_rose_node]].
Definition nested_env_nested_container := inductive_test_environment
 [(nested_env_tree_kn, Ast.Env.InductiveDecl (arity_test_block [] 0
    [nested_env_body [] [nested_env_capture_leaf;
      nested_env_ctor nested_env_tree_kn 1 0 []
        [Ast.Env.vass declaration_test_name (nested_env_rose (nested_env_self 0))]]]));
  (nested_env_rose_kn, Ast.Env.InductiveDecl nested_env_rose_block);
  (nested_env_box_kn, Ast.Env.InductiveDecl nested_env_box_block)].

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
   end)) (at level 10, name at level 9, md at level 9, only parsing).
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
(** * Nonuniform container parameters (soundness regression)
    Opening a nested container instantiates only its recursive-uniform prefix
    ([nrec] parameters); the remaining parameters stay abstract. Substituting
    the actual nonuniform argument would accept [nested_nonuniform_bad]
    below, which mirrors [TemplateNestedNonuniformCounterexample.bad]: the
    recursive call [shifting A (fun X => X -> bool)] is abstracted to the
    marker, but the actual [F := fun X => X] would make the field [F A] look
    like the plain recursive occurrence [bad]. The host kernel rejects it, and
    the round trip of such a type is contradictory. [nested_nonuniform_safe]
    changes a nonuniform data parameter recursively and only uses it in a
    nonrecursive position; it must stay accepted. *)
Definition nested_nonuniform_record_prefix (rec : nat) (b : Ast.Env.mutual_inductive_body) :=
 {| Ast.Env.ind_finite := b.(Ast.Env.ind_finite); Ast.Env.ind_npars := b.(Ast.Env.ind_npars);
    Ast.Env.ind_npars_rec := rec; Ast.Env.ind_params := b.(Ast.Env.ind_params);
    Ast.Env.ind_bodies := b.(Ast.Env.ind_bodies); Ast.Env.ind_universes := b.(Ast.Env.ind_universes);
    Ast.Env.ind_variance := b.(Ast.Env.ind_variance) |}.
Definition nested_nonuniform_bool_kn := declaration_test_kn "nested_nonuniform_bool".
Definition nested_nonuniform_shift_kn := declaration_test_kn "nested_nonuniform_shift".
Definition nested_nonuniform_bad_kn := declaration_test_kn "nested_nonuniform_bad".
Definition nested_nonuniform_bool := Ast.tInd (mkInd nested_nonuniform_bool_kn 0) [].
Definition nested_nonuniform_shift A F := Ast.mkApps (Ast.tInd (mkInd nested_nonuniform_shift_kn 0) []) [A;F].
Definition nested_nonuniform_neg := Ast.tLambda declaration_test_name (Ast.tSort Sort.type0)
 (Ast.tProd declaration_test_name (Ast.tRel 0) nested_nonuniform_bool).
Definition nested_nonuniform_id := Ast.tLambda declaration_test_name (Ast.tSort Sort.type0) (Ast.tRel 0).
Definition nested_nonuniform_params :=
 [Ast.Env.vass declaration_test_name (Ast.tProd declaration_test_name (Ast.tSort Sort.type0) (Ast.tSort Sort.type0));
  Ast.Env.vass declaration_test_name (Ast.tSort Sort.type0)].
Definition nested_nonuniform_bool_block := arity_test_block [] 0
 [nested_env_body [] [nested_env_ctor nested_nonuniform_bool_kn 1 0 [] []; nested_env_ctor nested_nonuniform_bool_kn 1 0 [] []]].
(** [shifting A F := stop | step : F A -> shifting A (fun X => X -> bool) -> shifting A F]. *)
Definition nested_nonuniform_shift_block := nested_nonuniform_record_prefix 1 (arity_test_block nested_nonuniform_params 2
 [nested_env_body nested_nonuniform_params
  [nested_env_ctor nested_nonuniform_shift_kn 1 0 nested_nonuniform_params [];
   nested_env_ctor nested_nonuniform_shift_kn 1 0 nested_nonuniform_params
    [Ast.Env.vass declaration_test_name (nested_nonuniform_shift (Ast.tRel 2) nested_nonuniform_neg);
     Ast.Env.vass declaration_test_name (Ast.mkApps (Ast.tRel 0) [Ast.tRel 1])]]]).
Definition nested_nonuniform_prefix := [(nested_nonuniform_shift_kn,Ast.Env.InductiveDecl nested_nonuniform_shift_block);
 (nested_nonuniform_bool_kn,Ast.Env.InductiveDecl nested_nonuniform_bool_block)].
(** [bad := wrap : shifting bad (fun X => X) -> bad]. *)
Definition nested_nonuniform_bad_block := arity_test_block [] 0 [nested_env_body []
 [nested_env_ctor nested_nonuniform_bad_kn 1 0 [] [Ast.Env.vass declaration_test_name
  (nested_nonuniform_shift (Ast.tInd (mkInd nested_nonuniform_bad_kn 0) []) nested_nonuniform_id)]]].
Definition nested_nonuniform_good := inductive_test_environment nested_nonuniform_prefix.
Definition nested_nonuniform_bad := inductive_test_environment
 ((nested_nonuniform_bad_kn,Ast.Env.InductiveDecl nested_nonuniform_bad_block)::nested_nonuniform_prefix).
(** [safe A B := leaf | node : safe A bool -> B -> safe A B] and
    [tree := mk : safe tree bool -> tree]. *)
Definition nested_nonuniform_safe_kn := declaration_test_kn "nested_nonuniform_safe".
Definition nested_nonuniform_tree_kn := declaration_test_kn "nested_nonuniform_tree".
Definition nested_nonuniform_safe_params :=
 [Ast.Env.vass declaration_test_name (Ast.tSort Sort.type0);
  Ast.Env.vass declaration_test_name (Ast.tSort Sort.type0)].
Definition nested_nonuniform_safe A B :=
 Ast.mkApps (Ast.tInd (mkInd nested_nonuniform_safe_kn 0) []) [A; B].
Definition nested_nonuniform_safe_block := nested_nonuniform_record_prefix 1 (arity_test_block nested_nonuniform_safe_params 2
 [nested_env_body nested_nonuniform_safe_params
  [nested_env_ctor nested_nonuniform_safe_kn 1 0 nested_nonuniform_safe_params [];
   nested_env_ctor nested_nonuniform_safe_kn 1 0 nested_nonuniform_safe_params
    [Ast.Env.vass declaration_test_name (nested_nonuniform_safe (Ast.tRel 2) nested_nonuniform_bool);
     Ast.Env.vass declaration_test_name (Ast.tRel 1)]]]).
Definition nested_nonuniform_tree_block := arity_test_block [] 0 [nested_env_body []
 [nested_env_ctor nested_nonuniform_tree_kn 1 0 [] [Ast.Env.vass declaration_test_name
  (nested_nonuniform_safe (Ast.tInd (mkInd nested_nonuniform_tree_kn 0) []) nested_nonuniform_bool)]]].
Definition nested_nonuniform_safe_environment := inductive_test_environment
 [(nested_nonuniform_tree_kn, Ast.Env.InductiveDecl nested_nonuniform_tree_block);
  (nested_nonuniform_safe_kn, Ast.Env.InductiveDecl nested_nonuniform_safe_block);
  (nested_nonuniform_bool_kn, Ast.Env.InductiveDecl nested_nonuniform_bool_block)].

(** * Capture closure (soundness regression)
    The capture condition must close the recursive binders under dependency:
    in
<<
    Set Primitive Projections.
    Record R (A : Type) : Type := mkR { fam : Type }.
    Inductive T : Type :=
      c : forall (x : R T) (f : fam x -> Type) (y : fam x), box (f y -> T) -> T.
>>
    the local [x] is recursive (its type mentions [T]), and [f] and [y] mention
    no undeclared name but depend on [x] (through the projection, which hides
    the parameter [T]). The nested instantiation [box (f y -> T)] mentions only
    [f] and [y] on its skeleton (the application annotations are skipped), so
    flags computed per binder type alone would accept it, although keeping [f]
    and [y] as indices of the mutual encoding needs [x]. The Rocq kernel
    accepts this declaration. [nested_capture_control] replaces the dependent
    locals with [f : bool -> Type] and [y : bool] and must stay accepted. *)
Definition nested_capture_record_kn := declaration_test_kn "nested_capture_record".
Definition nested_capture_tree_kn := declaration_test_kn "nested_capture_tree".
Definition nested_capture_control_kn := declaration_test_kn "nested_capture_control".
Definition nested_capture_fam (x : Ast.term) :=
 Ast.tProj (mkProjection (mkInd nested_capture_record_kn 0) 1 0) x.
Definition nested_capture_record_block : Ast.Env.mutual_inductive_body :=
 {| Ast.Env.ind_finite := BiFinite; Ast.Env.ind_npars := 1; Ast.Env.ind_npars_rec := 1;
    Ast.Env.ind_params := arity_test_param;
    Ast.Env.ind_bodies :=
      [{| Ast.Env.ind_name:="nested_capture_record"; Ast.Env.ind_indices:=[]; Ast.Env.ind_sort:=Sort.type0;
          Ast.Env.ind_type:=template_products arity_test_param (Ast.tSort Sort.type0);
          Ast.Env.ind_kelim:=IntoAny;
          Ast.Env.ind_ctors:=[nested_env_ctor nested_capture_record_kn 1 0 arity_test_param
            [Ast.Env.vass declaration_test_name (Ast.tSort Sort.type0)]];
          Ast.Env.ind_projs:=[{| Ast.Env.proj_name:="fam"; Ast.Env.proj_relevance:=Relevant;
            Ast.Env.proj_type:=Ast.tSort Sort.type0 |}];
          Ast.Env.ind_relevance:=Relevant |}];
    Ast.Env.ind_universes := Monomorphic_ctx; Ast.Env.ind_variance := None |}.
Definition nested_capture_record (A : Ast.term) :=
 Ast.mkApps (Ast.tInd (mkInd nested_capture_record_kn 0) []) [A].
(** Fields in context order (innermost first): [z; y; f; x]. *)
Definition nested_capture_block_with kn (f_dom y_type arg : Ast.term) := arity_test_block [] 0 [nested_env_body []
 [nested_env_ctor kn 1 0 []
  [Ast.Env.vass declaration_test_name (nested_env_box arg);
   Ast.Env.vass declaration_test_name y_type;
   Ast.Env.vass declaration_test_name (Ast.tProd declaration_test_name f_dom (Ast.tSort Sort.type0));
   Ast.Env.vass declaration_test_name (nested_capture_record (Ast.tInd (mkInd kn 0) []))]]].
Definition nested_capture_block kn (f_dom y_type : Ast.term) :=
 nested_capture_block_with kn f_dom y_type
  (Ast.tProd declaration_test_name (Ast.mkApps (Ast.tRel 1) [Ast.tRel 0]) (Ast.tInd (mkInd kn 0) [])).
Definition nested_capture_prefix :=
 [(nested_capture_record_kn, Ast.Env.InductiveDecl nested_capture_record_block);
  (nested_env_box_kn, Ast.Env.InductiveDecl nested_env_box_block);
  (nested_nonuniform_bool_kn, Ast.Env.InductiveDecl nested_nonuniform_bool_block)].
Definition nested_capture_dependent := inductive_test_environment
 ((nested_capture_tree_kn, Ast.Env.InductiveDecl
   (nested_capture_block nested_capture_tree_kn (nested_capture_fam (Ast.tRel 0)) (nested_capture_fam (Ast.tRel 1))))
  :: nested_capture_prefix).
Definition nested_capture_control := inductive_test_environment
 ((nested_capture_control_kn, Ast.Env.InductiveDecl
   (nested_capture_block nested_capture_control_kn nested_nonuniform_bool nested_nonuniform_bool))
  :: nested_capture_prefix).

(* Same dependent binders, but the container argument [bool -> T] mentions
   neither [f] nor [y]: accepted, so the rejection above is the capture
   condition and not the projection-typed binders. *)
Definition nested_capture_unused_kn := declaration_test_kn "nested_capture_unused".
Definition nested_capture_unused := inductive_test_environment
 ((nested_capture_unused_kn, Ast.Env.InductiveDecl
   (nested_capture_block_with nested_capture_unused_kn
      (nested_capture_fam (Ast.tRel 0)) (nested_capture_fam (Ast.tRel 1))
      (Ast.tProd declaration_test_name nested_nonuniform_bool (Ast.tInd (mkInd nested_capture_unused_kn 0) []))))
  :: nested_capture_prefix).

(** * Arity lift at a nested argument (TO_REVIEW.md 108)
    [family (F : bool -> Type@{1}) := leaf] and
    [tree := mk : family (fun _ : bool => tree) -> tree]. The argument has
    type [bool -> Type@{0}] and is checked at [bool -> Type@{1}], so its
    certificate is an arity lift of a lambda that mentions the owner. The
    parameter of [family] is phantom: a container with a field at
    [Type@{1}] has no instance that is a field of [tree : Type@{0}]. The
    host kernel accepts the block, and also its variant with a parameter,
    [tree P := mk : family (fun _ : bool => tree P) -> tree P]. *)
Definition nested_lift_family_kn := declaration_test_kn "nested_lift_family".
Definition nested_lift_family F := Ast.mkApps (Ast.tInd (mkInd nested_lift_family_kn 0) []) [F].
Definition nested_lift_family_params :=
 [Ast.Env.vass declaration_test_name
   (Ast.tProd declaration_test_name nested_nonuniform_bool (Ast.tSort Sort.type1))].
Definition nested_lift_family_block := arity_test_block nested_lift_family_params 1
 [nested_env_body nested_lift_family_params
  [nested_env_ctor nested_lift_family_kn 1 0 nested_lift_family_params []]].
Definition nested_lift_prefix :=
 [(nested_lift_family_kn, Ast.Env.InductiveDecl nested_lift_family_block);
  (nested_nonuniform_bool_kn, Ast.Env.InductiveDecl nested_nonuniform_bool_block)].
Definition nested_lift_argument := inductive_test_environment
 ((nested_env_tree_kn, Ast.Env.InductiveDecl (arity_test_block [] 0
    [nested_env_tree_body 1 0 (nested_lift_family
      (Ast.tLambda declaration_test_name nested_nonuniform_bool (nested_env_self 0)))]))
  :: nested_lift_prefix).
Definition nested_lift_parameter_argument := inductive_test_environment
 ((nested_env_tree_kn, Ast.Env.InductiveDecl (arity_test_block arity_test_param 1
    [nested_env_body arity_test_param
      [nested_env_ctor nested_env_tree_kn 1 0 arity_test_param
        [Ast.Env.vass declaration_test_name (nested_lift_family
          (Ast.tLambda declaration_test_name nested_nonuniform_bool
            (Ast.mkApps (nested_env_self 0) [Ast.tRel 1])))]]]))
  :: nested_lift_prefix).

(** An opt-in policy can reject mutual declarations even if their bodies have
    no constructors to visit. *)
Definition nte_single_component_policy : TemplateNestedPositivityLinks.nested_positivity_check :=
  fun _ _ _ block => p_ret (Nat.leb (List.length block.(Ast.Env.ind_bodies)) 1).

Example nte_single_component_policy_accepts_recursive_singleton :
  nte_single_component_policy [] ({| TemplateUniformityPrimitives.nested_global_constraints := UnivConstraintSet.empty;
       TemplateUniformityPrimitives.nested_retroknowledge := MetaRocq.Common.Environment.Retroknowledge.empty |})
    nested_env_tree_kn
    (arity_test_block [] 0 [nested_env_tree_body 1 0 (nested_env_self 0)]) ↦ true.
Proof. apply hasdef_ret. Qed.

Example nte_single_component_policy_rejects_constructorless_mutual :
  nte_single_component_policy [] ({| TemplateUniformityPrimitives.nested_global_constraints := UnivConstraintSet.empty;
       TemplateUniformityPrimitives.nested_retroknowledge := MetaRocq.Common.Environment.Retroknowledge.empty |})
    nested_env_tree_kn
    (arity_test_block [] 0 [nested_env_body [] []; nested_env_body [] []]) ↦ false.
Proof. apply hasdef_ret. Qed.

Definition nte_block_cases:=[(nested_env_positive,true);(nested_env_repeated,true);
 (nested_env_negative,false);(nested_env_mutual,true);
 (nested_nonuniform_bad,false);(nested_nonuniform_safe_environment,true);
 (nested_capture_dependent,false);(nested_capture_control,true);
 (nested_capture_unused,true);
 (nested_lift_argument,true);(nested_lift_parameter_argument,true)].
