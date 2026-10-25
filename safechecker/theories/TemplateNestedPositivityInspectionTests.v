(* Distributed under the terms of the MIT license. *)
(** A negative test for proposed inspection termination measures.

    These raw fixtures contain an UNGUARDED recursive type function. They
    assert no PCUIC typing, well-formedness, or kernel normalization witness.
    The container's field applies its parameter to the unit constructor;
    the supplied function returns the same container/function application.
    In pseudocode, C(F : Unit -> Type) has a field F(tt), and the supplied
    function is fix f x := let unused := Self in C(f).
    Each head computation is finite, but opening containers repeats forever
    in the inspection relation, with a fresh marker at each opening.

    Thus neither normal original sources, nor an initial argument normal for source descent,
    nor the finite number of prefix trials suffices for field accessibility.
    This is not a counterexample to termination under the existing kernel
    assumptions: a proof under those assumptions must supply more invariants. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateNestedKernelEnvironmentTests
 TemplateDirectArityTests TemplateDirectDeclarationTests TemplateConversion TemplateDirectPositivity
 TemplateNestedPositivity TemplateNestedPositivityReduction TemplateNestedPositivityTotal
 TemplateNestedPositivityRawSoundness TemplateNestedPositivityAbstraction
 TemplateNestedPositivityFresh TemplateNestedPositivityAbstractionTotal TemplateConversionTestFixtures
 TemplateNestedPositivityNormalCheck TemplateNestedPositivityAbstractionNormal.
From Partial Require Import Util Partial PFix.
From Stdlib Require Import ssreflect ssrbool.
Definition loop_kn := declaration_test_kn "loop_container".
Definition loop_unit_kn := declaration_test_kn "loop_unit".
Definition loop_unit := Ast.tInd(mkInd loop_unit_kn 0) [].
Definition loop_value := Ast.tConstruct(mkInd loop_unit_kn 0) 0 [].
Definition loop_container f := Ast.mkApps(Ast.tInd(mkInd loop_kn 0) []) [f].
Definition loop_parameters := [Ast.Env.vass declaration_test_name
 (Ast.tProd declaration_test_name loop_unit (Ast.tSort Sort.type0))].
Definition loop_block := arity_test_block loop_parameters 1
 [nested_env_body loop_parameters [nested_env_ctor loop_kn 1 0 loop_parameters
   [Ast.Env.vass declaration_test_name (Ast.mkApps(Ast.tRel 0) [loop_value])]]].
Definition loop_unit_block := arity_test_block [] 0
 [nested_env_body [] [nested_env_ctor loop_unit_kn 1 0 [] []]].
Definition loop_declarations := [(loop_kn,Ast.Env.InductiveDecl loop_block);
 (loop_unit_kn,Ast.Env.InductiveDecl loop_unit_block)].
Definition loop_function := Ast.tFix
 [{| dname:=declaration_test_name;
     dtype:=Ast.tProd declaration_test_name loop_unit (Ast.tSort Sort.type0);
     dbody:=Ast.tLambda declaration_test_name loop_unit
       (Ast.tLetIn declaration_test_name (nested_env_self 0) (Ast.tSort Sort.type0)
         (loop_container(Ast.tRel 2)));
     rarg:=0 |}] 0.
Definition loop_field := Ast.mkApps loop_function [loop_value].
Definition loop_root := loop_container loop_function.
Definition loop_after_fix := Eval vm_compute in direct_positivity_reduct loop_declarations loop_field.
Definition loop_after_beta := Eval vm_compute in
 match loop_after_fix with Some t=>direct_positivity_reduct loop_declarations t|None=>None end.

Example loop_reducts :
 exists first second,
 nested_template_reduct loop_declarations loop_field=Some first /\
 nested_template_reduct loop_declarations first=Some second /\
 nested_template_reduct loop_declarations second=Some loop_root.
Proof.
 exists (match loop_after_fix with Some t=>t|None=>loop_root end),
   (match loop_after_beta with Some t=>t|None=>loop_root end).
 repeat split; vm_compute; reflexivity.
Qed.

Example loop_parameter_is_relevant :
 nested_template_absent nested_env_tree_kn 0 loop_root=false.
Proof. vm_compute. reflexivity. Qed.

Definition loop_source := Eval vm_compute in
 nested_template_source (mkInd loop_kn 0) loop_block (hd
  {| Ast.Env.cstr_name:="unused"; Ast.Env.cstr_args:=[]; Ast.Env.cstr_indices:=[];
     Ast.Env.cstr_type:=Ast.tSort Sort.type0; Ast.Env.cstr_arity:=0 |}
  (Ast.Env.ind_ctors(hd (nested_env_body [] []) (Ast.Env.ind_bodies loop_block)))).
Definition loop_abstracted marker :=
 Ast.tProd declaration_test_name (Ast.mkApps(Ast.tRel 0) [loop_value])
   (Ast.tInd(mkInd marker 0) []).
Lemma loop_abstraction marker :
 nested_raw_abstraction loop_declarations (mkInd loop_kn 0) (mkInd marker 0) [] 1
   [Ast.tRel 0] loop_source (loop_abstracted marker).
Proof.
 apply nra_product.
 - apply nra_closed. vm_compute. reflexivity.
 - eapply nra_recursive with (args:=[Ast.tRel 1]); [reflexivity| |].
   + constructor; [constructor|constructor].
   + vm_compute. reflexivity.
Qed.
Example loop_instantiation marker :
 Ast.subst0 [loop_function] (loop_abstracted marker) =
 Ast.tProd declaration_test_name loop_field (Ast.tInd(mkInd marker 0) []).
Proof. vm_compute. reflexivity. Qed.

Example loop_source_normal : nested_abstraction_normal loop_declarations loop_source.
Proof. apply nested_abstraction_normalb_sound. vm_compute. reflexivity. Qed.
Example loop_root_normal : nested_abstraction_normal loop_declarations loop_root.
Proof. apply nested_abstraction_normalb_sound. vm_compute. reflexivity. Qed.
Definition loop_body := hd (nested_env_body [] []) (Ast.Env.ind_bodies loop_block).
Lemma loop_opening : nested_raw_open_valid nested_env_tree_kn 0 (mkInd loop_kn 0) []
 [loop_function] loop_block loop_body.
Proof. vm_compute. reflexivity. Qed.
Lemma loop_sources : map(nested_template_source (mkInd loop_kn 0) loop_block)
 loop_body.(Ast.Env.ind_ctors)=[loop_source].
Proof. vm_compute. reflexivity. Qed.
Lemma loop_marker_not_owner heads marker
 (fresh:nested_template_freshb loop_declarations nested_env_tree_kn marker heads
 [loop_function] [loop_source]) : marker<>loop_kn.
Proof.
 intro same. subst marker. vm_compute in fresh. discriminate.
Qed.

Lemma loop_open_edge (heads:list nested_template_head) marker
 (inactive:existsb(fun h=>eqb h (mkInd loop_kn 0,[])) heads=false)
 (fresh:nested_template_freshb loop_declarations nested_env_tree_kn marker heads
   [loop_function] [loop_source]) :
 nested_inspection_descent loop_declarations nested_env_tree_kn
   (nt_constructor ((mkInd marker 0,[])::heads) 0 (mkInd marker 0) [] true
     (Ast.tProd declaration_test_name loop_field (Ast.tInd(mkInd marker 0) [])))
   (nt_argument heads 0 loop_root).
Proof.
 rw -loop_instantiation.
 change(nested_inspection_descent loop_declarations nested_env_tree_kn
   (nt_constructor ((mkInd marker 0,[])::heads) 0 (mkInd marker 0) [] true
     (Ast.subst0 [loop_function] (subst_instance [] (loop_abstracted marker))))
   (nt_argument heads 0 loop_root)).
 eapply nid_nested with (ind:=mkInd loop_kn 0) (md:=loop_block) (body:=loop_body)
   (args:=[loop_function]) (nrec:=1) (source:=loop_source).
 - exact loop_parameter_is_relevant.
 - reflexivity.
 - exact inactive.
 - vm_compute. reflexivity.
 - exact loop_opening.
 - rw loop_sources. exact fresh.
 - vm_compute. auto.
 - rw loop_sources. left. reflexivity.
 - exact(loop_abstraction marker).
Qed.

Lemma loop_field_root_accessible heads
 (accessible:Acc(nested_inspection_descent loop_declarations nested_env_tree_kn)
   (nt_argument heads 0 loop_field)) :
 Acc(nested_inspection_descent loop_declarations nested_env_tree_kn)
   (nt_argument heads 0 loop_root).
Proof.
 pose (first:=match loop_after_fix with Some t=>t|None=>loop_root end).
 pose (second:=match loop_after_beta with Some t=>t|None=>loop_root end).
 eapply Acc_inv with (x:=nt_argument heads 0 second).
 - eapply Acc_inv with (x:=nt_argument heads 0 first).
   + eapply Acc_inv; [exact accessible|].
     apply nid_argument_reduction; vm_compute; reflexivity.
   + apply nid_argument_reduction; vm_compute; reflexivity.
 - apply nid_argument_reduction; vm_compute; reflexivity.
Defined.

Theorem loop_inspection_not_accessible (heads:list nested_template_head)
 (inactive:existsb(fun h=>eqb h (mkInd loop_kn 0,[])) heads=false) :
 ~Acc(nested_inspection_descent loop_declarations nested_env_tree_kn)
   (nt_argument heads 0 loop_root).
Proof.
 revert heads inactive. unfold not. fix descend 3. intros heads inactive accessible.
 destruct(nested_template_fresh_total loop_declarations nested_env_tree_kn [] [0]
   heads [loop_function] [loop_source] (nested_env_tree_kn.1,(nested_env_tree_kn.2++"_nested")%bs))
   as [marker generated].
 pose proof(nested_template_fresh_sound loop_declarations nested_env_tree_kn [] [0]
   _ _ _ _ _ generated) as fresh.
 pose proof(loop_marker_not_owner _ _ fresh) as different.
 assert(inactive':existsb(fun h=>eqb h (mkInd loop_kn 0,[])) ((mkInd marker 0,[])::heads)=false).
 { change(eqb (mkInd marker 0,([]:Instance.t)) (mkInd loop_kn 0,([]:Instance.t)) ||
     existsb(fun h=>eqb h (mkInd loop_kn 0,[])) heads=false).
   destruct(eqb (mkInd marker 0,([]:Instance.t)) (mkInd loop_kn 0,([]:Instance.t))) eqn:same.
   - apply eqb_eq in same. inversion same. contradiction.
   - exact inactive. }
 destruct accessible as [below].
 specialize(below _ (loop_open_edge _ _ inactive fresh)).
 destruct below as [below].
 specialize(below _ (nid_constructor_domain _ _ _ _ _ _ _ _ _ _)).
 exact(descend _ inactive' (loop_field_root_accessible _ below)).
Qed.

Lemma loop_declared_sources_accessible : nested_sources_accessible loop_declarations nested_env_tree_kn.
Proof.
 intros depth ind u args md body found opened.
 unfold template_inductive in found. cbn[loop_declarations template_lookup] in found.
 destruct(eqb loop_kn ind.(inductive_mind)) eqn:box.
 - destruct ind as [name [|index]]; cbn in found.
   + injection found as <- <-. constructor; [|constructor].
     apply nested_abstraction_normal_accessible. apply nested_abstraction_normalb_sound.
     apply eqb_eq in box. cbn in box. subst name. vm_compute. reflexivity.
   + destruct index; discriminate found.
 - destruct(eqb loop_unit_kn ind.(inductive_mind)) eqn:unit; [|discriminate found].
   destruct ind as [name [|index]]; cbn in found.
   + injection found as <- <-. constructor; [|constructor].
     apply nested_abstraction_normal_accessible. apply nested_abstraction_normalb_sound.
     apply eqb_eq in unit. cbn in unit. subst name. vm_compute. reflexivity.
   + destruct index; discriminate found.
Qed.

Example loop_sources_do_not_imply_field_accessibility :
 nested_sources_accessible loop_declarations nested_env_tree_kn *
 nested_abstraction_normal loop_declarations loop_root *
 (~Acc(nested_inspection_descent loop_declarations nested_env_tree_kn)
   (nt_argument [] 0 loop_root)).
Proof. split.
 - split; [exact loop_declared_sources_accessible|exact loop_root_normal].
 - apply loop_inspection_not_accessible. reflexivity.
Qed.

Lemma loop_abstraction_executes marker :
 template_nested_positivity loop_declarations nested_env_tree_kn [] [0]
   (nt_abstract (mkInd loop_kn 0) (mkInd marker 0) [] 1 [Ast.tRel 0] loop_source)
   ↦ Some(loop_abstracted marker).
Proof.
 apply template_nested_normal_abstraction_complete;
   [exact loop_source_normal|exact(loop_abstraction marker)].
Qed.
