From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)
(** Untrusted candidates recovered from the actual public gcd and Nat-measure
    entry bodies. Only the independent entry validator authorizes a shortcut. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateNatArithmeticValidation
 TemplateNatWorkerCandidates TemplateNatGcdWorkerRegistration TemplateNatGcdEntryRegistration
 TemplateNatEagerValidation.

#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Definition arithmetic_candidate_data_apply (function argument : Ast.term) : Ast.term :=
 match function with
 | Ast.tLambda na _ body =>
   match na.(binder_relevance) with
   | Relevant => TemplateSyntaxSharing.shared_subst [argument] 0 body
   | Irrelevant => Ast.mkApps function [argument]
   end
 | _ => Ast.mkApps function [argument]
 end.
Definition arithmetic_candidate_data_apply_all function arguments :=
 List.fold_left arithmetic_candidate_data_apply arguments function.
Definition arithmetic_candidate_constant_body declarations (function : Ast.term) : option Ast.term :=
 let '(head,arguments) := AstUtils.decompose_app function in
 match head with
 | Ast.tConst name universes =>
   match template_lookup declarations name with
   | Some (Ast.Env.ConstantDecl body) =>
     match body.(Ast.Env.cst_body) with
     | Some value => Some (arithmetic_candidate_data_apply_all (subst_instance universes value) arguments)
     | None => None
     end
   | _ => None
   end
 | _ => None
 end.
Definition arithmetic_gcd_eager_candidate declarations boolean function : option arithmetic_eager_input :=
 match arithmetic_candidate_constant_body declarations function with
 | Some (Ast.tLambda _ nat body) =>
   let '(choose,arguments) := AstUtils.decompose_app body in
   match arguments with
   | [result;condition;decision;_;_] =>
     let '(equal,proposition) := AstUtils.decompose_app condition in
     let '(decide,proofs) := AstUtils.decompose_app decision in
     match proposition,proofs with
     | [_;test;yes],[_;_] =>
       let '(comparison,inputs) := AstUtils.decompose_app test in
       match inputs with
       | [_;_] =>
         Some {| eager_function := function; eager_equality := comparison;
          eager_frame := Ast.tLambda arithmetic_raw_binder nat
           (Ast.tLambda arithmetic_raw_binder (Ast.tInd boolean [])
            (Ast.mkApps choose [result;
             Ast.mkApps equal [Ast.tInd boolean [];Ast.tRel 0;yes];
             Ast.mkApps decide [Ast.tRel 0;yes];Ast.tRel 1;Ast.tRel 1])) |}
       | _ => None
       end
     | _,_ => None
     end
   | _ => None
   end
 | _ => None
 end.

Definition arithmetic_gcd_entry_proposal declarations ind boolean function : option arithmetic_gcd_entry_input :=
 let constant := fun name => Ast.tConst (ind.(inductive_mind).1,name) [] in
 let nat := Ast.tInd ind [] in
 let irrelevant := {| binder_name := nAnon; binder_relevance := Irrelevant |} in
 match arithmetic_candidate_constant_body declarations function with
 | Some (Ast.tLambda _ _ (Ast.tLambda _ _ body)) =>
   let '(unary,arguments) := AstUtils.decompose_app body in
   match arguments with
   | [state] =>
     match arithmetic_candidate_constant_body declarations unary with
     | Some specialized =>
       let '(fixpoint,parameters) := AstUtils.decompose_app specialized in
       match parameters,arithmetic_candidate_constant_body declarations fixpoint with
       | [alpha;motive;measure;functional],Some fixbody =>
         let initial := arithmetic_candidate_data_apply_all fixbody (parameters ++ [state]) in
         let '(go,initial_arguments) := AstUtils.decompose_app initial in
         match initial_arguments with
         | [_;_;_;_;initial_counter;_;initial_proof] =>
           let '(eager,_) := AstUtils.decompose_app initial_counter in
           match arithmetic_gcd_eager_candidate declarations boolean eager with
           | None => None
           | Some eager_input =>
             let pair_function := Ast.tLambda arithmetic_raw_binder nat
              (Ast.tLambda arithmetic_raw_binder nat state) in
             let worker := Ast.tLambda arithmetic_raw_binder nat
              (Ast.tLambda arithmetic_raw_binder nat
               (Ast.tLambda arithmetic_raw_binder nat
                (Ast.tLambda irrelevant (arithmetic_raw_call (constant "[""Nat"",""lt""]@0") (Ast.tRel 1) (Ast.tRel 2))
                 (Ast.mkApps go (map (TemplateSyntaxSharing.shared_lift 4 0) parameters ++ [Ast.tRel 3;
                  Ast.mkApps pair_function [Ast.tRel 2;Ast.tRel 1];Ast.tRel 0]))))) in
             let remainder := constant "[""Nat"",""mod""]@0" in
             let x := arithmetic_raw_next ind (Ast.tRel 2) in
             let value := arithmetic_raw_call remainder (Ast.tRel 1) x in
             let positive := Ast.mkApps (constant "[""Nat"",""zero_lt_succ""]@0") [Ast.tRel 2] in
             let small := Ast.mkApps (constant "[""Nat"",""mod_lt""]@0") [Ast.tRel 1;x;positive] in
             let bounded := Ast.mkApps (constant "[""Nat"",""le_of_lt_add_one""]@0") [x;Ast.tRel 3;Ast.tRel 0] in
             let recursive := Ast.mkApps (constant "[""Nat"",""lt_of_lt_of_le""]@0")
              [value;x;Ast.tRel 3;small;bounded] in
             Some {| gcd_entry_worker := {|
              gcd_bound := constant "[""Nat"",""lt""]@0"; gcd_function := worker;
              gcd_remainder_core := arithmetic_worker_entry_candidate_in declarations ind boolean (constant "[""Nat"",""modCore""]@0") false;
              gcd_remainder := remainder; gcd_recursive_proof := recursive |};
              gcd_entry_eager := eager_input; gcd_entry_function := function;
              gcd_entry_initial_proof := initial_proof |}
           end
         | _ => None
         end
       | _,_ => None
       end
     | None => None
     end
   | _ => None
   end
 | _ => None
 end.

Definition arithmetic_gcd_entry_candidate declarations ind boolean function :=
 match arithmetic_gcd_entry_proposal declarations ind boolean function with
 | None => None
 | Some proposed => Some {| gcd_entry_worker := proposed.(gcd_entry_worker);
   gcd_entry_eager := proposed.(gcd_entry_eager); gcd_entry_function := function;
   gcd_entry_initial_proof := proposed.(gcd_entry_initial_proof) |}
 end.
Lemma arithmetic_gcd_entry_candidate_function declarations ind boolean function entry :
 arithmetic_gcd_entry_candidate declarations ind boolean function = Some entry ->
 entry.(gcd_entry_function) = function.
Proof.
 unfold arithmetic_gcd_entry_candidate.
 destruct arithmetic_gcd_entry_proposal;[intros [= <-];reflexivity|discriminate].
Qed.
