From MetaRocq.Template Require Import TemplateSyntaxSharing.
(* Distributed under the terms of the MIT license. *)
(** Untrusted bitwise schemas recovered from actual Nat-measure specializations.
    The complete entry validator independently checks every proposed dependency. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import BasicAst Universes Kernames NatArithmeticBits.
From MetaRocq.Common Require NatLit.
From MetaRocq.Template Require Import Ast AstUtils.
From MetaRocq.SafeChecker Require Import TemplateConversion TemplateNatArithmeticValidation
 TemplateNatWorkerCandidates TemplateNatGcdCandidates TemplateNatBitWorkerRegistration
 TemplateNatBitEntryRegistration TemplateNatBitFrameValidation TemplateNatEagerValidation.
#[local] Existing Instance TemplateSyntaxSharing.syntax_instance_term | 0.
Definition arithmetic_bit_public_name operation :=
 match operation with bit_and => "[""Nat"",""land""]@0" | bit_or => "[""Nat"",""lor""]@0" | bit_xor => "[""Nat"",""xor""]@0" end.
Definition arithmetic_bit_frame_candidate ind boolean operator :=
 let named := fun name => (ind.(inductive_mind).1,name) in
 let constant := fun name => Ast.tConst (named name) [] in
 let bit := Ast.mkApps operator [Ast.tRel 1;Ast.tRel 0] in
 let yes := Ast.tConstruct boolean 1 [] in
 let condition := Ast.mkApps (Ast.tInd (mkInd (named "[""Eq""]@0") 0) [Universe.make LevelExpr.type1])
  [Ast.tInd boolean [];bit;yes] in
 let twice := arithmetic_raw_call (constant "[""Nat"",""add""]@0") (Ast.tRel 2) (Ast.tRel 2) in
 Ast.tLambda arithmetic_raw_binder (Ast.tInd ind [])
  (Ast.tLambda arithmetic_raw_binder (Ast.tInd boolean [])
   (Ast.tLambda arithmetic_raw_binder (Ast.tInd boolean [])
    (Ast.mkApps (Ast.tConst (named "[""ite""]@0") [Universe.make LevelExpr.type1])
     [Ast.tInd ind [];condition;Ast.mkApps (constant "[""instDecidableEqBool""]@0") [bit;yes];
      arithmetic_raw_next ind twice;twice]))).
Definition arithmetic_bit_equality_candidate ind :=
 let named := fun name => (ind.(inductive_mind).1,name) in
 let predicate := Ast.mkApps (Ast.tInd (mkInd (named "[""Eq""]@0") 0) [Universe.make LevelExpr.type1])
  [Ast.tInd ind [];Ast.tRel 1;Ast.tRel 0] in
 Ast.tLambda arithmetic_raw_binder (Ast.tInd ind [])
  (Ast.tLambda arithmetic_raw_binder (Ast.tInd ind [])
   (Ast.mkApps (Ast.tConst (named "[""Decidable"",""decide""]@0") [])
    [predicate;Ast.mkApps (Ast.tConst (named "[""instDecidableEqNat""]@0") []) [Ast.tRel 1;Ast.tRel 0]])).
Definition arithmetic_bit_entry_proposal declarations ind boolean operation function : option arithmetic_bit_entry_input :=
 let constant := fun name => Ast.tConst (ind.(inductive_mind).1,name) [] in
 let nat := Ast.tInd ind [] in
 let irrelevant := {| binder_name := nAnon; binder_relevance := Irrelevant |} in
 match arithmetic_candidate_constant_body declarations (constant (arithmetic_bit_public_name operation)) with
 | Some code =>
   let '(_,outer_arguments) := AstUtils.decompose_app code in
   match outer_arguments,arithmetic_candidate_constant_body declarations code with
   | [operator],Some (Ast.tLambda _ _ (Ast.tLambda _ _ body)) =>
   let '(unary,arguments) := AstUtils.decompose_app body in
   match List.rev arguments with
   | state::reversed_parameters =>
     match arithmetic_candidate_constant_body declarations (Ast.mkApps unary (List.rev reversed_parameters)) with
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
             let division := constant "[""Nat"",""div""]@0" in
             let two := Ast.tNat ind (NatLit.of_N 2) in
             let one := Ast.tNat ind (NatLit.of_N 1) in
             let value := arithmetic_raw_call division x two in
             let positive := Ast.mkApps (constant "[""Nat"",""zero_lt_succ""]@0") [Ast.tRel 2] in
             let two_gt_one := Ast.mkApps (constant "[""Nat"",""lt_succ_self""]@0") [one] in
             let small := Ast.mkApps (constant "[""Nat"",""div_lt_self""]@0") [x;two;positive;two_gt_one] in
             let bounded := Ast.mkApps (constant "[""Nat"",""le_of_lt_add_one""]@0") [x;Ast.tRel 3;Ast.tRel 0] in
             let recursive := Ast.mkApps (constant "[""Nat"",""lt_of_lt_of_le""]@0")
              [value;x;Ast.tRel 3;small;bounded] in
             Some {| bit_entry_worker := {|
              bit_bound := constant "[""Nat"",""lt""]@0"; bit_function_term := worker;
              bit_division := arithmetic_worker_entry_candidate_in declarations ind boolean division true;
              bit_equality := arithmetic_bit_equality_candidate ind;
              bit_worker_frame := {| bit_frame_operation := operation;
               bit_frame_addition := constant "[""Nat"",""add""]@0";
               bit_frame_function := arithmetic_bit_frame_candidate ind boolean operator |};
              bit_remainder_core := arithmetic_worker_entry_candidate_in declarations ind boolean (constant "[""Nat"",""modCore""]@0") false;
              bit_remainder := remainder; bit_recursive_proof := recursive |};
              bit_entry_eager := eager_input; bit_entry_function := function;
              bit_entry_initial_proof := initial_proof |}
           end
         | _ => None
         end
       | _,_ => None
       end
     | None => None
     end
   | _ => None
   end
   | _,_ => None
   end
 | None => None
 end.

Definition arithmetic_bit_entry_candidate declarations ind boolean operation function :=
 match arithmetic_bit_entry_proposal declarations ind boolean operation
  (Ast.tConst (ind.(inductive_mind).1,arithmetic_bit_public_name operation) []) with
 | None => None
 | Some proposed => Some {| bit_entry_worker := {| bit_bound := proposed.(bit_entry_worker).(bit_bound); bit_function_term := proposed.(bit_entry_worker).(bit_function_term); bit_division := proposed.(bit_entry_worker).(bit_division); bit_remainder_core := proposed.(bit_entry_worker).(bit_remainder_core); bit_remainder := proposed.(bit_entry_worker).(bit_remainder); bit_equality := proposed.(bit_entry_worker).(bit_equality); bit_recursive_proof := proposed.(bit_entry_worker).(bit_recursive_proof); bit_worker_frame := {| bit_frame_operation := operation; bit_frame_addition := proposed.(bit_entry_worker).(bit_worker_frame).(bit_frame_addition); bit_frame_function := proposed.(bit_entry_worker).(bit_worker_frame).(bit_frame_function) |} |};
   bit_entry_eager := proposed.(bit_entry_eager); bit_entry_function := function;
   bit_entry_initial_proof := proposed.(bit_entry_initial_proof) |}
 end.
Lemma arithmetic_bit_entry_candidate_function declarations ind boolean operation function entry :
 arithmetic_bit_entry_candidate declarations ind boolean operation function = Some entry ->
 entry.(bit_entry_function) = function.
Proof.
 unfold arithmetic_bit_entry_candidate.
 destruct arithmetic_bit_entry_proposal;[intros [= <-];reflexivity|discriminate].
Qed.

Lemma arithmetic_bit_entry_candidate_operation declarations ind boolean operation function entry :
 arithmetic_bit_entry_candidate declarations ind boolean operation function = Some entry ->
 entry.(bit_entry_worker).(bit_worker_frame).(bit_frame_operation) = operation.
Proof.
 unfold arithmetic_bit_entry_candidate.
 destruct arithmetic_bit_entry_proposal;[intros [= <-];reflexivity|discriminate].
Qed.
