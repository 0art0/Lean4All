open Datatypes
open Ast
open Universes
let some label = function Some _ -> Printf.printf "PASS %s\n" label | None -> failwith label
let none label = function None -> Printf.printf "PASS %s\n" label | Some _ -> failwith label
open TemplateDirectInductiveTests
let () =
  let one x = Rocq_cons (x, Rocq_nil) in
  some "concrete empty environment" (inductive_test_run_environment (inductive_test_environment Rocq_nil));
  some "concrete empty mutual block" (inductive_test_run Rocq_nil);
  some "concrete nullary inductive" (inductive_test_run (one inductive_test_nullary));
  some "concrete recursive inductive" (inductive_test_run (one inductive_test_recursive));
  none "concrete negative inductive" (inductive_test_run (one inductive_test_negative));
  some "concrete mutual recursion" (inductive_test_run inductive_test_mutual);
  let record_body body =
    let block = { (inductive_test_block (one body)) with Env.ind_finite = BasicAst.BiFinite } in
    inductive_test_run_environment (inductive_test_environment
      (one (inductive_test_kn, Env.InductiveDecl block))) in
  some "concrete primitive record" (record_body inductive_test_record);
  none "concrete record universe too small" (record_body { inductive_test_record with
    Env.ind_sort = Sort.type0; Env.ind_type = Rocq_tSort Sort.type0 });
  none "concrete bad arity" (inductive_test_run (one { inductive_test_nullary with Env.ind_type = Rocq_tRel O }));
  none "concrete bad relevance" (inductive_test_run (one { inductive_test_nullary with Env.ind_relevance = BasicAst.Irrelevant }));
  let field = match inductive_test_record.Env.ind_projs with Rocq_cons (p, _) -> p | _ -> assert false in
  none "concrete bad projection" (record_body { inductive_test_record with Env.ind_projs = one
    { field with Env.proj_relevance = BasicAst.Irrelevant; Env.proj_type = Rocq_tSort Sort.type0 } });
  let declaration = (inductive_test_kn, Env.InductiveDecl (inductive_test_block (one inductive_test_nullary))) in
  none "concrete duplicate block" (inductive_test_run_environment (inductive_test_environment (Rocq_cons (declaration, one declaration))));
  let (path, _) = inductive_test_kn in
  let constant = ((path, inductive_test_nullary.Env.ind_name), Env.ConstantDecl inductive_test_user_constant) in
  some "concrete constant using checked inductive" (inductive_test_run_environment
    (inductive_test_environment (Rocq_cons (constant, one declaration))))
