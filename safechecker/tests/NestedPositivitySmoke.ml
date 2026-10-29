(* Execute the worker after proof erasure; the domain witnesses certify that
   these inputs terminate, but do not replace their computed answers. *)
let rec check index = function
  | Datatypes.Rocq_nil -> Printf.printf "PASS %d extracted nested positivity cases\n" index
  | Datatypes.Rocq_cons ((actual, expected), rest) ->
      if actual <> expected then
        failwith (Printf.sprintf "nested positivity case %d: expected %b, got %b"
          index expected actual);
      check (index + 1) rest
let () = check 0 TemplateNestedPositivityTests.nt_extracted_examples
let () = check 0 TemplateNestedPositivityAPITests.nt_certified_api_examples
let () = check 0 TemplateNestedPositivityCandidateTests.nt_candidate_examples
let () = check 0 TemplateNestedPositivityCandidateTests.nt_candidate_search_examples

let () =
  if not TemplateNestedPositivityNativeTests.nt_native_extracted_result then
    failwith "actual PCUIC typing block rejected";
  print_endline "PASS actual PCUIC typing block (all 14 constructors)"

(* The public environment API erases both resource and definedness proofs.
   These are native regression runs, not a proof of universal termination. *)
let check_environment label expected env =
  let actual = match TemplateNestedKernelEnvironmentTests.nested_env_run env with
    | Some _ -> true | None -> false in
  if actual <> expected then
    failwith (Printf.sprintf "%s: expected %b, got %b" label expected actual);
  Printf.printf "PASS %s\n" label
let () =
  let open TemplateNestedKernelEnvironmentTests in
  check_environment "nested environment: container field" true nested_env_positive;
  check_environment "nested environment: repeated container" true nested_env_repeated;
  check_environment "nested environment: negative field rejected" false nested_env_negative;
  check_environment "nested environment: ill-typed field rejected" false nested_env_bad_type;
  check_environment "nested environment: mutual nested recursion" true nested_env_mutual

(* The exhaustive worker is tested on the same retained fixtures and native
   constructor syntax. Its explicit definedness argument erases in this run. *)
let rec check_exhaustive index = function
  | Datatypes.Rocq_nil -> Printf.printf "PASS %d exhaustive positivity fixtures\n" index
  | Datatypes.Rocq_cons ((input, expected), rest) ->
      let actual = TemplateNestedPositivityExhaustiveTests.ne_run input in
      if actual <> expected then failwith (Printf.sprintf "exhaustive fixture %d" index);
      check_exhaustive (index + 1) rest
let rec check_exhaustive_native index = function
  | Datatypes.Rocq_nil -> Printf.printf "PASS %d exhaustive actual typing constructors\n" index
  | Datatypes.Rocq_cons (input, rest) ->
      if not (TemplateNestedPositivityExhaustiveTests.ne_run input) then
        failwith (Printf.sprintf "exhaustive typing constructor %d" index);
      check_exhaustive_native (index + 1) rest
let () =
  check 0 TemplateNestedPositivityExhaustiveTests.ne_certified_examples;
  check_exhaustive 0 TemplateNestedPositivityExhaustiveTests.ne_cases;
  check_exhaustive_native 0 TemplateNestedPositivityExhaustiveTests.ne_native_cases

(* The typed replacement uses the same opening guards, but comparison-aware
   abstraction and fallback. The certified environment API above now uses
   this same implementation and comparison-based specification. *)
let rec check_typed_exhaustive index = function
  | Datatypes.Rocq_nil -> Printf.printf "PASS %d typed exhaustive fixtures\n" index
  | Datatypes.Rocq_cons ((input, expected), rest) ->
      let actual = TemplateNestedPositivityTypedExhaustiveTests.nte_run input in
      if actual <> expected then
        failwith (Printf.sprintf "typed exhaustive fixture %d: expected %b, got %b" index expected actual);
      check_typed_exhaustive (index + 1) rest
let rec check_typed_native index = function
  | Datatypes.Rocq_nil -> Printf.printf "PASS %d typed exhaustive actual typing constructors\n" index
  | Datatypes.Rocq_cons (input, rest) ->
      if not (TemplateNestedPositivityTypedExhaustiveTests.nte_run input) then
        failwith (Printf.sprintf "typed exhaustive typing constructor %d" index);
      check_typed_native (index + 1) rest
let () =
  check_typed_native 0 TemplateNestedPositivityExhaustiveTests.ne_native_cases;
  check_typed_exhaustive 0 TemplateNestedPositivityTypedExhaustiveTests.nte_cases

let rec check_typed_blocks index = function
  | Datatypes.Rocq_nil -> Printf.printf "PASS %d typed exhaustive block fixtures\n" index
  | Datatypes.Rocq_cons ((env, expected), rest) ->
      let actual = TemplateNestedPositivityTypedExhaustiveTests.nte_block_run env in
      if actual <> expected then
        failwith (Printf.sprintf "typed exhaustive block %d: expected %b, got %b" index expected actual);
      check_typed_blocks (index + 1) rest
let () = check_typed_blocks 0 TemplateNestedPositivityTypedExhaustiveTests.nte_block_cases

let () =
  let open TemplateNestedKernelEnvironmentTests in
  match nested_env_sprop_run nested_env_sprop_uniform with
  | Some _ -> print_endline "PASS nested environment: distinct SProp proof parameters"
  | None -> failwith "nested environment rejected proof-irrelevant uniform parameters"
