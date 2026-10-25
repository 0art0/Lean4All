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
