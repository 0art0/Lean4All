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
