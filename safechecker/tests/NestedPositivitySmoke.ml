(* Execute the typed worker after proof erasure; the domain witnesses certify
   that these inputs terminate, but do not replace their computed answers. *)
let () = NestedKernelEnvironmentSmoke.run ()

(* Every actual quoted PCUIC typing constructor must be accepted. This is an
   extracted run; the Rocq-level evidence that typing satisfies the comparison
   specification is in the PCUICNativeTyping*PositivityTests witness files. *)
let rec check_typed_native index = function
  | Datatypes.Rocq_nil ->
      if index <> 19 then
        failwith (Printf.sprintf "expected 19 PCUIC typing constructors, found %d" index);
      Printf.printf "PASS actual PCUIC typing block (all %d constructors)\n%!" index
  | Datatypes.Rocq_cons (input, rest) ->
      let t0 = Sys.time () in
      if not (TemplateNestedKernelTests.nte_native_run input) then
        failwith (Printf.sprintf "PCUIC typing constructor %d rejected" index);
      Printf.printf "PASS typing constructor %d (%.1fs)\n%!" index (Sys.time () -. t0);
      check_typed_native (index + 1) rest

let rec check_typed_exhaustive index = function
  | Datatypes.Rocq_nil -> Printf.printf "PASS %d typed exhaustive fixtures\n" index
  | Datatypes.Rocq_cons ((input, expected), rest) ->
      let actual = TemplateNestedKernelTests.nte_run input in
      if actual <> expected then
        failwith (Printf.sprintf "typed exhaustive fixture %d: expected %b, got %b" index expected actual);
      check_typed_exhaustive (index + 1) rest

let rec check_typed_blocks index = function
  | Datatypes.Rocq_nil -> Printf.printf "PASS %d typed exhaustive block fixtures\n" index
  | Datatypes.Rocq_cons ((env, expected), rest) ->
      let actual = TemplateNestedKernelTests.nte_block_run env in
      if actual <> expected then
        failwith (Printf.sprintf "typed exhaustive block %d: expected %b, got %b" index expected actual);
      check_typed_blocks (index + 1) rest

let () =
  check_typed_exhaustive 0 TemplateNestedKernelTests.nte_cases;
  (* Former untyped-search counterexample: both requests are now rejected. *)
  check_typed_exhaustive 0 TemplateNestedNonuniformCounterexample.nnc_cases;
  check_typed_blocks 0 TemplateNestedKernelTests.nte_block_cases;
  if Array.length Sys.argv < 2 || Sys.argv.(1) <> "--skip-native" then
    check_typed_native 0 TemplateNestedKernelTests.nte_native_cases
