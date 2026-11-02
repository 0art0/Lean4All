(* Run nested kernel checks on one imported environment; import time is excluded.
   Uses the same existing guard implementation as the command-line importer. *)
module MC = Metalean_checker
exception Import_error of string
let () =
  let repetitions = ref 5 and path = ref None in
  Arg.parse ["--repeat", Arg.Set_int repetitions, "Complete checks per input"]
    (fun p -> path := Some p) "benchmark [--repeat N] export.ndjson";
  if !repetitions < 1 then invalid_arg "repeat must be positive";
  let path = match !path with Some p -> p | None -> invalid_arg "missing export" in
  try
    let start = Unix.gettimeofday () in
    let input = open_in_bin path in
    let contents = Fun.protect ~finally:(fun () -> close_in input)
      (fun () -> really_input_string input (in_channel_length input)) in
    let env = match (MC.ImportUnified.import_env (Shell.to_bytestring contents)).MC.Partial.value (Obj.repr ()) with
      | MC.LeanTranslate.ImportOk env -> env
      | MC.LeanTranslate.ImportParseError -> raise (Import_error "parse error")
      | MC.LeanTranslate.ImportDeclined reason -> raise (Import_error ("declined: " ^ Shell.of_bytestring reason))
      | MC.LeanTranslate.ImportRejected reason -> raise (Import_error ("rejected: " ^ Shell.of_bytestring reason)) in
    let imported = Unix.gettimeofday () -. start in
    let check () = (MC.TemplateNestedKernelEnvironment.run_template_nested_kernel_environment
      MC.Driver.executable_template_guard true env).MC.Partial.value (Obj.repr ()) <> None in
    let times = ref [] and cpu_times = ref [] and allocations = ref [] and verdict = ref None in
    for _ = 1 to !repetitions do
      Gc.full_major ();
      let before = Gc.allocated_bytes () in
      let start = Unix.gettimeofday () in
      let cpu_start = Sys.time () in
      let answer = check () in
      cpu_times := (Sys.time () -. cpu_start) :: !cpu_times;
      times := (Unix.gettimeofday () -. start) :: !times;
      allocations := (Gc.allocated_bytes () -. before) :: !allocations;
      (match !verdict with Some previous when answer <> previous -> failwith "unstable verdict" | _ -> ());
      verdict := Some answer
    done;
    let json = `Assoc ["input", `String path;
      "declarations", `Int (List.length env.MC.Ast.Env.declarations);
      "import_seconds", `Float imported;
      "accepted", `Bool (!verdict = Some true);
      "cpu_seconds", `List (List.map (fun x -> `Float x) (List.rev !cpu_times));
      "check_seconds", `List (List.map (fun x -> `Float x) (List.rev !times));
      "allocated_bytes", `List (List.map (fun x -> `Float x) (List.rev !allocations))] in
    print_endline (Yojson.Safe.to_string json)
  with
  | Import_error s ->
      print_endline (Yojson.Safe.to_string (`Assoc ["input", `String path; "import_error", `String s])); exit 2
