(* Run complete checks on one imported environment; import time is excluded.
   Uses the same existing guard implementation as the command-line importer. *)
module MC = Metalean_checker
let () =
  let repetitions = ref 5 and path = ref None in
  Arg.parse ["--repeat", Arg.Set_int repetitions, "Complete checks per input"]
    (fun p -> path := Some p) "benchmark [--repeat N] export.ndjson";
  if !repetitions < 1 then invalid_arg "repeat must be positive";
  let path = match !path with Some p -> p | None -> invalid_arg "missing export" in
  try
    let start = Unix.gettimeofday () in
    let env = Direct_template.import (Lean_export.read path) in
    let imported = Unix.gettimeofday () -. start in
    let check () = MC.TemplateDirectKernelEnvironment.check_template_kernel_environment
      MC.PCUICGuard.Build_GuardChecker MC.Extract.unchecked_template_guard true env <> None in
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
  | Lean_export.Rejected s | Lean_export.Error s ->
      print_endline (Yojson.Safe.to_string (`Assoc ["input", `String path; "import_error", `String s])); exit 2
