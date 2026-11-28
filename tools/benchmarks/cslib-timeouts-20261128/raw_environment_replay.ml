(* Exact-mask raw import replay. This cache contains translated syntax only,
   produced by ordinary CImport/CEnsure; no canonical dependency views or
   judgments are loaded. The public Driver.accepts checks every declaration. *)
let () =
 if Array.length Sys.argv <> 3 || Sys.argv.(1) <> "--raw-env" then exit 3;
 let channel=open_in_bin Sys.argv.(2) in
 let env:Ast.Env.global_env=Marshal.from_channel channel in close_in channel;
 Printf.eprintf "RAW_ENV declarations=%d; original bodies; no skipped dependencies\n%!"
  (Stdlib.List.length env.Ast.Env.declarations);
 let checked=Driver.accepts Driver.executable_template_guard true env in
 if checked.Partial.value(Obj.repr()) then print_endline "ACCEPT"
 else (print_endline "REJECT";exit 1)
