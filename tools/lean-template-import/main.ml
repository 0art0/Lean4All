module MC = Metalean_checker
let () =
  let fuel=ref 1000000 and bisect=ref false and path=ref None in
  Arg.parse ["--fuel",Arg.Set_int fuel,"Elaboration depth (default 1000000)";
             "--bisect",Arg.Set bisect,"Locate the first rejected declaration"]
    (fun p->match !path with None->path:=Some p | Some _->raise(Arg.Bad "one input expected"))
    "lean-template-import [--fuel N] [--bisect] export.ndjson";
  let path=match !path with Some p->p | None->Arg.usage [] "expected an NDJSON export";exit 2 in
  if !fuel<1 then (prerr_endline "fuel must be positive";exit 2);
  try
    let start=Unix.gettimeofday() in
    let source=Lean_export.read path in
    let env=Direct_template.import source in
    let imported=Unix.gettimeofday() in
    let bounded=match Sys.getenv_opt "METALEAN_CHECKER" with
      | None | Some "direct" -> false
      | Some "bounded" when Bounded.available -> true
      | Some "bounded" -> raise (Lean_export.Error "built without the bounded checker (ROCQ4ALL_BOUNDED=1)")
      | Some c -> raise (Lean_export.Error ("unknown METALEAN_CHECKER "^c)) in
    let check env=
      if bounded then Bounded.check !fuel env
      else MC.TemplateDirectKernelEnvironment.check_template_kernel_environment
        MC.PCUICCumulativitySpec.Build_GuardChecker MC.Extract.unchecked_template_guard true env<>None in
    let result=check env in
    Printf.printf "Direct Template: %d declarations imported in %.3fs, checked in %.3fs\n%!"
      (List.length env.MC.Ast.Env.declarations) (imported-.start) (Unix.gettimeofday()-.imported);
    if bounded then print_endline (Bounded.report());
    if result then (print_endline "verdict: accepted by Rocq4All (direct Template import)";exit 0)
    else begin
      if !bisect then begin
        let ds=env.MC.Ast.Env.declarations in let n=List.length ds in
        let rec search lo hi = if hi-lo<=1 then hi else let mid=(lo+hi)/2 in
          if check{env with MC.Ast.Env.declarations=Template_util.drop(n-mid)ds}
          then search mid hi else search lo mid in
        let k=search 0 n in
        let name,raw=List.nth ds(n-k) in
        Printf.eprintf "First failing declaration #%d: %s\n%!" k (Template_util.unstring(snd name));
        let prefix={env with MC.Ast.Env.declarations=Template_util.drop(n-k+1)ds} in
        if bounded then Bounded.diagnose !fuel env name raw prefix
      end;
      prerr_endline (if bounded then "verdict: rejected by Rocq4All (or elaboration fuel exhausted)"
        else "verdict: rejected by Rocq4All");exit 1
    end
  with
  | Lean_export.Rejected s -> Printf.eprintf "verdict: rejected: %s\n%!" s;exit 1
  | Lean_export.Error s -> Printf.eprintf "verdict: declined: %s\n%!" s;exit 2
  | Sys_error s -> Printf.eprintf "verdict: declined: %s\n%!" s;exit 2
  | Stack_overflow -> prerr_endline "verdict: declined: recursion stack exhausted";exit 2
  | (Failure _ | Invalid_argument _ | Not_found) as e ->
    Printf.eprintf "verdict: declined: malformed or unsupported input (%s)\n%!" (Printexc.to_string e);exit 2
