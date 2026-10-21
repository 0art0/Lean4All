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
    let res={MC.TemplateEnvCheck.res_guard=MC.PCUICUncheckedGuard.unchecked_guard_checker;
      res_fuel=Template_util.nat !fuel} in
    let bounded=match Sys.getenv_opt "METALEAN_CHECKER" with
      | None | Some "direct" -> false | Some "bounded" -> true
      | Some c -> raise (Lean_export.Error ("unknown METALEAN_CHECKER "^c)) in
    let check env=
      if bounded then MC.TemplateIndCheck.check_template_environment_bounded
        MC.Config.sprop_checker_flags res env<>None
      else MC.TemplateDirectKernelEnvironment.check_template_kernel_environment
        true MC.Extract.unchecked_direct_guard env<>None in
    let result=check env in
    Printf.printf "Direct Template: %d declarations imported in %.3fs, checked in %.3fs\n%s\n%!"
      (List.length env.MC.Ast.Env.declarations) (imported-.start) (Unix.gettimeofday()-.imported)
      (MC.Conversion_hook.report());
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
        if bounded then
        (match MC.TemplateIndCheck.check_template_environment_bounded MC.Config.sprop_checker_flags res prefix with
         | Some(MC.Specif.Rocq_existT(g,_)) ->
           let u=MC.TemplateEnvWalk.raw_universes_decl raw in
           Printf.eprintf "Universe declaration valid: %b\n%!"
             (MC.TemplateEnvUniverses.on_udecl_dec env.MC.Ast.Env.universes u);
           (match raw with MC.Ast.Env.InductiveDecl m ->
             let sigma=g,u in
             (match MC.TemplateIndCheck.check_arities MC.Config.sprop_checker_flags sigma
                (res.MC.TemplateEnvCheck.res_guard sigma) res.res_fuel name m with
              | None -> prerr_endline "Inductive arity reconstruction failed"
              | Some a ->
                Printf.eprintf "Arity reconstructed; constructors/positivity/elimination: %b\n%!"
                  (MC.TemplateIndCheck.check_block_second MC.Config.sprop_checker_flags res sigma name m
                    a.MC.TemplateIndCheck.ar_params a.ar_body a.ar_shape<>None))
            | _->())
         | None->())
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
