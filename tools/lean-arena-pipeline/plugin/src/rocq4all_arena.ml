(* Run the extracted Rocq4All checker on the declarations of the current
   library, as quoted by [Ast_quoter]. *)

open Names
module MC = Rocq4all_checker

(* Every constant and inductive block declared in the current library, as
   kernel terms at abstract universe levels and concrete sort qualities. Quoting only walks syntax, so
   applying [Prop] to all of them is enough to make the recursive quoter
   collect the whole environment they depend on, in dependency order. *)
let roots_in env in_library =
  let instances = Sort_specialization.root_instances in
  let consts =
    Environ.fold_constants (fun c cb acc ->
        if in_library (Constant.modpath c)
        then List.fold_left (fun acc u -> Constr.mkConstU (c, u) :: acc) acc (instances cb.Declarations.const_universes)
        else acc) env [] in
  let inds =
    Environ.fold_inductives (fun mi mib acc ->
        if in_library (MutInd.modpath mi)
        then List.fold_left (fun acc u -> Constr.mkIndU ((mi, 0), u) :: acc) acc (instances mib.Declarations.mind_universes)
        else acc) env [] in
  consts @ inds

let library_roots env =
  let here = Lib.current_mp () in
  roots_in env (fun mp -> ModPath.equal mp here)

type outcome = Accepted | Rejected

(* [ROCQ4ALL_PROFILE=<file>]: a SIGPROF sampler over OCaml call stacks while
   the checker runs; writes inclusive and self sample counts per function. *)
module Profile = struct
  let incl : (string, int) Hashtbl.t = Hashtbl.create 1000
  let self : (string, int) Hashtbl.t = Hashtbl.create 1000
  let edges : (string, int) Hashtbl.t = Hashtbl.create 1000
  let total = ref 0
  let name_of slot =
    match Printexc.Slot.name slot with
    | Some n -> n
    | None -> (match Printexc.Slot.location slot with
        | Some l -> Printf.sprintf "%s:%d" l.Printexc.filename l.Printexc.line_number
        | None -> "?")
  let bump t k = Hashtbl.replace t k (1 + try Hashtbl.find t k with Not_found -> 0)
  let handler _ =
    incr total;
    match Printexc.backtrace_slots (Printexc.get_callstack 1000) with
    | None -> ()
    | Some slots ->
      let names = Array.map name_of slots in
      let st = ref 0 in
      while !st < Array.length names &&
            (let n = names.(!st) in String.length n >= 15 && String.sub n 0 15 = "Rocq4all_arena.") do incr st done;
      let st = !st in
      if st < Array.length names then bump self names.(st);
      let seen = Hashtbl.create 64 in
      for i = st to Array.length names - 1 do
        let n = names.(i) in
        if not (Hashtbl.mem seen n) then (Hashtbl.add seen n (); bump incl n);
        if i + 1 < Array.length names && i < st + 4 then bump edges (names.(i+1) ^ " -> " ^ n)
      done
  let run file f =
    Sys.set_signal Sys.sigprof (Sys.Signal_handle handler);
    ignore (Unix.setitimer Unix.ITIMER_PROF { Unix.it_interval = 0.01; it_value = 0.01 });
    let r = f () in
    ignore (Unix.setitimer Unix.ITIMER_PROF { Unix.it_interval = 0.; it_value = 0. });
    let oc = open_out file in
    let pr title t =
      Printf.fprintf oc "== %s (total %d)\n" title !total;
      let l = Hashtbl.fold (fun k v acc -> (v, k) :: acc) t [] |> List.sort compare |> List.rev in
      List.iteri (fun i (v, k) -> if i < 200 then
        Printf.fprintf oc "%6d %5.1f%% %s\n" v (100. *. float v /. float !total) k) l in
    pr "inclusive" incl; pr "self" self; pr "edges" edges; close_out oc; r
end

let rec ocaml_of_bytestring buf = function
  | MC.Bytestring.String.EmptyString -> Buffer.contents buf
  | MC.Bytestring.String.String (b, rest) ->
    Buffer.add_char buf (Char.chr (Obj.magic b : int)); ocaml_of_bytestring buf rest

let kername_to_string (_, id) = ocaml_of_bytestring (Buffer.create 16) id

let quote_roots ~bypass ~original_definitions ?opaque_proof env roots =
  let sigma = Evd.from_env env in
  let trm = Constr.mkApp (Constr.mkProp, Array.of_list roots) in
  fst (Ast_quoter.AstQuoter.quote_term_rec ~bypass ~original_definitions ?opaque_proof
    ~opaque_access:Library.indirect_accessor ~with_universes:true
    ~with_restriction:true env sigma trm)

let dump_environment file genv =
  Out_channel.with_open_bin file (fun oc ->
    output_string oc
      (ocaml_of_bytestring (Buffer.create 65536) (MC.ExportJsonEnv.print_env genv)))

(* Replay checks the types of opaque declarations, without forcing their
   proofs. The roots include transparent definitions under nested modules
   and inductive blocks as well as opaque statements. *)
let replay_roots ?definition library env =
  let parent = ModPath.MPfile (Libnames.dirpath_of_string library) in
  match definition with
  | None -> roots_in env (ModPath.subpath parent)
  | Some name ->
      let reference =
        try Nametab.locate (Libnames.qualid_of_string name) with Not_found ->
          CErrors.user_err Pp.(str "Rocq4All: unknown declaration " ++ str name)
      in
      let mp, univs, mk_root =
        match reference with
        | GlobRef.ConstRef c ->
            let decl = Environ.lookup_constant c env in
            Constant.modpath c, decl.Declarations.const_universes,
            (fun u -> Constr.mkConstU (c, u))
        | GlobRef.IndRef ((mi, _) as ind) ->
            let decl = Environ.lookup_mind mi env in
            MutInd.modpath mi, decl.Declarations.mind_universes,
            (fun u -> Constr.mkIndU (ind, u))
        | _ -> CErrors.user_err Pp.(str "Rocq4All: expected a constant or inductive")
      in
      if not (ModPath.subpath parent mp) then
        CErrors.user_err Pp.(str "Rocq4All: declaration is outside the selected library");
      List.map mk_root (Sort_specialization.root_instances univs)

let list_definitions library file =
  let roots = replay_roots library (Global.env ()) in
  Out_channel.with_open_text file (fun out ->
      List.iter (fun root ->
          let name, instance = match Constr.kind root with
            | Constr.Const (c, u) -> Constant.to_string c, u
            | Constr.Ind ((mi, _), u) -> MutInd.to_string mi, u
            | _ -> assert false
          in
          let qualities = Sort_specialization.qualities instance in
          let codes = String.concat "" (Array.to_list (Array.map Sort_specialization.code qualities)) in
          Printf.fprintf out "%s\t%s\n" name codes) roots)

let quote_definitions ?definition ?root_index ?(include_proof=false) library file =
  let env = Global.env () in
  let roots = replay_roots ?definition library env in
  let roots = match root_index with
    | None -> roots
    | Some i ->
        match List.nth_opt roots i with
        | Some root -> [root]
        | None -> CErrors.user_err Pp.(str "Rocq4All: replay root index out of range")
  in
  let opaque_proof =
    if include_proof then
      match roots with
      | root :: _ ->
        (match Constr.kind root with
         | Constr.Const (c, _) ->
           (match (Environ.lookup_constant c env).Declarations.const_body with
            | Declarations.OpaqueDef _ -> Some (Constant.canonical c)
            | _ -> CErrors.user_err Pp.(str "Rocq4All: the selected declaration has no opaque proof"))
         | _ -> CErrors.user_err Pp.(str "Rocq4All: expected an opaque constant"))
      | [] -> CErrors.user_err Pp.(str "Rocq4All: no specialization of the selected proof")
    else None
  in
  let genv =
    try quote_roots ~bypass:false ~original_definitions:true ?opaque_proof env roots
    with CErrors.UserError msg ->
      CErrors.user_err Pp.(str "Rocq4All: declined: " ++ msg)
  in
  dump_environment file genv;
  Feedback.msg_notice Pp.(str "Rocq4All: replay roots: " ++ int (List.length roots))

(* On a rejection, find the first declaration whose addition makes the
   environment fail: the declarations are listed newest first, so the
   environment of the [k] oldest ones is the list without its [n - k] first. *)
let bisect check genv =
  let decls = genv.MC.Ast.Env.declarations in
  let n = List.length decls in
  let rec drop k l = if k <= 0 then l else match l with [] -> [] | _ :: l -> drop (k - 1) l in
  let checks k = check { genv with MC.Ast.Env.declarations = drop (n - k) decls } in
  (* invariant: the [lo] oldest pass, the [hi] oldest fail *)
  let rec search lo hi =
    if hi - lo <= 1 then hi else
      let mid = (lo + hi) / 2 in
      if checks mid then search mid hi else search lo mid in
  let k = search 0 n in
  let (kn, _) = List.nth decls (n - k) in
  Feedback.msg_notice Pp.(str "Rocq4All: the first failing declaration is #" ++ int k ++
                          str " of " ++ int n ++ str ": " ++ str (kername_to_string kn))

(* Run the partial nested checker. The erased proof-position dummy only
   forces extraction; a nonterminating run produces no verdict. "direct" is
   retained as a compatibility alias for this recovery-free checker. *)
let environment_checker () =
  let sprop = match Sys.getenv_opt "ROCQ4ALL_SORT_MODE" with
    | None | Some "sprop" -> true
    | Some "rocq" -> false
    | Some mode -> CErrors.user_err Pp.(str "Rocq4All: unknown ROCQ4ALL_SORT_MODE " ++ str mode)
  in
  match Sys.getenv_opt "ROCQ4ALL_CHECKER" with
  | None | Some "nested" | Some "direct" ->
    fun genv ->
      let run = MC.TemplateNestedKernel.run_template_nested_kernel_environment
          MC.TemplateDirectUnguardedGuard.direct_unguarded_template_guard sprop genv in
      run.MC.Partial.value (Obj.repr ()) <> None
  | Some c -> CErrors.user_err Pp.(str "Rocq4All: unknown ROCQ4ALL_CHECKER " ++ str c)

let check_roots env roots =
  let t0 = Unix.gettimeofday () in
  if Sys.getenv_opt "ROCQ4ALL_TRACE" <> None then
    Printf.eprintf "Rocq4All: %d roots, quoting\n%!" (List.length roots);
  let genv = quote_roots ~bypass:true ~original_definitions:false env roots in
  let t1 = Unix.gettimeofday () in
  (* [ROCQ4ALL_DUMP=<file>] writes the quoted environment as JSON lines *)
  (match Sys.getenv_opt "ROCQ4ALL_DUMP" with
   | Some file -> dump_environment file genv
   | None -> ());
  let check = environment_checker () in
  if Sys.getenv_opt "ROCQ4ALL_TRACE" <> None then
    Printf.eprintf "Rocq4All: quoted in %.3fs, checking\n%!" (t1 -. t0);
  let result = match Sys.getenv_opt "ROCQ4ALL_PROFILE" with
    | Some file -> Profile.run file (fun () -> check genv)
    | None -> check genv in
  let t2 = Unix.gettimeofday () in
  let decls = List.length genv.MC.Ast.Env.declarations in
  Feedback.msg_notice Pp.(str "Rocq4All: " ++ int (List.length roots) ++ str " roots, " ++
                          int decls ++ str " declarations quoted in " ++
                          real (t1 -. t0) ++ str "s, checked in " ++ real (t2 -. t1) ++ str "s.");
  (match result with
   | false when Sys.getenv_opt "ROCQ4ALL_BISECT" <> None -> bisect check genv
   | _ -> ());
  if result then Accepted else Rejected

(* The three verdicts are reported by distinct messages, which the arena's
   run script maps to its exit codes: an environment the quoter cannot
   represent (for instance unresolved sort qualities) is declined, not
   rejected. *)
let check_library () =
  let env = Global.env () in
  let roots = library_roots env in
  let outcome =
    try check_roots env roots
    with CErrors.UserError msg ->
      CErrors.user_err Pp.(str "Rocq4All: declined: " ++ msg) in
  match outcome with
  | Accepted -> Feedback.msg_notice Pp.(str "Rocq4All: accepted.")
  | Rejected -> CErrors.user_err Pp.(str "Rocq4All: rejected.")
