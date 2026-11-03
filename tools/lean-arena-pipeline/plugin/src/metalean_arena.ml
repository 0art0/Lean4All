(* Run the extracted MetaLean checker on the declarations of the current
   library, as quoted by [Ast_quoter]. *)

open Names
module MC = Metalean_checker

(* Every constant and inductive block declared in the current library, as
   kernel terms at abstract universe levels and concrete sort qualities. Quoting only walks syntax, so
   applying [Prop] to all of them is enough to make the recursive quoter
   collect the whole environment they depend on, in dependency order. *)
let library_roots env =
  let here = Lib.current_mp () in
  let in_library mp = ModPath.equal mp here in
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

type outcome = Accepted | Rejected

let rec ocaml_of_bytestring buf = function
  | MC.Bytestring.String.EmptyString -> Buffer.contents buf
  | MC.Bytestring.String.String (b, rest) ->
    Buffer.add_char buf (Char.chr (Obj.magic b : int)); ocaml_of_bytestring buf rest

let kername_to_string (_, id) = ocaml_of_bytestring (Buffer.create 16) id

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
  Feedback.msg_notice Pp.(str "MetaLean: the first failing declaration is #" ++ int k ++
                          str " of " ++ int n ++ str ": " ++ str (kername_to_string kn))

(* Run the partial nested checker. The erased proof-position dummy only
   forces extraction; a nonterminating run produces no verdict. "direct" is
   retained as a compatibility alias for this recovery-free checker. *)
let environment_checker () =
  let sprop = match Sys.getenv_opt "METALEAN_SORT_MODE" with
    | None | Some "sprop" -> true
    | Some "rocq" -> false
    | Some mode -> CErrors.user_err Pp.(str "MetaLean: unknown METALEAN_SORT_MODE " ++ str mode)
  in
  match Sys.getenv_opt "METALEAN_CHECKER" with
  | None | Some "nested" | Some "direct" ->
    fun genv ->
      let run = MC.TemplateNestedKernelEnvironment.run_template_nested_kernel_environment
          MC.TemplateDirectUnguardedGuard.direct_unguarded_template_guard sprop genv in
      run.MC.Partial.value (Obj.repr ()) <> None
  | Some c -> CErrors.user_err Pp.(str "MetaLean: unknown METALEAN_CHECKER " ++ str c)

let check_roots env roots =
  let sigma = Evd.from_env env in
  let trm = Constr.mkApp (Constr.mkProp, Array.of_list roots) in
  let t0 = Unix.gettimeofday () in
  if Sys.getenv_opt "METALEAN_TRACE" <> None then
    Printf.eprintf "MetaLean: %d roots, quoting\n%!" (List.length roots);
  let (genv, _) =
    Ast_quoter.AstQuoter.quote_term_rec ~bypass:true ~opaque_access:Library.indirect_accessor
      ~with_universes:true ~with_restriction:true env sigma trm in
  let t1 = Unix.gettimeofday () in
  (* [METALEAN_DUMP=<file>] writes the quoted environment as JSON lines *)
  (match Sys.getenv_opt "METALEAN_DUMP" with
   | Some file ->
     let oc = open_out file in
     output_string oc (ocaml_of_bytestring (Buffer.create 65536) (MC.ExportJsonEnv.print_env genv));
     close_out oc
   | None -> ());
  let check = environment_checker () in
  if Sys.getenv_opt "METALEAN_TRACE" <> None then
    Printf.eprintf "MetaLean: quoted in %.3fs, checking\n%!" (t1 -. t0);
  let result = check genv in
  let t2 = Unix.gettimeofday () in
  let decls = List.length genv.MC.Ast.Env.declarations in
  Feedback.msg_notice Pp.(str "MetaLean: " ++ int (List.length roots) ++ str " roots, " ++
                          int decls ++ str " declarations quoted in " ++
                          real (t1 -. t0) ++ str "s, checked in " ++ real (t2 -. t1) ++ str "s.");
  (match result with
   | false when Sys.getenv_opt "METALEAN_BISECT" <> None -> bisect check genv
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
      CErrors.user_err Pp.(str "MetaLean: declined: " ++ msg) in
  match outcome with
  | Accepted -> Feedback.msg_notice Pp.(str "MetaLean: accepted.")
  | Rejected -> CErrors.user_err Pp.(str "MetaLean: rejected.")
