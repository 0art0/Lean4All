(* Run the extracted MetaLean checker on the declarations of the current
   library, as quoted by [Ast_quoter]. *)

open Names
module MC = Metalean_checker

let fuel = ref 1000

let rec nat_of_int acc i = if i <= 0 then acc else nat_of_int (MC.Datatypes.S acc) (i - 1)

(* Every constant and inductive block declared in the current library, as
   kernel terms at their own abstract instance. Quoting only walks syntax, so
   applying [Prop] to all of them is enough to make the recursive quoter
   collect the whole environment they depend on, in dependency order. *)
let library_roots env =
  let here = Lib.current_mp () in
  let in_library mp = ModPath.equal mp here in
  let instance univs = UVars.make_abstract_instance (Declareops.universes_context univs) in
  let consts =
    Environ.fold_constants (fun c cb acc ->
        if in_library (Constant.modpath c)
        then Constr.mkConstU (c, instance cb.Declarations.const_universes) :: acc
        else acc) env [] in
  let inds =
    Environ.fold_inductives (fun mi mib acc ->
        if in_library (MutInd.modpath mi)
        then Constr.mkIndU ((mi, 0), instance mib.Declarations.mind_universes) :: acc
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

(* The recovery-free direct checker by default; METALEAN_CHECKER=bounded selects
   the fuel-bounded elaborating checker the conversion hook instruments. *)
let environment_checker () =
  match Sys.getenv_opt "METALEAN_CHECKER" with
  | None | Some "direct" ->
    fun genv -> MC.TemplateDirectKernelEnvironment.check_template_kernel_environment
        MC.PCUICCumulativitySpec.Build_GuardChecker MC.Extract.unchecked_template_guard true genv <> None
  | Some "bounded" ->
    let res = { MC.TemplateEnvCheck.res_guard = MC.PCUICUncheckedGuard.unchecked_guard_checker
                  MC.PCUICCumulativitySpec.Build_GuardChecker;
                MC.TemplateEnvCheck.res_fuel = nat_of_int MC.Datatypes.O !fuel } in
    fun genv -> MC.TemplateIndCheck.check_template_environment_bounded
        MC.Config.sprop_checker_flags MC.PCUICCumulativitySpec.Build_GuardChecker res genv <> None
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
  let check = environment_checker () in
  if Sys.getenv_opt "METALEAN_CONVERSION_LOG" <> None || Sys.getenv_opt "METALEAN_TRACE" <> None then
    Printf.eprintf "MetaLean: quoted in %.3fs, checking\n%!" (t1 -. t0);
  MC.Conversion_hook.reset ();
  let result = check genv in
  let t2 = Unix.gettimeofday () in
  let decls = List.length genv.MC.Ast.Env.declarations in
  Feedback.msg_notice Pp.(str "MetaLean: " ++ int (List.length roots) ++ str " roots, " ++
                          int decls ++ str " declarations quoted in " ++
                          real (t1 -. t0) ++ str "s, checked in " ++ real (t2 -. t1) ++ str "s.");
  Feedback.msg_notice (Pp.str (MC.Conversion_hook.report ()));
  (match result with
   | false when Sys.getenv_opt "METALEAN_BISECT" <> None -> bisect check genv
   | _ -> ());
  if result then Accepted else Rejected

(* The three verdicts are reported by distinct messages, which the arena's
   run script maps to its exit codes: an environment the quoter cannot
   represent (for instance sort polymorphic universes) is declined, not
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
  | Rejected -> CErrors.user_err Pp.(str "MetaLean: rejected" ++
      (if Sys.getenv_opt "METALEAN_CHECKER" = Some "bounded"
       then str " (or out of fuel " ++ int !fuel ++ str ")." else str "."))
