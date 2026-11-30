module LN = TemplateLNConstantCheck.TemplateLNConstantCheck

let force computation =
  Whnf_memo.with_scope (fun () ->
    Syntax_sharing.with_scope (fun () -> computation.Partial.value (Obj.repr ())))

let elapsed operation =
  let before = Unix.gettimeofday () in
  let result = operation () in
  result, Unix.gettimeofday () -. before

let verdict = function Some _ -> "accepted" | None -> "declined"

let complete =
  match Sys.getenv_opt "ROCQ4ALL_LN_PILOT_COMPLETE" with
  | None | Some "0" -> false
  | Some "1" -> true
  | Some _ -> invalid_arg "ROCQ4ALL_LN_PILOT_COMPLETE must be 0 or 1"

let use_cache =
  match Sys.getenv_opt "ROCQ4ALL_LN_PILOT_CACHE" with
  | None | Some "0" -> false
  | Some "1" -> true
  | Some _ -> invalid_arg "ROCQ4ALL_LN_PILOT_CACHE must be 0 or 1"

let fuel =
  let budget =
    match Sys.getenv_opt "ROCQ4ALL_LN_PILOT_FUEL" with
    | None -> 8
    | Some value ->
        match int_of_string_opt value with
        | Some budget when 0 <= budget && budget <= 1024 -> budget
        | _ -> invalid_arg "ROCQ4ALL_LN_PILOT_FUEL must be an integer from 0 to 1024"
  in
  let rec of_int acc n =
    if n = 0 then acc else of_int (Datatypes.S acc) (n - 1)
  in
  of_int Datatypes.O budget

(* Compare a declaration at a time so printing cannot retain two complete
   re-exports. Exact native structural equality avoids printing common data.
   Use the exporter when equivalent data have different representations. *)
let same_environment left right =
  let header env = { env with Ast.Env.declarations = [] } in
  let same_export a b =
    Stdlib.compare a b = 0
    || Byte_string.eqb (ExportJsonEnv.print_env a) (ExportJsonEnv.print_env b)
  in
  let left_header = header left and right_header = header right in
  let rec compare_declarations lhs rhs =
    match lhs, rhs with
    | [], [] -> true
    | a :: rest, b :: tail ->
        (Stdlib.compare a b = 0
         || same_export
              { left_header with Ast.Env.declarations = [a] }
              { right_header with Ast.Env.declarations = [b] })
        && compare_declarations rest tail
    | _ -> false
  in
  same_export left_header right_header
  && compare_declarations left.Ast.Env.declarations right.Ast.Env.declarations

let check_environment encoded raw =
  let execute computation = computation.Partial.value (Obj.repr ()) in
  let result, fast = elapsed (fun () ->
    if encoded then execute (LNComparisonPilot.pilot_encoded_environment raw)
    else execute (LNComparisonPilot.pilot_ln_environment complete use_cache fuel raw)) in
  Printf.eprintf "LN environment %s %.9fs\n%!" (verdict result) fast;
  let reference, base = elapsed (fun () ->
    execute (LNComparisonPilot.pilot_reference_environment raw)) in
  Printf.eprintf "Reference environment %s %.9fs\n%!" (verdict reference) base;
  let same =
    match result, reference with
    | None, None -> true
    | Some left, Some right -> same_environment left right
    | _ -> false
  in
  Printf.printf "ENVIRONMENT %s %s %b %.9f %.9f\n%!"
    (verdict result) (verdict reference) same fast base;
  if not same then failwith "LN and reference environments disagree"

let () =
  let input = Byte_string.read_snapshot Sys.argv.(1) in
  let name_filter = if Array.length Sys.argv > 2 then Some Sys.argv.(2) else None in
  let resolved =
    match LeanStream.parse_resolve_lean input with
    | Some value -> value
    | None -> failwith "Lean export parsing declined"
  in
  let raw =
    match force (LeanImport.resolved_import resolved) with
    | LeanTranslate.ImportOk env -> env
    | _ -> failwith "Lean export translation declined"
  in
  if name_filter = Some "--encoded-environment" then check_environment true raw
  else if name_filter = Some "--environment" then check_environment false raw
  else begin
    let probe_only = name_filter = Some "--probe" in
    let encoded_views = name_filter = Some "--encoded-views" in
    if complete && probe_only then invalid_arg "--probe measures the bounded checker";
    let probes = ref 0 and accepted_probes = ref 0 and probe_seconds = ref 0. in
    let env_universes = raw.Ast.Env.universes in
    let retro = raw.Ast.Env.retroknowledge in
    let views = TemplateKernelView.kernel_decls_view env_universes retro raw.Ast.Env.declarations in
    let check name constant prefix =
      let udecl = constant.Ast.Env.cst_universes in
      let levels = TemplateDirectUniverseLevels.direct_ext_levels env_universes udecl in
      let constraints = TemplateDirectUniverseLevels.direct_ext_constraints env_universes udecl in
      let prepared = UniversesDec.prepare_universes constraints in
      let sort = TemplateDirectUniverseLevels.direct_sortb true levels in
      let instance = TemplateDirectCheck.direct_prepared_instanceb levels prepared in
      let signatures = TemplateDirectConversionModel.completed_direct_signatures prefix in
      let view = TemplateDirectCheckEliminations.direct_cast_view prefix signatures instance in
      if probe_only then begin
        match constant.Ast.Env.cst_quot, constant.Ast.Env.cst_body with
        | None, Some body ->
            let expected = view constant.Ast.Env.cst_type in
            let body = view body in
            let result, seconds = elapsed (fun () ->
              LN.probe_with_cache use_cache prefix sort instance fuel
                constant.Ast.Env.cst_relevance expected body) in
            incr probes;
            if Stdlib.Option.is_some result then incr accepted_probes;
            probe_seconds := !probe_seconds +. seconds
        | _ -> ()
      end else begin
        let universes = TemplateConversion.template_prepared_universes prepared retro
          (TemplateConversion.template_summary_of prefix) in
        let guard = TemplateGuardSpecification.template_recursive_guard Driver.executable_template_guard
          env_universes udecl retro (TemplateStaged.stage_completed prefix) in
        let shortcut =
          if complete || encoded_views then None else
          match constant.Ast.Env.cst_quot, constant.Ast.Env.cst_body with
          | None, Some body ->
              let expected = view constant.Ast.Env.cst_type in
              let body = view body in
              let relevance = constant.Ast.Env.cst_relevance in
              let backend = TemplateNatStagedContext.arithmetic_staged_context_driver
                prefix universes sort instance guard in
              force (LN.with_fallback_with_cache use_cache prefix sort instance fuel relevance expected body
                (fun () ->
                  LN.check_elimination_body prefix universes backend sort instance guard fuel
                    relevance expected body (fun () -> Partial.p_ret None)))
          | _ -> None
        in
        let result, fast = elapsed (fun () ->
          if encoded_views then
            force (LN.check_encoded_view prefix universes sort instance guard retro name constant)
          else
            force (LN.check_staged_with_mode complete use_cache prefix universes sort instance guard fuel retro name constant)) in
        let reference, base = elapsed (fun () ->
          force (TemplateNatStagedContext.direct_arithmetic_constant_check prefix universes sort instance guard retro name constant)) in
        Printf.printf "CHECK %s %s %s %s %.9f %.9f\n%!" (Byte_string.to_string (snd name))
          (if encoded_views then "encoded" else if complete then "complete" else verdict shortcut)
          (verdict result) (verdict reference) fast base;
        match result, reference with
        | None, None -> ()
        | Some a, Some b when
          TemplateSyntaxEquality.eqb_template_term a.Ast.Env.cst_type b.Ast.Env.cst_type &&
          (match a.Ast.Env.cst_body, b.Ast.Env.cst_body with
           | None, None -> true
           | Some x, Some y -> TemplateSyntaxEquality.eqb_template_term x y
           | _ -> false) -> ()
        | _ -> failwith "LN and reference disagree"
      end
    in
    let rec loop raws views =
      match raws, views with
      | [], [] -> ()
      | ((name, Ast.Env.ConstantDecl constant)::rest), _::tail ->
          if probe_only || encoded_views || (match name_filter with None -> true | Some n -> n = Byte_string.to_string (snd name))
          then check name constant tail;
          loop rest tail
      | _::rest, _::tail -> loop rest tail
      | _ -> failwith "raw and canonical prefixes differ in size"
    in
    loop raw.Ast.Env.declarations views;
    if probe_only then
      Printf.printf "PROBE %d %d %.9f\n%!" !probes !accepted_probes !probe_seconds
  end
