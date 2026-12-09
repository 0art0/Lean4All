(* Prepare the whole export before creating any checked declarations. *)
open LeanQuotient
open LeanTranslate
open TemplateExportPipeline

let execute computation = computation.Partial.value (Obj.repr ())

let checkpoint phase started source translated checked =
  Printf.eprintf
    "template-first %s elapsed_seconds=%.3f source=%d translated=%d checked=%d\n%!"
    phase (Unix.gettimeofday () -. started) source translated checked

(* Nearly all data that the parse phase promotes to the major heap stays
   live until translation, so a larger space overhead only postpones major
   collection work. The previous setting is restored on every exit. *)
let parse_space_overhead = 400

let prepare source =
  let saved = (Gc.get ()).Gc.space_overhead in
  Gc.set { (Gc.get ()) with Gc.space_overhead = max saved parse_space_overhead };
  let result =
    Fun.protect
      ~finally:(fun () -> Gc.set { (Gc.get ()) with Gc.space_overhead = saved })
      (fun () -> Lean_compact.prepare source) in
  match result with
  | None -> Error CheckParseError
  | Some (IReject msg) -> Error (CheckImportRejected msg)
  | Some (IDecline msg) -> Error (CheckDeclined msg)
  | Some (IOk prepared) -> Ok prepared

let translate ?on_declaration started declarations groups skeletons =
  let program =
    Driver.template_first_translation_program
      (symbol_table declarations) skeletons groups
      (Lean_universe_masks.analyze declarations groups skeletons)
      (LeanStringTranslate.declarations_have_strings declarations)
  in
  let rec loop count state = function
    | [] -> import_of_ires (IOk state)
    | declaration :: rest ->
      let computation () = execute (Driver.template_first_translate program state declaration) in
      let result = match on_declaration with
        | None -> computation ()
        | Some record ->
            let before = Unix.gettimeofday () in
            let result = computation () in
            record (count + 1) declaration (Unix.gettimeofday () -. before);
            result in
      match result with
      | IReject msg -> ImportRejected msg
      | IDecline msg -> ImportDeclined msg
      | IOk next ->
        let count = count + 1 in
        if count mod 10_000 = 0 then
          checkpoint "translating" started count (Stdlib.List.length next.st_decls) 0;
        loop count next rest
  in
  loop 0 st_init declarations

let import_lean started (declarations, groups, skeletons) =
  let source_count = Stdlib.List.length declarations in
  checkpoint "parsed" started source_count 0 0;
  match translate started declarations groups skeletons with
  | ImportOk raw -> Ok (source_count, raw)
  | ImportRejected msg -> Error (CheckImportRejected msg)
  | ImportDeclined msg -> Error (CheckDeclined msg)
  | ImportParseError -> Error CheckParseError

let prepare_import started expected_dialect path =
  Byte_string.with_buffered_snapshot path (fun source ->
    let dialect = ImportUnified.detect_dialect source in
    match expected_dialect, dialect with
    | Some ImportUnified.DLean, Some ImportUnified.DRocq ->
      Error (CheckDeclined (Byte_string.of_string "INPUT is in the rocq4all dialect, expected a Lean export"))
    | Some ImportUnified.DRocq, Some ImportUnified.DLean ->
      Error (CheckDeclined (Byte_string.of_string "INPUT is a Lean export, expected the rocq4all dialect"))
    | _, Some ImportUnified.DRocq ->
      (match ImportUnified.import_rocq source with
       | ImportOk raw ->
         let count = Stdlib.List.length raw.Ast.Env.declarations in
         checkpoint "parsed" started count count 0;
         Ok (fun () -> Ok (count, raw))
       | ImportParseError -> Error CheckParseError
       | ImportRejected msg -> Error (CheckImportRejected msg)
       | ImportDeclined msg -> Error (CheckDeclined msg))
    | Some ImportUnified.DRocq, None -> Error CheckParseError
    | _ -> Stdlib.Result.map (fun prepared () -> import_lean started prepared) (prepare source))

let import started expected_dialect path =
  match prepare_import started expected_dialect path with
  | Error error -> Error error
  | Ok finish -> finish ()

let check started source_count sprop raw =
  let open Ast.Env in
  if not (PCUICEnvUniverses.on_global_univs_dec raw.universes) then CheckRejected
  else
    let retro = raw.retroknowledge in
    let seal = TemplateSealedKernel.sealing_enabled retro in
    let guard = TemplateGuardSpecification.template_recursive_guard Driver.executable_template_guard in
    let check_ind = TemplateNestedPositivityLinks.nested_inductive
        sprop guard TemplateNestedUniformPositivity.template_uniform_positivity_check in
    let worker = TemplateLNSealedKernel.ln_declaration sprop
        (TemplateDirectInductive.direct_completed_guard guard) check_ind raw.universes retro in
    let todo = Stdlib.List.rev raw.declarations in
    let total = Stdlib.List.length todo in
    let rec loop count checked = function
      | [] ->
        checkpoint "check-finished" started source_count total count;
        CheckAccepted Byte_string.empty
      | (name, declaration) :: rest ->
        let run = {
          Partial.defined = Util.hTrue;
          value = (fun proof ->
            Syntax_sharing.with_scope (fun () ->
              Whnf_memo.with_scope (fun () ->
                match (worker checked name declaration).Partial.value proof with
                | None -> None
                | Some view ->
                  Some ((name, TemplateSealedKernel.template_seal_decl seal view) :: checked))))
        } in
        match execute (Declaration_progress.watch name checked run) with
        | None ->
          checkpoint "check-rejected" started source_count total count;
          CheckRejected
        | Some next ->
          let count = count + 1 in
          if count mod 10_000 = 0 then
            checkpoint "checking" started source_count total count;
          loop count next rest
    in
    checkpoint "translated" started source_count total 0;
    loop 0 [] todo

let run ?dialect sprop path =
  let started = Unix.gettimeofday () in
  match import started dialect path with
  | Error error -> error
  | Ok (source_count, raw) ->
    Gc.full_major ();
    check started source_count sprop raw
