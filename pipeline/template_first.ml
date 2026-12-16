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
  Lean_done_index.with_scope (fun () -> loop 0 st_init declarations)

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
         Ok (fun () -> Ok (dialect, count, raw))
       | ImportParseError -> Error CheckParseError
       | ImportRejected msg -> Error (CheckImportRejected msg)
       | ImportDeclined msg -> Error (CheckDeclined msg))
    | Some ImportUnified.DRocq, None -> Error CheckParseError
    | _ -> Stdlib.Result.map (fun prepared () ->
        Stdlib.Result.map (fun (count, raw) -> dialect, count, raw)
          (import_lean started prepared)) (prepare source))

let import_with_dialect started expected_dialect path =
  match prepare_import started expected_dialect path with
  | Error error -> Error error
  | Ok finish -> finish ()

let import started expected_dialect path =
  Stdlib.Result.map (fun (_, count, raw) -> count, raw)
    (import_with_dialect started expected_dialect path)

let check started source source_count sprop raw =
  let open Ast.Env in
  let total = Stdlib.List.length raw.declarations in
  let count = ref 0 in
  let observe name checked run =
    let run = Declaration_progress.watch_with
        (Option.map (fun state -> state.Driver.batch_checked)) name checked run in
    { run with Partial.value = (fun proof ->
        let answer = run.Partial.value proof in
        Option.iter (fun _ ->
          incr count;
          if !count mod 10_000 = 0 then
            checkpoint "checking" started source_count total !count) answer;
        answer) }
  in
  let carry = Sys.getenv_opt "ROCQ4ALL_CARRIED_INDEX" <> Some "0" in
  checkpoint "translated" started source_count total 0;
  let checking = Driver.template_first_check source sprop raw carry observe in
  match execute checking with
  | None ->
    checkpoint "check-rejected" started source_count total !count;
    CheckRejected
  | Some _ ->
    checkpoint "check-finished" started source_count total !count;
    CheckAccepted Byte_string.empty

let run ?dialect sprop path =
  let started = Unix.gettimeofday () in
  match import_with_dialect started dialect path with
  | Error error -> error
  | Ok (source, source_count, raw) ->
    Gc.full_major ();
    check started source source_count sprop raw
