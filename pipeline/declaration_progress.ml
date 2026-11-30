(* Distributed under the MIT license. No inference or conversion result is cached. *)
let destination = Sys.getenv_opt "ROCQ4ALL_PROGRESS_FILE"
let started = Unix.gettimeofday ()
let channel = lazy (match destination with None -> None | Some path ->
  Some (open_out_gen [Open_wronly; Open_creat; Open_append; Open_binary] 0o600 path))
let last_prefix = ref []
let last_count = ref 0
let attempts = ref 0
let quote s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter (function
    | '"' -> Buffer.add_string b "\\\""
    | '\\' -> Buffer.add_string b "\\\\"
    | c when Char.code c < 32 -> Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
    | c -> Buffer.add_char b c) s;
  Buffer.add_char b '"'; Buffer.contents b
let emit event label qualified_name checked duration =
  match Lazy.force channel with None -> () | Some out ->
    Printf.fprintf out
      "{\"timestamp_unix_seconds\":%.6f,\"event\":%s,\"declaration\":%s,\"qualified_declaration\":%s,\"checked_prefix\":%d,\"completed_attempts\":%d,\"elapsed_seconds\":%.6f,\"declaration_seconds\":%.6f}\n%!"
      (Unix.gettimeofday ()) (quote event) (quote label) (quote qualified_name) checked !attempts (Unix.gettimeofday () -. started) duration
let watch_with completed name prefix run = match destination with
 | None -> run
 | Some _ -> {run with Partial.value = (fun proof ->
     let count = if prefix == !last_prefix then !last_count else Stdlib.List.length prefix in
     let label = Byte_string.to_string (snd name) in
     let qualified_name = Byte_string.to_string (Kernames.string_of_kername name) in
     let begin_time = Unix.gettimeofday () in
     emit "start" label qualified_name count 0.;
     let answer = run.Partial.value proof in
     incr attempts;
     (match completed answer with
      | Some checked -> last_prefix := checked; last_count := count + 1;
        emit "checked" label qualified_name !last_count (Unix.gettimeofday () -. begin_time)
      | None -> emit "rejected" label qualified_name count (Unix.gettimeofday () -. begin_time));
     answer)}

let watch name prefix run = watch_with (fun answer -> answer) name prefix run
let watch_environment name prefix run =
  watch_with (function None -> None | Some env -> Some env.Ast.Env.declarations)
    name prefix run
