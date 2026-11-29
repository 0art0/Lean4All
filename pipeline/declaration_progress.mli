(* Optional telemetry; the wrapped computation's result is always returned unchanged. *)
val watch : Kernames.kername -> Ast.Env.global_declarations ->
  Ast.Env.global_declarations option Partial.partial ->
  Ast.Env.global_declarations option Partial.partial

val watch_environment : Kernames.kername -> Ast.Env.global_declarations ->
  Ast.Env.global_env option Partial.partial -> Ast.Env.global_env option Partial.partial
