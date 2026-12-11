(* Optional telemetry; the wrapped computation's result is always returned unchanged. *)
val watch_with : ('a -> Ast.Env.global_declarations option) ->
  Kernames.kername -> Ast.Env.global_declarations -> 'a Partial.partial -> 'a Partial.partial

val watch : Kernames.kername -> Ast.Env.global_declarations ->
  Ast.Env.global_declarations option Partial.partial ->
  Ast.Env.global_declarations option Partial.partial

val watch_environment : Kernames.kername -> Ast.Env.global_declarations ->
  Ast.Env.global_env option Partial.partial -> Ast.Env.global_env option Partial.partial
