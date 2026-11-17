(* Distributed under the terms of the MIT license. *)
(** Bounded weak sharing of the reference numeral candidate for this immutable
    declaration prefix and raw term. [compute] must return that reference value;
    the Rocq caller supplies its equality proof. Only constants are cached.
    At most eight prefixes and 2,048 constant/instance pairs per prefix are kept.
    The result is still a hint requiring the original independent checks. *)
val share : Ast.Env.global_declarations -> Ast.term ->
  (unit -> (Kernames.inductive * Z.t) option) ->
  (Kernames.inductive * Z.t) option
