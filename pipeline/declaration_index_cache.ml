(* Distributed under the terms of the MIT license. *)
(* Sharing only: the supplied computation builds the proved Rocq AVL index.
   Keys are exact immutable declaration-list objects, never rendered names.
   Ephemerons do not keep dead temporary environments alive. *)
module Environments = Ephemeron.K1.Make (struct
  type t = Ast.Env.global_declarations
  let equal left right = left == right
  let hash = function
    | [] -> 0
    | (name, _) :: _ -> Hashtbl.hash_param 8 32 name
end)

let indexes : Ast.Env.global_decl Kernames.KernameMap.t Environments.t =
  Environments.create 1024

let share declarations compute =
  match Environments.find_opt indexes declarations with
  | Some index -> index
  | None ->
      let index = compute () in
      Environments.replace indexes declarations index;
      index
