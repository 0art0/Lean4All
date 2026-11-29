(* Distributed under the terms of the MIT license. *)
(* Sharing only: the supplied computation builds the proved Rocq AVL index.
   Keys are exact immutable declaration-list objects, never rendered names.
   Ephemerons do not keep dead temporary environments alive. *)
let mix left right = ((left * 65599) lxor right) land max_int
let hash_ident name = Hashtbl.hash (Byte_string.to_string name)
let hash_dirpath path = Stdlib.List.fold_left
  (fun hash name -> mix hash (hash_ident name)) 17 path
let hash_nat number =
  let rec loop hash = function
    | Datatypes.O -> hash
    | Datatypes.S rest -> loop (mix hash 1) rest
  in loop 19 number
let rec hash_modpath = function
  | Kernames.MPfile path -> mix 23 (hash_dirpath path)
  | Kernames.MPbound (path, name, number) ->
      mix (mix (mix 29 (hash_dirpath path)) (hash_ident name)) (hash_nat number)
  | Kernames.MPdot (path, name) -> mix (mix 31 (hash_modpath path)) (hash_ident name)
let hash_name (path, name) =
  (* Hash the logical bytes, not a bounded prefix of the rope/slice structure.
     Exported names often share that structure for many different labels. *)
  mix (hash_modpath path) (hash_ident name)

module Key = struct
  type t = Ast.Env.global_declarations
  let equal left right = left == right
  let hash = function
    | [] -> 0
    | (name, _) :: _ -> hash_name name
end
module Environments = Ephemeron.K1.Make (Key)

(* A weak one-entry front cache avoids rendering the same head name on every
   lookup. Both caches still require exact physical environment identity. *)
module Recent = Ephemeron.K1.Make (struct
  type t = Key.t
  let equal = Key.equal
  let hash _ = 0
end)

let indexes : Ast.Env.global_decl TemplateDeclarationIndexKey.Map.t Environments.t =
  Environments.create 1024
let recent : Ast.Env.global_decl TemplateDeclarationIndexKey.Map.t Recent.t =
  Recent.create 1

let share declarations compute =
  match Recent.find_opt recent declarations with
  | Some index -> index
  | None ->
      let index = match Environments.find_opt indexes declarations with
        | Some index -> index
        | None ->
            let index = compute () in
            Environments.replace indexes declarations index;
            index in
      Recent.clear recent;
      Recent.replace recent declarations index;
      index
