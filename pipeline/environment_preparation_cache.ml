(* Distributed under the terms of the MIT license. *)
(* Sharing only. Each instantiation has a fixed input/output type and receives
   a computation of the unique reference result, proved in Rocq. Values are
   never constructed or modified here. Weak, exact-identity keys allow dead
   temporary branches to be collected. *)
module Make (Key : Hashtbl.HashedType) (Value : sig type t end) = struct
  module Table = Ephemeron.K1.Make (Key)
  module Recent = Ephemeron.K1.Make (struct
    type t = Key.t
    let equal = Key.equal
    let hash _ = 0
  end)
  let values : Value.t Table.t = Table.create 1024
  let recent : Value.t Recent.t = Recent.create 1
  let share key compute =
    match Recent.find_opt recent key with
    | Some value -> value
    | None ->
        let value = match Table.find_opt values key with
          | Some value -> value
          | None ->
              let value = compute () in
              Table.replace values key value;
              value in
        Recent.clear recent;
        Recent.replace recent key value;
        value
end

(* A completed stage keeps the checked list itself. Temporary entries extend
   that base without converting the prefix to staged entries. *)
module Staged_prefix = struct
  type 'entry t =
    | Completed of Ast.Env.global_declarations
    | Extended of Kernames.kername * 'entry * Ast.Env.global_decl option *
                  'entry t * Ast.Env.global_declarations Lazy.t

  let completed declarations = Completed declarations

  let view = function
    | Completed declarations -> declarations
    | Extended (_, _, _, _, view) -> Lazy.force view

  let push mask name entry declaration tail =
    let completed = lazy (
      let declarations = view tail in
      match declaration with
      | Some declaration -> (name, declaration) :: declarations
      | None -> mask name declarations)
    in
    Extended (name, entry, declaration, tail, completed)

  let rec lookup indexed wrap staged name =
    match staged with
    | Completed declarations -> Stdlib.Option.map wrap (indexed declarations name)
    | Extended (key, entry, _, tail, _) ->
        if Kernames.Kername.reflect_kername name key then Some entry
        else lookup indexed wrap tail name

  let rec summary base extend = function
    | Completed declarations -> base declarations
    | Extended (_, _, None, tail, _) -> summary base extend tail
    | Extended (name, _, Some declaration, tail, _) ->
        extend name declaration (summary base extend tail)
end
