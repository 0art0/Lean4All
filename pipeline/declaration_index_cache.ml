(* Distributed under the terms of the MIT license. *)
(* Sharing only: the supplied computation builds the proved Rocq AVL index.
   Keys are exact immutable declaration-list objects, never rendered names.
   At most [capacity] indexes are kept, each only while its environment
   is alive elsewhere. *)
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
(* The proved index of [d :: tail] is built from the index of [tail], so
   every tail of a live environment is itself live.  A table holding one
   index per tail therefore retained the O(log n) fresh AVL path of every
   declaration ever added.  Only the few environments a checker is currently
   extending need their index: keep a bounded list of top-level requests,
   most recent first, holding each environment weakly.  A recursive request issued while an index is being
   computed only reads this list, so rebuilding below a miss never evicts
   the current environments.  A miss recomputes from the nearest kept tail;
   the result is still the one returned by the Rocq computation. *)
(* Entries hold their environment weakly: an environment nobody else holds
   is not kept alive by this cache, and its index goes with it. *)
module Make (Index : sig type t end) = struct
  let capacity = 16
  let entries : (Key.t, Index.t) Ephemeron.K1.t list ref = ref []
  let depth = ref 0
  let current : (Key.t * Index.t) option ref = ref None

  let with_index declarations index run =
    let saved = !current in
    current := Some (declarations, index);
    Fun.protect run ~finally:(fun () -> current := saved)

  let rec take n = function
    | [] -> []
    | _ when n = 0 -> []
    | entry :: rest -> entry :: take (n - 1) rest

  let rec lookup declarations = function
    | [] -> None
    | entry :: rest ->
        match Ephemeron.K1.query entry declarations with
        | Some index -> Some (entry, index)
        | None -> lookup declarations rest

  let share_cached declarations compute =
    match lookup declarations !entries with
    | Some (entry, index) ->
        if !depth = 0 then begin match !entries with
          | first :: _ when first == entry -> ()
          | kept -> entries := entry :: Stdlib.List.filter (fun other -> other != entry) kept
        end;
        index
    | None ->
        incr depth;
        let index =
          try compute () with error -> decr depth; raise error in
        decr depth;
        if !depth = 0 then
          entries := take capacity (Ephemeron.K1.make declarations index :: !entries);
        index

  let share declarations compute =
    match !current with
    | Some (prefix, index) when prefix == declarations -> index
    | _ -> share_cached declarations compute
end

module Declarations = Make (struct
  type t = Ast.Env.global_decl TemplateDeclarationIndexKey.Map.t
end)
let share = Declarations.share

module Ranks = Make (struct
  type t = BinNums.rocq_N * BinNums.rocq_N TemplateDeclarationIndexKey.Map.t
end)
let share_ranks = Ranks.share

let with_prefix ds declarations ranks run =
  Declarations.with_index ds declarations (fun () ->
    Ranks.with_index ds ranks run)
