(* Distributed under the terms of the MIT license. *)
(* Hash index in front of the lookups in the two fixed maps of the Lean
   translator (the symbol table and the table of constant skeletons), at the
   [LeanTranslate.kername_find_shared] hook of [symbol_of] and
   [build_constant].

   Trusted claim. [find map key compute] returns a value equal to
   [compute ()]. The Rocq call site proves that [compute ()] is
   [KernameMap.find key map]. An answer comes from an index only when all of
   the following hold; otherwise [compute ()] runs.
   - The index was built from the same map OBJECT (physical equality with
     the key of the ephemeron that holds the index). A map is an immutable
     balanced tree, so the same object has the same bindings for ever, and
     the type of its values is the type of the values stored in its index.
     The empty map is an immediate value and is never indexed.
   - The key has the module path [MPfile []]. The index holds exactly the
     bindings of the map whose key has that module path, under the bytes of
     their identifier ([Byte_string.to_string]), collected by one
     [KernameMap.fold] over the map.
   What is trusted is therefore: [KernameMap.fold] visits every binding of
   the map once; the order of the map equates two kernel names exactly when
   their module paths are equal and their identifiers hold the same bytes,
   so that [KernameMap.find (MPfile [], id) map] is the value of the one
   binding with module path [MPfile []] and those identifier bytes, or
   [None]; [Byte_string.to_string] returns exactly the bytes of the
   identifier; and the standard hash table and ephemeron behave as
   documented. A hit returns [Some value] with the value object stored in
   the map, as the reference does.

   [Obj] is used once, to keep indices of maps of different value types in
   the same slots. A value leaves an index at the type of the map that was
   passed, and only after the physical equality test above.

   Bounds. There are [slot_count] slots, replaced in turn. Each index is
   held through an ephemeron keyed by its map, so that this module keeps
   neither a map nor its values alive. After [build_limit] constructions no
   further index is built and unindexed maps use the reference lookup, so a
   caller that passes a new map at every call pays a bounded amount of
   construction work.

   Switches. ROCQ4ALL_LEAN_SYMBOL_INDEX=0 disables the index: every call runs
   [compute ()]. ROCQ4ALL_LEAN_SYMBOL_INDEX=check runs [compute ()] on every
   indexed answer as well and fails unless both are [None] or both hold the
   same value object. ROCQ4ALL_LEAN_SYMBOL_INDEX_STATS (any value) prints
   counters at exit. *)
let mode = Sys.getenv_opt "ROCQ4ALL_LEAN_SYMBOL_INDEX"
let enabled = mode <> Some "0"
let check = mode = Some "check"

let indexed = ref 0
let found = ref 0
let bypassed = ref 0
let builds = ref 0
let () =
  match Sys.getenv_opt "ROCQ4ALL_LEAN_SYMBOL_INDEX_STATS" with
  | None -> ()
  | Some _ -> at_exit (fun () -> Printf.eprintf
      "LEAN SYMBOL INDEX enabled=%b indexed=%d found=%d absent=%d reference=%d builds=%d\n"
      enabled !indexed !found (!indexed - !found) !bypassed !builds)

module Index = Hashtbl.Make (struct
  type t = string
  let equal = Stdlib.String.equal
  let hash = Hashtbl.hash
end)

let slot_count = 2
let build_limit = 64
let slots : (Obj.t, Obj.t Index.t) Ephemeron.K1.t option array =
  Array.make slot_count None
let next_slot = ref 0

let rec lookup anchor i =
  if i >= slot_count then None
  else match slots.(i) with
    | None -> lookup anchor (i + 1)
    | Some slot ->
        (match Ephemeron.K1.query slot anchor with
         | Some _ as index -> index
         | None -> lookup anchor (i + 1))

let build (map : 'a Kernames.KernameMap.t) anchor =
  let index : Obj.t Index.t = Index.create 1024 in
  let add (path, id) (value : 'a) () =
    match path with
    | Kernames.MPfile [] -> Index.replace index (Byte_string.to_string id) (Obj.repr value)
    | _ -> () in
  Kernames.KernameMap.fold add map ();
  incr builds;
  slots.(!next_slot) <- Some (Ephemeron.K1.make anchor index);
  next_slot := (!next_slot + 1) mod slot_count;
  index

let find (map : 'a Kernames.KernameMap.t) key (compute : unit -> 'a option) : 'a option =
  if not enabled then compute ()
  else match key with
  | Kernames.MPfile [], id ->
      let anchor = Obj.repr map in
      if Obj.is_int anchor then begin incr bypassed; compute () end
      else begin
        let index =
          match lookup anchor 0 with
          | Some _ as index -> index
          | None -> if !builds < build_limit then Some (build map anchor) else None in
        match index with
        | None -> incr bypassed; compute ()
        | Some index ->
            incr indexed;
            let result : 'a option =
              match Index.find_opt index (Byte_string.to_string id) with
              | None -> None
              | Some value -> incr found; Some (Obj.obj value) in
            if check then begin
              match result, compute () with
              | None, None -> ()
              | Some value, Some expected when value == expected -> ()
              | _, _ -> failwith "Lean symbol index mismatch"
            end;
            result
      end
  | _ -> incr bypassed; compute ()
