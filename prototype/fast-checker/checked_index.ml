(* Experimental replay state. The list is still available to the extracted
   checker. The table indexes only the exact prefix currently being checked. *)
module Names = Hashtbl.Make (struct
  type t = Kernames.kername
  let equal = Kernames.Kername.reflect_kername
  let hash = Declaration_index_cache.hash_name
end)

type binding = { declaration : Ast.Env.global_decl; rank : BinNums.rocq_N }

type state = {
  bindings : binding Names.t;
  mutable prefix : Ast.Env.global_declarations;
  mutable length : BinNums.rocq_N;
  mutable direct : int;
  mutable overlay : int;
  mutable fallback : int;
}

let active : state option ref = ref None

let add state name declaration =
  let rank = BinNat.N.succ state.length in
  Names.replace state.bindings name { declaration; rank };
  state.length <- rank

let with_prefix prefix run =
  let state = {
    bindings = Names.create 1024;
    prefix;
    length = BinNums.N0;
    direct = 0;
    overlay = 0;
    fallback = 0;
  } in
  Stdlib.List.iter (fun (name, declaration) -> add state name declaration)
    (Stdlib.List.rev prefix);
  let previous = !active in
  active := Some state;
  Fun.protect run ~finally:(fun () ->
    active := previous;
    Printf.eprintf "checked-index direct=%d overlay=%d fallback=%d\n%!"
      state.direct state.overlay state.fallback)

let extend next =
  match !active, next with
  | Some state, (name, declaration) :: tail when tail == state.prefix ->
    add state name declaration;
    state.prefix <- next
  | _ -> invalid_arg "checked-index extension of a different prefix"

let from_table state name project absent =
  match Names.find_opt state.bindings name with
  | None -> absent
  | Some binding -> project binding

let lookup_using reference project absent declarations name =
  match !active with
  | None -> reference declarations name
  | Some state ->
    if declarations == state.prefix then begin
      state.direct <- state.direct + 1;
      from_table state name project absent
    end else begin
      (* Temporary signatures may shadow completed entries. Establish exact
         tail identity before consulting the table or using an overlay hit. *)
      let rec search ds depth found =
        if ds == state.prefix then begin
          state.overlay <- state.overlay + 1;
          match found with
          | None -> from_table state name project absent
          | Some (newer, declaration) ->
            let rec advance rank = function
              | 0 -> rank
              | n -> advance (BinNat.N.succ rank) (n - 1)
            in
            project { declaration; rank = advance state.length (depth - newer) }
        end else match ds with
          | (key, declaration) :: tail when depth < 8 ->
            let found = match found with
              | None when Kernames.Kername.reflect_kername key name ->
                Some (depth, declaration)
              | _ -> found
            in
            search tail (depth + 1) found
          | _ ->
            state.fallback <- state.fallback + 1;
            reference declarations name
      in
      search declarations 0 None
    end

let lookup reference =
  lookup_using reference (fun binding -> Some binding.declaration) None

let rank reference =
  lookup_using reference (fun binding -> binding.rank) BinNums.N0
