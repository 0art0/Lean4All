(* Distributed under the terms of the MIT license. *)
(* Sharing only: the caller supplies the computation of the exact reference
   key, with its equality proof checked in Rocq before extraction. Names and
   their bytestring components are immutable. No environment-dependent data
   are stored here. *)
module Key = struct
  type t = LeanQuotient.lean_name
  let equal a b = a == b
  let hash name =
    let h = ref 5381 in
    let mix x = h := (!h * 65599) lxor x in
    Stdlib.List.iter (function
      | LeanQuotient.NStr s ->
          mix 1; Byte_string.iter (fun c -> mix (Char.code c)) s
      | LeanQuotient.NNum n -> mix 2; mix (Hashtbl.hash n)) name;
    !h land max_int
end
module Table = Ephemeron.K1.Make (Key)
module Recent = Ephemeron.K1.Make (struct
  type t = Key.t
  let equal = Key.equal
  let hash _ = 0
end)
let capacity = 8192
let values : Kernames.kername Table.t = Table.create capacity
let recent : Kernames.kername Recent.t = Recent.create 1
let share name compute =
  match Recent.find_opt recent name with
  | Some value -> value
  | None ->
      let value = match Table.find_opt values name with
        | Some value -> value
        | None ->
            let value = compute () in
            if Table.length values >= capacity then Table.clear values;
            Table.replace values name value;
            value in
      Recent.clear recent;
      Recent.replace recent name value;
      value
