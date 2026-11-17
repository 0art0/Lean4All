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
