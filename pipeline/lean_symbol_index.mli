(* Distributed under the terms of the MIT license. *)
(** Hash index of a fixed map of kernel names, tied to the map object.
    [compute] must return the reference lookup of the key in the map; this
    is a proof argument at the Rocq call site. *)
val find :
  'a Kernames.KernameMap.t -> Kernames.kername -> (unit -> 'a option) -> 'a option
