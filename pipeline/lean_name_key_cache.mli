(* Distributed under the terms of the MIT license. *)
(** Bounded weak sharing of the immutable name's canonical rendered key.
    [compute] must return the reference key; this is a proof argument at the
    Rocq call site. Exact physical keys distinguish different name objects. *)
val share : LeanQuotient.lean_name -> (unit -> Kernames.kername) -> Kernames.kername
