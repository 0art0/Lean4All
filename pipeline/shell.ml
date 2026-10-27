(* Trusted conversions to the compact bytestring extraction representation. *)
let to_bytestring = Byte_string.of_string
let of_bytestring = Byte_string.to_string

(* An extracted natural number as an OCaml integer (no overflow check: the
   numbers converted are small counts). *)
let int_of_nat (n : Datatypes.nat) : int =
  let rec go acc = function Datatypes.O -> acc | Datatypes.S n -> go (acc + 1) n in
  go 0 n
