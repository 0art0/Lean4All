(* Conversions between OCaml strings and the extracted bytestrings, whose
   bytes are extracted to [char] (ExtrOcamlChar).  Trusted. *)
open Bytestring

let to_bytestring (s : string) : String.t =
  let rec go i acc = if i < 0 then acc else go (i - 1) (String.String (Stdlib.String.get s i, acc)) in
  go (Stdlib.String.length s - 1) String.EmptyString

let of_bytestring (s : String.t) : string =
  let b = Buffer.create 4096 in
  let rec go = function
    | String.EmptyString -> Buffer.contents b
    | String.String (c, rest) -> Buffer.add_char b c; go rest in
  go s

(* An extracted natural number as an OCaml integer (no overflow check: the
   numbers converted are small counts). *)
let int_of_nat (n : Datatypes.nat) : int =
  let rec go acc = function Datatypes.O -> acc | Datatypes.S n -> go (acc + 1) n in
  go 0 n
