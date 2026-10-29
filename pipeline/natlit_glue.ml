(* Trusted realization of NatLit.natlit (common/theories/NatLit.v) by
   Zarith's Z.t, always non-negative.  [of_n] and [to_n] convert from and to
   the extracted binary naturals in linear time (no recursion on the number
   of bits, so no stack growth); the other functions realize the NatLit
   operations whose Rocq definitions go through N.  Each one agrees with its
   Rocq definition on every input whose result can be represented at all;
   [pow] and [shiftl] fail (with [Failure] when the count is not an OCaml
   int, otherwise by exhausting memory) only on results far beyond any
   representable size.  The checker never calls them outside the caps of
   [NatLit.nat_op_checked] (results of at most 2^30 bits, counts below 2^32).
   pipeline/natlit_tests.ml compares them with the plain extraction. *)

open BinNums

(* N -> Z: count the bits, set them in a little-endian byte string. *)
let of_n (n : rocq_N) : Z.t =
  match n with
  | N0 -> Z.zero
  | Npos p ->
    let rec len acc = function Rocq_xH -> acc + 1 | Rocq_xO q | Rocq_xI q -> len (acc + 1) q in
    let nbits = len 0 p in
    let b = Bytes.make ((nbits + 7) / 8) '\000' in
    let set i =
      let j = i / 8 in
      Bytes.set b j (Char.chr (Char.code (Bytes.get b j) lor (1 lsl (i mod 8)))) in
    let rec fill i = function
      | Rocq_xH -> set i
      | Rocq_xO q -> fill (i + 1) q
      | Rocq_xI q -> set i; fill (i + 1) q in
    fill 0 p;
    Z.of_bits (Bytes.unsafe_to_string b)

(* Z -> N: build the positive from the most significant bit down. *)
let to_n (z : Z.t) : rocq_N =
  if Z.sign z <= 0 then N0
  else begin
    let nbits = Z.numbits z in
    let p = ref Rocq_xH in
    for i = nbits - 2 downto 0 do
      p := if Z.testbit z i then Rocq_xI !p else Rocq_xO !p
    done;
    Npos !p
  end

let case (f : rocq_N -> 'a) (z : Z.t) : 'a = f (to_n z)

let sub a b = let d = Z.sub a b in if Z.sign d < 0 then Z.zero else d
let div a b = if Z.sign b = 0 then Z.zero else Z.div a b
let modulo a b = if Z.sign b = 0 then a else Z.rem a b

let too_large name = failwith ("NatLit." ^ name ^ ": result too large")

let shiftl a k =
  if Z.sign a = 0 then Z.zero
  else if Z.fits_int k && Z.to_int k < max_int - Z.numbits a then Z.shift_left a (Z.to_int k)
  else too_large "shiftl"

let shiftr a k =
  if Z.geq k (Z.of_int (Z.numbits a)) then Z.zero else Z.shift_right a (Z.to_int k)

let pow a k =
  if Z.sign k = 0 then Z.one
  else if Z.sign a = 0 then Z.zero
  else if Z.equal a Z.one then Z.one
  else if Z.fits_int k then Z.pow a (Z.to_int k)
  else too_large "pow"

let pred_view z = if Z.sign z = 0 then None else Some (Z.pred z)

let bits z = to_n (Z.of_int (Z.numbits z))
