(* Differential test of the Zarith realization of NatLit (NatLitExtract.v,
   natlit_glue.ml) against the plain extraction of the same Rocq functions
   (NatLitRef.v, module Natlit_ref, where natlit is N as written in Rocq).

   Every realized function is compared with its plain extraction on the edge
   values 0, 1, 2, 2^32-1, 2^32, 2^63-1, 2^63, 2^64, 2^100 and on random
   values, as far as the plain extraction can compute (N.shiftr and N.shiftl
   iterate once per unit of the count, N.mul is quadratic); beyond that the
   result is compared with its mathematical value: shifts by more than the
   number of bits, by 2^32, 2^64, 2^100; powers of 0 and 1 with huge
   exponents; and the caps of nat_op_checked and succ_checked at their exact
   boundaries (numbers of 2^30 bits). *)

module R = Natlit_ref

let failures = ref 0
let checks = ref 0
let fail fmt = Printf.ksprintf (fun s -> incr failures; prerr_endline ("FAIL " ^ s)) fmt
let check name ok = incr checks; if not ok then fail "%s" name

(* Reference conversions, written independently of natlit_glue.ml. *)
let rec z_of_bpos = function
  | BinNums.Rocq_xH -> Z.one
  | BinNums.Rocq_xO p -> Z.mul (Z.of_int 2) (z_of_bpos p)
  | BinNums.Rocq_xI p -> Z.succ (Z.mul (Z.of_int 2) (z_of_bpos p))
let z_of_bn = function BinNums.N0 -> Z.zero | BinNums.Npos p -> z_of_bpos p
let rec bpos_of_z z =
  if Z.equal z Z.one then BinNums.Rocq_xH
  else let q = bpos_of_z (Z.div z (Z.of_int 2)) in
    if Z.is_even z then BinNums.Rocq_xO q else BinNums.Rocq_xI q
let bn_of_z z = if Z.sign z = 0 then BinNums.N0 else BinNums.Npos (bpos_of_z z)

let rec z_of_rpos = function
  | R.XH -> Z.one
  | R.XO p -> Z.mul (Z.of_int 2) (z_of_rpos p)
  | R.XI p -> Z.succ (Z.mul (Z.of_int 2) (z_of_rpos p))
let z_of_rn = function R.N0 -> Z.zero | R.Npos p -> z_of_rpos p
let rec rpos_of_z z =
  if Z.equal z Z.one then R.XH
  else let q = rpos_of_z (Z.div z (Z.of_int 2)) in
    if Z.is_even z then R.XO q else R.XI q
let rn_of_z z = if Z.sign z = 0 then R.N0 else R.Npos (rpos_of_z z)

let rlit z = R.of_N (rn_of_z z)
let zlit_of_r x = z_of_rn (R.to_N x)

let pow2 k = Z.shift_left Z.one k
let edges = [ Z.zero; Z.one; Z.of_int 2; Z.pred (pow2 32); pow2 32; Z.pred (pow2 63);
              pow2 63; pow2 64; pow2 100 ]

let () = Random.init 20261029
let random_z () =
  let nbits = Random.int 200 in
  let z = ref Z.zero in
  for _ = 1 to nbits do
    z := Z.add (Z.shift_left !z 1) (Z.of_int (Random.int 2))
  done;
  if Random.int 8 = 0 then Z.of_int (Random.int 5) else !z
let randoms = Stdlib.List.init 120 (fun _ -> random_z ())
let values = edges @ randoms
let small_counts = Stdlib.List.map Z.of_int [0; 1; 2; 7; 31; 32; 33; 63; 64; 65; 99; 100; 101; 200; 257]

let zs = Z.to_string
let opt_eq eq a b = match a, b with None, None -> true | Some x, Some y -> eq x y | _ -> false

(* The realized (NatLit) and reference (R) result of a binary operation. *)
let bin name f g a b =
  let got = f a b and want = zlit_of_r (g (rlit a) (rlit b)) in
  if not (Z.equal got want) then fail "%s %s %s: got %s, want %s" name (zs a) (zs b) (zs got) (zs want)
  else incr checks

let pred name f g a b =
  let got = f a b and want = g (rlit a) (rlit b) in
  check (Printf.sprintf "%s %s %s" name (zs a) (zs b)) (got = want)

let result_eq r rr = match r, rr with
  | NatLit.RNat n, R.RNat m -> Z.equal n (zlit_of_r m)
  | NatLit.RBool b, R.RBool c -> b = c
  | _ -> false

let ops = NatLit.[ NatAdd, R.NatAdd; NatSub, R.NatSub; NatMul, R.NatMul; NatPow, R.NatPow;
  NatGcd, R.NatGcd; NatMod, R.NatMod; NatDiv, R.NatDiv; NatBeq, R.NatBeq; NatBle, R.NatBle;
  NatLand, R.NatLand; NatLor, R.NatLor; NatXor, R.NatXor; NatShiftLeft, R.NatShiftLeft;
  NatShiftRight, R.NatShiftRight ]

(* The plain extraction can run the operation in reasonable time. *)
let feasible op a b = match op with
  | NatLit.NatPow -> Z.leq b (Z.of_int 64) && Z.numbits a * Z.to_int b <= 4000
                     || Z.leq a Z.one && Z.leq b (Z.of_int 300)
                     || Z.geq b (pow2 32)
  | NatLit.NatShiftLeft -> Z.leq b (Z.of_int 300) || Z.geq b (pow2 32)
  | NatLit.NatShiftRight -> Z.leq b (Z.of_int 300) || Z.geq b (Z.of_int (Z.numbits a))
  | _ -> true

let () =
  (* Conversions *)
  Stdlib.List.iter (fun a ->
    check ("to_N " ^ zs a) (Z.equal (z_of_bn (NatLit.to_N a)) a);
    check ("of_N " ^ zs a) (Z.equal (NatLit.of_N (bn_of_z a)) a);
    check ("ref round trip " ^ zs a) (Z.equal (zlit_of_r (rlit a)) a);
    check ("succ " ^ zs a) (Z.equal (NatLit.succ a) (zlit_of_r (R.succ0 (rlit a))));
    check ("pred_view " ^ zs a)
      (opt_eq Z.equal (NatLit.pred_view a) (Stdlib.Option.map zlit_of_r (R.pred_view (rlit a))));
    check ("bits " ^ zs a) (Z.equal (z_of_bn (NatLit.bits a)) (z_of_rn (R.bits (rlit a))));
    check ("fits " ^ zs a) (NatLit.fits a = R.fits (rlit a));
    check ("succ_checked " ^ zs a)
      (opt_eq Z.equal (NatLit.succ_checked a) (Stdlib.Option.map zlit_of_r (R.succ_checked (rlit a)))))
    values;
  (* Binary operations, all pairs *)
  Stdlib.List.iter (fun a -> Stdlib.List.iter (fun b ->
    bin "add" NatLit.add R.add0 a b;
    bin "sub" NatLit.sub R.sub0 a b;
    bin "mul" NatLit.mul R.mul0 a b;
    bin "div" NatLit.div R.div0 a b;
    bin "modulo" NatLit.modulo R.modulo0 a b;
    bin "gcd" NatLit.gcd R.gcd0 a b;
    bin "land" NatLit.rocq_land R.land0 a b;
    bin "lor" NatLit.rocq_lor R.lor0 a b;
    bin "lxor" NatLit.rocq_lxor R.lxor0 a b;
    pred "eqb" NatLit.eqb R.eqb0 a b;
    pred "leb" NatLit.leb R.leb0 a b;
    Stdlib.List.iter (fun (op, rop) ->
      if feasible op a b then
        check (Printf.sprintf "nat_op_checked %s %s" (zs a) (zs b))
          (opt_eq result_eq (NatLit.nat_op_checked op a b) (R.nat_op_checked rop (rlit a) (rlit b))))
      ops) values) values;
  (* Counts the reference can iterate *)
  Stdlib.List.iter (fun a -> Stdlib.List.iter (fun k ->
    bin "shiftl" NatLit.shiftl R.shiftl0 a k;
    bin "shiftr" NatLit.shiftr R.shiftr0 a k;
    if Z.numbits a * Z.to_int k <= 4000 && Z.leq k (Z.of_int 64) || Z.leq a Z.one then
      bin "pow" NatLit.pow R.pow0 a k;
    Stdlib.List.iter (fun (op, rop) ->
      if feasible op a k then
        check (Printf.sprintf "nat_op_checked count %s %s" (zs a) (zs k))
          (opt_eq result_eq (NatLit.nat_op_checked op a k) (R.nat_op_checked rop (rlit a) (rlit k))))
      ops) small_counts) values;
  (* Guards of the glue: div and mod by 0, truncated sub, gcd 0 0 *)
  Stdlib.List.iter (fun a ->
    check "div by 0" (Z.equal (NatLit.div a Z.zero) Z.zero);
    check "mod by 0" (Z.equal (NatLit.modulo a Z.zero) a);
    check "sub truncated" (Z.equal (NatLit.sub Z.zero (Z.succ a)) Z.zero)) values;
  check "gcd 0 0" (Z.equal (NatLit.gcd Z.zero Z.zero) Z.zero);
  bin "gcd 0 0 ref" NatLit.gcd R.gcd0 Z.zero Z.zero;
  (* Oversized counts, against the mathematical value *)
  let huge = [ pow2 32; pow2 62; pow2 63; pow2 64; pow2 100 ] in
  Stdlib.List.iter (fun a -> Stdlib.List.iter (fun k ->
    if Z.geq k (Z.of_int (Z.numbits a)) then
      check ("shiftr large " ^ zs a ^ " " ^ zs k) (Z.equal (NatLit.shiftr a k) Z.zero);
    check ("pow _ huge " ^ zs k)
      (if Z.equal a Z.zero then Z.equal (NatLit.pow a k) Z.zero
       else if Z.equal a Z.one then Z.equal (NatLit.pow a k) Z.one
       else true);
    check ("shiftl 0 huge " ^ zs k) (Z.equal (NatLit.shiftl Z.zero k) Z.zero);
    check ("checked pow huge " ^ zs a) (NatLit.nat_op_checked NatLit.NatPow a k = None);
    check ("checked shiftl huge " ^ zs a) (NatLit.nat_op_checked NatLit.NatShiftLeft a k = None);
    check ("checked shiftr huge " ^ zs a)
      (match NatLit.nat_op_checked NatLit.NatShiftRight a k with
       | Some (NatLit.RNat z) -> Z.equal z Z.zero | _ -> false))
    huge) values;
  Stdlib.List.iter (fun k ->
    check ("shiftl 1 huge raises " ^ zs k)
      (match NatLit.shiftl Z.one k with exception Failure _ -> true | _ -> false))
    [ pow2 62; pow2 63; pow2 64; pow2 100 ];
  check "pow 2 2^100 raises"
    (match NatLit.pow (Z.of_int 2) (pow2 100) with exception Failure _ -> true | _ -> false);
  (* Caps at their boundaries: nat_max_bits = 2^30 *)
  let m = 1 lsl 30 in
  let is_some = function Some _ -> true | None -> false in
  let big = Z.pred (pow2 m) (* 2^30 bits *) and below = pow2 (m - 2) (* 2^30 - 1 bits *) in
  check "fits 2^30 bits" (NatLit.fits big);
  check "not fits 2^30+1 bits" (not (NatLit.fits (pow2 m)));
  check "succ_checked below cap" (is_some (NatLit.succ_checked below));
  check "succ_checked at cap" (NatLit.succ_checked big = None);
  check "add at cap" (is_some (NatLit.nat_op_checked NatLit.NatAdd below Z.one));
  check "add over cap" (NatLit.nat_op_checked NatLit.NatAdd below (Z.of_int 2) = None);
  check "mul at cap" (is_some (NatLit.nat_op_checked NatLit.NatMul below Z.one));
  check "mul over cap" (NatLit.nat_op_checked NatLit.NatMul big Z.one = None);
  check "pow at cap"
    (match NatLit.nat_op_checked NatLit.NatPow (Z.of_int 2) (pow2 24) with
     | Some (NatLit.RNat z) -> Z.equal z (pow2 (1 lsl 24)) | _ -> false);
  check "pow over cap" (NatLit.nat_op_checked NatLit.NatPow (Z.of_int 2) (Z.succ (pow2 24)) = None);
  check "pow count cap" (NatLit.nat_op_checked NatLit.NatPow Z.one (pow2 32) = None);
  check "pow below count cap" (NatLit.nat_op_checked NatLit.NatPow Z.one (Z.of_int 4) <> None);
  check "shiftl at cap"
    (match NatLit.nat_op_checked NatLit.NatShiftLeft Z.one (Z.of_int (m - 1)) with
     | Some (NatLit.RNat z) -> Z.numbits z = m | _ -> false);
  check "shiftl over cap" (NatLit.nat_op_checked NatLit.NatShiftLeft Z.one (Z.of_int m) = None);
  check "shiftl count cap" (NatLit.nat_op_checked NatLit.NatShiftLeft Z.zero (pow2 32) = None);
  check "shiftr of big"
    (match NatLit.nat_op_checked NatLit.NatShiftRight big (Z.of_int (m - 1)) with
     | Some (NatLit.RNat z) -> Z.equal z Z.one | _ -> false);
  check "sub big" (match NatLit.nat_op_checked NatLit.NatSub big big with
     | Some (NatLit.RNat z) -> Z.equal z Z.zero | _ -> false);
  Printf.printf "natlit_tests: %d checks, %d failures\n" !checks !failures;
  exit (if !failures = 0 then 0 else 1)
