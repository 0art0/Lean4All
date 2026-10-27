(* Tests of the trusted compact bytestring representation against native
   strings, including shared tails, extraction operations and file snapshots. *)
let check label condition = if not condition then failwith label
let rec nat n = if n = 0 then Datatypes.O else Datatypes.S (nat (n - 1))
let via_case s =
  let b = Buffer.create 64 in
  let rec loop s = Byte_string.case (fun () -> ()) (fun c rest -> Buffer.add_char b c; loop rest) s in
  loop s; Buffer.contents b
let () =
  let random = Random.State.make [|20261027|] in
  for n = 0 to 1000 do
    let len = Random.State.int random 200 in
    let raw = Stdlib.String.init len (fun _ -> Char.chr (Random.State.int random 256)) in
    let middle = Random.State.int random (len + 1) in
    let packed = Byte_string.append (Byte_string.of_string (Stdlib.String.sub raw 0 middle))
      (Byte_string.of_string (Stdlib.String.sub raw middle (len - middle))) in
    check "iter" (Byte_string.to_string packed = raw);
    check "case" (via_case packed = raw);
    check "extracted equality" (Bytestring.String.eqb packed (Byte_string.of_string raw));
    check "extracted length" (Shell.int_of_nat (Bytestring.String.length packed) = len);
    let prefix = Stdlib.String.sub raw 0 middle in
    check "extracted prefix" (Bytestring.String.prefix (Byte_string.of_string prefix) packed);
    check "extracted ordering" (Bytestring.String.compare packed (Byte_string.of_string raw) = Datatypes.Eq);
    check "extracted reverse" (Byte_string.to_string (Bytestring.String.rev Byte_string.empty packed) =
      Stdlib.String.init len (fun i -> raw.[len - i - 1]));
    let start = Random.State.int random (len + 10) and count = Random.State.int random 200 in
    let expected = if start >= len then "" else Stdlib.String.sub raw start (min count (len - start)) in
    check "extracted substring" (Byte_string.to_string (Bytestring.String.substring (nat start) (nat count) packed) = expected)
  done;
  let left = ref Byte_string.empty in
  for _ = 1 to 100000 do left := Byte_string.append !left (Byte_string.of_string "a") done;
  check "deep concatenation" (via_case !left = Stdlib.String.make 100000 'a');
  let path = Filename.temp_file "rocq4all-runtime-test-" "" in
  Fun.protect ~finally:(fun () -> Sys.remove path) (fun () ->
    let raw = Stdlib.String.init 256 Char.chr in
    Out_channel.with_open_bin path (fun oc -> output_string oc raw);
    let snapshot = Byte_string.read_snapshot path in
    Out_channel.with_open_bin path (fun oc -> output_string oc "replacement");
    check "immutable snapshot" (via_case snapshot = raw);
    Out_channel.with_open_bin path (fun _ -> ());
    check "empty input" (Byte_string.to_string (Byte_string.read_snapshot path) = "");
    Out_channel.with_open_bin path (fun oc -> for _ = 1 to 256 do output_string oc (Stdlib.String.make 65536 'x') done);
    let large = Byte_string.read_snapshot path in
    check "mapped representation" (match large with Byte_string.Slice (Byte_string.Mapped _, 0, 16777216) -> true | _ -> false);
    check "mapped tail" (Byte_string.case (fun () -> false) (fun c tail -> c = 'x' &&
      match tail with Byte_string.Slice (Byte_string.Mapped _, 1, 16777215) -> true | _ -> false) large));
  print_endline "PASS compact bytestring runtime (1001 samples, deep concatenation, immutable mapped input)"
