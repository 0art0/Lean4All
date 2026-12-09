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

(* Compare every storage shape against logical native bytes, including the
   original rope walker. Build raw Cons/Cat nodes so fallback paths remain
   exercised even when short-string construction chooses native storage. *)
let representations raw =
  let n = Stdlib.String.length raw in
  let cons = ref Byte_string.Empty in
  let left = ref Byte_string.Empty and right = ref Byte_string.Empty in
  for i = n - 1 downto 0 do
    cons := Byte_string.Cons (raw.[i], !cons);
    right := Byte_string.Cat (Byte_string.of_string (Stdlib.String.make 1 raw.[i]), !right)
  done;
  for i = 0 to n - 1 do
    left := Byte_string.Cat (!left, Byte_string.of_string (Stdlib.String.make 1 raw.[i]))
  done;
  let padded = "padding" ^ raw ^ "tail" in
  let slice = if n = 0 then Byte_string.Empty else
    Byte_string.Slice (Byte_string.Native padded, 7, n) in
  let mapped = Bigarray.Array1.create Bigarray.char Bigarray.c_layout (n + 5) in
  Stdlib.String.iteri (fun i c -> Bigarray.Array1.set mapped (i + 2) c) raw;
  let mapped = if n = 0 then Byte_string.Empty else
    Byte_string.Slice (Byte_string.Mapped mapped, 2, n) in
  [Byte_string.of_string raw; !cons; !left; !right; slice; mapped]

let () =
  let sign x = if x = 0 then 0 else if x < 0 then -1 else 1 in
  let checks = ref 0 in
  let compare_and_build a b =
    incr checks;
    let sa = Byte_string.to_string a and sb = Byte_string.to_string b in
    let expected = sign (Stdlib.String.compare sa sb) in
    check "native ordering" (sign (Byte_string.compare a b) = expected);
    check "rope ordering" (sign (Byte_string.compare_lists [a] [b]) = expected);
    check "native equality" (Byte_string.eqb a b = (expected = 0));
    let joined = Byte_string.append a b in
    check "append bytes" (Byte_string.to_string joined = sa ^ sb);
    check "append elimination" (via_case joined = sa ^ sb);
    let c = Char.chr (!checks mod 256) in
    let prepended = Byte_string.cons (c, a) in
    check "cons bytes" (Byte_string.to_string prepended = Stdlib.String.make 1 c ^ sa);
    check "cons elimination" (via_case prepended = Stdlib.String.make 1 c ^ sa)
  in
  let compare_forms a b =
    let aa = representations a and bb = representations b in
    Stdlib.List.iter (fun x -> Stdlib.List.iter (compare_and_build x) bb) aa
  in
  let random = Random.State.make [|20261117|] in
  for i = 0 to 1600 do
    let n = Random.State.int random 180 in
    let a = Stdlib.String.init n (fun _ -> Char.chr (Random.State.int random 256)) in
    let b = match i mod 5 with
      | 0 -> a
      | 1 -> a ^ "x"
      | 2 -> if n = 0 then "" else Stdlib.String.sub a 0 (n - 1)
      | _ -> Stdlib.String.init (Random.State.int random 180)
          (fun _ -> Char.chr (Random.State.int random 256)) in
    compare_forms a b;
    if i mod 100 = 0 then Gc.full_major ()
  done;
  Stdlib.List.iter (fun n ->
    let raw = Stdlib.String.init n (fun i -> Char.chr (i mod 256)) in
    compare_forms raw raw;
    compare_forms raw (raw ^ "\000")) [0; 1; 63; 64; 65; 1023; 1024; 1025; 2048];
  let prefix = Stdlib.String.make 120 'a' in
  for i = 0 to 35000 do
    let raw = prefix ^ string_of_int i in
    compare_and_build
      (Byte_string.append (Byte_string.of_string prefix)
        (Byte_string.of_string (string_of_int i))) (Byte_string.of_string raw)
  done;
  check "short generated names are contiguous"
    (match Byte_string.append (Byte_string.of_string "prefix")
      (Byte_string.cons ('x', Byte_string.empty)) with
     | Byte_string.Slice (Byte_string.Native _, 0, 7) -> true | _ -> false);
  let large = Byte_string.of_string (Stdlib.String.make 4096 'x') in
  check "large cons retains its tail"
    (match Byte_string.cons ('a', large) with
     | Byte_string.Cons (_, tail) -> tail == large | _ -> false);
  let suffix = Byte_string.of_string "suffix" in
  check "large concatenation retains both inputs"
    (match Byte_string.append large suffix with
     | Byte_string.Cat (a, b) -> a == large && b == suffix | _ -> false);
  Printf.printf "PASS compact string comparison and construction (%d differential checks)\n%!" !checks

let () =
  let path = Filename.temp_file "rocq4all-string-output-" "" in
  Fun.protect ~finally:(fun () -> Sys.remove path) (fun () ->
    let expected = Buffer.create 4096 and count = ref 0 in
    Out_channel.with_open_bin path (fun oc ->
      let emit raw value =
        incr count;
        check "chunk conversion" (Byte_string.to_string value = raw);
        Buffer.add_string expected raw;
        Byte_string.output oc value
      in
      let random = Random.State.make [|20261118|] in
      for _ = 1 to 200 do
        let raw = Stdlib.String.init (Random.State.int random 500)
          (fun _ -> Char.chr (Random.State.int random 256)) in
        Stdlib.List.iter (emit raw) (representations raw)
      done;
      (* Cross chunk boundaries with nonzero source offsets and alternate
         mapped/native/character segments, including binary delimiters. *)
      Stdlib.List.iter (fun len ->
        let raw = Stdlib.String.init len (fun i -> Char.chr ((i * 37) mod 256)) in
        Stdlib.List.iter (emit raw) (representations raw);
        let mapped = Bigarray.Array1.create Bigarray.char Bigarray.c_layout (len + 9) in
        Stdlib.String.iteri (fun i c -> Bigarray.Array1.set mapped (i + 4) c) raw;
        let middle = if len = 0 then Byte_string.Empty else
          Byte_string.Slice (Byte_string.Mapped mapped, 4, len) in
        let mixed = Byte_string.Cat (Byte_string.of_string "prefix\000",
          Byte_string.Cat (middle, Byte_string.Cons ('\255', Byte_string.of_string "suffix"))) in
        emit ("prefix\000" ^ raw ^ "\255suffix") mixed)
        [0; 1; 4095; 4096; 65535; 65536; 65537; 131073];
      let raw = Stdlib.String.init 100000 (fun i -> Char.chr (i mod 256)) in
      let cons = ref Byte_string.Empty and left = ref Byte_string.Empty
      and right = ref Byte_string.Empty in
      for i = 0 to Stdlib.String.length raw - 1 do
        left := Byte_string.Cat (!left, Byte_string.of_string (Stdlib.String.make 1 raw.[i]));
        let j = Stdlib.String.length raw - i - 1 in
        cons := Byte_string.Cons (raw.[j], !cons);
        right := Byte_string.Cat (Byte_string.of_string (Stdlib.String.make 1 raw.[j]), !right)
      done;
      Stdlib.List.iter (emit raw) [!cons; !left; !right];
      let native = Stdlib.String.init 500 (fun i -> Char.chr (i mod 256)) in
      check "whole native conversion does not copy"
        (Byte_string.to_string (Byte_string.of_string native) == native);
      Gc.full_major ());
    check "binary chunk output"
      (In_channel.with_open_bin path In_channel.input_all = Buffer.contents expected);
    Printf.printf "PASS chunked string conversion/output (%d representation cases, deep ropes, native sharing)\n%!" !count)
let () =
  let pack bytes =
    match Lean_string_runtime.primitive_payload (Byte_string.of_string bytes) with
    | Some packed ->
      check "primitive string preserves bytes" (Pstring.to_string packed = bytes);
      packed
    | None -> failwith "small primitive string exceeded capacity"
  in
  let decode bytes = Lean_string_runtime.literal_payload (pack bytes) in
  check "UTF-8 scalar order"
    (decode "\000A\194\162\226\130\172\244\143\191\191" =
     Some (Stdlib.List.map Z.of_int [0; 65; 0xa2; 0x20ac; 0x10ffff]));
  Stdlib.List.iter (fun bytes -> check "malformed UTF-8 rejected" (decode bytes = None))
    ["\128"; "\192\128"; "\237\160\128"; "\244\144\128\128"; "\226\130"];
  let long = Stdlib.String.make 100_000 'x' in
  check "long UTF-8 payload"
    (match decode long with
     | Some scalars -> Stdlib.List.length scalars = Stdlib.String.length long
     | None -> false)
