(* Trusted extraction representation of bytestring.String.t. Input slices
   share immutable storage; taking a tail never copies the remaining bytes.
   Cons and concatenation also represent strings built by extracted code. *)
type storage =
  | Native of string
  | Mapped of (char, Bigarray.int8_unsigned_elt, Bigarray.c_layout) Bigarray.Array1.t
type t = Empty | Slice of storage * int * int | Cons of char * t | Cat of t * t
let empty = Empty
let cons (c, s) = Cons (c, s)
let append a b = match a, b with Empty, _ -> b | _, Empty -> a | _ -> Cat (a, b)
let of_string s = if Stdlib.String.length s = 0 then Empty else Slice (Native s, 0, Stdlib.String.length s)
let get s i = match s with Native s -> Stdlib.String.get s i | Mapped a -> Bigarray.Array1.get a i
let case nil next s =
  let suffix tail pending = match pending with
    | [] -> tail
    | _ -> Stdlib.List.fold_left (fun acc part -> append part acc) Empty (Stdlib.List.rev (tail :: pending))
  in
  let rec descend pending = function
    | Empty -> (match pending with [] -> nil () | s :: rest -> descend rest s)
    | Cons (c, s) -> next c (suffix s pending)
    | Slice (s, off, len) ->
        let tail = if len = 1 then Empty else Slice (s, off + 1, len - 1) in
        next (get s off) (suffix tail pending)
    | Cat (a, b) -> descend (b :: pending) a
  in descend [] s
let iter f s =
  let rec loop = function
    | [] -> ()
    | Empty :: rest -> loop rest
    | Cons (c, s) :: rest -> f c; loop (s :: rest)
    | Cat (a, b) :: rest -> loop (a :: b :: rest)
    | Slice (s, off, len) :: rest ->
        for i = off to off + len - 1 do f (get s i) done; loop rest
  in loop [s]
(* Byte-wise lexicographic comparison and equality, walking both strings in
   lockstep over their slices instead of eliminating them one byte at a
   time: this is the trusted counterpart of [bytestring.String.compare] and
   [eqb], whose extracted definitions would otherwise go through [case]. *)
let rec normalize = function
  | [] -> []
  | Empty :: rest -> normalize rest
  | Cat (a, b) :: rest -> normalize (a :: b :: rest)
  | l -> l
let rec compare_lists xs ys = match normalize xs, normalize ys with
  | [], [] -> 0 | [], _ -> -1 | _, [] -> 1
  | Cons (c, s) :: xr, Cons (d, t) :: yr ->
      let k = Char.compare c d in if k <> 0 then k else compare_lists (s :: xr) (t :: yr)
  | Cons (c, s) :: xr, Slice (st, o, l) :: yr ->
      let k = Char.compare c (get st o) in
      if k <> 0 then k else compare_lists (s :: xr) ((if l = 1 then Empty else Slice (st, o + 1, l - 1)) :: yr)
  | Slice (st, o, l) :: xr, Cons (d, t) :: yr ->
      let k = Char.compare (get st o) d in
      if k <> 0 then k else compare_lists ((if l = 1 then Empty else Slice (st, o + 1, l - 1)) :: xr) (t :: yr)
  | Slice (s1, o1, l1) :: xr, Slice (s2, o2, l2) :: yr ->
      let n = min l1 l2 in
      let rec loop i = if i = n then 0 else
        let k = Char.compare (get s1 (o1 + i)) (get s2 (o2 + i)) in if k <> 0 then k else loop (i + 1) in
      let k = loop 0 in
      if k <> 0 then k else
        compare_lists ((if l1 = n then Empty else Slice (s1, o1 + n, l1 - n)) :: xr)
          ((if l2 = n then Empty else Slice (s2, o2 + n, l2 - n)) :: yr)
  | _, _ -> assert false
let compare a b = compare_lists [a] [b]
let eqb a b = compare a b = 0
let to_string s = let b = Buffer.create 256 in iter (Buffer.add_char b) s; Buffer.contents b
let output oc s = iter (output_char oc) s

(* Copy into an unlinked private snapshot before mapping: validation and
   diagnostics must see the same bytes even if INPUT or OUTPUT is rewritten.
   The temporary file and descriptors are removed on every exit path. *)
let read_snapshot path =
  let temp, oc = Filename.open_temp_file "rocq4all-input-" ".ndjson" in
  Fun.protect ~finally:(fun () -> close_out_noerr oc; try Sys.remove temp with Sys_error _ -> ()) (fun () ->
    In_channel.with_open_bin path (fun ic ->
      let buf = Bytes.create 65536 in
      let rec copy () = let n = input ic buf 0 (Bytes.length buf) in
        if n <> 0 then (Stdlib.output oc buf 0 n; copy ())
      in copy ());
    flush oc;
    let fd = Unix.openfile temp [Unix.O_RDONLY] 0 in
    Fun.protect ~finally:(fun () -> Unix.close fd) (fun () ->
      let len = (Unix.fstat fd).Unix.st_size in
      if len = 0 then Empty else
        Slice (Mapped (Bigarray.array1_of_genarray
          (Unix.map_file fd Bigarray.char Bigarray.c_layout false [|len|])), 0, len)))
