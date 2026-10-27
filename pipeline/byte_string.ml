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
