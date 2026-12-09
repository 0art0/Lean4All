(* Trusted extraction representation of bytestring.String.t. Input slices
   share immutable storage; taking a tail never copies the remaining bytes.
   Cons and concatenation also represent strings built by extracted code. *)
type file_block = {
  buffer : bytes;
  mutable first : int;
}

type buffered_file = {
  fd : Unix.file_descr;
  size : int;
  blocks : file_block array;
}

let block_size = 16384

type storage =
  | Native of string
  | Mapped of (char, Bigarray.int8_unsigned_elt, Bigarray.c_layout) Bigarray.Array1.t
  | Buffered of buffered_file
type t = Empty | Slice of storage * int * int | Cons of char * t | Cat of t * t
let empty = Empty

let buffered_block file i =
  let block_index = i / block_size in
  let block = file.blocks.(block_index mod Array.length file.blocks) in
  let first = block_index * block_size in
  if block.first <> first then begin
    let count = min block_size (file.size - first) in
    ignore (Unix.lseek file.fd first Unix.SEEK_SET);
    let rec read offset =
      if offset < count then
        let n = Unix.read file.fd block.buffer offset (count - offset) in
        if n = 0 then raise (Sys_error "short read of input snapshot")
        else read (offset + n)
    in
    read 0;
    block.first <- first
  end;
  block

let buffered_get file i =
  let block = buffered_block file i in
  Bytes.get block.buffer (i - block.first)

let get s i = match s with
  | Native s -> Stdlib.String.get s i
  | Mapped a -> Bigarray.Array1.get a i
  | Buffered file -> buffered_get file i

(* Generated kernel names are assembled from short strings. Keep them
   contiguous, so repeated name comparisons do not walk and allocate rope
   cursors. Fixed limits bound construction work; larger strings retain shared
   tails and concatenation nodes. No comparison cache retains input strings. *)
let short_cons_limit = 64
let short_append_limit = 1024
let cons (c, s) = match s with
  | Empty -> Slice (Native (Stdlib.String.make 1 c), 0, 1)
  | Slice (Native raw, off, len) when len < short_cons_limit ->
      let result = Bytes.create (len + 1) in
      Bytes.set result 0 c;
      Bytes.blit_string raw off result 1 len;
      Slice (Native (Bytes.unsafe_to_string result), 0, len + 1)
  | _ -> Cons (c, s)
let short_length value =
  let rec loop n = function
    | Empty -> Some n
    | Cons (_, tail) ->
        if n = short_append_limit then None else loop (n + 1) tail
    | Slice (_, _, len) ->
        if len <= short_append_limit - n then Some (n + len) else None
    | Cat _ -> None
  in loop 0 value
let copy_short destination position value =
  let rec copy i = function
    | Empty -> ()
    | Cons (c, tail) -> Bytes.set destination i c; copy (i + 1) tail
    | Slice (Native raw, off, len) ->
        Bytes.blit_string raw off destination i len
    | Slice (storage, off, len) ->
        for j = 0 to len - 1 do
          Bytes.set destination (i + j) (get storage (off + j))
        done
    | Cat _ -> assert false (* [short_length] excludes this case. *)
  in copy position value
let append a b = match a, b with
  | Empty, _ -> b
  | _, Empty -> a
  | _ ->
      match short_length a, short_length b with
      | Some na, Some nb when na + nb <= short_append_limit ->
          let result = Bytes.create (na + nb) in
          copy_short result 0 a;
          copy_short result na b;
          Slice (Native (Bytes.unsafe_to_string result), 0, na + nb)
      | _ -> Cat (a, b)
let of_string s = if Stdlib.String.length s = 0 then Empty else Slice (Native s, 0, Stdlib.String.length s)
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
let compare a b = match a, b with
  | Slice (Native sa, 0, na), Slice (Native sb, 0, nb)
      when na = Stdlib.String.length sa && nb = Stdlib.String.length sb ->
      Stdlib.String.compare sa sb
  | _ -> compare_lists [a] [b]
let eqb a b = compare a b = 0
let iter_parts on_char on_slice s =
  let rec loop pending = function
    | Empty -> next pending
    | Cons (c, tail) -> on_char c; loop pending tail
    | Cat (a, b) -> loop (b :: pending) a
    | Slice (storage, off, len) -> on_slice storage off len; next pending
  and next = function
    | [] -> ()
    | head :: tail -> loop tail head
  in loop [] s

let to_string = function
  | Empty -> ""
  | Slice (Native raw, 0, len) when len = Stdlib.String.length raw -> raw
  | Slice (Native raw, off, len) -> Stdlib.String.sub raw off len
  | Slice (storage, off, len) ->
      Stdlib.String.init len (fun i -> get storage (off + i))
  | s ->
      (* Count fragments first, then allocate the flat result exactly once.
         Native/mapped slices contribute their length without scanning bytes. *)
      let length = ref 0 in
      let add_length len =
        if len > Sys.max_string_length - !length then
          invalid_arg "Byte_string.to_string: string too large";
        length := !length + len
      in
      iter_parts (fun _ -> add_length 1) (fun _ _ len -> add_length len) s;
      let result = Bytes.create !length and position = ref 0 in
      iter_parts (fun c -> Bytes.set result !position c; incr position)
        (fun storage off len ->
        match storage with
        | Native raw ->
            Bytes.blit_string raw off result !position len;
            position := !position + len
        | storage ->
            for i = 0 to len - 1 do
              Bytes.set result (!position + i) (get storage (off + i))
            done;
            position := !position + len) s;
      Bytes.unsafe_to_string result

(* Write whole native slices directly and coalesce small rope fragments into
   bounded chunks. Never materialize the complete rope or mapped input. *)
let output oc = function
  | Empty -> ()
  | Slice (Native raw, off, len) -> output_substring oc raw off len
  | s ->
      let capacity = 65536 in
      let scratch = ref None and used = ref 0 in
      let buffer () = match !scratch with
        | Some bytes -> bytes
        | None -> let bytes = Bytes.create capacity in scratch := Some bytes; bytes
      in
      let flush () = if !used > 0 then begin
        Stdlib.output oc (buffer ()) 0 !used; used := 0
      end in
      iter_parts (fun c ->
        Bytes.set (buffer ()) !used c;
        incr used;
        if !used = capacity then flush ()) (fun storage off len ->
          match storage with
          | Native raw when len >= capacity ->
              flush (); output_substring oc raw off len
          | Native raw ->
              let position = ref off and remaining = ref len in
              while !remaining > 0 do
                let count = min !remaining (capacity - !used) in
                Bytes.blit_string raw !position (buffer ()) !used count;
                used := !used + count;
                position := !position + count;
                remaining := !remaining - count;
                if !used = capacity then flush ()
              done
          | storage ->
              let position = ref off and remaining = ref len in
              while !remaining > 0 do
                let count = min !remaining (capacity - !used) in
                let bytes = buffer () in
                for i = 0 to count - 1 do
                  Bytes.set bytes (!used + i) (get storage (!position + i))
                done;
                used := !used + count;
                position := !position + count;
                remaining := !remaining - count;
                if !used = capacity then flush ()
              done) s;
      flush ()

(* Copy into an unlinked private snapshot before mapping: validation and
   diagnostics must see the same bytes even if INPUT or OUTPUT is rewritten.
   The temporary file and descriptors are removed on every exit path. *)
let with_snapshot path f =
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
      Sys.remove temp;
      f fd (Unix.fstat fd).Unix.st_size))

let read_snapshot path =
  with_snapshot path (fun fd len ->
    if len = 0 then Empty else
      Slice (Mapped (Bigarray.array1_of_genarray
        (Unix.map_file fd Bigarray.char Bigarray.c_layout false [|len|])), 0, len))

(* Buffered snapshots keep random access to the validated source without
   mapping all the file's pages into the checker. Slices borrow the descriptor. *)
let with_buffered_snapshot path f =
  with_snapshot path (fun fd size ->
    let blocks = Array.init 64 (fun _ -> { buffer = Bytes.create block_size; first = -1 }) in
    let file = { fd; size; blocks } in
    let source = if size = 0 then Empty else Slice (Buffered file, 0, size) in
    f source)

(* Borrow a chunk only until the next access to the snapshot. *)
let with_buffered_chunk source scan =
  match source with
  | Slice (Buffered file, offset, length) ->
      let block = buffered_block file offset in
      let start = offset - block.first in
      let stop = min block_size (start + length) in
      let next = scan block.buffer start stop in
      let consumed = next - start in
      if consumed < 0 || next > stop then invalid_arg "snapshot chunk cursor";
      if consumed = 0 then source
      else if consumed = length then Empty
      else Slice (Buffered file, offset + consumed, length - consumed)
  | _ -> source

(* A line that crosses the end of its snapshot block is copied into [scratch]
   and its length, newline included, is returned. The result is -1 when the
   line ends in the block where it starts, when it does not fit in [scratch],
   when no newline follows, or when [source] is not a snapshot slice. *)
let straddling_line source scratch =
  match source with
  | Slice (Buffered file, offset, length) ->
      let limit = min length (Bytes.length scratch) in
      let rec copy position used =
        if used = limit then -1
        else
          let block = buffered_block file position in
          let start = position - block.first in
          let stop = min block_size (start + (limit - used)) in
          let rec find i =
            if i = stop then -1
            else if Bytes.unsafe_get block.buffer i = '\n' then i
            else find (i + 1) in
          let found = find start in
          if found >= 0 && used = 0 then -1
          else
            let count = (if found < 0 then stop else found + 1) - start in
            Bytes.blit block.buffer start scratch used count;
            if found >= 0 then used + count
            else copy (position + count) (used + count) in
      copy offset 0
  | _ -> -1

let advance source count =
  match source with
  | Slice (storage, offset, length) when 0 <= count && count < length ->
      Slice (storage, offset + count, length - count)
  | Slice (_, _, length) when count = length -> Empty
  | _ -> invalid_arg "Byte_string.advance"
