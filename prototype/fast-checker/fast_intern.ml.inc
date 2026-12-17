(* A bounded probe sequence. Collisions beyond the probe limit use
   the same exact equality in a separate overflow table. *)
let cached_slot_count = 1 lsl 21
let cached_slot_mask = cached_slot_count - 1
let cached_slots = Weak.create cached_slot_count
let cached_hashes = Array.make cached_slot_count (-1)
let cached_clear () =
  Weak.fill cached_slots 0 cached_slot_count None;
  Array.fill cached_hashes 0 cached_slot_count (-1);
  CachedExactTerms.clear cached_intern_table;
  cached_intern_writes := 0;
  incr cached_intern_clears

let cached_intern_exact node =
  let h = cached_hash node in
  let first = (h lxor (h lsr 21) lxor (h lsr 42)) land cached_slot_mask in
  let insert i =
    let i = if !cached_intern_writes >= cached_intern_limit then
      (cached_clear (); first) else i in
    if i < 0 then CachedExactTerms.add cached_intern_table node
    else (cached_hashes.(i) <- h; Weak.set cached_slots i (Some node));
    incr cached_intern_writes;
    node in
  let rec search i left =
    if left = 0 then
      match CachedExactTerms.find_opt cached_intern_table node with
      | Some existing -> existing
      | None -> insert (-1)
    else
      let code = cached_hashes.(i) in
      if code = -1 then insert i
      else if code <> h then search ((i+1) land cached_slot_mask) (left-1)
      else match Weak.get cached_slots i with
        | Some existing when cached_same_node node existing -> existing
        | _ -> search ((i+1) land cached_slot_mask) (left-1)
  in search first 24
