(* Distributed under the terms of the MIT license. *)
let checks = ref 0
let reference name = Kernames.MPfile [], LeanQuotient.render_name name
let check name =
  let expected = reference name in
  for _ = 0 to 2 do
    assert (Kernames.Kername.eqb expected (LeanTranslate.name_key name));
    incr checks
  done
let cons raw =
  let value = ref Byte_string.empty in
  for i = String.length raw - 1 downto 0 do
    value := Byte_string.Cons (raw.[i], !value)
  done;
  !value
let () =
  let live = ref [] in
  for i = 0 to 12000 do
    let raw = Printf.sprintf "common-prefix-\000\"\\\255-%d" i in
    let name = [LeanQuotient.NStr (Byte_string.of_string "Root");
      LeanQuotient.NStr (Byte_string.of_string raw);
      LeanQuotient.NNum (NatLit.to_N (Z.of_int (i mod 19)))] in
    check name; live := name :: !live;
    check [LeanQuotient.NStr (Byte_string.of_string "Root");
      LeanQuotient.NStr (cons raw);
      LeanQuotient.NNum (NatLit.to_N (Z.of_int (i mod 19)))];
    if i mod 317 = 0 then Gc.full_major ()
  done;
  Stdlib.List.iter check !live;
  check []; check [LeanQuotient.NStr Byte_string.empty];
  check [LeanQuotient.NNum (NatLit.to_N (Z.shift_left Z.one 256))];
  (* Same physical key reuses the supplied, exact computation even across GC. *)
  let name = [LeanQuotient.NStr (Byte_string.of_string "sharing-probe")] in
  let calls = ref 0 in
  let compute () = incr calls; reference name in
  let first = Lean_name_key_cache.share name compute in
  Gc.full_major ();
  let second = Lean_name_key_cache.share name compute in
  assert (!calls = 1 && first == second);
  (* A finite global bound also applies when every old key stays reachable. *)
  for i = 0 to 9000 do
    let n = [LeanQuotient.NStr (Byte_string.of_string ("eviction-" ^ string_of_int i))] in
    live := n :: !live;
    ignore (Lean_name_key_cache.share n (fun () -> reference n))
  done;
  assert (Kernames.Kername.eqb first (Lean_name_key_cache.share name compute));
  assert (!calls = 2);
  (* Neither the weak table nor the recent lane retains a dead name object. *)
  let weak_probe () =
    let name = [LeanQuotient.NStr (Byte_string.of_string "weak-probe")] in
    let weak = Weak.create 1 in Weak.set weak 0 (Some name);
    ignore (Lean_name_key_cache.share name (fun () -> reference name)); weak in
  let weak = weak_probe () in Gc.full_major (); Gc.full_major ();
  assert (Weak.get weak 0 = None);
  Printf.printf "PASS Lean name-key cache (%d reference/representation comparisons, sharing, bounded live keys, GC)\n%!" !checks

let () =
  let open Kernames in
  let bytes = Byte_string.of_string in
  let direct = MPfile [bytes "LeanDirect"] in
  let recursive = MPdot (direct, bytes "Rec") in
  let other = MPfile [bytes "Other"] in
  let a = direct, bytes "a\000b" in
  let b = recursive, bytes "a\000b" in
  let c = other, bytes "a\000b" in
  let missing = direct, bytes "missing" in
  let keys = [a; b; c; missing] in
  let check set =
    Stdlib.List.iter
      (fun key -> assert (Lean_done_index.mem key set = KernameSet.mem key set))
      keys in
  let empty = KernameSet.empty in
  Lean_done_index.with_scope (fun () ->
    let first = Lean_done_index.add a empty in
    let sibling = Lean_done_index.add b empty in
    let latest = Lean_done_index.add b first in
    let latest = Lean_done_index.add a latest in
    let latest = Lean_done_index.add c latest in
    Stdlib.List.iter check [empty; first; sibling; latest];
    (try
       Lean_done_index.with_scope (fun () ->
         check latest;
         check (Lean_done_index.add b empty);
         raise Exit)
     with Exit -> ());
    check latest;
    check (Lean_done_index.add missing latest));
  check empty;
  Printf.printf "PASS completed-name index (persistent roots, paths, duplicates and nested scope restoration)\n%!"
