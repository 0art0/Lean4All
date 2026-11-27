open Datatypes
let rec ion = function O -> 0 | S n -> 1 + ion n
let lvl = function
  | Universes.Level.Rocq_lzero -> "Level.lzero"
  | Universes.Level.Rocq_level s -> "Level.level \"" ^ Byte_string.to_string s ^ "\""
  | Universes.Level.Rocq_lvar n -> "Level.lvar " ^ string_of_int (ion n)
let pr s = match Rec138.srt s with
  | (O, _) -> "sProp" | (S O, _) -> "sSProp"
  | (_, l) -> "mk [" ^ Stdlib.String.concat "; " (Stdlib.List.map (fun (l, n) -> "(" ^ lvl l ^ ", " ^ string_of_int (ion n) ^ ")") l) ^ "]"
let mem tbl s s' = Stdlib.List.exists (fun (a, b) -> Rec138.seqb a s && Rec138.seqb b s') tbl
let key a b = pr a ^ " | " ^ pr b
let tab s s' = Rec138.tabu s s'
let bl l = Stdlib.String.concat " " (Stdlib.List.map (fun b -> if b then "T" else "F") l)
let () =
  let t0 = Unix.gettimeofday () in
  let p = Rec138.mkprep () in
  Printf.printf "prep %.1f s\n%!" (Unix.gettimeofday () -. t0);
  let run name f =
    let q = ref [] in
    let u s s' = (if not (mem !q s s') then q := (s, s') :: !q); f s s' in
    let res = Rec138.runp p u in
    Printf.printf "%s: %s (distinct queries %d)\n%!" name (bl res) (Stdlib.List.length !q);
    Stdlib.List.rev !q in
  let q0 = run "alltrue" (fun _ _ -> true) in
  let q1 = run "cert419" tab in
  let un = ref [] in
  Stdlib.List.iter (fun (a, b) -> if not (tab a b) && not (mem !un a b) then un := (a, b) :: !un) (q0 @ q1);
  let un = Stdlib.List.rev !un in
  Stdlib.List.iter (fun (a, b) -> Printf.printf "UNCERT %s\n" (key a b)) un;
  Printf.printf "uncertified %d\n%!" (Stdlib.List.length un);
  let q2 = run "cert419+U" (fun s s' -> tab s s' || mem un s s') in
  Stdlib.List.iter (fun (a, b) -> if not (tab a b) && not (mem un a b) then Printf.printf "NEWQ %s\n" (key a b)) q2
