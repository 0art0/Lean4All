open Datatypes
let rec ion = function O -> 0 | S n -> 1 + ion n
let lvl = function
  | Universes.Level.Rocq_lzero -> "Level.lzero"
  | Universes.Level.Rocq_level s -> "Level.level \"" ^ Byte_string.to_string s ^ "\""
  | Universes.Level.Rocq_lvar n -> "Level.lvar " ^ string_of_int (ion n)
let pr s = match X2.srt s with
  | (O, _) -> "sProp" | (S O, _) -> "sSProp"
  | (_, l) -> "mk [" ^ Stdlib.String.concat "; " (Stdlib.List.map (fun (l, n) -> "(" ^ lvl l ^ ", " ^ string_of_int (ion n) ^ ")") l) ^ "]"
let mem tbl s s' = Stdlib.List.exists (fun (a, b) -> X2.seqb a s && X2.seqb b s') tbl
let read_lines f = try let ic = open_in f in let rec go acc = match input_line ic with l -> go (l :: acc) | exception End_of_file -> close_in ic; Stdlib.List.rev acc in go [] with _ -> []
let key a b = pr a ^ " | " ^ pr b
let () =
  let ok115, f15 = X2.tabs in
  let cert = Hashtbl.create 97 in
  Stdlib.List.iter (fun l -> Hashtbl.replace cert l ()) (read_lines Sys.argv.(1));
  let intab s s' = X2.seqb s s' || mem ok115 s s' || Hashtbl.mem cert (key s s') in
  match X2.mkprep () with
  | None -> print_endline "PREP NONE"
  | Some p ->
    let run name f =
      let q = ref [] in
      let u s s' = (if not (mem !q s s') then q := (s, s') :: !q); f s s' in
      let res = X2.runp p u in
      let args = Stdlib.List.concat_map (fun (e, l) -> Stdlib.List.map (fun (i, b) -> (ion e, ion i, b)) l) res in
      let fails = Stdlib.List.filter_map (fun (e, i, b) -> if b then None else Some (e, i)) args in
      let allp = Stdlib.List.length (Stdlib.List.filter (fun (_, l) -> Stdlib.List.for_all snd l) res) in
      (fails, allp, Stdlib.List.rev !q) in
    let fs l = Stdlib.String.concat " " (Stdlib.List.map (fun (e, i) -> Printf.sprintf "%d/%d" e i) l) in
    let (f0, a0, q0) = run "alltrue" (fun _ _ -> true) in
    let (f1, a1, q1) = run "tab" intab in
    Printf.printf "alltrue fail %d allpass %d\ntab fail %d allpass %d\nFAIL %s\n" (Stdlib.List.length f0) a0 (Stdlib.List.length f1) a1 (fs f1);
    let un = ref [] in
    Stdlib.List.iter (fun (a, b) -> if not (intab a b) && not (mem !un a b) then un := (a, b) :: !un) (q0 @ q1);
    let un = Stdlib.List.rev !un in
    Stdlib.List.iter (fun (a, b) -> Printf.printf "QTAB-UNCERT %s\n" (key a b)) (Stdlib.List.filter (fun (a, b) -> not (intab a b)) q1);
    Printf.printf "uncertified queried pairs %d\n%!" (Stdlib.List.length un);
    let (f2, a2, _) = run "tab+U" (fun s s' -> intab s s' || mem un s s') in
    Printf.printf "tab+U fail %d allpass %d FAIL %s\n%!" (Stdlib.List.length f2) a2 (fs f2);
    Stdlib.List.iteri (fun j (a, b) ->
      let (fj, _, _) = run "drop" (fun s s' -> intab s s' || (mem un s s' && not (X2.seqb s a && X2.seqb s' b))) in
      let nw = Stdlib.List.filter (fun x -> not (Stdlib.List.mem x f2)) fj in
      Printf.printf "NEED %d [%s] by %s\n%!" j (key a b) (fs nw)) un
