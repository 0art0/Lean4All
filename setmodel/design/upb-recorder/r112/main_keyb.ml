open Datatypes
let rec ion = function O -> 0 | S n -> 1 + ion n
let rec non n = if n = 0 then O else S (non (n - 1))
let lvl = function
  | Universes.Level.Rocq_lzero -> "Level.lzero"
  | Universes.Level.Rocq_level s -> "Level.level \"" ^ Byte_string.to_string s ^ "\""
  | Universes.Level.Rocq_lvar n -> "Level.lvar " ^ string_of_int (ion n)
let pr s = match Rec2.srt s with
  | (O, _) -> "sProp" | (S O, _) -> "sSProp"
  | (_, l) -> "mk [" ^ Stdlib.String.concat "; " (Stdlib.List.map (fun (l, n) -> "(" ^ lvl l ^ ", " ^ string_of_int (ion n) ^ ")") l) ^ "]"
let mem tbl s s' = Stdlib.List.exists (fun (a, b) -> Rec2.seqb a s && Rec2.seqb b s') tbl
let read_lines f = try let ic = open_in f in let rec go acc = match input_line ic with l -> go (l :: acc) | exception End_of_file -> close_in ic; Stdlib.List.rev acc in go [] with _ -> []
let key a b = pr a ^ " | " ^ pr b
exception Tmo
let () =
  let ((ok115, c49), c111) = Rec2.tabs in
  let cert = Hashtbl.create 97 in
  Stdlib.List.iter (fun l -> Hashtbl.replace cert l ()) (read_lines Sys.argv.(1));
  let tmo = int_of_string Sys.argv.(2) in
  let intab s s' = Rec2.seqb s s' || mem ok115 s s' || mem c49 s s' || mem c111 s s' || Hashtbl.mem cert (key s s') in
  let q = ref [] in
  let ru f s s' = (if not (mem !q s s') then q := (s, s') :: !q); f s s' in
  Sys.set_signal Sys.sigalrm (Sys.Signal_handle (fun _ -> raise Tmo));
  match Rec2.prepu (if Sys.getenv_opt "PREPALL" = Some "1" then (fun _ _ -> true) else intab) with
  | None -> print_endline "PREP NONE"
  | Some p ->
    let ((((((d, tg), md2), ft), ft2), b), _) = p in
    let ks = NestedMvpBorn.mvp_bkeys b.NestedMvpBornChecks.bsh_T in
    Printf.printf "keys %d\n%!" (Stdlib.List.length ks);
    Stdlib.List.iteri (fun i k ->
      q := []; let t = Unix.gettimeofday () in
      ignore (Unix.alarm tmo);
      let r = try Some (Rec2.keyk (Rec2.orcu (ru intab)) ft ft2 d Rec2.kn tg md2 b k) with Tmo -> None in
      ignore (Unix.alarm 0);
      let un = Stdlib.List.filter (fun (a, b) -> not (intab a b)) (Stdlib.List.rev !q) in
      Printf.printf "K %d: %s queries %d uncert %d (%.1fs)\n%!" i
        (match r with None -> "TIMEOUT" | Some [] -> "ok" | Some l -> "fail@" ^ Stdlib.String.concat "," (Stdlib.List.map (fun n -> string_of_int (ion n)) l))
        (Stdlib.List.length !q) (Stdlib.List.length un) (Unix.gettimeofday () -. t);
      Stdlib.List.iter (fun (a, b) -> Printf.printf "UQ key %d %s\n" i (key a b)) un) ks
