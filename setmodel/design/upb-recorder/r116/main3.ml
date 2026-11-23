(* run 114 recorder driver.  argv1 = cert file (lines "pr a | pr b"), argv2 = optional comma list of j.
   The born table is built under orc_f (prepf).  Each conjunct j is run with oracle
   refl || cert; with RECALL=1, uncertified queries answer true (to collect the maximal query set). *)
open Datatypes
let rec ion = function O -> 0 | S n -> 1 + ion n
let rec non n = if n = 0 then O else S (non (n - 1))
let lvl = function
  | Universes.Level.Rocq_lzero -> "Level.lzero"
  | Universes.Level.Rocq_level s -> "Level.level \"" ^ Byte_string.to_string s ^ "\""
  | Universes.Level.Rocq_lvar n -> "Level.lvar " ^ string_of_int (ion n)
let pr s = match Rec3.srt s with
  | (O, _) -> "sProp" | (S O, _) -> "sSProp"
  | (_, l) -> "mk [" ^ Stdlib.String.concat "; " (Stdlib.List.map (fun (l, n) -> "(" ^ lvl l ^ ", " ^ string_of_int (ion n) ^ ")") l) ^ "]"
let mem tbl s s' = Stdlib.List.exists (fun (a, b) -> Rec3.seqb a s && Rec3.seqb b s') tbl
let read_lines f = try let ic = open_in f in let rec go acc = match input_line ic with l -> go (l :: acc) | exception End_of_file -> close_in ic; Stdlib.List.rev acc in go [] with _ -> []
let key a b = pr a ^ " | " ^ pr b
let names = [|"closure";"allb_k";"ctors_lead";"ctors_red";"cons_k";"keyb_k";"copies_valid";"capb_Le";"recb_capsclosed";"origs";"GUE";"args_Le";"allb";"ctorsb";"keyb";"consb"|]
let () =
  let cert = Hashtbl.create 97 in
  let fls = Hashtbl.create 97 in
  Stdlib.List.iter (fun l -> Hashtbl.replace cert l ()) (read_lines Sys.argv.(1));
  (match Sys.getenv_opt "FALSEF" with Some f -> Stdlib.List.iter (fun l -> Hashtbl.replace fls l ()) (read_lines f) | None -> ());
  let only = if Array.length Sys.argv > 2 then Some (Stdlib.List.map int_of_string (Stdlib.String.split_on_char ',' Sys.argv.(2))) else None in
  let recall = Sys.getenv_opt "RECALL" = Some "1" in
  let intab s s' = Rec3.seqb s s' || Hashtbl.mem cert (key s s') in
  let ans s s' = intab s s' || (recall && not (Hashtbl.mem fls (key s s'))) in
  let q = ref [] in
  let ru f s s' = (if not (mem !q s s') then q := (s, s') :: !q); f s s' in
  let t0 = Unix.gettimeofday () in
  match Rec3.prepf with
  | None -> print_endline "PREP NONE"
  | Some p ->
    Printf.printf "PREP ntab %d (%.0fs)\n%!" (ion (Rec3.ntab p)) (Unix.gettimeofday () -. t0);
    let il l = Stdlib.String.concat " " (Stdlib.List.map (fun n -> string_of_int (ion n)) l) in
    let bs l = Stdlib.String.concat "" (Stdlib.List.map (fun b -> if b then "1" else "0") l) in
    (match Sys.getenv_opt "DIAG" with
     | Some "cv" -> let ((a, b), c) = Rec3.cvdg p in
       Printf.printf "CV capsok [%s]\n" (il a);
       Stdlib.List.iter (fun (i, l) -> Printf.printf "CV capsbody %d ctors [%s]\n" (ion i) (il l)) b;
       Stdlib.List.iter (fun (i, l) -> Printf.printf "CV copy %d ctors [%s]\n" (ion i) (il l)) c;
       Printf.printf "DEFMOV %s\n%!" (match Rec3.defmov with Some true -> "true" | Some false -> "false" | None -> "none")
     | Some s when Stdlib.String.length s > 4 && Stdlib.String.sub s 0 4 = "arg:" ->
       let only = Stdlib.List.map (fun x -> non (int_of_string x)) (Stdlib.String.split_on_char ',' (Stdlib.String.sub s 4 (Stdlib.String.length s - 4))) in
       let intab0 s s' = Rec3.seqb s s' || Hashtbl.mem cert (key s s') in
       Stdlib.List.iter (fun (n, (c, (t1, t2))) -> Printf.printf "ARG %d code %d tmpl [%s] strip [%s]\n%!" (ion n) (ion c) (bs t1) (bs t2))
         (Rec3.argdgu p only (fun s s' -> intab0 s s' || (recall && not (Hashtbl.mem fls (key s s')))))
     | Some s when Stdlib.String.length s > 3 && Stdlib.String.sub s 0 3 = "fv:" ->
       let only = Stdlib.List.map (fun x -> non (int_of_string x)) (Stdlib.String.split_on_char ',' (Stdlib.String.sub s 3 (Stdlib.String.length s - 3))) in
       Stdlib.List.iter (fun ((i, nm), cs) -> Printf.printf "FV copy %d %s\n" (ion i) (Byte_string.to_string nm);
         Stdlib.List.iter (fun (cn, l) -> Printf.printf "  ctor %s: %s\n" (Byte_string.to_string cn)
           (Stdlib.String.concat "; " (Stdlib.List.map (fun (f, (c, k)) -> Printf.sprintf "f%d code %d %s" (ion f) (ion c) (Byte_string.to_string k)) l))) cs) (Rec3.fvdg p only);
       print_string "%!"
     | Some s when Stdlib.String.length s > 3 && Stdlib.String.sub s 0 3 = "pr:" ->
       let lst x = Stdlib.List.map (fun x -> non (int_of_string x)) (Stdlib.String.split_on_char ',' x) in
       (match Stdlib.String.split_on_char '/' (Stdlib.String.sub s 3 (Stdlib.String.length s - 3)) with
        | [a; c] ->
          Stdlib.List.iter (fun (n, l) -> Printf.printf "PRARG %d\n" (ion n); Stdlib.List.iter (fun x -> Printf.printf "   %s\n" (Byte_string.to_string x)) l) (Rec3.argtu p (lst a) ans);
          Stdlib.List.iter (fun (n, l) -> Printf.printf "PRCOPY %d\n" (ion n); Stdlib.List.iter (fun x -> Printf.printf "   %s\n" (Byte_string.to_string x)) l) (Rec3.fvtu p (lst c))
        | _ -> ()); print_string ""; flush stdout
     | Some "keys" ->
       Stdlib.List.iter (fun (e, (n, (na, (r, (d, t))))) -> Printf.printf "KEY %d %s nargs %d r11 %d dgo %d tel %b\n" (ion e) (Byte_string.to_string n) (ion na) (ion r) (ion d) t)
         (Rec3.keysu p ans); flush stdout
     | Some s when Stdlib.String.length s > 3 && Stdlib.String.sub s 0 3 = "t2:" ->
       let only = Stdlib.List.map (fun x -> non (int_of_string x)) (Stdlib.String.split_on_char ',' (Stdlib.String.sub s 3 (Stdlib.String.length s - 3))) in
       Stdlib.List.iter (fun (n, l) -> Printf.printf "T2ENTRY %d\n" (ion n); Stdlib.List.iter (fun x -> Printf.printf "   %s\n" (Byte_string.to_string x)) l) (Rec3.t2u p only ans); flush stdout
     | Some s when Stdlib.String.length s > 3 && Stdlib.String.sub s 0 3 = "t4:" ->
       let only = Stdlib.List.map (fun x -> non (int_of_string x)) (Stdlib.String.split_on_char ',' (Stdlib.String.sub s 3 (Stdlib.String.length s - 3))) in
       Stdlib.List.iter (fun (n, l) -> Printf.printf "T4ENTRY %d\n" (ion n); Stdlib.List.iter (fun x -> Printf.printf "   %s\n" (Byte_string.to_string x)) l) (Rec3.t4u p only ans); flush stdout
     | Some s when Stdlib.String.length s > 4 && Stdlib.String.sub s 0 4 = "occ:" ->
       let w = int_of_string (Stdlib.String.sub s 4 (Stdlib.String.length s - 4)) in
       let pr tag l = Stdlib.List.iter (fun (c, fl) -> Stdlib.List.iter (fun (i, os) -> Stdlib.List.iter (fun o ->
         Printf.printf "%s %s arg %d\n   %s\n" tag (Byte_string.to_string c) (ion i) (Byte_string.to_string o)) os) fl) l in
       pr "OCCB" (Rec3.occu p (non (w mod 10))); if w >= 10 then pr "OCC0" (Rec3.occ0 (non (w mod 10))); flush stdout
     | Some "cf" ->
       Stdlib.List.iter (fun (e, (a, c)) -> Printf.printf "CF entry %d none %d Le %d\n" (ion e) (ion a) (ion c))
         (Rec3.cffu p ans); flush stdout
     | _ -> ());
    let unc l = Stdlib.List.filter (fun (a, b) -> not (intab a b)) l in
    let fs l = Stdlib.String.concat " " (Stdlib.List.map (fun n -> string_of_int (ion n)) l) in
    let js = match only with Some l -> l | None -> Stdlib.List.init (Array.length names) (fun i -> i) in
    let allun = ref [] in
    Stdlib.List.iter (fun j ->
      q := []; let t = Unix.gettimeofday () in
      let r = Rec3.chku p (non j) (ru ans) in
      let un = unc (Stdlib.List.rev !q) in
      Printf.printf "C %d %s: fails [%s] queries %d uncert %d (%.1fs)\n%!" j names.(j) (fs r) (Stdlib.List.length !q) (Stdlib.List.length un) (Unix.gettimeofday () -. t);
      Stdlib.List.iter (fun (a, b) -> Printf.printf "UQ %d %s\n" j (key a b); if not (mem !allun a b) then allun := (a, b) :: !allun) un) js;
    Printf.printf "TOTAL uncert distinct %d\n" (Stdlib.List.length !allun);
    Stdlib.List.iter (fun (a, b) -> Printf.printf "ALLUN %s\n" (key a b)) (Stdlib.List.rev !allun)
