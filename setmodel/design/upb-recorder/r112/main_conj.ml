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
let names = [|"closure";"allb_k";"ctors_lead";"ctors_red";"cons_k";"keyb_k";"copies_valid";"capb_L";"capb_L_noargs";"capb_Le";"recb_capsclosed";"origs";"GU";"args_Le";"args_L";"allb";"ctorsb";"keyb";"consb"|]
let () =
  let ((ok115, c49), c111) = Rec2.tabs in
  let cert = Hashtbl.create 97 in
  Stdlib.List.iter (fun l -> Hashtbl.replace cert l ()) (read_lines Sys.argv.(1));
  let only = if Array.length Sys.argv > 2 then Some (Stdlib.List.map int_of_string (Stdlib.String.split_on_char ',' Sys.argv.(2))) else None in
  let intab s s' = Rec2.seqb s s' || mem ok115 s s' || mem c49 s s' || mem c111 s s' || Hashtbl.mem cert (key s s') in
  let q = ref [] in
  let ru f s s' = (if not (mem !q s s') then q := (s, s') :: !q); f s s' in
  let t0 = Unix.gettimeofday () in
  match Rec2.prepu (if Sys.getenv_opt "PREPALL" = Some "1" then (fun _ _ -> true) else ru intab) with
  | None -> print_endline "PREP NONE"
  | Some p ->
    let unc l = Stdlib.List.filter (fun (a, b) -> not (intab a b)) l in
    Printf.printf "PREP ntab %d queries %d uncert %d (%.0fs)\n%!" (ion (Rec2.ntab p)) (Stdlib.List.length !q) (Stdlib.List.length (unc !q)) (Unix.gettimeofday () -. t0);
    Stdlib.List.iter (fun (a, b) -> Printf.printf "UQ prep %s\n" (key a b)) (unc (Stdlib.List.rev !q));
    let fs l = Stdlib.String.concat " " (Stdlib.List.map (fun n -> string_of_int (ion n)) l) in
    let js = match only with Some l -> l | None -> Stdlib.List.init (Array.length names) (fun i -> i) in
    let allun = ref [] in
    Stdlib.List.iter (fun j ->
      q := []; let t = Unix.gettimeofday () in
      let r = Rec2.chku p (non j) (ru intab) in
      let un = unc (Stdlib.List.rev !q) in
      Printf.printf "C %d %s: fails [%s] queries %d uncert %d (%.1fs)\n%!" j names.(j) (fs r) (Stdlib.List.length !q) (Stdlib.List.length un) (Unix.gettimeofday () -. t);
      Stdlib.List.iter (fun (a, b) -> Printf.printf "UQ %d %s\n" j (key a b); if not (mem !allun a b) then allun := (a, b) :: !allun) un;
      if un <> [] then begin
        let r2 = Rec2.chku p (non j) (fun s s' -> intab s s' || mem un s s') in
        Printf.printf "C+U %d: fails [%s]\n%!" j (fs r2);
        let r3 = Rec2.chku p (non j) (fun _ _ -> true) in
        Printf.printf "C-ALLTRUE %d: fails [%s]\n%!" j (fs r3);
        Stdlib.List.iteri (fun i (a, b) ->
          let rj = Rec2.chku p (non j) (fun s s' -> intab s s' || (mem un s s' && not (Rec2.seqb s a && Rec2.seqb s' b))) in
          let nw = Stdlib.List.filter (fun x -> not (Stdlib.List.mem x r2)) rj in
          if nw <> [] then Printf.printf "NEED %d.%d [%s] by %s\n%!" j i (key a b) (fs nw)) un
      end) js;
    Printf.printf "TOTAL uncert distinct %d\n" (Stdlib.List.length !allun);
    Stdlib.List.iter (fun (a, b) -> Printf.printf "ALLUN %s\n" (key a b)) (Stdlib.List.rev !allun)
