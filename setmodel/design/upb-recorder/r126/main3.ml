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
  let pq = ref [] in let pcall = ref 0 in
  let prepu = Sys.getenv_opt "PREPU" = Some "1" in
  let kbf = Sys.getenv_opt "KB" = Some "1" in
  match (if prepu then Rec3.prepuk kbf (fun s s' -> incr pcall; (if not (mem !pq s s') then pq := (s, s') :: !pq); ans s s') else Rec3.prepfk kbf) with
  | None -> print_endline "PREP NONE"
  | Some p ->
    Printf.printf "PREP ntab %d (%.0fs)\n%!" (ion (Rec3.ntab p)) (Unix.gettimeofday () -. t0);
    if prepu then begin
      Printf.printf "PREPU oracle calls %d distinct %d\n%!" !pcall (Stdlib.List.length !pq);
      Stdlib.List.iter (fun (a, b) -> if not (intab a b) then Printf.printf "PREPUN %s\n" (key a b)) (Stdlib.List.rev !pq) end;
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
     | Some "cfx" ->
       let qq = ref [] in
       let u s s' = (if not (mem !qq s s') then qq := (s, s') :: !qq); ans s s' in
       let t = Unix.gettimeofday () in
       let r = Rec3.capfxu p u in
       let un = Stdlib.List.filter (fun (a, b) -> not (intab a b)) (Stdlib.List.rev !qq) in
       Printf.printf "CAPX capb_gx_Le: fails [%s] queries %d uncert %d (%.1fs)\n%!" (il r) (Stdlib.List.length !qq) (Stdlib.List.length un) (Unix.gettimeofday () -. t);
       Stdlib.List.iter (fun (a, b) -> Printf.printf "ALLUN %s\n" (key a b)) un;
       Stdlib.List.iter (fun (e, (a, c)) -> Printf.printf "CFX entry %d none %d Le %d\n" (ion e) (ion a) (ion c))
         (Rec3.cffxu p ans); flush stdout
     | Some "l8" ->
       (* run 118: cap with the lead oracle d2-or-d8, keyb reading the table, whole acceptance gul8s *)
       let qq = ref [] in
       let u s s' = (if not (mem !qq s s') then qq := (s, s') :: !qq); ans s s' in
       let fin nm t = let un = Stdlib.List.filter (fun (a, b) -> not (intab a b)) (Stdlib.List.rev !qq) in
         Printf.printf "L8 %s queries %d uncert %d (%.1fs)\n%!" nm (Stdlib.List.length !qq) (Stdlib.List.length un) (Unix.gettimeofday () -. t);
         Stdlib.List.iter (fun (a, b) -> Printf.printf "ALLUN %s\n" (key a b)) un; qq := [] in
       let sel = match Sys.getenv_opt "L8" with Some x -> Stdlib.String.split_on_char ',' x | None -> ["cap"; "cfl"; "keys"; "keysh"; "gul8s"] in
       Stdlib.List.iter (fun w ->
         let t = Unix.gettimeofday () in
         (match w with
          | "cap" -> Printf.printf "L8 cap_lx: fails [%s]\n%!" (il (Rec3.capflu p u))
          | "cfl" -> Stdlib.List.iter (fun (e, (a, c)) -> Printf.printf "CFL entry %d none %d Le %d\n%!" (ion e) (ion a) (ion c)) (Rec3.cfflu p u)
          | "keys" -> Stdlib.List.iter (fun (e, l) -> Printf.printf "KEYS8 key %d failing subchecks [%s]\n%!" (ion e) (il l)) (Rec3.kys8u p u)
          | "keysh" -> Printf.printf "L8 keyb_sh = %b\n%!" (Rec3.keyshu p u)
          | "keys17" -> Stdlib.List.iter (fun (e, l) -> Printf.printf "KEYS17 key %d failing subchecks [%s]\n%!" (ion e) (il l)) (Rec3.kys17u p u)
          | "keys17b" -> Stdlib.List.iter (fun (e, l) -> Printf.printf "KEYS17B key %d failing subchecks [%s]\n%!" (ion e) (il l)) (Rec3.kys17bu p u)
          | "keyshx" -> Printf.printf "L8 keyb_shx = %b\n%!" (Rec3.keyshxu p u)
          | "vdet" -> Stdlib.List.iter (fun (e, l) -> Printf.printf "VDET copy %d codes [%s]\n%!" (ion e) (il l)) (Rec3.vdetu p)
          | "vdiff" -> Printf.printf "L8 vdiff [%s]\n%!" (il (Rec3.vdiffu p))
          | "gul8s" -> Printf.printf "L8 gul8s = %b\n%!" (Rec3.gul8su p u)
          | "cap9" -> Printf.printf "L9 cap9: fails [%s]\n%!" (il (Rec3.capfl9u p u))
          | "cfl9" -> Stdlib.List.iter (fun (e, (a, c)) -> Printf.printf "CFL9 entry %d none %d Le %d\n%!" (ion e) (ion a) (ion c)) (Rec3.cffl9u p u)
          | "ct9" -> Printf.printf "L9 ctors_lead9: fails [%s]\n%!" (il (Rec3.ct9u p u))
          | "ctx9" -> Printf.printf "L9 ctorsb_n3x = %b\n%!" (Rec3.ctx9u p u)
          | "keys9" -> Stdlib.List.iter (fun (e, l) -> Printf.printf "KEYS9 key %d failing subchecks [%s]\n%!" (ion e) (il l)) (Rec3.kys9u p u)
          | "keys9b" -> Stdlib.List.iter (fun (e, l) -> Printf.printf "KEYS9B key %d failing subchecks [%s]\n%!" (ion e) (il l)) (Rec3.kys9bu p u)
          | "keyshg" -> Printf.printf "L9 keyb_shg = %b\n%!" (Rec3.keyshgu p u)
          | "al10" -> Printf.printf "L10 allb10: fails [%s]\n%!" (il (Rec3.al10u p u))
          | "cap10" -> Printf.printf "L10 cap10: fails [%s]\n%!" (il (Rec3.capfl10u p u))
          | "cfl10" -> Stdlib.List.iter (fun (e, (a, c)) -> Printf.printf "CFL10 entry %d none %d Le %d\n%!" (ion e) (ion a) (ion c)) (Rec3.cffl10u p u)
          | "ct10" -> Printf.printf "L10 ctors_lead10: fails [%s]\n%!" (il (Rec3.ct10u p u))
          | "keys10" -> Stdlib.List.iter (fun (e, l) -> Printf.printf "KEYS10 key %d failing subchecks [%s]\n%!" (ion e) (il l)) (Rec3.kys10u p u)
          | "al11" -> Printf.printf "L11 allb11: fails [%s]\n%!" (il (Rec3.al11u p u))
          | "cap11" -> Printf.printf "L11 cap11: fails [%s]\n%!" (il (Rec3.capfl11u p u))
          | "cfl11" -> Stdlib.List.iter (fun (e, (a, c)) -> Printf.printf "CFL11 entry %d none %d Le %d\n%!" (ion e) (ion a) (ion c)) (Rec3.cffl11u p u)
          | "ct11" -> Printf.printf "L11 ctors_lead11: fails [%s]\n%!" (il (Rec3.ct11u p u))
          | "keys11" -> Stdlib.List.iter (fun (e, l) -> Printf.printf "KEYS11 key %d failing subchecks [%s]\n%!" (ion e) (il l)) (Rec3.kys11u p u)
          | "keys11b" -> Stdlib.List.iter (fun (e, l) -> Printf.printf "KEYS11B key %d failing subchecks [%s]\n%!" (ion e) (il l)) (Rec3.kys11bu p u)
          | "ct12" -> Printf.printf "L12 ctors_lead_x2: fails [%s]\n%!" (il (Rec3.ct12u p u))
          | "ct12x" -> Printf.printf "L12 ctors_lead_x (full): fails [%s]\n%!" (il (Rec3.ct12xu p u))
          | "keys12" -> Printf.printf "L12 key_okb_gb (msh_mt): fails [%s]\n%!" (il (Rec3.kys12u p u))
          | "keys12b" -> Printf.printf "L12 key_okb_gb (bsh_mt): fails [%s]\n%!" (il (Rec3.kys12bu p u))
          | "bf12b" -> Stdlib.List.iter (fun (e, (a, (b, c))) -> Printf.printf "BF12B key %d refused_old %d refused_born %d differ %d\n%!" (ion e) (ion a) (ion b) (ion c)) (Rec3.bf12bu p u)
          | "keys10b" -> Stdlib.List.iter (fun (e, l) -> Printf.printf "KEYS10B key %d failing subchecks [%s]\n%!" (ion e) (il l)) (Rec3.kys10bu p u)
          | "gul9" -> Printf.printf "L9 gul9 = %b\n%!" (Rec3.gul9u p u)
          | _ -> ());
         fin w t) sel
     | Some "d8" ->
       (* lead restriction of the cap and per-key allb with the oracle d2-or-d8 *)
       Stdlib.List.iter (fun (nm, f) ->
         let qq = ref [] in
         let u s s' = (if not (mem !qq s s') then qq := (s, s') :: !qq); ans s s' in
         let t = Unix.gettimeofday () in
         let r = f u in
         let un = Stdlib.List.filter (fun (a, b) -> not (intab a b)) (Stdlib.List.rev !qq) in
         Printf.printf "D8 %s: fails [%s] queries %d uncert %d (%.1fs)\n%!" nm (il r) (Stdlib.List.length !qq) (Stdlib.List.length un) (Unix.gettimeofday () -. t);
         Stdlib.List.iter (fun (a, b) -> Printf.printf "ALLUN %s\n" (key a b)) un)
         [("lead_d8", Rec3.ld8u p); ("allb_d8", Rec3.al8u p)]; flush stdout
     | Some s when Stdlib.String.length s > 5 && Stdlib.String.sub s 0 5 = "keyt:" ->
       let a = Stdlib.String.sub s 5 (Stdlib.String.length s - 5) in
       let only = if a = "all" then Stdlib.List.init (ion (Rec3.ntab p)) (fun i -> i) else Stdlib.List.map int_of_string (Stdlib.String.split_on_char ',' a) in
       let subs = match Sys.getenv_opt "KSUB" with Some x -> Stdlib.List.map int_of_string (Stdlib.String.split_on_char ',' x) | None -> [0;1;2;3;4;5;6] in
       Stdlib.List.iter (fun i -> Stdlib.List.iter (fun c ->
         Printf.printf "KEYT %d sub %d start\n%!" i c;
         let t = Unix.gettimeofday () in
         let r = Rec3.keytu p (non i) (non c) ans in
         Printf.printf "KEYT %d sub %d = %b (%.1fs)\n%!" i c r (Unix.gettimeofday () -. t)) subs) only
     | Some "ents" ->
       let cut = match Sys.getenv_opt "CUT" with Some x -> int_of_string x | None -> 100000 in
       Stdlib.List.iter (fun x -> let x = Byte_string.to_string x in
         let x = if Stdlib.String.length x > cut then Stdlib.String.sub x 0 cut ^ " ..." else x in
         Printf.printf "ENT %s\n%!" x) (Rec3.ents11u p ans)
     | Some s when Stdlib.String.length s > 4 && Stdlib.String.sub s 0 4 = "str:" ->
       (* DIAG=str:kfs:i/j/n,..  |  str:lde:e,..  |  str:alk:i,..  |  str:clk:i,..   (CUT=n cuts lines) *)
       let cut = match Sys.getenv_opt "CUT" with Some x -> int_of_string x | None -> 100000 in
       let out tag l = Stdlib.List.iter (fun x -> let x = Byte_string.to_string x in
         let x = if Stdlib.String.length x > cut then Stdlib.String.sub x 0 cut ^ " ..." else x in
         Printf.printf "%s %s\n%!" tag x) l in
       let sq = ref [] in
       let ncall = ref 0 in
       let ans s s' = incr ncall; (if not (mem !sq s s') then sq := (s, s') :: !sq); ans s s' in
       let mode = Stdlib.String.sub s 4 3 in
       let args = Stdlib.String.split_on_char ',' (Stdlib.String.sub s 8 (Stdlib.String.length s - 8)) in
       Stdlib.List.iter (fun a ->
         let t = Unix.gettimeofday () in
         (match mode with
          | "kfs" -> (match Stdlib.List.map int_of_string (Stdlib.String.split_on_char '/' a) with
                      | [i; j; n] -> out (Printf.sprintf "KFS %d/%d/%d" i j n) (Rec3.kfsu p (non i) (non j) (non n))
                      | _ -> ())
          | "lde" -> out ("LDE " ^ a) (Rec3.ldeu p (non (int_of_string a)) ans)
          | "alk" -> out ("ALK " ^ a) (Rec3.alku p (non (int_of_string a)) ans)
          | "clk" -> out ("CLK " ^ a) (Rec3.clku p (non (int_of_string a)) ans)
          | "ld8" -> out ("LD8 " ^ a) (Rec3.lde8u p (non (int_of_string a)) ans)
          | "ask" -> out ("ASK " ^ a) (Rec3.asku p (non (int_of_string a)) ans)
          | "ld9" -> out ("LD9 " ^ a) (Rec3.ld9u p (non (int_of_string a)) ans)
          | "pj9" -> out ("PJ9 " ^ a) (Rec3.pj9u p (non (int_of_string a)) ans)
          | "ru9" -> out ("RU9 " ^ a) (Rec3.ru9u p (non (int_of_string a)) ans)
          | "lf9" -> out ("LF9 " ^ a) (Rec3.lf9u p (non (int_of_string a)) ans)
          | "or9" -> out ("OR9 " ^ a) (Rec3.or9u p (non (int_of_string a)) ans)
          | "bk9" -> out ("BK9 " ^ a) (Rec3.bk9u p (non (int_of_string a)) ans)
          | "bkb" -> out ("BKB " ^ a) (Rec3.bkbu p (non (int_of_string a)) ans)
          | "ix9" -> out ("IX9 " ^ a) (Rec3.ix9u p (non (int_of_string a)) ans)
          | "vs9" -> out "VS9" (Rec3.vs9u p ans)
          | "lfs" -> out ("LFS " ^ a) (Rec3.lfsu p (non (int_of_string a)) ans)
          | "ord" -> out ("ORD " ^ a) (Rec3.ordu p (non (int_of_string a)) ans)
          | "bk8" -> out ("BK8 " ^ a) (Rec3.bk8u p (non (int_of_string a)) ans)
          | "b16" -> out ("B16 " ^ a) (Rec3.bc16u p (non (int_of_string a)) ans)
          | "bld" -> out ("BLD " ^ a) (Rec3.bldu p (non (int_of_string a)) ans)
          | "inv" -> out "INV" (Rec3.inv10u p (non (int_of_string a)) ans)
          | "ivs" -> out "IVS" (Rec3.invsum10u p (non (int_of_string a)) ans)
          | "in1" -> out "INV" (Rec3.inv11u p (non (int_of_string a)) ans)
          | "is1" -> out "IVS" (Rec3.invsum11u p (non (int_of_string a)) ans)
          | "in4" -> out "INV" (Rec3.inv14u p (non (int_of_string a)) ans)
          | "is4" -> out "IVS" (Rec3.invsum14u p (non (int_of_string a)) ans)
          | "top" -> out "TOPI" [Rec3.topi ()]
          | "tbk" -> out "TBK" (Rec3.tbku p)
  | "ovk" -> out "OVK" (Rec3.ovku p)
          | "old" -> out "R" (Rec3.old29u p (non (int_of_string a)) ans)
          | "itg" -> out "R" (Rec3.itg29u p)
          | "l3b" -> out "R" (Rec3.l3b29u p ans)
          | "smm" -> out "R" (Rec3.smm29u p ans)
          | "srt" -> out "R" (Rec3.srt31u p ans)
          | "cso" -> out "R" (Rec3.cso33u p ans)
          | "fx3" -> out "R" (Rec3.fx32u p ans)
          | "kc4" -> out "R" (Rec3.kc34u p ans)
          | "fx4" -> out "R" (Rec3.fx34u p ans)
          | "ld5" -> out "R" (Rec3.ld35u p ans)
          | "ty6" -> out "R" (Rec3.ty36u p ans)
          | "ty7" -> out "R" (Rec3.ty37u p ans)
          | "tya" -> (match Stdlib.List.map int_of_string (Stdlib.String.split_on_char '/' a) with
                      | [i; m] -> out "R" (Rec3.ty41u p (non i) (non m) ans)
                      | _ -> ())
          | "ac2" -> out "R" (Rec3.ac42u p ans)
          | "ty9" -> (match Stdlib.List.map int_of_string (Stdlib.String.split_on_char '/' a) with
                      | [i; m] -> out "R" (Rec3.ty39u p (non i) (non m) ans)
                      | _ -> ())
          | "fin" -> out "R" (Rec3.fin29u p (non (int_of_string a)) ans)
          | "sam" -> (match Rec3.prepfk kbf with Some p' -> out "R" (Rec3.same30 p p') | None -> print_endline "PREPF NONE")
          | "bar" -> out "BA" (Rec3.bargu p (non (int_of_string a)) ans)
          | "kkc" -> out "KK" (Rec3.kkcu false (non (int_of_string a)) ans)
          | "kkz" -> out "KK" (Rec3.kkcu true (non (int_of_string a)) ans)
          | _ -> ());
         Printf.printf "STR %s %s done (%.1fs) oracle calls so far %d distinct %d\n%!" mode a (Unix.gettimeofday () -. t) !ncall (Stdlib.List.length !sq)) args;
       Stdlib.List.iter (fun (a, b) -> if not (intab a b) then Printf.printf "ALLUN %s\n" (key a b)) (Stdlib.List.rev !sq)
     | Some s when Stdlib.String.length s > 5 && Stdlib.String.sub s 0 5 = "keyf:" ->
       let a = Stdlib.String.sub s 5 (Stdlib.String.length s - 5) in
       let ks = Stdlib.List.map int_of_string (Stdlib.String.split_on_char ',' a) in
       let subs = match Sys.getenv_opt "KSUB" with Some x -> Stdlib.List.map int_of_string (Stdlib.String.split_on_char ',' x) | None -> [0;13;1;2;3;4;5;6;7;8;9;10;12] in
       Stdlib.List.iter (fun i ->
         let fl = Stdlib.List.map ion (Rec3.kffu p (non i)) in
         Printf.printf "KEYF %d ctor-fields [%s]\n%!" i (Stdlib.String.concat " " (Stdlib.List.map string_of_int fl));
         (let t = Unix.gettimeofday () in
          Printf.printf "KEYF %d idx start\n%!" i;
          let r = Rec3.keyfu p (non i) (non 0) (non 0) (non 11) ans in
          Printf.printf "KEYF %d idx = %d (%.1fs)\n%!" i (ion r) (Unix.gettimeofday () -. t));
         Stdlib.List.iteri (fun j nf ->
           for n = 0 to nf - 1 do
             Stdlib.List.iter (fun c ->
               Printf.printf "KEYF %d ctor %d field %d sub %d start\n%!" i j n c;
               let t = Unix.gettimeofday () in
               let r = Rec3.keyfu p (non i) (non j) (non n) (non c) ans in
               Printf.printf "KEYF %d ctor %d field %d sub %d = %d (%.1fs)\n%!" i j n c (ion r) (Unix.gettimeofday () -. t)) subs
           done) fl) ks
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
