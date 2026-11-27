open Datatypes
let rec ion = function O -> 0 | S n -> 1 + ion n
let rec non n = if n = 0 then O else S (non (n-1))
let bs = Byte_string.to_string
let lvl = function
  | Universes.Level.Rocq_lzero -> "lzero"
  | Universes.Level.Rocq_level s -> bs s
  | Universes.Level.Rocq_lvar n -> "lvar " ^ string_of_int (ion n)
let pr s = match Rec139.srt s with
  | (O, _) -> "sProp" | (S O, _) -> "sSProp"
  | (_, l) -> "[" ^ Stdlib.String.concat "; " (Stdlib.List.map (fun (l, n) -> lvl l ^ "+" ^ string_of_int (ion n)) l) ^ "]"
let ol l = l
let loc = ref ""
let seen = Hashtbl.create 17
let mode = try Sys.getenv "MODE" with Not_found -> "all"
let falsep s s' = let a = pr s and b = pr s' in b = "[lzero+0; MetaRocq.Common.BasicAst.644+0]" && (try ignore (Str.search_forward (Str.regexp_string "List.970") a 0); true with Not_found -> false)
let u s s' = let ans = if mode = "all" then true else Rec139.tabu s s' || not (falsep s s') in
  (if mode <> "all" && not ans then Printf.printf "FALSEQ %s <= %s AT %s\n%!" (pr s) (pr s') !loc);
  (if not (Rec139.tabu s s') then begin
    let k = pr s ^ " <= " ^ pr s' in
    if not (Hashtbl.mem seen (k, !loc)) then begin Hashtbl.add seen (k, !loc) (); Printf.printf "UNCERT %s  AT %s\n%!" k !loc end end); ans
let run name p =
  Printf.printf "=== %s\n%!" name;
  let sh = ol (Rec139.shape p) in
  Stdlib.List.iteri (fun bi (bn, cs) ->
    Stdlib.List.iteri (fun ci ((cn, na), ni) ->
      let na = ion na and ni = ion ni in
      Stdlib.List.iter (fun (ph, len) ->
        for k = 0 to len - 1 do
          loc := Printf.sprintf "%s body %d (%s) ctor %d (%s) ph %d decl %d" name bi (bs bn) ci (bs cn) ph k;
          let before = Hashtbl.length seen in
          let r = Rec139.declk u p (non bi) (non ci) (non ph) (non k) in
          if Hashtbl.length seen > before || r = false then begin
            Printf.printf "  result %b\n  DECL %s\n" r (bs (Rec139.prdecl p (non bi) (non ci) (non ph) (non k)));
            Stdlib.List.iter (fun s -> Printf.printf "    CTX %s\n" (bs s)) (ol (Rec139.prctx p (non bi) (non ci) (non ph) (non k)))
          end
        done) [(0, na); (1, ni)];
      loc := Printf.sprintf "%s body %d ctor %d (%s) inst" name bi ci (bs cn);
      let before = Hashtbl.length seen in
      let r = Rec139.instk u p (non bi) (non ci) in
      if Hashtbl.length seen > before || r = false then begin
        Printf.printf "  inst result %b\n" r;
        Stdlib.List.iter (fun s -> Printf.printf "    IDX %s\n" (bs s)) (ol (Rec139.prinds p (non bi) (non ci))) end
    ) (ol cs)) sh
let () =
  let t0 = Unix.gettimeofday () in
  let p = Rec139.mkprep () in
  Printf.printf "prep %.1f s\n%!" (Unix.gettimeofday () -. t0);
  run "fold" p;
  run "rest0" (Rec139.inst0 ())
