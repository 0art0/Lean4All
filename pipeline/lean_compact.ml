(* The expression index serves validation, resolution and DAG construction.
   Dense IDs use two parallel paged arrays so the scanner can store a term
   and its skeleton without allocating an index entry. *)
open LeanAst
open LeanQuotient
open LeanTranslate

exception Parse_error
exception Other_record

let int_id id =
  let rec positive shift acc = function
    | BinNums.Rocq_xH -> if shift < Sys.int_size - 1 then acc lor (1 lsl shift) else -1
    | BinNums.Rocq_xO rest ->
        if shift >= Sys.int_size - 1 then -1 else positive (shift + 1) acc rest
    | BinNums.Rocq_xI rest ->
        if shift >= Sys.int_size - 1 then -1
        else positive (shift + 1) (acc lor (1 lsl shift)) rest
  in
  match id with BinNums.N0 -> 0 | BinNums.Npos n -> positive 0 0 n

module Pages = struct
  let size = 16384

  type 'a t = {
    mutable pages : 'a array array;
    initial : 'a;
    mutable count : int;
  }

  let create initial = { pages = Array.make 16 [||]; initial; count = 0 }

  let get t index = t.pages.(index / size).(index mod size)

  let push t entry =
    let index = t.count in
    let page = index / size and slot = index mod size in
    if page = Array.length t.pages then begin
      let pages = Array.make (2 * page) [||] in
      Array.blit t.pages 0 pages 0 page;
      t.pages <- pages
    end;
    if slot = 0 then t.pages.(page) <- Array.make size t.initial;
    t.pages.(page).(slot) <- entry;
    t.count <- index + 1
end

type expressions = {
  values : xexpr Pages.t;
  shapes : xsk Pages.t;
  sparse : (BinNums.rocq_N, xexpr * xsk) Hashtbl.t;
  mutable next_stamp : BinNums.positive;
}

let dummy = XBVar BinNums.N0

let create () =
  { values = Pages.create dummy; shapes = Pages.create SkNone;
    sparse = Hashtbl.create 16; next_stamp = BinNums.Rocq_xH }

let push expressions value shape =
  Pages.push expressions.values value;
  Pages.push expressions.shapes shape;
  (* The dense stamp is id + 1. Successor shares the high bits with
     the previous stamp, including when a sparse ID precedes this one. *)
  expressions.next_stamp <- BinPos.Pos.succ expressions.next_stamp

let require expressions id =
  let i = int_id id in
  if i >= 0 && i < expressions.values.count then
    Pages.get expressions.values i, Pages.get expressions.shapes i
  else match Hashtbl.find_opt expressions.sparse id with
    | Some entry -> entry
    | None -> raise Parse_error

let save expressions id make =
  let i = int_id id in
  if (i >= 0 && i < expressions.values.count) || Hashtbl.mem expressions.sparse id
  then raise Parse_error;
  if i = expressions.values.count then
    let value, shape = make expressions.next_stamp in
    push expressions value shape
  else
    Hashtbl.add expressions.sparse id (make (BinNat.N.succ_pos id))

let expression_children = function
  | LEApp (a, b) | LELam (_, a, b, _) | LEPi (_, a, b, _) -> [a; b]
  | LELet (_, a, b, c, _) -> [a; b; c]
  | LEProj (_, _, e) | LEMData (_, e) -> [e]
  | LEBVar _ | LESort _ | LEConst _ | LENat _ | LEStr _ -> []

let declaration_roots = function
  | LAxiom a -> [a.ax_type]
  | LDef d -> [d.def_type; d.def_value]
  | LThm t -> [t.thm_type; t.thm_value]
  | LOpaque o -> [o.op_type; o.op_value]
  | LQuot q -> [q.q_type]
  | LInductive (types, ctors, recs) ->
      let roots = Stdlib.List.fold_left (fun roots i -> i.iv_type :: roots) [] types in
      let roots = Stdlib.List.fold_left (fun roots c -> c.cv_type :: roots) roots ctors in
      Stdlib.List.fold_left (fun roots r ->
        Stdlib.List.fold_left (fun roots rule -> rule.rr_rhs :: roots)
          (r.rv_type :: roots) r.rv_rules) roots recs

let root_maps expressions roots =
  Stdlib.List.fold_left (fun (values, shapes) id ->
    let value, shape = require expressions id in
    let key = BinNat.N.succ_pos id in
    ParseTable.add key value values, ParseTable.add key shape shapes)
    (ParseTable.empty, ParseTable.empty) roots

let save_parsed_expression expressions wf pending id raw =
  let valid = match raw with
    | LELam (name, _, _, _) | LEPi (name, _, _, _) | LELet (name, _, _, _, _)
    | LEProj (name, _, _) -> name_ok wf name
    | LEApp _ | LEMData _ -> true
    | _ -> expr_rec_wf wf raw in
  if not valid then raise Parse_error;
  save expressions id (fun stamp ->
    match raw, pending with
    | LEMData (_, child), _ -> require expressions child
    | _, IOk (state, _) ->
        let values, shapes = root_maps expressions (expression_children raw) in
        let state = { state with rs_exprs = values } in
        let shape = sk_expr_rec { sk_next = stamp; sk_exprs = shapes } raw in
        (match r_expr_rec state raw with
        | IOk value -> value, shape
        | IDecline _ | IReject _ -> raise Parse_error)
    | _, _ ->
        (* A later malformed record still takes priority over an import error. *)
        Stdlib.List.iter (fun child -> ignore (require expressions child)) (expression_children raw);
        dummy, SkNone)

(* Exact fast paths for the exporter's common expression records.
   Other spellings, key orders and numeric ranges use the extracted decoder. *)
let fast_expressions expressions pending bytes first stop =
  let rec literal expected i j =
    if j = Stdlib.String.length expected then i
    else if i < stop && Bytes.unsafe_get bytes i = Stdlib.String.unsafe_get expected j
    then literal expected (i + 1) (j + 1)
    else raise Other_record in
  let rec digits position value =
    if position = stop then raise Other_record;
    let digit = Char.code (Bytes.unsafe_get bytes position) - Char.code '0' in
    if digit < 0 || digit > 9 then position, value
    else
      let value = value * 10 + digit in
      if value >= (1 lsl (min 30 (Sys.int_size - 5))) then raise Other_record;
      digits (position + 1) value in
  let number position =
    let next, value = digits position 0 in
    if next = position || (next > position + 1 && Bytes.unsafe_get bytes position = '0')
    then raise Other_record;
    next, value in
  let rec indexed key = function
    | ParseTable.Leaf -> raise Other_record
    | ParseTable.Entry (_, value, _) when key = 1 -> value
    | ParseTable.Hole _ when key = 1 -> raise Other_record
    | ParseTable.Hole (left, right) | ParseTable.Entry (left, _, right) ->
        indexed (key lsr 1) (if key land 1 = 0 then left else right) in
  let state () = match pending with IOk (state, _) -> state | _ -> raise Other_record in
  let save_leaf id count value next =
    if id <> count then raise Other_record;
    push expressions value (SkLeaf expressions.next_stamp);
    next in
  let application start count =
    let p = literal "{\"app\":{\"arg\":" start 0 in
    let p, arg = number p in
    let p = literal ",\"fn\":" p 0 in
    let p, fn = number p in
    let p = literal "},\"ie\":" p 0 in
    let p, id = number p in
    let next = literal "}\n" p 0 in
    if id <> count || arg >= count || fn >= count then raise Other_record;
    push expressions
      (XApp (Pages.get expressions.values fn, Pages.get expressions.values arg))
      (SkApp (expressions.next_stamp, Pages.get expressions.shapes fn, Pages.get expressions.shapes arg));
    next in
  let binder p count early_id lambda =
    let state = state () in
    let p = literal
      (if lambda then ",\"lam\":{\"binderInfo\":\"" else "{\"forallE\":{\"binderInfo\":\"")
      p 0 in
    let p =
      if p = stop then raise Other_record;
      match Bytes.unsafe_get bytes p with
      | 'd' -> literal "default\"" p 0
      | 's' -> literal "strictImplicit\"" p 0
      | 'i' when p + 1 < stop && Bytes.unsafe_get bytes (p + 1) = 'm' ->
          literal "implicit\"" p 0
      | 'i' -> literal "instImplicit\"" p 0
      | _ -> raise Other_record in
    let p, body = number (literal ",\"body\":" p 0) in
    let p, name = number (literal ",\"name\":" p 0) in
    let p, ty = number (literal ",\"type\":" p 0) in
    let p, id = if lambda then (literal "}" p 0, early_id)
      else number (literal "},\"ie\":" p 0) in
    let next = literal "}\n" p 0 in
    if id <> count || ty >= count || body >= count then raise Other_record;
    let name = indexed (name + 1) state.rs_names in
    let ty_value = Pages.get expressions.values ty in
    let body_value = Pages.get expressions.values body in
    let value = if lambda then XLam (name, ty_value, body_value) else XPi (name, ty_value, body_value) in
    push expressions value
      (SkBind (expressions.next_stamp, Pages.get expressions.shapes ty, Pages.get expressions.shapes body));
    next in
  let variable start count =
    let p, variable = number (literal "{\"bvar\":" start 0) in
    let p, id = number (literal ",\"ie\":" p 0) in
    let next = literal "}\n" p 0 in
    let rec positive n =
      if n = 1 then BinNums.Rocq_xH
      else if n land 1 = 0 then BinNums.Rocq_xO (positive (n lsr 1))
      else BinNums.Rocq_xI (positive (n lsr 1)) in
    let variable = if variable = 0 then BinNums.N0 else BinNums.Npos (positive variable) in
    save_leaf id count (XBVar variable) next in
  let constant start count =
    let state = state () in
    let p, name = number (literal "{\"const\":{\"name\":" start 0) in
    let p = literal ",\"us\":[" p 0 in
    let rec levels p =
      let p, level = number p in
      let level = indexed (level + 1) state.rs_levels in
      if p < stop && Bytes.unsafe_get bytes p = ',' then
        let next, rest = levels (p + 1) in
        next, level :: rest
      else p, [level] in
    let p, universes =
      if p < stop && Bytes.unsafe_get bytes p = ']' then p, [] else levels p in
    let p, id = number (literal "]},\"ie\":" p 0) in
    let next = literal "}\n" p 0 in
    save_leaf id count (XConst (indexed (name + 1) state.rs_names, universes)) next in
  let indexed_expression start count =
    let p, id = number (literal "{\"ie\":" start 0) in
    if p + 2 < stop && Bytes.unsafe_get bytes (p + 2) = 's' then
      let p, level = number (literal ",\"sort\":" p 0) in
      let next = literal "}\n" p 0 in
      save_leaf id count (XSort (indexed (level + 1) (state ()).rs_levels)) next
    else binder p count id true in
  let rec read start =
    match
      (try
        let count = expressions.values.count in
        if start + 2 >= stop || Bytes.unsafe_get bytes start <> '{' ||
           Bytes.unsafe_get bytes (start + 1) <> '"' ||
           Hashtbl.length expressions.sparse <> 0 then raise Other_record;
        Some (match Bytes.unsafe_get bytes (start + 2) with
          | 'a' -> application start count
          | 'b' -> variable start count
          | 'c' -> constant start count
          | 'f' -> binder start count (-1) false
          | 'i' -> indexed_expression start count
          | _ -> raise Other_record)
      with Other_record -> None)
    with
    | Some next -> read next
    | None -> start in
  read first

(* The route of ROCQ4ALL_COMPACT_MATCHER=1. Every record is offered to the
   extracted LeanCompactMatcher.match_expr_line, and a record it refuses
   takes the general decoder. Expressions live in the extracted array table
   of LeanCompactTable: an expression record is one call of the extracted
   LeanCompactExpr.cx_step (validation, resolution and skeleton together),
   and a declaration reads its roots with LeanCompactTable.tbl_find. The
   native tables and the native scan above are not used. *)
let prepare_proved rest =
  let open LeanCompactExpr in
  let rec decode bytes state skeletons =
    match ExportJson.skip_ws bytes with
    | Byte_string.Empty ->
        (match LeanStream.resolve_tail state.cs_pending [] with
        | IOk (resolved, groups) -> IOk (Stdlib.List.rev resolved.rs_decls, groups, skeletons)
        | IDecline reason -> IDecline reason
        | IReject reason -> IReject reason)
    | bytes ->
        let line, rest =
          match LeanCompactMatcher.match_expr_line bytes with
          | Some matched -> matched
          | None ->
          match ExportJson.parse_line bytes with
          | Some (json, rest) ->
              (match LeanFormat.jdec_line json with
              | Some line -> line, rest
              | None -> raise Parse_error)
          | None -> raise Parse_error in
        match line with
        | LExpr (id, expr) ->
            (match cx_step state id expr with
            | Some state -> decode rest state skeletons
            | None -> raise Parse_error)
        | LDecl decl ->
            let wf = state.cs_wf in
            let seen, values, shapes =
              Stdlib.List.fold_left (fun (seen, values, shapes) id ->
                match LeanCompactTable.tbl_find state.cs_tbl id with
                | None -> raise Parse_error
                | Some (value, shape) ->
                    let key = BinNat.N.succ_pos id in
                    id_add id seen, ParseTable.add key value values, ParseTable.add key shape shapes)
                (wf.ws_exprs, ParseTable.empty, ParseTable.empty) (declaration_roots decl) in
            if not (decl_wf { wf with ws_exprs = seen } decl) then raise Parse_error;
            let pending, skeletons = match state.cs_pending with
              | IOk (resolver, groups) ->
                  let resolver = { resolver with rs_exprs = values } in
                  (match LeanStream.resolve_next (IOk (resolver, groups)) line with
                  | IOk (resolver, groups) ->
                      let skeletons =
                        match resolver.rs_decls, sk_decl { sk_next = state.cs_next; sk_exprs = shapes } decl with
                        | XDConst constant :: _, Some shape ->
                            Kernames.KernameMap.add (name_key constant.xc_name) shape skeletons
                        | _ -> skeletons in
                      IOk ({ resolver with rs_exprs = ParseTable.empty }, groups), skeletons
                  | failed -> failed, skeletons)
              | failed -> failed, skeletons in
            decode rest { state with cs_pending = pending } skeletons
        | LName _ | LLevel _ ->
            (match line_wf state.cs_wf line with
            | Some wf ->
                decode rest
                  { state with cs_wf = wf; cs_pending = LeanStream.resolve_next state.cs_pending line }
                  skeletons
            | None -> raise Parse_error) in
  decode rest cs_init Kernames.KernameMap.empty

let prepare source =
  try
    let rest = match ExportJson.parse_line source with
      | Some (json, rest) ->
          (match ExportMeta.jdec_meta json with
          | Some meta when meta_wf meta -> rest
          | _ -> raise Parse_error)
      | None -> raise Parse_error in
    if Sys.getenv_opt "ROCQ4ALL_COMPACT_MATCHER" = Some "1" then Some (prepare_proved rest) else
    let expressions = create () in
    let scratch = Bytes.create Byte_string.block_size in
    let rec scan bytes wf pending skeletons =
      let bytes = Byte_string.with_buffered_chunk bytes (fast_expressions expressions pending) in
      (* The chunk scan also stops at a record that crosses the end of its
         block. Such a record is offered once more to the same scan from a
         contiguous copy; every record that scan refuses is decoded below. *)
      let length = Byte_string.straddling_line bytes scratch in
      if length > 0 && fast_expressions expressions pending scratch 0 length = length then
        scan (Byte_string.advance bytes length) wf pending skeletons
      else decode bytes wf pending skeletons
    and decode bytes wf pending skeletons =
      match ExportJson.skip_ws bytes with
      | Byte_string.Empty ->
          (match LeanStream.resolve_tail pending [] with
          | IOk (state, groups) -> IOk (Stdlib.List.rev state.rs_decls, groups, skeletons)
          | IDecline reason -> IDecline reason
          | IReject reason -> IReject reason)
      | bytes ->
          let line, rest =
            match ExportJson.parse_line bytes with
            | Some (json, rest) ->
                (match LeanFormat.jdec_line json with
                | Some line -> line, rest
                | None -> raise Parse_error)
            | None -> raise Parse_error in
          match line with
          | LExpr (id, expr) ->
              save_parsed_expression expressions wf pending id expr;
              scan rest wf pending skeletons
          | LDecl decl ->
              let roots = declaration_roots decl in
              let seen = Stdlib.List.fold_left (fun seen id ->
                ignore (require expressions id); id_add id seen) wf.ws_exprs roots in
              if not (decl_wf { wf with ws_exprs = seen } decl) then raise Parse_error;
              let pending, skeletons = match pending with
                | IOk (state, groups) ->
                    let values, shapes = root_maps expressions roots in
                    let state = { state with rs_exprs = values } in
                    (match LeanStream.resolve_next (IOk (state, groups)) line with
                    | IOk (state, groups) ->
                        let skeletons =
                          match state.rs_decls, sk_decl { sk_next = expressions.next_stamp; sk_exprs = shapes } decl with
                          | XDConst constant :: _, Some shape ->
                              Kernames.KernameMap.add (name_key constant.xc_name) shape skeletons
                          | _ -> skeletons in
                        IOk ({ state with rs_exprs = ParseTable.empty }, groups), skeletons
                    | failed -> failed, skeletons)
                | failed -> failed, skeletons in
              scan rest wf pending skeletons
          | LName _ | LLevel _ ->
              (match line_wf wf line with
              | Some wf -> scan rest wf (LeanStream.resolve_next pending line) skeletons
              | None -> raise Parse_error) in
    Some (scan rest wf_init (IOk (rs_init, [])) Kernames.KernameMap.empty)
  with Parse_error -> None
