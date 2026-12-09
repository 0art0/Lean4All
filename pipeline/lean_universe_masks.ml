(* A parameter needs a zero/positive distinction if it can change a sort
   family, choose an imax branch, or change the specialization of a reference.
   Propagate those demands backwards through the Lean declaration graph. *)
open LeanQuotient
open LeanTranslate

module Name_table = Hashtbl.Make (struct
  type t = lean_name

  let equal a b = a == b || name_eqb a b

  let hash name =
    let h = ref 5381 in
    let mix x = h := (!h * 65599) lxor x in
    Stdlib.List.iter (function
      | NStr s -> mix 1; Byte_string.iter (fun c -> mix (Char.code c)) s
      | NNum n -> mix 2; mix (Hashtbl.hash n)) name;
    !h
end)

module Expr_table = Hashtbl.Make (struct
  type t = xexpr
  let equal a b = a == b
  let hash = Hashtbl.hash
end)

type parameter = {
  id : int;
  mutable sensitive : bool;
  mutable dependents : parameter list;
}

type declaration = {
  parameters : (lean_name * parameter) list;
  mutable remaining : int;
}

let mark owner parameter =
  if not parameter.sensitive then begin
    parameter.sensitive <- true;
    owner.remaining <- owner.remaining - 1
  end

(* [None] denotes a level that is always positive. [Some names] lists
   parameters that must all be zero for this level to be zero. *)
let rec zero_parameters = function
  | LvZero -> Some []
  | LvParam name -> Some [name]
  | LvSucc _ -> None
  | LvIMax (_, right) -> zero_parameters right
  | LvMax (left, right) ->
      match zero_parameters left, zero_parameters right with
      | Some left, Some right -> Some (left @ right)
      | _ -> None

let parameter owner name =
  Stdlib.List.find_map (fun (n, p) ->
    if n == name || name_eqb n name then Some p else None) owner.parameters

let iter_zero_parameters owner level f =
  match zero_parameters level with
  | None -> ()
  | Some names ->
      Stdlib.List.iter (fun n -> Stdlib.Option.iter f (parameter owner n)) names

let depend owner remember target source =
  if not source.sensitive && source != target then
    if target.sensitive then mark owner source
    else if remember target.id source.id then
      target.dependents <- source :: target.dependents

let rec visit_level owner = function
  | LvZero | LvParam _ -> ()
  | LvSucc level -> visit_level owner level
  | LvMax (left, right) -> visit_level owner left; visit_level owner right
  | LvIMax (left, right) ->
      (match zero_parameters right with
       | Some [] -> ()
       | Some names ->
           Stdlib.List.iter (fun name ->
             Stdlib.Option.iter (mark owner) (parameter owner name)) names;
           visit_level owner left
       | None -> visit_level owner left);
      visit_level owner right

let depend_on_reference owner add_dependency target levels =
  match target, levels with
  | None, levels ->
      (* Unresolved references are still checked by the translator. *)
      Stdlib.List.iter (fun l -> iter_zero_parameters owner l (mark owner)) levels
  | Some parameters, levels ->
      let rec visit parameters levels =
        match parameters, levels with
        | (_, target) :: parameters, level :: levels ->
            iter_zero_parameters owner level (add_dependency target);
            visit parameters levels
        | _, _ -> ()
      in
      visit parameters levels

(* Skeleton stamps are small positive numbers, so the set of stamps seen
   while walking one declaration is a bit set that is shared by all walks and
   emptied again through the list of the stamps that were added. *)
type stamp_set = {
  mutable bits : Bytes.t;
  mutable added : int array;
  mutable count : int;
}

let stamp_set () =
  { bits = Bytes.make 4096 '\000'; added = Array.make 1024 0; count = 0 }

let rec stamp_index acc bit = function
  | BinNums.Rocq_xH -> acc lor bit
  | BinNums.Rocq_xO high -> stamp_index acc (bit lsl 1) high
  | BinNums.Rocq_xI high -> stamp_index (acc lor bit) (bit lsl 1) high

(* Add a stamp and report whether it was absent. *)
let add_stamp set stamp =
  let index = stamp_index 0 1 stamp in
  let byte = index lsr 3 in
  if byte >= Bytes.length set.bits then begin
    let bits = Bytes.make (max (byte + 1) (2 * Bytes.length set.bits)) '\000' in
    Bytes.blit set.bits 0 bits 0 (Bytes.length set.bits);
    set.bits <- bits
  end;
  let old = Char.code (Bytes.unsafe_get set.bits byte) in
  let bit = 1 lsl (index land 7) in
  if old land bit <> 0 then false
  else begin
    Bytes.unsafe_set set.bits byte (Char.unsafe_chr (old lor bit));
    if set.count = Array.length set.added then begin
      let added = Array.make (2 * set.count) 0 in
      Array.blit set.added 0 added 0 set.count;
      set.added <- added
    end;
    Array.unsafe_set set.added set.count index;
    set.count <- set.count + 1;
    true
  end

let clear_stamps set =
  for i = 0 to set.count - 1 do
    (* Clearing the whole byte is enough: every bit set in it is listed. *)
    Bytes.unsafe_set set.bits (Array.unsafe_get set.added i lsr 3) '\000'
  done;
  set.count <- 0

let walk_declaration owners stamps total skeletons owner name roots =
  if owner.remaining > 0 then begin
    let expressions = Expr_table.create 16 in
    let edges = Hashtbl.create 16 in
    (* Parameter identifiers are below [total], so the pair is one integer. *)
    let remember target source =
      let edge = target * total + source in
      if Hashtbl.mem edges edge then false
      else (Hashtbl.add edges edge (); true) in
    let rec walk expr shape =
      if owner.remaining > 0 then
        let fresh = match shape with
          | SkLeaf stamp | SkApp (stamp, _, _) | SkBind (stamp, _, _)
          | SkLet (stamp, _, _, _) | SkProj (stamp, _) ->
              add_stamp stamps stamp
          | SkNone ->
              if Expr_table.mem expressions expr then false
              else (Expr_table.add expressions expr (); true) in
        if fresh then
          match expr, shape with
          | XSort level, _ ->
              iter_zero_parameters owner level (mark owner);
              visit_level owner level
          | XConst (target, levels), _ ->
              Stdlib.List.iter (visit_level owner) levels;
              let target = Stdlib.Option.map (fun d -> d.parameters)
                  (Name_table.find_opt owners target) in
              depend_on_reference owner (depend owner remember) target levels
          | XApp (f, x), SkApp (_, sf, sx)
          | (XLam (_, f, x) | XPi (_, f, x)), SkBind (_, sf, sx) ->
              walk f sf; walk x sx
          | XLet (_, a, v, b), SkLet (_, sa, sv, sb) ->
              walk a sa; walk v sv; walk b sb
          | XProj (_, _, e), SkProj (_, se) -> walk e se
          | (XApp (f, x) | XLam (_, f, x) | XPi (_, f, x)), _ ->
              walk f SkNone; walk x SkNone
          | XLet (_, a, v, b), _ ->
              walk a SkNone; walk v SkNone; walk b SkNone
          | XProj (_, _, e), _ -> walk e SkNone
          | (XBVar _ | XNat _ | XStr _), _ -> ()
    in
    (match Kernames.KernameMap.find (name_key name) skeletons, roots with
     | Some shape, [ty] -> walk ty shape.csk_type
     | Some shape, [ty; body] ->
         walk ty shape.csk_type; walk body shape.csk_body
     | _, roots -> Stdlib.List.iter (fun e -> walk e SkNone) roots);
    clear_stamps stamps
  end

let mask parameters =
  let rec positive = function
    | [] -> BinNums.N0
    | (_, parameter) :: rest ->
        match parameter.sensitive, positive rest with
        | false, BinNums.N0 -> BinNums.N0
        | true, BinNums.N0 -> BinNums.Npos BinNums.Rocq_xH
        | false, BinNums.Npos high -> BinNums.Npos (BinNums.Rocq_xO high)
        | true, BinNums.Npos high -> BinNums.Npos (BinNums.Rocq_xI high)
  in
  if Stdlib.List.for_all (fun (_, p) -> p.sensitive) parameters then None
  else Some (positive parameters)

let analyze declarations groups skeletons =
  let owners = Name_table.create (Stdlib.List.length declarations) in
  let mutual = Name_table.create 16 in
  Stdlib.List.iter (Stdlib.List.iter (fun i ->
    Name_table.replace mutual i.xi_name ())) groups;
  let next_id = ref 0 in
  let register name pinned names =
    let parameters = Stdlib.List.map (fun name ->
      let id = !next_id in
      incr next_id;
      name, { id; sensitive = pinned; dependents = [] }) names in
    let remaining = if pinned then 0 else Stdlib.List.length parameters in
    let owner = { parameters; remaining } in
    Name_table.replace owners name owner;
    owner
  in
  Stdlib.List.iter (function
    | XDConst c -> ignore (register c.xc_name false c.xc_univs)
    | XDQuot q -> ignore (register q.xq_name true q.xq_univs)
    | XDInd i ->
        let in_mutual = Name_table.mem mutual i.xi_name in
        let owner = register i.xi_name (in_mutual || name_eqb i.xi_name eq_name)
            i.xi_univs in
        Stdlib.List.iter (fun c -> Name_table.replace owners c.xk_name owner)
          i.xi_ctors;
        (* Mutual and nested recursor groups construct a shared universe
           context and all their signatures in one operation. *)
        let pin_recursors = in_mutual || not (ordinary_inductive_recursors i) in
        Stdlib.List.iter (fun r ->
          ignore (register r.xrec_name pin_recursors r.xrec_univs)) i.xi_recs)
    declarations;
  let stamps = stamp_set () in
  let total = !next_id in
  let walk name roots =
    walk_declaration owners stamps total skeletons
      (Name_table.find owners name) name roots in
  Stdlib.List.iter (function
    | XDConst c -> walk c.xc_name
        (c.xc_type :: Stdlib.Option.to_list c.xc_body)
    | XDQuot _ -> ()
    | XDInd i ->
        walk i.xi_name (i.xi_type :: Stdlib.List.map (fun c -> c.xk_type) i.xi_ctors);
        let family = Name_table.find owners i.xi_name in
        Stdlib.List.iter (fun r ->
          walk r.xrec_name (r.xrec_type :: Stdlib.List.map (fun rule -> rule.xru_rhs) r.xrec_rules);
          let owner = Name_table.find owners r.xrec_name in
          (* build_recursor also references its inductive with arguments
             selected by parameter name, independently of the source terms. *)
          if owner.remaining > 0 then
            Stdlib.List.iter (fun (name, target) ->
              Stdlib.Option.iter (depend owner (fun _ _ -> true) target) (parameter owner name))
              family.parameters) i.xi_recs)
    declarations;
  let queue = Queue.create () in
  Name_table.iter (fun _ owner ->
    Stdlib.List.iter (fun (_, p) ->
      if p.sensitive && p.dependents <> [] then Queue.push p queue) owner.parameters)
    owners;
  while not (Queue.is_empty queue) do
    let p = Queue.pop queue in
    let dependents = p.dependents in
    p.dependents <- [];
    Stdlib.List.iter (fun dependent ->
      if not dependent.sensitive then begin
        dependent.sensitive <- true;
        Queue.push dependent queue
      end) dependents
  done;
  let masks = Name_table.create (Name_table.length owners) in
  Name_table.iter (fun name owner ->
    match mask owner.parameters with
    | Some bits -> Name_table.add masks name bits
    | None -> ()) owners;
  Name_table.find_opt masks
