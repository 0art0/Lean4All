(* Experimental and unverified locally nameless checker, derived from
   the LN prototype on ln-checker-design. Terms: own hash-consed type with cached loose-bvar range,
   fvars for local hypotheses, instantiate-all-arguments, whnf / defeq caches. *)
open Datatypes
open BasicAst
open Kernames
module A = Ast
module TC = TemplateConversion
module E = TC.E

let now () = Unix.gettimeofday ()
let env k d = try Sys.getenv k with Not_found -> d
let rec i_of_nat acc = function O -> acc | S n -> i_of_nat (acc + 1) n
let int_of_nat n = i_of_nat 0 n
let rec nat_of_int n = if n <= 0 then O else S (nat_of_int (n - 1))

exception Unknown of string
exception Reject of string
exception Incomplete of string

let strict_inference = ref false

let bridge_calls = ref 0
let bridge_cache_hits = ref 0
let bridge_cache_misses = ref 0
let bridge_configurations = ref 0
let cumul_calls = ref 0
let cumul_rejections = ref 0
let declaration_name = ref None

let incomplete reason =
  let name = match !declaration_name with
    | None -> "unknown declaration"
    | Some name -> Byte_string.to_string (string_of_kername name)
  in
  raise (Incomplete (name ^ ": " ^ reason))

module Make (Mode : sig val register_nat : bool end) = struct

type t = { id : int; h : int; lb : int; mf : int; n : node }
and node =
  | Rel of int
  | FVar of int
  | Sort of Universes.Sort.t
  | Prod of relevance * t * t
  | Lam of relevance * t * t
  | Let of relevance * t * t * t            (* def, type, body *)
  | App of t * t array
  | Const of int * Universes.Instance.t
  | Ind of inductive * Universes.Instance.t
  | Construct of inductive * int * Universes.Instance.t
  | Case of case_info * Universes.Instance.t * t array * aname array * t * t array option * t * (aname array * t) array
  | Proj of projection * t
  | Fix of (relevance * t * t * int) array * int
  | CoFix of (relevance * t * t * int) array * int
  | Nat of inductive * Z.t
  | Cast of t * t
  | PrimInt of Uint63.t
  | PrimFloat of Float64.t
  | PrimString of Pstring.t
  | PrimArray of Universes.Universe.t * t array * t * t
  | Opaque of A.term

(* ---------- hash-consing ---------- *)
let mix a b = (a * 1000003) lxor b
let hp x = Hashtbl.hash_param 40 80 x
let arr_ids h a = Array.fold_left (fun h x -> mix h x.id) h a
let rec same_elements a b i =
  i < 0 || (a.(i) == b.(i) && same_elements a b (i - 1))
let arr_eq a b =
  let n = Array.length a in
  n = Array.length b && same_elements a b (n - 1)
let node_hash = function
  | Rel i -> mix 1 i | FVar i -> mix 2 i | Sort s -> mix 3 (hp s)
  | Prod (r, a, b) -> mix (mix (mix 4 (hp r)) a.id) b.id
  | Lam (r, a, b) -> mix (mix (mix 5 (hp r)) a.id) b.id
  | Let (r, d, a, b) -> mix (mix (mix (mix 6 (hp r)) d.id) a.id) b.id
  | App (f, a) -> arr_ids (mix 7 f.id) a
  | Const (c, u) -> mix (mix 8 c) (hp u)
  | Ind (i, u) -> mix (mix 9 (hp i)) (hp u)
  | Construct (i, k, u) -> mix (mix (mix 10 (hp i)) k) (hp u)
  | Case (ci, u, ps, _, r, inv, d, brs) ->
    let h = arr_ids (mix (mix 11 (hp ci)) (hp u)) ps in
    let h = mix (mix h r.id) d.id in
    let h = match inv with None -> h | Some a -> arr_ids h a in
    Array.fold_left (fun h (_, b) -> mix h b.id) h brs
  | Proj (p, c) -> mix (mix 12 (hp p)) c.id
  | Fix (ds, i) -> Array.fold_left (fun h (_, a, b, r) -> mix (mix (mix h a.id) b.id) r) (mix 13 i) ds
  | CoFix (ds, i) -> Array.fold_left (fun h (_, a, b, r) -> mix (mix (mix h a.id) b.id) r) (mix 14 i) ds
  | Nat (_, z) -> mix 15 (Z.hash z)
  | Cast (x, a) -> mix (mix 17 x.id) a.id
  | PrimInt i -> mix 18 (Uint63.hash i)
  | PrimFloat f -> mix 19 (Float64.hash f)
  | PrimString s -> mix 20 (Pstring.hash s)
  | PrimArray (u, xs, d, a) -> arr_ids (mix (mix (mix 21 (hp u)) d.id) a.id) xs
  | Opaque a -> mix 16 (A.cached_hash a)
let defs_eq a b = Array.length a = Array.length b &&
  (let r = ref true in Array.iteri (fun i (r1, x, y, k) -> let (r2, x', y', k') = b.(i) in if not (r1 = r2 && x == x' && y == y' && k = k') then r := false) a; !r)
let node_eq x y = match x, y with
  | Rel i, Rel j | FVar i, FVar j -> i = j
  | Sort a, Sort b -> a = b
  | Prod (r, a, b), Prod (r', a', b') | Lam (r, a, b), Lam (r', a', b') -> r = r' && a == a' && b == b'
  | Let (r, d, a, b), Let (r', d', a', b') -> r = r' && d == d' && a == a' && b == b'
  | App (f, a), App (g, b) -> f == g && arr_eq a b
  | Const (c, u), Const (c', u') -> c = c' && u = u'
  | Ind (i, u), Ind (i', u') -> i = i' && u = u'
  | Construct (i, k, u), Construct (i', k', u') -> k = k' && i = i' && u = u'
  | Case (ci, u, ps, pc, r, inv, d, brs), Case (ci', u', ps', pc', r', inv', d', brs') ->
    r == r' && d == d' && ci = ci' && u = u' && arr_eq ps ps' && pc = pc' &&
    (match inv, inv' with None, None -> true | Some a, Some b -> arr_eq a b | _ -> false) &&
    Array.length brs = Array.length brs' &&
    (let ok = ref true in Array.iteri (fun i (c, b) -> let (c', b') = brs'.(i) in if not (b == b' && c = c') then ok := false) brs; !ok)
  | Proj (p, c), Proj (p', c') -> c == c' && p = p'
  | Fix (ds, i), Fix (ds', i') | CoFix (ds, i), CoFix (ds', i') -> i = i' && defs_eq ds ds'
  | Nat (i, z), Nat (i', z') -> Z.equal z z' && i = i'
  | Cast (x, a), Cast (y, b) -> x == y && a == b
  | PrimInt i, PrimInt j -> Uint63.equal i j
  | PrimFloat f, PrimFloat g -> Float64.equal f g
  | PrimString s, PrimString t -> Pstring.equal s t
  | PrimArray (u, xs, d, a), PrimArray (v, ys, e, b) ->
    u = v && d == e && a == b && arr_eq xs ys
  | Opaque a, Opaque b -> a == b || a = b
  | _ -> false

(* Hash-cons directly in a power-of-two array to avoid allocating probes and
   bucket cells. No entries are deleted within a declaration, so the first
   empty slot terminates a linear search. Only node_eq can establish a hit. *)
let empty_slot = { id = -1; h = 0; lb = 0; mf = 0; n = Rel 0 }
(* Reuse the initial array across declarations. Larger arrays are released
   at scope exit, along with every reference to the previous terms. *)
let initial_slots = Array.make 1024 empty_slot
let hc = ref initial_slots
let hc_size = ref 0

(* Fold the high bits of the product into the low bits used for indexing. *)
let hash_multiplier = Int64.to_int 0x1e3779b97f4a7c15L
let first_slot hash capacity =
  let mixed = hash * hash_multiplier in
  (mixed lxor (mixed lsr 31)) land (capacity - 1)

let grow_hc () =
  let old = !hc in
  let capacity = 2 * Array.length old in
  let slots = Array.make capacity empty_slot in
  let rec insert index term =
    if slots.(index) == empty_slot then slots.(index) <- term
    else insert ((index + 1) land (capacity - 1)) term in
  Array.iter (fun term ->
    if term != empty_slot then insert (first_slot term.h capacity) term) old;
  hc := slots

let next_id = ref 0
let amax f a = Array.fold_left (fun m x -> max m (f x)) 0 a
let under k x = max 0 (x - k)
let node_lb = function
  | Rel i -> i + 1
  | FVar _ | Sort _ | Const _ | Ind _ | Construct _ | Nat _
  | PrimInt _ | PrimFloat _ | PrimString _ | Opaque _ -> 0
  | Prod (_, a, b) | Lam (_, a, b) -> max a.lb (under 1 b.lb)
  | Let (_, d, a, b) -> max (max d.lb a.lb) (under 1 b.lb)
  | App (f, a) -> max f.lb (amax (fun x -> x.lb) a)
  | Case (_, _, ps, pc, r, inv, d, brs) ->
    let m = max (amax (fun x -> x.lb) ps) (max d.lb (under (Array.length pc) r.lb)) in
    let m = match inv with None -> m | Some a -> max m (amax (fun x -> x.lb) a) in
    max m (amax (fun (c, b) -> under (Array.length c) b.lb) brs)
  | Proj (_, c) -> c.lb
  | Cast (x, a) -> max x.lb a.lb
  | PrimArray (_, xs, d, a) -> max (max d.lb a.lb) (amax (fun x -> x.lb) xs)
  | Fix (ds, _) | CoFix (ds, _) -> let n = Array.length ds in amax (fun (_, a, b, _) -> max a.lb (under n b.lb)) ds
let node_mf = function
  | FVar i -> i + 1
  | Rel _ | Sort _ | Const _ | Ind _ | Construct _ | Nat _
  | PrimInt _ | PrimFloat _ | PrimString _ | Opaque _ -> 0
  | Prod (_, a, b) | Lam (_, a, b) -> max a.mf b.mf
  | Let (_, d, a, b) -> max (max d.mf a.mf) b.mf
  | App (f, a) -> max f.mf (amax (fun x -> x.mf) a)
  | Case (_, _, ps, _, r, inv, d, brs) ->
    let m = max (amax (fun x -> x.mf) ps) (max d.mf r.mf) in
    let m = match inv with None -> m | Some a -> max m (amax (fun x -> x.mf) a) in
    max m (amax (fun (_, b) -> b.mf) brs)
  | Proj (_, c) -> c.mf
  | Cast (x, a) -> max x.mf a.mf
  | PrimArray (_, xs, d, a) -> max (max d.mf a.mf) (amax (fun x -> x.mf) xs)
  | Fix (ds, _) | CoFix (ds, _) -> amax (fun (_, a, b, _) -> max a.mf b.mf) ds

let rec find_term slots n h index =
  let old = slots.(index) in
  if old == empty_slot then begin
    incr next_id;
    let term = {id = !next_id; h; lb = node_lb n; mf = node_mf n; n} in
    slots.(index) <- term;
    incr hc_size;
    term
  end else if old.h = h && node_eq old.n n then old
  else find_term slots n h ((index + 1) land (Array.length slots - 1))

let mk n =
  let h = node_hash n in
  (* Grow at two thirds occupancy. *)
  if 3 * !hc_size >= 2 * Array.length !hc then grow_hc ();
  let slots = !hc in
  find_term slots n h (first_slot h (Array.length slots))

let mk_app f args =
  if Array.length args = 0 then f else
  match f.n with App (g, a) -> mk (App (g, Array.append a args)) | _ -> mk (App (f, args))

(* ---------- counters ---------- *)
let steps = ref 0
let dstack : (string * t * t) list ref = ref []
let tick () = incr steps
let n_inst = ref 0 and n_inst_nodes = ref 0 and n_whnf = ref 0 and n_whnf_hit = ref 0
let n_deq = ref 0 and n_deq_hit = ref 0 and n_delta = ref 0 and n_beta = ref 0 and n_natop = ref 0 and n_iota = ref 0

(* ---------- instantiate (all arguments at once; arguments are closed) ---------- *)
let nocache = Sys.getenv_opt "R160NOCACHE" <> None

(* Term ids are allocated consecutively. *)
module Term_ids = Hashtbl.Make (struct
  type t = int
  let equal (a : int) b = a = b
  let hash id = id
end)

(* The low nine bits encode the binder depth. Mix in the term id even
   for small tables, where a mask alone would only see the depth. *)
module Subst_keys = Hashtbl.Make (struct
  type t = int
  let equal (a : int) b = a = b
  let hash key = (key lsr 9) lxor ((key land 511) * 65599)
end)
let inst_memo : t Subst_keys.t = Subst_keys.create 64
let inst (s : t array) (t : t) : t =
  let n = Array.length s in
  if n = 0 || t.lb = 0 then t else begin
    incr n_inst;
    let rec go k t =
      if t.lb <= k then t else
      match t.n with
      | Rel i -> if i - k < n then s.(i - k) else mk (Rel (i - n))
      | _ ->
        let key = t.id * 512 + k in
        (match if k < 512 then Subst_keys.find_opt inst_memo key else None with
         | Some r -> r
         | None ->
           incr n_inst_nodes;
           let r = match t.n with
             | Prod (r, a, b) -> mk (Prod (r, go k a, go (k + 1) b))
             | Lam (r, a, b) -> mk (Lam (r, go k a, go (k + 1) b))
             | Let (r, d, a, b) -> mk (Let (r, go k d, go k a, go (k + 1) b))
             | App (f, a) -> mk_app (go k f) (Array.map (go k) a)
             | Case (ci, u, ps, pc, r, inv, d, brs) ->
               mk (Case (ci, u, Array.map (go k) ps, pc, go (k + Array.length pc) r,
                         Option.map (Array.map (go k)) inv, go k d,
                         Array.map (fun (c, b) -> (c, go (k + Array.length c) b)) brs))
             | Proj (p, c) -> mk (Proj (p, go k c))
             | Cast (x, a) -> mk (Cast (go k x, go k a))
             | PrimArray (u, xs, d, a) -> mk (PrimArray (u, Array.map (go k) xs, go k d, go k a))
             | Fix (ds, i) -> let m = Array.length ds in mk (Fix (Array.map (fun (r, a, b, ra) -> (r, go k a, go (k + m) b, ra)) ds, i))
             | CoFix (ds, i) -> let m = Array.length ds in mk (CoFix (Array.map (fun (r, a, b, ra) -> (r, go k a, go (k + m) b, ra)) ds, i))
             | _ -> t in
           if k < 512 then Subst_keys.replace inst_memo key r; r) in
    Fun.protect
      (* Drop any buckets allocated by this substitution before the next one. *)
      ~finally:(fun () -> Subst_keys.reset inst_memo)
      (fun () -> go 0 t)
  end

(* ---------- abstract one fvar (term has no loose bvars) ---------- *)
let n_abs = ref 0
let abstract1 (x : int) (t : t) : t =
  if t.mf <= x then t else begin
    incr n_abs;
    let memo : (int, t) Hashtbl.t = Hashtbl.create 64 in
    let rec go k t =
      if t.mf <= x then t else
      match t.n with
      | FVar i -> if i = x then mk (Rel k) else t
      | _ ->
        let key = t.id * 512 + k in
        (match if k < 512 then Hashtbl.find_opt memo key else None with
         | Some r -> r
         | None ->
           let r = match t.n with
             | Prod (r, a, b) -> mk (Prod (r, go k a, go (k + 1) b))
             | Lam (r, a, b) -> mk (Lam (r, go k a, go (k + 1) b))
             | Let (r, d, a, b) -> mk (Let (r, go k d, go k a, go (k + 1) b))
             | App (f, a) -> mk_app (go k f) (Array.map (go k) a)
             | Case (ci, u, ps, pc, r, inv, d, brs) ->
               mk (Case (ci, u, Array.map (go k) ps, pc, go (k + Array.length pc) r,
                         Option.map (Array.map (go k)) inv, go k d,
                         Array.map (fun (c, b) -> (c, go (k + Array.length c) b)) brs))
             | Proj (p, c) -> mk (Proj (p, go k c))
             | Cast (x, a) -> mk (Cast (go k x, go k a))
             | PrimArray (u, xs, d, a) -> mk (PrimArray (u, Array.map (go k) xs, go k d, go k a))
             | Fix (ds, i) -> let m = Array.length ds in mk (Fix (Array.map (fun (r, a, b, ra) -> (r, go k a, go (k + m) b, ra)) ds, i))
             | CoFix (ds, i) -> let m = Array.length ds in mk (CoFix (Array.map (fun (r, a, b, ra) -> (r, go k a, go (k + m) b, ra)) ds, i))
             | _ -> t in
           if k < 512 then Hashtbl.replace memo key r; r) in
    go 0 t
  end

(* ---------- environment tables ---------- *)
type cinfo = {
  cb : E.constant_body;
  kn : kername;
  height : int;
  natop : int;
  fixpoint_head : bool;
}
(* Universe substitution preserves this shape. Compute it from the checked
   body once without retaining its locally nameless translation. *)
let rec fixpoint_head = function
  | A.Rocq_tLambda (_, _, _, _, body) | A.Rocq_tCast (_, _, body, _, _) ->
      fixpoint_head body
  | A.Rocq_tFix _ -> true
  | _ -> false
let bodies : (int * Universes.Instance.t, t) Hashtbl.t = Hashtbl.create 128
let types : (int * Universes.Instance.t, t) Hashtbl.t = Hashtbl.create 128
let kn_tbl : (kername, int) Hashtbl.t = Hashtbl.create 1024
let cinfos : cinfo option array ref = ref [||]
let n_consts = ref 0
let ind_tbl : (kername, E.mutual_inductive_body) Hashtbl.t = Hashtbl.create 10007
let universes : TC.template_universe_comparison option ref = ref None
let univ () = match !universes with Some u -> u | None -> raise (Unknown "no universes")
let all_flags = { TemplateNatOracleRegistry.flag_add = true; flag_mul = true; flag_pow = true; flag_shl = true; flag_sub = true;
                  flag_beq = true; flag_ble = true; flag_div = true; flag_mod = true; flag_shr = true }
(* prefilter only: is the NAME one of the reference's operation names (for some Nat inductive in the same module path) *)
let gcd_name = Byte_string.of_string "[\"Nat\",\"gcd\"]@0"
let natop_of (kn : kername) =
  if Mode.register_nat && snd kn = gcd_name then 1 else
  let dummy = { inductive_mind = kn; inductive_ind = O } in
  if TemplateNatOracleRegistry.oracle_ops dummy all_flags kn <> None then 1 else -1
let kn_rev : (int, kername) Hashtbl.t = Hashtbl.create 1024
let temporary_names = ref []
let kn_id kn =
  match Hashtbl.find_opt kn_tbl kn with
  | Some i -> i
  | None -> let i = !n_consts in incr n_consts; Hashtbl.add kn_tbl kn i; Hashtbl.replace kn_rev i kn;
    if i >= Array.length !cinfos then cinfos := Array.append !cinfos (Array.make (max 1024 i) None); i
let term_kn_id kn =
  match Hashtbl.find_opt kn_tbl kn with
  | Some i -> i
  | None ->
      let i = kn_id kn in
      temporary_names := (kn, i) :: !temporary_names;
      i
let cur_decls : Obj.t ref = ref (Obj.repr 0)
let debug_names = ref true
let reset_environment_caches = ref (fun () -> ())
let n_envfull = ref 0
let n_envmulti = ref 0
let add_decl (kn, d) =
  match d with
  | E.ConstantDecl cb ->
    let i = kn_id kn in
    if (!cinfos).(i) = None then begin
      (!cinfos).(i) <- Some {
        cb; kn;
        height = (if cb.E.cst_abbrev then max_int else int_of_nat cb.E.cst_height);
        natop = natop_of kn;
        fixpoint_head = Stdlib.Option.fold ~none:false ~some:fixpoint_head cb.E.cst_body;
      }
    end
  | E.InductiveDecl m -> if not (Hashtbl.mem ind_tbl kn) then Hashtbl.add ind_tbl kn m
let load_env (decls : E.global_declarations) =
  if Obj.repr decls != !cur_decls then begin
    let rec find l k acc =
      if Obj.repr l == !cur_decls then Some acc
      else if k > 200000 then None
      else match l with x :: rest -> find rest (k + 1) (x :: acc) | [] -> None in
    (match find decls 0 [] with
     | Some added -> (match added with [_] -> () | _ -> incr n_envmulti); Stdlib.List.iter add_decl added
     | None ->
       incr n_envfull;
       !reset_environment_caches ();
       Hashtbl.reset kn_tbl; Hashtbl.reset kn_rev; Hashtbl.reset ind_tbl;
       n_consts := 0; cinfos := [||];
       Stdlib.List.iter add_decl decls);
    cur_decls := Obj.repr decls
  end
let cinfo c = if c < Array.length !cinfos then (!cinfos).(c) else None
let lookup_ind (ind : inductive) =
  match Hashtbl.find_opt ind_tbl ind.inductive_mind with
  | None -> None
  | Some m -> (match Stdlib.List.nth_opt m.E.ind_bodies (int_of_nat ind.inductive_ind) with Some o -> Some (m, o) | None -> None)

(* ---------- translation from Template terms ---------- *)
module Term_hash_table = Hashtbl.Make (struct
  type t = int
  let equal (left : int) right = left = right
  let hash (value : int) = value
end)

type translated_term = {
  source : A.term;
  result : t;
  older : translated_term option;
  count : int;
}

let tr_memo : translated_term Term_hash_table.t = Term_hash_table.create 1024
let max_terms_per_hash = 8

let rec find_translated source = function
  | Some entry when entry.source == source -> Some entry.result
  | Some entry -> find_translated source entry.older
  | None -> None

let remember_translated memo hash source result =
  (* A structural hash can represent many physically distinct terms if
     interning did not retain them. Bound the identity scan for each hash.
     Forgetting cached translations only causes them to be recomputed. *)
  let older, count =
    match Term_hash_table.find_opt memo hash with
    | Some entry as older when entry.count < max_terms_per_hash ->
        older, entry.count + 1
    | _ -> None, 1
  in
  Term_hash_table.replace memo hash { source; result; older; count }

let string_literal = ref (fun _ _ _ -> raise (Unknown "string checker unavailable"))
let rel_of (a : aname) = a.binder_relevance
let fix_src : (int, A.term) Hashtbl.t = Hashtbl.create 64
let rec tr (x : A.term) : t =
  match x with
  | A.Rocq_tRel (_, _, n) -> mk (Rel (int_of_nat n))
  | _ ->
    let hash = A.cached_hash x in
    match find_translated x (Term_hash_table.find_opt tr_memo hash) with
    | Some r -> r
    | None ->
      let r = match x with
        | A.Rocq_tCast (_, _, x, _, a) ->
          if !strict_inference then mk (Cast (tr x, tr a))
          else raise (Unknown "cast")
        | A.Rocq_tSort (_, _, s) -> mk (Sort s)
        | A.Rocq_tProd (_, _, na, a, b) -> mk (Prod (rel_of na, tr a, tr b))
        | A.Rocq_tLambda (_, _, na, a, b) -> mk (Lam (rel_of na, tr a, tr b))
        | A.Rocq_tLetIn (_, _, na, d, a, b) -> mk (Let (rel_of na, tr d, tr a, tr b))
        | A.Rocq_tApp (_, _, f, args) -> mk_app (tr f) (Array.of_list (Stdlib.List.map tr args))
        | A.Rocq_tConst (_, _, kn, u) -> mk (Const (term_kn_id kn, u))
        | A.Rocq_tInd (_, _, i, u) -> mk (Ind (i, u))
        | A.Rocq_tConstruct (_, _, i, k, u) -> mk (Construct (i, int_of_nat k, u))
        | A.Rocq_tCase (_, _, ci, p, c, brs) ->
          mk (Case (ci, p.A.puinst, Array.of_list (Stdlib.List.map tr p.A.pparams),
                    Array.of_list p.A.pcontext, tr p.A.preturn,
                    Option.map (fun l -> Array.of_list (Stdlib.List.map tr l)) p.A.pinvert, tr c,
                    Array.of_list (Stdlib.List.map (fun b -> (Array.of_list b.A.bcontext, tr b.A.bbody)) brs)))
        | A.Rocq_tProj (_, _, p, c) -> mk (Proj (p, tr c))
        | A.Rocq_tFix (_, _, ds, i) -> let r = mk (Fix (tr_defs ds, int_of_nat i)) in (if r.lb = 0 && r.mf = 0 then Hashtbl.replace fix_src r.id x); r
        | A.Rocq_tCoFix (_, _, ds, i) -> mk (CoFix (tr_defs ds, int_of_nat i))
        | A.Rocq_tNat (_, _, i, z) -> mk (Nat (i, z))
        | A.Rocq_tInt (_, _, i) -> mk (PrimInt i)
        | A.Rocq_tFloat (_, _, f) -> mk (PrimFloat f)
        | A.Rocq_tString (_, _, s) -> mk (PrimString s)
        | A.Rocq_tArray (_, _, u, xs, d, a) ->
          mk (PrimArray (u, Array.of_list (Stdlib.List.map tr xs), tr d, tr a))
        | A.Rocq_tStr (_, _, names, payload, expansion) ->
          !string_literal names payload expansion
        | _ -> mk (Opaque x) in
      remember_translated tr_memo hash x r; r
and tr_defs ds = Array.of_list (Stdlib.List.map (fun d -> (rel_of d.TemplateBasicAst.dname, tr d.TemplateBasicAst.dtype, tr d.TemplateBasicAst.dbody, int_of_nat d.TemplateBasicAst.rarg)) ds)

(* Translate instantiated constant signatures and bodies without first
   rebuilding the entire Template term. Share subterms only for the same
   source node and universe assignment, within this declaration's arena. *)
let instance_terms : (Universes.Instance.t, translated_term Term_hash_table.t) Hashtbl.t = Hashtbl.create 16

let rec tr_instance memo u x =
  match x with
  | A.Rocq_tRel (_, _, n) -> mk (Rel (int_of_nat n))
  | _ ->
    let hash = A.cached_hash x in
    match find_translated x (Term_hash_table.find_opt memo hash) with
    | Some r -> r
    | None ->
      let r = match x with
        | A.Rocq_tSort (_, _, s) -> mk (Sort (Universes.subst_instance_sort u s))
        | A.Rocq_tProd (_, _, na, a, b) ->
          mk (Prod (rel_of na, tr_instance memo u a, tr_instance memo u b))
        | A.Rocq_tLambda (_, _, na, a, b) ->
          mk (Lam (rel_of na, tr_instance memo u a, tr_instance memo u b))
        | A.Rocq_tLetIn (_, _, na, d, a, b) ->
          mk (Let (rel_of na, tr_instance memo u d, tr_instance memo u a, tr_instance memo u b))
        | A.Rocq_tApp (_, _, f, args) ->
          mk_app (tr_instance memo u f) (Array.of_list (Stdlib.List.map (tr_instance memo u) args))
        | A.Rocq_tConst (_, _, kn, v) ->
          mk (Const (term_kn_id kn, Universes.subst_instance_instance u v))
        | A.Rocq_tInd (_, _, i, v) ->
          mk (Ind (i, Universes.subst_instance_instance u v))
        | A.Rocq_tConstruct (_, _, i, k, v) ->
          mk (Construct (i, int_of_nat k, Universes.subst_instance_instance u v))
        | A.Rocq_tProj (_, _, p, c) -> mk (Proj (p, tr_instance memo u c))
        (* Keep the ordinary path for forms with additional checks or
           source metadata, including casts, fixpoints and strings. *)
        | _ -> tr (A.subst_instance_constr u x)
      in
      remember_translated memo hash x r;
      r

let tr_constant u x =
  if u = [] then tr x else
  let memo = match Hashtbl.find_opt instance_terms u with
    | Some memo -> memo
    | None ->
      let memo = Term_hash_table.create 16 in
      Hashtbl.add instance_terms u memo;
      memo
  in
  tr_instance memo u x

(* ---------- local context: fvars ---------- *)
let fv_rel : relevance array ref = ref (Array.make 1024 Relevant)
let fv_body : t option array ref = ref (Array.make 1024 None)
let fv_type : t option array ref = ref (Array.make 1024 None)
let n_fv = ref 0
let new_fvar r body =
  let i = !n_fv in
  if i >= Array.length !fv_rel then begin
    let rels = Array.append !fv_rel (Array.make i Relevant) in
    let bodies = Array.append !fv_body (Array.make i None) in
    let types = Array.append !fv_type (Array.make i None) in
    fv_rel := rels; fv_body := bodies; fv_type := types
  end;
  incr n_fv;
  (!fv_rel).(i) <- r; (!fv_body).(i) <- body; (!fv_type).(i) <- None; mk (FVar i)
(* readback LN -> Template. [nctx] fvars 0..nctx-1 form the context; fvar p at binder depth d is tRel (d + nctx - 1 - p) *)
let anon r = { BasicAst.binder_name = BasicAst.Rocq_nAnon; BasicAst.binder_relevance = r }
let rec readback position d (t : t) : A.term =
  let rb' = readback position in
  match t.n with
  | Rel k -> A.cached_Rocq_tRel (nat_of_int k)
  | FVar p -> A.cached_Rocq_tRel (nat_of_int (d + position p))
  | Sort u -> A.cached_Rocq_tSort u
  | Prod (r, a, b) -> A.cached_Rocq_tProd (anon r) (rb' d a) (rb' (d + 1) b)
  | Lam (r, a, b) -> A.cached_Rocq_tLambda (anon r) (rb' d a) (rb' (d + 1) b)
  | Let (r, x, a, b) -> A.cached_Rocq_tLetIn (anon r) (rb' d x) (rb' d a) (rb' (d + 1) b)
  | App (f, a) -> A.cached_Rocq_tApp (rb' d f) (Array.to_list (Array.map (rb' d) a))
  | Const (c, u) -> (match Hashtbl.find_opt kn_rev c with Some kn -> A.cached_Rocq_tConst kn u | None -> raise (Unknown "readback const"))
  | Ind (i, u) -> A.cached_Rocq_tInd i u
  | Construct (i, k, u) -> A.cached_Rocq_tConstruct i (nat_of_int k) u
  | Case (ci, u, ps, pc, r, inv, c, brs) ->
    let p = { A.puinst = u; A.pparams = Array.to_list (Array.map (rb' d) ps); A.pcontext = Array.to_list pc;
              A.preturn = rb' (d + Array.length pc) r; A.pinvert = Option.map (fun a -> Array.to_list (Array.map (rb' d) a)) inv } in
    A.cached_Rocq_tCase ci p (rb' d c)
      (Array.to_list (Array.map (fun (bc, b) -> { A.bcontext = Array.to_list bc; A.bbody = rb' (d + Array.length bc) b }) brs))
  | Proj (p, c) -> A.cached_Rocq_tProj p (rb' d c)
  | Fix (ds, i) -> A.cached_Rocq_tFix (readback_defs position d ds) (nat_of_int i)
  | CoFix (ds, i) -> A.cached_Rocq_tCoFix (readback_defs position d ds) (nat_of_int i)
  | Cast (x, _) -> rb' d x
  | Nat (i, z) -> A.cached_Rocq_tNat i z
  | PrimInt i -> A.cached_Rocq_tInt i
  | PrimFloat f -> A.cached_Rocq_tFloat f
  | PrimString s -> A.cached_Rocq_tString s
  | PrimArray (u, xs, default, element_type) ->
    A.cached_Rocq_tArray u (Array.to_list (Array.map (rb' d) xs))
      (rb' d default) (rb' d element_type)
  | Opaque _ -> raise (Unknown "readback opaque")
and readback_defs position d ds =
  let n = Array.length ds in
  Array.to_list (Array.map (fun (r, ty, b, ra) ->
      { TemplateBasicAst.dname = anon r; TemplateBasicAst.dtype = readback position d ty; TemplateBasicAst.dbody = readback position (d + n) b; TemplateBasicAst.rarg = nat_of_int ra }) ds)
let dense_position size id =
  if id >= size then raise (Unknown "readback fvar");
  size - 1 - id

let rb size = readback (dense_position size)
let rb_defs size = readback_defs (dense_position size)

let new_tfvar r ty body = let x = new_fvar r body in (match x.n with FVar i -> (!fv_type).(i) <- Some ty | _ -> ()); x
let ctx_tbl : (int * int * int * relevance, int * t) Hashtbl.t = Hashtbl.create 1009
let n_ctx = ref 0
(* context (innermost first) -> key, fvars (innermost first). Equal contexts get equal fvars. *)
let ctx_last : (Obj.t * (int * t list)) array ref = ref [||]
let rec ctx_fvars (g : A.term TemplateBasicAst.context_decl list) : int * t list =
  let n = Stdlib.List.length g in
  if n < Array.length !ctx_last && fst (!ctx_last).(n) == Obj.repr g then snd (!ctx_last).(n) else
  let r = ctx_fvars0 g in
  if n >= Array.length !ctx_last then ctx_last := Array.append !ctx_last (Array.make (n + 16) (Obj.repr 0, (0, [])));
  (!ctx_last).(n) <- (Obj.repr g, r); r
and ctx_fvars0 g =
  match g with
  | [] -> (0, [])
  | d :: rest ->
    let (k, fvs) = ctx_fvars rest in
    let s = Array.of_list fvs in
    let ty = inst s (tr d.TemplateBasicAst.decl_type) in
    let body = Option.map (fun b -> inst s (tr b)) d.TemplateBasicAst.decl_body in
    let r = rel_of d.TemplateBasicAst.decl_name in
    let key = (k, ty.id, (match body with Some b -> b.id | None -> -1), r) in
    (match Hashtbl.find_opt ctx_tbl key with
     | Some (k', fv) -> (k', fv :: fvs)
     | None -> incr n_ctx; let fv = new_fvar r body in Hashtbl.add ctx_tbl key (!n_ctx, fv); (!n_ctx, fv :: fvs))

(* Bindings in one lexical context have stable LN identities. Different
   contexts may use the same domain without identifying their local variables. *)
let typed_bindings = Hashtbl.create 128

let typed_binding context relevance ty body =
  let parent = match context with [] -> 0 | head :: _ -> head.id in
  let body_id = match body with None -> 0 | Some term -> term.id in
  let key = parent, relevance, ty.id, body_id in
  match Hashtbl.find_opt typed_bindings key with
  | Some binding -> binding
  | None ->
    let binding = new_tfvar relevance ty body in
    Hashtbl.add typed_bindings key binding;
    binding

let rec typed_context = function
  | [] -> []
  | decl :: tail ->
    let context = typed_context tail in
    let subst = Array.of_list context in
    let ty = inst subst (tr decl.TemplateBasicAst.decl_type) in
    let body = Option.map (fun term -> inst subst (tr term)) decl.TemplateBasicAst.decl_body in
    typed_binding context (rel_of decl.TemplateBasicAst.decl_name) ty body :: context

let context_position context id =
  let rec find index = function
    | [] -> raise (Unknown "inferred type escaped its local context")
    | { n = FVar other; _ } :: _ when other = id -> index
    | _ :: tail -> find (index + 1) tail
  in
  find 0 context

(* ---------- relevance (annotation based, as the reference's template_relevance) ---------- *)
let rec relev envr t = match t.n with
  | Rel i -> (match Stdlib.List.nth_opt envr i with Some r -> r | None -> Relevant)
  | FVar i -> (!fv_rel).(i)
  | Sort _ | Prod _ | Ind _ | Nat _ | PrimInt _ | PrimFloat _ | PrimString _ | PrimArray _ | Opaque _ -> Relevant
  | Lam (r, _, b) | Let (r, _, _, b) -> relev (r :: envr) b
  | App (f, _) -> relev envr f
  | Cast (x, _) -> relev envr x
  | Const (c, _) -> (match cinfo c with Some ci -> ci.cb.E.cst_relevance | None -> Relevant)
  | Construct (i, _, _) -> (match lookup_ind i with Some (_, o) -> o.E.ind_relevance | None -> Relevant)
  | Case (ci, _, _, _, _, _, _, _) -> ci.ci_relevance
  | Proj (p, _) -> (match lookup_ind p.proj_ind with
      | Some (_, o) -> (match Stdlib.List.nth_opt o.E.ind_projs (int_of_nat p.proj_arg) with Some pb -> pb.E.proj_relevance | None -> Relevant)
      | None -> Relevant)
  | Fix (ds, i) | CoFix (ds, i) -> if i < Array.length ds then (let (r, _, _, _) = ds.(i) in r) else Relevant

(* ---------- reduction ---------- *)
let whnf_core_cache : t Term_ids.t = Term_ids.create 1024
let whnf_cache : t Term_ids.t = Term_ids.create 1024
let body_of c u =
  match cinfo c with
  | None -> None
  | Some ci ->
    (match ci.cb.E.cst_body with
     | None -> None
     | Some b ->
       (match Hashtbl.find_opt bodies (c, u) with
        | Some r -> Some r
        | None ->
          let r = tr_constant u b in Hashtbl.add bodies (c, u) r; Some r))
let prof = Sys.getenv_opt "R160PROF" <> None
let prof_tbl : (int, int) Hashtbl.t = Hashtbl.create 64
let prof_fails : (string * node * node) list ref = ref []
let prof_nfail = ref 0
let prof_fail kn a b = if prof then begin incr prof_nfail; if !prof_nfail <= 400 && !prof_nfail mod 40 = 1 then prof_fails := (Byte_string.to_string (string_of_kername kn), a, b) :: !prof_fails end
let prof_hit c = if prof then Hashtbl.replace prof_tbl c (1 + try Hashtbl.find prof_tbl c with Not_found -> 0)
let nat_big = Z.of_int (int_of_string (env "R160NATBIG" "256"))
let natop_stuck_hook : (t -> bool) ref = ref (fun _ -> false)
let unfold t = if !natop_stuck_hook t then None else
  match t.n with
  | Const (c, u) -> prof_hit c; body_of c u
  | App ({ n = Const (c, u); _ }, args) -> prof_hit c; (match body_of c u with Some b -> Some (mk_app b args) | None -> None)
  | _ -> None
let delta_height t = if !natop_stuck_hook t then None else
  let h c = match cinfo c with Some ci when ci.cb.E.cst_body <> None -> Some ci.height | _ -> None in
  match t.n with
  | Const (c, _) -> h c
  | App ({ n = Const (c, _); _ }, _) -> h c
  | _ -> None
let closed_eval = Sys.getenv_opt "R160CLOSEDEVAL" <> Some "0"
let n_closedeval = ref 0
let same_head t s = match t.n, s.n with
  | Const (c, _), Const (c', _) -> c = c'
  | App ({ n = Const (c, _); _ }, _), App ({ n = Const (c', _); _ }, _) -> c = c'
  | _ -> false
let open_fix = Sys.getenv_opt "R160OPENFIX" <> Some "0"
let n_openfix = ref 0
let rec_iota = Sys.getenv_opt "R160RECIOTA" <> Some "0"
let n_reciota = ref 0
let fixhead c = match cinfo c with Some ci -> ci.fixpoint_head | None -> false
let is_ctor_app t = match t.n with
  | Construct _ | Nat _ -> true
  | App ({ n = Construct _; _ }, _) -> true
  | _ -> false
(* constructor view: inductive, index, instance, all arguments *)
let ctor_view t = match t.n with
  | Construct (i, k, u) -> Some (i, k, Some u, [||])
  | App ({ n = Construct (i, k, u); _ }, a) -> Some (i, k, Some u, a)
  | Nat (i, z) -> if Z.sign z = 0 then Some (i, 0, None, [||]) else Some (i, 1, None, [| mk (Nat (i, Z.pred z)) |])
  | _ -> None

let rev_sub a from =
  let n = Array.length a - from in Array.init n (fun i -> a.(Array.length a - 1 - i))
let bool_ind : inductive option ref = ref None
let find_bool c =
  match !bool_ind with
  | Some _ as r -> r
  | None ->
    let rec last (x : A.term) = match x with
      | A.Rocq_tProd (_, _, _, _, b) -> last b
      | A.Rocq_tInd (_, _, i, _) -> Some i
      | _ -> None in
    (match cinfo c with Some ci -> let r = last ci.cb.E.cst_type in bool_ind := r; r | None -> None)

let op_kind_ref : (kername -> inductive -> OracleNatRule.op_kind option) ref = ref (fun _ _ -> None)
let k_hook : (t -> t option) ref = ref (fun _ -> None)
let n_kiota = ref 0
let n_natstuck = ref 0 and n_peel = ref 0
let nat_open = Sys.getenv_opt "R160NATOPEN" <> Some "0"  (* operands are whnf-ed by the neutral-op guard anyway; R160NATOPEN=0 restores the closed-only gate *)
let closed (x : t) = x.mf = 0 && x.lb = 0
let succ_lazy = Sys.getenv_opt "R160SUCCLAZY" <> Some "0"
(* Expose local let values before beta substitution so applications with the
   same arguments share their instantiated bodies and reduction results. *)
let rec zeta_argument t =
  match t.n with
  | FVar i ->
    (match (!fv_body).(i) with Some body -> zeta_argument body | None -> t)
  | _ -> t

let rec whnf_core (t : t) : t =
  match t.n with
  | Sort _ | Prod _ | Lam _ | Const _ | Ind _ | Construct _ | Nat _
  | PrimInt _ | PrimFloat _ | PrimString _ | PrimArray _ | Opaque _ | Fix _ | CoFix _ -> t
  | Rel _ -> raise (Unknown "loose bvar")
  | FVar i -> (match (!fv_body).(i) with Some b -> whnf_core b | None -> t)
  | Let (_, d, _, b) -> tick (); whnf_core (inst [| d |] b)
  | Cast (x, _) -> whnf_core x
  | App _ | Case _ | Proj _ ->
    incr n_whnf;
    (match Term_ids.find_opt whnf_core_cache t.id with
     | Some r -> incr n_whnf_hit; r
     | None -> tick (); let r = whnf_core_step t in if not nocache then Term_ids.replace whnf_core_cache t.id r; r)
and whnf_core_step t =
  match t.n with
  | App (f, args) ->
    let f' = whnf_core f in
    (match f'.n with
     | Lam _ ->
       incr n_beta;
       let nargs = Array.length args in
       let rec peel b k = match b.n with Lam (_, _, b') when k < nargs -> peel b' (k + 1) | _ -> (b, k) in
       let (body, k) = peel f' 0 in
       let s = Array.init k (fun i -> zeta_argument args.(k - 1 - i)) in
       whnf_core (mk_app (inst s body) (Array.sub args k (nargs - k)))
     | Fix (ds, i) ->
       (match unfold_fix f' ds i args with
        | Some r -> whnf_core r
        | None -> if f' == f then t else mk_app f' args)
     | Const (c, _) when (match cinfo c with Some { cb = { E.cst_quot = Some Environment.QuotLift; _ }; _ } -> Array.length args >= 6 | _ -> false) ->
       let q = whnf args.(5) in
       (match q.n with
        | App ({ n = Const (m, _); _ }, qa) when Array.length qa = 3 &&
            (match cinfo m with Some { cb = { E.cst_quot = Some Environment.QuotMk; _ }; _ } -> true | _ -> false) ->
          whnf_core (mk_app args.(3) (Array.append [| qa.(2) |] (Array.sub args 6 (Array.length args - 6))))
        | _ -> t)
     | Const (c, u) when rec_iota && fixhead c ->
       (match body_of c u with
        | Some b ->
          let r = whnf_core (mk_app b args) in
          let stuck = (match r.n with
              | Fix _ | App ({ n = Fix _; _ }, _) | Lam _ -> true
              | _ -> false) in
          if stuck then (if f' == f then t else mk_app f' args) else (incr n_reciota; r)
        | None -> if f' == f then t else mk_app f' args)
     | _ -> if f' == f then t else whnf_core (mk_app f' args))
  | Case (ci, pu, _, _, _, _, d, brs) ->
    let d' = whnf d in
    (match ctor_view d' with
     | Some (ind, k, u, args) when ind = ci.ci_ind ->
       let ok = match u with None -> true | Some u -> TC.template_masked_compare (univ ()) ind u pu = Some true in
       if not ok || k >= Array.length brs then t else begin
         let npar = if u = None then 0 else int_of_nat ci.ci_npar in
         let (bc, body) = brs.(k) in
         if Array.length args - npar <> Array.length bc then raise (Unknown "case fields/let");
         incr n_iota;
         whnf_core (inst (rev_sub args npar) body)
       end
     | _ -> (match !k_hook t with Some b -> incr n_kiota; whnf_core b | None -> t))
  | Proj (p, c) ->
    let c' = whnf c in
    (match c'.n with
     | App ({ n = Construct (ind, _, _); _ }, args) when ind = p.proj_ind ->
       let i = int_of_nat p.proj_npars + int_of_nat p.proj_arg in
       if i < Array.length args then whnf_core args.(i) else t
     | _ -> t)
  | _ -> t
and unfold_fix f ds i args =
  if i >= Array.length ds then None else
  let (r, _, body, rarg) = ds.(i) in
  if r = Irrelevant || rarg >= Array.length args then None else
  let a = whnf args.(rarg) in
  if not (is_ctor_app a) then None else begin
    let n = Array.length ds in
    let s = Array.init n (fun j -> mk (Fix (ds, n - 1 - j))) in
    let args' = Array.copy args in args'.(rarg) <- a;
    Some (mk_app (inst s body) args')
  end
and reduce_nat t =
  match t.n with
  | App ({ n = Construct (ind, 1, _); _ }, [| x |]) when succ_lazy ->
    (* fold Nat.succ only over an argument that is already a literal: whnf of the argument
       here would walk an open Nat.add x n of a large literal n one successor at a time *)
    (match x.n with Nat (i, z) when i = ind -> Some (mk (Nat (i, Z.succ z))) | _ -> None)
  | App ({ n = Construct (ind, 1, _); _ }, [| x |]) ->
    (match (whnf x).n with Nat (i, z) when i = ind -> Some (mk (Nat (i, Z.succ z))) | _ -> None)
  | App ({ n = Const (c, []); _ }, args) when Array.length args = 2 ->
    (match cinfo c with
     | Some ci when ci.natop >= 0 && (nat_open || (closed args.(0) && closed args.(1))) ->
       (match (lit_whnf args.(0)).n with
        | Nat (i, a) ->
          (match (lit_whnf args.(1)).n with
           | Nat (i', b) when i = i' ->
             (match !op_kind_ref ci.kn i with
              | Some (OracleNatRule.Rocq_op_nat f) -> (match f a b with Some r -> incr n_natop; Some (mk (Nat (i, r))) | None -> None)
              | Some (OracleNatRule.Rocq_op_bool f) ->
                (match f a b with
                 | Some r -> incr n_natop; Some (mk (Construct (TemplateNatOracleProposal.oracle_boolean i, (if r then 1 else 0), [])))
                 | None -> None)
              | None -> None)
           | b -> prof_fail ci.kn (Nat (i, a)) b; None)
        | a -> prof_fail ci.kn a (whnf args.(1)).n; None)
     | _ -> None)
  | _ -> None
and lit_whnf x =
  (* whnf, then read a bounded chain of Nat.succ over a literal *)
  let w = whnf x in
  if not succ_lazy then w else
  let rec go y k = match y.n with
    | Nat _ -> Some (y, k)
    | App ({ n = Construct (ind, 1, _); _ }, [| z |]) when k < 256 ->
      (match go (whnf z) (k + 1) with
       | Some ({ n = Nat (i, _); _ }, _) as r when i = ind -> r
       | _ -> None)
    | _ -> None in
  (match w.n with
   | App ({ n = Construct (_, 1, _); _ }, _) ->
     (match go w 0 with Some ({ n = Nat (i, z); _ }, k) -> mk (Nat (i, Z.add z (Z.of_int k))) | _ -> w)
   | _ -> w)
and whnf (t : t) : t =
  match t.n with
  | Sort _ | Prod _ | Lam _ | Ind _ | Construct _ | Nat _
  | PrimInt _ | PrimFloat _ | PrimString _ | PrimArray _ | Opaque _ | Fix _ | CoFix _ -> t
  | _ ->
    (match Term_ids.find_opt whnf_cache t.id with
     | Some r -> incr n_whnf_hit; r
     | None ->
       let saved = !dstack in
       if prof then dstack := ("whnf", t, t) :: saved;
       let rec loop t =
         let t1 = whnf_core t in
         match reduce_nat t1 with
         | Some r -> loop r
         | None -> (match unfold t1 with Some r -> incr n_delta; tick (); loop r | None -> t1) in
       let r = loop t in dstack := saved; if not nocache then Term_ids.replace whnf_cache t.id r; r)

let () = natop_stuck_hook := (fun t ->
  Z.sign nat_big > 0 &&
  match t.n with
  | App ({ n = Const (c, []); _ }, [| a; b |]) ->
    (match cinfo c with
     | Some ci when ci.natop >= 0 && not (closed a && closed b) ->
       (* an open operand against a large closed literal: unfolding would recurse once per unit
          of the literal; keep the operation neutral instead (sound: only fewer conversions) *)
       (* an operand may be open yet evaluate to a literal (e.g. a reflected denotation over an
          open context), so decide on the whnf of both operands, not on closedness *)
       let lit x = match (whnf x).n with Nat (_, z) -> Some z | _ -> None in
       let big = function Some z -> Z.geq z nat_big | None -> false in
       let la = lit a and lb = lit b in
       (* the reference's Nat operations recurse on their SECOND argument (add, sub, mul, pow) or
          on both (ble, beq); a big literal in first position against a neutral second argument
          stops after one step when unfolded, so only a big second argument is kept neutral *)
       let r = la = None && big lb in
       if r then incr n_natstuck; r
     | _ -> false)
  | _ -> false)

(* ---------- definitional equality ---------- *)
let eq_cache : (int * int, unit) Hashtbl.t = Hashtbl.create 1024
let neq_cache : (int * int, unit) Hashtbl.t = Hashtbl.create 1024
let inst_cmp u v = u = v || (univ ()).TC.template_instance_compare u v = Some true
let masked ind u v = u = v || TC.template_masked_compare (univ ()) ind u v = Some true
let for_all2a f a b = Array.length a = Array.length b && (let rec go i = i >= Array.length a || (f a.(i) b.(i) && go (i + 1)) in go 0)
let debug = Sys.getenv_opt "R160DEBUG" <> None
let rec pp d (t : t) : string =
  if d <= 0 then "_" else
  let p = pp (d - 1) in
  let cname c = match (if c < Array.length !cinfos then (!cinfos).(c) else None) with
    | Some ci -> Byte_string.to_string (string_of_kername ci.kn) | None -> "c" ^ string_of_int c in
  match t.n with
  | Rel i -> "#" ^ string_of_int i
  | FVar i -> "x" ^ string_of_int i
  | Sort _ -> "Sort"
  | Prod (_, a, b) -> "(Pi " ^ p a ^ ", " ^ p b ^ ")"
  | Lam (_, a, b) -> "(fun " ^ p a ^ " => " ^ p b ^ ")"
  | Let (_, v, a, b) -> "(let " ^ p v ^ " : " ^ p a ^ " in " ^ p b ^ ")"
  | App (f, a) -> "(" ^ p f ^ " " ^ String.concat " " (Array.to_list (Array.map p a)) ^ ")"
  | Const (c, _) -> cname c
  | Ind (i, _) -> "I:" ^ Byte_string.to_string (string_of_kername i.inductive_mind)
  | Construct (i, k, _) -> "C:" ^ Byte_string.to_string (string_of_kername i.inductive_mind) ^ "." ^ string_of_int k
  | Case (_, _, ps, _, r, inv, d, brs) -> "(case " ^ p d ^ " params[" ^ String.concat " " (Array.to_list (Array.map p ps)) ^ "] inv[" ^ (match inv with Some a -> String.concat " " (Array.to_list (Array.map p a)) | None -> "-") ^ "] ret " ^ p r ^ " brs " ^ String.concat " | " (Array.to_list (Array.map (fun (_, b) -> p b) brs)) ^ ")"
  | Proj (pr, c) -> p c ^ ".(" ^ string_of_int (int_of_nat pr.proj_arg) ^ ")"
  | Fix (_, i) -> "fix" ^ string_of_int i
  | CoFix _ -> "cofix"
  | Nat (_, z) -> Z.to_string z
  | PrimInt i -> Uint63.to_string i
  | PrimFloat f -> Float64.to_hex_string f
  | PrimString s -> Printf.sprintf "%S" (Pstring.to_string s)
  | PrimArray (_, xs, default, a) ->
    Printf.sprintf "(primitive array with %d elements, default %s : %s)"
      (Array.length xs) (p default) (p a)
  | Cast (x, a) -> "(" ^ p x ^ " : " ^ p a ^ ")"
  | Opaque _ -> "opaque"
let infer_hook : (t -> t) ref = ref (fun _ -> raise (Unknown "infer hook"))
let fresh rs = Array.map (fun r -> new_fvar r None) rs
let typed_eta_pending = Hashtbl.create 32

let faildbg = Sys.getenv_opt "R160FAILDBG" <> None
let n_faildbg = ref 0

(* Unfold saturated projections before comparing discarded record fields.
   When the projected function is itself applied, congruence can be much
   cheaper than unfolding a whole instance hierarchy. Try that first only
   for identical receivers and parameters, with matching operand heads.
   This chooses the order of the checks. Every argument still needs deq. *)
let prefer_projection_reduction c a b =
  let nargs = Array.length a in
  let rec matching_operands i =
    i = nargs ||
    ((a.(i) == b.(i) || same_head a.(i) b.(i)) && matching_operands (i + 1)) in
  let rec projection_body remaining = function
    | A.Rocq_tLambda (_, _, _, _, body) when remaining > 0 ->
        projection_body (remaining - 1) body
    | A.Rocq_tCast (_, _, body, _, _) -> projection_body remaining body
    | A.Rocq_tProj (_, _, _, A.Rocq_tRel _) ->
        let supplied = nargs - remaining in
        remaining = 0 || not (same_elements a b (supplied - 1) &&
                              matching_operands supplied)
    | _ -> false
  in
  match cinfo c with
  | Some { cb = { E.cst_body = Some body; _ }; _ } -> projection_body nargs body
  | _ -> false

let rec deq (t : t) (s : t) : bool =
  if t == s then true else begin
    incr n_deq; tick ();
    let key = if t.id <= s.id then (t.id, s.id) else (s.id, t.id) in
    if Hashtbl.mem eq_cache key then (incr n_deq_hit; true)
    else if Hashtbl.mem neq_cache (t.id, s.id) then (incr n_deq_hit; false)
    else begin
      let saved = !dstack in
      if prof then dstack := ("deq", t, s) :: saved;
      let r = deq_main t s in
      dstack := saved;
      if (not r) && faildbg && !n_faildbg < 60 then begin
        incr n_faildbg; Printf.eprintf "R160 FAIL %s\n  vs %s\n%!" (pp 5 t) (pp 5 s) end;
      if not nocache then (if r then Hashtbl.replace eq_cache key () else Hashtbl.replace neq_cache (t.id, s.id) ());
      r
    end
  end
and deq_main t s =
  if relev [] t = Irrelevant then true else
  let t1 = whnf_core t and s1 = whnf_core s in
  if t1 == s1 then true else
  match quick t1 s1 with Some b -> b | None -> lazy_delta t1 s1
and quick t s = match t.n, s.n with
  | Sort a, Sort b -> Some ((univ ()).TC.template_sort_compare a b = Some true)
  | Lam _, Lam _ | Prod _, Prod _ -> Some (deq_binding [] t s)
  | Nat (_, a), Nat (_, b) -> Some (Z.equal a b)
  | PrimInt i, PrimInt j -> Some (Uint63.equal i j)
  | PrimFloat f, PrimFloat g -> Some (Float64.equal f g)
  | PrimString s, PrimString t -> Some (Pstring.equal s t)
  | _ -> None
and deq_binding sub t s =
  match t.n, s.n with
  | Lam (r, a, b), Lam (r', a', b') ->
    (a == a' || deq (inst (Array.of_list sub) a) (inst (Array.of_list sub) a')) &&
    deq_binding (new_tfvar r (inst (Array.of_list sub) a) None :: sub) b b'
  | Prod (r, a, b), Prod (r', a', b') ->
    r = r' && (a == a' || deq (inst (Array.of_list sub) a) (inst (Array.of_list sub) a')) &&
    deq_binding (new_tfvar r (inst (Array.of_list sub) a) None :: sub) b b'
  | _ -> let su = Array.of_list sub in deq (inst su t) (inst su s)
and lazy_delta t s =
  (* t, s in whnf_core form *)
  let continue_ t' s' =
    if t' == s' then true else
    match quick t' s' with Some b -> b | None -> lazy_delta t' s' in
  match reduce_nat t, reduce_nat s with
  | Some t', _ -> continue_ (whnf_core t') s
  | None, Some s' -> continue_ t (whnf_core s')
  | None, None ->
    match delta_height t, delta_height s with
    | None, None -> finish t s || typed_eta t s
    | Some _, None -> un_l t s continue_
    | None, Some _ -> un_r t s continue_
    | Some ht, Some hs ->
      if ht > hs then un_l t s continue_
      else if hs > ht then un_r t s continue_
      else begin
        let same () = match t.n, s.n with
          | Const (c, u), Const (c', u') -> c = c' && inst_cmp u u'
          | App ({ n = Const (c, u); _ }, a), App ({ n = Const (c', u'); _ }, b) ->
            c = c' && Array.length a = Array.length b && inst_cmp u u' &&
            for_all2a deq a b
          | _ -> false in
        let reduce () =
          if closed_eval && t.mf = 0 && t.lb = 0 && s.mf = 0 && s.lb = 0 && same_head t s
             && (whnf t != t || whnf s != s) then
            (incr n_closedeval; continue_ (whnf t) (whnf s))
          else match unfold t, unfold s with
            | Some t', Some s' -> incr n_delta; incr n_delta; tick (); continue_ (whnf_core t') (whnf_core s')
            | _ -> false in
        match t.n, s.n with
        | App ({ n = Const (c, u); _ }, a), App ({ n = Const (c', u'); _ }, b)
          when c = c' && Array.length a = Array.length b ->
          (* One unfolding can discard expensive arguments. If that does
             not settle equality, preserve both alternatives even for a
             projected function whose reduction leaves a neutral term. *)
          (ht = max_int &&
           ((arr_eq a b && inst_cmp u u') ||
            match unfold t, unfold s with
            | Some l, Some r -> whnf_core l == whnf_core r
            | _ -> false)) ||
          (if prefer_projection_reduction c a b then reduce () || same ()
           else same () || reduce ())
        | _ -> same () || reduce ()
      end
and un_l t s k = match unfold t with Some t' -> incr n_delta; tick (); k (whnf_core t') s | None -> false
and un_r t s k = match unfold s with Some s' -> incr n_delta; tick (); k t (whnf_core s') | None -> false
and finish t s =
  (match t.n, s.n with
   | Const (c, u), Const (c', u') -> c = c' && inst_cmp u u'
   | Ind (i, u), Ind (i', u') -> i = i' && masked i u u'
   | Construct (i, k, u), Construct (i', k', u') -> i = i' && k = k' && masked i u u'
   | Proj (p, a), Proj (p', b) -> p = p' && deq a b
   | App (f, a), App (g, b) -> Array.length a = Array.length b && (f == g || finish f g) && for_all2a deq a b
   | Case (ci, u, ps, pc, r, inv, d, brs), Case (ci', u', ps', pc', r', inv', d', brs') ->
     ci = ci' && inst_cmp u u' && for_all2a deq ps ps' &&
     (match inv, inv' with None, None -> true | Some a, Some b -> for_all2a deq a b | _ -> false) &&
     deq d d' && Array.length pc = Array.length pc' &&
     (let fv = fresh (Array.map rel_of pc) in let su = rev_sub fv 0 in deq (inst su r) (inst su r')) &&
     for_all2a (fun (c, b) (c', b') -> Array.length c = Array.length c' &&
                                       (let su = rev_sub (fresh (Array.map rel_of c)) 0 in deq (inst su b) (inst su b'))) brs brs'
   | Fix (ds, i), Fix (ds', i') | CoFix (ds, i), CoFix (ds', i') ->
     i = i' && Array.length ds = Array.length ds' &&
     (let su = rev_sub (fresh (Array.map (fun (r, _, _, _) -> r) ds)) 0 in
      for_all2a (fun (r, a, b, ra) (r', a', b', ra') -> r = r' && ra = ra' && deq a a' && deq (inst su b) (inst su b')) ds ds')
   | PrimArray (u, xs, d, a), PrimArray (v, ys, e, b) ->
     inst_cmp [u] [v] && deq a b && deq d e && for_all2a deq xs ys
   | Opaque a, Opaque b -> a = b
   | _ -> false)
  || eta t s || eta s t || nat_ctor t s || nat_ctor s t || struct_eta t s || struct_eta s t || unit_eta t s
  || add_peel t s || add_peel s t
and add_peel t s =
  (* a neutral (stuck) addition [a + n] with a literal n >= 1 is definitionally [succ (a + (n-1))]
     (Nat.add recurses on its second argument); peel against a successor, or against another
     addition with a smaller literal, instead of unfolding n times *)
  match t.n with
  | App ({ n = Const (c, []); _ } as hd, [| a; b |]) ->
    (match cinfo c with
     | Some ci when ci.natop >= 0 ->
       (match (whnf b).n with
        | Nat (i, n) when Z.sign n > 0 && is_nat_add ci.kn i ->
          let add_lit z = mk_app hd [| a; mk (Nat (i, z)) |] in
          (match s.n with
           | App ({ n = Construct (i', 1, _); _ }, [| y |]) when i' = i -> incr n_peel; deq (add_lit (Z.pred n)) y
           | App ({ n = Const (c', []); _ }, [| a'; b' |]) when c' = c ->
             (match (whnf b').n with
              | Nat (i', m) when i' = i && Z.sign m > 0 && Z.lt m n -> incr n_peel; deq (add_lit (Z.sub n m)) a'
              | _ -> false)
           | _ -> false)
        | _ -> false)
     | _ -> false)
  | _ -> false
and is_nat_add kn i =
  match !op_kind_ref kn i with
  | Some (OracleNatRule.Rocq_op_nat f) ->
    let z = Z.of_int in f (z 3) (z 2) = Some (z 5) && f (z 2) (z 3) = Some (z 5) && f (z 0) (z 0) = Some (z 0)
  | _ -> false
and unit_eta t s =
  (* eta for records with zero projections: any two inhabitants of the same such type are convertible *)
  let ty x = try Some (whnf (!infer_hook x)) with Unknown _ | Reject _ | Not_found -> None in
  match ty t with
  | Some a ->
    let hd = match a.n with Ind (i, _) -> Some i | App ({ n = Ind (i, _); _ }, _) -> Some i | _ -> None in
    (match hd with
     | Some ind ->
       (match lookup_ind ind with
        | Some (_, o) when TC.template_eta_record o && o.E.ind_projs = [] ->
          (match ty s with Some b -> deq a b | None -> false)
        | _ -> false)
     | None -> false)
  | None -> false
and eta t s = match t.n, s.n with
  | Lam _, Lam _ -> false
  | Lam (r, a, b), _ -> let fv = new_tfvar r a None in deq (inst [| fv |] b) (mk_app s [| fv |])
  | _ -> false
and nat_ctor t s = match t.n, s.n with
  | Nat (i, z), Construct (i', 0, _) -> i = i' && Z.sign z = 0
  | Nat (i, z), App ({ n = Construct (i', 1, _); _ }, [| x |]) -> i = i' && Z.sign z > 0 && deq (mk (Nat (i, Z.pred z))) x
  | _ -> false
and struct_eta t s =
  match ctor_view t with
  | Some (ind, 0, Some _, args) when not (is_ctor_app s) ->
    (match lookup_ind ind with
     | Some (m, o) when TC.template_eta_record o ->
       let npar = int_of_nat m.E.ind_npars in
       let nf = Array.length args - npar in
       nf >= 0 && nf = Stdlib.List.length o.E.ind_projs && nf > 0 &&
       (let rec go i = i >= nf ||
                       (deq args.(npar + i) (mk (Proj ({ proj_ind = ind; proj_npars = m.E.ind_npars; proj_arg = nat_of_int i }, s))) && go (i + 1)) in go 0)
     | _ -> false)
  | _ -> false
and typed_eta t s =
  let key = min t.id s.id, max t.id s.id in
  if t.lb <> 0 || s.lb <> 0 || Hashtbl.mem typed_eta_pending key then false
  else begin
    (* Inferring a carrier can itself require conversion of the same pair. *)
    Hashtbl.add typed_eta_pending key ();
    Fun.protect ~finally:(fun () -> Hashtbl.remove typed_eta_pending key)
      (fun () ->
        let carrier term =
          try Some (whnf (!infer_hook term))
          with Unknown _ | Reject _ | Not_found -> None in
        let same_carrier ty =
          match carrier s with Some other -> deq ty other | None -> false in
        match carrier t with
        | Some ({ n = Prod (relevance, domain, _); _ } as ty) when same_carrier ty ->
          let argument = [| new_tfvar relevance domain None |] in
          deq (mk_app t argument) (mk_app s argument)
        | Some ({ n = Ind (ind, _) | App ({ n = Ind (ind, _); _ }, _); _ } as ty) ->
          (match lookup_ind ind with
           | Some (mutual, record)
             when record.E.ind_projs <> [] && TC.template_eta_record record && same_carrier ty ->
             let rec compare_fields index = function
               | [] -> true
               | field :: fields ->
                 let projection = {
                   proj_ind = ind; proj_npars = mutual.E.ind_npars; proj_arg = index
                 } in
                 (field.E.proj_relevance = Irrelevant ||
                  deq (mk (Proj (projection, t))) (mk (Proj (projection, s)))) &&
                 compare_fields (S index) fields
             in
             compare_fields O record.E.ind_projs
           | _ -> false)
        | _ -> false)
  end

(* ---------- per-declaration parameters ---------- *)
let cur_vs : (Universes.Sort.t -> bool) ref = ref (fun _ -> false)
let cur_vi : (Obj.t -> Universes.Instance.t -> bool) ref = ref (fun _ _ -> false)
let cur_sigs : Obj.t ref = ref (Obj.repr 0)

let r160_bs (b : Byte_string.t) : string = Byte_string.to_string b
let rec r160_sh d (t : A.term) : string =
  if d = 0 then "_" else
  let f = r160_sh (d - 1) in
  match t with
  | A.Rocq_tRel (_, _, n) -> "#" ^ string_of_int (int_of_nat n)
  | A.Rocq_tSort _ -> "Sort"
  | A.Rocq_tProd (_, _, _, a, b) -> "(Pi " ^ f a ^ ". " ^ f b ^ ")"
  | A.Rocq_tLambda (_, _, _, a, b) -> "(fun " ^ f a ^ ". " ^ f b ^ ")"
  | A.Rocq_tLetIn (_, _, _, a, ty, b) -> "(let " ^ f a ^ " : " ^ f ty ^ " in " ^ f b ^ ")"
  | A.Rocq_tApp (_, _, h, xs) -> "(" ^ f h ^ " " ^ String.concat " " (Stdlib.List.map f xs) ^ ")"
  | A.Rocq_tConst (_, _, kn, _) -> "C:" ^ r160_bs (Kernames.string_of_kername kn)
  | A.Rocq_tInd (_, _, ind, _) -> "I:" ^ r160_bs (Kernames.string_of_kername ind.Kernames.inductive_mind)
  | A.Rocq_tConstruct (_, _, ind, k, _) -> "K" ^ string_of_int (int_of_nat k) ^ ":" ^ r160_bs (Kernames.string_of_kername ind.Kernames.inductive_mind)
  | A.Rocq_tCase (_, _, _, _, c, _) -> "(case " ^ f c ^ ")"
  | A.Rocq_tProj (_, _, _, c) -> "(proj " ^ f c ^ ")"
  | A.Rocq_tFix (_, _, ds, i) -> "(fix" ^ string_of_int (Stdlib.List.length ds) ^ ")"
  | A.Rocq_tCast (_, _, a, _, _) -> f a
  | _ -> "?"
let r160_gdbg (src : A.term TemplateBasicAst.mfixpoint) =
  if Sys.getenv_opt "R160GDBG" <> None then
    Stdlib.List.iter (fun (d : A.term TemplateBasicAst.def) ->
      let rec nth_dom t n = match t with
        | A.Rocq_tProd (_, _, _, a, b) -> if n = 0 then r160_sh 6 a else nth_dom b (n - 1)
        | A.Rocq_tLetIn (_, _, _, _, _, b) -> nth_dom b n
        | _ -> "NOPROD" in
      let k = nth_dom d.TemplateBasicAst.dtype (int_of_nat d.TemplateBasicAst.rarg) in
      Printf.eprintf "R160GDBG fix lam=%b rarg=%d ind=%s\n type=%s\n%!"
        (A.isLambda d.TemplateBasicAst.dbody) (int_of_nat d.TemplateBasicAst.rarg) k
        (r160_sh 40 d.TemplateBasicAst.dtype)) src
let cur_guard : (bool -> Obj.t -> Obj.t -> bool) ref = ref (fun _ _ _ -> false)
let decl_seq = ref 0
let t_reg = ref 0.
let reg_cache : (inductive, TemplateNatOracleRegistry.oracle_flags) Hashtbl.t = Hashtbl.create 7
let reg_tried : (inductive, int) Hashtbl.t = Hashtbl.create 7

(* Follow the extracted worker's validation path. The hint only selects a
   candidate. Both literal families and the entry certificate must check
   before evaluating any gcd. Cache successes and failures for this scope. *)
let gcd_cache = Hashtbl.create 4
let validate_gcd kn ind =
  let module W = TemplateNatWorkerEvaluator in
  let boolean = W.arithmetic_worker_boolean_family ind in
  let declarations = Obj.obj !cur_decls in
  let fn = A.cached_Rocq_tConst kn [] in
  TemplateNatLiteralInference.template_nat_literal_type declarations ind <> None &&
  TemplateNatBooleanType.template_boolean_literal_type declarations boolean <> None &&
  match TemplateNatGcdCandidates.arithmetic_gcd_entry_candidate declarations ind boolean fn with
  | None -> false
  | Some entry ->
    let check = TemplateNatGcdEntryRegistration.arithmetic_gcd_entry_check
      declarations (univ ()) !cur_vs (Obj.magic !cur_vi) ind boolean entry in
    check.Partial.value (Obj.repr ()) = Some ()

let gcd_op kn ind =
  let key = kn, ind in
  let valid =
    match Hashtbl.find_opt gcd_cache key with
    | Some valid -> valid
    | None ->
      let valid = validate_gcd kn ind in
      Hashtbl.add gcd_cache key valid;
      valid in
  if valid then
    Some (OracleNatRule.Rocq_op_nat
      (TemplateNatOracleRegistry.oracle_checked NatLit.NatGcd))
  else None

(* Other operations require the reference registry to validate them. *)
let op_kind kn ind =
  if Mode.register_nat && snd kn = gcd_name then gcd_op kn ind else
  let module R = TemplateNatOracleRegistry in
  let boolean = TemplateNatOracleProposal.oracle_boolean ind in
  match (match Hashtbl.find_opt reg_cache ind with Some f -> R.oracle_ops ind f kn | None -> None) with
  | Some k -> Some k
  | None when not Mode.register_nat -> None
  | None ->
    if Hashtbl.find_opt reg_tried ind = Some !decl_seq then None else begin
      Hashtbl.replace reg_tried ind !decl_seq;
      let decls = Obj.obj !cur_decls in
      if TemplateNatLiteralInference.template_nat_literal_type (Obj.magic decls) ind = None
      || TemplateNatBooleanType.template_boolean_literal_type (Obj.magic decls) boolean = None then None
      else begin
        let t0 = now () in
        let f = (R.oracle_registration (Obj.magic decls) (univ ()) !cur_vs (Obj.magic !cur_vi) ind boolean).Partial.value (Obj.repr ()) in
        t_reg := !t_reg +. now () -. t0;
        Hashtbl.replace reg_cache ind f; R.oracle_ops ind f kn
      end
    end
let () = op_kind_ref := op_kind

(* ---------- inference (locally nameless: binders opened with typed fvars) ---------- *)
let infer_cache : t Term_ids.t = Term_ids.create 1024
let n_infer = ref 0 and n_infer_hit = ref 0
let rel_of_sort s = Universes.relevance_of_family (Universes.Sort.to_family s)
let reject m = raise (Reject m)
(* Consecutive binders can be opened together. Each domain sees only
   the preceding variables, nearest first. Keep explicit local contexts
   on the ordinary path and let closed tails reuse the inference cache. *)
let open_pending xs t =
  if t.lb = 0 then t else
  match xs with
  | [] -> t
  | [x] -> inst [|x|] t
  | _ -> inst (Array.of_list xs) t

let primitive_type registered instance =
  let retro = (univ ()).TC.template_retroknowledge in
  match registered retro with
  | Some name ->
    (match Hashtbl.find_opt kn_tbl name with
     | Some id when Stdlib.Option.is_some (cinfo id) -> mk (Const (id, instance))
     | _ -> reject "undeclared primitive type")
  | None -> reject "unregistered primitive type"

let rec infer t = infer_in None t
and infer_in context (t : t) : t =
  match t.n with
  | FVar i -> (match (!fv_type).(i) with Some ty -> ty | None -> raise (Unknown "untyped fvar"))
  | Rel _ ->
    if !strict_inference then reject "loose bvar" else raise (Unknown "loose bvar")
  | _ ->
    incr n_infer;
    (match Term_ids.find_opt infer_cache t.id with
     | Some r -> incr n_infer_hit; r
     | None -> tick (); let r = infer_step context t in Term_ids.replace infer_cache t.id r; r)
and infer_step context t =
  let bind relevance ty body = match context with
    | None -> new_tfvar relevance ty body, None
    | Some locals ->
      let binding = typed_binding locals relevance ty body in
      binding, Some (binding :: locals)
  in
  match t.n with
  | Sort s -> if !cur_vs s then mk (Sort (Universes.Sort.super s)) else reject "sort"
  | Prod (r, a, b) ->
    let rec product context xs r a b =
      let a = open_pending xs a in
      let sa = sort_of_in context a in
      if rel_of_sort sa <> r then reject "prod relevance";
      let x, inner = bind r a None in
      let xs = x :: xs in
      let sb = match inner, b.n with
        | None, Prod (r, a, body) when b.lb > 0 -> product None xs r a body
        | _ -> sort_of_in inner (open_pending xs b)
      in
      Universes.Sort.sort_of_product sa sb
    in
    mk (Sort (product context [] r a b))
  | Lam (r, a, b) ->
    let rec lambda context xs r a b =
      let a = open_pending xs a in
      let sa = sort_of_in context a in
      if rel_of_sort sa <> r then reject "lambda relevance";
      let x, inner = bind r a None in
      let xs = x :: xs in
      let tb = match inner, b.n with
        | None, Lam (r, a, body) when b.lb > 0 -> lambda None xs r a body
        | _ -> infer_in inner (open_pending xs b)
      in
      mk (Prod (r, a, abstract1 (match x.n with FVar i -> i | _ -> assert false) tb))
    in
    lambda context [] r a b
  | Let (r, d, a, b) ->
    let sa = sort_of_in context a in
    if rel_of_sort sa <> r then reject "let relevance";
    check d a;
    let x, inner = bind r a (Some d) in
    let tb = infer_in inner (inst [| x |] b) in
    inst [| d |] (abstract1 (match x.n with FVar i -> i | _ -> assert false) tb)
  | App (f, args) ->
    let n = Array.length args in
    let ft = ref (infer f) and j = ref 0 in
    for i = 0 to n - 1 do
      let pending () = Array.init (i - !j) (fun k -> args.(i - 1 - k)) in
      (match (!ft).n with
       | Prod (_, dom, cod) -> check args.(i) (inst (pending ()) dom); ft := cod
       | _ ->
         let ft' = whnf (inst (pending ()) !ft) in
         j := i;
         (match ft'.n with
          | Prod (_, dom, cod) -> check args.(i) dom; ft := cod
          | _ -> reject "application head is not a product"))
    done;
    inst (Array.init (n - !j) (fun k -> args.(n - 1 - k))) !ft
  | Const (c, u) ->
    (match cinfo c with
     | None -> reject "unknown constant"
     | Some ci ->
       if not (!cur_vi (Obj.repr ci.cb.E.cst_universes) u) then reject "constant instance";
       (match Hashtbl.find_opt types (c, u) with
        | Some r -> r
        | None ->
          let ty = ci.cb.E.cst_type in
          let r = tr_constant u ty in
          Hashtbl.add types (c, u) r; r))
  | Ind (ind, u) -> global_head (A.cached_Rocq_tInd ind u)
  | Construct (ind, k, u) -> global_head (A.cached_Rocq_tConstruct ind (nat_of_int k) u)
  | Proj (p, c) ->
    let ct = whnf (infer c) in
    let (ind, u, params) = match ct.n with
      | Ind (i, u) -> (i, u, [||])
      | App ({ n = Ind (i, u); _ }, a) -> (i, u, a)
      | _ -> reject "projection of a non inductive" in
    if ind <> p.proj_ind || Array.length params <> int_of_nat p.proj_npars then reject "projection shape";
    (match TemplateDirectCheckEliminations.direct_projection_decl (Obj.magic (Obj.obj !cur_decls)) p with
     | None -> reject "projection declaration"
     | Some pd ->
       let ty = tr (A.subst_instance_constr u (Obj.magic (E.proj_type (Obj.magic pd)))) in
       let np = Array.length params in
       inst (Array.init (np + 1) (fun k -> if k = 0 then c else params.(np - k))) ty)
  | Nat (ind, _) ->
    (match TemplateNatLiteralInference.template_nat_literal_type (Obj.magic (Obj.obj !cur_decls)) ind with
     | Some ty -> tr (Obj.magic ty)
     | None -> reject "nat literal")
  | PrimInt _ -> primitive_type Environment.Retroknowledge.retro_int63 []
  | PrimFloat _ -> primitive_type Environment.Retroknowledge.retro_float64 []
  | PrimString _ -> primitive_type Environment.Retroknowledge.retro_string []
  | PrimArray (u, xs, default, element_type) ->
    let array_type = primitive_type Environment.Retroknowledge.retro_array [u] in
    let sort = Universes.Sort.Rocq_sType u in
    if not (!cur_vs sort) then reject "primitive array universe";
    check element_type (mk (Sort sort));
    check default element_type;
    Array.iter (fun element -> check element element_type) xs;
    mk_app array_type [|element_type|]
  | Case (ci, u, ps, pcn, r, inv, d, brs) -> infer_case ci u ps pcn r inv d brs
  | Fix (ds, i) ->
    (* closed fixpoints only: the guard (the reference's, a parameter) is called on the source node in the empty context *)
    (match Hashtbl.find_opt fix_src t.id with
     | Some (A.Rocq_tFix (_, _, src, _)) when t.lb = 0 && t.mf = 0 && i < Array.length ds ->
       let n = Array.length ds in
       Array.iter (fun (r, ty, _, _) -> if rel_of_sort (sort_of ty) <> r then reject "fix relevance") ds;
       let xs = Array.init n (fun k -> let (r, ty, _, _) = ds.(n - 1 - k) in new_tfvar r ty None) in
       Array.iter (fun (_, ty, b, _) -> check (inst xs b) ty) ds;
       if not (!cur_guard false (Obj.repr []) (Obj.repr src)) then (r160_gdbg src; reject "guard");
       let (_, ty, _, _) = ds.(i) in ty
     | _ when open_fix && t.lb = 0 && i < Array.length ds ->
       (* open fixpoint: read the fvar context and the fixpoint back to Template and call the reference guard there *)
       let n = Array.length ds in
       Array.iter (fun (r, ty, _, _) -> if rel_of_sort (sort_of ty) <> r then reject "fix relevance") ds;
       let xs = Array.init n (fun k -> let (r, ty, _, _) = ds.(n - 1 - k) in new_tfvar r ty None) in
       Array.iter (fun (_, ty, b, _) -> check (inst xs b) ty) ds;
       let m = t.mf in
       let ctx = ref [] in
       for j = 0 to m - 1 do
         let ty = match (!fv_type).(j) with Some ty -> ty | None -> raise (Unknown "fix open: untyped fvar") in
         ctx := { TemplateBasicAst.decl_name = anon (!fv_rel).(j); TemplateBasicAst.decl_body = Option.map (rb j 0) (!fv_body).(j);
                  TemplateBasicAst.decl_type = rb j 0 ty } :: !ctx
       done;
       let src = rb_defs m 0 ds in
       incr n_openfix;
       if not (!cur_guard false (Obj.repr !ctx) (Obj.repr src)) then (r160_gdbg src; reject "guard");
       let (_, ty, _, _) = ds.(i) in ty
     | _ -> raise (Unknown "infer fix open"))
  | CoFix _ -> raise (Unknown "infer cofix")
  | Cast (x, a) ->
    ignore (sort_of_in context a);
    check x a;
    a
  | Opaque _ -> raise (Unknown "infer other")
  | FVar _ | Rel _ -> assert false
and open_ctx (ctxl : A.term TemplateBasicAst.context_decl list) (outer : t array) : t array =
  (* ctxl outermost first; decl j sees j previous decls then the outer placeholders; returns fvars outermost first *)
  let xs = ref [] in
  Stdlib.List.iter (fun d ->
      let s = Array.append (Array.of_list !xs) outer in
      let ty = inst s (tr d.TemplateBasicAst.decl_type) in
      let bd = match d.TemplateBasicAst.decl_body with None -> None | Some b -> Some (inst s (tr b)) in
      let x = new_tfvar (rel_of d.TemplateBasicAst.decl_name) ty bd in
      xs := x :: !xs) ctxl;
  Array.of_list (Stdlib.List.rev !xs)
and infer_case ci u ps pcn r inv d brs =
  let idxs = match inv with Some a -> a | None -> reject "case without inversion" in
  let decls = Obj.obj !cur_decls in
  match lookup_ind ci.ci_ind with
  | None -> reject "case inductive"
  | Some (md, id) ->
    let np = Array.length ps and m = Array.length idxs in
    if not (!cur_vi (Obj.repr md.E.ind_universes) u) then reject "case instance";
    if np <> int_of_nat md.E.ind_npars then reject "case params";
    if Stdlib.List.length id.E.ind_indices <> m || Array.length pcn <> m + 1 then reject "case indices";
    let self_decl = A.Env.vass { binder_name = Rocq_nAnon; binder_relevance = id.E.ind_relevance } (A.cached_Rocq_tSort Universes.Sort.type0) in
    if not (TemplateDirectCheckEliminations.direct_case_names (Array.to_list pcn) (Obj.magic (Obj.repr self_decl :: Obj.magic id.E.ind_indices))) then reject "case names";
    (* parameters and indices against the inductive telescope *)
    let tel : A.term TemplateBasicAst.context_decl list = Obj.magic (TC.template_inductive_telescope u md id) in
    let args = Array.append ps idxs in
    if Stdlib.List.length tel <> Array.length args then raise (Unknown "case telescope length");
    Stdlib.List.iteri (fun j dc ->
        if dc.TemplateBasicAst.decl_body <> None then raise (Unknown "case telescope let");
        let s = Array.init j (fun k -> args.(j - 1 - k)) in
        check args.(j) (inst s (tr dc.TemplateBasicAst.decl_type))) tel;
    (* placeholder parameters: parameter i is the outer variable Rel (np - 1 - i) *)
    let ph = Stdlib.List.init np (fun i -> A.cached_Rocq_tRel (nat_of_int (np - 1 - i))) in
    let p' = { A.puinst = u; A.pparams = ph; A.pcontext = Array.to_list pcn; A.preturn = A.cached_Rocq_tRel O; A.pinvert = None } in
    let outer = Array.init np (fun k -> ps.(np - 1 - k)) in
    let delta = match TC.template_predicate_context ci md id (Obj.magic p') with Some c -> c | None -> reject "case predicate context" in
    let xs = open_ctx (Stdlib.List.rev (Obj.magic delta)) outer in
    if Array.length xs <> m + 1 then reject "case predicate context length";
    let s = sort_of (inst (rev_sub xs 0) r) in
    if not (TemplateDirectCheckEliminations.direct_case_shape ci (Obj.magic md) (Obj.magic id) (Obj.magic p') s) then reject "case shape";
    check d (mk_app (mk (Ind (ci.ci_ind, u))) args);
    let ctors = Array.of_list id.E.ind_ctors in
    if Array.length ctors <> Array.length brs then reject "case branch count";
    Array.iteri (fun k cd ->
        let (bcn, body) = brs.(k) in
        if not (TemplateDirectCheckEliminations.direct_case_names (Array.to_list bcn) (Obj.magic cd.E.cstr_args)) then reject "case branch names";
        match TC.template_branch_application ci md id (Obj.magic p') cd (nat_of_int k) (Array.to_list bcn) with
        | None -> reject "case branch application"
        | Some (fields, a) ->
          let ys = open_ctx (Stdlib.List.rev (Obj.magic fields)) outer in
          if Array.length ys <> Array.length bcn then raise (Unknown "case branch fields");
          let sF = Array.append (rev_sub ys 0) outer in
          (match (Obj.magic a : A.term) with
           | A.Rocq_tApp (_, _, _, al) when Stdlib.List.length al = m + 1 ->
             let al = Array.of_list (Stdlib.List.map (fun x -> inst sF (tr x)) al) in
             let expected = inst (rev_sub al 0) r in
             check (inst (rev_sub ys 0) body) expected
           | _ -> raise (Unknown "case branch type shape"))) ctors;
    inst (Array.append [| d |] (rev_sub idxs 0)) r
and k_reduce t =
  (* the reference's singleton rule for an irrelevant inductive (p_case_step, Irrelevant): one constructor without fields,
     elimination into any sort, and the motive at the scrutinee's indices convertible with the branch type *)
  match t.n with
  | Case (ci, u, ps, pcn, r, Some idxs, d, [| (bcn, body) |]) when Array.length bcn = 0 ->
    (match lookup_ind ci.ci_ind with
     | Some (md, id) when id.E.ind_relevance = Irrelevant && id.E.ind_kelim = Universes.IntoAny ->
       (match id.E.ind_ctors with
        | [cd] when cd.E.cstr_args = [] ->
          let np = Array.length ps and m = Array.length idxs in
          let ph = Stdlib.List.init np (fun i -> A.cached_Rocq_tRel (nat_of_int (np - 1 - i))) in
          let p' = { A.puinst = u; A.pparams = ph; A.pcontext = Array.to_list pcn; A.preturn = A.cached_Rocq_tRel O; A.pinvert = None } in
          let outer = Array.init np (fun k -> ps.(np - 1 - k)) in
          (match TC.template_branch_application ci md id (Obj.magic p') cd O [] with
           | Some (_, a) ->
             (match (Obj.magic a : A.term) with
              | A.Rocq_tApp (_, _, _, al) when Stdlib.List.length al = m + 1 && Array.length pcn = m + 1 ->
                let al = Array.of_list (Stdlib.List.map (fun x -> inst outer (tr x)) al) in
                if deq (inst (Array.append [| d |] (rev_sub idxs 0)) r) (inst (rev_sub al 0) r) then Some body else None
              | _ -> None)
           | None -> None)
        | _ -> None)
     | _ -> None)
  | _ -> None
and global_head (raw : A.term) =
  match TemplateDirectCheck.direct_global_head (Obj.magic (Obj.obj !cur_decls)) (Obj.magic !cur_sigs) (Obj.magic !cur_vi) (Obj.magic raw) with
  | Some (_, ty) -> tr (Obj.magic ty)
  | None -> reject "global head"
and sort_of a = sort_of_in None a
and sort_of_in context a =
  let ty = infer_in context a in
  match ty.n with
  | Sort s -> s
  | _ -> (match (whnf ty).n with Sort s -> s | _ -> reject "not a sort")
and check t expected =
  let ty = infer t in
  if not (leq ty expected) then begin
    if debug then Printf.eprintf "R160 DBG check seq=%d\n  term: %s\n  inferred: %s\n  expected: %s\n  whnf inferred: %s\n  whnf expected: %s\n%!"
        !decl_seq (pp 5 t) (pp 7 ty) (pp 7 expected) (pp 7 (whnf ty)) (pp 7 (whnf expected));
    reject "check" end
and leq a b =
  deq a b ||
  (let a' = whnf a and b' = whnf b in
   match a'.n, b'.n with
   | Sort s, Sort s' -> (univ ()).TC.template_sort_leq s s' = Some true
   | Prod (r, d, c), Prod (r', d', c') ->
     r = r' && deq d d' && (let x = new_tfvar r' d' None in leq (inst [| x |] c) (inst [| x |] c'))
   | _ -> false)

(* ---------- harness: fast first at the constant check, reference fallback ---------- *)
(* The checked environment owns the raw declarations; these tables own the
   locally nameless terms and results of one attempt. In particular no
   instantiated constant body may keep the term arena alive after a check. *)
let inference_configuration = ref None

let clear_decl_caches () =
  inference_configuration := None;
  Hashtbl.reset typed_bindings;
  if !hc_size > 0 then (
    Array.fill initial_slots 0 (Array.length initial_slots) empty_slot;
    hc := initial_slots;
    hc_size := 0);
  Term_hash_table.reset tr_memo; Hashtbl.reset instance_terms; Hashtbl.reset fix_src;
  Hashtbl.reset bodies; Hashtbl.reset types;
  Term_ids.reset whnf_cache; Term_ids.reset whnf_core_cache; Hashtbl.reset eq_cache; Hashtbl.reset neq_cache;
  Term_ids.reset infer_cache; Subst_keys.reset inst_memo;
  Hashtbl.reset ctx_tbl; ctx_last := [||]; n_ctx := 0;
  Array.fill !fv_type 0 !n_fv None; Array.fill !fv_body 0 !n_fv None; n_fv := 0;
  dstack := []; prof_fails := []; Hashtbl.reset prof_tbl;
  universes := None; cur_sigs := Obj.repr ();
  cur_vs := (fun _ -> false); cur_vi := (fun _ _ -> false);
  cur_guard := (fun _ _ _ -> false);
  Hashtbl.reset reg_tried;
  Hashtbl.reset gcd_cache;
  if !temporary_names <> [] then begin
    (* An unresolved name may have acquired a local ID during translation. *)
    Stdlib.List.iter (fun (kn, i) ->
      Hashtbl.remove kn_tbl kn; Hashtbl.remove kn_rev i)
      !temporary_names;
    n_consts := !n_consts - Stdlib.List.length !temporary_names;
    temporary_names := []
  end
let () = reset_environment_caches := (fun () ->
    bool_ind := None;
    Hashtbl.reset reg_cache)

let decl_cache_active = ref false
let with_decl_caches run =
  if !decl_cache_active then run ()
  else begin
    decl_cache_active := true;
    Fun.protect
      ~finally:(fun () -> decl_cache_active := false; clear_decl_caches ())
      run
  end
let with_declaration name run =
  let previous = !declaration_name in
  declaration_name := Some name;
  Fun.protect ~finally:(fun () -> declaration_name := previous)
    (fun () -> with_decl_caches run)

let prepare_inference declarations univs
    (signatures : TemplateDirectConversionModel.direct_signature_backend)
    (backend : TemplateConversionTwoContexts.template_split_driver)
    vs (vi : Universes.universes_decl -> Universes.Instance.t -> bool)
    (guard : bool -> E.context -> A.term TemplateBasicAst.mfixpoint -> bool) =
  match !inference_configuration with
  | Some (d, u, s, b, v_sort, v_inst, g)
    when d == declarations && u == univs && s == signatures && b == backend &&
         v_sort == vs && v_inst == vi && g == guard -> ()
  | _ ->
    clear_decl_caches ();
    incr bridge_configurations;
    load_env declarations;
    universes := Some univs;
    cur_sigs := Obj.repr signatures;
    cur_vs := vs;
    cur_vi := Obj.magic vi;
    cur_guard := Obj.magic guard;
    inference_configuration := Some (declarations, univs, signatures, backend, vs, vi, guard)

let infer_template declarations univs signatures backend vs vi guard raw context =
  Partial.{ defined = Util.hTrue;
    value = (fun _ -> with_decl_caches (fun () ->
      incr bridge_calls;
      prepare_inference declarations univs signatures backend vs vi guard;
      try
        let locals = typed_context context in
        let term = inst (Array.of_list locals) (tr raw) in
        let hits = !n_infer_hit and requests = !n_infer in
        let ty = infer_in (Some locals) term in
        let reused = !n_infer_hit - hits in
        bridge_cache_hits := !bridge_cache_hits + reused;
        bridge_cache_misses := !bridge_cache_misses + !n_infer - requests - reused;
        Some (readback (context_position locals) 0 ty)
      with
      | Unknown reason -> incomplete ("LN inference unsupported: " ^ reason)
      | Reject reason ->
        if Mode.register_nat then
          Printf.eprintf "fast_checker LN inference rejected: %s\n%!" reason;
        None)) }

let cumul_template declarations univs context actual expected =
  Partial.{ defined = Util.hTrue;
    value = (fun _ -> with_decl_caches (fun () ->
      incr cumul_calls;
      try
        begin match !universes with
        | Some current when current == univs && !cur_decls == Obj.repr declarations -> ()
        | _ ->
          clear_decl_caches ();
          load_env declarations;
          universes := Some univs;
          cur_sigs := Obj.repr (TemplateDirectConversionModel.completed_direct_signatures declarations);
          cur_vs := (fun _ -> raise (Unknown "comparison requires a sort validator"));
          cur_vi := (fun _ _ -> raise (Unknown "comparison requires an instance validator"));
          cur_guard := (fun _ _ _ -> raise (Unknown "comparison requires a recursive guard"))
        end;
        if actual == expected then Some ()
        else begin
          let subst = Array.of_list (typed_context context) in
          let actual = inst subst (tr actual) in
          let expected = inst subst (tr expected) in
          if leq actual expected then Some ()
          else (incr cumul_rejections; None)
        end
      with
      | Unknown reason -> incomplete ("LN cumulativity unsupported: " ^ reason)
      | Reject reason -> incomplete ("LN cumulativity could not compare: " ^ reason))) }

let validated_strings = ref 0

let () =
  infer_hook := infer;
  k_hook := k_reduce;
  string_literal := (fun (names : StringLit.string_names) payload expansion ->
    if not (StringLit.closedu_string O names &&
            Stdlib.List.for_all
              (fun ind -> Stdlib.Option.is_some (lookup_ind ind))
              (StringLit.string_names_inductives names))
    then reject "native string payload or registration";
    let expected = mk (Ind (names.sn_string, [])) in
    ignore (sort_of expected);
    let term = match expansion with
      | Some expansion ->
        let canonical = A.string_expansion names payload in
        if not (expansion == canonical ||
                TemplateSyntaxEquality.eqb_template_term expansion canonical)
        then reject "native string payload or registration";
        tr expansion
      | None ->
        (* Build the canonical list in the native arena. Checking each
           suffix as it is built keeps the later inference stack bounded. *)
        let char = mk (Ind (names.sn_char, [])) in
        let nat = { inductive_mind = names.sn_nat; inductive_ind = O } in
        let of_nat = mk (Const (term_kn_id names.sn_of_nat, [])) in
        let nil = mk (Construct (names.sn_list, 0, names.sn_list_univ)) in
        let cons = mk (Construct (names.sn_list, 1, names.sn_list_univ)) in
        let empty = mk_app nil [|char|] in
        ignore (infer empty);
        let chars = Stdlib.List.fold_left (fun tail scalar ->
          let head = mk_app of_nat [|mk (Nat (nat, scalar))|] in
          let suffix = mk_app cons [|char; head; tail|] in
          ignore (infer suffix);
          suffix) empty (Stdlib.List.rev payload) in
        let of_list = mk (Const (term_kn_id names.sn_of_list, [])) in
        mk_app of_list [|chars|] in
    check term expected;
    incr validated_strings;
    term)

let log =
  if Mode.register_nat then
    Option.map open_out (Sys.getenv_opt "ROCQ4ALL_FAST_LOG")
  else None

let fast_seconds = ref 0.
let fallback_seconds = ref 0.
let fast_checks = ref 0
let fallback_reasons = Hashtbl.create 17

let () = if Mode.register_nat then at_exit (fun () ->
  Printf.eprintf
    "fast_checker constants=%d fast=%d fast_seconds=%.3f fallback_seconds=%.3f nat_ops=%d validated_strings=%d\n%!"
    !decl_seq !fast_checks !fast_seconds !fallback_seconds !n_natop !validated_strings;
  if !strict_inference then
    Printf.eprintf "fast_checker LN inference calls=%d hits=%d misses=%d configurations=%d\n%!"
      !bridge_calls !bridge_cache_hits !bridge_cache_misses !bridge_configurations;
  if !cumul_calls > 0 then
    Printf.eprintf "fast_checker LN cumulativity calls=%d rejected=%d\n%!"
      !cumul_calls !cumul_rejections;
  Hashtbl.iter (fun reason count ->
    Printf.eprintf "fast_checker fallback=%S count=%d\n%!" reason count) fallback_reasons)

let attempt decls univs vs vi guard (raw : E.constant_body) =
  with_decl_caches (fun () ->
    try
      load_env decls;
      universes := Some univs;
      cur_vs := vs;
      cur_vi := Obj.magic vi;
      cur_guard := Obj.magic guard;
      let signatures = TemplateDirectConversionModel.completed_direct_signatures decls in
      cur_sigs := Obj.repr signatures;
      steps := 0;
      if prof then prof_nfail := 0;
      let viewed = TemplateDirectDeclarationCheck.direct_constant_view_shared decls signatures vi raw in
      let translate raw term =
        (* Validate raw casts before returning a view that erases them. *)
        if raw != term && not (TemplateContract.cast_free raw) then
          if !strict_inference then tr raw else raise (Unknown "cast")
        else tr term
      in
      let ty = translate raw.E.cst_type viewed.E.cst_type in
      let body = match raw.E.cst_body, viewed.E.cst_body with
        | Some raw, Some body -> Some (translate raw body)
        | None, None -> None
        | _ -> raise (Unknown "constant view changed body presence")
      in
      if rel_of_sort (sort_of ty) <> raw.E.cst_relevance then reject "declared relevance";
      Stdlib.Option.iter (fun term -> check term ty) body;
      Ok viewed
    with
    | Unknown reason -> Error ("unsupported: " ^ reason)
    | Reject reason -> Error ("fast check: " ^ reason)
    | Stack_overflow -> Error "fast stack exhausted"
    | Not_found -> Error "fast lookup failed"
    | Invalid_argument reason -> Error ("fast invalid argument: " ^ reason))

let check decls univs vs vi guard retro kn (raw : E.constant_body) =
  let encoded_check = TemplateLNConstantCheck.TemplateLNConstantCheck.check_encoded_view in
  if raw.E.cst_quot <> None then
    if !strict_inference then begin
      let signatures = TemplateDirectConversionModel.completed_direct_signatures decls in
      let accepted = TemplateDirectDeclarationCheck.direct_quot_declaration
          decls signatures vs vi retro kn (Stdlib.Option.get raw.E.cst_quot) raw in
      Partial.p_ret (Stdlib.Option.map
        (fun _ -> TemplateDirectDeclarationCheck.direct_constant_view_shared decls signatures vi raw)
        accepted)
    end else encoded_check decls univs vs vi guard retro kn raw
  else
    Partial.{ defined = Util.hTrue;
      value = (fun proof ->
        incr decl_seq;
        let started = now () in
        let attempted = attempt decls univs vs vi guard raw in
        let fast_time = now () -. started in
        fast_seconds := !fast_seconds +. fast_time;
        let answer, result, fallback_time = match attempted with
          | Ok checked ->
              incr fast_checks;
              Some checked, "fast", 0.
          | Error reason when !strict_inference ->
              if String.starts_with ~prefix:"fast check: " reason then begin
                Printf.eprintf "fast_checker LN constant rejected: %s\n%!" reason;
                None, reason, 0.
              end else incomplete reason
          | Error reason ->
              let count = Stdlib.Option.value (Hashtbl.find_opt fallback_reasons reason) ~default:0 in
              Hashtbl.replace fallback_reasons reason (count + 1);
              let name = Byte_string.to_string (string_of_kername kn) in
              Printf.eprintf "fast_checker fallback-start name=%S reason=%S fast_seconds=%.6f\n%!"
                name reason fast_time;
              let started = now () in
              let encoded = encoded_check decls univs vs vi guard retro kn raw in
              let answer = encoded.Partial.value proof in
              let elapsed = now () -. started in
              fallback_seconds := !fallback_seconds +. elapsed;
              answer, reason, elapsed
        in
        Stdlib.Option.iter (fun out ->
          let name = Byte_string.to_string (string_of_kername kn) in
          Printf.fprintf out "%d\t%S\t%S\t%.6f\t%.6f\t%b\n%!"
            !decl_seq name result fast_time fallback_time (Stdlib.Option.is_some answer))
          log;
        answer) }

end

module Main = Make (struct let register_nat = true end)
include Main

(* Nat registration itself issues typing queries. Keep these in a separate
   LN arena so their configuration cannot invalidate the caller's variables
   or cached terms. Registration checks do not start a second registration. *)
module Registration = Make (struct let register_nat = false end)

let with_declaration name run =
  Main.with_declaration name (fun () -> Registration.with_decl_caches run)

let inference_active = ref false

let with_inference run =
  let previous = !inference_active in
  inference_active := true;
  Fun.protect ~finally:(fun () -> inference_active := previous) run

let infer_template declarations univs signatures backend vs vi guard raw context =
  let force worker proof =
    let result = worker declarations univs signatures backend vs vi guard raw context in
    result.Partial.value proof
  in
  Partial.{ defined = Util.hTrue;
    value = (fun proof ->
      if !inference_active then force Registration.infer_template proof
      else with_inference (fun () -> force Main.infer_template proof)) }

let infer_completed declarations univs vs vi backend raw context =
  let signatures = TemplateDirectConversionModel.completed_direct_signatures declarations in
  infer_template declarations univs signatures backend vs vi
    (fun _ _ _ -> false) raw context

let cumul_template declarations univs context actual expected =
  let force worker proof =
    let result = worker declarations univs context actual expected in
    result.Partial.value proof
  in
  Partial.{ defined = Util.hTrue;
    value = (fun proof ->
      if !inference_active then force Registration.cumul_template proof
      else with_inference (fun () -> force Main.cumul_template proof)) }

let check decls univs vs vi guard retro kn raw =
  let result = Main.check decls univs vs vi guard retro kn raw in
  Partial.{ result with value = (fun proof -> with_inference (fun () -> result.value proof)) }
