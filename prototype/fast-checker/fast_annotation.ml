(* One cache per annotation root. The global environment is fixed within
   amemo. A result from a different skeleton can be reused only for the same
   term and the same transitive dependencies in the local context. *)
module Terms = Hashtbl.Make (struct
  type t = Ast.term
  let equal a b = a == b
  let hash = Ast.cached_hash
end)

module Requests = Hashtbl.Make (struct
  type t = int * Ast.term
  let equal (i,a) (j,b) = i = j && a == b
  let hash (i,t) = i * 65599 lxor Ast.cached_hash t
end)

module SparseContexts = Stdlib.Hashtbl.Make (struct
  type t = (int * Ast.Env.context_decl) list
  let rec equal xs ys =
    xs == ys || match xs, ys with
    | x :: xt, y :: yt -> Whnf_memo.Declaration.equal x y && equal xt yt
    | [], [] -> true
    | _ -> false
  let hash xs = Stdlib.List.fold_left
    (fun h x -> h lxor (Whnf_memo.Declaration.hash x + 65599 * h)) 0 xs
end)
type t = {
  support : int Terms.t;
  sparse : int SparseContexts.t;
  mutable next : int;
  identity : bool Terms.t;
  answers : Ast.term Requests.t;
  contexts : Whnf_memo.scope Lazy.t;
}

(* Translation only interns contexts. Avoid allocating the full weak-head
   answer table for every annotation root. *)
let context_index () = lazy Whnf_memo.{
  environments = []; contexts = Declarations.create 16; next_context = 0;
  front = Array.make front_size ([], 0); front_position = 0;
  answers = Requests.create 1 }

let context_id index = function
  | [] -> 0
  | ctx -> Whnf_memo.context (Lazy.force index) ctx

let create () =
  { support = Terms.create 16; sparse = SparseContexts.create 16; next = 0;
    identity = Terms.create 32; answers = Requests.create 32;
    contexts = context_index () }

(* These atoms are returned as-is by step_annotate. An application is also
   unchanged when its spine is canonical and every child is unchanged.
   In particular, encoded projections have a variable head and cannot pass. *)
let rec unchanged cache = function
  | Ast.Rocq_tRel _ | Ast.Rocq_tSort _ | Ast.Rocq_tConst _ | Ast.Rocq_tInd _
  | Ast.Rocq_tConstruct _ | Ast.Rocq_tNat _ -> true
  | Ast.Rocq_tApp (_,_,f,xs) as term ->
      (match Terms.find_opt cache.identity term with
       | Some b -> b
       | None ->
           let b = xs <> [] && (match f with Ast.Rocq_tApp _ -> false | _ -> true) &&
             unchanged cache f &&
             Stdlib.List.for_all (unchanged cache) xs in
           Terms.add cache.identity term b;
           b)
  | _ -> false

(* An annotation may consult the types and values of referenced locals.
   Keep the indices of those locals, including dependencies of their own
   types and values. Unknown or out-of-range support uses the full context.
   Negative identifiers are disjoint from the complete-context table. *)
let union_support x y = if x < 0 || y < 0 then -1 else x lor y
let under_binder x = if x < 0 then -1 else x lsr 1
let rec precise_support cache t =
  let open Ast in
  let open Datatypes in
  let precise_support = precise_support cache in
  let cutoff = Ast.cached_summary t in
  if cutoff = 0 then 0 else
  if cutoff < 0 || cutoff >= Sys.int_size then -1 else
  match Terms.find_opt cache.support t with
  | Some bits -> bits
  | None ->
      let combine a b = union_support (precise_support a) (precise_support b) in
      let more bits t = union_support bits (precise_support t) in
      let rec index n = function O -> n | S i -> index (n + 1) i in
      let bits = match t with
        | Rocq_tRel (_, _, i) -> 1 lsl index 0 i
        | Rocq_tProd (_, _, _, a, b) | Rocq_tLambda (_, _, _, a, b) ->
            union_support (precise_support a) (under_binder (precise_support b))
        | Rocq_tLetIn (_, _, _, v, a, b) ->
            union_support (combine v a) (under_binder (precise_support b))
        | Rocq_tApp (_, _, h, args) ->
            Stdlib.List.fold_left more (precise_support h) args
        | Rocq_tCast (_, _, a, _, b) -> combine a b
        | Rocq_tProj (_, _, _, t) -> precise_support t
        | Rocq_tEvar (_, _, _, args) -> Stdlib.List.fold_left more 0 args
        | Rocq_tArray (_, _, _, args, a, b) ->
            Stdlib.List.fold_left more (combine a b) args
        | Rocq_tVar _ | Rocq_tSort _ | Rocq_tConst _ | Rocq_tInd _
        | Rocq_tConstruct _ | Rocq_tNat _ | Rocq_tInt _ | Rocq_tFloat _
        | Rocq_tString _ -> 0
        | _ -> -1 in
      Terms.replace cache.support t bits;
      bits

let key_context cache ctx term =
  let precise_support = precise_support cache in

  let rec scan slot bits ctx acc =
    if bits < 0 then None else
    if bits = 0 then Some acc else
    match ctx with
    | [] -> None
    | (head : Ast.Env.context_decl) :: tail ->
        if bits land 1 = 0 then scan (slot + 1) (bits lsr 1) tail acc
        else
          let deps = union_support (precise_support head.decl_type)
            (match head.decl_body with None -> 0 | Some t -> precise_support t) in
          scan (slot + 1) (union_support (bits lsr 1) deps) tail ((slot, head) :: acc)
  in
  match scan 0 (precise_support term) ctx [] with
  | Some [] -> 0
  | Some key ->
      (match SparseContexts.find_opt cache.sparse key with
       | Some id -> id
       | None ->
           if SparseContexts.length cache.sparse >= 1048576
           then context_id cache.contexts ctx
           else (
             cache.next <- cache.next - 1;
             SparseContexts.add cache.sparse key cache.next;
             cache.next))
  | None -> context_id cache.contexts ctx

let key cache ctx term =
  key_context cache ctx term, term
let find cache key = Requests.find_opt cache.answers key
let add cache key result = Requests.replace cache.answers key result

(* Read the low bits of an expression or context stamp directly. Only the
   hash is bounded. Equality still checks every digit of wide sparse IDs. *)
let stamp_hash stamp =
  let rec digits acc bit = function
    | BinNums.Rocq_xH -> acc lor bit
    | _ when bit = 0 -> acc
    | BinNums.Rocq_xI p -> digits (acc lor bit) (bit lsl 1) p
    | BinNums.Rocq_xO p -> digits acc (bit lsl 1) p
  in digits 0 1 stamp land max_int

(* The extracted evaluator threads annotation results forward exactly once
   within a root. Keep the two original stamp keys and first-result policy. *)
module Annotations = Hashtbl.Make (struct
  type t = BinNums.positive * BinNums.positive
  let equal (a,b) (c,d) = (a == c || a = c) && (b == d || b = d)
  let hash (context, stamp) = (65599 * stamp_hash context) lxor stamp_hash stamp
end)
