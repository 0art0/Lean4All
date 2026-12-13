(* Distributed under the terms of the MIT license. *)
(* One declaration check owns its tables. Exact physical input identity and exact
   binder/substitution parameters distinguish entries; a miss only runs the
   supplied Rocq computation, whose result carries reference equality. *)
type 'a lift_entry = 'a * Datatypes.nat * Datatypes.nat * 'a
type 'a subst_entry = 'a * 'a list * Datatypes.nat * 'a
type 'a state = {
  mutable writes : int;
  closed_terms : (int, ('a * Datatypes.nat * bool) list) Hashtbl.t;
  supported_terms : (int, ('a * Datatypes.nat * bool) list) Hashtbl.t;
  mutable instance_writes : int;
  instances : (int, ('a * Universes.Instance.t * 'a) list) Hashtbl.t;
  lifts : (int, (int * 'a lift_entry list)) Hashtbl.t;
  substs : (int, (int * 'a subst_entry list)) Hashtbl.t;
}
let equal_nat (a : Datatypes.nat) b = a = b
let hash term = Hashtbl.hash_param 12 64 term
let same_argument x y = x == y || match x,y with
 | Ast.Rocq_tRel i,Ast.Rocq_tRel j -> equal_nat i j
 | _ -> false
let rec same_arguments xs ys = xs == ys || match xs,ys with
 | x::xs,y::ys -> same_argument x y && same_arguments xs ys
 | _ -> false
let remember state table h entry =
 if state.writes >= 131072 then begin
   Hashtbl.clear state.lifts;Hashtbl.clear state.substs;state.writes <- 0
 end;
 let count,bucket=match Hashtbl.find_opt table h with Some(n,b) when n<32 -> n,b | _ -> 0,[] in
 Hashtbl.replace table h (count+1,entry::bucket);state.writes <- state.writes+1
let lift state n k term compute =
 let h=Hashtbl.hash_param 20 80 (hash term,n,k) in
 let bucket=match Hashtbl.find_opt state.lifts h with None->[]|Some(_,b)->b in
 match Stdlib.List.find_opt (fun (t,n',k',_) -> t == term && equal_nat n n' && equal_nat k k') bucket with
 | Some (_,_,_,result) -> result
 | None -> let result=compute () in remember state state.lifts h (term,n,k,result);result
let subst state arguments k term compute =
 let h=Hashtbl.hash_param 20 80 (hash term,k,arguments) in
 let bucket=match Hashtbl.find_opt state.substs h with None->[]|Some(_,b)->b in
 match Stdlib.List.find_opt (fun (t,s,k',_) -> t == term && equal_nat k k' && same_arguments arguments s) bucket with
 | Some (_,_,_,result) -> result
 | None -> let result=compute () in remember state state.substs h (term,arguments,k,result);result

(* Smart rebuilding. Only exact physical children/metadata are reused; in
   particular substitution still calls mkApps before this check. *)
let rec smart_map f = function
 | [] as xs -> xs
 | x::tail as xs ->
     let y=f x in let rest=smart_map f tail in
     if x == y && tail == rest then xs else y::rest
let smart_option f = function
 | None as x -> x
 | Some a as x -> let b=f a in if a == b then x else Some b
let smart_predicate wf wg p =
 let open Ast in
 let ps=smart_map wf p.pparams in let ret=wg p.preturn in
 let inv=smart_option (smart_map wf) p.pinvert in
 if ps == p.pparams && ret == p.preturn && inv == p.pinvert then p
 else { p with pparams=ps;preturn=ret;pinvert=inv }
let smart_def wf wg d =
 let open TemplateBasicAst in
 let ty=wf d.dtype in let body=wg d.dbody in
 if ty == d.dtype && body == d.dbody then d else {d with dtype=ty;dbody=body}
let smart_branch wf k b =
 let open Ast in
 let depth=Nat.add (Datatypes.length b.bcontext) k in
 let body=wf depth b.bbody in
 if body == b.bbody then b else {b with bbody=body}
let reuse_term old fresh =
 let open Ast in
 if old == fresh then old else
 let same = match old,fresh with
 | Rocq_tRel a,Rocq_tRel b -> equal_nat a b
 | Rocq_tVar a,Rocq_tVar b -> a == b
 | Rocq_tEvar (a,x),Rocq_tEvar (b,y) -> equal_nat a b && x == y
 | Rocq_tSort a,Rocq_tSort b -> a == b
 | Rocq_tCast(a,k,t),Rocq_tCast(b,k',u) -> a == b && k == k' && t == u
 | Rocq_tProd(n,a,b),Rocq_tProd(m,c,d)
 | Rocq_tLambda(n,a,b),Rocq_tLambda(m,c,d) -> n == m && a == c && b == d
 | Rocq_tLetIn(n,a,b,c),Rocq_tLetIn(m,d,e,f) -> n == m && a == d && b == e && c == f
 | Rocq_tApp(a,x),Rocq_tApp(b,y) -> a == b && x == y
 | Rocq_tConst(a,u),Rocq_tConst(b,v) -> a == b && u == v
 | Rocq_tInd(a,u),Rocq_tInd(b,v) -> a == b && u == v
 | Rocq_tConstruct(a,i,u),Rocq_tConstruct(b,j,v) -> a == b && equal_nat i j && u == v
 | Rocq_tCase(i,p,c,bs),Rocq_tCase(j,q,d,cs) -> i == j && p == q && c == d && bs == cs
 | Rocq_tProj(p,a),Rocq_tProj(q,b) -> p == q && a == b
 | Rocq_tFix(ds,i),Rocq_tFix(es,j)
 | Rocq_tCoFix(ds,i),Rocq_tCoFix(es,j) -> ds == es && equal_nat i j
 | Rocq_tInt a,Rocq_tInt b -> a == b
 | Rocq_tFloat a,Rocq_tFloat b -> a == b
 | Rocq_tString a,Rocq_tString b -> a == b
 | Rocq_tArray(u,x,d,t),Rocq_tArray(v,y,e,s) -> u == v && x == y && d == e && t == s
 | Rocq_tNat(i,n),Rocq_tNat(j,m) -> i == j && n == m
 | Rocq_tStr(n,p,x),Rocq_tStr(m,q,y) -> n == m && p == q && x == y
 | _ -> false in
 if same then old else fresh
let cacheable = function
 | Ast.Rocq_tEvar(_,[]) -> false
 | Ast.Rocq_tEvar _ | Ast.Rocq_tCast _ | Ast.Rocq_tProd _ | Ast.Rocq_tLambda _
 | Ast.Rocq_tLetIn _ | Ast.Rocq_tApp _ | Ast.Rocq_tCase _ | Ast.Rocq_tProj _
 | Ast.Rocq_tFix _ | Ast.Rocq_tCoFix _ | Ast.Rocq_tArray _ | Ast.Rocq_tStr _ -> true
 | _ -> false
(* Keep the unmodified computation on misses; atomic nodes avoid table overhead. *)
let cached_lift = lift
let cached_subst = subst
let lift state n k term compute =
 let compute () = reuse_term term (compute ()) in
 if cacheable term then cached_lift state n k term compute else compute ()
let subst state arguments k term compute =
 let compute () = reuse_term term (compute ()) in
 if cacheable term then cached_subst state arguments k term compute else compute ()

let new_state () = { writes=0;closed_terms=Hashtbl.create 7;supported_terms=Hashtbl.create 7;instance_writes=0;instances=Hashtbl.create 7;lifts=Hashtbl.create 7;substs=Hashtbl.create 7 }
let active : Ast.term state option ref = ref None
(* The recursive term comparison visits shared subtrees along every
   incoming edge. Only reuse completed answers within the current scope.
   A hash collision never establishes equality of either operand. *)
module Term_pairs = Hashtbl.Make (struct
  type t = Ast.term * Ast.term
  let equal (x,y) (x',y') = x == x' && y == y'
  let pair_hash (x,y) = Hashtbl.hash (hash x, hash y)
  let hash = pair_hash
end)

let comparisons = Term_pairs.create 256
let verify_comparisons = Sys.getenv_opt "ROCQ4ALL_WHNF_MEMO_CHECK" = Some "1"

let compare_terms x y reference =
  if x == y then true else
  match !active with
  | None -> reference ()
  | Some _ ->
    match Term_pairs.find_opt comparisons (x,y) with
    | Some answer ->
        if verify_comparisons && reference () <> answer then
          failwith "syntax sharing: term comparison mismatch";
        answer
    | None ->
        let answer = reference () in
        if Term_pairs.length comparisons >= 262144 then Term_pairs.clear comparisons;
        Term_pairs.replace comparisons (x,y) answer;
        answer

let with_scope run = match !active with
 | Some _ -> run ()
 | None ->
     active := Some (new_state ());
     Fun.protect ~finally:(fun () -> active := None; Term_pairs.clear comparisons) run

let with_state run = with_scope (fun () -> match !active with Some state -> run state | None -> assert false)
let node_rel source i = match source with
 | Ast.Rocq_tRel old_i as original when equal_nat old_i i -> original
 | _ -> Ast.Rocq_tRel i
let node_var source v = match source with
 | Ast.Rocq_tVar old_v as original when old_v == v -> original
 | _ -> Ast.Rocq_tVar v
let node_evar source i args = match source with
 | Ast.Rocq_tEvar (old_i, old_args) as original when old_args == args && equal_nat old_i i -> original
 | _ -> Ast.Rocq_tEvar (i, args)
let node_sort source s = match source with
 | Ast.Rocq_tSort old_s as original when old_s == s -> original
 | _ -> Ast.Rocq_tSort s
let node_cast source v kind ty = match source with
 | Ast.Rocq_tCast (old_v, old_kind, old_ty) as original when old_v == v && old_kind == kind && old_ty == ty -> original
 | _ -> Ast.Rocq_tCast (v, kind, ty)
let node_prod source na ty body = match source with
 | Ast.Rocq_tProd (old_na, old_ty, old_body) as original when old_na == na && old_ty == ty && old_body == body -> original
 | _ -> Ast.Rocq_tProd (na, ty, body)
let node_lambda source na ty body = match source with
 | Ast.Rocq_tLambda (old_na, old_ty, old_body) as original when old_na == na && old_ty == ty && old_body == body -> original
 | _ -> Ast.Rocq_tLambda (na, ty, body)
let node_letin source na value ty body = match source with
 | Ast.Rocq_tLetIn (old_na, old_value, old_ty, old_body) as original when old_na == na && old_value == value && old_ty == ty && old_body == body -> original
 | _ -> Ast.Rocq_tLetIn (na, value, ty, body)
let node_app source f args = match source with
 | Ast.Rocq_tApp (old_f, old_args) as original when old_f == f && old_args == args -> original
 | _ -> Ast.Rocq_tApp (f, args)
let node_const source key u = match source with
 | Ast.Rocq_tConst (old_key, old_u) as original when old_key == key && old_u == u -> original
 | _ -> Ast.Rocq_tConst (key, u)
let node_ind source ind u = match source with
 | Ast.Rocq_tInd (old_ind, old_u) as original when old_ind == ind && old_u == u -> original
 | _ -> Ast.Rocq_tInd (ind, u)
let node_construct source ind i u = match source with
 | Ast.Rocq_tConstruct (old_ind, old_i, old_u) as original when old_ind == ind && old_u == u && equal_nat old_i i -> original
 | _ -> Ast.Rocq_tConstruct (ind, i, u)
let node_case source ci p value branches = match source with
 | Ast.Rocq_tCase (old_ci, old_p, old_value, old_branches) as original when old_ci == ci && old_p == p && old_value == value && old_branches == branches -> original
 | _ -> Ast.Rocq_tCase (ci, p, value, branches)
let node_proj source p value = match source with
 | Ast.Rocq_tProj (old_p, old_value) as original when old_p == p && old_value == value -> original
 | _ -> Ast.Rocq_tProj (p, value)
let node_fix source defs i = match source with
 | Ast.Rocq_tFix (old_defs, old_i) as original when old_defs == defs && equal_nat old_i i -> original
 | _ -> Ast.Rocq_tFix (defs, i)
let node_cofix source defs i = match source with
 | Ast.Rocq_tCoFix (old_defs, old_i) as original when old_defs == defs && equal_nat old_i i -> original
 | _ -> Ast.Rocq_tCoFix (defs, i)
let node_int source n = match source with
 | Ast.Rocq_tInt old_n as original when old_n == n -> original
 | _ -> Ast.Rocq_tInt n
let node_float source n = match source with
 | Ast.Rocq_tFloat old_n as original when old_n == n -> original
 | _ -> Ast.Rocq_tFloat n
let node_string source s = match source with
 | Ast.Rocq_tString old_s as original when old_s == s -> original
 | _ -> Ast.Rocq_tString s
let node_array source u values default ty = match source with
 | Ast.Rocq_tArray (old_u, old_values, old_default, old_ty) as original when old_u == u && old_values == values && old_default == default && old_ty == ty -> original
 | _ -> Ast.Rocq_tArray (u, values, default, ty)
let node_nat source ind n = match source with
 | Ast.Rocq_tNat (old_ind, old_n) as original when old_ind == ind && old_n == n -> original
 | _ -> Ast.Rocq_tNat (ind, n)
let node_apps source f args = match args with [] -> f | _ -> (match f with Ast.Rocq_tApp _ -> Ast.mkApps f args | _ -> node_app source f args)

let smart_node_rel = node_rel
let smart_node_var = node_var
let smart_node_evar = node_evar
let smart_node_sort = node_sort
let smart_node_cast = node_cast
let smart_node_prod = node_prod
let smart_node_lambda = node_lambda
let smart_node_letin = node_letin
let smart_node_app = node_app
let smart_node_apps = node_apps
let smart_node_const = node_const
let smart_node_ind = node_ind
let smart_node_construct = node_construct
let smart_node_case = node_case
let smart_node_proj = node_proj
let smart_node_fix = node_fix
let smart_node_cofix = node_cofix
let smart_node_array = node_array
let smart_node_nat = node_nat
let mix a b = ((a * 65599) lxor b) land max_int
let rec nat_hash acc = function Datatypes.O -> acc | Datatypes.S n -> nat_hash (acc+1) n
let rec node_hash depth t =
 let h x = Hashtbl.hash_param 8 32 x in
 let child x = if depth=0 then 0 else node_hash (depth-1) x in
 let args xs = Stdlib.List.fold_left (fun acc x -> mix acc (child x)) 0 xs in
 let open Ast in match t with
 | Rocq_tRel i -> mix 1 (nat_hash 0 i)
 | Rocq_tVar n -> mix 2 (h n)
 | Rocq_tSort u -> mix 3 (h u)
 | Rocq_tConst(k,u) -> mix (mix 4 (Declaration_index_cache.hash_name k)) (h u)
 | Rocq_tInd(i,u) -> mix (mix 5 (Declaration_index_cache.hash_name i.Kernames.inductive_mind)) (h (i.Kernames.inductive_ind,u))
 | Rocq_tConstruct(i,k,u) -> mix (mix 6 (Declaration_index_cache.hash_name i.Kernames.inductive_mind)) (h (i.Kernames.inductive_ind,k,u))
 | Rocq_tApp(f,xs) -> mix (mix 7 (child f)) (args xs)
 | Rocq_tProd(n,a,b) -> mix (mix 8 (child a)) (child b)
 | Rocq_tLambda(n,a,b) -> mix (mix 9 (child a)) (child b)
 | Rocq_tLetIn(n,a,b,c) -> mix (mix (mix 10 (child a)) (child b)) (child c)
 | Rocq_tCast(a,k,b) -> mix (mix 11 (child a)) (child b)
 | Rocq_tProj(p,a) -> mix (mix 12 (h p)) (child a)
 | Rocq_tCase(i,p,a,bs) -> mix (mix (mix 13 (child p.preturn)) (child a)) (Stdlib.List.fold_left(fun acc b->mix acc(child b.bbody)) 0 bs)
 | Rocq_tFix(ds,i) -> mix 14 (Stdlib.List.fold_left(fun acc d->mix acc(child d.TemplateBasicAst.dbody)) 0 ds)
 | Rocq_tCoFix(ds,i) -> mix 15 (Stdlib.List.fold_left(fun acc d->mix acc(child d.TemplateBasicAst.dbody)) 0 ds)
 | Rocq_tEvar(i,xs) -> mix (mix 16 (h i)) (args xs)
 | Rocq_tArray(u,x,d,a) -> mix (mix 17 (args x)) (mix (child d) (child a))
 | Rocq_tNat(i,n) -> mix (mix 18 (Declaration_index_cache.hash_name i.Kernames.inductive_mind)) (h n)
 | Rocq_tStr(_,p,x) -> mix (mix 19 (h p)) (child x)
 | _ -> h t
let universe_instance state u term compute =
 let hash = mix (node_hash 2 term) (Hashtbl.hash u) in
 let bucket = match Hashtbl.find_opt state.instances hash with None -> [] | Some xs -> xs in
 match Stdlib.List.find_opt (fun (old,v,_) -> old == term && u = v) bucket with
 | Some (_,_,result) -> result
 | None ->
   let result = compute () in
   if state.instance_writes >= 8192 then (Hashtbl.clear state.instances;state.instance_writes <- 0);
   Hashtbl.replace state.instances hash ((term,u,result)::(if Stdlib.List.length bucket < 16 then bucket else []));
   state.instance_writes <- state.instance_writes + 1;result

let closed state k term compute =
 if not(cacheable term) then compute () else
 let hash=Hashtbl.hash_param 20 80 (hash term,k) in
 let bucket=match Hashtbl.find_opt state.closed_terms hash with None->[]|Some xs->xs in
 match Stdlib.List.find_opt(fun(t,j,_)->t==term && equal_nat j k) bucket with
 | Some(_,_,result) -> result
 | None -> let result=compute () in
   if Hashtbl.length state.closed_terms > 8192 then Hashtbl.clear state.closed_terms;
   Hashtbl.replace state.closed_terms hash ((term,k,result)::(if Stdlib.List.length bucket<16 then bucket else []));result

(* The term-metadata pass replaces this with the exact cached cutoff. *)
let support_cutoff (_ : Ast.term) = None

(* Recursive witnesses compute the same Ast.lift and Ast.subst as their
   roots. Share their completed results across non-adjacent DAG edges too.
   A known cutoff makes Ast.closedn constant in the size of the subtree.
   TemplateSyntaxSharing.syntax_closed_lift justifies the identity case. *)
let node_lift state n k term compute =
 match support_cutoff term with
 | Some _ when Ast.closedn k term -> term
 | _ -> if cacheable term then cached_lift state n k term compute else compute ()

let node_subst state args k term compute =
 if cacheable term then cached_subst state args k term compute else compute ()

let supported state k term compute =
 if not(cacheable term) then compute () else
 let hash=Hashtbl.hash_param 20 80 (hash term,k) in
 let bucket=match Hashtbl.find_opt state.supported_terms hash with None->[]|Some xs->xs in
 match Stdlib.List.find_opt(fun(t,j,_)->t==term && equal_nat j k) bucket with
 | Some(_,_,result) -> result
 | None -> let result=compute () in
   if Hashtbl.length state.supported_terms > 8192 then Hashtbl.clear state.supported_terms;
   Hashtbl.replace state.supported_terms hash ((term,k,result)::(if Stdlib.List.length bucket<16 then bucket else []));result
