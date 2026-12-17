module SpineKeys = Hashtbl.Make (struct
  type t = BinNums.positive
  let equal a b = a == b || a = b
  let hash = Fast_annotation.stamp_hash
end)

(* Keep the original argument-first traversal. Delay only the pure
   reconstruction of partial applications, preserving every prefix stamp. *)
let tmemo_spine st env e k =
  let values = SpineKeys.create 32 in
  let tm_ret s t kids st m =
    let p = match SpineKeys.find_opt values s with
      | Some entry -> Lazy.force entry
      | None ->
        let p = t, TkN (s, kids) in
        SpineKeys.add values s (Lazy.from_val p);
        p in
    mret ((p, st), m) in
  let rebuild f kf xs ks s =
    let children = match f, kf with
      | Rocq_tApp (_,_,_,_), TkN (_, (_::_ as kids)) -> kids
      | Rocq_tApp (_,_,_,args), _ -> TkL :: map (fun _ -> TkL) args
      | _ -> [kf] in
    app f xs, TkN (s, Datatypes.app children ks) in
  let finish f kf pending =
    let rec go f kf xs ks = function
      | [] -> f,kf
      | (s,x,kx)::rest ->
        match SpineKeys.find_opt values s with
        | Some entry ->
          let f,kf = Lazy.force entry in
          go f kf [] [] rest
        | None ->
          let xs = x::xs and ks = kx::ks in
          let entry = lazy (rebuild f kf (Stdlib.List.rev xs) (Stdlib.List.rev ks) s) in
          SpineKeys.add values s entry;
          if rest = [] then Lazy.force entry else go f kf xs ks rest
    in go f kf [] [] pending in
  let rec collect st env m s x kx f kf pending =
    mbind (tmemo st env m x kx)
      (fun (((arg,karg),st),m) ->
        let pending = (s,arg,karg)::pending in
        match f,kf with
        | XApp (fn,x), SkApp (stamp,kfn,kx) when not (SpineKeys.mem values stamp) ->
            collect st env m stamp x kx fn kfn pending
        | _ ->
            mbind (tmemo st env m f kf)
              (fun (((head,khead),st),m) ->
                mret ((finish head khead pending,st),m)))
