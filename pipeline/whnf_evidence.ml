(* Exact original-head observations scoped to one fixed request-body execution.
   This is a native realization of template_share_whnf, not an inference or
   conversion-result cache. No tables survive a root force or an exception. *)
module Key = struct
  type t = Ast.Env.context * Ast.term
  let equal (g, t) (h, u) = t == u && Context_evidence.Context.equal g h
  (* Works both before and after native constructor metadata is installed. *)
  let rec context_hash remaining = function
    | _ when remaining = 0 -> 1
    | [] -> 1
    | d :: tail ->
      (65599 * context_hash (remaining - 1) tail) lxor
        Hashtbl.hash_param 4 12 d.TemplateBasicAst.decl_type lxor
        (match d.decl_body with None -> 0 | Some body -> Hashtbl.hash_param 4 12 body)
  (* Names can be equal byte slices with different physical representations.
     Hash only equal-identity type/body fields, while equality checks all fields. *)
  let hash (g, t) = Hashtbl.hash_param 4 12 t lxor context_hash 4 g
end
module Heads = Hashtbl.Make (Key)

let share_with_limit capacity body request reference =
  { reference with Partial.value = (fun _ ->
      let table = ref None in
      let heads () = match !table with Some t -> t | None ->
        let t = Heads.create 16 in table := Some t; t in
      let rec execute q =
        match q with
        | TemplateConversionTwoContexts.Rocq_split_local
            (TemplateConversionPartial.Rocq_request_whnf (context, raw)) ->
          (let heads = heads () in
           match Heads.find_opt heads (context, raw) with
           | Some value -> value
           | None ->
             let value = interpret (body q) in
             (match (Obj.obj value : Ast.term option) with
              | Some _ when capacity > 0 ->
                if Heads.length heads >= capacity then Heads.clear heads;
                Heads.replace heads (context, raw) value
              | _ -> ());
             value)
        | _ -> interpret (body q)
      and interpret = function
        | PFix.Rocq_o_ret value -> value
        | PFix.Rocq_o_grd (_, continuation) -> interpret (continuation (Obj.repr ()))
        | PFix.Rocq_o_rec (q, continuation) -> interpret (continuation (execute q))
      in
      interpret (body request)) }

let share body request reference = share_with_limit 32768 body request reference
