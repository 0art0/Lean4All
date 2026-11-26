(* recorder only (r129, A'): APR=1 replaces convSpec0 in the environment by its form where the
   non-uniform parameters (the last npars - npars_rec ones) are leading indices: they become the
   first constructor arguments and the first index of every constructor conclusion; ind_type,
   cstr_type and every occurrence [tInd convSpec0 args] are unchanged. *)
Parameter aflag : bool.
Definition apr_ctor (k : nat) (gs : context) (c : constructor_body) : constructor_body :=
  {| cstr_name := c.(cstr_name); cstr_args := List.app c.(cstr_args) gs;
     cstr_indices := List.app (map (fun i => tRel (List.length c.(cstr_args) + (k - 1 - i))) (seq 0 k)) c.(cstr_indices);
     cstr_type := c.(cstr_type); cstr_arity := c.(cstr_arity) + k |}.
Definition apr_body (k : nat) (gs : context) (b : one_inductive_body) : one_inductive_body :=
  {| ind_name := b.(ind_name); ind_indices := List.app b.(ind_indices) gs; ind_sort := b.(ind_sort);
     ind_type := b.(ind_type); ind_type_sort := b.(ind_type_sort); ind_kelim := b.(ind_kelim);
     ind_ctors := map (apr_ctor k gs) b.(ind_ctors); ind_projs := b.(ind_projs); ind_relevance := b.(ind_relevance) |}.
Definition apr_md (m : mutual_inductive_body) : mutual_inductive_body :=
  let k := m.(ind_npars) - m.(ind_npars_rec) in
  if (0 <? k) && (m.(ind_npars) =? List.length m.(ind_params)) && forallb (fun d => negb (isSome d.(decl_body))) m.(ind_params) then
  {| ind_finite := m.(ind_finite); ind_npars := m.(ind_npars_rec); ind_npars_rec := m.(ind_npars_rec);
     ind_params := skipn k m.(ind_params); ind_bodies := map (apr_body k (firstn k m.(ind_params))) m.(ind_bodies);
     ind_universes := m.(ind_universes); ind_variance := m.(ind_variance) |}
  else m.
Definition apr_env (l : global_declarations) : global_declarations :=
  map (fun x : kername × global_decl => match x.2 with
    | InductiveDecl m => if x.1.2 == "convSpec0" then (x.1, InductiveDecl (apr_md m)) else x
    | _ => x end) l.
Definition el_rest_a := if aflag then apr_env el_rest_b else el_rest_b.
