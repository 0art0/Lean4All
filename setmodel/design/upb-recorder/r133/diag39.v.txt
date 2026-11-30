(* r133 (G2a): the indexed inner-occurrence twins on a field and its key arguments *)
Definition arg39 (Σ : global_declarations) (kn : kername) (a : term) : string :=
  hd35 a ^ cinfo35 Σ a ^ " ioix=" ^ b35 (mvp_inner_occ_ix Σ kn a) ^ " upix=" ^ b35 (mvp_up_inner_ix Σ kn a)
   ^ " iocc=" ^ b35 (mvp_iocc Σ kn a) ^ " ioccix=" ^ b35 (mvp_iocc_ix Σ kn a).
Definition fieldchk39 (Σ : global_declarations) (kn : kername) (t : term) : list string :=
  ("field " ^ arg39 Σ kn t) ::
  match t with
  | tInd ind _ args =>
     ("keys_ix(all)=" ^ b35 (mvp_keys_ix Σ kn args) ^ " kaok_ix(all)=" ^ b35 (mvp_key_args_ok_ix Σ kn args)
       ^ " kaok(all)=" ^ b35 (mvp_key_args_ok Σ kn args) ^ " gsw=" ^ b35 mvp_gsw ^ " sw=" ^ b35 mvp_sw) ::
     map (fun a => "arg " ^ arg39 Σ kn a) args
  | _ => [] end.
Definition ix39u (P : PT) (bi ci q : nat) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in
  match nth_error md2.(ind_bodies) bi with
  | Some bd => match nth_error bd.(ind_ctors) ci with
    | Some c => match nth_error (List.rev c.(cstr_args)) q with
      | Some d => ("ctor=" ^ c.(cstr_name)) :: fieldchk39 d' kn d.(decl_type)
      | None => ["nofield"] end
    | None => ["noctor"] end
  | None => ["nobody"] end.
(* every field of md2 mentioning kn that is not an occurrence, with its twin verdict *)
Definition scix39u (P : PT) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in
  flat_map (fun bd : one_inductive_body => flat_map (fun c : constructor_body =>
    flat_map (fun qd : nat * context_decl => let '(q, d) := qd in
      if no_ind_occ kn d.(decl_type) then []
      else if (match d.(decl_type) with tInd ind _ _ => ind.(inductive_mind) == kn | _ => false end) then []
      else if mvp_iocc d' kn d.(decl_type) then []
      else [c.(cstr_name) ^ " q=" ^ string_of_nat q ^ " " ^ hd35 d.(decl_type) ^ " ioccix=" ^ b35 (mvp_iocc_ix d' kn d.(decl_type))])
     (combine (seq 0 #|c.(cstr_args)|) (List.rev c.(cstr_args)))) bd.(ind_ctors)) md2.(ind_bodies).
