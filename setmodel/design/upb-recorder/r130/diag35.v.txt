(* r130: why is a field not an occurrence: recogniser conjuncts on the field and its key arguments *)
Definition b35 (b : bool) : string := if b then "1" else "0".
Definition hd35 (t : term) : string :=
  match t with
  | tInd ind _ args => "Ind(" ^ string_of_kername ind.(inductive_mind) ^ "," ^ string_of_nat #|args| ^ ")"
  | tRel n => "Rel" | tConst k _ => "Const(" ^ string_of_kername k ^ ")" | _ => "other" end.
Definition cinfo35 (Σ : global_declarations) (t : term) : string :=
  match t with
  | tInd ind _ args =>
    match lookup_global Σ ind.(inductive_mind) with
    | Some (InductiveDecl c) =>
      match nth_error c.(ind_bodies) ind.(inductive_ind) with
      | Some i => " npars=" ^ string_of_nat c.(ind_npars) ^ " nidx=" ^ string_of_nat #|i.(ind_indices)| ^ " icont=" ^ b35 (mvp_icontainer c)
      | None => " nobody" end
    | _ => " nodecl" end
  | _ => "" end.
Definition arg35 (Σ : global_declarations) (kn : kername) (a : term) : string :=
  hd35 a ^ cinfo35 Σ a ^ " noocc=" ^ b35 (no_ind_occ kn a) ^ " kax=" ^ b35 (mvp_key_arg_x Σ kn a)
   ^ " ixu=" ^ b35 (mvp_inner_x_u Σ kn a) ^ " uxa=" ^ b35 (mvp_ux_arg kn a) ^ " upi=" ^ b35 (mvp_up_inner_u Σ kn a)
   ^ " iog=" ^ b35 (mvp_inner_occ_g Σ kn a) ^ " upg=" ^ b35 (mvp_up_inner_g Σ kn a).
Definition sub35 (Σ : global_declarations) (kn : kername) (t : term) : list string :=
  match t with
  | tInd _ _ args => map (fun a => "  sub " ^ arg35 Σ kn a ^ " T=" ^ String.substring 0 400 (string_of_term a)) args
  | _ => [] end.
Definition fieldchk35 (Σ : global_declarations) (kn : kername) (t : term) : list string :=
  ("iocc=" ^ b35 (mvp_iocc Σ kn t) ^ " head=" ^ arg35 Σ kn t) ::
  match t with
  | tInd ind _ args =>
     flat_map (fun a => ("arg " ^ arg35 Σ kn a) :: sub35 Σ kn a) args
  | _ => [] end.
Definition fc35u (P : PT) (bi ci q : nat) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in
  match nth_error md2.(ind_bodies) bi with
  | Some bd => match nth_error bd.(ind_ctors) ci with
    | Some c => match nth_error (List.rev c.(cstr_args)) q with
      | Some d => ("ctor=" ^ c.(cstr_name)) :: fieldchk35 d' kn d.(decl_type)
      | None => ["nofield"] end
    | None => ["noctor"] end
  | None => ["nobody"] end.
(* every field of md2 mentioning kn that is not an occurrence *)
Definition scan35u (P : PT) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in
  flat_map (fun bd : one_inductive_body => flat_map (fun c : constructor_body =>
    flat_map (fun qd : nat * context_decl => let '(q, d) := qd in
      if no_ind_occ kn d.(decl_type) then []
      else if (match d.(decl_type) with tInd ind _ _ => ind.(inductive_mind) == kn | _ => false end) then []
      else if mvp_iocc d' kn d.(decl_type) then []
      else [c.(cstr_name) ^ " q=" ^ string_of_nat q ^ " " ^ hd35 d.(decl_type)])
     (combine (seq 0 #|c.(cstr_args)|) (List.rev c.(cstr_args)))) bd.(ind_ctors)) md2.(ind_bodies).
