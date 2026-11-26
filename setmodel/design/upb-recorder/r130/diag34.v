(* r130: print field q of constructor ci of body bi: source md' (before pre_env) and md2 (after) *)
Definition fld34a (m : mutual_inductive_body) (bi ci q : nat) : list string :=
  match nth_error m.(ind_bodies) bi with
  | Some b => match nth_error b.(ind_ctors) ci with
    | Some c => ("ctor=" ^ c.(cstr_name) ^ " nargs=" ^ string_of_nat #|c.(cstr_args)|) ::
        match nth_error (List.rev c.(cstr_args)) q with
        | Some d => ["body=" ^ match d.(decl_body) with Some _ => "let" | None => "ass" end;
                     "type=" ^ String.substring 0 3000 (string_of_term d.(decl_type))]
        | None => ["nofield"] end
    | None => ["noctor"] end
  | None => ["nobody"] end.
Definition fld34u (P : PT) (bi ci q : nat) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in
  ("SRC" :: fld34a md' bi ci q) ++ ("MD2" :: fld34a md2 bi ci q).
