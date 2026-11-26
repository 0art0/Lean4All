(* r131: minimal failing subterms of the A3 re-check (mvp_infer_cva) on a field of md *)
Definition hd37 (t : term) : string :=
  match t with
  | tRel _ => "Rel" | tSort _ => "Sort" | tProd _ _ _ _ _ => "Prod" | tLambda _ _ _ _ _ _ => "Lambda"
  | tLetIn _ _ _ _ _ _ => "LetIn" | tApp _ _ _ _ _ _ _ => "App" | tConst k _ => "Const(" ^ string_of_kername k ^ ")"
  | tInd i _ _ => "Ind(" ^ string_of_kername i.(inductive_mind) ^ ")" | tConstruct i _ _ _ => "Construct(" ^ string_of_kername i.(inductive_mind) ^ ")"
  | tCase _ _ _ _ => "Case" | tProj _ _ _ _ _ => "Proj" | tFix _ _ => "Fix" | tCoFix _ _ => "CoFix"
  | tUp _ _ _ => "Up" | tUpA _ _ _ => "UpA" | tPrim _ => "Prim" | _ => "other" end.
Fixpoint mf37 {o : mvp_orc} lk cv (Γ : context) (t : term) {struct t} : list string :=
  match mvp_infer_cva lk mvp_poly_inst cv Γ t with
  | Some _ => []
  | None =>
    let sub := match t with
      | tProd na s1 s2 A B => mf37 lk cv Γ A ++ mf37 lk cv (Γ ,, vass na s1 A) B
      | tLambda na s1 s2 A B b => mf37 lk cv Γ A ++ mf37 lk cv (Γ ,, vass na s1 A) B ++ mf37 lk cv (Γ ,, vass na s1 A) b
      | tLetIn na s b B u A => mf37 lk cv Γ B ++ mf37 lk cv Γ b ++ mf37 lk cv (Γ ,, vdef na s b B) A ++ mf37 lk cv (Γ ,, vdef na s b B) u
      | tApp na sA sB A B f a => mf37 lk cv Γ A ++ mf37 lk cv (Γ ,, vass na sA A) B ++ mf37 lk cv Γ f ++ mf37 lk cv Γ a
      | tInd _ _ args => flat_map (mf37 lk cv Γ) args
      | tConstruct _ _ _ args => flat_map (mf37 lk cv Γ) args
      | tUp _ _ A => mf37 lk cv Γ A
      | tUpA T _ f => mf37 lk cv Γ T ++ mf37 lk cv Γ f
      | _ => [] end in
    match sub with
    | [] => [hd37 t ^ " :: " ^ String.substring 0 600 (string_of_term t)]
    | _ => sub end
  end.
Definition mfd37 {o : mvp_orc} (D : global_declarations) (kn : kername) (m : mutual_inductive_body) (ci q : nat) : list string :=
  let lk := mvp_np_lk D kn m in let cv := mvp_np_cv D kn m in
  match nth_error m.(ind_bodies) 0 with
  | Some b => match nth_error b.(ind_ctors) ci with
    | Some c =>
      let l := List.rev c.(cstr_args) in
      let Γ := m.(ind_params) ,,, List.rev (firstn q l) in
      match nth_error l q with
      | Some d => (c.(cstr_name) ^ " q=" ^ string_of_nat q ^ " body=" ^ match d.(decl_body) with Some bb => "let " ^ String.substring 0 600 (string_of_term bb) | None => "ass" end)
                  :: (map (fun s => "TY " ^ s) (mf37 lk cv Γ d.(decl_type)))
                  ++ match d.(decl_body) with Some bb => map (fun s => "BD " ^ s) (mf37 lk cv Γ bb) | None => [] end
      | None => ["nofield"] end
    | None => ["noctor"] end
  | None => ["nobody"] end.
Definition mf37f (ci q : nat) : list string := @mfd37 orc_f rest kn md ci q.
