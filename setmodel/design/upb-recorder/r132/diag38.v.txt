(* r132: the extended re-check mvp_np_recheckb2 (cvap + d11) and failure details *)
From MetaRocq.SetModel Require NestedMvpInferAP NestedMvpNonUniformCheck2.
Import NestedMvpInferAP NestedMvpNonUniformCheck2.
Definition ss38 (t : term) : string := String.substring 0 400 (string_of_term t).
Definition so38 (o : option term) : string := match o with Some t => ss38 t | None => "NONE" end.
Fixpoint telfail38 {o : mvp_orc} lk cv (Γ : context) (l : list context_decl) (i : nat) : string :=
  match l with
  | [] => "ok"
  | d :: l' => if mvp_np_declb2 lk cv Γ d then telfail38 lk cv (Γ ,, d) l' (S i) else ("fail@" ^ string_of_nat i)
  end.
(* the failing position of the instantiation loop and the compared types *)
Fixpoint instd38 {o : mvp_orc} lk cv (Γ : context) (l : list term) (Δ : context) (i : nat) : list string :=
  match l, Δ with
  | [], [] => []
  | a :: l', d :: Δ' =>
    match d.(decl_body), mvp_infer_cvap lk mvp_poly_inst cv Γ a with
    | None, Some T => if mvp_cmp_cv cv Γ d.(decl_sort) T d.(decl_type) then instd38 lk cv Γ l' (subst_telescope [a] 0 Δ') (S i)
                      else ["INST@" ^ string_of_nat i ^ " cmp=0 T=" ^ ss38 T ^ " || D=" ^ ss38 d.(decl_type)]
    | Some _, _ => ["INST@" ^ string_of_nat i ^ " letdecl"]
    | None, None => ["INST@" ^ string_of_nat i ^ " infer=NONE a=" ^ ss38 a]
    end
  | _, _ => ["INST len mismatch " ^ string_of_nat #|l| ^ "/" ^ string_of_nat #|Δ|]
  end.
Definition rck38 {o : mvp_orc} (D : global_declarations) (kn : kername) (m : mutual_inductive_body) : list string :=
  let lk := mvp_np_lk2 D kn m in let cv := mvp_np_cv2 D kn m in
  ("recheck2=" ^ b36 (mvp_np_recheckb2 D kn m)) ::
  flat_map (fun b : one_inductive_body =>
    flat_map (fun c : constructor_body =>
      let Γ := m.(ind_params) ,,, c.(cstr_args) in
      let Δ := lift_context #|c.(cstr_args)| 0 b.(ind_indices) in
      (c.(cstr_name) ^ " ok=" ^ b36 (mvp_np_ctorb2 lk cv m.(ind_params) b c) ^ " nargs=" ^ string_of_nat #|c.(cstr_args)|
        ^ " args=" ^ telfail38 lk cv m.(ind_params) (List.rev c.(cstr_args)) 0
        ^ " idxtel=" ^ telfail38 lk cv Γ (List.rev Δ) 0) :: instd38 lk cv Γ c.(cstr_indices) (List.rev Δ) 0)
    b.(ind_ctors)) m.(ind_bodies).
Definition rck38u (u : sort -> sort -> bool) : list string := @rck38 (orcu u) rest kn md.
Definition rck38f (_ : unit) : list string := @rck38 orc_f rest kn md.
(* details of a minimal failing node *)
Definition det38 {o : mvp_orc} lk cv (Γ : context) (t : term) : list string :=
  let inf := mvp_infer_cvap lk mvp_poly_inst cv in
  match t with
  | tApp na sA sB A B f a =>
    let oA := inf Γ A in let oB := inf (Γ ,, vass na sA A) B in let oF := inf Γ f in let oa := inf Γ a in
    [ "APP rel=" ^ b36 (relevance_of_sort sA == binder_relevance na)
      ^ " tA=" ^ match oA with Some TA => b36 (mvp_tsrtb TA sA) | None => "N" end
      ^ " tB=" ^ match oB with Some TB => b36 (mvp_tsrtb TB sB) | None => "N" end
      ^ " cf=" ^ match oF with Some Tf => b36 (mvp_cmp_cv cv Γ (Sort.sort_of_product sA sB) Tf (tProd na sA sB A B)) | None => "N" end
      ^ " ca=" ^ match oa with Some Ta => b36 (mvp_cmp_cv cv Γ sA Ta A) | None => "N" end;
      "  TA=" ^ so38 oA; "  TB=" ^ so38 oB; "  Tf=" ^ so38 oF; "  PROD=" ^ ss38 (tProd na sA sB A B);
      "  Ta=" ^ so38 oa; "  A=" ^ ss38 A ]
  | tLetIn na s b B u A =>
    let Γ' := Γ ,, vdef na s b B in
    let oB := inf Γ B in let ob := inf Γ b in let oA := inf Γ' A in let ou := inf Γ' u in
    [ "LET rel=" ^ b36 (relevance_of_sort s == binder_relevance na)
      ^ " tB=" ^ match oB with Some TB => b36 (mvp_tsrtb TB s) | None => "N" end
      ^ " cb=" ^ match ob with Some Tb => b36 (mvp_cmp_cv cv Γ s Tb B) | None => "N" end
      ^ " A=" ^ match oA with Some (tSort _) => "sort" | Some _ => "nonsort" | None => "N" end
      ^ " cu=" ^ match oA, ou with Some (tSort sA), Some Tt => b36 (mvp_cmp_cv cv Γ' sA Tt A) | _, _ => "N" end;
      "  Tb=" ^ so38 ob; "  B=" ^ ss38 B; "  Tu=" ^ so38 ou; "  A=" ^ ss38 A ]
  | tLambda na s1 s2 A B b =>
    let oA := inf Γ A in let oB := inf (Γ ,, vass na s1 A) B in let ob := inf (Γ ,, vass na s1 A) b in
    [ "LAM ext=" ^ b36 mvp_extb ^ " TA=" ^ so38 oA ^ " | TB=" ^ so38 oB ^ " | Tb=" ^ so38 ob ^ " | B=" ^ ss38 B ]
  | tProj p u args s c => [ "PROJ Tc=" ^ so38 (inf Γ c) ]
  | _ => [] end.
Fixpoint mf38 {o : mvp_orc} lk cv (Γ : context) (t : term) {struct t} : list string :=
  match mvp_infer_cvap lk mvp_poly_inst cv Γ t with
  | Some _ => []
  | None =>
    let sub := match t with
      | tProd na s1 s2 A B => mf38 lk cv Γ A ++ mf38 lk cv (Γ ,, vass na s1 A) B
      | tLambda na s1 s2 A B b => mf38 lk cv Γ A ++ mf38 lk cv (Γ ,, vass na s1 A) B ++ mf38 lk cv (Γ ,, vass na s1 A) b
      | tLetIn na s b B u A => mf38 lk cv Γ B ++ mf38 lk cv Γ b ++ mf38 lk cv (Γ ,, vdef na s b B) A ++ mf38 lk cv (Γ ,, vdef na s b B) u
      | tApp na sA sB A B f a => mf38 lk cv Γ A ++ mf38 lk cv (Γ ,, vass na sA A) B ++ mf38 lk cv Γ f ++ mf38 lk cv Γ a
      | tInd _ _ args => flat_map (mf38 lk cv Γ) args
      | tConstruct _ _ _ args => flat_map (mf38 lk cv Γ) args
      | tUp _ _ A => mf38 lk cv Γ A
      | tUpA T _ f => mf38 lk cv Γ T ++ mf38 lk cv Γ f
      | tProj _ _ args _ c => flat_map (mf38 lk cv Γ) args ++ mf38 lk cv Γ c
      | _ => [] end in
    match sub with
    | [] => (hd37 t ^ " :: " ^ ss38 t) :: det38 lk cv Γ t
    | _ => sub end
  end.
Definition mfd38 {o : mvp_orc} (D : global_declarations) (kn : kername) (m : mutual_inductive_body) (ci q : nat) : list string :=
  let lk := mvp_np_lk2 D kn m in let cv := mvp_np_cv2 D kn m in
  match nth_error m.(ind_bodies) 0 with
  | Some b => match nth_error b.(ind_ctors) ci with
    | Some c =>
      let l := List.rev c.(cstr_args) in
      let Γ := m.(ind_params) ,,, List.rev (firstn q l) in
      match nth_error l q with
      | Some d =>
        let ty := mvp_check_cviap lk mvp_poly_inst cv Γ (Sort.super d.(decl_sort)) d.(decl_type) (tSort d.(decl_sort)) in
        (c.(cstr_name) ^ " q=" ^ string_of_nat q ^ " tycheck=" ^ b36 ty ^ " Tty=" ^ so38 (mvp_infer_cvap lk mvp_poly_inst cv Γ d.(decl_type))
           ^ " body=" ^ match d.(decl_body) with Some bb => "let chk=" ^ b36 (mvp_check_cviap lk mvp_poly_inst cv Γ d.(decl_sort) bb d.(decl_type)) ^ " Tb=" ^ so38 (mvp_infer_cvap lk mvp_poly_inst cv Γ bb) ^ " bb=" ^ ss38 bb ^ " ty=" ^ ss38 d.(decl_type) | None => "ass" end)
          :: (map (fun s => "TY " ^ s) (mf38 lk cv Γ d.(decl_type)))
          ++ match d.(decl_body) with Some bb => map (fun s => "BD " ^ s) (mf38 lk cv Γ bb) | None => [] end
      | None => ["nofield"] end
    | None => ["noctor"] end
  | None => ["nobody"] end.
Definition mf38f (ci q : nat) : list string := @mfd38 orc_f rest kn md ci q.
