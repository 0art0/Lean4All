(* run 115: printed terms for failing fields / args. *)
Section Pr.
Context {orc : mvp_orc}.
Fixpoint fvt (n : nat) (tg : kername) (v : nested_field_view) : list string :=
  match v with
  | nfv_constant t => if no_ind_occ tg t then [] else [string_of_term t]
  | nfv_product _ _ _ A body => fvt (S n) tg body
  | _ => [] end.
Fixpoint cvt tg (v : nested_constructor_view) : list string :=
  match v with ncv_result _ => [] | ncv_argument _ _ _ f rest => fvt 0 tg f ++ cvt tg rest end.
Fixpoint ilp (lk : kername -> option global_decl) cv (Γ : context) (n : nat) (l : list term) (Δ : context) : string :=
  let bs := fun x : bool => if x then "1" else "0" in
  match l, Δ with
  | [], [] => "INDOK?"
  | a :: l', d :: Δ' =>
    match d.(decl_body), mvp_infer_cva lk mvp_poly_inst cv Γ a with
    | None, Some T => if mvp_cmp_cv cv Γ d.(decl_sort) T d.(decl_type) then ilp lk cv Γ (S n) l' (subst_telescope [a] 0 Δ')
      else "INDARG " ^ string_of_nat n ^ " s=" ^ string_of_sort d.(decl_sort)
        ^ " c6inf " ^ (match mvp_infer_cvs lk mvp_poly_inst cv Γ T with Some (tSort s') => "sort eq=" ^ bs (s' == d.(decl_sort)) ^ " s'=" ^ string_of_sort s' | Some _ => "nonsort" | None => "none" end)
        ^ " c6red " ^ (match mvp_c6red lk T d.(decl_type) with Some T' => "some anb=" ^ bs (mvp_anb T' d.(decl_type)) ^ " T'=" ^ string_of_term T' | None => "none" end)
        ^ " ARG=" ^ string_of_term a ^ " T=" ^ string_of_term T ^ " EXP=" ^ string_of_term d.(decl_type)
    | _, _ => "INDBODY/NOINF " ^ string_of_nat n end
  | _, _ => "INDLEN" end.
Fixpoint ifl (lk : kername -> option global_decl) cv (Γ : context) (t : term) {struct t} : string :=
  let inf Γ t := isSome (mvp_infer_cva lk mvp_poly_inst cv Γ t) in
  match t with
  | tApp na sA sB A B f u => if negb (inf Γ f) then ifl lk cv Γ f else if negb (inf Γ u) then ifl lk cv Γ u else
      if negb (inf Γ A) then ifl lk cv Γ A else if negb (inf (Γ ,, vass na sA A) B) then ifl lk cv (Γ ,, vass na sA A) B else
      let bs := fun x : bool => if x then "1" else "0" in
      match mvp_infer_cva lk mvp_poly_inst cv Γ A, mvp_infer_cva lk mvp_poly_inst cv (Γ ,, vass na sA A) B, mvp_infer_cva lk mvp_poly_inst cv Γ f, mvp_infer_cva lk mvp_poly_inst cv Γ u with
      | Some TA, Some TB, Some Tf, Some Ta =>
        "APPCODE rel " ^ bs (relevance_of_sort sA == binder_relevance na) ^ " tsA " ^ bs (mvp_tsrtb TA sA) ^ " tsB " ^ bs (mvp_tsrtb TB sB)
        ^ " cmpF " ^ bs (mvp_cmp_cv cv Γ (Sort.sort_of_product sA sB) Tf (tProd na sA sB A B)) ^ " cmpA " ^ bs (mvp_cmp_cv cv Γ sA Ta A)
        ^ " sA=" ^ string_of_sort sA ^ " sB=" ^ string_of_sort sB ^ " TA=" ^ string_of_term TA ^ " TB=" ^ string_of_term TB
        ^ " c7red " ^ (match mvp_c7red lk Ta A with Some B' => "B'=" ^ string_of_term B' | None => "none" end)
        ^ " RUD " ^ (match mvp_c7red lk Ta A with Some B' => rupd lk Γ sA Ta B' | None => rupd lk Γ sA Ta A end)
        ^ " Tf=" ^ string_of_term Tf ^ " Ta=" ^ string_of_term Ta ^ " A=" ^ string_of_term A
      | _, _, _, _ => "APPCODE inf?" end
  | tProd na s1 s2 A B => if negb (inf Γ A) then ifl lk cv Γ A else
      if negb (inf (Γ ,, vass na s1 A) B) then ifl lk cv (Γ ,, vass na s1 A) B else string_of_term t
  | tLambda na s1 s2 A B b =>
      let Γ' := Γ ,, vass na s1 A in
      if negb (inf Γ A) then ifl lk cv Γ A else
      if negb (inf Γ' B) then ifl lk cv Γ' B else
      if negb (inf Γ' b) then ifl lk cv Γ' b else
      let bs := fun x : bool => if x then "1" else "0" in
      match mvp_infer_cva lk mvp_poly_inst cv Γ A, mvp_infer_cva lk mvp_poly_inst cv Γ' B, mvp_infer_cva lk mvp_poly_inst cv Γ' b with
      | Some TA, Some TB, Some Tb =>
        "LAMCODE rel " ^ bs (relevance_of_sort s1 == binder_relevance na) ^ " tsA " ^ bs (mvp_tsrtb TA s1) ^ " tsB " ^ bs (mvp_tsrtb TB s2)
        ^ " cmp " ^ bs (mvp_cmp_cv cv Γ' s2 Tb B)
        ^ " c6inf " ^ (match mvp_infer_cvs lk mvp_poly_inst cv Γ' Tb with Some (tSort s') => "sort eq=" ^ bs (s' == s2) | Some _ => "nonsort" | None => "none" end)
        ^ " c6red " ^ (match mvp_c6red lk Tb B with Some T' => "some anb=" ^ bs (mvp_anb T' B) ^ " eq=" ^ bs (T' == B) ^ " T'=" ^ string_of_term T' | None => "none" end)
        ^ " TA=" ^ string_of_term TA ^ " TB=" ^ string_of_term TB ^ " Tb=" ^ string_of_term Tb ^ " B=" ^ string_of_term B
      | _, _, _ => "LAMCODE inf?" end
  | tUp s s' A => if negb (inf Γ A) then ifl lk cv Γ A else "UPCODE " ^ string_of_term t ^ " TA=" ^ (match mvp_infer_cva lk mvp_poly_inst cv Γ A with Some T => string_of_term T | None => "-" end)
  | tUpA T s f => if negb (inf Γ T) then ifl lk cv Γ T else if negb (inf Γ f) then ifl lk cv Γ f else "UPACODE " ^ string_of_term t
  | tInd ind u args =>
      let fix go (l : list term) : option string :=
        match l with [] => None | a :: l' => if negb (inf Γ a) then Some (ifl lk cv Γ a) else go l' end in
      match go args with
      | Some r => r
      | None => match lk ind.(inductive_mind) with
        | Some (InductiveDecl mdecl) => match nth_error mdecl.(ind_bodies) ind.(inductive_ind) with
          | Some idecl => "INDCODE oki=" ^ (if mvp_poly_inst mdecl.(ind_universes) u then "1" else "0") ^ " "
              ^ ilp lk cv Γ 0 args (List.rev (ind_telescope mdecl idecl u))
          | None => "INDNOBODY" end
        | _ => "INDNOLK" end end
  | _ => string_of_term t end.
Definition argt1 (D : global_declarations) (kn tg : kername) (md mt : mutual_inductive_body)
  (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : list string :=
  let T := subst_instance ui p.(decl_type) in
  let Ds := mvp_src_decls D kn (mvp_src_block kn tg md mt) in
  let a' := nested_map_names (mvp_swap kn tg) a in
  let lk := lookup_global Ds in
  let Γ := mvp_hole_pctx md caps in
  [string_of_term a'; string_of_term T;
   match mvp_infer_cva lk mvp_poly_inst (mvp_copy_dv8 Ds) Γ a' with
   | Some A => "A= " ^ string_of_term A
   | None => "NONE at " ^ ifl lk (mvp_copy_dv8 Ds) Γ a' end].
Fixpoint wpt D kn tg md mt caps ui (i : nat) prev (args : list term) (ps : context) : list (nat * list string) :=
  match args, ps with
  | a :: args, p :: ps =>
    let p' := mvp_inst_decl ui prev p in
    (if mvp_arg_capb_n14 (Some (mvp_env_levels D)) D kn tg md mt caps ui a p' && false then [] else [(i, argt1 D kn tg md mt caps ui a p')])
    ++ wpt D kn tg md mt caps ui (S i) (a :: prev) args ps
  | _, _ => [] end.
End Pr.
Definition argtu (P : PT) (only : list nat) (u : sort -> sort -> bool) : list (nat * list string) :=
  let '(d', tg, md2, ft, ft2, b, md') := P in
  flat_map (fun e : nat * (mvp_key * list nested_binder) => let e1 := e.2 in
     if existsb (fun k => Nat.eqb k (e.1 * 100)) (map (fun x => Nat.div x 100 * 100)%nat only) then
     match mvp_container d' e1.1 with
     | Some cmd => flat_map (fun x => if existsb (Nat.eqb (e.1 * 100 + x.1)) only then [(e.1 * 100 + x.1, x.2)] else [])
         (@wpt (orcu u) d' kn tg md2 b.(bsh_mt) e1.2 e1.1.1.2 0 [] e1.1.2 (List.rev cmd.(ind_params)))
     | None => [] end else []) (idx b.(bsh_T)).
Definition fvtu (P : PT) (cps : list nat) : list (nat * list string) :=
  let '(d', tg, md2, ft, ft2, b, md') := P in
  flat_map (fun p : nat * nested_body_view => let (i, bv) := p in
    if existsb (Nat.eqb i) cps then [(i, flat_map (fun c : ident * nested_constructor_view => cvt tg c.2) bv.(nbv_constructors))] else []) (idx b.(bsh_cps)).
