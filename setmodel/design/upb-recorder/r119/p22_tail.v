From MetaRocq.SetModel Require Import NestedMvpBorn NestedMvpBornIxW NestedMvpBornSortA NestedMvpBornNu NestedMvpBornSortEq NestedMvpBornUp.
Section A22.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (a : bool) (Σ : global_declarations) (target : kername) (md : mutual_inductive_body) (T : mvp_btab).
Definition capS caps ui cmd s := if a then mvp_cap_sort_a caps ui cmd s else mvp_cap_sort_u caps ui cmd s.
Definition capO caps ui cmd := if a then mvp_cap_sorts_okb_a caps ui cmd else mvp_cap_sorts_okb_u caps ui cmd.
Definition fsortA (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder) (q : nat) (d0 : context_decl) : sort :=
  let d := mvp_set_sort (subst_instance k.1.2 d0.(decl_sort)) d0 in
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q d.(decl_type) with
  | mk_rec _ _ => capS kc k.1.2 cmd d.(decl_sort)
  | mk_pi _ s1 s2 _ _ _ =>
    if capO kc k.1.2 cmd then d.(decl_sort)
    else Sort.sort_of_product (subst_instance k.1.2 s1) (capS kc k.1.2 cmd (subst_instance k.1.2 s2))
  | mk_fixed => mvp_src_sw_b2 Σ target true (subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type))) d.(decl_sort)
  end.
Definition csortA (r : option (mvp_btab * inductive * mvp_key * list term)) : option sort :=
  match r with
  | Some (_, ind', k', _) =>
    match mvp_bcontainer Σ ind' with
    | Some (c', b) => Some (capS (mvp_bcaps T k') k'.1.2 c' (subst_instance k'.1.2 b.(ind_sort)))
    | None => None
    end
  | None => None
  end.
Definition sortA (C : kername) (cmd : mutual_inductive_body) (k : mvp_key) (kc : list nested_binder) (Tc : context) :=
  (fix go (q : nat) (F : context) {struct F} : list (nat * (nat * list (Level.t * nat)) * (nat * list (Level.t * nat))) :=
    match F with
    | [] => []
    | d :: F =>
      (match mvp_bixk_at_n2 true Σ target md T C cmd k kc Tc q d.(decl_type) with
       | Some x =>
         match csortA (Some x) with
         | Some s => let f := fsortA C cmd k kc q d in
           if (mvp_seqb f s || mvp_upb s f) && (relevance_of_sort f == relevance_of_sort d.(decl_sort)) then []
           else [(q, srt s, srt f)]
         | None => [(q, (9, []), (9, []))]
         end
       | None => []
       end) ++ go (S q) F
    end) 0 Tc.
Definition keyS (k : mvp_key) :=
  match mvp_container Σ k with
  | Some cmd => let kc := mvp_bcaps T k in
    flat_map (fun b : one_inductive_body => flat_map (fun c : constructor_body => sortA k.1.1 cmd k kc (List.rev c.(cstr_args))) b.(ind_ctors)) cmd.(ind_bodies)
  | None => []
  end.
End A22.
Definition keySu (a : bool) (P : PT) (u : sort -> sort -> bool) :=
  let '(d', tg, md2, ft, ft2, b, md') := P in
  filter (fun x => negb (Nat.eqb #|x.2| 0)) (map (fun p : nat * mvp_key => (p.1, @keyS (orcu u) ft ft2 a d' tg md2 (bsh_T b) p.2)) (idx (mvp_bkeys (bsh_T b)))).
Time Eval vm_compute in match @prep orc_f tt with Some P =>
  Some (map fst (keySu false P uo), keySu true P uo) | None => None end.
