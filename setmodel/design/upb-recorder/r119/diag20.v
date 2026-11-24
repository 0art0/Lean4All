(* r119 diag20 (design study D118-1, option B, measurement only): the born table when the
   type-valued UNIFORM arguments are not moved (they stay in the key, their variables are captured).
   Scratch copy of the table construction of NestedMvpBornNu.v (mvp_bixn_key .. mvp_bixk_pass_n3) with
   the movable test [mvbB]; one pass at a time, driven from OCaml (the growth may not terminate). *)
From MetaRocq.SetModel Require Import NestedMvpBornNu NestedMvpBornIx NestedMvpBornIxK.
Section D20.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body) (optb : bool).
Definition tyv (pars : context) (j : nat) : bool :=
  match nth_error pars j with Some dc => match dc.(decl_type) with tSort _ => true | _ => false end | None => false end.
Definition mvbB (pars : context) (nr d j : nat) (a : term) : bool :=
  (mvp_bix_mvb tg d a && negb (optb && tyv pars j)) || ((nr <=? j) && no_ind_occ tg a).
Fixpoint keptB (pars : context) (nr d j : nat) (ps : list term) : list term :=
  match ps with
  | [] => []
  | a :: ps => (if mvbB pars nr d j a then mvp_bix_hole else a) :: keptB pars nr d (S j) ps
  end.
Fixpoint mvsB (pars : context) (nr d j : nat) (ps : list term) : list term :=
  match ps with
  | [] => []
  | a :: ps => (if mvbB pars nr d j a then [a] else []) ++ mvsB pars nr d (S j) ps
  end.
Fixpoint argsB (pars : context) (nr d p : nat) (cs : list nat) (r j : nat) (ps : list term) : list term :=
  match ps with
  | [] => []
  | a :: ps =>
    if mvbB pars nr d j a then tRel (p - 1 - r) :: argsB pars nr d p cs (S r) (S j) ps
    else lift0 p (mvp_abstract cs d a) :: argsB pars nr d p cs r (S j) ps
  end.
Fixpoint bindersB (pars0 : context) (nr d : nat) (u : Instance.t) (cs : list nat) (r j : nat) (prev : list term)
  (ps : list term) (pars : context) : option (list nested_binder) :=
  match ps, pars with
  | [], _ => Some []
  | a :: ps, dc :: pars =>
    if mvbB pars0 nr d j a then
      match bindersB pars0 nr d u cs (S r) (S j) (map (lift0 1) prev ++ [tRel 0]) ps pars with
      | Some bs => Some ({| nb_name := dc.(decl_name); nb_sort := subst_instance u dc.(decl_sort);
                            nb_type := subst (List.rev prev) 0 (subst_instance u dc.(decl_type)) |} :: bs)
      | None => None
      end
    else bindersB pars0 nr d u cs r (S j) (prev ++ [lift0 r (mvp_abstract cs d a)]) ps pars
  | _ :: _, [] => None
  end.
Definition keyB (d : nat) (cty : nat -> option nested_binder) (t : term)
  : option (inductive * mvp_key * list nat * list nested_binder * list term) :=
  match t with
  | tInd ind u args =>
    if ind.(inductive_mind) == tg then None else
    match mvp_bcontainer Σ ind with
    | Some (c, b) =>
      let n := c.(ind_npars) in
      let nr := c.(ind_npars_rec) in
      let ps := firstn n args in
      let pars := List.rev c.(ind_params) in
      if forallb (fun a => negb (mvp_bix_mvb tg d a)) ps && (nr =? n) then
        mvp_bix_key Σ tg d cty t
      else if forallb (fun ja : nat * term => negb (mvbB pars nr d ja.1 ja.2)) (idx ps) && (nr =? n) then
        match mvp_born_key Σ tg d cty t with
        | Some (ind', k', cs0, bs0) =>
          if #|cs0| <=? 1 then Some (ind', k', cs0, bs0, []) else
          let cs := mvp_bix_order d ps cs0 in
          match mvp_born_binders cty 0 (List.rev cs) with
          | Some bs => Some (ind', (ind.(inductive_mind), u, map (mvp_abstract cs d) ps), cs, bs, [])
          | None => None
          end
        | None => None
        end
      else
      if mvp_icontainer_nu c && (#|args| =? n + #|b.(ind_indices)|) &&
         existsb (fun a => negb (no_ind_occ tg a)) ps &&
         forallb (no_ind_occ tg) (skipn n args)
      then
        let kept := keptB pars nr d 0 ps in
        let cs := mvp_bix_order d kept (mvp_occ_captures Σ d (tInd ind u (kept ++ skipn n args))) in
        let mvs := mvsB pars nr d 0 ps in
        match mvp_born_binders cty 0 (List.rev cs),
              bindersB pars nr d u cs 0 0 [] ps pars with
        | Some bs, Some ms =>
          if forallb (fun nb => no_ind_occ tg nb.(nb_type)) ms then
            Some (ind, (ind.(inductive_mind), u, argsB pars nr d #|mvs| cs 0 0 ps), cs, bs ++ ms, mvs)
          else None
        | _, _ => None
        end
      else None
    | None => None
    end
  | _ => None
  end.
Fixpoint normB (T : mvp_btab) (d : nat) (cty : nat -> option nested_binder) (t : term) {struct t}
  : mvp_btab * term :=
  match t with
  | tInd ind u args =>
    let fix go (T : mvp_btab) (l : list term) : mvp_btab * list term :=
      match l with
      | [] => (T, [])
      | a :: l => let r := normB T d cty a in let r' := go r.1 l in (r'.1, r.2 :: r'.2)
      end in
    let r := go T args in
    match keyB d cty (tInd ind u r.2) with
    | Some (ind', k', cs, bs, mvs) =>
      let T' := mvp_badd_key k' bs r.1 in
      match mvp_bcontainer Σ ind' with
      | Some (c, _) => (T', mvp_born_ref Σ tg md T' d ind' k' (mvp_bix_idx cs mvs c r.2))
      | None => (T, t)
      end
    | None => (r.1, tInd ind u r.2)
    end
  | _ => (T, t)
  end.
Fixpoint normsB (T : mvp_btab) (d : nat) (cty : nat -> option nested_binder) (l : list term)
  : mvp_btab * list term :=
  match l with
  | [] => (T, [])
  | a :: l => let r := normB T d cty a in let r' := normsB r.1 d cty l in (r'.1, r.2 :: r'.2)
  end.
Definition fieldB (T : mvp_btab) (d : nat) (cty : nat -> option nested_binder) (t : term)
  : option (mvp_btab * inductive * mvp_key * list term) :=
  if no_ind_occ tg t then None else
  match t with
  | tInd ind u args =>
    if ind.(inductive_mind) == tg then None else
    let r := normsB T d cty args in
    match keyB d cty (tInd ind u r.2) with
    | Some (ind', k', cs, bs, mvs) =>
      match mvp_bcontainer Σ ind' with
      | Some (c, _) => Some (mvp_badd_key k' bs r.1, ind', k', mvp_bix_idx cs mvs c r.2)
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Definition atB (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (tc : term)
  : option (mvp_btab * inductive * mvp_key * list term) :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q tc with
  | mk_fixed => fieldB T (#|kc| + q) (mvp_born_capty Σ tg k kc C cmd Tc q) (mvp_born_red_b2 Σ tg true k q tc)
  | _ => None
  end.
Fixpoint fieldsB (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (F : context) : mvp_btab :=
  match F with
  | [] => T
  | d :: F =>
    let T' := match atB T C cmd k kc Tc q d.(decl_type) with Some r => r.1.1.1 | None => T end in
    fieldsB T' C cmd k kc Tc (S q) F
  end.
Definition stepB (T : mvp_btab) (k : mvp_key) : mvp_btab :=
  match mvp_container Σ k with
  | Some cmd =>
    let kc := mvp_bcaps T k in
    fold_left (fun T b => fold_left (fun T c =>
      let Tc := List.rev c.(cstr_args) in fieldsB T k.1.1 cmd k kc Tc 0 Tc)
      b.(ind_ctors) T) cmd.(ind_bodies) T
  | None => T
  end.
Fixpoint passB (Σr : global_declarations) (T : mvp_btab) (todo : list mvp_key) : mvp_btab * list mvp_key :=
  match Σr with
  | [] => (T, todo)
  | (c, _) :: Σr' =>
    let T' := fold_left stepB (filter (fun k => k.1.1 == c) todo) T in
    passB Σr' T' (filter (fun k => negb (k.1.1 == c)) todo ++ mvp_bkeys (skipn #|T| T'))
  end.
Definition initB : mvp_btab * list mvp_key := let T0 := mvp_btab_init Σ kn tg md in (T0, mvp_bkeys T0).
Definition onepassB (st : mvp_btab * list mvp_key) : mvp_btab * list mvp_key := passB Σ st.1 st.2.
(* closure: one more pass over all the keys adds nothing *)
Definition closedB (T : mvp_btab) : bool := #|(passB Σ T (mvp_bkeys T)).1| =? #|T|.
(* per entry: number of captures, okb_u, born fields failing the sort test / the capture test *)
Definition statB (T : mvp_btab) : list string :=
  map (fun e : nat * mvp_key => let k := e.2 in
    match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in let C := k.1.1 in
      let fl := concat (map (fun bc => concat (map (fun c => let Tc := List.rev c.(cstr_args) in
        alf (fun q d => match atB T C cmd k kc Tc q d.(decl_type) with
           | Some (_, ind', k', ix) as r =>
             let b2 := mvp_born_sortb_n3u true Σ tg T C cmd k kc q d r in
             let b3 := mvp_born_capb_n3 true Σ tg md T C cmd k kc Tc q ix in
             if b2 && b3 then [] else [c.(cstr_name) ^ "/" ^ string_of_nat q ^ ":sort" ^ b01 b2 ^ "cap" ^ b01 b3]
           | None => [] end) 0 Tc) bc.(ind_ctors))) cmd.(ind_bodies)) in
      let nb := #|concat (map (fun bc => concat (map (fun c => let Tc := List.rev c.(cstr_args) in
        alf (fun q d => match atB T C cmd k kc Tc q d.(decl_type) with Some _ => ["b"] | None => [] end) 0 Tc) bc.(ind_ctors))) cmd.(ind_bodies))| in
      "ENTRY " ^ string_of_nat e.1 ^ " ncaps=" ^ string_of_nat #|kc| ^ " okb_u=" ^ b01 (mvp_cap_sorts_okb_u kc k.1.2 cmd)
       ^ " nborn=" ^ string_of_nat nb ^ " field-fails=[" ^ String.concat " " fl ^ "]"
       ^ " capsorts=[" ^ String.concat "," (map (fun nb => string_of_sort nb.(nb_sort)) kc) ^ "]"
       ^ " bodysort=" ^ String.concat "," (map (fun bc => string_of_sort bc.(ind_sort)@[k.1.2]) cmd.(ind_bodies))
       ^ " KEY " ^ kstr k
    | None => "ENTRY " ^ string_of_nat e.1 ^ " no container" end) (idx (mvp_bkeys T)).
End D20.
Definition initBu (P : PT) : mvp_btab * list mvp_key :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @initB d' kn tg md2.
Definition realT (P : PT) : mvp_btab * list mvp_key := (bsh_T P.1.2, []).
Definition passBu (P : PT) (ob : bool) (st : mvp_btab * list mvp_key) (u : sort -> sort -> bool) : mvp_btab * list mvp_key :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @onepassB (orcu u) ft ft2 d' tg md2 ob st.
Definition sizeB (st : mvp_btab * list mvp_key) : nat * nat := (#|st.1|, #|st.2|).
Definition closedBu (P : PT) (ob : bool) (st : mvp_btab * list mvp_key) (u : sort -> sort -> bool) : bool :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @closedB (orcu u) ft ft2 d' tg md2 ob st.1.
Definition statBu (P : PT) (ob : bool) (st : mvp_btab * list mvp_key) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @statB (orcu u) ft ft2 d' tg md2 ob st.1.
Definition sameT (st st' : mvp_btab * list mvp_key) : bool := mvp_bkeys st.1 == mvp_bkeys st'.1.
