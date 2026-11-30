(* r126: profile of mvp_born_tyck per key.  a = "i/m": key index i of the table;
   m = 0: born fields only (count, target size); 1: tyck with cv := false; 2: tyck with dv10 *)
From MetaRocq.SetModel Require Import NestedMvpBornFieldCk NestedMvpBornL11.
Fixpoint tsz39 (t : term) : nat :=
  match t with
  | tProd _ _ _ A B => S (tsz39 A + tsz39 B)
  | tLambda _ _ _ A B b => S (tsz39 A + tsz39 B + tsz39 b)
  | tLetIn _ _ b B u T => S (tsz39 b + tsz39 B + tsz39 u + tsz39 T)
  | tApp _ _ _ A B u v => S (tsz39 A + tsz39 B + tsz39 u + tsz39 v)
  | tUp _ _ A => S (tsz39 A)
  | tInd _ _ args => S ((fix go l := match l with [] => 0 | a :: l => tsz39 a + go l end) args)
  | tConstruct _ _ _ args => S ((fix go l := match l with [] => 0 | a :: l => tsz39 a + go l end) args)
  | _ => 1
  end.
Section D39.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (tg : kername) (md : mutual_inductive_body).
Definition ty39 (b : mvp_bshared) (i m : nat) : list string :=
  let T := bsh_T b in
  let Σ0 : global_env := {| universes := (envlv Σ, UnivConstraintSet.empty); declarations := Σ;
                            retroknowledge := Retroknowledge.empty |} in
  let cps := bsh_cps b in
  let mt := nested_declaration_block tg md.(ind_universes) (mvp_params md) (mvp_originals Σ kn tg md) cps in
  let Σt := arities_env (Σ0, md.(ind_universes)) tg mt in
  let lk := lookup_env Σt.1 in
  let cv := if Nat.eqb m 2 then mvp_copy_dv10 Σt.1.(declarations) else (fun _ _ _ _ => false) in
  match nth_error (mvp_bkeys T) i with None => ["NOKEY"] | Some k =>
    match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in let C := k.1.1 in
       let base := mvp_base_in Σ (mvp_bkeys T) k in let vc := mvp_view_ccK Σ md (mvp_bkeys T) in
       flat_map (fun bc => flat_map (fun c =>
          let Tc := List.rev c.(cstr_args) in
          let fb := mvp_born_fb_n3 true Σ tg md T C cmd k kc Tc in
          flat_map (fun e : nat * context_decl => let q := e.1 in let d := e.2 in
            match fb q d.(decl_type) with
            | Some v =>
              let uabs := abstract_ind_instance mt in
              let o := #|mvp_originals Σ kn tg md| in
              let t := nested_field_target tg uabs o v in
              let pre := "TY39 key=" ^ string_of_nat i ^ " c=" ^ c.(cstr_name) ^ " q=" ^ string_of_nat q in
              if Nat.eqb m 0 then [pre ^ " size=" ^ string_of_nat (tsz39 t)] else
              let Xi1 := firstn q Tc in
              if Nat.eqb m 3 then [pre ^ " ctxsz=" ^ string_of_nat (fold_left (fun a d => a + tsz39 d.(decl_type))
                 (mvp_copy_ctxf Σ0 kn tg md cps k cmd kc mvp_cap_sort_okb_u base vc (mvp_red_sw_b2 Σ tg true) (mvp_src_sw_b2 Σ tg true) fb Xi1) 0)] else
              if Nat.eqb m 4 then [pre ^ " fbsome=" ^ string_of_nat #|filter (fun e : nat * context_decl => match fb e.1 e.2.(decl_type) with Some _ => true | None => false end) (idx Xi1)|] else
              if Nat.eqb m 5 then [pre ^ " wfu=" ^ b28 (wf_universes Σt t)] else
              if Nat.eqb m 6 then [pre ^ " fxt=" ^ string_of_nat (fold_left (fun a e => a + tsz39 (mvp_red_sw_b2 Σ tg true e.2.(decl_type))) (idx Xi1) 0)] else
              if Nat.eqb m 7 then [pre ^ " fsort=" ^ string_of_nat #|map (fun e : nat * context_decl => mvp_copy_fsort k cmd kc mvp_cap_sort_okb_u (mvp_src_sw_b2 Σ tg true) e.1 e.2) (idx Xi1)|] else
              let ok := mvp_born_tyck Σ0 kn tg md cps k cmd kc mvp_cap_sort_okb_u base vc
                 (mvp_red_sw_b2 Σ tg true) (mvp_src_sw_b2 Σ tg true) lk cv fb (firstn q Tc) d v in
              [pre ^ " ok=" ^ b28 ok]
            | None => [] end) (idx Tc)) bc.(ind_ctors)) cmd.(ind_bodies)
    | None => ["NOCONT"] end end.
End D39.
Definition ty39u (P : PT) (i m : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @ty39 (orcu u) ft ft2 d' tg md2 b i m.
