Fixpoint isredex (t : term) : bool := match t with tApp _ _ _ _ _ f _ => match f with tLambda _ _ _ _ _ _ => true | _ => isredex f end | _ => false end.
Fixpoint rup (u : bool) (t : term) {struct t} : bool :=
  match t with
  | tApp _ _ _ A B f a => (u && isredex t) || rup u f || rup u a
  | tLambda _ _ _ A B b => rup u b
  | tProd _ _ _ A B => rup u A || rup u B
  | tUp _ _ A => rup true A
  | tUpA T _ f => rup true f
  | tInd _ _ args => existsb (rup u) args
  | _ => false end.
Definition genr {ft : mvp_ftab} {ft2 : mvp_ftab2} (Σ : global_declarations) (target : kername) (T : mvp_btab) : list (term × mvp_nc2) :=
  let lk := lookup_global Σ in
  flat_map (fun k =>
   match mvp_container Σ k with
   | Some cmd => flat_map (fun b => flat_map (fun c =>
        let Tc := List.rev c.(cstr_args) in
        flat_map (fun p => let '(q, d) := p in
           let t := subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type)) in
           if (match mvp_beta target t with Some _ => true | None => false end) then [] else
           let cb := match mvp_ft2cert t with Some c => c | None =>
                       nc2_old (match mvp_ftcert t with Some c => c | None => nc_id end) end in
           match mvp_nred2 lk (nfl := mvp_ft_nfl) cb t with
           | Some r => if rup false r then
               let c1 := mvp_n2seq cb (mvp_ngen2 lk (nfl := mvp_ft_nfl) r) in
               match mvp_nred2 lk (nfl := mvp_ft_nfl) c1 t with
               | Some r1 => if r1 == r then [] else [(t, c1)]
               | None => [] end
             else []
           | None => [] end)
        (combine (seq 0 #|Tc|) Tc)) b.(ind_ctors)) cmd.(ind_bodies)
   | None => [] end) (mvp_bkeys T).
Definition T0 := mvp_btab_bixk_n3 (ft := ftx) (ft2 := ft2x) true D kn tg md2.
Definition E := genr (ft := ftx) (ft2 := ft2x) D tg T0.
Time Eval vm_compute in (#|mvp_bkeys T0|, map (fun e => rup false e.1) E).
Definition ft2n : mvp_ftab2 := mvp_ft2_of_list_k (@mvp_ftk ft2x) (E ++ @mvp_ftl2 ft2x).
Definition bn := mvp_bshare_bixk_n3_ix (ft := ftx) (ft2 := ft2n) true D kn tg md2.
Definition mtn := bn.(bsh_mt).
Time Eval vm_compute in (#|mtn.(ind_bodies)|, map (fun body => (body.(ind_name), map (fun cd => cd.(cstr_name)) (filter (fun cd => negb (TauCorr.tau_fields_okb tg mtn 0 [] (List.rev cd.(cstr_args)) cd.(cstr_indices))) body.(ind_ctors)))) mtn.(ind_bodies)).
Time Eval vm_compute in [TauCorr.tau_nopib tg mtn xpredT; mvp_caps_okb_sh D kn tg md2 bn.(bsh_sh).(msh_ik) bn.(bsh_sh).(msh_tbl); mvp_copies_validb_in kn tg mtn #|bn.(bsh_sh).(msh_origs)| (mvp_npars md2) bn.(bsh_cps)].
End P.
