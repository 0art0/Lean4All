From MetaRocq.SetModel Require Import NestedMvpBorn NestedMvpBornIxW NestedMvpBornSortA.
Definition keyA (P : PT) (u : sort -> sort -> bool) :=
  let '(d', tg, md2, ft, ft2, b, md') := P in
  let T := bsh_T b in
  map (fun p : nat * mvp_key => let k := p.2 in
    match mvp_container d' k with
    | Some c' =>
      let caps := mvp_bcaps T k in
      let ou := @mvp_cap_sorts_okb_u (orcu u) caps k.1.2 c' in
      let oa := @mvp_cap_sorts_okb_a (orcu u) caps k.1.2 c' in
      (p.1, ou, oa,
       flat_map (fun bc : one_inductive_body => flat_map (fun nb =>
         if @mvp_cap_sort_okb_a (orcu u) (subst_instance k.1.2 bc.(ind_sort)) nb then []
         else [(srt (mvp_cap_asort nb), srt (subst_instance k.1.2 bc.(ind_sort)))]) caps) c'.(ind_bodies),
       #|filter (fun nb => ~~ mvp_cap_nosortb nb) caps|)
    | None => (p.1, false, false, [], 0) end) (idx (mvp_bkeys T)).
Time Eval vm_compute in match @prep orc_f tt with Some P => let l := keyA P uo in
  Some (ntab P, #|filter (fun x => x.1.1.1.2) l|, #|filter (fun x => x.1.1.2) l|,
        map (fun x => (x.1.1.1.1, x.1.1.2, x.1.2, x.2)) (filter (fun x => negb x.1.1.1.2) l),
        map (fun x => x.1.1.1.1) (filter (fun x => negb (Nat.eqb x.2 0)) l)) | None => None end.
