(* r125: route B check mvp_born_tyck on every born field of the emitted table (new keys) *)
From MetaRocq.SetModel Require Import NestedMvpBornFieldCk NestedMvpBornL11.
Section D37.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (tg : kername) (md : mutual_inductive_body).
Definition ty37 (b : mvp_bshared) : list string :=
  let T := bsh_T b in
  let Σ0 : global_env := {| universes := (envlv Σ, UnivConstraintSet.empty); declarations := Σ;
                            retroknowledge := Retroknowledge.empty |} in
  let cps := bsh_cps b in
  let mt := nested_declaration_block tg md.(ind_universes) (mvp_params md) (mvp_originals Σ kn tg md) cps in
  let Σt := arities_env (Σ0, md.(ind_universes)) tg mt in
  let lk := lookup_env Σt.1 in
  let cv := mvp_copy_dv10 Σt.1.(declarations) in
  let keys := (mvp_share Σ kn tg md).(msh_keys) in
  let rows := flat_map (fun e : nat * mvp_key => let k := e.2 in
    if existsb (fun k0 => k == k0) keys then [] else
    match mvp_container Σ k with
    | Some cmd => let kc := mvp_bcaps T k in let C := k.1.1 in
       let base := mvp_base_in Σ (mvp_bkeys T) k in let vc := mvp_view_ccK Σ md (mvp_bkeys T) in
       flat_map (fun bc => flat_map (fun c =>
          let Tc := List.rev c.(cstr_args) in
          let fb := mvp_born_fb_n3 true Σ tg md T C cmd k kc Tc in
          flat_map (fun i : nat * context_decl => let q := i.1 in let d := i.2 in
            match fb q d.(decl_type) with
            | Some v =>
              let ok := mvp_born_tyck Σ0 kn tg md cps k cmd kc mvp_cap_sort_okb_u base vc
                 (mvp_red_sw_b2 Σ tg true) (mvp_src_sw_b2 Σ tg true) lk cv fb (firstn q Tc) d v in
              ["TY37 key=" ^ string_of_nat e.1 ^ " c=" ^ c.(cstr_name) ^ " q=" ^ string_of_nat q ^ " ok=" ^ b28 ok]
            | None => [] end) (idx Tc)) bc.(ind_ctors)) cmd.(ind_bodies)
    | None => [] end) (filter (fun e : nat * mvp_key => Nat.leb e.1 17) (idx (mvp_bkeys T))) in
  rows.
End D37.
Definition ty37u (P : PT) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @ty37 (orcu u) ft ft2 d' tg md2 b.
