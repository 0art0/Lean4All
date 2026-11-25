(* r125: the per-field sort check mvp_fix_leqb on every fixed field of the emitted table *)
From MetaRocq.SetModel Require Import NestedMvpFixLeq.
Section D38.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (tg : kername) (md : mutual_inductive_body).
Definition lq38 (b : mvp_bshared) : list string :=
  let T := bsh_T b in
  let rows := flat_map (fun e : nat * mvp_key => let k := e.2 in
    match mvp_container Σ k with
    | Some cmd => let C := k.1.1 in
       flat_map (fun bc => flat_map (fun c =>
          let Tc := List.rev c.(cstr_args) in
          flat_map (fun i : nat * context_decl =>
            let d := i.2 in let q := i.1 in
            if negb (arm31 C cmd q d == 2) then [] else
            let X := subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type)) in
            let s := subst_instance k.1.2 d.(decl_sort) in
            [(e.1, q, mvp_fix_leqb true Σ tg X s, mvp_src_sw_b2 Σ tg true X s == s)]) (idx Tc)) bc.(ind_ctors)) cmd.(ind_bodies)
    | None => [] end) (idx (mvp_bkeys T)) in
  let bad := filter (fun r : nat * nat * bool * bool => negb r.1.2) rows in
  ("LQ38 fixed=" ^ string_of_nat #|rows| ^ " leq_false=" ^ string_of_nat #|bad|
     ^ " src_eq=" ^ string_of_nat #|filter (fun r : nat * nat * bool * bool => r.2) rows|) ::
  map (fun r : nat * nat * bool * bool => "LQ38 bad key=" ^ string_of_nat r.1.1.1 ^ " q=" ^ string_of_nat r.1.1.2) bad.
End D38.
Definition lq38u (P : PT) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @lq38 (orcu u) ft ft2 d' tg md2 b.
