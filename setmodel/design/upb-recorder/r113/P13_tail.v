From MetaRocq.SetModel Require Import NestedMvpEnvLevels NestedMvpCopyArity NestedMvpSrcArity NestedMvpArgSOpenZ12 NestedMvpBornN12.
Section C13.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
Fixpoint wu12 (rc : bool) Le mt caps ui (i : nat) prev (args : list term) (ps : context) : list nat :=
  match args, ps with
  | a :: args, p :: ps =>
    let p' := mvp_inst_decl ui prev p in
    let a' := if rc then mvp_rcd_arg Σ tg mt ui p' a else a in
    (if mvp_arg_capb_n12 (Some Le) Σ kn tg md mt caps ui a' p' then [] else [i])
    ++ wu12 rc Le mt caps ui (S i) (a :: prev) args ps
  | _, _ => [] end.
Definition argsf12 rc Le (b : mvp_bshared) : list nat :=
  flat_map (fun e : nat * (mvp_key * list nested_binder) => let e1 := e.2 in
     match mvp_container Σ e1.1 with
     | Some cmd => map (fun i => e.1 * 100 + i) (wu12 rc Le b.(bsh_mt) e1.2 e1.1.1.2 0 [] e1.1.2 (List.rev cmd.(ind_params)))
     | None => [] end) (idx b.(bsh_T)).
Definition capf12 (r : bool) L (b : mvp_bshared) : list nat :=
  capf Σ tg md (if r then mvp_acb_n12r Σ kn tg md else mvp_acb_n12 Σ kn tg md) L b.
Definition eqbf (b : mvp_bshared) : list nat :=
  fk (fun e : mvp_key * list nested_binder => match mvp_container Σ e.1 with
    | Some cmd => mvp_rcd_args_eqb Σ tg b.(bsh_mt) e.1.1.2 [] e.1.2 (List.rev cmd.(ind_params))
    | None => true end) (idx b.(bsh_T)).
End C13.
Definition P0 := @prep orc_f tt.
Time Eval vm_compute in match P0 with
  | Some (d', tg, md2, ft, ft2, b, Le) =>
    let Lx := mvp_tab_levels_e d' (mvp_kk_ren (mvp_mutualize_kk cs rest).2 kn md) md2 (bsh_T b) in
    Some (ntab (d', tg, md2, ft, ft2, b, Le), LevelSet.equal Le Lx, LevelSet.subset Le Lx,
          @capf12 (orcu uo) ft ft2 d' kn tg md2 false Lx b,
          @argsf12 (orcu uo) d' kn tg md2 false Lx b)
  | None => None end.
Time Eval vm_compute in match P0 with
  | Some (d', tg, md2, ft, ft2, b, Le) =>
    let Lx := mvp_tab_levels_e d' (mvp_kk_ren (mvp_mutualize_kk cs rest).2 kn md) md2 (bsh_T b) in
    Some (@argsf12 (orcu uo) d' kn tg md2 true Lx b,
          @eqbf (orcu uo) d' tg b,
          @capf12 (orcu uo) ft ft2 d' kn tg md2 true Lx b)
  | None => None end.
