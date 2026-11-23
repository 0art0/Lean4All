(* run 115 diagnostics: first failing sub-check of the sopenz12 arm, and the components of mvp_cv_tmpl on (inferred, expected). *)
From MetaRocq.SetModel Require Import NestedMvpConv NestedMvpConvTmpl NestedMvpInferA NestedMvpArgSOpenZ10 NestedMvpArgSOpenZ11.
From MetaRocq.PCUIC Require Import PCUICCumulativitySpec.
Section Dg.
Context {orc : mvp_orc} {ft : mvp_ftab}.
Definition tmplv (lk : kername -> option global_decl) (Γ : context) (T B : term) : list bool :=
  match T, B with
  | tInd i u args, tInd i' u' args' =>
    [i == i'] ++
    match lk i.(inductive_mind) with
    | Some (InductiveDecl mdecl) =>
      match nth_error mdecl.(ind_bodies) i.(inductive_ind), mdecl.(ind_variance) with
      | Some idecl, Some v =>
        let w := mvp_tinst (List.rev mdecl.(ind_params)) args args' 0 u in
        let m := map mvp_tstrip args in
        let sw := subst_instance_sort w idecl.(ind_sort) in
        let su := subst_instance_sort u idecl.(ind_sort) in
        let su' := subst_instance_sort u' idecl.(ind_sort) in
        let cs := mvp_tups args ++ mvp_tups args' in
        [ind_movable i mdecl idecl; mvp_varb v w u; mvp_varb v w u';
         forallb2 mvp_up_shapeb m args; forallb2 mvp_up_shapeb m args';
         mvp_upw cs sw su; mvp_upw cs sw su';
         mvp_check_app lk mvp_poly_inst Γ (tInd i w m) (tSort sw);
         mvp_check_app lk mvp_poly_inst Γ T (tSort su); mvp_check_app lk mvp_poly_inst Γ B (tSort su')]
      | Some _, None => [false; false]
      | None, _ => [false; false; false] end
    | _ => [false; false; false; false] end
  | _, _ => [] end.
Definition adg (Le : LevelSet.t) (D : global_declarations) (kn tg : kername) (md mt : mutual_inductive_body)
  (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : nat * (list bool * list bool) :=
  if mvp_arg_capb_n11 (Some Le) D kn tg md mt caps ui a p then (0, ([], [])) else
  let T := subst_instance ui p.(decl_type) in
  let Ds := mvp_src_decls D kn (mvp_src_block kn tg md mt) in
  let a' := nested_map_names (mvp_swap kn tg) a in
  let lk := lookup_global Ds in
  let Γ := mvp_hole_pctx md caps in
  if negb (closedn 0 T) then (1, ([], [])) else
  if negb (mvp_levels_all Le a') then (2, ([], [])) else
  if negb (mvp_levels_all Le T) then (3, ([], [])) else
  match mvp_infer_cva (lookup_global D) mvp_poly_inst (mvp_copy_dv8 D) [] T with
  | Some (tSort s) =>
    match mvp_infer_cva lk mvp_poly_inst (mvp_copy_dv8 Ds) Γ a' with
    | Some A => (if mvp_cmp_cv (mvp_copy_dv8 Ds) Γ s A T then 0 else if mvp_isup A then 7 else 6,
                 (tmplv lk Γ A T, tmplv lk Γ (mvp_up_strip A) T))
    | None => (5, ([], [])) end
  | _ => (4, ([], [])) end.
Fixpoint wdg Le D kn tg md mt caps ui (i : nat) prev (args : list term) (ps : context) : list (nat * (nat * (list bool * list bool))) :=
  match args, ps with
  | a :: args, p :: ps =>
    let p' := mvp_inst_decl ui prev p in
    (if mvp_arg_capb_n14 (Some Le) D kn tg md mt caps ui a p' then [] else [(i, adg Le D kn tg md mt caps ui a p')])
    ++ wdg Le D kn tg md mt caps ui (S i) (a :: prev) args ps
  | _, _ => [] end.
Definition argdg (D : global_declarations) (kn tg : kername) (md md0 : mutual_inductive_body) (b : mvp_bshared) (only : list nat) :=
  let Le := mvp_tab_levels_e D md0 md (bsh_T b) in
  flat_map (fun e : nat * (mvp_key * list nested_binder) => let e1 := e.2 in
     if existsb (Nat.eqb e.1) only then
     match mvp_container D e1.1 with
     | Some cmd => map (fun x => (e.1 * 100 + x.1, x.2)) (wdg Le D kn tg md b.(bsh_mt) e1.2 e1.1.1.2 0 [] e1.1.2 (List.rev cmd.(ind_params)))
     | None => [] end else []) (idx b.(bsh_T)).
End Dg.
Definition defmov : option bool :=
  match lookup_global typing_environment.(declarations) (MPfile ["BasicAst"; "Common"; "MetaRocq"], "def") with
  | Some (InductiveDecl m) => match m.(ind_bodies) with
      | b :: _ => Some (ind_movable {| inductive_mind := (MPfile ["BasicAst"; "Common"; "MetaRocq"], "def"); inductive_ind := 0 |} m b && isSome m.(ind_variance))
      | [] => None end
  | _ => None end.
