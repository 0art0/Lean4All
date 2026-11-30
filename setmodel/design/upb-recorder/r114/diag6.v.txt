(* run 114: printed terms for failing fields / args. *)
Section Pr.
Context {orc : mvp_orc}.
Fixpoint fvt (n : nat) (tg : kername) (v : nested_field_view) : list string :=
  match v with
  | nfv_constant t => if no_ind_occ tg t then [] else [string_of_term t]
  | nfv_product _ _ _ A body => fvt (S n) tg body
  | _ => [] end.
Fixpoint cvt tg (v : nested_constructor_view) : list string :=
  match v with ncv_result _ => [] | ncv_argument _ _ _ f rest => fvt 0 tg f ++ cvt tg rest end.
Fixpoint ifl (lk : kername -> option global_decl) cv (Γ : context) (t : term) : string :=
  let inf Γ t := isSome (mvp_infer_cva lk mvp_poly_inst cv Γ t) in
  match t with
  | tApp _ _ _ _ _ f u => if negb (inf Γ f) then ifl lk cv Γ f else if negb (inf Γ u) then ifl lk cv Γ u else string_of_term t
  | tProd na s1 s2 A B => if negb (inf Γ A) then ifl lk cv Γ A else
      if negb (inf (Γ ,, vass na s1 A) B) then ifl lk cv (Γ ,, vass na s1 A) B else string_of_term t
  | _ => string_of_term t end.
Definition argt1 (D : global_declarations) (kn tg : kername) (md mt : mutual_inductive_body)
  (caps : list nested_binder) (ui : Instance.t) (a : term) (p : context_decl) : list string :=
  let T := subst_instance ui p.(decl_type) in
  let Ds := mvp_src_decls D kn (mvp_src_block kn tg md mt) in
  let a' := nested_map_names (mvp_swap kn tg) a in
  let lk := lookup_global Ds in
  let Γ := mvp_hole_pctx md caps in
  [string_of_term a'; string_of_term T;
   match mvp_infer_cva lk mvp_poly_inst (mvp_copy_dv5 Ds) Γ a' with
   | Some A => "A= " ^ string_of_term A
   | None => "NONE at " ^ ifl lk (mvp_copy_dv5 Ds) Γ a' end].
Fixpoint wpt D kn tg md mt caps ui (i : nat) prev (args : list term) (ps : context) : list (nat * list string) :=
  match args, ps with
  | a :: args, p :: ps =>
    let p' := mvp_inst_decl ui prev p in
    (if mvp_arg_capb_n12 (Some (mvp_env_levels D)) D kn tg md mt caps ui a p' && false then [] else [(i, argt1 D kn tg md mt caps ui a p')])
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
