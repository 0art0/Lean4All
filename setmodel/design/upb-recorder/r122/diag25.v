(* r121 diag25: (a) per-argument diagnosis of the beta-field argument check (class c6);
   (b) the conjuncts of the KK replaced step on the replaced container (class c5), raw and after zeta;
   (c) the inventory at the d10 oracle (run 121, [mvp_cv_d10]). *)
From MetaRocq.SetModel Require Import NestedMvpInferP NestedMvpBornLevels NestedMvpBetaX NestedMvpXOracleS NestedMvpXOracle NestedMvpZeta NestedMvpMutualizeKK NestedMvpMutualizeK NestedMvpMutualizeKKEnv NestedMvpConvD10 NestedMvpBornL11.
Section D25.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
Let lk := lookup_global Σ.
Fixpoint lvp (L : LevelSet.t) (t : term) : bool :=
  match t with
  | tRel _ => true
  | tSort s => mvp_sort_okb L s
  | tProd _ s1 s2 A B => mvp_sort_okb L s1 && mvp_sort_okb L s2 && lvp L A && lvp L B
  | tLambda _ s1 s2 A B b => mvp_sort_okb L s1 && mvp_sort_okb L s2 && lvp L A && lvp L B && lvp L b
  | tApp _ s1 s2 A B f a => mvp_sort_okb L s1 && mvp_sort_okb L s2 && lvp L A && lvp L B && lvp L f && lvp L a
  | tConst _ u => forallb (mvp_univ_okb L) u
  | tInd _ u args => forallb (mvp_univ_okb L) u && forallb (lvp L) args
  | tConstruct _ _ u args => forallb (mvp_univ_okb L) u && forallb (lvp L) args
  | tUp s s' A => mvp_sort_okb L s && mvp_sort_okb L s' && lvp L A
  | tProj _ u pars s c => forallb (mvp_univ_okb L) u && forallb (lvp L) pars && mvp_sort_okb L s && lvp L c
  | _ => false
  end.
Definition xost (wf : nat -> term -> bool) (cv : context -> Sort.t -> term -> term -> bool) (ue : option LevelSet.t) (doms : list term) (x A : term) : string :=
  match ue with
  | Some L =>
    let n := mvp_xo_drop_g wf doms in let l := skipn n doms in let x0 := mvp_lower n x in
    "n=" ^ string_of_nat n ^ " ndoms=" ^ string_of_nat #|doms| ^ " badwf=[" ^ nls (posf (fun _ B => wf 0 B) 0 doms) ^ "] st=" ^
    match mvp_xo_ctx Σ l with
    | Some Γ0 =>
      if negb (subst (mvp_xo_rels n #|l|) 0 x0 == x) then "1.not_lowerable" else
      if negb (closedn #|l| x0) then "2.open" else
      if negb (forallb (wf 0) l) then "3.wf_doms" else
      if negb (forallb (closedu 0) l) then "4.closedu_doms" else if negb (forallb (mvp_levels_xb L) l) then "5.levels_doms" else
      if negb (closedu 0 x0) then "6.closedu_x" else if negb (mvp_levels_xb L x0) then "7.levels_x" else
      if negb (closedu 0 A) then "8.closedu_A" else if negb (closedn 0 A) then "9.A_open" else if negb (wf 0 A) then "10.wf_A" else
      if negb (mvp_levels_xb L A) then "11.levels_A" else
      if negb (mvp_ctx_check_cv lk mvp_poly_inst cv [] Γ0) then "12.ctx_check" else
      match mvp_infer_cv lk mvp_poly_inst cv Γ0 A with
      | Some (tSort s) => if mvp_check_cvi lk mvp_poly_inst cv Γ0 s x0 A then "0.pass" else
          "14.check INFERRED=" ^ sot (mvp_infer_cv lk mvp_poly_inst cv Γ0 x0)
      | _ => "13.infer_A" end
    | None => "0b.xo_ctx_none" end
  | None => "ue_none" end.
Definition xostp (wf : nat -> term -> bool) (cv : context -> Sort.t -> term -> term -> bool) (ue : option LevelSet.t) (doms : list term) (x A : term) : string :=
  match ue with
  | Some L =>
    let n := mvp_xo_drop_g wf doms in let l := skipn n doms in let x0 := mvp_lower n x in
    "n=" ^ string_of_nat n ^ " ndoms=" ^ string_of_nat #|doms| ^ " badwf=[" ^ nls (posf (fun _ B => wf 0 B) 0 doms) ^ "] st=" ^
    match mvp_xo_ctx Σ l with
    | Some Γ0 =>
      if negb (subst (mvp_xo_rels n #|l|) 0 x0 == x) then "1.not_lowerable" else
      if negb (closedn #|l| x0) then "2.open" else
      if negb (forallb (wf 0) l) then "3.wf_doms" else
      if negb (forallb (closedu 0) l) then "4.closedu_doms" else if negb (forallb (mvp_levels_xb L) l) then "5.levels_doms" else
      if negb (closedu 0 x0) then "6.closedu_x" else if negb (lvp L x0) then "7.levels_x" else
      if negb (closedu 0 A) then "8.closedu_A" else if negb (closedn 0 A) then "9.A_open" else if negb (wf 0 A) then "10.wf_A" else
      if negb (mvp_levels_xb L A) then "11.levels_A" else
      if negb (mvp_ctx_check_cv lk mvp_poly_inst cv [] Γ0) then "12.ctx_check" else
      match mvp_infer_cv lk mvp_poly_inst cv Γ0 A with
      | Some (tSort s) => if mvp_check_cvi lk mvp_poly_inst cv Γ0 s x0 A then "0.pass" else if mvp_check_cvpi lk mvp_poly_inst cv Γ0 s x0 A then "0p.pass_with_cvpi" else
          "14.check INFERRED=" ^ sot (mvp_infer_cv lk mvp_poly_inst cv Γ0 x0) ^ " INFERREDP=" ^ sot (mvp_infer_cvp lk mvp_poly_inst cv Γ0 x0)
      | _ => "13.infer_A" end
    | None => "0b.xo_ctx_none" end
  | None => "ue_none" end.
Definition xosts (wf : nat -> term -> bool) (cv : context -> Sort.t -> term -> term -> bool) (ue : option LevelSet.t) (doms : list term) (x A : term) : string :=
  match ue with
  | Some L =>
    let l := filter (wf 0) doms in
    let x0 := subst (mvp_xs_low wf 0 #|l| doms) 0 x in
    "nsel=" ^ string_of_nat #|l| ^ " ndoms=" ^ string_of_nat #|doms| ^ " st=" ^
    match mvp_xo_ctx Σ l with
    | Some Γ0 =>
      if negb (subst (map tRel (mvp_xs_sel wf 0 doms)) 0 x0 == x) then "1.not_lowerable" else
      if negb (closedn #|l| x0) then "2.open" else
      if negb (forallb (closedu 0) l) then "4.closedu_doms" else if negb (forallb (mvp_levels_xb L) l) then "5.levels_doms" else
      if negb (closedu 0 x0) then "6.closedu_x" else if negb (mvp_levels_all L x0) then "7.levels_x" else
      if negb (closedu 0 A) then "8.closedu_A" else if negb (closedn 0 A) then "9.A_open" else if negb (wf 0 A) then "10.wf_A" else
      if negb (mvp_levels_xb L A) then "11.levels_A" else
      if negb (mvp_ctx_check_cv lk mvp_poly_inst cv [] Γ0) then "12.ctx_check" else
      match mvp_infer_cv lk mvp_poly_inst cv Γ0 A with
      | Some (tSort s) => if mvp_check_cvpi lk mvp_poly_inst cv Γ0 s x0 A then "0.pass" else
          "14.check INFERREDP=" ^ sot (mvp_infer_cvp lk mvp_poly_inst cv Γ0 x0)
      | _ => "13.infer_A" end
    | None => "0b.xo_ctx_none" end
  | None => "ue_none" end.
Definition dv9' := mvp_cv_d9 lk mvp_poly_inst Σ.
Definition dv10' := mvp_cv_d10 lk mvp_poly_inst Σ.
Fixpoint bargsA (pre : string) (ue : option LevelSet.t) (fd : option (list term)) (doms0 : list term) (X : term) (doms : list term)
  (l : term) (args : list ((sort × term) × term)) (i : nat) : list string :=
  match args with
  | [] => []
  | (sB, A, x) :: args =>
    match l with
    | tLambda _ _ sB' A' _ body =>
      (if mvp_beta_argb (mvp_beta_aok fd) (mvp_beta_xokw ue Σ doms0 X) doms sB sB' A A' x then [] else
        [pre ^ "|arg" ^ string_of_nat i ^ "|propB=" ^ b01 (Sort.is_propositional sB) ^ " propB'=" ^ b01 (Sort.is_propositional sB') ^ " AeqA'=" ^ b01 (A == A')
          ^ " aok=" ^ b01 (mvp_beta_aok fd A)
          ^ " x=" ^ (match x with tRel j => "Rel" ^ string_of_nat j ^ " dommatch=" ^ b01 (nth_error doms j == Some A) | _ => "nonvar" end)
          ^ " closedx=" ^ b01 (closedn 0 x)
          ^ " xokb=" ^ b01 (mvp_xokb ue Σ x A) ^ " isapp=" ^ b01 (mvp_is_app X)
          ^ " xoko52{" ^ xost mvp_wfu_r52 (mvp_copy_cv Σ) ue doms0 x A ^ "} xoko{" ^ xost mvp_wfu (mvp_xo_cvy Σ) ue doms0 x A
          ^ "} xoko9{" ^ xost mvp_wfu dv9' ue doms0 x A ^ "} xoko10{" ^ xost mvp_wfu dv10' ue doms0 x A ^ "} xokoP10{" ^ xostp mvp_wfu dv10' ue doms0 x A ^ "}"
          ^ " xokoS{" ^ xosts mvp_wfu (mvp_xo_cvy Σ) ue doms0 x A ^ "} xokoS10{" ^ xosts mvp_wfu dv10' ue doms0 x A ^ "} xoko_x=" ^ b01 (mvp_xoko_x Σ ue doms0 x A)
          ^ " ARG=" ^ string_of_term x ^ " DOM=" ^ string_of_term A ^ " DOMS=" ^ String.concat " ;; " (map string_of_term doms0)]) ++
      bargsA pre ue fd doms0 X doms body args (S i)
    | _ => [pre ^ "|arg" ^ string_of_nat i ^ "|head_not_lambda"]
    end
  end.
Fixpoint bokA (pre : string) (ue : option LevelSet.t) (fd : option (list term)) (doms0 : list term) (X : term) (doms : list term) (t : term) : list string :=
  match t with
  | tProd _ _ _ B T => bokA pre ue fd doms0 X (B :: doms) T
  | tApp _ _ _ _ _ _ _ =>
    match mvp_lam_body #|mvp_args t| (mvp_head t) with
    | Some b => match mvp_strip_up b with
                | tInd _ _ _ => bargsA pre ue fd doms0 X doms (mvp_head t) (mvp_args t) 0
                | _ => [] end
    | None => [] end
  | _ => []
  end.
Fixpoint bfA (e : nat) (cn : string) (k : mvp_key) (ue : option LevelSet.t) (cd : list term) (fd : option (list term)) (q : nat) (T : context) : list string :=
  match T with
  | [] => []
  | dc :: T' =>
    let X := mvp_beta_spec k q dc.(decl_type) in
    (match mvp_beta tg X with
     | None => []
     | Some _ => let doms := mvp_beta_fdoms fd cd q in
        if mvp_beta_okb (mvp_beta_aok fd) (mvp_beta_xokw ue Σ doms X) doms X then [] else
        bokA ("BARG|" ^ string_of_nat e ^ "|" ^ cn ^ "|" ^ string_of_nat q) ue fd doms X doms X
     end) ++ bfA e cn k ue cd (option_map (cons (mvp_beta_fdom tg k q dc)) fd) (S q) T'
  end.
Definition barg (b : mvp_bshared) (e : nat) : list string :=
  match nth_error (bsh_T b) e with
  | Some (k, caps) => match mvp_container Σ k with
    | Some cmd => let ue := kue Σ tg md b k cmd in
      concat (map (fun bc => concat (map (fun c => bfA e c.(cstr_name) k ue (mvp_cap_doms caps) (Some []) 0 (List.rev c.(cstr_args))) bc.(ind_ctors))) cmd.(ind_bodies))
    | None => [] end
  | None => [] end.
End D25.
Definition bargu (P : PT) (e : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @barg (orcu u) ft ft2 d' tg md2 b e.
Definition inv11u (P : PT) (e : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @inv (orcu u) ft ft2 d' kn tg md2 (@mvp_copy_cvy10 (orcu u) _ d') (@mvp_copy_dv10 (orcu u) d') md' b e.
Definition invsum11u (P : PT) (e : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @invsum (orcu u) ft ft2 d' kn tg md2 (@mvp_copy_cvy10 (orcu u) _ d') (@mvp_copy_dv10 (orcu u) d') md' b e.
Definition inv14u (P : PT) (e : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @inv14 (orcu u) ft ft2 d' kn tg md2 (@mvp_copy_cvy10 (orcu u) _ d') (@mvp_copy_dv10 (orcu u) d') md' b e.
Definition invsum14u (P : PT) (e : nat) (u : sort -> sort -> bool) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @invsum14 (orcu u) ft ft2 d' kn tg md2 (@mvp_copy_cvy10 (orcu u) _ d') (@mvp_copy_dv10 (orcu u) d') md' b e.
(* r122: which block is the top block (TOPC mode) *)
Definition topi (_ : unit) : string :=
  "TOP " ^ string_of_kername kn ^ " bodies=" ^ string_of_nat #|md.(ind_bodies)| ^ " ctors=" ^ string_of_nat (list_sum (map (fun bc => #|bc.(ind_ctors)|) md.(ind_bodies)))
  ^ " npars=" ^ string_of_nat md.(ind_npars) ^ " nparams=" ^ string_of_nat #|md.(ind_params)| ^ " rest=" ^ string_of_nat #|rest| ^ " conts=" ^ string_of_nat #|cs|.
(* (b) the KK replaced step on the replaced container *)
Section KKC.
Context {orc : mvp_orc}.
Fixpoint findrepl (l : global_declarations) : option ((kername × mutual_inductive_body) × global_declarations) :=
  match l with
  | [] => None
  | (k, InductiveDecl m) :: l' => if mvp_k_replb cs k m then Some (k, m, l') else findrepl l'
  | _ :: l' => findrepl l'
  end.
Definition nlets (m : mutual_inductive_body) : nat :=
  list_sum (map (fun bc => list_sum (map (fun c => #|filter (fun d => isSome d.(decl_body)) c.(cstr_args)|) bc.(ind_ctors))) m.(ind_bodies)).
Definition kkc (z : bool) (i : nat) : string :=
  match findrepl rest with
  | Some (knc, mdc0, restc) =>
    let mk := mvp_mutualize_kk cs restc in let d'c := mk.1 in
    let mdc1 := mvp_kk_ren mk.2 knc mdc0 in
    match (if z then mvp_zeta_block knc mdc1 else Some mdc1) with
    | Some mdc =>
      let tgc := mvp_target_name d'c knc in
      "KKC z=" ^ b01 z ^ " " ^ string_of_kername knc ^ " check " ^ string_of_nat i ^ " " ^
      match i with
      | 0 => "info: bodies=" ^ string_of_nat #|mdc.(ind_bodies)| ^ " ctors=" ^ nls (map (fun bc => #|bc.(ind_ctors)|) mdc.(ind_bodies))
             ^ " npars=" ^ string_of_nat mdc.(ind_npars) ^ " nparams=" ^ string_of_nat #|mdc.(ind_params)| ^ " letfields=" ^ string_of_nat (nlets mdc)
             ^ " zeta_some=" ^ b01 (isSome (mvp_zeta_block knc mdc1)) ^ " nests_through_replaced=" ^ b01 (mvp_k_nestsb (map fst mk.2) knc mdc0)
             ^ " fresh=" ^ b01 (mvp_kk_freshb knc d'c)
      | 1 => "source_shapeb=" ^ b01 (mvp_source_shapeb mdc)
      | 2 => "source_okb=" ^ b01 (mvp_source_okb mdc)
      | 3 => "block_okb=" ^ b01 (mvp_block_okb mdc)
      | 4 => "params_assumptions=" ^ b01 (forallb is_assumption mdc.(ind_params))
      | 5 => "fields_okb=" ^ b01 (mvp_fields_okb d'c knc tgc mdc)
      | 6 => "copies_validb=" ^ b01 (mvp_copies_validb d'c knc tgc mdc)
      | 7 => "indexed_capb=" ^ b01 (mvp_indexed_capb d'c knc tgc mdc)
      | 8 => "s2_keys_okb=" ^ b01 (mvp_s2_keys_okb d'c knc tgc mdc)
      | 9 => "monomorphicb=" ^ b01 (mvp_monomorphicb mdc)
      | 10 => "order_capb=" ^ b01 (mvp_order_capb d'c knc tgc mdc)
      | 11 => "copy_sorts_okb=" ^ b01 (mvp_copy_sorts_okb d'c knc tgc mdc)
      | 12 => "copy_capb=" ^ b01 (mvp_copy_capb d'c knc tgc mdc)
      | 13 => "deps_capb=" ^ b01 (mvp_deps_gokb true d'c knc tgc mdc)
      | 14 => "tbl_fok=" ^ b01 (mvp_tbl_fok d'c tgc mdc knc)
      | _ => "?"
      end
    | None => "KKC zeta_block = None" end
  | None => "KKC no replaced container" end.
End KKC.
Definition kkcu (z : bool) (i : nat) (u : sort -> sort -> bool) : list string := [@kkc (orcu u) z i].
