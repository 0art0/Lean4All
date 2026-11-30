(* run 117: the cap with a parametric index oracle (d8), its first failing sub-check, and the sub-checks of keyb per key. *)
From MetaRocq.SetModel Require Import NestedMvpBornGx NestedMvpBornGxS.
Section Gx.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
Definition capfx (md0 : mutual_inductive_body) (b : mvp_bshared) : list nat :=
  let L := mvp_tab_levels_e Σ md0 md (bsh_T b) in
  fk (fun e : mvp_key * list nested_binder => match mvp_container Σ e.1 with
    | Some cmd => mvp_container_capb_gx_l true Σ tg md (acb15 Σ kn tg md) (mvp_copy_dv8 Σ) L b.(bsh_T) e.1 cmd b.(bsh_mt) e.2
    | None => true end) (idx b.(bsh_T)).
Definition cfx (ue : option LevelSet.t) T k cmd mt caps : nat :=
  if negb (closedu_instance 0 k.1.2) then 1 else
  if negb (mvp_args_capb_n15 ue Σ kn tg md mt caps k cmd) then 2 else
  if negb (mvp_rec_ctors_okb_n3 true Σ tg md T k caps cmd) then 3 else
  if negb (mvp_ctors_allb cmd (mvp_rec_sorts_okb k.1.1 cmd 0)) then 4 else
  if negb (mvp_lead_yb mvp_yx Σ k.1.1 cmd) then 5 else
  if negb (mvp_copy_indices_xb Σ (mvp_copy_dv8 Σ) ue k cmd) then 6 else
  if mvp_container_capb_atl_gx true Σ tg md (acb15 Σ kn tg md) (mvp_copy_dv8 Σ) T ue k cmd mt caps then 0 else 7.
Definition cffx (md0 : mutual_inductive_body) (b : mvp_bshared) : list (nat * (nat * nat)) :=
  let T := bsh_T b in let Le := mvp_tab_levels_e Σ md0 md T in
  flat_map (fun e : nat * (mvp_key * list nested_binder) => match mvp_container Σ e.2.1 with
    | Some cmd => let a := cfx None T e.2.1 cmd b.(bsh_mt) e.2.2 in let c := cfx (Some Le) T e.2.1 cmd b.(bsh_mt) e.2.2 in
        if (a =? 0) || (c =? 0) then [] else [(e.1, (a, c))]
    | None => [] end) (idx T).
Definition keyt (b : mvp_bshared) (i c : nat) : bool :=
  match nth_error (mvp_bkeys b.(bsh_T)) i with
  | Some k => match mvp_container Σ k with
    | Some cmd => let caps := mvp_bcaps b.(bsh_T) k in
      match c with
      | 0 => mvp_container_capb_atl_n3 true Σ tg md b.(bsh_T) None k cmd b.(bsh_mt) caps
      | 1 => mvp_icontainer_nu cmd
      | 2 => cmd.(ind_npars) =? #|k.2|
      | 3 => mvp_copy_orderb Σ k.1.1 cmd
      | 4 => mvp_s2_key_okb Σ tg mvp_ssw k cmd
      | 5 => mvp_beta_key_okb_wyl None Σ tg md true (mvp_beta_alt None Σ tg md kn caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd
      | 6 => let ue := Some (mvp_levels md cmd) in
             mvp_beta_key_okb_wyl ue Σ tg md true (mvp_beta_alt ue Σ tg md kn caps k cmd) (Some []) #|caps| (mvp_cap_doms caps) k cmd
      | _ => true end
    | None => true end
  | None => true end.
End Gx.
Definition capfxu (P : PT) (u : sort -> sort -> bool) : list nat :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @capfx (orcu u) ft ft2 d' kn tg md2 md' b.
Definition cffxu (P : PT) (u : sort -> sort -> bool) :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @cffx (orcu u) ft ft2 d' kn tg md2 md' b.
Definition keytu (P : PT) (i c : nat) (u : sort -> sort -> bool) : bool :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @keyt (orcu u) ft ft2 d' kn tg md2 b i c.
