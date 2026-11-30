(* r117: components of the beta arm of keyb, per key / constructor / field. *)
From MetaRocq.SetModel Require Import NestedMvpXOracle.
Section Kf.
Context {orc : mvp_orc} {ft : mvp_ftab} {ft2 : mvp_ftab2}.
Context (Σ : global_declarations) (kn tg : kername) (md : mutual_inductive_body).
(* field [q] of the telescope [T] with the accumulated domains *)
Fixpoint kf_at (k : mvp_key) (fd : option (list term)) (q n : nat) (T : context) : option (option (list term) * nat * context_decl) :=
  match T with
  | [] => None
  | dc :: T => match n with 0 => Some (fd, q, dc)
    | S n => kf_at k (option_map (cons (mvp_beta_fdom tg k q dc)) fd) (S q) n T end
  end.
Definition kf_fields (b : mvp_bshared) (i : nat) : list nat :=
  match nth_error (mvp_bkeys b.(bsh_T)) i with
  | Some k => match mvp_container Σ k with
    | Some cmd => concat (map (fun bc => map (fun c => #|c.(cstr_args)|) bc.(ind_ctors)) cmd.(ind_bodies))
    | None => [] end
  | None => [] end.
Definition keyf (b : mvp_bshared) (i j n c : nat) : nat :=
  match nth_error (mvp_bkeys b.(bsh_T)) i with
  | Some k => match mvp_container Σ k with
    | Some cmd => let caps := mvp_bcaps b.(bsh_T) k in
      let ue := Some (mvp_levels md cmd) in
      let m := #|caps| in let cd := mvp_cap_doms caps in
      match c with
      | 11 => if mvp_beta_idx_okb_y Σ tg true (Some []) k cmd then 1 else 0
      | _ =>
      match nth_error (concat (map (fun bc => bc.(ind_ctors)) cmd.(ind_bodies))) j with
      | Some cb =>
        match kf_at k (Some []) 0 n (List.rev cb.(cstr_args)) with
        | Some (fd, q, dc) =>
          let X := mvp_beta_spec k q dc.(decl_type) in
          let s := subst_instance k.1.2 dc.(decl_sort) in
          let doms := mvp_beta_fdoms fd cd q in
          match mvp_beta tg X with
          | None => 7
          | Some t' =>
            let r (x : bool) := if x then 1 else 0 in
            match c with
            | 0 => 1
            | 1 => r (mvp_beta_single tg fd X)
            | 2 => r (mvp_beta_okb (mvp_beta_aok fd) (mvp_xokb ue Σ) doms X)
            | 3 => r (mvp_beta_okb (mvp_beta_aok fd) (fun x A => if mvp_xokb ue Σ x A then true else if mvp_is_app X then mvp_xoko_g Σ mvp_wfu_r52 (mvp_copy_cv Σ) ue doms x A else false) doms X)
            | 4 => r (mvp_beta_okb (mvp_beta_aok fd) (mvp_beta_xokw ue Σ doms X) doms X)
            | 5 => r (mvp_beta_redb ue Σ tg md (m + q) t' s)
            | 6 => r (mvp_beta_alt_r9 ue Σ tg md caps k cmd q X s)
            | 7 => r (mvp_beta_copyb ue Σ tg md kn caps q X s)
            | 8 => r (mvp_beta_ccopyb ue Σ tg md kn caps q X s)
            | 9 => r (mvp_beta_lccopyb ue Σ tg md kn caps q X s)
            | 10 => r (mvp_beta_lcupb ue Σ tg md kn caps q X s)
            | 12 => r (mvp_beta_fieldb_w ue Σ tg md (mvp_beta_alt ue Σ tg md kn caps k cmd) fd m cd k q dc)
            | 13 => r (isSome (mvp_beta_src tg X))
            | _ => 9 end
          end
        | None => 8 end
      | None => 8 end
      end
    | None => 8 end
  | None => 8 end.
End Kf.
Definition kffu (P : PT) (i : nat) : list nat :=
  let '(d', tg, md2, ft, ft2, b, md') := P in @kf_fields d' b i.
Definition keyfu (P : PT) (i j n c : nat) (u : sort -> sort -> bool) : nat :=
  let '(d', tg, md2, ft, ft2, b, md') := P in keyf (orc := orcu u) (ft := ft) d' kn tg md2 b i j n c.
