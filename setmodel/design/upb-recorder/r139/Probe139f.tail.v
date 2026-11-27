From MetaRocq.SetModel Require Import NestedMvpBornRank.
(* run 139 (D138-1): rank/link check with the self-link rule, on typing's top. *)
Fixpoint fidx (k' : mvp_key) (l : list mvp_key) (n : nat) : option nat :=
  match l with [] => None | k :: l => if k == k' then Some n else fidx k' l (S n) end.
Definition rk_of (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body) :=
  match mvp_kkbx_pre d' kn md' with
  | Some md2 =>
    let tg := mvp_target_name d' kn in
    let b := mvp_kkbx_bshare (orc := orc_c) true ftf0 (ft2f0 (orc := orc_c)) d' kn md2 in
    let T := bsh_T b in let mt := bsh_mt b in let no := #|md2.(ind_bodies)| in
    let R := mvp_brank d' tg no mt T in
    let bad := concat (map (fun k => map (fun j => (fidx k (mvp_bkeys T) 0, j))
       (filter (fun j => if j <? no then false else
          match mvp_bkey_at d' no T j with
          | Some k' => if k' == k then false else negb (mvp_brk R k' <? mvp_brk R k)
          | None => true end) (mvp_blinks d' tg no mt T k))) (mvp_bkeys T)) in
    let self := concat (map (fun k => map (fun j => (fidx k (mvp_bkeys T) 0, j))
       (filter (fun j => match mvp_bkey_at d' no T j with
          | Some k' => k' == k | None => false end) (mvp_blinks d' tg no mt T k))) (mvp_bkeys T)) in
    Some (#|mvp_bkeys T|, #|mt.(ind_bodies)|, mvp_brank_max R, mvp_brank_okb d' tg no mt T R,
          #|concat (map (mvp_blinks d' tg no mt T) (mvp_bkeys T))|, bad, self)
  | None => None
  end.
Time Eval vm_compute in (let r := mkb0 el_rest_b in let d' := r.1 in rk_of d' el_kn (mvp_kk_ren r.2 el_kn md_t)).
