(* r122 (T4): the checks that the τ step needs on the born target block
   (local copies of tau_block_okb of ModelNestedTauCorr.v, which lives in a functor) *)
From MetaRocq.SetModel Require Import ModelNestedIndexedRealization ModelNestedTau ModelNestedNewInd.
Section D28.
Fixpoint wfm28 (P : kername -> bool) (k : nat) (t : term) : bool :=
  match t with
  | tRel n => n <? k
  | tSort _ => true
  | tProd _ _ _ A B => wfm28 P k A && wfm28 P (S k) B
  | tLambda _ _ _ A B t => wfm28 P k A && wfm28 P (S k) B && wfm28 P (S k) t
  | tLetIn _ _ b B t T => wfm28 P k b && wfm28 P k B && wfm28 P (S k) t && wfm28 P (S k) T
  | tApp _ _ _ A B u w => wfm28 P k A && wfm28 P (S k) B && wfm28 P k u && wfm28 P k w
  | tConst c _ => P c
  | tInd ind _ args => P ind.(inductive_mind) && forallb (wfm28 P k) args
  | tConstruct ind _ _ args => P ind.(inductive_mind) && forallb (wfm28 P k) args
  | tCase ci p c brs =>
    P ci.(ci_ind).(inductive_mind) && forallb (wfm28 P k) p.(pparams) && wfm28 P k c &&
    forallb (fun br => wfm28 P (#|br.(bcontext)| + k) br.(bbody)) brs
  | tProj p _ _ _ c => P p.(proj_ind).(inductive_mind) && wfm28 P k c
  | tFix mfix _ =>
    forallb (fun d => wfm28 P k d.(dtype) && wfm28 P (#|mfix| + k) d.(dbody)) mfix
  | tUp _ _ A => wfm28 P k A
  | tUpA T _ f => wfm28 P k T && wfm28 P k f
  | _ => false
  end.
Context (tg : kername) (mt : mutual_inductive_body).
Let uv := abstract_instance mt.(ind_universes).
Let n := mt.(ind_npars).
Definition free28 (k : nat) (t : term) : bool := wfm28 (fun c => negb (c == tg)) k t.
Definition noR28 (R : list nat) (t : term) : bool := forallb (fun i => noccur_between i 1 t) R.
Definition bump28 (rec : bool) (R : list nat) : list nat := (if rec then [0] else []) ++ map S R.
Definition recb28 q t : bool :=
 match classify_ifield tg xpredT uv n q t with ik_fixed => false | _ => true end.
(* code of the failure of a field: 0 ok, 1 depends on an earlier recursive field, 2 index of a recursive field not free,
   3 function field into the block, 4 fixed field not free / not in the wfm fragment *)
Definition fcode28 q R t : nat :=
 if negb (noR28 R t) then 1 else
 match classify_ifield tg xpredT uv n q t with
 | ik_rec _ it => if forallb (free28 (q + n)) it then 0 else 2
 | ik_pi _ _ _ _ _ _ => 3
 | ik_fixed => if free28 (q + n) t then 0 else 4
 end.
Fixpoint fields28 q R (T : context) (idx : list term) : list (nat * nat) :=
 match T with
 | [] => if forallb (fun t => noR28 R t && free28 (q + n) t) idx then [] else [(q, 9)]
 | d :: T => (let c := fcode28 q R d.(decl_type) in if c == 0 then [] else [(q, c)]) ++
     fields28 (S q) (bump28 (recb28 q d.(decl_type)) R) T idx
 end.
Definition tbk28 : list string :=
 let rows := concat (mapi (fun i body => concat (mapi (fun j cd =>
     map (fun qc => "TBK body=" ^ string_of_nat i ^ " ctor=" ^ string_of_nat j ^ " field=" ^ string_of_nat qc.1 ^ " code=" ^ string_of_nat qc.2)
       (fields28 0 [] (List.rev cd.(cstr_args)) cd.(cstr_indices))) body.(ind_ctors))) mt.(ind_bodies)) in
 ("TBK nopi=" ^ string_of_nat (if tau_nopib tg mt xpredT then 1 else 0)
   ^ " fields_bad=" ^ string_of_nat #|rows|
   ^ " closedu_mt=" ^ string_of_nat (if closedu_mindb mt then 1 else 0)
   ^ " bodies=" ^ string_of_nat #|mt.(ind_bodies)| ^ " npars=" ^ string_of_nat n) :: firstn 60 rows.
(* r122 (T4): the graph of born links between the keys of the table: an edge i -> i' when a field of a copy of key i
   is a reference to a copy of key i' (i' <> i); acyclic iff the longest-path rank is stable after #keys rounds *)
Fixpoint kof28 (ksz : list nat) (i j : nat) : option nat :=
  match ksz with
  | [] => None
  | s :: l => if j <? s then Some i else kof28 l (S i) (j - s)
  end.
Fixpoint fheads28 q (T : context) : list nat :=
  match T with
  | [] => []
  | d :: T => match classify_ifield tg xpredT uv n q d.(decl_type) with ik_rec j _ => [j] | ik_pi _ _ _ _ j _ => [j] | ik_fixed => [] end
              ++ fheads28 (S q) T
  end.
Definition edges28 (no : nat) (ksz : list nat) : list (nat * nat) :=
  concat (mapi (fun J body =>
    match (if J <? no then None else kof28 ksz 0 (J - no)) with
    | None => []
    | Some i => concat (map (fun cd => concat (map (fun j =>
         if j <? no then [] else match kof28 ksz 0 (j - no) with Some i' => if i' == i then [] else [(i, i')] | None => [(i, 100000)] end)
         (fheads28 0 (List.rev cd.(cstr_args))))) body.(ind_ctors))
    end) mt.(ind_bodies)).
Definition rkstep28 (E : list (nat * nat)) (rk : list nat) : list nat :=
  mapi (fun i _ => fold_left (fun m e => if e.1 == i then Nat.max m (S (nth e.2 rk 0)) else m) E 0) rk.
Fixpoint rkiter28 (E : list (nat * nat)) (fuel : nat) (rk : list nat) : list nat :=
  match fuel with 0 => rk | S f => rkiter28 E f (rkstep28 E rk) end.
Fixpoint dedup28 (l : list nat) : list nat :=
  match l with [] => [] | x :: l => if existsb (fun y => y == x) l then dedup28 l else x :: dedup28 l end.
Definition kgr28 (no : nat) (ksz : list nat) (names : list string) : list string :=
  let E := edges28 no ksz in
  let nk := #|ksz| in
  let r1 := rkiter28 E nk (map (fun _ => 0) ksz) in
  let r2 := rkstep28 E r1 in
  ["KGR keys=" ^ string_of_nat nk ^ " copies=" ^ string_of_nat (list_sum ksz) ^ " edges=" ^ string_of_nat #|E|
    ^ " bad_edges=" ^ string_of_nat #|filter (fun e => e.2 == 100000) E|
    ^ " acyclic=" ^ string_of_nat (if forallb (fun p => p.1 == p.2) (combine r1 r2) then 1 else 0)
    ^ " maxrank=" ^ string_of_nat (fold_left Nat.max r1 0)
    ^ " keys_with_edges=" ^ string_of_nat #|filter (fun r => negb (r == 0)) r1|;
   "KGR ranks " ^ String.concat " " (map string_of_nat r1)]
  ++ mapi (fun i nm => "KGE " ^ string_of_nat i ^ " bodies=" ^ string_of_nat (nth i ksz 0) ^ " rank=" ^ string_of_nat (nth i r1 0)
       ^ " -> [" ^ String.concat "," (map string_of_nat (dedup28 (map snd (filter (fun e => e.1 == i) E)))) ^ "] " ^ nm) names.
End D28.
Definition tbku (P : PT) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in
  ("TBK closedu_md=" ^ string_of_nat (if closedu_mindb md2 then 1 else 0) ^ " no_projs_md=" ^ string_of_nat (if no_projsb md2 then 1 else 0))
  :: tbk28 tg b.(bsh_mt) ++
  kgr28 tg b.(bsh_mt) #|md2.(ind_bodies)|
    (map (fun k => match mvp_container d' k with Some cmd => #|cmd.(ind_bodies)| | None => 0 end) (mvp_bkeys b.(bsh_T)))
    (map (fun k : mvp_key => string_of_kername k.1.1 ^ " nargs=" ^ string_of_nat #|k.2| ^ " ARGS " ^
       String.concat " ;; " (map (fun t => String.substring 0 160 (string_of_term t)) k.2)) (mvp_bkeys b.(bsh_T))).

(* r122 (T3): which fields of the ORIGINAL bodies fail the validity check
   [mvp_origs_validb_bsh]; and the block-level facts the born step theorem asks of the top block *)
Definition b28 (b : bool) : string := if b then "1" else "0".
Fixpoint ovf28 (src tg : kername) (mt : mutual_inductive_body) (no : nat) (n q : nat) (v : nested_constructor_view) : list string :=
  match v with
  | ncv_result args => if forallb (nested_retainedb src tg n) args then [] else ["result"]
  | ncv_argument _ _ _ field rest =>
     (if nested_field_validb src tg mt no n field then [] else
        [string_of_nat q ^ ":" ^
          match field with
          | nfv_constant t => "const(closed=" ^ b28 (closedn n t) ^ ",nosrc=" ^ b28 (no_ind_occ src t) ^ ",notg=" ^ b28 (no_ind_occ tg t) ^ ")"
          | nfv_recursive i args => "rec(i=" ^ string_of_nat i ^ ",nargs=" ^ string_of_nat #|args| ^ ",retained=" ^ b28 (forallb (nested_retainedb src tg n) args) ^ ")"
          | nfv_container _ _ _ _ _ _ => "cont"
          | nfv_product _ _ _ _ _ => "prod"
          end])
     ++ ovf28 src tg mt no (S n) (S q) rest
  end.
Definition ovku (P : PT) : list string :=
  let '(d', tg, md2, ft, ft2, b, md') := P in
  let no := #|b.(bsh_sh).(msh_origs)| in
  ("OVK top npars=" ^ string_of_nat md2.(ind_npars) ^ " npars_rec=" ^ string_of_nat md2.(ind_npars_rec) ^ " nparams=" ^ string_of_nat #|md2.(ind_params)|
     ^ " block_okb=" ^ b28 (mvp_block_okb md2) ^ " source_okb=" ^ b28 (mvp_source_okb md2)
     ^ " params_assum=" ^ b28 (forallb is_assumption md2.(ind_params))
     ^ " origs_valid=" ^ b28 (mvp_origs_validb_bsh kn tg md2 b) ^ " origs=" ^ string_of_nat no)
  :: flat_map (fun bv : nested_body_view =>
       flat_map (fun c : ident * nested_constructor_view =>
         match ovf28 kn tg b.(bsh_mt) no (mvp_npars md2) 0 c.2 with
         | [] => []
         | l => ["OVK ctor=" ^ c.1 ^ " bad=" ^ String.concat " " l]
         end) bv.(nbv_constructors)) b.(bsh_sh).(msh_origs).
