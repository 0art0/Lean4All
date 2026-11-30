From MetaRocq.SetModel Require Import NestedMvpXOracle ModelNestedIndexedRealization NestedMvpBornBeta2 NestedMvpIContainer NestedMvpNonUniform.
From MetaRocq.PCUIC Require Import PCUICReflect.
From MetaRocq.SetModel Require Import NestedMvpArgSOpenD15.
Module P (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornDen.ModelNestedBornDen Z C.
Import L TauCorr BornCorrR BornTau BornDen.
Inductive sk := K (s : nat) (n : nat) (l : list sk).
Fixpoint skt (t : term) : sk := match t with
 | tRel n => K 0 n []
 | tInd i _ args => K 1 i.(inductive_ind) (map skt args)
 | tApp _ _ _ _ _ f a => K 2 0 [skt f; skt a]
 | tProd _ _ _ A B => K 3 0 [skt A; skt B]
 | tLambda _ _ _ A B b => K 4 0 [skt A; skt b]
 | tUp _ _ A => K 8 0 [skt A]
 | tSort _ => K 5 0 []
 | tConst _ _ => K 6 0 []
 | tVar _ => K 7 0 []
 | _ => K 9 0 [] end.
Definition kcode x : nat := match x with ik_rec _ _ => 0 | ik_fixed => 1 | _ => 2 end.
(* run 143: the terms of the fixed fields of keys 5 and 8 where the target field differs from the source spec *)
Definition dfind (d' : global_declarations) (I0 : inductive) : option mutual_inductive_body :=
  match List.find (fun p => p.1 == I0.(inductive_mind)) d' with Some (_, InductiveDecl m) => Some m | _ => None end.
Definition pinfo (d' : global_declarations) (xok : term -> term -> bool) (A A' : term) :=
  match mvp_strip_up A, mvp_strip_up A' with
  | tInd I0 u args, tInd J0 u' args' =>
    Some (I0 == J0, I0.(inductive_mind), u, u', map mvp_strip_up args == map mvp_strip_up args', map skt args,
      match dfind d' I0 with
      | Some m => Some (m.(ind_universes), m.(ind_npars), map (fun d => skt d.(decl_type)) m.(ind_params),
          map (fun b => (Sort.is_propositional b.(ind_sort), map (fun c => (forallb (fun d => closedu 0 d.(decl_type)) c.(cstr_args), forallb (closedu 0) c.(cstr_indices))) b.(ind_ctors))) m.(ind_bodies),
          map (fun kd => match kd.2.(decl_type) with tSort s => let a := mvp_strip_up (nth kd.1 args' (tRel 0)) in Some (subst_instance u' s, skt a, mvp_infer (lookup_global d') mvp_mono_inst [] a, xok a (tSort (subst_instance u' s))) | _ => None end) (combine (seq 0 #|m.(ind_params)|) (List.rev m.(ind_params))))
      | None => None end)
  | _, _ => None end.
Fixpoint abits (d' : global_declarations) (xok : term -> term -> bool) (doms : list term) (l : term) (args : list ((sort * term) * term)) {struct args} :=
  match args with
  | [] => []
  | (sB, A, x) :: args =>
    match l with
    | tLambda _ _ sB' A' _ body =>
       (if A == A' then [] else [(skt A, skt A', pinfo d' xok A A')]) ++ abits d' xok doms body args
    | _ => [] end end.
Definition nbits (d' : global_declarations) (xk : list term -> term -> term -> term -> bool) (D : list term) (t t' : term) :=
  abits d' (xk D t) D (mvp_head t) (mvp_args t).
Fixpoint fls xk capTs (d' : global_declarations) tg ftx ft2x key kc (cmd mt : mutual_inductive_body) m (fd : list term) (q : nat) (Tc Tt : context) {struct Tc} :=
  match Tc, Tt with
  | c :: Tc, t :: Tt =>
     let c1 := classify_ifield kc xpredT (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) q c.(decl_type) in
     let c2 := classify_ifield tg xpredT (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + m) t.(decl_type) in
     let ts := tau_spec key.1.2 key.2 q c.(decl_type) in
     let r := mvp_born_red_b2 (orc := orc_c) (ft := ftx) (ft2 := ft2x) d' tg true key q c.(decl_type) in
     (if (kcode c1 =? 1) && negb (ts == t.(decl_type)) then [(q, nbits d' xk (fd ++ List.rev capTs) ts r)] else []) ++
     fls xk capTs d' tg ftx ft2x key kc cmd mt m (mvp_fdom tg kc c.(decl_type) ts :: fd) (S q) Tc Tt
  | _, _ => [] end.
Definition ck (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body) :=
  match mvp_kkbx_pre d' kn md' with
  | Some md2 =>
    let tg := mvp_target_name d' kn in
    let b := mvp_kkbx_bshare (orc := orc_c) true ftf0 (ft2f0 (orc := orc_c)) d' kn md2 in
    let T := bsh_T b in let mt := bsh_mt b in
    let ftx := ftf0 d' kn tg md2 in
    let ft2x := ft2f0 (orc := orc_c) d' kn tg md2 in
    match mvp_bkeys T with
    | [] => None
    | dk :: _ =>
      Some (
       tg, #|md2.(ind_params)|, #|md2.(ind_bodies)|, map (fun i => match born_kopt T i with
        | Some kk =>
          let key := born_key_of T dk kk in
          let cmd := born_kcmd d' md2 T dk kk in let capTs := born_kcapTs T dk kk in
          (i, key.1.1, #|capTs|, born_kcopies d' md2 T dk kk, map (fun bc => map (fun p => fls (mvp_beta_xokw (orc := orc_c) (Some (Lff0 d' kn md' md2 T)) d') capTs d' tg ftx ft2x key key.1.1 cmd mt #|capTs| [] 0
                 (List.rev p.1.(cstr_args)) (skipn #|capTs| (List.rev p.2.(cstr_args))))
                 (combine bc.1.(ind_ctors) bc.2.(ind_ctors)))
            (flat_map (fun bb => match nth_error (born_kcopies d' md2 T dk kk) bb with Some j => match nth_error cmd.(ind_bodies) bb, nth_error mt.(ind_bodies) j with Some x, Some y => [(x, y)] | _, _ => [] end | None => [] end) (seq 0 #|born_kcopies d' md2 T dk kk|)))
        | None => (i, dk.1.1, 0, [], []) end) [6;8;9])
    end
  | None => None
  end.
Time Eval vm_compute in (let r := mkb0 rest0 in ck r.1 kn (mvp_kk_ren r.2 kn md)).
End P.
