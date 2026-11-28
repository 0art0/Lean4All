From MetaRocq.SetModel Require Import NestedMvpXOracle ModelNestedIndexedRealization NestedMvpBornBeta2 NestedMvpIContainer NestedMvpNonUniform.
From MetaRocq.SetModel Require Import ModelNestedBetaInst ModelGenericBlockRealization.
From MetaRocq.PCUIC Require Import PCUICReflect.
From MetaRocq.SetModel Require Import SetTheory NestedMvpBornRank ModelNestedBornDen.
Module P (Import Z : IZFU) (Import C : ChoiceOp Z).
Include ModelNestedBornDen.ModelNestedBornDen Z C.
(* lam doms: pair arg with (sB', A') of lambda *)
Fixpoint argbits (ak : (sort × term) × term -> sort -> term -> bool) (l : term) (args : list ((sort × term) × term)) {struct args} : list (bool * bool) :=
  match args with
  | [] => []
  | a :: args => match l with
    | tLambda _ _ sB' A' _ body => (ak a sB' A', a.1.2 == A') :: argbits ak body args
    | _ => [(false,false)] end end.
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
 | tConst _ _ => K 10 0 []
 | _ => K 9 0 [] end.
Definition kcode x : nat := match x with ik_rec _ _ => 0 | ik_fixed => 1 | _ => 2 end.
Definition bcode (d' : global_declarations) tg d cty (t : term) : list nat :=
 match t with
 | tInd ind u args =>
  if ind.(inductive_mind) == tg then [0] else
  match mvp_bcontainer d' ind with None => [1] | Some (c, b) =>
   let n := ind_npars c in let nr := ind_npars_rec c in let ps := firstn n args in let pars := List.rev (ind_params c) in
   [2; n; nr; #|args|;
    (if forallb (fun a => negb (mvp_bix_mvb tg d a)) ps then 1 else 0);
    (if forallb (fun ja : nat * term => negb (mvp_bixn_mvb_b tg cty pars nr d ja.1 ja.2)) (combine (seq 0 #|ps|) ps) then 1 else 0);
    (if mvp_icontainer_nu c then 1 else 0); (if #|args| =? n + #|ind_indices b| then 1 else 0);
    (if existsb (fun a => negb (no_ind_occ tg a)) ps then 1 else 0);
    (if forallb (no_ind_occ tg) (skipn n args) then 1 else 0);
    (match mvp_bix_key d' tg d cty t with Some _ => 1 | None => 0 end);
    (match mvp_born_key d' tg d cty t with Some (_, _, cs0, _) => 10 + #|cs0| | None => 0 end)]
  end
 | _ => [9] end.
Fixpoint cns (t : term) : list kername := match t with
 | tConst k _ => [k]
 | tApp _ _ _ _ _ f a => cns f ++ cns a
 | tInd _ _ args => flat_map cns args
 | tUp _ _ A => cns A
 | tLambda _ _ _ A _ b => cns A ++ cns b
 | tProd _ _ _ A B => cns A ++ cns B
 | _ => [] end.
Fixpoint fls (T : mvp_btab) (ra : mvp_key -> list term -> nat -> term -> bool) (rdf : mvp_key -> nat -> term -> term) (ue : option LevelSet.t) (d' : global_declarations) tg (key : mvp_key) (kc : kername) (cmd mt : mutual_inductive_body) m (fd : list term) (q : nat) (Tc Tt : context) {struct Tc} :=
  match Tc, Tt with
  | c :: Tc, t :: Tt =>
     let c1 := classify_ifield kc xpredT (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) q c.(decl_type) in
     let c2 := classify_ifield tg xpredT (abstract_instance mt.(ind_universes)) mt.(ind_npars) (q + m) t.(decl_type) in
     let ts := tau_spec key.1.2 key.2 q c.(decl_type) in
     let r : term := rdf key q c.(decl_type) in
     let D := fd ++ List.rev (map nb_type (mvp_bcaps T key)) in
     let xk := born_xos (orc := orc_c) true ue d' in
     let st := match mvp_lam_body #|mvp_args ts| (mvp_head ts) with
       | Some b => let inner := mvp_strip_up (subst (mvp_args_subst (mvp_args ts)) 0 b) in
          [Some (beta_argsg (beta_argc (mvp_wfu 0) (xk D ts) D) (mvp_head ts) (mvp_args ts));
           Some (mvp_is_app inner);
           option_map (fun b2 => match mvp_strip_up b2 with tInd _ _ _ => true | _ => false end) (mvp_lam_body #|mvp_args inner| (mvp_head inner));
           Some (beta_argsg (beta_argc (mvp_wfu 0) (xk D inner) D) (mvp_head inner) (mvp_args inner));
           Some (match mvp_beta tg inner with Some t2 => t2 == t.(decl_type) | None => false end);
           Some (mvp_betahd2c xk D ts t.(decl_type))]

       | None => [None] end in
     (if kcode c2 =? 0 then
       [(q, (ra key fd q c.(decl_type) : bool), st, (match mvp_lam_body #|mvp_args ts| (mvp_head ts) with Some b => let inner := mvp_strip_up (subst (mvp_args_subst (mvp_args ts)) 0 b) in (argbits (beta_argc (mvp_wfu 0) (xk D ts) D) (mvp_head ts) (mvp_args ts), argbits (beta_argc (mvp_wfu 0) (xk D inner) D) (mvp_head inner) (mvp_args inner)) | None => ([],[]) end), skt t.(decl_type), option_map skt (match mvp_lam_body #|mvp_args ts| (mvp_head ts) with Some b => mvp_beta tg (mvp_strip_up (subst (mvp_args_subst (mvp_args ts)) 0 b)) | None => None end))] else []) ++
     fls T ra rdf ue d' tg key kc cmd mt m (mvp_fdom tg kc c.(decl_type) ts :: fd) (S q) Tc Tt
  | _, _ => [] end.
Definition ck (d' : global_declarations) (kn : kername) (md' : mutual_inductive_body) :=
  match mvp_kkbx_pre d' kn md' with
  | Some md2 =>
    let tg := mvp_target_name d' kn in
    let b := mvp_kkbx_bshare (orc := orc_c) true ftf0 (ft2f0 (orc := orc_c)) d' kn md2 in
    let T := bsh_T b in let mt := bsh_mt b in
    let ue := Some (Lff0 d' kn md' md2 T) in
    let ftx := ftf0 d' kn tg md2 in
    let ft2x := ft2f0 (orc := orc_c) d' kn tg md2 in
    let rdf := fun k q tc => mvp_born_red_b2 (orc := orc_c) (ft := ftx) (ft2 := ft2x) d' tg true k q tc in
    let xo := fun _ : mvp_key => born_xos (orc := orc_c) true ue d' in
    let nk := fun (_ : mvp_key) (D : list term) (t t' : term) => mvp_nokdb (ft := ftx) d' tg md2 D t t' in
    let ra := born_rdalt tg T xo nk rdf in
    match mvp_bkeys T with
    | [] => None
    | dk :: _ =>
      Some (map (fun i => match born_kopt T i with
        | Some kk =>
          let key := born_key_of T dk kk in
          let cmd := born_kcmd d' md2 T dk kk in let capTs := born_kcapTs T dk kk in
          (i, map (fun bc => map (fun p => fls T ra rdf ue d' tg key key.1.1 cmd mt #|capTs| [] 0
                 (List.rev p.1.(cstr_args)) (skipn #|capTs| (List.rev p.2.(cstr_args))))
                 (combine bc.1.(ind_ctors) bc.2.(ind_ctors)))
            (flat_map (fun bb => match nth_error (born_kcopies d' md2 T dk kk) bb with Some j => match nth_error cmd.(ind_bodies) bb, nth_error mt.(ind_bodies) j with Some x, Some y => [(x, y)] | _, _ => [] end | None => [] end) (seq 0 #|born_kcopies d' md2 T dk kk|)))
        | None => (i, []) end) [9])
    end
  | None => None
  end.
Time Eval vm_compute in (let r := mkb0 rest0 in ck r.1 kn (mvp_kk_ren r.2 kn md)).
End P.
