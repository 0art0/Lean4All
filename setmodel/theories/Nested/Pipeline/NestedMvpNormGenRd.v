(** * Run 172: UNTRUSTED copy-table passes of the run 167 native prototype

    The run 167 native passes over the [typing] top block (handoff run 167,
    item 1), written in Rocq:
    - [mvp_ngen2x] (UPB): the run 92 β walk [mvp_ngen2], where a β-redex
      refused by [mvp_nbeta2] because the λ domain is [up (tInd ..)] gets an
      [nc_upind] repair of the λ domain ([nc2_ldom]) or of the domain of
      its codomain annotation ([nc2_lcod (nc2_pdom ..)]), over all masks;
    - [mvp_ngen2rd_ents]: the run 161 C2b entries over the born table
      [mvp_btab_bixk_n3_ix] (whose init keys are those of [mvp_btabu]),
      with the progress test (RDF), the zeta walk followed by one more
      walk (ZW), the redup-tolerant rounds of env-constant δ, β and zeta
      walks (RDU, at most [nr] rounds) on β-redex fields and, with RDC, on
      constant-headed or arity-lift-headed fields mentioning the target,
      and the plain entry of up-headed fields (UPE);
    - [mvp_ft2_rd]: [nb] rounds (BTU) over the keys of [mvp_btabu] at the
      current entries; an entry for an existing field whose replay differs
      replaces the old one (BTR).
    Nothing here is trusted: every entry is a [mvp_nc2] certificate replayed
    by the certified [mvp_nred2], and every theorem over a copy table is
    generic in it.  The table is not used by any gate arm yet. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import NestedMutualDeclarations NestedMvpCompile NestedMvpInfer NestedMvpIContainer
  NestedMvpNorm NestedMvpNormGen NestedMvpShare NestedMvpBorn NestedMvpBornIxK NestedMvpBornChecks NestedMvpNorm2
  NestedMvpBornBeta2 NestedMvpNormGen2 NestedMvpBornNu NestedMvpNormGenRu NestedMvpBetaChain NestedMvpShareIx.
Import MetaRocq.SetModel.Nested.Pipeline.NestedMvpShareIx.NestedMvpBornNuU.
Set Default Goal Selector "!".

(** Under products, the field is a spine headed by a constant. *)
Fixpoint mvp_hdc (t : term) : bool :=
  match t with
  | tProd _ _ _ _ B => mvp_hdc B
  | tApp _ _ _ _ _ _ _ => match head t with tConst _ _ => true | _ => false end
  | _ => false
  end.

(** Under products and lifts, the field is headed by an arity lift. *)
Fixpoint mvp_toupu (t : term) : bool :=
  match t with
  | tProd _ _ _ _ B => mvp_toupu B
  | tUp _ _ A => mvp_toupu A
  | _ => mvp_upahd t
  end.

(** All masks of length [n] (all-true first). *)
Fixpoint mvp_masks (n : nat) : list (list bool) :=
  match n with
  | 0 => [[]]
  | S n => let r := mvp_masks n in map (cons true) r ++ map (cons false) r
  end.

Section GenX.
Context (lk : kername -> option global_decl) {nfl : mvp_nfl} {orc : mvp_orc}.

Definition mvp_nbeta2_after (c : mvp_nc2) (t : term) : bool :=
  match mvp_nred2 lk c t with Some t2 => match mvp_nbeta2 t2 with Some _ => true | None => false end | None => false end.

(** The [nc_upind] repairs of the λ domain of the redex reached by [c0]. *)
Fixpoint mvp_upb_try (c0 : mvp_nc2) (t : term) (ms : list (list bool)) : mvp_nc2 :=
  match ms with
  | [] => c0
  | mi :: ms =>
    let up := nc2_old (nc_upind mi) in
    let c' := mvp_n2seq c0 (nc2_fun (nc2_ldom up)) in
    let c'' := mvp_n2seq c' (nc2_fun (nc2_lcod (nc2_pdom up))) in
    if mvp_nbeta2_after c' t then mvp_n2seq c' nc2_beta2
    else if mvp_nbeta2_after c'' t then mvp_n2seq c'' nc2_beta2
    else mvp_upb_try c0 t ms
  end.

Fixpoint mvp_ngen2x (t : term) : mvp_nc2 :=
  match t with
  | tApp _ _ _ _ _ f a =>
    let c0 := mvp_n2ok lk (mvp_n2seq (mvp_n2wrap nc2_fun (mvp_ngen2x f)) (mvp_n2wrap nc2_arg (mvp_ngen2x a))) t in
    match mvp_nred2 lk c0 t with
    | Some t1 =>
      match mvp_nbeta2 t1 with
      | Some _ => mvp_n2seq c0 nc2_beta2
      | None =>
        match t1 with
        | tApp _ _ _ _ _ (tLambda _ _ _ (tUp _ _ (tInd _ u _)) _ _) _ => mvp_upb_try c0 t (mvp_masks #|u|)
        | _ => c0
        end
      end
    | None => mvp_n2id
    end
  | tLambda _ _ _ _ _ b => mvp_n2wrap nc2_lam (mvp_ngen2x b)
  | tProd _ _ _ _ B => mvp_n2wrap nc2_cod (mvp_ngen2x B)
  | tUp _ _ A => mvp_n2wrap nc2_up (mvp_ngen2x A)
  | _ => mvp_ngen2 lk t
  end.

(** [n] more walks while they make progress. *)
Fixpoint mvp_n2more (n : nat) (c : mvp_nc2) (r t : term) : mvp_nc2 * term :=
  match n with
  | 0 => (c, r)
  | S n =>
    let c' := mvp_n2seq c (mvp_ngen2x r) in
    match mvp_nred2 lk c' t with
    | Some r' => if r' == r then (c, r) else mvp_n2more n c' r' t
    | None => (c, r)
    end
  end.

(** One redup-tolerant round: env-constant δ and β ([mvp_n2round]), then
    the zeta walk when it replays. *)
Definition mvp_rd_step (target : kername) (ks : list kername) (c : mvp_nc2) (t : term) : mvp_nc2 :=
  match mvp_nred2 lk c t with
  | None => c
  | Some _ =>
    let c1 := mvp_n2round lk target ks c t in
    match mvp_nred2 lk c1 t with
    | Some r1 =>
      match mvp_ngenz r1 with
      | Some z => let c2 := mvp_n2seq c1 z in
        match mvp_nred2 lk c2 t with Some _ => c2 | None => c1 end
      | None => c1
      end
    | None => c1
    end
  end.

Fixpoint mvp_rd_go (target : kername) (ks : list kername) (n : nat) (c : mvp_nc2) (r t : term) : mvp_nc2 :=
  match n with
  | 0 => c
  | S n =>
    let c' := mvp_rd_step target ks c t in
    match mvp_nred2 lk c' t with
    | Some r' => if r' == r then c else mvp_rd_go target ks n c' r' t
    | None => c
    end
  end.

(** The entry of one field [t] with current certificate [cb]. *)
Definition mvp_rd_field (target : kername) (ks : list kername) (nr nz : nat) (has2 : bool)
  (cb : mvp_nc2) (t : term) : option (term × mvp_nc2) :=
  match mvp_nred2 lk cb t with
  | None => None
  | Some r =>
    let prog := match mvp_nred2 lk (mvp_n2seq cb (mvp_ngen2x r)) t with
                | Some r1 => negb (r1 == r) | None => false end in
    if mvp_toprd r && negb (mvp_redup false r) && prog then
      let c1 := mvp_n2seq cb (mvp_ngen2x r) in
      match mvp_nred2 lk c1 t with
      | Some r1 =>
        let cr := match mvp_ngenz r1 with
          | None => (c1, r1)
          | Some z =>
            let c2 := mvp_n2seq c1 z in
            match mvp_nred2 lk c2 t with
            | None => (c1, r1)
            | Some r2 =>
              let c3 := mvp_n2seq c2 (mvp_ngen2x r2) in
              match mvp_nred2 lk c3 t with
              | None => (c2, r2)
              | Some r3 => mvp_n2more nz c3 r3 t
              end
            end
          end in
        if cr.2 == r then None else Some (t, cr.1)
      | None => None
      end
    else if mvp_toprd r || ((mvp_hdc r || mvp_toupa r || mvp_toupu r) && negb (no_ind_occ target r)) then
      let c1 := mvp_rd_go target ks nr cb r t in
      match mvp_nred2 lk c1 t with
      | Some r1 => if r1 == r then None else Some (t, c1)
      | None => None
      end
    else if mvp_toupu t && negb has2 && negb (r == t) then Some (t, cb)
    else None
  end.
(** δ at the head of a constant-headed spine, under products. *)
Fixpoint mvp_dhd (t : term) : option mvp_nc :=
  match t with
  | tProd _ _ _ _ B => option_map nc_cod (mvp_dhd B)
  | tApp _ _ _ _ _ f _ => option_map nc_fun (mvp_dhd f)
  | tConst _ _ => Some nc_delta
  | _ => None
  end.

(** The δ-head pass (run 172, [bky:tfmiss] of convSpec0 keys 15/19): a
    closed constant-headed field whose head δ-unfolding followed by the β
    walk yields one of the capture types [bts] of the table (and that is not
    one already) gets the entry of that unfolding. *)
Definition mvp_rd_dfield (bts : list term) (cb : mvp_nc2) (t : term) : option (term × mvp_nc2) :=
  match mvp_nred2 lk cb t with
  | None => None
  | Some r =>
    if closedn 0 r && negb (existsb (fun b => b == r) bts) then
    match mvp_dhd r with
    | None => None
    | Some d =>
      let c1 := mvp_n2seq cb (nc2_old d) in
      match mvp_nred2 lk c1 t with
      | None => None
      | Some r1 =>
        let c2 := mvp_n2seq c1 (mvp_ngen2x r1) in
        match mvp_nred2 lk c2 t with
        | Some r2 => if existsb (fun b => b == r2) bts then Some (t, c2) else None
        | None => None
        end
      end
    end else None
  end.
End GenX.

Section Rd.
Context {hxf : mvp_hxf} {ft : mvp_ftab} {orc : mvp_orc}.
Context (sb : bool) (nr nz : nat).
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).

(** The entries for the fields of the keys [ks] at the copy table [f]. *)
Definition mvp_ngen2rd_ents (f : mvp_ftab2) (T : mvp_btab) : list (term × mvp_nc2) :=
  let lk := lookup_global Σ in
  let keys := mvp_bkeys T in
  let bts := flat_map (fun p => map nb_type p.2) T in
  let cs := mvp_env_consts Σ in
  flat_map (fun k =>
   match mvp_container Σ k with
   | Some cmd => flat_map (fun b => flat_map (fun c =>
        let Tc := List.rev c.(cstr_args) in
        flat_map (fun p => let '(q, d) := p in
           let t := subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type)) in
           if (match mvp_beta target t with Some _ => true | None => false end) then [] else
           let c2 := mvp_ft2cert (ft2 := f) t in
           let cb := match c2 with Some c => c | None =>
                       nc2_old (match mvp_ftcert t with Some c => c | None => nc_id end) end in
           match mvp_rd_field lk (nfl := mvp_ft_nfl) target cs nr nz (match c2 with Some _ => true | None => false end) cb t with
           | Some e => [e]
           | None =>
             match mvp_rd_dfield lk (nfl := mvp_ft_nfl) bts cb t with
             | Some e => [e]
             | None => []
             end
           end)
        (combine (seq 0 #|Tc|) Tc)) b.(ind_ctors)) cmd.(ind_bodies)
   | None => [] end) keys.

Definition mvp_ft2_mk (f : mvp_ftab2) (e : list (term × mvp_nc2)) : mvp_ftab2 :=
  mvp_ft2_of_list_k (@mvp_ftk f) (e ++ @mvp_ftl2 f).

Definition mvp_rd_mem (t : term) (e : list (term × mvp_nc2)) : bool := existsb (fun p => p.1 == t) e.

(** BTU rounds with BTR replacement. *)
Fixpoint mvp_rd_iter (f : mvp_ftab2) (n : nat) (e : list (term × mvp_nc2)) : list (term × mvp_nc2) :=
  match n with
  | 0 => e
  | S n =>
    let lk := lookup_global Σ in
    let f1 := mvp_ft2_mk f e in
    let e' := mvp_ngen2rd_ents f1 (mvp_btabu (ft2 := f1) sb Σ kn target md) in
    let ex := filter (fun p => negb (mvp_rd_mem p.1 e)) e' in
    let rp t c := mvp_nred2 lk (nfl := mvp_ft_nfl) c t in
    let upd := filter (fun p => existsb (fun p' => (p'.1 == p.1) && negb (rp p.1 p.2 == rp p'.1 p'.2)) e) e' in
    let e := map (fun p => match find (fun p' => p'.1 == p.1) upd with Some p' => (p.1, p'.2) | None => p end) e in
    match ex, upd with
    | [], [] => e
    | _, _ => mvp_rd_iter f n (e ++ ex)
    end
  end.

Definition mvp_ft2_rd (nb : nat) (f : mvp_ftab2) : mvp_ftab2 :=
  let e0 := mvp_ngen2rd_ents f (mvp_btab_bixk_n3_ix (ft2 := f) sb Σ kn target md) in
  mvp_ft2_mk f (mvp_rd_iter f nb e0).
End Rd.
