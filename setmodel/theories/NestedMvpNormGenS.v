(** * Run 202: UNTRUSTED entries for the second-level copy fields (gate 25)

    The copy generators of [NestedMvpBornKb.v] / [NestedMvpNormGenRu.v]
    iterate over the born table [mvp_btab_bixk_n3]; the gate's shared block
    is built over [mvp_btab_bixk_n3_ix] (run 198), whose extra keys (the
    second-level copies, e.g. under the nested [convSpec0]) get no entries,
    so their fields stay unreduced and fail [tau_field_okb] (gate 25).
    [mvp_ngens_ents ok] proposes, for each field of a key of the ix table
    that mentions the target and has no [mvp_beta] reduct, the current
    certificate extended by the upA-β walk ([mvp_ngenk]) and the β walk
    ([mvp_ngen2]) and, for a given list of constants, the δ/ι/β walk
    ([mvp_ngen_full]) while the replay makes progress (at most [n] steps);
    the entry is kept when the final reduct passes the shape filter [ok]
    ([mvp_gens_okb]: the target occurs only as the head of the field,
    i.e. a plain recursive field).  [mvp_ft2_s] prepends these entries to
    a copy table.  Nothing here is trusted: every entry is replayed by the
    certified [mvp_nred2] and every theorem over a copy table is generic in
    it. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import NestedMutualDeclarations NestedMvpCompile NestedMvpInfer NestedMvpIContainer
  NestedMvpNorm NestedMvpNormGen NestedMvpShare NestedMvpBorn NestedMvpBornIxK NestedMvpBornChecks NestedMvpNorm2
  NestedMvpBornBeta2 NestedMvpNormGen2 NestedMvpBornNu NestedMvpShareIx NestedMvpBornStripC.
Set Default Goal Selector "!".

(** The field is a plain recursive one: under products whose domains do not
    mention [tg] (and lifts), the target applied to arguments that do not
    mention it, or no occurrence at all. *)
Fixpoint mvp_gens_rec (tg : kername) (t : term) : bool :=
  match t with
  | tProd _ _ _ A B => if mvp_nmentions tg A then false else mvp_gens_rec tg B
  | tUp _ _ A => mvp_gens_rec tg A
  | _ =>
    match head t with
    | tInd i _ args =>
      if eqb i.(inductive_mind) tg then forallb (fun a => negb (mvp_nmentions tg a)) args
      else negb (mvp_nmentions tg t)
    | _ => negb (mvp_nmentions tg t)
    end
  end.

Definition mvp_gens_okb (tg : kername) (r : term) : bool :=
  mvp_gens_rec tg (if mvp_up_occ tg r then mvp_strip_up r else r).

Fixpoint mvp_gens_unup (t : term) : term :=
  match t with tUp _ _ a => mvp_gens_unup a | _ => t end.

(** Run 202 (class B): also accept a field whose reduct is, under lifts, an
    application of one of the inductives named in [hs] (e.g. [sigT]): the
    container then gets its own born key and copy. *)
Definition mvp_gens_okh (hs : list ident) (tg : kername) (r : term) : bool :=
  if mvp_gens_okb tg r then true else
  match head (mvp_gens_unup r) with
  | tInd i _ _ => existsb (fun h => eqb h i.(inductive_mind).2) hs
  | _ => false
  end.

Section GenS.
Context {ft : mvp_ftab} {ft2 : mvp_ftab2} {orc : mvp_orc}.
Context (Σ : global_declarations) (target : kername) (ok : term -> bool) (ks : list kername).

Definition mvp_ngens_step (t : term) (c : mvp_nc2) (r : term) : option (mvp_nc2 × term) :=
  let lk := lookup_global Σ in
  let try1 (d : mvp_nc2) (k : unit -> option (mvp_nc2 × term)) :=
    let c' := mvp_n2seq c d in
    match mvp_nred2 lk (nfl := mvp_ft_nfl) c' t with
    | Some r' => if r' == r then k tt else Some (c', r')
    | None => k tt
    end in
  try1 (nc2_old (mvp_ngenk lk (nfl := mvp_ft_nfl) target None false r)) (fun _ =>
  try1 (mvp_ngen2 lk (nfl := mvp_ft_nfl) r) (fun _ =>
  match ks with
  | [] => None
  | _ => try1 (nc2_old (mvp_ngen_full lk (nfl := mvp_ft_nfl) target ks r)) (fun _ => None)
  end)).

Fixpoint mvp_ngens_loop (n : nat) (t : term) (c : mvp_nc2) (r : term) : mvp_nc2 × term :=
  match n with
  | 0 => (c, r)
  | S n => match mvp_ngens_step t c r with
           | Some (c', r') => mvp_ngens_loop n t c' r'
           | None => (c, r)
           end
  end.

Definition mvp_ngens_ents (n : nat) (T : mvp_btab) : list (term × mvp_nc2) :=
  let lk := lookup_global Σ in
  flat_map (fun k =>
   match mvp_container Σ k with
   | Some cmd => flat_map (fun b => flat_map (fun c =>
        let Tc := List.rev c.(cstr_args) in
        flat_map (fun p => let '(q, d) := p in
           let t := subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type)) in
           if negb (mvp_nmentions target t) then [] else
           if (match mvp_beta target t with Some _ => true | None => false end) then [] else
           let cb := match mvp_ft2cert t with Some c => c | None =>
                       nc2_old (match mvp_ftcert t with Some c => c | None => nc_id end) end in
           match mvp_nred2 lk (nfl := mvp_ft_nfl) cb t with
           | Some r0 =>
             if ok r0 then [] else
             let '(c1, r1) := mvp_ngens_loop n t cb r0 in
             if r1 == r0 then [] else if ok r1 then [(t, c1)] else []
           | None => []
           end)
        (combine (seq 0 #|Tc|) Tc)) b.(ind_ctors)) cmd.(ind_bodies)
   | None => [] end) (mvp_bkeys T).

End GenS.

(** The copy table [ft2] with the entries over the ix born table in front.
    [ksn]: names of the environment constants the δ/ι/β walk
    [mvp_ngen_full] may unfold (empty: the walk is not tried; with all the
    environment constants it costs about 18 s on the typing-top env). *)
Definition mvp_ft2_s {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {orc : mvp_orc} (sb : bool) (n : nat)
  (ok : kername -> term -> bool) (ksn : list ident) (Σ : global_declarations) (kn target : kername)
  (md : mutual_inductive_body) : mvp_ftab2 :=
  let ks := filter (fun k => existsb (fun h => eqb h k.2) ksn) (mvp_env_consts Σ) in
  mvp_ft2_of_list_k (@mvp_ftk ft2)
    (mvp_ngens_ents Σ target (ok target) ks n (mvp_btab_bixk_n3_ix sb Σ kn target md) ++ @mvp_ftl2 ft2).
