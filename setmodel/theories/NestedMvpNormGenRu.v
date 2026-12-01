(** * Run 150 (T1, option b): UNTRUSTED entries for β-redexes under lifts

    On [convSpec0] the born table holds the key [All2 .. R] where [R] is a
    relation-valued key argument [λΓ a b c. tUp (tUp (tInd target ..))]
    substituted into a container field [.. (λx y. tUp (R Γ x y X))]: the
    instantiated field carries a β-redex under a lift, so the copy field
    [R x y] of [All2_cons] becomes a two-level redex that [mvp_beta] does
    not reduce (run 149).  [mvp_ngen2ru_ents] proposes, for each field of a
    key of the table whose reduct (after the current certificate) still has
    a redex under a lift ([mvp_redup]), the run 92 β walk [mvp_ngen2] after
    that certificate; the entry is kept when its replay makes progress.
    [mvp_ft2_ru] prepends these entries to a copy table.  Nothing here is
    trusted: every entry is replayed by the certified [mvp_nred2] and every
    theorem over a copy table is generic in it. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import NestedMutualDeclarations NestedMvpCompile NestedMvpInfer NestedMvpIContainer
  NestedMvpNorm NestedMvpNormGen NestedMvpShare NestedMvpBorn NestedMvpBornIxK NestedMvpBornChecks NestedMvpNorm2
  NestedMvpBornBeta2 NestedMvpNormGen2 NestedMvpBornNu.
Set Default Goal Selector "!".

(** Is the head of the spine of [t] a λ (a β-redex)? *)
Fixpoint mvp_isredex (t : term) : bool :=
  match t with
  | tApp _ _ _ _ _ f _ => match f with tLambda _ _ _ _ _ _ => true | _ => mvp_isredex f end
  | _ => false
  end.

(** A β-redex under a lift ([u]: below a lift already). *)
Fixpoint mvp_redup (u : bool) (t : term) {struct t} : bool :=
  match t with
  | tApp _ _ _ _ _ f a => if u && mvp_isredex t then true else if mvp_redup u f then true else mvp_redup u a
  | tLambda _ _ _ _ _ b => mvp_redup u b
  | tProd _ _ _ A B => if mvp_redup u A then true else mvp_redup u B
  | tUp _ _ A => mvp_redup true A
  | tUpA _ _ f => mvp_redup true f
  | tInd _ _ args => existsb (mvp_redup u) args
  | _ => false
  end.

(** The field is itself a β-redex, under its products: only such fields
    get an entry (an entry on a field whose head is an inductive would
    normalise the arguments of a key, which the key check rejects; probe
    P150p). *)
Fixpoint mvp_toprd (t : term) : bool :=
  match t with
  | tProd _ _ _ _ B => mvp_toprd B
  | _ => mvp_isredex t
  end.

(** Run 160 (C2a): the field is, under its products, a spine headed by an
    arity lift [tUpA] (ctx_inst key 17 of [PCUICTyping.typing]). *)
Fixpoint mvp_upahd (t : term) : bool :=
  match t with
  | tApp _ _ _ _ _ f _ => match f with tUpA _ _ _ => true | _ => mvp_upahd f end
  | _ => false
  end.

Fixpoint mvp_toupa (t : term) : bool :=
  match t with
  | tProd _ _ _ _ B => mvp_toupa B
  | _ => mvp_upahd t
  end.

Definition mvp_ngen2ru_ents {ft : mvp_ftab} {ft2 : mvp_ftab2} {orc : mvp_orc}
  (Σ : global_declarations) (target : kername) (T : mvp_btab) : list (term × mvp_nc2) :=
  let lk := lookup_global Σ in
  flat_map (fun k =>
   match mvp_container Σ k with
   | Some cmd => flat_map (fun b => flat_map (fun c =>
        let Tc := List.rev c.(cstr_args) in
        flat_map (fun p => let '(q, d) := p in
           let t := subst (List.rev k.2) q (subst_instance k.1.2 d.(decl_type)) in
           if (match mvp_beta target t with Some _ => true | None => false end) then [] else
           let cb := match mvp_ft2cert t with Some c => c | None =>
                       nc2_old (match mvp_ftcert t with Some c => c | None => nc_id end) end in
           match mvp_nred2 lk (nfl := mvp_ft_nfl) cb t with
           | Some r =>
             if mvp_toprd r then if mvp_redup false r then
               let c1 := mvp_n2seq cb (mvp_ngen2 lk (nfl := mvp_ft_nfl) r) in
               match mvp_nred2 lk (nfl := mvp_ft_nfl) c1 t with
               | Some r1 => if r1 == r then [] else [(t, c1)]
               | None => []
               end
             else [] else
             (* run 160 (C2a): the [nc_upab] walk, then one β walk *)
             if mvp_toupa r then
               let c0 := mvp_n2seq cb (nc2_old (mvp_ngenk lk (nfl := mvp_ft_nfl) target None false r)) in
               match mvp_nred2 lk (nfl := mvp_ft_nfl) c0 t with
               | Some r0 =>
                 let c1 := mvp_n2seq c0 (mvp_ngen2 lk (nfl := mvp_ft_nfl) r0) in
                 match mvp_nred2 lk (nfl := mvp_ft_nfl) c1 t with
                 | Some r1 => if r1 == r then [] else [(t, c1)]
                 | None => []
                 end
               | None => []
               end
             else []
           | None => []
           end)
        (combine (seq 0 #|Tc|) Tc)) b.(ind_ctors)) cmd.(ind_bodies)
   | None => [] end) (mvp_bkeys T).

(** The copy table [ft2] with the entries over its own iterated born table
    in front. *)
Definition mvp_ft2_ru {hxf : mvp_hxf} {ft : mvp_ftab} {ft2 : mvp_ftab2} {orc : mvp_orc} (sb : bool)
  (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body) : mvp_ftab2 :=
  mvp_ft2_of_list_k (@mvp_ftk ft2)
    (mvp_ngen2ru_ents Σ target (mvp_btab_bixk_n3 sb Σ kn target md) ++ @mvp_ftl2 ft2).
