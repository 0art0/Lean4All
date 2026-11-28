(** * Run 147: the born table keyed on the source (unfolded) arguments

    [mvp_bixn_norm] (NestedMvpBornNu) normalises the arguments of a
    container instance innermost first and keys the instance on the
    NORMALISED arguments: an inner instance already replaced by a folded
    born reference [tInd target r ..] is part of the key.  The born link
    check [BornDen.born_lokt] recomputes the key of a reduced container
    field from its RAW arguments ([born_bky0]), so a key whose source
    argument is an unfolded inner instance (key 6 of convSpec0, see
    design/R146-key6.md and design/R147-key6-alt.md) does not find its
    table entry.

    [mvp_mvp_btabu] is the same table pass ([mvp_btab_bixk_n3_ix]: init
    [mvp_btab_init_ix], then the n3 pass/iteration) with one change: the
    key of an instance is computed from its RAW arguments, while the inner
    instances are still normalised (and added) first.  Nothing else
    changes; the emitted block is not touched (the born certificate only
    reads the table through its decidable checks, so any table passing them
    is sound).  New content only. *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst PCUICTyping.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpShare NestedMvpTarget NestedMvpBorn NestedMvpBornIx
  NestedMvpBornChecks NestedMvpBornIxK NestedMvpInfer NestedMvpBornBeta2 NestedMvpBornNu NestedMvpShareIx.
From Stdlib Require Import ssreflect ssrbool.
Set Default Goal Selector "!".

Import PCUICEnvironment.

Section BornNuU.
Context {hxf : mvp_hxf}.
Context (sb : bool).
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context {ft : mvp_ftab} {ft2 : mvp_ftab2} {orc : mvp_orc}.
Fixpoint mvp_bixu_norm (T : mvp_btab) (d : nat) (cty : nat -> option nested_binder) (t : term) {struct t}
  : mvp_btab * term :=
  match t with
  | tInd ind u args =>
    let fix go (T : mvp_btab) (l : list term) : mvp_btab * list term :=
      match l with
      | [] => (T, [])
      | a :: l => let r := mvp_bixu_norm T d cty a in let r' := go r.1 l in (r'.1, r.2 :: r'.2)
      end in
    let r := go T args in
    match mvp_bixn_key Σ target d cty (tInd ind u args) with
    | Some (ind', k', cs, bs, mvs) =>
      let T' := mvp_badd_key k' bs r.1 in
      match mvp_bcontainer Σ ind' with
      | Some (c, _) => (T', mvp_born_ref Σ target md T' d ind' k' (mvp_bix_idx cs mvs c r.2))
      | None => (T, t)
      end
    | None => (r.1, tInd ind u r.2)
    end
  | _ => (T, t)
  end.
Fixpoint mvp_bixu_norms (T : mvp_btab) (d : nat) (cty : nat -> option nested_binder) (l : list term)
  : mvp_btab * list term :=
  match l with
  | [] => (T, [])
  | a :: l => let r := mvp_bixu_norm T d cty a in let r' := mvp_bixu_norms r.1 d cty l in (r'.1, r.2 :: r'.2)
  end.
Definition mvp_bixu_field (T : mvp_btab) (d : nat) (cty : nat -> option nested_binder) (t : term)
  : option (mvp_btab * inductive * mvp_key * list term) :=
  if no_ind_occ target t then None else
  match t with
  | tInd ind u args =>
    if ind.(inductive_mind) == target then None else
    let r := mvp_bixu_norms T d cty args in
    match mvp_bixn_key Σ target d cty (tInd ind u args) with
    | Some (ind', k', cs, bs, mvs) =>
      match mvp_bcontainer Σ ind' with
      | Some (c, _) => Some (mvp_badd_key k' bs r.1, ind', k', mvp_bix_idx cs mvs c r.2)
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Definition mvp_bixu_at (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (tc : term)
  : option (mvp_btab * inductive * mvp_key * list term) :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q tc with
  | mk_fixed => mvp_bixu_field T (#|kc| + q) (mvp_born_capty Σ target k kc C cmd Tc q)
                  (mvp_born_red_b2 Σ target sb k q tc)
  | _ => None
  end.
Fixpoint mvp_bixu_fields (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (F : context) : mvp_btab :=
  match F with
  | [] => T
  | d :: F =>
    let T' := match mvp_bixu_at T C cmd k kc Tc q d.(decl_type) with Some r => r.1.1.1 | None => T end in
    mvp_bixu_fields T' C cmd k kc Tc (S q) F
  end.
Definition mvp_bixu_step (T : mvp_btab) (k : mvp_key) : mvp_btab :=
  match mvp_container Σ k with
  | Some cmd =>
    let kc := mvp_bcaps T k in
    fold_left (fun T b => fold_left (fun T c =>
      let Tc := List.rev c.(cstr_args) in mvp_bixu_fields T k.1.1 cmd k kc Tc 0 Tc)
      b.(ind_ctors) T) cmd.(ind_bodies) T
  | None => T
  end.
Fixpoint mvp_bixu_pass (Σr : global_declarations) (T : mvp_btab) (todo : list mvp_key) : mvp_btab * list mvp_key :=
  match Σr with
  | [] => (T, todo)
  | (c, _) :: Σr' =>
    let T' := fold_left mvp_bixu_step (filter (fun k => k.1.1 == c) todo) T in
    mvp_bixu_pass Σr' T' (filter (fun k => negb (k.1.1 == c)) todo ++ mvp_bkeys (skipn #|T| T'))
  end.
Fixpoint mvp_bixu_iter (Σc : global_declarations) (T : mvp_btab) (todo : list mvp_key) : mvp_btab :=
  match Σc, todo with
  | [], _ => T
  | _, [] => T
  | _ :: Σc', _ =>
    let r := mvp_bixu_pass Σ T todo in
    if #|r.1| =? #|T| then r.1 else mvp_bixu_iter Σc' r.1 r.2
  end.
Definition mvp_btabu : mvp_btab :=
  let T0 := mvp_btab_init_ix Σ kn target md in
  let r := mvp_bixu_pass Σ T0 (mvp_bkeys T0) in
  mvp_bixu_iter Σ r.1 r.2.
End BornNuU.
