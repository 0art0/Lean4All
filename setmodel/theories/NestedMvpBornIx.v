(** * Run 84: born keys up to moved (index) arguments

    The INDICES discipline for born occurrences (user decision of run 84,
    after the run 83 measurement): a uniform argument of a born container
    occurrence that is NON-RECURSIVE (target-free) and VARYING (mentions a
    copy-local variable) is MOVED: it is no longer part of the key, the key
    holds the de Bruijn variable of a fresh capture binder in its place, and
    the reference passes the argument itself as the corresponding capture
    argument.  The moved binders form the tail of the copy's capture
    telescope; their types are the container's parameter types instantiated
    at the earlier key arguments, so they are determined by the key alone,
    not by the occurrence.  Arguments mentioning the target are never moved
    (no induction-induction): their copy-local variables are captured as in
    run 57.  An occurrence with no movable argument has exactly the run 57
    key ([mvp_bix_key_old]), so the whole pass is the run 57 pass on a
    block without movable argument ([mvp_bix_pass_old]).

    The copy itself is unchanged: the moved binders are capture binders
    ([nbv_captures]), the moved arguments are capture arguments of the
    reference, so the generic block, its typing and its model read them as
    before (captures already ARE leading indices of a copy). *)
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils PCUICInduction PCUICReflect PCUICLiftSubst.
From MetaRocq.SetModel Require Import SupportedNestedSpec NestedMvpIContainer NestedMutualSyntax NestedMutualDeclarations.
From MetaRocq.SetModel Require Import NestedMvpCompile NestedMvpShare NestedMvpTarget NestedMvpBorn.
From Stdlib Require Import ssreflect ssrbool.

Import PCUICEnvironment.

Section BornIx.
Context {hxf : mvp_hxf}.
Context (Σ : global_declarations) (kn target : kername) (md : mutual_inductive_body).
Context {ft : mvp_ftab}.

(** ** Movable arguments *)

(** A uniform argument at copy depth [d] moves iff it is target-free and
    mentions a copy-local variable.  Decidable. *)
Definition mvp_bix_mvb (d : nat) (a : term) : bool :=
  no_ind_occ target a && negb (noccur_between 0 d a).

(** The placeholder of a moved argument while the captures of the kept
    arguments are computed (closed, target-free). *)
Definition mvp_bix_hole : term := tSort Sort.type0.

Definition mvp_bix_kept (d : nat) (ps : list term) : list term :=
  map (fun a => if mvp_bix_mvb d a then mvp_bix_hole else a) ps.

(** The key arguments over the context [params ,,, captures ,,, moved]
    ([p] moved binders; [r] counts the moved arguments already met). *)
Fixpoint mvp_bix_args (d p : nat) (cs : list nat) (r : nat) (ps : list term) : list term :=
  match ps with
  | [] => []
  | a :: ps =>
    if mvp_bix_mvb d a then tRel (p - 1 - r) :: mvp_bix_args d p cs (S r) ps
    else lift0 p (mvp_abstract cs d a) :: mvp_bix_args d p cs r ps
  end.

(** The moved binders, outermost first: the binder of the moved argument
    at parameter position [j] is the container's parameter [j] (instance
    [u]) instantiated at the earlier key arguments [prev], which live over
    the [r] earlier moved binders. *)
Fixpoint mvp_bix_binders (d : nat) (u : Instance.t) (cs : list nat) (r : nat) (prev : list term)
  (ps : list term) (pars : context) : option (list nested_binder) :=
  match ps, pars with
  | [], _ => Some []
  | a :: ps, dc :: pars =>
    if mvp_bix_mvb d a then
      match mvp_bix_binders d u cs (S r) (map (lift0 1) prev ++ [tRel 0]) ps pars with
      | Some bs => Some ({| nb_name := dc.(decl_name); nb_sort := subst_instance u dc.(decl_sort);
                            nb_type := subst (List.rev prev) 0 (subst_instance u dc.(decl_type)) |} :: bs)
      | None => None
      end
    else mvp_bix_binders d u cs r (prev ++ [lift0 r (mvp_abstract cs d a)]) ps pars
  | _ :: _, [] => None
  end.

(** ** Canonical order of the captures

    The run 57 captures are listed bare variables first, then by increasing
    de Bruijn index: the same occurrence re-read under other binders (e.g.
    inside a born copy whose moved binders come in parameter order) lists
    the same captures in another order, hence a different key.  With two or
    more captures the born key orders them by FIRST OCCURRENCE in the key
    arguments (left to right; variables under [tCase]/[tFix]/[tCoFix]/
    [tPrim]/[tEvar] are not visited and keep their run 57 relative order at
    the end).  Any order is a valid telescope: a capture type never mentions
    another capture ([mvp_born_capty]).  With at most one capture nothing
    changes ([mvp_bix_order_le1]). *)
Fixpoint mvp_bix_fo (d k : nat) (t : term) {struct t} : list nat :=
  match t with
  | tRel i => if (k <=? i) && (i <? k + d) then [i - k] else []
  | tUp _ _ A => mvp_bix_fo d k A
  | tProd _ _ _ A B => mvp_bix_fo d k A ++ mvp_bix_fo d (S k) B
  | tLambda _ _ _ A B b => mvp_bix_fo d k A ++ mvp_bix_fo d (S k) B ++ mvp_bix_fo d (S k) b
  | tLetIn _ _ b B t T => mvp_bix_fo d k b ++ mvp_bix_fo d k B ++ mvp_bix_fo d (S k) t ++ mvp_bix_fo d (S k) T
  | tApp _ _ _ A B u v => mvp_bix_fo d k A ++ mvp_bix_fo d (S k) B ++ mvp_bix_fo d k u ++ mvp_bix_fo d k v
  | tInd _ _ args => flat_map (mvp_bix_fo d k) args
  | tConstruct _ _ _ args => flat_map (mvp_bix_fo d k) args
  | tProj _ _ args _ c => flat_map (mvp_bix_fo d k) args ++ mvp_bix_fo d k c
  | tUpA T _ f => mvp_bix_fo d k T ++ mvp_bix_fo d k f
  | _ => []
  end.

Definition mvp_bix_order (d : nat) (ps : list term) (cs : list nat) : list nat :=
  if #|cs| <=? 1 then cs else
  let fo := filter (fun i => existsb (Nat.eqb i) cs) (mvp_dedup_nat (flat_map (mvp_bix_fo d 0) ps)) in
  fo ++ filter (fun i => negb (existsb (Nat.eqb i) fo)) cs.

Lemma mvp_bix_order_le1 d ps cs : #|cs| <= 1 -> mvp_bix_order d ps cs = cs.
Proof. rewrite /mvp_bix_order. by move/Nat.leb_le => ->. Qed.

(** ** The key *)

(** Result: body, key, captured variables (of the kept arguments), capture
    telescope (captures then moved binders), moved arguments. *)
Definition mvp_bix_key (d : nat) (cty : nat -> option nested_binder) (t : term)
  : option (inductive * mvp_key * list nat * list nested_binder * list term) :=
  match t with
  | tInd ind u args =>
    if ind.(inductive_mind) == target then None else
    match mvp_bcontainer Σ ind with
    | Some (c, b) =>
      let n := c.(ind_npars) in
      let ps := firstn n args in
      if forallb (fun a => negb (mvp_bix_mvb d a)) ps then
        match mvp_born_key Σ target d cty t with
        | Some (ind', k', cs0, bs0) =>
          if #|cs0| <=? 1 then Some (ind', k', cs0, bs0, []) else
          let cs := mvp_bix_order d ps cs0 in
          match mvp_born_binders cty 0 (List.rev cs) with
          | Some bs => Some (ind', (ind.(inductive_mind), u, map (mvp_abstract cs d) ps), cs, bs, [])
          | None => None
          end
        | None => None
        end
      else
      if mvp_icontainer c && (#|args| =? n + #|b.(ind_indices)|) &&
         existsb (fun a => negb (no_ind_occ target a)) ps &&
         forallb (no_ind_occ target) (skipn n args)
      then
        let cs := mvp_bix_order d (mvp_bix_kept d ps) (mvp_occ_captures Σ d (tInd ind u (mvp_bix_kept d ps ++ skipn n args))) in
        let mvs := filter (mvp_bix_mvb d) ps in
        match mvp_born_binders cty 0 (List.rev cs),
              mvp_bix_binders d u cs 0 [] ps (List.rev c.(ind_params)) with
        | Some bs, Some ms =>
          if forallb (fun nb => no_ind_occ target nb.(nb_type)) ms then
            Some (ind, (ind.(inductive_mind), u, mvp_bix_args d #|mvs| cs 0 ps), cs,
                  bs ++ map (fun nb => nb) ms, mvs)
          else None
        | _, _ => None
        end
      else None
    | None => None
    end
  | _ => None
  end.

Lemma mvp_bix_key_old d cty t :
  (match t with tInd ind _ args =>
     match mvp_bcontainer Σ ind with
     | Some (c, _) => forallb (fun a => negb (mvp_bix_mvb d a)) (firstn c.(ind_npars) args)
     | None => true end
   | _ => true end) ->
  (match mvp_born_key Σ target d cty t with Some (_, _, cs, _) => #|cs| <= 1 | None => True end) ->
  mvp_bix_key d cty t =
  match mvp_born_key Σ target d cty t with Some (i, k, cs, bs) => Some (i, k, cs, bs, []) | None => None end.
Proof.
  destruct t; try reflexivity. rewrite /mvp_bix_key.
  destruct (inductive_mind ind == target) eqn:et.
  { by rewrite /mvp_born_key et. }
  destruct (mvp_bcontainer Σ ind) as [[c b]|] eqn:ec.
  2:{ by rewrite /mvp_born_key et ec. }
  move=> -> h. destruct (mvp_born_key Σ target d cty _) as [[[[i k] cs] bs]|]; [|reflexivity].
  by move/Nat.leb_le: h => ->.
Qed.

(** ** Normalisation and the worklist, as in [NestedMvpBorn] *)

(** The arguments passed at a reference: captured variables, moved
    arguments, indices. *)
Definition mvp_bix_idx (cs : list nat) (mvs : list term) (c : mutual_inductive_body) (args : list term) : list term :=
  map tRel (List.rev cs) ++ mvs ++ skipn c.(ind_npars) args.

Fixpoint mvp_bix_norm (T : mvp_btab) (d : nat) (cty : nat -> option nested_binder) (t : term) {struct t}
  : mvp_btab * term :=
  match t with
  | tInd ind u args =>
    let fix go (T : mvp_btab) (l : list term) : mvp_btab * list term :=
      match l with
      | [] => (T, [])
      | a :: l => let r := mvp_bix_norm T d cty a in let r' := go r.1 l in (r'.1, r.2 :: r'.2)
      end in
    let r := go T args in
    match mvp_bix_key d cty (tInd ind u r.2) with
    | Some (ind', k', cs, bs, mvs) =>
      let T' := mvp_badd k' bs r.1 in
      match mvp_bcontainer Σ ind' with
      | Some (c, _) => (T', mvp_born_ref Σ target md T' d ind' k' (mvp_bix_idx cs mvs c r.2))
      | None => (T, t)
      end
    | None => (r.1, tInd ind u r.2)
    end
  | _ => (T, t)
  end.

Fixpoint mvp_bix_norms (T : mvp_btab) (d : nat) (cty : nat -> option nested_binder) (l : list term)
  : mvp_btab * list term :=
  match l with
  | [] => (T, [])
  | a :: l => let r := mvp_bix_norm T d cty a in let r' := mvp_bix_norms r.1 d cty l in (r'.1, r.2 :: r'.2)
  end.

Definition mvp_bix_field (T : mvp_btab) (d : nat) (cty : nat -> option nested_binder) (t : term)
  : option (mvp_btab * inductive * mvp_key * list term) :=
  if no_ind_occ target t then None else
  match t with
  | tInd ind u args =>
    if ind.(inductive_mind) == target then None else
    let r := mvp_bix_norms T d cty args in
    match mvp_bix_key d cty (tInd ind u r.2) with
    | Some (ind', k', cs, bs, mvs) =>
      match mvp_bcontainer Σ ind' with
      | Some (c, _) => Some (mvp_badd k' bs r.1, ind', k', mvp_bix_idx cs mvs c r.2)
      | None => None
      end
    | None => None
    end
  | _ => None
  end.

Definition mvp_bix_at (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (tc : term)
  : option (mvp_btab * inductive * mvp_key * list term) :=
  match mvp_classify C (abstract_instance cmd.(ind_universes)) cmd.(ind_npars) (mvp_icounts cmd) q tc with
  | mk_fixed => mvp_bix_field T (#|kc| + q) (mvp_born_capty Σ target k kc C cmd Tc q) (mvp_born_red Σ target k q tc)
  | _ => None
  end.

Fixpoint mvp_bix_fields (T : mvp_btab) (C : kername) (cmd : mutual_inductive_body) (k : mvp_key)
  (kc : list nested_binder) (Tc : context) (q : nat) (F : context) : mvp_btab :=
  match F with
  | [] => T
  | d :: F =>
    let T' := match mvp_bix_at T C cmd k kc Tc q d.(decl_type) with Some r => r.1.1.1 | None => T end in
    mvp_bix_fields T' C cmd k kc Tc (S q) F
  end.

Definition mvp_bix_step (T : mvp_btab) (k : mvp_key) : mvp_btab :=
  match mvp_container Σ k with
  | Some cmd =>
    let kc := mvp_bcaps T k in
    fold_left (fun T b => fold_left (fun T c =>
      let Tc := List.rev c.(cstr_args) in mvp_bix_fields T k.1.1 cmd k kc Tc 0 Tc)
      b.(ind_ctors) T) cmd.(ind_bodies) T
  | None => T
  end.

Fixpoint mvp_bix_pass (Σr : global_declarations) (T : mvp_btab) (todo : list mvp_key) : mvp_btab :=
  match Σr with
  | [] => T
  | (c, _) :: Σr' =>
    let T' := fold_left mvp_bix_step (filter (fun k => k.1.1 == c) todo) T in
    mvp_bix_pass Σr' T' (filter (fun k => negb (k.1.1 == c)) todo ++ mvp_bkeys (skipn #|T| T'))
  end.

Definition mvp_btab_bix : mvp_btab :=
  let T0 := mvp_btab_init Σ kn target md in mvp_bix_pass Σ T0 (mvp_bkeys T0).

Definition mvp_bix_closedb (T : mvp_btab) : bool :=
  (#|mvp_dedup (mvp_bkeys T)| =? #|T|) && forallb (fun k => #|mvp_bix_step T k| =? #|T|) (mvp_bkeys T).

End BornIx.
