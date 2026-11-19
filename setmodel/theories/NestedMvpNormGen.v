(** * Run 87: an UNTRUSTED certificate generator for the normalisation pass

    The normalisation pass [mvp_norm_block lk ncs kn md] of
    [NestedMvpNormPass] replays, on every non-recursive constructor field
    type [t], the certificate [mvp_ncert ncs t] (looked up by syntactic
    equality in the table [ncs]) with the certified reducer [mvp_nred], and
    refuses the block when a certificate does not apply.  The table is an
    input: like the elaborator [NestedMvpElab], this file only PRODUCES a
    candidate table.  Its output is read by the certified pass, whose
    soundness does not depend on how the table was built, so nothing here
    is in the trusted base and nothing here is proved.

    The generator [mvp_ngen] is structural on the term: it walks the
    positions that the certificate language can rewrite (application head
    and argument, lambda body, product codomain, lift body, inductive
    arguments), and at an application whose head has become a λ with the
    same annotations it adds a β step, checking with [mvp_nred] itself that
    the step applies (so a generated certificate never fails by
    construction on the term it was made for).  One walk contracts the
    redexes present (inner first); the redexes a contraction creates are
    taken by a second and third walk on the reduct ([mvp_ngen3], explicit
    composition, no iteration bound).  Optionally, constants listed in
    [ds] are unfolded first ([nc_delta]) at the head of applications. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import NestedMvpUpInd NestedMvpNorm NestedMvpNormPass NestedMvpNormPassOn NestedMvpZeta.

Section Gen.
Context (lk : kername -> option global_decl) (ds : list kername).

Definition mvp_nseq (c1 c2 : mvp_nc) : mvp_nc :=
  match c1, c2 with
  | nc_id, _ => c2
  | _, nc_id => c1
  | _, _ => nc_seq c1 c2
  end.

(** A step [c] after [c0], kept only if it applies to the reduct of [t]. *)
Definition mvp_ntry (t : term) (c0 c : mvp_nc) : mvp_nc :=
  match mvp_nred lk (nc_seq c0 c) t with Some _ => mvp_nseq c0 c | None => c0 end.

Definition mvp_ndel_head (t : term) : mvp_nc :=
  match t with
  | tConst k _ => if existsb (fun k' => k == k') ds then nc_delta else nc_id
  | _ => nc_id
  end.

Fixpoint mvp_ngen (t : term) : mvp_nc :=
  match t with
  | tApp na sA sB A B f a =>
    let cf := mvp_nseq (mvp_ndel_head f) (mvp_ngen f) in
    let c0 := mvp_nseq (match cf with nc_id => nc_id | _ => nc_fun cf end)
                       (match mvp_ngen a with nc_id => nc_id | ca => nc_arg ca end) in
    let c0 := match mvp_nred lk c0 t with Some _ => c0 | None => nc_id end in
    mvp_ntry t c0 nc_beta
  | tLambda _ _ _ _ _ b => match mvp_ngen b with nc_id => nc_id | c => nc_lam c end
  | tProd _ _ _ _ B => match mvp_ngen B with nc_id => nc_id | c => nc_cod c end
  | tUp _ _ A => match mvp_ngen A with nc_id => nc_id | c => nc_up c end
  | tInd _ _ args =>
    let fix go n args :=
      match args with
      | [] => nc_id
      | a :: args => mvp_nseq (match mvp_ngen a with nc_id => nc_id | c => nc_ind n c end) (go (S n) args)
      end in
    let c := go 0 args in
    match mvp_nred lk c t with Some _ => c | None => nc_id end
  | _ => nc_id
  end.

(** A further walk on the reduct. *)
Definition mvp_ngen_more (c : mvp_nc) (t : term) : mvp_nc :=
  match mvp_nred lk c t with
  | Some t1 => mvp_nseq c (mvp_ngen t1)
  | None => nc_id
  end.

Definition mvp_ngen3 (t : term) : mvp_nc := mvp_ngen_more (mvp_ngen_more (mvp_ngen t) t) t.

(** The candidate table of a block: one entry per non-recursive field type
    whose certificate is not the identity (a recursive field must be left
    unchanged by the pass, see [mvp_norm_decl]). *)
Definition mvp_ngen_table (kn : kername) (md : mutual_inductive_body) : list (term × mvp_nc) :=
  flat_map (fun b => flat_map (fun c => flat_map (fun d =>
      if mvp_nonrecb kn d.(decl_type) then
        match mvp_ngen3 d.(decl_type) with nc_id => [] | cc => [(d.(decl_type), cc)] end
      else []) c.(cstr_args)) b.(ind_ctors)) md.(ind_bodies).

End Gen.

(** The pre-pass of the born route: zeta, then the certified normalisation
    with the generated table at the lookup the gate's pass uses. *)
Definition mvp_born_pre (rest : global_declarations) (ds : list kername) (kn : kername) (md : mutual_inductive_body) :
  option mutual_inductive_body :=
  match mvp_zeta_block kn md with
  | Some md1 =>
    let lk := mvp_norm_lk rest kn md1 in
    mvp_norm_block lk (mvp_ngen_table lk ds kn md1) kn md1
  | None => None
  end.

(** ** Run 87: the environment walk

    [mvp_ngen] unfolds only the constants of [ds].  The generator below
    unfolds, one constant at a time, the constants of the environment,
    newest first: the body of a constant mentions only older constants, so
    after the step for [k] the only constants left to unfold come later in
    the walk.  The walk is structural on the environment (no iteration
    bound).  The redexes it contracts can bring a newer constant into a
    match scrutinee (an argument substituted under an older constant's
    match), so the walk is made twice (explicit composition).  At the step for [k], [k] is unfolded at the head of an
    application that mentions the block [kn], and at the head of a match
    scrutinee; each step also contracts the β and ι redexes it meets
    (inner first; ι at the instance of the node, else the [nc_iirr] step
    of the pass at [mvp_nfl_on], the flag of the gate's pass); at a lift of
    an inductive type it tries to push the lift into the node
    ([nc_upind], then [nc_upinda]) on the mask of the irrelevant levels; an application of an arity lift
    takes the [nc_upab] step, and three plain walks close the reduct. *)
Fixpoint mvp_nmentions (kn : kername) (t : term) : bool :=
  match t with
  | tInd i _ args => (i.(inductive_mind) == kn) || existsb (mvp_nmentions kn) args
  | tUp _ _ a => mvp_nmentions kn a
  | tProd _ _ _ a b => mvp_nmentions kn a || mvp_nmentions kn b
  | tLambda _ _ _ a b c => mvp_nmentions kn a || mvp_nmentions kn b || mvp_nmentions kn c
  | tLetIn _ _ b B c T => mvp_nmentions kn b || mvp_nmentions kn B || mvp_nmentions kn c || mvp_nmentions kn T
  | tApp _ _ _ A B f a => mvp_nmentions kn A || mvp_nmentions kn B || mvp_nmentions kn f || mvp_nmentions kn a
  | tConstruct _ _ _ args => existsb (mvp_nmentions kn) args
  | tCase _ p c brs => existsb (mvp_nmentions kn) p.(pparams) || mvp_nmentions kn p.(preturn) ||
      mvp_nmentions kn c || existsb (fun br => mvp_nmentions kn br.(bbody)) brs
  | tUpA T _ f => mvp_nmentions kn T || mvp_nmentions kn f
  | _ => false
  end.

Fixpoint mvp_nconst (k : kername) (t : term) : bool :=
  match t with
  | tConst k' _ => k == k'
  | tInd _ _ args | tConstruct _ _ _ args => existsb (mvp_nconst k) args
  | tUp _ _ a => mvp_nconst k a
  | tProd _ _ _ a b => mvp_nconst k a || mvp_nconst k b
  | tLambda _ _ _ a b c => mvp_nconst k a || mvp_nconst k b || mvp_nconst k c
  | tApp _ _ _ A B f a => mvp_nconst k f || mvp_nconst k a
  | tCase _ p c brs => mvp_nconst k c || existsb (fun br => mvp_nconst k br.(bbody)) brs
  | tUpA T _ f => mvp_nconst k T || mvp_nconst k f
  | _ => false
  end.

Section Gen2.
Context (lk : kername -> option global_decl) {nfl : mvp_nfl} (kn : kername).

Definition mvp_ntry_g (t : term) (c0 c : mvp_nc) : mvp_nc :=
  match mvp_nred lk (nc_seq c0 c) t with Some _ => mvp_nseq c0 c | None => c0 end.

Fixpoint mvp_nhead (t : term) : term :=
  match t with tApp _ _ _ _ _ f _ => mvp_nhead f | _ => t end.

(** The walk of the step for [ok] ([None]: no unfolding).  [sc]: the term
    is a match scrutinee (or the head part of one). *)
Fixpoint mvp_ngenk (ok : option kername) (sc : bool) (t : term) {struct t} : mvp_nc :=
  match t with
  | tApp na sA sB A B f a =>
    let unf := match ok, mvp_nhead f with
      | Some k, tConst k' _ => (k == k') && (sc || mvp_nmentions kn t)
      | _, _ => false end in
    let cf := match f with
      | tConst _ _ => if unf then nc_delta else nc_id
      | tLambda _ _ _ _ _ _ => mvp_ngenk ok false f
      | tApp _ _ _ _ _ _ _ | tCase _ _ _ _ => mvp_ngenk ok (sc || unf) f
      | _ => nc_id
      end in
    let c0 := mvp_nseq (match cf with nc_id => nc_id | _ => nc_fun cf end)
                       (match mvp_ngenk ok false a with nc_id => nc_id | ca => nc_arg ca end) in
    match mvp_nred lk c0 t with
    | Some (tApp _ _ _ _ _ (tUpA _ _ _) _) => mvp_ntry_g t c0 nc_upab
    | Some _ => mvp_ntry_g t c0 nc_beta
    | None => mvp_ntry_g t nc_id nc_beta
    end
  | tConst k' _ => match ok with Some k => if (k == k') && sc then
      (match mvp_nred lk nc_delta t with Some _ => nc_delta | None => nc_id end) else nc_id | None => nc_id end
  | tLambda _ _ _ _ _ b => match mvp_ngenk ok false b with nc_id => nc_id | c => nc_lam c end
  | tProd _ _ _ _ B => match mvp_ngenk ok false B with nc_id => nc_id | c => nc_cod c end
  | tUp _ _ A =>
    let c0 := match mvp_ngenk ok false A with nc_id => nc_id | c => nc_up c end in
    match mvp_nred lk c0 t with
    | Some (tUp _ _ (tInd i _ _)) =>
      let mi := match lk i.(inductive_mind) with
        | Some (InductiveDecl mdecl) => match mdecl.(ind_variance) with Some v => map mvp_is_irr v | None => [] end
        | _ => [] end in
      match mvp_nred lk (nc_seq c0 (nc_upind mi)) t with
      | Some _ => mvp_nseq c0 (nc_upind mi)
      | None => match mvp_nred lk (nc_seq c0 (nc_upinda false mi)) t with
        | Some _ => mvp_nseq c0 (nc_upinda false mi)
        | None => mvp_ntry_g t c0 (nc_upinda true mi) end end
    | _ => c0
    end
  | tCase _ _ c0 _ =>
    let c1 := match mvp_ngenk ok true c0 with nc_id => nc_id | c => nc_scrut c end in
    let c1 := match mvp_nred lk c1 t with Some _ => c1 | None => nc_id end in
    (match mvp_nred lk (nc_seq c1 nc_iota) t with
     | Some _ => mvp_nseq c1 nc_iota
     | None => mvp_ntry_g t c1 nc_iirr end)
  | tInd _ _ args =>
    let fix go n args :=
      match args with
      | [] => nc_id
      | a :: args => mvp_nseq (match mvp_ngenk ok false a with nc_id => nc_id | c => nc_ind n c end) (go (S n) args)
      end in
    let c := go 0 args in
    match mvp_nred lk c t with Some _ => c | None => nc_id end
  | _ => nc_id
  end.

(** One step of the walk after [c]. *)
Definition mvp_nstep (ok : option kername) (c : mvp_nc) (t : term) : mvp_nc :=
  match mvp_nred lk c t with
  | Some t1 => match ok with
    | Some k => if mvp_nconst k t1 then mvp_nseq c (mvp_ngenk ok false t1) else c
    | None => mvp_nseq c (mvp_ngenk ok false t1) end
  | None => c
  end.

Fixpoint mvp_ngen_env (ks : list kername) (c : mvp_nc) (t : term) : mvp_nc :=
  match ks with
  | [] => c
  | k :: ks => mvp_ngen_env ks (mvp_nstep (Some k) c t) t
  end.

Definition mvp_ngen_full (ks : list kername) (t : term) : mvp_nc :=
  let c := mvp_ngen_env ks (mvp_ngen_env ks (mvp_ngenk None false t) t) t in
  mvp_nstep None (mvp_nstep None (mvp_nstep None c t) t) t.

(** The table: every non-recursive field type that mentions [kn]. *)
Definition mvp_ngen_table_env (ks : list kername) (md : mutual_inductive_body) : list (term × mvp_nc) :=
  flat_map (fun b => flat_map (fun c => flat_map (fun d =>
      if mvp_nonrecb kn d.(decl_type) && mvp_nmentions kn d.(decl_type) then
        match mvp_ngen_full ks d.(decl_type) with nc_id => [] | cc => [(d.(decl_type), cc)] end
      else []) c.(cstr_args)) b.(ind_ctors)) md.(ind_bodies).
End Gen2.

(** The constants of an environment, newest first. *)
Definition mvp_env_consts (rest : global_declarations) : list kername :=
  flat_map (fun e => match e.2 with ConstantDecl _ => [e.1] | _ => [] end) rest.

Definition mvp_born_pre_env (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) :
  option mutual_inductive_body :=
  match mvp_zeta_block kn md with
  | Some md1 =>
    let lk := mvp_norm_lk rest kn md1 in
    mvp_norm_block_g mvp_nfl_on lk (mvp_ngen_table_env lk (nfl := mvp_nfl_on) kn (mvp_env_consts rest) md1) kn md1
  | None => None
  end.
