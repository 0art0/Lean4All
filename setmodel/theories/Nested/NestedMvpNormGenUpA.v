(** * Run 133 (G1): pushing an arity lift into a lambda, in the UNTRUSTED generator

    After the environment walk of [NestedMvpNormGen] has δβ-unfolded a
    whitelisted constant (e.g. [conv_predicate]), a field type can contain
    an arity lift of a function, [tUpA (Π x1..xk. s) s' (fun x1..xk => b)],
    at a position the certified reducer can reach.  The reducer already
    turns such a node into [fun x1..xk => tUp s s' b'] ([nc_eta], then
    [nc_upab] under the new binder, at each level, then [nc_beta]s under the
    final lift), but the generator of [NestedMvpNormGen] does not emit these
    steps.  This file adds them as a further walk on the reduct of the old
    certificate, followed by a closing environment walk ([mvp_ngen_full])
    that contracts the β redexes left under the lift.

    Like every generator, this file only PRODUCES a candidate table read by
    the certified pass [mvp_norm_block_g]; nothing here is trusted and
    nothing here is proved.  Every certificate is checked with [mvp_nred]
    on the term it was made for, and the old certificate is kept when the
    extended one does not apply.  The old generator and the old pre-pass
    [mvp_born_pre_env] are unchanged; the new pre-pass has a new name. *)
From Stdlib Require Import ssreflect ssrbool.
From MetaRocq.Utils Require Import utils.
From MetaRocq.Common Require Import config BasicAst Universes Environment.
From MetaRocq.PCUIC Require Import PCUICAst PCUICAstUtils.
From MetaRocq.SetModel Require Import NestedMvpUpInd NestedMvpNorm NestedMvpNormPass NestedMvpNormPassOn
  NestedMvpZeta NestedMvpNormGen.

(** The push at one arity lift whose arity is [T]: η, then the [nc_upab]
    step under the new binder; the lift that [nc_upab] leaves on the body
    is again an arity lift as long as the codomain is a product, and the
    step is repeated there.  Structural on [T] (one level per product). *)
Fixpoint mvp_upa_push (T : term) : mvp_nc :=
  match T with
  | tProd _ _ _ _ B =>
    nc_seq nc_eta (nc_lam (mvp_nseq nc_upab
      (match B with tProd _ _ _ _ _ => mvp_upa_push B | _ => nc_id end)))
  | _ => nc_id
  end.

(** The walk: an arity lift of a lambda is pushed; elsewhere the walk
    descends along the positions the certificate language can rewrite. *)
Fixpoint mvp_upa_walk (t : term) : mvp_nc :=
  match t with
  | tUpA T _ (tLambda _ _ _ _ _ _) => mvp_upa_push T
  | tApp _ _ _ _ _ f a =>
    mvp_nseq (match mvp_upa_walk f with nc_id => nc_id | c => nc_fun c end)
             (match mvp_upa_walk a with nc_id => nc_id | c => nc_arg c end)
  | tLambda _ _ _ _ _ b => match mvp_upa_walk b with nc_id => nc_id | c => nc_lam c end
  | tProd _ _ _ _ B => match mvp_upa_walk B with nc_id => nc_id | c => nc_cod c end
  | tUp _ _ A => match mvp_upa_walk A with nc_id => nc_id | c => nc_up c end
  | tInd _ _ args =>
    let fix go n args :=
      match args with
      | [] => nc_id
      | a :: args => mvp_nseq (match mvp_upa_walk a with nc_id => nc_id | c => nc_ind n c end) (go (S n) args)
      end in
    go 0 args
  | _ => nc_id
  end.

Section GenUpA.
Context (lk : kername -> option global_decl) {nfl : mvp_nfl} (kn : kername) (ks : list kername).

(** The old certificate, then the push on its reduct, then a closing
    environment walk; checked on the field type, else the old one. *)
Definition mvp_ngen_full_upa (t : term) : mvp_nc :=
  let c0 := mvp_ngen_full lk kn ks t in
  match mvp_nred lk c0 t with
  | Some t1 =>
    match mvp_upa_walk t1 with
    | nc_id => c0
    | c1 =>
      match mvp_nred lk c1 t1 with
      | Some t2 =>
        let c := mvp_nseq c0 (mvp_nseq c1 (mvp_ngen_full lk kn ks t2)) in
        match mvp_nred lk c t with Some _ => c | None => c0 end
      | None => c0
      end
    end
  | None => c0
  end.

(** The table: [mvp_ngen_table_env] with the extended certificates. *)
Definition mvp_ngen_table_env_upa (md : mutual_inductive_body) : list (term × mvp_nc) :=
  flat_map (fun b => flat_map (fun c => flat_map (fun d =>
      if mvp_nonrecb kn d.(decl_type) && mvp_nmentions kn d.(decl_type) then
        match mvp_ngen_full_upa d.(decl_type) with nc_id => [] | cc => [(d.(decl_type), cc)] end
      else []) c.(cstr_args)) b.(ind_ctors)) md.(ind_bodies).
End GenUpA.

(** The pre-pass of the born route with the extended table (twin of
    [mvp_born_pre_env]; same certified pass, other candidate table). *)
Definition mvp_born_pre_env_upa (rest : global_declarations) (kn : kername) (md : mutual_inductive_body) :
  option mutual_inductive_body :=
  match mvp_zeta_block kn md with
  | Some md1 =>
    let lk := mvp_norm_lk rest kn md1 in
    mvp_norm_block_g mvp_nfl_on lk (mvp_ngen_table_env_upa lk (nfl := mvp_nfl_on) kn (mvp_env_consts rest) md1) kn md1
  | None => None
  end.
