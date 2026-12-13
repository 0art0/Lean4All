(* Distributed under the terms of the MIT license. *)
(** * Lean exports: syntax

    The records of the lean4export 3.1 NDJSON format
    ([format_ndjson.md], [Export.lean] and [Export/Parse.lean] of
    lean4export 3.1), one constructor per record, with the ids of the
    file: a record refers to names, levels and expressions by their ids
    and resolving them is the job of the translator.  [LeanFormat] reads
    and prints these records.

    - Tables: names ([in]), levels ([il]) and expressions ([ie]).  Name id
      0 is the anonymous name and level id 0 the level zero; they are
      implicit, so a name or level record has an id >= 1.  Expression ids
      start at 0.
    - [LEMData data e]: the metadata are kept as the raw members of the
      [data] object (lean4export prints them only with [--export-mdata]).
    - [LENat s]: the decimal digits of a natural number literal.
    - [lf_meta]: the members of the [meta] object of the first line.

    [lean_wf f] is what a file must satisfy besides its syntax: the meta
    object has [format.version] 3.1.0 or 3.2.0 and no [format.dialect] key (a
    [rocq4all] file is not a Lean file); name and level ids are >= 1; ids
    are unique in each table, but need not be dense; every reference is
    to an id of the right table defined on an earlier line, or 0 for
    names and levels; a [natVal] is a nonempty sequence of decimal
    digits.  Everything else (duplicate declarations, the shape of
    inductive blocks, unsafe declarations, ...) is left to the
    translator.  The id sets are [PositiveSet]s, so [lean_wf] runs in
    [O(n log n)] for [n] lines. *)
From Stdlib Require Import List NArith Bool MSetPositive.
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Export Require Import ExportJson ExportJsonCodec ExportMeta.
Import ListNotations.
Local Open Scope bs_scope.

(** ** Records *)

Inductive lname_rec : Set :=
| LNStr (pre : N) (s : string)
| LNNum (pre : N) (i : N).

Inductive llevel_rec : Set :=
| LLSucc (l : N)
| LLMax (a b : N)
| LLIMax (a b : N)
| LLParam (n : N).

Inductive binfo : Set := BDefault | BImplicit | BStrictImplicit | BInstImplicit.

Inductive lexpr_rec : Set :=
| LEBVar (n : N)
| LESort (l : N)
| LEConst (n : N) (us : list N)
| LEApp (f a : N)
| LELam (n ty body : N) (bi : binfo)
| LEPi (n ty body : N) (bi : binfo)
| LELet (n ty val body : N) (nondep : bool)
| LEProj (tn : N) (idx : N) (s : N)
| LENat (s : string)
| LEStr (s : string)
| LEMData (data : list (string * json)) (e : N).

Inductive hints : Set := HAbbrev | HOpaque | HRegular (n : N).
Inductive safety : Set := SUnsafe | SSafe | SPartial.

Record laxiom : Set := {
  ax_name : N; ax_levelParams : list N; ax_type : N; ax_isUnsafe : bool }.

Record ldef : Set := {
  def_name : N; def_levelParams : list N; def_type : N; def_value : N;
  def_hints : hints; def_safety : safety; def_all : list N; def_irreducible : bool }.

Record lthm : Set := {
  thm_name : N; thm_levelParams : list N; thm_type : N; thm_value : N; thm_all : list N }.

Record lopaque : Set := {
  op_name : N; op_levelParams : list N; op_type : N; op_value : N; op_isUnsafe : bool;
  op_all : list N }.

Inductive quot_kind : Set := QType | QCtor | QLift | QInd.

Record lquot : Set := {
  q_name : N; q_levelParams : list N; q_type : N; q_kind : quot_kind }.

(** Keep both wire layouts for printing. The translator checks elimination
    against the actual inductive and motive, independently of these flags. *)
Inductive inductive_flags : Set :=
| Flags31 (isReflexive : bool)
| Flags32 (hasEta hasLargeElim hasProjections isImpredicative isK : bool).

Record linductive_val : Set := {
  iv_name : N; iv_levelParams : list N; iv_type : N; iv_numParams : N; iv_numIndices : N;
  iv_all : list N; iv_ctors : list N; iv_numNested : N;
  iv_isRec : bool; iv_isUnsafe : bool; iv_flags : inductive_flags }.

Record lctor_val : Set := {
  cv_name : N; cv_levelParams : list N; cv_type : N; cv_induct : N; cv_cidx : N;
  cv_numParams : N; cv_numFields : N; cv_isUnsafe : bool }.

Record lrec_rule : Set := { rr_ctor : N; rr_nfields : N; rr_rhs : N }.

Record lrec_val : Set := {
  rv_name : N; rv_levelParams : list N; rv_type : N; rv_all : list N;
  rv_numParams : N; rv_numIndices : N; rv_numMotives : N; rv_numMinors : N;
  rv_rules : list lrec_rule; rv_k : bool; rv_isUnsafe : bool }.

Inductive ldecl : Set :=
| LAxiom (a : laxiom)
| LDef (d : ldef)
| LThm (t : lthm)
| LOpaque (o : lopaque)
| LQuot (q : lquot)
| LInductive (types : list linductive_val) (ctors : list lctor_val) (recs : list lrec_val).

Inductive lline : Set :=
| LName (id : N) (r : lname_rec)
| LLevel (id : N) (r : llevel_rec)
| LExpr (id : N) (r : lexpr_rec)
| LDecl (d : ldecl).

Record lfile : Set := { lf_meta : list (string * json); lf_lines : list lline }.

(** ** Well-formedness *)

Definition is_digit (b : Byte.byte) : bool :=
  let n := Byte.to_N b in (48 <=? n)%N && (n <=? 57)%N.

Fixpoint all_digits (s : string) : bool :=
  match s with
  | String.EmptyString => true
  | String.String b s => is_digit b && all_digits s
  end.

Definition is_decimal (s : string) : bool :=
  match s with
  | String.EmptyString => false
  | s => all_digits s
  end.

(** The ids defined so far, [n] stored as [n + 1]. *)
Record wf_state := { ws_names : PositiveSet.t; ws_levels : PositiveSet.t; ws_exprs : PositiveSet.t }.

Definition wf_init : wf_state := {| ws_names := PositiveSet.empty; ws_levels := PositiveSet.empty;
  ws_exprs := PositiveSet.empty |}.

Definition id_mem (n : N) (s : PositiveSet.t) : bool := PositiveSet.mem (N.succ_pos n) s.
Definition id_add (n : N) (s : PositiveSet.t) : PositiveSet.t := PositiveSet.add (N.succ_pos n) s.

Definition name_ok (st : wf_state) (n : N) : bool := (n =? 0)%N || id_mem n (ws_names st).
Definition level_ok (st : wf_state) (l : N) : bool := (l =? 0)%N || id_mem l (ws_levels st).
Definition expr_ok (st : wf_state) (e : N) : bool := id_mem e (ws_exprs st).
Definition names_ok (st : wf_state) (ns : list N) : bool := forallb (name_ok st) ns.

Definition name_rec_wf (st : wf_state) (r : lname_rec) : bool :=
  match r with
  | LNStr pre _ | LNNum pre _ => name_ok st pre
  end.

Definition level_rec_wf (st : wf_state) (r : llevel_rec) : bool :=
  match r with
  | LLSucc l => level_ok st l
  | LLMax a b | LLIMax a b => level_ok st a && level_ok st b
  | LLParam n => name_ok st n
  end.

Definition expr_rec_wf (st : wf_state) (r : lexpr_rec) : bool :=
  match r with
  | LEBVar _ | LEStr _ => true
  | LESort l => level_ok st l
  | LEConst n us => name_ok st n && forallb (level_ok st) us
  | LEApp f a => expr_ok st f && expr_ok st a
  | LELam n ty body _ | LEPi n ty body _ => name_ok st n && expr_ok st ty && expr_ok st body
  | LELet n ty val body _ => name_ok st n && expr_ok st ty && expr_ok st val && expr_ok st body
  | LEProj tn _ s => name_ok st tn && expr_ok st s
  | LENat s => is_decimal s
  | LEMData _ e => expr_ok st e
  end.

Definition inductive_val_wf (st : wf_state) (v : linductive_val) : bool :=
  name_ok st (iv_name v) && names_ok st (iv_levelParams v) && expr_ok st (iv_type v)
  && names_ok st (iv_all v) && names_ok st (iv_ctors v).

Definition ctor_val_wf (st : wf_state) (v : lctor_val) : bool :=
  name_ok st (cv_name v) && names_ok st (cv_levelParams v) && expr_ok st (cv_type v)
  && name_ok st (cv_induct v).

Definition rec_rule_wf (st : wf_state) (r : lrec_rule) : bool :=
  name_ok st (rr_ctor r) && expr_ok st (rr_rhs r).

Definition rec_val_wf (st : wf_state) (v : lrec_val) : bool :=
  name_ok st (rv_name v) && names_ok st (rv_levelParams v) && expr_ok st (rv_type v)
  && names_ok st (rv_all v) && forallb (rec_rule_wf st) (rv_rules v).

Definition decl_wf (st : wf_state) (d : ldecl) : bool :=
  match d with
  | LAxiom a => name_ok st (ax_name a) && names_ok st (ax_levelParams a) && expr_ok st (ax_type a)
  | LDef d =>
    name_ok st (def_name d) && names_ok st (def_levelParams d) && expr_ok st (def_type d)
    && expr_ok st (def_value d) && names_ok st (def_all d)
  | LThm t =>
    name_ok st (thm_name t) && names_ok st (thm_levelParams t) && expr_ok st (thm_type t)
    && expr_ok st (thm_value t) && names_ok st (thm_all t)
  | LOpaque o =>
    name_ok st (op_name o) && names_ok st (op_levelParams o) && expr_ok st (op_type o)
    && expr_ok st (op_value o) && names_ok st (op_all o)
  | LQuot q => name_ok st (q_name q) && names_ok st (q_levelParams q) && expr_ok st (q_type q)
  | LInductive types ctors recs =>
    forallb (inductive_val_wf st) types && forallb (ctor_val_wf st) ctors
    && forallb (rec_val_wf st) recs
  end.

(** One line: its references are to earlier lines, its id is new. *)
Definition line_wf (st : wf_state) (l : lline) : option wf_state :=
  match l with
  | LName id r =>
    if negb (id =? 0)%N && negb (id_mem id (ws_names st)) && name_rec_wf st r
    then Some {| ws_names := id_add id (ws_names st); ws_levels := ws_levels st; ws_exprs := ws_exprs st |}
    else None
  | LLevel id r =>
    if negb (id =? 0)%N && negb (id_mem id (ws_levels st)) && level_rec_wf st r
    then Some {| ws_names := ws_names st; ws_levels := id_add id (ws_levels st); ws_exprs := ws_exprs st |}
    else None
  | LExpr id r =>
    if negb (id_mem id (ws_exprs st)) && expr_rec_wf st r
    then Some {| ws_names := ws_names st; ws_levels := ws_levels st; ws_exprs := id_add id (ws_exprs st) |}
    else None
  | LDecl d => if decl_wf st d then Some st else None
  end.

Fixpoint lines_wf (st : wf_state) (ls : list lline) : bool :=
  match ls with
  | [] => true
  | l :: ls =>
    match line_wf st l with
    | Some st => lines_wf st ls
    | None => false
    end
  end.

(** [format.version] is ["3.1.0"] or ["3.2.0"] and there is no [format.dialect]. *)
Definition meta_wf (m : list (string * json)) : bool :=
  match meta_format m with
  | Some fmt =>
    match format_version fmt, format_dialect fmt with
    | Some v, None => String.eqb v "3.1.0" || String.eqb v "3.2.0"
    | _, _ => false
    end
  | None => false
  end.

(** A Lean file has no dialect (used for the disjointness of the two
    dialects). *)
Lemma meta_wf_no_dialect m : meta_wf m = true -> meta_has_dialect m = false.
Proof.
  unfold meta_wf, meta_has_dialect. destruct (meta_format m) as [fmt|]; [|reflexivity].
  destruct (format_version fmt), (format_dialect fmt); easy.
Qed.

Definition lean_wf (f : lfile) : bool := meta_wf (lf_meta f) && lines_wf wf_init (lf_lines f).
