(* Distributed under the terms of the MIT license. *)
(** * Lean exports: parsing and printing

    [parse_lean] reads a lean4export 3.1 or 3.2 NDJSON file into an [lfile]
    ([LeanAst]) and [print_lean] prints one back, as lean4export prints
    it: compact, with the keys of every object sorted (by the codecs of
    [ExportJsonCodec]), so that a file written by lean4export is printed
    back byte for byte (see [LeanTests]).

    - The first line is the meta line [{"meta":{...}}], an object with
      the single key [meta]; its members are kept as they are and printed
      as they were read.  A second meta line is an unknown record.
    - Name, level and expression records are objects with exactly two
      keys, the id key ([in], [il], [ie]) and the tag, in either order;
      declarations are objects with exactly one key, the tag.  Like
      lean4export's [Export/Parse.lean], any other top-level key set is
      an error, and unknown keys inside the object of a tag are ignored
      (the first occurrence of a key wins, as yojson's [List.assoc_opt]
      in the old OCaml importer does, whereas Lean's [Json] keeps the
      last).  Blank lines are skipped.
    - Leniency beyond lean4export's reader: whitespace around tokens and
      all JSON escapes ([ExportJson]), [natVal] as a JSON integer (stored
      as its decimal digits; printed as a string, as lean4export does),
      and a missing [isUnsafe] in [opaque] (read as [false], as
      lean4export's reader does).  A [natVal] string must be a nonempty
      sequence of decimal digits (Lean's [String.toNat?] also accepts
      [_] separators).
    - [parse_lean] fails unless the file is [lean_wf]: references to
      earlier ids only, no [format.dialect] in the meta object, ...

    Main results: [parse_print_lean], [parse_lean_wf] and
    [lean_parse_print_parse]; [parse_lean_meta] relates the first line
    to [ExportMeta]'s decoder.

    Extraction: the file is read one line at a time ([parse_items] is
    tail recursive, with the input as fuel as in [ExportJson]) and
    printed by the tail-recursive [print_lines]. *)
From Stdlib Require Import List NArith Bool Lia.
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Export Require Import ExportJson ExportJsonCodec ExportMeta LeanAst.
Import ListNotations.
Local Open Scope bs_scope.

(** ** Codecs *)

(** An exact codec from a section/retraction pair. *)
Definition mk_ljcodec {A} (e : A -> json) (d : json -> option A) (h : forall a, d (e a) = Some a) :
  ljcodec A :=
  mk_jcodec e d (fun b a (eq : b = a) => match eq in _ = a return d (e b) = Some a with eq_refl => h b end).

(** A field that is always printed and read as [dflt] when absent. *)
Lemma c_dfield_ext {A} (k : string) (c : ljcodec A) (dflt : A) b a kvs :
  b = a -> (forall k', In k' [k] -> assoc k' kvs = assoc k' [(k, jenc c b)]) ->
  fdec_ofield k (jdec c) dflt kvs = Some a.
Proof.
  intros <- hk. unfold fdec_ofield. rewrite (hk k (or_introl eq_refl)). cbn.
  rewrite string_eqb_refl. apply jenc_dec_eq.
Qed.

Definition c_dfield {A} (k : string) (c : ljcodec A) (dflt : A) : lfcodec A :=
  mk_fcodec [k] (fun a => [(k, jenc c a)]) (fdec_ofield k (jdec c) dflt) eq_refl
    (fun _ => sublist_refl [k]) (c_dfield_ext k c dflt).

(** [[a,b]]: exactly two numbers. *)
Definition c_N2 : ljcodec (N * N) :=
  mk_ljcodec (fun '(a, b) => JArr [JNum a; JNum b])
    (fun j => match j with JArr [JNum a; JNum b] => Some (a, b) | _ => None end)
    (fun '(a, b) => eq_refl).

(** The members of an object, as they are. *)
Definition c_members : ljcodec (list (string * json)) :=
  mk_ljcodec JObj (fun j => match j with JObj kvs => Some kvs | _ => None end) (fun _ => eq_refl).

(** A [natVal]: a string, or an integer read as its decimal digits. *)
Definition c_natval : ljcodec string :=
  mk_ljcodec JStr
    (fun j => match j with JStr s => Some s | JNum n => Some (print_N n String.EmptyString) | _ => None end)
    (fun _ => eq_refl).

Definition c_names : ljcodec (list N) := c_llist c_N.

(** *** Enumerations *)

Definition c_binfo : ljcodec binfo :=
  c_enum (fun bi => match bi with
                    | BDefault => "default" | BImplicit => "implicit"
                    | BStrictImplicit => "strictImplicit" | BInstImplicit => "instImplicit"
                    end)
    (fun s => if String.eqb s "default" then Some BDefault
              else if String.eqb s "implicit" then Some BImplicit
              else if String.eqb s "strictImplicit" then Some BStrictImplicit
              else if String.eqb s "instImplicit" then Some BInstImplicit
              else None)
    ltac:(intros []; reflexivity).

Definition c_safety : ljcodec safety :=
  c_enum (fun s => match s with SUnsafe => "unsafe" | SSafe => "safe" | SPartial => "partial" end)
    (fun s => if String.eqb s "unsafe" then Some SUnsafe
              else if String.eqb s "safe" then Some SSafe
              else if String.eqb s "partial" then Some SPartial
              else None)
    ltac:(intros []; reflexivity).

Definition c_quot_kind : ljcodec quot_kind :=
  c_enum (fun k => match k with QType => "type" | QCtor => "ctor" | QLift => "lift" | QInd => "ind" end)
    (fun s => if String.eqb s "type" then Some QType
              else if String.eqb s "ctor" then Some QCtor
              else if String.eqb s "lift" then Some QLift
              else if String.eqb s "ind" then Some QInd
              else None)
    ltac:(intros []; reflexivity).

(** ["abbrev"], ["opaque"] or [{"regular":n}]. *)
Definition c_hints : ljcodec hints :=
  mk_ljcodec
    (fun h => match h with
              | HAbbrev => JStr "abbrev" | HOpaque => JStr "opaque"
              | HRegular n => JObj [("regular", JNum n)]
              end)
    (fun j => match j with
              | JStr s => if String.eqb s "abbrev" then Some HAbbrev
                          else if String.eqb s "opaque" then Some HOpaque else None
              | JObj kvs => match assoc "regular" kvs with Some (JNum n) => Some (HRegular n) | _ => None end
              | _ => None
              end)
    ltac:(intros []; reflexivity).

(** *** Payloads of names and expressions

    Tuples follow the sorted order of the keys. *)

Definition c_name_str : ljcodec (N * string) :=
  c_object (c_lfpair (c_field "pre" c_N) (c_field "str" c_string) eq_refl).

Definition c_name_num : ljcodec (N * N) :=
  c_object (c_lfpair (c_field "i" c_N) (c_field "pre" c_N) eq_refl).

Definition c_const : ljcodec (N * list N) :=
  c_object (c_lfpair (c_field "name" c_N) (c_field "us" c_names) eq_refl).

Definition c_app : ljcodec (N * N) :=
  c_object (c_lfpair (c_field "arg" c_N) (c_field "fn" c_N) eq_refl).

Definition c_binder : ljcodec (binfo * (N * (N * N))) :=
  c_object (c_lfpair (c_field "binderInfo" c_binfo)
    (c_lfpair (c_field "body" c_N) (c_lfpair (c_field "name" c_N) (c_field "type" c_N) eq_refl) eq_refl)
    eq_refl).

Definition c_let : ljcodec (N * (N * (bool * (N * N)))) :=
  c_object (c_lfpair (c_field "body" c_N)
    (c_lfpair (c_field "name" c_N)
      (c_lfpair (c_field "nondep" c_bool) (c_lfpair (c_field "type" c_N) (c_field "value" c_N) eq_refl)
        eq_refl) eq_refl) eq_refl).

Definition c_proj : ljcodec (N * (N * N)) :=
  c_object (c_lfpair (c_field "idx" c_N) (c_lfpair (c_field "struct" c_N) (c_field "typeName" c_N) eq_refl)
    eq_refl).

Definition c_mdata : ljcodec (list (string * json) * N) :=
  c_object (c_lfpair (c_field "data" c_members) (c_field "expr" c_N) eq_refl).

(** *** Declarations *)

Definition c_axiom : ljcodec laxiom :=
  c_lview
    (c_object (c_lfpair (c_field "isUnsafe" c_bool)
      (c_lfpair (c_field "levelParams" c_names) (c_lfpair (c_field "name" c_N) (c_field "type" c_N) eq_refl)
        eq_refl) eq_refl))
    (fun a => (ax_isUnsafe a, (ax_levelParams a, (ax_name a, ax_type a))))
    (fun '(u, (lps, (n, t))) =>
       Some {| ax_name := n; ax_levelParams := lps; ax_type := t; ax_isUnsafe := u |})
    ltac:(intros []; reflexivity).

Definition c_def : ljcodec ldef :=
  c_lview
    (c_object (c_lfpair (c_lofield "irreducible" c_bool negb false ltac:(intros []; cbn; congruence))
      (c_lfpair (c_field "all" c_names)
      (c_lfpair (c_field "hints" c_hints)
        (c_lfpair (c_field "levelParams" c_names)
          (c_lfpair (c_field "name" c_N)
            (c_lfpair (c_field "safety" c_safety)
              (c_lfpair (c_field "type" c_N) (c_field "value" c_N) eq_refl) eq_refl) eq_refl) eq_refl)
        eq_refl) eq_refl) eq_refl))
    (fun d => (def_irreducible d, (def_all d, (def_hints d, (def_levelParams d, (def_name d, (def_safety d,
               (def_type d, def_value d))))))))
    (fun '(irr, (all, (h, (lps, (n, (s, (t, v))))))) =>
       Some {| def_name := n; def_levelParams := lps; def_type := t; def_value := v;
               def_hints := h; def_safety := s; def_all := all; def_irreducible := irr |})
    ltac:(intros []; reflexivity).

Definition c_thm : ljcodec lthm :=
  c_lview
    (c_object (c_lfpair (c_field "all" c_names)
      (c_lfpair (c_field "levelParams" c_names)
        (c_lfpair (c_field "name" c_N) (c_lfpair (c_field "type" c_N) (c_field "value" c_N) eq_refl) eq_refl)
        eq_refl) eq_refl))
    (fun t => (thm_all t, (thm_levelParams t, (thm_name t, (thm_type t, thm_value t)))))
    (fun '(all, (lps, (n, (t, v)))) =>
       Some {| thm_name := n; thm_levelParams := lps; thm_type := t; thm_value := v; thm_all := all |})
    ltac:(intros []; reflexivity).

Definition c_opaque : ljcodec lopaque :=
  c_lview
    (c_object (c_lfpair (c_field "all" c_names)
      (c_lfpair (c_dfield "isUnsafe" c_bool false)
        (c_lfpair (c_field "levelParams" c_names)
          (c_lfpair (c_field "name" c_N) (c_lfpair (c_field "type" c_N) (c_field "value" c_N) eq_refl)
            eq_refl) eq_refl) eq_refl) eq_refl))
    (fun o => (op_all o, (op_isUnsafe o, (op_levelParams o, (op_name o, (op_type o, op_value o))))))
    (fun '(all, (u, (lps, (n, (t, v))))) =>
       Some {| op_name := n; op_levelParams := lps; op_type := t; op_value := v; op_isUnsafe := u;
               op_all := all |})
    ltac:(intros []; reflexivity).

Definition c_quot : ljcodec lquot :=
  c_lview
    (c_object (c_lfpair (c_field "kind" c_quot_kind)
      (c_lfpair (c_field "levelParams" c_names) (c_lfpair (c_field "name" c_N) (c_field "type" c_N) eq_refl)
        eq_refl) eq_refl))
    (fun q => (q_kind q, (q_levelParams q, (q_name q, q_type q))))
    (fun '(k, (lps, (n, t))) => Some {| q_name := n; q_levelParams := lps; q_type := t; q_kind := k |})
    ltac:(intros []; reflexivity).

Definition c_inductive_fields31 :=
  c_object
    (c_lfpair (c_field "isReflexive" c_bool)
    (c_lfpair (c_field "all" c_names)
    (c_lfpair (c_field "ctors" c_names)
    (c_lfpair (c_field "isRec" c_bool)
    (c_lfpair (c_field "isUnsafe" c_bool)
    (c_lfpair (c_field "levelParams" c_names)
    (c_lfpair (c_field "name" c_N)
    (c_lfpair (c_field "numIndices" c_N)
    (c_lfpair (c_field "numNested" c_N)
    (c_lfpair (c_field "numParams" c_N) (c_field "type" c_N)
     eq_refl) eq_refl) eq_refl) eq_refl) eq_refl) eq_refl) eq_refl) eq_refl) eq_refl) eq_refl).

Definition c_inductive_fields32 :=
  c_object
    (c_lfpair (c_field "all" c_names)
    (c_lfpair (c_field "ctors" c_names)
    (c_lfpair (c_field "hasEta" c_bool)
    (c_lfpair (c_field "hasLargeElim" c_bool)
    (c_lfpair (c_field "hasProjections" c_bool)
    (c_lfpair (c_field "isImpredicative" c_bool)
    (c_lfpair (c_field "isK" c_bool)
    (c_lfpair (c_field "isRec" c_bool)
    (c_lfpair (c_field "isUnsafe" c_bool)
    (c_lfpair (c_field "levelParams" c_names)
    (c_lfpair (c_field "name" c_N)
    (c_lfpair (c_field "numIndices" c_N)
    (c_lfpair (c_field "numNested" c_N)
    (c_lfpair (c_field "numParams" c_N) (c_field "type" c_N)
     eq_refl) eq_refl) eq_refl) eq_refl) eq_refl) eq_refl) eq_refl) eq_refl) eq_refl) eq_refl) eq_refl) eq_refl) eq_refl) eq_refl).

Definition c_inductive_val : ljcodec linductive_val :=
  c_lview (c_lalt c_inductive_fields31 c_inductive_fields32
             ltac:(intros x; repeat match goal with p : (_ * _)%type |- _ => destruct p end; reflexivity))
    (fun v => match iv_flags v with
     | Flags31 refl => inl (refl, (iv_all v, (iv_ctors v, (iv_isRec v, (iv_isUnsafe v, (iv_levelParams v, (iv_name v, (iv_numIndices v, (iv_numNested v, (iv_numParams v, iv_type v))))))))))
     | Flags32 eta large projs imp isk => inr (iv_all v, (iv_ctors v, (eta, (large, (projs, (imp, (isk, (iv_isRec v, (iv_isUnsafe v, (iv_levelParams v, (iv_name v, (iv_numIndices v, (iv_numNested v, (iv_numParams v, iv_type v))))))))))))))
     end)
    (fun fields =>
      let mk all ctors recflag unsafe lps n ni nn np ty flags :=
        Some {| iv_name := n; iv_levelParams := lps; iv_type := ty;
          iv_numParams := np; iv_numIndices := ni; iv_all := all; iv_ctors := ctors;
          iv_numNested := nn; iv_isRec := recflag; iv_isUnsafe := unsafe; iv_flags := flags |} in
      match fields with
      | inl (refl, (all, (ctors, (recflag, (unsafe, (lps, (n, (ni, (nn, (np, ty)))))))))) =>
          mk all ctors recflag unsafe lps n ni nn np ty (Flags31 refl)
      | inr (all, (ctors, (eta, (large, (projs, (imp, (isk, (recflag, (unsafe, (lps, (n, (ni, (nn, (np, ty)))))))))))))) =>
          mk all ctors recflag unsafe lps n ni nn np ty (Flags32 eta large projs imp isk)
      end)
    ltac:(intros [? ? ? ? ? ? ? ? ? ? []]; reflexivity).

Definition c_ctor_val : ljcodec lctor_val :=
  c_lview
    (c_object (c_lfpair (c_field "cidx" c_N)
      (c_lfpair (c_field "induct" c_N)
        (c_lfpair (c_field "isUnsafe" c_bool)
          (c_lfpair (c_field "levelParams" c_names)
            (c_lfpair (c_field "name" c_N)
              (c_lfpair (c_field "numFields" c_N)
                (c_lfpair (c_field "numParams" c_N) (c_field "type" c_N) eq_refl)
                eq_refl) eq_refl) eq_refl) eq_refl) eq_refl) eq_refl))
    (fun v => (cv_cidx v, (cv_induct v, (cv_isUnsafe v, (cv_levelParams v, (cv_name v,
               (cv_numFields v, (cv_numParams v, cv_type v))))))))
    (fun '(cidx, (ind, (u, (lps, (n, (nf, (np, t))))))) =>
       Some {| cv_name := n; cv_levelParams := lps; cv_type := t; cv_induct := ind; cv_cidx := cidx;
               cv_numParams := np; cv_numFields := nf; cv_isUnsafe := u |})
    ltac:(intros []; reflexivity).

Definition c_rec_rule : ljcodec lrec_rule :=
  c_lview
    (c_object (c_lfpair (c_field "ctor" c_N) (c_lfpair (c_field "nfields" c_N) (c_field "rhs" c_N) eq_refl)
      eq_refl))
    (fun r => (rr_ctor r, (rr_nfields r, rr_rhs r)))
    (fun '(c, (nf, rhs)) => Some {| rr_ctor := c; rr_nfields := nf; rr_rhs := rhs |})
    ltac:(intros []; reflexivity).

Definition c_rec_val : ljcodec lrec_val :=
  c_lview
    (c_object (c_lfpair (c_field "all" c_names)
      (c_lfpair (c_field "isUnsafe" c_bool)
        (c_lfpair (c_field "k" c_bool)
          (c_lfpair (c_field "levelParams" c_names)
            (c_lfpair (c_field "name" c_N)
              (c_lfpair (c_field "numIndices" c_N)
                (c_lfpair (c_field "numMinors" c_N)
                  (c_lfpair (c_field "numMotives" c_N)
                    (c_lfpair (c_field "numParams" c_N)
                      (c_lfpair (c_field "rules" (c_llist c_rec_rule)) (c_field "type" c_N) eq_refl)
                      eq_refl) eq_refl) eq_refl) eq_refl) eq_refl) eq_refl) eq_refl) eq_refl) eq_refl))
    (fun v => (rv_all v, (rv_isUnsafe v, (rv_k v, (rv_levelParams v, (rv_name v, (rv_numIndices v,
               (rv_numMinors v, (rv_numMotives v, (rv_numParams v, (rv_rules v, rv_type v)))))))))))
    (fun '(all, (u, (k, (lps, (n, (ni, (nmin, (nmot, (np, (rules, t)))))))))) =>
       Some {| rv_name := n; rv_levelParams := lps; rv_type := t; rv_all := all; rv_numParams := np;
               rv_numIndices := ni; rv_numMotives := nmot; rv_numMinors := nmin; rv_rules := rules;
               rv_k := k; rv_isUnsafe := u |})
    ltac:(intros []; reflexivity).

Definition c_inductive : ljcodec (list lctor_val * (list lrec_val * list linductive_val)) :=
  c_object (c_lfpair (c_field "ctors" (c_llist c_ctor_val))
    (c_lfpair (c_field "recs" (c_llist c_rec_val)) (c_field "types" (c_llist c_inductive_val)) eq_refl)
    eq_refl).

(** ** Records: tag and payload *)

Definition enc_name_rec (r : lname_rec) : string * json :=
  match r with
  | LNStr pre s => ("str", jenc c_name_str (pre, s))
  | LNNum pre i => ("num", jenc c_name_num (i, pre))
  end.

Definition dec_name_rec (tag : string) (p : json) : option lname_rec :=
  if String.eqb tag "str" then option_map (fun '(pre, s) => LNStr pre s) (jdec c_name_str p)
  else if String.eqb tag "num" then option_map (fun '(i, pre) => LNNum pre i) (jdec c_name_num p)
  else None.

Definition enc_level_rec (r : llevel_rec) : string * json :=
  match r with
  | LLSucc l => ("succ", jenc c_N l)
  | LLMax a b => ("max", jenc c_N2 (a, b))
  | LLIMax a b => ("imax", jenc c_N2 (a, b))
  | LLParam n => ("param", jenc c_N n)
  end.

Definition dec_level_rec (tag : string) (p : json) : option llevel_rec :=
  if String.eqb tag "succ" then option_map LLSucc (jdec c_N p)
  else if String.eqb tag "max" then option_map (fun '(a, b) => LLMax a b) (jdec c_N2 p)
  else if String.eqb tag "imax" then option_map (fun '(a, b) => LLIMax a b) (jdec c_N2 p)
  else if String.eqb tag "param" then option_map LLParam (jdec c_N p)
  else None.

Definition enc_expr_rec (r : lexpr_rec) : string * json :=
  match r with
  | LEBVar n => ("bvar", jenc c_N n)
  | LESort l => ("sort", jenc c_N l)
  | LEConst n us => ("const", jenc c_const (n, us))
  | LEApp f a => ("app", jenc c_app (a, f))
  | LELam n ty body bi => ("lam", jenc c_binder (bi, (body, (n, ty))))
  | LEPi n ty body bi => ("forallE", jenc c_binder (bi, (body, (n, ty))))
  | LELet n ty val body nondep => ("letE", jenc c_let (body, (n, (nondep, (ty, val)))))
  | LEProj tn idx s => ("proj", jenc c_proj (idx, (s, tn)))
  | LENat s => ("natVal", jenc c_natval s)
  | LEStr s => ("strVal", jenc c_string s)
  | LEMData data e => ("mdata", jenc c_mdata (data, e))
  end.

Definition dec_expr_rec (tag : string) (p : json) : option lexpr_rec :=
  if String.eqb tag "bvar" then option_map LEBVar (jdec c_N p)
  else if String.eqb tag "sort" then option_map LESort (jdec c_N p)
  else if String.eqb tag "const" then option_map (fun '(n, us) => LEConst n us) (jdec c_const p)
  else if String.eqb tag "app" then option_map (fun '(a, f) => LEApp f a) (jdec c_app p)
  else if String.eqb tag "lam" then
    option_map (fun '(bi, (body, (n, ty))) => LELam n ty body bi) (jdec c_binder p)
  else if String.eqb tag "forallE" then
    option_map (fun '(bi, (body, (n, ty))) => LEPi n ty body bi) (jdec c_binder p)
  else if String.eqb tag "letE" then
    option_map (fun '(body, (n, (nondep, (ty, val)))) => LELet n ty val body nondep) (jdec c_let p)
  else if String.eqb tag "proj" then option_map (fun '(idx, (s, tn)) => LEProj tn idx s) (jdec c_proj p)
  else if String.eqb tag "natVal" then option_map LENat (jdec c_natval p)
  else if String.eqb tag "strVal" then option_map LEStr (jdec c_string p)
  else if String.eqb tag "mdata" then option_map (fun '(data, e) => LEMData data e) (jdec c_mdata p)
  else None.

Definition enc_decl (d : ldecl) : string * json :=
  match d with
  | LAxiom a => ("axiom", jenc c_axiom a)
  | LDef d => ("def", jenc c_def d)
  | LThm t => ("thm", jenc c_thm t)
  | LOpaque o => ("opaque", jenc c_opaque o)
  | LQuot q => ("quot", jenc c_quot q)
  | LInductive types ctors recs => ("inductive", jenc c_inductive (ctors, (recs, types)))
  end.

Definition dec_decl (tag : string) (p : json) : option ldecl :=
  if String.eqb tag "axiom" then option_map LAxiom (jdec c_axiom p)
  else if String.eqb tag "def" then option_map LDef (jdec c_def p)
  else if String.eqb tag "thm" then option_map LThm (jdec c_thm p)
  else if String.eqb tag "opaque" then option_map LOpaque (jdec c_opaque p)
  else if String.eqb tag "quot" then option_map LQuot (jdec c_quot p)
  else if String.eqb tag "inductive" then
    option_map (fun '(ctors, (recs, types)) => LInductive types ctors recs) (jdec c_inductive p)
  else None.

Lemma dec_name_rec_enc r : dec_name_rec (fst (enc_name_rec r)) (snd (enc_name_rec r)) = Some r.
Proof. destruct r; unfold dec_name_rec; cbn [fst snd enc_name_rec]; rewrite jenc_dec_eq; reflexivity. Qed.

Lemma dec_level_rec_enc r : dec_level_rec (fst (enc_level_rec r)) (snd (enc_level_rec r)) = Some r.
Proof. destruct r; unfold dec_level_rec; cbn [fst snd enc_level_rec]; rewrite jenc_dec_eq; reflexivity. Qed.

Lemma dec_expr_rec_enc r : dec_expr_rec (fst (enc_expr_rec r)) (snd (enc_expr_rec r)) = Some r.
Proof. destruct r; unfold dec_expr_rec; cbn [fst snd enc_expr_rec]; rewrite jenc_dec_eq; reflexivity. Qed.

Lemma dec_decl_enc d : dec_decl (fst (enc_decl d)) (snd (enc_decl d)) = Some d.
Proof. destruct d; unfold dec_decl; cbn [fst snd enc_decl]; rewrite jenc_dec_eq; reflexivity. Qed.

(** ** Lines *)

Definition is_id_key (k : string) : bool := String.eqb k "ie" || String.eqb k "il" || String.eqb k "in".

(** The id key and the tag, in key order. *)
Definition id_record (k : string) (id : N) (tp : string * json) : json :=
  let '(tag, p) := tp in
  match String.compare tag k with
  | Lt => JObj [(tag, p); (k, JNum id)]
  | _ => JObj [(k, JNum id); (tag, p)]
  end.

Definition jenc_line (l : lline) : json :=
  match l with
  | LName id r => id_record "in" id (enc_name_rec r)
  | LLevel id r => id_record "il" id (enc_level_rec r)
  | LExpr id r => id_record "ie" id (enc_expr_rec r)
  | LDecl d => let '(tag, p) := enc_decl d in JObj [(tag, p)]
  end.

Definition dec_record (k : string) (idv : json) (tag : string) (p : json) : option lline :=
  match idv with
  | JNum id =>
    if String.eqb k "in" then option_map (LName id) (dec_name_rec tag p)
    else if String.eqb k "il" then option_map (LLevel id) (dec_level_rec tag p)
    else if String.eqb k "ie" then option_map (LExpr id) (dec_expr_rec tag p)
    else None
  | _ => None
  end.

(** One key: a declaration; two keys: the id key and the tag, in either
    order. *)
Definition jdec_line (j : json) : option lline :=
  match j with
  | JObj [(tag, p)] => option_map LDecl (dec_decl tag p)
  | JObj [(k1, v1); (k2, v2)] => if is_id_key k2 then dec_record k2 v2 k1 v1 else dec_record k1 v1 k2 v2
  | _ => None
  end.

Lemma jdec_id_record k id tag p :
  is_id_key k = true -> is_id_key tag = false ->
  jdec_line (id_record k id (tag, p)) = dec_record k (JNum id) tag p.
Proof.
  intros hk ht. unfold id_record. destruct (String.compare tag k); cbn [jdec_line]; now rewrite ?hk, ?ht.
Qed.

Lemma jdec_jenc_line l : jdec_line (jenc_line l) = Some l.
Proof.
  destruct l as [id r|id r|id r|d]; cbn [jenc_line].
  - pose proof (dec_name_rec_enc r) as h. destruct (enc_name_rec r) as [tag p] eqn:e.
    rewrite jdec_id_record; [cbn in h |- *; now rewrite h|reflexivity|].
    destruct r; cbn in e; now inversion e.
  - pose proof (dec_level_rec_enc r) as h. destruct (enc_level_rec r) as [tag p] eqn:e.
    rewrite jdec_id_record; [cbn in h |- *; now rewrite h|reflexivity|].
    destruct r; cbn in e; now inversion e.
  - pose proof (dec_expr_rec_enc r) as h. destruct (enc_expr_rec r) as [tag p] eqn:e.
    rewrite jdec_id_record; [cbn in h |- *; now rewrite h|reflexivity|].
    destruct r; cbn in e; now inversion e.
  - pose proof (dec_decl_enc d) as h. destruct (enc_decl d) as [tag p]. cbn in h |- *. now rewrite h.
Qed.

(** The meta line: [jenc_meta] and [jdec_meta] of [ExportMeta]. *)

(** ** Files *)

(** The records after the meta line, one line at a time, skipping blank
    lines; [ticks] is fuel, one byte per line. *)
Fixpoint parse_items (ticks s : string) (acc : list lline) {struct ticks} : option (list lline) :=
  match skip_ws s with
  | String.EmptyString => Some (List.rev' acc)
  | s =>
    match ticks with
    | String.EmptyString => None
    | String.String _ ticks =>
      match parse_line s with
      | Some (j, s) =>
        match jdec_line j with
        | Some l => parse_items ticks s (l :: acc)
        | None => None
        end
      | None => None
      end
    end
  end.

(** The syntax, with a check [ok] of the meta members done before the
    records are read. *)
Definition parse_lean_with (ok : list (string * json) -> bool) (s : string) : option lfile :=
  match parse_line s with
  | Some (j, rest) =>
    match jdec_meta j with
    | Some m =>
      if ok m then option_map (fun ls => {| lf_meta := m; lf_lines := ls |}) (parse_items rest rest [])
      else None
    | None => None
    end
  | None => None
  end.

(** The syntax only. *)
Definition parse_lean_syntax (s : string) : option lfile := parse_lean_with (fun _ => true) s.

(** A file whose meta line is not [meta_wf] (wrong version, a dialect)
    fails before its records are read. *)
Definition parse_lean (s : string) : option lfile :=
  match parse_lean_with meta_wf s with
  | Some f => if lean_wf f then Some f else None
  | None => None
  end.

Definition print_lean (f : lfile) : string :=
  print_lines (jenc_meta (lf_meta f) :: map_tr jenc_line (lf_lines f)).

(** ** Round trip *)

Lemma parse_items_print ls ticks acc :
  String.length (fold_right print_line String.EmptyString (map jenc_line ls)) <= String.length ticks ->
  parse_items ticks (fold_right print_line String.EmptyString (map jenc_line ls)) acc =
  Some (List.rev acc ++ ls)%list.
Proof.
  induction ls as [|l ls ih] in ticks, acc |- *; intros hlen; cbn [fold_right map] in *.
  - destruct ticks; cbn -[List.rev']; rewrite rev'_rev, List.app_nil_r; reflexivity.
  - set (rest := fold_right print_line String.EmptyString (map jenc_line ls)) in *.
    pose proof (length_print_line (jenc_line l) rest) as hl.
    destruct ticks as [|x ticks]; [cbn in hlen; lia|].
    destruct (print_line_head (jenc_line l) rest) as (b & s & e & hb).
    cbn [parse_items]. rewrite e. cbn [skip_ws]. rewrite hb, <- e, parse_print_line, jdec_jenc_line.
    rewrite ih by (cbn in hlen; lia). cbn. now rewrite <- List.app_assoc.
Qed.

Lemma parse_print_lean_with ok f : ok (lf_meta f) = true -> parse_lean_with ok (print_lean f) = Some f.
Proof.
  destruct f as [m ls]. cbn [lf_meta]. intros hok. unfold parse_lean_with, print_lean. rewrite print_lines_spec.
  cbn [fold_right lf_meta lf_lines]. rewrite parse_print_line, jdec_jenc_meta, hok.
  rewrite map_tr_spec, parse_items_print by lia. reflexivity.
Qed.

Lemma parse_print_lean_syntax f : parse_lean_syntax (print_lean f) = Some f.
Proof. now apply parse_print_lean_with. Qed.

Theorem parse_print_lean f : lean_wf f = true -> parse_lean (print_lean f) = Some f.
Proof.
  intros h. unfold parse_lean. rewrite parse_print_lean_with, h; [reflexivity|].
  unfold lean_wf in h. now apply andb_prop in h as [-> _].
Qed.

Theorem parse_lean_wf s f : parse_lean s = Some f -> lean_wf f = true.
Proof.
  unfold parse_lean. destruct (parse_lean_with meta_wf s) as [f'|]; [|discriminate].
  destruct (lean_wf f') eqn:e; [|discriminate]. now intros [= <-].
Qed.

(** The first line of a Lean file is its meta line, as [ExportMeta]
    decodes it (so that dialect detection can read it alone). *)
Lemma parse_lean_meta s f : parse_lean s = Some f -> exists rest, parse_line s = Some (jenc_meta (lf_meta f), rest).
Proof.
  unfold parse_lean, parse_lean_with.
  destruct (parse_line s) as [[j rest]|]; [|discriminate].
  destruct (jdec_meta j) as [m|] eqn:hm; [|discriminate].
  destruct (meta_wf m); [|discriminate].
  destruct (parse_items rest rest []) as [ls|]; cbn; [|discriminate].
  destruct (lean_wf _); [|discriminate]. intros [= <-]. cbn.
  apply jdec_meta_inv in hm. subst. now exists rest.
Qed.

Corollary lean_parse_print_parse s f : parse_lean s = Some f -> parse_lean (print_lean f) = Some f.
Proof. intros h. now apply parse_print_lean, (parse_lean_wf s). Qed.
