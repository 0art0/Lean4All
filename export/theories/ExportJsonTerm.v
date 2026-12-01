(* Distributed under the terms of the MIT license. *)
(** * Export format: terms (JSON)

    A term is printed as lines of three tables, in the style of
    lean4export 3.1: names ([in]), levels ([il]) and expressions ([ie]).
    Every line refers to earlier lines of the right table by id; the
    printer emits the lines of the children before the line of a node
    (post-order), and the root of a term file is its last line.

<<
    {"in":i,"str":{"pre":p,"str":s}}  {"in":i,"num":{"i":n,"pre":p}}   name i = name p, then s or n
    {"il":i,"succ":l}  {"il":i,"max":[a,b]}  {"il":i,"param":n}        level lines (imax is refused)
    {"bvar":n,"ie":i}                                                    tRel n
    {"ie":i,"sort":l}                    tSort s, s <> sProp, l the level of the shifted sort
    {"ie":i,"prop":null}                 tSort sProp (Rocq-only)
    {"const":{"name":n,"us":[l..]},"ie":i}                               tConst
    {"app":{"arg":a,"fn":f},"ie":i}                                      binary application
    {"forallE":{"binderInfo":"default","body":b,"name":n,"relevance":r,"type":t},"ie":i}   tProd
    {"ie":i,"lam":{..same..}}                                            tLambda
    {"ie":i,"letE":{"body":b,"name":n,"nondep":false,"relevance":r,"type":t,"value":v}}    tLetIn
    {"ie":i,"proj":{"idx":k,"ind":j,"npars":p,"struct":c,"typeName":n}}                    tProj
    {"ie":i,"ind":{"idx":j,"name":n,"us":[l..]}}                         tInd (Rocq-only)
    {"construct":{"cidx":c,"idx":j,"name":n,"us":[l..]},"ie":i}          tConstruct (Rocq-only)
    {"cast":{"expr":e,"kind":k,"type":t},"ie":i}                         tCast (Rocq-only)
    {"case":{"branches":[{"body":b,"names":[B..]}],"ind":{"idx":j,"name":n},"npar":p,
             "pred":{"invert":null|[e..],"names":[B..],"params":[e..],"return":r,"us":[l..]},
             "relevance":r,"scrut":c},"ie":i}                            tCase (Rocq-only)
    {"fix":{"defs":[{"body":b,"name":n,"rarg":k,"relevance":r,"type":t}],"idx":k},"ie":i}  tFix, same for cofix
    {"floatLit":{"zero":false},"ie":i}                                  tFloat (+0.0)
    {"ie":i,"unsupported":null}                                          no parser accepts it
>>
    [B] is a binder [{"name":n,"relevance":r}]; [relevance] is absent for
    [Relevant] everywhere except in [case], where it is always printed.
    Names, levels, universes and sorts are encoded as in [ExportJsonAtoms]
    (a kername is a name with one [num] component, a binder name is
    [[]] (id 0) or [[str s]]; a universe is the [max] chain of its
    elements, unshifted in [us]; a sort is shifted by one [succ], [sSProp]
    being level 0).

    Applications are binary: [tApp f [a1; ..; an]] is the chain
    [app (.. (app f a1) ..) an], read back with [mkApp].  So that the
    chain is unique, [exportable] requires the head of an application not
    to be an application and the arguments to be nonempty.  A string
    literal [tStr] is a ["strLit"] record carrying its expansion.  [tVar],
    [tEvar] and [tArray] have no record: the total printer
    prints [{"ie":i,"unsupported":null}], which no parser accepts, and
    [print_term_file_checked] refuses them.  Conversely, every parsed term
    is exportable ([parse_term_file_exportable]).

    Every line is read with an exact top-level key set: [c_name_line] and
    [c_level_line] of [ExportJsonAtoms], and one [c_object_exact] per
    expression record, chosen by the key that is not ["ie"]
    ([c_expr_line]); inside the records, objects are lenient
    ([c_object]: order and unknown keys do not matter).  [binderInfo] and
    [nondep] accept every Lean value.

    The table of the parser ([table]) stores per name id the [lname], per
    level id the max-chain that [chain_step] computes (not the tree: a DAG
    of [max] lines would flatten exponentially) and per expression id the
    term.  Ids of each table must be strictly increasing (in particular
    fresh, and the ids of names and levels at least 1); the printer writes
    them dense.  The line step [parse_term_line] resolves the references
    of a record through the table ([expr_step]).

    The printer ([print_term]) memoizes names (per prefix id and
    component) and levels (per [llevel] record, in buckets by the
    record's first id), so a kername or a universe used twice is printed
    once; expressions are not shared.  The
    printer state [wstate] holds the memo tables, the next ids and the
    output lines in reverse.

    Main results: [parse_print_term_file], [parse_term_file_exportable],
    [parse_print_term_file_checked].

    The line machinery ([run], [Runs], [prints]) is generic in the state
    of the line parser ([LineState]), so that the environments can add
    their own lines.  [run] reads one line at a time ([parse_line]); every
    printed line ends in a newline, so the lines of a printed block parse
    the same whatever follows them ([Runs]).

    Extraction: the run over the lines is tail recursive; a line is read
    by recursion in the nesting depth of its JSON value and in the length
    of the lists of one record (instances, parameters, branches, fixpoint
    bodies).  The printer recurses in the depth of the term and in the
    number of arguments of an application.  As with [c_nat], a number
    stored as a [nat] in the Ast ([tRel] indices, inductive and
    constructor indices, numbers of parameters, [rarg], fixpoint indices,
    and through [decode_kn] and [level_leaf] the [num] components of
    names) is converted to a unary [nat]: a malformed file with a huge
    number makes the parser allocate it.

    Ids must be strictly increasing, not only fresh, so that the root of
    a term file is the last line and the table needs no set of used ids.
    A record line is first read into [enode], whose references are ids,
    and then resolved through the table ([expr_step]).  The line step is
    on JSON values ([LineState.ls_step : S -> json -> option S]) and its
    law for term lines is an implication, so that a state can dispatch
    on the line freely. *)
From Stdlib Require Import List NArith Lia FMapPositive FMapAVL FMapFacts.
From Stdlib Require Import ZArith.
From Stdlib Require Uint63.
From Corelib Require Import FloatAxioms PrimInt63.
From Corelib Require PrimStringAxioms.
From MetaRocq.Utils Require Import bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes StringLit.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Export ExportJsonAtoms.
Import ListNotations.
Local Open Scope bs_scope.
Local Open Scope list_scope.

(** ** Exportable terms *)

Definition is_nil {A} (l : list A) : bool := match l with [] => true | _ => false end.

Fixpoint exportable (t : term) : bool :=
  match t with
  | tVar _ | tEvar _ _ | tArray _ _ _ _ => false
  | tStr _ _ x => exportable x
  | tRel _ | tSort _ | tConst _ _ | tInd _ _ | tConstruct _ _ _ | tNat _ _
  | tInt _ | tFloat _ | tString _ => true
  | tCast a _ b | tProd _ a b | tLambda _ a b => exportable a && exportable b
  | tLetIn _ a b c => exportable a && exportable b && exportable c
  | tApp f args => negb (isApp f) && negb (is_nil args) && exportable f && forallb exportable args
  | tCase _ p c brs =>
    forallb exportable p.(pparams) && exportable p.(preturn) &&
    match p.(pinvert) with None => true | Some l => forallb exportable l end &&
    exportable c && forallb (fun b => exportable b.(bbody)) brs
  | tProj _ c => exportable c
  | tFix mfix _ | tCoFix mfix _ =>
    forallb (fun d => exportable d.(dtype) && exportable d.(dbody)) mfix
  end.

(** A nested induction principle for Template terms (the one in the
    safechecker drags in PCUIC). *)
Definition option_Forall {A} (P : A -> Prop) (o : option (list A)) : Prop :=
  match o with None => True | Some l => Forall P l end.

Section TermInd.
  Context (P : term -> Prop).
  Context (hRel : forall n, P (tRel n))
    (hVar : forall i, P (tVar i))
    (hEvar : forall n l, Forall P l -> P (tEvar n l))
    (hSort : forall s, P (tSort s))
    (hCast : forall a k b, P a -> P b -> P (tCast a k b))
    (hProd : forall na a b, P a -> P b -> P (tProd na a b))
    (hLambda : forall na a b, P a -> P b -> P (tLambda na a b))
    (hLetIn : forall na a b c, P a -> P b -> P c -> P (tLetIn na a b c))
    (hApp : forall f args, P f -> Forall P args -> P (tApp f args))
    (hConst : forall kn u, P (tConst kn u))
    (hInd : forall i u, P (tInd i u))
    (hConstruct : forall i k u, P (tConstruct i k u))
    (hCase : forall ci p c brs, Forall P p.(pparams) -> P p.(preturn) ->
       option_Forall P p.(pinvert) -> P c -> Forall (fun b => P b.(bbody)) brs ->
       P (tCase ci p c brs))
    (hProj : forall p c, P c -> P (tProj p c))
    (hFix : forall mfix k, Forall (fun d => P d.(dtype) /\ P d.(dbody)) mfix -> P (tFix mfix k))
    (hCoFix : forall mfix k, Forall (fun d => P d.(dtype) /\ P d.(dbody)) mfix -> P (tCoFix mfix k))
    (hInt : forall i, P (tInt i))
    (hFloat : forall f, P (tFloat f))
    (hString : forall s, P (tString s))
    (hArray : forall u l d ty, Forall P l -> P d -> P ty -> P (tArray u l d ty))
    (hNat : forall ind value, P (tNat ind value))
    (hStr : forall n p x, P x -> P (tStr n p x)).

  Fixpoint term_export_ind (t : term) : P t :=
    let fix list_ind (l : list term) : Forall P l :=
      match l with
      | [] => Forall_nil _
      | x :: l => Forall_cons _ (term_export_ind x) (list_ind l)
      end in
    match t with
    | tRel n => hRel n
    | tVar i => hVar i
    | tEvar n l => hEvar n l (list_ind l)
    | tSort s => hSort s
    | tCast a k b => hCast a k b (term_export_ind a) (term_export_ind b)
    | tProd na a b => hProd na a b (term_export_ind a) (term_export_ind b)
    | tLambda na a b => hLambda na a b (term_export_ind a) (term_export_ind b)
    | tLetIn na a b c => hLetIn na a b c (term_export_ind a) (term_export_ind b) (term_export_ind c)
    | tApp f args => hApp f args (term_export_ind f) (list_ind args)
    | tConst kn u => hConst kn u
    | tInd i u => hInd i u
    | tConstruct i k u => hConstruct i k u
    | tCase ci p c brs =>
      hCase ci p c brs (list_ind p.(pparams)) (term_export_ind p.(preturn))
        (match p.(pinvert) as o return option_Forall P o with
         | None => I
         | Some l => list_ind l
         end)
        (term_export_ind c)
        ((fix brs_ind (brs : list (branch term)) : Forall (fun b => P b.(bbody)) brs :=
            match brs with
            | [] => Forall_nil _
            | b :: brs => Forall_cons _ (term_export_ind b.(bbody)) (brs_ind brs)
            end) brs)
    | tProj p c => hProj p c (term_export_ind c)
    | tFix mfix k =>
      hFix mfix k
        ((fix defs_ind (ds : mfixpoint term) : Forall (fun d => P d.(dtype) /\ P d.(dbody)) ds :=
            match ds with
            | [] => Forall_nil _
            | d :: ds => Forall_cons _ (conj (term_export_ind d.(dtype)) (term_export_ind d.(dbody))) (defs_ind ds)
            end) mfix)
    | tCoFix mfix k =>
      hCoFix mfix k
        ((fix defs_ind (ds : mfixpoint term) : Forall (fun d => P d.(dtype) /\ P d.(dbody)) ds :=
            match ds with
            | [] => Forall_nil _
            | d :: ds => Forall_cons _ (conj (term_export_ind d.(dtype)) (term_export_ind d.(dbody))) (defs_ind ds)
            end) mfix)
    | tInt i => hInt i
    | tFloat f => hFloat f
    | tString s => hString s
    | tArray u l d ty => hArray u l d ty (list_ind l) (term_export_ind d) (term_export_ind ty)
    | tNat ind value => hNat ind value
    | tStr n p x => hStr n p x (term_export_ind x)
    end.
End TermInd.

(** *** Binary applications *)

Lemma mkApp_not_app f a : isApp f = false -> mkApp f a = tApp f [a].
Proof. destruct f; try reflexivity. discriminate. Qed.

Lemma mkApp_app f args a : mkApp (tApp f args) a = tApp f (args ++ [a]).
Proof. reflexivity. Qed.

(** The chain of [mkApp]s of an exportable application. *)
Lemma fold_mkApp f args :
  isApp f = false -> is_nil args = false -> fold_left mkApp args f = tApp f args.
Proof.
  intros hf hn. destruct args as [|a args]; [discriminate|]. cbn [fold_left]. rewrite (mkApp_not_app f a hf).
  enough (forall pre, fold_left mkApp args (tApp f pre) = tApp f (pre ++ args)) as h by apply h.
  clear hn. induction args as [|b args ih]; intros pre; cbn [fold_left]; [now rewrite app_nil_r|].
  rewrite mkApp_app, ih, <- app_assoc. reflexivity.
Qed.

Lemma forallb_app_true {X} (g : X -> bool) l l' :
  forallb g l = true -> forallb g l' = true -> forallb g (l ++ l') = true.
Proof. intros h h'. rewrite forallb_app. now apply andb_true_intro. Qed.

Lemma exportable_tApp f args :
  exportable (tApp f args) = negb (isApp f) && negb (is_nil args) && exportable f && forallb exportable args.
Proof. reflexivity. Qed.

Lemma exportable_mkApp f a : exportable f = true -> exportable a = true -> exportable (mkApp f a) = true.
Proof.
  intros hf ha. destruct (isApp f) eqn:e.
  - destruct f as [| | | | | | | | |g args| | | | | | | | | | | | ]; try discriminate.
    rewrite mkApp_app, exportable_tApp. rewrite exportable_tApp in hf.
    apply andb_prop in hf as [hf hargs]. apply andb_prop in hf as [hf hg].
    apply andb_prop in hf as [hg' _]. rewrite hg', hg.
    replace (is_nil (args ++ [a])) with false by (now destruct args).
    cbn [negb andb]. apply forallb_app_true; [exact hargs|]. cbn [forallb]. now rewrite ha.
  - rewrite (mkApp_not_app f a e), exportable_tApp, e, hf. cbn [forallb negb is_nil andb]. now rewrite ha.
Qed.

(** ** Expression records

    One record of the [ie] table; the references are ids: [N] for
    expressions, names and levels.  [ebinder] is a binder name id with its
    relevance. *)

Definition ebinder : Set := N * relevance.

Record epred : Set := mk_epred {
  ep_invert : option (list N); ep_names : list ebinder; ep_params : list N;
  ep_return : N; ep_us : list N }.

Record ebranch : Set := mk_ebranch { eb_body : N; eb_names : list ebinder }.

Record edef : Set := mk_edef { ed_body : N; ed_name : ebinder; ed_rarg : N; ed_type : N }.

Inductive enode : Set :=
| EBVar (n : N)
| ESort (l : N)
| EProp
| EConst (n : N) (us : list N)
| EApp (f a : N)
| EForall (na : ebinder) (ty body : N)
| ELam (na : ebinder) (ty body : N)
| ELet (na : ebinder) (ty val body : N)
| EProj (tn ind npars idx c : N)
| EInd (n idx : N) (us : list N)
| EConstruct (n idx cidx : N) (us : list N)
| ECast (e : N) (k : cast_kind) (t : N)
| ECase (n idx npar : N) (r : relevance) (p : epred) (c : N) (brs : list ebranch)
| EFix (defs : list edef) (idx : N)
| ECoFix (defs : list edef) (idx : N)
| ENat (n idx value : N)
| EInt63 (i : PrimInt63.int)
| EFloat (f : PrimFloat.float)
| EPrimString (s : PrimString.string)
| EStr (names us payload : list N) (x : N)
| EUnsupported.

(** *** Payload codecs: the inner objects, lenient *)

Definition f_ebinder : lfcodec ebinder := c_lfpair (c_field "name" c_N) f_relevance eq_refl.
Definition c_ebinder : ljcodec ebinder := c_object f_ebinder.
Definition c_ids : ljcodec (list N) := c_llist c_N.

Definition c_const_p : ljcodec (N * list N) :=
  c_object (c_lfpair (c_field "name" c_N) (c_field "us" c_ids) eq_refl).

(** [(arg, fn)]. *)
Definition c_app_p : ljcodec (N * N) :=
  c_object (c_lfpair (c_field "arg" c_N) (c_field "fn" c_N) eq_refl).

(** [(binderInfo, (body, (binder, type)))]. *)
Definition c_bind_p : ljcodec (unit * (N * (ebinder * N))) :=
  c_object (c_lfpair (c_field "binderInfo" c_binder_info)
    (c_lfpair (c_field "body" c_N) (c_lfpair f_ebinder (c_field "type" c_N) eq_refl) eq_refl) eq_refl).

(** [(body, (binder, (nondep, (type, value))))]. *)
Definition c_let_p : ljcodec (N * (ebinder * (unit * (N * N)))) :=
  c_object (c_lfpair (c_field "body" c_N)
    (c_lfpair f_ebinder (c_lfpair (c_field "nondep" c_nondep)
      (c_lfpair (c_field "type" c_N) (c_field "value" c_N) eq_refl) eq_refl) eq_refl) eq_refl).

(** [(idx, (ind, (npars, (struct, typeName))))]. *)
Definition c_proj_p : ljcodec (N * (N * (N * (N * N)))) :=
  c_object (c_lfpair (c_field "idx" c_N) (c_lfpair (c_field "ind" c_N)
    (c_lfpair (c_field "npars" c_N) (c_lfpair (c_field "struct" c_N) (c_field "typeName" c_N)
      eq_refl) eq_refl) eq_refl) eq_refl).

(** [(idx, (name, us))]. *)
Definition c_ind_p : ljcodec (N * (N * list N)) :=
  c_object (c_lfpair (c_field "idx" c_N) (c_lfpair (c_field "name" c_N) (c_field "us" c_ids) eq_refl) eq_refl).

(** [(cidx, (idx, (name, us)))]. *)
Definition c_construct_p : ljcodec (N * (N * (N * list N))) :=
  c_object (c_lfpair (c_field "cidx" c_N) (c_lfpair (c_field "idx" c_N)
    (c_lfpair (c_field "name" c_N) (c_field "us" c_ids) eq_refl) eq_refl) eq_refl).

(** [(expr, (kind, type))]. *)
Definition c_cast_p : ljcodec (N * (cast_kind * N)) :=
  c_object (c_lfpair (c_field "expr" c_N) (c_lfpair (c_field "kind" c_cast_kind) (c_field "type" c_N) eq_refl)
    eq_refl).

Definition c_epred : ljcodec epred :=
  c_lview
    (c_object (c_lfpair (c_field "invert" (c_loption c_ids (fun _ => eq_refl)))
      (c_lfpair (c_field "names" (c_llist c_ebinder)) (c_lfpair (c_field "params" c_ids)
        (c_lfpair (c_field "return" c_N) (c_field "us" c_ids) eq_refl) eq_refl) eq_refl) eq_refl))
    (fun p => (ep_invert p, (ep_names p, (ep_params p, (ep_return p, ep_us p)))))
    (fun x => Some (mk_epred (fst x) (fst (snd x)) (fst (snd (snd x))) (fst (snd (snd (snd x))))
                     (snd (snd (snd (snd x))))))
    (fun p => match p with mk_epred _ _ _ _ _ => eq_refl end).

Definition c_ebranch : ljcodec ebranch :=
  c_lview (c_object (c_lfpair (c_field "body" c_N) (c_field "names" (c_llist c_ebinder)) eq_refl))
    (fun b => (eb_body b, eb_names b)) (fun x => Some (mk_ebranch (fst x) (snd x)))
    (fun b => match b with mk_ebranch _ _ => eq_refl end).

Definition c_edef : ljcodec edef :=
  c_lview (c_object (c_lfpair (c_field "body" c_N) (c_lfpair f_ebinder
      (c_lfpair (c_field "rarg" c_N) (c_field "type" c_N) eq_refl) eq_refl) eq_refl))
    (fun d => (ed_body d, (ed_name d, (ed_rarg d, ed_type d))))
    (fun x => Some (mk_edef (fst x) (fst (snd x)) (fst (snd (snd x))) (snd (snd (snd x)))))
    (fun d => match d with mk_edef _ _ _ _ => eq_refl end).

(** [((idx, name), npar)] for the keys [ind] and [npar]. *)
Definition c_case_ind : ljcodec (N * N) :=
  c_object (c_lfpair (c_field "idx" c_N) (c_field "name" c_N) eq_refl).

(** [(branches, (ind, (npar, (pred, (relevance, scrut)))))]. *)
Definition c_case_p : ljcodec (list ebranch * ((N * N) * (N * (epred * (relevance * N))))) :=
  c_object (c_lfpair (c_field "branches" (c_llist c_ebranch)) (c_lfpair (c_field "ind" c_case_ind)
    (c_lfpair (c_field "npar" c_N) (c_lfpair (c_field "pred" c_epred)
      (c_lfpair (c_field "relevance" c_relevance) (c_field "scrut" c_N) eq_refl) eq_refl) eq_refl) eq_refl)
    eq_refl).

(** [(defs, idx)]. *)
Definition c_fix_p : ljcodec (list edef * N) :=
  c_object (c_lfpair (c_field "defs" (c_llist c_edef)) (c_field "idx" c_N) eq_refl).

(** The JSON number codec stores naturals. A negative exponent is tagged
    with its positive magnitude. *)
Definition c_positive : ljcodec positive :=
  c_lview c_N Npos (fun n => match n with Npos p => Some p | N0 => None end)
    (fun _ => eq_refl).

Definition c_exponent : ljcodec Z.
Proof.
  refine (c_lview (c_lalt c_N (c_tagged "negative" c_positive) (fun _ => eq_refl))
    (fun z => match z with
              | Z0 => inl N0 | Zpos p => inl (Npos p) | Zneg p => inr p
              end)
    (fun e => Some (match e with
                   | inl N0 => Z0 | inl (Npos p) => Zpos p | inr p => Zneg p
                   end)) _).
  now destruct b.
Defined.

Definition c_float_finite : ljcodec (Z * (positive * bool)) :=
  c_object_exact (c_lfpair (c_field "exponent" c_exponent)
    (c_lfpair (c_field "mantissa" c_positive) (c_field "negative" c_bool) eq_refl) eq_refl).

Definition c_spec_float : ljcodec SpecFloat.spec_float.
Proof.
  refine (mk_jcodec
    (fun f => match f with
     | SpecFloat.S754_nan => JObj [("nan", JNull)]
     | SpecFloat.S754_zero s => JObj [("zero", JBool s)]
     | SpecFloat.S754_infinity s => JObj [("infinity", JBool s)]
     | SpecFloat.S754_finite s m e => JObj [("finite", jenc c_float_finite (e, (m, s)))]
     end)
    (fun j => match j with
     | JObj [("nan", JNull)] => Some SpecFloat.S754_nan
     | JObj [("zero", JBool s)] => Some (SpecFloat.S754_zero s)
     | JObj [("infinity", JBool s)] => Some (SpecFloat.S754_infinity s)
     | JObj [("finite", payload)] =>
         option_map (fun '(e, (m, s)) => SpecFloat.S754_finite s m e) (jdec c_float_finite payload)
     | _ => None
     end) _).
  intros b a <-. destruct b; cbv beta iota; try reflexivity.
  now rewrite jenc_dec_eq.
Defined.

Definition c_float : ljcodec PrimFloat.float.
Proof.
  refine (c_lview c_spec_float FloatOps.Prim2SF
    (fun f => if valid_binary f then Some (FloatOps.SF2Prim f) else None) _).
  intros f. now rewrite Prim2SF_valid, SF2Prim_Prim2SF.
Defined.

Definition c_uint63 : ljcodec PrimInt63.int.
Proof.
  refine (c_lview c_N (fun i => Z.to_N (Uint63.to_Z i))
    (fun n => if Z.ltb (Z.of_N n) Uint63.wB
              then Some (Uint63.of_Z (Z.of_N n)) else None) _).
  intro i.
  destruct (Uint63.to_Z_bounded i) as [nonnegative in_range].
  rewrite Z2N.id by exact nonnegative.
  apply Z.ltb_lt in in_range.
  now rewrite in_range, Uint63.of_to_Z.
Defined.

Definition prim_string_byte (i : PrimInt63.int) : bool :=
  PrimInt63.eqb (PrimInt63.land i 255%uint63) i.

Definition prim_string_bytes_valid (bytes : list PrimInt63.int) : bool :=
  forallb prim_string_byte bytes &&
  Z.leb (Z.of_nat (List.length bytes)) (Uint63.to_Z PrimString.max_length).

Definition c_prim_string : ljcodec PrimString.string.
Proof.
  refine (c_lview (c_llist c_uint63) PrimStringAxioms.to_list
    (fun bytes => if prim_string_bytes_valid bytes
      then Some (PrimStringAxioms.of_list bytes) else None) _).
  intro s.
  assert (bytes : forallb prim_string_byte (PrimStringAxioms.to_list s) = true).
  { apply forallb_forall.
    apply Forall_forall.
    pose proof (PrimStringAxioms.to_list_char63_valid s) as valid.
    induction valid as [|i l hi _ ih]; constructor; [|exact ih].
    unfold prim_string_byte. unfold PrimStringAxioms.char63_valid in hi.
    now rewrite hi, Uint63.eqb_refl. }
  assert (in_range : Z.leb (Z.of_nat (List.length (PrimStringAxioms.to_list s)))
    (Uint63.to_Z PrimString.max_length) = true).
  { apply Z.leb_le.
    pose proof (PrimStringAxioms.to_list_length s) as bound.
    apply Nat2Z.inj_le in bound.
    rewrite Z2Nat.id in bound by apply Uint63.to_Z_bounded.
    exact bound. }
  assert (valid : prim_string_bytes_valid (PrimStringAxioms.to_list s) = true).
  { unfold prim_string_bytes_valid. now apply andb_true_iff. }
  change ((if prim_string_bytes_valid (PrimStringAxioms.to_list s)
           then Some (PrimStringAxioms.of_list (PrimStringAxioms.to_list s))
           else None) = Some s).
  now rewrite valid, PrimStringAxioms.of_to_list.
Defined.

(** *** Expression lines: [{"ie":i, tag: payload}], exactly these two keys *)

Definition ie_line {A} (tag : string) (c : ljcodec A) (h : keys_sorted (merge_keys ["ie"] [tag]) = true) :
  ljcodec (N * A) :=
  c_object_exact (c_lfpair (c_field "ie" c_N) (c_field tag c) h).

Definition l_bvar := ie_line "bvar" c_N eq_refl.
Definition l_sort := ie_line "sort" c_N eq_refl.
Definition l_prop := ie_line "prop" c_unit eq_refl.
Definition l_const := ie_line "const" c_const_p eq_refl.
Definition l_app := ie_line "app" c_app_p eq_refl.
Definition l_forall := ie_line "forallE" c_bind_p eq_refl.
Definition l_lam := ie_line "lam" c_bind_p eq_refl.
Definition l_let := ie_line "letE" c_let_p eq_refl.
Definition l_proj := ie_line "proj" c_proj_p eq_refl.
Definition l_ind := ie_line "ind" c_ind_p eq_refl.
Definition l_construct := ie_line "construct" c_construct_p eq_refl.
Definition l_cast := ie_line "cast" c_cast_p eq_refl.
Definition l_case := ie_line "case" c_case_p eq_refl.
Definition l_fix := ie_line "fix" c_fix_p eq_refl.
Definition l_cofix := ie_line "cofix" c_fix_p eq_refl.
Definition c_nat_p : ljcodec (N * (N * N)) :=
  c_object (c_lfpair (c_field "idx" c_N)
    (c_lfpair (c_field "name" c_N) (c_field "value" c_N) eq_refl) eq_refl).
Definition l_nat := ie_line "natLit" c_nat_p eq_refl.
Definition l_int63 := ie_line "uint63Lit" c_uint63 eq_refl.
Definition l_float := ie_line "floatLit" c_float eq_refl.
Definition l_prim_string := ie_line "primStringLit" c_prim_string eq_refl.
(** A string literal: the String, Char and List blocks (name, index), the
    Nat block, [String.ofList] and [Char.ofNat] as nine ids, the List
    instance, the code points and the expansion. *)
Definition c_str_p : ljcodec (N * (list N * (list N * list N))) :=
  c_object (c_lfpair (c_field "expansion" c_N)
    (c_lfpair (c_field "names" c_ids) (c_lfpair (c_field "payload" c_ids) (c_field "us" c_ids) eq_refl)
      eq_refl) eq_refl).
Definition l_str := ie_line "strLit" c_str_p eq_refl.
Definition l_unsupported := ie_line "unsupported" c_unit eq_refl.

Definition jenc_expr_line (l : N * enode) : json :=
  let i := fst l in
  match snd l with
  | EBVar n => jenc l_bvar (i, n)
  | ESort s => jenc l_sort (i, s)
  | EProp => jenc l_prop (i, tt)
  | EConst n us => jenc l_const (i, (n, us))
  | EApp f a => jenc l_app (i, (a, f))
  | EForall na ty body => jenc l_forall (i, (tt, (body, (na, ty))))
  | ELam na ty body => jenc l_lam (i, (tt, (body, (na, ty))))
  | ELet na ty val body => jenc l_let (i, (body, (na, (tt, (ty, val)))))
  | EProj tn ind npars idx c => jenc l_proj (i, (idx, (ind, (npars, (c, tn)))))
  | EInd n idx us => jenc l_ind (i, (idx, (n, us)))
  | EConstruct n idx cidx us => jenc l_construct (i, (cidx, (idx, (n, us))))
  | ECast e k t => jenc l_cast (i, (e, (k, t)))
  | ECase n idx npar r p c brs => jenc l_case (i, (brs, ((idx, n), (npar, (p, (r, c))))))
  | EFix defs k => jenc l_fix (i, (defs, k))
  | ECoFix defs k => jenc l_cofix (i, (defs, k))
  | ENat n idx value => jenc l_nat (i, (idx, (n, value)))
  | EInt63 n => jenc l_int63 (i, n)
  | EFloat f => jenc l_float (i, f)
  | EPrimString s => jenc l_prim_string (i, s)
  | EStr ns us p x => jenc l_str (i, (x, (ns, (p, us))))
  | EUnsupported => jenc l_unsupported (i, tt)
  end.

(** The kind of an expression record. *)
Inductive etag : Set :=
  TgBVar | TgSort | TgProp | TgConst | TgApp | TgForall | TgLam | TgLet | TgProj | TgInd
| TgConstruct | TgCast | TgCase | TgFix | TgCoFix | TgNat | TgInt63 | TgFloat | TgPrimString | TgStr | TgUnsupported.

Definition etags : list (string * etag) :=
  [("bvar", TgBVar); ("sort", TgSort); ("prop", TgProp); ("const", TgConst); ("app", TgApp);
   ("forallE", TgForall); ("lam", TgLam); ("letE", TgLet); ("proj", TgProj); ("ind", TgInd);
   ("construct", TgConstruct); ("cast", TgCast); ("case", TgCase); ("fix", TgFix); ("cofix", TgCoFix);
   ("natLit", TgNat); ("uint63Lit", TgInt63); ("floatLit", TgFloat);
   ("primStringLit", TgPrimString); ("strLit", TgStr); ("unsupported", TgUnsupported)].

(** The key other than ["ie"] of a two-key object. *)
Definition expr_tag (kvs : list (string * json)) : option etag :=
  match kvs with
  | [(k1, _); (k2, _)] => enum_lookup etags (if String.eqb k1 "ie" then k2 else k1)
  | _ => None
  end.

Definition with_id {A} (f : A -> enode) (o : option (N * A)) : option (N * enode) :=
  match o with
  | Some (i, a) => Some (i, f a)
  | None => None
  end.

Definition dispatch (t : etag) (j : json) : option (N * enode) :=
  match t with
  | TgBVar => with_id EBVar (jdec l_bvar j)
  | TgSort => with_id ESort (jdec l_sort j)
  | TgProp => with_id (fun _ => EProp) (jdec l_prop j)
  | TgConst => with_id (fun x => EConst (fst x) (snd x)) (jdec l_const j)
  | TgApp => with_id (fun x => EApp (snd x) (fst x)) (jdec l_app j)
  | TgForall => with_id (fun x => EForall (fst (snd (snd x))) (snd (snd (snd x))) (fst (snd x))) (jdec l_forall j)
  | TgLam => with_id (fun x => ELam (fst (snd (snd x))) (snd (snd (snd x))) (fst (snd x))) (jdec l_lam j)
  | TgLet =>
    with_id (fun x => ELet (fst (snd x)) (fst (snd (snd (snd x)))) (snd (snd (snd (snd x)))) (fst x)) (jdec l_let j)
  | TgProj =>
    with_id (fun x => EProj (snd (snd (snd (snd x)))) (fst (snd x)) (fst (snd (snd x))) (fst x)
                        (fst (snd (snd (snd x))))) (jdec l_proj j)
  | TgInd => with_id (fun x => EInd (fst (snd x)) (fst x) (snd (snd x))) (jdec l_ind j)
  | TgConstruct =>
    with_id (fun x => EConstruct (fst (snd (snd x))) (fst (snd x)) (fst x) (snd (snd (snd x)))) (jdec l_construct j)
  | TgCast => with_id (fun x => ECast (fst x) (fst (snd x)) (snd (snd x))) (jdec l_cast j)
  | TgCase =>
    with_id (fun x => ECase (snd (fst (snd x))) (fst (fst (snd x))) (fst (snd (snd x)))
                        (fst (snd (snd (snd (snd x))))) (fst (snd (snd (snd x))))
                        (snd (snd (snd (snd (snd x))))) (fst x)) (jdec l_case j)
  | TgFix => with_id (fun x => EFix (fst x) (snd x)) (jdec l_fix j)
  | TgCoFix => with_id (fun x => ECoFix (fst x) (snd x)) (jdec l_cofix j)
  | TgNat => with_id (fun x => ENat (fst (snd x)) (fst x) (snd (snd x))) (jdec l_nat j)
  | TgInt63 => with_id EInt63 (jdec l_int63 j)
  | TgFloat => with_id EFloat (jdec l_float j)
  | TgPrimString => with_id EPrimString (jdec l_prim_string j)
  | TgStr => with_id (fun x => EStr (fst (snd x)) (snd (snd (snd x))) (fst (snd (snd x))) (fst x)) (jdec l_str j)
  | TgUnsupported => with_id (fun _ => EUnsupported) (jdec l_unsupported j)
  end.

Definition jdec_expr_line (j : json) : option (N * enode) :=
  match j with
  | JObj kvs =>
    match expr_tag kvs with
    | Some t => dispatch t j
    | None => None
    end
  | _ => None
  end.

Definition etag_of (e : enode) : etag :=
  match e with
  | EBVar _ => TgBVar | ESort _ => TgSort | EProp => TgProp | EConst _ _ => TgConst | EApp _ _ => TgApp
  | EForall _ _ _ => TgForall | ELam _ _ _ => TgLam | ELet _ _ _ _ => TgLet | EProj _ _ _ _ _ => TgProj
  | EInd _ _ _ => TgInd | EConstruct _ _ _ _ => TgConstruct | ECast _ _ _ => TgCast
  | ECase _ _ _ _ _ _ _ => TgCase | EFix _ _ => TgFix | ECoFix _ _ => TgCoFix | ENat _ _ _ => TgNat
  | EInt63 _ => TgInt63 | EFloat _ => TgFloat | EPrimString _ => TgPrimString | EStr _ _ _ _ => TgStr
  | EUnsupported => TgUnsupported
  end.

Lemma jdec_expr_line_dispatch l : jdec_expr_line (jenc_expr_line l) = dispatch (etag_of (snd l)) (jenc_expr_line l).
Proof. destruct l as [i []]; reflexivity. Qed.

Lemma expr_line_enc_dec l : jdec_expr_line (jenc_expr_line l) = Some l.
Proof.
  rewrite jdec_expr_line_dispatch. destruct l as [i e].
  destruct e; cbv beta iota delta [dispatch etag_of jenc_expr_line fst snd];
    rewrite jenc_dec_eq; reflexivity.
Qed.

(** [{"ie":i, tag: payload}]; the top-level key set
    is exact. *)
Definition c_expr_line : ljcodec (N * enode) :=
  mk_jcodec jenc_expr_line jdec_expr_line
    (fun b a (e : b = a) => eq_ind b (fun a => jdec_expr_line (jenc_expr_line b) = Some a) (expr_line_enc_dec b) a e).

(** *** Term lines *)

Inductive tline : Set :=
| TLName (i : N) (r : name_rec)
| TLLevel (i : N) (l : llevel)
| TLExpr (i : N) (e : enode).

Definition jenc_term_line (l : tline) : json :=
  match l with
  | TLName i r => jenc c_name_line (i, r)
  | TLLevel i l => jenc c_level_line (i, l)
  | TLExpr i e => jenc c_expr_line (i, e)
  end.

Definition has_key (k : string) (kvs : list (string * json)) : bool :=
  existsb (fun kv => String.eqb (fst kv) k) kvs.

(** The table is the key ["ie"], ["il"] or ["in"]; the record is then
    read with the exact codec of that table. *)
Definition jdec_term_line (j : json) : option tline :=
  match j with
  | JObj kvs =>
    if has_key "ie" kvs then
      match jdec c_expr_line j with Some (i, e) => Some (TLExpr i e) | None => None end
    else if has_key "il" kvs then
      match jdec c_level_line j with Some (i, l) => Some (TLLevel i l) | None => None end
    else if has_key "in" kvs then
      match jdec c_name_line j with Some (i, r) => Some (TLName i r) | None => None end
    else None
  | _ => None
  end.

Lemma expr_line_has_ie l : exists kvs, jenc_expr_line l = JObj kvs /\ has_key "ie" kvs = true.
Proof. destruct l as [i []]; eexists; split; reflexivity. Qed.

Lemma term_line_enc_dec l : jdec_term_line (jenc_term_line l) = Some l.
Proof.
  destruct l as [i r|i l|i e].
  - assert (jdec_term_line (jenc_term_line (TLName i r)) =
            match jdec c_name_line (jenc c_name_line (i, r)) with
            | Some (i, r) => Some (TLName i r) | None => None end) as ->.
    { destruct r as [p [s|n]]; reflexivity. }
    now rewrite jenc_dec_eq.
  - assert (jdec_term_line (jenc_term_line (TLLevel i l)) =
            match jdec c_level_line (jenc c_level_line (i, l)) with
            | Some (i, l) => Some (TLLevel i l) | None => None end) as ->.
    { destruct l; reflexivity. }
    now rewrite jenc_dec_eq.
  - destruct (expr_line_has_ie (i, e)) as (kvs & ek & hk). cbn [jenc_term_line jdec_term_line jenc c_expr_line].
    rewrite ek. unfold jdec_term_line. rewrite hk, <- ek. change (jdec_expr_line (jenc_expr_line (i, e))) with (jdec c_expr_line (jenc c_expr_line (i, e))).
    now rewrite jenc_dec_eq.
Qed.

Definition c_term_line : ljcodec tline :=
  mk_jcodec jenc_term_line jdec_term_line
    (fun b a (e : b = a) => eq_ind b (fun a => jdec_term_line (jenc_term_line b) = Some a) (term_line_enc_dec b) a e).

(** ** The table of the parser

    Per id: the [lname] of a name, the max-chain of a level, the term of
    an expression; id [0] is the anonymous name and the level zero.
    [tb_next_*] is one more than the last id of the table: ids are
    strictly increasing. *)

Record table := mk_table {
  tb_names : PositiveMap.t lname; tb_next_name : N;
  tb_levels : PositiveMap.t lchain; tb_next_level : N;
  tb_exprs : PositiveMap.t term; tb_next_expr : N }.

Definition empty_table : table :=
  mk_table (PositiveMap.empty _) 1 (PositiveMap.empty _) 1 (PositiveMap.empty _) 0.

Definition find_id {A} (m : PositiveMap.t A) (n : N) : option A := PositiveMap.find (N.succ_pos n) m.
Definition add_id {A} (n : N) (a : A) (m : PositiveMap.t A) : PositiveMap.t A := PositiveMap.add (N.succ_pos n) a m.

Lemma succ_pos_inj n m : N.succ_pos n = N.succ_pos m -> n = m.
Proof. intros e. apply N.succ_inj. rewrite <- !N.succ_pos_spec, e. reflexivity. Qed.

Lemma find_add_id {A} (m : PositiveMap.t A) i a n :
  find_id (add_id i a m) n = if N.eqb n i then Some a else find_id m n.
Proof.
  unfold find_id, add_id. destruct (N.eqb_spec n i) as [->|ne].
  - apply PositiveMap.gss.
  - apply PositiveMap.gso. intros e. now apply ne, succ_pos_inj.
Qed.

Lemma find_id_empty {A} n : find_id (PositiveMap.empty A) n = None.
Proof. apply PositiveMap.gempty. Qed.

Definition name_of (tb : table) (n : N) : option lname :=
  match n with
  | N0 => Some []
  | _ => find_id (tb_names tb) n
  end.

Definition chain_of (tb : table) (n : N) : option lchain :=
  match n with
  | N0 => Some [(Level.lzero, 0)]
  | _ => find_id (tb_levels tb) n
  end.

Definition expr_of (tb : table) (n : N) : option term := find_id (tb_exprs tb) n.

Definition add_name (tb : table) (i : N) (nm : lname) : table :=
  mk_table (add_id i nm (tb_names tb)) (N.succ i) (tb_levels tb) (tb_next_level tb) (tb_exprs tb) (tb_next_expr tb).

Definition add_level (tb : table) (i : N) (c : lchain) : table :=
  mk_table (tb_names tb) (tb_next_name tb) (add_id i c (tb_levels tb)) (N.succ i) (tb_exprs tb) (tb_next_expr tb).

Definition add_expr (tb : table) (i : N) (t : term) : table :=
  mk_table (tb_names tb) (tb_next_name tb) (tb_levels tb) (tb_next_level tb) (add_id i t (tb_exprs tb)) (N.succ i).

(** Ids from [tb_next_*] on are unbound; names and levels start at 1. *)
Definition table_wf (tb : table) : Prop :=
  (1 <= tb_next_name tb)%N /\ (1 <= tb_next_level tb)%N /\
  (forall n, (tb_next_name tb <= n)%N -> find_id (tb_names tb) n = None) /\
  (forall n, (tb_next_level tb <= n)%N -> find_id (tb_levels tb) n = None) /\
  (forall n, (tb_next_expr tb <= n)%N -> find_id (tb_exprs tb) n = None).

Definition table_ext (tb tb' : table) : Prop :=
  (forall n x, name_of tb n = Some x -> name_of tb' n = Some x) /\
  (forall n x, chain_of tb n = Some x -> chain_of tb' n = Some x) /\
  (forall n x, expr_of tb n = Some x -> expr_of tb' n = Some x).

Lemma table_ext_refl tb : table_ext tb tb.
Proof. repeat split; auto. Qed.

Lemma table_ext_trans tb1 tb2 tb3 : table_ext tb1 tb2 -> table_ext tb2 tb3 -> table_ext tb1 tb3.
Proof. intros (h1 & h2 & h3) (h1' & h2' & h3'). repeat split; auto. Qed.

Lemma empty_table_wf : table_wf empty_table.
Proof. repeat split; cbn; try lia; intros; apply find_id_empty. Qed.

Lemma name_of_add tb i nm n :
  i <> 0%N -> name_of (add_name tb i nm) n = if N.eqb n i then Some nm else name_of tb n.
Proof.
  intros hi. destruct n as [|p]; cbn [name_of add_name tb_names].
  - destruct (N.eqb_spec 0 i); [congruence|reflexivity].
  - apply find_add_id.
Qed.

Lemma chain_of_add tb i c n :
  i <> 0%N -> chain_of (add_level tb i c) n = if N.eqb n i then Some c else chain_of tb n.
Proof.
  intros hi. destruct n as [|p]; cbn [chain_of add_level tb_levels].
  - destruct (N.eqb_spec 0 i); [congruence|reflexivity].
  - apply find_add_id.
Qed.

Lemma expr_of_add tb i t n : expr_of (add_expr tb i t) n = if N.eqb n i then Some t else expr_of tb n.
Proof. apply find_add_id. Qed.

Lemma add_name_wf tb i nm :
  table_wf tb -> (tb_next_name tb <= i)%N -> table_wf (add_name tb i nm) /\ table_ext tb (add_name tb i nm).
Proof.
  intros (h1 & h2 & h3 & h4 & h5) hi. assert (i <> 0%N) as hi0 by lia. split.
  - repeat split; cbn [add_name tb_names tb_next_name tb_levels tb_next_level tb_exprs tb_next_expr]; auto; try lia.
    intros n hn. rewrite find_add_id. destruct (N.eqb_spec n i); [lia|]. apply h3. lia.
  - repeat split; auto. intros n x e. rewrite name_of_add by exact hi0.
    destruct (N.eqb_spec n i) as [->|]; [|exact e].
    destruct i as [|p]; [congruence|]. now rewrite (h3 (Npos p) ltac:(lia) : name_of tb (Npos p) = None) in e.
Qed.

Lemma add_level_wf tb i c :
  table_wf tb -> (tb_next_level tb <= i)%N -> table_wf (add_level tb i c) /\ table_ext tb (add_level tb i c).
Proof.
  intros (h1 & h2 & h3 & h4 & h5) hi. assert (i <> 0%N) as hi0 by lia. split.
  - repeat split; cbn [add_level tb_names tb_next_name tb_levels tb_next_level tb_exprs tb_next_expr]; auto; try lia.
    intros n hn. rewrite find_add_id. destruct (N.eqb_spec n i); [lia|]. apply h4. lia.
  - repeat split; auto. intros n x e. rewrite chain_of_add by exact hi0.
    destruct (N.eqb_spec n i) as [->|]; [|exact e].
    destruct i as [|p]; [congruence|]. now rewrite (h4 (Npos p) ltac:(lia) : chain_of tb (Npos p) = None) in e.
Qed.

Lemma add_expr_wf tb i t :
  table_wf tb -> (tb_next_expr tb <= i)%N -> table_wf (add_expr tb i t) /\ table_ext tb (add_expr tb i t).
Proof.
  intros (h1 & h2 & h3 & h4 & h5) hi. split.
  - repeat split; cbn [add_expr tb_names tb_next_name tb_levels tb_next_level tb_exprs tb_next_expr]; auto; try lia.
    intros n hn. rewrite find_add_id. destruct (N.eqb_spec n i); [lia|]. apply h5. lia.
  - repeat split; auto. intros n x e. rewrite expr_of_add.
    destruct (N.eqb_spec n i) as [->|]; [|exact e]. unfold expr_of in e. rewrite h5 in e by lia. discriminate.
Qed.

(** ** Resolving records through the table *)

Definition obind {A B} (o : option A) (f : A -> option B) : option B :=
  match o with
  | Some a => f a
  | None => None
  end.

Fixpoint traverse {A B} (f : A -> option B) (l : list A) : option (list B) :=
  match l with
  | [] => Some []
  | x :: l => obind (f x) (fun y => option_map (cons y) (traverse f l))
  end.

Definition kn_of (tb : table) (n : N) : option kername := obind (name_of tb n) decode_kn.

Definition ind_of (tb : table) (n idx : N) : option inductive :=
  option_map (fun kn => {| inductive_mind := kn; inductive_ind := N.to_nat idx |}) (kn_of tb n).

Definition binder_of (tb : table) (b : ebinder) : option aname :=
  obind (name_of tb (fst b))
    (fun nm => option_map (fun na => {| binder_name := na; binder_relevance := snd b |}) (decode_binder nm)).

Definition instance_of (tb : table) (us : list N) : option Instance.t :=
  traverse (universe_step (chain_of tb)) us.

Definition invert_of (tb : table) (o : option (list N)) : option (option (list term)) :=
  match o with
  | None => Some None
  | Some l => option_map Some (traverse (expr_of tb) l)
  end.

Definition pred_of (tb : table) (p : epred) : option (predicate term) :=
  obind (instance_of tb (ep_us p)) (fun u =>
  obind (traverse (expr_of tb) (ep_params p)) (fun ps =>
  obind (traverse (binder_of tb) (ep_names p)) (fun ctx =>
  obind (expr_of tb (ep_return p)) (fun r =>
  option_map (fun inv => {| puinst := u; pparams := ps; pcontext := ctx; preturn := r; pinvert := inv |})
    (invert_of tb (ep_invert p)))))).

Definition branch_of (tb : table) (b : ebranch) : option (branch term) :=
  obind (traverse (binder_of tb) (eb_names b)) (fun ctx =>
  option_map (fun bd => {| bcontext := ctx; bbody := bd |}) (expr_of tb (eb_body b))).

Definition def_of (tb : table) (d : edef) : option (def term) :=
  obind (binder_of tb (ed_name d)) (fun na =>
  obind (expr_of tb (ed_type d)) (fun ty =>
  option_map (fun bd => {| dname := na; dtype := ty; dbody := bd; rarg := N.to_nat (ed_rarg d) |})
    (expr_of tb (ed_body d)))).

(** The term of an expression record; [app] is [mkApp]. *)
Definition expr_step (tb : table) (e : enode) : option term :=
  match e with
  | EBVar n => Some (tRel (N.to_nat n))
  | ESort l => option_map tSort (sort_step (chain_of tb) l)
  | EProp => Some (tSort Sort.sProp)
  | EConst n us => obind (kn_of tb n) (fun kn => option_map (tConst kn) (instance_of tb us))
  | EApp f a => obind (expr_of tb f) (fun f => option_map (mkApp f) (expr_of tb a))
  | EForall na ty body =>
    obind (binder_of tb na) (fun na => obind (expr_of tb ty) (fun ty => option_map (tProd na ty) (expr_of tb body)))
  | ELam na ty body =>
    obind (binder_of tb na) (fun na => obind (expr_of tb ty) (fun ty => option_map (tLambda na ty) (expr_of tb body)))
  | ELet na ty val body =>
    obind (binder_of tb na) (fun na => obind (expr_of tb val) (fun v => obind (expr_of tb ty) (fun ty =>
      option_map (tLetIn na v ty) (expr_of tb body))))
  | EProj tn ind npars idx c =>
    obind (ind_of tb tn ind) (fun i =>
      option_map (tProj {| proj_ind := i; proj_npars := N.to_nat npars; proj_arg := N.to_nat idx |}) (expr_of tb c))
  | EInd n idx us => obind (ind_of tb n idx) (fun i => option_map (tInd i) (instance_of tb us))
  | EConstruct n idx cidx us =>
    obind (ind_of tb n idx) (fun i => option_map (tConstruct i (N.to_nat cidx)) (instance_of tb us))
  | ECast e k t => obind (expr_of tb e) (fun e => option_map (tCast e k) (expr_of tb t))
  | ECase n idx npar r p c brs =>
    obind (ind_of tb n idx) (fun i => obind (pred_of tb p) (fun p => obind (expr_of tb c) (fun c =>
      option_map (tCase {| ci_ind := i; ci_npar := N.to_nat npar; ci_relevance := r |} p c)
        (traverse (branch_of tb) brs))))
  | EFix defs k => option_map (fun ds => tFix ds (N.to_nat k)) (traverse (def_of tb) defs)
  | ECoFix defs k => option_map (fun ds => tCoFix ds (N.to_nat k)) (traverse (def_of tb) defs)
  | ENat n idx value => option_map (fun ind => tNat ind (NatLit.of_N value)) (ind_of tb n idx)
  | EInt63 n => Some (tInt n)
  | EFloat f => Some (tFloat f)
  | EPrimString s => Some (tString s)
  | EStr [ns; js; nc; jc; nl; jl; nn; no; nf] us p x =>
    obind (ind_of tb ns js) (fun si => obind (ind_of tb nc jc) (fun ci => obind (ind_of tb nl jl) (fun li =>
    obind (kn_of tb nn) (fun nat => obind (kn_of tb no) (fun ofl => obind (kn_of tb nf) (fun ofn =>
    obind (instance_of tb us) (fun u =>
    option_map (tStr {| sn_string := si; sn_char := ci; sn_list := li; sn_list_univ := u; sn_nat := nat;
                        sn_of_list := ofl; sn_of_nat := ofn |} (map NatLit.of_N p)) (expr_of tb x))))))))
  | EStr _ _ _ _ => None
  | EUnsupported => None
  end.

(** ** The line step

    The id must be at least [tb_next_*] (hence fresh, and at least 1 for
    names and levels), and every reference must resolve. *)
Definition tline_step (tb : table) (l : tline) : option table :=
  match l with
  | TLName i r =>
    if N.leb (tb_next_name tb) i then option_map (add_name tb i) (name_step (name_of tb) r) else None
  | TLLevel i l =>
    if N.leb (tb_next_level tb) i then option_map (add_level tb i) (chain_step (name_of tb) (chain_of tb) l)
    else None
  | TLExpr i e =>
    if N.leb (tb_next_expr tb) i then option_map (add_expr tb i) (expr_step tb e) else None
  end.

Definition parse_term_line (tb : table) (j : json) : option table :=
  match jdec c_term_line j with
  | Some l => tline_step tb l
  | None => None
  end.

Lemma parse_term_line_wf tb j tb' : table_wf tb -> parse_term_line tb j = Some tb' -> table_wf tb' /\ table_ext tb tb'.
Proof.
  unfold parse_term_line. destruct (jdec c_term_line j) as [[i r|i l|i e]|]; [| | |discriminate]; cbn [tline_step];
    intros hwf e'.
  - destruct (N.leb_spec (tb_next_name tb) i); [|discriminate].
    destruct (name_step _ r); [|discriminate]. injection e' as <-. now apply add_name_wf.
  - destruct (N.leb_spec (tb_next_level tb) i); [|discriminate].
    destruct (chain_step _ _ l); [|discriminate]. injection e' as <-. now apply add_level_wf.
  - destruct (N.leb_spec (tb_next_expr tb) i); [|discriminate].
    destruct (expr_step tb e); [|discriminate]. injection e' as <-. now apply add_expr_wf.
Qed.

(** ** The printer

    Names are memoized per prefix id and component, levels per record;
    the output is kept in reverse. *)

Module SMap := FMapAVL.Make StringOTOrig.
Module SMapF := FMapFacts.WFacts SMap.

(** Prefix id -> the ids of its children with a [str] component and with
    a [num] component. *)
Definition nmemo : Type := PositiveMap.t (SMap.t N * list (N * N)).

Fixpoint num_find (k : N) (l : list (N * N)) : option N :=
  match l with
  | [] => None
  | (k', i) :: l => if N.eqb k k' then Some i else num_find k l
  end.

Definition nmemo_find (m : nmemo) (p : N) (c : lcomp) : option N :=
  match PositiveMap.find (N.succ_pos p) m with
  | Some (strs, nums) =>
    match c with
    | LStr s => SMap.find s strs
    | LNum k => num_find k nums
    end
  | None => None
  end.

Definition nmemo_add (m : nmemo) (p : N) (c : lcomp) (i : N) : nmemo :=
  let '(strs, nums) :=
    match PositiveMap.find (N.succ_pos p) m with
    | Some v => v
    | None => (SMap.empty N, [])
    end in
  PositiveMap.add (N.succ_pos p)
    (match c with
     | LStr s => (SMap.add s i strs, nums)
     | LNum k => (strs, (k, i) :: nums)
     end) m.

Lemma nmemo_find_add m p c i p' c' :
  nmemo_find (nmemo_add m p c i) p' c' = if N.eqb p' p && lcomp_eqb c' c then Some i else nmemo_find m p' c'.
Proof.
  unfold nmemo_add, nmemo_find.
  destruct (PositiveMap.find (N.succ_pos p) m) as [[strs nums]|] eqn:ep; cbv beta iota zeta;
    (destruct (N.eqb_spec p' p) as [->|ne];
     [rewrite PositiveMap.gss; try rewrite ep
     |rewrite PositiveMap.gso by (intros e; now apply ne, succ_pos_inj); reflexivity]);
    destruct c as [s|k], c' as [s'|k']; cbn [lcomp_eqb num_find andb]; try reflexivity.
  all: destruct (String.eqb s' s) eqn:e;
    [apply string_eqb_spec in e as ->; apply SMapF.add_eq_o; reflexivity|].
  all: rewrite SMapF.add_neq_o by (intros ->; now rewrite string_eqb_refl in e); try reflexivity.
  all: apply SMapF.empty_o.
Qed.

(** Level records, in buckets by their first id, so that a lookup only
    compares the records that share it.  The first id is a level id for
    [succ], [max] and [imax] and a name id for [param]: the two id spaces
    share the buckets.  This is harmless, since a bucket is searched with
    [llevel_eqb], which compares the constructor too; it only puts e.g.
    [LSucc 3] and [LParam 3] in the same bucket. *)
Definition lmemo : Type := PositiveMap.t (list (llevel * N)).

Definition lbucket (l : llevel) : positive :=
  match l with
  | LSucc a | LMax a _ | LIMax a _ | LParam a => N.succ_pos a
  end.

Fixpoint lassoc (m : list (llevel * N)) (l : llevel) : option N :=
  match m with
  | [] => None
  | (l', i) :: m => if llevel_eqb l l' then Some i else lassoc m l
  end.

Definition lmemo_find (m : lmemo) (l : llevel) : option N :=
  match PositiveMap.find (lbucket l) m with
  | Some b => lassoc b l
  | None => None
  end.

Definition lmemo_add (m : lmemo) (l : llevel) (i : N) : lmemo :=
  let b := match PositiveMap.find (lbucket l) m with Some b => b | None => [] end in
  PositiveMap.add (lbucket l) ((l, i) :: b) m.

Lemma lmemo_find_add m l i l' :
  lmemo_find (lmemo_add m l i) l' = if llevel_eqb l' l then Some i else lmemo_find m l'.
Proof.
  unfold lmemo_find, lmemo_add.
  destruct (Pos.eqb_spec (lbucket l') (lbucket l)) as [e|ne].
  - rewrite e, PositiveMap.gss. cbn [lassoc].
    destruct (llevel_eqb l' l); [reflexivity|].
    now destruct (PositiveMap.find (lbucket l) m).
  - rewrite PositiveMap.gso by exact ne. destruct (llevel_eqb l' l) eqn:el; [|reflexivity].
    apply llevel_eqb_spec in el as ->. contradiction.
Qed.

Lemma lmemo_find_empty l : lmemo_find (PositiveMap.empty _) l = None.
Proof. unfold lmemo_find. now rewrite PositiveMap.gempty. Qed.

Record wstate := mk_wstate {
  w_names : nmemo; w_next_name : N;
  w_levels : lmemo; w_next_level : N;
  w_next_expr : N;
  w_out : list json }.

Definition empty_wstate : wstate := mk_wstate (PositiveMap.empty _) 1 (PositiveMap.empty _) 1 0 [].

Abbreviation W B := (wstate -> wstate * B).

(** A name record: its id from the memo, or a new line. *)
Definition emit_comp (r : name_rec) (ws : wstate) : wstate * N :=
  match nmemo_find (w_names ws) (fst r) (snd r) with
  | Some i => (ws, i)
  | None =>
    let i := w_next_name ws in
    (mk_wstate (nmemo_add (w_names ws) (fst r) (snd r) i) (N.succ i) (w_levels ws) (w_next_level ws)
       (w_next_expr ws) (jenc c_term_line (TLName i r) :: w_out ws), i)
  end.

Definition emit_llevel (l : llevel) (ws : wstate) : wstate * N :=
  match lmemo_find (w_levels ws) l with
  | Some i => (ws, i)
  | None =>
    let i := w_next_level ws in
    (mk_wstate (w_names ws) (w_next_name ws) (lmemo_add (w_levels ws) l i) (N.succ i)
       (w_next_expr ws) (jenc c_term_line (TLLevel i l) :: w_out ws), i)
  end.

Definition emit_enode (e : enode) (ws : wstate) : wstate * N :=
  let i := w_next_expr ws in
  (mk_wstate (w_names ws) (w_next_name ws) (w_levels ws) (w_next_level ws) (N.succ i)
     (jenc c_term_line (TLExpr i e) :: w_out ws), i).

(** Writer combinators. *)
Definition retW {X} (x : X) : W X := fun ws => (ws, x).

Definition pairW {X Y} (f : W X) (g : W Y) : W (X * Y) :=
  fun ws => let '(ws, x) := f ws in let '(ws, y) := g ws in (ws, (x, y)).

Definition mapW {X Y} (h : X -> Y) (f : W X) : W Y := fun ws => let '(ws, x) := f ws in (ws, h x).

Fixpoint listW {X Y} (f : X -> W Y) (l : list X) (ws : wstate) : wstate * list Y :=
  match l with
  | [] => (ws, [])
  | x :: l => let '(ws, y) := f x ws in let '(ws, ys) := listW f l ws in (ws, y :: ys)
  end.

Definition optW {X Y} (f : X -> W Y) (o : option X) : W (option Y) :=
  fun ws =>
    match o with
    | None => (ws, None)
    | Some x => let '(ws, y) := f x ws in (ws, Some y)
    end.

Definition bindE {X} (emit : X -> W N) (f : W X) : W N := fun ws => let '(ws, x) := f ws in emit x ws.

Definition emitN := bindE emit_comp.
Definition emitL := bindE emit_llevel.
Definition emitE := bindE emit_enode.

(** A name, component by component from the root. *)
Fixpoint name_chain (prev : W N) (l : lname) : W N :=
  match l with
  | [] => prev
  | c :: l => name_chain (emitN (mapW (fun p => (p, c)) prev)) l
  end.

Definition emit_name (l : lname) : W N := name_chain (retW 0%N) l.

(** A level, children first; zero is the id 0. *)
Fixpoint emit_ltree (t : ltree) : W N :=
  match t with
  | TZero => retW 0%N
  | TSucc t => emitL (mapW LSucc (emit_ltree t))
  | TMax a b => emitL (mapW (fun x => LMax (fst x) (snd x)) (pairW (emit_ltree a) (emit_ltree b)))
  | TIMax a b => emitL (mapW (fun x => LIMax (fst x) (snd x)) (pairW (emit_ltree a) (emit_ltree b)))
  | TParam n => emitL (mapW LParam (emit_name n))
  end.

Definition knW (kn : kername) : W N := emit_name (encode_kn kn).

Definition binderW (na : aname) : W ebinder :=
  mapW (fun n => (n, binder_relevance na)) (emit_name (encode_binder (binder_name na))).

Definition universeW (u : Universe.t) : W N := emit_ltree (ltree_of_universe u).

Definition instanceW (u : Instance.t) : W (list N) := listW universeW u.

(** [sProp] has no level: the Rocq-only record [prop]. *)
Definition sortW (s : sort) : W enode :=
  match ltree_of_sort s with
  | Some t => mapW ESort (emit_ltree t)
  | None => retW EProp
  end.

Definition predW {X} (f : X -> W N) (p : predicate X) : W epred :=
  mapW (fun x => {| ep_us := fst x; ep_params := fst (snd x); ep_names := fst (snd (snd x));
                    ep_return := fst (snd (snd (snd x))); ep_invert := snd (snd (snd (snd x))) |})
    (pairW (instanceW (puinst p)) (pairW (listW f (pparams p)) (pairW (listW binderW (pcontext p))
      (pairW (f (preturn p)) (optW (listW f) (pinvert p)))))).

Definition branchW {X} (f : X -> W N) (b : branch X) : W ebranch :=
  mapW (fun x => {| eb_names := fst x; eb_body := snd x |}) (pairW (listW binderW (bcontext b)) (f (bbody b))).

Definition defW {X} (f : X -> W N) (d : def X) : W edef :=
  mapW (fun x => {| ed_name := fst x; ed_type := fst (snd x); ed_body := snd (snd x);
                    ed_rarg := N.of_nat (rarg d) |})
    (pairW (binderW (dname d)) (pairW (f (dtype d)) (f (dbody d)))).

(** [tApp f [a1; ..; an]]: [app (.. (app f a1) ..) an]. *)
Fixpoint app_chain {X} (f : X -> W N) (prev : W N) (l : list X) : W N :=
  match l with
  | [] => prev
  | a :: l => app_chain f (emitE (mapW (fun x => EApp (fst x) (snd x)) (pairW prev (f a)))) l
  end.

(** Post-order: the children's lines, then the node's line; returns the
    id of the root. *)
Fixpoint print_term (t : term) : W N :=
  match t with
  | tRel n => emitE (retW (EBVar (N.of_nat n)))
  | tSort s => emitE (sortW s)
  | tCast a k b => emitE (mapW (fun x => ECast (fst x) k (snd x)) (pairW (print_term a) (print_term b)))
  | tProd na a b =>
    emitE (mapW (fun x => EForall (fst x) (fst (snd x)) (snd (snd x)))
             (pairW (binderW na) (pairW (print_term a) (print_term b))))
  | tLambda na a b =>
    emitE (mapW (fun x => ELam (fst x) (fst (snd x)) (snd (snd x)))
             (pairW (binderW na) (pairW (print_term a) (print_term b))))
  | tLetIn na a b c =>
    emitE (mapW (fun x => ELet (fst x) (fst (snd (snd x))) (fst (snd x)) (snd (snd (snd x))))
             (pairW (binderW na) (pairW (print_term a) (pairW (print_term b) (print_term c)))))
  | tApp f args => app_chain print_term (print_term f) args
  | tConst kn u => emitE (mapW (fun x => EConst (fst x) (snd x)) (pairW (knW kn) (instanceW u)))
  | tInd i u =>
    emitE (mapW (fun x => EInd (fst x) (N.of_nat (inductive_ind i)) (snd x))
             (pairW (knW (inductive_mind i)) (instanceW u)))
  | tConstruct i k u =>
    emitE (mapW (fun x => EConstruct (fst x) (N.of_nat (inductive_ind i)) (N.of_nat k) (snd x))
             (pairW (knW (inductive_mind i)) (instanceW u)))
  | tCase ci p c brs =>
    emitE (mapW (fun x => ECase (fst x) (N.of_nat (inductive_ind (ci_ind ci))) (N.of_nat (ci_npar ci))
                            (ci_relevance ci) (fst (snd x)) (fst (snd (snd x))) (snd (snd (snd x))))
             (pairW (knW (inductive_mind (ci_ind ci)))
                (pairW (predW print_term p) (pairW (print_term c) (listW (branchW print_term) brs)))))
  | tProj p c =>
    emitE (mapW (fun x => EProj (fst x) (N.of_nat (inductive_ind (proj_ind p))) (N.of_nat (proj_npars p))
                            (N.of_nat (proj_arg p)) (snd x))
             (pairW (knW (inductive_mind (proj_ind p))) (print_term c)))
  | tFix mfix k => emitE (mapW (fun ds => EFix ds (N.of_nat k)) (listW (defW print_term) mfix))
  | tCoFix mfix k => emitE (mapW (fun ds => ECoFix ds (N.of_nat k)) (listW (defW print_term) mfix))
  | tNat ind value => emitE (mapW (fun n => ENat n (N.of_nat ind.(inductive_ind)) (NatLit.to_N value)) (knW ind.(inductive_mind)))
  | tInt n => emitE (retW (EInt63 n))
  | tFloat f => emitE (retW (EFloat f))
  | tString s => emitE (retW (EPrimString s))
  | tStr n p x =>
    emitE (mapW (fun r => let '(ks, (kc, (kl, (kn, (ko, (kf, (us, i))))))) := r in
                   EStr [ks; N.of_nat n.(sn_string).(inductive_ind); kc; N.of_nat n.(sn_char).(inductive_ind);
                         kl; N.of_nat n.(sn_list).(inductive_ind); kn; ko; kf] us (map NatLit.to_N p) i)
             (pairW (knW n.(sn_string).(inductive_mind)) (pairW (knW n.(sn_char).(inductive_mind))
               (pairW (knW n.(sn_list).(inductive_mind)) (pairW (knW n.(sn_nat))
               (pairW (knW n.(sn_of_list)) (pairW (knW n.(sn_of_nat))
               (pairW (instanceW n.(sn_list_univ)) (print_term x)))))))))
  | tVar _ | tEvar _ _ | tArray _ _ _ _ => emitE (retW EUnsupported)
  end.

Lemma emitE_next f ws : w_next_expr (fst (emitE f ws)) = N.succ (snd (emitE f ws)).
Proof. unfold emitE, bindE. destruct (f ws). reflexivity. Qed.

Lemma app_chain_next {X} (f : X -> W N) l prev :
  (forall ws, w_next_expr (fst (prev ws)) = N.succ (snd (prev ws))) ->
  forall ws, w_next_expr (fst (app_chain f prev l ws)) = N.succ (snd (app_chain f prev l ws)).
Proof.
  induction l as [|a l ih] in prev |- *; intros hp; cbn [app_chain]; [exact hp|].
  apply ih. intros ws. apply emitE_next.
Qed.

Lemma print_term_next t ws : w_next_expr (fst (print_term t ws)) = N.succ (snd (print_term t ws)).
Proof.
  revert ws. induction t; intros ws; cbn [print_term]; try apply emitE_next.
  apply app_chain_next. exact IHt.
Qed.

(** ** Running line parsers *)

Lemma string_app_assoc (a b c : string) : String.append (String.append a b) c = String.append a (String.append b c).
Proof. induction a as [|x a ih]; cbn; [reflexivity|now rewrite ih]. Qed.

Lemma string_app_nil_r (a : string) : String.append a String.EmptyString = a.
Proof. induction a as [|x a ih]; cbn; [reflexivity|now rewrite ih]. Qed.

(** The lines of a list of records. *)
Definition lines (L : list json) : string := fold_right print_line String.EmptyString L.

Lemma lines_app L1 L2 : lines (L1 ++ L2) = String.append (lines L1) (lines L2).
Proof.
  induction L1 as [|j L1 ih]; cbn [lines fold_right List.app]; [reflexivity|].
  fold (lines (L1 ++ L2)) (lines L1). now rewrite ih, print_line_app.
Qed.

Section Lines.
  Context {S : Type} (step : S -> json -> option S).

  (** One line at a time; blank lines are skipped.  [ticks] is fuel, one
      byte per line, so the input itself is enough. *)
  Fixpoint run (ticks : string) (st : S) (s : string) {struct ticks} : option S :=
    match skip_ws s with
    | String.EmptyString => Some st
    | s =>
      match ticks with
      | String.EmptyString => None
      | String.String _ ticks =>
        match parse_line s with
        | Some (j, s) =>
          match step st j with
          | Some st => run ticks st s
          | None => None
          end
        | None => None
        end
      end
    end.

  (** [Runs st L st']: the lines [L] take the parser from [st] to [st'],
      whatever follows them, with one tick per byte of [L]. *)
  Definition Runs (st : S) (L : string) (st' : S) : Prop :=
    forall ticks rest, String.length L + String.length rest <= String.length ticks ->
    exists ticks', String.length rest <= String.length ticks' /\
      run ticks st (String.append L rest) = run ticks' st' rest.

  Lemma Runs_nil st : Runs st String.EmptyString st.
  Proof. intros ticks rest h. exists ticks. split; [cbn in h; lia|reflexivity]. Qed.

  Lemma Runs_app st1 L1 st2 L2 st3 : Runs st1 L1 st2 -> Runs st2 L2 st3 -> Runs st1 (String.append L1 L2) st3.
  Proof.
    intros h1 h2 ticks rest h. rewrite ExportJson.length_app in h. rewrite string_app_assoc.
    destruct (h1 ticks (String.append L2 rest)) as (t1 & ht1 & e1);
      [rewrite ExportJson.length_app; lia|].
    rewrite e1. rewrite ExportJson.length_app in ht1. apply h2. lia.
  Qed.

  Lemma Runs_line st j st' : step st j = Some st' -> Runs st (print_line j String.EmptyString) st'.
  Proof.
    intros hs ticks rest h. change (String.append (print_line j String.EmptyString) rest) with
      (String.append (print_line j String.EmptyString) rest).
    rewrite <- (print_line_app j String.EmptyString rest). cbn [String.append].
    pose proof (length_print_line j String.EmptyString) as hl.
    destruct ticks as [|x ticks]; [cbn in h, hl; lia|].
    exists ticks. split; [cbn in h; lia|].
    destruct (print_line_head j rest) as (b & s & e & hb).
    cbn [run]. rewrite e. cbn [skip_ws]. rewrite hb, <- e, parse_print_line, hs. reflexivity.
  Qed.

  Lemma Runs_run st L st' : Runs st L st' -> run L st L = Some st'.
  Proof.
    intros h. destruct (h L String.EmptyString) as (t & _ & e); [cbn; lia|].
    rewrite string_app_nil_r in e. rewrite e. destruct t; reflexivity.
  Qed.

  (** Invariants of the line step are invariants of [run]. *)
  Lemma run_inv (I : S -> Prop) :
    (forall st j st', I st -> step st j = Some st' -> I st') ->
    forall ticks st s st', I st -> run ticks st s = Some st' -> I st'.
  Proof.
    intros hstep ticks. induction ticks as [|x ticks ih]; intros st s st' hst e; cbn [run] in e;
      destruct (skip_ws s) as [|b s0]; try (now injection e as <-); try discriminate.
    destruct (parse_line (String.String b s0)) as [[j s1]|]; [|discriminate].
    destruct (step st j) as [st1|] eqn:es; [|discriminate].
    eapply ih; [|exact e]. eapply hstep; eassumption.
  Qed.
End Lines.

(** ** The printer specification *)

(** The memo tables agree with the table of the parser: a memoized name
    record stands for its prefix and component, a memoized level record
    for the chain it reads to. *)
Definition memo_ok (ws : wstate) (tb : table) : Prop :=
  (forall p c i, nmemo_find (w_names ws) p c = Some i ->
     exists pre, name_of tb p = Some pre /\ name_of tb i = Some (pre ++ [c])) /\
  (forall l i, lmemo_find (w_levels ws) l = Some i ->
     i <> 0%N /\ exists ch, chain_of tb i = Some ch /\ chain_step (name_of tb) (chain_of tb) l = Some ch).

(** The printer and the parser agree on the next ids, and the memo tables
    on what the ids stand for. *)
Definition wf (ws : wstate) (tb : table) : Prop :=
  tb_next_name tb = w_next_name ws /\ tb_next_level tb = w_next_level ws /\
  tb_next_expr tb = w_next_expr ws /\ table_wf tb /\ memo_ok ws tb.

Lemma chain_step_ext tb tb' l ch :
  table_ext tb tb' -> chain_step (name_of tb) (chain_of tb) l = Some ch ->
  chain_step (name_of tb') (chain_of tb') l = Some ch.
Proof.
  intros (hn & hc & _). destruct l as [a|a b|a b|n]; cbn [chain_step].
  - destruct (chain_of tb a) eqn:e; [|discriminate]. now rewrite (hc _ _ e).
  - unfold chain_max. destruct (chain_of tb a) eqn:e1, (chain_of tb b) eqn:e2; try discriminate.
    now rewrite (hc _ _ e1), (hc _ _ e2).
  - discriminate.
  - destruct (name_of tb n) eqn:e; [|discriminate]. now rewrite (hn _ _ e).
Qed.

Lemma memo_ok_ext ws tb tb' : table_ext tb tb' -> memo_ok ws tb -> memo_ok ws tb'.
Proof.
  intros hx (hn & hl). pose proof hx as (hxn & hxc & _). split.
  - intros p c i e. destruct (hn p c i e) as (pre & e1 & e2). exists pre. split; auto.
  - intros l i e. destruct (hl l i e) as (h0 & ch & e1 & e2). split; [exact h0|].
    exists ch. split; [auto|]. now apply (chain_step_ext tb).
Qed.

Lemma empty_wf : wf empty_wstate empty_table.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact empty_table_wf|].
  split; cbn.
  - intros p c i e. unfold nmemo_find in e. now rewrite PositiveMap.gempty in e.
  - intros l i e. now rewrite lmemo_find_empty in e.
Qed.

Lemma rev_append_app {X} (l1 l2 acc : list X) :
  List.rev_append (l1 ++ l2) acc = List.rev_append l2 (List.rev_append l1 acc).
Proof. rewrite !List.rev_append_rev, List.rev_app_distr, List.app_assoc. reflexivity. Qed.

(** The state of a line parser: it contains a table, and term lines only
    update that table. *)
Class LineState (S : Type) := {
  ls_table : S -> table;
  ls_update : S -> table -> S;
  ls_step : S -> json -> option S;
  ls_table_update : forall st tb, ls_table (ls_update st tb) = tb;
  ls_update_update : forall st tb tb', ls_update (ls_update st tb) tb' = ls_update st tb';
  ls_update_table : forall st, ls_update st (ls_table st) = st;
  ls_step_term : forall st j tb, parse_term_line (ls_table st) j = Some tb -> ls_step st j = Some (ls_update st tb) }.

Section Prints.
  Context {S : Type} {LS : LineState S}.
  Local Abbreviation tbl := ls_table.
  Local Abbreviation upd := ls_update.
  Local Abbreviation step := ls_step.
  Local Abbreviation tbl_upd := ls_table_update.
  Local Abbreviation upd_upd := ls_update_update.
  Local Abbreviation upd_tbl := ls_update_table.

  (** [prints R f a]: from any parser state that agrees with the printer
      state, the printer [f] emits lines [L] (and nothing else), the
      parser runs over [L] and only extends its table, the states agree
      again, and the printer's result [b] is related to [a] by [R] in
      every extension of the final table. *)
  Definition prints {B A} (R : table -> B -> A -> Prop) (f : W B) (a : A) : Prop :=
    forall ws st, wf ws (tbl st) ->
    exists L ws' b tb',
      f ws = (ws', b) /\ w_out ws' = List.rev_append L (w_out ws) /\
      Runs step st (lines L) (upd st tb') /\ wf ws' tb' /\
      table_ext (tbl st) tb' /\ (forall tb'', table_ext tb' tb'' -> R tb'' b a).

  Ltac split6 := split; [|split; [|split; [|split; [|split]]]].

  Lemma prints_ret {B A} (R : table -> B -> A -> Prop) b a :
    (forall tb, R tb b a) -> prints R (retW b) a.
  Proof.
    intros h ws st hwf. exists [], ws, b, (tbl st). split6; try reflexivity; auto.
    - rewrite upd_tbl. apply Runs_nil.
    - apply table_ext_refl.
  Qed.

  Lemma prints_weaken {B A A'} (R : table -> B -> A -> Prop) (R' : table -> B -> A' -> Prop) f a a' :
    prints R f a -> (forall tb b, R tb b a -> R' tb b a') -> prints R' f a'.
  Proof.
    intros hf hr ws st hwf. destruct (hf ws st hwf) as (L & ws' & b & tb' & e & o & r & w & x & hb).
    exists L, ws', b, tb'. split6; auto.
  Qed.

  Lemma prints_pair {B1 A1 B2 A2} (R1 : table -> B1 -> A1 -> Prop) (R2 : table -> B2 -> A2 -> Prop)
    f1 f2 a1 a2 :
    prints R1 f1 a1 -> prints R2 f2 a2 ->
    prints (fun tb => prod_rel (R1 tb) (R2 tb)) (pairW f1 f2) (a1, a2).
  Proof.
    intros h1 h2 ws st hwf.
    destruct (h1 ws st hwf) as (L1 & ws1 & b1 & tb1 & e1 & o1 & r1 & w1 & x1 & h1').
    destruct (h2 ws1 (upd st tb1)) as (L2 & ws2 & b2 & tb2 & e2 & o2 & r2 & w2 & x2 & h2');
      [now rewrite tbl_upd|].
    rewrite tbl_upd, upd_upd in *.
    exists (L1 ++ L2), ws2, (b1, b2), tb2. unfold pairW. rewrite e1, e2. split6; auto.
    - now rewrite o2, o1, rev_append_app.
    - rewrite lines_app. now apply Runs_app with (upd st tb1).
    - now apply table_ext_trans with tb1.
    - intros tb'' hext. split; cbn [fst snd]; [|now apply h2'].
      apply h1'. now apply table_ext_trans with tb2.
  Qed.

  Lemma prints_map {B A B' A'} (R : table -> B -> A -> Prop) (R' : table -> B' -> A' -> Prop)
    f (h : B -> B') a a' :
    prints R f a -> (forall tb b, R tb b a -> R' tb (h b) a') -> prints R' (mapW h f) a'.
  Proof.
    intros hf hr ws st hwf.
    destruct (hf ws st hwf) as (L & ws' & b & tb' & e & o & r & w & x & hb).
    exists L, ws', (h b), tb'. unfold mapW. rewrite e. split6; auto.
  Qed.

  Lemma prints_list {X B} (R : table -> B -> X -> Prop) (f : X -> W B) l :
    Forall (fun x => prints R (f x) x) l -> prints (fun tb => Forall2 (R tb)) (listW f l) l.
  Proof.
    induction 1 as [|x l hx hl ih].
    - apply prints_ret. constructor.
    - intros ws st hwf.
      destruct (prints_pair R (fun tb => Forall2 (R tb)) (f x) (listW f l) x l hx ih ws st hwf)
        as (L & ws' & b & tb' & e & o & r & w & ext & hb).
      exists L, ws', (fst b :: snd b), tb'. unfold pairW in e. cbn [listW].
      destruct (f x ws) as [ws1 y]. destruct (listW f l ws1) as [ws2 ys].
      injection e as <- <-. split6; auto.
      intros tb'' hext. destruct (hb tb'' hext) as [hy hys]. now constructor.
  Qed.

  Lemma prints_option {X B} (R : table -> B -> X -> Prop) (f : X -> W B) o :
    match o with None => True | Some x => prints R (f x) x end ->
    prints (fun tb => option_rel (R tb)) (optW f o) o.
  Proof.
    destruct o as [x|]; intros h.
    - intros ws st hwf. destruct (h ws st hwf) as (L & ws' & b & tb' & e & o & r & w & x' & hb).
      exists L, ws', (Some b), tb'. unfold optW. rewrite e. split6; auto.
    - apply prints_ret. now intros.
  Qed.

  (** One line: the parser takes it from [tb] to [tb']. *)
  Lemma Runs_term_line st tb j tb' :
    parse_term_line tb j = Some tb' -> Runs step (upd st tb) (print_line j String.EmptyString) (upd st tb').
  Proof.
    intros h. rewrite <- (upd_upd st tb tb'). apply Runs_line. apply ls_step_term. now rewrite tbl_upd.
  Qed.

  Lemma lines_one j : lines [j] = print_line j String.EmptyString.
  Proof. reflexivity. Qed.

  (** *** Emitting an expression, a name record, a level record *)

  Definition enode_rel (tb : table) (e : enode) (t : term) : Prop := expr_step tb e = Some t.
  Definition expr_rel (tb : table) (i : N) (t : term) : Prop := expr_of tb i = Some t.

  Lemma prints_emitE f t : prints enode_rel f t -> prints expr_rel (emitE f) t.
  Proof.
    intros hf ws st hwf.
    destruct (hf ws st hwf) as (L & ws1 & e & tb1 & ef & o & r & w1 & x & he).
    pose proof w1 as (n1 & n2 & n3 & twf & mo).
    set (i := w_next_expr ws1).
    destruct (add_expr_wf tb1 i t twf ltac:(unfold i; lia)) as [twf2 x2].
    exists (L ++ [jenc c_term_line (TLExpr i e)]), (fst (emit_enode e ws1)), i, (add_expr tb1 i t).
    unfold emitE, bindE. rewrite ef. split6.
    - reflexivity.
    - cbn [emit_enode fst w_out]. now rewrite rev_append_app, o.
    - rewrite lines_app, lines_one. apply Runs_app with (upd st tb1); [exact r|].
      apply Runs_term_line. unfold parse_term_line. rewrite jenc_dec_eq. cbn [tline_step].
      rewrite n3, N.leb_refl. unfold i. rewrite (he tb1 (table_ext_refl tb1)). reflexivity.
    - refine (conj n1 (conj n2 (conj _ (conj twf2 _)))); [reflexivity|now apply (memo_ok_ext ws1 tb1)].
    - now apply table_ext_trans with tb1.
    - intros tb'' hext. apply hext. unfold expr_rel. rewrite expr_of_add, N.eqb_refl. reflexivity.
  Qed.

  Definition name_rel (tb : table) (i : N) (nm : lname) : Prop := name_of tb i = Some nm.

  Lemma prints_emitN f nm :
    prints (fun tb r nm => name_step (name_of tb) r = Some nm) f nm -> prints name_rel (emitN f) nm.
  Proof.
    intros hf ws st hwf.
    destruct (hf ws st hwf) as (L & ws1 & r & tb1 & ef & o & rn & w1 & x & hr).
    pose proof w1 as (n1 & n2 & n3 & twf & mn & ml).
    specialize (hr tb1 (table_ext_refl tb1)) as hr1. unfold name_step in hr1.
    destruct (name_of tb1 (fst r)) as [pre|] eqn:ep; [|discriminate]. injection hr1 as <-.
    unfold emitN, bindE. rewrite ef. unfold emit_comp.
    destruct (nmemo_find (w_names ws1) (fst r) (snd r)) as [i|] eqn:em.
    - destruct (mn _ _ _ em) as (pre' & ep' & ei). rewrite ep in ep'. injection ep' as <-.
      exists L, ws1, i, tb1. split6; auto.
      intros tb'' hext. apply hext. exact ei.
    - set (i := w_next_name ws1).
      assert (i <> 0%N) as hi0 by (unfold i; destruct twf; lia).
      destruct (add_name_wf tb1 i (pre ++ [snd r]) twf ltac:(unfold i; lia)) as [twf2 x2].
      exists (L ++ [jenc c_term_line (TLName i r)]), (fst (emit_comp r ws1)), i, (add_name tb1 i (pre ++ [snd r])).
      unfold emit_comp. rewrite em. split6.
      + reflexivity.
      + cbn [fst w_out]. now rewrite rev_append_app, o.
      + rewrite lines_app, lines_one. apply Runs_app with (upd st tb1); [exact rn|].
        apply Runs_term_line. unfold parse_term_line. rewrite jenc_dec_eq. cbn [tline_step].
        rewrite n1, N.leb_refl. unfold name_step. rewrite ep. reflexivity.
      + refine (conj _ (conj n2 (conj n3 (conj twf2 _)))); [reflexivity|].
        * pose proof x2 as (xn & xc & xe). split; cbn [fst w_names w_levels].
          -- intros p c j e. rewrite nmemo_find_add in e.
             destruct (N.eqb_spec p (fst r)) as [->|]; cbn [andb] in e.
             ++ destruct (lcomp_eqb c (snd r)) eqn:ec.
                ** apply lcomp_eqb_spec in ec as ->. injection e as <-. exists pre. split; [now apply xn|].
                   rewrite name_of_add by exact hi0. now rewrite N.eqb_refl.
                ** destruct (mn _ _ _ e) as (q & e1 & e2). exists q. split; auto.
             ++ destruct (mn _ _ _ e) as (q & e1 & e2). exists q. split; auto.
          -- intros l j e. destruct (ml l j e) as (h0 & ch & e1 & e2). split; [exact h0|].
             exists ch. split; [auto|]. now apply (chain_step_ext tb1).
      + now apply table_ext_trans with tb1.
      + intros tb'' hext. apply hext. unfold name_rel. rewrite name_of_add by exact hi0. now rewrite N.eqb_refl.
  Qed.

  Lemma prints_emitL f ch :
    prints (fun tb l ch => chain_step (name_of tb) (chain_of tb) l = Some ch) f ch ->
    prints (fun tb i ch => chain_of tb i = Some ch /\ i <> 0%N) (emitL f) ch.
  Proof.
    intros hf ws st hwf.
    destruct (hf ws st hwf) as (L & ws1 & l & tb1 & ef & o & rn & w1 & x & hr).
    pose proof w1 as (n1 & n2 & n3 & twf & mn & ml).
    specialize (hr tb1 (table_ext_refl tb1)) as hr1.
    unfold emitL, bindE. rewrite ef. unfold emit_llevel.
    destruct (lmemo_find (w_levels ws1) l) as [i|] eqn:em.
    - destruct (ml _ _ em) as (h0 & ch' & ei & ec). rewrite hr1 in ec. injection ec as <-.
      exists L, ws1, i, tb1. split6; auto.
      intros tb'' hext. split; [|exact h0]. apply hext. exact ei.
    - set (i := w_next_level ws1).
      assert (i <> 0%N) as hi0 by (unfold i; destruct twf as (_ & ? & _); lia).
      destruct (add_level_wf tb1 i ch twf ltac:(unfold i; lia)) as [twf2 x2].
      exists (L ++ [jenc c_term_line (TLLevel i l)]), (fst (emit_llevel l ws1)), i, (add_level tb1 i ch).
      unfold emit_llevel. rewrite em. split6.
      + reflexivity.
      + cbn [fst w_out]. now rewrite rev_append_app, o.
      + rewrite lines_app, lines_one. apply Runs_app with (upd st tb1); [exact rn|].
        apply Runs_term_line. unfold parse_term_line. rewrite jenc_dec_eq. cbn [tline_step].
        rewrite n2, N.leb_refl, hr1. reflexivity.
      + refine (conj n1 (conj _ (conj n3 (conj twf2 _)))); [reflexivity|].
        * pose proof x2 as (xn & xc & xe). split; cbn [fst w_names w_levels].
          -- intros p c j e. destruct (mn _ _ _ e) as (q & e1 & e2). exists q. split; auto.
          -- intros l' j e. rewrite lmemo_find_add in e. destruct (llevel_eqb l' l) eqn:el.
             ++ apply llevel_eqb_spec in el as ->. injection e as <-. split; [exact hi0|].
                exists ch. split; [rewrite chain_of_add by exact hi0; now rewrite N.eqb_refl|].
                now apply (chain_step_ext tb1).
             ++ destruct (ml l' j e) as (h0 & ch' & e1 & e2). split; [exact h0|].
                exists ch'. split; [auto|]. now apply (chain_step_ext tb1).
      + now apply table_ext_trans with tb1.
      + intros tb'' hext. split; [|exact hi0]. apply hext. rewrite chain_of_add by exact hi0. now rewrite N.eqb_refl.
  Qed.

  (** *** Names, levels, universes, sorts *)

  Lemma prints_name_chain l : forall prev pre, prints name_rel prev pre -> prints name_rel (name_chain prev l) (pre ++ l).
  Proof.
    induction l as [|c l ih]; intros prev pre h; cbn [name_chain]; [now rewrite app_nil_r|].
    replace (pre ++ c :: l) with ((pre ++ [c]) ++ l) by now rewrite <- app_assoc.
    apply ih. apply prints_emitN. eapply prints_map; [exact h|].
    intros tb p hp. unfold name_step, name_rel in *. cbn [fst snd]. now rewrite hp.
  Qed.

  Lemma prints_name l : prints name_rel (emit_name l) l.
  Proof. apply (prints_name_chain l (retW 0%N) []). apply prints_ret. reflexivity. Qed.

  Definition level_rel (tb : table) (i : N) (t : ltree) : Prop :=
    chain_of tb i = chain_of_ltree t /\ (i = 0%N <-> t = TZero).

  Lemma prints_level_node f t ch :
    t <> TZero -> chain_of_ltree t = Some ch ->
    prints (fun tb l t => llevel_node_rel (name_of tb) (chain_of tb) l t) f t ->
    prints level_rel (emitL f) t.
  Proof.
    intros hz hc hf. eapply prints_weaken; [apply (prints_emitL f ch)|].
    - eapply prints_weaken; [exact hf|]. intros tb l hl. rewrite <- hc. now apply chain_step_tree.
    - intros tb i [e h0]. split; [now rewrite e, hc|]. split; intros; contradiction.
  Qed.

  Lemma prints_ltree t : chain_of_ltree t <> None -> prints level_rel (emit_ltree t) t.
  Proof.
    induction t as [|t ih|a iha b ihb|a iha b ihb|n]; intros hc; cbn [emit_ltree].
    - apply prints_ret. intros tb. split; [reflexivity|tauto].
    - destruct (chain_of_ltree (TSucc t)) as [ch|] eqn:e; [|contradiction].
      apply (prints_level_node _ _ ch); [discriminate|exact e|].
      eapply prints_map; [apply ih|].
      + cbn in e. now destruct (chain_of_ltree t).
      + intros tb a [ha _]. exact ha.
    - destruct (chain_of_ltree (TMax a b)) as [ch|] eqn:e; [|contradiction].
      cbn in e. unfold chain_max in e.
      destruct (chain_of_ltree a) eqn:ea, (chain_of_ltree b) eqn:eb; try discriminate.
      apply (prints_level_node _ _ ch); [discriminate|cbn; now rewrite ea, eb|].
      eapply (prints_map _ _ _ _ (a, b)); [apply prints_pair; [apply iha|apply ihb]; discriminate|].
      intros tb [i j] [[hi _] [hj _]]. cbn [fst snd llevel_node_rel] in *. now rewrite hi, hj.
    - contradiction.
    - destruct (chain_of_ltree (TParam n)) as [ch|] eqn:e; [|contradiction].
      apply (prints_level_node _ _ ch); [discriminate|exact e|].
      eapply prints_map; [apply prints_name|]. intros tb i hi. exact hi.
  Qed.

  Definition univ_rel (tb : table) (i : N) (u : Universe.t) : Prop := universe_step (chain_of tb) i = Some u.

  Lemma prints_universe u : prints univ_rel (universeW u) u.
  Proof.
    unfold universeW. pose proof (chain_of_ltree_chain _ (chain_of_universe_nonempty u)) as hc.
    eapply prints_weaken; [apply prints_ltree; unfold ltree_of_universe; now rewrite hc|].
    intros tb i [e _]. unfold univ_rel, universe_step. unfold ltree_of_universe in e. rewrite e, hc.
    apply universe_chain_roundtrip.
  Qed.

  Definition instance_rel (tb : table) (us : list N) (u : Instance.t) : Prop := instance_of tb us = Some u.

  Lemma traverse_Forall2 {X Y} (f : X -> option Y) l l' :
    Forall2 (fun x y => f x = Some y) l l' -> traverse f l = Some l'.
  Proof. induction 1 as [|x y l l' h _ ih]; cbn; [reflexivity|]. now rewrite h, ih. Qed.

  Lemma prints_instance u : prints instance_rel (instanceW u) u.
  Proof.
    eapply prints_weaken; [apply prints_list|].
    - apply Forall_forall. intros x _. apply prints_universe.
    - intros tb us h. now apply traverse_Forall2.
  Qed.

  Lemma prints_sort s : prints enode_rel (sortW s) (tSort s).
  Proof.
    unfold sortW. destruct (ltree_of_sort s) as [t|] eqn:e.
    - assert (s <> Sort.sProp) as hs by (intros ->; discriminate).
      destruct (sort_ltree_roundtrip s hs) as (t' & e' & hr). rewrite e in e'. injection e' as <-.
      assert (chain_of_ltree t <> None) as hc.
      { intros hn. destruct t; [cbn in hn; discriminate|..];
          cbn [sort_of_ltree] in hr; rewrite hn in hr; discriminate. }
      eapply prints_map; [now apply prints_ltree|].
      intros tb i [ei hz]. unfold enode_rel. cbn [expr_step]. now rewrite (sort_step_tree _ _ _ hz ei), hr.
    - destruct s; try discriminate. apply prints_ret. reflexivity.
  Qed.

  Definition kn_rel (tb : table) (i : N) (kn : kername) : Prop := kn_of tb i = Some kn.

  Lemma prints_kn kn : prints kn_rel (knW kn) kn.
  Proof.
    eapply prints_weaken; [apply prints_name|]. intros tb i h. unfold kn_rel, kn_of.
    unfold name_rel in h. rewrite h. apply decode_kn_encode_kn.
  Qed.

  Definition binder_rel (tb : table) (b : ebinder) (na : aname) : Prop := binder_of tb b = Some na.

  Lemma prints_binder na : prints binder_rel (binderW na) na.
  Proof.
    eapply prints_map; [apply prints_name|]. intros tb i h. unfold binder_rel, binder_of. cbn [fst snd].
    unfold name_rel in h. rewrite h. cbn [obind]. rewrite decode_binder_encode_binder. now destruct na.
  Qed.

  Lemma prints_binders l : prints (fun tb bs l => traverse (binder_of tb) bs = Some l) (listW binderW l) l.
  Proof.
    eapply prints_weaken; [apply prints_list|].
    - apply Forall_forall. intros x _. apply prints_binder.
    - intros tb bs h. now apply traverse_Forall2.
  Qed.

  (** *** Predicates, branches and fixpoint bodies *)

  Section Pieces.
    Context (f : term -> W N).
    Abbreviation printsT t := (prints expr_rel (f t) t).

    Lemma prints_exprs l : Forall (fun t => printsT t) l ->
      prints (fun tb ids l => traverse (expr_of tb) ids = Some l) (listW f l) l.
    Proof.
      intros h. eapply prints_weaken; [now apply prints_list|].
      intros tb ids hl. now apply traverse_Forall2.
    Qed.

    Lemma prints_pred (p : predicate term) :
      Forall (fun t => printsT t) (pparams p) -> printsT (preturn p) ->
      match pinvert p with None => True | Some l => Forall (fun t => printsT t) l end ->
      prints (fun tb ep p => pred_of tb ep = Some p) (predW f p) p.
    Proof.
      intros hpars hret hinv. unfold predW.
      eapply (prints_map _ _ _ _ (puinst p, (pparams p, (pcontext p, (preturn p, pinvert p))))).
      - apply prints_pair; [apply prints_instance|].
        apply prints_pair; [now apply prints_exprs|].
        apply prints_pair; [apply prints_binders|].
        apply prints_pair; [exact hret|].
        apply prints_option. destruct (pinvert p); [now apply prints_exprs|exact I].
      - intros tb [us [pars [names [ret inv]]]] [h1 [h2 [h3 [h4 h5]]]]. cbn [fst snd] in *.
        unfold pred_of. cbn [ep_us ep_params ep_names ep_return ep_invert].
        unfold instance_rel, expr_rel in *. rewrite h1, h2, h3, h4. cbn [obind].
        destruct p as [u ps ctx r [l|]], inv as [l'|]; cbn in h5 |- *; try contradiction; [|reflexivity].
        now rewrite h5.
    Qed.

    Lemma prints_branch (b : branch term) :
      printsT (bbody b) -> prints (fun tb eb b => branch_of tb eb = Some b) (branchW f b) b.
    Proof.
      intros h. unfold branchW. eapply (prints_map _ _ _ _ (bcontext b, bbody b)).
      - apply prints_pair; [apply prints_binders|exact h].
      - intros tb [names i] [h1 h2]. cbn [fst snd] in *. unfold branch_of. cbn [eb_names eb_body].
        unfold expr_rel in h2. rewrite h1, h2. now destruct b.
    Qed.

    Lemma prints_def (d : def term) :
      printsT (dtype d) -> printsT (dbody d) -> prints (fun tb ed d => def_of tb ed = Some d) (defW f d) d.
    Proof.
      intros h1 h2. unfold defW. eapply (prints_map _ _ _ _ (dname d, (dtype d, dbody d))).
      - apply prints_pair; [apply prints_binder|]. apply prints_pair; [exact h1|exact h2].
      - intros tb [n [i j]] [hn [hi hj]]. cbn [fst snd] in *. unfold def_of. cbn [ed_name ed_type ed_body ed_rarg].
        unfold binder_rel, expr_rel in *. rewrite hn, hi, hj. cbn. rewrite Nat2N.id. now destruct d.
    Qed.
  End Pieces.

  Lemma prints_app_chain (f : term -> W N) args : forall prev F,
    prints expr_rel prev F -> Forall (fun a => prints expr_rel (f a) a) args ->
    prints expr_rel (app_chain f prev args) (fold_left mkApp args F).
  Proof.
    induction args as [|a args ih]; intros prev F hp ha; cbn [app_chain fold_left]; [exact hp|].
    inversion ha as [|? ? ha1 ha2]; subst. apply ih; [|exact ha2].
    apply prints_emitE. eapply (prints_map _ _ _ _ (F, a)); [apply prints_pair; [exact hp|exact ha1]|].
    intros tb [i j] [hi hj]. unfold enode_rel, expr_rel in *. cbn [fst snd expr_step] in *. now rewrite hi, hj.
  Qed.

  Lemma Forall_exportable {X} (g : X -> bool) (P : X -> Prop) l :
    Forall (fun t => g t = true -> P t) l -> forallb g l = true -> Forall P l.
  Proof.
    induction 1 as [|x l hx hl ih]; cbn; [constructor|].
    intros h. apply andb_prop in h as [h1 h2]. constructor; auto.
  Qed.

  Lemma Forall_exportable_map {X} (g : X -> bool) (P Q : X -> Prop) l :
    Forall P l -> forallb g l = true ->
    (forall x, g x = true -> P x -> Q x) -> Forall Q l.
  Proof.
    induction 1 as [|x l hx hl ih]; cbn; [constructor|].
    intros h hq. apply andb_prop in h as [h1 h2]. constructor; auto.
  Qed.

  Lemma prints_emitE' g f t :
    (forall ws, g ws = emitE f ws) -> prints enode_rel f t -> prints expr_rel g t.
  Proof. intros hg hf ws st hwf. rewrite hg. now apply prints_emitE. Qed.

  Ltac emit_node := eapply prints_emitE'; [intros ?ws; cbn [print_term]; reflexivity|].

  (** ** The table invariant of the term printer *)
  Theorem print_term_prints t : exportable t = true -> prints expr_rel (print_term t) t.
  Proof.
    induction t using term_export_ind; cbn [exportable]; intros hex; try discriminate;
      repeat match goal with h : _ && _ = true |- _ => apply andb_prop in h as [? ?] end.
    - emit_node. apply prints_ret. intros tb. unfold enode_rel. cbn [expr_step]. now rewrite Nat2N.id.
    - emit_node. apply prints_sort.
    - emit_node. eapply (prints_map _ _ _ _ (t1, t2)); [apply prints_pair; eauto|].
      intros tb [i j] [hi hj]. unfold enode_rel, expr_rel in *. cbn [fst snd expr_step] in *. now rewrite hi, hj.
    - emit_node. eapply (prints_map _ _ _ _ (na, (t1, t2))); [apply prints_pair; [apply prints_binder|apply prints_pair; eauto]|].
      intros tb [n [i j]] [hn [hi hj]]. unfold enode_rel, expr_rel, binder_rel in *. cbn [fst snd expr_step] in *.
      now rewrite hn, hi, hj.
    - emit_node. eapply (prints_map _ _ _ _ (na, (t1, t2))); [apply prints_pair; [apply prints_binder|apply prints_pair; eauto]|].
      intros tb [n [i j]] [hn [hi hj]]. unfold enode_rel, expr_rel, binder_rel in *. cbn [fst snd expr_step] in *.
      now rewrite hn, hi, hj.
    - emit_node. eapply (prints_map _ _ _ _ (na, (t1, (t2, t3))));
        [apply prints_pair; [apply prints_binder|apply prints_pair; [|apply prints_pair]]; eauto|].
      intros tb [n [i [j k]]] [hn [hi [hj hk]]]. unfold enode_rel, expr_rel, binder_rel in *.
      cbn [fst snd expr_step] in *. now rewrite hn, hi, hj, hk.
    - (* tApp *)
      match goal with h : negb (isApp t) = true |- _ => apply negb_true_iff in h end.
      match goal with h : negb (is_nil args) = true |- _ => apply negb_true_iff in h end.
      cbn [print_term]. rewrite <- fold_mkApp by assumption.
      apply prints_app_chain; [eauto|]. eapply Forall_exportable; eauto.
    - emit_node. eapply (prints_map _ _ _ _ (kn, u)); [apply prints_pair; [apply prints_kn|apply prints_instance]|].
      intros tb [n us] [hn hu]. unfold enode_rel, kn_rel, instance_rel in *. cbn [fst snd expr_step] in *.
      now rewrite hn, hu.
    - emit_node. destruct i as [kn idx].
      eapply (prints_map _ _ _ _ (kn, u)); [apply prints_pair; [apply prints_kn|apply prints_instance]|].
      intros tb [n us] [hn hu]. unfold enode_rel, kn_rel, instance_rel in *. cbn [fst snd expr_step] in *.
      unfold ind_of. rewrite hn, hu. cbn. now rewrite Nat2N.id.
    - emit_node. destruct i as [kn idx].
      eapply (prints_map _ _ _ _ (kn, u)); [apply prints_pair; [apply prints_kn|apply prints_instance]|].
      intros tb [n us] [hn hu]. unfold enode_rel, kn_rel, instance_rel in *. cbn [fst snd expr_step] in *.
      unfold ind_of. rewrite hn, hu. cbn. now rewrite !Nat2N.id.
    - emit_node. destruct ci as [[kn idx] npar rel]. cbn [ci_ind ci_npar ci_relevance inductive_mind inductive_ind].
      eapply (prints_map _ _ _ _ (kn, (p, (t, brs)))); [apply prints_pair; [|apply prints_pair; [|apply prints_pair]]|].
      + apply prints_kn.
      + apply prints_pred; eauto.
        * eapply Forall_exportable; eauto.
        * destruct (pinvert p); [|exact I]. eapply Forall_exportable; eauto.
      + eauto.
      + apply (prints_list (fun tb eb b => branch_of tb eb = Some b)).
        eapply (Forall_exportable_map (fun b => exportable (bbody b))
                  (fun b => exportable (bbody b) = true -> prints expr_rel (print_term (bbody b)) (bbody b)));
          [eassumption|eassumption|].
        intros b hbex hb. apply prints_branch; auto.
      + intros tb [n [ep [i ebs]]] [hn [hp [hi hbrs]]]. unfold enode_rel, kn_rel, expr_rel in *.
        cbn [fst snd expr_step] in *. unfold ind_of. rewrite hn. cbn [option_map obind].
        rewrite hp, hi. cbn [obind]. rewrite (traverse_Forall2 _ _ _ hbrs). cbn. now rewrite !Nat2N.id.
    - emit_node. destruct p as [[kn idx] npars arg]. cbn [proj_ind proj_npars proj_arg inductive_mind inductive_ind].
      eapply (prints_map _ _ _ _ (kn, t)); [apply prints_pair; [apply prints_kn|eauto]|].
      intros tb [n i] [hn hi]. unfold enode_rel, kn_rel, expr_rel in *. cbn [fst snd expr_step] in *.
      unfold ind_of. rewrite hn. cbn [option_map obind]. rewrite hi. cbn. now rewrite !Nat2N.id.
    - emit_node. eapply (prints_map _ _ _ _ mfix).
      + apply (prints_list (fun tb ed d => def_of tb ed = Some d)).
        eapply (Forall_exportable_map (fun d => exportable (dtype d) && exportable (dbody d))
                  (fun d => (exportable (dtype d) = true -> prints expr_rel (print_term (dtype d)) (dtype d)) /\
                            (exportable (dbody d) = true -> prints expr_rel (print_term (dbody d)) (dbody d))));
          [eassumption|eassumption|].
        intros d hdex [h1 h2]. apply andb_prop in hdex as [hd1 hd2]. apply prints_def; auto.
      + intros tb ds hds. unfold enode_rel. cbn [expr_step]. rewrite (traverse_Forall2 _ _ _ hds). cbn.
        now rewrite Nat2N.id.
    - emit_node. eapply (prints_map _ _ _ _ mfix).
      + apply (prints_list (fun tb ed d => def_of tb ed = Some d)).
        eapply (Forall_exportable_map (fun d => exportable (dtype d) && exportable (dbody d))
                  (fun d => (exportable (dtype d) = true -> prints expr_rel (print_term (dtype d)) (dtype d)) /\
                            (exportable (dbody d) = true -> prints expr_rel (print_term (dbody d)) (dbody d))));
          [eassumption|eassumption|].
        intros d hdex [h1 h2]. apply andb_prop in hdex as [hd1 hd2]. apply prints_def; auto.
      + intros tb ds hds. unfold enode_rel. cbn [expr_step]. rewrite (traverse_Forall2 _ _ _ hds). cbn.
        now rewrite Nat2N.id.
    - emit_node. apply prints_ret. intros tb. reflexivity.
    - emit_node. apply prints_ret. intros tb. reflexivity.
    - emit_node. apply prints_ret. intros tb. reflexivity.
    - emit_node. destruct ind as [kn idx].
      eapply (prints_map _ _ _ _ kn);[apply prints_kn|].
      intros tb n hn. unfold enode_rel,kn_rel in *. cbn [fst snd expr_step].
      unfold ind_of. rewrite hn. cbn. now rewrite Nat2N.id, NatLit.of_N_to_N.
    - match goal with |- context [print_term (tStr ?a ?b ?c)] =>
        rename a into sn; rename c into sx end.
      emit_node. destruct sn as [[ks js] [kc jc] [kl jl] u kn ko kf].
      cbn [sn_string sn_char sn_list sn_list_univ sn_nat sn_of_list sn_of_nat inductive_mind inductive_ind].
      eapply (prints_map _ _ _ _ (ks, (kc, (kl, (kn, (ko, (kf, (u, sx))))))));
        [repeat apply prints_pair; first [apply prints_kn|apply prints_instance|eauto]|].
      intros tb [n1 [n2 [n3 [n4 [n5 [n6 [us i]]]]]]] [h1 [h2 [h3 [h4 [h5 [h6 [hu hi]]]]]]].
      unfold enode_rel, kn_rel, instance_rel, expr_rel in *. cbn [fst snd expr_step] in *.
      unfold ind_of. rewrite h1, h2, h3, h4, h5, h6, hu, hi. cbn. rewrite !Nat2N.id, map_map.
      rewrite (map_ext _ _ NatLit.of_N_to_N), map_id. reflexivity.
  Qed.
End Prints.

(** ** Term files: term lines only, the root is the last expression *)

#[local] Instance table_line_state : LineState table :=
  {| ls_table tb := tb; ls_update _ tb := tb; ls_step := parse_term_line;
     ls_table_update _ _ := eq_refl; ls_update_update _ _ _ := eq_refl;
     ls_update_table _ := eq_refl; ls_step_term _ _ _ h := h |}.

Definition print_term_lines (t : term) : list json := List.rev' (w_out (fst (print_term t empty_wstate))).

Definition print_term_file (t : term) : string := print_lines (print_term_lines t).

(** The expression with the largest id, i.e. that of the last line. *)
Definition term_root (tb : table) : option term :=
  match tb_next_expr tb with
  | N0 => None
  | Npos p => expr_of tb (Pos.pred_N p)
  end.

Definition parse_term_file (s : string) : option term :=
  match run parse_term_line s empty_table s with
  | Some tb => term_root tb
  | None => None
  end.

(** T1: the term round trip, through bytes. *)
Theorem parse_print_term_file t :
  exportable t = true -> parse_term_file (print_term_file t) = Some t.
Proof.
  intros hex.
  destruct (print_term_prints (LS := table_line_state) t hex empty_wstate empty_table empty_wf)
    as (L & ws' & b & tb' & e & o & r & (n1 & n2 & n3 & _) & x & hb).
  cbn [ls_table ls_update ls_step table_line_state] in *.
  assert (print_term_file t = lines L) as hf.
  { unfold print_term_file, print_term_lines. rewrite e. cbn [fst]. rewrite o. cbn [w_out empty_wstate].
    rewrite print_lines_spec. unfold List.rev'.
    rewrite List.rev_append_rev, List.app_nil_r, <- List.rev_alt, List.rev_involutive. reflexivity. }
  unfold parse_term_file. rewrite hf, (Runs_run _ _ _ _ r).
  pose proof (print_term_next t empty_wstate) as hnext. rewrite e in hnext. cbn [fst snd] in hnext.
  unfold term_root. rewrite n3, hnext.
  destruct b as [|pb]; cbn [N.succ]; [|rewrite Pos.pred_N_succ]; apply hb, table_ext_refl.
Qed.

(** Printing refuses terms outside the format. *)
Definition print_term_file_checked (t : term) : option string :=
  if exportable t then Some (print_term_file t) else None.

Theorem parse_print_term_file_checked t s :
  print_term_file_checked t = Some s -> parse_term_file s = Some t.
Proof.
  unfold print_term_file_checked. destruct (exportable t) eqn:hex; [|discriminate].
  intros [= <-]. now apply parse_print_term_file.
Qed.

(** ** The converse: every parsed term is exportable *)

Definition table_exportable (tb : table) : Prop :=
  forall n t, expr_of tb n = Some t -> exportable t = true.

Lemma empty_table_exportable : table_exportable empty_table.
Proof. intros n t e. unfold expr_of in e. cbn [empty_table tb_exprs] in e. now rewrite find_id_empty in e. Qed.

Lemma obind_some {A B} (o : option A) (f : A -> option B) b :
  obind o f = Some b -> exists a, o = Some a /\ f a = Some b.
Proof. destruct o as [a|]; cbn; [eauto|discriminate]. Qed.

Lemma option_map_some {A B} (f : A -> B) o b : option_map f o = Some b -> exists a, o = Some a /\ b = f a.
Proof. destruct o as [a|]; cbn; [intros [= <-]; eauto|discriminate]. Qed.

Lemma traverse_Forall {X Y} (f : X -> option Y) (P : Y -> Prop) l l' :
  (forall x y, f x = Some y -> P y) -> traverse f l = Some l' -> Forall P l'.
Proof.
  intros hf. induction l as [|x l ih] in l' |- *; cbn; [intros [= <-]; constructor|].
  intros e. apply obind_some in e as (y & ey & e). apply option_map_some in e as (ys & eys & ->).
  constructor; [now apply (hf x)|now apply ih].
Qed.

Lemma forallb_Forall {X} (f : X -> bool) l : Forall (fun x => f x = true) l -> forallb f l = true.
Proof. induction 1; cbn; [reflexivity|]. now apply andb_true_intro. Qed.

Ltac decompose_some :=
  repeat match goal with
  | h : obind _ _ = Some _ |- _ => apply obind_some in h as (? & ? & h)
  | h : option_map _ _ = Some _ |- _ => apply option_map_some in h as (? & ? & h)
  | h : Some _ = Some _ |- _ => injection h as h
  end; subst.

(** A child of a parsed record: an expression, a list of expressions or
    of fixpoint bodies of the table. *)
Local Ltac leaf hx hl hd hdef :=
  first [eapply hx; eassumption | eapply hl; eassumption | eapply hd; [exact hdef|eassumption]].

Lemma expr_step_exportable tb e t : table_exportable tb -> expr_step tb e = Some t -> exportable t = true.
Proof.
  intros htb he. assert (forall i t, expr_of tb i = Some t -> exportable t = true) as hx by exact htb.
  assert (forall l l', traverse (expr_of tb) l = Some l' -> forallb exportable l' = true) as hl.
  { intros l l' e'. apply forallb_Forall. eapply traverse_Forall; [|exact e']. exact hx. }
  assert (forall X (f : X -> option (def term)) l l',
            (forall x d, f x = Some d -> exportable (dtype d) && exportable (dbody d) = true) ->
            traverse f l = Some l' -> forallb (fun d => exportable (dtype d) && exportable (dbody d)) l' = true)
    as hd.
  { intros X f l l' hf e'. apply forallb_Forall. eapply traverse_Forall; [|exact e']. exact hf. }
  assert (forall x d, def_of tb x = Some d -> exportable (dtype d) && exportable (dbody d) = true) as hdef.
  { intros x d e'. unfold def_of in e'. decompose_some. cbn. apply andb_true_intro; split; eauto. }
  destruct e; cbn [expr_step] in he; try discriminate; decompose_some; cbn [exportable]; try reflexivity.
  all: try (now apply exportable_mkApp; leaf hx hl hd hdef).
  all: try solve [repeat (apply andb_true_intro; split); leaf hx hl hd hdef].
  (* string literal: the nine name ids *)
  all: try solve [repeat match goal with h : match ?l with _ => _ end = Some _ |- _ =>
    destruct l; try discriminate h end; decompose_some; cbn [exportable]; leaf hx hl hd hdef].
  (* case *)
  unfold pred_of in *. decompose_some. cbn [pparams preturn pinvert].
  repeat (apply andb_true_intro; split); try leaf hx hl hd hdef.
  - match goal with h : invert_of _ _ = Some _ |- _ => unfold invert_of in h end.
    destruct (ep_invert p); decompose_some; [leaf hx hl hd hdef|reflexivity].
  - apply forallb_Forall. eapply traverse_Forall; [|eassumption].
    intros b b' e'. unfold branch_of in e'. decompose_some. cbn. leaf hx hl hd hdef.
Qed.

Lemma parse_term_line_exportable tb j tb' :
  table_exportable tb -> parse_term_line tb j = Some tb' -> table_exportable tb'.
Proof.
  intros htb e. unfold parse_term_line in e.
  destruct (jdec c_term_line j) as [[i r|i l|i ex]|]; [| | |discriminate]; cbn [tline_step] in e.
  - destruct (N.leb _ i); [|discriminate]. decompose_some. intros n t. apply htb.
  - destruct (N.leb _ i); [|discriminate]. decompose_some. intros n t. apply htb.
  - destruct (N.leb _ i); [|discriminate]. decompose_some. intros n t.
    unfold expr_of. cbn [add_expr tb_exprs]. rewrite find_add_id. destruct (N.eqb n i).
    + intros [= <-]. eapply expr_step_exportable; eassumption.
    + apply htb.
Qed.

Theorem parse_term_file_exportable s t : parse_term_file s = Some t -> exportable t = true.
Proof.
  unfold parse_term_file. destruct (run parse_term_line s empty_table s) as [tb|] eqn:er; [|discriminate].
  assert (table_exportable tb) as htb.
  { refine (run_inv parse_term_line table_exportable _ _ _ _ _ empty_table_exportable er).
    intros tb0 j tb1 h e. eapply parse_term_line_exportable; eassumption. }
  unfold term_root. destruct (tb_next_expr tb); [discriminate|]. apply htb.
Qed.

(** ** Examples *)

Module Examples.
  (** A file from its lines. *)
  Definition file (ls : list string) : string :=
    fold_right (fun l acc => String.append l (String.String Byte.x0a acc)) String.EmptyString ls.

  Definition nat_kn : kername := (MPfile ["Datatypes"; "Init"; "Corelib"], "nat").
  Definition S_kn : kername := (MPfile ["Datatypes"; "Init"; "Corelib"], "S").
  Definition nat_ind : inductive := {| inductive_mind := nat_kn; inductive_ind := 0 |}.
  Definition named (x : string) : aname := {| binder_name := nNamed x; binder_relevance := Relevant |}.
  Definition anon_irr : aname := {| binder_name := nAnon; binder_relevance := Irrelevant |}.

  (** Every record kind (no universe, so that [vm_compute] can compare
      the terms). *)
  Definition every_node : term :=
    tApp
      (tLambda (named "x") (tInd nat_ind [])
        (tLetIn anon_irr (tConstruct nat_ind 0 []) (tInd nat_ind [])
          (tCase {| ci_ind := nat_ind; ci_npar := 0; ci_relevance := Irrelevant |}
             {| puinst := []; pparams := [tRel 0]; pcontext := [named "n"]; preturn := tSort Sort.sSProp;
                pinvert := Some [tRel 1] |}
             (tRel 1)
             [{| bcontext := []; bbody := tProd anon_irr (tSort Sort.sProp) (tRel 0) |};
              {| bcontext := [named "m"];
                 bbody := tCast (tRel 0) VmCast (tProj {| proj_ind := nat_ind; proj_npars := 1; proj_arg := 2 |} (tRel 0)) |}])))
      [tFix [{| dname := named "f"; dtype := tConst nat_kn []; dbody := tRel 0; rarg := 3 |}] 0;
       tCoFix [{| dname := anon_irr; dtype := tSort Sort.sSProp; dbody := tRel 0; rarg := 0 |}] 0;
       tConst S_kn []].

  Example every_node_roundtrip :
    exportable every_node = true /\ parse_term_file (print_term_file every_node) = Some every_node.
  Proof. split; vm_compute; reflexivity. Qed.

  Definition is_name_line (j : json) : bool :=
    match jdec c_term_line j with Some (TLName _ _) => true | _ => false end.
  Definition is_level_line (j : json) : bool :=
    match jdec c_term_line j with Some (TLLevel _ _) => true | _ => false end.

  (** A kername used twice is printed once, and [S] shares the prefix
      [Corelib.Init.Datatypes.0] with [nat]: one [in] line per distinct
      prefix. *)
  Definition two_consts : term := tApp (tConst nat_kn []) [tConst nat_kn []; tConst S_kn []].

  Example two_consts_lines :
    print_term_file two_consts =
    file ["{""in"":1,""str"":{""pre"":0,""str"":""Corelib""}}";
          "{""in"":2,""str"":{""pre"":1,""str"":""Init""}}";
          "{""in"":3,""str"":{""pre"":2,""str"":""Datatypes""}}";
          "{""in"":4,""num"":{""i"":0,""pre"":3}}";
          "{""in"":5,""str"":{""pre"":4,""str"":""nat""}}";
          "{""const"":{""name"":5,""us"":[]},""ie"":0}";
          "{""const"":{""name"":5,""us"":[]},""ie"":1}";
          "{""app"":{""arg"":1,""fn"":0},""ie"":2}";
          "{""in"":6,""str"":{""pre"":4,""str"":""S""}}";
          "{""const"":{""name"":6,""us"":[]},""ie"":3}";
          "{""app"":{""arg"":3,""fn"":2},""ie"":4}"] /\
    List.length (filter is_name_line (print_term_lines two_consts)) = 6.
  Proof. split; vm_compute; reflexivity. Qed.

  (** [max(u+1, Set)]. *)
  Definition u1_set : Universe.t :=
    match universe_of_list [(Level.level "u", 1); (Level.lzero, 0)] with
    | Some u => u
    | None => Universe.make LevelExpr.set
    end.

  (** As a sort it is shifted: [max(succ 0, succ (succ u))]. *)
  Example sort_max :
    print_term_file (tSort (Sort.sType u1_set)) =
    file ["{""il"":1,""succ"":0}";
          "{""in"":1,""str"":{""pre"":0,""str"":""u""}}";
          "{""il"":2,""param"":1}";
          "{""il"":3,""succ"":2}";
          "{""il"":4,""succ"":3}";
          "{""il"":5,""max"":[1,4]}";
          "{""ie"":0,""sort"":5}"] /\
    option_map print_term_file (parse_term_file (print_term_file (tSort (Sort.sType u1_set)))) =
    Some (print_term_file (tSort (Sort.sType u1_set))).
  Proof. split; vm_compute; reflexivity. Qed.

  (** In an instance it is not shifted ([Set] is the level 0); the same
      universe twice is printed once. *)
  Definition algebraic_instance : term := tConst nat_kn [u1_set; u1_set].

  Example instance_algebraic :
    filter is_level_line (print_term_lines algebraic_instance) =
      map (jenc c_term_line) [TLLevel 1 (LParam 6); TLLevel 2 (LSucc 1); TLLevel 3 (LMax 0 2)] /\
    option_map print_term_file (parse_term_file (print_term_file algebraic_instance)) =
    Some (print_term_file algebraic_instance).
  Proof. split; vm_compute; reflexivity. Qed.

  (** Applications are binary chains from a head that is not an
      application, with at least one argument. *)
  Example app_invariant :
    (print_term_file_checked (tApp (tApp (tRel 0) [tRel 1]) [tRel 2]),
     print_term_file_checked (tApp (tRel 0) [])) = (None, None).
  Proof. reflexivity. Qed.

  (** [tVar], [tEvar] and the primitives print an [unsupported] record,
      which no parser accepts. *)
  Example unsupported :
    (print_term_file (tVar "x"), parse_term_file (print_term_file (tVar "x")), print_term_file_checked (tVar "x")) =
    (file ["{""ie"":0,""unsupported"":null}"], None, None).
  Proof. vm_compute. reflexivity. Qed.

  (** Lean's [Prop] is [SProp]. *)
  Example sort_zero : parse_term_file (file ["{""ie"":0,""sort"":0}"]) = Some (tSort Sort.sSProp).
  Proof. vm_compute. reflexivity. Qed.

  (** A level [param] must be a single [str] or [num] component. *)
  Example param_two_components :
    parse_term_file (file ["{""in"":1,""str"":{""pre"":0,""str"":""a""}}";
                           "{""in"":2,""str"":{""pre"":1,""str"":""b""}}";
                           "{""il"":1,""param"":2}";
                           "{""ie"":0,""sort"":1}"]) = None.
  Proof. vm_compute. reflexivity. Qed.

  (** Every Lean [binderInfo] and [nondep] is accepted; the order of the
      keys, whitespace, unknown inner keys and a missing final newline do
      not matter. *)
  Example lenient :
    parse_term_file (String.append (file
      ["{""ie"":0,""prop"":null}";
       "{""forallE"":{""binderInfo"":""implicit"",""body"":0,""name"":0,""type"":0},""ie"":1}";
       "";
       " { ""ie"" : 2 , ""lam"" : {""type"":0,""body"":1,""name"":0,""binderInfo"":""instImplicit"",""x"":[]}}"])
      "{""ie"":3,""letE"":{""body"":2,""name"":0,""nondep"":true,""type"":0,""value"":1}}") =
    Some (tLetIn {| binder_name := nAnon; binder_relevance := Relevant |}
            (tProd {| binder_name := nAnon; binder_relevance := Relevant |} (tSort Sort.sProp) (tSort Sort.sProp))
            (tSort Sort.sProp)
            (tLambda {| binder_name := nAnon; binder_relevance := Relevant |} (tSort Sort.sProp)
               (tProd {| binder_name := nAnon; binder_relevance := Relevant |} (tSort Sort.sProp) (tSort Sort.sProp)))).
  Proof. vm_compute. reflexivity. Qed.

  (** Ids may be sparse but must increase. *)
  Example sparse_ids :
    (parse_term_file (file ["{""ie"":3,""prop"":null}"; "{""ie"":7,""bvar"":0}"]),
     parse_term_file (file ["{""ie"":3,""prop"":null}"; "{""ie"":1,""bvar"":0}"])) = (Some (tRel 0), None).
  Proof. vm_compute. reflexivity. Qed.

  (** Refused: a forward reference, a duplicate id, the id 0 for a name,
      [imax] in a sort, a record with two tags or an unknown top-level
      key, a Lean declaration line. *)
  Example refused :
    map parse_term_file
      [file ["{""app"":{""arg"":0,""fn"":0},""ie"":0}"];
       file ["{""ie"":0,""prop"":null}"; "{""ie"":0,""prop"":null}"];
       file ["{""in"":0,""str"":{""pre"":0,""str"":""a""}}"; "{""ie"":0,""prop"":null}"];
       file ["{""il"":1,""succ"":0}"; "{""il"":2,""imax"":[1,1]}"; "{""ie"":0,""sort"":2}"];
       file ["{""app"":{""arg"":0,""fn"":0},""ie"":1,""sort"":0}"];
       file ["{""ie"":0,""prop"":null,""x"":1}"];
       file ["{""ie"":0,""prop"":null}"; "{""def"":{""name"":1}}"]] =
    [None; None; None; None; None; None; None].
  Proof. vm_compute. reflexivity. Qed.
End Examples.

(** The binary payload survives the actual byte parser; its magnitude does
    not add any expression-table nodes. *)
Definition codec_large_nat : term :=
 tNat (mkInd (MPfile [],"LiteralCodecProbe") 0)
   (NatLit.of_N (N.shiftl 1 4096)).
Example binary_nat_byte_roundtrip :
 parse_term_file (print_term_file codec_large_nat) = Some codec_large_nat.
Proof. vm_compute. reflexivity. Qed.
Example binary_nat_constant_table_size :
 length (print_term_lines codec_large_nat) =
 length (print_term_lines (tNat (mkInd (MPfile [],"LiteralCodecProbe") 0) (NatLit.of_N 0))).
Proof. vm_compute. reflexivity. Qed.
