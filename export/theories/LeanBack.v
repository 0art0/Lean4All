(* Distributed under the terms of the MIT license. *)
(** * Lean back-translation: names, levels, terms and declarations

    The back-translation of a checked environment to Lean declarations,
    used by the round-trip check of Lean input.  Every function returns [None] on a term or
    declaration that the translation of [LeanTranslate] does not
    produce.

    - Names ([name_of_string] and the normal form [canon_name] are in
      [LeanNorm]): [decode_kn] reads the kernel name of a translated
      declaration ([kn], [kn_rec]) back to the Lean name, the sort mask
      and whether it is a recursor.
      [decode_kn] checks its candidate by recomputing the kernel name, so
      it is correct by construction ([decode_kn_spec]); it is also
      complete ([decode_kn_kn], [decode_kn_rec]): yojson's escapes, which
      [render_name] writes, are read back by the lexer of [ExportJson]
      ([parse_render_name]), although they differ from those of Lean's
      printer ([\b], [\f], [\t]).
    - Levels: [lean_of_sort] reads a sort under a [back_env] (the
      universe parameters of the declaration being read and its mask)
      back to a Lean level: [SProp] is level zero, a universe is the
      right-nested [max] of its level expressions in the order of
      [LevelExprSet.elements]; [Set] and named levels have no reading.
      [lean_of_instance] reads a universe instance back, putting level
      zero at the masked positions.
    - Terms: [lean_of_term], including the inductive block of a
      constructor type ([block_ctx]: its [tRel] is the inductive) and
      both forms of a projection, [tProj] and the one-branch [tCase] of
      [LeanTranslate.step_project] (never on [Quot]).  Fixpoints, casts
      and every other shape have no reading.
    - Declarations, read at a [back_env] and compared up to relevance
      ([erase_relevance], [same_upto_relevance]), which [annotate]
      computes: [back_ind] reads an inductive block ([build_inductive]),
      its constructor types under the block's [tRel]; a constructor
      whose parameter types differ from the arity's has a certificate
      ([build_ctor], [is_ctor_params_cert]) whose shape is checked
      ([ctor_type_of_cert], [ctor_params_cert_ok]) and whose types are
      the constructor's.  [back_rec] reads a recursor ([build_recursor]):
      the abstractions over its type, under a fixpoint exactly for a
      recursive inductive ([unabstract] inverts [abstract_self]), then an
      elimination of the major premise or, for one constructor, the
      eta-record or indexed-singleton form; every applied variable,
      projection and field is checked, the rules are read in the order of
      the constructors ([rec_heads] is the structural part: the rule
      heads, before they are read).  The [Quot] blocks and the constants
      [Quot.lift] and [Quot.ind] are compared with the fixed terms of
      [LeanQuotient] ([quot_block_ok], [quot_const_ok]), never read; the
      quotient certificates give the exported types ([back_quot_cert]).
      [back_const] reads a constant ([build_constant]; a theorem comes
      back as a definition).
      Universe constraints are not derived (a declaration is checked
      under them): they must be exactly the [type1 <= u] of
      [universe_context] ([expected_constraints]); nor is the variance of
      a block (cumulativity), which must be [None] as the translation
      writes it.  A reference has the kind of the declaration it names
      ([reference_of]: [tConst] a constant, [tInd] and [tConstruct] an
      inductive block).  Derived data are not
      read: relevances, the predicate, [ci_relevance] and the names of
      the branch contexts of eliminations, [ind_kelim], [ind_projs],
      [cstr_args], [cstr_indices] (except to recompute the fields of the
      indexed-singleton form), [cstr_arity], [ind_params], [ind_indices]
      (the numbers of fields and indices are counted in [cstr_type] and
      [ind_type]); the name of a block body ([ind_name]) is not read
      either: the kernel name carries the name.

    - Environments: [benv_of] indexes a checked environment once (by
      name, and the constructor-parameter certificates by constructor and
      mask); [back_x] reads all of it back against the input's
      declarations (see the section "Environments read back"), and
      [back_lean] is the read-back of the Lean dialect
      ([DialectSpec.lean_spec]): a Lean file ([LeanNorm.lfile_of]) of the
      mask-0 declarations in normal form.

    Main results: [decode_kn_kn], [decode_kn_rec], [decode_kn_spec].  That
    the readings read the translation's output back is not proved (nothing
    is proved about the translation); their use is a run-time comparison.
    What a reading determines is proved in [LeanErase] and [LeanBackInj]:
    two checked environments that read back as the same file are equal up
    to an erasure of derived data ([lean_of_term_inj], [lean_back_inj]). *)
From Stdlib Require Import List NArith Bool Lia.
From MetaRocq.Utils Require Import utils bytestring ByteCompare.
From MetaRocq.Common Require Import BasicAst Kernames Universes UnivConstraintType.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import ExportJson ExportJsonTerm TemplateContract LeanAst LeanQuotient LeanTranslate
  LeanNorm.
Import ListNotations.
Local Open Scope bs_scope.

Set Default Goal Selector "!".

Local Notation "x <- m ;; k" := (match m with Some x => k | None => None end)
  (at level 100, m at next level, right associativity, only parsing).

(** ** Names *)

Definition name_of_binder (na : aname) : lean_name :=
  match na.(binder_name) with
  | nAnon => []
  | nNamed s => name_of_string s
  end.

(** *** Kernel names *)

Definition comp_json (c : lean_comp) : json :=
  match c with NStr s => JStr s | NNum n => JNum n end.

Definition name_json (n : lean_name) : json := JArr (map comp_json n).

Definition comp_of_json (j : json) : option lean_comp :=
  match j with
  | JStr s => Some (NStr s)
  | JNum n => Some (NNum n)
  | _ => None
  end.

Definition lean_name_of_json (j : json) : option lean_name :=
  match j with JArr l => omap comp_of_json l | _ => None end.

(** The label of [kn n m]: [render_name n], ["@"], [m] in decimal. *)
Definition decode_label (l : string) : option (lean_name * N) :=
  match parse_json l with
  | Some (j, String.String sep ds) =>
    if ByteCompare.eqb sep "@"%byte then
      match ds with
      | String.String d _ =>
        match digit_of_byte d, parse_number ds with
        | Some _, (JNum m, String.EmptyString) => option_map (fun n => (n, m)) (lean_name_of_json j)
        | _, _ => None
        end
      | String.EmptyString => None
      end
    else None
  | _ => None
  end.

(** The Lean name, the sort mask, and whether [k] names a recursor.  The
    candidate is checked against [k], so a label that the lexer reads
    leniently (whitespace, other escapes) is refused. *)
Definition decode_kn (k : kername) : option (lean_name * N * bool) :=
  match decode_label (snd k) with
  | Some (n, m) =>
    if Kername.eqb (kn n m) k then Some (n, m, false)
    else if Kername.eqb (kn_rec n m) k then Some (n, m, true)
    else None
  | None => None
  end.

(** The certificates of the quotient interface ([LeanTranslate.build_quotient]). *)
Definition is_quot_cert (k : kername) : bool :=
  match fst k with
  | MPfile [m] => String.eqb m "LeanDirectQuotSignatures"
  | _ => false
  end.

(** ** Levels, sorts and instances *)

(** The universe parameters of the declaration being read, and its sort
    mask: [lvar i] is the [i]-th parameter whose bit is clear. *)
Record back_env := { be_names : list lean_name; be_mask : N }.

Definition unmasked (be : back_env) : list lean_name := unmasked_at be.(be_names) be.(be_mask).

Definition lean_of_expr (be : back_env) (e : LevelExpr.t) : option xlev :=
  match e with
  | (Level.lzero, 0) => None
  | (Level.lzero, S k) => Some (succs (S k) LvZero)
  | (Level.lvar i, k) => option_map (fun n => succs k (LvParam n)) (nth_error (unmasked be) i)
  | (Level.level _, _) => None
  end.

Fixpoint lean_of_exprs (be : back_env) (e : LevelExpr.t) (es : list LevelExpr.t) : option xlev :=
  match es with
  | [] => lean_of_expr be e
  | e' :: es => l <- lean_of_expr be e ;; r <- lean_of_exprs be e' es ;; Some (LvMax l r)
  end.

Definition lean_of_universe (be : back_env) (u : Universe.t) : option xlev :=
  match LevelExprSet.elements (Universe.t_set u) with
  | [] => None
  | e :: es => lean_of_exprs be e es
  end.

Definition lean_of_sort (be : back_env) (s : Sort.t) : option xlev :=
  match s with
  | Sort.sSProp => Some LvZero
  | Sort.sType u => lean_of_universe be u
  | Sort.sProp => None
  end.

(** Positions [i] to [i + n - 1] of an instance at mask [m]: level zero
    where the bit is set, else the next universe of [u]; [u] must be
    used up. *)
Fixpoint lean_of_instance_from (be : back_env) (m : N) (i n : nat) (u : Instance.t) :
    option (list xlev) :=
  match n with
  | 0 => match u with [] => Some [] | _ => None end
  | S n =>
    if N.testbit m (N.of_nat i) then
      ls <- lean_of_instance_from be m (S i) n u ;; Some (LvZero :: ls)
    else match u with
      | x :: u => l <- lean_of_universe be x ;; ls <- lean_of_instance_from be m (S i) n u ;; Some (l :: ls)
      | [] => None
      end
  end.

Definition lean_of_instance (be : back_env) (m : N) (arity : nat) (u : Instance.t) : option (list xlev) :=
  lean_of_instance_from be m 0 arity u.

Fixpoint pos_popcount (p : positive) : nat :=
  match p with
  | xH => 1
  | xO p => pos_popcount p
  | xI p => S (pos_popcount p)
  end.

Definition popcount (m : N) : nat :=
  match m with N0 => 0 | Npos p => pos_popcount p end.

(** A checked environment, indexed once: its declarations by name, and
    the constructor-parameter certificates ([is_ctor_params_cert]) by the
    rendering of the constructor's name and the mask ([cert_key]).  The
    names of a checked environment are distinct (the checker's
    [fresh_global]); were one to occur twice, the map would keep the
    newest, but [back_x] reads every entry of the environment, not the
    map, so the older one could not hide: it is read as well, and two
    declarations of one name at mask 0 have no normal form ([canon_x]). *)
Record benv := {
  bv_decls : KernameMap.t Env.global_decl;
  bv_certs : KernameMap.t (list (kername * Env.global_decl)) }.

Definition cert_key (cname : string) (mask : N) : kername := (MPfile [], cname ^ "@" ^ string_of_N mask).

(** The certificates of [build_ctor] ([ctor_params_name]). *)
Definition is_ctor_params_cert (k : kername) : bool :=
  match fst k with
  | MPfile [m] => String.eqb m "LeanDirectCtorParams"
  | _ => false
  end.

(** The Lean name and the mask in the label of a certificate (of a
    constructor's parameters, or of a quotient primitive). *)
Definition decode_cert (k : kername) : option (lean_name * N) :=
  match decode_kn (MPfile ["LeanDirect"], snd k) with
  | Some (n, m, false) => Some (n, m)
  | _ => None
  end.

Definition benv_of (Σ : Env.global_env) : benv :=
  fold_left (fun G '(k, d) =>
    {| bv_decls := KernameMap.add k d (bv_decls G);
       bv_certs :=
         match is_ctor_params_cert k, decode_cert k with
         | true, Some (n, m) =>
           let key := cert_key (show_name n) m in
           KernameMap.add key (List.app (match KernameMap.find key (bv_certs G) with
             | Some l => l
             | None => []
             end) [(k, d)]) (bv_certs G)
         | _, _ => bv_certs G
         end |})
    (List.rev (Env.declarations Σ)) {| bv_decls := KernameMap.empty _; bv_certs := KernameMap.empty _ |}.

(** The declaration named [k]. *)
Definition lookup (G : benv) (k : kername) : option Env.global_decl := KernameMap.find k (bv_decls G).

Definition decl_universes (d : Env.global_decl) : universes_decl :=
  match d with
  | Env.ConstantDecl c => Env.cst_universes c
  | Env.InductiveDecl m => Env.ind_universes m
  end.

Definition is_ind_decl (d : Env.global_decl) : bool :=
  match d with Env.InductiveDecl _ => true | Env.ConstantDecl _ => false end.

(** The number of universe parameters of the Lean declaration whose
    specialization at [m] is [k], an inductive block if [isind], else a
    constant: the masked parameters are not in its universe context. *)
Definition univ_arity (G : benv) (isind : bool) (k : kername) (m : N) : option nat :=
  d <- lookup G k ;;
  if Bool.eqb (is_ind_decl d) isind then
    Some (match decl_universes d with
          | Monomorphic_ctx => 0
          | Polymorphic_ctx (names, _) => List.length names
          end + popcount m)
  else None.

(** ** Terms *)

(** Inside a constructor type: the inductive block [bc_kn] is [tRel
    bc_depth], read as the inductive at its own instance [bc_us]. *)
Record block_ctx := { bc_kn : kername; bc_depth : nat; bc_us : list xlev }.

Definition under (blk : option block_ctx) : option block_ctx :=
  option_map (fun b => {| bc_kn := b.(bc_kn); bc_depth := S b.(bc_depth); bc_us := b.(bc_us) |}) blk.

(** The Lean name of a declaration that is not a recursor. *)
Definition decl_name_of (k : kername) : option lean_name :=
  match decode_kn k with
  | Some (n, _, false) => Some (canon_name n)
  | _ => None
  end.

(** The names of the quotient primitives other than [quot_name]. *)
Definition quot_mk_name : lean_name := [NStr "Quot"; NStr "mk"].
Definition quot_lift_name : lean_name := [NStr "Quot"; NStr "lift"].
Definition quot_ind_name : lean_name := [NStr "Quot"; NStr "ind"].

(** The names of the quotient primitives that have a declaration of their
    own ([Quot], [Quot.lift], [Quot.ind]), recognised in normal form
    ([canon_name]): a kernel label that renders as one of them (such as
    [[NStr "Quot.lift"]]) is taken for the primitive, and then compared
    with its fixed terms ([quot_block_ok], [quot_const_ok]). *)
Definition is_quot_primitive_name (n : lean_name) : bool :=
  let c := canon_name n in
  name_eqb c quot_name || name_eqb c quot_lift_name || name_eqb c quot_ind_name.

(** The certificate of [Quot.mk] at the mask of [k] ([build_quotient]). *)
Definition quot_mk_cert (k : kername) : kername :=
  (MPfile ["LeanDirectQuotSignatures"],
   snd (kn quot_mk_name (match decode_kn k with Some (_, m, _) => m | None => 0%N end))).

(** The name of the constructor [j] of the block [k]; the constructor of
    [Quot] needs the certificate of [Quot.mk] (so that the read-back has a
    declaration of that name). *)
Definition ctor_name (G : benv) (k : kername) (j : nat) : option lean_name :=
  match lookup G k with
  | Some (Env.InductiveDecl m) =>
    match Env.ind_bodies m with
    | [b] =>
      c <- nth_error (Env.ind_ctors b) j ;;
      if is_quot_kn k && negb (match lookup G (quot_mk_cert k) with Some _ => true | None => false end) then None
      else Some (name_of_string (Env.cstr_name c))
    | _ => None
    end
  | _ => None
  end.

(** A reference to the specialization [k] at instance [u], an inductive
    block if [isind] ([tInd], [tConstruct]), else a constant ([tConst]);
    the mask of [k] has no bit beyond the arity. *)
Definition reference_of (G : benv) (be : back_env) (isind : bool) (k : kername) (u : Instance.t) :
    option (N * list xlev) :=
  match decode_kn k with
  | Some (_, m, _) =>
    a <- univ_arity G isind k m ;;
    if N.eqb (N.shiftr m (N.of_nat a)) 0 then
      us <- lean_of_instance be m a u ;; Some (m, us)
    else None
  | None => None
  end.

Fixpoint lean_of_term (G : benv) (be : back_env) (blk : option block_ctx) (t : term) :
    option xexpr :=
  match t with
  | tRel i =>
    match blk with
    | None => Some (XBVar (N.of_nat i))
    | Some b =>
      if Nat.ltb i b.(bc_depth) then Some (XBVar (N.of_nat i))
      else if Nat.eqb i b.(bc_depth) then
        n <- decl_name_of b.(bc_kn) ;; Some (XConst n b.(bc_us))
      else None
    end
  | tSort s => option_map XSort (lean_of_sort be s)
  | tConst k u =>
    match decode_kn k with
    | Some (n, _, _) =>
      r <- reference_of G be false k u ;; Some (XConst (canon_name n) (snd r))
    | None => None
    end
  | tInd {| inductive_mind := k; inductive_ind := 0 |} u =>
    n <- decl_name_of k ;; r <- reference_of G be true k u ;; Some (XConst n (snd r))
  | tConstruct {| inductive_mind := k; inductive_ind := 0 |} j u =>
    n <- ctor_name G k j ;; r <- reference_of G be true k u ;; Some (XConst n (snd r))
  | tApp f args =>
    f' <- lean_of_term G be blk f ;;
    args' <- omap (lean_of_term G be blk) args ;;
    Some (fold_left XApp args' f')
  | tProd na A B =>
    A' <- lean_of_term G be blk A ;; B' <- lean_of_term G be (under blk) B ;;
    Some (XPi (name_of_binder na) A' B')
  | tLambda na A b =>
    A' <- lean_of_term G be blk A ;; b' <- lean_of_term G be (under blk) b ;;
    Some (XLam (name_of_binder na) A' b')
  | tLetIn na v A b =>
    v' <- lean_of_term G be blk v ;; A' <- lean_of_term G be blk A ;;
    b' <- lean_of_term G be (under blk) b ;;
    Some (XLet (name_of_binder na) A' v' b')
  | tProj {| proj_ind := {| inductive_mind := k; inductive_ind := 0 |}; proj_arg := j |} c =>
    (* [step_project] refuses the projections of [Quot] *)
    if is_quot_kn k then None else
    n <- decl_name_of k ;; c' <- lean_of_term G be blk c ;; Some (XProj n (N.of_nat j) c')
  | tCase {| ci_ind := {| inductive_mind := k; inductive_ind := 0 |} |} p c
      [{| bcontext := bctx; bbody := tRel r |}] =>
    (* [step_project]'s elimination: one branch returning field
       [nf - 1 - r]; the predicate is derived data and is not read.  Not
       on [Quot]: the bodies of [Quot.lift] and [Quot.ind] contain such a
       case, and are checked as fixed terms instead. *)
    match p.(pcontext) with
    | [_] =>
      if negb (is_quot_kn k) && Nat.ltb r (List.length bctx) then
        n <- decl_name_of k ;; c' <- lean_of_term G be blk c ;;
        Some (XProj n (N.of_nat (List.length bctx - 1 - r)) c')
      else None
    | _ => None
    end
  | _ => None
  end.

(** ** Inductive blocks, recursors and quotients *)

(** *** Comparison up to relevance *)

Definition erase_aname (na : aname) : aname :=
  {| binder_name := na.(binder_name); binder_relevance := Relevant |}.

(** Relevances are computed by [annotate] (binders, [ci_relevance]), so
    they are not compared. *)
Fixpoint erase_relevance (t : term) : term :=
  match t with
  | tEvar n l => tEvar n (map erase_relevance l)
  | tCast a k b => tCast (erase_relevance a) k (erase_relevance b)
  | tProd na a b => tProd (erase_aname na) (erase_relevance a) (erase_relevance b)
  | tLambda na a b => tLambda (erase_aname na) (erase_relevance a) (erase_relevance b)
  | tLetIn na a b c => tLetIn (erase_aname na) (erase_relevance a) (erase_relevance b) (erase_relevance c)
  | tApp f args => tApp (erase_relevance f) (map erase_relevance args)
  | tCase ci p c brs =>
    tCase {| ci_ind := ci.(ci_ind); ci_npar := ci.(ci_npar); ci_relevance := Relevant |}
      {| puinst := p.(puinst); pparams := map erase_relevance p.(pparams);
         pcontext := map erase_aname p.(pcontext); preturn := erase_relevance p.(preturn);
         pinvert := option_map (map erase_relevance) p.(pinvert) |}
      (erase_relevance c)
      (map (fun b => {| bcontext := map erase_aname b.(bcontext); bbody := erase_relevance b.(bbody) |}) brs)
  | tProj p c => tProj p (erase_relevance c)
  | tFix mfix k =>
    tFix (map (fun d => {| dname := erase_aname d.(dname); dtype := erase_relevance d.(dtype);
                           dbody := erase_relevance d.(dbody); rarg := d.(rarg) |}) mfix) k
  | tCoFix mfix k =>
    tCoFix (map (fun d => {| dname := erase_aname d.(dname); dtype := erase_relevance d.(dtype);
                             dbody := erase_relevance d.(dbody); rarg := d.(rarg) |}) mfix) k
  | tArray u l d ty => tArray u (map erase_relevance l) (erase_relevance d) (erase_relevance ty)
  | tRel _ | tVar _ | tSort _ | tConst _ _ | tInd _ _ | tConstruct _ _ _
  | tInt _ | tFloat _ | tString _ => t
  end.

(** Equality in normal form ([norm_term]) up to relevance, through the
    printer ([same_term]). *)
Definition same_upto_relevance (a b : term) : bool :=
  same_term (erase_relevance (norm_term a)) (erase_relevance (norm_term b)).

Definition terms_eqb (l l' : list term) : bool :=
  Nat.eqb (List.length l) (List.length l') && forallb2 same_term l l'.

Definition bname_eqb (a b : name) : bool :=
  match a, b with
  | nAnon, nAnon => true
  | nNamed s, nNamed s' => String.eqb s s'
  | _, _ => false
  end.

Definition same_decl (d d' : Env.context_decl) : bool :=
  bname_eqb (binder_name (decl_name d)) (binder_name (decl_name d')) &&
  match decl_body d, decl_body d' with
  | None, None => true
  | Some b, Some b' => same_upto_relevance b b'
  | _, _ => false
  end && same_upto_relevance (decl_type d) (decl_type d').

Definition same_context (Γ Γ' : Env.context) : bool :=
  Nat.eqb (List.length Γ) (List.length Γ') && forallb2 same_decl Γ Γ'.

(** *** Universes of a declaration *)

(** The universe parameters of a declaration at mask 0, from the names of
    its universe context ([universe_context]: [nNamed (show_name n)]). *)
Definition univ_names (u : universes_decl) : option (list lean_name) :=
  match u with
  | Polymorphic_ctx (names, _) =>
    omap (fun na => match na with nNamed s => Some (name_of_string s) | nAnon => None end) names
  | Monomorphic_ctx => None
  end.

(** The constraints of [universe_context] for [n] unmasked parameters:
    [type1 <= lvar i] for [i < n]. *)
Definition expected_constraints (n : nat) : UnivConstraintSet.t :=
  fold_left (fun cs i =>
    UnivConstraintSet.add (UnivConstraint.make type1_universe ConstraintType.Le (Universe.of_level (Level.lvar i))) cs)
    (seq 0 n) UnivConstraintSet.empty.

(** The universe context of a declaration read at [be] names its unmasked
    parameters (and the mask has no bit beyond the parameters), with
    exactly the constraints [type1 <= u]. *)
Definition univs_ok (be : back_env) (u : universes_decl) : bool :=
  match u with
  | Polymorphic_ctx (names, cs) =>
    N.eqb (N.shiftr be.(be_mask) (N.of_nat (List.length be.(be_names)))) 0 &&
    Nat.eqb (List.length names) (List.length (unmasked be)) &&
    forallb2 (fun na n => bname_eqb na (nNamed (show_name n))) names (unmasked be) &&
    UnivConstraintSet.equal cs (expected_constraints (List.length names))
  | Monomorphic_ctx => false
  end.

Definition univs_eqb (u u' : universes_decl) : bool :=
  match u, u' with
  | Monomorphic_ctx, Monomorphic_ctx => true
  | Polymorphic_ctx (ns, cs), Polymorphic_ctx (ns', cs') =>
    Nat.eqb (List.length ns) (List.length ns') && forallb2 bname_eqb ns ns' &&
    UnivConstraintSet.equal cs cs'
  | _, _ => false
  end.

(** The instance of a declaration at its own universes ([instance_of] of
    the sorts of [universe_context]), and the same as Lean levels: zero at
    the masked parameters. *)
Definition own_instance (be : back_env) : Instance.t :=
  map (fun i => Universe.of_level (Level.lvar i)) (seq 0 (List.length (unmasked be))).

Definition own_levels (be : back_env) : list xlev :=
  map (fun '(i, n) => if N.testbit be.(be_mask) (N.of_nat i) then LvZero else LvParam n)
    (combine (seq 0 (List.length be.(be_names))) be.(be_names)).

(** *** Binders and abstraction *)

Fixpoint peel_lambdas (n : nat) (t : term) : option (Env.context * term) :=
  match n, t with
  | 0, t => Some ([], t)
  | S n, tLambda na a b => r <- peel_lambdas n b ;; Some (Env.vass na a :: fst r, snd r)
  | _, _ => None
  end.

(** The first products of [t] with the domains [ts]. *)
Fixpoint replace_domains (ts : list term) (t : term) : option term :=
  match ts, t with
  | [], t => Some t
  | a :: ts, tProd na _ b => b' <- replace_domains ts b ;; Some (tProd na a b')
  | _, _ => None
  end.

(** [t] is a reference to what [r] refers to, at any instance: the
    abstraction leaves none in its image. *)
Definition same_head (r t : term) : bool :=
  match r, t with
  | tConst k _, tConst k' _ => Kername.eqb k k'
  | tInd i _, tInd i' _ => eq_inductive i i'
  | _, _ => false
  end.

(** The inverse of [LeanTranslate.abstract_self] (and of the abstraction
    of an inductive block in its constructor types): [tRel depth] is [r];
    a variable beyond it, a literal reference to what [r] refers to
    ([same_head]), or a subterm that [abstract_self] does not visit, has
    no reading. *)
Fixpoint unabstract (r : term) (depth : nat) (t : term) : option term :=
  match t with
  | tRel i => if Nat.eqb i depth then Some r else if Nat.ltb i depth then Some t else None
  | tSort _ | tConstruct _ _ _ => Some t
  | tConst _ _ | tInd _ _ => if same_head r t then None else Some t
  | tProd na a b =>
    a' <- unabstract r depth a ;; b' <- unabstract r (S depth) b ;; Some (tProd na a' b')
  | tLambda na a b =>
    a' <- unabstract r depth a ;; b' <- unabstract r (S depth) b ;; Some (tLambda na a' b')
  | tLetIn na v a b =>
    v' <- unabstract r depth v ;; a' <- unabstract r depth a ;; b' <- unabstract r (S depth) b ;;
    Some (tLetIn na v' a' b')
  | tApp f xs => f' <- unabstract r depth f ;; xs' <- omap (unabstract r depth) xs ;; Some (tApp f' xs')
  | tCase ci p c bs =>
    pars <- omap (unabstract r depth) p.(pparams) ;;
    ret <- unabstract r (depth + List.length p.(pcontext)) p.(preturn) ;;
    c' <- unabstract r depth c ;;
    bs' <- omap (fun b => body <- unabstract r (depth + List.length b.(bcontext)) b.(bbody) ;;
                          Some {| bcontext := b.(bcontext); bbody := body |}) bs ;;
    Some (tCase ci {| puinst := p.(puinst); pparams := pars; pcontext := p.(pcontext);
                      preturn := ret; pinvert := p.(pinvert) |} c' bs')
  | tProj p c => c' <- unabstract r depth c ;; Some (tProj p c')
  | _ => None
  end.

(** *** Inductive blocks *)

(** The number of products of [t] after the [npars] parameters: the
    indices of an arity, the fields of a constructor type. *)
Definition count_after (npars : nat) (t : term) : nat := List.length (fst (products t)) - npars.

Definition block_body (m : Env.mutual_inductive_body) : option Env.one_inductive_body :=
  match Env.ind_bodies m with [b] => Some b | _ => None end.

(** The parameters of a block, outermost first: the first [ind_npars]
    products of its arity. *)
Definition block_params (m : Env.mutual_inductive_body) (b : Env.one_inductive_body) : option Env.context :=
  let ps := firstn (Env.ind_npars m) (fst (products (Env.ind_type b))) in
  if Nat.eqb (List.length ps) (Env.ind_npars m) then Some ps else None.

(** The certificate of the constructor named [cname] at [mask]: [Some
    None] if there is none, [None] if there are several. *)
Definition find_ctor_params (G : benv) (mask : N) (cname : string) :
    option (option Env.constant_body) :=
  match KernameMap.find (cert_key cname mask) (bv_certs G) with
  | None | Some [] => Some None
  | Some [(_, Env.ConstantDecl c)] => Some (Some c)
  | Some _ => None
  end.

(** [build_ctor]'s certificate [c] for a constructor of type [cty] of the
    block [m]: its type is [forall params, P_n] (lifted under one more
    binder), its body [fun ps => p_n] over the arity's parameter names with
    the constructor's own parameter types.  Its universes are the
    block's.  The result is [cty] with these types in place of the
    arity's, which [rename] put there. *)
Definition ctor_type_of_cert (m : Env.mutual_inductive_body) (b : Env.one_inductive_body)
    (c : Env.constant_body) (cty : term) : option term :=
  ps <- block_params m b ;;
  last <- nth_error ps (Env.ind_npars m - 1) ;;
  body <- Env.cst_body c ;;
  r <- peel_lambdas (Env.ind_npars m) body ;;
  let cps := fst r in
  if Nat.ltb 0 (Env.ind_npars m) &&
     same_upto_relevance (Env.cst_type c) (prods ps (lift0 1 (decl_type last))) &&
     same_upto_relevance body
       (lambdas (map (fun '(p, cp) => Env.vass (decl_name p) (decl_type cp)) (combine ps cps)) (rel 0)) &&
     univs_eqb (Env.cst_universes c) (Env.ind_universes m)
  then replace_domains (map decl_type cps) cty
  else None.

Definition back_ctor (G : benv) (be : back_env) (m : Env.mutual_inductive_body)
    (b : Env.one_inductive_body) (blk : block_ctx) (c : Env.constructor_body) : option xctor :=
  cert <- find_ctor_params G be.(be_mask) (Env.cstr_name c) ;;
  cty <- (match cert with
    | None => Some (Env.cstr_type c)
    | Some cb => ctor_type_of_cert m b cb (Env.cstr_type c)
    end) ;;
  ty <- lean_of_term G be (Some blk) cty ;;
  Some {| xk_name := name_of_string (Env.cstr_name c); xk_type := ty;
          xk_nfields := count_after (Env.ind_npars m) cty |}.

(** The inductive block [k] read at [be] ([build_inductive]), without its
    recursors; not [Quot].  The constructor types refer to the block by
    [tRel] ([block_ctx]), at the block's own instance. *)
Definition back_ind (G : benv) (be : back_env) (k : kername) (m : Env.mutual_inductive_body) :
    option xind :=
  if is_quot_kn k then None else
  match decode_kn k with
  | Some (n, mask, false) =>
    if negb (N.eqb mask be.(be_mask)) || negb (univs_ok be (Env.ind_universes m)) ||
       match Env.ind_variance m with Some _ => true | None => false end then None else
    b <- block_body m ;;
    recursive <- (match Env.ind_finite m with
      | Finite => Some true
      | BiFinite => Some false
      | CoFinite => None
      end) ;;
    ty <- lean_of_term G be None (Env.ind_type b) ;;
    let blk := {| bc_kn := k; bc_depth := 0; bc_us := own_levels be |} in
    ctors <- omap (back_ctor G be m b blk) (Env.ind_ctors b) ;;
    Some {| xi_name := canon_name n; xi_univs := unmasked be; xi_type := ty;
            xi_nparams := Env.ind_npars m; xi_nindices := count_after (Env.ind_npars m) (Env.ind_type b);
            xi_recursive := recursive; xi_ctors := ctors; xi_recs := [] |}
  | _ => None
  end.

(** Every [LeanDirectCtorParams] certificate of [G] certifies a
    constructor of a block at its mask, by the shape of [ctor_type_of_cert]. *)
Definition ctor_params_cert_ok (G : benv) (k : kername) (c : Env.constant_body) : bool :=
  match decode_cert k with
  | Some (n, mask) =>
    is_ctor_params_cert k &&
    existsb (fun '(k', d) =>
      match d, decode_kn k' with
      | Env.InductiveDecl m, Some (_, mask', false) =>
        N.eqb mask mask' &&
        match block_body m with
        | Some b =>
          existsb (fun cd => String.eqb (Env.cstr_name cd) (show_name n) &&
            match ctor_type_of_cert m b c (Env.cstr_type cd) with Some _ => true | None => false end)
            (Env.ind_ctors b)
        | None => false
        end
      | _, _ => false
      end) (KernameMap.elements (bv_decls G))
  | None => false
  end.

(** *** Recursors *)

(** [t = mkApps rhs extra] with [#|extra| = n]. *)
Definition split_args (n : nat) (t : term) : option (term * list term) :=
  match t with
  | tApp h args =>
    if Nat.ltb (List.length args) n then None else
    let k := List.length args - n in
    Some (match firstn k args with [] => h | xs => tApp h xs end, skipn k args)
  | _ => None
  end.

(** The rule of constructor [cd] whose right-hand side is [rhs]. *)
Definition rule_of (G : benv) (be : back_env) (npars : nat) (cd : Env.constructor_body) (rhs : term) :
    option xrule :=
  x <- lean_of_term G be None rhs ;;
  Some {| xru_ctor := name_of_string (Env.cstr_name cd); xru_nfields := count_after npars (Env.cstr_type cd);
          xru_rhs := x |}.

(** The elimination on the major premise [rel 0] under the [total]
    binders of the recursor type: branch [j] is the rule head of
    constructor [j], applied to the parameters, motive and minor premises
    and to the fields.  The predicate is derived data and is not read. *)
Definition case_heads (ki : inductive) (npars prefix total : nat) (ctors : list Env.constructor_body) (t : term) :
    option (list term) :=
  match t with
  | tCase ci _ (tRel 0) brs =>
    if eq_inductive ci.(ci_ind) ki && Nat.eqb ci.(ci_npar) npars &&
       Nat.eqb (List.length brs) (List.length ctors) then
      omap (fun '(cd, br) =>
        let nf := count_after npars (Env.cstr_type cd) in
        if negb (Nat.eqb (List.length br.(bcontext)) nf) then None else
        r <- split_args (prefix + nf) br.(bbody) ;;
        if terms_eqb (snd r) (map (lift0 nf) (vars prefix total) ++ vars nf nf) then Some (fst r) else None)
        (combine ctors brs)
    else None
  | _ => None
  end.

(** The fields of the eta-record form: the projections of the major
    premise. *)
Definition eta_fields (ki : inductive) (npars nf : nat) : list term :=
  list_init nf (fun j => tProj {| proj_ind := ki; proj_npars := npars; proj_arg := j |} (rel 0)).

(** The fields of the indexed-singleton form: the indices of the major
    premise that the constructor's indices name. *)
Definition indexed_fields (cd : Env.constructor_body) (nf prefix total ni : nat) : option (list term) :=
  let indices := list_init ni (fun j => rel (total - 1 - prefix - j)) in
  match imap (fun j => find_rel (nf - 1 - j) indices (Env.cstr_indices cd) 0) (seq 0 nf) with
  | IOk fields => all_some fields
  | _ => None
  end.

(** The two forms without an elimination, for one constructor: the rule
    head applied to the parameters, motive and minor premise and to the
    fields, as projections or as indices. *)
Definition single_head (ki : inductive) (npars prefix total ni : nat) (ctors : list Env.constructor_body)
    (t : term) : option (list term) :=
  match ctors with
  | [cd] =>
    let nf := count_after npars (Env.cstr_type cd) in
    r <- split_args (prefix + nf) t ;;
    let fields := skipn prefix (snd r) in
    if terms_eqb (firstn prefix (snd r)) (vars prefix total) &&
       (terms_eqb fields (eta_fields ki npars nf) ||
        match indexed_fields cd nf prefix total ni with Some fs => terms_eqb fields fs | None => false end)
    then Some [fst r]
    else None
  | _ => None
  end.

(** The inductive block [ki] of [G], with its one body. *)
Definition block_of (G : benv) (ki : kername) : option (Env.mutual_inductive_body * Env.one_inductive_body) :=
  match lookup G ki with
  | Some (Env.InductiveDecl m) => b <- block_body m ;; Some (m, b)
  | _ => None
  end.

(** The instance of a declaration at its own universes, from its universe
    context. *)
Definition own_instance_of (u : universes_decl) : Instance.t :=
  match u with
  | Polymorphic_ctx (names, _) => map (fun i => Universe.of_level (Level.lvar i)) (seq 0 (List.length names))
  | Monomorphic_ctx => []
  end.

(** The structure of the recursor [k] ([build_recursor]): the inductive
    it belongs to, the products of its type and the rule heads, in the
    order of the constructors.  Its type ends in the major premise, of the
    inductive.  Its body is [fun ds => e] over the products [ds] of the
    type, under a fixpoint on the major premise exactly when the inductive
    is recursive, where the recursor's own references are the fixpoint's
    variable; [e] is one of the three forms above, so that swapped
    branches give swapped heads. *)
Definition rec_heads (G : benv) (k : kername) (c : Env.constant_body) :
    option (inductive * Env.context * list term) :=
  match decode_kn k with
  | Some (n, _, true) =>
    body <- Env.cst_body c ;;
    let ty := Env.cst_type c in
    let ds := fst (products ty) in
    let total := List.length ds in
    major <- nth_error ds (total - 1) ;;
    match fst (deapp (decl_type major)) with
    | tInd ({| inductive_mind := ki; inductive_ind := 0 |} as ii) _ =>
      mb <- block_of G ki ;;
      let '(m, b) := mb in
      let npars := Env.ind_npars m in
      let ni := count_after npars (Env.ind_type b) in
      let ctors := Env.ind_ctors b in
      let prefix := npars + 1 + List.length ctors in
      if negb (Nat.eqb total (prefix + ni + 1)) then None else
      lam <- (match Env.ind_finite m, body with
        | Finite, tFix [d] 0 =>
          if Nat.eqb d.(rarg) (total - 1) && same_upto_relevance d.(dtype) ty &&
             name_eqb (name_of_binder d.(dname)) (canon_name n)
          then unabstract (tConst k (own_instance_of (Env.cst_universes c))) 0 d.(dbody) else None
        | BiFinite, tFix _ _ | Finite, _ | CoFinite, _ => None
        | BiFinite, _ => Some body
        end) ;;
      r <- peel_lambdas total lam ;;
      if negb (same_upto_relevance lam (lambdas ds (snd r))) then None else
      heads <- (match case_heads ii npars prefix total ctors (snd r) with
        | Some hs => Some hs
        | None => single_head ii npars prefix total ni ctors (snd r)
        end) ;;
      Some (ii, ds, heads)
    | _ => None
    end
  | _ => None
  end.

(** The recursor [k] read at [be] ([build_recursor]), and the inductive
    it belongs to: [rec_heads], with the rule heads read in the order of
    the constructors. *)
Definition back_rec (G : benv) (be : back_env) (k : kername) (c : Env.constant_body) :
    option (kername * xrec) :=
  match decode_kn k with
  | Some (n, mask, true) =>
    if negb (N.eqb mask be.(be_mask)) || negb (univs_ok be (Env.cst_universes c)) then None else
    r <- rec_heads G k c ;;
    let '(ii, _, heads) := r in
    mb <- block_of G (inductive_mind ii) ;;
    let '(m, b) := mb in
    let npars := Env.ind_npars m in
    let ctors := Env.ind_ctors b in
    rules <- omap (fun '(cd, h) => rule_of G be npars cd h) (combine ctors heads) ;;
    tyx <- lean_of_term G be None (Env.cst_type c) ;;
    Some (inductive_mind ii, {| xrec_name := canon_name n; xrec_univs := unmasked be; xrec_type := tyx;
                                xrec_rules := rules; xrec_nparams := npars;
                                xrec_nindices := count_after npars (Env.ind_type b);
                                xrec_nmotives := 1; xrec_nminors := List.length ctors |})
  | _ => None
  end.

(** *** Quotients

    The [Quot] blocks and the constants [Quot.lift] and [Quot.ind] are the
    fixed terms of [LeanQuotient] at their mask; they are compared, not
    read (the body of [Quot.lift] at [SProp] is not a translation of a
    Lean term).  The certificates carry the exported types. *)

(** The first universe of a quotient primitive at [mask], the [Quot]
    block and the instance of [Quot] at it ([build_quotient]). *)
Definition quot_sort (mask : N) : Sort.t :=
  if N.testbit mask 0 then Sort.sSProp else Sort.sType (Universe.of_level (Level.lvar 0)).

Definition quot_at (mask : N) : inductive := ind (kn quot_name (if N.testbit mask 0 then 1 else 0)).

Definition quot_instance (mask : N) : Instance.t :=
  if N.testbit mask 0 then [] else [Universe.of_level (Level.lvar 0)].

Definition is_bifinite (f : recursivity_kind) : bool := match f with BiFinite => true | _ => false end.

(** The [Quot] block [k], as [build_quotient] builds it at the mask of
    [k], up to relevance. *)
Definition quot_block_ok (k : kername) (m : Env.mutual_inductive_body) : bool :=
  match decode_kn k with
  | Some (n, mask, false) =>
    let u := quot_sort mask in
    let qi := quot_at mask in
    let us := quot_instance mask in
    let arity := quot_arity u in
    let cty := quot_constructor_type u qi us in
    name_eqb n quot_name && N.ltb mask 2 &&
    match Env.ind_bodies m, Env.ind_universes m, Env.ind_variance m with
    | [b], Polymorphic_ctx (names, cs), None =>
      Nat.eqb (List.length names) (List.length us) &&
      UnivConstraintSet.equal cs (expected_constraints (List.length us)) && is_bifinite (Env.ind_finite m) &&
      Nat.eqb (Env.ind_npars m) 2 && same_context (Env.ind_params m) (List.rev (fst (products arity))) &&
      String.eqb (Env.ind_name b) "Quot" && is_nil (Env.ind_indices b) &&
      same_term (tSort (Env.ind_sort b)) (tSort u) && same_upto_relevance (Env.ind_type b) arity &&
      match Env.ind_kelim b with IntoAny => true | _ => false end && is_nil (Env.ind_projs b) &&
      match Env.ind_ctors b with
      | [c] =>
        String.eqb (Env.cstr_name c) "Quot.mk" && Nat.eqb (Env.cstr_arity c) 1 &&
        is_nil (Env.cstr_indices c) &&
        same_context (Env.cstr_args c) (List.rev (skipn 2 (fst (products cty)))) &&
        match unabstract (tInd qi us) 0 (Env.cstr_type c) with
        | Some t => same_upto_relevance t cty
        | None => false
        end
      | _ => false
      end
    | _, _, _ => false
    end
  | _ => false
  end.

(** The constants [Quot.lift] and [Quot.ind] at the mask of [k], up to
    relevance.  [Quot.lift]'s type refers to [Eq] at the second universe,
    as an inductive (a file declaring [Eq] otherwise fails here). *)
Definition quot_const_ok (k : kername) (c : Env.constant_body) : bool :=
  match decode_kn k, Env.cst_body c, Env.cst_universes c with
  | Some (n, mask, false), Some body, Polymorphic_ctx (names, cs) =>
    let u := quot_sort mask in
    let qi := quot_at mask in
    let us := quot_instance mask in
    let expected :=
      if name_eqb n quot_lift_name && N.ltb mask 4 then
        let vi := Universe.of_level (Level.lvar (if N.testbit mask 0 then 0 else 1)) in
        let v := if N.testbit mask 1 then Sort.sSProp else Sort.sType vi in
        let eq := if N.testbit mask 1 then tInd (ind (kn eq_name 1)) [] else tInd (ind (kn eq_name 0)) [vi] in
        let ty := quot_lift_type u v eq qi us in
        Some (2, ty, quot_lift_body u qi us ty)
      else if name_eqb n quot_ind_name && N.ltb mask 2 then
        let ty := quot_ind_type u qi us in
        Some (1, ty, quot_ind_body u qi us ty)
      else None in
    match expected with
    | Some (arity, ty, b) =>
      Nat.eqb (List.length names + popcount mask) arity &&
      UnivConstraintSet.equal cs (expected_constraints (List.length names)) &&
      same_upto_relevance (Env.cst_type c) ty && same_upto_relevance body b
    | None => false
    end
  | _, _, _ => false
  end.

Definition quot_kind_of (n : lean_name) : option quot_kind :=
  if name_eqb n quot_name then Some QType
  else if name_eqb n quot_mk_name then Some QCtor
  else if name_eqb n quot_lift_name then Some QLift
  else if name_eqb n quot_ind_name then Some QInd
  else None.

(** A quotient certificate read at [be]: its body is the canonical
    reference to the primitive named by its label, its type is the
    exported type. *)
Definition back_quot_cert (G : benv) (be : back_env) (k : kername) (c : Env.constant_body) :
    option xquot :=
  if negb (is_quot_cert k) then None else
  r <- decode_cert k ;;
  let '(n, mask) := r in
  kind <- quot_kind_of n ;;
  body <- Env.cst_body c ;;
  let arity := match kind with QLift => 2 | _ => 1 end in
  let canonical := match kind with
    | QType => tInd (quot_at mask) (quot_instance mask)
    | QCtor => tConstruct (quot_at mask) 0 (quot_instance mask)
    | QLift | QInd => tConst (kn n mask) (own_instance be)
    end in
  if N.eqb mask be.(be_mask) && Nat.eqb (List.length be.(be_names)) arity &&
     univs_ok be (Env.cst_universes c) && same_upto_relevance body canonical
  then
    ty <- lean_of_term G be None (Env.cst_type c) ;;
    Some {| xq_kind := kind; xq_name := canon_name n; xq_univs := unmasked be; xq_type := ty |}
  else None.

(** *** Constants and environments *)

(** The universe parameters of the mask-0 declaration [k0], an inductive
    block if [isind], else a constant. *)
Definition names_at (G : benv) (k0 : kername) (isind : bool) : option (list lean_name) :=
  d <- lookup G k0 ;;
  if Bool.eqb (is_ind_decl d) isind then univ_names (decl_universes d) else None.

(** The constant [k] read at [be] ([build_constant]): an axiom, or a
    definition (a theorem comes back as a definition). *)
Definition back_const (G : benv) (be : back_env) (k : kername) (c : Env.constant_body) : option xconst :=
  match decode_kn k with
  | Some (n, mask, false) =>
    if negb (N.eqb mask be.(be_mask)) || negb (univs_ok be (Env.cst_universes c)) then None else
    ty <- lean_of_term G be None (Env.cst_type c) ;;
    body <- (match Env.cst_body c with
      | Some b => b' <- lean_of_term G be None b ;; Some (Some b')
      | None => Some None
      end) ;;
    Some {| xc_name := canon_name n; xc_univs := unmasked be; xc_type := ty; xc_body := body; xc_theorem := false |}
  | _ => None
  end.

(** [r] added to the recursors of the inductive named [iname] in [xs]. *)
Definition attach (iname : lean_name) (r : xrec) (xs : list xdecl) : list xdecl :=
  map (fun d => match d with
    | XDInd i =>
      if name_eqb (xi_name i) iname then
        XDInd {| xi_name := xi_name i; xi_univs := xi_univs i; xi_type := xi_type i; xi_nparams := xi_nparams i;
                 xi_nindices := xi_nindices i; xi_recursive := xi_recursive i; xi_ctors := xi_ctors i;
                 xi_recs := List.app (xi_recs i) [r] |}
      else d
    | d => d
    end) xs.

(** ** Environments read back

    [back_x ds Σ] reads every declaration of a checked environment [Σ]
    (in normal form, [norm_template]) back, given the declarations [ds]
    of the input ([resolve f]):

    - the kernel names of [Σ] are distinct ([first_dup_kn]), so that
      [lookup] finds the declaration being read;
    - every declaration must be recognised: an inductive block
      ([back_ind]), a recursor ([back_rec]), a constant ([back_const]), a
      [Quot] block ([quot_block_ok]) or a constant [Quot.lift] or
      [Quot.ind] ([quot_const_ok]) (any declaration that is not a
      recursor and whose name is one of these in normal form,
      [is_quot_primitive_name]), a quotient certificate
      ([back_quot_cert]) or a constructor-parameter certificate
      ([ctor_params_cert_ok]);
    - a declaration at a mask [m] needs the declaration of its name at
      mask 0, of the same kind (for a quotient certificate, the
      certificate at mask 0), whose universe parameters it is read with;
      their normal forms must be distinct;
    - every reading, at every mask, is its own normal form at mask 0
      ([is_canon], [is_canon_rec]; a recursor at mask 0 for the
      constructors of the inductive it is attached to): the translation
      writes declarations in normal form, and then two readings with one
      normal form are one reading;
    - a [Quot] block or constant needs its certificate, and a certificate
      of [Quot], [Quot.lift] or [Quot.ind] the declaration it certifies,
      with the same universe context; the constructor of [Quot] reads
      only with the certificate of [Quot.mk] at its mask ([ctor_name]);
    - a declaration at a mask [m <> 0], read back and brought to normal
      form at mask 0 of its own (unmasked) parameters, must be equal
      ([xdecl_eqb], [xrec_eqb]) to the input's declaration of the same
      name in normal form ([canon_name]), in normal form at [m]
      ([canon_decl_at], [canon_rec_at]; an inductive block
      without its recursors, which have their own masks);
    - the declarations at mask 0 are the result: the inductive blocks
      with their recursors, the constants, the quotient primitives (from
      their certificates), brought to normal form ([canon_x_with] the
      heads of the input).

    [back_lean] then requires the result to be, structurally, the normal
    form [canon_x] of the input.

    [back_x_explain] says which declaration fails, and why. *)

(** The input's declarations by name in normal form ([canon_name]), its
    recursors with their inductive, and the heads of its normal form
    ([heads_of]).  A declaration at a mask [m <> 0] is looked up by the
    normal form of its name ([back_entry]): the key, not a check, so that
    the declaration it is pinned to is the one [canon_kn] identifies it
    with (a relaxation over looking up its name as written). *)
Record raw_input := {
  ri_decls : KernameMap.t xdecl;
  ri_recs : KernameMap.t (xind * xrec);
  ri_heads : KernameSet.t }.

Definition raw_input_of (ds : list xdecl) : raw_input :=
  {| ri_decls := fold_left (fun m d => KernameMap.add (name_key (canon_name (xdecl_name d))) d m) ds (KernameMap.empty _);
     ri_recs := fold_left (fun m d => match d with
       | XDInd i => fold_left (fun m r => KernameMap.add (name_key (canon_name (xrec_name r))) (i, r) m) (xi_recs i) m
       | _ => m
       end) ds (KernameMap.empty _);
     ri_heads := heads_of ds |}.

Definition without_recs (i : xind) : xind :=
  {| xi_name := xi_name i; xi_univs := xi_univs i; xi_type := xi_type i; xi_nparams := xi_nparams i;
     xi_nindices := xi_nindices i; xi_recursive := xi_recursive i; xi_ctors := xi_ctors i; xi_recs := [] |}.

(** The reading [x] of a declaration at mask [m] (in normal form at mask
    0 of its own parameters) and the input's declaration [d] (in normal
    form at [m]) are equal ([xdecl_eqb], structurally: the printers are
    not injective). *)
Definition same_at (heads : KernameSet.t) (m : N) (x d : xdecl) : bool :=
  match canon_decl_at heads 0 x, canon_decl_at heads m d with
  | Some a, Some b => xdecl_eqb a b
  | _, _ => false
  end.

Definition same_rec_at (heads : KernameSet.t) (ctors : list lean_name) (m : N) (x r : xrec) : bool :=
  match canon_rec_at heads ctors 0 x, canon_rec_at heads ctors m r with
  | Some a, Some b => xrec_eqb a b
  | _, _ => false
  end.

(** A reading is its own normal form at mask 0 ([xdecl_eqb],
    [xrec_eqb]): what the translation writes is in normal form, and two
    readings with the same normal form are then the same. *)
Definition is_canon (heads : KernameSet.t) (x : xdecl) : bool :=
  match canon_decl_at heads 0 x with Some y => xdecl_eqb y x | None => false end.

Definition is_canon_rec (heads : KernameSet.t) (ctors : list lean_name) (r : xrec) : bool :=
  match canon_rec_at heads ctors 0 r with Some y => xrec_eqb y r | None => false end.

(** The declarations at mask 0 read so far, and the recursors at mask 0
    with the name of their inductive, newest first. *)
Record bstate := { bs_decls : list xdecl; bs_recs : list (lean_name * xrec) }.

Definition add_decl (st : bstate) (x : xdecl) : bstate :=
  {| bs_decls := x :: bs_decls st; bs_recs := bs_recs st |}.

Definition bfail {A} (k : kername) (msg : string) : string + A := inl (string_of_kername k ^ ": " ^ msg).

Definition need {A} (k : kername) (msg : string) (o : option A) : string + A :=
  match o with Some a => inr a | None => bfail k msg end.

Definition check (k : kername) (msg : string) (b : bool) : string + unit :=
  if b then inr tt else bfail k msg.

Local Notation "x <-- m ;; k" := (match m with inr x => k | inl e => inl e end)
  (at level 100, m at next level, right associativity, only parsing).

Definition as_const (d : Env.global_decl) : option Env.constant_body :=
  match d with Env.ConstantDecl c => Some c | _ => None end.

(** The quotient certificate of the primitive [k] ([build_quotient]). *)
Definition quot_cert_of (k : kername) : kername := (MPfile ["LeanDirectQuotSignatures"], snd k).

(** A [Quot] block or constant [k] with universes [u]: its certificate is
    there, with the same universe context. *)
Definition certified (G : benv) (k : kername) (u : universes_decl) : string + unit :=
  cert <-- need k "a quotient primitive without its certificate" (lookup G (quot_cert_of k)) ;;
  check k "universes differ from its certificate's" (univs_eqb u (decl_universes cert)).

Definition back_entry (ri : raw_input) (G : benv) (st : bstate) (kd : kername * Env.global_decl) :
    string + bstate :=
  let '(k, d) := kd in
  if is_quot_cert k then
    nm <-- need k "not the label of a certificate" (decode_cert k) ;;
    let '(n, m) := nm in
    c <-- need k "a certificate that is not a constant" (as_const d) ;;
    ns <-- need k "no certificate at mask 0" (names_at G (fst k, snd (kn n 0)) false) ;;
    _ <-- check k "universe parameters equal after canon_name" (names_unique ns) ;;
    q <-- need k "does not read back" (back_quot_cert G {| be_names := ns; be_mask := m |} k c) ;;
    _ <-- check k "not in normal form" (is_canon (ri_heads ri) (XDQuot q)) ;;
    _ <-- (match xq_kind q with
      | QCtor => inr tt
      | _ =>
        p <-- need k "certifies a missing primitive" (lookup G (kn n m)) ;;
        check k "universes differ from the primitive's" (univs_eqb (decl_universes p) (Env.cst_universes c))
      end) ;;
    if N.eqb m 0 then inr (add_decl st (XDQuot q)) else
    r <-- need k "not a declaration of the input" (KernameMap.find (name_key (canon_name n)) (ri_decls ri)) ;;
    _ <-- check k "not the input's declaration at its mask" (same_at (ri_heads ri) m (XDQuot q) r) ;;
    inr st
  else if is_ctor_params_cert k then
    c <-- need k "a certificate that is not a constant" (as_const d) ;;
    _ <-- check k "certifies no constructor" (ctor_params_cert_ok G k c) ;;
    inr st
  else
  nmr <-- need k "not the name of a translated declaration" (decode_kn k) ;;
  let '(n, m, r) := nmr in
  if negb r && is_quot_primitive_name n then
    match d with
    | Env.InductiveDecl mb =>
      _ <-- check k "not the Quot block" (quot_block_ok k mb) ;;
      _ <-- certified G k (Env.ind_universes mb) ;;
      inr st
    | Env.ConstantDecl c =>
      _ <-- check k "not the quotient primitive" (quot_const_ok k c) ;;
      _ <-- certified G k (Env.cst_universes c) ;;
      inr st
    end
  else
  ns <-- need k "no declaration of its kind at mask 0" (names_at G (if r then kn_rec n 0 else kn n 0) (is_ind_decl d)) ;;
  _ <-- check k "universe parameters equal after canon_name" (names_unique ns) ;;
  let be := {| be_names := ns; be_mask := m |} in
  match d with
  | Env.InductiveDecl mb =>
    x <-- need k "does not read back" (back_ind G be k mb) ;;
    _ <-- check k "not in normal form" (is_canon (ri_heads ri) (XDInd x)) ;;
    if N.eqb m 0 then inr (add_decl st (XDInd x)) else
    i <-- need k "not an inductive of the input"
      (match KernameMap.find (name_key (canon_name n)) (ri_decls ri) with Some (XDInd i) => Some i | _ => None end) ;;
    _ <-- check k "not the input's declaration at its mask"
      (same_at (ri_heads ri) m (XDInd x) (XDInd (without_recs i))) ;;
    inr st
  | Env.ConstantDecl c =>
    if r then
      kx <-- need k "does not read back" (back_rec G be k c) ;;
      let '(ki, x) := kx in
      iname <-- need k "the recursor of no inductive" (decl_name_of ki) ;;
      if N.eqb m 0 then inr {| bs_decls := bs_decls st; bs_recs := (iname, x) :: bs_recs st |} else
      ir <-- need k "not a recursor of the input" (KernameMap.find (name_key (canon_name n)) (ri_recs ri)) ;;
      let '(i, rr) := ir in
      let ctors := map (fun c => canon_name (xk_name c)) (xi_ctors i) in
      _ <-- check k "not in normal form" (is_canon_rec (ri_heads ri) ctors x) ;;
      _ <-- check k "not the input's declaration at its mask" (same_rec_at (ri_heads ri) ctors m x rr) ;;
      inr st
    else
      x <-- need k "does not read back" (back_const G be k c) ;;
      _ <-- check k "not in normal form" (is_canon (ri_heads ri) (XDConst x)) ;;
      if N.eqb m 0 then inr (add_decl st (XDConst x)) else
      raw <-- need k "not a declaration of the input" (KernameMap.find (name_key (canon_name n)) (ri_decls ri)) ;;
      _ <-- check k "not the input's declaration at its mask" (same_at (ri_heads ri) m (XDConst x) raw) ;;
      inr st
  end.

(** The recursors [rs] (oldest first) attached to their inductives,
    each in normal form for the constructors of its inductive. *)
Fixpoint attach_all (heads : KernameSet.t) (rs : list (lean_name * xrec)) (xs : list xdecl) :
    string + list xdecl :=
  match rs with
  | [] => inr xs
  | (iname, r) :: rs =>
    if existsb (fun d => match d with XDInd i => name_eqb (xi_name i) iname | _ => false end) xs then
      if forallb (fun d => match d with
        | XDInd i => negb (name_eqb (xi_name i) iname) || is_canon_rec heads (map xk_name (xi_ctors i)) r
        | _ => true
        end) xs
      then attach_all heads rs (attach iname r xs)
      else inl ("the recursor " ^ show_name (xrec_name r) ^ " is not in normal form")
    else inl ("the recursor " ^ show_name (xrec_name r) ^ " of a missing inductive " ^ show_name iname)
  end.

(** The first kernel name that occurs twice. *)
Fixpoint first_dup_kn (seen : KernameSet.t) (ks : list kername) : option kername :=
  match ks with
  | [] => None
  | k :: ks => if KernameSet.mem k seen then Some k else first_dup_kn (KernameSet.add k seen) ks
  end.

Definition back_x_explain (ds : list xdecl) (Σ : Env.global_env) : string + list xdecl :=
  let G := benv_of Σ in
  let ri := raw_input_of ds in
  match first_dup_kn KernameSet.empty (map fst (Env.declarations Σ)) with
  | Some k => bfail k "duplicate kernel name"
  | None =>
    st <-- fold_left (fun acc kd => st <-- acc ;; back_entry ri G st kd) (List.rev (Env.declarations Σ))
             (inr {| bs_decls := []; bs_recs := [] |}) ;;
    xs <-- attach_all (ri_heads ri) (List.rev (bs_recs st)) (List.rev (bs_decls st)) ;;
    match canon_x_with (ri_heads ri) 0 xs with
    | Some ys => inr ys
    | None => inl "the declarations read back have no normal form"
    end
  end.

Definition back_x (ds : list xdecl) (Σ : Env.global_env) : option (list xdecl) :=
  match back_x_explain ds Σ with inr xs => Some xs | inl _ => None end.

(** The back-translation of a checked environment [Σ] for the Lean input
    [f]: a Lean file ([lfile_of]) of the declarations read back from the
    normal form of [Σ], provided they are, structurally ([xdecl_eqb]), the
    normal form of the input's ([canon_x]).  (The pipeline then compares
    the printed files, which is implied: the structural comparison is what
    the injectivity of [LeanErase] rests on, without a decoder of
    [lfile_of].) *)
Definition back_lean (f : lfile) (Σ : Env.global_env) : option lfile :=
  match resolve f with
  | IOk ds =>
    xs <- canon_x ds ;;
    ys <- back_x ds (norm_template Σ) ;;
    if list_eqb xdecl_eqb ys xs then Some (lfile_of ys) else None
  | _ => None
  end.

(** ** Kernel names read back *)

Lemma append_assoc (a b c : string) : (a ++ b) ++ c = a ++ (b ++ c).
Proof. induction a as [|x a ih]; cbn; [reflexivity|]. now rewrite ih. Qed.

Lemma append_nil (a : string) : a ++ String.EmptyString = a.
Proof. induction a as [|x a ih]; cbn; [reflexivity|]. now rewrite ih. Qed.

(** yojson's escape of a string is the concatenation of the escapes of
    its bytes, and the lexer of [ExportJson] reads each back. *)
Lemma yojson_escape_cons b s :
  yojson_escape (String.String b s) = yojson_escape (String.String b String.EmptyString) ++ yojson_escape s.
Proof. destruct b; reflexivity. Qed.

Lemma unescape_aux_yojson_byte b r acc :
  unescape_aux (yojson_escape (String.String b String.EmptyString) ++ r) acc =
  unescape_aux r (String.String b acc).
Proof. destruct b; reflexivity. Qed.

Lemma unescape_aux_yojson s r acc :
  unescape_aux (yojson_escape s ++ String.String Byte.x22 r) acc = Some (String.rev s acc, r).
Proof.
  induction s as [|b s ih] in acc |- *; [reflexivity|].
  rewrite yojson_escape_cons, append_assoc, unescape_aux_yojson_byte, ih. reflexivity.
Qed.

Lemma string_of_N_app n r : string_of_N n ++ r = print_N n r.
Proof. unfold string_of_N, print_N. now rewrite <- print_uint_app. Qed.

Definition render_comp (c : lean_comp) : string :=
  match c with
  | NStr s => """" ^ yojson_escape s ^ """"
  | NNum n => string_of_N n
  end.

Lemma render_name_eq n : render_name n = "[" ^ String.concat "," (map render_comp n) ^ "]".
Proof. reflexivity. Qed.

Lemma render_comp_head c r :
  exists b s, render_comp c ++ r = String.String b s /\ value_head b = true.
Proof.
  destruct c as [s|n]; cbn [render_comp].
  - now exists Byte.x22, ((yojson_escape s ^ """") ++ r).
  - rewrite string_of_N_app.
    destruct (print_N_head n r) as (b & s & d & e & hd). exists b, s. split; [exact e|].
    unfold value_head. now rewrite hd.
Qed.

Lemma parse_value_render_comp c fuel r :
  no_digit_head r -> 1 <= String.length fuel ->
  parse_value fuel (render_comp c ++ r) = Some (comp_json c, r).
Proof.
  intros hr hf. destruct fuel as [|x fuel]; [cbn in hf; lia|]. cbn [parse_value].
  destruct c as [s|n]; cbn [render_comp comp_json].
  - replace (("""" ^ yojson_escape s ^ """") ++ r)
      with (String.String Byte.x22 (yojson_escape s ++ String.String Byte.x22 r))
      by (cbn [String.append]; now rewrite append_assoc).
    cbn -[unescape_aux yojson_escape]. rewrite unescape_aux_yojson. reflexivity.
  - rewrite string_of_N_app.
    destruct (print_N_head n r) as (b & s & d & e & hd).
    rewrite e. cbn [skip_ws].
    replace (is_ws b) with false by (symmetry; apply value_head_not_ws; unfold value_head; now rewrite hd).
    rewrite hd, <- e, parse_number_print_N by exact hr. reflexivity.
Qed.

Lemma parse_elems_render c l acc fuel r :
  S (S (List.length l)) <= String.length fuel ->
  parse_elems fuel (String.concat "," (map render_comp (c :: l)) ++ String.String Byte.x5d r) acc =
  Some (JArr (List.rev acc ++ map comp_json (c :: l)), r).
Proof.
  induction l as [|c' l ih] in c, acc, fuel |- *; intros hf;
    (destruct fuel as [|x fuel]; [cbn in hf; lia|]); cbn [parse_elems String.length List.length] in hf |- *.
  - cbn [map String.concat].
    rewrite parse_value_render_comp by (cbn; reflexivity || lia).
    cbn -[List.rev']. rewrite rev'_rev. reflexivity.
  - cbn [map]. change (String.concat "," (render_comp c :: render_comp c' :: map render_comp l))
      with (render_comp c ++ "," ++ String.concat "," (map render_comp (c' :: l))).
    rewrite append_assoc, parse_value_render_comp by (cbn; reflexivity || lia).
    cbn -[parse_elems String.concat map]. rewrite ih by lia.
    cbn. now rewrite <- List.app_assoc.
Qed.

Lemma length_concat_render l : List.length l <= String.length (String.concat "," (map render_comp l)).
Proof.
  assert (hc : forall c, 1 <= String.length (render_comp c)).
  { intros c. destruct (render_comp_head c String.EmptyString) as (b & s & e & _).
    rewrite append_nil in e. rewrite e. cbn. lia. }
  induction l as [|c l ih]; [cbn; lia|]. destruct l as [|c' l].
  - cbn [map String.concat List.length]. apply hc.
  - change (String.concat "," (map render_comp (c :: c' :: l)))
      with (render_comp c ++ "," ++ String.concat "," (map render_comp (c' :: l))).
    rewrite !length_app. cbn [String.length]. specialize (hc c). cbn [List.length] in *. lia.
Qed.

Lemma parse_render_name n fuel r :
  S (S (List.length n)) <= String.length fuel ->
  parse_value fuel (render_name n ++ r) = Some (name_json n, r).
Proof.
  intros hf. destruct fuel as [|x fuel]; [cbn in hf; lia|].
  replace (render_name n ++ r)
    with (String.String Byte.x5b (String.concat "," (map render_comp n) ++ String.String Byte.x5d r))
    by (rewrite render_name_eq; cbn [String.append]; now rewrite append_assoc).
  destruct n as [|c l]; [reflexivity|].
  cbn -[String.concat map parse_elems String.append].
  destruct (render_comp_head c (match l with
      | [] => String.String Byte.x5d r
      | _ => "," ++ String.concat "," (map render_comp l) ++ String.String Byte.x5d r end))
    as (b & s & e & hb).
  assert (e' : String.concat "," (map render_comp (c :: l)) ++ String.String Byte.x5d r = String.String b s).
  { rewrite <- e. destruct l; cbn [map String.concat]; [reflexivity|].
    rewrite !append_assoc. reflexivity. }
  rewrite e', (skip_ws_value_head b s hb). destruct (value_head_not_close b hb) as [-> _].
  rewrite <- e', parse_elems_render by (cbn [String.length List.length] in hf; lia).
  reflexivity.
Qed.

Lemma lean_name_of_name_json n : lean_name_of_json (name_json n) = Some n.
Proof. induction n as [|[s|m] n ih]; cbn in *; [reflexivity| |]; now rewrite ih. Qed.

Lemma decode_label_kn n m : decode_label (render_name n ^ "@" ^ string_of_N m) = Some (n, m).
Proof.
  unfold decode_label, parse_json.
  rewrite parse_render_name.
  2: { rewrite length_app, render_name_eq, !length_app. cbn [String.length].
       pose proof (length_concat_render n). lia. }
  cbn [String.append ByteCompare.eqb]. change (ByteCompare.eqb "@"%byte "@"%byte) with true.
  cbv iota. unfold string_of_N.
  destruct (print_N_head m String.EmptyString) as (b & s & d & e & hd).
  rewrite e, hd, <- e, parse_number_print_N by exact I. cbn -[lean_name_of_json name_json].
  now rewrite lean_name_of_name_json.
Qed.

Lemma kername_eqb_refl (k : kername) : Kername.eqb k k = true.
Proof. exact (ReflectEq.eqb_refl k). Qed.

Lemma kername_eqb_eq (k k' : kername) : Kername.eqb k k' = true -> k = k'.
Proof. exact (ReflectEq.eqb_eq k k'). Qed.

Theorem decode_kn_kn n m : decode_kn (kn n m) = Some (n, m, false).
Proof. unfold decode_kn. cbn [snd kn]. rewrite decode_label_kn, kername_eqb_refl. reflexivity. Qed.

Theorem decode_kn_rec n m : decode_kn (kn_rec n m) = Some (n, m, true).
Proof.
  unfold decode_kn. cbn [snd kn_rec]. rewrite decode_label_kn, kername_eqb_refl.
  destruct (Kername.eqb (kn n m) (kn_rec n m)) eqn:e; [|reflexivity].
  apply kername_eqb_eq in e. discriminate.
Qed.

(** What [decode_kn] returns names its input. *)
Theorem decode_kn_spec k n m r :
  decode_kn k = Some (n, m, r) -> k = if r then kn_rec n m else kn n m.
Proof.
  unfold decode_kn. destruct (decode_label (snd k)) as [[n' m']|]; [|discriminate].
  destruct (Kername.eqb (kn n' m') k) eqn:e1.
  - intros [= <- <- <-]. symmetry. now apply kername_eqb_eq.
  - destruct (Kername.eqb (kn_rec n' m') k) eqn:e2; [|discriminate].
    intros [= <- <- <-]. symmetry. now apply kername_eqb_eq.
Qed.
