(* Distributed under the terms of the MIT license. *)
(** * Lean exports: the normal form of the round trip

    The comparison normal form of Lean input: the declarations of a file, as [resolve]
    reads them, are brought to the form in which the back-translation
    of a checked environment ([LeanBack]) gives them, and printed as a
    Lean file.  Nothing here calls the translation ([LeanTranslate]
    provides the syntax and [resolve] only): the semantics of levels is
    stated again, independently of [LeanTranslate.level].

    - Names: [name_of_string] reads a dotted rendering back (all-digit
      components are numbers), [canon_name] is the normal form of a name
      through its rendering [show_name].
    - Levels ([norm_xlev ns m]): the level of a declaration with the
      universe parameters [ns], specialised at the sort mask [m] (bit [i]
      set when the [i]-th parameter is [SProp]).  A level is either
      [SProp] or a set of atoms [(base, offset)], the base being zero or
      the [i]-th unmasked parameter: [0] is [SProp]; a parameter is
      [SProp] if masked, else the atom [(i, 0)] (a parameter stands for a
      level [>= 1], which is why level zero is [SProp] and not [Set]);
      [succ] of [SProp] is the atom [(zero, 1)], of a set adds one to
      every atom; [max] is the union, with [SProp] as its unit; [imax a b]
      is [b] if [b] is [SProp], else [max a b].  The set is read back as
      the right-nested [max] of its atoms in the order of
      [LevelExprSet]/[LevelExpr.compare] (zero before the parameters,
      then by index, then by offset), the parameters by their canonical
      names; redundant atoms are kept ([u+1] and [u+2] both stay, as in
      [Universe.sup]).  This is what the translation's [level] computes
      under [universe_context], and what [LeanBack.lean_of_sort] reads
      back, but stated by the same author with the same reading of Lean's
      semantics of levels.
    - [canon_decl_at heads m] (and [canon_rec_at] for a recursor): a
      declaration at the mask [m].  Names are replaced by their normal
      form [canon_name] (constants, constructors, recursors, binders,
      universe parameters, projections); the masked universe parameters
      leave the parameter list; levels are normalised as above; [natVal]
      literals are chains of [Nat.succ] over [Nat.zero] (at most 100000,
      as the translation); a binder chain [fun x1 .. xn => c x1 .. xn]
      (lets skipped, as [TemplateContract.contract_heads]) whose head [c]
      is in [heads] (the inductive types and constructors of the file,
      [Quot] and [Quot.mk]) is [c] ([contract_x]; also inside constructor
      types, where the block itself is such a head, and the checked side,
      read back, is brought to the same normal form); the binder names
      of a constructor's parameters are the arity's (not their types);
      theorems are definitions; the rules of a recursor are in the order
      of the constructors; recursors are sorted by the rendering
      ([render_name]) of their names.  A declaration with an unbound or a
      [Prop] level, a string literal, a natural literal beyond 100000,
      more than 12 universe parameters, a mask with a bit beyond them,
      universe parameter names that are equal after [canon_name], a
      constructor type with fewer products than parameters, or a recursor
      whose rules are not one per constructor has no normal form.
    - [canon_x] ([canon_x_at 0]): every declaration at mask 0, sorted by
      the rendering of its name; a file with two declarations (or
      constructors, or recursors) whose names are equal after
      [canon_name] has no normal form.  Nor has a file whose normal form
      [resolve] would not read back ([lean_readable]): an inductive
      without recursors whose recursor name (which [resolve] reserves)
      is, after [canon_name], the name of another declaration, or a
      recursor whose name in normal form is not that of its inductive
      followed by [rec] (the inductive [[NStr ""]] has the normal form
      [[]], its recursor [[NStr ""; NStr "rec"]] does not become
      [[NStr "rec"]]), or a reserved name that is, after [canon_name],
      [Quot.sound], which [resolve] declines ([LeanTranslate.reserve]).
    - [lfile_of]: a Lean file of declarations, with the canonical meta
      object [{"format":{"version":"3.1.0"}}]; names, levels and
      expressions are hash-consed (a record is emitted once, keyed by its
      contents); ids are dense, in order of first use; binder infos are
      [default], [nondep] is false, definitions are [safe] with hints
      [regular 0], [all] is the declaration itself.  Main result:
      [lfile_of_wf], every such file is [lean_wf].
    - [norm_lean]: [lfile_of (canon_x (resolve f))], or the file
      [no_normal_form] when [resolve] or [canon_x] fails ([norm_lean_wf]);
      no [lfile_of] prints as [no_normal_form] ([print_no_normal_form]),
      so a file without a normal form never validates.
    - [print_xdecl]: a one-line rendering of a declaration (for
      diagnostics and the comparison of declarations at other masks).

    Not compared, beyond the above: what [resolve] drops ([mdata],
    binder infos, [nondep], the hints and the [safety] of definitions,
    [all], [isReflexive], [k], [isUnsafe] (checked false by [resolve]),
    [numNested] (checked 0)); the [def]/[thm]/[opaque] tag (a theorem is
    accepted as a definition, an opaque definition likewise). *)
From Stdlib Require Import List NArith Bool Lia MSetPositive.
From MetaRocq.Utils Require Import utils bytestring ByteCompare.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Export Require Import ExportJson ExportJsonCodec ExportMeta LeanAst LeanFormat LeanQuotient LeanTranslate.
Import ListNotations.
Local Open Scope bs_scope.

Set Default Goal Selector "!".

Local Notation "x <- m ;; k" := (match m with Some x => k | None => None end)
  (at level 100, m at next level, right associativity, only parsing).

Fixpoint omap {A B} (f : A -> option B) (l : list A) : option (list B) :=
  match l with
  | [] => Some []
  | x :: l => y <- f x ;; ys <- omap f l ;; Some (y :: ys)
  end.

(** ** Sorting *)

Fixpoint merge_by {A} (key : A -> string) (l1 : list A) : list A -> list A :=
  match l1 with
  | [] => fun l2 => l2
  | x :: l1' =>
    fix merge_r (l2 : list A) : list A :=
      match l2 with
      | [] => l1
      | y :: l2' =>
        match String.compare (key y) (key x) with
        | Lt => y :: merge_r l2'
        | _ => x :: merge_by key l1' l2
        end
      end
  end.

Fixpoint halves {A} (l : list A) : list A * list A :=
  match l with
  | x :: y :: l => let '(a, b) := halves l in (x :: a, y :: b)
  | l => (l, [])
  end.

(** [fuel] only makes the recursion structural: [halves] splits a list of
    length [n >= 2] into two lists of length at most [n - 1], so a fuel of
    the length of the list is never exhausted on a list of two elements or
    more (and lists of length [0] or [1] are sorted). *)
Fixpoint sort_fuel {A} (key : A -> string) (fuel : nat) (l : list A) : list A :=
  match fuel with
  | 0 => l
  | S fuel =>
    match l with
    | [] | [_] => l
    | _ => let '(a, b) := halves l in merge_by key (sort_fuel key fuel a) (sort_fuel key fuel b)
    end
  end.

(** A merge sort by [key] (in byte order of the keys), stable. *)
Definition sort_by {A} (key : A -> string) (l : list A) : list A := sort_fuel key (List.length l) l.

(** ** Names *)

(** The components of a string between dots. *)
Fixpoint split_dots (s : string) : list string :=
  match s with
  | String.EmptyString => [String.EmptyString]
  | String.String b s =>
    let parts := split_dots s in
    if ByteCompare.eqb b "."%byte then String.EmptyString :: parts
    else match parts with
      | c :: cs => String.String b c :: cs
      | [] => [String.String b String.EmptyString]
      end
  end.

(** A component: a number if it is the decimal rendering of one (all
    digits, no leading zero except in ["0"]), else a string. *)
Definition comp_of_string (c : string) : lean_comp :=
  match c with
  | String.String b _ =>
    match digit_of_byte b, parse_number c with
    | Some _, (JNum n, String.EmptyString) => if String.eqb (string_of_N n) c then NNum n else NStr c
    | _, _ => NStr c
    end
  | String.EmptyString => NStr c
  end.

(** The inverse of [show_name] on names whose string components contain
    no dot and are not the rendering of a number; the empty string is the
    anonymous name (so [[NStr ""]] reads back as [[]]). *)
Definition name_of_string (s : string) : lean_name :=
  match s with
  | String.EmptyString => []
  | _ => map comp_of_string (split_dots s)
  end.

(** The normal form of a name: names that render alike are identified
    ([[NStr "a.b"]] and [[NStr "a"; NStr "b"]], [[NStr "1"]] and
    [[NNum 1]]). *)
Definition canon_name (n : lean_name) : lean_name := name_of_string (show_name n).

(** Names that render alike are one name, so two of them in a list are a
    duplicate. *)
Definition names_unique (ns : list lean_name) : bool :=
  match fold_left (fun acc n =>
    match acc with
    | Some seen => if KernameSet.mem (name_key n) seen then None else Some (KernameSet.add (name_key n) seen)
    | None => None
    end) ns (Some KernameSet.empty) with
  | Some _ => true
  | None => false
  end.

(** ** Levels under a mask *)

(** The universe parameters of [ns] whose bit in [m] is clear, in order. *)
Definition unmasked_at (ns : list lean_name) (m : N) : list lean_name :=
  map snd (filter (fun '(i, _) => negb (N.testbit m (N.of_nat i))) (combine (seq 0 (List.length ns)) ns)).

Fixpoint succs (k : nat) (l : xlev) : xlev :=
  match k with 0 => l | S k => LvSucc (succs k l) end.

(** An atom: zero ([None]) or the [i]-th unmasked parameter, and an
    offset. *)
Definition atom : Type := option nat * nat.

(** The order of [LevelExpr.compare] on [(lzero, k)] and [(lvar i, k)]. *)
Definition atom_compare (a b : atom) : comparison :=
  match a, b with
  | (None, k), (None, k') => Nat.compare k k'
  | (None, _), (Some _, _) => Lt
  | (Some _, _), (None, _) => Gt
  | (Some i, k), (Some i', k') =>
    match Nat.compare i i' with
    | Eq => Nat.compare k k'
    | c => c
    end
  end.

(** The union of two sorted lists of atoms without duplicates. *)
Fixpoint atoms_union (l1 : list atom) : list atom -> list atom :=
  match l1 with
  | [] => fun l2 => l2
  | x :: l1' =>
    fix union_r (l2 : list atom) : list atom :=
      match l2 with
      | [] => l1
      | y :: l2' =>
        match atom_compare x y with
        | Lt => x :: atoms_union l1' l2
        | Eq => x :: atoms_union l1' l2'
        | Gt => y :: union_r l2'
        end
      end
  end.

(** A level: [None] is [SProp], [Some s] the maximum of the atoms [s]
    (sorted, without duplicates). *)
Definition nlevel : Type := option (list atom).

Definition nl_max (a b : nlevel) : nlevel :=
  match a, b with
  | None, b => b
  | a, None => a
  | Some s, Some s' => Some (atoms_union s s')
  end.

Definition nl_succ (a : nlevel) : nlevel :=
  match a with
  | None => Some [(None, 1)]
  | Some s => Some (map (fun '(b, k) => (b, S k)) s)
  end.

(** The parameter [n] (its first occurrence in [ns], from position
    [pos], [idx] unmasked ones before it): [Some None] if it is masked,
    [Some (Some i)] if it is the [i]-th unmasked one. *)
Fixpoint param_at (n : lean_name) (ns : list lean_name) (m : N) (pos idx : nat) : option (option nat) :=
  match ns with
  | [] => None
  | n' :: ns =>
    let masked := N.testbit m (N.of_nat pos) in
    if name_eqb n n' then Some (if masked then None else Some idx)
    else param_at n ns m (S pos) (if masked then idx else S idx)
  end.

(** The level [l] of a declaration with the parameters [ns] at mask [m];
    [None] if a parameter is unbound.  The first argument of an [imax]
    whose second is [SProp] is evaluated (its parameters must be bound,
    as Lean requires of every level of a declaration) and discarded; the
    translation's [level] does not evaluate it, so a file with such an
    unbound parameter has no normal form, although it is accepted. *)
Fixpoint eval_level (ns : list lean_name) (m : N) (l : xlev) : option nlevel :=
  match l with
  | LvZero => Some None
  | LvParam n => p <- param_at n ns m 0 0 ;; Some (option_map (fun i => [(Some i, 0)]) p)
  | LvSucc a => option_map nl_succ (eval_level ns m a)
  | LvMax a b => a' <- eval_level ns m a ;; b' <- eval_level ns m b ;; Some (nl_max a' b')
  | LvIMax a b =>
    b' <- eval_level ns m b ;;
    a' <- eval_level ns m a ;;
    match b' with
    | None => Some None
    | Some _ => Some (nl_max a' b')
    end
  end.

(** Atoms read back with the names [cn] of the unmasked parameters; the
    atom [(zero, 0)] ([Set]) never arises and has no reading. *)
Definition xlev_of_atom (cn : list lean_name) (a : atom) : option xlev :=
  match a with
  | (None, 0) => None
  | (None, k) => Some (succs k LvZero)
  | (Some i, k) => option_map (fun n => succs k (LvParam n)) (nth_error cn i)
  end.

Fixpoint xlev_of_atoms (cn : list lean_name) (a : atom) (l : list atom) : option xlev :=
  match l with
  | [] => xlev_of_atom cn a
  | a' :: l => x <- xlev_of_atom cn a ;; y <- xlev_of_atoms cn a' l ;; Some (LvMax x y)
  end.

Definition xlev_of (cn : list lean_name) (v : nlevel) : option xlev :=
  match v with
  | None => Some LvZero
  | Some [] => None
  | Some (a :: l) => xlev_of_atoms cn a l
  end.

(** The universe parameters of a declaration at a mask: their names, the
    mask, and the normal forms of the unmasked ones. *)
Record cenv := { ce_names : list lean_name; ce_mask : N; ce_canon : list lean_name }.

Definition ce_level (ce : cenv) (l : xlev) : option xlev :=
  v <- eval_level (ce_names ce) (ce_mask ce) l ;; xlev_of (ce_canon ce) v.

(** At most 12 parameters (as [universe_context]), no bit of [m] beyond
    them, and distinct normal forms. *)
Definition cenv_at (ns : list lean_name) (m : N) : option cenv :=
  if Nat.ltb 12 (List.length ns) || negb (N.eqb (N.shiftr m (N.of_nat (List.length ns))) 0) ||
     negb (names_unique (map canon_name ns)) then None
  else Some {| ce_names := ns; ce_mask := m; ce_canon := map canon_name (unmasked_at ns m) |}.

(** The normal form of a level of a declaration with the parameters [ns]
    at mask [m]. *)
Definition norm_xlev (ns : list lean_name) (m : N) (l : xlev) : option xlev :=
  ce <- cenv_at ns m ;; ce_level ce l.

(** ** Expressions *)

Definition nat_zero_name : lean_name := [NStr "Nat"; NStr "zero"].
Definition nat_succ_name : lean_name := [NStr "Nat"; NStr "succ"].

Fixpoint decimal_digits (s : string) (acc : N) : option N :=
  match s with
  | String.EmptyString => Some acc
  | String.String b s => if is_digit b then decimal_digits s (acc * 10 + (Byte.to_N b - 48))%N else None
  end.

(** A nonempty sequence of decimal digits. *)
Definition decimal_value (s : string) : option N :=
  match s with
  | String.EmptyString => None
  | _ => decimal_digits s 0%N
  end.

(** The literal [k], as the translation unfolds it. *)
Definition nat_chain (k : nat) : xexpr :=
  Nat.iter k (fun acc => XApp (XConst nat_succ_name []) acc) (XConst nat_zero_name []).

(** Names, levels and literals. *)
Fixpoint canon_expr (ce : cenv) (e : xexpr) : option xexpr :=
  match e with
  | XBVar n => Some (XBVar n)
  | XSort l => option_map XSort (ce_level ce l)
  | XConst n us => us' <- omap (ce_level ce) us ;; Some (XConst (canon_name n) us')
  | XApp f a => f' <- canon_expr ce f ;; a' <- canon_expr ce a ;; Some (XApp f' a')
  | XLam n a b => a' <- canon_expr ce a ;; b' <- canon_expr ce b ;; Some (XLam (canon_name n) a' b')
  | XPi n a b => a' <- canon_expr ce a ;; b' <- canon_expr ce b ;; Some (XPi (canon_name n) a' b')
  | XLet n a v b =>
    a' <- canon_expr ce a ;; v' <- canon_expr ce v ;; b' <- canon_expr ce b ;; Some (XLet (canon_name n) a' v' b')
  | XProj tn i s => s' <- canon_expr ce s ;; Some (XProj (canon_name tn) i s')
  | XNat s =>
    match decimal_value s with
    | Some k => if (100000 <? k)%N then None else Some (nat_chain (N.to_nat k))
    | None => None
    end
  | XStr _ => None
  end.

(** *** Heads

    The image of [TemplateContract.contract_heads]: a chain of [fun] and
    [let] binders (as a list of binder kinds, innermost first, [true] for
    a [let]) whose body applies a head to the variables of the [fun]
    binders, outermost first, is the head.  The heads are the names (in
    normal form) of the inductive types and constructors of the file,
    which the translation makes [tInd] and [tConstruct]. *)

Fixpoint peel_x (t : xexpr) : list bool * xexpr :=
  match t with
  | XLam _ _ b => let '(d, body) := peel_x b in (List.app d [false], body)
  | XLet _ _ _ b => let '(d, body) := peel_x b in (List.app d [true], body)
  | _ => ([], t)
  end.

(** [TemplateContract.ext_list]. *)
Fixpoint ext_x_rec (acc : list N) (p : N) (d : list bool) : list N :=
  match d with
  | [] => acc
  | true :: d => ext_x_rec acc (N.succ p) d
  | false :: d => ext_x_rec (p :: acc) (N.succ p) d
  end.

Fixpoint deapp_x (t : xexpr) (args : list xexpr) : xexpr * list xexpr :=
  match t with
  | XApp f a => deapp_x f (a :: args)
  | t => (t, args)
  end.

Fixpoint bvars_eqb (args : list xexpr) (vs : list N) : bool :=
  match args, vs with
  | [], [] => true
  | XBVar i :: args, v :: vs => N.eqb i v && bvars_eqb args vs
  | _, _ => false
  end.

Definition is_head_x (heads : KernameSet.t) (t : xexpr) : bool :=
  match t with XConst c _ => KernameSet.mem (name_key c) heads | _ => false end.

Definition eta_x (heads : KernameSet.t) (t : xexpr) : xexpr :=
  let '(d, body) := peel_x t in
  match d with
  | [] => t
  | _ => let '(h, args) := deapp_x body [] in
         if is_head_x heads h && bvars_eqb args (ext_x_rec [] 0 d) then h else t
  end.

(** Bottom up, as [contract_heads]. *)
Fixpoint contract_x (heads : KernameSet.t) (t : xexpr) : xexpr :=
  match t with
  | XLam n a b => eta_x heads (XLam n (contract_x heads a) (contract_x heads b))
  | XLet n a v b => eta_x heads (XLet n (contract_x heads a) (contract_x heads v) (contract_x heads b))
  | XPi n a b => XPi n (contract_x heads a) (contract_x heads b)
  | XApp f a => XApp (contract_x heads f) (contract_x heads a)
  | XProj tn i s => XProj tn i (contract_x heads s)
  | t => t
  end.

Definition canon_term (heads : KernameSet.t) (ce : cenv) (e : xexpr) : option xexpr :=
  option_map (contract_x heads) (canon_expr ce e).

(** ** Declarations *)

(** The binder names of the first [n] products. *)
Fixpoint pi_names (n : nat) (t : xexpr) : option (list lean_name) :=
  match n, t with
  | 0, _ => Some []
  | S n, XPi x _ b => ns <- pi_names n b ;; Some (x :: ns)
  | _, _ => None
  end.

(** The first products with the binder names [ns] ([rename] of the
    translation, without the types). *)
Fixpoint rename_pis (ns : list lean_name) (t : xexpr) : option xexpr :=
  match ns, t with
  | [], t => Some t
  | x :: ns, XPi _ a b => b' <- rename_pis ns b ;; Some (XPi x a b')
  | _, _ => None
  end.

Definition canon_ctor (heads : KernameSet.t) (ce : cenv) (params : list lean_name) (c : xctor) : option xctor :=
  ty <- canon_term heads ce (xk_type c) ;;
  ty <- rename_pis params ty ;;
  Some {| xk_name := canon_name (xk_name c); xk_type := ty; xk_nfields := xk_nfields c |}.

(** The rules in the order of the constructors [ctors] (names in normal
    form): one per constructor ([build_recursor] matches them by name). *)
Definition order_rules (ctors : list lean_name) (rules : list xrule) : option (list xrule) :=
  if negb (Nat.eqb (List.length rules) (List.length ctors)) then None else
  omap (fun c => match filter (fun r => name_eqb (xru_ctor r) c) rules with
    | [r] => Some r
    | _ => None
    end) ctors.

(** A recursor at the mask [m] of its own universe parameters; [ctors]
    are the names (in normal form) of the constructors of its inductive. *)
Definition canon_rec_at (heads : KernameSet.t) (ctors : list lean_name) (m : N) (r : xrec) : option xrec :=
  ce <- cenv_at (xrec_univs r) m ;;
  ty <- canon_term heads ce (xrec_type r) ;;
  rules <- omap (fun q => rhs <- canon_term heads ce (xru_rhs q) ;;
    Some {| xru_ctor := canon_name (xru_ctor q); xru_nfields := xru_nfields q; xru_rhs := rhs |}) (xrec_rules r) ;;
  rules <- order_rules ctors rules ;;
  Some {| xrec_name := canon_name (xrec_name r); xrec_univs := ce_canon ce; xrec_type := ty; xrec_rules := rules;
          xrec_nparams := xrec_nparams r; xrec_nindices := xrec_nindices r; xrec_nmotives := xrec_nmotives r;
          xrec_nminors := xrec_nminors r |}.

Definition xdecl_name (d : xdecl) : lean_name :=
  match d with
  | XDConst c => xc_name c
  | XDInd i => xi_name i
  | XDQuot q => xq_name q
  end.

Definition xdecl_key (d : xdecl) : string := render_name (xdecl_name d).

(** A declaration at the mask [m] of its universe parameters.  The
    recursors of an inductive are taken at the same mask of their own
    parameters (only [m = 0] makes sense for them: the specialisations of
    a recursor are compared one by one, [canon_rec_at]). *)
Definition canon_decl_at (heads : KernameSet.t) (m : N) (d : xdecl) : option xdecl :=
  match d with
  | XDConst c =>
    ce <- cenv_at (xc_univs c) m ;;
    ty <- canon_term heads ce (xc_type c) ;;
    body <- (match xc_body c with
      | Some b => b' <- canon_term heads ce b ;; Some (Some b')
      | None => Some None
      end) ;;
    Some (XDConst {| xc_name := canon_name (xc_name c); xc_univs := ce_canon ce; xc_type := ty; xc_body := body;
                     xc_theorem := false |})
  | XDInd i =>
    ce <- cenv_at (xi_univs i) m ;;
    ty <- canon_term heads ce (xi_type i) ;;
    params <- pi_names (xi_nparams i) ty ;;
    ctors <- omap (canon_ctor heads ce params) (xi_ctors i) ;;
    recs <- omap (canon_rec_at heads (map xk_name ctors) m) (xi_recs i) ;;
    Some (XDInd {| xi_name := canon_name (xi_name i); xi_univs := ce_canon ce; xi_type := ty;
                   xi_nparams := xi_nparams i; xi_nindices := xi_nindices i; xi_recursive := xi_recursive i;
                   xi_ctors := ctors; xi_recs := sort_by (fun r => render_name (xrec_name r)) recs |})
  | XDQuot q =>
    ce <- cenv_at (xq_univs q) m ;;
    ty <- canon_term heads ce (xq_type q) ;;
    Some (XDQuot {| xq_kind := xq_kind q; xq_name := canon_name (xq_name q); xq_univs := ce_canon ce;
                    xq_type := ty |})
  end.

(** The names of the declarations, constructors and recursors. *)
Definition all_names (ds : list xdecl) : list lean_name :=
  flat_map (fun d => match d with
    | XDInd i => xi_name i :: List.app (map xk_name (xi_ctors i)) (map xrec_name (xi_recs i))
    | d => [xdecl_name d]
    end) ds.

(** The names that [resolve] reserves for a declaration, in order: an
    inductive without recursors also reserves the name of its recursor. *)
Definition reserved_names (d : xdecl) : list lean_name :=
  match d with
  | XDInd i => xi_name i :: List.app (map xk_name (xi_ctors i))
      (match xi_recs i with [] => [List.app (xi_name i) [NStr "rec"]] | rs => map xrec_name rs end)
  | d => [xdecl_name d]
  end.

(** [resolve] requires a recursor to be named after its inductive. *)
Definition rec_names_ok (d : xdecl) : bool :=
  match d with
  | XDInd i => forallb (fun r => name_eqb (xrec_name r) (List.app (xi_name i) [NStr "rec"])) (xi_recs i)
  | _ => true
  end.

(** The checks of [resolve] on names that [canon_name] may break, on a
    normal form, so that [resolve] reads [lfile_of] of it back
    ([LeanNormProps.resolve_lfile_of]).  [Quot.sound] counts as taken:
    [resolve] declines a declaration of it ([LeanTranslate.reserve]). *)
Definition lean_readable (xs : list xdecl) : bool :=
  names_unique (quot_sound_name :: flat_map reserved_names xs) && forallb rec_names_ok xs.

(** The inductive types and constructors of a file, the [Quot] type and
    [Quot.mk], in normal form. *)
Definition heads_of (ds : list xdecl) : KernameSet.t :=
  fold_left (fun s d => match d with
    | XDInd i => fold_left (fun s n => KernameSet.add (name_key (canon_name n)) s)
                   (xi_name i :: map xk_name (xi_ctors i)) s
    | XDQuot q =>
      match xq_kind q with
      | QType | QCtor => KernameSet.add (name_key (canon_name (xq_name q))) s
      | _ => s
      end
    | XDConst _ => s
    end) ds KernameSet.empty.

(** Every declaration at mask [m], with the heads [heads]. *)
Definition canon_x_with (heads : KernameSet.t) (m : N) (ds : list xdecl) : option (list xdecl) :=
  xs <- omap (canon_decl_at heads m) ds ;;
  if names_unique (all_names xs) then Some (sort_by xdecl_key xs) else None.

Definition canon_x_at (m : N) (ds : list xdecl) : option (list xdecl) := canon_x_with (heads_of ds) m ds.

(** The normal form of a file: every declaration at mask 0. *)
Definition canon_x (ds : list xdecl) : option (list xdecl) :=
  match canon_x_at 0 ds with Some xs => if lean_readable xs then Some xs else None | None => None end.

(** ** Structural equality

    Equality of levels, expressions and declarations, decided
    structurally ([name_eqb] on names), with reflection lemmas.  The
    printers ([print_xdecl] below) are for diagnostics only: they are not
    injective (a name component may contain a space, a parenthesis or
    [=>]). *)

Lemma comp_eqb_eq a b : comp_eqb a b = true <-> a = b.
Proof.
  destruct a, b; cbn; split; intros h; try discriminate.
  - f_equal. now apply string_eqb_spec.
  - injection h as <-. apply string_eqb_refl.
  - f_equal. now apply N.eqb_eq.
  - injection h as <-. apply N.eqb_refl.
Qed.

Lemma name_eqb_eq a b : name_eqb a b = true <-> a = b.
Proof.
  induction a as [|x a ih] in b |- *; destruct b as [|y b]; cbn; split; intros h; try discriminate; try reflexivity.
  - apply andb_prop in h as [h1 h2]. apply comp_eqb_eq in h1. apply ih in h2. now subst.
  - injection h as <- <-. apply andb_true_intro. split; [now apply comp_eqb_eq|now apply ih].
Qed.

Fixpoint list_eqb {A} (eqb : A -> A -> bool) (l l' : list A) : bool :=
  match l, l' with
  | [], [] => true
  | x :: l, y :: l' => eqb x y && list_eqb eqb l l'
  | _, _ => false
  end.

Lemma list_eqb_eq {A} (eqb : A -> A -> bool) l l' :
  (forall x y, eqb x y = true <-> x = y) -> list_eqb eqb l l' = true <-> l = l'.
Proof.
  intros h. induction l as [|x l ih] in l' |- *; destruct l' as [|y l']; cbn; split; intros e;
    try discriminate; try reflexivity.
  - apply andb_prop in e as [e1 e2]. apply h in e1. apply ih in e2. now subst.
  - injection e as <- <-. apply andb_true_intro. split; [now apply h|now apply ih].
Qed.

Definition option_eqb {A} (eqb : A -> A -> bool) (o o' : option A) : bool :=
  match o, o' with
  | None, None => true
  | Some x, Some y => eqb x y
  | _, _ => false
  end.

Lemma option_eqb_eq {A} (eqb : A -> A -> bool) o o' :
  (forall x y, eqb x y = true <-> x = y) -> option_eqb eqb o o' = true <-> o = o'.
Proof.
  intros h. destruct o, o'; cbn; split; intros e; try discriminate; try reflexivity.
  - f_equal. now apply h.
  - injection e as <-. now apply h.
Qed.

Fixpoint xlev_eqb (a b : xlev) : bool :=
  match a, b with
  | LvZero, LvZero => true
  | LvSucc a, LvSucc b => xlev_eqb a b
  | LvMax a1 a2, LvMax b1 b2 | LvIMax a1 a2, LvIMax b1 b2 => xlev_eqb a1 b1 && xlev_eqb a2 b2
  | LvParam n, LvParam n' => name_eqb n n'
  | _, _ => false
  end.

(** Splits the conjunctions of a reflected [&&] and closes an equation
    of constructors. *)
Local Ltac refl_eqb :=
  split; [intros ?; repeat match goal with h : _ /\ _ |- _ => destruct h end; subst; reflexivity
         |intros h; try injection h; intros; subst; repeat split].

Local Ltac refl_none := split; intros h; discriminate h.

Lemma xlev_eqb_eq a b : xlev_eqb a b = true <-> a = b.
Proof.
  induction a as [| a ih | a1 ih1 a2 ih2 | a1 ih1 a2 ih2 | n] in b |- *;
    destruct b; cbn [xlev_eqb]; try refl_none;
    rewrite ?Bool.andb_true_iff, ?ih, ?ih1, ?ih2, ?name_eqb_eq; try refl_eqb.
Qed.

Fixpoint xexpr_eqb (a b : xexpr) : bool :=
  match a, b with
  | XBVar n, XBVar n' => N.eqb n n'
  | XSort l, XSort l' => xlev_eqb l l'
  | XConst n us, XConst n' us' => name_eqb n n' && list_eqb xlev_eqb us us'
  | XApp f a, XApp f' a' => xexpr_eqb f f' && xexpr_eqb a a'
  | XLam n a b, XLam n' a' b' | XPi n a b, XPi n' a' b' => name_eqb n n' && xexpr_eqb a a' && xexpr_eqb b b'
  | XLet n a v b, XLet n' a' v' b' => name_eqb n n' && xexpr_eqb a a' && xexpr_eqb v v' && xexpr_eqb b b'
  | XProj tn i s, XProj tn' i' s' => name_eqb tn tn' && N.eqb i i' && xexpr_eqb s s'
  | XNat s, XNat s' | XStr s, XStr s' => String.eqb s s'
  | _, _ => false
  end.

Lemma xexpr_eqb_eq e e' : xexpr_eqb e e' = true <-> e = e'.
Proof.
  induction e as [n|l|n us|f ihf a iha|n a iha b ihb|n a iha b ihb|n a iha v ihv b ihb|tn i s ih|s|s] in e' |- *;
    destruct e'; cbn [xexpr_eqb]; try refl_none;
    rewrite ?Bool.andb_true_iff, ?ihf, ?iha, ?ihb, ?ihv, ?ih, ?name_eqb_eq, ?N.eqb_eq, ?xlev_eqb_eq,
      ?(list_eqb_eq _ _ _ xlev_eqb_eq), ?string_eqb_spec; refl_eqb.
Qed.

Definition quot_kind_eqb (a b : quot_kind) : bool :=
  match a, b with
  | QType, QType | QCtor, QCtor | QLift, QLift | QInd, QInd => true
  | _, _ => false
  end.

Lemma quot_kind_eqb_eq a b : quot_kind_eqb a b = true <-> a = b.
Proof. destruct a, b; cbn; split; intros h; (reflexivity || discriminate). Qed.

Definition xctor_eqb (c c' : xctor) : bool :=
  name_eqb (xk_name c) (xk_name c') && xexpr_eqb (xk_type c) (xk_type c') && Nat.eqb (xk_nfields c) (xk_nfields c').

Definition xrule_eqb (q q' : xrule) : bool :=
  name_eqb (xru_ctor q) (xru_ctor q') && Nat.eqb (xru_nfields q) (xru_nfields q') &&
  xexpr_eqb (xru_rhs q) (xru_rhs q').

Definition xrec_eqb (r r' : xrec) : bool :=
  name_eqb (xrec_name r) (xrec_name r') && list_eqb name_eqb (xrec_univs r) (xrec_univs r') &&
  xexpr_eqb (xrec_type r) (xrec_type r') && list_eqb xrule_eqb (xrec_rules r) (xrec_rules r') &&
  Nat.eqb (xrec_nparams r) (xrec_nparams r') && Nat.eqb (xrec_nindices r) (xrec_nindices r') &&
  Nat.eqb (xrec_nmotives r) (xrec_nmotives r') && Nat.eqb (xrec_nminors r) (xrec_nminors r').

Definition xconst_eqb (c c' : xconst) : bool :=
  name_eqb (xc_name c) (xc_name c') && list_eqb name_eqb (xc_univs c) (xc_univs c') &&
  xexpr_eqb (xc_type c) (xc_type c') && option_eqb xexpr_eqb (xc_body c) (xc_body c') &&
  Bool.eqb (xc_theorem c) (xc_theorem c').

Definition xind_eqb (i i' : xind) : bool :=
  name_eqb (xi_name i) (xi_name i') && list_eqb name_eqb (xi_univs i) (xi_univs i') &&
  xexpr_eqb (xi_type i) (xi_type i') && Nat.eqb (xi_nparams i) (xi_nparams i') &&
  Nat.eqb (xi_nindices i) (xi_nindices i') && Bool.eqb (xi_recursive i) (xi_recursive i') &&
  list_eqb xctor_eqb (xi_ctors i) (xi_ctors i') && list_eqb xrec_eqb (xi_recs i) (xi_recs i').

Definition xquot_eqb (q q' : xquot) : bool :=
  quot_kind_eqb (xq_kind q) (xq_kind q') && name_eqb (xq_name q) (xq_name q') &&
  list_eqb name_eqb (xq_univs q) (xq_univs q') && xexpr_eqb (xq_type q) (xq_type q').

Definition xdecl_eqb (d d' : xdecl) : bool :=
  match d, d' with
  | XDConst c, XDConst c' => xconst_eqb c c'
  | XDInd i, XDInd i' => xind_eqb i i'
  | XDQuot q, XDQuot q' => xquot_eqb q q'
  | _, _ => false
  end.

Local Ltac rewrite_eqbs :=
  rewrite ?Bool.andb_true_iff, ?name_eqb_eq, ?xexpr_eqb_eq, ?Nat.eqb_eq, ?Bool.eqb_true_iff, ?quot_kind_eqb_eq,
    ?(list_eqb_eq _ _ _ name_eqb_eq), ?(option_eqb_eq _ _ _ xexpr_eqb_eq).

Lemma xctor_eqb_eq c c' : xctor_eqb c c' = true <-> c = c'.
Proof. destruct c, c'. unfold xctor_eqb. cbn. rewrite_eqbs. refl_eqb. Qed.

Lemma xrule_eqb_eq q q' : xrule_eqb q q' = true <-> q = q'.
Proof. destruct q, q'. unfold xrule_eqb. cbn. rewrite_eqbs. refl_eqb. Qed.

Lemma xrec_eqb_eq r r' : xrec_eqb r r' = true <-> r = r'.
Proof. destruct r, r'. unfold xrec_eqb. cbn. rewrite_eqbs. rewrite (list_eqb_eq _ _ _ xrule_eqb_eq). refl_eqb. Qed.

Lemma xconst_eqb_eq c c' : xconst_eqb c c' = true <-> c = c'.
Proof. destruct c, c'. unfold xconst_eqb. cbn. rewrite_eqbs. refl_eqb. Qed.

Lemma xind_eqb_eq i i' : xind_eqb i i' = true <-> i = i'.
Proof.
  destruct i, i'. unfold xind_eqb. cbn. rewrite_eqbs.
  rewrite (list_eqb_eq _ _ _ xctor_eqb_eq), (list_eqb_eq _ _ _ xrec_eqb_eq). refl_eqb.
Qed.

Lemma xquot_eqb_eq q q' : xquot_eqb q q' = true <-> q = q'.
Proof. destruct q, q'. unfold xquot_eqb. cbn. rewrite_eqbs. refl_eqb. Qed.

Lemma xdecl_eqb_eq d d' : xdecl_eqb d d' = true <-> d = d'.
Proof.
  destruct d, d'; cbn [xdecl_eqb]; try refl_none.
  - rewrite xconst_eqb_eq. split; [now intros ->|now intros [= ->]].
  - rewrite xind_eqb_eq. split; [now intros ->|now intros [= ->]].
  - rewrite xquot_eqb_eq. split; [now intros ->|now intros [= ->]].
Qed.

(** ** Serialisation *)

(** A table of ids: the next id, and the ids of the records emitted so
    far, by key. *)
Record table := { t_next : N; t_map : KernameMap.t N }.

Record ser := { s_names : table; s_levels : table; s_exprs : table; s_lines : list lline (* newest first *) }.

Definition tkey (s : string) : kername := (MPfile [], s).

Definition ids_key (ids : list N) : string := String.concat "," (map string_of_N ids).

Definition name_rec_key (r : lname_rec) : string :=
  match r with
  | LNStr pre s => "s" ^ string_of_N pre ^ "." ^ s
  | LNNum pre i => "n" ^ string_of_N pre ^ "." ^ string_of_N i
  end.

Definition level_rec_key (r : llevel_rec) : string :=
  match r with
  | LLSucc l => "s" ^ string_of_N l
  | LLMax a b => "m" ^ string_of_N a ^ "," ^ string_of_N b
  | LLIMax a b => "i" ^ string_of_N a ^ "," ^ string_of_N b
  | LLParam n => "p" ^ string_of_N n
  end.

(** Only the records [lfile_of] emits (default binders, [nondep] false). *)
Definition expr_rec_key (r : lexpr_rec) : string :=
  match r with
  | LEBVar n => "v" ^ string_of_N n
  | LESort l => "s" ^ string_of_N l
  | LEConst n us => "c" ^ string_of_N n ^ ":" ^ ids_key us
  | LEApp f a => "a" ^ ids_key [f; a]
  | LELam n ty body _ => "l" ^ ids_key [n; ty; body]
  | LEPi n ty body _ => "p" ^ ids_key [n; ty; body]
  | LELet n ty val body _ => "e" ^ ids_key [n; ty; val; body]
  | LEProj tn idx s => "j" ^ ids_key [tn; idx; s]
  | LENat s => "n" ^ s
  | LEStr s => "t" ^ s
  | LEMData _ e => "d" ^ string_of_N e
  end.

(** The id of [k] in [t], or a new one. *)
Definition intern (t : table) (k : string) : table * N * bool :=
  match KernameMap.find (tkey k) (t_map t) with
  | Some i => (t, i, false)
  | None => ({| t_next := N.succ (t_next t); t_map := KernameMap.add (tkey k) (t_next t) (t_map t) |}, t_next t, true)
  end.

Definition intern_name (s : ser) (r : lname_rec) : ser * N :=
  let '(t, i, fresh) := intern (s_names s) (name_rec_key r) in
  if fresh then ({| s_names := t; s_levels := s_levels s; s_exprs := s_exprs s; s_lines := LName i r :: s_lines s |}, i)
  else (s, i).

Definition intern_level (s : ser) (r : llevel_rec) : ser * N :=
  let '(t, i, fresh) := intern (s_levels s) (level_rec_key r) in
  if fresh then ({| s_names := s_names s; s_levels := t; s_exprs := s_exprs s; s_lines := LLevel i r :: s_lines s |}, i)
  else (s, i).

Definition intern_expr (s : ser) (r : lexpr_rec) : ser * N :=
  let '(t, i, fresh) := intern (s_exprs s) (expr_rec_key r) in
  if fresh then ({| s_names := s_names s; s_levels := s_levels s; s_exprs := t; s_lines := LExpr i r :: s_lines s |}, i)
  else (s, i).

Definition emit_name (s : ser) (n : lean_name) : ser * N :=
  fold_left (fun '(s, pre) c => intern_name s (match c with NStr x => LNStr pre x | NNum i => LNNum pre i end))
    n (s, 0%N).

Fixpoint emit_list {A} (f : ser -> A -> ser * N) (s : ser) (l : list A) : ser * list N :=
  match l with
  | [] => (s, [])
  | x :: l => let '(s, i) := f s x in let '(s, ids) := emit_list f s l in (s, i :: ids)
  end.

Fixpoint emit_level (s : ser) (l : xlev) : ser * N :=
  match l with
  | LvZero => (s, 0%N)
  | LvSucc a => let '(s, a) := emit_level s a in intern_level s (LLSucc a)
  | LvMax a b => let '(s, a) := emit_level s a in let '(s, b) := emit_level s b in intern_level s (LLMax a b)
  | LvIMax a b => let '(s, a) := emit_level s a in let '(s, b) := emit_level s b in intern_level s (LLIMax a b)
  | LvParam n => let '(s, n) := emit_name s n in intern_level s (LLParam n)
  end.

(** A [natVal] that is not decimal (never in the output of [canon_x]) is
    printed as a string literal, so that the file stays well formed. *)
Fixpoint emit_expr (s : ser) (e : xexpr) : ser * N :=
  match e with
  | XBVar n => intern_expr s (LEBVar n)
  | XSort l => let '(s, l) := emit_level s l in intern_expr s (LESort l)
  | XConst n us =>
    let '(s, n) := emit_name s n in let '(s, us) := emit_list emit_level s us in intern_expr s (LEConst n us)
  | XApp f a => let '(s, f) := emit_expr s f in let '(s, a) := emit_expr s a in intern_expr s (LEApp f a)
  | XLam n ty b =>
    let '(s, n) := emit_name s n in let '(s, ty) := emit_expr s ty in let '(s, b) := emit_expr s b in
    intern_expr s (LELam n ty b BDefault)
  | XPi n ty b =>
    let '(s, n) := emit_name s n in let '(s, ty) := emit_expr s ty in let '(s, b) := emit_expr s b in
    intern_expr s (LEPi n ty b BDefault)
  | XLet n ty v b =>
    let '(s, n) := emit_name s n in let '(s, ty) := emit_expr s ty in let '(s, v) := emit_expr s v in
    let '(s, b) := emit_expr s b in intern_expr s (LELet n ty v b false)
  | XProj tn i c => let '(s, tn) := emit_name s tn in let '(s, c) := emit_expr s c in intern_expr s (LEProj tn i c)
  | XNat k => intern_expr s (if is_decimal k then LENat k else LEStr k)
  | XStr k => intern_expr s (LEStr k)
  end.

Definition push_decl (s : ser) (d : ldecl) : ser :=
  {| s_names := s_names s; s_levels := s_levels s; s_exprs := s_exprs s; s_lines := LDecl d :: s_lines s |}.

Definition emit_ctor (iname : N) (lps : list N) (np : nat) (s : ser) (jc : nat * xctor) : ser * lctor_val :=
  let '(j, c) := jc in
  let '(s, n) := emit_name s (xk_name c) in
  let '(s, ty) := emit_expr s (xk_type c) in
  (s, {| cv_name := n; cv_levelParams := lps; cv_type := ty; cv_induct := iname; cv_cidx := N.of_nat j;
         cv_numParams := N.of_nat np; cv_numFields := N.of_nat (xk_nfields c); cv_isUnsafe := false |}).

Definition emit_rule (s : ser) (q : xrule) : ser * lrec_rule :=
  let '(s, c) := emit_name s (xru_ctor q) in
  let '(s, rhs) := emit_expr s (xru_rhs q) in
  (s, {| rr_ctor := c; rr_nfields := N.of_nat (xru_nfields q); rr_rhs := rhs |}).

Fixpoint emit_values {A B} (f : ser -> A -> ser * B) (s : ser) (l : list A) : ser * list B :=
  match l with
  | [] => (s, [])
  | x :: l => let '(s, v) := f s x in let '(s, vs) := emit_values f s l in (s, v :: vs)
  end.

Definition emit_rec (iname : N) (s : ser) (r : xrec) : ser * lrec_val :=
  let '(s, n) := emit_name s (xrec_name r) in
  let '(s, lps) := emit_list emit_name s (xrec_univs r) in
  let '(s, ty) := emit_expr s (xrec_type r) in
  let '(s, rules) := emit_values emit_rule s (xrec_rules r) in
  (s, {| rv_name := n; rv_levelParams := lps; rv_type := ty; rv_all := [iname];
         rv_numParams := N.of_nat (xrec_nparams r); rv_numIndices := N.of_nat (xrec_nindices r);
         rv_numMotives := N.of_nat (xrec_nmotives r); rv_numMinors := N.of_nat (xrec_nminors r);
         rv_rules := rules; rv_k := false; rv_isUnsafe := false |}).

Definition emit_decl (s : ser) (d : xdecl) : ser :=
  match d with
  | XDConst c =>
    let '(s, n) := emit_name s (xc_name c) in
    let '(s, lps) := emit_list emit_name s (xc_univs c) in
    let '(s, ty) := emit_expr s (xc_type c) in
    match xc_body c with
    | None => push_decl s (LAxiom {| ax_name := n; ax_levelParams := lps; ax_type := ty; ax_isUnsafe := false |})
    | Some b =>
      let '(s, v) := emit_expr s b in
      if xc_theorem c then
        push_decl s (LThm {| thm_name := n; thm_levelParams := lps; thm_type := ty; thm_value := v; thm_all := [n] |})
      else
        push_decl s (LDef {| def_name := n; def_levelParams := lps; def_type := ty; def_value := v;
                             def_hints := HRegular 0; def_safety := SSafe; def_all := [n] |})
    end
  | XDInd i =>
    let '(s, n) := emit_name s (xi_name i) in
    let '(s, lps) := emit_list emit_name s (xi_univs i) in
    let '(s, ty) := emit_expr s (xi_type i) in
    let '(s, ctors) := emit_values (emit_ctor n lps (xi_nparams i)) s
      (combine (seq 0 (List.length (xi_ctors i))) (xi_ctors i)) in
    let '(s, recs) := emit_values (emit_rec n) s (xi_recs i) in
    push_decl s (LInductive
      [{| iv_name := n; iv_levelParams := lps; iv_type := ty; iv_numParams := N.of_nat (xi_nparams i);
          iv_numIndices := N.of_nat (xi_nindices i); iv_all := [n]; iv_ctors := map cv_name ctors;
          iv_numNested := 0; iv_isRec := xi_recursive i; iv_isUnsafe := false; iv_isReflexive := false |}]
      ctors recs)
  | XDQuot q =>
    let '(s, n) := emit_name s (xq_name q) in
    let '(s, lps) := emit_list emit_name s (xq_univs q) in
    let '(s, ty) := emit_expr s (xq_type q) in
    push_decl s (LQuot {| q_name := n; q_levelParams := lps; q_type := ty; q_kind := xq_kind q |})
  end.

Definition empty_table (first : N) : table := {| t_next := first; t_map := KernameMap.empty _ |}.

Definition ser_init : ser :=
  {| s_names := empty_table 1; s_levels := empty_table 1; s_exprs := empty_table 0; s_lines := [] |}.

Definition canonical_meta : list (string * json) := [("format", JObj [("version", JStr "3.1.0")])].

Definition lfile_of (ds : list xdecl) : lfile :=
  {| lf_meta := canonical_meta; lf_lines := List.rev' (s_lines (fold_left emit_decl ds ser_init)) |}.

(** The normal form of a file that has none: no declarations, and a
    meta object that [lfile_of] never writes, so that it prints as no
    read-back ([print_no_normal_form]) and the comparison fails for
    certain. *)
Definition no_normal_form : lfile :=
  {| lf_meta := List.app canonical_meta [("normal_form", JStr "none")]; lf_lines := [] |}.

Definition norm_lean (f : lfile) : lfile :=
  match resolve f with
  | IOk ds => match canon_x ds with Some xs => lfile_of xs | None => no_normal_form end
  | _ => no_normal_form
  end.

(** ** Well-formedness of [lfile_of] *)

(** [lines_wf], returning the state. *)
Fixpoint run_lines (st : wf_state) (ls : list lline) : option wf_state :=
  match ls with
  | [] => Some st
  | l :: ls => match line_wf st l with Some st => run_lines st ls | None => None end
  end.

Lemma lines_wf_run st ls : lines_wf st ls = match run_lines st ls with Some _ => true | None => false end.
Proof.
  induction ls as [|l ls ih] in st |- *; cbn; [reflexivity|].
  destruct (line_wf st l); [apply ih|reflexivity].
Qed.

Lemma run_lines_app st l1 l2 :
  run_lines st (l1 ++ l2) = match run_lines st l1 with Some st => run_lines st l2 | None => None end.
Proof.
  induction l1 as [|l l1 ih] in st |- *; cbn; [reflexivity|].
  destruct (line_wf st l); [apply ih|reflexivity].
Qed.

Lemma id_mem_add i n s : id_mem i (id_add n s) = N.eqb i n || id_mem i s.
Proof.
  unfold id_mem, id_add. apply Bool.eq_iff_eq_true.
  rewrite Bool.orb_true_iff, !PositiveSet.mem_spec, PositiveSet.add_spec, N.eqb_eq.
  split; (intros [h|h]; [left|right; exact h]).
  - apply (f_equal Npos) in h. rewrite !N.succ_pos_spec in h. lia.
  - now subst.
Qed.

Lemma id_mem_empty i : id_mem i PositiveSet.empty = false.
Proof. reflexivity. Qed.

(** The ids of a table are those in [[lo, t_next)], the ids of the
    wf_state; its map holds such ids. *)
Definition tbl_inv (lo : N) (t : table) (set : PositiveSet.t) : Prop :=
  (lo <= t_next t)%N /\ (forall i, id_mem i set = true <-> (lo <= i < t_next t)%N) /\
  (forall k i, KernameMap.find k (t_map t) = Some i -> (lo <= i < t_next t)%N).

Lemma tbl_inv_init lo : tbl_inv lo (empty_table lo) PositiveSet.empty.
Proof.
  split; [cbn; lia|split].
  - intros i. rewrite id_mem_empty. cbn. split; [discriminate|lia].
  - intros k i h. unfold empty_table in h. cbn [t_map] in h. rewrite KernameMapFact.F.empty_o in h. discriminate.
Qed.

Lemma intern_spec lo t set k :
  tbl_inv lo t set ->
  let '(t', i, fresh) := intern t k in
  (lo <= i < t_next t')%N /\ (t_next t <= t_next t')%N /\
  if fresh then i = t_next t /\ id_mem i set = false /\ tbl_inv lo t' (id_add i set) else t' = t.
Proof.
  intros (hlo & hset & hmap). unfold intern.
  destruct (KernameMap.find (tkey k) (t_map t)) as [i|] eqn:e.
  - specialize (hmap _ _ e). cbn. split; [lia|split; [lia|reflexivity]].
  - cbn. split; [lia|split; [lia|]]. split; [reflexivity|split].
    + destruct (id_mem (t_next t) set) eqn:m; [|reflexivity]. apply hset in m. lia.
    + unfold tbl_inv; cbn [t_next t_map]. split; [lia|split].
      * intros i. rewrite id_mem_add, Bool.orb_true_iff, hset, N.eqb_eq. lia.
      * intros k' i h. rewrite KernameMapFact.F.add_o in h.
        destruct (KernameMapFact.F.eq_dec (tkey k) k') as [_|_].
        -- injection h as <-. lia.
        -- specialize (hmap _ _ h). lia.
Qed.

(** The state invariant: the lines emitted so far are well formed, and
    their ids are dense. *)
Definition ser_good (s : ser) (ws : wf_state) : Prop :=
  run_lines wf_init (List.rev (s_lines s)) = Some ws /\
  tbl_inv 1 (s_names s) (ws_names ws) /\ tbl_inv 1 (s_levels s) (ws_levels ws) /\
  tbl_inv 0 (s_exprs s) (ws_exprs ws).

Lemma ser_good_init : ser_good ser_init wf_init.
Proof. split; [reflexivity|]. split; [|split]; apply tbl_inv_init. Qed.

(** The ids that a later line may refer to: in the tables, or 0 for names
    and levels. *)
Definition nm_ok (s : ser) (i : N) : Prop := i = 0%N \/ (1 <= i < t_next (s_names s))%N.
Definition lv_ok (s : ser) (i : N) : Prop := i = 0%N \/ (1 <= i < t_next (s_levels s))%N.
Definition ex_ok (s : ser) (i : N) : Prop := (i < t_next (s_exprs s))%N.

(** The tables only grow. *)
Definition ser_le (s s' : ser) : Prop :=
  (t_next (s_names s) <= t_next (s_names s'))%N /\ (t_next (s_levels s) <= t_next (s_levels s'))%N /\
  (t_next (s_exprs s) <= t_next (s_exprs s'))%N.

Lemma ser_le_refl s : ser_le s s.
Proof. unfold ser_le. lia. Qed.

Lemma ser_le_trans s1 s2 s3 : ser_le s1 s2 -> ser_le s2 s3 -> ser_le s1 s3.
Proof. unfold ser_le. lia. Qed.

Lemma nm_ok_mono s s' i : ser_le s s' -> nm_ok s i -> nm_ok s' i.
Proof. unfold ser_le, nm_ok. lia. Qed.
Lemma lv_ok_mono s s' i : ser_le s s' -> lv_ok s i -> lv_ok s' i.
Proof. unfold ser_le, lv_ok. lia. Qed.
Lemma ex_ok_mono s s' i : ser_le s s' -> ex_ok s i -> ex_ok s' i.
Proof. unfold ser_le, ex_ok. lia. Qed.

Lemma Forall_nm_ok_mono s s' l : ser_le s s' -> Forall (nm_ok s) l -> Forall (nm_ok s') l.
Proof. intros h hl. eapply Forall_impl; [exact hl|]. intros a. now apply nm_ok_mono. Qed.
Lemma Forall_lv_ok_mono s s' l : ser_le s s' -> Forall (lv_ok s) l -> Forall (lv_ok s') l.
Proof. intros h hl. eapply Forall_impl; [exact hl|]. intros a. now apply lv_ok_mono. Qed.

Lemma name_ok_good s ws i : ser_good s ws -> nm_ok s i -> name_ok ws i = true.
Proof.
  intros (_ & (_ & h & _) & _) [->|hi]; unfold name_ok; [reflexivity|].
  apply Bool.orb_true_iff. right. now apply h.
Qed.

Lemma level_ok_good s ws i : ser_good s ws -> lv_ok s i -> level_ok ws i = true.
Proof.
  intros (_ & _ & (_ & h & _) & _) [->|hi]; unfold level_ok; [reflexivity|].
  apply Bool.orb_true_iff. right. now apply h.
Qed.

Lemma expr_ok_good s ws i : ser_good s ws -> ex_ok s i -> expr_ok ws i = true.
Proof. intros (_ & _ & _ & (_ & h & _)) hi. unfold expr_ok. apply h. unfold ex_ok in hi. lia. Qed.

Lemma names_ok_good s ws l : ser_good s ws -> Forall (nm_ok s) l -> names_ok ws l = true.
Proof.
  intros hg h. unfold names_ok. apply forallb_forall. intros x hx.
  eapply name_ok_good; [exact hg|]. now eapply Forall_forall in h.
Qed.

Lemma levels_ok_good s ws l : ser_good s ws -> Forall (lv_ok s) l -> forallb (level_ok ws) l = true.
Proof.
  intros hg h. apply forallb_forall. intros x hx.
  eapply level_ok_good; [exact hg|]. now eapply Forall_forall in h.
Qed.

Lemma ser_good_push s ws l ws' :
  ser_good s ws -> line_wf ws l = Some ws' ->
  run_lines wf_init (List.rev (l :: s_lines s)) = Some ws'.
Proof.
  intros (hrun & _) hl. cbn [List.rev]. rewrite run_lines_app, hrun. cbn. now rewrite hl.
Qed.

(** What an emitter guarantees: from a ser_good state, a ser_good state that
    extends it, and a result [P] in it. *)
Definition emits {A} (s : ser) (r : ser * A) (P : ser -> A -> Prop) : Prop :=
  forall ws, ser_good s ws -> exists ws', ser_good (fst r) ws' /\ ser_le s (fst r) /\ P (fst r) (snd r).

Lemma intern_name_spec s r :
  (forall ws, ser_good s ws -> name_rec_wf ws r = true) ->
  emits s (intern_name s r) (fun s' i => nm_ok s' i).
Proof.
  intros hr ws hg. pose proof (hr ws hg) as hrw. destruct hg as (hrun & hn & hl & he).
  pose proof (intern_spec _ _ _ (name_rec_key r) hn) as hi. unfold intern_name.
  destruct (intern (s_names s) (name_rec_key r)) as [[t i] fresh].
  destruct hi as (hb & hle & hf). destruct fresh.
  - destruct hf as (-> & hm & hinv).
    exists {| ws_names := id_add (t_next (s_names s)) (ws_names ws); ws_levels := ws_levels ws;
              ws_exprs := ws_exprs ws |}. cbn [fst snd s_names s_levels s_exprs s_lines].
    split; [split; [|split; [exact hinv|split; assumption]]|].
    + eapply ser_good_push; [split; [exact hrun|split; [exact hn|split; assumption]]|].
      cbn. rewrite hm, hrw. destruct hn as (h1 & _). replace (t_next (s_names s) =? 0)%N with false by lia.
      reflexivity.
    + split; [unfold ser_le; cbn; lia|]. right. exact hb.
  - subst t. exists ws. cbn. split; [split; [exact hrun|split; [exact hn|split; assumption]]|].
    split; [apply ser_le_refl|]. right. exact hb.
Qed.

Lemma intern_level_spec s r :
  (forall ws, ser_good s ws -> level_rec_wf ws r = true) ->
  emits s (intern_level s r) (fun s' i => lv_ok s' i).
Proof.
  intros hr ws hg. pose proof (hr ws hg) as hrw. destruct hg as (hrun & hn & hl & he).
  pose proof (intern_spec _ _ _ (level_rec_key r) hl) as hi. unfold intern_level.
  destruct (intern (s_levels s) (level_rec_key r)) as [[t i] fresh].
  destruct hi as (hb & hle & hf). destruct fresh.
  - destruct hf as (-> & hm & hinv).
    exists {| ws_names := ws_names ws; ws_levels := id_add (t_next (s_levels s)) (ws_levels ws);
              ws_exprs := ws_exprs ws |}. cbn [fst snd s_names s_levels s_exprs s_lines].
    split; [split; [|split; [exact hn|split; assumption]]|].
    + eapply ser_good_push; [split; [exact hrun|split; [exact hn|split; assumption]]|].
      cbn. rewrite hm, hrw. destruct hl as (h1 & _). replace (t_next (s_levels s) =? 0)%N with false by lia.
      reflexivity.
    + split; [unfold ser_le; cbn; lia|]. right. exact hb.
  - subst t. exists ws. cbn. split; [split; [exact hrun|split; [exact hn|split; assumption]]|].
    split; [apply ser_le_refl|]. right. exact hb.
Qed.

Lemma intern_expr_spec s r :
  (forall ws, ser_good s ws -> expr_rec_wf ws r = true) ->
  emits s (intern_expr s r) (fun s' i => ex_ok s' i).
Proof.
  intros hr ws hg. pose proof (hr ws hg) as hrw. destruct hg as (hrun & hn & hl & he).
  pose proof (intern_spec _ _ _ (expr_rec_key r) he) as hi. unfold intern_expr.
  destruct (intern (s_exprs s) (expr_rec_key r)) as [[t i] fresh].
  destruct hi as (hb & hle & hf). destruct fresh.
  - destruct hf as (-> & hm & hinv).
    exists {| ws_names := ws_names ws; ws_levels := ws_levels ws;
              ws_exprs := id_add (t_next (s_exprs s)) (ws_exprs ws) |}. cbn [fst snd s_names s_levels s_exprs s_lines].
    split; [split; [|split; [exact hn|split; assumption]]|].
    + eapply ser_good_push; [split; [exact hrun|split; [exact hn|split; assumption]]|].
      cbn. rewrite hm, hrw. reflexivity.
    + split; [unfold ser_le; cbn; lia|]. unfold ex_ok. cbn. lia.
  - subst t. exists ws. cbn. split; [split; [exact hrun|split; [exact hn|split; assumption]]|].
    split; [apply ser_le_refl|]. unfold ex_ok. lia.
Qed.

(** Sequencing: an emitter followed by one that may use the result of the
    first, which stays valid. *)
Lemma emits_bind {A B} s (r : ser * A) (k : ser -> A -> ser * B) (P : ser -> A -> Prop) (Q : ser -> B -> Prop) :
  emits s r P ->
  (forall s1 a, ser_le s s1 -> P s1 a -> emits s1 (k s1 a) Q) ->
  emits s (let '(s1, a) := r in k s1 a) Q.
Proof.
  intros h1 h2 ws hg. destruct (h1 ws hg) as (ws1 & hg1 & hle1 & hp1).
  destruct r as [s1 a]. cbn in *. destruct (h2 s1 a hle1 hp1 ws1 hg1) as (ws2 & hg2 & hle2 & hq).
  exists ws2. split; [exact hg2|]. split; [eapply ser_le_trans; eassumption|exact hq].
Qed.

Lemma emits_ret {A} s (a : A) (P : ser -> A -> Prop) : P s a -> emits s (s, a) P.
Proof. intros h ws hg. exists ws. cbn. split; [exact hg|]. split; [apply ser_le_refl|exact h]. Qed.

Lemma emit_name_spec s n : emits s (emit_name s n) nm_ok.
Proof.
  unfold emit_name. enough (forall s pre, nm_ok s pre ->
    emits s (fold_left (fun '(s, pre) c =>
      intern_name s (match c with NStr x => LNStr pre x | NNum i => LNNum pre i end)) n (s, pre)) nm_ok)
    by (apply H; now left).
  induction n as [|c n ih]; intros s0 pre hpre; cbn [fold_left]; [now apply emits_ret|].
  pose proof (intern_name_spec s0 (match c with NStr x => LNStr pre x | NNum i => LNNum pre i end)) as hi.
  destruct (intern_name s0 _) as [s1 i] eqn:e.
  intros ws hg. assert (hw : forall ws, ser_good s0 ws -> name_rec_wf ws
    (match c with NStr x => LNStr pre x | NNum i => LNNum pre i end) = true).
  { intros ws' hg'. destruct c; cbn; eapply name_ok_good; eassumption. }
  destruct (hi hw ws hg) as (ws1 & hg1 & hle1 & hok1). cbn in hg1, hle1, hok1.
  destruct (ih s1 i hok1 ws1 hg1) as (ws2 & hg2 & hle2 & hok2).
  exists ws2. split; [exact hg2|]. split; [eapply ser_le_trans; eassumption|exact hok2].
Qed.

Lemma emit_list_spec {A} (f : ser -> A -> ser * N) (P : ser -> N -> Prop) s l :
  (forall s x, emits s (f s x) P) -> (forall s s' i, ser_le s s' -> P s i -> P s' i) ->
  emits s (emit_list f s l) (fun s' ids => Forall (P s') ids).
Proof.
  intros hf hmono. induction l as [|x l ih] in s |- *; cbn [emit_list].
  - apply emits_ret. constructor.
  - eapply emits_bind; [apply hf|]. intros s1 i hle1 hp1.
    eapply emits_bind; [apply ih|]. intros s2 ids hle2 hp2.
    apply emits_ret. constructor; [eapply hmono; eassumption|exact hp2].
Qed.

Lemma emit_values_spec {A B} (f : ser -> A -> ser * B) (P : ser -> B -> Prop) s l :
  (forall s x, emits s (f s x) P) -> (forall s s' v, ser_le s s' -> P s v -> P s' v) ->
  emits s (emit_values f s l) (fun s' vs => Forall (P s') vs).
Proof.
  intros hf hmono. induction l as [|x l ih] in s |- *; cbn [emit_values].
  - apply emits_ret. constructor.
  - eapply emits_bind; [apply hf|]. intros s1 v hle1 hp1.
    eapply emits_bind; [apply ih|]. intros s2 vs hle2 hp2.
    apply emits_ret. constructor; [eapply hmono; eassumption|exact hp2].
Qed.

Lemma emit_names_spec s l : emits s (emit_list emit_name s l) (fun s' ids => Forall (nm_ok s') ids).
Proof. apply emit_list_spec; [apply emit_name_spec|apply nm_ok_mono]. Qed.

Lemma emit_level_spec s l : emits s (emit_level s l) lv_ok.
Proof.
  induction l as [| a iha | a iha b ihb | a iha b ihb | n] in s |- *; cbn [emit_level].
  - apply emits_ret. now left.
  - eapply emits_bind; [apply iha|]. intros s1 i _ hi. apply intern_level_spec.
    intros ws hg. cbn. eapply level_ok_good; eassumption.
  - eapply emits_bind; [apply iha|]. intros s1 i _ hi.
    eapply emits_bind; [apply ihb|]. intros s2 j hle hj. apply intern_level_spec.
    intros ws hg. cbn. apply andb_true_intro. split; eapply level_ok_good; try eassumption.
    eapply lv_ok_mono; eassumption.
  - eapply emits_bind; [apply iha|]. intros s1 i _ hi.
    eapply emits_bind; [apply ihb|]. intros s2 j hle hj. apply intern_level_spec.
    intros ws hg. cbn. apply andb_true_intro. split; eapply level_ok_good; try eassumption.
    eapply lv_ok_mono; eassumption.
  - eapply emits_bind; [apply emit_name_spec|]. intros s1 i _ hi. apply intern_level_spec.
    intros ws hg. cbn. eapply name_ok_good; eassumption.
Qed.

Ltac ok_mono :=
  cbv beta in *;
  repeat match goal with
  | |- _ && _ = true => apply andb_true_intro; split
  | h : ser_good ?s _ |- name_ok _ _ = true => eapply (name_ok_good s); [exact h|]
  | h : ser_good ?s _ |- level_ok _ _ = true => eapply (level_ok_good s); [exact h|]
  | h : ser_good ?s _ |- expr_ok _ _ = true => eapply (expr_ok_good s); [exact h|]
  | h : ser_good ?s _ |- names_ok _ _ = true => eapply (names_ok_good s); [exact h|]
  | h : ser_good ?s _ |- forallb (name_ok _) _ = true => eapply (names_ok_good s); [exact h|]
  | h : ser_good ?s _ |- forallb (level_ok _) _ = true => eapply (levels_ok_good s); [exact h|]
  end;
  repeat first
  [ assumption
  | eapply nm_ok_mono; [|eassumption]
  | eapply lv_ok_mono; [|eassumption]
  | eapply ex_ok_mono; [|eassumption]
  | eapply Forall_nm_ok_mono; [|eassumption]
  | eapply Forall_lv_ok_mono; [|eassumption]
  | eapply ser_le_trans; [eassumption|] ].

Lemma emit_expr_spec s e : emits s (emit_expr s e) ex_ok.
Proof.
  induction e as [n|l|n us|f ihf a iha|n ty ihty b ihb|n ty ihty b ihb|n ty ihty v ihv b ihb|tn i c ihc|k|k]
    in s |- *; cbn [emit_expr].
  - apply intern_expr_spec. reflexivity.
  - eapply emits_bind; [apply emit_level_spec|]. intros s1 i _ hi.
    apply intern_expr_spec. intros ws hg. cbn. ok_mono.
  - eapply emits_bind; [apply emit_name_spec|]. intros s1 i _ hi.
    eapply emits_bind; [apply emit_list_spec; [apply emit_level_spec|apply lv_ok_mono]|]. intros s2 ids hle2 his.
    apply intern_expr_spec. intros ws hg. cbn. ok_mono.
  - eapply emits_bind; [apply ihf|]. intros s1 i _ hi.
    eapply emits_bind; [apply iha|]. intros s2 j hle2 hj.
    apply intern_expr_spec. intros ws hg. cbn. ok_mono.
  - eapply emits_bind; [apply emit_name_spec|]. intros s1 i _ hi.
    eapply emits_bind; [apply ihty|]. intros s2 j hle2 hj.
    eapply emits_bind; [apply ihb|]. intros s3 k hle3 hk.
    apply intern_expr_spec. intros ws hg. cbn. ok_mono.
  - eapply emits_bind; [apply emit_name_spec|]. intros s1 i _ hi.
    eapply emits_bind; [apply ihty|]. intros s2 j hle2 hj.
    eapply emits_bind; [apply ihb|]. intros s3 k hle3 hk.
    apply intern_expr_spec. intros ws hg. cbn. ok_mono.
  - eapply emits_bind; [apply emit_name_spec|]. intros s1 i _ hi.
    eapply emits_bind; [apply ihty|]. intros s2 j hle2 hj.
    eapply emits_bind; [apply ihv|]. intros s3 k hle3 hk.
    eapply emits_bind; [apply ihb|]. intros s4 m hle4 hm.
    apply intern_expr_spec. intros ws hg. cbn. ok_mono.
  - eapply emits_bind; [apply emit_name_spec|]. intros s1 j _ hj.
    eapply emits_bind; [apply ihc|]. intros s2 m hle2 hm.
    apply intern_expr_spec. intros ws hg. cbn. ok_mono.
  - apply intern_expr_spec. intros ws hg. destruct (is_decimal k) eqn:e; cbn; [exact e|reflexivity].
  - apply intern_expr_spec. reflexivity.
Qed.

Lemma push_decl_spec s d :
  (forall ws, ser_good s ws -> decl_wf ws d = true) ->
  forall ws, ser_good s ws -> exists ws', ser_good (push_decl s d) ws'.
Proof.
  intros hd ws hg. exists ws. destruct hg as (hrun & hinv). split; [|exact hinv].
  eapply ser_good_push; [split; [exact hrun|exact hinv]|]. cbn. now rewrite (hd ws (conj hrun hinv)).
Qed.

Definition ctor_ok (s : ser) (v : lctor_val) : Prop :=
  nm_ok s (cv_name v) /\ Forall (nm_ok s) (cv_levelParams v) /\ ex_ok s (cv_type v) /\ nm_ok s (cv_induct v).

Definition rule_ok (s : ser) (r : lrec_rule) : Prop := nm_ok s (rr_ctor r) /\ ex_ok s (rr_rhs r).

Definition rec_ok (s : ser) (v : lrec_val) : Prop :=
  nm_ok s (rv_name v) /\ Forall (nm_ok s) (rv_levelParams v) /\ ex_ok s (rv_type v) /\
  Forall (nm_ok s) (rv_all v) /\ Forall (rule_ok s) (rv_rules v).

Lemma rule_ok_mono s s' r : ser_le s s' -> rule_ok s r -> rule_ok s' r.
Proof. intros h [? ?]. split; ok_mono. Qed.

Lemma ctor_ok_mono s s' v : ser_le s s' -> ctor_ok s v -> ctor_ok s' v.
Proof. intros h (? & ? & ? & ?). repeat split; ok_mono. Qed.

Lemma rec_ok_mono s s' v : ser_le s s' -> rec_ok s v -> rec_ok s' v.
Proof.
  intros h (? & ? & ? & ? & hr). repeat split; ok_mono.
  eapply Forall_impl; [exact hr|]. intros r. now apply rule_ok_mono.
Qed.

Lemma emit_ctor_spec iname lps np s jc :
  nm_ok s iname -> Forall (nm_ok s) lps -> emits s (emit_ctor iname lps np s jc) ctor_ok.
Proof.
  intros hi hl. destruct jc as [j c]. unfold emit_ctor.
  eapply emits_bind; [apply emit_name_spec|]. intros s1 n hle1 hn.
  eapply emits_bind; [apply emit_expr_spec|]. intros s2 t hle2 ht.
  apply emits_ret. repeat split; cbn; ok_mono.
Qed.

Lemma emit_rule_spec s q : emits s (emit_rule s q) rule_ok.
Proof.
  unfold emit_rule.
  eapply emits_bind; [apply emit_name_spec|]. intros s1 n hle1 hn.
  eapply emits_bind; [apply emit_expr_spec|]. intros s2 t hle2 ht.
  apply emits_ret. split; cbn; ok_mono.
Qed.

Lemma emit_rec_spec iname s r : nm_ok s iname -> emits s (emit_rec iname s r) rec_ok.
Proof.
  intros hi. unfold emit_rec.
  eapply emits_bind; [apply emit_name_spec|]. intros s1 n hle1 hn.
  eapply emits_bind; [apply emit_names_spec|]. intros s2 lps hle2 hl.
  eapply emits_bind; [apply emit_expr_spec|]. intros s3 t hle3 ht.
  eapply emits_bind; [apply emit_values_spec; [apply emit_rule_spec|apply rule_ok_mono]|].
  intros s4 rules hle4 hr.
  apply emits_ret. unfold rec_ok; cbn [rv_name rv_levelParams rv_type rv_all rv_rules].
  split; [ok_mono|split; [ok_mono|split; [ok_mono|split; [constructor; [ok_mono|constructor]|exact hr]]]].
Qed.

(** Lists of values whose ids are valid in [s] (with [nm_ok_mono] and the
    like, they stay valid as the state grows). *)
Lemma emit_ctors_spec iname lps np s l :
  nm_ok s iname -> Forall (nm_ok s) lps ->
  emits s (emit_values (emit_ctor iname lps np) s l) (fun s' vs => Forall (ctor_ok s') vs).
Proof.
  intros hi hl. induction l as [|x l ih] in s, hi, hl |- *; cbn [emit_values].
  - apply emits_ret. constructor.
  - eapply emits_bind; [now apply emit_ctor_spec|]. intros s1 v hle1 hv.
    eapply emits_bind; [apply ih; ok_mono|]. intros s2 vs hle2 hvs.
    apply emits_ret. constructor; [eapply ctor_ok_mono; eassumption|exact hvs].
Qed.

Lemma emit_recs_spec iname s l :
  nm_ok s iname -> emits s (emit_values (emit_rec iname) s l) (fun s' vs => Forall (rec_ok s') vs).
Proof.
  intros hi. induction l as [|x l ih] in s, hi |- *; cbn [emit_values].
  - apply emits_ret. constructor.
  - eapply emits_bind; [now apply emit_rec_spec|]. intros s1 v hle1 hv.
    eapply emits_bind; [apply ih; ok_mono|]. intros s2 vs hle2 hvs.
    apply emits_ret. constructor; [eapply rec_ok_mono; eassumption|exact hvs].
Qed.

Lemma forallb_Forall_good {A} (P : ser -> A -> Prop) (f : wf_state -> A -> bool) s ws l :
  (forall x, P s x -> f ws x = true) -> Forall (P s) l -> forallb (f ws) l = true.
Proof. intros h hl. apply forallb_forall. intros x hx. apply h. now eapply Forall_forall in hl. Qed.

(** One declaration keeps the state ser_good. *)
Lemma emit_decl_good s ws d : ser_good s ws -> exists ws', ser_good (emit_decl s d) ws'.
Proof.
  intros hg. destruct d as [c|i|q]; cbn [emit_decl].
  - pose proof (emit_name_spec s (xc_name c) ws hg) as (ws1 & hg1 & hle1 & hn).
    destruct (emit_name s (xc_name c)) as [s1 n]; cbn in *.
    pose proof (emit_names_spec s1 (xc_univs c) ws1 hg1) as (ws2 & hg2 & hle2 & hl).
    destruct (emit_list emit_name s1 (xc_univs c)) as [s2 lps]; cbn in *.
    pose proof (emit_expr_spec s2 (xc_type c) ws2 hg2) as (ws3 & hg3 & hle3 & ht).
    destruct (emit_expr s2 (xc_type c)) as [s3 ty]; cbn in *.
    destruct (xc_body c) as [b|].
    + pose proof (emit_expr_spec s3 b ws3 hg3) as (ws4 & hg4 & hle4 & hv).
      destruct (emit_expr s3 b) as [s4 v]; cbn in *.
      destruct (xc_theorem c); (eapply push_decl_spec; [|exact hg4]); intros ws5 hg5; cbn;
        ok_mono; repeat constructor; ok_mono.
    + eapply push_decl_spec; [|exact hg3]. intros ws5 hg5. cbn. ok_mono.
  - pose proof (emit_name_spec s (xi_name i) ws hg) as (ws1 & hg1 & hle1 & hn).
    destruct (emit_name s (xi_name i)) as [s1 n]; cbn in *.
    pose proof (emit_names_spec s1 (xi_univs i) ws1 hg1) as (ws2 & hg2 & hle2 & hl).
    destruct (emit_list emit_name s1 (xi_univs i)) as [s2 lps]; cbn in *.
    pose proof (emit_expr_spec s2 (xi_type i) ws2 hg2) as (ws3 & hg3 & hle3 & ht).
    destruct (emit_expr s2 (xi_type i)) as [s3 ty]; cbn in *.
    assert (hn3 : nm_ok s3 n) by ok_mono. assert (hl3 : Forall (nm_ok s3) lps) by ok_mono.
    pose proof (emit_ctors_spec n lps (xi_nparams i) s3
      (combine (seq 0 (List.length (xi_ctors i))) (xi_ctors i)) hn3 hl3 ws3 hg3) as (ws4 & hg4 & hle4 & hc).
    destruct (emit_values _ s3 _) as [s4 ctors]; cbn in *.
    assert (hn4 : nm_ok s4 n) by ok_mono.
    pose proof (emit_recs_spec n s4 (xi_recs i) hn4 ws4 hg4) as (ws5 & hg5 & hle5 & hr).
    destruct (emit_values _ s4 _) as [s5 recs]; cbn in *.
    eapply push_decl_spec; [|exact hg5]. intros ws6 hg6. cbn.
    apply andb_true_intro; split; [apply andb_true_intro; split|].
    + cbn. rewrite andb_true_r. unfold inductive_val_wf. cbn. ok_mono; repeat constructor; ok_mono.
      apply Forall_map. eapply Forall_impl; [exact hc|]. intros v (? & _). ok_mono.
    + eapply (forallb_Forall_good ctor_ok); [|eapply Forall_impl; [exact hc|]; intros v; now apply ctor_ok_mono].
      intros v (? & ? & ? & ?). unfold ctor_val_wf. ok_mono.
    + eapply (forallb_Forall_good rec_ok); [|exact hr].
      intros v (? & ? & ? & ? & hrules). unfold rec_val_wf. ok_mono.
      eapply (forallb_Forall_good rule_ok); [|exact hrules]. intros r (? & ?). unfold rec_rule_wf. ok_mono.
  - pose proof (emit_name_spec s (xq_name q) ws hg) as (ws1 & hg1 & hle1 & hn).
    destruct (emit_name s (xq_name q)) as [s1 n]; cbn in *.
    pose proof (emit_names_spec s1 (xq_univs q) ws1 hg1) as (ws2 & hg2 & hle2 & hl).
    destruct (emit_list emit_name s1 (xq_univs q)) as [s2 lps]; cbn in *.
    pose proof (emit_expr_spec s2 (xq_type q) ws2 hg2) as (ws3 & hg3 & hle3 & ht).
    destruct (emit_expr s2 (xq_type q)) as [s3 ty]; cbn in *.
    eapply push_decl_spec; [|exact hg3]. intros ws5 hg5. cbn. ok_mono.
Qed.

Lemma emit_decls_good ds s ws : ser_good s ws -> exists ws', ser_good (fold_left emit_decl ds s) ws'.
Proof.
  induction ds as [|d ds ih] in s, ws |- *; intros hg; cbn [fold_left]; [now exists ws|].
  destruct (emit_decl_good s ws d hg) as (ws' & hg'). exact (ih _ _ hg').
Qed.

Theorem lfile_of_wf ds : lean_wf (lfile_of ds) = true.
Proof.
  unfold lean_wf, lfile_of. cbn [lf_meta lf_lines]. apply andb_true_intro. split; [reflexivity|].
  destruct (emit_decls_good ds ser_init wf_init ser_good_init) as (ws & hrun & _).
  rewrite rev'_rev, lines_wf_run, hrun. reflexivity.
Qed.

Lemma no_normal_form_wf : lean_wf no_normal_form = true.
Proof. reflexivity. Qed.

Theorem norm_lean_wf f : lean_wf f = true -> lean_wf (norm_lean f) = true.
Proof.
  intros _. unfold norm_lean. destruct (resolve f) as [ds| |]; [|exact no_normal_form_wf|exact no_normal_form_wf].
  destruct (canon_x ds); [apply lfile_of_wf|exact no_normal_form_wf].
Qed.

(** No read-back prints as [no_normal_form]: both are well formed, and
    their metas differ. *)
Theorem print_no_normal_form xs : print_lean no_normal_form <> print_lean (lfile_of xs).
Proof.
  intros e. pose proof (parse_print_lean _ no_normal_form_wf) as h.
  rewrite e, (parse_print_lean _ (lfile_of_wf xs)) in h.
  apply (f_equal (option_map lf_meta)) in h. discriminate h.
Qed.

(** A file whose normal form prints as a read-back has a normal form. *)
Theorem norm_lean_print f xs :
  print_lean (lfile_of xs) = print_lean (norm_lean f) ->
  exists ds ys, resolve f = IOk ds /\ canon_x ds = Some ys /\ norm_lean f = lfile_of ys.
Proof.
  intros e. unfold norm_lean in *.
  destruct (resolve f) as [ds| |]; try (exfalso; exact (print_no_normal_form xs (eq_sym e))).
  destruct (canon_x ds) as [ys|] eqn:hc; [exists ds, ys; split; [reflexivity|split; [exact hc|reflexivity]]|].
  exfalso. exact (print_no_normal_form xs (eq_sym e)).
Qed.

(** ** Printing declarations *)

Fixpoint print_xlev (l : xlev) : string :=
  match l with
  | LvZero => "0"
  | LvSucc a => "(succ " ^ print_xlev a ^ ")"
  | LvMax a b => "(max " ^ print_xlev a ^ " " ^ print_xlev b ^ ")"
  | LvIMax a b => "(imax " ^ print_xlev a ^ " " ^ print_xlev b ^ ")"
  | LvParam n => show_name n
  end.

Fixpoint print_xexpr (e : xexpr) : string :=
  match e with
  | XBVar n => "#" ^ string_of_N n
  | XSort l => "(Sort " ^ print_xlev l ^ ")"
  | XConst n us => show_name n ^ ".{" ^ String.concat ", " (map print_xlev us) ^ "}"
  | XApp f a => "(" ^ print_xexpr f ^ " " ^ print_xexpr a ^ ")"
  | XLam n a b => "(fun (" ^ show_name n ^ " : " ^ print_xexpr a ^ ") => " ^ print_xexpr b ^ ")"
  | XPi n a b => "((" ^ show_name n ^ " : " ^ print_xexpr a ^ ") -> " ^ print_xexpr b ^ ")"
  | XLet n a v b =>
    "(let " ^ show_name n ^ " : " ^ print_xexpr a ^ " := " ^ print_xexpr v ^ "; " ^ print_xexpr b ^ ")"
  | XProj tn i s => "(" ^ print_xexpr s ^ ")." ^ show_name tn ^ "." ^ string_of_N i
  | XNat s => s
  | XStr s => """" ^ s ^ """"
  end.

Definition print_univs (ns : list lean_name) : string := ".{" ^ String.concat ", " (map show_name ns) ^ "}".

Definition print_xrec (r : xrec) : string :=
  "recursor " ^ show_name (xrec_name r) ^ print_univs (xrec_univs r) ^ " : " ^ print_xexpr (xrec_type r) ^
  " [params " ^ string_of_nat (xrec_nparams r) ^ ", indices " ^ string_of_nat (xrec_nindices r) ^
  ", motives " ^ string_of_nat (xrec_nmotives r) ^ ", minors " ^ string_of_nat (xrec_nminors r) ^ "] " ^
  String.concat " | " (map (fun q => show_name (xru_ctor q) ^ " (" ^ string_of_nat (xru_nfields q) ^ ") => " ^
    print_xexpr (xru_rhs q)) (xrec_rules r)).

Definition print_xdecl (d : xdecl) : string :=
  match d with
  | XDConst c =>
    (if xc_theorem c then "theorem " else match xc_body c with Some _ => "def " | None => "axiom " end) ^
    show_name (xc_name c) ^ print_univs (xc_univs c) ^ " : " ^ print_xexpr (xc_type c) ^
    match xc_body c with Some b => " := " ^ print_xexpr b | None => "" end
  | XDInd i =>
    "inductive " ^ show_name (xi_name i) ^ print_univs (xi_univs i) ^ " : " ^ print_xexpr (xi_type i) ^
    " [params " ^ string_of_nat (xi_nparams i) ^ ", indices " ^ string_of_nat (xi_nindices i) ^
    (if xi_recursive i then ", recursive" else "") ^ "] " ^
    String.concat " | " (map (fun c => show_name (xk_name c) ^ " (" ^ string_of_nat (xk_nfields c) ^ ") : " ^
      print_xexpr (xk_type c)) (xi_ctors i)) ^
    String.concat "" (map (fun r => "; " ^ print_xrec r) (xi_recs i))
  | XDQuot q =>
    "quot " ^ show_name (xq_name q) ^ print_univs (xq_univs q) ^ " : " ^ print_xexpr (xq_type q)
  end.

(** ** Why a file has no normal form (diagnostics)

    [canon_x_explain ds] names the first declaration of [ds] without a
    normal form and the reason, or the names that are equal after
    [canon_name] (by their renderings [render_name], which tell
    [["a.b"]] from [["a","b"]]); the empty string if [canon_x ds]
    succeeds. *)

Definition or_else {A} (a : option A) (b : unit -> option A) : option A :=
  match a with Some x => Some x | None => b tt end.

Fixpoint first_some {A B} (f : A -> option B) (l : list A) : option B :=
  match l with
  | [] => None
  | x :: l => or_else (f x) (fun _ => first_some f l)
  end.

(** The first name of [ns] whose normal form occurs earlier. *)
Fixpoint first_dup_from (seen : KernameSet.t) (ns : list lean_name) : option lean_name :=
  match ns with
  | [] => None
  | n :: ns => if KernameSet.mem (name_key n) seen then Some n else first_dup_from (KernameSet.add (name_key n) seen) ns
  end.

(** The names of [raw] whose normal form is [n], rendered. *)
Definition clashing (n : lean_name) (raw : list lean_name) : string :=
  String.concat ", " (map render_name (filter (fun x => name_eqb (canon_name x) n) raw)).

Fixpoint bad_literal (e : xexpr) : option string :=
  match e with
  | XStr s => Some ("the string literal """ ^ s ^ """")
  | XNat s =>
    match decimal_value s with
    | Some k => if (100000 <? k)%N then Some ("the natural literal " ^ s ^ ", beyond 100000") else None
    | None => Some ("the natural literal """ ^ s ^ """, not decimal")
    end
  | XApp f a => or_else (bad_literal f) (fun _ => bad_literal a)
  | XLam _ a b | XPi _ a b => or_else (bad_literal a) (fun _ => bad_literal b)
  | XLet _ a v b => first_some bad_literal [a; v; b]
  | XProj _ _ s => bad_literal s
  | XBVar _ | XSort _ | XConst _ _ => None
  end.

Fixpoint unbound_lev (ns : list lean_name) (l : xlev) : option lean_name :=
  match l with
  | LvZero => None
  | LvParam n => if existsb (name_eqb n) ns then None else Some n
  | LvSucc a => unbound_lev ns a
  | LvMax a b | LvIMax a b => or_else (unbound_lev ns a) (fun _ => unbound_lev ns b)
  end.

Fixpoint unbound_expr (ns : list lean_name) (e : xexpr) : option lean_name :=
  match e with
  | XSort l => unbound_lev ns l
  | XConst _ us => first_some (unbound_lev ns) us
  | XApp f a | XLam _ f a | XPi _ f a => or_else (unbound_expr ns f) (fun _ => unbound_expr ns a)
  | XLet _ a v b => first_some (unbound_expr ns) [a; v; b]
  | XProj _ _ s => unbound_expr ns s
  | XBVar _ | XNat _ | XStr _ => None
  end.

(** The universe parameters of a declaration with the expressions under
    them (a recursor has its own). *)
Definition decl_parts (d : xdecl) : list (list lean_name * list xexpr) :=
  match d with
  | XDConst c => [(xc_univs c, xc_type c :: match xc_body c with Some b => [b] | None => [] end)]
  | XDInd i =>
    (xi_univs i, xi_type i :: map xk_type (xi_ctors i)) ::
    map (fun r => (xrec_univs r, xrec_type r :: map xru_rhs (xrec_rules r))) (xi_recs i)
  | XDQuot q => [(xq_univs q, [xq_type q])]
  end.

Definition why_part (p : list lean_name * list xexpr) : option string :=
  let '(ns, es) := p in
  if Nat.ltb 12 (List.length ns) then Some "more than 12 universe parameters" else
  match first_dup_from KernameSet.empty (map canon_name ns) with
  | Some n => Some ("universe parameters equal after canon_name: " ^ clashing n ns)
  | None =>
    first_some (fun e => match unbound_expr ns e with
      | Some n => Some ("the unbound universe parameter " ^ render_name n)
      | None => bad_literal e
      end) es
  end.

Definition canon_x_explain (ds : list xdecl) : string :=
  let heads := heads_of ds in
  match find (fun d => match canon_decl_at heads 0 d with Some _ => false | None => true end) ds with
  | Some d =>
    render_name (xdecl_name d) ^ ": " ^
    match first_some why_part (decl_parts d) with
    | Some s => s
    | None => "a constructor type with fewer products than parameters, or recursor rules not one per constructor"
    end
  | None =>
    match omap (canon_decl_at heads 0) ds with
    | Some xs =>
      match first_dup_from KernameSet.empty (all_names xs) with
      | Some n => "declarations, constructors or recursors with names equal after canon_name: " ^ clashing n (all_names ds)
      | None =>
        match first_dup_from KernameSet.empty (quot_sound_name :: flat_map reserved_names xs) with
        | Some n =>
          if KernameSet.mem (name_key n) (KernameSet.singleton (name_key quot_sound_name)) then
            "the name " ^ render_name n ^ " (after canon_name) is declared, and Quot.sound is declined"
          else
            "the name " ^ render_name n ^ " (after canon_name) is that of a declaration and of the " ^
            "recursor of an inductive without recursors"
        | None =>
          match find (fun d => negb (rec_names_ok d)) xs with
          | Some d => render_name (xdecl_name d) ^ ": a recursor not named after its inductive (after canon_name)"
          | None => ""
          end
        end
      end
    | None => ""
    end
  end.
