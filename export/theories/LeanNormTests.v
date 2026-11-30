(* Distributed under the terms of the MIT license. *)
(** * Lean exports: the normal form of the round trip, tests

    [norm_xlev] ([imax], unbound and duplicate parameters, masks, and
    agreement with the translation's [level]); literals;
    the contraction of heads on the shapes of [TemplateContractTests];
    the declarations: theorems, constructor parameter names (not types),
    rules in constructor order, sorting, duplicates; declarations at a
    mask ([canon_decl_at]); [lfile_of]
    on a small file, read back by [parse_lean] and [resolve];
    [print_xdecl].  The fixtures are in [LeanBackFixtures]. *)
From Stdlib Require Import List NArith.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Export Require Import LeanAst LeanFormat LeanQuotient LeanTranslate LeanBack LeanNorm.
Import ListNotations.
Local Open Scope bs_scope.
Set Default Goal Selector "!".

Definition u : lean_name := [NStr "u"].
Definition v : lean_name := [NStr "v"].

(** ** Levels *)

Example norm_imax_param : norm_xlev [u; v] 0 (LvIMax (LvParam u) (LvParam v)) = Some (LvMax (LvParam u) (LvParam v)).
Proof. vm_compute. reflexivity. Qed.

Example norm_imax_zero : norm_xlev [u; v] 0 (LvIMax (LvParam u) LvZero) = Some LvZero.
Proof. vm_compute. reflexivity. Qed.

Example norm_max_sorted : norm_xlev [u; v] 0 (LvMax (LvParam v) (LvSucc (LvParam u))) =
  Some (LvMax (LvSucc (LvParam u)) (LvParam v)).
Proof. vm_compute. reflexivity. Qed.

(** Redundant atoms stay, as in [Universe.sup]. *)
Example norm_max_redundant : norm_xlev [u] 0 (LvMax (LvSucc (LvSucc (LvParam u))) (LvSucc (LvParam u))) =
  Some (LvMax (LvSucc (LvParam u)) (LvSucc (LvSucc (LvParam u)))).
Proof. vm_compute. reflexivity. Qed.

Example norm_unbound : norm_xlev [u] 0 (LvParam v) = None.
Proof. vm_compute. reflexivity. Qed.

(** Parameter names are read in normal form, which must be distinct. *)
Example norm_dotted : norm_xlev [[NStr "a.b"]] 0 (LvParam [NStr "a.b"]) = Some (LvParam [NStr "a"; NStr "b"]).
Proof. vm_compute. reflexivity. Qed.

Example norm_duplicate : norm_xlev [[NStr "a.b"]; [NStr "a"; NStr "b"]] 0 LvZero = None.
Proof. vm_compute. reflexivity. Qed.

(** Under a mask: [imax u v] at [v := SProp] is [SProp], which the
    normal form at mask 0 ([max u v]) no longer tells. *)
Example norm_imax_masked :
  map (fun m => norm_xlev [u; v] m (LvIMax (LvParam u) (LvParam v))) [0; 1; 2; 3]%N =
  [Some (LvMax (LvParam u) (LvParam v)); Some (LvParam v); Some LvZero; Some LvZero].
Proof. vm_compute. reflexivity. Qed.

Example norm_mask_beyond : norm_xlev [u; v] 4 LvZero = None.
Proof. vm_compute. reflexivity. Qed.

(** The translation's [level] under [universe_context] at mask [m], read
    back by [lean_of_sort], agrees with [norm_xlev] on these levels at
    every mask of three parameters, but for one (below). *)
Definition w : lean_name := [NStr "w"].

Definition by_translation (ns : list lean_name) (m : N) (l : xlev) : option xlev :=
  match universe_context ns m with
  | IOk (env, _) =>
    match level env l with
    | IOk s => lean_of_sort {| be_names := map canon_name ns; be_mask := m |} s
    | _ => None
    end
  | _ => None
  end.

Definition levels : list xlev :=
  [LvZero; LvSucc LvZero; LvSucc (LvSucc LvZero); LvParam u; LvParam w; LvParam [NStr "x"];
   LvMax (LvParam u) (LvSucc LvZero); LvMax LvZero LvZero; LvMax (LvSucc LvZero) (LvSucc (LvSucc LvZero));
   LvIMax (LvParam u) LvZero; LvIMax (LvParam u) (LvParam v); LvIMax (LvParam [NStr "x"]) LvZero;
   LvIMax (LvSucc (LvParam w)) (LvMax (LvParam v) (LvParam u));
   LvSucc (LvMax (LvParam u) (LvParam v)); LvMax (LvParam v) (LvParam u); LvMax LvZero (LvParam v);
   LvSucc (LvSucc (LvIMax LvZero (LvParam u))); LvMax (LvSucc (LvSucc (LvParam u))) (LvSucc (LvParam u));
   LvMax (LvParam w) (LvMax (LvSucc (LvParam v)) (LvSucc (LvSucc LvZero)));
   LvIMax (LvSucc (LvParam v)) (LvSucc (LvParam w)); LvSucc (LvIMax (LvParam u) (LvParam w));
   LvMax (LvSucc (LvParam w)) (LvSucc (LvParam w))].

Definition agree (m : N) (l : xlev) : bool :=
  match norm_xlev [u; v; w] m l, by_translation [u; v; w] m l with
  | Some a, Some b => xlev_eqb a b
  | None, None => true
  | _, _ => false
  end.

Definition masks : list N := [0; 1; 2; 3; 4; 5; 6; 7]%N.

(** They agree on every level but one: [imax x 0] with [x] unbound,
    which the translation accepts (it does not evaluate the first
    argument of an [imax] whose second is zero) and which has no normal
    form (Lean rejects a declaration with an undeclared universe). *)
Example norm_xlev_translation :
  filter (fun l => negb (forallb (fun m => agree m l) masks)) levels = [LvIMax (LvParam [NStr "x"]) LvZero].
Proof. vm_compute. reflexivity. Qed.

Example imax_unbound_zero :
  map (fun m => (norm_xlev [u; v; w] m (LvIMax (LvParam [NStr "x"]) LvZero),
                 by_translation [u; v; w] m (LvIMax (LvParam [NStr "x"]) LvZero))) masks =
  map (fun _ => (None, Some LvZero)) masks.
Proof. vm_compute. reflexivity. Qed.

(** ** Terms *)

Definition I : lean_name := [NStr "I"].
Definition I_mk : lean_name := [NStr "I"; NStr "mk"].
Definition c : lean_name := [NStr "c"].
Definition x : lean_name := [NStr "x"].
Definition y : lean_name := [NStr "y"].
Definition A : xexpr := XSort (LvSucc LvZero).
Definition heads : KernameSet.t := KernameSet.add (name_key I_mk) (KernameSet.singleton (name_key I)).

Definition app (f : xexpr) (args : list xexpr) : xexpr := fold_left XApp args f.

Example contract_one : contract_x heads (XLam x A (app (XConst I []) [XBVar 0])) = XConst I [].
Proof. reflexivity. Qed.

Example contract_two :
  contract_x heads (XLam x A (XLam y A (app (XConst I_mk []) [XBVar 1; XBVar 0]))) = XConst I_mk [].
Proof. reflexivity. Qed.

Example contract_applied :
  contract_x heads (XApp (XLam x A (app (XConst I []) [XBVar 0])) (XBVar 5)) = XApp (XConst I []) (XBVar 5).
Proof. reflexivity. Qed.

(** A [let] is skipped in the variables. *)
Example contract_let :
  contract_x heads (XLam x A (XLet y A (XBVar 0) (app (XConst I []) [XBVar 1]))) = XConst I [].
Proof. reflexivity. Qed.

(** Bottom up: [fun x => fun y => I y] is [fun x => I]. *)
Example contract_inner :
  contract_x heads (XLam x A (XLam y A (app (XConst I []) [XBVar 0]))) = XLam x A (XConst I []).
Proof. reflexivity. Qed.

Example contract_none :
  map (contract_x heads)
    [XLam x A (XConst I []); XLam x A (XLam y A (app (XConst I []) [XBVar 1]));
     XLam x A (app (XConst I []) [XBVar 0; XBVar 0]); XLam x A (app (XConst c []) [XBVar 0])] =
    [XLam x A (XConst I []); XLam x A (XLam y A (app (XConst I []) [XBVar 1]));
     XLam x A (app (XConst I []) [XBVar 0; XBVar 0]); XLam x A (app (XConst c []) [XBVar 0])].
Proof. reflexivity. Qed.

Definition ce0 : cenv := {| ce_names := []; ce_mask := 0; ce_canon := [] |}.

Example nat_literal :
  canon_expr ce0 (XNat "2") =
  Some (XNat "2").
Proof. reflexivity. Qed.

Example nat_literal_no_old_limit : (canon_expr ce0 (XNat "100001"), canon_expr ce0 (XNat "")) = (Some (XNat "100001"), None).
Proof. vm_compute. reflexivity. Qed.

Example string_literal : canon_expr ce0 (XStr "a") = None.
Proof. reflexivity. Qed.

Example names_in_terms :
  canon_expr ce0 (XLam [NStr "a.b"] A (XProj [NStr "S"; NStr "1"] 0 (XConst [NStr "x.y"] []))) =
  Some (XLam [NStr "a"; NStr "b"] A (XProj [NStr "S"; NNum 1] 0 (XConst [NStr "x"; NStr "y"] []))).
Proof. vm_compute. reflexivity. Qed.

(** ** Declarations *)

(** [I (α : Type) : Type] with [I.mk (β : (fun t => t) Type) : I β] and
    a recursor whose rules are given in the wrong order. *)
Definition ind_I (rules : list xrule) : xdecl :=
  XDInd {| xi_name := I; xi_univs := []; xi_type := XPi [NStr "α"] A A; xi_nparams := 1; xi_nindices := 0;
    xi_recursive := false;
    xi_ctors := [{| xk_name := I_mk; xk_nfields := 0;
                    xk_type := XPi [NStr "β"] (XApp (XLam x (XSort (LvSucc (LvSucc LvZero))) (XBVar 0)) A)
                                 (XApp (XConst I []) (XBVar 0)) |};
                 {| xk_name := [NStr "I"; NStr "mk2"]; xk_nfields := 0;
                    xk_type := XPi [NStr "γ"] A (XApp (XConst I []) (XBVar 0)) |}];
    xi_recs := [{| xrec_name := [NStr "I"; NStr "rec"]; xrec_univs := []; xrec_type := A; xrec_rules := rules;
                   xrec_nparams := 1; xrec_nindices := 0; xrec_nmotives := 1; xrec_nminors := 2 |}] |}.

Definition rule (n : lean_name) (k : N) : xrule := {| xru_ctor := n; xru_nfields := 0; xru_rhs := XBVar k |}.

Definition thm : xdecl :=
  XDConst {| xc_name := [NStr "t"]; xc_univs := [u]; xc_type := XSort (LvIMax (LvParam u) LvZero);
             xc_body := Some (XNat "1"); xc_theorem := true; xc_irreducible := false; xc_opaque := false; xc_hints := HRegular 0  |}.

Example canon_decls :
  canon_x [thm; ind_I [rule [NStr "I"; NStr "mk2"] 1; rule I_mk 0]] =
  Some [XDInd {| xi_name := I; xi_univs := []; xi_type := XPi [NStr "α"] A A; xi_nparams := 1; xi_nindices := 0;
           xi_recursive := false;
           xi_ctors := [{| xk_name := I_mk; xk_nfields := 0;
                           xk_type := XPi [NStr "α"] (XApp (XLam x (XSort (LvSucc (LvSucc LvZero))) (XBVar 0)) A)
                                        (XApp (XConst I []) (XBVar 0)) |};
                        {| xk_name := [NStr "I"; NStr "mk2"]; xk_nfields := 0;
                           xk_type := XPi [NStr "α"] A (XApp (XConst I []) (XBVar 0)) |}];
           xi_recs := [{| xrec_name := [NStr "I"; NStr "rec"]; xrec_univs := []; xrec_type := A;
                          xrec_rules := [rule I_mk 0; rule [NStr "I"; NStr "mk2"] 1];
                          xrec_nparams := 1; xrec_nindices := 0; xrec_nmotives := 1; xrec_nminors := 2 |}] |};
        XDConst {| xc_name := [NStr "t"]; xc_univs := [u]; xc_type := XSort LvZero;
                   xc_body := Some (XNat "1"); xc_theorem := false; xc_irreducible := false; xc_opaque := false; xc_hints := HRegular 0  |}].
Proof. vm_compute. reflexivity. Qed.

(** A rule missing, a rule for another constructor, two declarations
    whose names render alike, two universe parameters likewise. *)
Example canon_bad :
  map canon_x
    [[ind_I [rule I_mk 0]]; [ind_I [rule I_mk 0; rule [NStr "I"; NStr "other"] 1]];
     [thm; XDConst {| xc_name := [NStr "t"]; xc_univs := []; xc_type := A; xc_body := None; xc_theorem := false; xc_irreducible := false; xc_opaque := false; xc_hints := HOpaque  |}];
     [XDConst {| xc_name := [NStr "a.b"]; xc_univs := []; xc_type := A; xc_body := None; xc_theorem := false; xc_irreducible := false; xc_opaque := false; xc_hints := HOpaque  |};
      XDConst {| xc_name := [NStr "a"; NStr "b"]; xc_univs := []; xc_type := A; xc_body := None; xc_theorem := false; xc_irreducible := false; xc_opaque := false; xc_hints := HOpaque  |}];
     [XDConst {| xc_name := c; xc_univs := [[NStr "a.b"]; [NStr "a"; NStr "b"]]; xc_type := A; xc_body := None;
                 xc_theorem := false; xc_irreducible := false; xc_opaque := false; xc_hints := HOpaque  |}]] =
  [None; None; None; None; None].
Proof. vm_compute. reflexivity. Qed.

(** ** Declarations at a mask *)

Definition poly2 : xdecl :=
  XDConst {| xc_name := c; xc_univs := [u; v];
             xc_type := XSort (LvMax (LvParam u) (LvSucc (LvParam v)));
             xc_body := Some (XConst c [LvIMax (LvParam v) (LvParam u); LvParam v]); xc_theorem := false; xc_irreducible := false; xc_opaque := false; xc_hints := HRegular 0  |}.

Example canon_masks :
  map (fun m => canon_decl_at heads m poly2) [0; 1; 2; 4]%N =
  [Some (XDConst {| xc_name := c; xc_univs := [u; v]; xc_type := XSort (LvMax (LvParam u) (LvSucc (LvParam v)));
                    xc_body := Some (XConst c [LvMax (LvParam u) (LvParam v); LvParam v]); xc_theorem := false; xc_irreducible := false; xc_opaque := false; xc_hints := HRegular 0  |});
   Some (XDConst {| xc_name := c; xc_univs := [v]; xc_type := XSort (LvSucc (LvParam v));
                    xc_body := Some (XConst c [LvZero; LvParam v]); xc_theorem := false; xc_irreducible := false; xc_opaque := false; xc_hints := HRegular 0  |});
   Some (XDConst {| xc_name := c; xc_univs := [u]; xc_type := XSort (LvMax (LvSucc LvZero) (LvParam u));
                    xc_body := Some (XConst c [LvParam u; LvZero]); xc_theorem := false; xc_irreducible := false; xc_opaque := false; xc_hints := HRegular 0  |});
   None].
Proof. vm_compute. reflexivity. Qed.

(** [c.{u,v} : Sort (imax u v)]: at mask 2 ([v := SProp]) the
    declaration is [c : SProp], as the translation gives it; a
    specialisation of the mask-0 normal form ([Sort (max u v)], then
    [v := 0]) would give [Sort u]. *)
Definition imax_decl : xdecl :=
  XDConst {| xc_name := c; xc_univs := [u; v]; xc_type := XSort (LvIMax (LvParam u) (LvParam v)); xc_body := None;
             xc_theorem := false; xc_irreducible := false; xc_opaque := false; xc_hints := HOpaque  |}.

Example canon_imax_masks :
  map (fun m => option_map print_xdecl (canon_decl_at heads m imax_decl)) [0; 2]%N =
  [Some "axiom c.{u, v} : (Sort (max u v))"; Some "axiom c.{u} : (Sort 0)"].
Proof. vm_compute. reflexivity. Qed.

(** ** Files *)

Definition small : list xdecl :=
  match canon_x [thm; ind_I [rule [NStr "I"; NStr "mk2"] 1; rule I_mk 0]] with Some xs => xs | None => [] end.

Example small_wf : lean_wf (lfile_of small) = true.
Proof. vm_compute. reflexivity. Qed.

Example small_parse : parse_lean (print_lean (lfile_of small)) = Some (lfile_of small).
Proof. vm_compute. reflexivity. Qed.

Example small_resolve : resolve (lfile_of small) = IOk small.
Proof. vm_compute. reflexivity. Qed.

Example small_norm : norm_lean (lfile_of small) = lfile_of small.
Proof. vm_compute. reflexivity. Qed.

(** Each referenced name once; compact literals introduce no constructor
    names into the source table. *)
Example small_names :
  length (filter (fun l => match l with LName _ _ => true | _ => false end) (lf_lines (lfile_of small))) = 8.
Proof. vm_compute. reflexivity. Qed.

Example print_thm :
  print_xdecl thm = "theorem t.{u} : (Sort (imax u 0)) := 1".
Proof. vm_compute. reflexivity. Qed.

(** ** Why a file has no normal form *)

Definition axiom_named (n : lean_name) (ty : xexpr) : xdecl :=
  XDConst {| xc_name := n; xc_univs := []; xc_type := ty; xc_body := None; xc_theorem := false; xc_irreducible := false; xc_opaque := false; xc_hints := HOpaque  |}.

Example explain_clash :
  canon_x_explain [axiom_named [NStr "a.b"] A; axiom_named [NStr "a"; NStr "b"] A] =
  "declarations, constructors or recursors with names equal after canon_name: [""a.b""], [""a"",""b""]".
Proof. vm_compute. reflexivity. Qed.

Example explain_literal :
  canon_x_explain [axiom_named c (XApp (XConst c []) (XNat "12x"))] =
  "[""c""]: the natural literal ""12x"", not decimal".
Proof. vm_compute. reflexivity. Qed.

Example explain_unbound :
  canon_x_explain [axiom_named c (XSort (LvIMax (LvParam u) LvZero))] =
  "[""c""]: the unbound universe parameter [""u""]".
Proof. vm_compute. reflexivity. Qed.

Example explain_none : canon_x_explain [axiom_named c A] = "".
Proof. vm_compute. reflexivity. Qed.

(** Parameter counts and masks are not machine-word sized. *)
Definition universe_parameters_65 : list lean_name :=
  map (fun i => [NNum (N.of_nat i)]) (seq 0 65).

Example universe_context_65 :
  exists context, universe_context universe_parameters_65 (N.shiftl 1 64) = IOk context.
Proof. vm_compute. eexists. reflexivity. Qed.

Example normalization_65_high_mask :
  exists ce, cenv_at universe_parameters_65 (N.shiftl 1 64) = Some ce.
Proof. vm_compute. eexists. reflexivity. Qed.

Example normalization_65_out_of_range :
  cenv_at universe_parameters_65 (N.shiftl 1 65) = None.
Proof. vm_compute. reflexivity. Qed.

Example normalization_many_duplicate_parameters :
  cenv_at (universe_parameters_65 ++ universe_parameters_65) 0 = None.
Proof. vm_compute. reflexivity. Qed.
