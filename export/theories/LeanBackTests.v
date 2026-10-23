(* Distributed under the terms of the MIT license. *)
(** * Lean back-translation of names, levels and terms: tests

    [decode_kn] on a name with every escape yojson writes (and on labels
    the lexer reads leniently, which the check refuses); [name_of_string]
    and [canon_name]; levels, universes and instances under a mask, and
    the reading of a translated level as a normal form; [lean_of_term]
    on every term shape the translation produces, on a constructor type
    of an inductive block, and on both forms of a projection. *)
From Stdlib Require Import List NArith.
From MetaRocq.Utils Require Import utils bytestring.
From MetaRocq.Common Require Import BasicAst Kernames Universes UnivConstraintType Environment.
From MetaRocq.Template Require Import Ast.
From MetaRocq.Export Require Import LeanQuotient LeanTranslate LeanNorm LeanBack LeanErase LeanBackInj.
Import ListNotations.
Local Open Scope bs_scope.
Set Default Goal Selector "!".

(** ** Names *)

(** TAB, a number, an [@], a quote and a backslash, a two-byte UTF-8
    character, and the bytes yojson escapes as [\b], [\f] and [\u007f]. *)
Definition weird : lean_name :=
  [NStr "a	b"; NNum 3; NStr "x@y"; NStr "é""\";
   NStr (String.String "008"%byte (String.String "012"%byte (String.String "127"%byte "")))].

Example weird_label : snd (kn weird 7) = "[""a\tb"",3,""x@y"",""é\""\\"",""\b\f\u007f""]@7".
Proof. vm_compute. reflexivity. Qed.

Example decode_weird : decode_kn (kn weird 7) = Some (weird, 7%N, false).
Proof. vm_compute. reflexivity. Qed.

Example decode_weird_rec : decode_kn (kn_rec weird 7) = Some (weird, 7%N, true).
Proof. vm_compute. reflexivity. Qed.

(** Read by the lexer, but not the name of a translated declaration. *)
Example decode_blank : decode_kn (MPfile ["LeanDirect"], " [""a""]@0") = None.
Proof. vm_compute. reflexivity. Qed.

Example decode_leading_zero : decode_kn (MPfile ["LeanDirect"], "[""a""]@00") = None.
Proof. vm_compute. reflexivity. Qed.

Example decode_other_module : decode_kn (MPfile ["Other"], "[""a""]@0") = None.
Proof. vm_compute. reflexivity. Qed.

Example decode_cert : decode_kn (MPfile ["LeanDirectQuotSignatures"], snd (kn quot_name 0)) = None.
Proof. vm_compute. reflexivity. Qed.

Example is_quot_cert_cert : is_quot_cert (MPfile ["LeanDirectQuotSignatures"], snd (kn quot_name 0)) = true.
Proof. vm_compute. reflexivity. Qed.

Example name_of_string_mixed :
  name_of_string "a.1.b..007.0" = [NStr "a"; NNum 1; NStr "b"; NStr ""; NStr "007"; NNum 0].
Proof. vm_compute. reflexivity. Qed.

Example name_of_string_empty : name_of_string "" = [].
Proof. vm_compute. reflexivity. Qed.

Example canon_name_dotted : canon_name [NStr "a.b"; NStr "2"] = [NStr "a"; NStr "b"; NNum 2].
Proof. vm_compute. reflexivity. Qed.

(** The empty component is the anonymous name. *)
Example canon_name_empty : canon_name [NStr ""] = [].
Proof. vm_compute. reflexivity. Qed.

Example canon_name_idem : canon_name (canon_name weird) = canon_name weird.
Proof. vm_compute. reflexivity. Qed.

(** ** Levels *)

Definition u : lean_name := [NStr "u"].
Definition v : lean_name := [NStr "v"].
Definition w : lean_name := [NStr "w"].

(** Three parameters, the first and the last at [SProp]: [lvar 0] is [v]. *)
Definition be5 : back_env := {| be_names := [u; v; w]; be_mask := 5 |}.
Definition be0 : back_env := {| be_names := [u; v]; be_mask := 0 |}.

Example unmasked_be5 : unmasked be5 = [v].
Proof. vm_compute. reflexivity. Qed.

Example universe_type1 : lean_of_universe be5 (Universe.make LevelExpr.type1) = Some (LvSucc LvZero).
Proof. vm_compute. reflexivity. Qed.

Example universe_max :
  lean_of_universe be5 (Universe.sup (Universe.make (Level.lvar 0, 2)) (Universe.make LevelExpr.type1))
  = Some (LvMax (LvSucc LvZero) (LvSucc (LvSucc (LvParam v)))).
Proof. vm_compute. reflexivity. Qed.

Example universe_set : lean_of_universe be5 (Universe.of_level Level.lzero) = None.
Proof. vm_compute. reflexivity. Qed.

Example universe_unbound : lean_of_universe be5 (Universe.of_level (Level.lvar 1)) = None.
Proof. vm_compute. reflexivity. Qed.

Example universe_named : lean_of_universe be5 (Universe.of_level (Level.level "Top.1")) = None.
Proof. vm_compute. reflexivity. Qed.

Example sort_sprop : lean_of_sort be5 Sort.sSProp = Some LvZero.
Proof. vm_compute. reflexivity. Qed.

Example sort_prop : lean_of_sort be5 Sort.sProp = None.
Proof. vm_compute. reflexivity. Qed.

Example instance_masked :
  lean_of_instance be5 5 3 [Universe.of_level (Level.lvar 0)] = Some [LvZero; LvParam v; LvZero].
Proof. vm_compute. reflexivity. Qed.

Example instance_too_long :
  lean_of_instance be5 5 3 [Universe.of_level (Level.lvar 0); Universe.of_level (Level.lvar 0)] = None.
Proof. vm_compute. reflexivity. Qed.

Example instance_too_short : lean_of_instance be5 0 2 [Universe.of_level (Level.lvar 0)] = None.
Proof. vm_compute. reflexivity. Qed.

Example popcount_5 : popcount 5 = 2.
Proof. reflexivity. Qed.

(** A Lean level read back after the translation's evaluation ([level])
    at mask 0; reading the result again gives the same level. *)
Definition norm_lev (ns : list lean_name) (l : xlev) : option xlev :=
  match universe_context ns 0 with
  | IOk (env, _) =>
    match level env l with
    | IOk s => lean_of_sort {| be_names := ns; be_mask := 0 |} s
    | _ => None
    end
  | _ => None
  end.

Definition levels : list xlev :=
  [LvZero; LvSucc LvZero; LvParam u; LvMax (LvParam u) (LvSucc LvZero);
   LvIMax (LvParam u) LvZero; LvIMax (LvParam u) (LvParam v); LvSucc (LvMax (LvParam u) (LvParam v));
   LvMax (LvParam v) (LvParam u); LvMax LvZero (LvParam v); LvSucc (LvSucc (LvIMax LvZero (LvParam u)))].

Example norm_levels :
  map (norm_lev [u; v]) levels =
  [Some LvZero; Some (LvSucc LvZero); Some (LvParam u); Some (LvMax (LvSucc LvZero) (LvParam u));
   Some LvZero; Some (LvMax (LvParam u) (LvParam v)); Some (LvMax (LvSucc (LvParam u)) (LvSucc (LvParam v)));
   Some (LvMax (LvParam u) (LvParam v)); Some (LvParam v); Some (LvSucc (LvSucc (LvParam u)))].
Proof. vm_compute. reflexivity. Qed.

Example norm_levels_idem :
  map (fun l => match norm_lev [u; v] l with Some l' => norm_lev [u; v] l' | None => None end) levels =
  map (norm_lev [u; v]) levels.
Proof. vm_compute. reflexivity. Qed.

(** ** Terms *)

Definition Nat : lean_name := [NStr "Nat"].
Definition Prod : lean_name := [NStr "Prod"].
Definition Nat_rec : lean_name := [NStr "Nat"; NStr "rec"].
Definition f : lean_name := [NStr "f"].

Definition dummy : term := tSort Sort.sSProp.

(** The universe context of [universe_context] at mask 0. *)
Definition poly (names : list string) : universes_decl :=
  Polymorphic_ctx (map nNamed names, expected_constraints (List.length names)).

Definition cstr (name : string) : constructor_body :=
  {| cstr_name := name; cstr_args := []; cstr_indices := []; cstr_type := dummy; cstr_arity := 0 |}.

Definition block (name : string) (npars : nat) (ctors : list string) (names : list string) : global_decl :=
  InductiveDecl {| ind_finite := Finite; ind_npars := npars; ind_params := [];
    ind_bodies := [{| ind_name := name; ind_indices := []; ind_sort := Sort.sSProp; ind_type := dummy;
      ind_kelim := IntoAny; ind_ctors := map cstr ctors; ind_projs := []; ind_relevance := Relevant |}];
    ind_universes := poly names; ind_variance := None |}.

Definition constant (names : list string) : global_decl :=
  ConstantDecl {| cst_type := dummy; cst_body := None; cst_universes := poly names;
    cst_relevance := Relevant |}.

(** [f] has three universe parameters; at mask 5 only the middle one is
    in its context. *)
Definition Σ : global_env :=
  {| universes := ContextSet.empty;
     declarations :=
       [(kn f 5, constant ["v"]);
        (kn f 8, constant ["v"]);
        (kn quot_name 1, block "Quot" 2 ["Quot.mk"] []);
        (kn_rec Nat_rec 0, constant ["u"]);
        (kn Prod 0, block "Prod" 2 ["Prod.mk"] ["u"; "v"]);
        (kn Nat 0, block "Nat" 0 ["Nat.zero"; "Nat.succ"] [])];
     retroknowledge := Retroknowledge.empty |}.

Definition nat_ind : inductive := ind (kn Nat 0).
Definition prod_ind : inductive := ind (kn Prod 0).
Definition U0 : Universe.t := Universe.of_level (Level.lvar 0).
Definition back (t : term) : option xexpr := lean_of_term (benv_of Σ) be0 None t.
Definition named (s : string) : aname := {| binder_name := nNamed s; binder_relevance := Relevant |}.
Definition anon : aname := {| binder_name := nAnon; binder_relevance := Irrelevant |}.

Example back_two :
  back (tApp (tConstruct nat_ind 1 []) [tApp (tConstruct nat_ind 1 []) [tConstruct nat_ind 0 []]]) =
  Some (XApp (XConst [NStr "Nat"; NStr "succ"] [])
    (XApp (XConst [NStr "Nat"; NStr "succ"] []) (XConst [NStr "Nat"; NStr "zero"] []))).
Proof. vm_compute. reflexivity. Qed.

Example back_spine :
  back (tApp (tInd prod_ind [U0; U0]) [tRel 0; tRel 1]) =
  Some (XApp (XApp (XConst Prod [LvParam u; LvParam u]) (XBVar 0)) (XBVar 1)).
Proof. vm_compute. reflexivity. Qed.

Example back_binders :
  back (tLambda (named "x") (tInd nat_ind [])
    (tProd anon (tSort (Sort.sType (Universe.make LevelExpr.type1)))
      (tLetIn (named "y.1") (tRel 1) (tInd nat_ind []) (tRel 0)))) =
  Some (XLam [NStr "x"] (XConst Nat [])
    (XPi [] (XSort (LvSucc LvZero))
      (XLet [NStr "y"; NNum 1] (XConst Nat []) (XBVar 1) (XBVar 0)))).
Proof. vm_compute. reflexivity. Qed.

Example back_recursor :
  back (tConst (kn_rec Nat_rec 0) [U0]) = Some (XConst Nat_rec [LvParam u]).
Proof. vm_compute. reflexivity. Qed.

Example back_masked_reference :
  back (tConst (kn f 5) [U0]) = Some (XConst f [LvZero; LvParam u; LvZero]).
Proof. vm_compute. reflexivity. Qed.

Example back_arity_mismatch : back (tConst (kn f 5) []) = None.
Proof. vm_compute. reflexivity. Qed.

(** Mask 8 sets bit 3, beyond the arity 2 of [f] at that mask. *)
Example back_mask_beyond_arity : back (tConst (kn f 8) [U0; U0]) = None.
Proof. vm_compute. reflexivity. Qed.

(** Only the first body of a block is translated. *)
Example back_other_body :
  back (tInd {| inductive_mind := kn Nat 0; inductive_ind := 1 |} []) = None.
Proof. vm_compute. reflexivity. Qed.

Example back_other_body_ctor :
  back (tConstruct {| inductive_mind := kn Nat 0; inductive_ind := 1 |} 0 []) = None.
Proof. vm_compute. reflexivity. Qed.

Example back_unknown : back (tConst (kn [NStr "g"] 0) []) = None.
Proof. vm_compute. reflexivity. Qed.

Example back_tproj :
  back (tProj {| proj_ind := prod_ind; proj_npars := 2; proj_arg := 1 |} (tRel 0)) =
  Some (XProj Prod 1 (XBVar 0)).
Proof. vm_compute. reflexivity. Qed.

(** [step_project]'s elimination of field [k] of a two-field structure:
    the branch returns [tRel (1 - k)]. *)
Definition proj_case (r : nat) : term :=
  tCase {| ci_ind := prod_ind; ci_npar := 2; ci_relevance := Relevant |}
    {| puinst := [U0; U0]; pparams := [dummy; dummy]; pcontext := [anon]; preturn := dummy;
       pinvert := Some [] |}
    (tRel 3) [{| bcontext := [named "snd"; named "fst"]; bbody := tRel r |}].

Example back_case_fst : back (proj_case 1) = Some (XProj Prod 0 (XBVar 3)).
Proof. vm_compute. reflexivity. Qed.

Example back_case_snd : back (proj_case 0) = Some (XProj Prod 1 (XBVar 3)).
Proof. vm_compute. reflexivity. Qed.

Example back_case_out_of_range : back (proj_case 2) = None.
Proof. vm_compute. reflexivity. Qed.

Example back_case_two_branches :
  back (tCase {| ci_ind := nat_ind; ci_npar := 0; ci_relevance := Relevant |}
    {| puinst := []; pparams := []; pcontext := [anon]; preturn := dummy; pinvert := None |}
    (tRel 0) [{| bcontext := []; bbody := tRel 0 |}; {| bcontext := [anon]; bbody := tRel 0 |}]) = None.
Proof. vm_compute. reflexivity. Qed.

Example back_case_other_body :
  back (tCase {| ci_ind := prod_ind; ci_npar := 2; ci_relevance := Relevant |}
    {| puinst := [U0; U0]; pparams := [dummy; dummy]; pcontext := [anon]; preturn := dummy; pinvert := None |}
    (tRel 3) [{| bcontext := [named "snd"; named "fst"]; bbody := tApp (tRel 0) [tRel 1] |}]) = None.
Proof. vm_compute. reflexivity. Qed.

(** The body of [Quot.lift] at [SProp] eliminates [Quot] with a branch
    [tRel 0], which is not a projection: [Quot] has none. *)
Definition quot_sprop : inductive := ind (kn quot_name 1).

Definition lift_case : term :=
  quot_case quot_sprop [] [tRel 5; tRel 4] Irrelevant (tRel 6) (tRel 0) (tRel 0).

Example back_quot_case : back lift_case = None.
Proof. vm_compute. reflexivity. Qed.

Example back_quot_proj :
  back (tProj {| proj_ind := quot_sprop; proj_npars := 2; proj_arg := 0 |} (tRel 0)) = None.
Proof. vm_compute. reflexivity. Qed.

Example back_quot_lift_body :
  back (quot_lift_body Sort.sSProp quot_sprop []
    (quot_lift_type Sort.sSProp (Sort.sType U0) (tInd nat_ind []) quot_sprop [])) = None.
Proof. vm_compute. reflexivity. Qed.

Example back_cast : back (tCast (tRel 0) Cast (tRel 1)) = None.
Proof. vm_compute. reflexivity. Qed.

Example back_fix :
  back (tFix [{| dname := anon; dtype := dummy; dbody := tRel 0; rarg := 0 |}] 0) = None.
Proof. vm_compute. reflexivity. Qed.

Example back_prop : back (tSort Sort.sProp) = None.
Proof. vm_compute. reflexivity. Qed.

(** The type of [Nat.succ] in its block: [tRel] at the depth of the
    binders is [Nat]; a higher one is not a term of a constructor type. *)
Definition nat_block : option block_ctx := Some {| bc_kn := kn Nat 0; bc_depth := 0; bc_us := [] |}.

Example back_ctor_type :
  lean_of_term (benv_of Σ) be0 nat_block (tProd (named "n") (tRel 0) (tRel 1)) =
  Some (XPi [NStr "n"] (XConst Nat []) (XConst Nat [])).
Proof. vm_compute. reflexivity. Qed.

Example back_ctor_type_bound :
  lean_of_term (benv_of Σ) be0 nat_block (tProd (named "n") (tRel 0) (tRel 0)) =
  Some (XPi [NStr "n"] (XConst Nat []) (XBVar 0)).
Proof. vm_compute. reflexivity. Qed.

Example back_ctor_type_free : lean_of_term (benv_of Σ) be0 nat_block (tProd (named "n") (tRel 0) (tRel 2)) = None.
Proof. vm_compute. reflexivity. Qed.

(** ** Inductive blocks and recursors *)

(** [Bool : Type] and [Bool.rec.{u}], as [build_inductive] and
    [build_recursor] make them (constructor types refer to the block by
    [tRel]). *)
Definition Bool : lean_name := [NStr "Bool"].
Definition Bool_rec : lean_name := [NStr "Bool"; NStr "rec"].
Definition bool_ind : inductive := ind (kn Bool 0).
Definition type1 : Sort.t := Sort.sType (Universe.make LevelExpr.type1).
Definition ff : term := tConstruct bool_ind 0 [].
Definition tt : term := tConstruct bool_ind 1 [].

Definition bool_ctor (name : string) : constructor_body :=
  {| cstr_name := name; cstr_args := []; cstr_indices := []; cstr_type := tRel 0; cstr_arity := 0 |}.

Definition bool_block (finite : recursivity_kind) : global_decl :=
  InductiveDecl {| ind_finite := finite; ind_npars := 0; ind_params := [];
    ind_bodies := [{| ind_name := "Bool"; ind_indices := []; ind_sort := type1; ind_type := tSort type1;
      ind_kelim := IntoAny; ind_ctors := [bool_ctor "Bool.false"; bool_ctor "Bool.true"]; ind_projs := [];
      ind_relevance := Relevant |}];
    ind_universes := poly []; ind_variance := None |}.

Definition motive_ty : term := tProd (named "t") (tInd bool_ind []) (tSort (Sort.sType U0)).

(** [fun motive false true => body] *)
Definition minors (body : term) : term :=
  tLambda (named "motive") motive_ty (tLambda (named "false") (tApp (tRel 0) [ff])
    (tLambda (named "true") (tApp (tRel 1) [tt]) body)).

Definition rec_ty : term :=
  tProd (named "motive") motive_ty (tProd (named "false") (tApp (tRel 0) [ff])
    (tProd (named "true") (tApp (tRel 1) [tt]) (tProd (named "t") (tInd bool_ind []) (tApp (tRel 3) [tRel 0])))).

Definition rhs_false : term := minors (tRel 1).
Definition rhs_true : term := minors (tRel 0).

Definition br (rhs : term) (args : list term) : branch term := {| bcontext := []; bbody := tApp rhs args |}.

Definition rec_body (brs : list (branch term)) : term :=
  minors (tLambda (named "t") (tInd bool_ind [])
    (tCase {| ci_ind := bool_ind; ci_npar := 0; ci_relevance := Relevant |}
      {| puinst := []; pparams := []; pcontext := [anon]; preturn := tApp (tRel 4) [tRel 0]; pinvert := None |}
      (tRel 0) brs)).

(** The rules applied to the motive and the minor premises. *)
Definition good : list (branch term) := [br rhs_false [tRel 3; tRel 2; tRel 1]; br rhs_true [tRel 3; tRel 2; tRel 1]].

Definition rec_const (body : term) : constant_body :=
  {| cst_type := rec_ty; cst_body := Some body; cst_universes := poly ["u"]; cst_relevance := Relevant |}.

Definition Σb (finite : recursivity_kind) (body : term) : global_env :=
  {| universes := ContextSet.empty;
     declarations := [(kn_rec Bool_rec 0, ConstantDecl (rec_const body)); (kn Bool 0, bool_block finite)];
     retroknowledge := Retroknowledge.empty |}.

Definition is_some {A} (o : option A) : bool := match o with Some _ => true | None => false end.

Definition be_rec : back_env := {| be_names := [u]; be_mask := 0 |}.
Definition be_none : back_env := {| be_names := []; be_mask := 0 |}.

Definition back_bool_rec (finite : recursivity_kind) (body : term) : option (kername * xrec) :=
  back_rec (benv_of (Σb finite body)) be_rec (kn_rec Bool_rec 0) (rec_const body).

Definition xfalse : xexpr := XConst [NStr "Bool"; NStr "false"] [].
Definition xtrue : xexpr := XConst [NStr "Bool"; NStr "true"] [].
Definition xminors (body : xexpr) : xexpr :=
  XLam [NStr "motive"] (XPi [NStr "t"] (XConst Bool []) (XSort (LvParam u)))
    (XLam [NStr "false"] (XApp (XBVar 0) xfalse) (XLam [NStr "true"] (XApp (XBVar 1) xtrue) body)).

Example back_bool :
  back_ind (benv_of (Σb BiFinite (rec_body good))) be_none (kn Bool 0)
    (match bool_block BiFinite with InductiveDecl m => m | _ => {| ind_finite := BiFinite; ind_npars := 0;
       ind_params := []; ind_bodies := []; ind_universes := Monomorphic_ctx; ind_variance := None |} end) =
  Some {| xi_name := Bool; xi_univs := []; xi_type := XSort (LvSucc LvZero); xi_nparams := 0; xi_nindices := 0;
          xi_recursive := false;
          xi_ctors := [{| xk_name := [NStr "Bool"; NStr "false"]; xk_type := XConst Bool []; xk_nfields := 0 |};
                       {| xk_name := [NStr "Bool"; NStr "true"]; xk_type := XConst Bool []; xk_nfields := 0 |}];
          xi_recs := [] |}.
Proof. vm_compute. reflexivity. Qed.

Example back_bool_rec_rules :
  option_map (fun r => xrec_rules (snd r)) (back_bool_rec BiFinite (rec_body good)) =
  Some [{| xru_ctor := [NStr "Bool"; NStr "false"]; xru_nfields := 0; xru_rhs := xminors (XBVar 1) |};
        {| xru_ctor := [NStr "Bool"; NStr "true"]; xru_nfields := 0; xru_rhs := xminors (XBVar 0) |}].
Proof. vm_compute. reflexivity. Qed.

Example back_bool_rec_meta :
  option_map (fun '(k, r) => (k, xrec_name r, xrec_univs r, xrec_nparams r, xrec_nindices r, xrec_nmotives r,
    xrec_nminors r)) (back_bool_rec BiFinite (rec_body good)) =
  Some (kn Bool 0, Bool_rec, [u], 0, 0, 1, 2).
Proof. vm_compute. reflexivity. Qed.

(** The structural part: the rule heads, in the order of the
    constructors. *)
Example bool_rec_heads :
  option_map (fun '(ii, ds, hs) => (ii, List.length ds, hs))
    (rec_heads (benv_of (Σb BiFinite (rec_body good))) (kn_rec Bool_rec 0) (rec_const (rec_body good))) =
  Some (bool_ind, 4, [rhs_false; rhs_true]).
Proof. vm_compute. reflexivity. Qed.

(** The universe constraints are those of [universe_context]: not one
    more, not one fewer. *)
Definition with_univs (u : universes_decl) (c : constant_body) : constant_body :=
  {| cst_type := cst_type c; cst_body := cst_body c; cst_universes := u; cst_relevance := cst_relevance c |}.

Definition extra_cstr : UnivConstraint.t :=
  UnivConstraint.make (Universe.of_level (Level.lvar 0)) ConstraintType.Le type1_universe.

Example back_bool_rec_extra_constraint :
  back_rec (benv_of (Σb BiFinite (rec_body good))) be_rec (kn_rec Bool_rec 0)
    (with_univs (Polymorphic_ctx ([nNamed "u"], UnivConstraintSet.add extra_cstr (expected_constraints 1)))
      (rec_const (rec_body good))) = None.
Proof. vm_compute. reflexivity. Qed.

Example back_bool_rec_missing_constraint :
  back_rec (benv_of (Σb BiFinite (rec_body good))) be_rec (kn_rec Bool_rec 0)
    (with_univs (Polymorphic_ctx ([nNamed "u"], UnivConstraintSet.empty)) (rec_const (rec_body good))) = None.
Proof. vm_compute. reflexivity. Qed.

(** Swapped branches still typecheck: the rules are read in the order of
    the constructors, so they come back swapped, and differ from the
    Lean file's. *)
Example back_bool_rec_swapped :
  option_map (fun r => map (fun x => (xru_ctor x, xru_rhs x)) (xrec_rules (snd r)))
    (back_bool_rec BiFinite (rec_body (List.rev good))) =
  Some [([NStr "Bool"; NStr "false"], xminors (XBVar 0)); ([NStr "Bool"; NStr "true"], xminors (XBVar 1))].
Proof. vm_compute. reflexivity. Qed.

(** A rule applied to too few or to other variables, a missing branch, an
    elimination of another inductive, a fixpoint on a non-recursive
    inductive, a missing fixpoint on a recursive one. *)
Example back_bool_rec_arity :
  back_bool_rec BiFinite (rec_body [br rhs_false [tRel 3; tRel 2]; br rhs_true [tRel 3; tRel 2; tRel 1]]) = None.
Proof. vm_compute. reflexivity. Qed.

Example back_bool_rec_vars :
  back_bool_rec BiFinite (rec_body [br rhs_false [tRel 3; tRel 1; tRel 2]; br rhs_true [tRel 3; tRel 2; tRel 1]]) = None.
Proof. vm_compute. reflexivity. Qed.

Example back_bool_rec_one_branch : back_bool_rec BiFinite (rec_body [br rhs_false [tRel 3; tRel 2; tRel 1]]) = None.
Proof. vm_compute. reflexivity. Qed.

Example back_bool_rec_other_inductive :
  back_bool_rec BiFinite (match rec_body good with
    | tLambda a A (tLambda b B (tLambda c C (tLambda d D (tCase ci p x brs)))) =>
      tLambda a A (tLambda b B (tLambda c C (tLambda d D
        (tCase {| ci_ind := nat_ind; ci_npar := 0; ci_relevance := Relevant |} p x brs))))
    | t => t end) = None.
Proof. vm_compute. reflexivity. Qed.

Definition fix_of (body : term) : term :=
  tFix [{| dname := named "Bool.rec"; dtype := rec_ty; dbody := body; rarg := 3 |}] 0.

Example back_bool_rec_fix : back_bool_rec BiFinite (fix_of (rec_body good)) = None.
Proof. vm_compute. reflexivity. Qed.

Example back_bool_rec_no_fix : back_bool_rec Finite (rec_body good) = None.
Proof. vm_compute. reflexivity. Qed.

(** As a fixpoint over a recursive block: the body is read as is, since
    it does not refer to itself. *)
Example back_bool_rec_fix_finite :
  option_map (fun r => map xru_rhs (xrec_rules (snd r))) (back_bool_rec Finite (fix_of (rec_body good))) =
  Some [xminors (XBVar 1); xminors (XBVar 0)].
Proof. vm_compute. reflexivity. Qed.

(** The fixpoint's variable is the recursor itself, at its own instance;
    a variable beyond it is free. *)
Example unabstract_self_ref :
  unabstract (tConst (kn_rec Bool_rec 0) [U0]) 0 (tLambda anon (tRel 0) (tApp (tRel 1) [tRel 0])) =
  Some (tLambda anon (tConst (kn_rec Bool_rec 0) [U0]) (tApp (tConst (kn_rec Bool_rec 0) [U0]) [tRel 0])).
Proof. vm_compute. reflexivity. Qed.

(** A literal reference to the recursor, at its own instance or another,
    is not in the image of [abstract_self]. *)
Example unabstract_literal :
  unabstract (tConst (kn_rec Bool_rec 0) [U0]) 0
    (tLambda anon (tRel 0) (tApp (tConst (kn_rec Bool_rec 0) [U0]) [tRel 0])) = None.
Proof. vm_compute. reflexivity. Qed.

Example unabstract_literal_other_instance :
  unabstract (tConst (kn_rec Bool_rec 0) [U0]) 0 (tConst (kn_rec Bool_rec 0) []) = None.
Proof. vm_compute. reflexivity. Qed.

(** A rule calling the recursor: through the fixpoint's variable it reads
    back, as a literal reference it does not. *)
Definition good_with (self : term) : list (branch term) :=
  [br (minors (tApp self [tRel 2; tRel 1; tRel 0; ff])) [tRel 3; tRel 2; tRel 1];
   br rhs_true [tRel 3; tRel 2; tRel 1]].

Example back_bool_rec_self_var : is_some (back_bool_rec Finite (fix_of (rec_body (good_with (tRel 7))))) = true.
Proof. vm_compute. reflexivity. Qed.

Example back_bool_rec_literal_self :
  back_bool_rec Finite (fix_of (rec_body (good_with (tConst (kn_rec Bool_rec 0) [U0])))) = None.
Proof. vm_compute. reflexivity. Qed.

Example unabstract_free : unabstract (tConst (kn_rec Bool_rec 0) [U0]) 0 (tLambda anon dummy (tRel 2)) = None.
Proof. vm_compute. reflexivity. Qed.

(** ** Quotients *)

(** The [Quot] block at mask 0 and 1 as [build_quotient] makes it, up to
    relevance, with the constructor type abstracted over the block. *)
Definition quot_block (mask : N) (cname : string) : mutual_inductive_body :=
  let u := quot_sort mask in
  let cty := quot_constructor_type u (quot_at mask) (quot_instance mask) in
  {| ind_finite := BiFinite; ind_npars := 2; ind_params := List.rev (fst (LeanQuotient.products (quot_arity u)));
     ind_bodies := [{| ind_name := "Quot"; ind_indices := []; ind_sort := u; ind_type := quot_arity u;
       ind_kelim := IntoAny;
       ind_ctors := [{| cstr_name := cname; cstr_args := List.rev (skipn 2 (fst (LeanQuotient.products cty)));
         cstr_indices := []; cstr_arity := 1;
         cstr_type := LeanQuotient.prods (firstn 2 (fst (LeanQuotient.products cty)))
           (tProd (LeanQuotient.named "a") (tRel 1) (tApp (tRel 3) [tRel 2; tRel 1])) |}];
       ind_projs := []; ind_relevance := Relevant |}];
     ind_universes := poly (if N.testbit mask 0 then [] else ["u"]); ind_variance := None |}.

Example quot_block_0 : quot_block_ok (kn quot_name 0) (quot_block 0 "Quot.mk") = true.
Proof. vm_compute. reflexivity. Qed.

Example quot_block_1 : quot_block_ok (kn quot_name 1) (quot_block 1 "Quot.mk") = true.
Proof. vm_compute. reflexivity. Qed.

Example quot_block_wrong_mask : quot_block_ok (kn quot_name 1) (quot_block 0 "Quot.mk") = false.
Proof. vm_compute. reflexivity. Qed.

(** The constructor type with a literal [Quot] in place of the block's
    variable, and the block without its constraint. *)
Definition with_ctor_type (g : term -> term) (m : mutual_inductive_body) : mutual_inductive_body :=
  {| ind_finite := ind_finite m; ind_npars := ind_npars m; ind_params := ind_params m;
     ind_bodies := map (fun b => {| ind_name := ind_name b; ind_indices := ind_indices b; ind_sort := ind_sort b;
       ind_type := ind_type b; ind_kelim := ind_kelim b;
       ind_ctors := map (fun c => {| cstr_name := cstr_name c; cstr_args := cstr_args c;
         cstr_indices := cstr_indices c; cstr_type := g (cstr_type c); cstr_arity := cstr_arity c |}) (ind_ctors b);
       ind_projs := ind_projs b; ind_relevance := ind_relevance b |}) (ind_bodies m);
     ind_universes := ind_universes m; ind_variance := ind_variance m |}.

Fixpoint literal_quot (depth : nat) (t : term) : term :=
  match t with
  | tRel i => if Nat.eqb i depth then tInd (quot_at 0) (quot_instance 0) else t
  | tProd na a b => tProd na (literal_quot depth a) (literal_quot (S depth) b)
  | tApp f xs => tApp (literal_quot depth f) (map (literal_quot depth) xs)
  | t => t
  end.

Example quot_block_literal :
  quot_block_ok (kn quot_name 0) (with_ctor_type (literal_quot 0) (quot_block 0 "Quot.mk")) = false.
Proof. vm_compute. reflexivity. Qed.

Example quot_block_missing_constraint :
  let m := quot_block 0 "Quot.mk" in
  quot_block_ok (kn quot_name 0)
    {| ind_finite := ind_finite m; ind_npars := ind_npars m; ind_params := ind_params m;
       ind_bodies := ind_bodies m; ind_universes := Polymorphic_ctx ([nNamed "u"], UnivConstraintSet.empty);
       ind_variance := ind_variance m |} = false.
Proof. vm_compute. reflexivity. Qed.

Example quot_block_wrong_ctor : quot_block_ok (kn quot_name 0) (quot_block 0 "Quot.mk'") = false.
Proof. vm_compute. reflexivity. Qed.

(** [Quot.ind] at mask 0, and with the [Quot.lift] body at [SProp] in
    place of its own. *)
Definition quot_ind_const (mask : N) (body : term) : constant_body :=
  {| cst_type := quot_ind_type (quot_sort mask) (quot_at mask) (quot_instance mask); cst_body := Some body;
     cst_universes := poly (if N.testbit mask 0 then [] else ["u"]); cst_relevance := Relevant |}.

Definition quot_ind_ty : term := quot_ind_type (quot_sort 0) (quot_at 0) (quot_instance 0).

Example quot_const_ind :
  quot_const_ok (kn quot_ind_name 0)
    (quot_ind_const 0 (quot_ind_body (quot_sort 0) (quot_at 0) (quot_instance 0) quot_ind_ty)) = true.
Proof. vm_compute. reflexivity. Qed.

Example quot_const_ind_extra_constraint :
  quot_const_ok (kn quot_ind_name 0)
    (with_univs (Polymorphic_ctx ([nNamed "u"], UnivConstraintSet.add extra_cstr (expected_constraints 1)))
      (quot_ind_const 0 (quot_ind_body (quot_sort 0) (quot_at 0) (quot_instance 0) quot_ind_ty))) = false.
Proof. vm_compute. reflexivity. Qed.

Example quot_const_ind_wrong_body :
  quot_const_ok (kn quot_ind_name 0)
    (quot_ind_const 0 (quot_lift_body Sort.sSProp (quot_at 0) (quot_instance 0) quot_ind_ty)) = false.
Proof. vm_compute. reflexivity. Qed.

Example quot_const_ind_wrong_mask :
  quot_const_ok (kn quot_ind_name 1)
    (quot_ind_const 0 (quot_ind_body (quot_sort 0) (quot_at 0) (quot_instance 0) quot_ind_ty)) = false.
Proof. vm_compute. reflexivity. Qed.

(** ** The erasure ([LeanErase]): what the reading does not tell apart *)

(** Both forms of a projection. *)
Example erase_projection_forms :
  erase_term (proj_case 1) = erase_term (tProj {| proj_ind := prod_ind; proj_npars := 2; proj_arg := 0 |} (tRel 3)).
Proof. vm_compute. reflexivity. Qed.

(** Nested and empty applications. *)
Example erase_spines :
  erase_term (tApp (tApp (tRel 0) [tRel 1]) [tRel 2]) = erase_term (tApp (tRel 0) [tRel 1; tRel 2]) /\
  erase_term (tApp (tRel 0) []) = erase_term (tRel 0).
Proof. split; vm_compute; reflexivity. Qed.

(** Kernel names whose Lean names render alike, binder names [""] and
    anonymous. *)
Example erase_names :
  erase_term (tConst (kn [NStr "a.b"] 0) []) = erase_term (tConst (kn [NStr "a"; NStr "b"] 0) []) /\
  erase_term (tLambda (named "") dummy (tRel 0)) = erase_term (tLambda anon dummy (tRel 0)).
Proof. split; vm_compute; reflexivity. Qed.

(** Different fields stay apart. *)
Example erase_fields_differ : erase_term (proj_case 1) <> erase_term (proj_case 0).
Proof. vm_compute. discriminate. Qed.

(** The hypothesis of [back_ind_inj] on [Prod] (parameters [u], [v], at
    mask 0), and [read_blk]: a constructor type read in its block is the
    reading of the type with the block in place of its variable. *)
Example reference_own_prod : reference_of (benv_of Σ) be0 true (kn Prod 0) (own_instance be0) = Some (0%N, own_levels be0).
Proof. vm_compute. reflexivity. Qed.

Example read_blk_prod :
  let t := tProd (named "x") (tRel 0) (tApp (tRel 1) [tRel 0]) in
  lean_of_term (benv_of Σ) be0 (Some (blk_at be0 (kn Prod 0) 0)) t =
  lean_of_term (benv_of Σ) be0 None (subst [self be0 (kn Prod 0)] 0 t) /\
  lean_of_term (benv_of Σ) be0 None (subst [self be0 (kn Prod 0)] 0 t) <> None.
Proof. split; vm_compute; [reflexivity|discriminate]. Qed.

Print Assumptions lean_of_term_inj.
Print Assumptions back_const_inj.
Print Assumptions back_quot_cert_inj.
Print Assumptions back_ind_inj.
Print Assumptions back_rec_inj.
Print Assumptions heads_agree_of_back.
Print Assumptions own_reference.
Print Assumptions lean_back_inj.
Print Assumptions lean_back_cover.
Print Assumptions decode_kn_kn.
Print Assumptions decode_kn_rec.
Print Assumptions decode_kn_spec.
